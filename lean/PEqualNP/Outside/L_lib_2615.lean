import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2615_aux

abbrev VV (m h : Nat) := Fin (m+1) × Fin (h+1)
abbrev II (m h : Nat) := VV m h × Bool

def validF {m h : Nat} (e : II m h) : Prop := if e.2 then e.1.2.val < h else e.1.1.val < m
def adjF {m h : Nat} (e : II m h) (v : VV m h) : Prop := if e.2 then
    v.1 = e.1.1 ∧ v.2.val = e.1.2.val+1 else v.1.val = e.1.1.val+1 ∧ v.2 = e.1.2
def cxF {m h : Nat} (e : II m h) : Nat := 40*e.1.1.val+10 + (if e.2 then 0 else 20)
def cyF {m h : Nat} (e : II m h) : Nat := 40*e.1.2.val+10 + (if e.2 then 20 else 0)
def lF {m h : Nat} (e : II m h) : Nat := cxF e - (if e.2 then 8 else 1)
def rF {m h : Nat} (e : II m h) : Nat := cxF e + (if e.2 then 8 else 1)
def aF {m h : Nat} (e : II m h) : Nat := cyF e - (if e.2 then 1 else 8)
def bF {m h : Nat} (e : II m h) : Nat := cyF e + (if e.2 then 1 else 8)
def coreF (m h : Nat) (x y : Nat) : Prop :=
  ∀ e : II m h, validF e → ¬(lF e < x ∧ x < rF e ∧ aF e < y ∧ y < bF e)
def liveF (m h : Nat) (x y : Nat) : Prop :=
  coreF m h x y ∨ ∃ e : II m h, validF e ∧ x = cxF e ∧ y = cyF e
def starF {m h : Nat} (v : VV m h) (x y : Nat) : Prop :=
  (x = 40*v.1.val+10 ∧ y ≤ 40*v.2.val+10+19 ∧ 40*v.2.val+10 ≤ y+19) ∨
  (y = 40*v.2.val+10 ∧ x ≤ 40*v.1.val+10+19 ∧ 40*v.1.val+10 ≤ x+19)
def stp (u v : Fin 3) : Int := if (u.val+1) % 3 = v.val then (1 : Int) else -1
def rimF (f : Nat → Nat → Fin 3) (x z y t : Nat) : Int :=
    (∑ j ∈ Finset.range (z-x), stp (f (x+j) y) (f (x+j+1) y)) +
    (∑ j ∈ Finset.range (t-y), stp (f z (y+j)) (f z (y+j+1))) -
    (∑ j ∈ Finset.range (z-x), stp (f (x+j) t) (f (x+j+1) t)) -
    (∑ j ∈ Finset.range (t-y), stp (f x (y+j)) (f x (y+j+1)))
def sF {m h : Nat} (f : Nat → Nat → Fin 3) (e : II m h) : Int :=
  if e.2 then rimF f (lF e) (cxF e) (aF e) (bF e) else rimF f (lF e) (rF e) (aF e) (cyF e)

theorem stp_pair : ∀ p q : Fin 3, p ≠ q → stp p q + stp q p = 0 := by decide
theorem square : ∀ a b c d : Fin 3, a ≠ b → b ≠ d → a ≠ c → c ≠ d →
    stp a b + stp b d - stp c d - stp a c = 0 := by decide
theorem stp_01 : ∀ p q : Fin 3, p.val = 0 → q.val = 1 → stp p q = 1 := by decide
theorem stp_10 : ∀ p q : Fin 3, p.val = 1 → q.val = 0 → stp p q = -1 := by decide

theorem stp_chk (p q : Fin 3) (n : Nat) (hp : p.val = n % 2) (hq : q.val = (n+1) % 2) :
    stp p q = (((n+1)%2 : Nat) : Int) - ((n % 2 : Nat) : Int) := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
  · rw [stp_01 p q (by omega) (by omega)]; omega
  · rw [stp_10 p q (by omega) (by omega)]; omega

def hsum (f : Nat → Nat → Fin 3) (x y n : Nat) : Int :=
  ∑ j ∈ Finset.range n, stp (f (x+j) y) (f (x+j+1) y)
def vsum (f : Nat → Nat → Fin 3) (x y n : Nat) : Int :=
  ∑ j ∈ Finset.range n, stp (f x (y+j)) (f x (y+j+1))
def rimW (f : Nat → Nat → Fin 3) (x w y k : Nat) : Int :=
  hsum f x y w + vsum f (x+w) y k - hsum f x (y+k) w - vsum f x y k

theorem hsum_add (f : Nat → Nat → Fin 3) (x y n k : Nat) :
    hsum f x y (n+k) = hsum f x y n + hsum f (x+n) y k := by
  unfold hsum
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_assoc x n j]

theorem vsum_add (f : Nat → Nat → Fin 3) (x y n k : Nat) :
    vsum f x y (n+k) = vsum f x y n + vsum f x (y+n) k := by
  unfold vsum
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_assoc y n j]

theorem rimF_eq (f : Nat → Nat → Fin 3) (x z y t w k : Nat) (h1 : z = x + w) (h2 : t = y + k) :
    rimF f x z y t = rimW f x w y k := by
  subst h1
  subst h2
  unfold rimF rimW hsum vsum
  simp only [Nat.add_sub_cancel_left]

theorem hsplit (f : Nat → Nat → Fin 3) (x w y k w1 w2 : Nat) (hw : w1 + w2 = w) (x' : Nat)
    (hx : x' = x + w1) : rimW f x w y k = rimW f x w1 y k + rimW f x' w2 y k := by
  subst hw
  subst hx
  unfold rimW
  rw [hsum_add f x y w1 w2, hsum_add f x (y+k) w1 w2, ← Nat.add_assoc x w1 w2]
  ring

theorem vsplit (f : Nat → Nat → Fin 3) (x w y k k1 k2 : Nat) (hk : k1 + k2 = k) (y' : Nat)
    (hy : y' = y + k1) : rimW f x w y k = rimW f x w y k1 + rimW f x w y' k2 := by
  subst hk
  subst hy
  unfold rimW
  rw [vsum_add f (x+w) y k1 k2, vsum_add f x y k1 k2, ← Nat.add_assoc y k1 k2]
  ring

theorem unit_sq (f : Nat → Nat → Fin 3) (p q : Nat) (h1 : f p q ≠ f (p+1) q)
    (h2 : f (p+1) q ≠ f (p+1) (q+1)) (h3 : f p q ≠ f p (q+1)) (h4 : f p (q+1) ≠ f (p+1) (q+1)) :
    rimW f p 1 q 1 = 0 := by
  have := square (f p q) (f (p+1) q) (f p (q+1)) (f (p+1) (q+1)) h1 h2 h3 h4
  simp only [rimW, hsum, vsum, Finset.sum_range_one, Nat.add_zero]
  linarith

theorem strip_zero (f : Nat → Nat → Fin 3) (x y : Nat) : ∀ w : Nat,
    (∀ p, x ≤ p → p < x+w → f p y ≠ f (p+1) y) →
    (∀ p, x ≤ p → p < x+w → f p (y+1) ≠ f (p+1) (y+1)) →
    (∀ p, x ≤ p → p ≤ x+w → f p y ≠ f p (y+1)) → rimW f x w y 1 = 0 := by
  intro w
  induction w with
  | zero =>
    intro _ _ _
    simp [rimW, hsum]
  | succ w ih =>
    intro h1 h2 h3
    have e1 := hsplit f x (w+1) y 1 w 1 rfl (x+w) rfl
    have e2 := ih (fun p hp hp' => h1 p hp (by omega)) (fun p hp hp' => h2 p hp (by omega))
      (fun p hp hp' => h3 p hp (by omega))
    have e3 := unit_sq f (x+w) y (h1 _ (by omega) (by omega)) (h3 _ (by omega) (by omega))
      (h3 _ (by omega) (by omega)) (h2 _ (by omega) (by omega))
    linarith

theorem rect_zero (f : Nat → Nat → Fin 3) (x w : Nat) : ∀ k y : Nat,
    (∀ p q, x ≤ p → p < x+w → y ≤ q → q ≤ y+k → f p q ≠ f (p+1) q) →
    (∀ p q, x ≤ p → p ≤ x+w → y ≤ q → q < y+k → f p q ≠ f p (q+1)) →
    rimW f x w y k = 0 := by
  intro k
  induction k with
  | zero =>
    intro y _ _
    simp [rimW, vsum]
  | succ k ih =>
    intro y h1 h2
    have e1 := vsplit f x w y (k+1) 1 k (by omega) (y+1) rfl
    have e2 := strip_zero f x y w (fun p hp hp' => h1 p y hp hp' le_rfl (by omega))
      (fun p hp hp' => h1 p (y+1) hp hp' (by omega) (by omega))
      (fun p hp hp' => h2 p y hp hp' le_rfl (by omega))
    have e3 := ih (y+1) (fun p q hp hp' hq hq' => h1 p q hp hp' (by omega) (by omega))
      (fun p q hp hp' hq hq' => h2 p q hp hp' (by omega) (by omega))
    linarith

theorem core_of {m h : Nat} (x y : Nat)
    (h1 : ∀ i j : Nat, i < m → j ≤ h → ¬(x = 40*i+30 ∧ 40*j+2 < y ∧ y < 40*j+18))
    (h2 : ∀ i j : Nat, i ≤ m → j < h → ¬(40*i+2 < x ∧ x < 40*i+18 ∧ y = 40*j+30)) :
    coreF m h x y := by
  intro e he hin
  obtain ⟨⟨i, j⟩, bb⟩ := e
  have hi := i.isLt
  have hj := j.isLt
  cases bb with
  | false =>
    simp [validF, lF, rF, aF, bF, cxF, cyF] at he hin
    exact h1 i.val j.val he (by omega) ⟨by omega, by omega, by omega⟩
  | true =>
    simp [validF, lF, rF, aF, bF, cxF, cyF] at he hin
    exact h2 i.val j.val (by omega) he ⟨by omega, by omega, by omega⟩

theorem core_h {m h : Nat} {x y : Nat} (hc : coreF m h x y) (i j : Nat) (hi : i < m) (hj : j ≤ h) :
    ¬(x = 40*i+30 ∧ 40*j+2 < y ∧ y < 40*j+18) := by
  rintro ⟨hx, hy1, hy2⟩
  have hi' : i < m+1 := by omega
  have hj' : j < h+1 := by omega
  apply hc ((⟨i, hi'⟩, ⟨j, hj'⟩), false) (by simp [validF, hi])
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lF, rF, aF, bF, cxF, cyF] <;> omega

theorem core_v {m h : Nat} {x y : Nat} (hc : coreF m h x y) (i j : Nat) (hi : i ≤ m) (hj : j < h) :
    ¬(40*i+2 < x ∧ x < 40*i+18 ∧ y = 40*j+30) := by
  rintro ⟨hx1, hx2, hy⟩
  have hi' : i < m+1 := by omega
  have hj' : j < h+1 := by omega
  apply hc ((⟨i, hi'⟩, ⟨j, hj'⟩), true) (by simp [validF, hj])
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lF, rF, aF, bF, cxF, cyF] <;> omega

theorem cen_h {m h : Nat} (i j x y : Nat) (hi : i < m) (hj : j ≤ h) (hx : x = 40*i+30)
    (hy : y = 40*j+10) : liveF m h x y := by
  have hi' : i < m+1 := by omega
  have hj' : j < h+1 := by omega
  refine Or.inr ⟨((⟨i, hi'⟩, ⟨j, hj'⟩), false), by simp [validF, hi], ?_, ?_⟩
  · simp [cxF] <;> omega
  · simp [cyF] <;> omega

theorem cen_v {m h : Nat} (i j x y : Nat) (hi : i ≤ m) (hj : j < h) (hx : x = 40*i+10)
    (hy : y = 40*j+30) : liveF m h x y := by
  have hi' : i < m+1 := by omega
  have hj' : j < h+1 := by omega
  refine Or.inr ⟨((⟨i, hi'⟩, ⟨j, hj'⟩), true), by simp [validF, hj], ?_, ?_⟩
  · simp [cxF] <;> omega
  · simp [cyF] <;> omega

theorem live_cases {m h x y : Nat} (hl : liveF m h x y) : coreF m h x y ∨
    (∃ i j : Nat, i < m ∧ j ≤ h ∧ x = 40*i+30 ∧ y = 40*j+10) ∨
    (∃ i j : Nat, i ≤ m ∧ j < h ∧ x = 40*i+10 ∧ y = 40*j+30) := by
  rcases hl with hc | ⟨⟨⟨i, j⟩, bb⟩, he, hx, hy⟩
  · exact Or.inl hc
  · have hi := i.isLt
    have hj := j.isLt
    cases bb with
    | false =>
      simp [validF, cxF, cyF] at he hx hy
      exact Or.inr (Or.inl ⟨i.val, j.val, he, by omega, by omega, by omega⟩)
    | true =>
      simp [validF, cxF, cyF] at he hx hy
      exact Or.inr (Or.inr ⟨i.val, j.val, by omega, he, by omega, by omega⟩)

theorem line40 (g : Nat → Fin 3) (n0 : Nat)
    (hg : ∀ t, t ≤ 40 → t ≠ 20 → (g t).val = (n0 + t) % 2)
    (h1 : g 19 ≠ g 20) (h2 : g 20 ≠ g 21) :
    ∑ t ∈ Finset.range 40, stp (g t) (g (t+1)) = 0 := by
  have st : ∀ t, t < 40 → t ≠ 19 → t ≠ 20 →
      stp (g t) (g (t+1)) = (((n0+t+1)%2 : Nat) : Int) - (((n0+t)%2 : Nat) : Int) := by
    intro t ht h19 h20
    apply stp_chk
    · exact hg t (by omega) h20
    · have := hg (t+1) (by omega) (by omega)
      omega
  have c1 : ∀ n, n ≤ 19 → ∑ t ∈ Finset.range n, stp (g t) (g (t+1)) =
      (((n0+n)%2 : Nat) : Int) - ((n0 % 2 : Nat) : Int) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), st n (by omega) (by omega) (by omega)]
      omega
  have e21 : g 21 = g 19 := by
    apply Fin.ext
    have a1 := hg 21 (by omega) (by omega)
    have a2 := hg 19 (by omega) (by omega)
    omega
  have c21 : ∑ t ∈ Finset.range (19+1+1), stp (g t) (g (t+1)) =
      (((n0+21)%2 : Nat) : Int) - ((n0 % 2 : Nat) : Int) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, c1 19 (le_refl _)]
    rw [show (19:Nat)+1+1 = 21 from rfl, show (19:Nat)+1 = 20 from rfl, e21]
    have := stp_pair (g 19) (g 20) h1
    omega
  have c2 : ∀ d, d ≤ 19 → ∑ t ∈ Finset.range (21+d), stp (g t) (g (t+1)) =
      (((n0+(21+d))%2 : Nat) : Int) - ((n0 % 2 : Nat) : Int) := by
    intro d
    induction d with
    | zero =>
      intro _
      show ∑ t ∈ Finset.range 21, stp (g t) (g (t+1)) =
        (((n0+21)%2 : Nat) : Int) - ((n0 % 2 : Nat) : Int)
      exact c21
    | succ d ih =>
      intro hd
      rw [show 21 + (d+1) = (21+d)+1 from rfl, Finset.sum_range_succ, ih (by omega),
        st (21+d) (by omega) (by omega) (by omega)]
      omega
  have := c2 19 (by omega)
  rw [show (21:Nat)+19 = 40 from rfl] at this
  rw [this]
  omega

theorem hline {m h : Nat} (f : Nat → Nat → Fin 3)
    (hP : ∀ x ≤ 40*m+20, ∀ y ≤ 40*h+20, liveF m h x y →
      (x < 40*m+20 → liveF m h (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < 40*h+20 → liveF m h x (y+1) → f x y ≠ f x (y+1)))
    (hS : ∀ v : VV m h, ∀ x ≤ 40*m+20, ∀ y ≤ 40*h+20, starF v x y → coreF m h x y →
      (f x y).val = (x+y) % 2)
    (i j : Nat) (hi : i < m) (hj : j ≤ h) : hsum f (40*i+10) (40*j+10) 40 = 0 := by
  have cp : ∀ t, t ≤ 40 → t ≠ 20 → coreF m h (40*i+10+t) (40*j+10) := by
    intro t ht h20
    apply core_of
    · intro i' j' _ _ hh
      omega
    · intro i' j' _ _ hh
      omega
  have hg : ∀ t, t ≤ 40 → t ≠ 20 →
      (f (40*i+10+t) (40*j+10)).val = (40*i+10+40*j+10 + t) % 2 := by
    intro t ht h20
    by_cases h19 : t ≤ 19
    · have hi' : i < m+1 := by omega
      have hj' : j < h+1 := by omega
      have := hS (⟨i, hi'⟩, ⟨j, hj'⟩) (40*i+10+t) (by omega) (40*j+10) (by omega)
        (Or.inr ⟨rfl, by show 40*i+10+t ≤ 40*i+10+19; omega,
          by show 40*i+10 ≤ 40*i+10+t+19; omega⟩) (cp t ht h20)
      omega
    · have hi' : i+1 < m+1 := by omega
      have hj' : j < h+1 := by omega
      have := hS (⟨i+1, hi'⟩, ⟨j, hj'⟩) (40*i+10+t) (by omega) (40*j+10) (by omega)
        (Or.inr ⟨rfl, by show 40*i+10+t ≤ 40*(i+1)+10+19; omega,
          by show 40*(i+1)+10 ≤ 40*i+10+t+19; omega⟩) (cp t ht h20)
      omega
  have l20 : liveF m h (40*i+10+19+1) (40*j+10) := cen_h i j _ _ hi hj (by omega) rfl
  have l20' : liveF m h (40*i+10+20) (40*j+10) := cen_h i j _ _ hi hj (by omega) rfl
  have l21 : liveF m h (40*i+10+20+1) (40*j+10) := by
    rw [show 40*i+10+20+1 = 40*i+10+21 by omega]
    exact Or.inl (cp 21 (by omega) (by omega))
  have p1 := (hP (40*i+10+19) (by omega) (40*j+10) (by omega)
    (Or.inl (cp 19 (by omega) (by omega)))).1 (by omega) l20
  rw [show 40*i+10+19+1 = 40*i+10+20 by omega] at p1
  have p2 := (hP (40*i+10+20) (by omega) (40*j+10) (by omega) l20').1 (by omega) l21
  rw [show 40*i+10+20+1 = 40*i+10+21 by omega] at p2
  exact line40 (fun t => f (40*i+10+t) (40*j+10)) (40*i+10+40*j+10) hg p1 p2

theorem vline {m h : Nat} (f : Nat → Nat → Fin 3)
    (hP : ∀ x ≤ 40*m+20, ∀ y ≤ 40*h+20, liveF m h x y →
      (x < 40*m+20 → liveF m h (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < 40*h+20 → liveF m h x (y+1) → f x y ≠ f x (y+1)))
    (hS : ∀ v : VV m h, ∀ x ≤ 40*m+20, ∀ y ≤ 40*h+20, starF v x y → coreF m h x y →
      (f x y).val = (x+y) % 2)
    (i j : Nat) (hi : i ≤ m) (hj : j < h) : vsum f (40*i+10) (40*j+10) 40 = 0 := by
  have cp : ∀ t, t ≤ 40 → t ≠ 20 → coreF m h (40*i+10) (40*j+10+t) := by
    intro t ht h20
    apply core_of
    · intro i' j' _ _ hh
      omega
    · intro i' j' _ _ hh
      omega
  have hg : ∀ t, t ≤ 40 → t ≠ 20 →
      (f (40*i+10) (40*j+10+t)).val = (40*i+10+40*j+10 + t) % 2 := by
    intro t ht h20
    by_cases h19 : t ≤ 19
    · have hi' : i < m+1 := by omega
      have hj' : j < h+1 := by omega
      have := hS (⟨i, hi'⟩, ⟨j, hj'⟩) (40*i+10) (by omega) (40*j+10+t) (by omega)
        (Or.inl ⟨rfl, by show 40*j+10+t ≤ 40*j+10+19; omega,
          by show 40*j+10 ≤ 40*j+10+t+19; omega⟩) (cp t ht h20)
      omega
    · have hi' : i < m+1 := by omega
      have hj' : j+1 < h+1 := by omega
      have := hS (⟨i, hi'⟩, ⟨j+1, hj'⟩) (40*i+10) (by omega) (40*j+10+t) (by omega)
        (Or.inl ⟨rfl, by show 40*j+10+t ≤ 40*(j+1)+10+19; omega,
          by show 40*(j+1)+10 ≤ 40*j+10+t+19; omega⟩) (cp t ht h20)
      omega
  have l20 : liveF m h (40*i+10) (40*j+10+19+1) := cen_v i j _ _ hi hj rfl (by omega)
  have l20' : liveF m h (40*i+10) (40*j+10+20) := cen_v i j _ _ hi hj rfl (by omega)
  have l21 : liveF m h (40*i+10) (40*j+10+20+1) := by
    rw [show 40*j+10+20+1 = 40*j+10+21 by omega]
    exact Or.inl (cp 21 (by omega) (by omega))
  have p1 := (hP (40*i+10) (by omega) (40*j+10+19) (by omega)
    (Or.inl (cp 19 (by omega) (by omega)))).2 (by omega) l20
  rw [show 40*j+10+19+1 = 40*j+10+20 by omega] at p1
  have p2 := (hP (40*i+10) (by omega) (40*j+10+20) (by omega) l20').2 (by omega) l21
  rw [show 40*j+10+20+1 = 40*j+10+21 by omega] at p2
  exact line40 (fun t => f (40*i+10) (40*j+10+t)) (40*i+10+40*j+10) hg p1 p2

def SH (f : Nat → Nat → Fin 3) (i j : Nat) : Int := rimW f (40*i+29) 2 (40*j+2) 8
def SV (f : Nat → Nat → Fin 3) (i j : Nat) : Int := rimW f (40*i+2) 8 (40*j+29) 2

theorem fullH_eq {m h : Nat} (f : Nat → Nat → Fin 3) (e : II m h) (he2 : e.2 = false) :
    rimF f (lF e) (rF e) (aF e) (bF e) = rimW f (40*e.1.1.val+29) 2 (40*e.1.2.val+2) 16 := by
  rw [rimF_eq f (lF e) (rF e) (aF e) (bF e) 2 16 (by simp [lF, rF, cxF, he2] <;> omega)
    (by simp [aF, bF, cyF, he2] <;> omega)]
  congr 1 <;> simp [lF, cxF, aF, cyF, he2] <;> omega

theorem fullV_eq {m h : Nat} (f : Nat → Nat → Fin 3) (e : II m h) (he2 : e.2 = true) :
    rimF f (lF e) (rF e) (aF e) (bF e) = rimW f (40*e.1.1.val+2) 16 (40*e.1.2.val+29) 2 := by
  rw [rimF_eq f (lF e) (rF e) (aF e) (bF e) 16 2 (by simp [lF, rF, cxF, he2] <;> omega)
    (by simp [aF, bF, cyF, he2] <;> omega)]
  congr 1 <;> simp [lF, cxF, aF, cyF, he2] <;> omega

theorem sH_eq {m h : Nat} (f : Nat → Nat → Fin 3) (e : II m h) (he2 : e.2 = false) :
    sF f e = SH f e.1.1.val e.1.2.val := by
  unfold sF
  rw [if_neg (by simp [he2])]
  rw [rimF_eq f (lF e) (rF e) (aF e) (cyF e) 2 8 (by simp [lF, rF, cxF, he2] <;> omega)
    (by simp [aF, cyF, he2] <;> omega)]
  unfold SH
  congr 1 <;> simp [lF, cxF, aF, cyF, he2] <;> omega

theorem sV_eq {m h : Nat} (f : Nat → Nat → Fin 3) (e : II m h) (he2 : e.2 = true) :
    sF f e = SV f e.1.1.val e.1.2.val := by
  unfold sF
  rw [if_pos he2]
  rw [rimF_eq f (lF e) (cxF e) (aF e) (bF e) 8 2 (by simp [lF, cxF, he2] <;> omega)
    (by simp [aF, bF, cyF, he2] <;> omega)]
  unfold SV
  congr 1 <;> simp [lF, cxF, aF, cyF, he2] <;> omega

theorem edgeH {m h : Nat} (f : Nat → Nat → Fin 3)
    (hR : ∀ e : II m h, validF e → rimF f (lF e) (rF e) (aF e) (bF e) = 0)
    (i j : Nat) (hi : i < m) (hj : j ≤ h) : rimW f (40*i+29) 2 (40*j+2) 16 = 0 := by
  have hi' : i < m+1 := by omega
  have hj' : j < h+1 := by omega
  have := hR ((⟨i, hi'⟩, ⟨j, hj'⟩), false) (by simp [validF, hi])
  rw [fullH_eq f ((⟨i, hi'⟩, ⟨j, hj'⟩), false) rfl] at this
  exact this

theorem edgeV {m h : Nat} (f : Nat → Nat → Fin 3)
    (hR : ∀ e : II m h, validF e → rimF f (lF e) (rF e) (aF e) (bF e) = 0)
    (i j : Nat) (hi : i ≤ m) (hj : j < h) : rimW f (40*i+2) 16 (40*j+29) 2 = 0 := by
  have hi' : i < m+1 := by omega
  have hj' : j < h+1 := by omega
  have := hR ((⟨i, hi'⟩, ⟨j, hj'⟩), true) (by simp [validF, hj])
  rw [fullV_eq f ((⟨i, hi'⟩, ⟨j, hj'⟩), true) rfl] at this
  exact this

theorem live_piece {m h : Nat} (f : Nat → Nat → Fin 3)
    (hP : ∀ x ≤ 40*m+20, ∀ y ≤ 40*h+20, liveF m h x y →
      (x < 40*m+20 → liveF m h (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < 40*h+20 → liveF m h x (y+1) → f x y ≠ f x (y+1)))
    (x w y k : Nat) (hbx : x + w ≤ 40*m+20) (hby : y + k ≤ 40*h+20)
    (hc : ∀ p q, x ≤ p → p ≤ x+w → y ≤ q → q ≤ y+k → coreF m h p q) : rimW f x w y k = 0 := by
  apply rect_zero f x w k y
  · intro p q h1 h2 h3 h4
    exact (hP p (by omega) q (by omega) (Or.inl (hc p q h1 (by omega) h3 h4))).1 (by omega)
      (Or.inl (hc (p+1) q (by omega) (by omega) h3 h4))
  · intro p q h1 h2 h3 h4
    exact (hP p (by omega) q (by omega) (Or.inl (hc p q h1 h2 h3 (by omega)))).2 (by omega)
      (Or.inl (hc p (q+1) h1 h2 (by omega) (by omega)))

theorem face {m h : Nat} (f : Nat → Nat → Fin 3)
    (hP : ∀ x ≤ 40*m+20, ∀ y ≤ 40*h+20, liveF m h x y →
      (x < 40*m+20 → liveF m h (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < 40*h+20 → liveF m h x (y+1) → f x y ≠ f x (y+1)))
    (hS : ∀ v : VV m h, ∀ x ≤ 40*m+20, ∀ y ≤ 40*h+20, starF v x y → coreF m h x y →
      (f x y).val = (x+y) % 2)
    (hR : ∀ e : II m h, validF e → rimF f (lF e) (rF e) (aF e) (bF e) = 0)
    (i j : Nat) (hi : i < m) (hj : j < h) :
    SH f i j - SH f i (j+1) = SV f (i+1) j - SV f i j := by
  have L1 := hline f hP hS i j hi (by omega)
  have L2 := hline f hP hS i (j+1) hi (by omega)
  have L3 := vline f hP hS i j (by omega) hj
  have L4 := vline f hP hS (i+1) j (by omega) hj
  have R : rimW f (40*i+10) 40 (40*j+10) 40 = 0 := by
    unfold rimW
    rw [show 40*i+10+40 = 40*(i+1)+10 by omega, show 40*j+10+40 = 40*(j+1)+10 by omega]
    linarith
  have E1 := vsplit f (40*i+10) 40 (40*j+10) 40 19 21 (by omega) (40*j+29) (by omega)
  have E2 := vsplit f (40*i+10) 40 (40*j+29) 21 2 19 (by omega) (40*j+31) (by omega)
  have E3 := hsplit f (40*i+10) 40 (40*j+10) 19 19 21 (by omega) (40*i+29) (by omega)
  have E4 := hsplit f (40*i+29) 21 (40*j+10) 19 2 19 (by omega) (40*i+31) (by omega)
  have E5 := vsplit f (40*i+29) 2 (40*j+10) 19 8 11 (by omega) (40*j+18) (by omega)
  have E6 := hsplit f (40*i+10) 40 (40*j+29) 2 8 32 (by omega) (40*i+18) (by omega)
  have E7 := hsplit f (40*i+18) 32 (40*j+29) 2 24 8 (by omega) (40*i+42) (by omega)
  have E8 := hsplit f (40*i+10) 40 (40*j+31) 19 19 21 (by omega) (40*i+29) (by omega)
  have E9 := hsplit f (40*i+29) 21 (40*j+31) 19 2 19 (by omega) (40*i+31) (by omega)
  have E10 := vsplit f (40*i+29) 2 (40*j+31) 19 11 8 (by omega) (40*j+42) (by omega)
  have Hb := edgeH f hR i j hi (by omega)
  have Hb2 := vsplit f (40*i+29) 2 (40*j+2) 16 8 8 (by omega) (40*j+10) (by omega)
  have Hl := edgeV f hR i j (by omega) hj
  have Hl2 := hsplit f (40*i+2) 16 (40*j+29) 2 8 8 (by omega) (40*i+10) (by omega)
  have S1 : SH f i j = rimW f (40*i+29) 2 (40*j+2) 8 := rfl
  have S2 : SV f i j = rimW f (40*i+2) 8 (40*j+29) 2 := rfl
  have S3 : SV f (i+1) j = rimW f (40*i+42) 8 (40*j+29) 2 := by
    unfold SV
    rw [show 40*(i+1)+2 = 40*i+42 by omega]
  have S4 : SH f i (j+1) = rimW f (40*i+29) 2 (40*j+42) 8 := by
    unfold SH
    rw [show 40*(j+1)+2 = 40*j+42 by omega]
  have P1 := live_piece f hP (40*i+10) 19 (40*j+10) 19 (by omega) (by omega)
    (fun p q h1 h2 h3 h4 => core_of p q (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have P3 := live_piece f hP (40*i+29) 2 (40*j+18) 11 (by omega) (by omega)
    (fun p q h1 h2 h3 h4 => core_of p q (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have P4 := live_piece f hP (40*i+31) 19 (40*j+10) 19 (by omega) (by omega)
    (fun p q h1 h2 h3 h4 => core_of p q (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have P6 := live_piece f hP (40*i+18) 24 (40*j+29) 2 (by omega) (by omega)
    (fun p q h1 h2 h3 h4 => core_of p q (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have P8 := live_piece f hP (40*i+10) 19 (40*j+31) 19 (by omega) (by omega)
    (fun p q h1 h2 h3 h4 => core_of p q (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have P9 := live_piece f hP (40*i+29) 2 (40*j+31) 11 (by omega) (by omega)
    (fun p q h1 h2 h3 h4 => core_of p q (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have P11 := live_piece f hP (40*i+31) 19 (40*j+31) 19 (by omega) (by omega)
    (fun p q h1 h2 h3 h4 => core_of p q (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  linarith

def kpot (f : Nat → Nat → Fin 3) (i j : Nat) : Int :=
  ∑ t ∈ Finset.range i, SH f t 0 - ∑ t ∈ Finset.range j, SV f i t

theorem kv (f : Nat → Nat → Fin 3) (i j : Nat) : kpot f i (j+1) = kpot f i j - SV f i j := by
  unfold kpot
  rw [Finset.sum_range_succ]
  ring

theorem kh {m h : Nat} (f : Nat → Nat → Fin 3)
    (hface : ∀ i j, i < m → j < h → SH f i j - SH f i (j+1) = SV f (i+1) j - SV f i j)
    (i : Nat) (hi : i < m) : ∀ j, j ≤ h → kpot f (i+1) j - kpot f i j = SH f i j := by
  intro j
  induction j with
  | zero =>
    intro _
    unfold kpot
    rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_zero]
    ring
  | succ j ih =>
    intro hj
    rw [kv, kv]
    have a1 := ih (by omega)
    have a2 := hface i j hi (by omega)
    linarith

theorem kdvd {m h : Nat} (f : Nat → Nat → Fin 3)
    (dH : ∀ i j, i < m → j ≤ h → (6:Int) ∣ SH f i j)
    (dV : ∀ i j, i ≤ m → j < h → (6:Int) ∣ SV f i j)
    (i j : Nat) (hi : i ≤ m) (hj : j ≤ h) : (6:Int) ∣ kpot f i j := by
  unfold kpot
  apply dvd_sub
  · apply Finset.dvd_sum
    intro t ht
    exact dH t 0 (by have := Finset.mem_range.mp ht; omega) (by omega)
  · apply Finset.dvd_sum
    intro t ht
    exact dV i t hi (by have := Finset.mem_range.mp ht; omega)

def lab {m h : Nat} (f : Nat → Nat → Fin 3) (v : VV m h) : Fin 3 :=
  ⟨((kpot f v.1.val v.2.val / 6) % 3).toNat, by omega⟩

theorem lab_val {m h : Nat} (f : Nat → Nat → Fin 3) (v : VV m h) :
    ((lab f v).val : Int) = (kpot f v.1.val v.2.val / 6) % 3 := by
  show ((((kpot f v.1.val v.2.val / 6) % 3).toNat : Nat) : Int) = _
  omega

theorem fwd {m h : Nat} (A D : II m h → Bool) (f : Nat → Nat → Fin 3)
    (hP : ∀ x ≤ 40*m+20, ∀ y ≤ 40*h+20, liveF m h x y →
      (x < 40*m+20 → liveF m h (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < 40*h+20 → liveF m h x (y+1) → f x y ≠ f x (y+1)))
    (hS : ∀ v : VV m h, ∀ x ≤ 40*m+20, ∀ y ≤ 40*h+20, starF v x y → coreF m h x y →
      (f x y).val = (x+y) % 2)
    (hE : ∀ e : II m h, validF e → rimF f (lF e) (rF e) (aF e) (bF e) = 0 ∧
        ((A e = true ∧ sF f e = 0) ∨ (D e = true ∧ ((sF f e).natAbs = 6 ∨ (sF f e).natAbs = 12)))) :
    ∃ c : VV m h → Fin 3, ∀ e : II m h, validF e → ∀ v : VV m h, adjF e v →
      (A e = true ∧ c e.1 = c v) ∨ (D e = true ∧ c e.1 ≠ c v) := by
  have hR : ∀ e : II m h, validF e → rimF f (lF e) (rF e) (aF e) (bF e) = 0 :=
    fun e he => (hE e he).1
  have hface : ∀ i j, i < m → j < h → SH f i j - SH f i (j+1) = SV f (i+1) j - SV f i j :=
    fun i j hi hj => face f hP hS hR i j hi hj
  have dH : ∀ i j, i < m → j ≤ h → (6:Int) ∣ SH f i j := by
    intro i j hi hj
    have hi' : i < m+1 := by omega
    have hj' : j < h+1 := by omega
    have h2 := (hE ((⟨i, hi'⟩, ⟨j, hj'⟩), false) (by simp [validF, hi])).2
    have hs : sF f ((⟨i, hi'⟩, ⟨j, hj'⟩), false) = SH f i j :=
      sH_eq f ((⟨i, hi'⟩, ⟨j, hj'⟩), false) rfl
    rw [hs] at h2
    rcases h2 with ⟨_, h0⟩ | ⟨_, h0⟩ <;> omega
  have dV : ∀ i j, i ≤ m → j < h → (6:Int) ∣ SV f i j := by
    intro i j hi hj
    have hi' : i < m+1 := by omega
    have hj' : j < h+1 := by omega
    have h2 := (hE ((⟨i, hi'⟩, ⟨j, hj'⟩), true) (by simp [validF, hj])).2
    have hs : sF f ((⟨i, hi'⟩, ⟨j, hj'⟩), true) = SV f i j :=
      sV_eq f ((⟨i, hi'⟩, ⟨j, hj'⟩), true) rfl
    rw [hs] at h2
    rcases h2 with ⟨_, h0⟩ | ⟨_, h0⟩ <;> omega
  refine ⟨lab f, ?_⟩
  intro e he v hv
  have ei := e.1.1.isLt
  have ej := e.1.2.isLt
  have L1 := lab_val f e.1
  have L2 := lab_val f v
  have h2 := (hE e he).2
  by_cases hb : e.2 = true
  · rw [sV_eq f e hb] at h2
    simp [validF, hb] at he
    simp [adjF, hb] at hv
    obtain ⟨hv1, hv2⟩ := hv
    rw [hv1, hv2] at L2
    have k1 := kv f e.1.1.val e.1.2.val
    have d1 := kdvd f dH dV e.1.1.val e.1.2.val (by omega) (by omega)
    have d2 := kdvd f dH dV e.1.1.val (e.1.2.val+1) (by omega) (by omega)
    rcases h2 with ⟨hA, h0⟩ | ⟨hD, h0⟩
    · left
      refine ⟨hA, Fin.ext ?_⟩
      omega
    · right
      refine ⟨hD, fun heq => ?_⟩
      have := congrArg Fin.val heq
      omega
  · have hb' : e.2 = false := by simpa using hb
    rw [sH_eq f e hb'] at h2
    simp [validF, hb'] at he
    simp [adjF, hb'] at hv
    obtain ⟨hv1, hv2⟩ := hv
    rw [hv1, hv2] at L2
    have k1 := kh f hface e.1.1.val he e.1.2.val (by omega)
    have d1 := kdvd f dH dV e.1.1.val e.1.2.val (by omega) (by omega)
    have d2 := kdvd f dH dV (e.1.1.val+1) e.1.2.val (by omega) (by omega)
    rcases h2 with ⟨hA, h0⟩ | ⟨hD, h0⟩
    · left
      refine ⟨hA, Fin.ext ?_⟩
      omega
    · right
      refine ⟨hD, fun heq => ?_⟩
      have := congrArg Fin.val heq
      omega

def ab (z : Int) : Int := max z (-z)
def gR (a b : Int) : Int := max 0 (21 - a) + max (ab b) (16 - ab b - 20 * max 0 (a - 19))
def sg (a b : Int) : Int := max 0 (12 - gR a b)
def kp (a b : Int) : Int := max 0 (max (ab a) (ab b) - 19)
def rho (a b : Int) : Int :=
  max (kp a b) (max (max (sg a b) (sg (-a) b)) (max (sg b a) (sg (-b) a)))
def adj4 (a b a' b' : Int) : Prop :=
  (a' = a+1 ∧ b' = b) ∨ (a' = a-1 ∧ b' = b) ∨ (a' = a ∧ b' = b+1) ∨ (a' = a ∧ b' = b-1)
def nsl (a b : Int) : Prop :=
  ¬(a = 20 ∧ -7 ≤ b ∧ b ≤ 7) ∧ ¬(a = -20 ∧ -7 ≤ b ∧ b ≤ 7) ∧
  ¬(b = 20 ∧ -7 ≤ a ∧ a ≤ 7) ∧ ¬(b = -20 ∧ -7 ≤ a ∧ a ≤ 7)

theorem gR_lip (a b a' b' : Int) (hd : adj4 a b a' b') (h1 : ¬(a = 20 ∧ -7 ≤ b ∧ b ≤ 7))
    (h2 : ¬(a' = 20 ∧ -7 ≤ b' ∧ b' ≤ 7)) : gR a' b' ≤ gR a b + 1 ∧ gR a b ≤ gR a' b' + 1 := by
  unfold adj4 at hd
  unfold gR ab
  omega

theorem sg_lip (a b a' b' : Int) (hd : adj4 a b a' b') (h1 : ¬(a = 20 ∧ -7 ≤ b ∧ b ≤ 7))
    (h2 : ¬(a' = 20 ∧ -7 ≤ b' ∧ b' ≤ 7)) : sg a' b' ≤ sg a b + 1 ∧ sg a b ≤ sg a' b' + 1 := by
  have := gR_lip a b a' b' hd h1 h2
  unfold sg
  omega

theorem kp_lip (a b a' b' : Int) (hd : adj4 a b a' b') :
    kp a' b' ≤ kp a b + 1 ∧ kp a b ≤ kp a' b' + 1 := by
  unfold adj4 at hd
  unfold kp ab
  omega

theorem adj_neg (a b a' b' : Int) (hd : adj4 a b a' b') : adj4 (-a) b (-a') b' := by
  unfold adj4 at hd ⊢
  omega

theorem adj_swap (a b a' b' : Int) (hd : adj4 a b a' b') : adj4 b a b' a' := by
  unfold adj4 at hd ⊢
  omega

theorem nsl1 (a b : Int) (hn : nsl a b) : ¬(a = 20 ∧ -7 ≤ b ∧ b ≤ 7) := by
  unfold nsl at hn
  exact hn.1

theorem nsl_neg (a b : Int) (hn : nsl a b) : nsl (-a) b := by
  unfold nsl at hn ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem nsl_swap (a b : Int) (hn : nsl a b) : nsl b a := by
  unfold nsl at hn ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem rho_lip (a b a' b' : Int) (hd : adj4 a b a' b') (hn : nsl a b) (hn' : nsl a' b') :
    rho a' b' ≤ rho a b + 1 ∧ rho a b ≤ rho a' b' + 1 := by
  have k := kp_lip a b a' b' hd
  have s1 := sg_lip a b a' b' hd (nsl1 a b hn) (nsl1 a' b' hn')
  have s2 := sg_lip (-a) b (-a') b' (adj_neg a b a' b' hd) (nsl1 _ _ (nsl_neg a b hn)) (nsl1 _ _ (nsl_neg a' b' hn'))
  have s3 := sg_lip b a b' a' (adj_swap a b a' b' hd) (nsl1 _ _ (nsl_swap a b hn)) (nsl1 _ _ (nsl_swap a' b' hn'))
  have s4 := sg_lip (-b) a (-b') a' (adj_neg b a b' a' (adj_swap a b a' b' hd))
    (nsl1 _ _ (nsl_neg b a (nsl_swap a b hn))) (nsl1 _ _ (nsl_neg b' a' (nsl_swap a' b' hn')))
  clear hn hn' hd
  unfold rho
  omega

theorem sg_zero (a b : Int) (h : (a = 0 ∧ -19 ≤ b ∧ b ≤ 19) ∨ (b = 0 ∧ -19 ≤ a ∧ a ≤ 19)) :
    sg a b = 0 := by
  unfold sg gR ab
  omega

theorem kp_zero (a b : Int) (h : (a = 0 ∧ -19 ≤ b ∧ b ≤ 19) ∨ (b = 0 ∧ -19 ≤ a ∧ a ≤ 19)) :
    kp a b = 0 := by
  unfold kp ab
  omega

theorem rho_zero (a b : Int) (h : (a = 0 ∧ -19 ≤ b ∧ b ≤ 19) ∨ (b = 0 ∧ -19 ≤ a ∧ a ≤ 19)) :
    rho a b = 0 := by
  have z1 := sg_zero a b h
  have z2 := sg_zero (-a) b (by omega)
  have z3 := sg_zero b a (by omega)
  have z4 := sg_zero (-b) a (by omega)
  have z5 := kp_zero a b h
  unfold rho
  omega

theorem sg_hit (a : Int) (h1 : 21 ≤ a) (h2 : a ≤ 30) : sg a 0 = 12 := by
  unfold sg gR ab
  omega

theorem rho_far (p q s t : Int) (hpq : p ≠ 0 ∨ q ≠ 0)
    (harm : (s = 0 ∧ -19 ≤ t ∧ t ≤ 19) ∨ (t = 0 ∧ -19 ≤ s ∧ s ≤ 19)) :
    12 ≤ rho (40*p+s) (40*q+t) := by
  by_cases hbig : 31 ≤ ab (40*p+s) ∨ 31 ≤ ab (40*q+t)
  · have h1 : 12 ≤ kp (40*p+s) (40*q+t) := by
      unfold kp
      omega
    unfold rho
    omega
  · unfold ab at hbig
    have hc : (21 ≤ 40*p+s ∧ 40*p+s ≤ 30 ∧ 40*q+t = 0) ∨
        (21 ≤ -(40*p+s) ∧ -(40*p+s) ≤ 30 ∧ 40*q+t = 0) ∨
        (21 ≤ 40*q+t ∧ 40*q+t ≤ 30 ∧ 40*p+s = 0) ∨
        (21 ≤ -(40*q+t) ∧ -(40*q+t) ≤ 30 ∧ 40*p+s = 0) := by omega
    rcases hc with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · have := sg_hit _ c1 c2
      rw [c3]
      unfold rho
      omega
    · have := sg_hit _ c1 c2
      rw [c3]
      unfold rho
      omega
    · have := sg_hit _ c1 c2
      rw [c3]
      unfold rho
      omega
    · have := sg_hit _ c1 c2
      rw [c3]
      unfold rho
      omega

def rx {m h : Nat} (w : VV m h) (x : Nat) : Int := (x : Int) - 40 * (w.1.val : Int) - 10
def ry {m h : Nat} (w : VV m h) (y : Nat) : Int := (y : Int) - 40 * (w.2.val : Int) - 10
def Fw {m h : Nat} (c : VV m h → Fin 3) (w : VV m h) (x y : Nat) : Int :=
  6 * ((c w).val : Int) + min 12 (rho (rx w x) (ry w y))
noncomputable def Phi {m h : Nat} (c : VV m h → Fin 3) (x y : Nat) : Int :=
  Finset.univ.inf' Finset.univ_nonempty (fun w => Fw c w x y)
noncomputable def Hh {m h : Nat} (c : VV m h → Fin 3) (x y : Nat) : Int :=
  Phi c x y + (((x : Int) + (y : Int) - Phi c x y) % 2)
def col (z : Int) : Fin 3 := ⟨(z % 3).toNat, by omega⟩
def isCen (m h : Nat) (x y : Nat) : Prop :=
  (∃ i j : Nat, i < m ∧ j ≤ h ∧ x = 40*i+30 ∧ y = 40*j+10) ∨
  (∃ i j : Nat, i ≤ m ∧ j < h ∧ x = 40*i+10 ∧ y = 40*j+30)
noncomputable def fB {m h : Nat} (c : VV m h → Fin 3) (x y : Nat) : Fin 3 := by
  classical
  exact if isCen m h x y then 2 else col (Hh c x y)

theorem Phi_le {m h : Nat} (c : VV m h → Fin 3) (w : VV m h) (x y : Nat) :
    Phi c x y ≤ Fw c w x y := by
  unfold Phi
  exact Finset.inf'_le _ (Finset.mem_univ w)

theorem le_Phi {m h : Nat} (c : VV m h → Fin 3) (x y : Nat) (z : Int)
    (hz : ∀ w, z ≤ Fw c w x y) : z ≤ Phi c x y := by
  unfold Phi
  exact Finset.le_inf' _ _ (fun w _ => hz w)

theorem fB_two {m h : Nat} (c : VV m h → Fin 3) (x y : Nat) (hc : isCen m h x y) :
    fB c x y = 2 := by
  unfold fB
  rw [if_pos hc]

theorem fB_ncen {m h : Nat} (c : VV m h → Fin 3) (x y : Nat) (hn : ¬ isCen m h x y) :
    fB c x y = col (Hh c x y) := by
  unfold fB
  rw [if_neg hn]

theorem core_ncen {m h : Nat} {x y : Nat} (hc : coreF m h x y) : ¬ isCen m h x y := by
  rintro (⟨i, j, hi, hj, hx, hy⟩ | ⟨i, j, hi, hj, hx, hy⟩)
  · exact core_h hc i j hi hj ⟨hx, by omega, by omega⟩
  · exact core_v hc i j hi hj ⟨by omega, by omega, hy⟩

theorem nsl_core {m h : Nat} (w : VV m h) (x y : Nat) (hx : x ≤ 40*m+20) (hy : y ≤ 40*h+20)
    (hc : coreF m h x y) : nsl (rx w x) (ry w y) := by
  have h1 := w.1.isLt
  have h2 := w.2.isLt
  unfold nsl rx ry
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨e1, e2, e3⟩
    exact core_h hc w.1.val w.2.val (by omega) (by omega) ⟨by omega, by omega, by omega⟩
  · rintro ⟨e1, e2, e3⟩
    exact core_h hc (w.1.val - 1) w.2.val (by omega) (by omega) ⟨by omega, by omega, by omega⟩
  · rintro ⟨e1, e2, e3⟩
    exact core_v hc w.1.val w.2.val (by omega) (by omega) ⟨by omega, by omega, by omega⟩
  · rintro ⟨e1, e2, e3⟩
    exact core_v hc w.1.val (w.2.val - 1) (by omega) (by omega) ⟨by omega, by omega, by omega⟩

theorem Fw_lip {m h : Nat} (c : VV m h → Fin 3) (w : VV m h) (x y x' y' : Nat)
    (hadj : (x' = x+1 ∧ y' = y) ∨ (x' = x ∧ y' = y+1))
    (hx : x ≤ 40*m+20) (hy : y ≤ 40*h+20) (hx' : x' ≤ 40*m+20) (hy' : y' ≤ 40*h+20)
    (hc : coreF m h x y) (hc' : coreF m h x' y') :
    Fw c w x' y' ≤ Fw c w x y + 1 ∧ Fw c w x y ≤ Fw c w x' y' + 1 := by
  have := rho_lip (rx w x) (ry w y) (rx w x') (ry w y') (by unfold adj4 rx ry; omega)
    (nsl_core w x y hx hy hc) (nsl_core w x' y' hx' hy' hc')
  unfold Fw
  omega

theorem Phi_lip {m h : Nat} (c : VV m h → Fin 3) (x y x' y' : Nat)
    (hadj : (x' = x+1 ∧ y' = y) ∨ (x' = x ∧ y' = y+1))
    (hx : x ≤ 40*m+20) (hy : y ≤ 40*h+20) (hx' : x' ≤ 40*m+20) (hy' : y' ≤ 40*h+20)
    (hc : coreF m h x y) (hc' : coreF m h x' y') :
    Phi c x' y' ≤ Phi c x y + 1 ∧ Phi c x y ≤ Phi c x' y' + 1 := by
  have F := fun w => Fw_lip c w x y x' y' hadj hx hy hx' hy' hc hc'
  constructor
  · have : Phi c x' y' - 1 ≤ Phi c x y := le_Phi c x y _ (fun w => by
      have a1 := Phi_le c w x' y'
      have a2 := (F w).1
      linarith)
    linarith
  · have : Phi c x y - 1 ≤ Phi c x' y' := le_Phi c x' y' _ (fun w => by
      have a1 := Phi_le c w x y
      have a2 := (F w).2
      linarith)
    linarith

theorem H_adj {m h : Nat} (c : VV m h → Fin 3) (x y x' y' : Nat)
    (hadj : (x' = x+1 ∧ y' = y) ∨ (x' = x ∧ y' = y+1))
    (hx : x ≤ 40*m+20) (hy : y ≤ 40*h+20) (hx' : x' ≤ 40*m+20) (hy' : y' ≤ 40*h+20)
    (hc : coreF m h x y) (hc' : coreF m h x' y') :
    Hh c x' y' - Hh c x y = 1 ∨ Hh c x' y' - Hh c x y = -1 := by
  have := Phi_lip c x y x' y' hadj hx hy hx' hy' hc hc'
  unfold Hh
  omega

theorem col_stp (z z' : Int) (hz : z' - z = 1 ∨ z' - z = -1) : stp (col z) (col z') = z' - z := by
  show (if ((z % 3).toNat + 1) % 3 = (z' % 3).toNat then (1 : Int) else -1) = z' - z
  split_ifs with hh <;> omega

theorem col_ne (z z' : Int) (hz : z' - z = 1 ∨ z' - z = -1) : col z ≠ col z' := by
  intro heq
  have : (z % 3).toNat = (z' % 3).toNat := congrArg Fin.val heq
  omega

theorem Phi_star {m h : Nat} (c : VV m h → Fin 3) (v : VV m h) (x y : Nat) (hst : starF v x y) :
    Phi c x y = 6 * ((c v).val : Int) := by
  have hz : rho (rx v x) (ry v y) = 0 := by
    apply rho_zero
    unfold starF at hst
    unfold rx ry
    omega
  apply le_antisymm
  · have a1 := Phi_le c v x y
    unfold Fw at a1
    rw [hz] at a1
    omega
  · apply le_Phi
    intro w
    by_cases hw : w = v
    · rw [hw]
      unfold Fw
      rw [hz]
      omega
    · have e1 : rx w x = 40*((v.1.val : Int) - (w.1.val : Int)) + rx v x := by
        unfold rx
        ring
      have e2 : ry w y = 40*((v.2.val : Int) - (w.2.val : Int)) + ry v y := by
        unfold ry
        ring
      have hpq : (v.1.val : Int) - (w.1.val : Int) ≠ 0 ∨ (v.2.val : Int) - (w.2.val : Int) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        apply hw
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hfar := rho_far _ _ (rx v x) (ry v y) hpq (by unfold starF at hst; unfold rx ry; omega)
      rw [← e1, ← e2] at hfar
      unfold Fw
      have := (c v).isLt
      omega

theorem Hh_star {m h : Nat} (c : VV m h → Fin 3) (v : VV m h) (x y : Nat) (hst : starF v x y) :
    Hh c x y = 6 * ((c v).val : Int) + (((x+y) % 2 : Nat) : Int) := by
  unfold Hh
  rw [Phi_star c v x y hst]
  omega

theorem fB_star {m h : Nat} (c : VV m h → Fin 3) (v : VV m h) (x y : Nat) (hst : starF v x y)
    (hc : coreF m h x y) : (fB c x y).val = (x+y) % 2 := by
  rw [fB_ncen c x y (core_ncen hc)]
  show ((Hh c x y) % 3).toNat = (x+y) % 2
  rw [Hh_star c v x y hst]
  omega

theorem ne2 : ∀ p : Fin 3, p.val ≤ 1 → p ≠ 2 := by decide
theorem two_step : ∀ p : Fin 3, p.val ≤ 1 → stp p 2 + stp 2 p = 0 := by decide

theorem starval {m h : Nat} (c : VV m h → Fin 3) (i j : Nat) (hi : i ≤ m) (hj : j ≤ h) (x y : Nat)
    (hst : (x = 40*i+10 ∧ y ≤ 40*j+10+19 ∧ 40*j+10 ≤ y+19) ∨
      (y = 40*j+10 ∧ x ≤ 40*i+10+19 ∧ 40*i+10 ≤ x+19))
    (hc : coreF m h x y) : (fB c x y).val ≤ 1 := by
  have hi' : i < m+1 := by omega
  have hj' : j < h+1 := by omega
  have := fB_star c (⟨i, hi'⟩, ⟨j, hj'⟩) x y hst hc
  omega

theorem propB {m h : Nat} (c : VV m h → Fin 3) (x y x' y' : Nat)
    (hadj : (x' = x+1 ∧ y' = y) ∨ (x' = x ∧ y' = y+1))
    (hx : x' ≤ 40*m+20) (hy : y' ≤ 40*h+20) (hl : liveF m h x y) (hl' : liveF m h x' y') :
    fB c x y ≠ fB c x' y' := by
  rcases live_cases hl with hc | ⟨i, j, hi, hj, hx1, hy1⟩ | ⟨i, j, hi, hj, hx1, hy1⟩ <;>
  rcases live_cases hl' with hc' | ⟨i', j', hi', hj', hx2, hy2⟩ | ⟨i', j', hi', hj', hx2, hy2⟩
  · rw [fB_ncen c x y (core_ncen hc), fB_ncen c x' y' (core_ncen hc')]
    exact col_ne _ _ (H_adj c x y x' y' hadj (by omega) (by omega) hx hy hc hc')
  · rw [fB_two c x' y' (Or.inl ⟨i', j', hi', hj', hx2, hy2⟩)]
    rcases hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ne2 _ (starval c i' j' (by omega) hj' x y (Or.inr ⟨by omega, by omega, by omega⟩) hc)
    · exact (core_h hc i' j' hi' hj' ⟨by omega, by omega, by omega⟩).elim
  · rw [fB_two c x' y' (Or.inr ⟨i', j', hi', hj', hx2, hy2⟩)]
    rcases hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact (core_v hc i' j' hi' hj' ⟨by omega, by omega, by omega⟩).elim
    · exact ne2 _ (starval c i' j' hi' (by omega) x y (Or.inl ⟨by omega, by omega, by omega⟩) hc)
  · rw [fB_two c x y (Or.inl ⟨i, j, hi, hj, hx1, hy1⟩)]
    rcases hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact fun heq => ne2 _ (starval c (i+1) j (by omega) hj x' y'
        (Or.inr ⟨by omega, by omega, by omega⟩) hc') heq.symm
    · exact (core_h hc' i j hi hj ⟨by omega, by omega, by omega⟩).elim
  · exfalso
    omega
  · exfalso
    omega
  · rw [fB_two c x y (Or.inr ⟨i, j, hi, hj, hx1, hy1⟩)]
    rcases hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact (core_v hc' i j hi hj ⟨by omega, by omega, by omega⟩).elim
    · exact fun heq => ne2 _ (starval c i (j+1) hi (by omega) x' y'
        (Or.inl ⟨by omega, by omega, by omega⟩) hc') heq.symm
  · exfalso
    omega
  · exfalso
    omega

theorem hsum_two (f : Nat → Nat → Fin 3) (x y : Nat) :
    hsum f x y 2 = stp (f x y) (f (x+1) y) + stp (f (x+1) y) (f (x+1+1) y) := by
  unfold hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]

theorem vsum_two (f : Nat → Nat → Fin 3) (x y : Nat) :
    vsum f x y 2 = stp (f x y) (f x (y+1)) + stp (f x (y+1)) (f x (y+1+1)) := by
  unfold vsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]

theorem hsum_tel {m h : Nat} (c : VV m h → Fin 3) (x y : Nat) (hy : y ≤ 40*h+20) :
    ∀ n, x + n ≤ 40*m+20 → (∀ t, t ≤ n → coreF m h (x+t) y) →
    hsum (fB c) x y n = Hh c (x+n) y - Hh c x y := by
  intro n
  induction n with
  | zero =>
    intro _ _
    simp [hsum]
  | succ n ih =>
    intro hb hc
    have hc1 : coreF m h (x+n) y := hc n (by omega)
    have hc2 : coreF m h (x+n+1) y := hc (n+1) (by omega)
    have ih' := ih (by omega) (fun t ht => hc t (by omega))
    have ha := H_adj c (x+n) y (x+n+1) y (Or.inl ⟨rfl, rfl⟩) (by omega) hy (by omega) hy hc1 hc2
    unfold hsum at ih' ⊢
    rw [Finset.sum_range_succ, ih', fB_ncen c _ _ (core_ncen hc1), fB_ncen c _ _ (core_ncen hc2),
      col_stp _ _ ha]
    rw [show x + (n+1) = x+n+1 by omega]
    ring

theorem vsum_tel {m h : Nat} (c : VV m h → Fin 3) (x y : Nat) (hx : x ≤ 40*m+20) :
    ∀ n, y + n ≤ 40*h+20 → (∀ t, t ≤ n → coreF m h x (y+t)) →
    vsum (fB c) x y n = Hh c x (y+n) - Hh c x y := by
  intro n
  induction n with
  | zero =>
    intro _ _
    simp [vsum]
  | succ n ih =>
    intro hb hc
    have hc1 : coreF m h x (y+n) := hc n (by omega)
    have hc2 : coreF m h x (y+n+1) := hc (n+1) (by omega)
    have ih' := ih (by omega) (fun t ht => hc t (by omega))
    have ha := H_adj c x (y+n) x (y+n+1) (Or.inr ⟨rfl, rfl⟩) hx (by omega) hx (by omega) hc1 hc2
    unfold vsum at ih' ⊢
    rw [Finset.sum_range_succ, ih', fB_ncen c _ _ (core_ncen hc1), fB_ncen c _ _ (core_ncen hc2),
      col_stp _ _ ha]
    rw [show y + (n+1) = y+n+1 by omega]
    ring

theorem backH {m h : Nat} (c : VV m h → Fin 3) (i j : Nat) (hi : i < m) (hj : j ≤ h)
    (u v : VV m h) (hu1 : u.1.val = i) (hu2 : u.2.val = j) (hv1 : v.1.val = i+1)
    (hv2 : v.2.val = j) :
    rimW (fB c) (40*i+29) 2 (40*j+2) 16 = 0 ∧
    SH (fB c) i j = 6*((c v).val : Int) - 6*((c u).val : Int) := by
  have T1 := hsum_tel c (40*i+29) (40*j+2) (by omega) 2 (by omega)
    (fun t ht => core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have T2 := vsum_tel c (40*i+29+2) (40*j+2) (by omega) 16 (by omega)
    (fun t ht => core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have T3 := hsum_tel c (40*i+29) (40*j+2+16) (by omega) 2 (by omega)
    (fun t ht => core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have T4 := vsum_tel c (40*i+29) (40*j+2) (by omega) 16 (by omega)
    (fun t ht => core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have T5 := vsum_tel c (40*i+29+2) (40*j+2) (by omega) 8 (by omega)
    (fun t ht => core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have T6 := vsum_tel c (40*i+29) (40*j+2) (by omega) 8 (by omega)
    (fun t ht => core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have cu : coreF m h (40*i+29) (40*j+2+8) :=
    core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega)
  have cv : coreF m h (40*i+29+1+1) (40*j+2+8) :=
    core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega)
  have su : starF u (40*i+29) (40*j+2+8) := Or.inr ⟨by omega, by omega, by omega⟩
  have sv : starF v (40*i+29+1+1) (40*j+2+8) := Or.inr ⟨by omega, by omega, by omega⟩
  have sv' : starF v (40*i+29+2) (40*j+2+8) := Or.inr ⟨by omega, by omega, by omega⟩
  have f1 := fB_star c u _ _ su cu
  have f2 := fB_star c v _ _ sv cv
  have f3 : fB c (40*i+29+1) (40*j+2+8) = 2 := fB_two c _ _ (Or.inl ⟨i, j, hi, hj, by omega, by omega⟩)
  have f4 : fB c (40*i+29+1+1) (40*j+2+8) = fB c (40*i+29) (40*j+2+8) := by
    apply Fin.ext
    omega
  have top : hsum (fB c) (40*i+29) (40*j+2+8) 2 = 0 := by
    rw [hsum_two, f3, f4]
    exact two_step _ (by omega)
  have H1 := Hh_star c u _ _ su
  have H2 := Hh_star c v _ _ sv'
  constructor
  · unfold rimW
    linarith
  · unfold SH rimW
    omega

theorem backV {m h : Nat} (c : VV m h → Fin 3) (i j : Nat) (hi : i ≤ m) (hj : j < h)
    (u v : VV m h) (hu1 : u.1.val = i) (hu2 : u.2.val = j) (hv1 : v.1.val = i)
    (hv2 : v.2.val = j+1) :
    rimW (fB c) (40*i+2) 16 (40*j+29) 2 = 0 ∧
    SV (fB c) i j = 6*((c u).val : Int) - 6*((c v).val : Int) := by
  have T1 := hsum_tel c (40*i+2) (40*j+29) (by omega) 16 (by omega)
    (fun t ht => core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have T2 := vsum_tel c (40*i+2+16) (40*j+29) (by omega) 2 (by omega)
    (fun t ht => core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have T3 := hsum_tel c (40*i+2) (40*j+29+2) (by omega) 16 (by omega)
    (fun t ht => core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have T4 := vsum_tel c (40*i+2) (40*j+29) (by omega) 2 (by omega)
    (fun t ht => core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have T5 := hsum_tel c (40*i+2) (40*j+29) (by omega) 8 (by omega)
    (fun t ht => core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have T6 := hsum_tel c (40*i+2) (40*j+29+2) (by omega) 8 (by omega)
    (fun t ht => core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega))
  have cu : coreF m h (40*i+2+8) (40*j+29) :=
    core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega)
  have cv : coreF m h (40*i+2+8) (40*j+29+1+1) :=
    core_of _ _ (fun i' j' _ _ hh => by omega) (fun i' j' _ _ hh => by omega)
  have su : starF u (40*i+2+8) (40*j+29) := Or.inl ⟨by omega, by omega, by omega⟩
  have sv : starF v (40*i+2+8) (40*j+29+1+1) := Or.inl ⟨by omega, by omega, by omega⟩
  have sv' : starF v (40*i+2+8) (40*j+29+2) := Or.inl ⟨by omega, by omega, by omega⟩
  have f1 := fB_star c u _ _ su cu
  have f2 := fB_star c v _ _ sv cv
  have f3 : fB c (40*i+2+8) (40*j+29+1) = 2 :=
    fB_two c _ _ (Or.inr ⟨i, j, hi, hj, by omega, by omega⟩)
  have f4 : fB c (40*i+2+8) (40*j+29+1+1) = fB c (40*i+2+8) (40*j+29) := by
    apply Fin.ext
    omega
  have side : vsum (fB c) (40*i+2+8) (40*j+29) 2 = 0 := by
    rw [vsum_two, f3, f4]
    exact two_step _ (by omega)
  have H1 := Hh_star c u _ _ su
  have H2 := Hh_star c v _ _ sv'
  constructor
  · unfold rimW
    linarith
  · unfold SV rimW
    omega

theorem bwd {m h : Nat} (A D : II m h → Bool) (c : VV m h → Fin 3)
    (hC : ∀ e : II m h, validF e → ∀ v : VV m h, adjF e v →
      (A e = true ∧ c e.1 = c v) ∨ (D e = true ∧ c e.1 ≠ c v)) :
    ∃ f : Nat → Nat → Fin 3,
      (∀ x ≤ 40*m+20, ∀ y ≤ 40*h+20, liveF m h x y →
        (x < 40*m+20 → liveF m h (x+1) y → f x y ≠ f (x+1) y) ∧
        (y < 40*h+20 → liveF m h x (y+1) → f x y ≠ f x (y+1))) ∧
      (∀ v : VV m h, ∀ x ≤ 40*m+20, ∀ y ≤ 40*h+20, starF v x y → coreF m h x y →
        (f x y).val = (x+y) % 2) ∧
      ∀ e : II m h, validF e → rimF f (lF e) (rF e) (aF e) (bF e) = 0 ∧
        ((A e = true ∧ sF f e = 0) ∨
          (D e = true ∧ ((sF f e).natAbs = 6 ∨ (sF f e).natAbs = 12))) := by
  refine ⟨fB c, ?_, ?_, ?_⟩
  · intro x hx y hy hl
    constructor
    · intro hx' hl'
      exact propB c x y (x+1) y (Or.inl ⟨rfl, rfl⟩) (by omega) hy hl hl'
    · intro hy' hl'
      exact propB c x y x (y+1) (Or.inr ⟨rfl, rfl⟩) hx (by omega) hl hl'
  · intro v x _ y _ hst hc
    exact fB_star c v x y hst hc
  · intro e he
    have ei := e.1.1.isLt
    have ej := e.1.2.isLt
    have he0 := he
    by_cases hb : e.2 = true
    · simp [validF, hb] at he
      have hv' : e.1.2.val + 1 < h+1 := by omega
      have hadj : adjF e (e.1.1, ⟨e.1.2.val+1, hv'⟩) := by
        unfold adjF
        rw [if_pos hb]
        exact ⟨rfl, rfl⟩
      have B := backV c e.1.1.val e.1.2.val (by omega) he e.1 (e.1.1, ⟨e.1.2.val+1, hv'⟩)
        rfl rfl rfl rfl
      have hc := hC e he0 _ hadj
      refine ⟨?_, ?_⟩
      · rw [fullV_eq _ e hb]
        exact B.1
      · rw [sV_eq _ e hb, B.2]
        have l1 := (c e.1).isLt
        have l2 := (c (e.1.1, ⟨e.1.2.val+1, hv'⟩)).isLt
        rcases hc with ⟨hA, heq⟩ | ⟨hD, hne⟩
        · left
          refine ⟨hA, ?_⟩
          have := congrArg Fin.val heq
          omega
        · right
          refine ⟨hD, ?_⟩
          have : (c e.1).val ≠ (c (e.1.1, ⟨e.1.2.val+1, hv'⟩)).val := fun h' => hne (Fin.ext h')
          omega
    · have hb' : e.2 = false := by simpa using hb
      simp [validF, hb'] at he
      have hv' : e.1.1.val + 1 < m+1 := by omega
      have hadj : adjF e (⟨e.1.1.val+1, hv'⟩, e.1.2) := by
        unfold adjF
        rw [if_neg hb]
        exact ⟨rfl, rfl⟩
      have B := backH c e.1.1.val e.1.2.val he (by omega) e.1 (⟨e.1.1.val+1, hv'⟩, e.1.2)
        rfl rfl rfl rfl
      have hc := hC e he0 _ hadj
      refine ⟨?_, ?_⟩
      · rw [fullH_eq _ e hb']
        exact B.1
      · rw [sH_eq _ e hb', B.2]
        have l1 := (c e.1).isLt
        have l2 := (c (⟨e.1.1.val+1, hv'⟩, e.1.2)).isLt
        rcases hc with ⟨hA, heq⟩ | ⟨hD, hne⟩
        · left
          refine ⟨hA, ?_⟩
          have := congrArg Fin.val heq
          omega
        · right
          refine ⟨hD, ?_⟩
          have : (c e.1).val ≠ (c (⟨e.1.1.val+1, hv'⟩, e.1.2)).val := fun h' => hne (Fin.ext h')
          omega

theorem main (m h : Nat) (A D : II m h → Bool) :
    (∃ c : VV m h → Fin 3, ∀ e : II m h, validF e → ∀ v : VV m h, adjF e v →
      (A e = true ∧ c e.1 = c v) ∨ (D e = true ∧ c e.1 ≠ c v)) ↔
    ∃ f : Nat → Nat → Fin 3,
      (∀ x ≤ 40*m+20, ∀ y ≤ 40*h+20, liveF m h x y →
        (x < 40*m+20 → liveF m h (x+1) y → f x y ≠ f (x+1) y) ∧
        (y < 40*h+20 → liveF m h x (y+1) → f x y ≠ f x (y+1))) ∧
      (∀ v : VV m h, ∀ x ≤ 40*m+20, ∀ y ≤ 40*h+20, starF v x y → coreF m h x y →
        (f x y).val = (x+y) % 2) ∧
      ∀ e : II m h, validF e → rimF f (lF e) (rF e) (aF e) (bF e) = 0 ∧
        ((A e = true ∧ sF f e = 0) ∨
          (D e = true ∧ ((sF f e).natAbs = 6 ∨ (sF f e).natAbs = 12))) := by
  constructor
  · rintro ⟨c, hC⟩
    exact bwd A D c hC
  · rintro ⟨f, hP, hS, hE⟩
    exact fwd A D f hP hS hE

end PEqualNP.Outside.L_lib_2615_aux

namespace PEqualNP.Outside.L_lib_2615

abbrev rel (k : Nat) (p q : Fin 3) : Prop := (k = 1 → p = q) ∧ (k = 2 → p ≠ q)

def labHT : List (List Nat) := [[0, 0, 1, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 2, 0, 2, 0, 2, 0, 3, 0],
  [1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 2, 1, 0, 1, 2, 0, 1, 0],
  [1, 0, 1, 2, 1, 0, 1, 0, 1, 0],
  [1, 0, 2, 1, 0, 1, 2, 0, 1, 0],
  [1, 0, 1, 2, 1, 0, 1, 0, 1, 0],
  [0, 0, 2, 0, 2, 0, 2, 0, 0, 0],
  [0, 0, 1, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def labVT : List (List Nat) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 1, 1, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 2, 1, 2, 1, 0, 1, 2, 1, 0],
  [0, 0, 2, 2, 0, 2, 0, 0, 0, 0],
  [1, 2, 1, 2, 1, 2, 1, 2, 1, 0],
  [0, 0, 2, 2, 0, 2, 0, 0, 0, 0],
  [1, 2, 1, 0, 1, 2, 1, 2, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 1, 1, 1, 0, 0, 0]]

def labH (x y : Nat) : Nat := (labHT.getD x []).getD y 0

def labV (x y : Nat) : Nat := (labVT.getD x []).getD y 0

def extT : List (List (List (Fin 3))) := [[[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 1, 0, 1, 0, 0, 0], [0, 0, 2, 2, 1, 1, 1, 1, 0, 0], [0, 0, 1, 2, 0, 1, 2, 0, 0, 0], [0, 0, 1, 1, 0, 0, 2, 2, 0, 0], [0, 0, 2, 1, 2, 0, 1, 0, 0, 0], [0, 0, 2, 2, 2, 2, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 2, 0, 1, 0, 2, 0, 1, 0], [1, 1, 2, 2, 1, 1, 2, 2, 1, 1], [1, 0, 0, 2, 1, 1, 0, 0, 1, 0], [1, 1, 0, 0, 1, 1, 0, 0, 1, 1], [1, 0, 2, 0, 1, 1, 2, 0, 1, 0], [1, 1, 2, 2, 1, 1, 2, 2, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 1, 0, 2, 0, 1, 0, 2, 0], [2, 2, 1, 1, 2, 2, 1, 1, 2, 2], [2, 0, 0, 1, 2, 2, 0, 0, 2, 0], [2, 2, 0, 0, 2, 2, 0, 0, 2, 2], [2, 0, 1, 0, 2, 2, 1, 0, 2, 0], [2, 2, 1, 1, 2, 2, 1, 1, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 1, 0], [0, 0, 2, 0, 0, 0, 2, 0, 0, 0], [0, 0, 2, 2, 0, 0, 2, 2, 0, 0], [0, 0, 1, 2, 0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0, 1, 1, 0, 0], [0, 0, 2, 1, 0, 0, 2, 0, 0, 0], [0, 0, 2, 2, 0, 0, 2, 2, 0, 0], [0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 0, 0]],
  [[0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 1, 0], [1, 0, 0, 0, 2, 0, 2, 0, 1, 0], [1, 1, 0, 0, 2, 2, 2, 2, 1, 1], [1, 0, 2, 0, 1, 2, 0, 0, 1, 0], [1, 1, 2, 2, 1, 1, 0, 0, 1, 1], [1, 0, 0, 2, 0, 1, 2, 0, 1, 0], [1, 1, 0, 0, 0, 0, 2, 2, 1, 1], [0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 0, 0]],
  [[0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 1, 0], [2, 0, 0, 0, 2, 0, 0, 0, 2, 0], [2, 2, 0, 0, 2, 2, 0, 0, 2, 2], [2, 0, 1, 0, 2, 2, 1, 0, 2, 0], [2, 2, 1, 1, 2, 2, 1, 1, 2, 2], [2, 0, 0, 1, 2, 2, 0, 0, 2, 0], [2, 2, 0, 0, 2, 2, 0, 0, 2, 2], [0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 1, 0, 0]],
  [[0, 0, 2, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 2, 2, 2, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0, 1, 1, 0, 0], [0, 0, 2, 1, 0, 0, 2, 0, 0, 0], [0, 0, 2, 2, 0, 0, 2, 2, 0, 0], [0, 0, 1, 2, 0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0, 1, 1, 0, 0], [0, 0, 2, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 2, 2, 0, 0]],
  [[0, 0, 2, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 2, 2, 2, 0], [1, 0, 0, 0, 1, 0, 0, 0, 1, 0], [1, 1, 0, 0, 1, 1, 0, 0, 1, 1], [1, 0, 2, 0, 1, 1, 2, 0, 1, 0], [1, 1, 2, 2, 1, 1, 2, 2, 1, 1], [1, 0, 0, 2, 1, 1, 0, 0, 1, 0], [1, 1, 0, 0, 1, 1, 0, 0, 1, 1], [0, 0, 2, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 2, 2, 0, 0]],
  [[0, 0, 2, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 2, 2, 2, 0], [2, 0, 0, 0, 1, 0, 1, 0, 2, 0], [2, 2, 0, 0, 1, 1, 1, 1, 2, 2], [2, 0, 1, 0, 2, 1, 0, 0, 2, 0], [2, 2, 1, 1, 2, 2, 0, 0, 2, 2], [2, 0, 0, 1, 0, 2, 1, 0, 2, 0], [2, 2, 0, 0, 0, 0, 1, 1, 2, 2], [0, 0, 2, 0, 2, 0, 2, 0, 0, 0], [0, 0, 2, 2, 2, 2, 2, 2, 0, 0]]]

def ext (a b : Fin 3) (x y : Nat) : Fin 3 := ((extT.getD (3*a.val+b.val) []).getD x []).getD y 0

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem absL : ∀ z12 : Fin 3,
    ∀ z9 : Fin 3,
    ∀ z0 : Fin 3,
    z9 ≠ z0 →
    z12 ≠ z0 →
    ∀ z1 : Fin 3,
    z0 ≠ z1 →
    z12 ≠ z1 →
    ∀ z3 : Fin 3,
    z0 ≠ z3 →
    z9 ≠ z3 →
    ∀ z4 : Fin 3,
    z0 ≠ z4 →
    z3 ≠ z4 →
    ∀ z2 : Fin 3,
    z12 ≠ z2 →
    ∀ z5 : Fin 3,
    z1 ≠ z5 →
    z2 ≠ z5 →
    z4 ≠ z5 →
    ∀ z6 : Fin 3,
    z3 ≠ z6 →
    z9 ≠ z6 →
    ∀ z7 : Fin 3,
    z3 ≠ z7 →
    ∀ z8 : Fin 3,
    z4 ≠ z8 →
    z5 ≠ z8 →
    z7 ≠ z8 →
    ∀ z10 : Fin 3,
    z6 ≠ z10 →
    z7 ≠ z10 →
    z8 ≠ z10 →
    ∀ z11 : Fin 3,
    z2 ≠ z11 →
    z5 ≠ z11 →
    z8 ≠ z11 →
    z11 = z9 ∧ z12 = z10 := by
  decide

theorem gad (g : Nat → Nat → Fin 3)
    (hH : ∀ x, x < 9 → ∀ y, y < 10 → rel (labH x y) (g x y) (g (x+1) y))
    (hV : ∀ x, x < 10 → ∀ y, y < 9 → rel (labV x y) (g x y) (g x (y+1))) :
    g 0 4 = g 9 4 ∧ g 5 0 = g 5 9 ∧ g 1 8 = g 0 4 ∧ g 2 8 = g 5 9 := by
  have r2_2 : g 2 2 = g 2 2 := rfl
  have r3_2 : g 3 2 = g 2 2 := ((hH 2 (by decide) 2 (by decide)).1 (by decide)).symm.trans r2_2
  have r3_3 : g 3 3 = g 2 2 := ((hV 3 (by decide) 2 (by decide)).1 (by decide)).symm.trans r3_2
  have r4_3 : g 4 3 = g 2 2 := ((hH 3 (by decide) 3 (by decide)).1 (by decide)).symm.trans r3_3
  have r2_4 : g 2 4 = g 2 4 := rfl
  have r3_4 : g 3 4 = g 2 4 := ((hH 2 (by decide) 4 (by decide)).1 (by decide)).symm.trans r2_4
  have r3_5 : g 3 5 = g 2 4 := ((hV 3 (by decide) 4 (by decide)).1 (by decide)).symm.trans r3_4
  have r4_5 : g 4 5 = g 2 4 := ((hH 3 (by decide) 5 (by decide)).1 (by decide)).symm.trans r3_5
  have r2_6 : g 2 6 = g 2 6 := rfl
  have r3_6 : g 3 6 = g 2 6 := ((hH 2 (by decide) 6 (by decide)).1 (by decide)).symm.trans r2_6
  have r3_7 : g 3 7 = g 2 6 := ((hV 3 (by decide) 6 (by decide)).1 (by decide)).symm.trans r3_6
  have r4_2 : g 4 2 = g 4 2 := rfl
  have r5_2 : g 5 2 = g 4 2 := ((hH 4 (by decide) 2 (by decide)).1 (by decide)).symm.trans r4_2
  have r5_3 : g 5 3 = g 4 2 := ((hV 5 (by decide) 2 (by decide)).1 (by decide)).symm.trans r5_2
  have r6_3 : g 6 3 = g 4 2 := ((hH 5 (by decide) 3 (by decide)).1 (by decide)).symm.trans r5_3
  have r4_4 : g 4 4 = g 4 4 := rfl
  have r5_4 : g 5 4 = g 4 4 := ((hH 4 (by decide) 4 (by decide)).1 (by decide)).symm.trans r4_4
  have r5_5 : g 5 5 = g 4 4 := ((hV 5 (by decide) 4 (by decide)).1 (by decide)).symm.trans r5_4
  have r6_5 : g 6 5 = g 4 4 := ((hH 5 (by decide) 5 (by decide)).1 (by decide)).symm.trans r5_5
  have r4_6 : g 4 6 = g 4 6 := rfl
  have r5_6 : g 5 6 = g 4 6 := ((hH 4 (by decide) 6 (by decide)).1 (by decide)).symm.trans r4_6
  have r5_7 : g 5 7 = g 4 6 := ((hV 5 (by decide) 6 (by decide)).1 (by decide)).symm.trans r5_6
  have r6_2 : g 6 2 = g 6 2 := rfl
  have r7_2 : g 7 2 = g 6 2 := ((hH 6 (by decide) 2 (by decide)).1 (by decide)).symm.trans r6_2
  have r7_3 : g 7 3 = g 6 2 := ((hV 7 (by decide) 2 (by decide)).1 (by decide)).symm.trans r7_2
  have r6_4 : g 6 4 = g 6 4 := rfl
  have r7_4 : g 7 4 = g 6 4 := ((hH 6 (by decide) 4 (by decide)).1 (by decide)).symm.trans r6_4
  have r7_5 : g 7 5 = g 6 4 := ((hV 7 (by decide) 4 (by decide)).1 (by decide)).symm.trans r7_4
  have r6_6 : g 6 6 = g 6 6 := rfl
  have r7_6 : g 7 6 = g 6 6 := ((hH 6 (by decide) 6 (by decide)).1 (by decide)).symm.trans r6_6
  have r7_7 : g 7 7 = g 6 6 := ((hV 7 (by decide) 6 (by decide)).1 (by decide)).symm.trans r7_6
  have r5_0 : g 5 0 = g 5 0 := rfl
  have r6_0 : g 6 0 = g 5 0 := ((hH 5 (by decide) 0 (by decide)).1 (by decide)).symm.trans r5_0
  have r4_0 : g 4 0 = g 5 0 := ((hH 4 (by decide) 0 (by decide)).1 (by decide)).trans r5_0
  have r5_1 : g 5 1 = g 5 0 := ((hV 5 (by decide) 0 (by decide)).1 (by decide)).symm.trans r5_0
  have r7_0 : g 7 0 = g 5 0 := ((hH 6 (by decide) 0 (by decide)).1 (by decide)).symm.trans r6_0
  have r3_0 : g 3 0 = g 5 0 := ((hH 3 (by decide) 0 (by decide)).1 (by decide)).trans r4_0
  have r7_1 : g 7 1 = g 5 0 := ((hV 7 (by decide) 0 (by decide)).1 (by decide)).symm.trans r7_0
  have r2_0 : g 2 0 = g 5 0 := ((hH 2 (by decide) 0 (by decide)).1 (by decide)).trans r3_0
  have r3_1 : g 3 1 = g 5 0 := ((hV 3 (by decide) 0 (by decide)).1 (by decide)).symm.trans r3_0
  have r9_4 : g 9 4 = g 9 4 := rfl
  have r8_4 : g 8 4 = g 9 4 := ((hH 8 (by decide) 4 (by decide)).1 (by decide)).trans r9_4
  have r9_5 : g 9 5 = g 9 4 := ((hV 9 (by decide) 4 (by decide)).1 (by decide)).symm.trans r9_4
  have r9_3 : g 9 3 = g 9 4 := ((hV 9 (by decide) 3 (by decide)).1 (by decide)).trans r9_4
  have r9_6 : g 9 6 = g 9 4 := ((hV 9 (by decide) 5 (by decide)).1 (by decide)).symm.trans r9_5
  have r9_2 : g 9 2 = g 9 4 := ((hV 9 (by decide) 2 (by decide)).1 (by decide)).trans r9_3
  have r8_6 : g 8 6 = g 9 4 := ((hH 8 (by decide) 6 (by decide)).1 (by decide)).trans r9_6
  have r9_7 : g 9 7 = g 9 4 := ((hV 9 (by decide) 6 (by decide)).1 (by decide)).symm.trans r9_6
  have r8_2 : g 8 2 = g 9 4 := ((hH 8 (by decide) 2 (by decide)).1 (by decide)).trans r9_2
  have r5_9 : g 5 9 = g 5 9 := rfl
  have r5_8 : g 5 8 = g 5 9 := ((hV 5 (by decide) 8 (by decide)).1 (by decide)).trans r5_9
  have r6_8 : g 6 8 = g 5 9 := ((hH 5 (by decide) 8 (by decide)).1 (by decide)).symm.trans r5_8
  have r4_8 : g 4 8 = g 5 9 := ((hH 4 (by decide) 8 (by decide)).1 (by decide)).trans r5_8
  have r7_8 : g 7 8 = g 5 9 := ((hH 6 (by decide) 8 (by decide)).1 (by decide)).symm.trans r6_8
  have r3_8 : g 3 8 = g 5 9 := ((hH 3 (by decide) 8 (by decide)).1 (by decide)).trans r4_8
  have r7_9 : g 7 9 = g 5 9 := ((hV 7 (by decide) 8 (by decide)).1 (by decide)).symm.trans r7_8
  have r2_8 : g 2 8 = g 5 9 := ((hH 2 (by decide) 8 (by decide)).1 (by decide)).trans r3_8
  have r3_9 : g 3 9 = g 5 9 := ((hV 3 (by decide) 8 (by decide)).1 (by decide)).symm.trans r3_8
  have r0_4 : g 0 4 = g 0 4 := rfl
  have r1_4 : g 1 4 = g 0 4 := ((hH 0 (by decide) 4 (by decide)).1 (by decide)).symm.trans r0_4
  have r1_5 : g 1 5 = g 0 4 := ((hV 1 (by decide) 4 (by decide)).1 (by decide)).symm.trans r1_4
  have r1_3 : g 1 3 = g 0 4 := ((hV 1 (by decide) 3 (by decide)).1 (by decide)).trans r1_4
  have r1_6 : g 1 6 = g 0 4 := ((hV 1 (by decide) 5 (by decide)).1 (by decide)).symm.trans r1_5
  have r1_2 : g 1 2 = g 0 4 := ((hV 1 (by decide) 2 (by decide)).1 (by decide)).trans r1_3
  have r0_6 : g 0 6 = g 0 4 := ((hH 0 (by decide) 6 (by decide)).1 (by decide)).trans r1_6
  have r1_7 : g 1 7 = g 0 4 := ((hV 1 (by decide) 6 (by decide)).1 (by decide)).symm.trans r1_6
  have r0_2 : g 0 2 = g 0 4 := ((hH 0 (by decide) 2 (by decide)).1 (by decide)).trans r1_2
  have r1_8 : g 1 8 = g 0 4 := ((hV 1 (by decide) 7 (by decide)).1 (by decide)).symm.trans r1_7
  have n0_3 : g 2 2 ≠ g 4 2 := fun h => ((hH 3 (by decide) 2 (by decide)).2 (by decide)) (r3_2.trans (h.trans r4_2.symm))
  have n0_1 : g 2 2 ≠ g 2 4 := fun h => ((hV 3 (by decide) 3 (by decide)).2 (by decide)) (r3_3.trans (h.trans r3_4.symm))
  have n0_4 : g 2 2 ≠ g 4 4 := fun h => ((hV 4 (by decide) 3 (by decide)).2 (by decide)) (r4_3.trans (h.trans r4_4.symm))
  have n1_5 : g 2 4 ≠ g 4 6 := fun h => ((hV 4 (by decide) 5 (by decide)).2 (by decide)) (r4_5.trans (h.trans r4_6.symm))
  have n2_5 : g 2 6 ≠ g 4 6 := fun h => ((hH 3 (by decide) 6 (by decide)).2 (by decide)) (r3_6.trans (h.trans r4_6.symm))
  have n3_6 : g 4 2 ≠ g 6 2 := fun h => ((hH 5 (by decide) 2 (by decide)).2 (by decide)) (r5_2.trans (h.trans r6_2.symm))
  have n3_4 : g 4 2 ≠ g 4 4 := fun h => ((hV 5 (by decide) 3 (by decide)).2 (by decide)) (r5_3.trans (h.trans r5_4.symm))
  have n3_7 : g 4 2 ≠ g 6 4 := fun h => ((hV 6 (by decide) 3 (by decide)).2 (by decide)) (r6_3.trans (h.trans r6_4.symm))
  have n4_5 : g 4 4 ≠ g 4 6 := fun h => ((hV 5 (by decide) 5 (by decide)).2 (by decide)) (r5_5.trans (h.trans r5_6.symm))
  have n4_8 : g 4 4 ≠ g 6 6 := fun h => ((hV 6 (by decide) 5 (by decide)).2 (by decide)) (r6_5.trans (h.trans r6_6.symm))
  have n5_8 : g 4 6 ≠ g 6 6 := fun h => ((hH 5 (by decide) 6 (by decide)).2 (by decide)) (r5_6.trans (h.trans r6_6.symm))
  have n7_8 : g 6 4 ≠ g 6 6 := fun h => ((hV 7 (by decide) 5 (by decide)).2 (by decide)) (r7_5.trans (h.trans r7_6.symm))
  have n9_0 : g 5 0 ≠ g 2 2 := fun h => ((hV 3 (by decide) 1 (by decide)).2 (by decide)) (r3_1.trans (h.trans r3_2.symm))
  have n9_3 : g 5 0 ≠ g 4 2 := fun h => ((hV 5 (by decide) 1 (by decide)).2 (by decide)) (r5_1.trans (h.trans r5_2.symm))
  have n9_6 : g 5 0 ≠ g 6 2 := fun h => ((hV 7 (by decide) 1 (by decide)).2 (by decide)) (r7_1.trans (h.trans r7_2.symm))
  have n6_10 : g 6 2 ≠ g 9 4 := fun h => ((hH 7 (by decide) 2 (by decide)).2 (by decide)) (r7_2.trans (h.trans r8_2.symm))
  have n7_10 : g 6 4 ≠ g 9 4 := fun h => ((hH 7 (by decide) 4 (by decide)).2 (by decide)) (r7_4.trans (h.trans r8_4.symm))
  have n8_10 : g 6 6 ≠ g 9 4 := fun h => ((hH 7 (by decide) 6 (by decide)).2 (by decide)) (r7_6.trans (h.trans r8_6.symm))
  have n2_11 : g 2 6 ≠ g 5 9 := fun h => ((hV 3 (by decide) 7 (by decide)).2 (by decide)) (r3_7.trans (h.trans r3_8.symm))
  have n5_11 : g 4 6 ≠ g 5 9 := fun h => ((hV 5 (by decide) 7 (by decide)).2 (by decide)) (r5_7.trans (h.trans r5_8.symm))
  have n8_11 : g 6 6 ≠ g 5 9 := fun h => ((hV 7 (by decide) 7 (by decide)).2 (by decide)) (r7_7.trans (h.trans r7_8.symm))
  have n12_0 : g 0 4 ≠ g 2 2 := fun h => ((hH 1 (by decide) 2 (by decide)).2 (by decide)) (r1_2.trans (h.trans r2_2.symm))
  have n12_1 : g 0 4 ≠ g 2 4 := fun h => ((hH 1 (by decide) 4 (by decide)).2 (by decide)) (r1_4.trans (h.trans r2_4.symm))
  have n12_2 : g 0 4 ≠ g 2 6 := fun h => ((hH 1 (by decide) 6 (by decide)).2 (by decide)) (r1_6.trans (h.trans r2_6.symm))
  have key := absL (g 0 4) (g 5 0) (g 2 2) n9_0 n12_0 (g 2 4) n0_1 n12_1 (g 4 2) n0_3 n9_3 (g 4 4) n0_4 n3_4 (g 2 6) n12_2 (g 4 6) n1_5 n2_5 n4_5 (g 6 2) n3_6 n9_6 (g 6 4) n3_7 (g 6 6) n4_8 n5_8 n7_8 (g 9 4) n6_10 n7_10 n8_10 (g 5 9) n2_11 n5_11 n8_11
  exact ⟨key.2, key.1.symm, r1_8, r2_8⟩

set_option maxRecDepth 100000 in
theorem extH : ∀ a b : Fin 3, ∀ x, x < 9 → ∀ y, y < 10 →
    rel (labH x y) (ext a b x y) (ext a b (x+1) y) := by decide

set_option maxRecDepth 100000 in
theorem extV : ∀ a b : Fin 3, ∀ x, x < 10 → ∀ y, y < 9 →
    rel (labV x y) (ext a b x y) (ext a b x (y+1)) := by decide

set_option maxRecDepth 100000 in
theorem extP : ∀ a b : Fin 3, ext a b 0 4 = a ∧ ext a b 9 4 = a ∧ ext a b 5 0 = b ∧
    ext a b 5 9 = b ∧ ext a b 1 8 = a ∧ ext a b 2 8 = b := by decide

set_option maxRecDepth 100000 in
theorem labH3 : ∀ x, x < 10 → ∀ y, y < 10 → labH x y = 3 → x = 1 ∧ y = 8 := by decide

set_option maxRecDepth 100000 in
theorem labHle : ∀ x, x < 10 → ∀ y, y < 10 → labH x y ≤ 3 := by decide

set_option maxRecDepth 100000 in
theorem labVle : ∀ x, x < 10 → ∀ y, y < 10 → labV x y ≤ 2 := by decide

theorem labH18 : labH 1 8 = 3 := by decide

def cH (x y : Nat) : Nat := if x % 10 = 9 then (if y % 10 = 4 then 1 else 0) else labH (x % 10) (y % 10)

def cV (x y : Nat) : Nat := if y % 10 = 9 then (if x % 10 = 5 then 1 else 0) else labV (x % 10) (y % 10)

def code (x y : Nat) : Bool → Nat
  | true => cV x y
  | false => cH x y

def Bf (x y : Nat) (d : Bool) : Bool := decide (code x y d ≠ 2)

def Df (x y : Nat) (d : Bool) : Bool :=
  decide (code x y d = 0 ∨ code x y d = 2 ∨ (code x y d = 3 ∧ y / 10 ≠ x / 10))

theorem cV_le (x y : Nat) : cV x y ≤ 2 := by
  unfold cV
  by_cases h9 : y % 10 = 9
  · rw [if_pos h9]
    by_cases h5 : x % 10 = 5
    · rw [if_pos h5]
      omega
    · rw [if_neg h5]
      omega
  · rw [if_neg h9]
    exact labVle _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

theorem cH3 (x y : Nat) (h : cH x y = 3) : x % 10 = 1 ∧ y % 10 = 8 := by
  unfold cH at h
  by_cases h9 : x % 10 = 9
  · rw [if_pos h9] at h
    by_cases h4 : y % 10 = 4
    · rw [if_pos h4] at h
      omega
    · rw [if_neg h4] at h
      omega
  · rw [if_neg h9] at h
    exact labH3 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h

theorem codeStar (a b : Nat) : code (10*a+1) (10*b+8) false = 3 := by
  show cH _ _ = 3
  unfold cH
  rw [if_neg (show ¬ ((10*a+1) % 10 = 9) by omega), show (10*a+1) % 10 = 1 by omega,
    show (10*b+8) % 10 = 8 by omega, labH18]

theorem cHinter (a b : Nat) : cH (10*a+9) (10*b+4) = 1 := by
  unfold cH
  rw [if_pos (show (10*a+9) % 10 = 9 by omega), if_pos (show (10*b+4) % 10 = 4 by omega)]

theorem cVinter (a b : Nat) : cV (10*a+5) (10*b+9) = 1 := by
  unfold cV
  rw [if_pos (show (10*b+9) % 10 = 9 by omega), if_pos (show (10*a+5) % 10 = 5 by omega)]

def tag (n : Nat) (e : (Fin (10*n-1+1) × Fin (10*n-1+1)) × Bool) : Option (Fin n × Fin n) :=
  if h : code e.1.1.val e.1.2.val e.2 = 3 ∧ e.1.2.val / 10 < e.1.1.val / 10 then
    some (⟨e.1.2.val / 10, by have h1 := e.1.1.isLt; have h2 := h.2; omega⟩,
      ⟨e.1.1.val / 10, by have h1 := e.1.1.isLt; have h2 := h.2; omega⟩)
  else none

theorem tag_none (n : Nat) (e : (Fin (10*n-1+1) × Fin (10*n-1+1)) × Bool)
    (hne : code e.1.1.val e.1.2.val e.2 ≠ 3) : tag n e = none := by
  have hn : ¬ (code e.1.1.val e.1.2.val e.2 = 3 ∧ e.1.2.val / 10 < e.1.1.val / 10) := fun hh => hne hh.1
  unfold tag
  rw [dif_neg hn]

theorem tag_none' (n : Nat) (e : (Fin (10*n-1+1) × Fin (10*n-1+1)) × Bool)
    (hne : ¬ (e.1.2.val / 10 < e.1.1.val / 10)) : tag n e = none := by
  have hn : ¬ (code e.1.1.val e.1.2.val e.2 = 3 ∧ e.1.2.val / 10 < e.1.1.val / 10) := fun hh => hne hh.2
  unfold tag
  rw [dif_neg hn]

theorem tag_pos (n : Nat) (e : (Fin (10*n-1+1) × Fin (10*n-1+1)) × Bool) (u v : Fin n)
    (hc : code e.1.1.val e.1.2.val e.2 = 3 ∧ e.1.2.val / 10 < e.1.1.val / 10)
    (hu : e.1.2.val / 10 = u.val) (hv : e.1.1.val / 10 = v.val) : tag n e = some (u,v) := by
  unfold tag
  rw [dif_pos hc]
  congr 1
  exact Prod.ext (Fin.ext hu) (Fin.ext hv)

theorem tag_some {n : Nat} {e : (Fin (10*n-1+1) × Fin (10*n-1+1)) × Bool} {u v : Fin n}
    (h : tag n e = some (u,v)) : e.2 = false ∧ e.1.1.val % 10 = 1 ∧ e.1.2.val % 10 = 8 ∧
      e.1.2.val / 10 = u.val ∧ e.1.1.val / 10 = v.val ∧ e.1.2.val / 10 < e.1.1.val / 10 := by
  by_cases hc : code e.1.1.val e.1.2.val e.2 = 3 ∧ e.1.2.val / 10 < e.1.1.val / 10
  · have hd : e.2 = false := by
      cases hb : e.2
      · rfl
      · exfalso
        have h3 := hc.1
        rw [hb] at h3
        have h4 : cV e.1.1.val e.1.2.val = 3 := h3
        have := cV_le e.1.1.val e.1.2.val
        omega
    have hc1 := hc.1
    rw [hd] at hc1
    have hc2 : cH e.1.1.val e.1.2.val = 3 := hc1
    obtain ⟨hx, hy⟩ := cH3 _ _ hc2
    unfold tag at h
    rw [dif_pos hc] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨hd, hx, hy, ?_, ?_, hc.2⟩
    · rw [← h1]
    · rw [← h2]
  · unfold tag at h
    rw [dif_neg hc] at h
    cases h

theorem tag_at (n : Nat) (u v : Fin n) (huv : u < v) (h1 : 10*v.val+1 < 10*n-1+1)
    (h2 : 10*u.val+8 < 10*n-1+1) :
    tag n ((⟨10*v.val+1, h1⟩, ⟨10*u.val+8, h2⟩), false) = some (u,v) := by
  have huv' : u.val < v.val := huv
  have hc : code (10*v.val+1) (10*u.val+8) false = 3 := codeStar _ _
  exact tag_pos n ((⟨10*v.val+1, h1⟩, ⟨10*u.val+8, h2⟩), false) u v
    ⟨hc, show (10*u.val+8)/10 < (10*v.val+1)/10 by omega⟩
    (show (10*u.val+8)/10 = u.val by omega) (show (10*v.val+1)/10 = v.val by omega)

theorem tag_spec (n : Nat) : ∀ e : (Fin (10*n-1+1) × Fin (10*n-1+1)) × Bool, ∀ u v : Fin n,
    tag n e = some (u,v) → (if e.2 then e.1.2.val < 10*n-1 else e.1.1.val < 10*n-1) ∧ u < v ∧
      Df e.1.1.val e.1.2.val e.2 = true := by
  intro e u v h
  obtain ⟨hd, hx, hy, hu, hv, hlt⟩ := tag_some h
  have hb := e.1.1.isLt
  have hc : code e.1.1.val e.1.2.val e.2 = 3 := by
    rw [hd]
    show cH _ _ = 3
    unfold cH
    rw [if_neg (show ¬ (e.1.1.val % 10 = 9) by omega), hx, hy, labH18]
  refine ⟨?_, ?_, ?_⟩
  · rw [hd, if_neg (show ¬ (false = true) by decide)]
    omega
  · rw [Fin.lt_iff_val_lt_val]
    omega
  · unfold Df
    rw [hc, decide_eq_true_eq]
    omega

theorem tag_unique (n : Nat) : ∀ u v : Fin n, u < v →
    ∃! e : (Fin (10*n-1+1) × Fin (10*n-1+1)) × Bool, tag n e = some (u,v) := by
  intro u v huv
  have hu := u.isLt
  have hv := v.isLt
  have huv' : u.val < v.val := huv
  refine ⟨((⟨10*v.val+1, by omega⟩, ⟨10*u.val+8, by omega⟩), false), tag_at n u v huv _ _, ?_⟩
  intro e he
  obtain ⟨hd, hx, hy, hu', hv', _⟩ := tag_some he
  exact Prod.ext (Prod.ext (Fin.ext (show e.1.1.val = 10*v.val+1 by omega))
    (Fin.ext (show e.1.2.val = 10*u.val+8 by omega))) hd

theorem relOf (k x y : Nat) (p q : Fin 3) (hk : k ≠ 3)
    (h : (decide (k ≠ 2) = true ∧ p = q) ∨
      (decide (k = 0 ∨ k = 2 ∨ (k = 3 ∧ y / 10 ≠ x / 10)) = true ∧ p ≠ q)) : rel k p q := by
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · subst h1
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · simp at h
  · subst h2
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · simp at h
    · exact h

theorem fin2 (k x y : Nat) (p q : Fin 3) (hk : k ≤ 2) (hr : rel k p q) :
    (decide (k ≠ 2) = true ∧ p = q) ∨
      (decide (k = 0 ∨ k = 2 ∨ (k = 3 ∧ y / 10 ≠ x / 10)) = true ∧ p ≠ q) := by
  by_cases hpq : p = q
  · by_cases h2 : k = 2
    · exact absurd hpq (hr.2 h2)
    · left
      exact ⟨by simp [h2], hpq⟩
  · by_cases h1 : k = 1
    · exact absurd (hr.1 h1) hpq
    · right
      refine ⟨?_, hpq⟩
      rw [decide_eq_true_eq]
      omega

def cN {n : Nat} (c : Fin (10*n-1+1) × Fin (10*n-1+1) → Fin 3) (x y : Nat) : Fin 3 :=
  if h : x < 10*n-1+1 ∧ y < 10*n-1+1 then c (⟨x, h.1⟩, ⟨y, h.2⟩) else 0

theorem cN_eq {n : Nat} (c : Fin (10*n-1+1) × Fin (10*n-1+1) → Fin 3)
    (p : Fin (10*n-1+1) × Fin (10*n-1+1)) : cN c p.1.val p.2.val = c p := by
  unfold cN
  exact dif_pos ⟨p.1.isLt, p.2.isLt⟩

def Good (n : Nat) (release : Fin n → Fin n → Bool) (c : Fin (10*n-1+1) × Fin (10*n-1+1) → Fin 3) : Prop :=
  ∀ e : (Fin (10*n-1+1) × Fin (10*n-1+1)) × Bool,
    (if e.2 then e.1.2.val < 10*n-1 else e.1.1.val < 10*n-1) → ∀ v : Fin (10*n-1+1) × Fin (10*n-1+1),
    (if e.2 then v.1 = e.1.1 ∧ v.2.val = e.1.2.val+1 else v.1.val = e.1.1.val+1 ∧ v.2 = e.1.2) →
    ((tag n e).elim (Bf e.1.1.val e.1.2.val e.2) (fun p => release p.1 p.2) = true ∧ c e.1 = c v) ∨
    (Df e.1.1.val e.1.2.val e.2 = true ∧ c e.1 ≠ c v)

theorem horRel {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (10*n-1+1) × Fin (10*n-1+1) → Fin 3}
    (hc : Good n release c) (x y : Nat) (hx : x < 10*n-1) (hy : y < 10*n-1+1) (h3 : cH x y ≠ 3) :
    rel (cH x y) (cN c x y) (cN c (x+1) y) := by
  have h := hc ((⟨x, by omega⟩, ⟨y, hy⟩), false) hx (⟨x+1, by omega⟩, ⟨y, hy⟩) ⟨rfl, rfl⟩
  rw [tag_none n ((⟨x, by omega⟩, ⟨y, hy⟩), false) h3] at h
  have e1 : cN c x y = c (⟨x, by omega⟩, ⟨y, hy⟩) := cN_eq c (⟨x, by omega⟩, ⟨y, hy⟩)
  have e2 : cN c (x+1) y = c (⟨x+1, by omega⟩, ⟨y, hy⟩) := cN_eq c (⟨x+1, by omega⟩, ⟨y, hy⟩)
  rw [e1, e2]
  exact relOf (cH x y) x y _ _ h3 h

theorem verRel {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (10*n-1+1) × Fin (10*n-1+1) → Fin 3}
    (hc : Good n release c) (x y : Nat) (hx : x < 10*n-1+1) (hy : y < 10*n-1) :
    rel (cV x y) (cN c x y) (cN c x (y+1)) := by
  have h3 : cV x y ≠ 3 := by have := cV_le x y; omega
  have h := hc ((⟨x, hx⟩, ⟨y, by omega⟩), true) hy (⟨x, hx⟩, ⟨y+1, by omega⟩) ⟨rfl, rfl⟩
  rw [tag_none n ((⟨x, hx⟩, ⟨y, by omega⟩), true) h3] at h
  have e1 : cN c x y = c (⟨x, hx⟩, ⟨y, by omega⟩) := cN_eq c (⟨x, hx⟩, ⟨y, by omega⟩)
  have e2 : cN c x (y+1) = c (⟨x, hx⟩, ⟨y+1, by omega⟩) := cN_eq c (⟨x, hx⟩, ⟨y+1, by omega⟩)
  rw [e1, e2]
  exact relOf (cV x y) x y _ _ h3 h

theorem starDiag {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (10*n-1+1) × Fin (10*n-1+1) → Fin 3}
    (hc : Good n release c) (t : Nat) (ht : t < n) :
    cN c (10*t+1) (10*t+8) = cN c (10*t+2) (10*t+8) := by
  have hx : 10*t+1 < 10*n-1 := by omega
  have hy : 10*t+8 < 10*n-1+1 := by omega
  have h := hc ((⟨10*t+1, by omega⟩, ⟨10*t+8, hy⟩), false) hx (⟨10*t+1+1, by omega⟩, ⟨10*t+8, hy⟩) ⟨rfl, rfl⟩
  rw [tag_none' n ((⟨10*t+1, by omega⟩, ⟨10*t+8, hy⟩), false)
    (show ¬ ((10*t+8) / 10 < (10*t+1) / 10) by omega)] at h
  have e1 : cN c (10*t+1) (10*t+8) = c (⟨10*t+1, by omega⟩, ⟨10*t+8, hy⟩) := cN_eq c (⟨10*t+1, by omega⟩, ⟨10*t+8, hy⟩)
  have e2 : cN c (10*t+1+1) (10*t+8) = c (⟨10*t+1+1, by omega⟩, ⟨10*t+8, hy⟩) := cN_eq c (⟨10*t+1+1, by omega⟩, ⟨10*t+8, hy⟩)
  rw [show 10*t+2 = 10*t+1+1 by omega, e1, e2]
  rcases h with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exfalso
    have h' : Df (10*t+1) (10*t+8) false = true := h
    unfold Df at h'
    rw [codeStar, decide_eq_true_eq] at h'
    omega

theorem starUp {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (10*n-1+1) × Fin (10*n-1+1) → Fin 3}
    (hc : Good n release c) (u v : Fin n) (huv : u < v) :
    release u v = true ∨ cN c (10*v.val+1) (10*u.val+8) ≠ cN c (10*v.val+2) (10*u.val+8) := by
  have hu := u.isLt
  have hv := v.isLt
  have huv' : u.val < v.val := huv
  have hx : 10*v.val+1 < 10*n-1 := by omega
  have hy : 10*u.val+8 < 10*n-1+1 := by omega
  have h := hc ((⟨10*v.val+1, by omega⟩, ⟨10*u.val+8, hy⟩), false) hx
    (⟨10*v.val+1+1, by omega⟩, ⟨10*u.val+8, hy⟩) ⟨rfl, rfl⟩
  rw [tag_at n u v huv (by omega) hy] at h
  have e1 : cN c (10*v.val+1) (10*u.val+8) = c (⟨10*v.val+1, by omega⟩, ⟨10*u.val+8, hy⟩) := cN_eq c (⟨10*v.val+1, by omega⟩, ⟨10*u.val+8, hy⟩)
  have e2 : cN c (10*v.val+1+1) (10*u.val+8) = c (⟨10*v.val+1+1, by omega⟩, ⟨10*u.val+8, hy⟩) := cN_eq c (⟨10*v.val+1+1, by omega⟩, ⟨10*u.val+8, hy⟩)
  rw [show 10*v.val+2 = 10*v.val+1+1 by omega, e1, e2]
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · left
    exact h
  · right
    exact h

theorem tileF {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (10*n-1+1) × Fin (10*n-1+1) → Fin 3}
    (hc : Good n release c) (tx ty : Nat) (htx : tx < n) (hty : ty < n) :
    cN c (10*tx+0) (10*ty+4) = cN c (10*tx+9) (10*ty+4) ∧
    cN c (10*tx+5) (10*ty+0) = cN c (10*tx+5) (10*ty+9) ∧
    cN c (10*tx+1) (10*ty+8) = cN c (10*tx+0) (10*ty+4) ∧
    cN c (10*tx+2) (10*ty+8) = cN c (10*tx+5) (10*ty+9) := by
  apply gad (fun lx ly => cN c (10*tx+lx) (10*ty+ly))
  · intro lx hlx ly hly
    show rel (labH lx ly) (cN c (10*tx+lx) (10*ty+ly)) (cN c (10*tx+lx+1) (10*ty+ly))
    by_cases h3 : labH lx ly = 3
    · rw [h3]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · have hcH : cH (10*tx+lx) (10*ty+ly) = labH lx ly := by
        unfold cH
        rw [if_neg (show ¬ ((10*tx+lx) % 10 = 9) by omega), show (10*tx+lx) % 10 = lx by omega,
          show (10*ty+ly) % 10 = ly by omega]
      have := horRel hc (10*tx+lx) (10*ty+ly) (by omega) (by omega) (by rw [hcH]; exact h3)
      rw [hcH] at this
      exact this
  · intro lx hlx ly hly
    show rel (labV lx ly) (cN c (10*tx+lx) (10*ty+ly)) (cN c (10*tx+lx) (10*ty+ly+1))
    have hcV : cV (10*tx+lx) (10*ty+ly) = labV lx ly := by
      unfold cV
      rw [if_neg (show ¬ ((10*ty+ly) % 10 = 9) by omega), show (10*tx+lx) % 10 = lx by omega,
        show (10*ty+ly) % 10 = ly by omega]
    have := verRel hc (10*tx+lx) (10*ty+ly) (by omega) (by omega)
    rw [hcV] at this
    exact this

theorem rowW {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (10*n-1+1) × Fin (10*n-1+1) → Fin 3}
    (hc : Good n release c) (ty : Nat) (hty : ty < n) :
    ∀ tx, tx < n → cN c (10*tx+0) (10*ty+4) = cN c (10*0+0) (10*ty+4) := by
  intro tx
  induction tx with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h1 := (tileF hc k ty (by omega) hty).1
    have h2 : cN c (10*k+9) (10*ty+4) = cN c (10*k+9+1) (10*ty+4) := by
      have := horRel hc (10*k+9) (10*ty+4) (by omega) (by omega) (by rw [cHinter]; decide)
      rw [cHinter] at this
      exact this.1 rfl
    rw [show 10*(k+1)+0 = 10*k+9+1 by omega, ← h2, ← h1]
    exact ih (by omega)

theorem colN {n : Nat} {release : Fin n → Fin n → Bool} {c : Fin (10*n-1+1) × Fin (10*n-1+1) → Fin 3}
    (hc : Good n release c) (tx : Nat) (htx : tx < n) :
    ∀ ty, ty < n → cN c (10*tx+5) (10*ty+0) = cN c (10*tx+5) (10*0+0) := by
  intro ty
  induction ty with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h1 := (tileF hc tx k htx (by omega)).2.1
    have h2 : cN c (10*tx+5) (10*k+9) = cN c (10*tx+5) (10*k+9+1) := by
      have := verRel hc (10*tx+5) (10*k+9) (by omega) (by omega)
      rw [cVinter] at this
      exact this.1 rfl
    rw [show 10*(k+1)+0 = 10*k+9+1 by omega, ← h2, ← h1]
    exact ih (by omega)

def cl (n : Nat) (col : Fin n → Fin 3) (k : Nat) : Fin 3 := if h : k < n then col ⟨k, h⟩ else 0

def E (n : Nat) (col : Fin n → Fin 3) (x y : Nat) : Fin 3 :=
  ext (cl n col (y / 10)) (cl n col (x / 10)) (x % 10) (y % 10)

theorem freeCase (B D : Bool) (p q : Fin 3) (hB : B = true) (hD : D = true) :
    (B = true ∧ p = q) ∨ (D = true ∧ p ≠ q) := by
  by_cases h : p = q
  · exact Or.inl ⟨hB, h⟩
  · exact Or.inr ⟨hD, h⟩

theorem fwdH (n : Nat) (col : Fin n → Fin 3) (release : Fin n → Fin n → Bool)
    (hcol : ∀ u v : Fin n, u < v → release u v = true ∨ col u ≠ col v)
    (x y : Nat) (hx : x < 10*n-1) (hy : y < 10*n-1+1) :
    ((tag n ((⟨x, by omega⟩, ⟨y, hy⟩), false)).elim (Bf x y false) (fun p => release p.1 p.2) = true ∧
      E n col x y = E n col (x+1) y) ∨
    (Df x y false = true ∧ E n col x y ≠ E n col (x+1) y) := by
  by_cases h9 : x % 10 = 9
  · have hcode : cH x y = (if y % 10 = 4 then 1 else 0) := by unfold cH; rw [if_pos h9]
    have hq : (x+1)/10 = x/10 + 1 := by omega
    have hr : (x+1) % 10 = 0 := by omega
    by_cases h4 : y % 10 = 4
    · have hc1 : code x y false = 1 := by show cH x y = 1; rw [hcode, if_pos h4]
      rw [tag_none n ((⟨x, by omega⟩, ⟨y, hy⟩), false) (by show code x y false ≠ 3; rw [hc1]; decide)]
      left
      refine ⟨?_, ?_⟩
      · show decide (code x y false ≠ 2) = true
        simp [hc1]
      · unfold E
        rw [hq, hr, h9, h4, (extP _ _).2.1, (extP _ _).1]
    · have hc0 : code x y false = 0 := by show cH x y = 0; rw [hcode, if_neg h4]
      rw [tag_none n ((⟨x, by omega⟩, ⟨y, hy⟩), false) (by show code x y false ≠ 3; rw [hc0]; decide)]
      apply freeCase
      · show decide (code x y false ≠ 2) = true
        simp [hc0]
      · show decide (code x y false = 0 ∨ code x y false = 2 ∨ (code x y false = 3 ∧ y / 10 ≠ x / 10)) = true
        simp [hc0]
  · have hq : (x+1)/10 = x/10 := by omega
    have hr : (x+1) % 10 = x % 10 + 1 := by omega
    have hcode : code x y false = labH (x % 10) (y % 10) := by
      show cH x y = _
      unfold cH
      rw [if_neg h9]
    have hlx : x % 10 < 9 := by omega
    have hly : y % 10 < 10 := Nat.mod_lt _ (by norm_num)
    have hrel := extH (cl n col (y/10)) (cl n col (x/10)) (x % 10) hlx (y % 10) hly
    have hE2 : E n col (x+1) y = ext (cl n col (y/10)) (cl n col (x/10)) (x % 10 + 1) (y % 10) := by
      unfold E
      rw [hq, hr]
    have hE1 : E n col x y = ext (cl n col (y/10)) (cl n col (x/10)) (x % 10) (y % 10) := rfl
    by_cases h3 : labH (x % 10) (y % 10) = 3
    · obtain ⟨hx1, hy8⟩ := labH3 _ (by omega) _ hly h3
      have hc3 : code x y false = 3 := by rw [hcode]; exact h3
      have hD : Df x y false = decide (y / 10 ≠ x / 10) := by
        unfold Df
        rw [hc3]
        simp
      have hB : Bf x y false = true := by
        unfold Bf
        simp [hc3]
      rw [hE1, hE2, hx1, hy8, (extP _ _).2.2.2.2.1, (extP _ _).2.2.2.2.2]
      rcases lt_trichotomy (y/10) (x/10) with hlt | heq | hgt
      · have hxn : x/10 < n := by omega
        have hyn : y/10 < n := by omega
        have ht : tag n ((⟨x, by omega⟩, ⟨y, hy⟩), false) = some (⟨y/10, hyn⟩, ⟨x/10, hxn⟩) :=
          tag_pos n ((⟨x, by omega⟩, ⟨y, hy⟩), false) ⟨y/10, hyn⟩ ⟨x/10, hxn⟩ ⟨hc3, hlt⟩ rfl rfl
        rw [ht]
        have hcy : cl n col (y/10) = col ⟨y/10, hyn⟩ := by unfold cl; rw [dif_pos hyn]
        have hcx : cl n col (x/10) = col ⟨x/10, hxn⟩ := by unfold cl; rw [dif_pos hxn]
        rw [hcy, hcx, hD]
        have hDt : decide (y / 10 ≠ x / 10) = true := by rw [decide_eq_true_eq]; omega
        rcases hcol ⟨y/10, hyn⟩ ⟨x/10, hxn⟩ hlt with hrel' | hne'
        · exact freeCase _ _ _ _ hrel' hDt
        · exact Or.inr ⟨hDt, hne'⟩
      · rw [tag_none' n ((⟨x, by omega⟩, ⟨y, hy⟩), false) (show ¬ (y / 10 < x / 10) by omega)]
        left
        exact ⟨hB, by rw [heq]⟩
      · rw [tag_none' n ((⟨x, by omega⟩, ⟨y, hy⟩), false) (show ¬ (y / 10 < x / 10) by omega)]
        apply freeCase
        · exact hB
        · rw [hD, decide_eq_true_eq]
          omega
    · have hne : code x y false ≠ 3 := by rw [hcode]; exact h3
      rw [tag_none n ((⟨x, by omega⟩, ⟨y, hy⟩), false) hne, hE1, hE2]
      show (decide (code x y false ≠ 2) = true ∧ _) ∨
        (decide (code x y false = 0 ∨ code x y false = 2 ∨ (code x y false = 3 ∧ y / 10 ≠ x / 10)) = true ∧ _)
      rw [hcode]
      have hl2 : labH (x % 10) (y % 10) ≤ 2 := by
        have := labHle (x % 10) (by omega) (y % 10) hly
        omega
      exact fin2 _ x y _ _ hl2 hrel

theorem fwdV (n : Nat) (col : Fin n → Fin 3) (release : Fin n → Fin n → Bool)
    (x y : Nat) (hx : x < 10*n-1+1) (hy : y < 10*n-1) :
    ((tag n ((⟨x, hx⟩, ⟨y, by omega⟩), true)).elim (Bf x y true) (fun p => release p.1 p.2) = true ∧
      E n col x y = E n col x (y+1)) ∨
    (Df x y true = true ∧ E n col x y ≠ E n col x (y+1)) := by
  have h3 : code x y true ≠ 3 := by
    show cV x y ≠ 3
    have := cV_le x y
    omega
  rw [tag_none n ((⟨x, hx⟩, ⟨y, by omega⟩), true) h3]
  show (decide (code x y true ≠ 2) = true ∧ _) ∨
    (decide (code x y true = 0 ∨ code x y true = 2 ∨ (code x y true = 3 ∧ y / 10 ≠ x / 10)) = true ∧ _)
  by_cases h9 : y % 10 = 9
  · have hcode : cV x y = (if x % 10 = 5 then 1 else 0) := by unfold cV; rw [if_pos h9]
    have hq : (y+1)/10 = y/10 + 1 := by omega
    have hr : (y+1) % 10 = 0 := by omega
    by_cases h5 : x % 10 = 5
    · have hc1 : code x y true = 1 := by show cV x y = 1; rw [hcode, if_pos h5]
      rw [hc1]
      left
      refine ⟨by decide, ?_⟩
      unfold E
      rw [hq, hr, h9, h5, (extP _ _).2.2.2.1, (extP _ _).2.2.1]
    · have hc0 : code x y true = 0 := by show cV x y = 0; rw [hcode, if_neg h5]
      rw [hc0]
      exact freeCase _ _ _ _ (by simp) (by simp)
  · have hq : (y+1)/10 = y/10 := by omega
    have hr : (y+1) % 10 = y % 10 + 1 := by omega
    have hcode : code x y true = labV (x % 10) (y % 10) := by
      show cV x y = _
      unfold cV
      rw [if_neg h9]
    have hlx : x % 10 < 10 := Nat.mod_lt _ (by norm_num)
    have hly : y % 10 < 9 := by omega
    have hrel := extV (cl n col (y/10)) (cl n col (x/10)) (x % 10) hlx (y % 10) hly
    have hE2 : E n col x (y+1) = ext (cl n col (y/10)) (cl n col (x/10)) (x % 10) (y % 10 + 1) := by
      unfold E
      rw [hq, hr]
    have hE1 : E n col x y = ext (cl n col (y/10)) (cl n col (x/10)) (x % 10) (y % 10) := rfl
    rw [hE1, hE2, hcode]
    have hl3 : labV (x % 10) (y % 10) ≤ 2 := labVle _ hlx _ (by omega)
    exact fin2 _ x y _ _ hl3 hrel

theorem comb (n : Nat) (release : Fin n → Fin n → Bool) :
    (∃ c : Fin n → Fin 3, ∀ u v : Fin n, u < v → release u v = true ∨ c u ≠ c v) ↔
    ∃ c : Fin (10*n-1+1) × Fin (10*n-1+1) → Fin 3, Good n release c := by
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨fun p => E n col p.1.val p.2.val, ?_⟩
    rintro ⟨⟨px, py⟩, d⟩ he v hv
    cases d
    · have he' : px.val < 10*n-1 := he
      have hv' : v.1.val = px.val+1 ∧ v.2 = py := hv
      obtain ⟨h1, h2⟩ := hv'
      show ((tag n ((px, py), false)).elim (Bf px.val py.val false) (fun p => release p.1 p.2) = true ∧
          E n col px.val py.val = E n col v.1.val v.2.val) ∨
        (Df px.val py.val false = true ∧ E n col px.val py.val ≠ E n col v.1.val v.2.val)
      rw [h1, h2]
      exact fwdH n col release hcol px.val py.val he' py.isLt
    · have he' : py.val < 10*n-1 := he
      have hv' : v.1 = px ∧ v.2.val = py.val+1 := hv
      obtain ⟨h1, h2⟩ := hv'
      show ((tag n ((px, py), true)).elim (Bf px.val py.val true) (fun p => release p.1 p.2) = true ∧
          E n col px.val py.val = E n col v.1.val v.2.val) ∨
        (Df px.val py.val true = true ∧ E n col px.val py.val ≠ E n col v.1.val v.2.val)
      rw [h1, h2]
      exact fwdV n col release px.val py.val px.isLt he'
  · rintro ⟨c, hc⟩
    refine ⟨fun u => cN c (10*0+0) (10*u.val+4), fun u v huv => ?_⟩
    have hu := u.isLt
    have hv := v.isLt
    rcases starUp hc u v huv with h | h
    · exact Or.inl h
    · right
      intro heq
      apply h
      calc cN c (10*v.val+1) (10*u.val+8) = cN c (10*v.val+0) (10*u.val+4) :=
            (tileF hc v.val u.val hv hu).2.2.1
        _ = cN c (10*0+0) (10*u.val+4) := rowW hc u.val hu v.val hv
        _ = cN c (10*0+0) (10*v.val+4) := heq
        _ = cN c (10*v.val+0) (10*v.val+4) := (rowW hc v.val hv v.val hv).symm
        _ = cN c (10*v.val+1) (10*v.val+8) := (tileF hc v.val v.val hv hv).2.2.1.symm
        _ = cN c (10*v.val+2) (10*v.val+8) := starDiag hc v.val hv
        _ = cN c (10*v.val+5) (10*v.val+9) := (tileF hc v.val v.val hv hv).2.2.2
        _ = cN c (10*v.val+5) (10*v.val+0) := (tileF hc v.val v.val hv hv).2.1.symm
        _ = cN c (10*v.val+5) (10*0+0) := colN hc v.val hv v.val hv
        _ = cN c (10*v.val+5) (10*u.val+0) := (colN hc v.val hv u.val hu).symm
        _ = cN c (10*v.val+5) (10*u.val+9) := (tileF hc v.val u.val hv hu).2.1
        _ = cN c (10*v.val+2) (10*u.val+8) := (tileF hc v.val u.val hv hu).2.2.2.symm

end PEqualNP.Outside.L_lib_2615

theorem PEqualNP.Outside.L_lib_2615 : ∃ C : Nat, ∀ n : Nat, ∃ m : Nat, m ≤ C*(n+1) ∧
  let h := m
  let V := Fin (m+1) × Fin (h+1)
  let I := V × Bool
  let valid := fun e : I => if e.2 then e.1.2.val < h else e.1.1.val < m
  let adjacent := fun (e : I) (v : V) => if e.2 then
    v.1 = e.1.1 ∧ v.2.val = e.1.2.val+1 else v.1.val = e.1.1.val+1 ∧ v.2 = e.1.2
  let X := fun v : V => 40*v.1.val+10
  let Y := fun v : V => 40*v.2.val+10
  let W := 40*m+20
  let H := 40*h+20
  let cx := fun e : I => X e.1 + (if e.2 then 0 else 20)
  let cy := fun e : I => Y e.1 + (if e.2 then 20 else 0)
  let l := fun e : I => cx e - (if e.2 then 8 else 1)
  let r := fun e : I => cx e + (if e.2 then 8 else 1)
  let a := fun e : I => cy e - (if e.2 then 1 else 8)
  let b := fun e : I => cy e + (if e.2 then 1 else 8)
  let core := fun (x y : Nat) => ∀ e : I, valid e → ¬(l e < x ∧ x < r e ∧ a e < y ∧ y < b e)
  let live := fun (x y : Nat) => core x y ∨ ∃ e : I, valid e ∧ x = cx e ∧ y = cy e
  let star := fun (v : V) (x y : Nat) =>
    (x = X v ∧ y ≤ Y v+19 ∧ Y v ≤ y+19) ∨ (y = Y v ∧ x ≤ X v+19 ∧ X v ≤ x+19)
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let rim := fun (f : Nat → Nat → Fin 3) (x z y t : Nat) =>
    (∑ j ∈ Finset.range (z-x), step (f (x+j) y) (f (x+j+1) y)) +
    (∑ j ∈ Finset.range (t-y), step (f z (y+j)) (f z (y+j+1))) -
    (∑ j ∈ Finset.range (z-x), step (f (x+j) t) (f (x+j+1) t)) -
    (∑ j ∈ Finset.range (t-y), step (f x (y+j)) (f x (y+j+1)))
  ∃ (tag : I → Option (Fin n × Fin n)) (B D : I → Bool),
    (∀ e : I, ∀ u v : Fin n, tag e = some (u,v) → valid e ∧ u < v ∧ D e = true) ∧
    (∀ u v : Fin n, u < v → ∃! e : I, tag e = some (u,v)) ∧
    ∀ release : Fin n → Fin n → Bool,
      let A := fun e : I => (tag e).elim (B e) (fun p => release p.1 p.2)
      (∃ c : Fin n → Fin 3, ∀ u v : Fin n, u < v → release u v = true ∨ c u ≠ c v) ↔
    ∃ f : Nat → Nat → Fin 3,
      (∀ x ≤ W, ∀ y ≤ H, live x y →
        (x < W → live (x+1) y → f x y ≠ f (x+1) y) ∧ (y < H → live x (y+1) → f x y ≠ f x (y+1))) ∧
      (∀ v : V, ∀ x ≤ W, ∀ y ≤ H, star v x y → core x y → (f x y).val = (x+y) % 2) ∧
      ∀ e : I, valid e → rim f (l e) (r e) (a e) (b e) = 0 ∧
        let s := if e.2 then rim f (l e) (cx e) (a e) (b e) else rim f (l e) (r e) (a e) (cy e)
        (A e = true ∧ s = 0) ∨ (D e = true ∧ (s.natAbs = 6 ∨ s.natAbs = 12)) := by
  refine ⟨10, fun n => ⟨10*n-1, by omega, ?_⟩⟩
  intro h V I valid adjacent X Y W H cx cy l r a b core live star step rim
  refine ⟨PEqualNP.Outside.L_lib_2615.tag n,
    fun e => PEqualNP.Outside.L_lib_2615.Bf e.1.1.val e.1.2.val e.2,
    fun e => PEqualNP.Outside.L_lib_2615.Df e.1.1.val e.1.2.val e.2,
    fun e u v he => PEqualNP.Outside.L_lib_2615.tag_spec n e u v he,
    fun u v huv => PEqualNP.Outside.L_lib_2615.tag_unique n u v huv, ?_⟩
  intro release A
  exact (PEqualNP.Outside.L_lib_2615.comb n release).trans
    (PEqualNP.Outside.L_lib_2615_aux.main (10*n-1) (10*n-1) A
      (fun e => PEqualNP.Outside.L_lib_2615.Df e.1.1.val e.1.2.val e.2))
