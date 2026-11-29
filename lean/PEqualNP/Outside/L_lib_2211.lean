import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2211_aux

open Finset

theorem mul_sep (q j m : ℕ) :
    (q < j ∧ q*m + m ≤ j*m) ∨ q = j ∨ (j < q ∧ j*m + m ≤ q*m) := by
  rcases lt_trichotomy q j with h | h | h
  · left; refine ⟨h, ?_⟩
    calc q*m + m = (q+1)*m := by ring
      _ ≤ j*m := Nat.mul_le_mul_right m h
  · right; left; exact h
  · right; right; refine ⟨h, ?_⟩
    calc j*m + m = (j+1)*m := by ring
      _ ≤ q*m := Nat.mul_le_mul_right m h

theorem blk_eq {m j j' u u' : ℕ} (hu : u < m) (hu' : u' < m) (h : j*m + u = j'*m + u') :
    j = j' ∧ u = u' := by
  rcases mul_sep j j' m with h1 | h1 | h1
  · omega
  · subst h1; exact ⟨rfl, by omega⟩
  · omega

theorem blk_mod (m j u : ℕ) (hu : u < m) : (j*m + u) % m = u := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]

theorem blk_div (m j u : ℕ) (hu : u < m) : (j*m + u) / m = j := by
  have hm : 0 < m := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hu, Nat.zero_add]

theorem blk_decomp (m x : ℕ) : x = (x/m)*m + x % m := by
  have := Nat.div_add_mod x m
  rw [Nat.mul_comm] at this; omega

theorem ipos {c : Prop} {_ : Decidable c} {α : Sort*} {t e : α} (h : c) : ite c t e = t := by simp [h]

theorem ineg {c : Prop} {_ : Decidable c} {α : Sort*} {t e : α} (h : ¬c) : ite c t e = e := by
  simp [h]

def stp (u v : Fin 3) : ℤ := if (u.val+1)%3 = v.val then 1 else -1

def inkf (n : ℕ) : Fin 3 := Fin.ofNat 3 n

theorem inkf_val (n : ℕ) : (inkf n).val = n % 3 := rfl

theorem inkf_eq_iff (n k : ℕ) : inkf n = inkf k ↔ n % 3 = k % 3 := by
  rw [Fin.ext_iff, inkf_val, inkf_val]

theorem stp_ink (n k : ℕ) : stp (inkf n) (inkf k) = if (n+1) % 3 = k % 3 then 1 else -1 := by
  unfold stp; rw [inkf_val, inkf_val]; congr 1; simp [Nat.add_mod]

theorem stp_le (u v : Fin 3) : stp u v ≤ 1 := by unfold stp; split_ifs <;> omega

theorem stp_ge (u v : Fin 3) : -1 ≤ stp u v := by unfold stp; split_ifs <;> omega

theorem stp_face : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → d ≠ c → a ≠ d →
    stp a b + stp b c - stp d c - stp a d = 0 := by decide

theorem stp_mod : ∀ a b : Fin 3, a ≠ b → (stp a b - ((b.val:ℤ) - a.val)) % 3 = 0 := by decide


def hs (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := stp (f x y) (f (x+1) y)
def vs (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := stp (f x y) (f x (y+1))
def curl (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := hs f x y + vs f (x+1) y - hs f x (y+1) - vs f x y

def wd (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  ∑ t ∈ Finset.range 2, (hs f (x+t) y + vs f (x+2) (y+t) - hs f (x+t) (y+2) - vs f x (y+t))

theorem wd_eq_curl (f : ℕ → ℕ → Fin 3) (x y : ℕ) :
    wd f x y = curl f x y + curl f (x+1) y + curl f x (y+1) + curl f (x+1) (y+1) := by
  simp only [wd, Finset.sum_range_succ, Finset.sum_range_zero, curl, Nat.add_zero, zero_add,
    Nat.add_assoc, Nat.reduceAdd]
  ring

theorem stokes_col (f : ℕ → ℕ → Fin 3) (x Y : ℕ) :
    ∑ y ∈ range Y, curl f x y =
      hs f x 0 - hs f x Y + ∑ y ∈ range Y, vs f (x+1) y - ∑ y ∈ range Y, vs f x y := by
  induction Y with
  | zero => simp
  | succ Y ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    unfold curl; ring

theorem stokes (f : ℕ → ℕ → Fin 3) (X Y : ℕ) :
    ∑ x ∈ range X, ∑ y ∈ range Y, curl f x y =
      ∑ x ∈ range X, hs f x 0 + ∑ y ∈ range Y, vs f X y
        - ∑ x ∈ range X, hs f x Y - ∑ y ∈ range Y, vs f 0 y := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, stokes_col]
    ring

theorem sum_mul_blocks (m q : ℕ) (h : ℕ → ℤ) :
    ∑ x ∈ range (q*m), h x = ∑ j ∈ range q, ∑ t ∈ range m, h (j*m+t) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.succ_mul, Finset.sum_range_add]

theorem sum_fin_lt (s q : ℕ) (hq : q ≤ s) (g : ℕ → ℤ) :
    ∑ j ∈ range q, g j = ∑ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => j.val < q), g j.val := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun j => if j < q then g j else 0) s,
    ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega

theorem stp_odd : ∀ a b : Fin 3, stp a b % 2 = 1 := by decide

def shift (f : ℕ → ℕ → Fin 3) (x0 y0 : ℕ) : ℕ → ℕ → Fin 3 := fun x y => f (x0+x) (y0+y)

theorem hs_shift (f : ℕ → ℕ → Fin 3) (x0 y0 x y : ℕ) : hs (shift f x0 y0) x y = hs f (x0+x) (y0+y) := rfl

theorem vs_shift (f : ℕ → ℕ → Fin 3) (x0 y0 x y : ℕ) : vs (shift f x0 y0) x y = vs f (x0+x) (y0+y) := rfl

theorem curl_shift (f : ℕ → ℕ → Fin 3) (x0 y0 x y : ℕ) :
    curl (shift f x0 y0) x y = curl f (x0+x) (y0+y) := rfl

def rect (f : ℕ → ℕ → Fin 3) (x y w h : ℕ) : ℤ :=
  ∑ i ∈ range w, hs f (x+i) y + ∑ j ∈ range h, vs f (x+w) (y+j)
    - ∑ i ∈ range w, hs f (x+i) (y+h) - ∑ j ∈ range h, vs f x (y+j)

def around (f : ℕ → ℕ → Fin 3) (x y m : ℕ) : ℤ :=
  ∑ i ∈ range m, (hs f (x+i) y + vs f (x+m) (y+i) - hs f (x+i) (y+m) - vs f x (y+i))

theorem around_eq_rect (f : ℕ → ℕ → Fin 3) (x y m : ℕ) : around f x y m = rect f x y m m := by
  unfold around rect
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem wd_eq_around (f : ℕ → ℕ → Fin 3) (x y : ℕ) : wd f x y = around f x y 2 := rfl

theorem stokes_rect (f : ℕ → ℕ → Fin 3) (x y w h : ℕ) :
    ∑ i ∈ range w, ∑ j ∈ range h, curl f (x+i) (y+j) = rect f x y w h := by
  have key := stokes (shift f x y) w h
  simp only [curl_shift, hs_shift, vs_shift, Nat.add_zero] at key
  unfold rect
  rw [key]

theorem around_eq_curl (f : ℕ → ℕ → Fin 3) (x y m : ℕ) :
    around f x y m = ∑ i ∈ range m, ∑ j ∈ range m, curl f (x+i) (y+j) := by
  rw [around_eq_rect, stokes_rect]

theorem sum_stp_le (g : ℕ → ℤ) (n : ℕ) (h : ∀ i, g i ≤ 1) : ∑ i ∈ range n, g i ≤ n := by
  calc ∑ i ∈ range n, g i ≤ ∑ i ∈ range n, (1:ℤ) := Finset.sum_le_sum (fun i _ => h i)
    _ = n := by simp

theorem sum_stp_ge (g : ℕ → ℤ) (n : ℕ) (h : ∀ i, -1 ≤ g i) : -(n:ℤ) ≤ ∑ i ∈ range n, g i := by
  calc -(n:ℤ) = ∑ i ∈ range n, (-1:ℤ) := by simp
    _ ≤ ∑ i ∈ range n, g i := Finset.sum_le_sum (fun i _ => h i)

theorem rect_le (f : ℕ → ℕ → Fin 3) (x y w h : ℕ) : rect f x y w h ≤ 2*((w:ℤ)+h) := by
  unfold rect
  have h1 := sum_stp_le (fun i => hs f (x+i) y) w (fun _ => stp_le _ _)
  have h2 := sum_stp_le (fun j => vs f (x+w) (y+j)) h (fun _ => stp_le _ _)
  have h3 := sum_stp_ge (fun i => hs f (x+i) (y+h)) w (fun _ => stp_ge _ _)
  have h4 := sum_stp_ge (fun j => vs f x (y+j)) h (fun _ => stp_ge _ _)
  linarith

theorem rect_ge (f : ℕ → ℕ → Fin 3) (x y w h : ℕ) : -(2*((w:ℤ)+h)) ≤ rect f x y w h := by
  unfold rect
  have h1 := sum_stp_ge (fun i => hs f (x+i) y) w (fun _ => stp_ge _ _)
  have h2 := sum_stp_ge (fun j => vs f (x+w) (y+j)) h (fun _ => stp_ge _ _)
  have h3 := sum_stp_le (fun i => hs f (x+i) (y+h)) w (fun _ => stp_le _ _)
  have h4 := sum_stp_le (fun j => vs f x (y+j)) h (fun _ => stp_le _ _)
  linarith

theorem path_mod (g : ℕ → Fin 3) (m : ℕ) (hne : ∀ i, i < m → g i ≠ g (i+1)) :
    ∃ c : ℤ, ∑ i ∈ range m, stp (g i) (g (i+1)) = ((g m).val : ℤ) - ((g 0).val : ℤ) + 3*c := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih (fun i hi => hne i (by omega))
    obtain ⟨e, he⟩ := Int.dvd_of_emod_eq_zero (stp_mod _ _ (hne m (by omega)))
    refine ⟨c + e, ?_⟩
    rw [Finset.sum_range_succ, hc]
    linarith

theorem path_parity (g : ℕ → Fin 3) (m : ℕ) :
    ∃ c : ℤ, ∑ i ∈ range m, stp (g i) (g (i+1)) = (m:ℤ) + 2*c := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    have h1 := stp_le (g m) (g (m+1))
    have h2 := stp_ge (g m) (g (m+1))
    have h3 := stp_odd (g m) (g (m+1))
    refine ⟨c + (stp (g m) (g (m+1)) - 1)/2, ?_⟩
    rw [Finset.sum_range_succ, hc]
    push_cast
    omega

theorem rect_dvd3 (f : ℕ → ℕ → Fin 3) (x y w h : ℕ)
    (hb : ∀ i, i < w → f (x+i) y ≠ f (x+i+1) y)
    (hr : ∀ j, j < h → f (x+w) (y+j) ≠ f (x+w) (y+j+1))
    (ht : ∀ i, i < w → f (x+i) (y+h) ≠ f (x+i+1) (y+h))
    (hl : ∀ j, j < h → f x (y+j) ≠ f x (y+j+1)) :
    ∃ c : ℤ, rect f x y w h = 3*c := by
  obtain ⟨c1, e1⟩ := path_mod (fun i => f (x+i) y) w hb
  obtain ⟨c2, e2⟩ := path_mod (fun j => f (x+w) (y+j)) h hr
  obtain ⟨c3, e3⟩ := path_mod (fun i => f (x+i) (y+h)) w ht
  obtain ⟨c4, e4⟩ := path_mod (fun j => f x (y+j)) h hl
  simp only [Nat.add_zero] at e1 e2 e3 e4
  refine ⟨c1 + c2 - c3 - c4, ?_⟩
  unfold rect hs vs
  simp only [Nat.add_assoc] at e1 e2 e3 e4 ⊢
  rw [e1, e2, e3, e4]
  ring

theorem rect_even (f : ℕ → ℕ → Fin 3) (x y w h : ℕ) : ∃ c : ℤ, rect f x y w h = 2*c := by
  obtain ⟨c1, e1⟩ := path_parity (fun i => f (x+i) y) w
  obtain ⟨c2, e2⟩ := path_parity (fun j => f (x+w) (y+j)) h
  obtain ⟨c3, e3⟩ := path_parity (fun i => f (x+i) (y+h)) w
  obtain ⟨c4, e4⟩ := path_parity (fun j => f x (y+j)) h
  refine ⟨c1 + c2 - c3 - c4, ?_⟩
  unfold rect hs vs
  simp only [Nat.add_assoc] at e1 e2 e3 e4 ⊢
  rw [e1, e2, e3, e4]
  ring

theorem rect_dvd6 (f : ℕ → ℕ → Fin 3) (x y w h : ℕ)
    (hb : ∀ i, i < w → f (x+i) y ≠ f (x+i+1) y)
    (hr : ∀ j, j < h → f (x+w) (y+j) ≠ f (x+w) (y+j+1))
    (ht : ∀ i, i < w → f (x+i) (y+h) ≠ f (x+i+1) (y+h))
    (hl : ∀ j, j < h → f x (y+j) ≠ f x (y+j+1)) :
    ∃ c : ℤ, rect f x y w h = 6*c := by
  obtain ⟨a, ha⟩ := rect_dvd3 f x y w h hb hr ht hl
  obtain ⟨b, hb'⟩ := rect_even f x y w h
  exact ⟨b - a, by omega⟩

def mesh (p b x y : ℕ) : Prop := x % p ≤ b ∨ y % p ≤ b

def ProperOn (p b D : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  ∀ x, x ≤ D → ∀ y, y ≤ D → mesh p b x y →
    (x < D → mesh p b (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh p b x (y+1) → f x y ≠ f x (y+1))

theorem succ_mod_le (p x : ℕ) : (x+1) % p ≤ x % p + 1 := by
  rw [Nat.add_mod]
  calc (x % p + 1 % p) % p ≤ x % p + 1 % p := Nat.mod_le _ _
    _ ≤ x % p + 1 := Nat.add_le_add_left (Nat.mod_le _ _) _

theorem curl_zero_mesh {p b D : ℕ} {f : ℕ → ℕ → Fin 3} (hP : ProperOn p b D f) {x y : ℕ}
    (hx : x < D) (hy : y < D) (h : x % p < b ∨ y % p < b) : curl f x y = 0 := by
  have sx := succ_mod_le p x
  have sy := succ_mod_le p y
  have m00 : mesh p b x y := by rcases h with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
  have m10 : mesh p b (x+1) y := by rcases h with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
  have m01 : mesh p b x (y+1) := by rcases h with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
  have m11 : mesh p b (x+1) (y+1) := by
    rcases h with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
  unfold curl hs vs
  exact stp_face _ _ _ _
    ((hP x hx.le y hy.le m00).1 hx m10)
    ((hP (x+1) (by omega) y hy.le m10).2 hy m11)
    ((hP x hx.le (y+1) (by omega) m01).1 hx m11)
    ((hP x hx.le y hy.le m00).2 hy m01)

theorem sum_strip (b l q r : ℕ) (hr : r ≤ b) (h : ℕ → ℤ)
    (h0 : ∀ x, x < q*(b+l)+r → x % (b+l) < b → h x = 0) :
    ∑ x ∈ range (q*(b+l)+r), h x = ∑ j ∈ range q, ∑ i ∈ range l, h (j*(b+l)+b+i) := by
  rw [Finset.sum_range_add, sum_mul_blocks]
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero]
    have z1 : ∑ j ∈ range q, ∑ t ∈ range (b+0), h (j*(b+0)+t) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      apply Finset.sum_eq_zero; intro t ht
      have hj' : j < q := Finset.mem_range.mp hj
      have ht' : t < b+0 := Finset.mem_range.mp ht
      have hjq : j*(b+0) + (b+0) ≤ q*(b+0) := by
        rcases mul_sep j q (b+0) with h1 | h1 | h1 <;> omega
      apply h0 _ (by omega)
      rw [blk_mod _ _ _ ht']; omega
    have z2 : ∑ t ∈ range r, h (q*(b+0)+t) = 0 := by
      apply Finset.sum_eq_zero; intro t ht
      have ht' : t < r := Finset.mem_range.mp ht
      apply h0 _ (by omega)
      rcases Nat.eq_zero_or_pos b with hb | hb
      · omega
      · rw [blk_mod _ _ _ (by omega)]; omega
    rw [z1, z2]; rfl
  · have tail : ∑ t ∈ range r, h (q*(b+l)+t) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have ht' : t < r := Finset.mem_range.mp ht
      apply h0 _ (by omega)
      rw [blk_mod _ _ _ (by omega)]; omega
    rw [tail, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < q := Finset.mem_range.mp hj
    have hjq : j*(b+l) + (b+l) ≤ q*(b+l) := by
      rcases mul_sep j q (b+l) with h1 | h1 | h1 <;> omega
    rw [Finset.sum_range_add]
    have z : ∑ t ∈ range b, h (j*(b+l)+t) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have ht' : t < b := Finset.mem_range.mp ht
      apply h0 _ (by omega)
      rw [blk_mod _ _ _ (by omega)]; omega
    rw [z, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_assoc]

theorem region_sum_mesh {b l D : ℕ} {f : ℕ → ℕ → Fin 3} (hP : ProperOn (b+l) b D f)
    (q q' r r' : ℕ) (hr : r ≤ b) (hr' : r' ≤ b) (hX : q*(b+l)+r ≤ D) (hY : q'*(b+l)+r' ≤ D) :
    ∑ x ∈ range (q*(b+l)+r), ∑ y ∈ range (q'*(b+l)+r'), curl f x y =
      ∑ j ∈ range q, ∑ i ∈ range q', around f (j*(b+l)+b) (i*(b+l)+b) l := by
  have col : ∀ x, x < D → ∑ y ∈ range (q'*(b+l)+r'), curl f x y =
      ∑ i ∈ range q', ∑ c ∈ range l, curl f x (i*(b+l)+b+c) := by
    intro x hx
    apply sum_strip b l q' r' hr' (fun y => curl f x y)
    intro y hy hym
    exact curl_zero_mesh hP hx (by omega) (Or.inr hym)
  rw [sum_strip b l q r hr (fun x => ∑ y ∈ range (q'*(b+l)+r'), curl f x y)]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < q := Finset.mem_range.mp hj
    have hjq : j*(b+l) + (b+l) ≤ q*(b+l) := by
      rcases mul_sep j q (b+l) with h1 | h1 | h1 <;> omega
    have e : ∀ a, a ∈ range l → ∑ y ∈ range (q'*(b+l)+r'), curl f (j*(b+l)+b+a) y =
        ∑ i ∈ range q', ∑ c ∈ range l, curl f (j*(b+l)+b+a) (i*(b+l)+b+c) := by
      intro a ha
      have ha' : a < l := Finset.mem_range.mp ha
      exact col _ (by omega)
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [around_eq_curl]
  · intro x hx hxm
    apply Finset.sum_eq_zero
    intro y hy
    have hy' := Finset.mem_range.mp hy
    exact curl_zero_mesh hP (by omega) (by omega) (Or.inl hxm)

theorem rect_eq_holes {b l D : ℕ} {f : ℕ → ℕ → Fin 3} (hP : ProperOn (b+l) b D f)
    (q q' r r' : ℕ) (hr : r ≤ b) (hr' : r' ≤ b) (hX : q*(b+l)+r ≤ D) (hY : q'*(b+l)+r' ≤ D) :
    rect f 0 0 (q*(b+l)+r) (q'*(b+l)+r') =
      ∑ j ∈ range q, ∑ i ∈ range q', around f (j*(b+l)+b) (i*(b+l)+b) l := by
  rw [← region_sum_mesh hP q q' r r' hr hr' hX hY, ← stokes_rect]
  simp only [Nat.zero_add]

def inkK (K : ℕ → ℕ → ℕ) : ℕ → ℕ → Fin 3 := fun x y => inkf (x + y + K x y)

theorem inkK_h (K : ℕ → ℕ → ℕ) (x y d : ℕ) (h : K (x+1) y = K x y + d) (hd : d ≤ 1) :
    inkK K x y ≠ inkK K (x+1) y ∧ hs (inkK K) x y = 1 - 2*(d:ℤ) := by
  unfold hs inkK
  rw [Ne, inkf_eq_iff, stp_ink, h]
  constructor
  · omega
  · rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; rw [ipos (by omega)]; simp
    · have : d = 1 := by omega
      subst this; rw [ineg (by omega)]; simp

theorem inkK_v (K : ℕ → ℕ → ℕ) (x y a c : ℕ) (h : K x (y+1) + a = K x y + c)
    (hm : (c + 2*a) % 3 ≤ 1) :
    inkK K x y ≠ inkK K x (y+1) ∧ vs (inkK K) x y = 1 - 2*(((c + 2*a) % 3 : ℕ) : ℤ) := by
  unfold vs inkK
  rw [Ne, inkf_eq_iff, stp_ink]
  constructor
  · omega
  · rcases Nat.eq_zero_or_pos ((c + 2*a) % 3) with h0 | h0
    · rw [h0, ipos (by omega)]; simp
    · have h1 : (c + 2*a) % 3 = 1 := by omega
      rw [h1, ineg (by omega)]; simp

noncomputable def cnt (p : ℕ → Prop) (x : ℕ) : ℕ :=
  (@Finset.filter _ p (fun _ => Classical.propDecidable _) (range (x+1))).card

theorem cnt_succ (p : ℕ → Prop) (x : ℕ) :
    cnt p (x+1) = cnt p x + @ite _ (p (x+1)) (Classical.propDecidable _) 1 0 := by
  classical
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : p (x+1)
  · rw [ipos h, ipos h, Finset.card_insert_of_notMem]
    simp
  · rw [ineg h, ineg h]; rfl

theorem cnt_zero (p : ℕ → Prop) :
    cnt p 0 = @ite _ (p 0) (Classical.propDecidable _) 1 0 := by
  classical
  unfold cnt
  rw [Nat.zero_add, Finset.range_one, Finset.filter_singleton]
  by_cases h : p 0
  · rw [ipos h, ipos h]; rfl
  · rw [ineg h, ineg h]; rfl

theorem cnt_congr {p p' : ℕ → Prop} {x : ℕ} (h : ∀ t, t ≤ x → (p t ↔ p' t)) :
    cnt p x = cnt p' x := by
  induction x with
  | zero =>
    rw [cnt_zero, cnt_zero]
    by_cases c : p 0
    · rw [ipos c, ipos ((h 0 le_rfl).mp c)]
    · rw [ineg c, ineg (fun c' => c ((h 0 le_rfl).mpr c'))]
  | succ x ih =>
    rw [cnt_succ, cnt_succ, ih (fun t ht => h t (by omega))]
    by_cases c : p (x+1)
    · rw [ipos c, ipos ((h (x+1) le_rfl).mp c)]
    · rw [ineg c, ineg (fun c' => c ((h (x+1) le_rfl).mpr c'))]

theorem cnt_false {p : ℕ → Prop} {x : ℕ} (h : ∀ t, t ≤ x → ¬ p t) : cnt p x = 0 := by
  induction x with
  | zero => rw [cnt_zero, ineg (h 0 le_rfl)]
  | succ x ih => rw [cnt_succ, ih (fun t ht => h t (by omega)), ineg (h (x+1) le_rfl)]

theorem cnt_split {p p1 p2 : ℕ → Prop} {x : ℕ} (h : ∀ t, t ≤ x → (p t ↔ p1 t ∨ p2 t))
    (hd : ∀ t, t ≤ x → p1 t → p2 t → False) : cnt p x = cnt p1 x + cnt p2 x := by
  have step : ∀ t, t ≤ x →
      @ite _ (p t) (Classical.propDecidable _) 1 0 =
        @ite _ (p1 t) (Classical.propDecidable _) 1 0 +
        @ite _ (p2 t) (Classical.propDecidable _) 1 0 := by
    intro t ht
    by_cases c1 : p1 t
    · have c2 : ¬ p2 t := fun c2 => hd t ht c1 c2
      rw [ipos c1, ineg c2, ipos ((h t ht).mpr (Or.inl c1))]
    · by_cases c2 : p2 t
      · rw [ineg c1, ipos c2, ipos ((h t ht).mpr (Or.inr c2))]
      · rw [ineg c1, ineg c2, ineg (fun c => ((h t ht).mp c).elim c1 c2)]
  induction x with
  | zero => rw [cnt_zero, cnt_zero, cnt_zero]; exact step 0 le_rfl
  | succ x ih =>
    rw [cnt_succ, cnt_succ, cnt_succ, step (x+1) le_rfl,
      ih (fun t ht => h t (by omega)) (fun t ht => hd t (by omega))
        (fun t ht => step t (by omega))]
    omega

theorem cnt_eq_single (a x : ℕ) : cnt (fun t => t = a) x = if a ≤ x then 1 else 0 := by
  induction x with
  | zero =>
    rw [cnt_zero]
    by_cases c : 0 = a
    · rw [ipos c, ipos (by omega)]
    · rw [ineg c, ineg (by omega)]
  | succ x ih =>
    rw [cnt_succ, ih]
    by_cases c : x + 1 = a
    · rw [ipos c, ineg (by omega), ipos (by omega)]
    · rw [ineg c]
      by_cases c2 : a ≤ x
      · rw [ipos c2, ipos (by omega)]
      · rw [ineg c2, ineg (by omega)]

theorem cnt_eq_single' (a x : ℕ) (ha : 1 ≤ a) :
    cnt (fun t => t + 1 = a) x = if a ≤ x + 1 then 1 else 0 := by
  rw [cnt_congr (p' := fun t => t = a - 1) (fun t _ => by constructor <;> intro h <;> omega),
    cnt_eq_single]
  by_cases c : a ≤ x + 1
  · rw [ipos c, ipos (by omega)]
  · rw [ineg c, ineg (by omega)]

theorem cnt_shift (p : ℕ → Prop) (x : ℕ) :
    cnt p (x+1) = @ite _ (p 0) (Classical.propDecidable _) 1 0 + cnt (fun t => p (t+1)) x := by
  induction x with
  | zero => rw [cnt_succ, cnt_zero, cnt_zero]
  | succ x ih => rw [cnt_succ, ih, cnt_succ]; omega

def inkz (t : ℤ) : Fin 3 := Fin.ofNat 3 (t % 3).toNat

theorem inkz_val (t : ℤ) : ((inkz t).val : ℤ) = t % 3 := by
  have h0 : 0 ≤ t % 3 := Int.emod_nonneg t (by norm_num)
  have h3 : t % 3 < 3 := Int.emod_lt_of_pos t (by norm_num)
  have hv : (inkz t).val = (t % 3).toNat % 3 := rfl
  rw [hv]
  have := Int.toNat_of_nonneg h0
  omega

theorem stp_inkz (u v : ℤ) : stp (inkz u) (inkz v) = if (v - u) % 3 = 1 then 1 else -1 := by
  unfold stp
  have h1 := inkz_val u
  have h2 := inkz_val v
  split_ifs <;> omega

theorem stp_unit (u v : ℤ) (h : |v - u| = 1) : stp (inkz u) (inkz v) = v - u := by
  rw [stp_inkz]
  rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp h with h1 | h1
  · rw [ipos (by omega)]; omega
  · rw [ineg (by omega)]; omega

theorem inkz_ne (u v : ℤ) (h : (v - u) % 3 ≠ 0) : inkz u ≠ inkz v := by
  intro he
  have h1 := inkz_val u
  have h2 := inkz_val v
  rw [he] at h1
  omega

theorem inkz_congr (u v : ℤ) (h : (v - u) % 3 = 0) : inkz u = inkz v := by
  apply Fin.ext
  have h1 := inkz_val u
  have h2 := inkz_val v
  omega

theorem path_sum (g : ℕ → ℤ) (m : ℕ) (h : ∀ i, i < m → |g (i+1) - g i| = 1) :
    ∑ i ∈ range m, stp (inkz (g i)) (inkz (g (i+1))) = g m - g 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => h i (by omega)), stp_unit _ _ (h m (by omega))]
    ring

def br {n : ℕ} (L R : Fin (n+1) → ℕ) (j : Fin (n+1)) (x : ℕ) : Prop := L j ≤ x ∧ x ≤ R j

def msh {n : ℕ} (W H Y Z : ℕ) (L R : Fin (n+1) → ℕ) (x y : ℕ) : Prop :=
  x ≤ W ∧ y ≤ H ∧ (y ≤ Y ∨ Z ≤ y ∨ ∃ j, br L R j x)

def prp {n : ℕ} (W H Y Z : ℕ) (L R : Fin (n+1) → ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  ∀ x y, msh W H Y Z L R x y →
    (msh W H Y Z L R (x+1) y → f x y ≠ f (x+1) y) ∧
    (msh W H Y Z L R x (y+1) → f x y ≠ f x (y+1))

def windz (f : ℕ → ℕ → Fin 3) (a b Y Z : ℕ) : ℤ :=
  (∑ t ∈ range (b-a), (stp (f (a+t) Y) (f (a+t+1) Y) - stp (f (a+t) Z) (f (a+t+1) Z))) +
  (∑ t ∈ range (Z-Y), (stp (f b (Y+t)) (f b (Y+t+1)) - stp (f a (Y+t)) (f a (Y+t+1))))

def vcol (f : ℕ → ℕ → Fin 3) (Y Z x : ℕ) : ℤ :=
  ∑ t ∈ range (Z-Y), stp (f x (Y+t)) (f x (Y+t+1))

section geom

variable {n : ℕ} {W H Y Z : ℕ} {L R : Fin (n+1) → ℕ}

theorem R_mono (hLR : ∀ j, L j ≤ R j) (hgap : ∀ j : Fin n, R j.castSucc + 2 ≤ L j.succ) :
    StrictMono R := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have h1 := hgap i
  have h2 := hLR i.succ
  omega

theorem R_le_W (hRW : R (Fin.last n) = W) (hLR : ∀ j, L j ≤ R j)
    (hgap : ∀ j : Fin n, R j.castSucc + 2 ≤ L j.succ) (j : Fin (n+1)) : R j ≤ W := by
  rw [← hRW]
  exact (R_mono hLR hgap).monotone (Fin.le_last j)

theorem br_sep (hLR : ∀ j, L j ≤ R j) (hgap : ∀ j : Fin n, R j.castSucc + 2 ≤ L j.succ)
    {j j' : Fin (n+1)} (h : j < j') : R j + 2 ≤ L j' := by
  have hne : j' ≠ 0 := by
    intro h0
    rw [h0] at h
    exact absurd h (Fin.not_lt_zero j)
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne
  have h1 := hgap i
  have hle : j ≤ i.castSucc := by
    rw [Fin.le_def]
    have : j.val < i.succ.val := h
    simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢
    omega
  have h2 := (R_mono hLR hgap).monotone hle
  omega

theorem br_same (hLR : ∀ j, L j ≤ R j) (hgap : ∀ j : Fin n, R j.castSucc + 2 ≤ L j.succ)
    {j j' : Fin (n+1)} {x x' : ℕ} (h1 : br L R j x) (h2 : br L R j' x') (hx : x' ≤ x + 1)
    (hx' : x ≤ x' + 1) : j = j' := by
  rcases lt_trichotomy j j' with h | h | h
  · have := br_sep hLR hgap h
    unfold br at h1 h2
    omega
  · exact h
  · have := br_sep hLR hgap h
    unfold br at h1 h2
    omega

end geom

theorem nec {n : ℕ} {W H Y Z : ℕ} {L R : Fin (n+1) → ℕ} (hYZ : Y + 2 ≤ Z) (hZH : Z < H)
    (hRW : R (Fin.last n) = W) (hLR : ∀ j, L j ≤ R j)
    (hgap : ∀ j : Fin n, R j.castSucc + 2 ≤ L j.succ) (A B : ℕ → ℤ) (w : Fin n → ℤ)
    (hpar : ∀ x, x ≤ W → A x % 2 = ((x+Y : ℕ) : ℤ) % 2 ∧ B x % 2 = ((x+Z : ℕ) : ℤ) % 2)
    (hAB : ∀ x, x < W → |A (x+1) - A x| = 1 ∧ |B (x+1) - B x| = 1)
    (f : ℕ → ℕ → Fin 3) (hp : prp W H Y Z L R f)
    (hrow : ∀ x, x ≤ W → f x Y = inkz (A x) ∧ f x Z = inkz (B x))
    (hw : ∀ j : Fin n, windz f (R j.castSucc) (L j.succ) Y Z = 6 * w j) :
    ∃ t : Fin (n+1) → ℤ, (∀ j x, br L R j x → |B x + 6 * t j - A x| ≤ ((Z-Y : ℕ) : ℤ)) ∧
      ∀ j : Fin n, t j.succ - t j.castSucc = w j := by
  have hRW' := R_le_W hRW hLR hgap
  have eZ : Y + (Z - Y) = Z := by omega
  have mB : ∀ j x, br L R j x → ∀ y, y ≤ H → msh W H Y Z L R x y := fun j x hb y hy =>
    ⟨le_trans hb.2 (hRW' j), hy, Or.inr (Or.inr ⟨j, hb⟩)⟩
  have vedge : ∀ j x, br L R j x → ∀ t, t < Z - Y → f x (Y+t) ≠ f x (Y+t+1) := fun j x hb t ht =>
    (hp x (Y+t) (mB j x hb (Y+t) (by omega))).2 (mB j x hb (Y+t+1) (by omega))
  have vmod : ∀ j x, br L R j x → ∃ c : ℤ, vcol f Y Z x = B x - A x + 6*c := by
    intro j x hb
    have hxW : x ≤ W := le_trans hb.2 (hRW' j)
    obtain ⟨c1, e1⟩ := path_mod (fun t => f x (Y+t)) (Z-Y) (vedge j x hb)
    obtain ⟨c2, e2⟩ := path_parity (fun t => f x (Y+t)) (Z-Y)
    simp only [Nat.add_zero] at e1
    rw [eZ, (hrow x hxW).1, (hrow x hxW).2] at e1
    have e1' : vcol f Y Z x = ((inkz (B x)).val : ℤ) - ((inkz (A x)).val : ℤ) + 3*c1 := e1
    have e2' : vcol f Y Z x = ((Z-Y : ℕ) : ℤ) + 2*c2 := e2
    have hA := inkz_val (A x)
    have hB := inkz_val (B x)
    have hpx := hpar x hxW
    refine ⟨(vcol f Y Z x - (B x - A x))/6, ?_⟩
    omega
  have vbound : ∀ x, |vcol f Y Z x| ≤ ((Z-Y : ℕ) : ℤ) := by
    intro x
    rw [abs_le]
    exact ⟨sum_stp_ge (fun t => stp (f x (Y+t)) (f x (Y+t+1))) (Z-Y) (fun _ => stp_ge _ _),
      sum_stp_le (fun t => stp (f x (Y+t)) (f x (Y+t+1))) (Z-Y) (fun _ => stp_le _ _)⟩
  have vdiff : ∀ j x, br L R j x → br L R j (x+1) →
      vcol f Y Z (x+1) - vcol f Y Z x = (B (x+1) - B x) - (A (x+1) - A x) := by
    intro j x hb hb'
    have hxW : x + 1 ≤ W := le_trans hb'.2 (hRW' j)
    have faces : ∀ t, t < Z - Y → curl f x (Y+t) = 0 := by
      intro t ht
      have m00 := mB j x hb (Y+t) (by omega)
      have m10 := mB j (x+1) hb' (Y+t) (by omega)
      have m01 := mB j x hb (Y+t+1) (by omega)
      have m11 := mB j (x+1) hb' (Y+t+1) (by omega)
      unfold curl hs vs
      exact stp_face _ _ _ _ ((hp x (Y+t) m00).1 m10) ((hp (x+1) (Y+t) m10).2 m11)
        ((hp x (Y+t+1) m01).1 m11) ((hp x (Y+t) m00).2 m01)
    have st := stokes_rect f x Y 1 (Z-Y)
    rw [Finset.sum_range_one] at st
    have z : ∑ j ∈ range (Z-Y), curl f (x+0) (Y+j) = 0 :=
      Finset.sum_eq_zero (fun t ht => by rw [Nat.add_zero]; exact faces t (Finset.mem_range.mp ht))
    rw [z] at st
    unfold rect at st
    rw [Finset.sum_range_one, Finset.sum_range_one] at st
    have hb1 : hs f (x+0) Y = A (x+1) - A x := by
      unfold hs
      rw [Nat.add_zero, (hrow x (by omega)).1, (hrow (x+1) hxW).1]
      exact stp_unit _ _ (hAB x (by omega)).1
    have ht1 : hs f (x+0) (Y+(Z-Y)) = B (x+1) - B x := by
      unfold hs
      rw [Nat.add_zero, eZ, (hrow x (by omega)).2, (hrow (x+1) hxW).2]
      exact stp_unit _ _ (hAB x (by omega)).2
    have v1 : vcol f Y Z (x+1) = ∑ j ∈ range (Z-Y), vs f (x+1) (Y+j) := rfl
    have v0 : vcol f Y Z x = ∑ j ∈ range (Z-Y), vs f x (Y+j) := rfl
    rw [hb1, ht1, ← v1, ← v0] at st
    linarith
  have key : ∀ j x, br L R j x → vcol f Y Z x =
      B x - A x + 6 * ((vcol f Y Z (L j) - (B (L j) - A (L j)))/6) := by
    intro j x hb
    have base : vcol f Y Z (L j) =
        B (L j) - A (L j) + 6 * ((vcol f Y Z (L j) - (B (L j) - A (L j)))/6) := by
      obtain ⟨c, hc⟩ := vmod j (L j) ⟨le_rfl, hLR j⟩
      omega
    have ind : ∀ d, L j + d ≤ R j → vcol f Y Z (L j + d) =
        B (L j + d) - A (L j + d) + 6 * ((vcol f Y Z (L j) - (B (L j) - A (L j)))/6) := by
      intro d
      induction d with
      | zero => intro _; exact base
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have vd := vdiff j (L j + d) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        have e : L j + (d+1) = L j + d + 1 := rfl
        rw [e]
        linarith
    have h1 := ind (x - L j) (by have := hb.1; have := hb.2; omega)
    have e : L j + (x - L j) = x := by have := hb.1; omega
    rw [e] at h1
    exact h1
  refine ⟨fun j => (vcol f Y Z (L j) - (B (L j) - A (L j)))/6, ?_, ?_⟩
  · intro j x hb
    have h1 := key j x hb
    have vb := vbound x
    have e : B x + 6 * ((vcol f Y Z (L j) - (B (L j) - A (L j)))/6) - A x = vcol f Y Z x := by
      linarith
    rw [e]; exact vb
  · intro j
    have hwj := hw j
    have hab : R j.castSucc + 2 ≤ L j.succ := hgap j
    have hbW : L j.succ ≤ W := le_trans (hLR j.succ) (hRW' j.succ)
    have bot : ∑ t ∈ range (L j.succ - R j.castSucc),
        stp (f (R j.castSucc + t) Y) (f (R j.castSucc + t + 1) Y) =
        A (L j.succ) - A (R j.castSucc) := by
      have h1 := path_sum (fun t => A (R j.castSucc + t)) (L j.succ - R j.castSucc)
        (fun i hi => (hAB (R j.castSucc + i) (by omega)).1)
      simp only [Nat.add_zero] at h1
      rw [show R j.castSucc + (L j.succ - R j.castSucc) = L j.succ by omega] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [(hrow (R j.castSucc + t) (by omega)).1, (hrow (R j.castSucc + t + 1) (by omega)).1]
      rfl
    have top : ∑ t ∈ range (L j.succ - R j.castSucc),
        stp (f (R j.castSucc + t) Z) (f (R j.castSucc + t + 1) Z) =
        B (L j.succ) - B (R j.castSucc) := by
      have h1 := path_sum (fun t => B (R j.castSucc + t)) (L j.succ - R j.castSucc)
        (fun i hi => (hAB (R j.castSucc + i) (by omega)).2)
      simp only [Nat.add_zero] at h1
      rw [show R j.castSucc + (L j.succ - R j.castSucc) = L j.succ by omega] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [(hrow (R j.castSucc + t) (by omega)).2, (hrow (R j.castSucc + t + 1) (by omega)).2]
      rfl
    have hv : windz f (R j.castSucc) (L j.succ) Y Z =
        (A (L j.succ) - A (R j.castSucc)) - (B (L j.succ) - B (R j.castSucc)) +
        (vcol f Y Z (L j.succ) - vcol f Y Z (R j.castSucc)) := by
      unfold windz vcol
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, bot, top]
    have kb := key j.succ (L j.succ) ⟨le_rfl, hLR _⟩
    have ka := key j.castSucc (R j.castSucc) ⟨hLR _, le_rfl⟩
    rw [hv] at hwj
    show (vcol f Y Z (L j.succ) - (B (L j.succ) - A (L j.succ)))/6 -
      (vcol f Y Z (L j.castSucc) - (B (L j.castSucc) - A (L j.castSucc)))/6 = w j
    linarith

def midz (A B : ℕ → ℤ) (Y Z : ℕ) (c : ℤ) (x y : ℕ) : ℤ :=
  max (A x - ((y:ℤ) - Y)) (B x + 6 * c - ((Z:ℤ) - y))

noncomputable def fz (A B : ℕ → ℤ) (Y Z : ℕ) (tt : ℕ → ℤ) (x y : ℕ) : Fin 3 :=
  if y ≤ Y then inkz (A x - ((Y:ℤ) - y))
  else if Z ≤ y then inkz (B x + ((y:ℤ) - Z))
  else inkz (midz A B Y Z (tt x) x y)

theorem midz_Y (A B : ℕ → ℤ) (Y Z : ℕ) (c : ℤ) (x : ℕ) (hYZ : Y ≤ Z)
    (h : |B x + 6 * c - A x| ≤ ((Z-Y : ℕ) : ℤ)) : midz A B Y Z c x Y = A x := by
  unfold midz
  rw [abs_le] at h
  omega

theorem midz_Z (A B : ℕ → ℤ) (Y Z : ℕ) (c : ℤ) (x : ℕ) (hYZ : Y ≤ Z)
    (h : |B x + 6 * c - A x| ≤ ((Z-Y : ℕ) : ℤ)) : midz A B Y Z c x Z = B x + 6 * c := by
  unfold midz
  rw [abs_le] at h
  omega

theorem midz_v (A B : ℕ → ℤ) (Y Z : ℕ) (c : ℤ) (x y : ℕ)
    (hA : A x % 2 = ((x+Y : ℕ) : ℤ) % 2) (hB : B x % 2 = ((x+Z : ℕ) : ℤ) % 2) :
    |midz A B Y Z c x (y+1) - midz A B Y Z c x y| = 1 := by
  unfold midz
  rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)]
  push_cast
  omega

theorem midz_h (A B : ℕ → ℤ) (Y Z : ℕ) (c : ℤ) (x y : ℕ)
    (hA : A x % 2 = ((x+Y : ℕ) : ℤ) % 2) (hB : B x % 2 = ((x+Z : ℕ) : ℤ) % 2)
    (hA1 : |A (x+1) - A x| = 1) (hB1 : |B (x+1) - B x| = 1) :
    |midz A B Y Z c (x+1) y - midz A B Y Z c x y| = 1 := by
  unfold midz
  rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)] at hA1 hB1 ⊢
  push_cast at hA hB
  omega

theorem suf {n : ℕ} {W H Y Z : ℕ} {L R : Fin (n+1) → ℕ} (hYZ : Y + 2 ≤ Z)
    (hRW : R (Fin.last n) = W) (hLR : ∀ j, L j ≤ R j)
    (hgap : ∀ j : Fin n, R j.castSucc + 2 ≤ L j.succ) (A B : ℕ → ℤ) (w : Fin n → ℤ)
    (hpar : ∀ x, x ≤ W → A x % 2 = ((x+Y : ℕ) : ℤ) % 2 ∧ B x % 2 = ((x+Z : ℕ) : ℤ) % 2)
    (hAB : ∀ x, x < W → |A (x+1) - A x| = 1 ∧ |B (x+1) - B x| = 1)
    (t : Fin (n+1) → ℤ)
    (ht1 : ∀ j x, br L R j x → |B x + 6 * t j - A x| ≤ ((Z-Y : ℕ) : ℤ))
    (ht2 : ∀ j : Fin n, t j.succ - t j.castSucc = w j) :
    ∃ f : ℕ → ℕ → Fin 3, prp W H Y Z L R f ∧
      (∀ x, x ≤ W → f x Y = inkz (A x) ∧ f x Z = inkz (B x)) ∧
      ∀ j : Fin n, windz f (R j.castSucc) (L j.succ) Y Z = 6 * w j := by
  classical
  have hRW' := R_le_W hRW hLR hgap
  let jof : ℕ → Fin (n+1) := fun x => if h : ∃ j, br L R j x then Classical.choose h else 0
  have jof_eq : ∀ j x, br L R j x → jof x = j := by
    intro j x hb
    have hex : ∃ j, br L R j x := ⟨j, hb⟩
    have e : jof x = Classical.choose hex := by simp only [jof]; rw [dif_pos hex]
    rw [e]
    exact br_same hLR hgap (Classical.choose_spec hex) hb (by omega) (by omega)
  let f : ℕ → ℕ → Fin 3 := fz A B Y Z (fun x => t (jof x))
  have fbot : ∀ x y, y ≤ Y → f x y = inkz (A x - ((Y:ℤ) - y)) := by
    intro x y hy
    simp only [f, fz]; rw [ipos hy]
  have ftop : ∀ x y, Z ≤ y → f x y = inkz (B x + ((y:ℤ) - Z)) := by
    intro x y hy
    simp only [f, fz]; rw [ineg (by omega : ¬ y ≤ Y), ipos hy]
  have fmid : ∀ j x y, br L R j x → Y ≤ y → y ≤ Z → f x y = inkz (midz A B Y Z (t j) x y) := by
    intro j x y hb h1 h2
    have hin := ht1 j x hb
    rcases Nat.eq_or_lt_of_le h1 with e | h1'
    · subst e
      rw [fbot x Y le_rfl, midz_Y A B Y Z (t j) x (by omega) hin]
      apply inkz_congr; omega
    · rcases Nat.eq_or_lt_of_le h2 with e | h2'
      · subst e
        rw [ftop x y le_rfl, midz_Z A B Y y (t j) x (by omega) hin]
        apply inkz_congr; omega
      · simp only [f, fz]
        rw [ineg (by omega : ¬ y ≤ Y), ineg (by omega : ¬ Z ≤ y), jof_eq j x hb]
  have rows : ∀ x, x ≤ W → f x Y = inkz (A x) ∧ f x Z = inkz (B x) := by
    intro x _
    constructor
    · rw [fbot x Y le_rfl]; apply inkz_congr; omega
    · rw [ftop x Z le_rfl]; apply inkz_congr; omega
  refine ⟨f, ?_, rows, ?_⟩
  · intro x y hm
    constructor
    · intro hm'
      have hxW : x + 1 ≤ W := hm'.1
      have hA1 := (hAB x (by omega)).1
      have hB1 := (hAB x (by omega)).2
      rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)] at hA1 hB1
      by_cases h1 : y ≤ Y
      · rw [fbot x y h1, fbot (x+1) y h1]
        apply inkz_ne; omega
      · by_cases h2 : Z ≤ y
        · rw [ftop x y h2, ftop (x+1) y h2]
          apply inkz_ne; omega
        · obtain ⟨j, hb⟩ : ∃ j, br L R j x := by
            rcases hm.2.2 with h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact h
          obtain ⟨j', hb'⟩ : ∃ j, br L R j (x+1) := by
            rcases hm'.2.2 with h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact h
          have ej : j = j' := br_same hLR hgap hb hb' (by omega) (by omega)
          subst ej
          rw [fmid j x y hb (by omega) (by omega), fmid j (x+1) y hb' (by omega) (by omega)]
          have hh := midz_h A B Y Z (t j) x y (hpar x (by omega)).1 (hpar x (by omega)).2
            (hAB x (by omega)).1 (hAB x (by omega)).2
          rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)] at hh
          apply inkz_ne; omega
    · intro hm'
      by_cases h1 : y + 1 ≤ Y
      · rw [fbot x y (by omega), fbot x (y+1) h1]
        apply inkz_ne; push_cast; omega
      · by_cases h2 : Z ≤ y
        · rw [ftop x y h2, ftop x (y+1) (by omega)]
          apply inkz_ne; push_cast; omega
        · obtain ⟨j, hb⟩ : ∃ j, br L R j x := by
            rcases hm'.2.2 with h | h | h
            · exact absurd h h1
            · rcases hm.2.2 with g | g | g
              · omega
              · exact absurd g h2
              · exact g
            · exact h
          rw [fmid j x y hb (by omega) (by omega), fmid j x (y+1) hb (by omega) (by omega)]
          have hv := midz_v A B Y Z (t j) x y (hpar x hm.1).1 (hpar x hm.1).2
          rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)] at hv
          apply inkz_ne; omega
  · intro j
    have hab : R j.castSucc + 2 ≤ L j.succ := hgap j
    have hbW : L j.succ ≤ W := le_trans (hLR j.succ) (hRW' j.succ)
    have bot : ∑ s ∈ range (L j.succ - R j.castSucc),
        stp (f (R j.castSucc + s) Y) (f (R j.castSucc + s + 1) Y) =
        A (L j.succ) - A (R j.castSucc) := by
      have h1 := path_sum (fun s => A (R j.castSucc + s)) (L j.succ - R j.castSucc)
        (fun i hi => (hAB (R j.castSucc + i) (by omega)).1)
      simp only [Nat.add_zero] at h1
      rw [show R j.castSucc + (L j.succ - R j.castSucc) = L j.succ by omega] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := Finset.mem_range.mp hs
      rw [(rows (R j.castSucc + s) (by omega)).1, (rows (R j.castSucc + s + 1) (by omega)).1]
      rfl
    have top : ∑ s ∈ range (L j.succ - R j.castSucc),
        stp (f (R j.castSucc + s) Z) (f (R j.castSucc + s + 1) Z) =
        B (L j.succ) - B (R j.castSucc) := by
      have h1 := path_sum (fun s => B (R j.castSucc + s)) (L j.succ - R j.castSucc)
        (fun i hi => (hAB (R j.castSucc + i) (by omega)).2)
      simp only [Nat.add_zero] at h1
      rw [show R j.castSucc + (L j.succ - R j.castSucc) = L j.succ by omega] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := Finset.mem_range.mp hs
      rw [(rows (R j.castSucc + s) (by omega)).2, (rows (R j.castSucc + s + 1) (by omega)).2]
      rfl
    have col : ∀ (i : Fin (n+1)) (x : ℕ), br L R i x →
        ∑ s ∈ range (Z - Y), stp (f x (Y+s)) (f x (Y+s+1)) = B x + 6 * t i - A x := by
      intro i x hb
      have hxW : x ≤ W := le_trans hb.2 (hRW' i)
      have h1 := path_sum (fun s => midz A B Y Z (t i) x (Y+s)) (Z - Y)
        (fun s _ => midz_v A B Y Z (t i) x (Y+s) (hpar x hxW).1 (hpar x hxW).2)
      simp only [Nat.add_zero] at h1
      rw [show Y + (Z - Y) = Z by omega, midz_Y A B Y Z (t i) x (by omega) (ht1 i x hb),
        midz_Z A B Y Z (t i) x (by omega) (ht1 i x hb)] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := Finset.mem_range.mp hs
      rw [fmid i x (Y+s) hb (by omega) (by omega), fmid i x (Y+s+1) hb (by omega) (by omega)]
      rfl
    have cb := col j.succ (L j.succ) ⟨le_rfl, hLR _⟩
    have ca := col j.castSucc (R j.castSucc) ⟨hLR _, le_rfl⟩
    unfold windz
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, bot, top, cb, ca]
    have := ht2 j
    linarith

theorem stp_inst (i : ∀ R : Prop, Decidable R) (u v : Fin 3) :
    @ite _ ((u.val+1)%3 = v.val) (i _) (1:ℤ) (-1) = stp u v := by
  unfold stp; congr

end PEqualNP.Outside.L_lib_2211_aux

open PEqualNP.Outside.L_lib_2211_aux in
theorem PEqualNP.Outside.L_lib_2211 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ W H Y Z n : Nat, 0 < n → 0 < Y → Y+2 ≤ Z → Z < H →
  ∀ L R : Fin (n+1) → Nat, L 0 = 0 → R (Fin.last n) = W →
  (∀ j, L j ≤ R j) → (∀ j : Fin n, R j.castSucc + 2 ≤ L j.succ) →
  let C := Nat → Nat → Fin 3
  let bridge := fun (j : Fin (n+1)) (x : Nat) => L j ≤ x ∧ x ≤ R j
  let mesh := fun (x y : Nat) => x ≤ W ∧ y ≤ H ∧ (y ≤ Y ∨ Z ≤ y ∨ ∃ j, bridge j x)
  let proper := fun (f : C) => ∀ x y, mesh x y →
    (mesh (x+1) y → f x y ≠ f (x+1) y) ∧ (mesh x (y+1) → f x y ≠ f x (y+1))
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let wind := fun (f : C) (j : Fin n) =>
    let a := R j.castSucc
    let b := L j.succ
    (∑ t ∈ Finset.range (b-a), (step (f (a+t) Y) (f (a+t+1) Y) - step (f (a+t) Z) (f (a+t+1) Z))) +
    (∑ t ∈ Finset.range (Z-Y), (step (f b (Y+t)) (f b (Y+t+1)) - step (f a (Y+t)) (f a (Y+t+1))))
  let ink := fun (t : Int) => Fin.ofNat 3 (t % 3).toNat
  ∀ (A B : Nat → Int) (w : Fin n → Int),
    (∀ x ≤ W, A x % 2 = ((x+Y : Nat) : Int) % 2 ∧ B x % 2 = ((x+Z : Nat) : Int) % 2) →
    (∀ x < W, |A (x+1)-A x| = 1 ∧ |B (x+1)-B x| = 1) →
    ((∃ f : C, proper f ∧ (∀ x ≤ W, f x Y = ink (A x) ∧ f x Z = ink (B x)) ∧
      ∀ j, wind f j = 6*w j) ↔
     ∃ t : Fin (n+1) → Int,
       (∀ j x, bridge j x → |B x+6*t j-A x| ≤ ((Z-Y : Nat) : Int)) ∧
       ∀ j : Fin n, t j.succ - t j.castSucc = w j)) := by
  intro W H Y Z n hn hY hYZ hZH L R hL0 hRW hLR hgap C bridge mesh proper step wind ink A B w hpar hAB
  have hwind : ∀ (f : C) (j : Fin n), wind f j = windz f (R j.castSucc) (L j.succ) Y Z := by
    intro f j
    simp only [wind, step, stp_inst]
    rfl
  constructor
  · rintro ⟨f, hp, hrow, hw⟩
    exact nec hYZ hZH hRW hLR hgap A B w hpar hAB f hp hrow (fun j => by rw [← hwind]; exact hw j)
  · rintro ⟨t, ht1, ht2⟩
    obtain ⟨f, hp, hrow, hw⟩ := suf (H := H) hYZ hRW hLR hgap A B w hpar hAB t ht1 ht2
    exact ⟨f, hp, hrow, fun j => by rw [hwind]; exact hw j⟩
