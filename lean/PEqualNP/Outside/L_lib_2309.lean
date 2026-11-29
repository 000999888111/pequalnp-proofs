import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2309

abbrev Colors := Nat → Nat → Fin 3
abbrev Bits := Nat → Nat → Bool
abbrev Heights := Nat → Nat → Int

def rise (a c : Fin 3) : Int := if (a.val+1) % 3 = c.val then 1 else -1

def bit (r : Bool) : Int := if r then 1 else 0

def sign (r : Bool) : Int := 1 - 2 * bit r

def adjust (a c : Fin 3) : Int := if a = c then 0 else -2 * rise c a

def triple (a w x y z : Fin 3) : Int :=
  rise w x + rise x y + rise y z + adjust a z - adjust a w

lemma triple_sign : ∀ a w x y z : Fin 3, w ≠ x → x ≠ y → y ≠ z →
    triple a w x y z = 3 * sign (decide (triple a w x y z < 0)) := by
  decide +kernel

def word (a : Fin 3) (r : Bool) (j : Nat) : Fin 3 :=
  Fin.ofNat 3 (a.val+j*(if r then 2 else 1))

lemma anchor_word : ∀ a x y : Fin 3, a ≠ x → x ≠ y → y ≠ a →
    ∀ j : Fin 4, (if j.val = 0 then a else if j.val = 1 then x
      else if j.val = 2 then y else a) =
      word a (decide (triple a a x y a < 0)) j.val := by
  decide +kernel

lemma word_step : ∀ (a : Fin 3) (r : Bool) (j : Fin 3),
    word a r j.val ≠ word a r (j.val+1) ∧
    rise (word a r j.val) (word a r (j.val+1)) = sign r := by
  decide +kernel

lemma square_zero : ∀ w x y z : Fin 3, w ≠ x → x ≠ z → y ≠ z → w ≠ y →
  rise w x + rise x z - rise y z - rise w y = 0 := by
  decide +kernel

def alongH (f : Colors) : Heights := fun x y => rise (f x y) (f (x+1) y)

def alongV (f : Colors) : Heights := fun x y => rise (f x y) (f x (y+1))

def row (h : Heights) (x y n : Nat) := ∑ j ∈ Finset.range n, h (x+j) y

def col (v : Heights) (x y n : Nat) := ∑ j ∈ Finset.range n, v x (y+j)

def loop (h v : Heights) (x y n : Nat) :=
  row h x y n + col v (x+n) y n - row h x (y+n) n - col v x y n

lemma loop_sum (h v : Heights) (x y n : Nat) :
    loop h v x y n = ∑ j ∈ Finset.range n,
      (h (x+j) y + v (x+n) (y+j) - h (x+j) (y+n) - v x (y+j)) := by
  simp only [loop, row, col, Finset.sum_sub_distrib, Finset.sum_add_distrib]

def rect (h v : Heights) (x y m n : Nat) :=
  row h x y m + col v (x+m) y n - row h x (y+n) m - col v x y n

lemma row_strip (h v : Heights) (x y m : Nat)
    (H : ∀ i < m, h (x+i) y + v (x+i+1) y - h (x+i) (y+1) - v (x+i) y = 0) :
    row h x y m + v (x+m) y - row h x (y+1) m - v x y = 0 := by
  induction m with
  | zero => simp [row]
  | succ m ih =>
    have P := ih (fun i hi => H i (by omega))
    have Q := H m (by omega)
    simp only [row, Finset.sum_range_succ, Nat.succ_eq_add_one]
    unfold row at P
    simp only [Nat.add_assoc] at Q
    omega

lemma rectangle_zero (h v : Heights) (x y m n : Nat)
    (H : ∀ i < m, ∀ j < n,
      h (x+i) (y+j) + v (x+i+1) (y+j) - h (x+i) (y+j+1) - v (x+i) (y+j) = 0) :
    rect h v x y m n = 0 := by
  induction n with
  | zero => simp [rect, col]
  | succ n ih =>
    have P := ih (fun i hi j hj => H i hi j (by omega))
    have Q := row_strip h v x (y+n) m (fun i hi => H i hi n (by omega))
    simp only [rect, col, Finset.sum_range_succ, Nat.succ_eq_add_one, Nat.add_assoc]
    unfold rect col at P
    simp only [Nat.add_assoc] at Q
    omega

def sum3 (g : Nat → Int) (x : Nat) := g x + g (x+1) + g (x+2)

lemma sum_blocks (g : Nat → Int) (x n : Nat) :
    (∑ j ∈ Finset.range n, sum3 g (3*(x+j))) =
      ∑ j ∈ Finset.range (3*n), g (3*x+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have H : 3*(n+1) = 3*n+1+1+1 := by omega
    rw [Finset.sum_range_succ, ih, H]
    simp only [Finset.sum_range_succ, sum3]
    have H0 : 3*(x+n) = 3*x+3*n := by omega
    rw [H0]
    simp only [Nat.add_assoc]
    ring

lemma sum_diff (g : Nat → Int) (x n : Nat) :
    (∑ j ∈ Finset.range n, (g (x+j+1) - g (x+j))) = g (x+n) - g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]
    ring

def coarseH (f : Colors) (a : Fin 3) : Heights := fun x y =>
  triple a (f (3*x) (3*y)) (f (3*x+1) (3*y)) (f (3*x+2) (3*y)) (f (3*(x+1)) (3*y))

def coarseV (f : Colors) (a : Fin 3) : Heights := fun x y =>
  triple a (f (3*x) (3*y)) (f (3*x) (3*y+1)) (f (3*x) (3*y+2)) (f (3*x) (3*(y+1)))

lemma row_coarse (f : Colors) (a : Fin 3) (x y n : Nat) :
  row (coarseH f a) x y n = row (alongH f) (3*x) (3*y) (3*n) +
    adjust a (f (3*(x+n)) (3*y)) - adjust a (f (3*x) (3*y)) := by
  unfold row
  have H : ∀ j : Nat, coarseH f a (x+j) y =
      sum3 (fun k => alongH f k (3*y)) (3*(x+j)) +
      (adjust a (f (3*(x+j+1)) (3*y)) - adjust a (f (3*(x+j)) (3*y))) := by
    intro j
    have E : 3*(x+j+1) = 3*(x+j)+2+1 := by omega
    simp only [coarseH, triple, E, sum3, alongH]
    ring_nf
  simp only [H, Finset.sum_add_distrib]
  rw [sum_blocks, sum_diff (fun k => adjust a (f (3*k) (3*y)))]
  ring

lemma col_coarse (f : Colors) (a : Fin 3) (x y n : Nat) :
  col (coarseV f a) x y n = col (alongV f) (3*x) (3*y) (3*n) +
    adjust a (f (3*x) (3*(y+n))) - adjust a (f (3*x) (3*y)) := by
  unfold col
  have H : ∀ j : Nat, coarseV f a x (y+j) =
      sum3 (fun k => alongV f (3*x) k) (3*(y+j)) +
      (adjust a (f (3*x) (3*(y+j+1))) - adjust a (f (3*x) (3*(y+j)))) := by
    intro j
    have E : 3*(y+j+1) = 3*(y+j)+2+1 := by omega
    simp only [coarseV, triple, E, sum3, alongV]
    ring_nf
  simp only [H, Finset.sum_add_distrib]
  rw [sum_blocks, sum_diff (fun k => adjust a (f (3*x) (3*k)))]
  ring

lemma loop_coarse (f : Colors) (a : Fin 3) (x y n : Nat) :
    loop (coarseH f a) (coarseV f a) x y n =
    loop (alongH f) (alongV f) (3*x) (3*y) (3*n) := by
  simp only [loop, row_coarse, col_coarse, Nat.mul_add]
  ring

def netBits (h v : Bits) (x y n : Nat) :=
  ∑ j ∈ Finset.range n, (bit (h (x+j) (y+n)) + bit (v x (y+j)) -
    bit (h (x+j) y) - bit (v (x+n) (y+j)))

lemma loop_bits (h v : Bits) (H V : Heights) (x y n : Nat)
    (hb : ∀ j < n, H (x+j) y = 3 * sign (h (x+j) y))
    (ht : ∀ j < n, H (x+j) (y+n) = 3 * sign (h (x+j) (y+n)))
    (vl : ∀ j < n, V x (y+j) = 3 * sign (v x (y+j)))
    (vr : ∀ j < n, V (x+n) (y+j) = 3 * sign (v (x+n) (y+j))) :
    loop H V x y n = 6 * netBits h v x y n := by
  rw [loop_sum, netBits, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have J := Finset.mem_range.mp hj
  rw [hb j J, ht j J, vl j J, vr j J]
  unfold sign
  ring

lemma scaled_mod (p x i : Nat) (hp : 0 < p) (hi : i < 3) :
    (3*x+i) % (3*p) = 3*(x % p)+i := by
  have E : 3*x+i = (3*(x % p)+i) + (3*p)*(x/p) := by
    have H := Nat.mod_add_div x p
    calc
      3*x+i = 3*(x % p+p*(x/p))+i := by rw [H]
      _ = _ := by ring
  rw [E, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have := Nat.mod_lt x hp
  omega

def kept (p b x y : Nat) := x % (3*p) ≤ 3*b ∨ y % (3*p) ≤ 3*b

def valid (p b D : Nat) (f : Colors) :=
  ∀ x ≤ 3*D, ∀ y ≤ 3*D, kept p b x y →
    (x < 3*D → kept p b (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < 3*D → kept p b x (y+1) → f x y ≠ f x (y+1))

def rimAt (D x y : Nat) := x=0 ∨ y=0 ∨ x=3*D ∨ y=3*D

def permit (a : Fin 3) (A : Nat → Nat → Fin 3 → Bool) (x y dx dy : Nat) (r : Bool) :=
  ∀ j ≤ 3, A (3*x+j*dx) (3*y+j*dy) (word a r j) = true

lemma band (p b x : Nat) (hp : 0 < p) (hx : x % p < b) (j : Nat) (hj : j ≤ 3) :
    (3*x+j) % (3*p) ≤ 3*b := by
  by_cases H : j < 3
  · rw [scaled_mod p x j hp H]
    omega
  · have J : j = 3 := by omega
    have E : 3*x+j = 3*(x+1)+0 := by omega
    rw [E, scaled_mod p (x+1) 0 hp (by decide), Nat.add_mod]
    have X := Nat.mod_lt x hp
    by_cases P : p = 1
    · subst p
      simp [Nat.mod_one]
    · rw [Nat.mod_eq_of_lt (a := 1) (by omega : 1 < p)]
      exact Nat.mul_le_mul_left 3 (by
        have := Nat.mod_le (x % p + 1) p
        omega)

lemma axis_left (p b : Nat) : 0 % (3*p) ≤ 3*b := by simp

lemma axis_right (s p b : Nat) (hp : 0 < p) (hb : b < p) :
    (3*(s*p+b)) % (3*p) ≤ 3*b := by
  have E : (s*p+b) % p = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have H := scaled_mod p (s*p+b) 0 hp (by decide)
  simpa [E] using H.le

lemma coarse_horizontal (p b D : Nat) (f : Colors) (a : Fin 3) (hvalid : valid p b D f)
    (x y : Nat) (hx : x < D) (hy : y ≤ D)
    (hk : ∀ j ≤ 3, kept p b (3*x+j) (3*y)) :
    coarseH f a x y = 3 * sign (decide (coarseH f a x y < 0)) := by
  have H (j : Nat) (hj : j < 3) : f (3*x+j) (3*y) ≠ f (3*x+j+1) (3*y) := by
    have Q := (hvalid (3*x+j) (by omega) (3*y) (by omega) (hk j (by omega))).1
    exact Q (by omega) (by simpa [Nat.add_assoc] using hk (j+1) (by omega))
  have E : 3*(x+1) = 3*x+2+1 := by omega
  simpa [coarseH, E] using triple_sign a (f (3*x) (3*y)) (f (3*x+1) (3*y))
    (f (3*x+2) (3*y)) (f (3*x+2+1) (3*y)) (H 0 (by decide)) (H 1 (by decide))
    (H 2 (by decide))

lemma coarse_vertical (p b D : Nat) (f : Colors) (a : Fin 3) (hvalid : valid p b D f)
    (x y : Nat) (hx : x ≤ D) (hy : y < D)
    (hk : ∀ j ≤ 3, kept p b (3*x) (3*y+j)) :
    coarseV f a x y = 3 * sign (decide (coarseV f a x y < 0)) := by
  have H (j : Nat) (hj : j < 3) : f (3*x) (3*y+j) ≠ f (3*x) (3*y+j+1) := by
    have Q := (hvalid (3*x) (by omega) (3*y+j) (by omega) (hk j (by omega))).2
    exact Q (by omega) (by simpa [Nat.add_assoc] using hk (j+1) (by omega))
  have E : 3*(y+1) = 3*y+2+1 := by omega
  simpa [coarseV, E] using triple_sign a (f (3*x) (3*y)) (f (3*x) (3*y+1))
    (f (3*x) (3*y+2)) (f (3*x) (3*y+2+1)) (H 0 (by decide)) (H 1 (by decide))
    (H 2 (by decide))


def rimGood (D : Nat) (a : Fin 3) (A : Nat → Nat → Fin 3 → Bool) (f : Colors) :=
  ∀ x ≤ 3*D, ∀ y ≤ 3*D, rimAt D x y →
    A x y (f x y) = true ∧ (x % 3=0 → y % 3=0 → f x y = a)

def frame (D : Nat) (a : Fin 3) (A : Nat → Nat → Fin 3 → Bool) (h v : Bits) :=
  ∀ i < D, permit a A i 0 1 0 (h i 0) ∧ permit a A i D 1 0 (h i D) ∧
    permit a A 0 i 0 1 (v 0 i) ∧ permit a A D i 0 1 (v D i)

def Hbit (f : Colors) (a : Fin 3) : Bits := fun x y => decide (coarseH f a x y < 0)
def Vbit (f : Colors) (a : Fin 3) : Bits := fun x y => decide (coarseV f a x y < 0)

lemma hboundary (p b D : Nat) (a : Fin 3) (A : Nat → Nat → Fin 3 → Bool) (f : Colors)
    (hv : valid p b D f) (hr : rimGood D a A f)
    (x y : Nat) (hx : x < D) (hy : y ≤ D) (hk : (3*y) % (3*p) ≤ 3*b)
    (hyR : y = 0 ∨ y = D) : permit a A x y 1 0 (Hbit f a x y) := by
  have K (j : Nat) (hj : j ≤ 3) := hr (3*x+j) (by omega) (3*y) (by omega)
    (show rimAt D (3*x+j) (3*y) from by rcases hyR with rfl | rfl <;> simp [rimAt])
  have H (j : Nat) (hj : j < 3) : f (3*x+j) (3*y) ≠ f (3*x+j+1) (3*y) :=
    (hv (3*x+j) (by omega) (3*y) (by omega) (Or.inr hk)).1 (by omega) (Or.inr hk)
  have C0 : f (3*x) (3*y) = a := (K 0 (by decide)).2 (by omega) (by omega)
  have C3 : f (3*x+2+1) (3*y) = a := (K 3 (by decide)).2 (by omega) (by omega)
  have W := anchor_word a (f (3*x+1) (3*y)) (f (3*x+2) (3*y))
    (by simpa [C0] using H 0 (by decide)) (H 1 (by decide))
    (by simpa [C3] using H 2 (by decide))
  intro j hj
  have J := W ⟨j, by omega⟩
  have E : 3*(x+1) = 3*x+2+1 := by omega
  have Z : f (3*x+j) (3*y) = word a (Hbit f a x y) j := by
    unfold Hbit coarseH
    rw [E, C0, C3]
    interval_cases j <;> simpa [C0, C3] using J
  simpa [← Z] using (K j hj).1

lemma vboundary (p b D : Nat) (a : Fin 3) (A : Nat → Nat → Fin 3 → Bool) (f : Colors)
    (hv : valid p b D f) (hr : rimGood D a A f)
    (x y : Nat) (hx : x ≤ D) (hy : y < D) (hk : (3*x) % (3*p) ≤ 3*b)
    (hxR : x = 0 ∨ x = D) : permit a A x y 0 1 (Vbit f a x y) := by
  have K (j : Nat) (hj : j ≤ 3) := hr (3*x) (by omega) (3*y+j) (by omega)
    (show rimAt D (3*x) (3*y+j) from by rcases hxR with rfl | rfl <;> simp [rimAt])
  have H (j : Nat) (hj : j < 3) : f (3*x) (3*y+j) ≠ f (3*x) (3*y+j+1) :=
    (hv (3*x) (by omega) (3*y+j) (by omega) (Or.inl hk)).2 (by omega) (Or.inl hk)
  have C0 : f (3*x) (3*y) = a := (K 0 (by decide)).2 (by omega) (by omega)
  have C3 : f (3*x) (3*y+2+1) = a := (K 3 (by decide)).2 (by omega) (by omega)
  have W := anchor_word a (f (3*x) (3*y+1)) (f (3*x) (3*y+2))
    (by simpa [C0] using H 0 (by decide)) (H 1 (by decide))
    (by simpa [C3] using H 2 (by decide))
  intro j hj
  have J := W ⟨j, by omega⟩
  have E : 3*(y+1) = 3*y+2+1 := by omega
  have Z : f (3*x) (3*y+j) = word a (Vbit f a x y) j := by
    unfold Vbit coarseV
    rw [E, C0, C3]
    interval_cases j <;> simpa [C0, C3] using J
  simpa [← Z] using (K j hj).1

lemma fine_square (p b D : Nat) (f : Colors) (hv : valid p b D f) (x y : Nat)
    (hx : x < 3*D) (hy : y < 3*D)
    (k00 : kept p b x y) (k10 : kept p b (x+1) y)
    (k01 : kept p b x (y+1)) (k11 : kept p b (x+1) (y+1)) :
    alongH f x y + alongV f (x+1) y - alongH f x (y+1) - alongV f x y = 0 := by
  apply square_zero
  · exact (hv x hx.le y hy.le k00).1 hx k10
  · exact (hv (x+1) (by omega) y hy.le k10).2 hy k11
  · exact (hv x hx.le (y+1) (by omega) k01).1 hx k11
  · exact (hv x hx.le y hy.le k00).2 hy k01

lemma compare_loops (p b D : Nat) (f : Colors) (a : Fin 3)
    (hv : valid p b D f) (x y n : Nat) (hx : x+n ≤ D) (hy : y+n ≤ D)
    (kb : ∀ i ≤ 3*n, kept p b (3*x+i) (3*y))
    (kt : ∀ i ≤ 3*n, kept p b (3*x+i) (3*(y+n)))
    (kl : ∀ i ≤ 3*n, kept p b (3*x) (3*y+i))
    (kr : ∀ i ≤ 3*n, kept p b (3*(x+n)) (3*y+i)) :
    loop (alongH f) (alongV f) (3*x) (3*y) (3*n) =
    6 * netBits (Hbit f a) (Vbit f a) x y n := by
  rw [← loop_coarse f a]
  apply loop_bits
  · intro j hj
    apply coarse_horizontal p b D f a hv _ _ (by omega) (by omega)
    intro i hi
    have E : 3*(x+j)+i = 3*x+(3*j+i) := by omega
    rw [E]
    exact kb _ (by omega)
  · intro j hj
    apply coarse_horizontal p b D f a hv _ _ (by omega) (by omega)
    intro i hi
    have E : 3*(x+j)+i = 3*x+(3*j+i) := by omega
    rw [E]
    exact kt _ (by omega)
  · intro j hj
    apply coarse_vertical p b D f a hv _ _ (by omega) (by omega)
    intro i hi
    have E : 3*(y+j)+i = 3*y+(3*j+i) := by omega
    rw [E]
    exact kl _ (by omega)
  · intro j hj
    apply coarse_vertical p b D f a hv _ _ (by omega) (by omega)
    intro i hi
    have E : 3*(y+j)+i = 3*y+(3*j+i) := by omega
    rw [E]
    exact kr _ (by omega)

lemma ordinary_zero (p b D : Nat) (hp : 0 < p) (f : Colors) (a : Fin 3)
    (hv : valid p b D f) (x y : Nat) (hx : x < D) (hy : y < D)
    (hc : x % p < b ∨ y % p < b) :
    netBits (Hbit f a) (Vbit f a) x y 1 = 0 := by
  have K (i j : Nat) (hi : i ≤ 3) (hj : j ≤ 3) : kept p b (3*x+i) (3*y+j) :=
    hc.elim (fun L => Or.inl (band p b x hp L i hi))
      (fun R => Or.inr (band p b y hp R j hj))
  have Z : loop (alongH f) (alongV f) (3*x) (3*y) 3 = 0 := by
    apply rectangle_zero
    intro i hi j hj
    have E : 3*x+i+1 = 3*x+(i+1) := by omega
    have G : 3*y+j+1 = 3*y+(j+1) := by omega
    apply fine_square p b D f hv _ _ (by omega) (by omega) (K i j (by omega) (by omega))
    · rw [E]; exact K _ _ (by omega) (by omega)
    · rw [G]; exact K _ _ (by omega) (by omega)
    · rw [E, G]; exact K _ _ (by omega) (by omega)
  have E : 3*(x+1) = 3*x+3 := by omega
  have G : 3*(y+1) = 3*y+3 := by omega
  have Q := compare_loops p b D f a hv x y 1 (by omega) (by omega)
    (fun i hi => K i 0 hi (by decide))
    (fun i hi => by rw [G]; exact K i 3 hi (by decide))
    (fun i hi => K 0 i (by decide) hi)
    (fun i hi => by rw [E]; exact K 3 i (by decide) hi)
  rw [Z] at Q
  omega


def tile (a : Fin 3) (hb ht vl vr : Bool) (i j : Nat) : Fin 3 :=
  let u : Int := i
  let w : Int := j
  let z := min (u+w)
    (min (3*sign hb+3-u+w)
      (min (3*sign vl+u+3-w) (3*(sign hb+sign vr)+6-u-w)))
  ⟨((a.val : Int)+z).emod 3 |>.toNat, by
    exact (Int.toNat_lt' (by decide : 0 < (3 : Nat))).2
      (Int.emod_lt_of_pos ((a.val : Int)+z) (by decide : (0 : Int) < 3))⟩

lemma tile_edges : ∀ (a : Fin 3) (hb ht vl vr : Bool),
    bit ht + bit vl - bit hb - bit vr = 0 →
    ∀ j : Fin 4,
      tile a hb ht vl vr j.val 0 = word a hb j.val ∧
      tile a hb ht vl vr j.val 3 = word a ht j.val ∧
      tile a hb ht vl vr 0 j.val = word a vl j.val ∧
      tile a hb ht vl vr 3 j.val = word a vr j.val := by
  decide +kernel

lemma tile_proper : ∀ (a : Fin 3) (hb ht vl vr : Bool),
    bit ht + bit vl - bit hb - bit vr = 0 →
    ∀ (i : Fin 3) (j : Fin 4),
      tile a hb ht vl vr i.val j.val ≠ tile a hb ht vl vr (i.val+1) j.val ∧
      tile a hb ht vl vr j.val i.val ≠ tile a hb ht vl vr j.val (i.val+1) := by
  decide +kernel

lemma word_zero (a : Fin 3) (r : Bool) : word a r 0 = a := by
  apply Fin.ext
  simp [word, Nat.mod_eq_of_lt a.isLt]

lemma word_three (a : Fin 3) (r : Bool) : word a r 3 = a := by
  cases r <;> apply Fin.ext <;> simp [word] <;> omega

def tileAt (a : Fin 3) (h v : Bits) (x y : Nat) : Nat → Nat → Fin 3 :=
  tile a (h x y) (h x (y+1)) (v x y) (v (x+1) y)

def mesh (a : Fin 3) (h v : Bits) : Colors := fun x y =>
  if x % 3 = 0 then word a (v (x/3) (y/3)) (y % 3)
  else if y % 3 = 0 then word a (h (x/3) (y/3)) (x % 3)
  else tileAt a h v (x/3) (y/3) (x % 3) (y % 3)

lemma mesh_anchors (a : Fin 3) (h v : Bits) (x y : Nat)
    (hx : x % 3 = 0) (hy : y % 3 = 0) : mesh a h v x y = a := by
  simp [mesh, hx, hy, word_zero]

lemma mesh_h (a : Fin 3) (h v : Bits) (x y i : Nat) (hi : i ≤ 3) :
    mesh a h v (3*x+i) (3*y) = word a (h x y) i := by
  by_cases H : i = 0 ∨ i = 3
  · rcases H with rfl | rfl <;> rw [mesh_anchors a h v _ _ (by omega) (by omega)]
    · rw [word_zero]
    · rw [word_three]
  · have M : (3*x+i) % 3 = i := by omega
    have Q : (3*x+i)/3 = x := by omega
    have Y : (3*y)/3 = y := by omega
    have Z : (3*y) % 3 = 0 := by omega
    simp [mesh, M, Q, Y, Z, show i ≠ 0 by omega]

lemma mesh_v (a : Fin 3) (h v : Bits) (x y i : Nat) (hi : i ≤ 3) :
    mesh a h v (3*x) (3*y+i) = word a (v x y) i := by
  by_cases H : i = 3
  · subst i
    rw [mesh_anchors a h v _ _ (by omega) (by omega), word_three]
  · have M : (3*y+i) % 3 = i := by omega
    have Q : (3*y+i)/3 = y := by omega
    have X : (3*x)/3 = x := by omega
    have Z : (3*x) % 3 = 0 := by omega
    simp [mesh, M, Q, X, Z]

lemma mesh_tile (a : Fin 3) (h v : Bits) (x y i j : Nat) (hi : i ≤ 3) (hj : j ≤ 3)
    (hc : netBits h v x y 1 = 0) :
    mesh a h v (3*x+i) (3*y+j) = tileAt a h v x y i j := by
  have B : bit (h x (y+1)) + bit (v x y) - bit (h x y) - bit (v (x+1) y) = 0 := by
    simpa [netBits, Finset.sum_range_succ] using hc
  have S := tile_edges a (h x y) (h x (y+1)) (v x y) (v (x+1) y) B
  by_cases I0 : i = 0
  · subst i
    simpa [tileAt, mesh_v a h v x y j hj] using (S ⟨j, by omega⟩).2.2.1.symm
  by_cases I3 : i = 3
  · subst i
    have X : 3*x+3 = 3*(x+1) := by omega
    rw [X, mesh_v a h v (x+1) y j hj]
    exact (S ⟨j, by omega⟩).2.2.2.symm
  by_cases J0 : j = 0
  · subst j
    simpa [tileAt, mesh_h a h v x y i hi] using (S ⟨i, by omega⟩).1.symm
  by_cases J3 : j = 3
  · subst j
    have Y : 3*y+3 = 3*(y+1) := by omega
    rw [Y, mesh_h a h v x (y+1) i hi]
    exact (S ⟨i, by omega⟩).2.1.symm
  have I : (3*x+i) % 3 = i := by omega
  have J : (3*y+j) % 3 = j := by omega
  have X : (3*x+i)/3 = x := by omega
  have Y : (3*y+j)/3 = y := by omega
  simp [mesh, X, Y, I, J, I0, J0]

lemma tile_keep (p b x y i j : Nat) (hp : 0 < p)
    (hi : 0 < i) (hi' : i < 3) (hj : 0 < j) (hj' : j < 3)
    (hk : kept p b (3*x+i) (3*y+j)) : x % p < b ∨ y % p < b := by
  unfold kept at hk
  rw [scaled_mod p x i hp hi', scaled_mod p y j hp hj'] at hk
  omega

lemma mesh_valid (p b D : Nat) (hp : 0 < p) (a : Fin 3) (h v : Bits)
    (H : ∀ x < D, ∀ y < D, x % p < b ∨ y % p < b → netBits h v x y 1 = 0) :
    valid p b D (mesh a h v) := by
  intro x hx y hy hk
  let u := x/3
  let w := y/3
  let i := x % 3
  let j := y % 3
  have I : i < 3 := by dsimp [i]; omega
  have J : j < 3 := by dsimp [j]; omega
  have X : x = 3*u+i := by dsimp [u,i]; omega
  have Y : y = 3*w+j := by dsimp [w,j]; omega
  constructor
  · intro hx' hk'
    by_cases jz : j = 0
    · have Y0 : y = 3*w := by omega
      have X1 : x+1 = 3*u+(i+1) := by omega
      rw [Y0, X1, X, mesh_h a h v u w i (by omega), mesh_h a h v u w (i+1) (by omega)]
      exact (word_step a (h u w) ⟨i, I⟩).1
    · have K : u % p < b ∨ w % p < b := by
        by_cases iz : i = 0
        · have X1 : x+1 = 3*u+1 := by omega
          rw [X1, Y] at hk'
          exact tile_keep p b u w 1 j hp (by decide) (by decide) (by omega) J hk'
        · rw [X, Y] at hk
          exact tile_keep p b u w i j hp (by omega) I (by omega) J hk
      have C := H u (by omega) w (by omega) K
      have B : bit (h u (w+1)) + bit (v u w) - bit (h u w) - bit (v (u+1) w) = 0 := by
        simpa [netBits, Finset.sum_range_succ] using C
      have X1 : x+1 = 3*u+(i+1) := by omega
      rw [Y, X1, X, mesh_tile a h v u w i j (by omega) (by omega) C,
        mesh_tile a h v u w (i+1) j (by omega) (by omega) C]
      exact (tile_proper a (h u w) (h u (w+1)) (v u w) (v (u+1) w) B ⟨i, I⟩ ⟨j, by omega⟩).1
  · intro hy' hk'
    by_cases iz : i = 0
    · have X0 : x = 3*u := by omega
      have Y1 : y+1 = 3*w+(j+1) := by omega
      rw [X0, Y1, Y, mesh_v a h v u w j (by omega), mesh_v a h v u w (j+1) (by omega)]
      exact (word_step a (v u w) ⟨j, J⟩).1
    · have K : u % p < b ∨ w % p < b := by
        by_cases jz : j = 0
        · have Y1 : y+1 = 3*w+1 := by omega
          rw [X, Y1] at hk'
          exact tile_keep p b u w i 1 hp (by omega) I (by decide) (by decide) hk'
        · rw [X, Y] at hk
          exact tile_keep p b u w i j hp (by omega) I (by omega) J hk
      have C := H u (by omega) w (by omega) K
      have B : bit (h u (w+1)) + bit (v u w) - bit (h u w) - bit (v (u+1) w) = 0 := by
        simpa [netBits, Finset.sum_range_succ] using C
      have Y1 : y+1 = 3*w+(j+1) := by omega
      rw [X, Y1, Y, mesh_tile a h v u w i j (by omega) (by omega) C,
        mesh_tile a h v u w i (j+1) (by omega) (by omega) C]
      exact (tile_proper a (h u w) (h u (w+1)) (v u w) (v (u+1) w) B ⟨j, J⟩ ⟨i, by omega⟩).2

lemma cover_rim (D x : Nat) (hd : 0 < D) (hx : x ≤ 3*D) :
    ∃ i < D, ∃ j ≤ 3, x = 3*i+j := by
  by_cases X : x = 3*D
  · exact ⟨D-1, by omega, 3, by decide, by omega⟩
  · exact ⟨x/3, by omega, x % 3, by omega, by omega⟩

lemma mesh_rim (D : Nat) (hd : 0 < D) (a : Fin 3) (A : Nat → Nat → Fin 3 → Bool)
    (h v : Bits) (H : frame D a A h v) : rimGood D a A (mesh a h v) := by
  intro x hx y hy hr
  refine ⟨?_, mesh_anchors a h v x y⟩
  rcases hr with rfl | rfl | rfl | rfl
  · obtain ⟨i, hi, j, hj, rfl⟩ := cover_rim D y hd hy
    have P := (H i hi).2.2.1 j hj
    simpa [mesh_v a h v 0 i j hj] using P
  · obtain ⟨i, hi, j, hj, rfl⟩ := cover_rim D x hd hx
    have P := (H i hi).1 j hj
    simpa [mesh_h a h v i 0 j hj] using P
  · obtain ⟨i, hi, j, hj, rfl⟩ := cover_rim D y hd hy
    have P := (H i hi).2.2.2 j hj
    simpa [mesh_v a h v D i j hj] using P
  · obtain ⟨i, hi, j, hj, rfl⟩ := cover_rim D x hd hx
    have P := (H i hi).2.1 j hj
    simpa [mesh_h a h v i D j hj] using P

lemma coarse_mesh_h (a : Fin 3) (h v : Bits) (x y : Nat) :
    coarseH (mesh a h v) a x y = 3 * sign (h x y) := by
  have E : 3*(x+1) = 3*x+3 := by omega
  have M0 := mesh_h a h v x y 0 (by decide)
  have M1 := mesh_h a h v x y 1 (by decide)
  have M2 := mesh_h a h v x y 2 (by decide)
  have M3 := mesh_h a h v x y 3 (by decide)
  have W0 : rise (word a (h x y) 0) (word a (h x y) 1) = sign (h x y) :=
    (word_step a (h x y) ⟨0, by decide⟩).2
  have W1 : rise (word a (h x y) 1) (word a (h x y) 2) = sign (h x y) :=
    (word_step a (h x y) ⟨1, by decide⟩).2
  have W2 : rise (word a (h x y) 2) (word a (h x y) 3) = sign (h x y) :=
    (word_step a (h x y) ⟨2, by decide⟩).2
  unfold coarseH triple
  rw [E, ← Nat.add_zero (3*x), M0, M1, M2, M3]
  change rise (word a (h x y) 0) (word a (h x y) 1) +
    rise (word a (h x y) 1) (word a (h x y) 2) +
    rise (word a (h x y) 2) (word a (h x y) 3) +
    adjust a (word a (h x y) 3) - adjust a (word a (h x y) 0) = _
  rw [W0, W1, W2, word_zero, word_three]
  ring

lemma coarse_mesh_v (a : Fin 3) (h v : Bits) (x y : Nat) :
    coarseV (mesh a h v) a x y = 3 * sign (v x y) := by
  have E : 3*(y+1) = 3*y+3 := by omega
  have M0 := mesh_v a h v x y 0 (by decide)
  have M1 := mesh_v a h v x y 1 (by decide)
  have M2 := mesh_v a h v x y 2 (by decide)
  have M3 := mesh_v a h v x y 3 (by decide)
  have W0 : rise (word a (v x y) 0) (word a (v x y) 1) = sign (v x y) :=
    (word_step a (v x y) ⟨0, by decide⟩).2
  have W1 : rise (word a (v x y) 1) (word a (v x y) 2) = sign (v x y) :=
    (word_step a (v x y) ⟨1, by decide⟩).2
  have W2 : rise (word a (v x y) 2) (word a (v x y) 3) = sign (v x y) :=
    (word_step a (v x y) ⟨2, by decide⟩).2
  unfold coarseV triple
  rw [E, ← Nat.add_zero (3*y), M0, M1, M2, M3]
  change rise (word a (v x y) 0) (word a (v x y) 1) +
    rise (word a (v x y) 1) (word a (v x y) 2) +
    rise (word a (v x y) 2) (word a (v x y) 3) +
    adjust a (word a (v x y) 3) - adjust a (word a (v x y) 0) = _
  rw [W0, W1, W2, word_zero, word_three]
  ring

lemma mesh_loop (a : Fin 3) (h v : Bits) (x y n : Nat) :
    loop (alongH (mesh a h v)) (alongV (mesh a h v)) (3*x) (3*y) (3*n)
      = 6 * netBits h v x y n := by
  rw [← loop_coarse (mesh a h v) a x y n]
  exact loop_bits h v (coarseH (mesh a h v) a) (coarseV (mesh a h v) a) x y n
    (fun j _ => coarse_mesh_h a h v (x+j) y)
    (fun j _ => coarse_mesh_h a h v (x+j) (y+n))
    (fun j _ => coarse_mesh_v a h v x (y+j))
    (fun j _ => coarse_mesh_v a h v (x+n) (y+j))


lemma hole_axis (s b l : Nat) (q : Fin s) (hp : 0 < b+l) (hl : 0 < l) :
    q.val*(b+l)+b+l ≤ s*(b+l)+b ∧
    (3*(q.val*(b+l)+b)) % (3*(b+l)) ≤ 3*b ∧
    (3*(q.val*(b+l)+b+l)) % (3*(b+l)) ≤ 3*b := by
  have E : q.val*(b+l)+b+l = (q.val+1)*(b+l) := by ring
  have L : (q.val+1)*(b+l) ≤ s*(b+l) :=
    Nat.mul_le_mul_right (b+l) (Nat.succ_le_of_lt q.isLt)
  refine ⟨by omega, axis_right q.val (b+l) b hp (by omega), ?_⟩
  rw [E]
  have M : ((q.val+1)*(b+l)) % (b+l) = 0 := Nat.mul_mod_left _ _
  rw [← Nat.add_zero (3*((q.val+1)*(b+l))), scaled_mod _ _ _ hp (by decide), M]
  simp


lemma rise_fold (a c : Fin 3) (d : Decidable ((a.val+1) % 3 = c.val)) :
    @ite Int ((a.val+1) % 3 = c.val) d 1 (-1) = rise a c := by
  by_cases H : (a.val+1) % 3 = c.val <;> simp [rise, H]

lemma word_fold (a : Fin 3) (r : Bool) (j : Nat) (d : Decidable (r = true)) :
    Fin.ofNat 3 (a.val+j*(@ite Nat (r = true) d 2 1)) = word a r j := by
  by_cases H : r = true <;> simp [word, H]

lemma bit_fold (r : Bool) (d : Decidable (r = true)) :
    @ite Int (r = true) d 1 0 = bit r := by
  by_cases H : r = true <;> simp [bit, H]

lemma winding_eq (f : Colors) (x y n : Nat) :
    (∑ j ∈ Finset.range n,
      (rise (f (x+j) y) (f (x+j+1) y) + rise (f (x+n) (y+j)) (f (x+n) (y+j+1)) -
       rise (f (x+j) (y+n)) (f (x+j+1) (y+n)) - rise (f x (y+j)) (f x (y+j+1)))) =
    loop (alongH f) (alongV f) x y n :=
  (loop_sum (alongH f) (alongV f) x y n).symm

end PEqualNP.Outside.L_lib_2309


theorem PEqualNP.Outside.L_lib_2309 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : Nat, 0 < s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let keep := fun (x y : Nat) => x % (3*p) ≤ 3*b ∨ y % (3*p) ≤ 3*b
  let proper := fun (f : C) => ∀ x ≤ 3*D, ∀ y ≤ 3*D, keep x y →
    (x < 3*D → keep (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < 3*D → keep x (y+1) → f x y ≠ f x (y+1))
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : Int) else -1
  let wound := fun (f : C) (q : F) =>
    let x := 3*(q.1.val*p+b)
    let y := 3*(q.2.val*p+b)
    ∑ i ∈ Finset.range (3*l),
      (step (f (x+i) y) (f (x+i+1) y) + step (f (x+3*l) (y+i)) (f (x+3*l) (y+i+1)) -
       step (f (x+i) (y+3*l)) (f (x+i+1) (y+3*l)) - step (f x (y+i)) (f x (y+i+1)))
  let E := Nat → Nat → Bool
  let ct := fun (a : Bool) => if a then (1 : Int) else 0
  let net := fun (h v : E) (x y n : Nat) =>
    ∑ j ∈ Finset.range n, (ct (h (x+j) (y+n)) + ct (v x (y+j)) -
                            ct (h (x+j) y) - ct (v (x+n) (y+j)))
  let rim := fun (x y : Nat) => x=0 ∨ y=0 ∨ x=3*D ∨ y=3*D
  ∀ (a : Fin 3) (A : Nat → Nat → Fin 3 → Bool) (lo hi : F → Int),
    let edgeOK := fun (x y dx dy : Nat) (rev : Bool) => ∀ j ≤ 3,
      A (3*x+j*dx) (3*y+j*dy)
        (Fin.ofNat 3 (a.val + j*(if rev then 2 else 1))) = true
    ((∃ f : C, proper f ∧
        (∀ x ≤ 3*D, ∀ y ≤ 3*D, rim x y →
          A x y (f x y) = true ∧ (x % 3=0 → y % 3=0 → f x y = a)) ∧
        ∀ q, 6*lo q ≤ wound f q ∧ wound f q ≤ 6*hi q) ↔
     ∃ h v : E,
       (∀ i < D, edgeOK i 0 1 0 (h i 0) ∧ edgeOK i D 1 0 (h i D) ∧
                 edgeOK 0 i 0 1 (v 0 i) ∧ edgeOK D i 0 1 (v D i)) ∧
       (∀ x < D, ∀ y < D, x % p<b ∨ y % p<b → net h v x y 1 = 0) ∧
       ∀ q, let n := net h v (q.1.val*p+b) (q.2.val*p+b) l
            lo q ≤ n ∧ n ≤ hi q) := by
  dsimp only
  intro s b l hs hb hl a A lo hi
  let p := b+l
  let D := s*p+b
  have hp : 0 < p := by dsimp [p]; omega
  have hbp : b < p := by dsimp [p]; omega
  have hd : 0 < D := by dsimp [D]; omega
  simp only [L_lib_2309.rise_fold, L_lib_2309.winding_eq, L_lib_2309.word_fold, L_lib_2309.bit_fold]
  change
    (∃ f : L_lib_2309.Colors, L_lib_2309.valid p b D f ∧ L_lib_2309.rimGood D a A f ∧
      ∀ q : Fin s × Fin s,
        6*lo q ≤ L_lib_2309.loop (L_lib_2309.alongH f) (L_lib_2309.alongV f)
          (3*(q.1.val*p+b)) (3*(q.2.val*p+b)) (3*l) ∧
        L_lib_2309.loop (L_lib_2309.alongH f) (L_lib_2309.alongV f)
          (3*(q.1.val*p+b)) (3*(q.2.val*p+b)) (3*l) ≤ 6*hi q) ↔
    ∃ h v : L_lib_2309.Bits, L_lib_2309.frame D a A h v ∧
      (∀ x < D, ∀ y < D, x % p < b ∨ y % p < b → L_lib_2309.netBits h v x y 1 = 0) ∧
      ∀ q : Fin s × Fin s,
        lo q ≤ L_lib_2309.netBits h v (q.1.val*p+b) (q.2.val*p+b) l ∧
        L_lib_2309.netBits h v (q.1.val*p+b) (q.2.val*p+b) l ≤ hi q
  constructor
  · rintro ⟨f, hf, hr, hw⟩
    refine ⟨L_lib_2309.Hbit f a, L_lib_2309.Vbit f a, ?_, ?_, ?_⟩
    · intro i hI
      have L := L_lib_2309.axis_left p b
      have R := L_lib_2309.axis_right s p b hp hbp
      exact ⟨L_lib_2309.hboundary p b D a A f hf hr i 0 hI (by omega) (by simpa using L) (Or.inl rfl),
        L_lib_2309.hboundary p b D a A f hf hr i D hI le_rfl R (Or.inr rfl),
        L_lib_2309.vboundary p b D a A f hf hr 0 i (by omega) hI (by simpa using L) (Or.inl rfl),
        L_lib_2309.vboundary p b D a A f hf hr D i le_rfl hI R (Or.inr rfl)⟩
    · intro x hx y hy hc
      exact L_lib_2309.ordinary_zero p b D hp f a hf x y hx hy hc
    · intro q
      have X := L_lib_2309.hole_axis s b l q.1 hp (by omega)
      have Y := L_lib_2309.hole_axis s b l q.2 hp (by omega)
      have E := L_lib_2309.compare_loops p b D f a hf
        (q.1.val*p+b) (q.2.val*p+b) l X.1 Y.1
        (fun _ _ => Or.inr Y.2.1) (fun _ _ => Or.inr Y.2.2)
        (fun _ _ => Or.inl X.2.1) (fun _ _ => Or.inl X.2.2)
      have W := hw q
      rw [E] at W
      omega
  · rintro ⟨h, v, hr, hc, hw⟩
    refine ⟨L_lib_2309.mesh a h v, L_lib_2309.mesh_valid p b D hp a h v hc,
      L_lib_2309.mesh_rim D hd a A h v hr, ?_⟩
    intro q
    rw [L_lib_2309.mesh_loop]
    have W := hw q
    omega
