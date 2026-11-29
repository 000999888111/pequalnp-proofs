import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2147_aux
namespace Conservation

abbrev Colors := Nat → Nat → Fin 3
abbrev Heights := Nat → Nat → Int
def rise (a c : Fin 3) : Int := if (a.val+1) % 3 = c.val then 1 else -1

lemma square_zero : ∀ w x y z : Fin 3, w ≠ x → x ≠ z → y ≠ z → w ≠ y →
  rise w x + rise x z - rise y z - rise w y = 0 := by
  decide +kernel
def alongH (f : Colors) : Heights := fun x y => rise (f x y) (f (x+1) y)
def alongV (f : Colors) : Heights := fun x y => rise (f x y) (f x (y+1))
def row (h : Heights) (x y n : Nat) := ∑ j ∈ Finset.range n, h (x+j) y
def col (v : Heights) (x y n : Nat) := ∑ j ∈ Finset.range n, v x (y+j)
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
    simp only [row, Finset.sum_range_succ]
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
    simp only [rect, col, Finset.sum_range_succ]
    unfold rect col at P
    simp only [Nat.add_assoc] at Q
    omega
def winding (f : Colors) (x y l : Nat) := ∑ i ∈ Finset.range l,
  (alongH f (x+i) y + alongV f (x+l) (y+i) - alongH f (x+i) (y+l) - alongV f x (y+i))
lemma winding_rect (f : Colors) (x y l : Nat) :
    winding f x y l = rect (alongH f) (alongV f) x y l l := by
  simp only [winding, rect, row, col, Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma rect_hsplit (h v : Heights) (x y m k n : Nat) :
    rect h v x y (m+k) n =
      rect h v x y m n + rect h v (x+m) y k n := by
  simp only [rect, row, Finset.sum_range_add, Nat.add_assoc]
  ring
lemma rect_vsplit (h v : Heights) (x y m n k : Nat) :
    rect h v x y m (n+k) =
      rect h v x y m n + rect h v x (y+n) m k := by
  simp only [rect, col, Finset.sum_range_add, Nat.add_assoc]
  ring
def kept (p b x y : Nat) := x%p ≤ b ∨ y%p ≤ b
def Legal (p b D : Nat) (f : Colors) := ∀ x ≤ D, ∀ y ≤ D, kept p b x y →
  (x < D → kept p b (x+1) y → f x y ≠ f (x+1) y) ∧
  (y < D → kept p b x (y+1) → f x y ≠ f x (y+1))
def Frame (D : Nat) (f : Colors) := ∀ j ≤ D,
  (f j 0).val = (j+2*0)%3 ∧ (f j D).val = (j+2*D)%3 ∧
  (f 0 j).val = (0+2*j)%3 ∧ (f D j).val = (D+2*j)%3

lemma rect_kept (p b D : Nat) (f : Colors) (hf : Legal p b D f) (x y m n : Nat)
    (hx : x+m ≤ D) (hy : y+n ≤ D)
    (hk : ∀ i ≤ m, ∀ j ≤ n, kept p b (x+i) (y+j)) :
    rect (alongH f) (alongV f) x y m n = 0 := by
  apply rectangle_zero
  intro i hi j hj
  have K := hk i hi.le j hj.le
  have H := hk (i+1) (by omega) j hj.le
  have V := hk i hi.le (j+1) (by omega)
  have B := hk (i+1) (by omega) (j+1) (by omega)
  simp only [← Nat.add_assoc] at H V B
  apply square_zero
  · exact (hf _ (by omega) _ (by omega) K).1 (by omega) H
  · exact (hf _ (by omega) _ (by omega) H).2 (by omega) B
  · exact (hf _ (by omega) _ (by omega) V).1 (by omega) B
  · exact (hf _ (by omega) _ (by omega) K).2 (by omega) V
lemma rect_hfive (h v : Heights) (y n b l : Nat) :
    rect h v 0 y (2*(b+l)+b) n =
    rect h v 0 y b n + rect h v b y l n + rect h v (b+l) y b n +
    rect h v (b+l+b) y l n + rect h v (2*(b+l)) y b n := by
  have E : 2*(b+l)=b+l+b+l := by omega
  rw [E, rect_hsplit h v 0 y (b+l+b+l) b n, rect_hsplit h v 0 y (b+l+b) l n,
    rect_hsplit h v 0 y (b+l) b n, rect_hsplit h v 0 y b l n]
  simp
lemma rect_vfive (h v : Heights) (x m b l : Nat) :
    rect h v x 0 m (2*(b+l)+b) =
    rect h v x 0 m b + rect h v x b m l + rect h v x (b+l) m b +
    rect h v x (b+l+b) m l + rect h v x (2*(b+l)) m b := by
  have E : 2*(b+l)=b+l+b+l := by omega
  rw [E, rect_vsplit h v x 0 m (b+l+b+l) b, rect_vsplit h v x 0 m (b+l+b) l,
    rect_vsplit h v x 0 m (b+l) b, rect_vsplit h v x 0 m b l]
  simp

lemma conservation (b l : Nat) (hl : 0 < l) (f : Colors)
    (hf : Legal (b+l) b (2*(b+l)+b) f) :
    rect (alongH f) (alongV f) 0 0 (2*(b+l)+b) (2*(b+l)+b) =
    winding f b b l + winding f (b+l+b) b l +
    winding f (b+l+b) (b+l+b) l + winding f b (b+l+b) l := by
  let p := b+l
  let D := 2*p+b
  let R := rect (alongH f) (alongV f)
  have axis (k i : Nat) (hi : i ≤ b) : (k*p+i)%p ≤ b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp [p]; omega)]
    exact hi
  have horizontal (k : Nat) (hk : k*p+b ≤ D) : R 0 (k*p) D b = 0 := by
    apply rect_kept p b D f hf _ _ _ _ (by omega) hk
    exact fun _ _ j hj => Or.inr (axis k j hj)
  have vertical (k y : Nat) (hk : k*p+b ≤ D) (hy : y+l ≤ D) : R (k*p) y b l = 0 := by
    apply rect_kept p b D f hf _ _ _ _ hk hy
    exact fun i hi _ _ => Or.inl (axis k i hi)
  have h0 : 0*p+b ≤ D := by dsimp [D]; omega
  have h1 : 1*p+b ≤ D := by dsimp [D]; omega
  have h2 : 2*p+b ≤ D := le_rfl
  have H0 := horizontal 0 h0
  have H1 := horizontal 1 h1
  have H2 := horizontal 2 h2
  have holes (y : Nat) (hy : y+l ≤ D) :
      R 0 y D l = winding f b y l + winding f (p+b) y l := by
    have V0 := vertical 0 y h0 hy
    have V1 := vertical 1 y h1 hy
    have V2 := vertical 2 y h2 hy
    have S := rect_hfive (alongH f) (alongV f) y l b l
    simp only [Nat.zero_mul, Nat.one_mul] at V0 V1
    change R 0 y D l = R 0 y b l + R b y l l + R p y b l + R (p+b) y l l +
      R (2*p) y b l at S
    rw [V0, V1, V2] at S
    simp only [zero_add, add_zero] at S
    simpa only [winding_rect] using S
  have Q := rect_vfive (alongH f) (alongV f) 0 D b l
  change R 0 0 D D = R 0 0 D b + R 0 b D l + R 0 p D b + R 0 (p+b) D l + R 0 (2*p) D b at Q
  simp only [Nat.zero_mul, Nat.one_mul] at H0 H1
  rw [H0, H1, H2, holes b (by dsimp [D,p]; omega), holes (p+b) (by dsimp [D,p]; omega)] at Q
  change R 0 0 D D = _
  dsimp only [p] at Q
  linarith only [Q]

lemma rim_zero (D : Nat) (f : Colors) (hr : Frame D f) :
    rect (alongH f) (alongV f) 0 0 D D = 0 := by
  rw [← winding_rect]
  unfold winding
  apply Finset.sum_eq_zero
  intro j hj
  have h := Finset.mem_range.mp hj
  have A := hr j h.le
  have B := hr (j+1) (by omega)
  simp only [Nat.zero_add] at *
  simp only [alongH, alongV, rise, A.1, A.2.1, A.2.2.1, A.2.2.2,
    B.1, B.2.1, B.2.2.1, B.2.2.2]
  split_ifs <;> omega
lemma winding_cap (f : Colors) (x y l : Nat) : winding f x y l ≤ 4*(l:Int) := by
  unfold winding
  calc
    _ ≤ ∑ _i ∈ Finset.range l, (4:Int) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [alongH, alongV, rise]
      split_ifs <;> omega
    _ = _ := by simp [mul_comm]
lemma impossible (b t : Nat) (ht : 0 < t) (f : Colors)
    (hf : Legal (b+3*t) b (2*(b+3*t)+b) f) (hr : Frame (2*(b+3*t)+b) f)
    (h10 : winding f (b+3*t+b) b (3*t) = -6*(t:Int))
    (h11 : winding f (b+3*t+b) (b+3*t+b) (3*t) = -6*(t:Int))
    (h01 : winding f b (b+3*t+b) (3*t) = -6*(t:Int)) : False := by
  have C := conservation b (3*t) (by omega) f hf
  rw [rim_zero _ f hr, h10, h11, h01] at C
  have U := winding_cap f b b (3*t)
  omega
lemma rise_fold (a c : Fin 3) (d : Decidable ((a.val+1)%3 = c.val)) :
    @ite Int ((a.val+1)%3 = c.val) d 1 (-1) = rise a c := by
  by_cases e : (a.val+1)%3 = c.val <;> simp [rise,e]
end Conservation

namespace Witness
abbrev Colors := Nat → Nat → Fin 3
def ramp (l a x : Nat) := min (x-a) l
def band (b p y : Nat) : Prop := p ≤ y ∧ y ≤ p+b
local instance (b p y : Nat) : Decidable (band b p y) := by unfold band; infer_instance
def insideStep (l a x : Nat) : Prop := a ≤ x ∧ x < a+l
local instance (l a x : Nat) : Decidable (insideStep l a x) := by unfold insideStep; infer_instance
def stripe (b p l a x y : Nat) := if band b p y then ramp l a x else 0
def active (b p l a x y : Nat) : Prop := band b p y ∧ insideStep l a x
local instance (b p l a x y : Nat) : Decidable (active b p l a x y) := by unfold active; infer_instance
def keep (b p x y : Nat) : Prop := x % p ≤ b ∨ y % p ≤ b

def color (b t : Nat) (east : Bool) (x y : Nat) : Fin 3 :=
  let l := 3*t
  let p := b+l
  Fin.ofNat 3 (x+2*y + stripe b p l b x y +
    (if east then stripe b p l (p+b) x y else 0) + 2*stripe b p l b y x)
abbrev hx := Conservation.alongH
abbrev vy := Conservation.alongV
lemma rampStep (l a x : Nat) :
    ramp l a (x+1) = ramp l a x + if insideStep l a x then 1 else 0 := by
  unfold ramp insideStep
  split <;> omega
lemma stripeStep (b p l a x y : Nat) :
    stripe b p l a (x+1) y = stripe b p l a x y + if active b p l a x y then 1 else 0 := by
  by_cases h : band b p y
  · simp [stripe, active, h, rampStep]
  · simp [stripe, active, h]
lemma holeFirst {b l x : Nat} (lo : b < x) (hi : x < b+l) :
    b < x % (b+l) := by rwa [Nat.mod_eq_of_lt hi]
lemma holeSecond {b l x : Nat} (lo : b+l+b < x) (hi : x < 2*(b+l)) :
    b < x % (b+l) := by
  have he : x = (x-(b+l)) + (b+l) := by omega
  have hr : x-(b+l) < b+l := by omega
  calc
    b < x-(b+l) := by omega
    _ = x % (b+l) := by
      conv_rhs => rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

lemma stripeAcross (b t a x y : Nat) (ht : 0 < t)
    (ha : a = b ∨ a=b+3*t+b)
    (h0 : keep b (b+3*t) x y) (h1 : keep b (b+3*t) x (y+1)) :
    stripe b (b+3*t) (3*t) a x (y+1) % 3 =
      stripe b (b+3*t) (3*t) a x y % 3 := by
  have noCross (xin : a < x ∧ x < a+3*t) :
      band b (b+3*t) y ↔ band b (b+3*t) (y+1) := by
    have hx : b < x % (b+3*t) := by
      rcases ha with rfl | rfl
      · exact holeFirst xin.1 xin.2
      · exact holeSecond xin.1 (by omega)
    have hy0 := h0.resolve_left (by omega : ¬ x % (b+3*t) ≤ b)
    have hy1 := h1.resolve_left (by omega : ¬ x % (b+3*t) ≤ b)
    constructor
    · intro hy
      by_contra hbad
      have hb : y+1=b+3*t+b+1 := by unfold band at hy hbad; omega
      have h := holeSecond (b:=b) (l:=3*t) (x:=y+1) (by omega) (by omega)
      omega
    · intro hy
      by_contra hbad
      have hb : y+1=b+3*t := by unfold band at hy hbad; omega
      have h := holeFirst (b:=b) (l:=3*t) (x:=y) (by omega) (by omega)
      omega
  by_cases hx : a < x ∧ x < a+3*t
  · unfold stripe
    have h := noCross hx
    by_cases hy : band b (b+3*t) y
    · simp [hy, h.mp hy]
    · have hn : ¬ band b (b+3*t) (y+1) := fun h1 => hy (h.mpr h1)
      simp [hy,hn]
  · have hz : ramp (3*t) a x % 3 = 0 := by unfold ramp; omega
    unfold stripe
    split <;> split <;> simp_all
lemma keepSwap {b p x y : Nat} (h : keep b p x y) : keep b p y x := h.symm

lemma hedge (b t x y : Nat) (east : Bool) (ht : 0 < t)
    (h0 : keep b (b+3*t) x y) (h1 : keep b (b+3*t) (x+1) y) :
    let F := color b t east
    let flip := active b (b+3*t) (3*t) b x y ∨
      (east = true ∧ active b (b+3*t) (3*t) (b+3*t+b) x y)
    F x y ≠ F (x+1) y ∧ hx F x y = if flip then -1 else 1 := by
  dsimp only
  have hc := stripeAcross b t b y x ht (Or.inl rfl) (keepSwap h0) (keepSwap h1)
  have hA := stripeStep b (b+3*t) (3*t) b x y
  have hB := stripeStep b (b+3*t) (3*t) (b+3*t+b) x y
  have sep : ¬ (active b (b+3*t) (3*t) b x y ∧ active b (b+3*t) (3*t) (b+3*t+b) x y) := by
    unfold active insideStep
    omega
  constructor
  · intro e
    have ev := congrArg Fin.val e
    simp only [color, Fin.val_ofNat] at ev
    cases east <;> by_cases ha : active b (b+3*t) (3*t) b x y <;>
      by_cases hb : active b (b+3*t) (3*t) (b+3*t+b) x y <;>
      simp_all <;> omega
  · unfold hx Conservation.alongH Conservation.rise
    simp only [color, Fin.val_ofNat]
    cases east <;> by_cases ha : active b (b+3*t) (3*t) b x y <;>
      by_cases hb : active b (b+3*t) (3*t) (b+3*t+b) x y <;>
      simp_all <;> omega
lemma vedge (b t x y : Nat) (east : Bool) (ht : 0 < t)
    (h0 : keep b (b+3*t) x y) (h1 : keep b (b+3*t) x (y+1)) :
    let F := color b t east
    F x y ≠ F x (y+1) ∧
      vy F x y = if active b (b+3*t) (3*t) b y x then 1 else -1 := by
  dsimp only
  have hA := stripeAcross b t b x y ht (Or.inl rfl) h0 h1
  have hB := stripeAcross b t (b+3*t+b) x y ht (Or.inr rfl) h0 h1
  have hc := stripeStep b (b+3*t) (3*t) b y x
  constructor
  · intro e
    have ev := congrArg Fin.val e
    simp only [color, Fin.val_ofNat] at ev
    cases east <;> by_cases ha : active b (b+3*t) (3*t) b y x <;>
      simp_all <;> omega
  · unfold vy Conservation.alongV Conservation.rise
    simp only [color, Fin.val_ofNat]
    cases east <;> by_cases ha : active b (b+3*t) (3*t) b y x <;>
      simp_all <;> omega
lemma axisKeep (b t k r : Nat) (ht : 0 < t) (hr : r ≤ b) :
    (k*(b+3*t)+r) % (b+3*t) ≤ b := by
  rw [Nat.mul_comm k (b+3*t), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r < b+3*t)]
  exact hr
lemma rimStripe (b t a x y : Nat) (ht : 0 < t)
    (ha : a=b ∨ a=b+3*t+b)
    (rim : x=0 ∨ x=2*(b+3*t)+b ∨ y=0 ∨ y=2*(b+3*t)+b) :
    stripe b (b+3*t) (3*t) a x y % 3 = 0 := by
  unfold stripe ramp
  rcases rim with rfl | rfl | rfl | rfl <;> split <;> unfold band at * <;> omega

lemma rimColor (b t x y : Nat) (east : Bool) (ht : 0 < t)
    (rim : x=0 ∨ x=2*(b+3*t)+b ∨ y=0 ∨ y=2*(b+3*t)+b) :
    (color b t east x y).val = (x+2*y)%3 := by
  have swapped : y=0 ∨ y=2*(b+3*t)+b ∨ x=0 ∨ x=2*(b+3*t)+b := by tauto
  have a := rimStripe b t b x y ht (Or.inl rfl) rim
  have c := rimStripe b t (b+3*t+b) x y ht (Or.inr rfl) rim
  have v := rimStripe b t b y x ht (Or.inl rfl) swapped
  simp only [color, Fin.val_ofNat]
  cases east <;> simp <;> omega

lemma holeH (b t i : Nat) (r s : Fin 2) (upper east : Bool) (ht : 0 < t) (hi : i < 3*t) :
    let p := b+3*t
    let x := r.val*p+b+i
    let y := s.val*p+b+(if upper then 3*t else 0)
    hx (color b t east) x y =
      if (r = 0 ∨ east = true) ∧ ((s = 0 ∧ upper = true) ∨ (s = 1 ∧ upper = false))
      then -1 else 1 := by
  dsimp only
  have hy : (s.val*(b+3*t)+b+(if upper then 3*t else 0)) % (b+3*t) ≤ b := by
    cases upper
    · simpa using axisKeep b t s.val b ht (by omega)
    · simp
      rw [show (s.val*(b+3*t)+b+3*t) = (s.val+1)*(b+3*t)+0 by ring]
      exact axisKeep b t (s.val+1) 0 ht (by omega)
  rw [(hedge b t _ _ east ht (Or.inr hy) (Or.inr hy)).2]
  fin_cases r <;> fin_cases s <;> cases upper <;> cases east <;>
    simp [active, band, insideStep] <;> omega
lemma holeV (b t i : Nat) (r s : Fin 2) (right east : Bool) (ht : 0 < t) (hi : i < 3*t) :
    let p := b+3*t
    let x := r.val*p+b+(if right then 3*t else 0)
    let y := s.val*p+b+i
    vy (color b t east) x y =
      if s = 0 ∧ ((r = 0 ∧ right = true) ∨ (r = 1 ∧ right = false))
      then 1 else -1 := by
  dsimp only
  have hx : (r.val*(b+3*t)+b+(if right then 3*t else 0)) % (b+3*t) ≤ b := by
    cases right
    · simpa using axisKeep b t r.val b ht (by omega)
    · simp
      rw [show (r.val*(b+3*t)+b+3*t) = (r.val+1)*(b+3*t)+0 by ring]
      exact axisKeep b t (r.val+1) 0 ht (by omega)
  rw [(vedge b t _ _ east ht (Or.inl hx) (Or.inl hx)).2]
  fin_cases r <;> fin_cases s <;> cases right <;>
    simp [active, band, insideStep] <;> omega

lemma holeWind (b t : Nat) (r s : Fin 2) (east : Bool) (ht : 0 < t) :
    let turns : Int := 2 * (if s = 0 then (if r = 0 then 1 else -1) else 0) +
      2 * (if r = 0 ∨ east = true then (if s = 0 then 1 else -1) else 0)
    Conservation.winding (color b t east) (r.val*(b+3*t)+b) (s.val*(b+3*t)+b) (3*t) =
      (3*(t:Int)) * turns := by
  let turns : Int := 2 * (if s = 0 then (if r = 0 then 1 else -1) else 0) +
    2 * (if r = 0 ∨ east = true then (if s = 0 then 1 else -1) else 0)
  change _ = (3*(t:Int)) * turns
  unfold Conservation.winding
  calc
    _ = ∑ _i ∈ Finset.range (3*t), turns := by
      apply Finset.sum_congr rfl
      intro i hi
      have ii := Finset.mem_range.mp hi
      have hb := holeH b t i r s false east ht ii
      have hu := holeH b t i r s true east ht ii
      have hr := holeV b t i r s true east ht ii
      have hl := holeV b t i r s false east ht ii
      simp [hx, vy] at hb hu hr hl
      rw [hb,hu,hr,hl]
      fin_cases r <;> fin_cases s <;> cases east <;> decide
    _ = _ := by simp [mul_comm]
end Witness

abbrev Legal (b t : Nat) := Conservation.Legal (b+3*t) b (2*(b+3*t)+b)
abbrev Pinned (b t : Nat) := Conservation.Frame (2*(b+3*t)+b)
noncomputable def retained (b t : Nat) (f : Witness.Colors) (i : Fin 3) : Int :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let q := i.succ
  let p := b+3*t
  let xy := if q = 0 then ((0,0) : Nat × Nat) else if q = 1 then (1,0)
    else if q = 2 then (1,1) else (0,1)
  Conservation.winding f (xy.1*p+b) (xy.2*p+b) (3*t)
def Feasible (b t : Nat) (w : Fin 3 → Int) : Prop :=
  ∃ f : Witness.Colors, Legal b t f ∧ Pinned b t f ∧ ∀ i, retained b t f i = 6*w i
noncomputable def profile (t : Nat) (zeroAt i : Fin 3) : Int :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  if i = zeroAt then 0 else -(t:Int)
theorem feasibleColor (b t : Nat) (ht : 0 < t) (east : Bool) :
    Feasible b t (profile t (if east then 0 else 1)) := by
  refine ⟨Witness.color b t east, ?_, ?_, ?_⟩
  · intro x hx y hy h
    exact ⟨fun _ hnext => (Witness.hedge b t x y east ht h hnext).1,
      fun _ hnext => (Witness.vedge b t x y east ht h hnext).1⟩
  · intro j hj
    exact ⟨Witness.rimColor b t j 0 east ht (Or.inr (Or.inr (Or.inl rfl))),
      Witness.rimColor b t j _ east ht (Or.inr (Or.inr (Or.inr rfl))),
      Witness.rimColor b t 0 j east ht (Or.inl rfl),
      Witness.rimColor b t _ j east ht (Or.inr (Or.inl rfl))⟩
  · intro i
    fin_cases i <;> cases east
    · simpa [retained, profile, mul_comm, mul_left_comm, mul_assoc] using (Witness.holeWind b t 1 0 false ht)
    · simpa [retained, profile, mul_comm, mul_left_comm, mul_assoc] using (Witness.holeWind b t 1 0 true ht)
    · simpa [retained, profile, mul_comm, mul_left_comm, mul_assoc] using (Witness.holeWind b t 1 1 false ht)
    · simpa [retained, profile, mul_comm, mul_left_comm, mul_assoc] using (Witness.holeWind b t 1 1 true ht)
    · simpa [retained, profile, mul_comm, mul_left_comm, mul_assoc] using (Witness.holeWind b t 0 1 false ht)
    · simpa [retained, profile, mul_comm, mul_left_comm, mul_assoc] using (Witness.holeWind b t 0 1 true ht)

theorem noMin (b t : Nat) (ht : 0 < t) :
    ¬ Feasible b t (fun i => min (profile t 1 i) (profile t 0 i)) := by
  rintro ⟨f, hf, hr, hw⟩
  apply Conservation.impossible b t ht f hf hr
  case' h10 => have W := hw 0
  case' h11 => have W := hw 1
  case' h01 => have W := hw 2
  all_goals
    simpa [retained, profile, min_def, ht.ne', show 0 ≤ (t:Int) by omega] using W

def val {n : Nat} (w : Fin 3 → Int) (h : Fin n → Int) (i : Option (Fin 3 ⊕ Fin n)) : Int :=
  i.elim 0 (Sum.elim w h)
theorem valMin {n} (w v : Fin 3 → Int) (h k : Fin n → Int) (i : Option (Fin 3 ⊕ Fin n)) :
    val (fun a => min (w a) (v a)) (fun a => min (h a) (k a)) i =
      min (val w h i) (val v k i) := by
  cases i with
  | none => simp [val]
  | some a => cases a <;> rfl
theorem minDiff {a b c d z : Int} (ha : a-b ≤ z) (hc : c-d ≤ z) :
    min a c - min b d ≤ z := by
  by_cases hbd : b ≤ d
  · rw [min_eq_left hbd]
    have h := min_le_left a c
    omega
  · rw [min_eq_right (by omega : d ≤ b)]
    have h := min_le_right a c
    omega

end PEqualNP.Outside.L_lib_2147_aux

open PEqualNP.Outside.L_lib_2147_aux

theorem PEqualNP.Outside.L_lib_2147 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ b t : Nat, 0 < b → 0 < t →
  let l := 3*t
  let s := 2
  let p := b+l
  let D := s*p+b
  let F := Fin 4
  let coord := fun (q : F) =>
    if q = 0 then ((0,0) : Nat × Nat) else if q = 1 then (1,0) else if q = 2 then (1,1) else (0,1)
  let C := Nat → Nat → Fin 3
  let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : Int) else -1
  let hx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let vy := fun (f : C) x y => step (f x y) (f x (y+1))
  let rim := fun (x y : Nat) => ((x+2*y) % 3)
  let wound := fun (f : C) (q : F) =>
    let x := (coord q).1*p+b
    let y := (coord q).2*p+b
    ∑ i ∈ Finset.range l,
      (hx f (x+i) y + vy f (x+l) (y+i) - hx f (x+i) (y+l) - vy f x (y+i))
  let feasible := fun (w : Fin 3 → Int) => ∃ f : C, legal f ∧
    (∀ j ≤ D, (f j 0).val = rim j 0 ∧ (f j D).val = rim j D ∧
      (f 0 j).val = rim 0 j ∧ (f D j).val = rim D j) ∧
    ∀ i : Fin 3, wound f i.succ = 6*w i
  let a := fun (i : Fin 3) => if i = 1 then (0 : Int) else -(t : Int)
  let c := fun (i : Fin 3) => if i = 0 then (0 : Int) else -(t : Int)
  feasible a ∧ feasible c ∧ ¬feasible (fun i => min (a i) (c i)) ∧
  ¬∃ (n : Nat) (R : Option (Fin 3 ⊕ Fin n) → Option (Fin 3 ⊕ Fin n) → Int → Prop),
    ∀ w : Fin 3 → Int, feasible w ↔ ∃ h : Fin n → Int,
      let val := fun (i : Option (Fin 3 ⊕ Fin n)) => i.elim (0 : Int) (Sum.elim w h)
      ∀ i j z, R i j z → val j - val i ≤ z) := by
  dsimp only
  intro b t hb ht
  have ha := feasibleColor b t ht false
  have hc := feasibleColor b t ht true
  simp only [Bool.false_eq_true, ite_false] at ha
  simp only [ite_true] at hc
  simp only [Conservation.rise_fold]
  have hmin := noMin b t ht
  refine ⟨ha, hc, hmin, ?_⟩
  rintro ⟨n, R, characterization⟩
  obtain ⟨h, hh⟩ := (characterization _).mp ha
  obtain ⟨k, hk⟩ := (characterization _).mp hc
  apply hmin
  apply (characterization _).mpr
  refine ⟨fun i => min (h i) (k i), ?_⟩
  intro i j z hij
  change val (fun i => min _ _) (fun i => min (h i) (k i)) j -
    val (fun i => min _ _) (fun i => min (h i) (k i)) i ≤ z
  rw [valMin, valMin]
  exact minDiff (hh i j z hij) (hk i j z hij)
