import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2322_aux
open Finset
def GoodZ (k : ℕ) (z : Fin (2*k) → ℤ) : Prop :=
  (∀ i, -1 ≤ z i ∧ z i ≤ 1) ∧ ∑ i, z i = 0 ∧
    ∀ P : Finset (Fin (2*k)), ∑ i ∈ P, z i ≤ (k : ℤ) - 1

noncomputable def stp (a c : Fin 3) : ℤ :=
  @ite ℤ ((a.val+1) % 3 = c.val) (Classical.propDecidable _) 1 (-1)

lemma stp_eq (a c : Fin 3) : stp a c = if (a.val+1) % 3 = c.val then 1 else -1 := by
  unfold stp
  split_ifs <;> rfl

lemma stp_le (a c : Fin 3) : stp a c ≤ 1 := by
  rw [stp_eq]; split_ifs <;> norm_num

lemma le_stp (a c : Fin 3) : -1 ≤ stp a c := by
  rw [stp_eq]; split_ifs <;> norm_num

lemma stp_plaq (a b c d : Fin 3) (h1 : a ≠ b) (h2 : b ≠ d) (h3 : a ≠ c) (h4 : c ≠ d) :
    stp a b + stp b d - stp c d - stp a c = 0 := by
  simp only [stp_eq]
  revert a b c d
  decide

lemma stp_succ (x : ℕ) : stp ⟨x % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨(x+1) % 3, Nat.mod_lt _ (by norm_num)⟩ = 1 := by
  rw [stp_eq]
  simp only
  simp

noncomputable def hs (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := stp (f x y) (f (x+1) y)
noncomputable def vs (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := stp (f x y) (f x (y+1))
noncomputable def pl (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  hs f x y + vs f (x+1) y - hs f x (y+1) - vs f x y
noncomputable def VV (f : ℕ → ℕ → Fin 3) (x m : ℕ) : ℤ := ∑ y ∈ Finset.range m, vs f x y

lemma col_sum (f : ℕ → ℕ → Fin 3) (x m : ℕ) :
    ∑ y ∈ Finset.range m, pl f x y = hs f x 0 - hs f x m + VV f (x+1) m - VV f x m := by
  have h := Finset.sum_range_sub' (fun y => hs f x y) m
  simp only [Finset.sum_sub_distrib] at h
  unfold pl VV
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

lemma VV_le (f : ℕ → ℕ → Fin 3) (x m m' : ℕ) (h : m ≤ m') :
    VV f x m' - VV f x m ≤ (m' : ℤ) - m := by
  unfold VV
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have : ∑ y ∈ Finset.range d, vs f x (m + y) ≤ ∑ y ∈ Finset.range d, (1 : ℤ) :=
    Finset.sum_le_sum (fun y _ => stp_le _ _)
  simp at this
  push_cast
  linarith

lemma VV_le' (f : ℕ → ℕ → Fin 3) (x m : ℕ) : VV f x m ≤ m := by
  have := VV_le f x 0 m (Nat.zero_le _)
  simp [VV] at this
  simpa [VV] using this

lemma region_ge (f : ℕ → ℕ → Fin 3) (φ : ℕ → ℕ) (hφ : Monotone φ) :
    ∀ n m, (∀ x < n, φ x ≤ m) →
      (∑ x ∈ Finset.range n, (hs f x 0 : ℤ)) - n + VV f n m - m ≤
        ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (φ x), pl f x y := by
  intro n
  induction n with
  | zero =>
    intro m _
    have := VV_le' f 0 m
    simp
    linarith
  | succ n ih =>
    intro m hm
    have h1 := ih (φ n) (fun x hx => hφ (by omega))
    have h2 := VV_le f (n+1) (φ n) m (hm n (by omega))
    have h3 := stp_le (f n (φ n)) (f (n+1) (φ n))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, col_sum]
    unfold hs at *
    push_cast
    linarith

lemma region_eq (f : ℕ → ℕ → Fin 3) (n m : ℕ) :
    ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range m, pl f x y =
      (∑ x ∈ Finset.range n, (hs f x 0 - hs f x m)) + VV f n m - VV f 0 m := by
  simp only [col_sum]
  have e : ∀ x, hs f x 0 - hs f x m + VV f (x+1) m - VV f x m
      = (hs f x 0 - hs f x m) + (VV f (x+1) m - VV f x m) := fun x => by ring
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_range_sub (fun x => VV f x m)]
  ring

lemma dm (p k r : ℕ) (h : r < p) : (k*p+r) % p = r ∧ (k*p+r) / p = k := by
  constructor
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  · have hp : 0 < p := by omega
    rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h, zero_add]

lemma mul_le_s (p k s : ℕ) (h : k < s) : k*p + p ≤ s*p := by
  have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  exact this

lemma mul_le_s' (p k s : ℕ) (h : k ≤ s) : k*p ≤ s*p := Nat.mul_le_mul_right p h

def Lg (b D : ℕ) (f : ℕ → ℕ → Fin 3) : Prop := ∀ x ≤ D, ∀ y ≤ D, (x % (b+2) ≤ b ∨ y % (b+2) ≤ b) →
    (x < D → ((x+1) % (b+2) ≤ b ∨ y % (b+2) ≤ b) → f x y ≠ f (x+1) y) ∧
    (y < D → (x % (b+2) ≤ b ∨ (y+1) % (b+2) ≤ b) → f x y ≠ f x (y+1))

def Rm (D : ℕ) (f : ℕ → ℕ → Fin 3) : Prop := ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3

lemma pl_zero (b D : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b D f) (x y : ℕ) (hx : x < D) (hy : y < D)
    (h : (x % (b+2) ≤ b ∧ (x+1) % (b+2) ≤ b) ∨ (y % (b+2) ≤ b ∧ (y+1) % (b+2) ≤ b)) :
    pl f x y = 0 := by
  have M1 : x % (b+2) ≤ b ∨ y % (b+2) ≤ b := by tauto
  have M2 : (x+1) % (b+2) ≤ b ∨ y % (b+2) ≤ b := by tauto
  have M3 : x % (b+2) ≤ b ∨ (y+1) % (b+2) ≤ b := by tauto
  have M4 : (x+1) % (b+2) ≤ b ∨ (y+1) % (b+2) ≤ b := by tauto
  have h1 := (hL x hx.le y hy.le M1).1 hx M2
  have h3 := (hL x hx.le y hy.le M1).2 hy M3
  have h2 := (hL (x+1) hx y hy.le M2).2 hy M4
  have h4 := (hL x hx.le (y+1) hy M3).1 hx M4
  unfold pl hs vs
  exact stp_plaq _ _ _ _ h1 h2 h3 h4

lemma band2 (b k r : ℕ) (h : r < b) :
    (k*(b+2)+r) % (b+2) ≤ b ∧ (k*(b+2)+r+1) % (b+2) ≤ b := by
  rw [(dm (b+2) k r (by omega)).1, Nat.add_assoc, (dm (b+2) k (r+1) (by omega)).1]
  omega

lemma sum_blocks (g : ℕ → ℤ) (p : ℕ) : ∀ c, ∑ y ∈ Finset.range (c*p), g y =
    ∑ c' ∈ Finset.range c, ∑ r ∈ Finset.range p, g (c'*p + r) := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.succ_mul, Finset.sum_range_add]

noncomputable def ar (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  pl f x y + pl f (x+1) y + pl f x (y+1) + pl f (x+1) (y+1)

lemma col_pair (b s : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b (s*(b+2)+b) f) (a : ℕ) (ha : a < s)
    (c : ℕ) (hc : c ≤ s) (e : ℕ) (he : e ≤ b) :
    ∑ y ∈ Finset.range (c*(b+2)+e), (pl f (a*(b+2)+b) y + pl f (a*(b+2)+b+1) y) =
      ∑ c' ∈ Finset.range c, ar f (a*(b+2)+b) (c'*(b+2)+b) := by
  have hA := mul_le_s (b+2) a s ha
  have hC := mul_le_s' (b+2) c s hc
  rw [Finset.sum_range_add, sum_blocks]
  have z : ∑ r ∈ Finset.range e, (pl f (a*(b+2)+b) (c*(b+2)+r) + pl f (a*(b+2)+b+1) (c*(b+2)+r)) = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    have bd := band2 b c r (by omega)
    rw [pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inr bd),
      pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inr bd)]
    simp
  rw [z, add_zero]
  refine Finset.sum_congr rfl (fun c' hc' => ?_)
  rw [Finset.mem_range] at hc'
  have hC' := mul_le_s (b+2) c' s (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have z2 : ∑ r ∈ Finset.range b, (pl f (a*(b+2)+b) (c'*(b+2)+r) + pl f (a*(b+2)+b+1) (c'*(b+2)+r)) = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    have bd := band2 b c' r hr
    rw [pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inr bd),
      pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inr bd)]
    simp
  rw [z2, zero_add]
  unfold ar
  have e1 : c'*(b+2)+(b+1) = c'*(b+2)+b+1 := by omega
  rw [e1]
  ring

lemma region_holes (b s : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b (s*(b+2)+b) f) (c : ℕ → ℕ)
    (hc : ∀ a, c a ≤ s) (e : ℕ) (he : e ≤ b) :
    ∑ x ∈ Finset.range (s*(b+2)+b), ∑ y ∈ Finset.range (c (x/(b+2)) * (b+2) + e), pl f x y =
      ∑ a ∈ Finset.range s, ∑ c' ∈ Finset.range (c a), ar f (a*(b+2)+b) (c'*(b+2)+b) := by
  rw [Finset.sum_range_add, sum_blocks]
  have z : ∑ r ∈ Finset.range b, ∑ y ∈ Finset.range (c ((s*(b+2)+r)/(b+2)) * (b+2) + e),
      pl f (s*(b+2)+r) y = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    refine Finset.sum_eq_zero (fun y hy => ?_)
    rw [Finset.mem_range] at hy
    have hC := mul_le_s' (b+2) (c ((s*(b+2)+r)/(b+2))) s (hc _)
    exact pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inl (band2 b s r hr))
  rw [z, add_zero]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.mem_range] at ha
  have hA := mul_le_s (b+2) a s ha
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have z2 : ∑ r ∈ Finset.range b, ∑ y ∈ Finset.range (c ((a*(b+2)+r)/(b+2)) * (b+2) + e),
      pl f (a*(b+2)+r) y = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    refine Finset.sum_eq_zero (fun y hy => ?_)
    rw [Finset.mem_range] at hy
    have hC := mul_le_s' (b+2) (c ((a*(b+2)+r)/(b+2))) s (hc _)
    exact pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inl (band2 b a r hr))
  rw [z2, zero_add, (dm (b+2) a b (by omega)).2, (dm (b+2) a (b+1) (by omega)).2,
    ← col_pair b s f hL a ha (c a) (hc a) e he, Finset.sum_add_distrib]
  have e1 : a*(b+2)+(b+1) = a*(b+2)+b+1 := by omega
  rw [e1]

lemma rim_one (a c : Fin 3) (n : ℕ) (ha : a.val = n % 3) (hc : c.val = (n+1) % 3) : stp a c = 1 := by
  rw [stp_eq, ha, hc]
  simp only [ite_eq_left_iff]
  omega

lemma bottom_sum (D : ℕ) (f : ℕ → ℕ → Fin 3) (hR : Rm D f) :
    ∑ x ∈ Finset.range D, hs f x 0 = D := by
  have : ∀ x ∈ Finset.range D, hs f x 0 = 1 := by
    intro x hx
    rw [Finset.mem_range] at hx
    exact rim_one _ _ x (by have := hR x hx.le 0 (Nat.zero_le _) (by omega); omega)
      (by have := hR (x+1) hx 0 (Nat.zero_le _) (by omega); omega)
  rw [Finset.sum_congr rfl this]
  simp

lemma top_sum (D : ℕ) (f : ℕ → ℕ → Fin 3) (hR : Rm D f) :
    ∑ x ∈ Finset.range D, hs f x D = D := by
  have : ∀ x ∈ Finset.range D, hs f x D = 1 := by
    intro x hx
    rw [Finset.mem_range] at hx
    exact rim_one _ _ (x+D) (hR x hx.le D le_rfl (by omega))
      (by have := hR (x+1) hx D le_rfl (by omega); omega)
  rw [Finset.sum_congr rfl this]
  simp

lemma right_sum (D : ℕ) (f : ℕ → ℕ → Fin 3) (hR : Rm D f) : VV f D D = D := by
  unfold VV
  have : ∀ y ∈ Finset.range D, vs f D y = 1 := by
    intro y hy
    rw [Finset.mem_range] at hy
    exact rim_one _ _ (D+y) (hR D le_rfl y hy.le (by omega))
      (by have := hR D le_rfl (y+1) hy (by omega); omega)
  rw [Finset.sum_congr rfl this]
  simp

lemma left_sum (D : ℕ) (f : ℕ → ℕ → Fin 3) (hR : Rm D f) : VV f 0 D = D := by
  unfold VV
  have : ∀ y ∈ Finset.range D, vs f 0 y = 1 := by
    intro y hy
    rw [Finset.mem_range] at hy
    exact rim_one _ _ y (by have := hR 0 (Nat.zero_le _) y hy.le (by omega); omega)
      (by have := hR 0 (Nat.zero_le _) (y+1) hy (by omega); omega)
  rw [Finset.sum_congr rfl this]
  simp

lemma staircase (b s : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b (s*(b+2)+b) f) (hR : Rm (s*(b+2)+b) f)
    (c : ℕ → ℕ) (hc : ∀ a, c a ≤ s) (hm : Monotone c) :
    0 ≤ ∑ a ∈ Finset.range s, ∑ c' ∈ Finset.range (c a), ar f (a*(b+2)+b) (c'*(b+2)+b) := by
  rw [← region_holes b s f hL c hc 0 (Nat.zero_le _)]
  have mono : Monotone (fun x => c (x/(b+2)) * (b+2) + 0) := by
    intro x y hxy
    have := hm (Nat.div_le_div_right (c := b+2) hxy)
    simp only [add_zero]
    exact Nat.mul_le_mul_right _ this
  have key := region_ge f _ mono (s*(b+2)+b) (s*(b+2)+b) (fun x _ => by
    have := mul_le_s' (b+2) (c (x/(b+2))) s (hc _)
    omega)
  rw [bottom_sum _ f hR, right_sum _ f hR] at key
  linarith

lemma total (b s : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b (s*(b+2)+b) f) (hR : Rm (s*(b+2)+b) f) :
    ∑ a ∈ Finset.range s, ∑ c' ∈ Finset.range s, ar f (a*(b+2)+b) (c'*(b+2)+b) = 0 := by
  have := region_holes b s f hL (fun _ => s) (fun _ => le_rfl) b le_rfl
  rw [← this, region_eq, Finset.sum_sub_distrib, bottom_sum _ f hR, top_sum _ f hR,
    right_sum _ f hR, left_sum _ f hR]
  ring

lemma ar_bound (f : ℕ → ℕ → Fin 3) (x y : ℕ) : -8 ≤ ar f x y ∧ ar f x y ≤ 8 := by
  have e : ar f x y = hs f x y + hs f (x+1) y + vs f (x+2) y + vs f (x+2) (y+1)
      - hs f x (y+2) - hs f (x+1) (y+2) - vs f x y - vs f x (y+1) := by
    unfold ar pl
    ring_nf
  rw [e]
  unfold hs vs
  have := stp_le (f x y) (f (x+1) y)
  have := stp_le (f (x+1) y) (f (x+1+1) y)
  have := stp_le (f (x+2) y) (f (x+2) (y+1))
  have := stp_le (f (x+2) (y+1)) (f (x+2) (y+1+1))
  have := le_stp (f x (y+2)) (f (x+1) (y+2))
  have := le_stp (f (x+1) (y+2)) (f (x+1+1) (y+2))
  have := le_stp (f x y) (f x (y+1))
  have := le_stp (f x (y+1)) (f x (y+1+1))
  have := le_stp (f x y) (f (x+1) y)
  have := le_stp (f (x+1) y) (f (x+1+1) y)
  have := le_stp (f (x+2) y) (f (x+2) (y+1))
  have := le_stp (f (x+2) (y+1)) (f (x+2) (y+1+1))
  have := stp_le (f x (y+2)) (f (x+1) (y+2))
  have := stp_le (f (x+1) (y+2)) (f (x+1+1) (y+2))
  have := stp_le (f x y) (f x (y+1))
  have := stp_le (f x (y+1)) (f x (y+1+1))
  constructor <;> linarith

noncomputable def Pr (k : ℕ) (z : Fin (2*k) → ℤ) (a c : ℕ) : ℤ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if a < k-1 ∧ c = 3*k+a then (-1 : ℤ)
  else if c < k-1 ∧ a = 3*k+c then 1
  else if a = c then
    ∑ i : Fin (2*k), if a = k+i.val then z i else 0
  else 0

theorem bridge : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ k b : ℕ, 1 ≤ k → 0 < b →
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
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
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  ∀ z, fits (profile z) → ∃ f : ℕ → ℕ → Fin 3, Lg b ((4*k)*(b+2)+b) f ∧ Rm ((4*k)*(b+2)+b) f ∧
    ∀ a c, a < 4*k → c < 4*k → ar f (a*(b+2)+b) (c*(b+2)+b) = 6 * Pr k z a c) := by
  intro k b hk hb
  dsimp only
  intro z hz
  obtain ⟨f, hleg, hrim, har⟩ := hz
  refine ⟨f, hleg, hrim, fun a c ha hc => ?_⟩
  have h := har (⟨a, ha⟩, ⟨c, hc⟩)
  refine Eq.trans ?_ h
  unfold ar pl hs vs stp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  ring_nf

def zz (k : ℕ) (z : Fin (2*k) → ℤ) (a : ℕ) : ℤ := ∑ i : Fin (2*k), if a = k+i.val then z i else 0

lemma Pr_split (k : ℕ) (hk : 1 ≤ k) (z : Fin (2*k) → ℤ) (a c : ℕ) :
    Pr k z a c = (if c = 3*k+a then (if a < k-1 then (-1 : ℤ) else 0) else 0)
      + (if c = a - 3*k then (if 3*k ≤ a ∧ a < 4*k-1 then (1 : ℤ) else 0) else 0)
      + (if c = a then zz k z a else 0) := by
  unfold Pr zz
  split_ifs <;> first | omega | (simp only [zero_add, add_zero]; exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> rfl)) | ring | skip

lemma sum_ind (m t : ℕ) (v : ℤ) : ∑ c ∈ Finset.range m, (if c = t then v else 0) = if t < m then v else 0 := by
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

lemma colsum (k : ℕ) (hk : 1 ≤ k) (z : Fin (2*k) → ℤ) (a m : ℕ) :
    ∑ c ∈ Finset.range m, Pr k z a c =
      (if 3*k+a < m then (if a < k-1 then (-1 : ℤ) else 0) else 0)
      + (if a - 3*k < m then (if 3*k ≤ a ∧ a < 4*k-1 then (1 : ℤ) else 0) else 0)
      + (if a < m then zz k z a else 0) := by
  simp only [Pr_split k hk, Finset.sum_add_distrib, sum_ind]

lemma cnt (m : ℕ) : ∀ n, ∑ a ∈ Finset.range n, (if a < m then (1 : ℤ) else 0) = min n m := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

lemma Pr_diag (k : ℕ) (z : Fin (2*k) → ℤ) (i : Fin (2*k)) : Pr k z (k+i.val) (k+i.val) = z i := by
  rw [Pr_split k (by have := i.isLt; omega)]
  have h1 : ¬ (k + i.val = 3*k + (k + i.val)) := by have := i.isLt; omega
  have h2 : zz k z (k+i.val) = z i := by
    unfold zz
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (Fin.ext (by omega))
    · simp
  rw [if_neg h1, h2]
  split_ifs <;> omega

lemma zz_sum (k : ℕ) (z : Fin (2*k) → ℤ) (ε : ℕ → ℤ) :
    ∑ a ∈ Finset.range (4*k), ε a * zz k z a = ∑ i : Fin (2*k), ε (k+i.val) * z i := by
  unfold zz
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : ∀ a, ε a * (if a = k + i.val then z i else 0) = if a = k + i.val then ε (k+i.val) * z i else 0 := by
    intro a
    split_ifs with h
    · rw [h]
    · ring
  simp only [this]
  rw [sum_ind, if_pos (by have := i.isLt; omega)]

lemma eps_ex (k : ℕ) (T : Finset (Fin (2*k))) : ∃ ε : ℕ → ℕ, (∀ a, ε a ≤ 1) ∧
    ∀ i : Fin (2*k), ε (k+i.val) = if i ∈ T then 1 else 0 := by
  refine ⟨fun a => if h : k ≤ a ∧ a - k < 2*k then (if (⟨a-k, h.2⟩ : Fin (2*k)) ∈ T then 1 else 0) else 0,
    fun a => ?_, fun i => ?_⟩
  · simp only
    split_ifs <;> omega
  · have h : k ≤ k + i.val ∧ k + i.val - k < 2*k := by have := i.isLt; omega
    simp only [dif_pos h]
    have e : (⟨k + i.val - k, h.2⟩ : Fin (2*k)) = i := Fin.ext (by simp)
    rw [e]

theorem char_nec (k b : ℕ) (hk : 1 ≤ k) (hb : 0 < b) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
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
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  ∀ z, fits (profile z) → GoodZ k z) := by
  have hbr := bridge k b hk hb
  dsimp only at hbr ⊢
  intro z hz
  obtain ⟨f, hL, hR, har⟩ := hbr z hz
  have hk1 : 1 ≤ k := by omega
  have key : ∀ c : ℕ → ℕ, (∀ a, c a ≤ 4*k) →
      ∑ a ∈ Finset.range (4*k), ∑ c' ∈ Finset.range (c a), ar f (a*(b+2)+b) (c'*(b+2)+b)
        = 6 * ∑ a ∈ Finset.range (4*k), ∑ c' ∈ Finset.range (c a), Pr k z a c' := by
    intro c hc
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c' hc' => ?_)
    rw [Finset.mem_range] at ha hc'
    exact har a c' ha (lt_of_lt_of_le hc' (hc a))
  have hsum : ∑ i, z i = 0 := by
    have t := total b (4*k) f hL hR
    have t2 := key (fun _ => 4*k) (fun _ => le_rfl)
    rw [t2] at t
    simp only [colsum k hk1] at t
    have e : ∀ a ∈ Finset.range (4*k),
        ((if 3*k+a < 4*k then (if a < k-1 then (-1 : ℤ) else 0) else 0)
        + (if a - 3*k < 4*k then (if 3*k ≤ a ∧ a < 4*k-1 then (1 : ℤ) else 0) else 0)
        + (if a < 4*k then zz k z a else 0)) =
        -(if a < k-1 then (1 : ℤ) else 0) + ((if a < 4*k-1 then (1 : ℤ) else 0) - (if a < 3*k then (1 : ℤ) else 0))
        + (fun _ => (1 : ℤ)) a * zz k z a := by
      intro a ha
      rw [Finset.mem_range] at ha
      simp only [one_mul]
      split_ifs <;> omega
    have zs1 : ∑ a ∈ Finset.range (4*k), zz k z a = ∑ i, z i := by
      have := zz_sum k z (fun _ => 1)
      simpa using this
    rw [Finset.sum_congr rfl e] at t
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, cnt,
      one_mul, zs1] at t
    omega
  refine ⟨fun i => ?_, hsum, fun P => ?_⟩
  · have h1 := ar_bound f ((k+i.val)*(b+2)+b) ((k+i.val)*(b+2)+b)
    rw [har _ _ (by omega) (by omega), Pr_diag] at h1
    omega
  · obtain ⟨ε, hε1, hεi⟩ := eps_ex k Pᶜ
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ a, c a = min (a + ε a) (4*k) := ⟨_, fun _ => rfl⟩
    have hc4 : ∀ a, c a ≤ 4*k := fun a => by rw [hc]; exact min_le_right _ _
    have mono : Monotone c := by
      intro a a' h
      rw [hc, hc]
      have := hε1 a
      rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [h']
      · omega
    have st := staircase b (4*k) f hL hR c hc4 mono
    rw [key c hc4] at st
    simp only [colsum k hk1] at st
    have e : ∀ a ∈ Finset.range (4*k),
        ((if 3*k+a < c a then (if a < k-1 then (-1 : ℤ) else 0) else 0)
        + (if a - 3*k < c a then (if 3*k ≤ a ∧ a < 4*k-1 then (1 : ℤ) else 0) else 0)
        + (if a < c a then zz k z a else 0)) =
        ((if a < 4*k-1 then (1 : ℤ) else 0) - (if a < 3*k then (1 : ℤ) else 0))
        + (fun a => ((ε a : ℕ) : ℤ)) a * zz k z a := by
      intro a ha
      rw [Finset.mem_range] at ha
      have h1 := hε1 a
      have h2 := hc a
      simp only
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h3 | h3
      · rw [h3] at h2 ⊢
        split_ifs <;> omega
      · rw [h3] at h2 ⊢
        split_ifs <;> omega
    rw [Finset.sum_congr rfl e] at st
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, cnt, zz_sum, hεi] at st
    have e2 : ∑ i : Fin (2*k), (((if i ∈ Pᶜ then 1 else 0 : ℕ)) : ℤ) * z i = ∑ i ∈ Pᶜ, z i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ Pᶜ)]
      have a1 : ∑ i ∈ Finset.univ.filter (fun i => i ∈ Pᶜ), (((if i ∈ Pᶜ then 1 else 0 : ℕ)) : ℤ) * z i
          = ∑ i ∈ Pᶜ, z i := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [if_pos hi]
        simp
      have a2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ Pᶜ), (((if i ∈ Pᶜ then 1 else 0 : ℕ)) : ℤ) * z i
          = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        rw [Finset.mem_filter] at hi
        rw [if_neg hi.2]
        simp
      rw [a1, a2, add_zero]
    rw [e2] at st
    have e3 := Finset.sum_add_sum_compl P z
    omega

def col (z : ℤ) : Fin 3 := ⟨(z % 3).toNat, by omega⟩

lemma col_val (z : ℤ) : ((col z).val : ℤ) = z % 3 := by
  show ((z % 3).toNat : ℤ) = z % 3
  omega

def fN (N : ℕ → ℕ → ℤ) (x y : ℕ) : Fin 3 := col ((x : ℤ) + y - 2 * N x y)

lemma stp_col (u v : ℤ) : stp (col u) (col v) = if (v - u) % 3 = 1 then 1 else -1 := by
  rw [stp_eq]
  have h1 := col_val u
  have h2 := col_val v
  have h3 := (col u).isLt
  have h4 := (col v).isLt
  split_ifs with c1 c2 c2 <;> omega

lemma hs_fN (N : ℕ → ℕ → ℤ) (x y : ℕ) (h : (N (x+1) y - N x y) % 3 ≠ 2) :
    hs (fN N) x y = 1 - 2 * ((N (x+1) y - N x y) % 3) := by
  unfold hs fN
  rw [stp_col]
  push_cast
  split_ifs with c <;> omega

lemma vs_fN (N : ℕ → ℕ → ℤ) (x y : ℕ) (h : (N x (y+1) - N x y) % 3 ≠ 2) :
    vs (fN N) x y = 1 - 2 * ((N x (y+1) - N x y) % 3) := by
  unfold vs fN
  rw [stp_col]
  push_cast
  split_ifs with c <;> omega

lemma fN_ne_h (N : ℕ → ℕ → ℤ) (x y : ℕ) (h : (N (x+1) y - N x y) % 3 ≠ 2) :
    fN N x y ≠ fN N (x+1) y := by
  intro e
  have := congrArg (fun a : Fin 3 => (a.val : ℤ)) e
  simp only [fN, col_val] at this
  push_cast at this
  omega

lemma fN_ne_v (N : ℕ → ℕ → ℤ) (x y : ℕ) (h : (N x (y+1) - N x y) % 3 ≠ 2) :
    fN N x y ≠ fN N x (y+1) := by
  intro e
  have := congrArg (fun a : Fin 3 => (a.val : ℤ)) e
  simp only [fN, col_val] at this
  push_cast at this
  omega

lemma fN_legal (b D : ℕ) (N : ℕ → ℕ → ℤ)
    (hH : ∀ x < D, ∀ y ≤ D, (x % (b+2) ≤ b ∨ y % (b+2) ≤ b) → ((x+1) % (b+2) ≤ b ∨ y % (b+2) ≤ b) →
      (N (x+1) y - N x y) % 3 ≠ 2)
    (hV : ∀ x ≤ D, ∀ y < D, (x % (b+2) ≤ b ∨ y % (b+2) ≤ b) → (x % (b+2) ≤ b ∨ (y+1) % (b+2) ≤ b) →
      (N x (y+1) - N x y) % 3 ≠ 2) : Lg b D (fN N) := by
  intro x hx y hy hm
  exact ⟨fun h1 h2 => fN_ne_h N x y (hH x h1 y hy hm h2), fun h1 h2 => fN_ne_v N x y (hV x hx y h1 hm h2)⟩

lemma fN_rim (D : ℕ) (N : ℕ → ℕ → ℤ)
    (h : ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D → N x y % 3 = 0) : Rm D (fN N) := by
  intro x hx y hy hb
  have h1 := h x hx y hy hb
  have h2 := col_val ((x : ℤ) + y - 2 * N x y)
  unfold fN
  omega

def Nr (Sx Sy Tx Ty : ℕ) (x y : ℕ) : ℤ :=
  if Sx ≤ x ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy ∧ (Tx ≤ x + 1 ∨ Sy ≤ y + 1) then
    (if x = Tx ∨ y = Sy then 2 else 1) else 0

lemma Nr_eq0 {Sx Sy Tx Ty x y : ℕ} (h : ¬ (Sx ≤ x ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy ∧ (Tx ≤ x + 1 ∨ Sy ≤ y + 1))) :
    Nr Sx Sy Tx Ty x y = 0 := by
  unfold Nr; rw [if_neg h]

lemma Nr_eq1 {Sx Sy Tx Ty x y : ℕ} (h : Sx ≤ x ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy ∧ (Tx ≤ x + 1 ∨ Sy ≤ y + 1))
    (h2 : ¬ (x = Tx ∨ y = Sy)) : Nr Sx Sy Tx Ty x y = 1 := by
  unfold Nr; rw [if_pos h, if_neg h2]

lemma Nr_eq2 {Sx Sy Tx Ty x y : ℕ} (h : Sx ≤ x ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy ∧ (Tx ≤ x + 1 ∨ Sy ≤ y + 1))
    (h2 : x = Tx ∨ y = Sy) : Nr Sx Sy Tx Ty x y = 2 := by
  unfold Nr; rw [if_pos h, if_pos h2]

lemma Nr_h (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (x y : ℕ)
    (hS : ¬ (x + 1 = Sx ∧ y = Sy)) :
    (Nr Sx Sy Tx Ty (x+1) y - Nr Sx Sy Tx Ty x y) % 3 ≠ 2 := by
  unfold Nr
  split_ifs <;> omega

lemma Nr_v (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (x y : ℕ)
    (hT : ¬ (x = Tx ∧ y + 1 = Ty)) :
    (Nr Sx Sy Tx Ty x (y+1) - Nr Sx Sy Tx Ty x y) % 3 ≠ 2 := by
  unfold Nr
  split_ifs <;> omega

lemma Nr_h_act (Sx Sy Tx Ty : ℕ) (x y : ℕ) (h : Nr Sx Sy Tx Ty (x+1) y ≠ Nr Sx Sy Tx Ty x y) :
    (Tx ≤ x + 2 ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy) ∨ (x + 1 = Sx ∧ Ty ≤ y ∧ y ≤ Sy) := by
  unfold Nr at h
  split_ifs at h <;> omega

lemma Nr_v_act (Sx Sy Tx Ty : ℕ) (x y : ℕ) (h : Nr Sx Sy Tx Ty x (y+1) ≠ Nr Sx Sy Tx Ty x y) :
    (Sy ≤ y + 2 ∧ y ≤ Sy ∧ Sx ≤ x ∧ x ≤ Tx) ∨ (y + 1 = Ty ∧ Sx ≤ x ∧ x ≤ Tx) := by
  unfold Nr at h
  split_ifs at h <;> omega

lemma Nr_zero_out (Sx Sy Tx Ty : ℕ) (x y : ℕ) (h : x < Sx ∨ Tx < x ∨ y < Ty ∨ Sy < y) :
    Nr Sx Sy Tx Ty x y = 0 := Nr_eq0 (by omega)

def dh (N : ℕ → ℕ → ℤ) (x y : ℕ) : ℤ := (N (x+1) y - N x y) % 3
def dv (N : ℕ → ℕ → ℤ) (x y : ℕ) : ℤ := (N x (y+1) - N x y) % 3
def W8 (N : ℕ → ℕ → ℤ) (X Y : ℕ) : ℤ :=
  dh N X Y + dh N (X+1) Y + dv N (X+2) Y + dv N (X+2) (Y+1)
    - dh N X (Y+2) - dh N (X+1) (Y+2) - dv N X Y - dv N X (Y+1)

lemma W8_S (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (X Y : ℕ)
    (h1 : X + 1 = Sx) (h2 : Y + 1 = Sy) : W8 (Nr Sx Sy Tx Ty) X Y = 3 := by
  unfold W8 dh dv
  simp (disch := omega) only [Nr_eq0, Nr_eq1, Nr_eq2]
  norm_num

lemma W8_T (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (X Y : ℕ)
    (h1 : X + 1 = Tx) (h2 : Y + 1 = Ty) : W8 (Nr Sx Sy Tx Ty) X Y = -3 := by
  unfold W8 dh dv
  simp (disch := omega) only [Nr_eq0, Nr_eq1, Nr_eq2]
  norm_num

lemma W8_O (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (X Y : ℕ)
    (a1 : X + 1 = Sx ∨ X + 4 ≤ Sx ∨ Sx + 3 ≤ X + 1) (a2 : X + 1 = Tx ∨ X + 4 ≤ Tx ∨ Tx + 3 ≤ X + 1)
    (a3 : Y + 1 = Sy ∨ Y + 4 ≤ Sy ∨ Sy + 3 ≤ Y + 1) (a4 : Y + 1 = Ty ∨ Y + 4 ≤ Ty ∨ Ty + 3 ≤ Y + 1)
    (nS : ¬ (X + 1 = Sx ∧ Y + 1 = Sy)) (nT : ¬ (X + 1 = Tx ∧ Y + 1 = Ty)) :
    W8 (Nr Sx Sy Tx Ty) X Y = 0 := by
  unfold W8 dh dv
  rcases a1 with a1|a1|a1 <;> rcases a2 with a2|a2|a2 <;> rcases a3 with a3|a3|a3 <;>
    rcases a4 with a4|a4|a4 <;>
    (try simp (disch := omega) only [Nr_eq0, Nr_eq1, Nr_eq2]) <;> omega

def sep (u v : ℕ) : Prop := u + 3 ≤ v ∨ v + 3 ≤ u

def NS (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (x y : ℕ) : ℤ :=
  ∑ r ∈ Finset.range R, Nr (Sx r) (Sy r) (Tx r) (Ty r) x y

def Fam (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) : Prop :=
  (∀ r < R, Sx r + 3 ≤ Tx r ∧ Ty r + 3 ≤ Sy r) ∧
  (∀ r < R, ∀ r' < R, r ≠ r' →
    sep (Sx r) (Sx r') ∧ sep (Sy r) (Sy r') ∧ sep (Tx r) (Tx r') ∧ sep (Ty r) (Ty r')) ∧
  (∀ r < R, ∀ r' < R, sep (Sx r) (Tx r') ∧ sep (Ty r) (Sy r'))

lemma uniq_h (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y r r' : ℕ)
    (hr : r < R) (hr' : r' < R)
    (h : Nr (Sx r) (Sy r) (Tx r) (Ty r) (x+1) y ≠ Nr (Sx r) (Sy r) (Tx r) (Ty r) x y)
    (h' : Nr (Sx r') (Sy r') (Tx r') (Ty r') (x+1) y ≠ Nr (Sx r') (Sy r') (Tx r') (Ty r') x y) :
    r = r' := by
  by_contra hne
  have a := Nr_h_act _ _ _ _ x y h
  have a' := Nr_h_act _ _ _ _ x y h'
  have b1 := hF.2.1 r hr r' hr' hne
  have b2 := hF.2.2 r hr r' hr'
  have b3 := hF.2.2 r' hr' r hr
  unfold sep at b1 b2 b3
  omega

lemma uniq_v (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y r r' : ℕ)
    (hr : r < R) (hr' : r' < R)
    (h : Nr (Sx r) (Sy r) (Tx r) (Ty r) x (y+1) ≠ Nr (Sx r) (Sy r) (Tx r) (Ty r) x y)
    (h' : Nr (Sx r') (Sy r') (Tx r') (Ty r') x (y+1) ≠ Nr (Sx r') (Sy r') (Tx r') (Ty r') x y) :
    r = r' := by
  by_contra hne
  have a := Nr_v_act _ _ _ _ x y h
  have a' := Nr_v_act _ _ _ _ x y h'
  have b1 := hF.2.1 r hr r' hr' hne
  have b2 := hF.2.2 r hr r' hr'
  have b3 := hF.2.2 r' hr' r hr
  unfold sep at b1 b2 b3
  omega

lemma NS_h (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ) :
    (NS R Sx Sy Tx Ty (x+1) y - NS R Sx Sy Tx Ty x y = 0 ∧
      ∀ r < R, Nr (Sx r) (Sy r) (Tx r) (Ty r) (x+1) y = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y) ∨
    ∃ r0 < R, NS R Sx Sy Tx Ty (x+1) y - NS R Sx Sy Tx Ty x y =
      Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) (x+1) y - Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x y ∧
      ∀ r < R, r ≠ r0 → Nr (Sx r) (Sy r) (Tx r) (Ty r) (x+1) y = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y := by
  unfold NS
  rw [← Finset.sum_sub_distrib]
  by_cases h : ∃ r0 < R, Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) (x+1) y ≠ Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x y
  · obtain ⟨r0, hr0, hne⟩ := h
    have key : ∀ r < R, r ≠ r0 →
        Nr (Sx r) (Sy r) (Tx r) (Ty r) (x+1) y = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y := by
      intro r hr hrr
      by_contra hc
      exact hrr (uniq_h R Sx Sy Tx Ty hF x y r r0 hr hr0 hc hne)
    refine Or.inr ⟨r0, hr0, ?_, key⟩
    rw [Finset.sum_eq_single r0]
    · intro r hr hrr
      rw [Finset.mem_range] at hr
      rw [key r hr hrr, sub_self]
    · intro hh
      exact absurd (Finset.mem_range.mpr hr0) hh
  · push_neg at h
    refine Or.inl ⟨?_, h⟩
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    rw [h r hr, sub_self]

lemma NS_v (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ) :
    (NS R Sx Sy Tx Ty x (y+1) - NS R Sx Sy Tx Ty x y = 0 ∧
      ∀ r < R, Nr (Sx r) (Sy r) (Tx r) (Ty r) x (y+1) = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y) ∨
    ∃ r0 < R, NS R Sx Sy Tx Ty x (y+1) - NS R Sx Sy Tx Ty x y =
      Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x (y+1) - Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x y ∧
      ∀ r < R, r ≠ r0 → Nr (Sx r) (Sy r) (Tx r) (Ty r) x (y+1) = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y := by
  unfold NS
  rw [← Finset.sum_sub_distrib]
  by_cases h : ∃ r0 < R, Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x (y+1) ≠ Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x y
  · obtain ⟨r0, hr0, hne⟩ := h
    have key : ∀ r < R, r ≠ r0 →
        Nr (Sx r) (Sy r) (Tx r) (Ty r) x (y+1) = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y := by
      intro r hr hrr
      by_contra hc
      exact hrr (uniq_v R Sx Sy Tx Ty hF x y r r0 hr hr0 hc hne)
    refine Or.inr ⟨r0, hr0, ?_, key⟩
    rw [Finset.sum_eq_single r0]
    · intro r hr hrr
      rw [Finset.mem_range] at hr
      rw [key r hr hrr, sub_self]
    · intro hh
      exact absurd (Finset.mem_range.mpr hr0) hh
  · push_neg at h
    refine Or.inl ⟨?_, h⟩
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    rw [h r hr, sub_self]

lemma NS_dh (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ) :
    dh (NS R Sx Sy Tx Ty) x y = ∑ r ∈ Finset.range R, dh (Nr (Sx r) (Sy r) (Tx r) (Ty r)) x y := by
  unfold dh
  rcases NS_h R Sx Sy Tx Ty hF x y with ⟨h1, h2⟩ | ⟨r0, hr0, h1, h2⟩
  · rw [h1, Finset.sum_eq_zero (fun r hr => by rw [h2 r (Finset.mem_range.mp hr), sub_self]; rfl)]
    rfl
  · rw [h1, Finset.sum_eq_single r0]
    · intro r hr hrr
      rw [h2 r (Finset.mem_range.mp hr) hrr, sub_self]
      rfl
    · intro hh
      exact absurd (Finset.mem_range.mpr hr0) hh

lemma NS_dv (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ) :
    dv (NS R Sx Sy Tx Ty) x y = ∑ r ∈ Finset.range R, dv (Nr (Sx r) (Sy r) (Tx r) (Ty r)) x y := by
  unfold dv
  rcases NS_v R Sx Sy Tx Ty hF x y with ⟨h1, h2⟩ | ⟨r0, hr0, h1, h2⟩
  · rw [h1, Finset.sum_eq_zero (fun r hr => by rw [h2 r (Finset.mem_range.mp hr), sub_self]; rfl)]
    rfl
  · rw [h1, Finset.sum_eq_single r0]
    · intro r hr hrr
      rw [h2 r (Finset.mem_range.mp hr) hrr, sub_self]
      rfl
    · intro hh
      exact absurd (Finset.mem_range.mpr hr0) hh

lemma NS_W8 (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (X Y : ℕ) :
    W8 (NS R Sx Sy Tx Ty) X Y = ∑ r ∈ Finset.range R, W8 (Nr (Sx r) (Sy r) (Tx r) (Ty r)) X Y := by
  unfold W8
  simp only [NS_dh R Sx Sy Tx Ty hF, NS_dv R Sx Sy Tx Ty hF, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

lemma lat_sep (p u v : ℕ) (hp : 3 ≤ p) (h : u % p = v % p) : u = v ∨ u + 3 ≤ v ∨ v + 3 ≤ u := by
  rcases lt_trichotomy u v with c | c | c
  · right; left
    have h1 : (v - u) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    have h2 : p ≤ v - u := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
    omega
  · left; exact c
  · right; right
    have h1 : (u - v) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
    have h2 : p ≤ u - v := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
    omega

lemma NS_dh_ne (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ)
    (h : ∀ r < R, ¬ (x + 1 = Sx r ∧ y = Sy r)) : dh (NS R Sx Sy Tx Ty) x y ≠ 2 := by
  unfold dh
  rcases NS_h R Sx Sy Tx Ty hF x y with ⟨h1, _⟩ | ⟨r0, hr0, h1, _⟩
  · rw [h1]; decide
  · rw [h1]
    exact Nr_h _ _ _ _ (hF.1 r0 hr0).1 (hF.1 r0 hr0).2 x y (h r0 hr0)

lemma NS_dv_ne (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ)
    (h : ∀ r < R, ¬ (x = Tx r ∧ y + 1 = Ty r)) : dv (NS R Sx Sy Tx Ty) x y ≠ 2 := by
  unfold dv
  rcases NS_v R Sx Sy Tx Ty hF x y with ⟨h1, _⟩ | ⟨r0, hr0, h1, _⟩
  · rw [h1]; decide
  · rw [h1]
    exact Nr_v _ _ _ _ (hF.1 r0 hr0).1 (hF.1 r0 hr0).2 x y (h r0 hr0)

lemma ar_fN (N : ℕ → ℕ → ℤ) (X Y : ℕ)
    (h1 : dh N X Y ≠ 2) (h2 : dh N (X+1) Y ≠ 2) (h3 : dv N (X+2) Y ≠ 2) (h4 : dv N (X+2) (Y+1) ≠ 2)
    (h5 : dh N X (Y+2) ≠ 2) (h6 : dh N (X+1) (Y+2) ≠ 2) (h7 : dv N X Y ≠ 2) (h8 : dv N X (Y+1) ≠ 2) :
    ar (fN N) X Y = -2 * W8 N X Y := by
  have e : ar (fN N) X Y = hs (fN N) X Y + hs (fN N) (X+1) Y + vs (fN N) (X+2) Y + vs (fN N) (X+2) (Y+1)
      - hs (fN N) X (Y+2) - hs (fN N) (X+1) (Y+2) - vs (fN N) X Y - vs (fN N) X (Y+1) := by
    unfold ar pl
    ring_nf
  unfold dh dv at *
  rw [e, hs_fN N _ _ h1, hs_fN N _ _ h2, vs_fN N _ _ h3, vs_fN N _ _ h4, hs_fN N _ _ h5,
    hs_fN N _ _ h6, vs_fN N _ _ h7, vs_fN N _ _ h8]
  unfold W8 dh dv
  ring

lemma W8_val (b : ℕ) (hb : 0 < b) (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (X Y : ℕ)
    (hl : Sx % (b+2) = b+1 ∧ Sy % (b+2) = b+1 ∧ Tx % (b+2) = b+1 ∧ Ty % (b+2) = b+1)
    (hX : (X+1) % (b+2) = b+1) (hY : (Y+1) % (b+2) = b+1) :
    W8 (Nr Sx Sy Tx Ty) X Y = 3 * (if X+1 = Sx ∧ Y+1 = Sy then 1 else 0)
      - 3 * (if X+1 = Tx ∧ Y+1 = Ty then 1 else 0) := by
  by_cases hS : X+1 = Sx ∧ Y+1 = Sy
  · have hT : ¬ (X+1 = Tx ∧ Y+1 = Ty) := by omega
    rw [if_pos hS, if_neg hT, W8_S Sx Sy Tx Ty hx hy X Y hS.1 hS.2]
    norm_num
  · by_cases hT : X+1 = Tx ∧ Y+1 = Ty
    · rw [if_neg hS, if_pos hT, W8_T Sx Sy Tx Ty hx hy X Y hT.1 hT.2]
      norm_num
    · rw [if_neg hS, if_neg hT]
      have a1 := lat_sep (b+2) (X+1) Sx (by omega) (by omega)
      have a2 := lat_sep (b+2) (X+1) Tx (by omega) (by omega)
      have a3 := lat_sep (b+2) (Y+1) Sy (by omega) (by omega)
      have a4 := lat_sep (b+2) (Y+1) Ty (by omega) (by omega)
      rw [W8_O Sx Sy Tx Ty hx hy X Y (by omega) (by omega) (by omega) (by omega) hS hT]
      norm_num

theorem NS_fits (b s R : ℕ) (hb : 0 < b) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty)
    (hlat : ∀ r < R, Sx r % (b+2) = b+1 ∧ Sy r % (b+2) = b+1 ∧ Tx r % (b+2) = b+1 ∧ Ty r % (b+2) = b+1)
    (hbd : ∀ r < R, 1 ≤ Sx r ∧ 1 ≤ Ty r ∧ Tx r < s*(b+2)+b ∧ Sy r < s*(b+2)+b) :
    Lg b (s*(b+2)+b) (fN (NS R Sx Sy Tx Ty)) ∧ Rm (s*(b+2)+b) (fN (NS R Sx Sy Tx Ty)) ∧
    ∀ a c : ℕ, ar (fN (NS R Sx Sy Tx Ty)) (a*(b+2)+b) (c*(b+2)+b) =
      6 * ∑ r ∈ Finset.range R, ((if a*(b+2)+b+1 = Tx r ∧ c*(b+2)+b+1 = Ty r then (1 : ℤ) else 0)
        - (if a*(b+2)+b+1 = Sx r ∧ c*(b+2)+b+1 = Sy r then (1 : ℤ) else 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine fN_legal b _ _ (fun x hx y hy hm hm' => ?_) (fun x hx y hy hm hm' => ?_)
    · have := NS_dh_ne R Sx Sy Tx Ty hF x y (fun r hr ⟨e1, e2⟩ => by
        have h1 := (hlat r hr).1
        have h2 := (hlat r hr).2.1
        rw [← e1] at h1
        rw [← e2] at h2
        omega)
      unfold dh at this
      exact this
    · have := NS_dv_ne R Sx Sy Tx Ty hF x y (fun r hr ⟨e1, e2⟩ => by
        have h1 := (hlat r hr).2.2.1
        have h2 := (hlat r hr).2.2.2
        rw [← e1] at h1
        rw [← e2] at h2
        omega)
      unfold dv at this
      exact this
  · refine fN_rim _ _ (fun x hx y hy hbd' => ?_)
    unfold NS
    rw [Finset.sum_eq_zero (fun r hr => Nr_zero_out _ _ _ _ x y (by
      have := hbd r (Finset.mem_range.mp hr)
      omega))]
    rfl
  · intro a c
    have m0 : ∀ t : ℕ, (t*(b+2)+b) % (b+2) = b := fun t => (dm (b+2) t b (by omega)).1
    have m1 : ∀ t : ℕ, (t*(b+2)+b+1) % (b+2) = b+1 := fun t => by
      rw [Nat.add_assoc]; exact (dm (b+2) t (b+1) (by omega)).1
    have m2 : ∀ t : ℕ, (t*(b+2)+b+2) % (b+2) = 0 := fun t => by
      have : t*(b+2)+b+2 = (t+1)*(b+2) + 0 := by ring
      rw [this]; exact (dm (b+2) (t+1) 0 (by omega)).1
    have nh : ∀ x y : ℕ, y % (b+2) ≠ b+1 → ∀ r < R, ¬ (x + 1 = Sx r ∧ y = Sy r) := by
      intro x y hy r hr ⟨_, e2⟩
      have h2 := (hlat r hr).2.1
      rw [← e2] at h2
      exact hy h2
    have nv : ∀ x y : ℕ, x % (b+2) ≠ b+1 → ∀ r < R, ¬ (x = Tx r ∧ y + 1 = Ty r) := by
      intro x y hx r hr ⟨e1, _⟩
      have h1 := (hlat r hr).2.2.1
      rw [← e1] at h1
      exact hx h1
    have b0 : b ≠ b+1 := by omega
    have b2 : (0 : ℕ) ≠ b+1 := by omega
    rw [ar_fN _ _ _
      (NS_dh_ne R Sx Sy Tx Ty hF _ _ (nh _ _ (by rw [m0]; exact b0)))
      (NS_dh_ne R Sx Sy Tx Ty hF _ _ (nh _ _ (by rw [m0]; exact b0)))
      (NS_dv_ne R Sx Sy Tx Ty hF _ _ (nv _ _ (by rw [m2]; exact b2)))
      (NS_dv_ne R Sx Sy Tx Ty hF _ _ (nv _ _ (by rw [m2]; exact b2)))
      (NS_dh_ne R Sx Sy Tx Ty hF _ _ (nh _ _ (by rw [m2]; exact b2)))
      (NS_dh_ne R Sx Sy Tx Ty hF _ _ (nh _ _ (by rw [m2]; exact b2)))
      (NS_dv_ne R Sx Sy Tx Ty hF _ _ (nv _ _ (by rw [m0]; exact b0)))
      (NS_dv_ne R Sx Sy Tx Ty hF _ _ (nv _ _ (by rw [m0]; exact b0))),
      NS_W8 R Sx Sy Tx Ty hF, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    rw [W8_val b hb _ _ _ _ (hF.1 r hr).1 (hF.1 r hr).2 _ _ (hlat r hr) (m1 a) (m1 c)]
    ring

theorem suff_reduce (k b : ℕ) (hk : 1 ≤ k) (hb : 0 < b) (z : Fin (2*k) → ℤ) (R : ℕ)
    (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty)
    (hlat : ∀ r < R, Sx r % (b+2) = b+1 ∧ Sy r % (b+2) = b+1 ∧ Tx r % (b+2) = b+1 ∧ Ty r % (b+2) = b+1)
    (hbd : ∀ r < R, 1 ≤ Sx r ∧ 1 ≤ Ty r ∧ Tx r < (4*k)*(b+2)+b ∧ Sy r < (4*k)*(b+2)+b)
    (hcount : ∀ a c, a < 4*k → c < 4*k →
      ∑ r ∈ Finset.range R, ((if a*(b+2)+b+1 = Tx r ∧ c*(b+2)+b+1 = Ty r then (1 : ℤ) else 0)
        - (if a*(b+2)+b+1 = Sx r ∧ c*(b+2)+b+1 = Sy r then (1 : ℤ) else 0)) = Pr k z a c) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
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
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  fits (profile z)) := by
  obtain ⟨hL, hR, hA⟩ := NS_fits b (4*k) R hb Sx Sy Tx Ty hF hlat hbd
  dsimp only
  refine ⟨fN (NS R Sx Sy Tx Ty), hL, hR, fun i => ?_⟩
  have e2 : ar (fN (NS R Sx Sy Tx Ty)) (i.1.val*(b+2)+b) (i.2.val*(b+2)+b) = 6 * Pr k z i.1.val i.2.val := by
    rw [hA, hcount _ _ i.1.isLt i.2.isLt]
  calc _ = ar (fN (NS R Sx Sy Tx Ty)) (i.1.val*(b+2)+b) (i.2.val*(b+2)+b) := by
          unfold ar pl hs vs stp
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
          ring_nf
    _ = 6 * Pr k z i.1.val i.2.val := e2
    _ = _ := rfl

def cl (b u : ℕ) : ℕ := u*(b+2)+b+1

lemma cl_lt (b u v : ℕ) (hb : 0 < b) (h : u < v) : cl b u + 3 ≤ cl b v := by
  have := mul_le_s (b+2) u v h
  unfold cl; omega

lemma cl_sep (b u v : ℕ) (hb : 0 < b) (h : u ≠ v) : sep (cl b u) (cl b v) := by
  unfold sep
  rcases Nat.lt_or_gt_of_ne h with c | c
  · left; exact cl_lt b u v hb c
  · right; exact cl_lt b v u hb c

lemma cl_inj (b u v : ℕ) (hb : 0 < b) : cl b u = cl b v ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    have := cl_sep b u v hb hne
    unfold sep at this; omega
  · intro h; rw [h]

lemma cl_mod (b u : ℕ) : cl b u % (b+2) = b+1 := by
  unfold cl; rw [Nat.add_assoc]; exact (dm (b+2) u (b+1) (by omega)).1

lemma cl_bd (b u s : ℕ) (h : u < s) : 1 ≤ cl b u ∧ cl b u < s*(b+2)+b := by
  have := mul_le_s (b+2) u s h
  unfold cl; omega

def SA (k : ℕ) (mm : ℕ → ℕ) (r : ℕ) : ℕ := if r < k-1 then r else k + mm (r-(k-1))
def SC (k : ℕ) (mm : ℕ → ℕ) (r : ℕ) : ℕ := if r < k-1 then 3*k + r else k + mm (r-(k-1))
def TA (k q : ℕ) (pp : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r < k-1 then (if r < q then k + pp r else 3*k + r) else 3*k + (r-(k-1))
def TC (k q : ℕ) (pp : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r < k-1 then (if r < q then k + pp r else r) else r - (k-1)

section FH
variable (k q : ℕ) (hk : 1 ≤ k) (hq : q ≤ k-1) (pp mm : ℕ → ℕ)
    (pl : ∀ i < q, pp i < 2*k) (ml : ∀ i < q, mm i < 2*k)
    (pi : ∀ i < q, ∀ j < q, pp i = pp j → i = j) (mi : ∀ i < q, ∀ j < q, mm i = mm j → i = j)
    (pm : ∀ i < q, ∀ j < q, pp i ≠ mm j)
include hk hq

include pl ml in
lemma fh1 (r : ℕ) (hr : r < k-1+q) :
    SA k mm r < TA k q pp r ∧ TC k q pp r < SC k mm r ∧ SC k mm r < 4*k ∧ TA k q pp r < 4*k := by
  have A1 : r < q → pp r < 2*k := pl r
  have A3 : r - (k-1) < q → mm (r-(k-1)) < 2*k := ml (r-(k-1))
  unfold SA SC TA TC
  split_ifs <;> omega

include mi in
lemma fhSA (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) (hne : r ≠ r') : SA k mm r ≠ SA k mm r' := by
  have A6 : r - (k-1) < q → r' - (k-1) < q → mm (r-(k-1)) = mm (r'-(k-1)) → r-(k-1) = r'-(k-1) :=
    fun a b => mi _ a _ b
  unfold SA
  split_ifs <;> omega

include ml mi in
lemma fhSC (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) (hne : r ≠ r') : SC k mm r ≠ SC k mm r' := by
  have A3 : r - (k-1) < q → mm (r-(k-1)) < 2*k := ml (r-(k-1))
  have A4 : r' - (k-1) < q → mm (r'-(k-1)) < 2*k := ml (r'-(k-1))
  have A6 : r - (k-1) < q → r' - (k-1) < q → mm (r-(k-1)) = mm (r'-(k-1)) → r-(k-1) = r'-(k-1) :=
    fun a b => mi _ a _ b
  unfold SC
  split_ifs <;> omega

include pl pi in
lemma fhTA (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) (hne : r ≠ r') :
    TA k q pp r ≠ TA k q pp r' := by
  have A1 : r < q → pp r < 2*k := pl r
  have A2 : r' < q → pp r' < 2*k := pl r'
  have A5 : r < q → r' < q → pp r = pp r' → r = r' := fun a b => pi r a r' b
  unfold TA
  split_ifs <;> omega

include pi in
lemma fhTC (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) (hne : r ≠ r') :
    TC k q pp r ≠ TC k q pp r' := by
  have A5 : r < q → r' < q → pp r = pp r' → r = r' := fun a b => pi r a r' b
  unfold TC
  split_ifs <;> omega

include pl ml pm in
lemma fhST (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) : SA k mm r ≠ TA k q pp r' := by
  have A2 : r' < q → pp r' < 2*k := pl r'
  have A3 : r - (k-1) < q → mm (r-(k-1)) < 2*k := ml (r-(k-1))
  have A8 : r' < q → r - (k-1) < q → pp r' ≠ mm (r-(k-1)) := fun a b => pm _ a _ b
  unfold SA TA
  split_ifs <;> omega

include pl ml pm in
lemma fhTS (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) : TC k q pp r ≠ SC k mm r' := by
  have A1 : r < q → pp r < 2*k := pl r
  have A4 : r' - (k-1) < q → mm (r'-(k-1)) < 2*k := ml (r'-(k-1))
  have A7 : r < q → r' - (k-1) < q → pp r ≠ mm (r'-(k-1)) := fun a b => pm _ a _ b
  unfold TC SC
  split_ifs <;> omega

end FH

lemma ind_sum2 (n a c : ℕ) (g : ℕ → ℕ) :
    ∑ r ∈ Finset.range n, (if a = r ∧ c = g r then (1 : ℤ) else 0) = if a < n ∧ c = g a then 1 else 0 := by
  have e : ∀ r ∈ Finset.range n, (if a = r ∧ c = g r then (1 : ℤ) else 0) =
      if r = a then (if c = g a then 1 else 0) else 0 := by
    intro r _
    by_cases h : r = a
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]
  rw [Finset.sum_congr rfl e, sum_ind]
  by_cases h1 : a < n <;> by_cases h2 : c = g a <;> simp [h1, h2]

lemma ind_sum3 (n a c k : ℕ) :
    ∑ j ∈ Finset.range n, (if a = 3*k + j ∧ c = j then (1 : ℤ) else 0) =
      if 3*k ≤ a ∧ a - 3*k < n ∧ c = a - 3*k then 1 else 0 := by
  have e : ∀ j ∈ Finset.range n, (if a = 3*k + j ∧ c = j then (1 : ℤ) else 0) =
      if j = a - 3*k then (if 3*k ≤ a ∧ c = a - 3*k then 1 else 0) else 0 := by
    intro j _
    by_cases h : j = a - 3*k
    · rw [if_pos h]
      by_cases h2 : 3*k ≤ a ∧ c = a - 3*k
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [Finset.sum_congr rfl e, sum_ind]
  split_ifs <;> omega

lemma count_holes (k q : ℕ) (hk : 1 ≤ k) (hq : q ≤ k-1) (pp mm : ℕ → ℕ) (z : Fin (2*k) → ℤ)
    (cnt : ∀ a, ∑ i ∈ Finset.range q, ((if a = k + pp i then (1 : ℤ) else 0)
      - (if a = k + mm i then (1 : ℤ) else 0)) = zz k z a) (a c : ℕ) :
    ∑ r ∈ Finset.range (k-1+q), ((if a = TA k q pp r ∧ c = TC k q pp r then (1 : ℤ) else 0)
      - (if a = SA k mm r ∧ c = SC k mm r then (1 : ℤ) else 0)) = Pr k z a c := by
  rw [Finset.sum_sub_distrib, Finset.sum_range_add, Finset.sum_range_add]
  have g2t : ∀ j ∈ Finset.range q, (if a = TA k q pp (k-1+j) ∧ c = TC k q pp (k-1+j) then (1 : ℤ) else 0)
      = if a = 3*k + j ∧ c = j then 1 else 0 := by
    intro j _
    have e1 : TA k q pp (k-1+j) = 3*k + j := by unfold TA; rw [if_neg (by omega)]; congr 1; omega
    have e2 : TC k q pp (k-1+j) = j := by unfold TC; rw [if_neg (by omega)]; omega
    rw [e1, e2]
  have g2s : ∀ j ∈ Finset.range q, (if a = SA k mm (k-1+j) ∧ c = SC k mm (k-1+j) then (1 : ℤ) else 0)
      = if a = c then (if a = k + mm j then 1 else 0) else 0 := by
    intro j _
    have e1 : SA k mm (k-1+j) = k + mm j := by unfold SA; rw [if_neg (by omega)]; congr 2; omega
    have e2 : SC k mm (k-1+j) = k + mm j := by unfold SC; rw [if_neg (by omega)]; congr 2; omega
    rw [e1, e2]
    split_ifs <;> omega
  have g1s : ∀ r ∈ Finset.range (k-1), (if a = SA k mm r ∧ c = SC k mm r then (1 : ℤ) else 0)
      = if a = r ∧ c = 3*k + r then 1 else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    unfold SA SC
    rw [if_pos hr, if_pos hr]
  have hsplit : k - 1 = q + (k-1-q) := by omega
  have g1t : ∑ r ∈ Finset.range (k-1), (if a = TA k q pp r ∧ c = TC k q pp r then (1 : ℤ) else 0) =
      ∑ r ∈ Finset.range q, (if a = c then (if a = k + pp r then (1 : ℤ) else 0) else 0) +
      ∑ j ∈ Finset.range (k-1-q), (if a = 3*k + (q+j) ∧ c = q + j then (1 : ℤ) else 0) := by
    rw [hsplit, Finset.sum_range_add]
    have e3 : q + (k - 1 - q) - q = k - 1 - q := by omega
    rw [e3]
    congr 1
    · refine Finset.sum_congr rfl (fun r hr => ?_)
      rw [Finset.mem_range] at hr
      have t1 : TA k q pp r = k + pp r := by simp [TA, hr, show r < k - 1 from by omega]
      have t2 : TC k q pp r = k + pp r := by simp [TC, hr, show r < k - 1 from by omega]
      rw [t1, t2]
      split_ifs <;> omega
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have t1 : TA k q pp (q+j) = 3*k + (q+j) := by
        simp [TA, show q + j < k - 1 from by omega]
      have t2 : TC k q pp (q+j) = q + j := by
        simp [TC, show q + j < k - 1 from by omega]
      rw [t1, t2]
  rw [Finset.sum_congr rfl g2t, Finset.sum_congr rfl g2s, Finset.sum_congr rfl g1s, g1t,
    ind_sum2 (k-1) a c (fun r => 3*k + r)]
  have comb : ∑ j ∈ Finset.range (k-1-q), (if a = 3*k + (q+j) ∧ c = q + j then (1 : ℤ) else 0) +
      ∑ j ∈ Finset.range q, (if a = 3*k + j ∧ c = j then (1 : ℤ) else 0) =
      ∑ j ∈ Finset.range (k-1), (if a = 3*k + j ∧ c = j then (1 : ℤ) else 0) := by
    rw [hsplit, Finset.sum_range_add, add_comm]
    have e3 : q + (k - 1 - q) - q = k - 1 - q := by omega
    rw [e3]
  rw [ind_sum3 (k-1) a c k] at comb
  have hc := cnt a
  rw [Finset.sum_sub_distrib] at hc
  rw [Pr_split k (by omega)]
  by_cases hac : a = c
  · subst hac
    simp only [if_pos (rfl : a = a)]
    split_ifs <;> omega
  · simp only [if_neg hac, if_neg (Ne.symm hac), Finset.sum_const_zero]
    split_ifs <;> omega

theorem suff_of (k b : ℕ) (hk : 1 ≤ k) (hb : 0 < b) (z : Fin (2*k) → ℤ) (q : ℕ) (hq : q ≤ k-1)
    (pp mm : ℕ → ℕ)
    (pl : ∀ i < q, pp i < 2*k) (ml : ∀ i < q, mm i < 2*k)
    (pi : ∀ i < q, ∀ j < q, pp i = pp j → i = j) (mi : ∀ i < q, ∀ j < q, mm i = mm j → i = j)
    (pm : ∀ i < q, ∀ j < q, pp i ≠ mm j)
    (cnt : ∀ a, ∑ i ∈ Finset.range q, ((if a = k + pp i then (1 : ℤ) else 0)
      - (if a = k + mm i then (1 : ℤ) else 0)) = zz k z a) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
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
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  fits (profile z)) := by
  have F1 := fun r hr => fh1 (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (mm := mm) (pl := pl)
    (ml := ml) r hr
  refine suff_reduce k b hk hb z (k-1+q) (fun r => cl b (SA k mm r)) (fun r => cl b (SC k mm r))
    (fun r => cl b (TA k q pp r)) (fun r => cl b (TC k q pp r)) ⟨?_, ?_, ?_⟩ ?_ ?_ ?_
  · intro r hr
    exact ⟨cl_lt b _ _ hb (F1 r hr).1, cl_lt b _ _ hb (F1 r hr).2.1⟩
  · intro r hr r' hr' hne
    exact ⟨cl_sep b _ _ hb (fhSA (k := k) (q := q) (hk := hk) (hq := hq) (mm := mm) (mi := mi) r r' hr hr' hne),
      cl_sep b _ _ hb (fhSC (k := k) (q := q) (hk := hk) (hq := hq) (mm := mm) (ml := ml) (mi := mi)
        r r' hr hr' hne),
      cl_sep b _ _ hb (fhTA (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (pl := pl) (pi := pi)
        r r' hr hr' hne),
      cl_sep b _ _ hb (fhTC (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (pi := pi)
        r r' hr hr' hne)⟩
  · intro r hr r' hr'
    exact ⟨cl_sep b _ _ hb (fhST (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (mm := mm) (pl := pl)
        (ml := ml) (pm := pm) r r' hr hr'),
      cl_sep b _ _ hb (fhTS (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (mm := mm) (pl := pl)
        (ml := ml) (pm := pm) r r' hr hr')⟩
  · intro r _
    exact ⟨cl_mod b _, cl_mod b _, cl_mod b _, cl_mod b _⟩
  · intro r hr
    have h := F1 r hr
    exact ⟨(cl_bd b _ (4*k) (by omega)).1, (cl_bd b _ (4*k) (by omega)).1,
      (cl_bd b _ (4*k) h.2.2.2).2, (cl_bd b _ (4*k) h.2.2.1).2⟩
  · intro a c _ _
    show ∑ r ∈ Finset.range (k-1+q), ((if cl b a = cl b (TA k q pp r) ∧ cl b c = cl b (TC k q pp r)
      then (1 : ℤ) else 0) - (if cl b a = cl b (SA k mm r) ∧ cl b c = cl b (SC k mm r) then (1 : ℤ) else 0))
      = Pr k z a c
    simp only [cl_inj b _ _ hb]
    exact count_holes k q hk hq pp mm z cnt a c

lemma enum (k : ℕ) (s : Finset (Fin (2*k))) (n : ℕ) (hn : s.card = n) : ∃ pp : ℕ → ℕ,
    (∀ i < n, pp i < 2*k) ∧ (∀ i < n, ∀ j < n, pp i = pp j → i = j) ∧
    (∀ i < n, ∃ t ∈ s, pp i = t.val) ∧
    (∀ a, ∑ i ∈ Finset.range n, (if a = k + pp i then (1 : ℤ) else 0) =
      ∑ t ∈ s, (if a = k + t.val then (1 : ℤ) else 0)) := by
  let e := s.equivFinOfCardEq hn
  refine ⟨fun i => if h : i < n then (e.symm ⟨i, h⟩).val.val else 0, fun i hi => ?_,
    fun i hi j hj hij => ?_, fun i hi => ?_, fun a => ?_⟩
  · simp only [dif_pos hi]
    exact (e.symm ⟨i, hi⟩).val.isLt
  · simp only [dif_pos hi, dif_pos hj] at hij
    have h1 : e.symm ⟨i, hi⟩ = e.symm ⟨j, hj⟩ := Subtype.ext (Fin.ext hij)
    have h2 := congrArg Fin.val (e.symm.injective h1)
    simpa using h2
  · refine ⟨(e.symm ⟨i, hi⟩).val, (e.symm ⟨i, hi⟩).prop, ?_⟩
    simp only [dif_pos hi]
  · rw [← Fin.sum_univ_eq_sum_range (fun i => if a = k + (if h : i < n then (e.symm ⟨i, h⟩).val.val else 0)
      then (1 : ℤ) else 0) n]
    have e1 : ∀ i : Fin n, (if a = k + (if h : i.val < n then (e.symm ⟨i.val, h⟩).val.val else 0)
        then (1 : ℤ) else 0) = (fun x : s => if a = k + x.val.val then (1 : ℤ) else 0) (e.symm i) := by
      intro i
      simp only [dif_pos i.isLt]
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Equiv.sum_comp e.symm
      (fun x : s => if a = k + x.val.val then (1 : ℤ) else 0)]
    exact Finset.sum_coe_sort s (fun t => if a = k + t.val then (1 : ℤ) else 0)

lemma good_data (k : ℕ) (z : Fin (2*k) → ℤ) (hz : GoodZ k z) : ∃ q : ℕ, ∃ pp mm : ℕ → ℕ, q ≤ k-1 ∧
    (∀ i < q, pp i < 2*k) ∧ (∀ i < q, mm i < 2*k) ∧
    (∀ i < q, ∀ j < q, pp i = pp j → i = j) ∧ (∀ i < q, ∀ j < q, mm i = mm j → i = j) ∧
    (∀ i < q, ∀ j < q, pp i ≠ mm j) ∧
    (∀ a, ∑ i ∈ Finset.range q, ((if a = k + pp i then (1 : ℤ) else 0)
      - (if a = k + mm i then (1 : ℤ) else 0)) = zz k z a) := by
  obtain ⟨h1, h2, h3⟩ := hz
  let P := Finset.univ.filter (fun t : Fin (2*k) => z t = 1)
  let M := Finset.univ.filter (fun t : Fin (2*k) => z t = -1)
  have tern : ∀ t, z t = (if z t = 1 then (1 : ℤ) else 0) - (if z t = -1 then (1 : ℤ) else 0) := by
    intro t
    have := h1 t
    split_ifs <;> omega
  have hPM : P.card = M.card := by
    have e : ∑ t, z t = (P.card : ℤ) - M.card := by
      rw [Finset.sum_congr rfl (fun t _ => tern t), Finset.sum_sub_distrib, Finset.sum_boole,
        Finset.sum_boole]
    rw [h2] at e
    omega
  have hq : P.card ≤ k-1 := by
    have e := h3 P
    have e2 : ∑ i ∈ P, z i = ∑ i ∈ P, (1 : ℤ) := Finset.sum_congr rfl (fun t ht => by
      simp only [P, Finset.mem_filter] at ht
      exact ht.2)
    rw [e2] at e
    simp at e
    omega
  obtain ⟨pp, pl, pi, pmem, psum⟩ := enum k P P.card rfl
  obtain ⟨mm, ml, mi, mmem, msum⟩ := enum k M P.card hPM.symm
  refine ⟨P.card, pp, mm, hq, pl, ml, pi, mi, fun i hi j hj hij => ?_, fun a => ?_⟩
  · obtain ⟨t, ht, e1⟩ := pmem i hi
    obtain ⟨t', ht', e2⟩ := mmem j hj
    have : t = t' := Fin.ext (by omega)
    subst this
    simp only [P, M, Finset.mem_filter] at ht ht'
    rw [ht.2] at ht'
    exact absurd ht'.2 (by norm_num)
  · rw [Finset.sum_sub_distrib, psum, msum]
    simp only [P, M, Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    unfold zz
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have := h1 t
    split_ifs <;> omega

theorem char_suf (k b : ℕ) (hk : 1 ≤ k) (hb : 0 < b) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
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
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  ∀ z, GoodZ k z → fits (profile z)) := by
  intro s l p D mesh C legal rim step hx vy around F V fits profile z hz
  obtain ⟨q, pp, mm, hq, pl, ml, pi, mi, pm, cnt⟩ := good_data k z hz
  exact suff_of k b hk hb z q hq pp mm pl ml pi mi pm cnt

theorem char_fits (k b : ℕ) (hk : 1 ≤ k) (hb : 0 < b) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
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
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  ∀ z, fits (profile z) ↔ GoodZ k z) := by
  have h1 := char_nec k b hk hb
  have h2 := char_suf k b hk hb
  dsimp only at h1 h2 ⊢
  exact fun z => ⟨h1 z, h2 z⟩

end PEqualNP.Outside.L_lib_2322_aux

namespace PEqualNP.Outside.L_lib_2322_aux
theorem fm_farkas : ∀ (c : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → Fin c → ℝ) (b : ι → ℝ),
    (∃ x : Fin c → ℝ, ∀ i, ∑ j, A i j * x j ≤ b i) ∨
    (∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ j, ∑ i, u i * A i j = 0) ∧ ∑ i, u i * b i < 0) := by
  intro c
  induction c with
  | zero =>
    intro ι _ _ A b
    by_cases h : ∀ i : ι, 0 ≤ b i
    · left
      exact ⟨Fin.elim0, fun i => by simpa using h i⟩
    · right
      push Not at h
      obtain ⟨i0, hi0⟩ := h
      refine ⟨fun i => if i = i0 then 1 else 0, ?_, ?_, ?_⟩
      · intro i; dsimp only; split_ifs <;> norm_num
      · intro j; exact j.elim0
      · simpa using hi0
  | succ c ih =>
    intro ι _ _ A b
    let a : ι → ℝ := fun i => A i 0
    let A' : ι → Fin c → ℝ := fun i j => A i j.succ
    let P := { i : ι // 0 < a i }
    let N := { i : ι // a i < 0 }
    let Z := { i : ι // a i = 0 }
    let ι' := Z ⊕ (P × N)
    let Anew : ι' → Fin c → ℝ := fun e j =>
      match e with
      | Sum.inl i => A' i.1 j
      | Sum.inr (i, k) => (-a k.1) * A' i.1 j + a i.1 * A' k.1 j
    let bnew : ι' → ℝ := fun e =>
      match e with
      | Sum.inl i => b i.1
      | Sum.inr (i, k) => (-a k.1) * b i.1 + a i.1 * b k.1
    rcases ih Anew bnew with ⟨x', hx'⟩ | ⟨u', hu'_nn, hu'_col, hu'_rhs⟩
    · left
      let U : P → ℝ := fun i => (b i.1 - ∑ j, A' i.1 j * x' j) / a i.1
      let L : N → ℝ := fun k => (b k.1 - ∑ j, A' k.1 j * x' j) / a k.1
      have hLU : ∀ (i : P) (k : N), L k ≤ U i := by
        intro i k
        have hpair := hx' (Sum.inr (i, k))
        simp only [Anew, bnew, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hpair
        have hai : 0 < a i.1 := i.2
        have hak : 0 < -a k.1 := by linarith [k.2]
        have hcross : (-a k.1) * (∑ j, A' i.1 j * x' j - b i.1) + a i.1 * (∑ j, A' k.1 j * x' j - b k.1) ≤ 0 := by
          linarith
        have h1 : L k = (∑ j, A' k.1 j * x' j - b k.1) / (-a k.1) := by
          dsimp [L]
          field_simp [ne_of_lt k.2, ne_of_gt hak]
          ring
        rw [h1]
        dsimp [U]
        rw [div_le_div_iff₀ hak hai]
        linarith
      have hx0 : ∃ x0 : ℝ, (∀ i : P, x0 ≤ U i) ∧ (∀ k : N, L k ≤ x0) := by
        by_cases hP : (Finset.univ : Finset P).Nonempty
        · obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image (Finset.univ : Finset P) U hP
          exact ⟨U i0, fun i => hi0 i (Finset.mem_univ i), fun k => hLU i0 k⟩
        · by_cases hN : (Finset.univ : Finset N).Nonempty
          · obtain ⟨k0, _, hk0⟩ := Finset.exists_max_image (Finset.univ : Finset N) L hN
            refine ⟨L k0, fun i => (hP ⟨i, Finset.mem_univ i⟩).elim, fun k => hk0 k (Finset.mem_univ k)⟩
          · exact ⟨0, fun i => (hP ⟨i, Finset.mem_univ i⟩).elim, fun k => (hN ⟨k, Finset.mem_univ k⟩).elim⟩
      obtain ⟨x0, hx0U, hx0L⟩ := hx0
      refine ⟨Fin.cons x0 x', fun i => ?_⟩
      rw [Fin.sum_univ_succ]
      change a i * x0 + ∑ j : Fin c, A' i j * x' j ≤ b i
      rcases lt_trichotomy (a i) 0 with hneg | hzero | hpos
      · have hle := hx0L ⟨i, hneg⟩
        dsimp [L] at hle
        have hmul := mul_le_mul_of_nonpos_left hle (le_of_lt hneg)
        have hne : a i ≠ 0 := ne_of_lt hneg
        have hcancel : a i * ((b i - ∑ j, A' i j * x' j) / a i) = b i - ∑ j, A' i j * x' j :=
          mul_div_cancel₀ _ hne
        linarith
      · have hz := hx' (Sum.inl ⟨i, hzero⟩)
        dsimp [Anew, bnew] at hz
        rw [hzero, zero_mul, zero_add]
        exact hz
      · have hle := hx0U ⟨i, hpos⟩
        dsimp [U] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
        have hne : a i ≠ 0 := ne_of_gt hpos
        have hcancel : a i * ((b i - ∑ j, A' i j * x' j) / a i) = b i - ∑ j, A' i j * x' j :=
          mul_div_cancel₀ _ hne
        linarith
    · right
      let u : ι → ℝ := fun i =>
        if h0 : a i = 0 then u' (Sum.inl ⟨i, h0⟩)
        else if hp : 0 < a i then ∑ k : N, (-a k.1) * u' (Sum.inr (⟨i, hp⟩, k))
        else ∑ p : P, a p.1 * u' (Sum.inr (p, ⟨i, lt_of_le_of_ne (not_lt.mp hp) h0⟩))
      have hu_nn : ∀ i, 0 ≤ u i := by
        intro i
        dsimp [u]
        split_ifs with h0 hp
        · exact hu'_nn _
        · exact Finset.sum_nonneg fun k _ => mul_nonneg (by linarith [k.2]) (hu'_nn _)
        · exact Finset.sum_nonneg fun p _ => mul_nonneg (le_of_lt p.2) (hu'_nn _)
      have hsplit : ∀ f : ι → ℝ,
          ∑ i : ι, u i * f i =
            (∑ i : Z, u' (Sum.inl i) * f i.1) +
            (∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * ((-a k.1) * f p.1 + a p.1 * f k.1)) := by
        intro f
        have hpart :
            ∑ i : ι, u i * f i =
              (∑ i ∈ Finset.univ.filter (fun i : ι => a i = 0), u i * f i) +
              (∑ i ∈ Finset.univ.filter (fun i : ι => 0 < a i), u i * f i) +
              (∑ i ∈ Finset.univ.filter (fun i : ι => a i < 0), u i * f i) := by
          have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
            (fun i => a i = 0) (fun i => u i * f i)).symm
          rw [h1]
          have h2 := (Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun i : ι => ¬a i = 0))
            (fun i => 0 < a i) (fun i => u i * f i)).symm
          rw [h2, ← add_assoc]
          congr 1
          · congr 1
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ne_of_gt h, h⟩⟩
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne (not_lt.mp h2) h1, fun h => ⟨ne_of_lt h, not_lt.mpr (le_of_lt h)⟩⟩
        rw [hpart]
        have hZ : ∑ i ∈ Finset.univ.filter (fun i : ι => a i = 0), u i * f i =
            ∑ i : Z, u' (Sum.inl i) * f i.1 := by
          rw [Finset.sum_subtype (Finset.univ.filter (fun i : ι => a i = 0))
            (p := fun i => a i = 0) (fun i => by simp)]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [u, i.2, ↓reduceDIte]
        have hP : ∑ i ∈ Finset.univ.filter (fun i : ι => 0 < a i), u i * f i =
            ∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * ((-a k.1) * f p.1) := by
          rw [Finset.sum_subtype (Finset.univ.filter (fun i : ι => 0 < a i))
            (p := fun i => 0 < a i) (fun i => by simp)]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [u, ne_of_gt p.2, p.2, ↓reduceDIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        have hN : ∑ i ∈ Finset.univ.filter (fun i : ι => a i < 0), u i * f i =
            ∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * (a p.1 * f k.1) := by
          rw [Finset.sum_subtype (Finset.univ.filter (fun i : ι => a i < 0))
            (p := fun i => a i < 0) (fun i => by simp), Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [u, ne_of_lt k.2, not_lt.mpr (le_of_lt k.2), ↓reduceDIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hZ, hP, hN, add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hcol : ∀ j : Fin (c + 1), ∑ i : ι, u i * A i j = 0 := by
        intro j
        refine Fin.cases ?_ ?_ j
        · rw [hsplit (fun i => A i 0)]
          have hz0 : ∑ i : Z, u' (Sum.inl i) * a i.1 = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [i.2, mul_zero]
          have hpn0 : ∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * ((-a k.1) * a p.1 + a p.1 * a k.1) = 0 :=
            Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => by ring
          change (∑ i : Z, u' (Sum.inl i) * a i.1) +
            (∑ p : P, ∑ k : N, u' (Sum.inr (p, k)) * ((-a k.1) * a p.1 + a p.1 * a k.1)) = 0
          rw [hz0, hpn0, add_zero]
        · intro j'
          rw [hsplit (fun i => A i j'.succ)]
          have heq := hu'_col j'
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at heq
          exact heq
      have hrhs : ∑ i : ι, u i * b i < 0 := by
        rw [hsplit b]
        have hlt := hu'_rhs
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hlt
        exact hlt
      exact ⟨u, hu_nn, hcol, hrhs⟩

end PEqualNP.Outside.L_lib_2322_aux

namespace PEqualNP.Outside.L_lib_2322_aux
namespace Hidden
open Finset
variable {r d : ℕ}
def dot (a y : Fin d → ℝ) := ∑ j,a j*y j
def feasible (A : Fin r → Fin d → ℝ) (bound : Fin r → ℝ) (S : Finset (Fin r)) :=
  ∃ y,∀ i ∈ S,dot (A i) y ≤ bound i
lemma convexRow (a : Fin d → ℝ) (c : ℝ) : Convex ℝ {y | dot a y ≤ c} := by
  apply convex_halfSpace_le
  constructor
  · intro y z
    simp [dot,mul_add,Finset.sum_add_distrib]
  · intro t y
    simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
lemma small {A : Fin r → Fin d → ℝ} {rhs : Fin r → ℝ} (bad : ¬feasible A rhs univ) :
    ∃ S : Finset (Fin r),S.card ≤ d+1 ∧ ¬feasible A rhs S := by
  classical
  by_contra! all
  apply bad
  let H (i : Fin r) : Set (Fin d → ℝ) := {y | dot (A i) y ≤ rhs i}
  have h := Convex.helly_theorem' (s:=univ) (F:=H) (fun i _ => convexRow (A i) (rhs i)) (by
    intro I _ hi
    have cap : I.card ≤ d+1 := by simpa using hi
    obtain ⟨y,hy⟩ := all I cap
    exact ⟨y,by simpa [H] using hy⟩)
  simpa [feasible,H] using h
lemma minimal {A : Fin r → Fin d → ℝ} {rhs : Fin r → ℝ} (S : Finset (Fin r)) (bad : ¬feasible A rhs S) :
    ∃ T : Finset (Fin r),T ⊆ S ∧ T.Nonempty ∧ ¬feasible A rhs T ∧ ∀ i ∈ T,feasible A rhs (T.erase i) := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih

  by_cases ok : ∀ i ∈ S,feasible A rhs (S.erase i)
  · have non : S.Nonempty := by
      by_contra! emp
      rw [emp] at bad
      exact bad ⟨0,by simp⟩
    exact ⟨S,Subset.rfl,non,bad,ok⟩
  · push Not at ok
    obtain ⟨i,hi,fail⟩ := ok
    obtain ⟨T,sub,non,bad',full⟩ := ih _ (Finset.erase_ssubset hi) fail
    exact ⟨T,sub.trans (Finset.erase_subset ..),non,bad',full⟩
lemma smallCore {A : Fin r → Fin d → ℝ} {rhs : Fin r → ℝ} (bad : ¬feasible A rhs univ) :
    ∃ T : Finset (Fin r),T.card ≤ d+1 ∧ T.Nonempty ∧ ¬feasible A rhs T ∧ ∀ i ∈ T,feasible A rhs (T.erase i) := by
  obtain ⟨S,card,fail⟩ := small bad
  obtain ⟨T,sub,non,bad',full⟩ := minimal S fail
  exact ⟨T,(Finset.card_le_card sub).trans card,non,bad',full⟩
end Hidden
end PEqualNP.Outside.L_lib_2322_aux

namespace PEqualNP.Outside.L_lib_2322_aux.Hidden
open Finset
variable {r d : ℕ} {A : Fin r → Fin d → ℝ} {S : Finset (Fin r)}
def cancels (A : Fin r → Fin d → ℝ) (S : Finset (Fin r)) (u : S → ℝ) :=
  ∀ j,∑ i : S,u i*A i j=0
def price (S : Finset (Fin r)) (u : S → ℝ) (b : Fin r → ℝ) := ∑ i : S,u i*b i
lemma nonnegPrice {u : S → ℝ} {rhs : Fin r → ℝ}
    (nn : ∀ i,0 ≤ u i) (can : cancels A S u) (y : Fin d → ℝ)
    (ok : ∀ i : S,0 < u i → dot (A i) y ≤ rhs i) : 0 ≤ price S u rhs := by
  have le : ∀ i : S,u i*dot (A i) y ≤ u i*rhs i := by
    intro i
    rcases (nn i).eq_or_lt with h|h
    · simp [←h]
    · exact mul_le_mul_of_nonneg_left (ok i h) (nn i)
  have h := sum_le_sum (s:=univ) (fun i _ => le i)
  have lhs : (∑ i : S,u i*dot (A i) y)=0 := by
    simp only [dot,mul_sum,←mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [←sum_mul,can,zero_mul] <;> simp
  exact lhs ▸ h
lemma nonnegOmit {u : S → ℝ} {rhs : Fin r → ℝ} (nn : ∀ i,0 ≤ u i) (can : cancels A S u)
    (j : S) (zero : u j=0) (relax : feasible A rhs (S.erase j.val)) : 0 ≤ price S u rhs := by
  obtain ⟨y,hy⟩ := relax
  apply nonnegPrice nn can y
  intro i ip
  apply hy
  refine mem_erase.mpr ⟨?_,i.property⟩
  intro h
  have eq : i=j := Subtype.ext h
  simp [eq,zero] at ip
lemma certificate {rhs : Fin r → ℝ} (bad : ¬feasible A rhs S) (relax : ∀ i ∈ S,feasible A rhs (S.erase i)) :
    ∃ u : S → ℝ,(∀ i,0 < u i) ∧ cancels A S u ∧ price S u rhs < 0 := by
  classical
  rcases fm_farkas d (fun i : S => A i) (fun i : S => rhs i) with ⟨y,hy⟩|⟨u,un,uc,up⟩
  · exact False.elim (bad ⟨y,fun i hi => hy ⟨i,hi⟩⟩)
  · refine ⟨u,?_,uc,up⟩
    intro i
    rcases (un i).eq_or_lt with eq|lt
    · exact False.elim ((not_lt_of_ge (nonnegOmit un uc i eq.symm (relax i i.property))) up)
    · exact lt
lemma shared {rhs : Fin r → ℝ} (non : S.Nonempty) (bad : ¬feasible A rhs S) (relax : ∀ i ∈ S,feasible A rhs (S.erase i))
    (v : S → ℝ) (pos : ∀ i,0 < v i) (cv : cancels A S v) : price S v rhs < 0 := by
  classical
  obtain ⟨u,pu,cu,neg⟩ := certificate bad relax
  letI : Nonempty S := ⟨⟨non.choose,non.choose_spec⟩⟩
  obtain ⟨j,_,mn⟩ := Finset.exists_min_image (univ : Finset S) (fun i => u i/v i) univ_nonempty
  let t := u j/v j
  let w i := u i-t*v i
  have wt i : 0 ≤ w i := by
    have m : t ≤ u i/v i := mn i (mem_univ _)
    exact sub_nonneg.mpr ((le_div_iff₀ (pos i)).mp m)
  have drop : w j=0 := by dsimp [w,t];rw [div_mul_cancel₀ _ (pos j).ne'];ring
  have cw : cancels A S w := by
    intro a
    simp only [w,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,cu a,cv a,mul_zero,sub_zero]
  have zero := nonnegOmit wt cw j drop (relax j j.property)
  have priceW : price S w rhs=price S u rhs-t*price S v rhs := by
    simp only [price,w,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
  rw [priceW] at zero
  by_contra! nv
  have tt : 0 ≤ t := (div_pos (pu j) (pos j)).le
  linarith [mul_nonneg tt nv]
end PEqualNP.Outside.L_lib_2322_aux.Hidden

namespace PEqualNP.Outside.L_lib_2322_aux.Hidden
open Finset
variable {r d : ℕ} {B : Type} [Fintype B] (A : Fin r → Fin d → ℝ)
theorem separateCount (rhs : B → Fin r → ℝ) (bad : ∀ z,¬feasible A (rhs z) univ)
    (mid : ∀ z w,z≠w → feasible A (fun i => (rhs z i+rhs w i)/2) univ) :
    Fintype.card B ≤ ∑ j ∈ range (d+1),Nat.choose r (j+1) := by
  classical
  choose S card non fail relax using fun z => smallCore (bad z)
  have inj : Function.Injective S := by
    intro z w eq
    by_contra ne
    have badW : ¬feasible A (rhs w) (S z) := eq ▸ fail w
    have omitW : ∀ i ∈ S z,feasible A (rhs w) ((S z).erase i) := eq ▸ relax w
    obtain ⟨u,pos,can,negative⟩ := certificate (fail z) (relax z)
    have negativeW := shared (non z) badW omitW u pos can
    obtain ⟨y,hy⟩ := mid z w ne
    have bound := nonnegPrice (rhs:=fun i => (rhs z i+rhs w i)/2) (fun i => (pos i).le) can y
      (fun i _ => hy i (mem_univ _))
    have av : price (S z) u (fun i => (rhs z i+rhs w i)/2)=(price (S z) u (rhs z)+price (S z) u (rhs w))/2 := by
      simp only [price,mul_div_assoc',mul_add,←sum_div,←sum_add_distrib]
    rw [av] at bound
    linarith
  let Box := (j : Fin (d+1)) × ↥((univ : Finset (Fin r)).powersetCard (j.val+1))
  let key (z : B) : Box :=
    let j : Fin (d+1) := ⟨(S z).card-1,by have a := card z;have b := (non z).card_pos;omega⟩
    ⟨j,⟨S z,mem_powersetCard.mpr ⟨subset_univ _,by dsimp [j];have h := (non z).card_pos;omega⟩⟩⟩
  have ki : Function.Injective key := fun x y eq => inj (congrArg (fun v : Box => v.2.val) eq)
  have h := Fintype.card_le_of_injective key ki
  rw [←Fin.sum_univ_eq_sum_range (fun j => r.choose (j+1)) (d+1)]
  simpa [Box,Fintype.card_sigma,card_powersetCard,Fin.sum_univ_eq_sum_range] using h
end PEqualNP.Outside.L_lib_2322_aux.Hidden

namespace PEqualNP.Outside.L_lib_2322_aux
namespace Profiles
open Finset
abbrev I (k : ℕ) := Fin (2*k)
abbrev F (k : ℕ) := Fin (4*k) × Fin (4*k)
abbrev Z (k : ℕ) := I k → ℤ
def admissible {k} (z : Z k) := (∀ i,(z i).natAbs ≤ 1) ∧ ∑ i,z i=0
noncomputable def prof {k} (z : Z k) (h : F k) : ℤ :=
  letI : ∀ Q : Prop,Decidable Q := Classical.propDecidable
  if h.1.val < k-1 ∧ h.2.val=3*k+h.1.val then -1 else
  if h.2.val < k-1 ∧ h.1.val=3*k+h.2.val then 1 else
  if h.1.val=h.2.val then ∑ i : I k,if h.1.val=k+i.val then z i else 0 else 0
def pin {k} (i : I k) : F k := (⟨k+i.val,by have h := i.isLt;omega⟩,⟨k+i.val,by have h := i.isLt;omega⟩)
lemma recover {k} (z : Z k) (i : I k) : prof z (pin i)=z i := by
  classical
  have n : ¬ k+i.val < k-1 := by omega
  simp only [prof,pin,n,false_and,ite_false,ite_true,Nat.add_right_inj]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [show i.val≠j.val by exact fun h => ne (Fin.ext h.symm)]
  · simp
lemma linearMid {k} (z w m : Z k) (eq : ∀ i,2*m i=z i+w i) (h : F k) :
    2*prof m h=prof z h+prof w h := by
  classical
  unfold prof
  split_ifs <;> try (ring <;> done)
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [eq]
def word {k} (P : Finset (I k)) (i : I k) : ℤ := if i ∈ P then 1 else -1
def center {k} (P Q : Finset (I k)) (i : I k) : ℤ :=
  if i ∈ P ∧ i ∈ Q then 1 else if i ∉ P ∧ i ∉ Q then -1 else 0
lemma twice {k} (P Q : Finset (I k)) (i : I k) : 2*center P Q i=word P i+word Q i := by
  by_cases l : i ∈ P <;> by_cases r : i ∈ Q <;> norm_num [word,center,l,r]
lemma wordSum {k} (P : Finset (I k)) (sz : P.card=k) : ∑ i,word P i=0 := by
  have eq (i : I k) : word P i=2*(if i ∈ P then 1 else 0)-1 := by by_cases h : i∈P <;> norm_num [word,h]
  simp [eq,Finset.sum_sub_distrib,←mul_sum,sz,I] <;> ring
lemma wordAdm {k} (P : Finset (I k)) (sz : P.card=k) : admissible (word P) := by
  exact ⟨fun i => by unfold word;split_ifs <;> decide,wordSum P sz⟩
lemma wordBad {k} (P : Finset (I k)) (sz : P.card=k) : ¬GoodZ k (word P) := by
  intro good
  have h := good.2.2 P
  have eq : (∑ i ∈ P,word P i)=P.card  := by
    calc _ = ∑ i ∈ P,(1:ℤ) := sum_congr rfl (fun i hi => by simp [word,hi])
         _ = _ := by simp
  rw [eq,sz] at h;omega
lemma centerSum {k} (P Q : Finset (I k)) (sp : P.card=k) (sq : Q.card=k) : ∑ i,center P Q i=0 := by
  have h : 2*(∑ i,center P Q i)= ∑ i,(word P i+word Q i) := by rw [mul_sum];exact sum_congr rfl (fun i _ => twice P Q i)
  rw [sum_add_distrib,wordSum P sp,wordSum Q sq] at h;omega
lemma centerBox {k} (P Q : Finset (I k)) (i : I k) : -1 ≤ center P Q i ∧ center P Q i ≤ 1 := by
  unfold center;split_ifs <;> decide
lemma centerAdm {k} (P Q : Finset (I k)) (sp : P.card=k) (sq : Q.card=k) : admissible (center P Q) := by
  exact ⟨fun i => by unfold center;split_ifs <;> decide,centerSum P Q sp sq⟩
lemma centerGood {k} (P Q : Finset (I k)) (sp : P.card=k) (sq : Q.card=k) (ne : P≠Q) : GoodZ k (center P Q) := by
  refine ⟨centerBox P Q,centerSum P Q sp sq,?_⟩
  have short : (P ∩ Q).card < k := by
    by_contra! big
    have eq := Finset.eq_of_subset_of_card_le (inter_subset_left : P ∩ Q ⊆ P) (by omega)
    have sub : P ⊆ Q := eq ▸ inter_subset_right
    exact ne (Finset.eq_of_subset_of_card_le sub (by omega))
  intro U
  have bound (i : I k) : center P Q i ≤ if i ∈ P ∩ Q then 1 else 0 := by
    by_cases l : i∈P <;> by_cases r : i∈Q <;> norm_num [center,l,r]
  have all := sum_le_sum (s:=U) (fun i _ => bound i)
  have count : (∑ i ∈ U,if i ∈ P ∩ Q then (1:ℤ) else 0) ≤ (P ∩ Q).card := by
    calc _ ≤ ∑ i : I k,if i ∈ P ∩ Q then (1:ℤ) else 0 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by split_ifs <;> decide)
         _ = _ := by
           simp
           congr 1
           ext a
           simp
  omega
end Profiles
end PEqualNP.Outside.L_lib_2322_aux

namespace PEqualNP.Outside.L_lib_2322_aux
namespace Budgets
open Finset
variable {G : ℕ}
noncomputable def available (K : ℝ) (y : Fin G → ℝ) (j : Fin (G+1)) : ℝ := Fin.lastCases (K-∑ i,y i) (fun i => y i) j
def coeff (j : Fin (G+1)) (t : Fin G) : ℝ := Fin.lastCases 1 (fun i => if i=t then -1 else 0) j
noncomputable def limit (K : ℝ) (j : Fin (G+1)) : ℝ := Fin.lastCases K (fun _ => 0) j
lemma one (K a : ℝ) (j : Fin (G+1)) (y : Fin G → ℝ) :
    (a+∑ t,coeff j t*y t ≤ limit K j) ↔ a ≤ available K y j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [coeff,limit,available];constructor <;> intro h <;> linarith
  · simp [coeff,limit,available,ite_mul]
lemma sumAll (K : ℝ) (y : Fin G → ℝ) : ∑ j,available K y j=K := by
  rw [Fin.sum_univ_castSucc];simp [available]
lemma feasible (K : ℝ) (u : Fin (G+1) → ℝ) :
    (∃ y : Fin G → ℝ,∀ j,u j ≤ available K y j) ↔ ∑ j,u j ≤ K := by
  constructor
  · rintro ⟨y,hy⟩
    exact (sum_le_sum (s:=univ) (fun i _ => hy i)).trans_eq (sumAll K y)
  · intro h
    refine ⟨fun i => u i.castSucc,?_⟩
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.sum_univ_castSucc] at h
      simpa [available] using (show u (Fin.last G) ≤ K-∑ i : Fin G,u i.castSucc by linarith)
    · simp [available]
end Budgets
end PEqualNP.Outside.L_lib_2322_aux

namespace PEqualNP.Outside.L_lib_2322_aux
namespace Blocks
open Finset
variable {n G : ℕ}
def width (n G : ℕ) := (n+G)/(G+1)
def groupAt (G : ℕ) (i : Fin n) : Fin (G+1) := ⟨i.val % (G+1),Nat.mod_lt _ (by omega)⟩
def slotAt (G : ℕ) (i : Fin n) : Fin (width n G) := by
  refine ⟨i.val/(G+1),?_⟩
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos G)).mpr
  rw [Nat.succ_mul]
  have h := Nat.div_mul_le_self i.val (G+1)
  have hi := i.isLt
  simp only [Nat.succ_eq_add_one]
  omega
lemma identify {i j : Fin n} (a : groupAt G i=groupAt G j) (b : slotAt G i=slotAt G j) : i=j := by
  apply Fin.ext
  have ha := congrArg Fin.val a
  have hb := congrArg Fin.val b
  change i.val % (G+1)=j.val % (G+1) at ha
  change i.val/(G+1)=j.val/(G+1) at hb
  rw [←Nat.mod_add_div i.val (G+1),ha,hb,Nat.mod_add_div]
abbrev Mask (n G) := Fin (width n G) → Bool
def selected (j : Fin (G+1)) (m : Mask n G) (i : Fin n) := groupAt G i=j ∧ m (slotAt G i)=true
noncomputable def coef (j : Fin (G+1)) (m : Mask n G) (i : Fin n) : ℝ :=
  if groupAt G i=j ∧ m (slotAt G i)=true then 1 else 0
noncomputable def load (z : Fin n → ℝ) (j : Fin (G+1)) : ℝ :=
  ∑ i,if groupAt G i=j then max (z i) 0 else 0
noncomputable def value (z : Fin n → ℝ) (j : Fin (G+1)) (m : Mask n G) : ℝ := ∑ i,coef j m i*z i
lemma leLoad (z : Fin n → ℝ) (j : Fin (G+1)) (m : Mask n G) : value z j m ≤ load z j := by
  apply sum_le_sum
  intro i _
  by_cases eq : groupAt G i=j <;> cases bit : m (slotAt G i) <;> simp [coef,eq,bit]
lemma attained (z : Fin n → ℝ) (j : Fin (G+1)) : ∃ m,value z j m=load z j := by
  classical
  let m (t : Fin (width n G)) := decide (∃ i : Fin n,groupAt G i=j ∧ slotAt G i=t ∧ 0 < z i)
  refine ⟨m,sum_congr rfl ?_⟩
  intro i _
  by_cases eq : groupAt G i=j
  · have bit : m (slotAt G i)=true ↔ 0 < z i := by
      simp only [m,decide_eq_true_eq]
      constructor
      · rintro ⟨v,gv,sv,positive⟩
        exact (identify (gv.trans eq.symm) sv) ▸ positive
      · exact fun zp => ⟨i,eq,rfl,zp⟩
    by_cases pos : 0 < z i
    · simp [coef,eq,bit.mpr pos,max_eq_left pos.le]
    · simp [coef,eq,show m (slotAt G i)≠true from fun h => pos (bit.mp h),max_eq_right (le_of_not_gt pos)]
  · simp [coef,eq]
lemma loadSum (z : Fin n → ℝ) : ∑ j : Fin (G+1),load z j=∑ i,max (z i) 0 := by
  unfold load
  rw [sum_comm]
  simp
theorem system (z : Fin n → ℝ) (K : ℝ) :
    (∃ y : Fin G → ℝ,∀ j : Fin (G+1),∀ m : Mask n G,value z j m+∑ i,Budgets.coeff j i*y i ≤ Budgets.limit K j) ↔
      ∑ i,max (z i) 0 ≤ K := by
  rw [←loadSum (G:=G),←Budgets.feasible]
  constructor
  · rintro ⟨y,items⟩
    refine ⟨y,fun j => ?_⟩
    obtain ⟨m,eq⟩ := attained z j
    exact eq ▸ (Budgets.one K _ j y).mp (items j m)
  · rintro ⟨y,items⟩
    exact ⟨y,fun j m => (Budgets.one K _ j y).mpr ((leLoad z j m).trans (items j))⟩
end Blocks
end PEqualNP.Outside.L_lib_2322_aux

namespace PEqualNP.Outside.L_lib_2322_aux
open Finset Profiles
def Lifted (k r d : ℕ) := ∃ (coef : Fin r → F k → ℝ) (aux : Fin r → Fin d → ℝ) (limit : Fin r → ℝ),
  ∀ z,admissible z → (GoodZ k z ↔ ∃ y : Fin d → ℝ,∀ i,
    (∑ a,coef i a*((prof z a:ℤ):ℝ))+(∑ j,aux i j*y j) ≤ limit i)
lemma lowerLift {k r d} (ok : Lifted k r d) : Nat.choose (2*k) k ≤ ∑ j ∈ range (d+1),Nat.choose r (j+1) := by
  classical
  obtain ⟨coef,aux,limit,spec⟩ := ok
  let fam := (univ : Finset (I k)).powersetCard k
  have size (P : fam) : P.val.card=k := (mem_powersetCard.mp P.property).2
  let score (z : Z k) (i : Fin r) := ∑ a,coef i a*((prof z a:ℤ):ℝ)
  let bound (z : Z k) (i : Fin r) := limit i-score z i
  have law (z : Z k) (hz : admissible z) : GoodZ k z ↔ Hidden.feasible aux (bound z) univ := by
    rw [spec z hz]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,fun i _ => by have h := hy i;change (∑ j,aux i j*y j) ≤ limit i-score z i;change score z i+_ ≤ _ at h;linarith⟩
    · rintro ⟨y,hy⟩
      refine ⟨y,fun i => ?_⟩
      have h := hy i (mem_univ _)
      change (∑ j,aux i j*y j) ≤ limit i-score z i at h
      change score z i+_ ≤ _
      linarith
  have bad (P : fam) : ¬Hidden.feasible aux (bound (word P.val)) univ :=
    fun h => wordBad P.val (size P) ((law _ (wordAdm P.val (size P))).mpr h)
  have middle (P Q : fam) (ne : P≠Q) :
      Hidden.feasible aux (fun i => (bound (word P.val) i+bound (word Q.val) i)/2) univ := by
    let m := center P.val Q.val
    have good : GoodZ k m := centerGood P.val Q.val (size P) (size Q) (fun e => ne (Subtype.ext e))
    have feasible := (law m (centerAdm P.val Q.val (size P) (size Q))).mp good
    have pair (a : F k) : 2*((prof m a:ℤ):ℝ)=((prof (word P.val) a:ℤ):ℝ)+((prof (word Q.val) a:ℤ):ℝ) := by
      exact_mod_cast linearMid _ _ _ (twice P.val Q.val) a
    have eq (i : Fin r) : 2*score m i=score (word P.val) i+score (word Q.val) i := by
      simp only [score,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro a _
      linear_combination coef i a*pair a
    have ex (i : Fin r) : bound m i=(bound (word P.val) i+bound (word Q.val) i)/2 := by dsimp [bound];linarith [eq i]
    simpa only [show bound m=(fun i => (bound (word P.val) i+bound (word Q.val) i)/2) from funext ex] using feasible
  have c := Hidden.separateCount aux (fun P : fam => bound (word P.val)) bad middle
  simpa [fam,I] using c
lemma positiveCriterion {k} (z : Z k) (hz : admissible z) :
    GoodZ k z ↔ (∑ i,max ((z i:ℤ):ℝ) 0) ≤ (k:ℝ)-1 := by
  classical
  have row (i) : -1 ≤ z i ∧ z i ≤ 1 := by have h := hz.1 i;omega
  have pos : (∑ i,max (z i) 0)=∑ i ∈ univ.filter (fun i => 0 < z i),z i := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hp : 0 < z i
    · simp [hp,max_eq_left hp.le]
    · simp [hp,max_eq_right (le_of_not_gt hp)]
  have castEq : (∑ i,max ((z i:ℤ):ℝ) 0)=((∑ i,max (z i) 0:ℤ):ℝ) := by push_cast;rfl
  rw [castEq]
  constructor
  · intro good
    have h := good.2.2 (univ.filter (fun i => 0 < z i))
    rw [←pos] at h
    exact_mod_cast h
  · intro h
    have h' : ∑ i,max (z i) 0 ≤ (k:ℤ)-1 := by exact_mod_cast h
    refine ⟨row,hz.2,fun P => ?_⟩
    calc ∑ i ∈ P,z i ≤ ∑ i ∈ P,max (z i) 0 := sum_le_sum (fun i _ => le_max_left ..)
         _ ≤ ∑ i,max (z i) 0 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => le_max_right ..)
         _ ≤ _ := h'
noncomputable def liftCoef {k} (a : I k → ℝ) (h : F k) := ∑ i,if pin i=h then a i else 0
lemma liftEval {k} (a : I k → ℝ) (z : Z k) : (∑ h,liftCoef a h*((prof z h:ℤ):ℝ))=∑ i,a i*(z i:ℝ) := by
  classical
  simp only [liftCoef,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul,recover]
end PEqualNP.Outside.L_lib_2322_aux

namespace PEqualNP.Outside.L_lib_2322_aux
open Profiles
theorem upperLift (k G : ℕ) : Lifted k ((G+1)*2^(Blocks.width (2*k) G)) G := by
  classical
  let T := Fin (G+1) × Blocks.Mask (2*k) G
  let n := (G+1)*2^(Blocks.width (2*k) G)
  have card : Fintype.card T=n := by simp [T,n,Blocks.Mask,Fintype.card_prod]
  let e : T ≃ Fin n := Fintype.equivFinOfCardEq card
  let weight (t : T) := Blocks.coef t.1 t.2
  let K : ℝ := (k:ℝ)-1
  refine ⟨fun i => liftCoef (weight (e.symm i)),fun i => Budgets.coeff (e.symm i).1,
    fun i => Budgets.limit K (e.symm i).1,?_⟩
  intro z hz
  rw [positiveCriterion z hz,←Blocks.system (G:=G)]
  constructor
  · rintro ⟨y,law⟩
    refine ⟨y,fun i => ?_⟩
    rw [liftEval]
    exact law (e.symm i).1 (e.symm i).2
  · rintro ⟨y,law⟩
    refine ⟨y,fun j mask => ?_⟩
    have h := law (e (j,mask))
    simpa only [Equiv.symm_apply_apply,liftEval,weight,Blocks.value,K] using h
end PEqualNP.Outside.L_lib_2322_aux

open PEqualNP.Outside.L_lib_2322_aux
theorem PEqualNP.Outside.L_lib_2322 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k b : ℕ, 0 < k → 0 < b →
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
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
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  let allowed := fun (z : Fin (2*k) → ℤ) => (∀ i, (z i).natAbs ≤ 1) ∧ (∑ i, z i) = 0
  let lifted := fun (r d : ℕ) =>
    ∃ (coef : Fin r → F → ℝ) (aux : Fin r → Fin d → ℝ) (rhs : Fin r → ℝ),
      ∀ z, allowed z → (fits (profile z) ↔ ∃ y : Fin d → ℝ, ∀ t : Fin r,
        (∑ h : F, coef t h * ((profile z h : ℤ) : ℝ)) +
          (∑ j : Fin d, aux t j * y j) ≤ rhs t)
  (∀ r d : ℕ, lifted r d → Nat.choose (2*k) k ≤
    ∑ j ∈ Finset.range (d+1), Nat.choose r (j+1)) ∧
  ∀ g : ℕ, 1 ≤ g → g ≤ 2*k →
    lifted (g*2^((2*k+g-1)/g)) (g-1)) := by
  intro k b hk hb s l p D mesh C legal rim step hx vy around F V fits profile allowed lifted
  classical
  have geom : ∀ z,fits (profile z) ↔ GoodZ k z := char_fits k b (by omega) hb
  have eq (r d) : lifted r d ↔ Lifted k r d := by
    constructor
    · rintro ⟨c,a,limit,ok⟩
      exact ⟨c,a,limit,fun z hz => (geom z).symm.trans (ok z hz)⟩
    · rintro ⟨c,a,limit,ok⟩
      exact ⟨c,a,limit,fun z hz => (geom z).trans (ok z hz)⟩
  refine ⟨fun r d ok => lowerLift ((eq r d).mp ok),?_⟩
  intro g pos _
  obtain ⟨G,rfl⟩ : ∃ G,g=G+1 := ⟨g-1,by omega⟩
  apply (eq _ _).mpr
  simpa [Blocks.width,Nat.add_assoc] using upperLift k G
