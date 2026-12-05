import Mathlib

namespace PEqualNP.Outside.L_clb_317_aux

namespace Clb317

abbrev Signal := ℤ → ℚ

def diff (n : ℕ) (f : Signal) : Signal := fun x => f x - f (x - n)
def window (n : ℕ) (f : Signal) : Signal := fun x => ∑ i ∈ Finset.range n, f (x-i)
def step (t : ℤ) : Signal := fun x => if t ≤ x then 1 else 0

theorem commute (n m : ℕ) (f : Signal) :
    diff n (window m f) = window m (diff n f) := by
  funext x
  simp only [diff,window,Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  omega

theorem telescopes (n : ℕ) (f : Signal) : window n (diff 1 f) = diff n f := by
  induction n with
  | zero => funext x; simp [window,diff]
  | succ n ih =>
    funext x
    have h := congrFun ih x
    simp only [window,diff,Nat.cast_one] at h ⊢
    rw [Finset.sum_range_succ,h]
    rw [show x - (n:ℤ) - 1 = x - ((n+1:ℕ):ℤ) by omega]
    ring

theorem exchange (n m : ℕ) (f : Signal) :
    diff n (window m f) = window n (diff m f) := by
  rw [← telescopes n, commute, telescopes m]

theorem cube_exchange (a b c w : ℕ) (f : Signal) :
    diff a (diff b (diff c (window w (window w (window w f))))) =
      window c (window b (window a (diff w (diff w (diff w f))))) := by
  rw [exchange c w, commute b c, commute a c]
  rw [commute w w, exchange b w, commute a b]
  rw [commute w w, commute w w, exchange a w]

theorem kernel (w : ℕ) (t x : ℤ) :
    diff w (diff w (diff w (step t))) x =
        if x < t then 0 else if x < t+w then 1 else if x < t+2*w then -2 else
          if x < t+3*w then 1 else 0 := by
  simp only [diff,step]
  split_ifs <;> first | omega | norm_num

theorem kernel_lower (w : ℕ) (t x : ℤ) : -2 ≤ diff w (diff w (diff w (step t))) x := by
  rw [kernel]
  split_ifs <;> norm_num

theorem cube_lower (a b c w : ℕ) (t x : ℤ) :
    -2 * (a:ℚ) * b * c ≤ diff a (diff b (diff c (window w (window w (window w (step t)))))) x := by
  rw [cube_exchange]
  simp only [window]
  calc
    _ = ∑ i ∈ Finset.range c, ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a, (-2:ℚ) := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => kernel_lower _ _ _

theorem cube_core (a b c w : ℕ) (t x : ℤ) (lo : t + a + b + c ≤ x) (hi : x < t+w) :
    diff a (diff b (diff c (window w (window w (window w (step t)))))) x = (a:ℚ)*b*c := by
  rw [cube_exchange]
  simp only [window]
  calc
    _ = ∑ i ∈ Finset.range c, ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range a, (1:ℚ) := by
      apply Finset.sum_congr rfl; intro i hi'
      apply Finset.sum_congr rfl; intro j hj'
      apply Finset.sum_congr rfl; intro k hk'
      simp only [Finset.mem_range] at hi' hj' hk'
      rw [kernel, ite_eq_right (by omega), ite_eq_left (by omega)]
    _ = _ := by simp; ring

end Clb317

namespace Clb317

abbrev Edge := Nat × Nat
abbrev Triple := Nat × Nat × Nat

def m₁ : Edge := (0,1)
def m₂ : Edge := (2,3)
def m₃ : Edge := (4,5)
def marks : Finset Edge := {m₁,m₂,m₃}

def sides (u : Triple) : Finset Edge := {(u.1,u.2.1), (u.1,u.2.2), (u.2.1,u.2.2)}

def tri (v : Nat) (G : Finset Edge) : Finset Triple :=
  ((Finset.range v).product ((Finset.range v).product (Finset.range v))).filter
    (fun u => u.1 < u.2.1 ∧ u.2.1 < u.2.2 ∧ (u.1,u.2.1) ∈ G ∧
      (u.1,u.2.2) ∈ G ∧ (u.2.1,u.2.2) ∈ G)

def loss (v : Nat) (G : Finset Edge) (e : Edge) : Nat :=
  ((tri v G).filter (fun u => e ∈ sides u)).card

theorem side_exclusive (u : Triple) :
    (m₁ ∈ sides u → m₂ ∉ sides u ∧ m₃ ∉ sides u) ∧
    (m₂ ∈ sides u → m₃ ∉ sides u) := by
  rcases u with ⟨a,b,c⟩
  simp only [sides,m₁,m₂,m₃,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  omega

theorem tri_erase (v : Nat) (G d : Finset Edge) :
    tri v (G \ d) = (tri v G).filter (fun u => Disjoint (sides u) d) := by
  ext u
  simp [tri,sides, Finset.disjoint_left,Finset.mem_sdiff]
  tauto

theorem count_erase (v : Nat) (G d : Finset Edge) (hd : d ⊆ marks) :
    (tri v (G \ d)).card + (if m₁ ∈ d then loss v G m₁ else 0) +
        (if m₂ ∈ d then loss v G m₂ else 0) + (if m₃ ∈ d then loss v G m₃ else 0) =
      (tri v G).card := by
  classical
  rw [tri_erase]
  have atMarks : ∀ {u : Triple}, Disjoint (sides u) d ↔
      ¬(m₁ ∈ sides u ∧ m₁ ∈ d) ∧ ¬(m₂ ∈ sides u ∧ m₂ ∈ d) ∧
      ¬(m₃ ∈ sides u ∧ m₃ ∈ d) := by
    intro u
    rw [Finset.disjoint_left]
    constructor
    · grind
    · intro h e he hed
      have hmem := hd hed
      simp only [marks,Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> tauto
  conv_rhs => rw [Finset.card_eq_sum_ones]
  have tally (p : Triple → Prop) [DecidablePred p] : ((tri v G).filter p).card =
      ∑ u ∈ tri v G, if p u then 1 else 0 := by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  simp only [loss, tally]
  have gate (P : Prop) [Decidable P] (f : Triple → Nat) :
      (if P then ∑ u ∈ tri v G, f u else 0) = ∑ u ∈ tri v G, if P then f u else 0 := by
    by_cases h : P <;> simp [h]
  rw [gate,gate,gate,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  have hexc := side_exclusive u
  simp only [atMarks]
  by_cases h₁ : m₁ ∈ sides u
  · obtain ⟨h₂,h₃⟩ := hexc.1 h₁
    by_cases d₁ : m₁ ∈ d <;> simp [h₁,h₂,h₃,d₁]
  by_cases h₂ : m₂ ∈ sides u
  · have h₃ := hexc.2 h₂
    by_cases d₂ : m₂ ∈ d <;> simp [h₁,h₂,h₃,d₂]
  by_cases h₃ : m₃ ∈ sides u
  · by_cases d₃ : m₃ ∈ d <;> simp [h₁,h₂,h₃,d₃]
  · simp [h₁,h₂,h₃]

theorem loss_le (v : Nat) (G : Finset Edge) (e : Edge) : loss v G e ≤ v := by
  classical
  rcases e with ⟨p,q⟩
  unfold loss
  conv_rhs => rw [← Finset.card_range v]
  apply Finset.card_le_card_of_injOn (fun u : Triple => u.1 + u.2.1 + u.2.2 - (p+q))
  · rintro ⟨a,b,c⟩ hu
    change (a,b,c) ∈ ((tri v G).filter _) at hu
    change _ ∈ Finset.range v
    have hf := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
    have all₁ := Finset.mem_product.mp hf
    have all₂ := Finset.mem_product.mp all₁.2
    have ha : a < v := Finset.mem_range.mp all₁.1
    have hb : b < v := Finset.mem_range.mp all₂.1
    have hc : c < v := Finset.mem_range.mp all₂.2
    simp only [Finset.mem_range,Finset.mem_filter,tri,
      sides,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hu ⊢
    omega
  · rintro ⟨a,b,c⟩ h₁ ⟨d,e,f⟩ h₂ heq
    change (a,b,c) ∈ ((tri v G).filter _) at h₁
    change (d,e,f) ∈ ((tri v G).filter _) at h₂
    simp only [Finset.mem_filter,tri,
      sides,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h₁ h₂ ⊢
    dsimp at heq
    omega

end Clb317

namespace Clb317

def alt (f : Finset Edge → ℚ) : ℚ := ∑ d ∈ marks.powerset, (-1:ℚ)^d.card * f d

theorem alt_expand (f : Finset Edge → ℚ) :
    alt f = f ∅ - f {m₁} - f {m₂} - f {m₃} + f {m₁,m₂} + f {m₁,m₃} +
      f {m₂,m₃} - f {m₁,m₂,m₃} := by
  unfold alt
  rw [show marks.powerset = {∅, {m₁}, {m₂}, {m₃}, {m₁,m₂}, {m₁,m₃},
    {m₂,m₃}, {m₁,m₂,m₃}} by decide]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
  simp [m₁,m₂,m₃]; ring

theorem erased_int (v : Nat) (G d : Finset Edge) (h : d ⊆ marks) :
    ((tri v (G \ d)).card : ℤ) = (tri v G).card -
      (if m₁ ∈ d then (loss v G m₁:ℤ) else 0) -
      (if m₂ ∈ d then (loss v G m₂:ℤ) else 0) -
      (if m₃ ∈ d then (loss v G m₃:ℤ) else 0) := by
  have h' := count_erase v G d h
  split_ifs at * <;> omega

theorem coupling (v : Nat) (G : Finset Edge) (f : Signal) :
    alt (fun d => f (tri v (G \ d)).card) =
      diff (loss v G m₁) (diff (loss v G m₂) (diff (loss v G m₃) f)) (tri v G).card := by
  rw [alt_expand]
  simp (disch := decide) only [erased_int v G,diff]
  simp [m₁,m₂,m₃]
  ring_nf

end Clb317

namespace Clb317

def test {α : Type*} (samples : Finset α) (G : α → Finset Edge) (v : Nat) (f : Signal) :=
  ∑ a ∈ samples, alt (fun d => f (tri v (G a \ d)).card)

theorem test_sum {α β : Type*} (samples : Finset α) (G : α → Finset Edge) (v : Nat)
    (s : Finset β) (fs : β → Signal) :
    test samples G v (fun x => ∑ j ∈ s, fs j x) = ∑ j ∈ s, test samples G v (fs j) := by
  unfold test alt
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ a ∈ samples, ∑ j ∈ s, ∑ d ∈ marks.powerset, (-1:ℚ)^d.card * fs j (tri v (G a \ d)).card := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem spline_steps (w : Nat) (t : ℤ) :
    window w (window w (window w (step t))) = fun x =>
    ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range w, ∑ k ∈ Finset.range w, step (t+i+j+k) x := by
  funext x
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro k hk
  simp only [step]
  apply ite_congr (by apply propext; omega) <;> simp

theorem extract {α : Type*} (A : Finset α) (G : α → Finset Edge) (v w : Nat) (hw : 0 < w)
    (t : ℤ) (z : ℚ) (h : (w:ℚ)^3*z ≤ test A G v (window w (window w (window w (step t))))) :
    ∃ n : Nat, z ≤ test A G v (step n) := by
  classical
  have stepNat (r : ℤ) : test A G v (step r) = test A G v (step r.toNat) := by
    unfold test alt
    congr 1; ext a; congr 1; ext d
    simp only [step]
    congr 1
    apply ite_congr (by apply propext; omega) <;> simp
  rw [spline_steps,test_sum] at h
  simp_rw [test_sum] at h
  by_contra! hn
  have hm : ∀ r : ℤ, test A G v (step r) < z := fun r => stepNat r ▸ hn r.toNat
  have ne : (Finset.range w).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hh : (∑ i ∈ Finset.range w, ∑ j ∈ Finset.range w, ∑ k ∈ Finset.range w,
      test A G v (step (t+i+j+k))) < ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range w, ∑ k ∈ Finset.range w, z :=
    Finset.sum_lt_sum_of_nonempty ne fun i _ => Finset.sum_lt_sum_of_nonempty ne fun j _ =>
      Finset.sum_lt_sum_of_nonempty ne fun k _ => hm _
  simp at hh
  linarith [show (w:ℚ)^3*z = w*(w*(w*z)) by ring]

theorem physical_test {α : Type*} (A : Finset α) (G : α → Finset Edge) (v n : Nat) :
    test A G v (step n) = ∑ d ∈ marks.powerset, (-1:ℚ)^d.card *
      ((A.filter (fun a => n ≤ (tri v (G a \ d)).card)).card : ℚ) := by
  unfold test alt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d hd
  rw [← Finset.mul_sum]
  simp [step,Finset.sum_boole]

end Clb317

namespace Clb317

def prodLoss (v : Nat) (G : Finset Edge) : ℚ :=
  (loss v G m₁ : ℚ) * loss v G m₂ * loss v G m₃

theorem prodLoss_le (v : Nat) (G : Finset Edge) : prodLoss v G ≤ (v:ℚ)^3 := by
  rw [prodLoss,pow_succ,pow_succ,pow_one]
  gcongr <;> exact_mod_cast loss_le _ _ _

theorem local_bound (v w : Nat) (t : ℤ) (G : Finset Edge) (μ r : ℚ) (hr : 0 < r)
    (cover : (((tri v G).card:ℚ)-μ)^2 < r^2 →
      t + loss v G m₁ + loss v G m₂ + loss v G m₃ ≤ ((tri v G).card:ℤ) ∧
      ((tri v G).card:ℤ) < t+w) :
    prodLoss v G - (3*(v:ℚ)^3/r^2) * (((tri v G).card:ℚ)-μ)^2 ≤
        alt (fun d => window w (window w (window w (step t))) (tri v (G \ d)).card) := by
  rw [coupling]
  by_cases h : (((tri v G).card:ℚ)-μ)^2 < r^2
  · obtain ⟨hl,hu⟩ := cover h
    rw [cube_core _ _ _ _ _ _ hl hu]
    unfold prodLoss
    exact sub_le_self _ (by positivity)
  · have hpen : 3*(v:ℚ)^3 ≤ 3*(v:ℚ)^3/r^2 * (((tri v G).card:ℚ)-μ)^2 := by
      calc
        _ = 3*(v:ℚ)^3/r^2 * r^2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity)
    have hb := cube_lower (loss v G m₁) (loss v G m₂) (loss v G m₃) w t (tri v G).card
    have hp := prodLoss_le v G
    unfold prodLoss at hp ⊢
    linarith

theorem avg_bound {α : Type*} (A : Finset α) (G : α → Finset Edge) (v w : Nat)
    (t : ℤ) (μ r : ℚ) (hr : 0 < r)
    (cover : ∀ a ∈ A, (((tri v (G a)).card:ℚ)-μ)^2 < r^2 →
      t + loss v (G a) m₁ + loss v (G a) m₂ + loss v (G a) m₃ ≤ ((tri v (G a)).card:ℤ) ∧
      ((tri v (G a)).card:ℤ) < t+w) :
    (∑ a ∈ A, prodLoss v (G a)) - (3*(v:ℚ)^3/r^2) *
      (∑ a ∈ A, (((tri v (G a)).card:ℚ)-μ)^2) ≤ test A G v (window w (window w (window w (step t)))) := by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun a ha => local_bound _ _ _ _ _ _ hr (cover a ha)

end Clb317

namespace Clb317

theorem raw_detector {α : Type*} (A : Finset α) (G : α → Finset Edge) (v r : Nat)
    (μ C : ℚ) (hr : 0 < r) (hscale : 196608*C*(v:ℚ)^3 ≤ (r:ℚ)^2)
    (hvar : (∑ a ∈ A, (((tri v (G a)).card:ℚ)-μ)^2) ≤ C*(v:ℚ)^3*A.card)
    (hmass : (A.card:ℚ)*(v:ℚ)^3 ≤ 32768 * ∑ a ∈ A, prodLoss v (G a)) :
    ∃ n : Nat, (A.card:ℚ)*(v:ℚ)^3/(65536*((2*r+3*v+3:Nat):ℚ)^3) ≤ test A G v (step n) := by
  let w := 2*r+3*v+3
  let t : ℤ := ⌊μ⌋ - r - 3*v
  have hrq : 0 < (r:ℚ) := by exact_mod_cast hr
  have hw : 0 < w := by dsimp [w]; omega
  have hwq : (0:ℚ) < w := by exact_mod_cast hw
  have cover (a : α) (_ : a ∈ A) (h : (((tri v (G a)).card:ℚ)-μ)^2 < (r:ℚ)^2) :
      t + loss v (G a) m₁ + loss v (G a) m₂ + loss v (G a) m₃ ≤ ((tri v (G a)).card:ℤ) ∧
      ((tri v (G a)).card:ℤ) < t+w := by
    have hb : |((tri v (G a)).card:ℚ)-μ| < r := by
      by_contra! h'
      have := (sq_le_sq₀ hrq.le (abs_nonneg _)).2 h'
      rw [sq_abs] at this
      linarith
    obtain ⟨hl,hu⟩ := abs_lt.mp hb
    have l₁ : (loss v (G a) m₁:ℚ) ≤ v := by exact_mod_cast loss_le v (G a) m₁
    have l₂ : (loss v (G a) m₂:ℚ) ≤ v := by exact_mod_cast loss_le v (G a) m₂
    have l₃ : (loss v (G a) m₃:ℚ) ≤ v := by exact_mod_cast loss_le v (G a) m₃
    constructor
    · apply (Int.cast_le (R := ℚ)).mp
      dsimp [t]; push_cast; linarith [Int.floor_le μ]
    · apply (Int.cast_lt (R := ℚ)).mp
      dsimp [t,w]; push_cast; linarith [Int.lt_floor_add_one μ]
  have hp := avg_bound A G v w t μ (r:ℚ) hrq cover
  have hc : 3*C*(v:ℚ)^3/(r:ℚ)^2 ≤ 1/65536 := by
    apply (div_le_iff₀ (sq_pos_of_pos hrq)).2
    linarith
  have hp₁ := mul_le_mul_of_nonneg_left hvar (show 0 ≤ 3*(v:ℚ)^3/(r:ℚ)^2 by positivity)
  have hp₂ : 3*(v:ℚ)^3/(r:ℚ)^2 * (C*(v:ℚ)^3*A.card) ≤ (A.card:ℚ)*v^3/65536 := by
    calc
      _ = (3*C*(v:ℚ)^3/(r:ℚ)^2) * (A.card*v^3) := by ring
      _ ≤ 1/65536 * (A.card*v^3) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  apply extract A G v w hw t
  change (w:ℚ)^3 * ((A.card:ℚ)*(v:ℚ)^3/(65536*(w:ℚ)^3)) ≤ _
  have hid : (w:ℚ)^3 * ((A.card:ℚ)*(v:ℚ)^3/(65536*(w:ℚ)^3)) = (A.card:ℚ)*(v:ℚ)^3/65536 := by
    field_simp
  rw [hid]
  linarith

end Clb317

namespace Clb317

def momentPair (p x : Nat) : Finset Edge := {(p,x),(p+1,x)}

def momentEdges (u : Triple) : Finset Edge :=
  momentPair 0 u.1 ∪ momentPair 2 u.2.1 ∪ momentPair 4 u.2.2

theorem moment_choose_step (n m : Nat) (h : n+1 ≤ 4*(m+1)) :
    (n+1).choose (m+1) ≤ 4 * n.choose m := by
  apply Nat.le_of_mul_le_mul_right (c := m+1)
  · calc
      _ = (n+1) * n.choose m := (Nat.add_one_mul_choose_eq n m).symm
      _ ≤ (4*(m+1)) * n.choose m := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  · omega

theorem moment_choose (n i : Nat) (hn : 24 ≤ n) (hi : i ≤ 6) :
    n.choose (n/2) ≤ 4^i * (n-i).choose (n/2-i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : n-i = n-(i+1)+1 := by omega
    have h2 : n/2-i = n/2-(i+1)+1 := by omega
    have h3 := moment_choose_step (n-(i+1)) (n/2-(i+1)) (by omega)
    rw [← h1, ← h2] at h3
    calc
      _ ≤ _ := ih (by omega)
      _ ≤ 4^i * (4 * (n-(i+1)).choose (n/2-(i+1))) := Nat.mul_le_mul_left _ h3
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

theorem moment_fraction {α : Type*} [DecidableEq α] (B T : Finset α)
    (hB : 24 ≤ B.card) (hT : T ⊆ B) (h6 : T.card ≤ 6) :
    (B.powersetCard (B.card/2)).card ≤
      4096 * ((B.powersetCard (B.card/2)).filter (T ⊆ ·)).card := by
  rw [Finset.card_filter_powersetCard_subset _ _ _ hT (by omega), Finset.card_powersetCard]
  exact (moment_choose _ _ hB h6).trans (Nat.mul_le_mul_right _ (by
    calc
      4^T.card ≤ 4^6 := Nat.pow_le_pow_right (by decide) h6
      _ = 4096 := by decide))

theorem moment_edges_card (u : Triple) : (momentEdges u).card ≤ 6 := by
  have h (p x : Nat) : (momentPair p x).card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  exact (Finset.card_union_le _ _).trans (by
    have h1 := Finset.card_union_le (momentPair 0 u.1) (momentPair 2 u.2.1)
    have h2 := h 0 u.1
    have h3 := h 2 u.2.1
    have h4 := h 4 u.2.2
    omega)

def momentBank (U : Finset Nat) (a : Finset Edge) (p : Nat) : Finset Nat :=
  U.filter (fun x => momentPair p x ⊆ a)

theorem moment_fibers (U : Finset Nat) (a : Finset Edge) :
    (((U.product (U.product U)).filter (fun u => momentEdges u ⊆ a))).card =
      (momentBank U a 0).card * ((momentBank U a 2).card * (momentBank U a 4).card) := by
  rw [← Finset.card_product, ← Finset.card_product]
  congr 1
  ext ⟨x,y,z⟩
  simp only [Finset.mem_filter,Finset.mem_product,momentBank,momentEdges,Finset.union_subset_iff]
  constructor
  · rintro ⟨hu,hab,hc⟩
    have ⟨hx,hyz⟩ := Finset.mem_product.mp hu
    have ⟨hy,hz⟩ := Finset.mem_product.mp hyz
    exact ⟨⟨hx,hab.1⟩,⟨hy,hab.2⟩,hz,hc⟩
  · rintro ⟨⟨hx,ha⟩,⟨hy,hb⟩,hz,hc⟩
    exact ⟨Finset.mem_product.mpr ⟨hx,Finset.mem_product.mpr ⟨hy,hz⟩⟩,⟨ha,hb⟩,hc⟩

theorem moment_count (U : Finset Nat) (B : Finset Edge)
    (hB : 24 ≤ B.card)
    (hU : ∀ u ∈ U.product (U.product U), momentEdges u ⊆ B) :
    let S := B.powersetCard (B.card/2)
    S.card * U.card^3 ≤ 4096 * ∑ a ∈ S,
      (momentBank U a 0).card * ((momentBank U a 2).card * (momentBank U a 4).card) := by
  classical
  let S := B.powersetCard (B.card/2)
  let W := U.product (U.product U)
  change S.card * U.card^3 ≤ _
  have tally {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  calc
    _ = ∑ _u ∈ W, S.card := by simp [W]; ring
    _ ≤ ∑ u ∈ W, 4096 * (S.filter (momentEdges u ⊆ ·)).card :=
      Finset.sum_le_sum fun u hu => moment_fraction B _ hB (hU u hu) (moment_edges_card u)
    _ = 4096 * ∑ a ∈ S, (W.filter (fun u => momentEdges u ⊆ a)).card := by
      simp only [tally,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by simp only [W, moment_fibers]; rfl

def momentPairsV (v : Nat) : Finset Edge :=
  ((Finset.range v).product (Finset.range v)).filter (fun e => e.1 < e.2)
def momentPlant (v k : Nat) : Finset Edge :=
  (momentPairsV v).filter (fun e => e.1 < 3*k ∧ e.2 < 3*k ∧ e.1/k = e.2/k)
def momentBg (v k : Nat) : Finset Edge := momentPairsV v \ momentPlant v k

theorem moment_bg_edge (v k p x : Nat) (hp : p < k) (hx : x ∈ Finset.Ico k v) :
    (p,x) ∈ momentBg v k := by
  obtain ⟨hkx,hxv⟩ := Finset.mem_Ico.mp hx
  have hpk := Nat.div_eq_of_lt hp
  have hxk : 0 < x/k := Nat.div_pos hkx (by omega)
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hxv⟩,by dsimp; omega⟩,?_⟩
  intro h
  have he : p/k = x/k := (Finset.mem_filter.mp h).2.2.2
  omega

theorem moment_mark (v k p : Nat) (hp : p+1 < k) (hkv : 3*k ≤ v) :
    (p,p+1) ∈ momentPlant v k := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,by dsimp; omega⟩,?_⟩
  change p < 3*k ∧ p+1 < 3*k ∧ p/k = (p+1)/k
  rw [Nat.div_eq_of_lt hp, Nat.div_eq_of_lt (show p < k by omega)]
  omega

theorem moment_bank_loss (v k p : Nat) (a : Finset Edge) (hp : p+1 < k) (hkv : 3*k ≤ v) :
    (momentBank (Finset.Ico k v) a p).card ≤ loss v (momentPlant v k ∪ a) (p,p+1) := by
  apply Finset.card_le_card_of_injOn (fun x => (p,p+1,x))
  · intro x hx
    obtain ⟨hIx,hPa⟩ := Finset.mem_filter.mp hx
    obtain ⟨hkx,hxv⟩ := Finset.mem_Ico.mp hIx
    have ha : (p,x) ∈ a := hPa (by simp [momentPair])
    have hb : (p+1,x) ∈ a := hPa (by simp [momentPair])
    have hm := moment_mark v k p hp hkv
    change (p,p+1,x) ∈ (tri v (momentPlant v k ∪ a)).filter (fun u => (p,p+1) ∈ sides u)
    simp [tri,sides,ha,hb,hm,show p < v by omega,show p+1 < v by omega,hxv,show p+1 < x by omega]
  · intro x _ y _ h
    exact congrArg (fun u : Triple => u.2.2) h

theorem moment_product (v k : Nat) (hv : 48 ≤ v) (hk : 6 ≤ k) (hkv : 3*k ≤ v) :
    let B := momentBg v k
    let S := B.powersetCard (B.card/2)
    S.card * v^3 ≤ 32768 * ∑ a ∈ S,
      loss v (momentPlant v k ∪ a) m₁ * loss v (momentPlant v k ∪ a) m₂ *
      loss v (momentPlant v k ∪ a) m₃ := by
  classical
  let B := momentBg v k
  let S := B.powersetCard (B.card/2)
  let U := Finset.Ico k v
  change S.card * v^3 ≤ _
  have hU : U.card = v-k := Nat.card_Ico k v
  have hUB : U.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun x => (0,x))
    · exact fun _ hx => moment_bg_edge _ _ 0 _ (by omega) hx
    · intro x _ y _ h
      exact congrArg Prod.snd h
  have sub (p x : Nat) (hp : p+1 < k) (hx : x ∈ U) : momentPair p x ⊆ B := by
    simp only [momentPair,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨moment_bg_edge _ _ _ _ (by omega) hx, moment_bg_edge _ _ _ _ hp hx⟩
  have H := moment_count U B (by omega) (by
    rintro ⟨x,y,z⟩ hu
    obtain ⟨hx,hyz⟩ := Finset.mem_product.mp hu
    obtain ⟨hy,hz⟩ := Finset.mem_product.mp hyz
    exact Finset.union_subset (Finset.union_subset (sub 0 x (by omega) hx)
      (sub 2 y (by omega) hy)) (sub 4 z (by omega) hz))
  have hpow : v^3 ≤ 8*U.card^3 := by
    calc
      v^3 ≤ (2*U.card)^3 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have hs : ∑ a ∈ S,
      (momentBank U a 0).card * ((momentBank U a 2).card * (momentBank U a 4).card) ≤
      ∑ a ∈ S, loss v (momentPlant v k ∪ a) m₁ * loss v (momentPlant v k ∪ a) m₂ *
        loss v (momentPlant v k ∪ a) m₃ := by
    apply Finset.sum_le_sum
    intro a _
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (moment_bank_loss v k 0 a (by omega) hkv)
      (Nat.mul_le_mul (moment_bank_loss v k 2 a (by omega) hkv)
        (moment_bank_loss v k 4 a (by omega) hkv))
  change S.card * U.card^3 ≤ 4096 * _ at H
  calc
    _ ≤ S.card * (8*U.card^3) := Nat.mul_le_mul_left _ hpow
    _ = 8*(S.card * U.card^3) := by ring
    _ ≤ 8*(4096 * _) := Nat.mul_le_mul_left 8 H
    _ ≤ 8*(4096 * _) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 4096 hs)
    _ = _ := by rw [← Nat.mul_assoc]

end Clb317

namespace Clb317

theorem detector_parameters (C : ℚ) (hC : 0 < C) :
    ∃ c : ℚ, 0 < c ∧ ∀ v : Nat, 1 ≤ v → ∃ r : Nat, 0 < r ∧
      196608 * C * (v : ℚ)^3 ≤ (r : ℚ)^2 ∧
      c ≤ (v : ℚ)^3 * ((v : ℚ)^3 / (65536 * ((2*r+3*v+3 : Nat) : ℚ)^3))^2 := by
  obtain ⟨B,hB⟩ := exists_nat_gt (196608*C+1)
  have hBq : (1:ℚ) ≤ B := by linarith
  have hB1 : 1 ≤ B := by exact_mod_cast hBq
  have hB2 : 196608*C ≤ (B:ℚ)^2 := by nlinarith [sq_nonneg ((B:ℚ)-1)]
  let D := 4*B+6
  have hD : 0 < D := by dsimp [D]; omega
  have hDq : (0:ℚ) < D := by exact_mod_cast hD
  refine ⟨1 / (65536^2 * (D:ℚ)^6), by positivity, ?_⟩
  intro v hv
  let s := Nat.sqrt v
  let r := B*v*(s+1)
  let w := 2*r+3*v+3
  have hs : 0 < s := Nat.sqrt_pos.mpr (by omega)
  have hv0 : 0 < v := by omega
  have hB0 : 0 < B := by omega
  have hr : 0 < r := by dsimp [r]; positivity
  have hw : 0 < w := by dsimp [w]; omega
  have hwq : (0:ℚ) < w := by exact_mod_cast hw
  have hlow : (v:ℚ) ≤ ((s:ℚ)+1)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' v).le
  refine ⟨r,hr,?_,?_⟩
  · calc
      _ ≤ (B:ℚ)^2*(v:ℚ)^3 := mul_le_mul_of_nonneg_right hB2 (by positivity)
      _ = ((B:ℚ)^2*v^2) * v := by ring
      _ ≤ ((B:ℚ)^2*v^2) * ((s:ℚ)+1)^2 := mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = _ := by dsimp [r]; push_cast; ring
  · have hbound : w ≤ D*v*s := by
      have h₁ := Nat.mul_le_mul_left (B*v) (show s+1 ≤ 2*s by omega)
      have h₂ := Nat.mul_le_mul_left v (show 1 ≤ s by omega)
      dsimp [w,r,D]
      nlinarith only [h₁,h₂,hv]
    have hsq : w^2 ≤ D^2*v^3 := by
      calc
        _ ≤ (D*v*s)^2 := Nat.pow_le_pow_left hbound 2
        _ = (D^2*v^2)*s^2 := by ring
        _ ≤ (D^2*v^2)*v := Nat.mul_le_mul_left _ (Nat.sqrt_le' v)
        _ = _ := by ring
    have hsqQ : (w:ℚ)^2 ≤ (D:ℚ)^2*(v:ℚ)^3 := by exact_mod_cast hsq
    have h6 := pow_le_pow_left₀ (by positivity) hsqQ 3
    change 1 / (65536^2*(D:ℚ)^6) ≤ (v:ℚ)^3 * ((v:ℚ)^3/(65536*(w:ℚ)^3))^2
    calc
      _ ≤ (v:ℚ)^9/(65536^2*(w:ℚ)^6) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith only [h6]
      _ = _ := by field_simp

end Clb317

namespace Clb317

def VariancePremise : Prop :=
  ∃ C : ℚ, 0 < C ∧ ∃ v₀ : Nat, ∀ (v k : Nat),
    v₀ ≤ v → 6 ≤ k → 3*k ≤ v → k^5 ≤ v^2 → v^2 < (k+1)^5 →
    let B := momentBg v k
    let A := B.powersetCard (B.card/2)
    ∃ μ : ℚ, (∑ a ∈ A, (((tri v (momentPlant v k ∪ a)).card : ℚ)-μ)^2) ≤ C*(v:ℚ)^3*A.card

theorem conditional (H : VariancePremise) : (
  ∃ c : ℚ, 0 < c ∧ ∃ v₀ : Nat, ∀ (v k : Nat),
    v₀ ≤ v → 6 ≤ k → 3 * k ≤ v → k ^ 5 ≤ v ^ 2 → v ^ 2 < (k + 1) ^ 5 →
    let vertices := Finset.range v
    let pairs := (vertices.product vertices).filter (fun e => e.1 < e.2)
    let planted := pairs.filter (fun e => e.1 < 3 * k ∧ e.2 < 3 * k ∧ e.1 / k = e.2 / k)
    let background := pairs \ planted
    let slices := background.powersetCard (background.card / 2)
    let marked : Finset (Nat × Nat) := {(0, 1), (2, 3), (4, 5)}
    let triples := vertices.product (vertices.product vertices)
    let triangleCount := fun (edges : Finset (Nat × Nat)) =>
      (triples.filter (fun u => u.1 < u.2.1 ∧ u.2.1 < u.2.2 ∧
        (u.1, u.2.1) ∈ edges ∧ (u.1, u.2.2) ∈ edges ∧ (u.2.1, u.2.2) ∈ edges)).card
    let tail := fun (d : Finset (Nat × Nat)) (t : Nat) =>
      ((slices.filter (fun a => t ≤ triangleCount ((planted ∪ a) \ d))).card : ℚ) /
        (slices.card : ℚ)
    ∃ t : Nat, c ≤ (v : ℚ) ^ 3 *
      (marked.powerset.sum (fun d => (-1 : ℚ) ^ d.card * tail d t)) ^ 2
  ) := by
  obtain ⟨C,hC,v₀,hvar⟩ := H
  obtain ⟨c,hc,hpar⟩ := detector_parameters C hC
  refine ⟨c,hc,max v₀ 48,?_⟩
  intro v k hv hk hkv hk₅ hk₅'
  have hv₀ : v₀ ≤ v := by omega
  have hv₄₈ : 48 ≤ v := by omega
  obtain ⟨r,hr,hscale,hc'⟩ := hpar v (by omega)
  let B := momentBg v k
  let A := B.powersetCard (B.card/2)
  let G := fun a => momentPlant v k ∪ a
  obtain ⟨μ,hμ⟩ := hvar v k hv₀ hk hkv hk₅ hk₅'
  have hm := moment_product v k hv₄₈ hk hkv
  change A.card*v^3 ≤ 32768 * ∑ a ∈ A, loss v (G a) m₁ * loss v (G a) m₂ * loss v (G a) m₃ at hm
  have hm' : (A.card:ℚ)*(v:ℚ)^3 ≤ 32768 * ∑ a ∈ A, prodLoss v (G a) := by
    unfold prodLoss
    exact_mod_cast hm
  obtain ⟨n,hn⟩ := raw_detector A G v r μ C hr hscale hμ hm'
  have hA : 0 < (A.card:ℚ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.powersetCard_nonempty.mpr (Nat.div_le_self _ _))
  have hratio : (v:ℚ)^3/(65536*((2*r+3*v+3:Nat):ℚ)^3) ≤ test A G v (step n)/A.card := by
    apply (le_div_iff₀ hA).2
    calc
      _ = (A.card:ℚ)*(v:ℚ)^3/(65536*((2*r+3*v+3:Nat):ℚ)^3) := by ring
      _ ≤ _ := hn
  apply Exists.intro n
  change c ≤ (v:ℚ)^3 * (∑ d ∈ marks.powerset, (-1:ℚ)^d.card *
    (((A.filter (fun a => n ≤ (tri v (G a \ d)).card)).card : ℚ)/ A.card))^2
  have hinge : test A G v (step n)/A.card = ∑ d ∈ marks.powerset, (-1:ℚ)^d.card *
    (((A.filter (fun a => n ≤ (tri v (G a \ d)).card)).card : ℚ)/ A.card) := by
    rw [physical_test, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  rw [←hinge]
  exact hc'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 2) (by positivity))

end Clb317

namespace SliceVariance317
open Finset
variable {α : Type*} [DecidableEq α]

def signAt (A : Finset α) (x : α) : ℚ := if x ∈ A then 1 else -1

def character (A S : Finset α) : ℚ := ∏ x ∈ S, signAt A x

def moment (N m d : ℕ) : ℚ :=
  ∑ i ∈ range (d + 1), d.choose i •
    ((2:ℚ)^i * (-1:ℚ)^(d-i) * ((N-i).choose (m-i):ℚ))

theorem character_sum (B S : Finset α) (m : ℕ) (hSB : S ⊆ B) (hm : S.card ≤ m) :
    ∑ A ∈ B.powersetCard m, character A S = moment B.card m S.card := by
  have expand (A : Finset α) :
      character A S = ∑ T ∈ S.powerset,
        if T ⊆ A then (2:ℚ)^T.card * (-1:ℚ)^(S.card-T.card) else 0 := by
    unfold character
    calc
      _ = ∏ x ∈ S, ((if x ∈ A then 2 else 0 : ℚ) + (-1)) := by
        apply prod_congr rfl
        intro x hx
        by_cases h : x ∈ A <;> norm_num [signAt, h]
      _ = _ := by
        rw [Finset.prod_add]
        refine sum_congr rfl fun T hT => ?_
        have hTS := mem_powerset.mp hT
        rw [Finset.prod_ite_zero, prod_const, prod_const, card_sdiff_of_subset hTS]
        by_cases h : T ⊆ A
        · rw [ite_eq_left (show ∀ x ∈ T, x ∈ A from fun _ hx => h hx), ite_eq_left h]
        · rw [ite_eq_right (show ¬∀ x ∈ T, x ∈ A from fun h' => h fun _ hx => h' _ hx), ite_eq_right h, zero_mul]
  simp_rw [expand]
  rw [sum_comm]
  unfold moment
  rw [← sum_powerset_apply_card]
  refine sum_congr rfl fun T hT => ?_
  have hTS := mem_powerset.mp hT
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  rw [card_filter_powersetCard_subset T B m (hTS.trans hSB) ((card_le_card hTS).trans hm)]
  ring

theorem sign_sq (A : Finset α) (x : α) : signAt A x * signAt A x = 1 := by
  unfold signAt
  split <;> norm_num

theorem sign_total (B A : Finset α) (h : A ⊆ B) :
    ∑ x ∈ B, signAt A x = 2 * (A.card:ℚ) - B.card := by
  rw [← sdiff_union_of_subset h, sum_union disjoint_sdiff_self_left]
  have neg : ∑ x ∈ B \ A, signAt A x = ∑ _x ∈ B \ A, (-1:ℚ) := by
    exact sum_congr rfl fun x hx => ite_eq_right (mem_sdiff.mp hx).2
  have pos : ∑ x ∈ A, signAt A x = ∑ _x ∈ A, (1:ℚ) := by
    exact sum_congr rfl fun x hx => ite_eq_left hx
  rw [neg, pos, sdiff_union_of_subset h]
  simp [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
  ring

theorem character_mul_hit (A S : Finset α) (x : α) (hx : x ∈ S) :
    character A S * signAt A x = character A (S.erase x) := by
  rw [show character A S = signAt A x * character A (S.erase x) by
        simpa [character] using (Finset.mul_prod_erase S (signAt A) hx).symm]
  rw [mul_comm (signAt A x), mul_assoc, sign_sq, mul_one]

theorem character_mul_miss (A S : Finset α) (x : α) (hx : x ∉ S) :
    character A S * signAt A x = character A (insert x S) := by
  simp [character, prod_insert hx, mul_comm]

theorem moment_recurrence (B : Finset α) (m d : ℕ) (hd : d < B.card) (hm : d+1 ≤ m) :
    ((B.card:ℚ) - d) * moment B.card m (d+1) =
      (2*(m:ℚ)-B.card) * moment B.card m d - d * moment B.card m (d-1) := by
  obtain ⟨S,hS⟩ := (Finset.powersetCard_nonempty.mpr hd.le)
  obtain ⟨hSB,hSd⟩ := mem_powersetCard.mp hS
  have hlow (x) (hx : x ∈ S) : ∑ A ∈ B.powersetCard m, character A S * signAt A x =
      moment B.card m (d-1) := by
    simp_rw [character_mul_hit _ _ _ hx]
    rw [character_sum B (S.erase x) m (subset_trans (erase_subset _ _) hSB)
        (by rw [card_erase_of_mem hx, hSd]; omega), card_erase_of_mem hx, hSd]
  have hhigh (x) (hx : x ∈ B \ S) : ∑ A ∈ B.powersetCard m, character A S * signAt A x =
      moment B.card m (d+1) := by
    obtain ⟨hxB,hxS⟩ := mem_sdiff.mp hx
    simp_rw [character_mul_miss _ _ _ hxS]
    rw [character_sum B (insert x S) m (insert_subset hxB hSB)
        (by simpa [card_insert_of_notMem hxS, hSd] using hm), card_insert_of_notMem hxS,hSd]
  have he : ∑ x ∈ B, ∑ A ∈ B.powersetCard m, character A S * signAt A x =
      (2*(m:ℚ)-B.card) * moment B.card m d := by
    rw [sum_comm, ← hSd, ← character_sum B S m hSB (by omega), mul_sum]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨hAB,hAm⟩ := mem_powersetCard.mp hA
    rw [← mul_sum, sign_total _ _ hAB, hAm, mul_comm]
  conv_lhs at he => rw [← sdiff_union_of_subset hSB, sum_union disjoint_sdiff_self_left]
  rw [sdiff_union_of_subset hSB, sum_congr rfl hhigh, sum_congr rfl hlow] at he
  simp only [sum_const, nsmul_eq_mul, card_sdiff_of_subset hSB, hSd] at he
  rw [Nat.cast_sub (by omega : d ≤ B.card)] at he
  linarith

end SliceVariance317

namespace SliceVariance317
open Finset
variable {α : Type*} [DecidableEq α]

theorem character_abs (A S : Finset α) : |character A S| = 1 := by
  unfold character
  rw [Finset.abs_prod]
  apply prod_eq_one
  intro x hx
  unfold signAt
  split <;> norm_num

theorem moment_abs_trivial (B : Finset α) (m d : ℕ) (hd : d ≤ B.card) (hm : d ≤ m) :
    |moment B.card m d| ≤ (B.powersetCard m).card := by
  obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr hd
  obtain ⟨hSB,hSd⟩ := mem_powersetCard.mp hS
  rw [← hSd, ← character_sum B S m hSB (hSd ▸ hm)]
  calc
    _ ≤ ∑ A ∈ B.powersetCard m, |character A S| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [character_abs]

theorem half_moment_scaled (B : Finset α) (hN : 12 ≤ B.card) (d : ℕ) (hd : d ≤ 6) :
    |moment B.card (B.card/2) d| * ((B.card:ℚ) / 12)^(d/2) ≤
      (B.powersetCard (B.card/2)).card := by
  let q := moment B.card (B.card/2)
  let D := (B.card:ℚ)/12
  let Z : ℚ := (B.powersetCard (B.card/2)).card
  change |q d| * D^(d/2) ≤ Z
  have hNq : (12:ℚ) ≤ B.card := by exact_mod_cast hN
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hD0 : 0 ≤ D := by linarith
  have hδ : |2*((B.card/2:ℕ):ℚ) - B.card| ≤ 1 := by
    have ha : 2 * (B.card/2) ≤ B.card := by omega
    have hb : B.card ≤ 2*(B.card/2)+1 := by omega
    have ha' : 2*((B.card/2:ℕ):ℚ) ≤ B.card := by exact_mod_cast ha
    have hb' : (B.card:ℚ) ≤ 2*((B.card/2:ℕ):ℚ)+1 := by exact_mod_cast hb
    rw [abs_le]; constructor <;> linarith
  have stepBound (t : ℕ) (ht : t ≤ 4) : 6*D * |q (t+2)| ≤ |q (t+1)| + 5 * |q t| := by
    obtain h := moment_recurrence B (B.card/2) (t+1) (by omega) (by omega)
    change ((B.card:ℚ)-(t+1:ℕ))*q (t+2) =
      (2*((B.card/2:ℕ):ℚ)-B.card)*q (t+1) - (t+1:ℕ)*q ((t+1)-1) at h
    simp only [Nat.add_sub_cancel] at h
    have htq : (↑(t+1):ℚ) ≤ 5 := by exact_mod_cast (show t+1 ≤ 5 by omega)
    have c0 : 0 ≤ (B.card:ℚ)-(t+1:ℕ) := by linarith
    have hh := congrArg abs h
    rw [abs_mul, abs_of_nonneg c0] at hh
    calc
      6*D * |q (t+2)| ≤ ((B.card:ℚ)-(t+1:ℕ)) * |q (t+2)| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        dsimp [D]; linarith
      _ ≤ _ := by
        rw [hh]
        calc
          _ ≤ |(2*((B.card/2:ℕ):ℚ)-B.card)*q (t+1)| + |(↑(t+1):ℚ)*q t| := by
            simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le ((2*((B.card/2:ℕ):ℚ)-B.card)*q (t+1)) 0 ((↑(t+1):ℚ)*q t)
          _ ≤ _ := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (↑(t+1):ℚ))]
            calc
              _ ≤ 1 * |q (t+1)| + 5 * |q t| := add_le_add
                (mul_le_mul_of_nonneg_right hδ (abs_nonneg _))
                (mul_le_mul_of_nonneg_right htq (abs_nonneg _))
              _ = _ := by ring
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | d
    · simpa [q, Z] using moment_abs_trivial B (B.card/2) 0 (by omega) (by omega)
    rcases d with _ | t
    · simpa [q, Z] using moment_abs_trivial B (B.card/2) 1 (by omega) (by omega)
    have h0 := ih t (by omega) (by omega)
    have h1 := ih (t+1) (by omega) (by omega)
    have h1' : |q (t+1)| * D^(t/2) ≤ Z := le_trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by omega : t/2 ≤ (t+1)/2)) (abs_nonneg _)) h1
    have hh := mul_le_mul_of_nonneg_right (stepBound t (by omega)) (pow_nonneg hD0 (t/2))
    change |q (t+2)| * D^((t+2)/2) ≤ Z
    rw [show (t+2)/2=t/2+1 by omega, pow_succ]
    linarith only [hh, h0, h1']

theorem even_moment_bound (B : Finset α) (hN : 12 ≤ B.card) (j : ℕ) (hj : j ≤ 3) :
    |moment B.card (B.card/2) (2*j)| * (B.card:ℚ)^j ≤
      12^j * (B.powersetCard (B.card/2)).card := by
  have h := half_moment_scaled B hN (2*j) (by omega)
  rw [show (2*j)/2=j by omega, div_pow, ← mul_div_assoc] at h
  have hp : (0:ℚ)<12^j := by positivity
  simpa only [mul_comm (12^j : ℚ)] using (div_le_iff₀ hp).mp h

end SliceVariance317

namespace SliceVariance317
open Finset
variable {α : Type*} [DecidableEq α]

theorem character_mul (A S T : Finset α) :
    character A S * character A T = character A ((S \ T) ∪ (T \ S)) := by
  have h1 := prod_inter_mul_prod_sdiff S T (signAt A)
  have h2 := prod_inter_mul_prod_sdiff T S (signAt A)
  rw [inter_comm T S] at h2
  have one : (∏ e ∈ S ∩ T, signAt A e) * (∏ e ∈ S ∩ T, signAt A e) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one (fun e _ => sign_sq A e)
  have dis : Disjoint (S \ T) (T \ S) :=
    disjoint_left.mpr fun _ he hf => (mem_sdiff.mp he).2 (mem_sdiff.mp hf).1
  unfold character
  rw [←h1, ←h2, prod_union dis]
  calc
    _ = ((∏ e ∈ S ∩ T, signAt A e) * (∏ e ∈ S ∩ T, signAt A e)) *
          ((∏ e ∈ S \ T, signAt A e) * (∏ e ∈ T \ S, signAt A e)) := by ring
    _ = _ := by rw [one, one_mul]

theorem gram_entry (B S T : Finset α) (d : ℕ) (hd : d ≤ 3) (hN : 12 ≤ B.card)
    (hS : S ∈ B.powersetCard d) (hT : T ∈ B.powersetCard d) :
    ∑ A ∈ B.powersetCard (B.card/2), character A S * character A T =
      moment B.card (B.card/2) (2*(T \ S).card) := by
  obtain ⟨hs,hsd⟩ := mem_powersetCard.mp hS
  obtain ⟨ht,htd⟩ := mem_powersetCard.mp hT
  have dis : Disjoint (S \ T) (T \ S) :=
    disjoint_left.mpr fun _ he hf => (mem_sdiff.mp he).2 (mem_sdiff.mp hf).1
  have eq := card_sdiff_add_card_inter S T
  have eq' := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at eq'
  have hh : ((S \ T) ∪ (T \ S)).card = 2*(T \ S).card := by
    rw [card_union_of_disjoint dis]; omega
  simp_rw [character_mul]
  rw [character_sum B _ _ (union_subset (sdiff_subset.trans hs) (sdiff_subset.trans ht))
     (by rw [hh]; omega), hh]

theorem shell_card_le (B S : Finset α) (d j : ℕ) :
    ((B.powersetCard d).filter (fun T => (T \ S).card = j)).card ≤
      2^S.card * B.card^j := by
  let shell := (B.powersetCard d).filter fun T => (T \ S).card = j
  let cells := S.powerset ×ˢ B.powersetCard j
  have h : shell.card ≤ cells.card := by
    apply card_le_card_of_injOn (fun T => (T ∩ S, T \ S))
    · intro T hT
      obtain ⟨hTb,hj⟩ := mem_filter.mp hT
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powersetCard.mpr ⟨sdiff_subset.trans (mem_powersetCard.mp hTb).1, hj⟩⟩
    · intro T _ U _ hh
      have hx := congrArg (fun p : Finset α × Finset α => p.2 ∪ p.1) hh
      simpa only [sdiff_union_inter] using hx
  exact h.trans (by simpa [cells] using Nat.mul_le_mul_left (2^S.card) (Nat.choose_le_pow B.card j))

theorem gram_row (B S : Finset α) (d : ℕ) (d3 : d ≤ 3) (hN : 12 ≤ B.card)
    (hS : S ∈ B.powersetCard d) :
    ∑ T ∈ B.powersetCard d, |∑ A ∈ B.powersetCard (B.card/2), character A S * character A T| ≤
      55296 * ((B.powersetCard (B.card/2)).card:ℚ) := by
  let Z : ℚ := (B.powersetCard (B.card/2)).card
  have Z0 : 0 ≤ Z := by positivity
  let q := fun j => |moment B.card (B.card/2) (2*j)|
  have rep : ∑ T ∈ B.powersetCard d, |∑ A ∈ B.powersetCard (B.card/2), character A S * character A T| =
      ∑ T ∈ B.powersetCard d, q (T \ S).card :=
    sum_congr rfl fun T hT => congrArg abs (gram_entry B S T d d3 hN hS hT)
  rw [rep]
  have maps : ∀ T ∈ B.powersetCard d, (T \ S).card ∈ range 4 := by
    intro T hT
    have := card_le_card (sdiff_subset : T \ S ⊆ T)
    have := (mem_powersetCard.mp hT).2
    simp only [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to maps]
  have part (j : ℕ) (hj : j ∈ range 4) :
      ∑ T ∈ (B.powersetCard d).filter (fun T => (T \ S).card = j), q (T \ S).card ≤ 13824 * Z := by
    rw [sum_congr rfl (fun T hT => congrArg q (mem_filter.mp hT).2)]
    simp only [sum_const, nsmul_eq_mul]
    have shell := shell_card_le B S d j
    have hs : S.card = d := (mem_powersetCard.mp hS).2
    have h8 : 2^S.card ≤ 8 := hs ▸ (by interval_cases d <;> decide)
    have cap : ((B.powersetCard d).filter (fun T => (T \ S).card = j)).card ≤ 8 * B.card^j :=
      shell.trans (Nat.mul_le_mul_right _ h8)
    have cap' : (((B.powersetCard d).filter (fun T => (T \ S).card = j)).card:ℚ) ≤ 8 * (B.card:ℚ)^j := by exact_mod_cast cap
    have hj3 : j ≤ 3 := by have := mem_range.mp hj; omega
    have h12 : (12:ℚ)^j ≤ 1728 := by interval_cases j <;> norm_num
    have bound := even_moment_bound B hN j hj3
    change q j * _ ≤ _ * Z at bound
    calc
      _ ≤ (8*(B.card:ℚ)^j) * q j := mul_le_mul_of_nonneg_right cap' (abs_nonneg _)
      _ = 8*(q j*(B.card:ℚ)^j) := by ring
      _ ≤ 8*((12:ℚ)^j*Z) := by linarith only [bound]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h12 Z0]
  exact (sum_le_sum part).trans_eq (by simp [Z]; ring)

end SliceVariance317

namespace SliceVariance317
open Finset
variable {α β : Type*}

theorem sum_square_of_gram_rows (samples : Finset β) (terms : Finset α)
    (f : β → α → ℚ) (c : α → ℚ) (L : ℚ)
    (rows : ∀ i ∈ terms, ∑ j ∈ terms, |∑ a ∈ samples, f a i * f a j| ≤ L) :
    ∑ a ∈ samples, (∑ i ∈ terms, c i * f a i)^2 ≤
      2*L*∑ i ∈ terms, (c i)^2 := by
  let K := fun i j => ∑ a ∈ samples, f a i*f a j
  have sym (i j) : K i j = K j i := by simp only [K, mul_comm]
  have hpair (i j) : c i*c j*K i j ≤ (c i^2+c j^2) * |K i j| := by
    calc
      _ ≤ |c i*c j*K i j| := le_abs_self _
      _ = (|c i| * |c j|) * |K i j| := by simp only [abs_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have hh := sq_nonneg (|c i|-|c j|)
        rw [sub_sq, sq_abs, sq_abs] at hh
        nlinarith only [hh,sq_nonneg (c i),sq_nonneg (c j)]
  have hrow : ∑ i ∈ terms, ∑ j ∈ terms, c i^2 * |K i j| ≤ L*∑ i ∈ terms, c i^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← mul_sum, mul_comm L]
    exact mul_le_mul_of_nonneg_left (rows i hi) (sq_nonneg _)
  have hcol : ∑ i ∈ terms, ∑ j ∈ terms, c j^2 * |K i j| ≤ L*∑ i ∈ terms, c i^2 := by
    rw [sum_comm]
    simpa only [sym] using hrow
  calc
    _ = ∑ a ∈ samples, ∑ i ∈ terms, ∑ j ∈ terms, (c i*c j)*(f a i*f a j) := by
      refine sum_congr rfl fun a _ => ?_
      rw [pow_two, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = ∑ i ∈ terms, ∑ j ∈ terms, c i*c j*K i j := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp only [K, mul_sum]
    _ ≤ ∑ i ∈ terms, ∑ j ∈ terms, (c i^2+c j^2) * |K i j| :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
    _ ≤ _ := by
      simp_rw [add_mul, sum_add_distrib]
      linarith

theorem homogeneous_bound [DecidableEq α] (B : Finset α) (d : ℕ) (d3 : d ≤ 3)
    (hN : 12 ≤ B.card) (c : Finset α → ℚ) :
    ∑ A ∈ B.powersetCard (B.card/2), (∑ S ∈ B.powersetCard d, c S * character A S)^2 ≤
      110592 * ((B.powersetCard (B.card/2)).card:ℚ) * ∑ S ∈ B.powersetCard d, (c S)^2 := by
  have h := sum_square_of_gram_rows (B.powersetCard (B.card/2)) (B.powersetCard d)
    character c _ (fun S hS => gram_row B S d d3 hN hS)
  linarith only [h]

def levelEval [DecidableEq α] (B A : Finset α) (c : Finset α → ℚ) (d : ℕ) : ℚ :=
  ∑ S ∈ B.powersetCard d, c S * character A S

def levelEnergy (B : Finset α) (c : Finset α → ℚ) (d : ℕ) : ℚ :=
  ∑ S ∈ B.powersetCard d, (c S)^2

theorem three_levels_bound [DecidableEq α] (B : Finset α) (hN : 12 ≤ B.card) (c : Finset α → ℚ) :
    ∑ A ∈ B.powersetCard (B.card/2),
      (levelEval B A c 1 + levelEval B A c 2 + levelEval B A c 3)^2 ≤
      331776 * ((B.powersetCard (B.card/2)).card:ℚ) *
        (levelEnergy B c 1 + levelEnergy B c 2 + levelEnergy B c 3) := by
  let samples := B.powersetCard (B.card/2)
  have level (d : ℕ) (hd : d ≤ 3) :
      ∑ A ∈ samples, (levelEval B A c d)^2 ≤ 110592 * (samples.card:ℚ) * levelEnergy B c d :=
    homogeneous_bound B d hd hN c
  have bound (x y z : ℚ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  calc
    _ ≤ ∑ A ∈ samples, 3*((levelEval B A c 1)^2+(levelEval B A c 2)^2+(levelEval B A c 3)^2) :=
      sum_le_sum fun A _ => bound _ _ _
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib]
      change _ ≤ 331776 * (samples.card:ℚ) * _
      linarith only [level 1 (by decide), level 2 (by decide), level 3 (by decide)]

end SliceVariance317

namespace SliceVariance317
open Finset

theorem background_card_ge (v k : ℕ) (hk : 6 ≤ k) (hkv : 3*k ≤ v) :
    let vertices := Finset.range v
    let pairs := (vertices.product vertices).filter (fun e => e.1 < e.2)
    let planted := pairs.filter (fun e => e.1 < 3*k ∧ e.2 < 3*k ∧ e.1/k = e.2/k)
    12 ≤ (pairs \ planted).card := by
  dsimp only
  let rect := (range 3).product (Ico k (k+4))
  have cardRect : rect.card = 12 := by simp [rect]
  rw [← cardRect]
  apply card_le_card
  intro e he
  obtain ⟨hleft,hright⟩ := mem_product.mp he
  have hleft' := mem_range.mp hleft
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hright
  apply mem_sdiff.mpr
  constructor
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩, by omega⟩
  · intro hp
    obtain ⟨_,_,same⟩ := (mem_filter.mp hp).2
    have qleft := Nat.div_eq_of_lt (show e.1 < k by omega)
    have qright : 0 < e.2/k := Nat.div_pos hlo (by omega)
    omega

end SliceVariance317

namespace Clb317

open Finset SliceVariance317

def tripUniverse (v : ℕ) : Finset Triple :=
  ((range v).product ((range v).product (range v))).filter (fun u => u.1 < u.2.1 ∧ u.2.1 < u.2.2)

def tripPairs (v : ℕ) : Finset Edge :=
  ((range v).product (range v)).filter (fun e => e.1 < e.2)

def freeSides (P : Finset Edge) (u : Triple) := sides u \ P

def triWeight (P : Finset Edge) (u : Triple) : ℚ := 2^(3-(freeSides P u).card)

def rawCoeff (v : ℕ) (P S : Finset Edge) : ℚ :=
  ∑ u ∈ tripUniverse v, if S ⊆ freeSides P u then triWeight P u else 0

def triHom (B A : Finset Edge) (c : Finset Edge → ℚ) (d : ℕ) : ℚ :=
  ∑ S ∈ B.powersetCard d, c S * character A S

theorem card_sides_bound (u : Triple) : (sides u).card ≤ 3 := by
  unfold sides
  calc
    _ ≤ _ := card_insert_le _ _
    _ ≤ 3 := Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))

theorem free_bound (P : Finset Edge) (u : Triple) : (freeSides P u).card ≤ 3 :=
  (card_le_card sdiff_subset).trans (card_sides_bound u)

theorem mem_trip_product {α β : Type*} (x : α) (y : β) (s : Finset α) (t : Finset β) :
    (x,y) ∈ s.product t ↔ x ∈ s ∧ y ∈ t := Finset.mem_product

theorem trip_mem (v a b c : ℕ) : (a,b,c) ∈ tripUniverse v ↔ a < b ∧ b < c ∧ c < v := by
  unfold tripUniverse
  rw [mem_filter,mem_trip_product,mem_trip_product]
  simp only [mem_range]
  omega

theorem free_subset (v : ℕ) (P : Finset Edge) {u : Triple} (hu : u ∈ tripUniverse v) :
    freeSides P u ⊆ tripPairs v \ P := by
  rcases u with ⟨a,b,c⟩
  intro e he
  obtain ⟨hside,hp⟩ := mem_sdiff.mp he
  apply mem_sdiff.mpr ⟨_,hp⟩
  rw [trip_mem] at hu
  simp only [sides,mem_insert,mem_singleton] at hside
  rcases hside with rfl | rfl | rfl <;> rw [tripPairs,mem_filter,mem_trip_product] <;> simp only [mem_range] <;> omega

theorem indicator_expand (A F : Finset Edge) (hF : F.card ≤ 3) :
    (if F ⊆ A then 8 else 0 : ℚ) =
      2^(3-F.card) * ∑ S ∈ F.powerset, character A S := by
  unfold character
  rw [← prod_add_one]
  have w (x : Edge) : signAt A x + 1 = (if x ∈ A then 2 else 0 : ℚ) := by
    by_cases h : x ∈ A <;> norm_num [signAt,h]
  simp_rw [w]
  rw [prod_ite_zero, prod_const]
  by_cases h : F ⊆ A
  · rw [ite_eq_left h, ite_eq_left (show ∀ x ∈ F, x ∈ A from fun _ hx => h hx), ← pow_add,
      Nat.sub_add_cancel hF]
    norm_num
  · rw [ite_eq_right h, ite_eq_right (show ¬∀ x ∈ F, x ∈ A from fun f => h (fun _ hx => f _ hx)), mul_zero]

theorem tri_hom_local (v : ℕ) (P B A : Finset Edge)
    (hB : ∀ u ∈ tripUniverse v, freeSides P u ⊆ B) (d : ℕ) :
    triHom B A (rawCoeff v P) d = ∑ u ∈ tripUniverse v,
      triWeight P u * ∑ S ∈ (freeSides P u).powersetCard d, character A S := by
  unfold triHom rawCoeff
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum]
  have hfilter : (B.powersetCard d).filter (· ⊆ freeSides P u) = (freeSides P u).powersetCard d := by
    ext S
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨_,h⟩,h'⟩; exact ⟨h',h⟩
    · rintro ⟨h,h'⟩; exact ⟨⟨h.trans (hB u hu),h'⟩,h⟩
  rw [← hfilter, sum_filter]
  apply sum_congr rfl
  intro S hS
  split_ifs <;> simp

theorem tri_polynomial (v : ℕ) (P A : Finset Edge) :
    8 * ((tri v (P ∪ A)).card:ℚ) =
      ∑ d ∈ range 4, triHom (tripPairs v \ P) A (rawCoeff v P) d := by
  have htri : tri v (P ∪ A) = (tripUniverse v).filter (fun u => freeSides P u ⊆ A) := by
    ext ⟨a,b,c⟩
    have cut (X : Finset Edge) : X \ P ⊆ A ↔ X ⊆ P ∪ A := by
      constructor
      · intro h e he
        by_cases hp : e ∈ P
        · exact mem_union_left _ hp
        · exact mem_union_right _ (h (mem_sdiff.mpr ⟨he,hp⟩))
      · intro h e he
        exact (mem_union.mp (h (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
    change (_ ∈ _ ↔ _ ∈ ((tripUniverse v).filter _))
    rw [mem_filter,trip_mem,tri,mem_filter,mem_trip_product,mem_trip_product]
    simp only [mem_range,freeSides,cut,sides,insert_subset_iff,singleton_subset_iff]
    grind
  rw [htri,card_eq_sum_ones, Nat.cast_sum,mul_sum]
  simp only [Nat.cast_one,mul_one,sum_filter]
  simp_rw [tri_hom_local v P _ A (fun _ hu => free_subset v P hu)]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [indicator_expand _ _ (free_bound P u), ← mul_sum]
  congr 1
  simp_rw [powersetCard_eq_filter]
  apply (sum_fiberwise_of_maps_to ?_ _).symm
  intro S hS
  exact mem_range.mpr (by have := (card_le_card (mem_powerset.mp hS)).trans (free_bound P u); omega)

end Clb317

namespace Clb317

open Finset SliceVariance317

theorem distinct_sides_count {v : ℕ} {u : Triple} (hu : u ∈ tripUniverse v) :
    (sides u).card = 3 := by
  rcases u with ⟨a,b,c⟩
  obtain ⟨hab,hbc,_⟩ := (trip_mem ..).mp hu
  simp [sides,hab.ne,hbc.ne]

def incident (v : ℕ) (e : Edge) := (tripUniverse v).filter (e ∈ sides ·)

def third (e : Edge) (u : Triple) := u.1+u.2.1+u.2.2 - (e.1+e.2)

def addThird (e : Edge) (z : ℕ) : Triple :=
  if z < e.1 then (z,e.1,e.2) else if z < e.2 then (e.1,z,e.2) else (e.1,e.2,z)

theorem incident_mem {v p q a b c : ℕ} : (a,b,c) ∈ incident v (p,q) ↔
    (a < b ∧ b < c ∧ c < v) ∧ ((p=a ∧ q=b) ∨ (p=a ∧ q=c) ∨ (p=b ∧ q=c)) := by
  rw [incident,mem_filter,trip_mem]
  simp [sides]

theorem incident_inverse {v : ℕ} {e : Edge} {u : Triple} (hu : u ∈ incident v e) :
    addThird e (third e u) = u := by
  rcases e with ⟨p,q⟩
  rcases u with ⟨a,b,c⟩
  obtain ⟨⟨hab,hbc,_⟩,h⟩ := incident_mem.mp hu
  have h₁ : a+b+c-(a+b)=c := by omega
  have h₂ : a+b+c-(a+c)=b := by omega
  have h₃ : a+b+c-(b+c)=a := by omega
  have hac := hab.trans hbc
  rcases h with ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩ <;> subst p <;> subst q <;>
    simp [third,addThird,h₁,h₂,h₃,hab,hbc,hab.not_gt,hbc.not_gt,hac.not_gt]

theorem incident_card {v : ℕ} {e : Edge} (he : e ∈ tripPairs v) :
    (incident v e).card = v-2 := by
  rcases e with ⟨p,q⟩
  rw [tripPairs,mem_filter,mem_trip_product] at he
  simp only [mem_range] at he
  have hsub : ({p,q} : Finset ℕ) ⊆ range v := by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨mem_range.mpr he.1.1,mem_range.mpr he.1.2⟩
  rw [show v-2 = ((range v) \ {p,q}).card by
    rw [card_sdiff_of_subset hsub]; simp [he.2.ne]]
  apply card_nbij' (third (p,q)) (addThird (p,q))
  · rintro ⟨a,b,c⟩ hu
    change (a,b,c) ∈ incident v (p,q) at hu
    rw [incident_mem] at hu
    simp only [third,mem_coe,mem_sdiff,mem_range,mem_insert,mem_singleton]
    omega
  · intro z hz
    change z ∈ range v \ {p,q} at hz
    simp only [mem_sdiff,mem_range,mem_insert,mem_singleton] at hz
    change addThird (p,q) z ∈ incident v (p,q)
    unfold addThird
    split_ifs <;> rw [incident_mem] <;> omega
  · intro u hu
    exact incident_inverse hu
  · intro z hz
    change z ∈ range v \ {p,q} at hz
    simp only [mem_sdiff,mem_range,mem_insert,mem_singleton] at hz
    unfold addThird
    split_ifs <;> simp only [third] <;> omega

theorem two_sides_determine {v : ℕ} {u w : Triple} (hu : u ∈ tripUniverse v)
    (hw : w ∈ tripUniverse v) {e f : Edge} (hef : e ≠ f)
    (heu : e ∈ sides u) (hfu : f ∈ sides u) (hew : e ∈ sides w) (hfw : f ∈ sides w) : u = w := by
  rcases u with ⟨a,b,c⟩
  rcases w with ⟨i,j,k⟩
  rcases e with ⟨x,y⟩
  rcases f with ⟨z,t⟩
  rw [trip_mem] at hu hw
  simp only [sides,mem_insert,mem_singleton,Prod.mk.injEq] at heu hfu hew hfw hef ⊢
  grind

theorem wt_bounds (P : Finset Edge) (u : Triple) : 1 ≤ triWeight P u ∧ triWeight P u ≤ 8 := by
  unfold triWeight
  constructor
  · exact one_le_pow₀ (by norm_num)
  · exact (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (Nat.sub_le 3 _)).trans (by norm_num)

theorem raw_nonneg (v : ℕ) (P S : Finset Edge) : 0 ≤ rawCoeff v P S := by
  apply sum_nonneg
  intro u _
  split_ifs <;> linarith [(wt_bounds P u).1]

theorem raw_high_bound (v : ℕ) (P S : Finset Edge) (hS : 2 ≤ S.card) :
    rawCoeff v P S ≤ 8 := by
  obtain ⟨e,he,f,hf,hef⟩ := one_lt_card.mp hS
  have hcard : ((tripUniverse v).filter (S ⊆ freeSides P ·)).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu w hw
    obtain ⟨hu,hSu⟩ := mem_filter.mp hu
    obtain ⟨hw,hSw⟩ := mem_filter.mp hw
    exact two_sides_determine hu hw hef (sdiff_subset (hSu he)) (sdiff_subset (hSu hf))
      (sdiff_subset (hSw he)) (sdiff_subset (hSw hf))
  rw [rawCoeff, ← sum_filter]
  calc
    _ ≤ ∑ _u ∈ (tripUniverse v).filter (S ⊆ freeSides P ·), (8:ℚ) :=
      sum_le_sum fun u _ => (wt_bounds P u).2
    _ ≤ 8 := by simp only [sum_const,nsmul_eq_mul]; exact_mod_cast (Nat.mul_le_mul_right 8 hcard)

end Clb317

namespace Clb317
open Finset SliceVariance317

theorem trip_card_product {α β : Type*} (s : Finset α) (t : Finset β) :
    (s.product t).card = s.card*t.card := Finset.card_product _ _

theorem universe_card (v : ℕ) : (tripUniverse v).card ≤ v^3 := by
  unfold tripUniverse
  apply (card_filter_le ..).trans
  rw [trip_card_product,trip_card_product,card_range]
  exact le_of_eq (by ring)

theorem raw_mass (v : ℕ) (P B : Finset Edge) (d : ℕ) :
    ∑ S ∈ B.powersetCard d, rawCoeff v P S ≤ 64*(v:ℚ)^3 := by
  unfold rawCoeff
  rw [sum_comm]
  have localMass (u : Triple) :
      (∑ S ∈ B.powersetCard d, if S ⊆ freeSides P u then triWeight P u else 0) ≤ 64 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have h : ((B.powersetCard d).filter (· ⊆ freeSides P u)).card ≤ 8 := by
      calc
        _ ≤ (freeSides P u).powerset.card := card_le_card fun _ h => mem_powerset.mpr (mem_filter.mp h).2
        _ ≤ 8 := by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) (free_bound P u)
    have hh : (((B.powersetCard d).filter (· ⊆ freeSides P u)).card:ℚ) ≤ 8 := by exact_mod_cast h
    nlinarith [(wt_bounds P u).1,(wt_bounds P u).2, mul_nonneg (sub_nonneg.mpr hh) (by linarith [(wt_bounds P u).1] : 0 ≤ triWeight P u)]
  calc
    _ ≤ ∑ _u ∈ tripUniverse v, (64:ℚ) := sum_le_sum fun u _ => localMass u
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      have h : ((tripUniverse v).card:ℚ) ≤ (v:ℚ)^3 := by exact_mod_cast universe_card v
      linarith

theorem raw_high_energy (v : ℕ) (P B : Finset Edge) (d : ℕ) (hd : 2 ≤ d) :
    ∑ S ∈ B.powersetCard d, (rawCoeff v P S)^2 ≤ 512*(v:ℚ)^3 := by
  calc
    _ ≤ ∑ S ∈ B.powersetCard d, 8*rawCoeff v P S := by
      apply sum_le_sum
      intro S hS
      have hc := (mem_powersetCard.mp hS).2
      have h := raw_high_bound v P S (by omega)
      nlinarith [mul_nonneg (raw_nonneg v P S) (sub_nonneg.mpr h)]
    _ ≤ _ := by rw [← mul_sum]; linarith [raw_mass v P B d]

theorem small_third {v n : ℕ} {e : Edge} {P : Finset Edge}
    (hp : ∀ f ∈ P, f.1 < n ∧ f.2 < n) (he : e ∉ P) {u : Triple}
    (hu : u ∈ incident v e) (hbad : ∃ f ∈ sides u, f ∈ P) : third e u < n := by
  rcases e with ⟨p,q⟩
  rcases u with ⟨a,b,c⟩
  obtain ⟨⟨i,j⟩,hside,hP⟩ := hbad
  have hneq : (p,q) ≠ (i,j) := fun h => he (h ▸ hP)
  have hsmall := hp (i,j) hP
  have hh : ¬(p=i ∧ q=j) := fun h => hneq (Prod.ext h.1 h.2)
  dsimp only at hsmall
  rw [incident_mem] at hu
  simp only [sides,mem_insert,mem_singleton,Prod.mk.injEq,third] at hside hneq ⊢
  omega

theorem unit_weight_of_clean {v : ℕ} {u : Triple} (hu : u ∈ tripUniverse v) (P : Finset Edge)
    (h : ¬∃ f ∈ sides u, f ∈ P) : triWeight P u = 1 := by
  have heq : freeSides P u = sides u := by
    ext f
    simp only [freeSides,mem_sdiff]
    exact ⟨And.left,fun hf => ⟨hf,fun hp => h ⟨f,hf,hp⟩⟩⟩
  simp [triWeight,heq,distinct_sides_count hu]

theorem linear_residual (v n : ℕ) (P : Finset Edge) (hp : ∀ f ∈ P, f.1 < n ∧ f.2 < n)
    {e : Edge} (he : e ∈ tripPairs v \ P) :
    0 ≤ rawCoeff v P {e} - (v-2:ℕ) ∧ rawCoeff v P {e} - (v-2:ℕ) ≤ 7*(n:ℚ) := by
  classical
  obtain ⟨heQ,heP⟩ := mem_sdiff.mp he
  have decomp : rawCoeff v P {e} - (v-2:ℕ) =
      ∑ u ∈ (incident v e).filter (fun u => ∃ f ∈ sides u, f ∈ P), (triWeight P u - 1) := by
    have base : rawCoeff v P {e} = ∑ u ∈ incident v e, triWeight P u := by
      simp only [rawCoeff,incident,sum_filter,singleton_subset_iff,freeSides,mem_sdiff,heP,
        not_false_eq_true,and_true]
    rw [base,← incident_card heQ,show ((incident v e).card:ℚ) = ∑ _u ∈ incident v e, (1:ℚ) by simp,
      ← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun u hu => ?_
    split_ifs with h
    · rfl
    · rw [unit_weight_of_clean (mem_filter.mp hu).1 P h, sub_self]
  rw [decomp]
  constructor
  · exact sum_nonneg fun u _ => by linarith [(wt_bounds P u).1]
  · have hc : ((incident v e).filter (fun u => ∃ f ∈ sides u, f ∈ P)).card ≤ n := by
      rw [← card_range n]
      apply card_le_card_of_injOn (third e)
      · intro u hu
        obtain ⟨hu,hb⟩ := mem_filter.mp hu
        exact mem_range.mpr (small_third hp heP hu hb)
      · intro u hu w hw h
        have h₁ := incident_inverse (mem_filter.mp hu).1
        have h₂ := incident_inverse (mem_filter.mp hw).1
        rw [←h₁,←h₂,h]
    calc
      _ ≤ ∑ _u ∈ (incident v e).filter (fun u => ∃ f ∈ sides u, f ∈ P), (7:ℚ) :=
        sum_le_sum fun u _ => by linarith [(wt_bounds P u).2]
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        have hh : (((incident v e).filter (fun u => ∃ f ∈ sides u, f ∈ P)).card:ℚ) ≤ n := by exact_mod_cast hc
        linarith

end Clb317

namespace Clb317
open Finset SliceVariance317

def triCoeff (v : ℕ) (P S : Finset Edge) : ℚ :=
  if S.card = 1 then rawCoeff v P S - (v-2:ℕ) else rawCoeff v P S

def triCenter (v : ℕ) (P : Finset Edge) : ℚ :=
  let B := tripPairs v \ P
  (rawCoeff v P ∅ + (v-2:ℕ) * (2*((B.card/2:ℕ):ℚ)-B.card))/8

theorem tri_degree_ne_one (v : ℕ) (P B A : Finset Edge) (d : ℕ) (hd : d ≠ 1) :
    triHom B A (triCoeff v P) d = triHom B A (rawCoeff v P) d := by
  apply sum_congr rfl
  intro S hS
  simp [triCoeff,(mem_powersetCard.mp hS).2,hd]

theorem tri_degree_one (v : ℕ) (P B A : Finset Edge) (ha : A ⊆ B) :
    triHom B A (triCoeff v P) 1 =
      triHom B A (rawCoeff v P) 1 - (v-2:ℕ) * (2*(A.card:ℚ)-B.card) := by
  rw [← sign_total B A ha]
  simp only [triHom,powersetCard_one,sum_map,Function.Embedding.coeFn_mk,triCoeff,
    card_singleton,ite_true,character,prod_singleton,sub_mul,sum_sub_distrib,mul_sum]

theorem centered_graph (v : ℕ) (P A : Finset Edge)
    (hA : A ∈ (tripPairs v \ P).powersetCard ((tripPairs v \ P).card/2)) :
    8 * (((tri v (P ∪ A)).card:ℚ)-triCenter v P) =
      triHom (tripPairs v \ P) A (triCoeff v P) 1 +
      triHom (tripPairs v \ P) A (triCoeff v P) 2 +
      triHom (tripPairs v \ P) A (triCoeff v P) 3 := by
  obtain ⟨ha,hc⟩ := mem_powersetCard.mp hA
  rw [tri_degree_ne_one _ _ _ _ 2 (by decide),tri_degree_ne_one _ _ _ _ 3 (by decide),
    tri_degree_one _ _ _ _ ha,hc]
  have h := tri_polynomial v P A
  simp only [sum_range_succ,sum_range_zero,zero_add] at h
  have hz : triHom (tripPairs v \ P) A (rawCoeff v P) 0 = rawCoeff v P ∅ := by
    simp [triHom,character]
  rw [hz] at h
  unfold triCenter
  dsimp only
  linarith

theorem graph_k_square (v k : ℕ) (hk : 1 ≤ k) (hkv : k^5 ≤ v^2) : k^2 ≤ v := by
  have h4 := Nat.pow_le_pow_right hk (by decide : 4 ≤ 5)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le v)
  calc
    (k^2)^2 = k^4 := by ring
    _ ≤ v^2 := h4.trans hkv

theorem linear_energy (v k : ℕ) (P : Finset Edge) (hk : k^2 ≤ v)
    (hp : ∀ f ∈ P, f.1 < 3*k ∧ f.2 < 3*k) :
    ∑ S ∈ (tripPairs v \ P).powersetCard 1, (triCoeff v P S)^2 ≤ 441*(v:ℚ)^3 := by
  rw [powersetCard_one,sum_map]
  simp only [Function.Embedding.coeFn_mk,triCoeff,card_singleton,ite_true]
  have hv : ((tripPairs v \ P).card:ℚ) ≤ (v:ℚ)^2 := by
    exact_mod_cast (calc
      (tripPairs v \ P).card ≤ (tripPairs v).card := card_le_card sdiff_subset
      _ ≤ ((range v).product (range v)).card := card_filter_le ..
      _ = v^2 := by rw [trip_card_product,card_range,pow_two])
  have hsq : (k:ℚ)^2 ≤ v := by exact_mod_cast hk
  calc
    _ ≤ ∑ _e ∈ tripPairs v \ P, (21*(k:ℚ))^2 := by
      apply sum_le_sum
      intro e he
      obtain ⟨hlo,hhi⟩ := linear_residual v (3*k) P hp he
      push_cast at hhi
      exact pow_le_pow_left₀ hlo (by linarith) 2
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      have hab : ((tripPairs v \ P).card:ℚ)*(k:ℚ)^2 ≤ (v:ℚ)^2*v :=
        mul_le_mul hv hsq (sq_nonneg _) (sq_nonneg _)
      nlinarith only [hab]

theorem graph_energy (v k : ℕ) (P : Finset Edge) (hk : 1 ≤ k) (hkv : k^5 ≤ v^2)
    (hp : ∀ f ∈ P, f.1 < 3*k ∧ f.2 < 3*k) :
    let B := tripPairs v \ P
    (∑ S ∈ B.powersetCard 1, (triCoeff v P S)^2) +
    (∑ S ∈ B.powersetCard 2, (triCoeff v P S)^2) +
    (∑ S ∈ B.powersetCard 3, (triCoeff v P S)^2) ≤ 1465*(v:ℚ)^3 := by
  dsimp only
  have same (d : ℕ) (hd : 2 ≤ d) :
      (∑ S ∈ (tripPairs v \ P).powersetCard d, (triCoeff v P S)^2) =
      ∑ S ∈ (tripPairs v \ P).powersetCard d, (rawCoeff v P S)^2 := by
    apply sum_congr rfl
    intro S hS
    simp [triCoeff,(mem_powersetCard.mp hS).2,show d≠1 by omega]
  rw [same 2 (by decide),same 3 (by decide)]
  linarith [linear_energy v k P (graph_k_square v k hk hkv) hp,
    raw_high_energy v P (tripPairs v \ P) 2 (by decide),
    raw_high_energy v P (tripPairs v \ P) 3 (by decide)]

end Clb317

namespace Clb317
open Finset SliceVariance317

theorem physical_variance : VariancePremise := by
  refine ⟨331776*1465, by norm_num, 0, ?_⟩
  intro v k _ hk hkv hk5 _
  let P := momentPlant v k
  let B := momentBg v k
  let samples := B.powersetCard (B.card/2)
  let c := triCoeff v P
  let μ := triCenter v P
  have hN : 12 ≤ B.card := background_card_ge v k hk hkv
  have energy : levelEnergy B c 1 + levelEnergy B c 2 + levelEnergy B c 3 ≤ 1465*(v:ℚ)^3 :=
    graph_energy v k P (by omega) hk5 (fun f hf =>
      ⟨(mem_filter.mp hf).2.1,(mem_filter.mp hf).2.2.1⟩)
  refine ⟨μ, ?_⟩
  let F := fun A => levelEval B A c 1 + levelEval B A c 2 + levelEval B A c 3
  have hctr (A) (hA : A ∈ samples) : 8 * (((tri v (P ∪ A)).card:ℚ)-μ) = F A :=
    centered_graph v P A hA
  have hsq (A) (hA : A ∈ samples) :
      (((tri v (P ∪ A)).card:ℚ)-μ)^2 ≤ (F A)^2 := by
    rw [←hctr A hA]
    nlinarith only [sq_nonneg (((tri v (P ∪ A)).card:ℚ)-μ)]
  calc
    _ ≤ ∑ A ∈ samples, (F A)^2 := sum_le_sum hsq
    _ ≤ 331776 * (samples.card:ℚ) * (levelEnergy B c 1 + levelEnergy B c 2 + levelEnergy B c 3) :=
      three_levels_bound B hN c
    _ ≤ 331776 * (samples.card:ℚ) * (1465 * (v:ℚ)^3) :=
      mul_le_mul_of_nonneg_left energy (by positivity)
    _ = _ := by change _ = 331776 * 1465 * (v:ℚ)^3 * (samples.card:ℚ); ring

end Clb317

end PEqualNP.Outside.L_clb_317_aux

theorem PEqualNP.Outside.L_clb_317 : (
  ∃ c : ℚ, 0 < c ∧ ∃ v₀ : Nat, ∀ (v k : Nat),
    v₀ ≤ v → 6 ≤ k → 3 * k ≤ v → k ^ 5 ≤ v ^ 2 → v ^ 2 < (k + 1) ^ 5 →
    let vertices := Finset.range v
    let pairs := (vertices.product vertices).filter (fun e => e.1 < e.2)
    let planted := pairs.filter (fun e => e.1 < 3 * k ∧ e.2 < 3 * k ∧ e.1 / k = e.2 / k)
    let background := pairs \ planted
    let slices := background.powersetCard (background.card / 2)
    let marked : Finset (Nat × Nat) := {(0, 1), (2, 3), (4, 5)}
    let triples := vertices.product (vertices.product vertices)
    let triangleCount := fun (edges : Finset (Nat × Nat)) =>
      (triples.filter (fun u => u.1 < u.2.1 ∧ u.2.1 < u.2.2 ∧
        (u.1, u.2.1) ∈ edges ∧ (u.1, u.2.2) ∈ edges ∧ (u.2.1, u.2.2) ∈ edges)).card
    let tail := fun (d : Finset (Nat × Nat)) (t : Nat) =>
      ((slices.filter (fun a => t ≤ triangleCount ((planted ∪ a) \ d))).card : ℚ) /
        (slices.card : ℚ)
    ∃ t : Nat, c ≤ (v : ℚ) ^ 3 *
      (marked.powerset.sum (fun d => (-1 : ℚ) ^ d.card * tail d t)) ^ 2
  ) := PEqualNP.Outside.L_clb_317_aux.Clb317.conditional PEqualNP.Outside.L_clb_317_aux.Clb317.physical_variance
