import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1933

def st (a c : Fin 3) : ℤ := if (a.val+1)%3 = c.val then 1 else -1

def S (g : ℕ → Fin 3) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, st (g i) (g (i+1))

def HX (f : ℕ → ℕ → Fin 3) (x y n : ℕ) : ℤ := ∑ i ∈ Finset.range n, st (f (x+i) y) (f (x+i+1) y)

def VY (f : ℕ → ℕ → Fin 3) (x y n : ℕ) : ℤ := ∑ i ∈ Finset.range n, st (f x (y+i)) (f x (y+i+1))

def R (f : ℕ → ℕ → Fin 3) (x y m n : ℕ) : ℤ := HX f x y m + VY f (x+m) y n - HX f x (y+n) m - VY f x y n

def Leg (D : ℕ) (T : ℕ → ℕ → Prop) (f : ℕ → ℕ → Fin 3) : Prop := ∀ x ≤ D, ∀ y ≤ D, T x y →
    (x < D → T (x+1) y → f x y ≠ f (x+1) y) ∧ (y < D → T x (y+1) → f x y ≠ f x (y+1))

def col (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩

theorem st_cases : ∀ a c : Fin 3, a ≠ c →
    (st a c = 1 ∧ c.val = (a.val+1)%3) ∨ (st a c = -1 ∧ a.val = (c.val+1)%3) := by
  unfold st; decide

theorem st_le (a c : Fin 3) : st a c ≤ 1 := by
  unfold st; split_ifs <;> norm_num

theorem S_succ (g : ℕ → Fin 3) (n : ℕ) : S g (n+1) = S g n + st (g n) (g (n+1)) := by
  simp only [S, Finset.sum_range_succ]

theorem S_le (g : ℕ → Fin 3) : ∀ n, S g n ≤ n := by
  intro n
  induction n with
  | zero => simp [S]
  | succ n ih => rw [S_succ]; have := st_le (g n) (g (n+1)); push_cast; linarith

theorem S_seg (g : ℕ → Fin 3) : ∀ n, (∀ i < n, g i ≠ g (i+1)) →
    (S g n - n) % 2 = 0 ∧ (S g n - (g n).val + (g 0).val) % 3 = 0 ∧ S g n ≤ n ∧ -(n:ℤ) ≤ S g n := by
  intro n
  induction n with
  | zero => intro _; simp [S]
  | succ n ih =>
    intro hg
    obtain ⟨i1, i2, i3, i4⟩ := ih (fun i hi => hg i (by omega))
    have key := st_cases (g n) (g (n+1)) (hg n (by omega))
    have := (g n).isLt
    have := (g (n+1)).isLt
    have := (g 0).isLt
    rw [S_succ]
    push_cast
    omega

theorem st_col_up (a c : ℕ) (h : c = a + 1) : st (col a) (col c) = 1 := by
  unfold st col
  simp only
  split_ifs with hh
  · rfl
  · omega

theorem st_col_dn (a c : ℕ) (h : a = c + 1) : st (col a) (col c) = -1 := by
  unfold st col
  simp only
  split_ifs with hh
  · omega
  · rfl

theorem col_ne (a c : ℕ) (h : c = a + 1 ∨ a = c + 1) : col a ≠ col c := by
  intro e
  have := congrArg Fin.val e
  simp only [col] at this
  omega

theorem S_tele (H : ℕ → ℕ) : ∀ n, (∀ i < n, H (i+1) = H i + 1 ∨ H i = H (i+1) + 1) →
    S (fun i => col (H i)) n = (H n : ℤ) - H 0 := by
  intro n
  induction n with
  | zero => intro _; simp [S]
  | succ n ih =>
    intro hH
    rw [S_succ, ih (fun i hi => hH i (by omega))]
    rcases hH n (by omega) with e | e
    · rw [st_col_up _ _ e, e]; push_cast; ring
    · rw [st_col_dn _ _ e, e]; push_cast; ring

theorem HX_S (f : ℕ → ℕ → Fin 3) (x y n : ℕ) : HX f x y n = S (fun i => f (x+i) y) n := rfl

theorem VY_S (f : ℕ → ℕ → Fin 3) (x y n : ℕ) : VY f x y n = S (fun i => f x (y+i)) n := rfl

theorem HX_add (f : ℕ → ℕ → Fin 3) (x y m k : ℕ) : HX f x y (m+k) = HX f x y m + HX f (x+m) y k := by
  simp only [HX, Finset.sum_range_add, Nat.add_assoc]

theorem VY_add (f : ℕ → ℕ → Fin 3) (x y m k : ℕ) : VY f x y (m+k) = VY f x y m + VY f x (y+m) k := by
  simp only [VY, Finset.sum_range_add, Nat.add_assoc]

theorem R_addx (f : ℕ → ℕ → Fin 3) (x y m k n : ℕ) :
    R f x y (m+k) n = R f x y m n + R f (x+m) y k n := by
  unfold R
  rw [HX_add, HX_add, show x + (m+k) = x + m + k by omega]
  ring

theorem R_addy (f : ℕ → ℕ → Fin 3) (x y m n k : ℕ) :
    R f x y m (n+k) = R f x y m n + R f x (y+n) m k := by
  unfold R
  rw [VY_add, VY_add, show y + (n+k) = y + n + k by omega]
  ring

theorem HX_congr (f g : ℕ → ℕ → Fin 3) (x y n : ℕ) (h : ∀ i ≤ n, f (x+i) y = g (x+i) y) :
    HX f x y n = HX g x y n := by
  unfold HX
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [h i (by omega), show x+i+1 = x+(i+1) by omega, h (i+1) (by omega)]

theorem VY_congr (f g : ℕ → ℕ → Fin 3) (x y n : ℕ) (h : ∀ i ≤ n, f x (y+i) = g x (y+i)) :
    VY f x y n = VY g x y n := by
  unfold VY
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [h i (by omega), show y+i+1 = y+(i+1) by omega, h (i+1) (by omega)]

theorem rect_bd (D : ℕ) (T : ℕ → ℕ → Prop) (f : ℕ → ℕ → Fin 3) (hL : Leg D T f) (x y m n : ℕ)
    (hx : x + m ≤ D) (hy : y + n ≤ D)
    (hb1 : ∀ i ≤ m, T (x+i) y ∧ T (x+i) (y+n)) (hb2 : ∀ j ≤ n, T x (y+j) ∧ T (x+m) (y+j)) :
    R f x y m n % 6 = 0 ∧ R f x y m n ≤ 2*((m:ℤ)+n) ∧ -(2*((m:ℤ)+n)) ≤ R f x y m n := by
  have s1 := S_seg (fun i => f (x+i) y) m (fun i hi =>
    (hL (x+i) (by omega) y (by omega) (hb1 i (by omega)).1).1 (by omega) (hb1 (i+1) (by omega)).1)
  have s2 := S_seg (fun j => f (x+m) (y+j)) n (fun j hj =>
    (hL (x+m) (by omega) (y+j) (by omega) (hb2 j (by omega)).2).2 (by omega) (hb2 (j+1) (by omega)).2)
  have s3 := S_seg (fun i => f (x+i) (y+n)) m (fun i hi =>
    (hL (x+i) (by omega) (y+n) (by omega) (hb1 i (by omega)).2).1 (by omega) (hb1 (i+1) (by omega)).2)
  have s4 := S_seg (fun j => f x (y+j)) n (fun j hj =>
    (hL x (by omega) (y+j) (by omega) (hb2 j (by omega)).1).2 (by omega) (hb2 (j+1) (by omega)).1)
  simp only [Nat.add_zero] at s1 s2 s3 s4
  unfold R
  rw [HX_S, HX_S, VY_S, VY_S]
  omega

theorem rect_zero (D : ℕ) (T : ℕ → ℕ → Prop) (f : ℕ → ℕ → Fin 3) (hL : Leg D T f) (x y n : ℕ)
    (hy : y + n ≤ D) : ∀ m, x + m ≤ D → (∀ i ≤ m, ∀ j ≤ n, T (x+i) (y+j)) → R f x y m n = 0 := by
  intro m
  induction m with
  | zero => intro _ _; simp [R, HX]
  | succ m ih =>
    intro hx hT
    rw [R_addx, ih (by omega) (fun i hi j hj => hT i (by omega) j hj)]
    have col1 : ∀ k, k ≤ n → R f (x+m) y 1 k = 0 := by
      intro k
      induction k with
      | zero => intro _; simp [R, VY]
      | succ k ihk =>
        intro hk
        rw [R_addy, ihk (by omega)]
        have := rect_bd D T f hL (x+m) (y+k) 1 1 (by omega) (by omega)
          (fun i hi => ⟨by
            have := hT (m+i) (by omega) k (by omega); rwa [Nat.add_assoc],
           by have := hT (m+i) (by omega) (k+1) (by omega); rwa [Nat.add_assoc, Nat.add_assoc]⟩)
          (fun j hj => ⟨by
            have := hT m (by omega) (k+j) (by omega); rwa [Nat.add_assoc],
           by have := hT (m+1) (by omega) (k+j) (by omega); rwa [Nat.add_assoc, Nat.add_assoc]⟩)
        push_cast at this
        omega
    rw [col1 n le_rfl]
    ring

theorem HX_tele (H : ℕ → ℕ → ℕ) (x y n : ℕ)
    (h : ∀ i < n, H (x+i+1) y = H (x+i) y + 1 ∨ H (x+i) y = H (x+i+1) y + 1) :
    HX (fun a c => col (H a c)) x y n = (H (x+n) y : ℤ) - H x y :=
  S_tele (fun i => H (x+i) y) n h

theorem VY_tele (H : ℕ → ℕ → ℕ) (x y n : ℕ)
    (h : ∀ i < n, H x (y+i+1) = H x (y+i) + 1 ∨ H x (y+i) = H x (y+i+1) + 1) :
    VY (fun a c => col (H a c)) x y n = (H x (y+n) : ℤ) - H x y :=
  S_tele (fun i => H x (y+i)) n h

theorem mesh_bound (b l s p N D : ℕ) (hp : p = b + l) (hl : 1 ≤ l) (hN : N = s*p) (hD : D = N + b) (hpN : p ≤ N)
    (f : ℕ → ℕ → Fin 3) (hL : Leg D (fun x y => x % p ≤ b ∨ y % p ≤ b) f) (t : ℕ) (ht : t ≤ b)
    (c : ℕ) (hc : c = 6*(4*l/6)) : R f 0 0 D (p + t) ≤ ((s * c : ℕ) : ℤ) := by
  have hbp : b < p := by omega
  have modb : ∀ i ≤ b, ∀ k, (k*p + i) % p ≤ b := fun i hi k => by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]; exact hi
  have hcol : ∀ k, k ≤ s → R f 0 b (k*p) l ≤ ((k * c : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => intro _; simp [R, HX]
    | succ k ih =>
      intro hk
      have hkp : k*p + p ≤ N := by
        rw [hN]; have := Nat.mul_le_mul_right p hk; rw [Nat.succ_mul] at this; exact this
      rw [show (k+1)*p = k*p + b + l by rw [Nat.succ_mul, hp]; ring, R_addx, R_addx]
      simp only [zero_add]
      have z := rect_zero D _ f hL (k*p) b l (by omega) b (by omega)
        (fun i hi j hj => Or.inl (modb i hi k))
      have hh := rect_bd D _ f hL (k*p + b) b l l (by omega) (by omega)
        (fun i hi => ⟨Or.inr (by rw [Nat.mod_eq_of_lt hbp]), Or.inr (by rw [← hp, Nat.mod_self]; omega)⟩)
        (fun j hj => ⟨Or.inl (modb b le_rfl k),
          Or.inl (by rw [show k*p + b + l = (k+1)*p by rw [Nat.succ_mul, hp]; ring, Nat.mul_mod_left]; omega)⟩)
      have hc' : R f (k*p + b) b l l ≤ (c:ℤ) := by omega
      have := ih (by omega)
      push_cast at this ⊢
      linarith
  have a1 : R f 0 0 D (p + t) = R f 0 0 D b + R f 0 b D l + R f 0 (b+l) D t := by
    rw [show p + t = b + l + t by omega, R_addy, R_addy]; simp only [zero_add]
  have a2 : R f 0 b D l = R f 0 b (s*p) l + R f (s*p) b b l := by
    rw [show D = s*p + b by omega, R_addx, zero_add]
  rw [a1, a2]
  have z1 := rect_zero D _ f hL 0 0 b (by omega) D (by omega)
    (fun i hi j hj => Or.inr (by rw [zero_add, Nat.mod_eq_of_lt (by omega)]; exact hj))
  have z2 := rect_zero D _ f hL (s*p) b l (by omega) b (by omega)
    (fun i hi j hj => Or.inl (modb i hi s))
  have z3 := rect_zero D _ f hL 0 (b+l) t (by omega) D (by omega)
    (fun i hi j hj => Or.inr (by rw [show b+l+j = p + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; exact le_trans hj ht))
  have := hcol s le_rfl
  rw [z1, z2, z3]
  linarith

def HBf (b N y0 x y : ℕ) : ℕ := if N ≤ x ∧ b < y ∧ y < N then
    (if y0 + y - 2*b ≤ 2*N - y0 - y then x + (y0 + y - 2*b) else x + (2*N - y0 - y))
  else x + (y - y0) + (y0 - y)

def HAf (y0 x y : ℕ) : ℕ := x + (y - y0) + (y0 - y)

theorem HA_h (y0 x y : ℕ) : HAf y0 (x+1) y = HAf y0 x y + 1 := by unfold HAf; omega

theorem HA_v (y0 x y : ℕ) : HAf y0 x (y+1) = HAf y0 x y + 1 ∨ HAf y0 x y = HAf y0 x (y+1) + 1 := by
  unfold HAf; omega

theorem HB_h (b N y0 x y : ℕ) (h1 : b < y0) (h2 : y0 < N) (h3 : b + 1 < N)
    (f1 : x ≤ b ∨ N ≤ x ∨ y ≤ b ∨ N ≤ y) (f2 : x+1 ≤ b ∨ N ≤ x+1 ∨ y ≤ b ∨ N ≤ y) :
    HBf b N y0 (x+1) y = HBf b N y0 x y + 1 := by
  unfold HBf; split_ifs <;> omega

theorem HB_v (b N y0 x y : ℕ) (h1 : b < y0) (h2 : y0 < N) (h3 : b + 1 < N)
    (_f1 : x ≤ b ∨ N ≤ x ∨ y ≤ b ∨ N ≤ y) (_f2 : x ≤ b ∨ N ≤ x ∨ y+1 ≤ b ∨ N ≤ y+1) :
    HBf b N y0 x (y+1) = HBf b N y0 x y + 1 ∨ HBf b N y0 x y = HBf b N y0 x (y+1) + 1 := by
  unfold HBf; split_ifs <;> omega

theorem HB_eq_HA (b N y0 x y : ℕ) (h : ¬ (N ≤ x ∧ b < y ∧ y < N)) : HBf b N y0 x y = HAf y0 x y := by
  unfold HBf HAf; simp only [h, ↓reduceIte]

theorem core3 (b l s p N D : ℕ) (hp : p = b + l) (hN : N = s*p) (hD : D = N + b) (h2p : 2*p ≤ N)
    (hb : 0 < b) (hl : 2 ≤ l) (hw : 3*s*(4*l/6) < min p ((N-b)/2)) :
    let M := fun x y : ℕ => x % p ≤ b ∨ y % p ≤ b
    let F := fun x y : ℕ => x ≤ b ∨ N ≤ x ∨ y ≤ b ∨ N ≤ y
    let Rim := fun f g : ℕ → ℕ → Fin 3 =>
      ∀ x ≤ D, ∀ y ≤ D, (x = 0 ∨ x = D ∨ y = 0 ∨ y = D) → f x y = g x y
    ∃ A B : ℕ → ℕ → Fin 3, R A 0 0 D D = 0 ∧ R B 0 0 D D = 0 ∧
      (A 0 0 = B 0 0 ∧ A 0 D = B 0 D ∧ A D 0 = B D 0 ∧ A D D = B D D) ∧
      (∃ f, Leg D M f ∧ Rim f A) ∧ (∃ f, Leg D F f ∧ Rim f B) ∧ ¬ (∃ f, Leg D M f ∧ Rim f B) := by
  intro M F Rim
  obtain ⟨w, hw'⟩ : ∃ w, w = min p ((N-b)/2) := ⟨_, rfl⟩
  rw [← hw'] at hw
  have hwl : l ≤ w := by rw [hw']; omega
  have hwp : w ≤ p := by rw [hw']; omega
  have hw2 : 2*w ≤ N - b := by rw [hw']; omega
  have q1 : b < b + w := by omega
  have q2 : b + w < N := by omega
  have q3 : b + 1 < N := by omega
  refine ⟨fun x y => col (HAf (b+w) x y), fun x y => col (HBf b N (b+w) x y), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold R
    rw [HX_tele (HAf (b+w)) 0 0 D (fun i _ => Or.inl (HA_h _ _ _)),
      HX_tele (HAf (b+w)) 0 (0+D) D (fun i _ => Or.inl (HA_h _ _ _)),
      VY_tele (HAf (b+w)) (0+D) 0 D (fun i _ => HA_v _ _ _),
      VY_tele (HAf (b+w)) 0 0 D (fun i _ => HA_v _ _ _)]
    ring
  · unfold R
    rw [HX_tele (HBf b N (b+w)) 0 0 D (fun i _ => Or.inl (HB_h _ _ _ _ _ q1 q2 q3 (by omega) (by omega))),
      HX_tele (HBf b N (b+w)) 0 (0+D) D (fun i _ => Or.inl (HB_h _ _ _ _ _ q1 q2 q3 (by omega) (by omega))),
      VY_tele (HBf b N (b+w)) (0+D) 0 D (fun i _ => HB_v _ _ _ _ _ q1 q2 q3 (by omega) (by omega)),
      VY_tele (HBf b N (b+w)) 0 0 D (fun i _ => HB_v _ _ _ _ _ q1 q2 q3 (by omega) (by omega))]
    ring
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> (show col _ = col _; rw [HB_eq_HA _ _ _ _ _ (by omega)])
  · refine ⟨fun x y => col (HAf (b+w) x y), fun x _ y _ _ =>
      ⟨fun _ _ => col_ne _ _ (Or.inl (HA_h _ _ _)), fun _ _ => col_ne _ _ (HA_v _ _ _)⟩,
      fun _ _ _ _ _ => rfl⟩
  · refine ⟨fun x y => col (HBf b N (b+w) x y), fun x _ y _ hF =>
      ⟨fun _ hF' => col_ne _ _ (Or.inl (HB_h _ _ _ _ _ q1 q2 q3 hF hF')),
       fun _ hF' => col_ne _ _ (HB_v _ _ _ _ _ q1 q2 q3 hF hF')⟩,
      fun _ _ _ _ _ => rfl⟩
  · rintro ⟨f, hf, hr⟩
    obtain ⟨c, hc⟩ : ∃ c, c = 6*(4*l/6) := ⟨_, rfl⟩
    have hb1 := mesh_bound b l s p N D hp (by omega) hN hD (by omega) f hf (w - l) (by omega) c hc
    rw [show p + (w - l) = b + w by omega] at hb1
    unfold R at hb1
    rw [HX_congr f (fun x y => col (HBf b N (b+w) x y)) 0 0 D (fun i hi => hr (0+i) (by omega) 0 (by omega) (by omega)),
      VY_congr f (fun x y => col (HBf b N (b+w) x y)) (0+D) 0 (b+w) (fun i hi => hr (0+D) (by omega) (0+i) (by omega) (by omega)),
      VY_congr f (fun x y => col (HBf b N (b+w) x y)) 0 0 (b+w) (fun i hi => hr 0 (by omega) (0+i) (by omega) (by omega)),
      HX_tele (HBf b N (b+w)) 0 0 D (fun i _ => Or.inl (HB_h _ _ _ _ _ q1 q2 q3 (by omega) (by omega))),
      VY_tele (HBf b N (b+w)) (0+D) 0 (b+w) (fun i _ => HB_v _ _ _ _ _ q1 q2 q3 (by omega) (by omega)),
      VY_tele (HBf b N (b+w)) 0 0 (b+w) (fun i _ => HB_v _ _ _ _ _ q1 q2 q3 (by omega) (by omega))] at hb1
    have hle := S_le (fun i => f (0+i) (0+(b+w))) D
    rw [← HX_S] at hle
    have v1 : HBf b N (b+w) (0+D) (0+(b+w)) = D + 2*w := by
      unfold HBf
      split_ifs <;> omega
    have v2 : HBf b N (b+w) 0 (0+(b+w)) = 0 := by
      unfold HBf
      simp only [show ¬ (N ≤ 0 ∧ b < 0 + (b+w) ∧ 0 + (b+w) < N) by omega, ↓reduceIte]
      omega
    have e : s*c = 2*(3*s*(4*l/6)) := by rw [hc]; ring
    have hc2 : s*c < 2*w := by omega
    rw [v1, v2] at hb1
    push_cast at hb1
    omega

end PEqualNP.Outside.L_lib_1933

theorem PEqualNP.Outside.L_lib_1933 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
      let p := b+l
      let D := s*p+b
      let h := s*p-b
      let C := Nat → Nat → Fin 3
      let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
      let legal := fun (T : Nat → Nat → Prop) (f : C) => ∀ x ≤ D, ∀ y ≤ D, T x y →
        (x < D → T (x+1) y → f x y ≠ f (x+1) y) ∧ (y < D → T x (y+1) → f x y ≠ f x (y+1))
      let step := fun (a c : Fin 3) => if (a.val+1)%3 = c.val then (1 : Int) else -1
      let hx := fun (f : C) (x y n : Nat) => ∑ i ∈ Finset.range n, step (f (x+i) y) (f (x+i+1) y)
      let vy := fun (f : C) (x y n : Nat) => ∑ i ∈ Finset.range n, step (f x (y+i)) (f x (y+i+1))
      let around := fun (f : C) (x y n : Nat) =>
        hx f x y n + vy f (x+n) y n - hx f x (y+n) n - vy f x y n
      let frame := fun (x y : Nat) => x ≤ b ∨ s*p ≤ x ∨ y ≤ b ∨ s*p ≤ y
      let rim := fun (x y : Nat) => x = 0 ∨ x = D ∨ y = 0 ∨ y = D
      let extendsOn := fun (T : Nat → Nat → Prop) (B : C) =>
        ∃ f : C, legal T f ∧ ∀ x ≤ D, ∀ y ≤ D, rim x y → f x y = B x y
      let w := min p (h/2)
      3*s*(4*l/6) < w →
        ∃ A B : C, around A 0 0 D = 0 ∧ around B 0 0 D = 0 ∧
          (∀ x ∈ ({0,D} : Finset Nat), ∀ y ∈ ({0,D} : Finset Nat), A x y = B x y) ∧
          extendsOn mesh A ∧ extendsOn frame B ∧ ¬ extendsOn mesh B := by
  intro s b l hs hb hl p D h C mesh legal step hx vy around frame rim extendsOn w hw
  obtain ⟨A, B, h1, h2, h3, h4, h5, h6⟩ := PEqualNP.Outside.L_lib_1933.core3 b l s (b+l) (s*(b+l))
    (s*(b+l)+b) rfl rfl rfl (by nlinarith) hb hl hw
  have est : ∀ a c, step a c = PEqualNP.Outside.L_lib_1933.st a c := by
    intro a c
    by_cases hh : (a.val+1)%3 = c.val
    · simp only [step, PEqualNP.Outside.L_lib_1933.st, hh, ↓reduceIte]
    · simp only [step, PEqualNP.Outside.L_lib_1933.st, hh, ↓reduceIte]
  have ear : ∀ f, around f 0 0 D = PEqualNP.Outside.L_lib_1933.R f 0 0 D D := by
    intro f
    simp only [around, hx, vy, est, PEqualNP.Outside.L_lib_1933.R, PEqualNP.Outside.L_lib_1933.HX,
      PEqualNP.Outside.L_lib_1933.VY]
  refine ⟨A, B, by rw [ear]; exact h1, by rw [ear]; exact h2, ?_, h4, h5, h6⟩
  intro x hx' y hy'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  exacts [h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]
