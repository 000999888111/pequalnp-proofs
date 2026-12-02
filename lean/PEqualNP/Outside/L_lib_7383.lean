import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7383_aux


def En {n m : ℕ} (src dst : Fin m → Fin n) (e : Fin m) (x y : Fin n) : Prop :=
  (src e = x ∧ dst e = y) ∨ (src e = y ∧ dst e = x)

def Ad {n m : ℕ} (src dst : Fin m → Fin n) (x y : Fin n) : Prop := ∃ e : Fin m, En src dst e x y

def NC {n m : ℕ} (src dst : Fin m → Fin n) (k : ℕ) : Prop :=
  ∀ (p : Fin (k + 1) → Fin n), Function.Injective p →
    ¬ (∀ i : Fin (k + 1), Ad src dst (p i) (p ⟨(i.val + 1) % (k + 1), Nat.mod_lt (i.val + 1) (Nat.succ_pos k)⟩))

theorem cyc3 {n m : ℕ} (src dst : Fin m → Fin n) (hc : NC src dst 2) (x0 x1 x2 : Fin n)
    (d01 : x0 ≠ x1) (d02 : x0 ≠ x2) (d12 : x1 ≠ x2)
    (A0 : Ad src dst x0 x1) (A1 : Ad src dst x1 x2) (A2 : Ad src dst x2 x0) : False := by
  apply hc ![x0, x1, x2]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    · exact A0
    · exact A1
    · exact A2

theorem cyc7 {n m : ℕ} (src dst : Fin m → Fin n) (hc : NC src dst 6) (x0 x1 x2 x3 x4 x5 x6 : Fin n)
    (d01 : x0 ≠ x1) (d02 : x0 ≠ x2) (d03 : x0 ≠ x3) (d04 : x0 ≠ x4) (d05 : x0 ≠ x5) (d06 : x0 ≠ x6)
    (d12 : x1 ≠ x2) (d13 : x1 ≠ x3) (d14 : x1 ≠ x4) (d15 : x1 ≠ x5) (d16 : x1 ≠ x6)
    (d23 : x2 ≠ x3) (d24 : x2 ≠ x4) (d25 : x2 ≠ x5) (d26 : x2 ≠ x6)
    (d34 : x3 ≠ x4) (d35 : x3 ≠ x5) (d36 : x3 ≠ x6)
    (d45 : x4 ≠ x5) (d46 : x4 ≠ x6) (d56 : x5 ≠ x6)
    (A0 : Ad src dst x0 x1) (A1 : Ad src dst x1 x2) (A2 : Ad src dst x2 x3) (A3 : Ad src dst x3 x4)
    (A4 : Ad src dst x4 x5) (A5 : Ad src dst x5 x6) (A6 : Ad src dst x6 x0) : False := by
  apply hc ![x0, x1, x2, x3, x4, x5, x6]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    · exact A0
    · exact A1
    · exact A2
    · exact A3
    · exact A4
    · exact A5
    · exact A6


theorem En_ne {n m : ℕ} (src dst : Fin m → Fin n) (hl : ∀ e : Fin m, src e ≠ dst e)
    {e : Fin m} {x y : Fin n} (h : En src dst e x y) : x ≠ y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · intro hxy; exact hl e (by rw [h1, h2, hxy])
  · intro hxy; exact hl e (by rw [h1, h2, hxy])

theorem En_symm {n m : ℕ} {src dst : Fin m → Fin n} {e : Fin m} {x y : Fin n}
    (h : En src dst e x y) : En src dst e y x := by
  unfold En at *; tauto

theorem En_uniq {n m : ℕ} (src dst : Fin m → Fin n)
    (hu : ∀ e f : Fin m, (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    {e f : Fin m} {x y : Fin n} (he : En src dst e x y) (hf : En src dst f x y) : e = f := by
  apply hu
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left; exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  · right; exact ⟨h1.trans h4.symm, h2.trans h3.symm⟩
  · right; exact ⟨h1.trans h4.symm, h2.trans h3.symm⟩
  · left; exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩

theorem En_pair {n m : ℕ} {src dst : Fin m → Fin n} {e : Fin m} {x y x' y' : Fin n}
    (h : En src dst e x y) (h' : En src dst e x' y') : (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  unfold En at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left; exact ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · right; exact ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · right; exact ⟨h2.symm.trans h4, h1.symm.trans h3⟩
  · left; exact ⟨h2.symm.trans h4, h1.symm.trans h3⟩

theorem En_mem {n m : ℕ} {src dst : Fin m → Fin n} {e : Fin m} {p q x w : Fin n}
    (h : En src dst e p q) (h' : En src dst e x w) : x = p ∨ x = q := by
  rcases En_pair h h' with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Or.inl h1.symm
  · exact Or.inr h2.symm

theorem En_neq {n m : ℕ} {src dst : Fin m → Fin n} {e f : Fin m} {x y x' y' : Fin n}
    (h : En src dst e x y) (h' : En src dst f x' y')
    (hn : ¬ ((x = x' ∧ y = y') ∨ (x = y' ∧ y = x'))) : e ≠ f := by
  rintro rfl; exact hn (En_pair h h')

theorem nd3 (x : ℤ) (h : x ≠ 0) (h2 : x * x ≤ 8) : ¬ (3 : ℤ) ∣ x := by
  rintro ⟨k, rfl⟩
  have hk : k ≠ 0 := by rintro rfl; simp at h
  have : 1 ≤ k * k := by rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
  nlinarith

theorem sq14 (x : ℤ) (h : x ≠ 0) (h2 : x * x ≤ 8) : x * x = 1 ∨ x * x = 4 := by
  have h3 : -2 ≤ x := by nlinarith
  have h4 : x ≤ 2 := by nlinarith
  interval_cases x <;> simp_all

theorem step {n m : ℕ} (src dst : Fin m → Fin n)
    (hu : ∀ e f : Fin m, (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (hl : ∀ e : Fin m, src e ≠ dst e) (z : Fin m → ℤ)
    (hdiv : ∀ v : Fin n, (3 : ℤ) ∣
      (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
        (if src e = v then z e else (0 : ℤ)) - (if dst e = v then z e else (0 : ℤ))))
    (hnd : ∀ e : Fin m, z e ≠ 0 → ¬ (3 : ℤ) ∣ z e)
    (e : Fin m) (x y : Fin n) (he : z e ≠ 0) (hxy : En src dst e x y) :
    ∃ (f : Fin m) (w : Fin n), f ≠ e ∧ z f ≠ 0 ∧ En src dst f x w ∧ w ≠ y := by
  by_contra hno
  push Not at hno
  have hT : ∀ f : Fin m, f ≠ e →
      ((if src f = x then z f else (0 : ℤ)) - (if dst f = x then z f else (0 : ℤ))) = 0 := by
    intro f hfe
    by_cases hz : z f = 0
    · simp [hz]
    · have h1 : src f ≠ x := by
        intro h1
        have hw := hno f (dst f) hfe hz (Or.inl ⟨h1, rfl⟩)
        exact hfe (En_uniq src dst hu (Or.inl ⟨h1, hw⟩) hxy)
      have h2 : dst f ≠ x := by
        intro h2
        have hw := hno f (src f) hfe hz (Or.inr ⟨rfl, h2⟩)
        exact hfe (En_uniq src dst hu (Or.inr ⟨hw, h2⟩) hxy)
      simp [h1, h2]
  have hs := hdiv x
  rw [Finset.sum_eq_single e (fun f _ hf => hT f hf) (fun h => absurd (Finset.mem_univ e) h)] at hs
  have hne := En_ne src dst hl hxy
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : dst e ≠ x := by rw [h2]; exact Ne.symm hne
    simp [h1, h3] at hs
    exact hnd e he hs
  · have h3 : src e ≠ x := by rw [h1]; exact Ne.symm hne
    simp [h2, h3] at hs
    exact hnd e he hs

theorem lsum {m : ℕ} (g : Fin m → ℤ) (hg : ∀ e, 0 ≤ g e) (L : List (Fin m)) (hL : L.Nodup) :
    (L.map g).sum ≤ (Finset.univ : Finset (Fin m)).sum g := by
  rw [← List.sum_toFinset _ hL]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hg e)

theorem leq {m : ℕ} (g : Fin m → ℤ) (L : List (Fin m)) (hL : L.Nodup)
    (hsupp : ∀ e, g e ≠ 0 → e ∈ L) :
    (Finset.univ : Finset (Fin m)).sum g = (L.map g).sum := by
  rw [← List.sum_toFinset _ hL]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  by_contra h
  exact he (List.mem_toFinset.mpr (hsupp e h))

theorem par {m : ℕ} (z : Fin m → ℤ)
    (hodd : ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e))) :
    ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * z e)) := by
  intro h
  apply hodd
  have hd : (2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * z e) -
      (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun e _ => ?_)
    have := Int.even_mul_succ_self (z e - 1)
    rw [even_iff_two_dvd] at this
    have h2 : (z e - 1) * (z e - 1 + 1) = z e * z e - z e := by ring
    rw [h2] at this; exact this
  have := dvd_sub h hd
  simpa using this

theorem cyc4 {n m : ℕ} (src dst : Fin m → Fin n) (hc : NC src dst 3) (x0 x1 x2 x3 : Fin n)
   (d01 : x0 ≠ x1) (d02 : x0 ≠ x2) (d03 : x0 ≠ x3) (d12 : x1 ≠ x2) (d13 : x1 ≠ x3) (d23 : x2 ≠ x3)
   (A0 : Ad src dst x0 x1) (A1 : Ad src dst x1 x2) (A2 : Ad src dst x2 x3) (A3 : Ad src dst x3 x0) : False := by
  apply hc ![x0, x1, x2, x3]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    · exact A0
    · exact A1
    · exact A2
    · exact A3

theorem cyc5 {n m : ℕ} (src dst : Fin m → Fin n) (hc : NC src dst 4) (x0 x1 x2 x3 x4 : Fin n)
   (d01 : x0 ≠ x1) (d02 : x0 ≠ x2) (d03 : x0 ≠ x3) (d04 : x0 ≠ x4) (d12 : x1 ≠ x2) (d13 : x1 ≠ x3) (d14 : x1 ≠ x4) (d23 : x2 ≠ x3) (d24 : x2 ≠ x4) (d34 : x3 ≠ x4)
   (A0 : Ad src dst x0 x1) (A1 : Ad src dst x1 x2) (A2 : Ad src dst x2 x3) (A3 : Ad src dst x3 x4) (A4 : Ad src dst x4 x0) : False := by
  apply hc ![x0, x1, x2, x3, x4]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    · exact A0
    · exact A1
    · exact A2
    · exact A3
    · exact A4

theorem Ad_of {n m : ℕ} {src dst : Fin m → Fin n} {e : Fin m} {x y x' y' : Fin n}
    (h : En src dst e x y) (hx : x = x') (hy : y = y') : Ad src dst x' y' := ⟨e, hx ▸ hy ▸ h⟩

theorem chord6 {n m : ℕ} (src dst : Fin m → Fin n) (hl : ∀ e : Fin m, src e ≠ dst e)
    (hu : ∀ e f : Fin m, (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (hc2 : NC src dst 2) (hc3 : NC src dst 3) (c0 c1 c2 c3 c4 c5 : Fin n)
   (d01 : c0 ≠ c1) (d02 : c0 ≠ c2) (d03 : c0 ≠ c3) (d04 : c0 ≠ c4) (d05 : c0 ≠ c5) (d12 : c1 ≠ c2) (d13 : c1 ≠ c3) (d14 : c1 ≠ c4) (d15 : c1 ≠ c5) (d23 : c2 ≠ c3) (d24 : c2 ≠ c4) (d25 : c2 ≠ c5) (d34 : c3 ≠ c4) (d35 : c3 ≠ c5) (d45 : c4 ≠ c5)
    (f0 f1 f2 f3 f4 f5 g : Fin m) (E0 : En src dst f0 c0 c1) (E1 : En src dst f1 c1 c2) (E2 : En src dst f2 c2 c3) (E3 : En src dst f3 c3 c4) (E4 : En src dst f4 c4 c5) (E5 : En src dst f5 c5 c0)
    (y : Fin n) (hg : En src dst g c0 y) (hy : y = c0 ∨ y = c1 ∨ y = c2 ∨ y = c3 ∨ y = c4 ∨ y = c5)
    (hg0 : g ≠ f0) (hg5 : g ≠ f5) : False := by
  rcases hy with h | h | h | h | h | h <;> rw [h] at hg
  · exact En_ne src dst hl hg rfl
  · exact hg0 (En_uniq src dst hu hg E0)
  · exact cyc3 src dst hc2 c0 c1 c2 d01 d02 d12 ⟨f0, E0⟩ ⟨f1, E1⟩ ⟨g, En_symm hg⟩
  · exact cyc4 src dst hc3 c0 c1 c2 c3 d01 d02 d03 d12 d13 d23 ⟨f0, E0⟩ ⟨f1, E1⟩ ⟨f2, E2⟩ ⟨g, En_symm hg⟩
  · exact cyc3 src dst hc2 c0 c4 c5 d04 d05 d45 ⟨g, hg⟩ ⟨f4, E4⟩ ⟨f5, E5⟩
  · exact hg5 (En_uniq src dst hu hg (En_symm E5))

set_option maxHeartbeats 4000000 in
theorem core {n m : ℕ} (src dst : Fin m → Fin n) (hl : ∀ e : Fin m, src e ≠ dst e)
    (hu : ∀ e f : Fin m, (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (hc2 : NC src dst 2) (hc3 : NC src dst 3) (hc4 : NC src dst 4) (hc6 : NC src dst 6)
    (z : Fin m → ℤ)
    (hdiv : ∀ v : Fin n, (3 : ℤ) ∣
      (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
        (if src e = v then z e else (0 : ℤ)) - (if dst e = v then z e else (0 : ℤ))))
    (hodd : ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e))) :
    (9 : ℤ) ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * z e) := by
  by_contra hW
  have hW8 : (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * z e) ≤ 8 := by omega
  have hsq : ∀ e : Fin m, z e * z e ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * z e) :=
    fun e => Finset.single_le_sum (f := fun e => z e * z e) (fun i _ => mul_self_nonneg (z i)) (Finset.mem_univ e)
  have hnd : ∀ e : Fin m, z e ≠ 0 → ¬ (3 : ℤ) ∣ z e := fun e he => nd3 _ he (by linarith [hsq e])
  have h14 : ∀ e : Fin m, z e ≠ 0 → z e * z e = 1 ∨ z e * z e = 4 := fun e he => sq14 _ he (by linarith [hsq e])
  have hpar := par z hodd
  have hW7 : (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * z e) ≤ 7 := by omega
  have cnt8 : ∀ L : List (Fin m), L.Nodup → L.length = 8 → (∀ e ∈ L, z e ≠ 0) → False := by
    intro L hL hlen hz
    have h1 := lsum (fun e => z e * z e) (fun e => mul_self_nonneg (z e)) L hL
    have h2 : (L.map (fun _ => (1 : ℤ))).sum ≤ (L.map (fun e => z e * z e)).sum := by
      apply List.sum_le_sum
      intro e he
      rcases h14 e (hz e he) with h | h <;> simp only [h] <;> norm_num
    simp only [List.map_const', List.sum_replicate, hlen] at h2
    norm_num at h2
    linarith
  obtain ⟨e1, he1⟩ : ∃ e : Fin m, z e ≠ 0 := by
    by_contra h
    push Not at h
    apply hodd
    simp [h]
  have E1 : En src dst e1 (src e1) (dst e1) := Or.inl ⟨rfl, rfl⟩
  generalize src e1 = v at E1
  generalize dst e1 = a at E1
  obtain ⟨e2, b, n21, he2, E2, hba⟩ := step src dst hu hl z hdiv hnd e1 v a he1 E1
  obtain ⟨e3, a1, n31, he3, E3, ha1v⟩ := step src dst hu hl z hdiv hnd e1 a v he1 (En_symm E1)
  obtain ⟨e4, b1, n42, he4, E4, hb1v⟩ := step src dst hu hl z hdiv hnd e2 b v he2 (En_symm E2)
  obtain ⟨e5, a2, n53, he5, E5, ha2a⟩ := step src dst hu hl z hdiv hnd e3 a1 a he3 (En_symm E3)
  obtain ⟨e6, b2, n64, he6, E6, hb2b⟩ := step src dst hu hl z hdiv hnd e4 b1 b he4 (En_symm E4)
  have d_v_a : v ≠ a := En_ne src dst hl E1
  have d_v_b : v ≠ b := En_ne src dst hl E2
  have d_a_b : a ≠ b := Ne.symm hba
  have d_a_a1 : a ≠ a1 := En_ne src dst hl E3
  have d_a1_v : a1 ≠ v := ha1v
  have d_a1_b : a1 ≠ b := fun h => cyc3 src dst hc2 v a b d_v_a d_v_b d_a_b (Ad_of E1 rfl rfl) (Ad_of E3 rfl h) (Ad_of (En_symm E2) rfl rfl)
  have d_b_b1 : b ≠ b1 := En_ne src dst hl E4
  have d_b1_v : b1 ≠ v := hb1v
  have d_b1_a : b1 ≠ a := fun h => cyc3 src dst hc2 v b a d_v_b d_v_a (Ne.symm d_a_b) (Ad_of E2 rfl rfl) (Ad_of E4 rfl h) (Ad_of (En_symm E1) rfl rfl)
  have d_a1_b1 : a1 ≠ b1 := fun h => cyc4 src dst hc3 v a a1 b d_v_a (Ne.symm d_a1_v) d_v_b d_a_a1 d_a_b d_a1_b (Ad_of E1 rfl rfl) (Ad_of E3 rfl rfl) (Ad_of (En_symm E4) h.symm rfl) (Ad_of (En_symm E2) rfl rfl)
  have d_a1_a2 : a1 ≠ a2 := En_ne src dst hl E5
  have d_a2_a : a2 ≠ a := ha2a
  have d_a2_v : a2 ≠ v := fun h => cyc3 src dst hc2 v a a1 d_v_a (Ne.symm d_a1_v) d_a_a1 (Ad_of E1 rfl rfl) (Ad_of E3 rfl rfl) (Ad_of E5 rfl h)
  have d_a2_b : a2 ≠ b := fun h => cyc4 src dst hc3 v a a1 b d_v_a (Ne.symm d_a1_v) d_v_b d_a_a1 d_a_b d_a1_b (Ad_of E1 rfl rfl) (Ad_of E3 rfl rfl) (Ad_of E5 rfl h) (Ad_of (En_symm E2) rfl rfl)
  have d_a2_b1 : a2 ≠ b1 := fun h => cyc5 src dst hc4 v a a1 b1 b d_v_a (Ne.symm d_a1_v) (Ne.symm d_b1_v) d_v_b d_a_a1 (Ne.symm d_b1_a) d_a_b d_a1_b1 d_a1_b (Ne.symm d_b_b1) (Ad_of E1 rfl rfl) (Ad_of E3 rfl rfl) (Ad_of E5 rfl h) (Ad_of (En_symm E4) rfl rfl) (Ad_of (En_symm E2) rfl rfl)
  have d_b1_b2 : b1 ≠ b2 := En_ne src dst hl E6
  have d_b2_b : b2 ≠ b := hb2b
  have d_b2_v : b2 ≠ v := fun h => cyc3 src dst hc2 v b b1 d_v_b (Ne.symm d_b1_v) d_b_b1 (Ad_of E2 rfl rfl) (Ad_of E4 rfl rfl) (Ad_of E6 rfl h)
  have d_b2_a : b2 ≠ a := fun h => cyc4 src dst hc3 v b b1 a d_v_b (Ne.symm d_b1_v) d_v_a d_b_b1 (Ne.symm d_a_b) d_b1_a (Ad_of E2 rfl rfl) (Ad_of E4 rfl rfl) (Ad_of E6 rfl h) (Ad_of (En_symm E1) rfl rfl)
  have d_b2_a1 : b2 ≠ a1 := fun h => cyc5 src dst hc4 v b b1 a1 a d_v_b (Ne.symm d_b1_v) (Ne.symm d_a1_v) d_v_a d_b_b1 (Ne.symm d_a1_b) (Ne.symm d_a_b) (Ne.symm d_a1_b1) d_b1_a (Ne.symm d_a_a1) (Ad_of E2 rfl rfl) (Ad_of E4 rfl rfl) (Ad_of E6 rfl h) (Ad_of (En_symm E3) rfl rfl) (Ad_of (En_symm E1) rfl rfl)
  by_cases hab2 : a2 = b2
  · subst hab2
    have n12 : e1 ≠ e2 := En_neq E1 E2 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_a_b h2, d_v_b h1])
    have n13 : e1 ≠ e3 := En_neq E1 E3 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_v_a h1, (Ne.symm d_a1_v) h1])
    have n14 : e1 ≠ e4 := En_neq E1 E4 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_v_b h1, (Ne.symm d_b1_v) h1])
    have n15 : e1 ≠ e5 := En_neq E1 E5 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_a1_v) h1, (Ne.symm d_a2_v) h1])
    have n16 : e1 ≠ e6 := En_neq E1 E6 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_b1_v) h1, (Ne.symm d_b2_v) h1])
    have n23 : e2 ≠ e3 := En_neq E2 E3 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_v_a h1, (Ne.symm d_a1_v) h1])
    have n24 : e2 ≠ e4 := En_neq E2 E4 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_v_b h1, (Ne.symm d_b1_v) h1])
    have n25 : e2 ≠ e5 := En_neq E2 E5 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_a1_v) h1, (Ne.symm d_a2_v) h1])
    have n26 : e2 ≠ e6 := En_neq E2 E6 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_b1_v) h1, (Ne.symm d_b2_v) h1])
    have n34 : e3 ≠ e4 := En_neq E3 E4 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_a_b h1, (Ne.symm d_b1_a) h1])
    have n35 : e3 ≠ e5 := En_neq E3 E5 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_a_a1 h1, (Ne.symm d_a2_a) h1])
    have n36 : e3 ≠ e6 := En_neq E3 E6 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_b1_a) h1, (Ne.symm d_b2_a) h1])
    have n45 : e4 ≠ e5 := En_neq E4 E5 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_a1_b) h1, (Ne.symm d_a2_b) h1])
    have n46 : e4 ≠ e6 := En_neq E4 E6 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_b_b1 h1, (Ne.symm d_b2_b) h1])
    have n56 : e5 ≠ e6 := En_neq E5 E6 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_a1_b1 h1, (Ne.symm d_b2_a1) h1])
    have hW6 := lsum (fun e => z e * z e) (fun e => mul_self_nonneg (z e)) [e1, e2, e3, e4, e5, e6] (by simp [n12, n13, n14, n15, n16, n23, n24, n25, n26, n34, n35, n36, n45, n46, n56])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hW6
    obtain ⟨e7, he7, n71, n72, n73, n74, n75, n76⟩ : ∃ f : Fin m, z f ≠ 0 ∧ f ≠ e1 ∧ f ≠ e2 ∧ f ≠ e3 ∧ f ≠ e4 ∧ f ≠ e5 ∧ f ≠ e6 := by
      by_contra h7
      push Not at h7
      have heq := leq (fun e => z e * z e) [e1, e2, e3, e4, e5, e6] (by simp [n12, n13, n14, n15, n16, n23, n24, n25, n26, n34, n35, n36, n45, n46, n56]) (by
        intro e he
        have hz : z e ≠ 0 := fun h => he (by simp [h])
        by_contra hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
        exact hm.2.2.2.2.2 (h7 e hz hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1))
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at heq
      have q1 := h14 e1 he1
      have q2 := h14 e2 he2
      have q3 := h14 e3 he3
      have q4 := h14 e4 he4
      have q5 := h14 e5 he5
      have q6 := h14 e6 he6
      revert hpar hW7 heq q1 q2 q3 q4 q5 q6
      generalize (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * z e) = W
      generalize z e1 * z e1 = q1
      generalize z e2 * z e2 = q2
      generalize z e3 * z e3 = q3
      generalize z e4 * z e4 = q4
      generalize z e5 * z e5 = q5
      generalize z e6 * z e6 = q6
      intros
      omega
    have E7 : En src dst e7 (src e7) (dst e7) := Or.inl ⟨rfl, rfl⟩
    generalize src e7 = x at E7
    generalize dst e7 = y at E7
    have hx : x = v ∨ x = a ∨ x = a1 ∨ x = a2 ∨ x = b1 ∨ x = b := by
      obtain ⟨f, w, nf7, hf, Ef, _⟩ := step src dst hu hl z hdiv hnd e7 x y he7 (E7)
      have hin : f = e1 ∨ f = e2 ∨ f = e3 ∨ f = e4 ∨ f = e5 ∨ f = e6 := by
        by_contra hn
        simp only [not_or] at hn
        exact cnt8 [e1, e2, e3, e4, e5, e6, e7, f] (by simp [n12, n13, n14, n15, n16, n23, n24, n25, n26, n34, n35, n36, n45, n46, n56, n71, n72, n73, n74, n75, n76, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2, nf7, Ne.symm n71, Ne.symm n72, Ne.symm n73, Ne.symm n74, Ne.symm n75, Ne.symm n76, Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2.1, Ne.symm hn.2.2.2.1, Ne.symm hn.2.2.2.2.1, Ne.symm hn.2.2.2.2.2, Ne.symm nf7]) rfl (by
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      rcases hin with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases En_mem E1 Ef with h | h <;> tauto
      · rcases En_mem E2 Ef with h | h <;> tauto
      · rcases En_mem E3 Ef with h | h <;> tauto
      · rcases En_mem E4 Ef with h | h <;> tauto
      · rcases En_mem E5 Ef with h | h <;> tauto
      · rcases En_mem E6 Ef with h | h <;> tauto
    have hy : y = v ∨ y = a ∨ y = a1 ∨ y = a2 ∨ y = b1 ∨ y = b := by
      obtain ⟨f, w, nf7, hf, Ef, _⟩ := step src dst hu hl z hdiv hnd e7 y x he7 (En_symm E7)
      have hin : f = e1 ∨ f = e2 ∨ f = e3 ∨ f = e4 ∨ f = e5 ∨ f = e6 := by
        by_contra hn
        simp only [not_or] at hn
        exact cnt8 [e1, e2, e3, e4, e5, e6, e7, f] (by simp [n12, n13, n14, n15, n16, n23, n24, n25, n26, n34, n35, n36, n45, n46, n56, n71, n72, n73, n74, n75, n76, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2, nf7, Ne.symm n71, Ne.symm n72, Ne.symm n73, Ne.symm n74, Ne.symm n75, Ne.symm n76, Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2.1, Ne.symm hn.2.2.2.1, Ne.symm hn.2.2.2.2.1, Ne.symm hn.2.2.2.2.2, Ne.symm nf7]) rfl (by
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      rcases hin with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases En_mem E1 Ef with h | h <;> tauto
      · rcases En_mem E2 Ef with h | h <;> tauto
      · rcases En_mem E3 Ef with h | h <;> tauto
      · rcases En_mem E4 Ef with h | h <;> tauto
      · rcases En_mem E5 Ef with h | h <;> tauto
      · rcases En_mem E6 Ef with h | h <;> tauto
    rcases hx with hx | hx | hx | hx | hx | hx
    · rw [hx] at E7
      exact chord6 src dst hl hu hc2 hc3 v a a1 a2 b1 b d_v_a (Ne.symm d_a1_v) (Ne.symm d_a2_v) (Ne.symm d_b1_v) d_v_b d_a_a1 (Ne.symm d_a2_a) (Ne.symm d_b1_a) d_a_b d_a1_a2 d_a1_b1 d_a1_b d_a2_b1 d_a2_b (Ne.symm d_b_b1) e1 e3 e5 e6 e4 e2 e7 E1 E3 E5 (En_symm E6) (En_symm E4) (En_symm E2) y E7 (by rcases hy with h | h | h | h | h | h <;> simp only [h] <;> tauto) n71 n72
    · rw [hx] at E7
      exact chord6 src dst hl hu hc2 hc3 a a1 a2 b1 b v d_a_a1 (Ne.symm d_a2_a) (Ne.symm d_b1_a) d_a_b (Ne.symm d_v_a) d_a1_a2 d_a1_b1 d_a1_b d_a1_v d_a2_b1 d_a2_b d_a2_v (Ne.symm d_b_b1) d_b1_v (Ne.symm d_v_b) e3 e5 e6 e4 e2 e1 e7 E3 E5 (En_symm E6) (En_symm E4) (En_symm E2) E1 y E7 (by rcases hy with h | h | h | h | h | h <;> simp only [h] <;> tauto) n73 n71
    · rw [hx] at E7
      exact chord6 src dst hl hu hc2 hc3 a1 a2 b1 b v a d_a1_a2 d_a1_b1 d_a1_b d_a1_v (Ne.symm d_a_a1) d_a2_b1 d_a2_b d_a2_v d_a2_a (Ne.symm d_b_b1) d_b1_v d_b1_a (Ne.symm d_v_b) (Ne.symm d_a_b) d_v_a e5 e6 e4 e2 e1 e3 e7 E5 (En_symm E6) (En_symm E4) (En_symm E2) E1 E3 y E7 (by rcases hy with h | h | h | h | h | h <;> simp only [h] <;> tauto) n75 n73
    · rw [hx] at E7
      exact chord6 src dst hl hu hc2 hc3 a2 b1 b v a a1 d_a2_b1 d_a2_b d_a2_v d_a2_a (Ne.symm d_a1_a2) (Ne.symm d_b_b1) d_b1_v d_b1_a (Ne.symm d_a1_b1) (Ne.symm d_v_b) (Ne.symm d_a_b) (Ne.symm d_a1_b) d_v_a (Ne.symm d_a1_v) d_a_a1 e6 e4 e2 e1 e3 e5 e7 (En_symm E6) (En_symm E4) (En_symm E2) E1 E3 E5 y E7 (by rcases hy with h | h | h | h | h | h <;> simp only [h] <;> tauto) n76 n75
    · rw [hx] at E7
      exact chord6 src dst hl hu hc2 hc3 b1 b v a a1 a2 (Ne.symm d_b_b1) d_b1_v d_b1_a (Ne.symm d_a1_b1) (Ne.symm d_a2_b1) (Ne.symm d_v_b) (Ne.symm d_a_b) (Ne.symm d_a1_b) (Ne.symm d_a2_b) d_v_a (Ne.symm d_a1_v) (Ne.symm d_a2_v) d_a_a1 (Ne.symm d_a2_a) d_a1_a2 e4 e2 e1 e3 e5 e6 e7 (En_symm E4) (En_symm E2) E1 E3 E5 (En_symm E6) y E7 (by rcases hy with h | h | h | h | h | h <;> simp only [h] <;> tauto) n74 n76
    · rw [hx] at E7
      exact chord6 src dst hl hu hc2 hc3 b v a a1 a2 b1 (Ne.symm d_v_b) (Ne.symm d_a_b) (Ne.symm d_a1_b) (Ne.symm d_a2_b) d_b_b1 d_v_a (Ne.symm d_a1_v) (Ne.symm d_a2_v) (Ne.symm d_b1_v) d_a_a1 (Ne.symm d_a2_a) (Ne.symm d_b1_a) d_a1_a2 d_a1_b1 d_a2_b1 e2 e1 e3 e5 e6 e4 e7 (En_symm E2) E1 E3 E5 (En_symm E6) (En_symm E4) y E7 (by rcases hy with h | h | h | h | h | h <;> simp only [h] <;> tauto) n72 n74
  · have d_a2_b2 : a2 ≠ b2 := hab2
    have n12 : e1 ≠ e2 := En_neq E1 E2 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_a_b h2, d_v_b h1])
    have n13 : e1 ≠ e3 := En_neq E1 E3 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_v_a h1, (Ne.symm d_a1_v) h1])
    have n14 : e1 ≠ e4 := En_neq E1 E4 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_v_b h1, (Ne.symm d_b1_v) h1])
    have n15 : e1 ≠ e5 := En_neq E1 E5 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_a1_v) h1, (Ne.symm d_a2_v) h1])
    have n16 : e1 ≠ e6 := En_neq E1 E6 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_b1_v) h1, (Ne.symm d_b2_v) h1])
    have n23 : e2 ≠ e3 := En_neq E2 E3 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_v_a h1, (Ne.symm d_a1_v) h1])
    have n24 : e2 ≠ e4 := En_neq E2 E4 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_v_b h1, (Ne.symm d_b1_v) h1])
    have n25 : e2 ≠ e5 := En_neq E2 E5 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_a1_v) h1, (Ne.symm d_a2_v) h1])
    have n26 : e2 ≠ e6 := En_neq E2 E6 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_b1_v) h1, (Ne.symm d_b2_v) h1])
    have n34 : e3 ≠ e4 := En_neq E3 E4 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_a_b h1, (Ne.symm d_b1_a) h1])
    have n35 : e3 ≠ e5 := En_neq E3 E5 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_a_a1 h1, (Ne.symm d_a2_a) h1])
    have n36 : e3 ≠ e6 := En_neq E3 E6 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_b1_a) h1, (Ne.symm d_b2_a) h1])
    have n45 : e4 ≠ e5 := En_neq E4 E5 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_a1_b) h1, (Ne.symm d_a2_b) h1])
    have n46 : e4 ≠ e6 := En_neq E4 E6 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_b_b1 h1, (Ne.symm d_b2_b) h1])
    have n56 : e5 ≠ e6 := En_neq E5 E6 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_a1_b1 h1, (Ne.symm d_b2_a1) h1])
    obtain ⟨e8, a3, n85, he8, E8, ha3⟩ := step src dst hu hl z hdiv hnd e5 a2 a1 he5 (En_symm E5)
    obtain ⟨e9, b3, n96, he9, E9, hb3⟩ := step src dst hu hl z hdiv hnd e6 b2 b1 he6 (En_symm E6)
    have d_a3_a1 : a3 ≠ a1 := ha3
    have d_b3_b1 : b3 ≠ b1 := hb3
    have n81 : e8 ≠ e1 := En_neq E8 E1 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_a2_v h1, d_a2_a h1])
    have n82 : e8 ≠ e2 := En_neq E8 E2 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_a2_v h1, d_a2_b h1])
    have n83 : e8 ≠ e3 := En_neq E8 E3 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_a2_a h1, (Ne.symm d_a1_a2) h1])
    have n84 : e8 ≠ e4 := En_neq E8 E4 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_a2_b h1, d_a2_b1 h1])
    have n85 : e8 ≠ e5 := En_neq E8 E5 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_a1_a2) h1, d_a3_a1 h2])
    have n86 : e8 ≠ e6 := En_neq E8 E6 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_a2_b1 h1, d_a2_b2 h1])
    have n91 : e9 ≠ e1 := En_neq E9 E1 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_b2_v h1, d_b2_a h1])
    have n92 : e9 ≠ e2 := En_neq E9 E2 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_b2_v h1, d_b2_b h1])
    have n93 : e9 ≠ e3 := En_neq E9 E3 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_b2_a h1, d_b2_a1 h1])
    have n94 : e9 ≠ e4 := En_neq E9 E4 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_b2_b h1, (Ne.symm d_b1_b2) h1])
    have n95 : e9 ≠ e5 := En_neq E9 E5 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [d_b2_a1 h1, (Ne.symm d_a2_b2) h1])
    have n96 : e9 ≠ e6 := En_neq E9 E6 (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [(Ne.symm d_b1_b2) h1, d_b3_b1 h2])
    by_cases h89 : e8 = e9
    · rw [h89] at E8
      rcases En_pair E8 E9 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact d_a2_b2 h1
      · exact cyc7 src dst hc6 v a a1 a2 b2 b1 b d_v_a (Ne.symm d_a1_v) (Ne.symm d_a2_v) (Ne.symm d_b2_v) (Ne.symm d_b1_v) d_v_b d_a_a1 (Ne.symm d_a2_a) (Ne.symm d_b2_a) (Ne.symm d_b1_a) d_a_b d_a1_a2 (Ne.symm d_b2_a1) d_a1_b1 d_a1_b d_a2_b2 d_a2_b1 d_a2_b (Ne.symm d_b1_b2) d_b2_b (Ne.symm d_b_b1) (Ad_of E1 rfl rfl) (Ad_of E3 rfl rfl) (Ad_of E5 rfl rfl) (Ad_of E8 rfl h2) (Ad_of (En_symm E6) rfl rfl) (Ad_of (En_symm E4) rfl rfl) (Ad_of (En_symm E2) rfl rfl)
    · exact cnt8 [e1, e2, e3, e4, e5, e6, e8, e9] (by simp [n12, n13, n14, n15, n16, n23, n24, n25, n26, n34, n35, n36, n45, n46, n56, n81, n82, n83, n84, n85, n86, n91, n92, n93, n94, n95, n96, h89, Ne.symm n81, Ne.symm n82, Ne.symm n83, Ne.symm n84, Ne.symm n85, Ne.symm n86, Ne.symm n91, Ne.symm n92, Ne.symm n93, Ne.symm n94, Ne.symm n95, Ne.symm n96]) rfl (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)



theorem part1 (n m : ℕ) (src dst : Fin m → Fin n) (z : Fin m → ℤ)
    (hdiv : ∀ v : Fin n, (3 : ℤ) ∣
      (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
        (if src e = v then z e else (0 : ℤ)) - (if dst e = v then z e else (0 : ℤ))))
    (hodd : ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e)))
    (c : Fin n → ℤ) (s : Fin m → ℤ)
    (hs : ∀ e : Fin m, s e = (1 : ℤ) ∨ s e = (-1 : ℤ))
    (hsc : ∀ e : Fin m, (3 : ℤ) ∣ (s e - (c (src e) - c (dst e)))) :
    (3 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * s e) ∧
    ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * s e)) ∧
    (∀ t : ℕ, (9 : ℤ) ^ t ≤ ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * s e)) ^ (2 * t)) := by
  have key : (Finset.univ : Finset (Fin n)).sum (fun v => c v *
      (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
        (if src e = v then z e else (0 : ℤ)) - (if dst e = v then z e else (0 : ℤ)))) =
      (Finset.univ : Finset (Fin m)).sum (fun e => z e * (c (src e) - c (dst e))) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp [mul_sub, Finset.sum_sub_distrib, mul_ite]
    ring
  have h3a : (3 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e => z e * (c (src e) - c (dst e))) := by
    rw [← key]
    exact Finset.dvd_sum (fun v _ => Dvd.dvd.mul_left (hdiv v) _)
  have h3b : (3 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e => z e * s e) -
      (Finset.univ : Finset (Fin m)).sum (fun e => z e * (c (src e) - c (dst e))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun e _ => by rw [← mul_sub]; exact Dvd.dvd.mul_left (hsc e) _)
  have h3 : (3 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e => z e * s e) := by
    have := dvd_add h3b h3a
    simpa using this
  have h2 : ¬ (2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e => z e * s e) := by
    intro h
    apply hodd
    have hd : (2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e => z e * s e) -
        (Finset.univ : Finset (Fin m)).sum (fun e => z e) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum (fun e _ => ?_)
      rcases hs e with h | h <;> rw [h]
      · simp
      · exact ⟨-z e, by ring⟩
    have := dvd_sub h hd
    simpa using this
  refine ⟨h3, h2, fun t => ?_⟩
  set d := (Finset.univ : Finset (Fin m)).sum (fun e => z e * s e) with hd
  have hd0 : d ≠ 0 := by
    rintro h0; exact h2 (h0 ▸ dvd_zero 2)
  obtain ⟨k, hk⟩ := h3
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hd0 hk
  have h9 : (9 : ℤ) ≤ d ^ 2 := by
    have : 1 ≤ k * k := by rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith
    rw [hk]; nlinarith
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) h9 t

theorem part3 : (let src4 (e : Fin 4) : Fin 4 :=
    if e.val = 0 then (0 : Fin 4)
    else if e.val = 1 then (2 : Fin 4)
    else if e.val = 2 then (2 : Fin 4)
    else (0 : Fin 4)
  let dst4 (e : Fin 4) : Fin 4 :=
    if e.val = 0 then (1 : Fin 4)
    else if e.val = 1 then (1 : Fin 4)
    else if e.val = 2 then (3 : Fin 4)
    else (3 : Fin 4)
  let z4 (e : Fin 4) : ℤ :=
    if e.val = 0 then (2 : ℤ)
    else if e.val = 1 then (1 : ℤ)
    else if e.val = 2 then (-1 : ℤ)
    else (1 : ℤ)
  (∀ v : Fin 4, (3 : ℤ) ∣
    (Finset.univ : Finset (Fin 4)).sum (fun e : Fin 4 =>
      (if src4 e = v then z4 e else (0 : ℤ)) - (if dst4 e = v then z4 e else (0 : ℤ)))) ∧
  ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin 4)).sum (fun e : Fin 4 => z4 e)) ∧
  (Finset.univ : Finset (Fin 4)).sum (fun e : Fin 4 => z4 e * z4 e) = (7 : ℤ)) := by
  intro src4 dst4 z4
  refine ⟨?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp [Fin.sum_univ_four, src4, dst4, z4]
  · simp [Fin.sum_univ_four, z4]
  · simp [Fin.sum_univ_four, z4]



theorem flip0 (m : ℕ) (e f : Fin m) (hef : e ≠ f) :
    (Finset.univ : Finset (Fin m → Bool)).sum (fun s : Fin m → Bool =>
      (if s e then (1 : ℚ) else (-1 : ℚ)) * (if s f then (1 : ℚ) else (-1 : ℚ))) = 0 := by
  set g : (Fin m → Bool) → ℚ := fun s =>
    (if s e then (1 : ℚ) else (-1 : ℚ)) * (if s f then (1 : ℚ) else (-1 : ℚ)) with hg
  have hinv : Function.Involutive (fun s : Fin m → Bool => Function.update s e (!(s e))) := by
    intro s
    funext x
    by_cases hx : x = e
    · subst hx; simp
    · simp [Function.update, hx]
  have hS := Equiv.sum_comp (Function.Involutive.toPerm _ hinv) g
  have hneg : ∀ s : Fin m → Bool, g ((Function.Involutive.toPerm _ hinv) s) = - g s := by
    intro s
    simp only [hg, Function.Involutive.coe_toPerm, Function.update_self,
      Function.update_of_ne (Ne.symm hef)]
    cases s e <;> cases s f <;> simp
  simp only [hneg, Finset.sum_neg_distrib] at hS
  linarith

theorem orth (m : ℕ) (a : Fin m → ℚ) :
    (Finset.univ : Finset (Fin m → Bool)).sum (fun s : Fin m → Bool =>
      ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m => a e * (if s e then (1 : ℚ) else (-1 : ℚ)))) ^ (2 : ℕ)) =
    (2 : ℚ) ^ m * (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => a e * a e) := by
  have h1 : ∀ s : Fin m → Bool,
      ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m => a e * (if s e then (1 : ℚ) else (-1 : ℚ)))) ^ (2 : ℕ) =
      (Finset.univ : Finset (Fin m)).sum (fun e => (Finset.univ : Finset (Fin m)).sum (fun f =>
        a e * a f * ((if s e then (1 : ℚ) else (-1 : ℚ)) * (if s f then (1 : ℚ) else (-1 : ℚ))))) := by
    intro s
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => by ring))
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e : Fin m, (Finset.univ : Finset (Fin m → Bool)).sum (fun s =>
      (Finset.univ : Finset (Fin m)).sum (fun f =>
        a e * a f * ((if s e then (1 : ℚ) else (-1 : ℚ)) * (if s f then (1 : ℚ) else (-1 : ℚ))))) =
      (2 : ℚ) ^ m * (a e * a e) := by
    intro e
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_eq_single e]
    · have : ∀ s : Fin m → Bool, (if s e then (1 : ℚ) else (-1 : ℚ)) * (if s e then (1 : ℚ) else (-1 : ℚ)) = 1 := by
        intro s; cases s e <;> simp
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    · intro f _ hf
      rw [flip0 m e f (Ne.symm hf), mul_zero]
    · intro h; exact absurd (Finset.mem_univ e) h
  simp only [h2, ← Finset.mul_sum]

theorem rest (m : ℕ) (k : ℕ) (α : Fin k → ℚ) (Z : Fin k → Fin m → ℤ)
    (hα : ∀ i : Fin k, (0 : ℚ) ≤ α i)
    (hZ : ∀ i : Fin k, (9 : ℤ) ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => Z i e * Z i e)) :
    let sumA : ℚ := (Finset.univ : Finset (Fin k)).sum (fun i : Fin k => α i)
    let M : Matrix (Fin m) (Fin m) ℚ :=
      Matrix.of (fun e f : Fin m =>
        (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
          α i * (Z i e : ℚ) * (Z i f : ℚ)))
    let sign (b : Bool) : ℚ := if b then (1 : ℚ) else (-1 : ℚ)
    (9 : ℚ) * sumA ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => M e e) ∧
    (∀ (L : ℚ),
      (∀ x : Fin m → ℚ,
        (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
          (Finset.univ : Finset (Fin m)).sum (fun f : Fin m => x e * M e f * x f)) ≤
        L * (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => x e * x e)) →
      (9 : ℚ) * sumA ≤ (m : ℚ) * L) ∧
    ((2 : ℚ) ^ m * ((9 : ℚ) * sumA) ≤
      (Finset.univ : Finset (Fin m → Bool)).sum (fun s : Fin m → Bool =>
        (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
          α i * ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
            (Z i e : ℚ) * sign (s e))) ^ (2 : ℕ)))) ∧
    (∃ s : Fin m → Bool,
      (9 : ℚ) * sumA ≤
        (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
          α i * ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
            (Z i e : ℚ) * sign (s e))) ^ (2 : ℕ))) := by
  intro sumA M sign
  have hZq : ∀ i, (9 : ℚ) ≤ (Finset.univ : Finset (Fin m)).sum (fun e => (Z i e : ℚ) * (Z i e : ℚ)) := by
    intro i; exact_mod_cast hZ i
  have htr : (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => M e e) =
      (Finset.univ : Finset (Fin k)).sum (fun i => α i *
        (Finset.univ : Finset (Fin m)).sum (fun e => (Z i e : ℚ) * (Z i e : ℚ))) := by
    simp only [M, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => by ring)
  have hb : (9 : ℚ) * sumA ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => M e e) := by
    rw [htr]
    have h9 : (9 : ℚ) * sumA = (Finset.univ : Finset (Fin k)).sum (fun i => 9 * α i) := by
      simp only [sumA, Finset.mul_sum]
    rw [h9]
    exact Finset.sum_le_sum (fun i _ => by nlinarith [hα i, hZq i])
  have hsq : (Finset.univ : Finset (Fin m → Bool)).sum (fun s : Fin m → Bool =>
        (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
          α i * ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
            (Z i e : ℚ) * sign (s e))) ^ (2 : ℕ))) =
      (2 : ℚ) ^ m * (Finset.univ : Finset (Fin k)).sum (fun i => α i *
        (Finset.univ : Finset (Fin m)).sum (fun e => (Z i e : ℚ) * (Z i e : ℚ))) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum]
    have := orth m (fun e => (Z i e : ℚ))
    simp only [sign]
    rw [this]; ring
  have hd : (2 : ℚ) ^ m * ((9 : ℚ) * sumA) ≤
      (Finset.univ : Finset (Fin m → Bool)).sum (fun s : Fin m → Bool =>
        (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
          α i * ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
            (Z i e : ℚ) * sign (s e))) ^ (2 : ℕ))) := by
    rw [hsq, ← htr]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  refine ⟨hb, ?_, hd, ?_⟩
  · intro L hL
    have hdiag : ∀ e : Fin m, M e e ≤ L := by
      intro e
      have := hL (fun f => if f = e then (1 : ℚ) else 0)
      simpa using this
    calc (9 : ℚ) * sumA ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => M e e) := hb
      _ ≤ (Finset.univ : Finset (Fin m)).sum (fun _ : Fin m => L) := Finset.sum_le_sum (fun e _ => hdiag e)
      _ = (m : ℚ) * L := by simp
  · by_contra hne
    push Not at hne
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin m → Bool)) (fun s _ => hne s)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul] at hlt
    push_cast at hlt
    linarith

end PEqualNP.Outside.L_lib_7383_aux

theorem PEqualNP.Outside.L_lib_7383 : ((∀ (n m : ℕ) (src dst : Fin m → Fin n) (z : Fin m → ℤ),
  (∀ v : Fin n, (3 : ℤ) ∣
    (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
      (if src e = v then z e else (0 : ℤ)) - (if dst e = v then z e else (0 : ℤ)))) →
  ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e)) →
  ∀ (c : Fin n → ℤ) (s : Fin m → ℤ),
    (∀ e : Fin m, s e = (1 : ℤ) ∨ s e = (-1 : ℤ)) →
    (∀ e : Fin m, (3 : ℤ) ∣ (s e - (c (src e) - c (dst e)))) →
    let dot : ℤ := (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * s e)
    (3 : ℤ) ∣ dot ∧ ¬ ((2 : ℤ) ∣ dot) ∧
    (∀ t : ℕ, (9 : ℤ) ^ t ≤ dot ^ (2 * t))) ∧
(∀ (n m : ℕ) (src dst : Fin m → Fin n),
  (∀ e : Fin m, src e ≠ dst e) →
  (∀ e f : Fin m,
    (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f) →
  let adj (u v : Fin n) : Prop :=
    ∃ e : Fin m, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
  let noCyc (k : ℕ) : Prop :=
    ∀ (p : Fin (k + 1) → Fin n), Function.Injective p →
      ¬ (∀ i : Fin (k + 1),
        adj (p i) (p ⟨(i.val + 1) % (k + 1), Nat.mod_lt (i.val + 1) (Nat.succ_pos k)⟩))
  let isOddDual (z : Fin m → ℤ) : Prop :=
    (∀ v : Fin n, (3 : ℤ) ∣
      (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
        (if src e = v then z e else (0 : ℤ)) - (if dst e = v then z e else (0 : ℤ)))) ∧
    ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e))
  noCyc 2 → noCyc 3 → noCyc 4 → noCyc 6 →
  (∀ z : Fin m → ℤ, isOddDual z →
    (9 : ℤ) ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * z e)) ∧
  (∀ (k : ℕ) (α : Fin k → ℚ) (Z : Fin k → Fin m → ℤ),
    (∀ i : Fin k, (0 : ℚ) ≤ α i) →
    (∀ i : Fin k, isOddDual (Z i)) →
    let sumA : ℚ := (Finset.univ : Finset (Fin k)).sum (fun i : Fin k => α i)
    let M : Matrix (Fin m) (Fin m) ℚ :=
      Matrix.of (fun e f : Fin m =>
        (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
          α i * (Z i e : ℚ) * (Z i f : ℚ)))
    let sign (b : Bool) : ℚ := if b then (1 : ℚ) else (-1 : ℚ)
    (9 : ℚ) * sumA ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => M e e) ∧
    (∀ (L : ℚ),
      (∀ x : Fin m → ℚ,
        (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
          (Finset.univ : Finset (Fin m)).sum (fun f : Fin m => x e * M e f * x f)) ≤
        L * (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => x e * x e)) →
      (9 : ℚ) * sumA ≤ (m : ℚ) * L) ∧
    ((2 : ℚ) ^ m * ((9 : ℚ) * sumA) ≤
      (Finset.univ : Finset (Fin m → Bool)).sum (fun s : Fin m → Bool =>
        (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
          α i * ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
            (Z i e : ℚ) * sign (s e))) ^ (2 : ℕ)))) ∧
    (∃ s : Fin m → Bool,
      (9 : ℚ) * sumA ≤
        (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
          α i * ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
            (Z i e : ℚ) * sign (s e))) ^ (2 : ℕ))))) ∧
(let src4 (e : Fin 4) : Fin 4 :=
    if e.val = 0 then (0 : Fin 4)
    else if e.val = 1 then (2 : Fin 4)
    else if e.val = 2 then (2 : Fin 4)
    else (0 : Fin 4)
  let dst4 (e : Fin 4) : Fin 4 :=
    if e.val = 0 then (1 : Fin 4)
    else if e.val = 1 then (1 : Fin 4)
    else if e.val = 2 then (3 : Fin 4)
    else (3 : Fin 4)
  let z4 (e : Fin 4) : ℤ :=
    if e.val = 0 then (2 : ℤ)
    else if e.val = 1 then (1 : ℤ)
    else if e.val = 2 then (-1 : ℤ)
    else (1 : ℤ)
  (∀ v : Fin 4, (3 : ℤ) ∣
    (Finset.univ : Finset (Fin 4)).sum (fun e : Fin 4 =>
      (if src4 e = v then z4 e else (0 : ℤ)) - (if dst4 e = v then z4 e else (0 : ℤ)))) ∧
  ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin 4)).sum (fun e : Fin 4 => z4 e)) ∧
  (Finset.univ : Finset (Fin 4)).sum (fun e : Fin 4 => z4 e * z4 e) = (7 : ℤ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m src dst z hdiv hodd c s hs hsc
    exact PEqualNP.Outside.L_lib_7383_aux.part1 n m src dst z hdiv hodd c s hs hsc
  · intro n m src dst hl hu adj noCyc isOddDual h2 h3 h4 h6
    have hcore : ∀ z : Fin m → ℤ, isOddDual z →
        (9 : ℤ) ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * z e) :=
      fun z hz => PEqualNP.Outside.L_lib_7383_aux.core src dst hl hu h2 h3 h4 h6 z hz.1 hz.2
    refine ⟨hcore, ?_⟩
    intro k α Z hα hZ
    exact PEqualNP.Outside.L_lib_7383_aux.rest m k α Z hα (fun i => hcore (Z i) (hZ i))
  · exact PEqualNP.Outside.L_lib_7383_aux.part3
