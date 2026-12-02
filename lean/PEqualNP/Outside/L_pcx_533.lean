import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_533

open Finset Classical

noncomputable section

abbrev Cell (n : ℕ) := Fin n × Fin n

def PM {n : ℕ} (A : Finset (Cell n)) : Prop := ∃ p : Equiv.Perm (Fin n), ∀ i, (i, p i) ∈ A

def gr {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Cell n) := univ.image (fun i => (i, p i))

theorem card_gr {n : ℕ} (p : Equiv.Perm (Fin n)) : (gr p).card = n := by
  unfold gr
  rw [card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h)]
  simp

theorem mem_gr {n : ℕ} {p : Equiv.Perm (Fin n)} {c : Cell n} : c ∈ gr p ↔ p c.1 = c.2 := by
  unfold gr; constructor
  · intro h; obtain ⟨i, -, rfl⟩ := mem_image.1 h; rfl
  · intro h; exact mem_image.2 ⟨c.1, mem_univ _, Prod.ext rfl h⟩

theorem pm_mono {n : ℕ} {A B : Finset (Cell n)} (h : A ⊆ B) : PM A → PM B :=
  fun ⟨p, hp⟩ => ⟨p, fun i => h (hp i)⟩

theorem hit_of_not_pm {n : ℕ} {A S : Finset (Cell n)} {p : Equiv.Perm (Fin n)}
    (hp : ∀ i, (i, p i) ∈ A) (h : ¬ PM (A \ S)) : ∃ i, (i, p i) ∈ S := by
  by_contra h'
  push Not at h'
  exact h ⟨p, fun i => mem_sdiff.2 ⟨hp i, h' i⟩⟩

theorem pair_ne_aux {α : Type*} [DecidableEq α] {a b c d : α} (h : ({a, b} : Finset α) = {c, d}) :
    (a = c ∨ a = d) ∧ (b = c ∨ b = d) := by
  have h1 : a ∈ ({c, d} : Finset α) := h ▸ (by simp)
  have h2 : b ∈ ({c, d} : Finset α) := h ▸ (by simp)
  simp only [mem_insert, mem_singleton] at h1 h2
  exact ⟨h1, h2⟩

theorem arith (n m F D A B : ℕ) (h1 : F ≤ m*n) (h2 : 6*n^2 ≤ 2*F + 4*m + D)
    (h3 : D^2 ≤ m*A) (h4 : A^2 ≤ m^2*B) (h5 : B ≤ 2*A + 64*n*(m*n - F)) :
    (3*n - m)^3 ≤ 8000*n^2 := by
  by_contra hc
  push Not at hc
  obtain ⟨u, hu⟩ : ∃ u, m*n = F + u := ⟨m*n - F, by omega⟩
  have h5' : B ≤ 2*A + 64*n*u := by rw [show m*n - F = u by omega] at h5; exact h5
  obtain ⟨d, hd⟩ : ∃ d, 3*n = m + d := ⟨3*n - m, by
    by_contra h; have : 3*n - m = 0 := by omega
    rw [this] at hc; simp at hc⟩
  rw [show 3*n - m = d by omega] at hc
  have hdn : d ≤ 3*n := by omega
  have hd21 : 21 ≤ d := by
    by_contra h; push Not at h
    have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; have : d = 0 := by omega
        subst this; simp at hc
      · exact h0
    have : d^3 ≤ 20^3 := Nat.pow_le_pow_left (by omega) 3
    nlinarith
  obtain ⟨e, he⟩ : ∃ e, d = e + 6 := ⟨d - 6, by omega⟩
  subst he
  have hn1 : 1 ≤ n := by omega

  have hD : 2*n*e + 2*u ≤ D := by
    have : m*n + (e+6)*n = 3*n*n := by nlinarith
    nlinarith

  have he3 : 2915*n^2 < e^3 := by
    have h7 : 5*(e+6) ≤ 7*e := by omega
    have : 125*(e+6)^3 ≤ 343*e^3 := by
      have := Nat.pow_le_pow_left h7 3
      calc 125*(e+6)^3 = (5*(e+6))^3 := by ring
        _ ≤ (7*e)^3 := this
        _ = 343*e^3 := by ring
    nlinarith
  have he2 : 27*n ≤ e^2 := by
    by_contra h; push Not at h
    have h' : e^3 < 27*n*e := by nlinarith
    have : 2915*n^2 < 27*n*e := lt_trans he3 h'
    have : 107*n < e := by nlinarith
    nlinarith
  have hm3 : m^3 ≤ 27*n^3 := by
    have : m ≤ 3*n := by omega
    calc m^3 ≤ (3*n)^3 := Nat.pow_le_pow_left this 3
      _ = 27*n^3 := by ring
  have hDsq : 4*n^2*e^2 ≤ D^2 := by
    have : 2*n*e ≤ D := by omega
    calc 4*n^2*e^2 = (2*n*e)^2 := by ring
      _ ≤ D^2 := Nat.pow_le_pow_left this 2
  have hA : 4*m^2 ≤ A := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp
    · have : 4*m^3 ≤ m*A := by
        have h1 : 4*n^2*(27*n) ≤ 4*n^2*e^2 := Nat.mul_le_mul_left _ he2
        have h2 : 4*n^2*(27*n) = 4*(27*n^3) := by ring
        have h3 : 4*m^3 ≤ 4*(27*n^3) := Nat.mul_le_mul_left _ hm3
        omega
      have : m*(4*m^2) ≤ m*A := by rw [show m*(4*m^2) = 4*m^3 by ring]; exact this
      exact Nat.le_of_mul_le_mul_left this h0
  have hA2 : A^2 ≤ 128*m^2*n*u := by
    have : A^2 ≤ m^2*(2*A + 64*n*u) := le_trans h4 (Nat.mul_le_mul_left _ h5')
    have ha : 4*m^2*A ≤ A*A := Nat.mul_le_mul_right A hA
    have e1 : m^2*(2*A + 64*n*u) = 2*(m^2*A) + 64*(m^2*n*u) := by ring
    have e2 : 4*m^2*A = 4*(m^2*A) := by ring
    have e3 : A*A = A^2 := by ring
    have e4 : 128*m^2*n*u = 128*(m^2*n*u) := by ring
    omega
  have hu2 : 2*u ≤ D := by omega
  have hDpos : 0 < D := by
    have : 0 < 2*n*e := Nat.mul_pos (Nat.mul_pos two_pos hn1) (by omega)
    omega
  have hD4 : D^4 ≤ 64*m^4*n*D := by
    have : D^4 ≤ m^2*A^2 := by
      calc D^4 = (D^2)^2 := by ring
        _ ≤ (m*A)^2 := Nat.pow_le_pow_left h3 2
        _ = m^2*A^2 := by ring
    have h6 : m^2*A^2 ≤ m^2*(128*m^2*n*u) := Nat.mul_le_mul_left _ hA2
    have h7 : (64*m^4*n)*(2*u) ≤ (64*m^4*n)*D := Nat.mul_le_mul_left _ hu2
    have h8 : m^2*(128*m^2*n*u) = (64*m^4*n)*(2*u) := by ring
    have h9 : (64*m^4*n)*D = 64*m^4*n*D := by ring
    omega
  have hD3 : D^3 ≤ 64*m^4*n := by
    have : D*D^3 ≤ D*(64*m^4*n) := by
      rw [show D*D^3 = D^4 by ring, show D*(64*m^4*n) = 64*m^4*n*D by ring]; exact hD4
    exact Nat.le_of_mul_le_mul_left this hDpos
  have hm4 : m^4 ≤ 81*n^4 := by
    have : m ≤ 3*n := by omega
    calc m^4 ≤ (3*n)^4 := Nat.pow_le_pow_left this 4
      _ = 81*n^4 := by ring
  have hD3' : 8*n^3*e^3 ≤ D^3 := by
    have : 2*n*e ≤ D := by omega
    calc 8*n^3*e^3 = (2*n*e)^3 := by ring
      _ ≤ D^3 := Nat.pow_le_pow_left this 3
  have h10 : 64*m^4*n ≤ 64*(81*n^4)*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm4)
  have : n^3*(8*e^3) ≤ n^3*(5184*n^2) := by
    rw [show n^3*(8*e^3) = 8*n^3*e^3 by ring, show n^3*(5184*n^2) = 64*(81*n^4)*n by ring]
    omega
  have := Nat.le_of_mul_le_mul_left this (by positivity)
  omega

section LB

variable {n m : ℕ} (ask : Fin m → Finset (Cell n))

def Forced (i : Fin m) (c : Cell n) : Prop := PM (ask i) ∧ ¬ PM (ask i \ {c})

def T (c : Cell n) : Finset (Fin m) := univ.filter (fun i => Forced ask i c)

def fc (i : Fin m) : ℕ := (univ.filter (fun c => Forced ask i c)).card

def JK (i : Fin m) (e1 e2 : Cell n) : Prop :=
  PM (ask i) ∧ PM (ask i \ {e1}) ∧ PM (ask i \ {e2}) ∧ ¬ PM (ask i \ {e1, e2})

theorem pm_single_iff (i : Fin m) (c : Cell n) :
    PM (ask i \ {c}) ↔ PM (ask i) ∧ i ∉ T ask c := by
  have hT : i ∈ T ask c ↔ Forced ask i c := by unfold T; rw [mem_filter]; simp
  rw [hT]; unfold Forced
  constructor
  · intro h; exact ⟨pm_mono sdiff_subset h, fun h' => h'.2 h⟩
  · rintro ⟨h1, h2⟩; by_contra h3; exact h2 ⟨h1, h3⟩

theorem kill_of_mem {i : Fin m} {c : Cell n} {S : Finset (Cell n)} (hc : c ∈ S)
    (hi : i ∈ T ask c) : ¬ PM (ask i \ S) := by
  intro h
  have : PM (ask i \ {c}) := pm_mono (sdiff_subset_sdiff (le_refl _) (by simpa using hc)) h
  exact (mem_filter.1 hi).2.2 this

theorem forced_mem_gr {i : Fin m} {c : Cell n} {p : Equiv.Perm (Fin n)}
    (hp : ∀ r, (r, p r) ∈ ask i) (hc : Forced ask i c) : c ∈ gr p := by
  by_contra h
  apply hc.2
  refine ⟨p, fun r => mem_sdiff.2 ⟨hp r, ?_⟩⟩
  intro hrc
  rw [mem_singleton] at hrc
  apply h; rw [← hrc]; exact mem_gr.2 rfl

theorem fc_le (i : Fin m) : fc ask i ≤ n := by
  by_cases h : PM (ask i)
  · obtain ⟨p, hp⟩ := h
    calc fc ask i ≤ (gr p).card :=
          card_le_card (fun c hc => forced_mem_gr ask hp (mem_filter.1 hc).2)
      _ = n := card_gr p
  · have : univ.filter (fun c => Forced ask i c) = ∅ := by
      ext c; simp [Forced, h]
    simp [fc, this]

theorem sum_T : ∑ c, (T ask c).card = ∑ i, fc ask i := by
  simp only [T, fc, card_filter]
  exact Finset.sum_comm

theorem JKi_card (i : Fin m) :
    (univ.filter (fun e : Cell n × Cell n => JK ask i e.1 e.2)).card ≤ 2 * n * (n - fc ask i) := by
  by_cases hA : PM (ask i)
  swap
  · have : univ.filter (fun e : Cell n × Cell n => JK ask i e.1 e.2) = ∅ := by
      ext e; simp [JK, hA]
    simp [this]
  obtain ⟨p, hp⟩ := hA
  have hFi : univ.filter (fun c => Forced ask i c) ⊆ gr p :=
    fun c hc => forced_mem_gr ask hp (mem_filter.1 hc).2
  have hU : (gr p \ univ.filter (fun c => Forced ask i c)).card = n - fc ask i := by
    rw [card_sdiff_of_subset hFi, card_gr]; rfl
  set U := gr p \ univ.filter (fun c => Forced ask i c) with hUdef
  let q : Cell n → Equiv.Perm (Fin n) := fun g => if h : PM (ask i \ {g}) then h.choose else p
  have hq : ∀ g, PM (ask i \ {g}) → ∀ r, (r, q g r) ∈ ask i \ {g} := by
    intro g h r; simp only [q, dif_pos h]; exact h.choose_spec r
  have hmemU : ∀ g, g ∈ gr p → PM (ask i \ {g}) → g ∈ U := by
    intro g hg h
    rw [hUdef]
    exact mem_sdiff.2 ⟨hg, fun hF => (mem_filter.1 hF).2.2 h⟩
  have hsub : univ.filter (fun e : Cell n × Cell n => JK ask i e.1 e.2) ⊆
      U.biUnion (fun g => {g} ×ˢ gr (q g)) ∪ U.biUnion (fun g => gr (q g) ×ˢ {g}) := by
    intro e he
    obtain ⟨-, h1, h2, h12⟩ := (mem_filter.1 he).2
    obtain ⟨r, hr⟩ := hit_of_not_pm hp h12
    rw [mem_insert, mem_singleton] at hr
    rcases hr with h | h
    · have hg : e.1 ∈ U := hmemU _ (by rw [← h]; exact mem_gr.2 rfl) h1
      obtain ⟨r', hr'⟩ := hit_of_not_pm (fun r' => (mem_sdiff.1 (hq _ h1 r')).1) h12
      rw [mem_insert, mem_singleton] at hr'
      rcases hr' with h' | h'
      · exfalso; have := (mem_sdiff.1 (hq _ h1 r')).2; rw [h'] at this; simp at this
      · apply mem_union_left
        refine mem_biUnion.2 ⟨e.1, hg, mem_product.2 ⟨mem_singleton_self _, ?_⟩⟩
        rw [← h']; exact mem_gr.2 rfl
    · have hg : e.2 ∈ U := hmemU _ (by rw [← h]; exact mem_gr.2 rfl) h2
      have h12' : ¬ PM (ask i \ {e.2, e.1}) := by rw [pair_comm]; exact h12
      obtain ⟨r', hr'⟩ := hit_of_not_pm (fun r' => (mem_sdiff.1 (hq _ h2 r')).1) h12'
      rw [mem_insert, mem_singleton] at hr'
      rcases hr' with h' | h'
      · exfalso; have := (mem_sdiff.1 (hq _ h2 r')).2; rw [h'] at this; simp at this
      · apply mem_union_right
        refine mem_biUnion.2 ⟨e.2, hg, mem_product.2 ⟨?_, mem_singleton_self _⟩⟩
        rw [← h']; exact mem_gr.2 rfl
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ ∑ g ∈ U, n + ∑ g ∈ U, n := by
        apply add_le_add
        · exact card_biUnion_le.trans (sum_le_sum fun g _ => by simp [card_product, card_gr])
        · exact card_biUnion_le.trans (sum_le_sum fun g _ => by simp [card_product, card_gr])
    _ = 2 * n * (n - fc ask i) := by simp only [sum_const, hU, smul_eq_mul]; ring

variable (hinj : ∀ X Y : Finset (Cell n), X.card ≤ 2 → Y.card ≤ 2 →
    (∀ i, PM (ask i \ X) ↔ PM (ask i \ Y)) → X = Y)

include hinj in
theorem T_inj {c c' : Cell n} (h : T ask c = T ask c') : c = c' := by
  have := hinj {c} {c'} (by simp) (by simp) (fun i => by rw [pm_single_iff, pm_single_iff, h])
  simpa using this

include hinj in
theorem T_pos (c : Cell n) : 1 ≤ (T ask c).card := by
  by_contra h
  push Not at h
  have h0 : T ask c = ∅ := card_eq_zero.1 (by omega)
  have := hinj {c} ∅ (by simp) (by simp)
    (fun i => by rw [pm_single_iff, h0, sdiff_empty]; simp)
  simp at this

include hinj in
theorem W1_le : (univ.filter (fun c : Cell n => (T ask c).card = 1)).card ≤ m := by
  calc _ ≤ ((univ : Finset (Fin m)).powersetCard 1).card := by
        apply card_le_card_of_injOn (T ask)
        · intro c hc
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hc
          simp [mem_powersetCard, hc]
        · intro c _ c' _ h; exact T_inj ask hinj h
    _ = m := by simp

def Adj (x y : Fin m) : Prop := x ≠ y ∧ ∃ c, T ask c = {x, y}

theorem adj_symm {x y : Fin m} : Adj ask x y ↔ Adj ask y x := by
  unfold Adj; rw [pair_comm]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨Ne.symm h1, h2⟩

def a (x y : Fin m) : ℕ := if Adj ask x y then 1 else 0

def Dsum : ℕ := ∑ x, ∑ y, a ask x y

include hinj in
theorem W2_le : 2 * (univ.filter (fun c : Cell n => (T ask c).card = 2)).card ≤ Dsum ask := by
  set H := univ.filter (fun c : Cell n => (T ask c).card = 2)
  have hD : Dsum ask = (univ.filter (fun p : Fin m × Fin m => Adj ask p.1 p.2)).card := by
    rw [card_filter, Fintype.sum_prod_type]; rfl
  rw [hD]
  have hdisj : (H : Set (Cell n)).PairwiseDisjoint (fun c => (T ask c).offDiag) := by
    intro c hc c' hc' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, H] at hc hc'
    rw [mem_offDiag] at hp hp'
    have e1 : T ask c = {p.1, p.2} := (eq_of_subset_of_card_le (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
      · exact hp.1
      · exact hp.2.1) (by rw [hc, card_pair hp.2.2])).symm
    have e2 : T ask c' = {p.1, p.2} := (eq_of_subset_of_card_le (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
      · exact hp'.1
      · exact hp'.2.1) (by rw [hc', card_pair hp'.2.2])).symm
    exact hne (T_inj ask hinj (e1.trans e2.symm))
  calc 2 * H.card = ∑ c ∈ H, ((T ask c).offDiag).card := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro c hc
        simp only [H, mem_filter, mem_univ, true_and] at hc
        rw [offDiag_card, hc]
    _ = (H.biUnion (fun c => (T ask c).offDiag)).card := (card_biUnion hdisj).symm
    _ ≤ _ := by
        apply card_le_card
        intro p hp
        obtain ⟨c, hc, hp⟩ := mem_biUnion.1 hp
        simp only [H, mem_filter, mem_univ, true_and] at hc
        rw [mem_offDiag] at hp
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨hp.2.2, c, ?_⟩
        exact (eq_of_subset_of_card_le (by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
          · exact hp.1
          · exact hp.2.1) (by rw [hc, card_pair hp.2.2])).symm

theorem a_symm (x y : Fin m) : a ask x y = a ask y x := by
  unfold a; by_cases h : Adj ask x y
  · rw [if_pos h, if_pos ((adj_symm ask).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((adj_symm ask).1 h'))]

def deg (z : Fin m) : ℕ := ∑ x, a ask z x

def Asum : ℕ := ∑ z, deg ask z ^ 2

def kap (x y : Fin m) : ℕ := ∑ z, a ask x z * a ask z y

def Bsum : ℕ := ∑ x, ∑ y, kap ask x y ^ 2

theorem hDA : Dsum ask ^ 2 ≤ m * Asum ask := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m))) (f := deg ask)
  simpa [Dsum, Asum, deg] using this

theorem kap_sum : ∑ x, ∑ y, kap ask x y = Asum ask := by
  calc ∑ x, ∑ y, kap ask x y = ∑ x, ∑ y, ∑ z, a ask z x * a ask z y := by
        apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
        apply sum_congr rfl; intro z _; rw [a_symm ask x z]
    _ = ∑ x, ∑ z, ∑ y, a ask z x * a ask z y := sum_congr rfl (fun x _ => sum_comm)
    _ = ∑ z, ∑ x, ∑ y, a ask z x * a ask z y := sum_comm
    _ = Asum ask := by
        unfold Asum deg; apply sum_congr rfl; intro z _; rw [sq, sum_mul_sum]

theorem hAB : Asum ask ^ 2 ≤ m ^ 2 * Bsum ask := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m × Fin m)))
    (f := fun p => kap ask p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, kap_sum] at this
  simpa [Bsum, sq] using this

def Q (x y z1 z2 : Fin m) : Prop :=
  x ≠ y ∧ z1 ≠ z2 ∧ Adj ask x z1 ∧ Adj ask z1 y ∧ Adj ask x z2 ∧ Adj ask z2 y

def Sq : Finset (Fin m × Fin m × Fin m × Fin m) :=
  univ.filter (fun q => Q ask q.1 q.2.1 q.2.2.1 q.2.2.2)

theorem t_bound (x y z1 z2 : Fin m) :
    a ask x z1 * a ask z1 y * (a ask x z2 * a ask z2 y) ≤
      (if z1 = z2 then a ask x z1 * a ask z1 y else 0) +
      (if x = y then a ask x z1 * a ask x z2 else 0) +
      (if Q ask x y z1 z2 then 1 else 0) := by
  by_cases hz : z1 = z2
  · subst hz
    by_cases h1 : Adj ask x z1 <;> by_cases h2 : Adj ask z1 y <;> simp [a, h1, h2] <;>
      split_ifs <;> omega
  by_cases hxy : x = y
  · subst hxy
    rw [a_symm ask z1 x, a_symm ask z2 x]
    by_cases h1 : Adj ask x z1 <;> by_cases h2 : Adj ask x z2 <;> simp [a, h1, h2, hz]
  by_cases h1 : Adj ask x z1 <;> by_cases h2 : Adj ask z1 y <;> by_cases h3 : Adj ask x z2 <;>
    by_cases h4 : Adj ask z2 y <;> simp [a, Q, h1, h2, h3, h4, hz, hxy]

theorem hB : Bsum ask ≤ 2 * Asum ask + (Sq ask).card := by
  have hexp : ∀ x y, kap ask x y ^ 2 =
      ∑ z1, ∑ z2, a ask x z1 * a ask z1 y * (a ask x z2 * a ask z2 y) := by
    intro x y; rw [sq, kap, sum_mul_sum]
  have s1 : ∑ x, ∑ y, ∑ z1, ∑ z2,
      (if z1 = z2 then a ask x z1 * a ask z1 y else 0) = Asum ask := by
    rw [← kap_sum]; simp [kap]
  have s2 : ∑ x, ∑ y, ∑ z1, ∑ z2,
      (if x = y then a ask x z1 * a ask x z2 else (0 : ℕ)) = Asum ask := by
    have : ∀ x, ∑ y, ∑ z1, ∑ z2, (if x = y then a ask x z1 * a ask x z2 else (0 : ℕ))
        = deg ask x ^ 2 := by
      intro x
      rw [sum_eq_single x]
      · simp only [if_true]; rw [sq, deg, sum_mul_sum]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (mem_univ x) h
    simp only [this]; rfl
  have s3 : ∑ x, ∑ y, ∑ z1, ∑ z2, (if Q ask x y z1 z2 then 1 else (0 : ℕ)) = (Sq ask).card := by
    rw [Sq, card_filter]
    simp only [Fintype.sum_prod_type]
  calc Bsum ask = ∑ x, ∑ y, ∑ z1, ∑ z2, a ask x z1 * a ask z1 y * (a ask x z2 * a ask z2 y) := by
        unfold Bsum; simp only [hexp]
    _ ≤ ∑ x, ∑ y, ∑ z1, ∑ z2, ((if z1 = z2 then a ask x z1 * a ask z1 y else 0) +
          (if x = y then a ask x z1 * a ask x z2 else 0) + (if Q ask x y z1 z2 then 1 else 0)) := by
        apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
        apply sum_le_sum; intro z1 _; apply sum_le_sum; intro z2 _
        exact t_bound ask x y z1 z2
    _ = 2 * Asum ask + (Sq ask).card := by
        simp only [sum_add_distrib, s1, s2, s3]; ring

def JKall : Finset (Fin m × Cell n × Cell n) :=
  univ.filter (fun s => JK ask s.1 s.2.1 s.2.2)

theorem JKall_card : (JKall ask).card ≤ 2 * n * (m * n - ∑ i, fc ask i) := by
  have h1 : (JKall ask).card = ∑ i, (univ.filter (fun e : Cell n × Cell n => JK ask i e.1 e.2)).card := by
    rw [JKall, card_filter, Fintype.sum_prod_type]
    apply sum_congr rfl; intro i _; rw [card_filter]
  have h2 : ∑ i, (n - fc ask i) + ∑ i, fc ask i = m * n := by
    rw [← sum_add_distrib]
    rw [sum_congr rfl (fun i _ => Nat.sub_add_cancel (fc_le ask i))]
    simp
  rw [h1]
  calc _ ≤ ∑ i, 2 * n * (n - fc ask i) := sum_le_sum (fun i _ => JKi_card ask i)
    _ = 2 * n * ∑ i, (n - fc ask i) := by rw [mul_sum]
    _ = 2 * n * (m * n - ∑ i, fc ask i) := by congr 1; omega

def cellOf (d : Cell n) (x y : Fin m) : Cell n :=
  if h : ∃ c, T ask c = {x, y} then h.choose else d

theorem cellOf_spec (d : Cell n) {x y : Fin m} (h : Adj ask x y) :
    T ask (cellOf ask d x y) = {x, y} := by
  unfold cellOf; rw [dif_pos h.2]; exact h.2.choose_spec

def Tgt : Finset ((Fin m × Cell n × Cell n) × (Fin m × Fin m × Bool)) :=
  (univ.filter (fun s : Fin m × Cell n × Cell n => JK ask s.1 s.2.1 s.2.2 ∧
      (T ask s.2.1).card ≤ 2 ∧ (T ask s.2.2).card ≤ 2)).biUnion
    (fun s => {s} ×ˢ ((T ask s.2.1 ∪ T ask s.2.2) ×ˢ ((T ask s.2.1 ∪ T ask s.2.2) ×ˢ
      (univ : Finset Bool))))

theorem Tgt_card : (Tgt ask).card ≤ 32 * (JKall ask).card := by
  unfold Tgt
  refine card_biUnion_le.trans ?_
  calc _ ≤ ∑ s ∈ (univ.filter (fun s : Fin m × Cell n × Cell n => JK ask s.1 s.2.1 s.2.2 ∧
      (T ask s.2.1).card ≤ 2 ∧ (T ask s.2.2).card ≤ 2)), 32 := by
        apply sum_le_sum; intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs
        have hu : (T ask s.2.1 ∪ T ask s.2.2).card ≤ 4 := (card_union_le _ _).trans (by omega)
        simp only [card_product, card_singleton, card_univ, Fintype.card_bool]
        nlinarith
    _ = 32 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 32 * (JKall ask).card := by
        apply Nat.mul_le_mul_left; apply card_le_card
        intro s hs; simp only [mem_filter, mem_univ, true_and] at hs; simpa [JKall] using hs.1

include hinj in
theorem Sq_card (d : Cell n) : (Sq ask).card ≤ (Tgt ask).card := by
  apply card_le_card_of_forall_subsingleton
    (r := fun (q : Fin m × Fin m × Fin m × Fin m)
      (t : (Fin m × Cell n × Cell n) × (Fin m × Fin m × Bool)) =>
      (t.2 = (q.1, q.2.1, true) ∧
        t.1.2 = (cellOf ask d q.1 q.2.2.1, cellOf ask d q.2.2.2 q.2.1)) ∨
      (t.2 = (q.1, q.2.1, false) ∧
        t.1.2 = (cellOf ask d q.2.2.1 q.2.1, cellOf ask d q.1 q.2.2.2)))
  · rintro ⟨x, y, z1, z2⟩ hq
    have hq' := (mem_filter.1 hq).2
    simp only [Q] at hq'
    obtain ⟨hxy, hz, a1, a2, a3, a4⟩ := hq'
    have t1 : T ask (cellOf ask d x z1) = {x, z1} := cellOf_spec ask d a1
    have t1' : T ask (cellOf ask d z1 y) = {z1, y} := cellOf_spec ask d a2
    have t2 : T ask (cellOf ask d x z2) = {x, z2} := cellOf_spec ask d a3
    have t2' : T ask (cellOf ask d z2 y) = {z2, y} := cellOf_spec ask d a4
    set c1 := cellOf ask d x z1
    set c1' := cellOf ask d z1 y
    set c2 := cellOf ask d x z2
    set c2' := cellOf ask d z2 y
    have hXY : ({c1, c2'} : Finset (Cell n)) ≠ {c1', c2} := by
      intro h
      obtain ⟨h1, -⟩ := pair_ne_aux h
      rcases h1 with h1 | h1
      · have : ({x, z1} : Finset (Fin m)) = {z1, y} := by rw [← t1, h1, t1']
        obtain ⟨e1, -⟩ := pair_ne_aux this
        rcases e1 with e1 | e1
        · exact a1.1 e1
        · exact hxy e1
      · have : ({x, z1} : Finset (Fin m)) = {x, z2} := by rw [← t1, h1, t2]
        obtain ⟨-, e2⟩ := pair_ne_aux this
        rcases e2 with e2 | e2
        · exact a1.1 e2.symm
        · exact hz e2
    obtain ⟨i, hi⟩ : ∃ i, ¬ (PM (ask i \ {c1, c2'}) ↔ PM (ask i \ {c1', c2})) := by
      by_contra h
      push Not at h
      exact hXY (hinj _ _ card_le_two card_le_two h)
    have key : ∀ c ∈ ({c1, c2'} : Finset (Cell n)), ∀ c' ∈ ({c1', c2} : Finset (Cell n)),
        i ∈ T ask c → i ∈ T ask c' → False :=
      fun c hc c' hc' h h' => hi (iff_of_false (kill_of_mem ask hc h) (kill_of_mem ask hc' h'))
    have m1 : c1 ∈ ({c1, c2'} : Finset (Cell n)) := by simp
    have m2 : c2' ∈ ({c1, c2'} : Finset (Cell n)) := by simp
    have m3 : c1' ∈ ({c1', c2} : Finset (Cell n)) := by simp
    have m4 : c2 ∈ ({c1', c2} : Finset (Cell n)) := by simp
    have hix : i ≠ x := fun h => key c1 m1 c2 m4 (by rw [t1, h]; simp) (by rw [t2, h]; simp)
    have hiz1 : i ≠ z1 := fun h => key c1 m1 c1' m3 (by rw [t1, h]; simp) (by rw [t1', h]; simp)
    have hiy : i ≠ y := fun h => key c2' m2 c1' m3 (by rw [t2', h]; simp) (by rw [t1', h]; simp)
    have hiz2 : i ≠ z2 := fun h => key c2' m2 c2 m4 (by rw [t2', h]; simp) (by rw [t2, h]; simp)
    have n1 : i ∉ T ask c1 := by rw [t1]; simp [hix, hiz1]
    have n1' : i ∉ T ask c1' := by rw [t1']; simp [hiz1, hiy]
    have n2 : i ∉ T ask c2 := by rw [t2]; simp [hix, hiz2]
    have n2' : i ∉ T ask c2' := by rw [t2']; simp [hiz2, hiy]
    have hA : PM (ask i) := by
      by_contra hA
      exact hi (iff_of_false (fun h => hA (pm_mono sdiff_subset h))
        (fun h => hA (pm_mono sdiff_subset h)))
    have s1 := (pm_single_iff ask i c1).2 ⟨hA, n1⟩
    have s1' := (pm_single_iff ask i c1').2 ⟨hA, n1'⟩
    have s2 := (pm_single_iff ask i c2).2 ⟨hA, n2⟩
    have s2' := (pm_single_iff ask i c2').2 ⟨hA, n2'⟩
    by_cases hXp : PM (ask i \ {c1, c2'})
    · have hYp : ¬ PM (ask i \ {c1', c2}) := fun h => hi (iff_of_true hXp h)
      refine ⟨((i, c1', c2), (x, y, false)), ?_, Or.inr ⟨rfl, rfl⟩⟩
      unfold Tgt
      refine mem_biUnion.2 ⟨(i, c1', c2), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact ⟨⟨hA, s1', s2, hYp⟩, by rw [t1']; exact card_le_two, by rw [t2]; exact card_le_two⟩
      · simp [t1', t2]
    · refine ⟨((i, c1, c2'), (x, y, true)), ?_, Or.inl ⟨rfl, rfl⟩⟩
      unfold Tgt
      refine mem_biUnion.2 ⟨(i, c1, c2'), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact ⟨⟨hA, s1, s2', hXp⟩, by rw [t1]; exact card_le_two, by rw [t2']; exact card_le_two⟩
      · simp [t1, t2']
  · intro t _
    rintro ⟨x, y, z1, z2⟩ ⟨hq, hr⟩ ⟨x', y', z1', z2'⟩ ⟨hq', hr'⟩
    have hq1 := (mem_filter.1 (mem_coe.1 hq)).2
    have hq2 := (mem_filter.1 (mem_coe.1 hq')).2
    simp only [Q] at hq1 hq2
    obtain ⟨hxy, hz, a1, a2, a3, a4⟩ := hq1
    obtain ⟨hxy', hz', a1', a2', a3', a4'⟩ := hq2
    rcases hr with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hr' with ⟨e1', e2'⟩ | ⟨e1', e2'⟩
    · have hx : x = x' := congrArg (fun t => t.1) (e1.symm.trans e1')
      have hy : y = y' := congrArg (fun t => t.2.1) (e1.symm.trans e1')
      subst hx hy
      have f1 : cellOf ask d x z1 = cellOf ask d x z1' := congrArg Prod.fst (e2.symm.trans e2')
      have f2 : cellOf ask d z2 y = cellOf ask d z2' y := congrArg Prod.snd (e2.symm.trans e2')
      have g1 := congrArg (T ask) f1
      rw [cellOf_spec ask d a1, cellOf_spec ask d a1'] at g1
      have g2 := congrArg (T ask) f2
      rw [cellOf_spec ask d a4, cellOf_spec ask d a4'] at g2
      obtain ⟨-, h1⟩ := pair_ne_aux g1
      obtain ⟨h2, -⟩ := pair_ne_aux g2
      have e3 : z1 = z1' := h1.resolve_left (fun h => a1.1 h.symm)
      have e4 : z2 = z2' := h2.resolve_right (fun h => a4.1 h)
      subst e3 e4; rfl
    · have := congrArg (fun t => t.2.2) (e1.symm.trans e1'); simp at this
    · have := congrArg (fun t => t.2.2) (e1.symm.trans e1'); simp at this
    · have hx : x = x' := congrArg (fun t => t.1) (e1.symm.trans e1')
      have hy : y = y' := congrArg (fun t => t.2.1) (e1.symm.trans e1')
      subst hx hy
      have f1 : cellOf ask d z1 y = cellOf ask d z1' y := congrArg Prod.fst (e2.symm.trans e2')
      have f2 : cellOf ask d x z2 = cellOf ask d x z2' := congrArg Prod.snd (e2.symm.trans e2')
      have g1 := congrArg (T ask) f1
      rw [cellOf_spec ask d a2, cellOf_spec ask d a2'] at g1
      have g2 := congrArg (T ask) f2
      rw [cellOf_spec ask d a3, cellOf_spec ask d a3'] at g2
      obtain ⟨h1, -⟩ := pair_ne_aux g1
      obtain ⟨-, h2⟩ := pair_ne_aux g2
      have e3 : z1 = z1' := h1.resolve_right (fun h => a2.1 h)
      have e4 : z2 = z2' := h2.resolve_left (fun h => a3.1 h.symm)
      subst e3 e4; rfl

include hinj in
theorem lower_main (hn : 0 < n) : (3*n - m)^3 ≤ 8000*n^2 := by
  have d : Cell n := (⟨0, hn⟩, ⟨0, hn⟩)
  have h1 : ∑ i, fc ask i ≤ m * n := by
    calc ∑ i, fc ask i ≤ ∑ i : Fin m, n := sum_le_sum (fun i _ => fc_le ask i)
      _ = m * n := by simp
  have h2 : 6*n^2 ≤ 2*(∑ i, fc ask i) + 4*m + Dsum ask := by
    have pw : ∀ c : Cell n, 3 ≤ (T ask c).card + 2 * (if (T ask c).card = 1 then 1 else 0) +
        (if (T ask c).card = 2 then 1 else 0) := by
      intro c; have := T_pos ask hinj c; split_ifs <;> omega
    have hs := sum_le_sum (fun c (_ : c ∈ (univ : Finset (Cell n))) => pw c)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter, sum_T] at hs
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at hs
    have := W1_le ask hinj
    have := W2_le ask hinj
    have : n^2 = n*n := sq n
    omega
  have h5 : Bsum ask ≤ 2 * Asum ask + 64 * n * (m * n - ∑ i, fc ask i) := by
    have := hB ask
    have := Sq_card ask hinj d
    have := Tgt_card ask
    have := JKall_card ask
    have e : 64 * n * (m * n - ∑ i, fc ask i) = 32 * (2 * n * (m * n - ∑ i, fc ask i)) := by ring
    omega
  exact arith n m _ _ _ _ h1 h2 (hDA ask) (hAB ask) h5

end LB

theorem block {α β : Type*} [DecidableEq α] [DecidableEq β] (R : Finset α) (C : Finset β)
    (hRC : R.card = C.card) (h3 : 3 ≤ C.card) (X : Finset (α × β)) (hX : X.card ≤ 2) (d : β) :
    ∃ f : α → β, (∀ r ∈ R, f r ∈ C) ∧ Set.InjOn f R ∧ ∀ r ∈ R, (r, f r) ∉ X := by
  set k := C.card with hk
  have eR : R ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hRC)
  have eC : C ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
  let f : ℕ → α → β := fun j r => if h : r ∈ R then
      ((eC.symm ⟨((eR ⟨r, h⟩).val + j) % k, Nat.mod_lt _ (by omega)⟩ : C) : β) else d
  have fC : ∀ j, ∀ r ∈ R, f j r ∈ C := by
    intro j r hr; simp only [f, dif_pos hr]; exact Subtype.property _
  have fidx : ∀ j j' r (hr : r ∈ R) r' (hr' : r' ∈ R), f j r = f j' r' →
      ((eR ⟨r, hr⟩).val + j) % k = ((eR ⟨r', hr'⟩).val + j') % k := by
    intro j j' r hr r' hr' h
    simp only [f, dif_pos hr, dif_pos hr'] at h
    have := eC.symm.injective (Subtype.ext h)
    exact congrArg Fin.val this
  have finj : ∀ j, Set.InjOn (f j) R := by
    intro j r hr r' hr' h
    have h1 := fidx j j r hr r' hr' h
    have h2 : (eR ⟨r, hr⟩).val ≡ (eR ⟨r', hr'⟩).val [MOD k] := Nat.ModEq.add_right_cancel' j h1
    have h3 := Nat.ModEq.eq_of_lt_of_lt h2 (eR _).isLt (eR _).isLt
    have := eR.injective (Fin.ext h3)
    exact congrArg Subtype.val this
  have fdisj : ∀ j j', j < 3 → j' < 3 → ∀ r ∈ R, f j r = f j' r → j = j' := by
    intro j j' hj hj' r hr h
    have h1 := fidx j j' r hr r hr h
    have h2 : j ≡ j' [MOD k] := Nat.ModEq.add_left_cancel' _ h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)
  by_contra hcon
  push Not at hcon
  have hex : ∀ j : Fin 3, ∃ r ∈ R, (r, f j.val r) ∈ X :=
    fun j => hcon (f j.val) (fC j.val) (finj j.val)
  choose g hgR hgX using hex
  have : (univ : Finset (Fin 3)).card ≤ X.card := by
    apply card_le_card_of_injOn (fun j => (g j, f j.val (g j)))
    · intro j _; exact hgX j
    · intro j _ j' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [← h1] at h2
      exact Fin.ext (fdisj _ _ j.isLt j'.isLt _ (hgR j) h2)
  simp at this
  omega

section UB

variable {n N : ℕ} [NeZero N]

def ρ (r : Fin n) : ZMod N := (r.val : ZMod N)

def γn (c : ℕ) : ℕ := c + min (c / 19) 4

def γ (c : Fin n) : ZMod N := ((γn c.val : ℕ) : ZMod N)

def OnL (s b : ZMod N) (e : Cell n) : Prop := γ e.2 = s * ρ e.1 + b

def askL (s b : ZMod N) : Finset (Cell n) :=
  univ.filter (fun e : Cell n => (∃ c' : Fin n, γ c' = s * ρ e.1 + b) → γ e.2 = s * ρ e.1 + b)

variable (hNn : n + 4 ≤ N)

include hNn in
theorem ρ_inj {r r' : Fin n} (h : (ρ r : ZMod N) = ρ r') : r = r' := by
  have := congrArg ZMod.val h
  simp only [ρ] at this
  rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
  exact Fin.ext this

include hNn in
theorem γ_val (c : Fin n) : (γ c : ZMod N).val = γn c.val := by
  unfold γ; rw [ZMod.val_cast_of_lt]; have := c.isLt; unfold γn; omega

include hNn in
theorem γ_inj {c c' : Fin n} (h : (γ c : ZMod N) = γ c') : c = c' := by
  have := congrArg ZMod.val h
  rw [γ_val hNn, γ_val hNn] at this
  unfold γn at this
  exact Fin.ext (by omega)

include hNn in
theorem cover (h100 : 100 ≤ n) (v : ZMod N) : (∃ c : Fin n, γ c = v) ∨
    v.val ∈ ({19, 39, 59, 79} : Finset ℕ) ∨ n + 4 ≤ v.val := by
  by_cases h1 : n + 4 ≤ v.val
  · exact Or.inr (Or.inr h1)
  by_cases h2 : v.val ∈ ({19, 39, 59, 79} : Finset ℕ)
  · exact Or.inr (Or.inl h2)
  left
  simp only [mem_insert, mem_singleton] at h2
  refine ⟨⟨v.val - min (v.val / 20) 4, by omega⟩, ?_⟩
  apply ZMod.val_injective
  rw [γ_val hNn]
  unfold γn
  show v.val - min (v.val / 20) 4 + min ((v.val - min (v.val / 20) 4) / 19) 4 = v.val
  omega

theorem card_val_ge (a : ℕ) (ha : a ≤ N) :
    (univ.filter (fun v : ZMod N => a ≤ v.val)).card = N - a := by
  have : (univ.filter (fun v : ZMod N => a ≤ v.val)).map ⟨ZMod.val, ZMod.val_injective N⟩ =
      Ico a N := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_Ico]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨hv, ZMod.val_lt v⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(j : ZMod N), by rw [ZMod.val_cast_of_lt h2]; exact h1, ZMod.val_cast_of_lt h2⟩
  rw [← card_map, this, Nat.card_Ico]

include hNn in
theorem B1_le (h100 : 100 ≤ n) (hN7 : N ≤ n + 7) (s0 : ℕ) (hs : s0 = 1 ∨ s0 = 2 ∨ s0 = 3) (b : ZMod N) :
    (univ.filter (fun x : ZMod N => n ≤ x.val ∧
      ((s0 : ZMod N) * x + b).val ∈ ({19, 39, 59, 79} : Finset ℕ))).card ≤ 1 := by
  rw [card_le_one]
  intro x1 h1 x2 h2
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at h1 h2
  have e1 := ZMod.natCast_zmod_val ((s0 : ZMod N) * x1 + b)
  have e2 := ZMod.natCast_zmod_val ((s0 : ZMod N) * x2 + b)
  have ex1 := ZMod.natCast_zmod_val x1
  have ex2 := ZMod.natCast_zmod_val x2
  have l1 := ZMod.val_lt x1
  have l2 := ZMod.val_lt x2
  apply ZMod.val_injective N
  generalize ((s0 : ZMod N) * x1 + b).val = v1 at e1 h1
  generalize ((s0 : ZMod N) * x2 + b).val = v2 at e2 h2
  generalize hu1 : x1.val = u1 at ex1 l1 h1 ⊢
  generalize hu2 : x2.val = u2 at ex2 l2 h2 ⊢
  have key : ((((v1 : ℤ) - v2 - (s0 : ℤ) * ((u1 : ℤ) - u2)) : ℤ) : ZMod N) = 0 := by
    push_cast
    rw [e1, e2, ex1, ex2]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at key
  have hz := Int.eq_zero_of_abs_lt_dvd key (by
    rw [abs_lt]; rcases hs with rfl | rfl | rfl <;> constructor <;> push_cast <;> omega)
  rcases hs with rfl | rfl | rfl <;> push_cast at hz <;> omega

include hNn in
theorem Cu_card (h100 : 100 ≤ n) (hN7 : N ≤ n + 7) (s0 : ℕ) (hs : s0 = 1 ∨ s0 = 2 ∨ s0 = 3)
    (hu : IsUnit (s0 : ZMod N)) (b : ZMod N) :
    3 ≤ (univ.filter (fun c : Fin n => ∀ r : Fin n, γ c ≠ (s0 : ZMod N) * ρ r + b)).card := by
  set s : ZMod N := (s0 : ZMod N)
  set S3 := univ.filter (fun x : ZMod N => n ≤ x.val ∧ ∃ c : Fin n, γ c = s * x + b) with hS3
  let g : ZMod N → Fin n := fun x =>
    if h : ∃ c : Fin n, γ c = s * x + b then h.choose else ⟨0, by omega⟩
  have hg : ∀ x ∈ S3, γ (g x) = s * x + b := by
    intro x hx
    have h := (mem_filter.1 hx).2.2
    simp only [g, dif_pos h]; exact h.choose_spec
  have h1 : S3.card ≤ (univ.filter (fun c : Fin n => ∀ r : Fin n, γ c ≠ s * ρ r + b)).card := by
    apply card_le_card_of_injOn g
    · intro x hx
      have hx2 := mem_coe.1 hx
      apply mem_coe.2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      intro r hr
      rw [hg x hx2] at hr
      have := hu.mul_left_cancel (add_right_cancel hr)
      have hx' := (mem_filter.1 hx2).2.1
      rw [this, ρ, ZMod.val_cast_of_lt (by omega)] at hx'
      omega
    · intro x hx x' hx' h
      have := hg x (mem_coe.1 hx)
      rw [h, hg x' (mem_coe.1 hx')] at this
      exact (hu.mul_left_cancel (add_right_cancel this)).symm
  have h2 : (univ.filter (fun x : ZMod N => n ≤ x.val)).card ≤ S3.card + 1 + (N - (n + 4)) := by
    calc _ ≤ (S3 ∪ univ.filter (fun x : ZMod N => n ≤ x.val ∧
            (s * x + b).val ∈ ({19, 39, 59, 79} : Finset ℕ)) ∪
            univ.filter (fun x : ZMod N => n + 4 ≤ (s * x + b).val)).card := by
          apply card_le_card
          intro x hx
          have hx' := (mem_filter.1 hx).2
          rcases cover hNn h100 (s * x + b) with h | h | h
          · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hx', h⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hx', h⟩))
          · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
      _ ≤ _ := by
          refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
            (add_le_add le_rfl (B1_le hNn h100 hN7 s0 hs b))) ?_)
          calc _ ≤ (univ.filter (fun v : ZMod N => n + 4 ≤ v.val)).card := by
                apply card_le_card_of_injOn (fun x => s * x + b)
                · intro x hx
                  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hx)).2⟩)
                · intro x _ x' _ h; exact hu.mul_left_cancel (add_right_cancel h)
            _ = N - (n + 4) := card_val_ge _ (by omega)
  rw [card_val_ge _ (by omega)] at h2
  omega

include hNn in
theorem pm_iff (h100 : 100 ≤ n) (hN7 : N ≤ n + 7) (s0 : ℕ) (hs : s0 = 1 ∨ s0 = 2 ∨ s0 = 3)
    (hu : IsUnit (s0 : ZMod N)) (b : ZMod N) (X : Finset (Cell n)) (hX : X.card ≤ 2) :
    PM (askL (s0 : ZMod N) b \ X) ↔ ∀ e ∈ X, ¬ OnL (s0 : ZMod N) b e := by
  have hCu := Cu_card hNn h100 hN7 s0 hs hu b
  set s : ZMod N := (s0 : ZMod N)
  constructor
  · rintro ⟨p, hp⟩ e he hon
    have h1 := mem_sdiff.1 (hp e.1)
    have h2 := (mem_filter.1 h1.1).2 ⟨e.2, hon⟩
    have h3 : p e.1 = e.2 := γ_inj hNn (h2.trans hon.symm)
    apply h1.2
    rw [h3]; exact he
  · intro hX0
    set Rcov := univ.filter (fun r : Fin n => ∃ c : Fin n, γ c = s * ρ r + b) with hRcov
    let lc : Fin n → Fin n := fun r =>
      if h : ∃ c : Fin n, γ c = s * ρ r + b then h.choose else r
    have hlc : ∀ r ∈ Rcov, γ (lc r) = s * ρ r + b := by
      intro r hr; have h := (mem_filter.1 hr).2; simp only [lc, dif_pos h]; exact h.choose_spec
    set Ru := univ.filter (fun r : Fin n => ¬ ∃ c : Fin n, γ c = s * ρ r + b) with hRu
    set Cu := univ.filter (fun c : Fin n => ∀ r : Fin n, γ c ≠ s * ρ r + b) with hCu'
    have lc_inj : Set.InjOn lc Rcov := by
      intro r hr r' hr' h
      have := hlc r hr; rw [h, hlc r' hr'] at this
      exact ρ_inj hNn (hu.mul_left_cancel (add_right_cancel this)).symm
    have hcard : Ru.card = Cu.card := by
      have e1 : Rcov.card + Ru.card = n := by
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
          (p := fun r : Fin n => ∃ c : Fin n, γ c = s * ρ r + b)
        rw [card_univ, Fintype.card_fin] at this
        exact this
      have e2 : (Rcov.image lc).card + Cu.card = n := by
        have : Cu = univ \ Rcov.image lc := by
          ext c
          simp only [hCu', mem_filter, mem_univ, true_and, mem_sdiff, mem_image]
          constructor
          · rintro h ⟨r, hr, rfl⟩; exact h r (hlc r hr)
          · intro h r hr
            have hr2 : r ∈ Rcov := mem_filter.2 ⟨mem_univ _, ⟨c, hr⟩⟩
            exact h ⟨r, hr2, γ_inj hNn ((hlc r hr2).trans hr.symm)⟩
        rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        have := card_le_univ (Rcov.image lc)
        simp only [Fintype.card_fin] at this
        omega
      rw [card_image_of_injOn lc_inj] at e2
      omega
    obtain ⟨β, hβC, hβinj, hβX⟩ := block Ru Cu hcard hCu X hX (⟨0, by omega⟩ : Fin n)
    have hRu : ∀ r, r ∉ Rcov → r ∈ Ru := by
      intro r hr
      exact mem_filter.2 ⟨mem_univ _, fun h => hr (mem_filter.2 ⟨mem_univ _, h⟩)⟩
    let f : Fin n → Fin n := fun r => if r ∈ Rcov then lc r else β r
    have mixed : ∀ r r', r ∈ Rcov → r' ∉ Rcov → lc r ≠ β r' := by
      intro r r' hr hr' h
      have := (mem_filter.1 (hβC r' (hRu r' hr'))).2 r
      exact this (by rw [← h]; exact hlc r hr)
    have finj : Function.Injective f := by
      intro r r' h
      by_cases hr : r ∈ Rcov <;> by_cases hr' : r' ∈ Rcov
      · simp only [f, if_pos hr, if_pos hr'] at h; exact lc_inj hr hr' h
      · simp only [f, if_pos hr, if_neg hr'] at h; exact absurd h (mixed r r' hr hr')
      · simp only [f, if_neg hr, if_pos hr'] at h; exact absurd h.symm (mixed r' r hr' hr)
      · simp only [f, if_neg hr, if_neg hr'] at h; exact hβinj (hRu r hr) (hRu r' hr') h
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj), fun r => ?_⟩
    simp only [Equiv.ofBijective_apply]
    by_cases hr : r ∈ Rcov
    · simp only [f, if_pos hr]
      exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, fun _ => hlc r hr⟩,
        fun hm => hX0 _ hm (hlc r hr)⟩
    · simp only [f, if_neg hr]
      exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _,
        fun hc => (hr (mem_filter.2 ⟨mem_univ r, hc⟩)).elim⟩, hβX r (hRu r hr)⟩

include hNn in
theorem two_lines (j l : ℕ) (hjl : j < l) (hu : IsUnit ((l - j : ℕ) : ZMod N))
    (e e' : Cell n)
    (h1 : OnL ((j + 1 : ℕ) : ZMod N) (γ e'.2 - ((j + 1 : ℕ) : ZMod N) * ρ e'.1) e)
    (h2 : OnL ((l + 1 : ℕ) : ZMod N) (γ e'.2 - ((l + 1 : ℕ) : ZMod N) * ρ e'.1) e) :
    e = e' := by
  unfold OnL at h1 h2
  have h3 : ((l - j : ℕ) : ZMod N) * (ρ e.1 - ρ e'.1) = 0 := by
    rw [Nat.cast_sub hjl.le]
    push_cast at h1 h2
    linear_combination h1 - h2
  have h4 := sub_eq_zero.1 ((hu.mul_right_eq_zero).1 h3)
  have h5 : e.1 = e'.1 := ρ_inj hNn h4
  have h6 : (γ e.2 : ZMod N) = γ e'.2 := by rw [h1, h4]; ring
  exact Prod.ext h5 (γ_inj hNn h6)

end UB

def askU (n N : ℕ) [NeZero N] (i : Fin (3 * n + 21)) : Finset (Cell n) :=
  if h : ∃ p : ℕ × ZMod N, p.1 < 3 ∧ p.1 * N + p.2.val = i.val then
    askL ((h.choose.1 + 1 : ℕ) : ZMod N) h.choose.2 else ∅

theorem askU_eq (n N : ℕ) [NeZero N] (j : ℕ) (hj : j < 3) (b : ZMod N) (i : Fin (3 * n + 21))
    (hi : i.val = j * N + b.val) : askU n N i = askL ((j + 1 : ℕ) : ZMod N) b := by
  have h : ∃ p : ℕ × ZMod N, p.1 < 3 ∧ p.1 * N + p.2.val = i.val := ⟨(j, b), hj, hi.symm⟩
  unfold askU
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  have hb := ZMod.val_lt b
  have hb' := ZMod.val_lt h.choose.2
  have e : h.choose.1 = j ∧ h.choose.2.val = b.val := by
    have h2' : h.choose.1 * N + h.choose.2.val = j * N + b.val := h2.trans hi
    clear h2
    generalize h.choose.1 = a at h1 h2' ⊢
    generalize h.choose.2.val = c at hb' h2' ⊢
    interval_cases a <;> interval_cases j <;> omega
  rw [e.1, ZMod.val_injective N e.2]

theorem upper (n : ℕ) (h100 : 100 ≤ n) : ∃ (ask : Fin (3*n+21) → Finset (Cell n))
    (decode : (Fin (3*n+21) → Bool) → Finset (Cell n)),
    ∀ X : Finset (Cell n), X.card ≤ 2 → decode (fun i => decide (PM (ask i \ X))) = X := by
  obtain ⟨k, hk4, hk7, hodd, h3⟩ : ∃ k, 4 ≤ k ∧ k ≤ 7 ∧ (n + k) % 2 = 1 ∧ (n + k) % 3 ≠ 0 := by
    rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5)
      with h | h | h | h | h | h
    · exact ⟨5, by omega, by omega, by omega, by omega⟩
    · exact ⟨4, by omega, by omega, by omega, by omega⟩
    · exact ⟨5, by omega, by omega, by omega, by omega⟩
    · exact ⟨4, by omega, by omega, by omega, by omega⟩
    · exact ⟨7, by omega, by omega, by omega, by omega⟩
    · exact ⟨6, by omega, by omega, by omega, by omega⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = n + k := ⟨_, rfl⟩
  haveI : NeZero N := ⟨by omega⟩
  have hNn : n + 4 ≤ N := by omega
  have hN7 : N ≤ n + 7 := by omega
  have hunit : ∀ j : ℕ, j = 1 ∨ j = 2 ∨ j = 3 → IsUnit ((j : ℕ) : ZMod N) := by
    intro j hj
    rw [ZMod.isUnit_iff_coprime]
    rcases hj with rfl | rfl | rfl
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega))
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
  have hline : ∀ X Y : Finset (Cell n), X.card ≤ 2 → Y.card ≤ 2 →
      (∀ i, PM (askU n N i \ X) ↔ PM (askU n N i \ Y)) →
      ∀ j, j < 3 → ∀ b : ZMod N, ((∀ e ∈ X, ¬ OnL ((j + 1 : ℕ) : ZMod N) b e) ↔
        (∀ e ∈ Y, ¬ OnL ((j + 1 : ℕ) : ZMod N) b e)) := by
    intro X Y hX hY h j hj b
    have hs : j + 1 = 1 ∨ j + 1 = 2 ∨ j + 1 = 3 := by omega
    have hi : j * N + b.val < 3 * n + 21 := by
      have := ZMod.val_lt b
      have : j * N ≤ 2 * N := Nat.mul_le_mul_right _ (by omega)
      omega
    have e := askU_eq n N j hj b ⟨j * N + b.val, hi⟩ rfl
    have := h ⟨j * N + b.val, hi⟩
    rw [e, pm_iff hNn h100 hN7 (j+1) hs (hunit _ hs) b X hX,
      pm_iff hNn h100 hN7 (j+1) hs (hunit _ hs) b Y hY] at this
    exact this
  have hsub : ∀ X Y : Finset (Cell n), X.card ≤ 2 → Y.card ≤ 2 →
      (∀ i, PM (askU n N i \ X) ↔ PM (askU n N i \ Y)) → Y ⊆ X := by
    intro X Y hX hY h e' he'
    have get : ∀ j, j < 3 → ∃ e ∈ X, OnL ((j + 1 : ℕ) : ZMod N)
        (γ e'.2 - ((j + 1 : ℕ) : ZMod N) * ρ e'.1) e := by
      intro j hj
      have := (hline X Y hX hY h j hj (γ e'.2 - ((j + 1 : ℕ) : ZMod N) * ρ e'.1))
      by_contra hne
      push Not at hne
      have hY' := this.1 hne e' he'
      exact hY' (by unfold OnL; ring)
    obtain ⟨e0, he0, h0⟩ := get 0 (by norm_num)
    obtain ⟨e1, he1, h1⟩ := get 1 (by norm_num)
    obtain ⟨e2, he2, h2⟩ := get 2 (by norm_num)
    have u1 : IsUnit (((1 - 0 : ℕ)) : ZMod N) := hunit 1 (by norm_num)
    have u2 : IsUnit (((2 - 0 : ℕ)) : ZMod N) := hunit 2 (by norm_num)
    have u3 : IsUnit (((2 - 1 : ℕ)) : ZMod N) := hunit 1 (by norm_num)
    by_cases h01 : e0 = e1
    · rw [← two_lines hNn 0 1 (by norm_num) u1 e0 e' h0 (by rw [h01]; exact h1)]; exact he0
    by_cases h02 : e0 = e2
    · rw [← two_lines hNn 0 2 (by norm_num) u2 e0 e' h0 (by rw [h02]; exact h2)]; exact he0
    by_cases h12 : e1 = e2
    · rw [← two_lines hNn 1 2 (by norm_num) u3 e1 e' h1 (by rw [h12]; exact h2)]; exact he1
    exfalso
    have : ({e0, e1, e2} : Finset (Cell n)).card ≤ X.card := card_le_card (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption)
    rw [card_eq_three.2 ⟨e0, e1, e2, h01, h02, h12, rfl⟩] at this
    omega
  refine ⟨askU n N, fun y => if h : ∃ X : Finset (Cell n), X.card ≤ 2 ∧
      (fun i => decide (PM (askU n N i \ X))) = y then h.choose else ∅, ?_⟩
  intro X hX
  have h : ∃ Z : Finset (Cell n), Z.card ≤ 2 ∧
      (fun i => decide (PM (askU n N i \ Z))) = (fun i => decide (PM (askU n N i \ X))) :=
    ⟨X, hX, rfl⟩
  simp only [dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  have hiff : ∀ i, PM (askU n N i \ h.choose) ↔ PM (askU n N i \ X) :=
    fun i => decide_eq_decide.1 (congrFun h2 i)
  exact Subset.antisymm (hsub X _ hX h1 (fun i => (hiff i).symm)) (hsub _ X h1 hX hiff)

end

end PEqualNP.Outside.L_pcx_533

theorem PEqualNP.Outside.L_pcx_533 : (letI : ∀ a : Prop, Decidable a := Classical.propDecidable
∀ n : Nat, 0 < n →
  let E := Fin n × Fin n
  let pm := fun A : Finset E => ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A
  let recover := fun m : Nat =>
    ∃ (ask : Fin m → Finset E) (decode : (Fin m → Bool) → Finset E),
      ∀ X : Finset E, X.card ≤ 2 →
        decode (fun i => decide (pm (ask i \ X))) = X
  (∀ m : Nat, recover m → (3*n-m)^3 ≤ 8000*n^2) ∧
    (100 ≤ n → recover (3*n+21))) := by
  intro n hn E pm recover
  refine ⟨?_, ?_⟩
  · intro m hm
    obtain ⟨ask, decode, h⟩ := hm
    apply PEqualNP.Outside.L_pcx_533.lower_main ask ?_ hn
    intro X Y hX hY hXY
    rw [← h X hX, ← h Y hY]
    congr 1
    funext i
    rw [decide_eq_decide]
    convert hXY i <;> simp only [pm, PEqualNP.Outside.L_pcx_533.PM, Finset.mem_sdiff]
  · intro h100
    obtain ⟨ask, decode, h⟩ := PEqualNP.Outside.L_pcx_533.upper n h100
    refine ⟨ask, decode, fun X hX => ?_⟩
    convert h X hX <;> simp only [pm, PEqualNP.Outside.L_pcx_533.PM, Finset.mem_sdiff]
