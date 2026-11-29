import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1953

def Nx (N : ℕ) (x y : Fin N) : Prop := y.val = (x.val + 1) % N

def OddD {m : ℕ} (P : Fin (m+1) → Finset (Fin (2*m))) (D : Finset (Fin (2*m))) (j : Fin (m+1)) : Prop :=
  ∃ x ∈ P j, x ∈ D ∧ ∀ y ∈ P j, y ∈ D → y = x

theorem nxv {m : ℕ} (x y : Fin (2*m)) : Nx (2*m) x y ↔ (y.val = x.val + 1 ∨ (x.val + 1 = 2*m ∧ y.val = 0)) := by
  unfold Nx
  have hx := x.isLt
  by_cases h : x.val + 1 < 2*m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have h2 : x.val + 1 = 2*m := by omega
    rw [h2, Nat.mod_self]; omega

def col (m e v : ℕ) : ℕ := if v = 0 then min (e/2) (m-1) else if v = e+2 then m-1 else (v-1)/2

def w0 (m e : ℕ) (x : Fin (2*m)) : Fin m :=
  ⟨col m e x.val, by have := x.isLt; unfold col; split_ifs <;> omega⟩

theorem w0eq {m e : ℕ} (x y : Fin (2*m)) : w0 m e x = w0 m e y ↔ col m e x.val = col m e y.val := by
  rw [Fin.ext_iff]; rfl

theorem paired0 (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m) (c : Fin m) :
    ∃ x y : Fin (2*m), x ≠ y ∧ ∀ z, w0 m e z = c ↔ (z = x ∨ z = y) := by
  have hc := c.isLt
  by_cases h1 : c.val = e/2
  · refine ⟨⟨0, by omega⟩, ⟨e+1, by omega⟩, by simp [Fin.ext_iff], ?_⟩
    intro z
    have hz := z.isLt
    simp only [Fin.ext_iff, w0, col]
    split_ifs <;> omega
  · by_cases h2 : c.val = m-1
    · refine ⟨⟨e+2, by omega⟩, ⟨2*m-1, by omega⟩, by simp [Fin.ext_iff]; omega, ?_⟩
      intro z
      have hz := z.isLt
      simp only [Fin.ext_iff, w0, col]
      split_ifs <;> omega
    · refine ⟨⟨2*c.val+1, by omega⟩, ⟨2*c.val+2, by omega⟩, by simp [Fin.ext_iff], ?_⟩
      intro z
      have hz := z.isLt
      simp only [Fin.ext_iff, w0, col]
      split_ifs <;> omega

theorem chain {α : Type} (f : ℕ → α) (L R : ℕ) (h : ∀ k, L ≤ k → k < R → f k = f (k+1)) :
    ∀ k, L ≤ k → k ≤ R → f k = f L := by
  intro k
  induction k with
  | zero => intro h1 _; have : L = 0 := by omega
            subst this; rfl
  | succ k ih =>
    intro h1 h2
    by_cases hk : L ≤ k
    · rw [← h k hk (by omega), ih hk (by omega)]
    · have : L = k + 1 := by omega
      rw [this]

theorem count3 {m : ℕ} (P : Fin (m+1) → Finset (Fin (2*m)))
    (huniq : ∀ x j j', x ∈ P j → x ∈ P j' → j = j') (hcov : ∀ x, ∃ j, x ∈ P j)
    (hle2 : ∀ j, (P j).card ≤ 2) (j1 j2 j3 : Fin (m+1)) (h1 : (P j1).card = 1) (h2 : (P j2).card = 1)
    (h3 : (P j3).card = 1) (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3) : False := by
  classical
  have hsum : ∑ j, (P j).card = 2*m := by
    have : ∀ j, (P j).card = ∑ x, (if x ∈ P j then 1 else 0) := by
      intro j
      rw [Finset.sum_boole]; simp
    simp only [this]
    rw [Finset.sum_comm]
    have h' : ∀ x : Fin (2*m), (∑ j : Fin (m+1), (if x ∈ P j then 1 else 0)) = 1 := by
      intro x
      rw [Finset.sum_boole]
      obtain ⟨j0, hj0⟩ := hcov x
      have : Finset.univ.filter (fun j => x ∈ P j) = {j0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => huniq x j j0 h hj0, fun h => h ▸ hj0⟩
      rw [this]; simp
    simp only [h']
    simp
  have hT : ({j1, j2, j3} : Finset (Fin (m+1))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hsub : ∑ j ∈ ({j1, j2, j3} : Finset (Fin (m+1))), (2 - (P j).card) ≤ ∑ j, (2 - (P j).card) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hT2 : ∑ j ∈ ({j1, j2, j3} : Finset (Fin (m+1))), (2 - (P j).card) = 3 := by
    rw [← hT, Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> omega
  have hadd : ∑ j, (2 - (P j).card) + ∑ j, (P j).card = 2*(m+1) := by
    rw [← Finset.sum_add_distrib]
    have : ∀ j, 2 - (P j).card + (P j).card = 2 := fun j => by have := hle2 j; omega
    simp only [this]
    simp [mul_comm]
  omega


def Hyp (m e : ℕ) (P : Fin (m+1) → Finset (Fin (2*m))) : Prop :=
  (∀ x j j', x ∈ P j → x ∈ P j' → j = j') ∧
  (∀ j, (P j).card ≤ 1 ∨ ∃ x y, Nx (2*m) x y ∧ x ∈ P j ∧ y ∈ P j ∧ ∀ z ∈ P j, z = x ∨ z = y) ∧
  (∀ x y, w0 m e x = w0 m e y → x ≠ y → ∃ j, x ∈ P j ∧ y ∉ P j) ∧
  (∀ D : Finset (Fin (2*m)), (∀ x y, w0 m e x = w0 m e y → x ∈ D → y ∈ D) → D.Nonempty →
    ∃ j1 j2, j1 ≠ j2 ∧ OddD P D j1 ∧ OddD P D j2)

def Dom {m : ℕ} (P : Fin (m+1) → Finset (Fin (2*m))) (a b : ℕ) : Prop :=
  ∃ j, ∃ x ∈ P j, ∃ y ∈ P j, x.val = a ∧ y.val = b

def Sing {m : ℕ} (P : Fin (m+1) → Finset (Fin (2*m))) (a : ℕ) : Prop :=
  ∃ j x, P j = {x} ∧ x.val = a

theorem Dsymm {m : ℕ} {P : Fin (m+1) → Finset (Fin (2*m))} {a b : ℕ} (h : Dom P a b) : Dom P b a := by
  obtain ⟨j, x, hx, y, hy, h1, h2⟩ := h
  exact ⟨j, y, hy, x, hx, h2, h1⟩

theorem partner0 (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m) (x : Fin (2*m)) :
    ∃ y, y ≠ x ∧ w0 m e y = w0 m e x := by
  obtain ⟨u, v, huv, h⟩ := paired0 m e hm he he4 (w0 m e x)
  rcases (h x).mp rfl with rfl | rfl
  · exact ⟨v, Ne.symm huv, (h v).mpr (Or.inr rfl)⟩
  · exact ⟨u, huv, (h u).mpr (Or.inl rfl)⟩

theorem hle2 {m e : ℕ} {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P) (j : Fin (m+1)) :
    (P j).card ≤ 2 := by
  classical
  rcases h.2.1 j with h1 | ⟨x, y, _, _, _, h3⟩
  · omega
  · have : P j ⊆ {x, y} := by
      intro z hz; rcases h3 z hz with rfl | rfl <;> simp
    exact le_trans (Finset.card_le_card this) Finset.card_le_two

theorem hcov (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m)
    {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P) (x : Fin (2*m)) : ∃ j, x ∈ P j := by
  obtain ⟨y, hyx, hy⟩ := partner0 m e hm he he4 x
  obtain ⟨j, hj, _⟩ := h.2.2.1 x y hy.symm (Ne.symm hyx)
  exact ⟨j, hj⟩

theorem nself {m : ℕ} (hm : 3 ≤ m) (u : Fin (2*m)) : ¬ Nx (2*m) u u := by
  rw [nxv]; omega

theorem Lforb (m e : ℕ) {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P) (a b : ℕ)
    (hc : col m e a = col m e b) (hab : a ≠ b) : ¬ Dom P a b := by
  rintro ⟨j, x, hx, y, hy, rfl, rfl⟩
  obtain ⟨j', hj', hy'⟩ := h.2.2.1 x y ((w0eq x y).mpr hc) (fun h' => hab (by rw [h']))
  have := h.1 x j j' hx hj'
  subst this
  exact hy' hy

theorem Locc (m e : ℕ) {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P) (a b c : ℕ)
    (h1 : Dom P a b) (h2 : Dom P b c) (hab : a ≠ b) (hcb : c ≠ b) : a = c := by
  obtain ⟨j1, x1, hx1, y1, hy1, rfl, rfl⟩ := h1
  obtain ⟨j2, x2, hx2, y2, hy2, hxy, rfl⟩ := h2
  have hx2e : x2 = y1 := Fin.ext hxy
  subst hx2e
  have := h.1 x2 j1 j2 hy1 hx2
  subst this
  rcases h.2.1 j1 with hc | ⟨u, v, _, _, _, h3⟩
  · have := Finset.card_le_one.mp hc x1 hx1 x2 hy1
    exact absurd (by rw [this]) hab
  · rcases h3 x1 hx1 with rfl | rfl <;> rcases h3 x2 hy1 with h4 | h4 <;> rcases h3 y2 hy2 with h5 | h5 <;>
      subst h4 <;> subst h5 <;> first | rfl | exact absurd rfl hab | exact absurd rfl hcb

theorem Lsing (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m)
    {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P) (a r l : ℕ) (ha : a < 2*m)
    (hr : ∀ b, b < 2*m → (b = a + 1 ∨ (a + 1 = 2*m ∧ b = 0)) → b = r)
    (hl : ∀ b, b < 2*m → (a = b + 1 ∨ (b + 1 = 2*m ∧ a = 0)) → b = l)
    (h1 : ¬ Dom P a r) (h2 : ¬ Dom P l a) : Sing P a := by
  obtain ⟨j, hj⟩ := hcov m e hm he he4 h ⟨a, ha⟩
  rcases h.2.1 j with hc | ⟨u, v, huv, hu, hv, h3⟩
  · refine ⟨j, ⟨a, ha⟩, ?_, rfl⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨hj, fun z hz => Finset.card_le_one.mp hc z hz _ hj⟩
  · rw [nxv] at huv
    rcases h3 _ hj with h4 | h4
    · subst h4
      exact absurd ⟨j, _, hu, v, hv, rfl, (hr v.val v.isLt huv).symm ▸ rfl⟩ h1
    · subst h4
      exact absurd ⟨j, u, hu, _, hv, hl u.val u.isLt huv, rfl⟩ h2

theorem Lthree (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m)
    {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P) (a b c : ℕ)
    (ha : Sing P a) (hb : Sing P b) (hc : Sing P c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨ja, xa, hja, rfl⟩ := ha
  obtain ⟨jb, xb, hjb, rfl⟩ := hb
  obtain ⟨jc, xc, hjc, rfl⟩ := hc
  have hne : ∀ j j' x x', P j = {x} → P j' = {x'} → x.val ≠ x'.val → j ≠ j' := by
    intro j j' x x' h1 h2 h3 h4
    subst h4
    rw [h1] at h2
    exact h3 (by rw [Finset.singleton_inj.mp h2])
  exact count3 P h.1 (hcov m e hm he he4 h) (hle2 h) ja jb jc (by rw [hja]; rfl) (by rw [hjb]; rfl)
    (by rw [hjc]; rfl) (hne _ _ _ _ hja hjb hab) (hne _ _ _ _ hja hjc hac) (hne _ _ _ _ hjb hjc hbc)

theorem Lconcl (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m)
    {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P) (a b : ℕ)
    (ha : Sing P a) (hb : Sing P b) (hab : a ≠ b) :
    ∀ x : Fin (2*m), (∃ j, P j = {x}) ↔ (x.val = a ∨ x.val = b) := by
  intro x
  constructor
  · rintro ⟨j, hj⟩
    by_contra hx
    push_neg at hx
    exact Lthree m e hm he he4 h x.val a b ⟨j, x, hj, rfl⟩ ha hb hx.1 hx.2 hab
  · rintro (hx | hx)
    · obtain ⟨j, y, hj, hy⟩ := ha
      exact ⟨j, by rw [hj, Fin.ext (hy.trans hx.symm)]⟩
    · obtain ⟨j, y, hj, hy⟩ := hb
      exact ⟨j, by rw [hj, Fin.ext (hy.trans hx.symm)]⟩

theorem Lfour (m e : ℕ) {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P)
    (a1 b1 a2 b2 : ℕ) (h1 : Dom P a1 b1) (h2 : Dom P a2 b2) (h1n : a1 ≠ b1) (h2n : a2 ≠ b2)
    (D : Finset (Fin (2*m))) (hD : ∀ x, x ∈ D ↔ (x.val = a1 ∨ x.val = b1 ∨ x.val = a2 ∨ x.val = b2))
    (hcl : ∀ x y, w0 m e x = w0 m e y → x ∈ D → y ∈ D) (hne : D.Nonempty) : False := by
  obtain ⟨j1, _, _, ⟨x, hx, hxD, hxu⟩, _⟩ := h.2.2.2 D hcl hne
  have key : ∀ a b, Dom P a b → a ≠ b → (∀ z : Fin (2*m), z.val = a ∨ z.val = b → z ∈ D) →
      x.val = a ∨ x.val = b → False := by
    rintro a b ⟨j, p, hp, q, hq, rfl, rfl⟩ hpq hDab hxab
    rcases hxab with hxa | hxb
    · have hpx : p = x := Fin.ext hxa.symm
      subst hpx
      have := h.1 p j j1 hp hx
      subst this
      have := hxu q hq (hDab q (Or.inr rfl))
      exact hpq (by rw [this])
    · have hqx : q = x := Fin.ext hxb.symm
      subst hqx
      have := h.1 q j j1 hq hx
      subst this
      have := hxu p hp (hDab p (Or.inl rfl))
      exact hpq (by rw [this])
  rcases (hD x).mp hxD with hx1 | hx1 | hx1 | hx1
  · exact key a1 b1 h1 h1n (fun z hz => (hD z).mpr (by tauto)) (Or.inl hx1)
  · exact key a1 b1 h1 h1n (fun z hz => (hD z).mpr (by tauto)) (Or.inr hx1)
  · exact key a2 b2 h2 h2n (fun z hz => (hD z).mpr (by tauto)) (Or.inl hx1)
  · exact key a2 b2 h2 h2n (fun z hz => (hD z).mpr (by tauto)) (Or.inr hx1)

theorem Lodd (m e : ℕ) (hm : 3 ≤ m) {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P)
    (D : Finset (Fin (2*m))) (j : Fin (m+1)) (hodd : OddD P D j)
    (hcross : ∀ u v : Fin (2*m), Nx (2*m) u v → u ∈ P j → v ∈ P j → (u ∈ D ↔ v ∈ D)) :
    ∃ x, P j = {x} ∧ x ∈ D := by
  obtain ⟨x, hx, hxD, hxu⟩ := hodd
  refine ⟨x, ?_, hxD⟩
  rcases h.2.1 j with hc | ⟨u, v, huv, hu, hv, h3⟩
  · rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨hx, fun z hz => Finset.card_le_one.mp hc z hz _ hx⟩
  · exfalso
    have hcr := hcross u v huv hu hv
    have hboth : u ∈ D ∧ v ∈ D := by
      rcases h3 x hx with rfl | rfl
      · exact ⟨hxD, hcr.mp hxD⟩
      · exact ⟨hcr.mpr hxD, hxD⟩
    have e1 := hxu u hu hboth.1
    have e2 := hxu v hv hboth.2
    rw [e1, e2] at huv
    exact nself hm x huv

theorem singA1 (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m)
    {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P) (hJa : Dom P (2*m-1) 0)
    (hc : e ≠ 2*m-4 ∨ ¬ Dom P (e+1) (e+2)) : Sing P (2*m-2) := by
  apply Lsing m e hm he he4 h (2*m-2) (2*m-1) (2*m-3) (by omega) (by intro b hb1 hb; omega) (by intro b hb1 hb; omega)
  · intro hd
    have := Locc m e h _ _ _ hd hJa (by omega) (by omega)
    omega
  · intro hd
    by_cases he' : e = 2*m-4
    · rcases hc with hc | hc
      · exact hc he'
      · rw [show e + 1 = 2*m-3 by omega, show e + 2 = 2*m-2 by omega] at hc
        exact hc hd
    · exact Lforb m e h _ _ (by unfold col; split_ifs <;> omega) (by omega) hd

theorem singA2 (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m)
    {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P) (hJa : Dom P (2*m-1) 0)
    (hc : e ≠ 0 ∨ ¬ Dom P (e+1) (e+2)) : Sing P 1 := by
  apply Lsing m e hm he he4 h 1 2 0 (by omega) (by intro b hb1 hb; omega) (by intro b hb1 hb; omega)
  · intro hd
    by_cases he' : e = 0
    · rcases hc with hc | hc
      · exact hc he'
      · rw [he'] at hc
        exact hc hd
    · exact Lforb m e h _ _ (by unfold col; split_ifs <;> omega) (by omega) hd
  · intro hd
    have := Locc m e h _ _ _ (Dsymm hd) (Dsymm hJa) (by omega) (by omega)
    omega

theorem singB1 (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m)
    {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P) (hJb : Dom P (e+1) (e+2))
    (hc : e ≠ 0 ∨ ¬ Dom P (2*m-1) 0) : Sing P e := by
  by_cases he' : e = 0
  · apply Lsing m e hm he he4 h e (e+1) (2*m-1) (by omega) (by intro b hb1 hb; omega) (by intro b hb1 hb; omega)
    · intro hd
      have := Locc m e h _ _ _ hd hJb (by omega) (by omega)
      omega
    · intro hd
      rcases hc with hc | hc
      · exact hc he'
      · rw [he'] at hd; exact hc hd
  · apply Lsing m e hm he he4 h e (e+1) (e-1) (by omega) (by intro b hb1 hb; omega) (by intro b hb1 hb; omega)
    · intro hd
      have := Locc m e h _ _ _ hd hJb (by omega) (by omega)
      omega
    · intro hd
      exact Lforb m e h _ _ (by unfold col; split_ifs <;> omega) (by omega) hd

theorem singB2 (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m)
    {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P) (hJb : Dom P (e+1) (e+2))
    (hc : e ≠ 2*m-4 ∨ ¬ Dom P (2*m-1) 0) : Sing P (e+3) := by
  by_cases he' : e = 2*m-4
  · apply Lsing m e hm he he4 h (e+3) 0 (e+2) (by omega) (by intro b hb1 hb; omega) (by intro b hb1 hb; omega)
    · intro hd
      rcases hc with hc | hc
      · exact hc he'
      · rw [show e + 3 = 2*m-1 by omega] at hd; exact hc hd
    · intro hd
      have := Locc m e h _ _ _ (Dsymm hd) (Dsymm hJb) (by omega) (by omega)
      omega
  · apply Lsing m e hm he he4 h (e+3) (e+4) (e+2) (by omega) (by intro b hb1 hb; omega) (by intro b hb1 hb; omega)
    · intro hd
      exact Lforb m e h _ _ (by unfold col; split_ifs <;> omega) (by omega) hd
    · intro hd
      have := Locc m e h _ _ _ (Dsymm hd) (Dsymm hJb) (by omega) (by omega)
      omega

theorem onlyif (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m)
    {P : Fin (m+1) → Finset (Fin (2*m))} (h : Hyp m e P) :
    (∀ x : Fin (2*m), (∃ j, P j = {x}) ↔ (x.val = 2*m-2 ∨ x.val = 1)) ∨
    (∀ x : Fin (2*m), (∃ j, P j = {x}) ↔ (x.val = e ∨ x.val = e+3)) := by
  classical
  by_cases hJa : Dom P (2*m-1) 0 <;> by_cases hJb : Dom P (e+1) (e+2)
  · exfalso
    exact Lfour m e h (e+1) (e+2) (2*m-1) 0 hJb hJa (by omega) (by omega)
      (Finset.univ.filter (fun x : Fin (2*m) => x.val = e+1 ∨ x.val = e+2 ∨ x.val = 2*m-1 ∨ x.val = 0))
      (by intro x; simp)
      (by
        intro x y hxy hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [w0eq] at hxy
        have := x.isLt
        have := y.isLt
        unfold col at hxy
        split_ifs at hxy <;> omega)
      ⟨⟨0, by omega⟩, by simp⟩
  · left
    exact Lconcl m e hm he he4 h _ _ (singA1 m e hm he he4 h hJa (Or.inr hJb))
      (singA2 m e hm he he4 h hJa (Or.inr hJb)) (by omega)
  · right
    exact Lconcl m e hm he he4 h _ _ (singB1 m e hm he he4 h hJb (Or.inr hJa))
      (singB2 m e hm he he4 h hJb (Or.inr hJa)) (by omega)
  · exfalso
    let D1 := Finset.univ.filter (fun x : Fin (2*m) => x.val ≤ e+1)
    let D2 := Finset.univ.filter (fun x : Fin (2*m) => e+2 ≤ x.val)
    have hcl1 : ∀ x y, w0 m e x = w0 m e y → x ∈ D1 → y ∈ D1 := by
      intro x y hxy hx
      simp only [D1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [w0eq] at hxy
      have := x.isLt
      have := y.isLt
      unfold col at hxy
      split_ifs at hxy <;> omega
    have hcl2 : ∀ x y, w0 m e x = w0 m e y → x ∈ D2 → y ∈ D2 := by
      intro x y hxy hx
      simp only [D2, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [w0eq] at hxy
      have := x.isLt
      have := y.isLt
      unfold col at hxy
      split_ifs at hxy <;> omega
    have hk : ∀ j (u v : Fin (2*m)), u ∈ P j → v ∈ P j → Nx (2*m) u v →
        ¬(u.val = e+1 ∧ v.val = e+2) ∧ ¬(u.val = 2*m-1 ∧ v.val = 0) ∧
        (v.val = u.val + 1 ∨ (u.val + 1 = 2*m ∧ v.val = 0)) := by
      intro j u v hu hv huv
      refine ⟨fun ⟨h1, h2⟩ => hJb ⟨j, u, hu, v, hv, h1, h2⟩,
        fun ⟨h1, h2⟩ => hJa ⟨j, u, hu, v, hv, h1, h2⟩, (nxv u v).mp huv⟩
    have hcr1 : ∀ j (u v : Fin (2*m)), Nx (2*m) u v → u ∈ P j → v ∈ P j → (u ∈ D1 ↔ v ∈ D1) := by
      intro j u v huv hu hv
      obtain ⟨k1, k2, k3⟩ := hk j u v hu hv huv
      simp only [D1, Finset.mem_filter, Finset.mem_univ, true_and]
      have := u.isLt
      have := v.isLt
      constructor <;> intro <;> omega
    have hcr2 : ∀ j (u v : Fin (2*m)), Nx (2*m) u v → u ∈ P j → v ∈ P j → (u ∈ D2 ↔ v ∈ D2) := by
      intro j u v huv hu hv
      obtain ⟨k1, k2, k3⟩ := hk j u v hu hv huv
      simp only [D2, Finset.mem_filter, Finset.mem_univ, true_and]
      have := u.isLt
      have := v.isLt
      constructor <;> intro <;> omega
    obtain ⟨j1, j2, h12, o1, o2⟩ := h.2.2.2 D1 hcl1 ⟨⟨0, by omega⟩, by simp [D1]⟩
    obtain ⟨j3, _, _, o3, _⟩ := h.2.2.2 D2 hcl2 ⟨⟨2*m-1, by omega⟩, by simp [D2]; omega⟩
    obtain ⟨x1, hx1, hx1D⟩ := Lodd m e hm h D1 j1 o1 (hcr1 j1)
    obtain ⟨x2, hx2, hx2D⟩ := Lodd m e hm h D1 j2 o2 (hcr1 j2)
    obtain ⟨x3, hx3, hx3D⟩ := Lodd m e hm h D2 j3 o3 (hcr2 j3)
    have hne : ∀ j j' (x x' : Fin (2*m)), P j = {x} → P j' = {x'} → x ∈ D1 → x' ∈ D2 → j ≠ j' := by
      intro j j' x x' h1 h2 h3 h4 h5
      subst h5
      rw [h1] at h2
      have := Finset.singleton_inj.mp h2
      subst this
      simp only [D1, D2, Finset.mem_filter, Finset.mem_univ, true_and] at h3 h4
      omega
    exact count3 P h.1 (hcov m e hm he he4 h) (hle2 h) j1 j2 j3 (by rw [hx1]; rfl) (by rw [hx2]; rfl)
      (by rw [hx3]; rfl) h12 (hne _ _ _ _ hx1 hx3 hx1D hx3D) (hne _ _ _ _ hx2 hx3 hx2D hx3D)

def sA (m v : ℕ) : ℕ := if v = 2*m-2 then 0 else if v = 1 then 1 else if v = 2*m-1 ∨ v = 0 then 2 else v/2 + 2

def sigA (m : ℕ) (x : Fin (2*m)) : Fin (m+1) := ⟨min (sA m x.val) m, by omega⟩

def sB (m e v : ℕ) : ℕ := if v = e then 0 else if v = e+3 then 1 else if v = e+1 ∨ v = e+2 then 2 else
  if v < e then v/2 + 3 else v/2 + 1

def sigB (m e : ℕ) (x : Fin (2*m)) : Fin (m+1) := ⟨min (sB m e x.val) m, by omega⟩

theorem sigA_eq {m : ℕ} (x y : Fin (2*m)) : sigA m x = sigA m y ↔ min (sA m x.val) m = min (sA m y.val) m := by
  rw [Fin.ext_iff]; rfl

theorem sigA_eqj {m : ℕ} (x : Fin (2*m)) (j : Fin (m+1)) : sigA m x = j ↔ min (sA m x.val) m = j.val := by
  rw [Fin.ext_iff]; rfl

theorem sigB_eq {m e : ℕ} (x y : Fin (2*m)) : sigB m e x = sigB m e y ↔ min (sB m e x.val) m = min (sB m e y.val) m := by
  rw [Fin.ext_iff]; rfl

theorem sigB_eqj {m e : ℕ} (x : Fin (2*m)) (j : Fin (m+1)) : sigB m e x = j ↔ min (sB m e x.val) m = j.val := by
  rw [Fin.ext_iff]; rfl

theorem shapeA (m : ℕ) (hm : 3 ≤ m) (j : Fin (m+1)) :
    (∀ z z', sigA m z = j → sigA m z' = j → z = z') ∨
    ∃ x y, Nx (2*m) x y ∧ ∀ z, sigA m z = j ↔ (z = x ∨ z = y) := by
  have hj := j.isLt
  by_cases h1 : j.val ≤ 1
  · left
    intro z z' h2 h3
    rw [sigA_eqj] at h2 h3
    apply Fin.ext
    have := z.isLt
    have := z'.isLt
    unfold sA at h2 h3
    split_ifs at h2 h3 <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega
  · right
    by_cases h2 : j.val = 2
    · refine ⟨⟨2*m-1, by omega⟩, ⟨0, by omega⟩, by rw [nxv]; first | omega | (simp; omega) | simp, ?_⟩
      intro z
      rw [sigA_eqj, Fin.ext_iff, Fin.ext_iff]
      have := z.isLt
      simp only
      unfold sA
      split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega
    · refine ⟨⟨2*(j.val-2), by omega⟩, ⟨2*(j.val-2)+1, by omega⟩, by rw [nxv]; first | omega | (simp; omega) | simp, ?_⟩
      intro z
      rw [sigA_eqj, Fin.ext_iff, Fin.ext_iff]
      have := z.isLt
      simp only
      unfold sA
      split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega

theorem shapeB (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m) (j : Fin (m+1)) :
    (∀ z z', sigB m e z = j → sigB m e z' = j → z = z') ∨
    ∃ x y, Nx (2*m) x y ∧ ∀ z, sigB m e z = j ↔ (z = x ∨ z = y) := by
  have hj := j.isLt
  by_cases h1 : j.val ≤ 1
  · left
    intro z z' h2 h3
    rw [sigB_eqj] at h2 h3
    apply Fin.ext
    have := z.isLt
    have := z'.isLt
    unfold sB at h2 h3
    split_ifs at h2 h3 <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega
  · right
    by_cases h2 : j.val = 2
    · refine ⟨⟨e+1, by omega⟩, ⟨e+2, by omega⟩, by rw [nxv]; first | omega | (simp; omega) | simp, ?_⟩
      intro z
      rw [sigB_eqj, Fin.ext_iff, Fin.ext_iff]
      have := z.isLt
      simp only
      unfold sB
      split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega
    · by_cases h3 : j.val ≤ e/2 + 2
      · refine ⟨⟨2*(j.val-3), by omega⟩, ⟨2*(j.val-3)+1, by omega⟩, by rw [nxv]; first | omega | (simp; omega) | simp, ?_⟩
        intro z
        rw [sigB_eqj, Fin.ext_iff, Fin.ext_iff]
        have := z.isLt
        simp only
        unfold sB
        split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega
      · refine ⟨⟨2*(j.val-1), by omega⟩, ⟨2*(j.val-1)+1, by omega⟩, by rw [nxv]; first | omega | (simp; omega) | simp, ?_⟩
        intro z
        rw [sigB_eqj, Fin.ext_iff, Fin.ext_iff]
        have := z.isLt
        simp only
        unfold sB
        split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega

theorem HA (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m) (g : Fin (2*m) → ZMod 2)
    (hw : ∀ x y, w0 m e x = w0 m e y → g x = g y) (hs : ∀ x y, sigA m x = sigA m y → g x = g y)
    (h0 : ∀ x, (∀ y, sigA m y = sigA m x → y = x) → g x = 0) : ∀ x, g x = 0 := by
  let f : ℕ → ZMod 2 := fun k => if hk : k < 2*m then g ⟨k, hk⟩ else 0
  have hf : ∀ k (hk : k < 2*m), f k = g ⟨k, hk⟩ := fun k hk => dif_pos hk
  have fw : ∀ a b, a < 2*m → b < 2*m → col m e a = col m e b → f a = f b := by
    intro a b ha hb hc
    rw [hf a ha, hf b hb]
    exact hw _ _ ((w0eq _ _).mpr hc)
  have fs : ∀ a b, a < 2*m → b < 2*m → sA m a = sA m b → f a = f b := by
    intro a b ha hb hc
    rw [hf a ha, hf b hb]
    exact hs _ _ ((sigA_eq _ _).mpr (by simp only; rw [hc]))
  have f0 : ∀ a, a < 2*m → (∀ b, b < 2*m → min (sA m b) m = min (sA m a) m → b = a) → f a = 0 := by
    intro a ha hu
    rw [hf a ha]
    apply h0
    intro y hy
    apply Fin.ext
    exact hu y.val y.isLt ((sigA_eq _ _).mp hy)
  have c1 := chain f 1 (e+1) (by
    intro k hk1 hk2
    by_cases hk : k % 2 = 1
    · exact fw k (k+1) (by omega) (by omega) (by unfold col; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
    · exact fs k (k+1) (by omega) (by omega) (by unfold sA; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega))
  have c2 := chain f (e+2) (2*m-2) (by
    intro k hk1 hk2
    by_cases hk : k % 2 = 1
    · exact fw k (k+1) (by omega) (by omega) (by unfold col; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
    · exact fs k (k+1) (by omega) (by omega) (by unfold sA; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega))
  have z1 : f 1 = 0 := f0 1 (by omega) (by intro b hb hs; unfold sA at hs; split_ifs at hs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
  have z2 : f (2*m-2) = 0 := f0 (2*m-2) (by omega) (by intro b hb hs; unfold sA at hs; split_ifs at hs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
  have z3 : f 0 = 0 := by
    rw [fw 0 (e+1) (by omega) (by omega) (by unfold col; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega), c1 (e+1) (by omega) le_rfl, z1]
  have z4 : f (2*m-1) = 0 := by
    rw [fs (2*m-1) 0 (by omega) (by omega) (by unfold sA; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega), z3]
  intro x
  have hx : g x = f x.val := (hf x.val x.isLt).symm
  rw [hx]
  have := x.isLt
  rcases (show x.val = 0 ∨ x.val = 2*m-1 ∨ (1 ≤ x.val ∧ x.val ≤ e+1) ∨ (e+2 ≤ x.val ∧ x.val ≤ 2*m-2) by omega)
    with h | h | h | h
  · rw [h, z3]
  · rw [h, z4]
  · rw [c1 _ h.1 h.2, z1]
  · rw [c2 _ h.1 h.2, ← c2 (2*m-2) (by omega) le_rfl, z2]

theorem HB (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m) (g : Fin (2*m) → ZMod 2)
    (hw : ∀ x y, w0 m e x = w0 m e y → g x = g y) (hs : ∀ x y, sigB m e x = sigB m e y → g x = g y)
    (h0 : ∀ x, (∀ y, sigB m e y = sigB m e x → y = x) → g x = 0) : ∀ x, g x = 0 := by
  let f : ℕ → ZMod 2 := fun k => if hk : k < 2*m then g ⟨k, hk⟩ else 0
  have hf : ∀ k (hk : k < 2*m), f k = g ⟨k, hk⟩ := fun k hk => dif_pos hk
  have fw : ∀ a b, a < 2*m → b < 2*m → col m e a = col m e b → f a = f b := by
    intro a b ha hb hc
    rw [hf a ha, hf b hb]
    exact hw _ _ ((w0eq _ _).mpr hc)
  have fs : ∀ a b, a < 2*m → b < 2*m → sB m e a = sB m e b → f a = f b := by
    intro a b ha hb hc
    rw [hf a ha, hf b hb]
    exact hs _ _ ((sigB_eq _ _).mpr (by simp only; rw [hc]))
  have f0 : ∀ a, a < 2*m → (∀ b, b < 2*m → min (sB m e b) m = min (sB m e a) m → b = a) → f a = 0 := by
    intro a ha hu
    rw [hf a ha]
    apply h0
    intro y hy
    apply Fin.ext
    exact hu y.val y.isLt ((sigB_eq _ _).mp hy)
  have c1 := chain f 0 e (by
    intro k hk1 hk2
    by_cases hk : k % 2 = 1
    · exact fw k (k+1) (by omega) (by omega) (by unfold col; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
    · exact fs k (k+1) (by omega) (by omega) (by unfold sB; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega))
  have c2 := chain f (e+3) (2*m-1) (by
    intro k hk1 hk2
    by_cases hk : k % 2 = 1
    · exact fw k (k+1) (by omega) (by omega) (by unfold col; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
    · exact fs k (k+1) (by omega) (by omega) (by unfold sB; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega))
  have z1 : f e = 0 := f0 e (by omega) (by intro b hb hs; unfold sB at hs; split_ifs at hs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
  have z2 : f (e+3) = 0 := f0 (e+3) (by omega) (by intro b hb hs; unfold sB at hs; split_ifs at hs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
  have z0 : f 0 = 0 := by rw [← c1 e (by omega) le_rfl, z1]
  have z3 : f (e+1) = 0 := by
    rw [fw (e+1) 0 (by omega) (by omega) (by unfold col; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega), z0]
  have z4 : f (e+2) = 0 := by
    rw [fs (e+2) (e+1) (by omega) (by omega) (by unfold sB; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega), z3]
  intro x
  have hx : g x = f x.val := (hf x.val x.isLt).symm
  rw [hx]
  have := x.isLt
  rcases (show x.val ≤ e ∨ x.val = e+1 ∨ x.val = e+2 ∨ (e+3 ≤ x.val ∧ x.val ≤ 2*m-1) by omega)
    with h | h | h | h
  · rw [c1 _ (by omega) h, z0]
  · rw [h, z3]
  · rw [h, z4]
  · rw [c2 _ h.1 h.2, z2]

theorem singA (m : ℕ) (hm : 3 ≤ m) (x : Fin (2*m)) :
    (∀ y, sigA m y = sigA m x → y = x) ↔ (x.val = 2*m-2 ∨ x.val = 1) := by
  have hx := x.isLt
  constructor
  · intro hu
    by_contra hne
    have key : ∀ k (hk : k < 2*m), k ≠ x.val → sA m k = sA m x.val → False := by
      intro k hk hkx hs
      have := hu ⟨k, hk⟩ ((sigA_eq _ _).mpr (by simp only; rw [hs]))
      exact hkx (by rw [← this])
    rcases (show x.val = 0 ∨ x.val = 2*m-1 ∨ (x.val % 2 = 0 ∧ 2 ≤ x.val ∧ x.val ≤ 2*m-4) ∨
      (x.val % 2 = 1 ∧ 3 ≤ x.val ∧ x.val ≤ 2*m-3) by omega) with h | h | h | h
    · exact key (2*m-1) (by omega) (by omega) (by unfold sA; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
    · exact key 0 (by omega) (by omega) (by unfold sA; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
    · exact key (x.val+1) (by omega) (by omega) (by unfold sA; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
    · exact key (x.val-1) (by omega) (by omega) (by unfold sA; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
  · intro h y hy
    rw [sigA_eq] at hy
    apply Fin.ext
    have := y.isLt
    unfold sA at hy
    split_ifs at hy <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega

theorem singB (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m) (x : Fin (2*m)) :
    (∀ y, sigB m e y = sigB m e x → y = x) ↔ (x.val = e ∨ x.val = e+3) := by
  have hx := x.isLt
  constructor
  · intro hu
    by_contra hne
    have key : ∀ k (hk : k < 2*m), k ≠ x.val → sB m e k = sB m e x.val → False := by
      intro k hk hkx hs
      have := hu ⟨k, hk⟩ ((sigB_eq _ _).mpr (by simp only; rw [hs]))
      exact hkx (by rw [← this])
    rcases (show x.val = e+1 ∨ x.val = e+2 ∨ (x.val % 2 = 0 ∧ x.val ≠ e ∧ x.val ≠ e+2) ∨
      (x.val % 2 = 1 ∧ x.val ≠ e+1 ∧ x.val ≠ e+3) by omega) with h | h | h | h
    · exact key (e+2) (by omega) (by omega) (by unfold sB; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
    · exact key (e+1) (by omega) (by omega) (by unfold sB; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
    · exact key (x.val+1) (by omega) (by omega) (by unfold sB; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
    · exact key (x.val-1) (by omega) (by omega) (by unfold sB; split_ifs <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega)
  · intro h y hy
    rw [sigB_eq] at hy
    apply Fin.ext
    have := y.isLt
    unfold sB at hy
    split_ifs at hy <;> (try simp only [or_false, false_or, or_true, true_or, not_false_eq_true, not_true_eq_false] at *) <;> first | contradiction | omega

theorem ne2 (m : ℕ) (hm : 3 ≤ m) : 2*m ≠ 0 := by omega

theorem lt22 (m : ℕ) (hm : 3 ≤ m) : 2*m-2 < 2*m := by omega

theorem lt3 (m : ℕ) (hm : 3 ≤ m) : 3 < 2*m := by omega

theorem normab (m : ℕ) (hm : 3 ≤ m) [NeZero (2*m)] (a b : Fin (2*m)) (hab : a ≠ b)
    (hp : a.val % 2 = b.val % 2) (A0 : Fin (2*m)) (hA0 : A0.val = 2*m-2) :
    (b + (A0 - a)).val % 2 = 0 ∧ (b + (A0 - a)).val + 4 ≤ 2*m := by
  have hmod : ∀ x, x % (2*m) % 2 = x % 2 := fun x => Nat.mod_mod_of_dvd x (Dvd.intro m rfl)
  have hv : (b + (A0 - a)).val = (b.val + (2*m - a.val + A0.val) % (2*m)) % (2*m) := by
    rw [Fin.val_add, Fin.val_sub]
  have h1 := hmod (b.val + (2*m - a.val + A0.val) % (2*m))
  have h2 := hmod (2*m - a.val + A0.val)
  have ha := a.isLt
  have hlt := (b + (A0 - a)).isLt
  have hpar : (b + (A0 - a)).val % 2 = 0 := by omega
  refine ⟨hpar, ?_⟩
  have hne : (b + (A0 - a)).val ≠ 2*m-2 := by
    intro h
    apply hab
    have : b + (A0 - a) = A0 := Fin.ext (h.trans hA0.symm)
    have h3 : b + (A0 - a) = a + (A0 - a) := by rw [this, add_sub_cancel]
    exact (add_right_cancel h3).symm
  omega

theorem vA3 (m : ℕ) (hm : 3 ≤ m) (A0 three : Fin (2*m)) (hA0 : A0.val = 2*m-2) (h3 : three.val = 3) :
    (A0 + three).val = 1 := by
  rw [Fin.val_add, hA0, h3, show 2*m-2+3 = 1 + 2*m by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem vB3 (m e : ℕ) (he4 : e + 4 ≤ 2*m) (B0 three : Fin (2*m)) (hB0 : B0.val = e) (h3 : three.val = 3) :
    (B0 + three).val = e + 3 := by
  rw [Fin.val_add, hB0, h3]
  exact Nat.mod_eq_of_lt (by omega)


def Works [inst : ∀ p : Prop, Decidable p] (m : ℕ) (w : Fin (2*m) → Fin m)
    (P : Fin (m+1) → Finset (Fin (2*m))) : Prop :=
  (∀ j, (P j).card ≤ 1 ∨ ∃ x y, Nx (2*m) x y ∧ P j = {x,y}) ∧
  (∀ x : Fin (2*m), (Finset.univ.filter (fun j => x ∈ P j)).card ≤ 1) ∧
  ∀ (U : Finset (Fin (2*m))) (π ρ : Equiv.Perm (Fin (2*m))),
      (∀ x, w (π x) = w x) → (∀ x, w (ρ x) = w x) →
      U.image (fun x => π x) ≠ U.image (fun x => ρ x) → 2 ≤ (Finset.univ.filter (fun j =>
        (U.image (fun x => π x) ∩ P j).card % 2 ≠ (U.image (fun x => ρ x) ∩ P j).card % 2)).card

theorem par1 (a b c : ℕ) (h : a + b = c) : (a % 2 ≠ b % 2 ↔ c % 2 = 1) := by omega

theorem par2 (c : ℕ) (h1 : c ≤ 2) (h2 : c % 2 = 1) : c = 1 := by omega

theorem z1 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

theorem z2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

theorem z3 (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0 : ZMod 2) + (if q then 1 else 0) = 0) → (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> decide

theorem z4 (a b : ℕ) : ((a : ZMod 2) + (b : ZMod 2) = 0) ↔ a % 2 = b % 2 := by
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  omega

theorem z5 (k : ℕ) (h : (k : ZMod 2) = 0) (h2 : k < 2) : k = 0 := by
  rcases (show k = 0 ∨ k = 1 by omega) with h3 | h3
  · exact h3
  · subst h3; exact absurd h (by decide)

theorem z6 {ι : Type} [Fintype ι] (s : ι → ZMod 2) [DecidablePred (fun j => s j ≠ 0)] :
    ∑ j, s j = ((Finset.univ.filter (fun j => s j ≠ 0)).card : ZMod 2) := by
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : s j ≠ 0
  · rw [if_pos h]; exact z2 _ h
  · rw [if_neg h]; simpa using h

theorem z7 : (2 : ZMod 2) = 0 := by decide

def Paired [inst : ∀ p : Prop, Decidable p] (m : ℕ) (w : Fin (2*m) → Fin m) : Prop :=
  ∀ a, (Finset.univ.filter (fun i => w i = a)).card = 2

theorem fib_eq [inst : ∀ p : Prop, Decidable p] {m : ℕ} {w : Fin (2*m) → Fin m}
    (hp : Paired m w) {x y : Fin (2*m)} (hxy : w y = w x) (hne : y ≠ x) :
    Finset.univ.filter (fun i => w i = w x) = {x, y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [hxy]
  · rw [hp, Finset.card_pair (Ne.symm hne)]

theorem fib_mem [inst : ∀ p : Prop, Decidable p] {m : ℕ} {w : Fin (2*m) → Fin m}
    (hp : Paired m w) {x y z : Fin (2*m)} (hxy : w y = w x) (hne : y ≠ x) (hz : w z = w x) :
    z = x ∨ z = y := by
  have h := fib_eq hp hxy hne
  have : z ∈ Finset.univ.filter (fun i => w i = w x) := by simp [hz]
  rw [h] at this
  simpa using this

theorem partner_ex [inst : ∀ p : Prop, Decidable p] {m : ℕ} {w : Fin (2*m) → Fin m}
    (hp : Paired m w) (x : Fin (2*m)) : ∃ y, y ≠ x ∧ w y = w x := by
  obtain ⟨u, v, huv, h⟩ := Finset.card_eq_two.mp (hp (w x))
  have hx : x ∈ Finset.univ.filter (fun i => w i = w x) := by simp
  have hu : u ∈ Finset.univ.filter (fun i => w i = w x) := by rw [h]; simp
  have hv : v ∈ Finset.univ.filter (fun i => w i = w x) := by rw [h]; simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  by_cases hux : u = x
  · exact ⟨v, fun h' => huv (hux.trans h'.symm), hv⟩
  · exact ⟨u, hux, hu⟩

theorem uniq [inst : ∀ p : Prop, Decidable p] {m : ℕ} {w : Fin (2*m) → Fin m}
    {P : Fin (m+1) → Finset (Fin (2*m))} (hW : Works m w P) {x : Fin (2*m)} {j j' : Fin (m+1)}
    (h1 : x ∈ P j) (h2 : x ∈ P j') : j = j' := by
  have := hW.2.1 x
  rw [Finset.card_le_one] at this
  exact this j (by simp [h1]) j' (by simp [h2])

theorem card_le2 [inst : ∀ p : Prop, Decidable p] {m : ℕ} {w : Fin (2*m) → Fin m}
    {P : Fin (m+1) → Finset (Fin (2*m))} (hW : Works m w P) (j : Fin (m+1)) : (P j).card ≤ 2 := by
  rcases hW.1 j with h | ⟨x, y, _, h⟩
  · exact le_trans h (by norm_num)
  · rw [h]; exact Finset.card_le_two

theorem dlem [inst : ∀ p : Prop, Decidable p] {m : ℕ} {w : Fin (2*m) → Fin m}
    (hp : Paired m w) {P : Fin (m+1) → Finset (Fin (2*m))} (hW : Works m w P)
    (D : Finset (Fin (2*m))) (hD : ∀ x y, w x = w y → x ∈ D → y ∈ D) (hne : D.Nonempty) :
    2 ≤ (Finset.univ.filter (fun j => (D ∩ P j).card % 2 = 1)).card := by
  choose q hq1 hq2 using partner_ex hp
  have hqq : ∀ x, q (q x) = x := by
    intro x
    rcases fib_mem hp (hq2 x) (hq1 x) ((hq2 (q x)).trans (hq2 x)) with h | h
    · exact h
    · exact absurd h (hq1 (q x))
  let r : Fin (2*m) → Fin (2*m) := fun x => if x ∈ D then q x else x
  have hqD : ∀ x, x ∈ D → q x ∈ D := fun x hx => hD x (q x) (hq2 x).symm hx
  have hr : Function.Involutive r := by
    intro x
    by_cases hx : x ∈ D
    · simp [r, hx, hqD x hx, hqq]
    · simp [r, hx]
  let U := D.filter (fun x => x < q x)
  have hrw : ∀ x, w ((hr.toPerm r) x) = w x := by
    intro x
    simp only [Function.Involutive.coe_toPerm, r]
    split_ifs
    · exact hq2 x
    · rfl
  have key := hW.2.2 U 1 (hr.toPerm r) (fun x => rfl) hrw
  have hA : U.image (fun x => (1 : Equiv.Perm (Fin (2*m))) x) = U := by
    simp
  have hB : U.image (fun x => (hr.toPerm r) x) = U.image q := by
    apply Finset.image_congr
    intro x hx
    have : x ∈ D := (Finset.mem_filter.mp hx).1
    simp [r, this]
  rw [hA, hB] at key
  have hunion : U ∪ U.image q = D := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, U]
    constructor
    · rintro (⟨h, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
      · exact h
      · exact hqD y hy
    · intro hx
      rcases lt_or_gt_of_ne (hq1 x).symm with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨q x, ⟨hqD x hx, by rw [hqq]; exact h⟩, hqq x⟩
  have hdisj : U ∩ U.image q = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, U, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨_, h1⟩ ⟨y, ⟨_, h2⟩, rfl⟩
    rw [hqq] at h1
    exact absurd (h1.trans h2) (lt_irrefl _)
  have hcard : ∀ Q : Finset (Fin (2*m)), (U ∩ Q).card + (U.image q ∩ Q).card = (D ∩ Q).card := by
    intro Q
    have h1 := Finset.card_union_add_card_inter (U ∩ Q) (U.image q ∩ Q)
    have h2 : (U ∩ Q) ∪ (U.image q ∩ Q) = D ∩ Q := by
      rw [← Finset.union_inter_distrib_right, hunion]
    have h3 : (U ∩ Q) ∩ (U.image q ∩ Q) = ∅ := by
      ext x
      have : x ∉ U ∩ U.image q := by rw [hdisj]; simp
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false] at this ⊢
      tauto
    rw [h2, h3, Finset.card_empty, add_zero] at h1
    exact h1.symm
  have hne2 : U ≠ U.image q := by
    intro hUq
    obtain ⟨x, hx⟩ := hne
    rw [← hunion, ← hUq, Finset.union_self] at hx
    have : x ∈ U ∩ U.image q := by
      rw [Finset.mem_inter]; exact ⟨hx, hUq ▸ hx⟩
    rw [hdisj] at this
    simp at this
  have key2 := key hne2
  calc 2 ≤ _ := key2
    _ = _ := by
      congr 1
      apply Finset.filter_congr
      intro j _
      exact par1 _ _ _ (hcard (P j))


theorem dlem2 [inst : ∀ p : Prop, Decidable p] {m : ℕ} {w : Fin (2*m) → Fin m}
    (hp : Paired m w) {P : Fin (m+1) → Finset (Fin (2*m))} (hW : Works m w P)
    (D : Finset (Fin (2*m))) (hD : ∀ x y, w x = w y → x ∈ D → y ∈ D) (hne : D.Nonempty) :
    ∃ j1 j2, j1 ≠ j2 ∧ OddD P D j1 ∧ OddD P D j2 := by
  have h := dlem hp hW D hD hne
  obtain ⟨j1, h1, j2, h2, h12⟩ := Finset.one_lt_card.mp h
  have hodd : ∀ j, (D ∩ P j).card % 2 = 1 → OddD P D j := by
    intro j hj
    have hle : (D ∩ P j).card ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_right) (card_le2 hW j)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (par2 _ hle hj)
    have hxm : x ∈ D ∩ P j := by rw [hx]; exact Finset.mem_singleton_self x
    refine ⟨x, (Finset.mem_inter.mp hxm).2, (Finset.mem_inter.mp hxm).1, ?_⟩
    intro y hy hyD
    have : y ∈ D ∩ P j := Finset.mem_inter.mpr ⟨hyD, hy⟩
    rw [hx] at this
    exact Finset.mem_singleton.mp this
  exact ⟨j1, j2, h12, hodd j1 (Finset.mem_filter.mp h1).2, hodd j2 (Finset.mem_filter.mp h2).2⟩

theorem fib2 [inst : ∀ p : Prop, Decidable p] {m : ℕ} {w : Fin (2*m) → Fin m}
    (hp : Paired m w) {P : Fin (m+1) → Finset (Fin (2*m))} (hW : Works m w P)
    (x y : Fin (2*m)) (hxy : w x = w y) (hne : x ≠ y) : ∃ j, x ∈ P j ∧ y ∉ P j := by
  by_contra hcon
  push_neg at hcon
  have hD : ∀ a b, w a = w b → a ∈ ({x, y} : Finset (Fin (2*m))) → b ∈ ({x, y} : Finset (Fin (2*m))) := by
    intro a b hab ha
    have hb : w b = w x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hab.symm
      · exact hab.symm.trans hxy.symm
    rcases fib_mem hp hxy.symm (Ne.symm hne) hb with h | h <;> simp [h]
  obtain ⟨j1, j2, h12, ⟨u1, hu1, hu1D, hu1u⟩, ⟨u2, hu2, hu2D, hu2u⟩⟩ :=
    dlem2 hp hW {x, y} hD ⟨x, by simp⟩
  have hy : ∀ j u, u ∈ P j → u ∈ ({x, y} : Finset (Fin (2*m))) → (∀ v ∈ P j, v ∈ ({x, y} : Finset (Fin (2*m))) → v = u) → y ∈ P j := by
    intro j u hu huD huu
    simp only [Finset.mem_insert, Finset.mem_singleton] at huD
    rcases huD with rfl | rfl
    · have := hcon j hu
      exact this
    · exact hu
  exact h12 (uniq hW (hy j1 u1 hu1 hu1D hu1u) (hy j2 u2 hu2 hu2D hu2u))

theorem shape2 [inst : ∀ p : Prop, Decidable p] {m : ℕ} {w : Fin (2*m) → Fin m}
    {P : Fin (m+1) → Finset (Fin (2*m))} (hW : Works m w P) (j : Fin (m+1)) :
    (P j).card ≤ 1 ∨ ∃ x y, Nx (2*m) x y ∧ x ∈ P j ∧ y ∈ P j ∧ ∀ z ∈ P j, z = x ∨ z = y := by
  rcases hW.1 j with h | ⟨x, y, hxy, h⟩
  · exact Or.inl h
  · right
    refine ⟨x, y, hxy, by rw [h]; simp, by rw [h]; simp, ?_⟩
    intro z hz
    rw [h] at hz
    simpa using hz

theorem ifgen [inst : ∀ p : Prop, Decidable p] {m : ℕ} {w : Fin (2*m) → Fin m}
    (hp : Paired m w) (σ : Fin (2*m) → Fin (m+1))
    (hsh : ∀ j, (∀ z z', σ z = j → σ z' = j → z = z') ∨
      ∃ x y, Nx (2*m) x y ∧ ∀ z, σ z = j ↔ (z = x ∨ z = y))
    (H : ∀ g : Fin (2*m) → ZMod 2, (∀ x y, w x = w y → g x = g y) → (∀ x y, σ x = σ y → g x = g y) →
      (∀ x, (∀ y, σ y = σ x → y = x) → g x = 0) → ∀ x, g x = 0) :
    Works m w (fun j => Finset.univ.filter (fun z => σ z = j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rcases hsh j with h | ⟨x, y, hxy, h⟩
    · left
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact h a b ha hb
    · right
      refine ⟨x, y, hxy, ?_⟩
      ext z
      simp [h z]
  · intro x
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [← ha, ← hb]
  · intro U π ρ hπ hρ hAB
    set A := U.image (fun x => π x) with hAdef
    set B := U.image (fun x => ρ x) with hBdef
    let g : Fin (2*m) → ZMod 2 := fun x => (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0)
    have hfA : ∀ c, (A.filter (fun z => w z = c)).card = (U.filter (fun z => w z = c)).card := by
      intro c
      have : A.filter (fun z => w z = c) = (U.filter (fun z => w z = c)).image (fun x => π x) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_image, hAdef]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hc⟩
          exact ⟨u, ⟨hu, (hπ u).symm.trans hc⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hc⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, (hπ u).trans hc⟩
      rw [this, Finset.card_image_of_injective _ π.injective]
    have hfB : ∀ c, (B.filter (fun z => w z = c)).card = (U.filter (fun z => w z = c)).card := by
      intro c
      have : B.filter (fun z => w z = c) = (U.filter (fun z => w z = c)).image (fun x => ρ x) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_image, hBdef]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hc⟩
          exact ⟨u, ⟨hu, (hρ u).symm.trans hc⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hc⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, (hρ u).trans hc⟩
      rw [this, Finset.card_image_of_injective _ ρ.injective]
    have hsumQ : ∀ Q : Finset (Fin (2*m)), ∑ z ∈ Q, g z = ((A ∩ Q).card : ZMod 2) + ((B ∩ Q).card : ZMod 2) := by
      intro Q
      simp only [g, Finset.sum_add_distrib, Finset.sum_boole]
      rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.inter_comm Q A, Finset.inter_comm Q B]
    have hF : ∀ c, ∑ z ∈ Finset.univ.filter (fun z => w z = c), g z = 0 := by
      intro c
      rw [hsumQ]
      have e1 : A ∩ Finset.univ.filter (fun z => w z = c) = A.filter (fun z => w z = c) := by
        ext z; simp
      have e2 : B ∩ Finset.univ.filter (fun z => w z = c) = B.filter (fun z => w z = c) := by
        ext z; simp
      rw [e1, e2, hfA, hfB, ← two_mul, z7, zero_mul]
    have hgfib : ∀ x y, w x = w y → g x = g y := by
      intro x y hxy
      by_cases hne : y = x
      · rw [hne]
      · have h1 := hF (w x)
        rw [fib_eq hp hxy.symm hne, Finset.sum_pair (Ne.symm hne)] at h1
        exact z1 _ _ h1
    let s : Fin (m+1) → ZMod 2 := fun j => ∑ z ∈ Finset.univ.filter (fun z => σ z = j), g z
    have htot : ∑ j, s j = 0 := by
      simp only [s]
      rw [Finset.sum_fiberwise Finset.univ σ g]
      rw [← Finset.sum_fiberwise Finset.univ w g]
      exact Finset.sum_eq_zero (fun c _ => hF c)
    have hodd : ∀ j, ((A ∩ Finset.univ.filter (fun z => σ z = j)).card % 2 ≠
        (B ∩ Finset.univ.filter (fun z => σ z = j)).card % 2) ↔ s j ≠ 0 := by
      intro j
      simp only [s]
      rw [hsumQ, Ne, Ne, z4]
    have hcount := z6 s
    rw [htot] at hcount
    have hcongr : Finset.univ.filter (fun j => (A ∩ Finset.univ.filter (fun z => σ z = j)).card % 2 ≠
        (B ∩ Finset.univ.filter (fun z => σ z = j)).card % 2) = Finset.univ.filter (fun j => s j ≠ 0) := by
      apply Finset.filter_congr
      intro j _
      exact hodd j
    show 2 ≤ (Finset.univ.filter (fun j => (A ∩ Finset.univ.filter (fun z => σ z = j)).card % 2 ≠
        (B ∩ Finset.univ.filter (fun z => σ z = j)).card % 2)).card
    rw [hcongr]
    by_contra hlt
    push_neg at hlt
    have h0 := z5 _ hcount.symm hlt
    have hall : ∀ j, s j = 0 := by
      intro j
      by_contra hj
      have : j ∈ Finset.univ.filter (fun j => s j ≠ 0) := by simp [hj]
      rw [Finset.card_eq_zero.mp h0] at this
      simp at this
    have hsig : ∀ x y, σ x = σ y → g x = g y := by
      intro x y hxy
      by_cases hne : x = y
      · rw [hne]
      · have h1 := hall (σ x)
        have hset : Finset.univ.filter (fun z => σ z = σ x) = {x, y} := by
          rcases hsh (σ x) with h | ⟨u, v, _, h⟩
          · exact absurd (h x y rfl hxy.symm) hne
          · ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hz
              have hz' := (h z).mp hz
              have hx' := (h x).mp rfl
              have hy' := (h y).mp hxy.symm
              rcases hz' with rfl | rfl <;> rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
                first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne
            · rintro (rfl | rfl)
              · rfl
              · exact hxy.symm
        simp only [s] at h1
        rw [hset, Finset.sum_pair hne] at h1
        exact z1 _ _ h1
    have hsing : ∀ x, (∀ y, σ y = σ x → y = x) → g x = 0 := by
      intro x hx
      have h1 := hall (σ x)
      have hset : Finset.univ.filter (fun z => σ z = σ x) = {x} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨hx z, fun h => h ▸ rfl⟩
      simp only [s] at h1
      rwa [hset, Finset.sum_singleton] at h1
    have hg0 := H g hgfib hsig hsing
    apply hAB
    ext x
    exact z3 _ _ (hg0 x)

theorem nx_iff {N : ℕ} [NeZero N] (x y : Fin N) : Nx N x y ↔ y = x + 1 := by
  unfold Nx
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

def Possible [inst : ∀ p : Prop, Decidable p] (m : ℕ) (w : Fin (2*m) → Fin m) (S : Finset (Fin (2*m))) : Prop :=
  ∃ P : Fin (m+1) → Finset (Fin (2*m)), Works m w P ∧ (Finset.univ.filter (fun x : Fin (2*m) => ∃ j, P j = {x})) = S

theorem imgsub [inst : ∀ p : Prop, Decidable p] {N : ℕ} [NeZero N] (s : Finset (Fin N)) (c : Fin N) :
    (s.image (fun x => x + c)).image (fun x => x - c) = s := by
  rw [Finset.image_image]
  have : ((fun x : Fin N => x - c) ∘ (fun x => x + c)) = id := by
    funext x; simp
  rw [this, Finset.image_id]

theorem transW [inst : ∀ p : Prop, Decidable p] {m : ℕ} [NeZero (2*m)] (w : Fin (2*m) → Fin m)
    (P : Fin (m+1) → Finset (Fin (2*m))) (c : Fin (2*m)) (hW : Works m w P) :
    Works m (fun x => w (x - c)) (fun j => (P j).image (fun x => x + c)) := by
  have hinj : Function.Injective (fun x : Fin (2*m) => x + c) := add_left_injective c
  have hinj2 : Function.Injective (fun x : Fin (2*m) => x - c) := sub_left_injective
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rcases hW.1 j with h | ⟨x, y, hxy, h⟩
    · left; rw [Finset.card_image_of_injective _ hinj]; exact h
    · right
      refine ⟨x + c, y + c, ?_, ?_⟩
      · rw [nx_iff] at hxy ⊢; rw [hxy, add_right_comm]
      · dsimp only; rw [h, Finset.image_insert, Finset.image_singleton]
  · intro x
    have : Finset.univ.filter (fun j => x ∈ (P j).image (fun x => x + c)) =
        Finset.univ.filter (fun j => x - c ∈ P j) := by
      apply Finset.filter_congr
      intro j _
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; simpa using ha
      · intro h; exact ⟨x - c, h, by simp⟩
    rw [this]; exact hW.2.1 (x - c)
  · intro U π ρ hπ hρ hAB
    let e : Equiv.Perm (Fin (2*m)) := Equiv.addRight c
    let π' : Equiv.Perm (Fin (2*m)) := e.trans (π.trans e.symm)
    let ρ' : Equiv.Perm (Fin (2*m)) := e.trans (ρ.trans e.symm)
    have hπ' : ∀ x, w (π' x) = w x := by
      intro x
      have := hπ (x + c)
      simp only [π', e, Equiv.trans_apply, Equiv.coe_addRight, Equiv.addRight_symm_apply] at this ⊢
      rw [← sub_eq_add_neg, this]; simp
    have hρ' : ∀ x, w (ρ' x) = w x := by
      intro x
      have := hρ (x + c)
      simp only [ρ', e, Equiv.trans_apply, Equiv.coe_addRight, Equiv.addRight_symm_apply] at this ⊢
      rw [← sub_eq_add_neg, this]; simp
    let U' := U.image (fun x => x - c)
    have hA' : U'.image (fun x => π' x) = (U.image (fun x => π x)).image (fun x => x - c) := by
      simp only [U', Finset.image_image]
      apply Finset.image_congr
      intro x _
      simp [π', e, sub_eq_add_neg]
    have hB' : U'.image (fun x => ρ' x) = (U.image (fun x => ρ x)).image (fun x => x - c) := by
      simp only [U', Finset.image_image]
      apply Finset.image_congr
      intro x _
      simp [ρ', e, sub_eq_add_neg]
    have hne : U'.image (fun x => π' x) ≠ U'.image (fun x => ρ' x) := by
      rw [hA', hB']
      intro h
      exact hAB (Finset.image_injective hinj2 h)
    have key := hW.2.2 U' π' ρ' hπ' hρ' hne
    have hcard : ∀ (X : Finset (Fin (2*m))) (j : Fin (m+1)),
        (X ∩ (P j).image (fun x => x + c)).card = (X.image (fun x => x - c) ∩ P j).card := by
      intro X j
      rw [← Finset.card_image_of_injective _ hinj2, Finset.image_inter _ _ hinj2, imgsub]
    calc 2 ≤ _ := key
      _ = _ := by
        congr 1
        apply Finset.filter_congr
        intro j _
        rw [hA', hB', hcard, hcard]

theorem transP [inst : ∀ p : Prop, Decidable p] {m : ℕ} [NeZero (2*m)] (w : Fin (2*m) → Fin m)
    (S : Finset (Fin (2*m))) (c : Fin (2*m)) (h : Possible m w S) :
    Possible m (fun x => w (x - c)) (S.image (fun x => x + c)) := by
  obtain ⟨P, hW, hS⟩ := h
  refine ⟨_, transW w P c hW, ?_⟩
  rw [← hS]
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨x - c, ⟨j, ?_⟩, by simp⟩
    have := congrArg (fun s => s.image (fun x => x - c)) hj
    simp only [imgsub, Finset.image_singleton] at this
    exact this
  · rintro ⟨y, ⟨j, hj⟩, rfl⟩
    exact ⟨j, by rw [hj, Finset.image_singleton]⟩

theorem pairedOf [inst : ∀ p : Prop, Decidable p] {m : ℕ} (w : Fin (2*m) → Fin m)
    (h : ∀ c, ∃ x y, x ≠ y ∧ ∀ z, w z = c ↔ (z = x ∨ z = y)) : Paired m w := by
  intro c
  obtain ⟨x, y, hxy, h⟩ := h c
  have : Finset.univ.filter (fun i => w i = c) = {x, y} := by
    ext z; simp [h z]
  rw [this, Finset.card_pair hxy]

theorem singOf [inst : ∀ p : Prop, Decidable p] {m : ℕ} (σ : Fin (2*m) → Fin (m+1)) (x : Fin (2*m)) :
    (∃ j, Finset.univ.filter (fun z => σ z = j) = {x}) ↔ ∀ y, σ y = σ x → y = x := by
  constructor
  · rintro ⟨j, hj⟩ y hy
    have hx : x ∈ Finset.univ.filter (fun z => σ z = j) := by rw [hj]; simp
    have hy' : y ∈ Finset.univ.filter (fun z => σ z = j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hy, hx]
    rw [hj] at hy'
    simpa using hy'
  · intro h
    refine ⟨σ x, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨h z, fun h' => h' ▸ rfl⟩


theorem NT [inst : ∀ p : Prop, Decidable p] (m e : ℕ) (hm : 3 ≤ m) (he : e % 2 = 0) (he4 : e + 4 ≤ 2*m)
    (A0 B0 three : Fin (2*m)) (hA0 : A0.val = 2*m-2) (hB0 : B0.val = e) (h3 : three.val = 3)
    (S : Finset (Fin (2*m))) :
    Possible m (w0 m e) S ↔ (S = {A0, A0 + three} ∨ S = {B0, B0 + three}) := by
  have hp : Paired m (w0 m e) := pairedOf _ (paired0 m e hm he he4)
  have vA := vA3 m hm A0 three hA0 h3
  have vB := vB3 m e he4 B0 three hB0 h3
  constructor
  · rintro ⟨P, hW, hS⟩
    have hH : Hyp m e P := ⟨fun x j j' h1 h2 => uniq hW h1 h2, shape2 hW, fib2 hp hW,
      fun D hD hne => dlem2 hp hW D hD hne⟩
    rcases onlyif m e hm he he4 hH with h | h
    · left
      rw [← hS]
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      rw [h x]
      simp only [Fin.ext_iff, hA0, vA]
    · right
      rw [← hS]
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      rw [h x]
      simp only [Fin.ext_iff, hB0, vB]
  · rintro (rfl | rfl)
    · refine ⟨_, ifgen hp (sigA m) (shapeA m hm) (HA m e hm he he4), ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      rw [singOf, singA m hm x]
      simp only [Fin.ext_iff, hA0, vA]
    · refine ⟨_, ifgen hp (sigB m e) (shapeB m e hm he he4) (HB m e hm he he4), ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      rw [singOf, singB m e hm he he4 x]
      simp only [Fin.ext_iff, hB0, vB]

end PEqualNP.Outside.L_lib_1953

theorem PEqualNP.Outside.L_lib_1953 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m : Nat), 3 ≤ m →
  let n := 2*m
  let Col := Finset (Fin n)
  let ListOfScans := Fin (m+1) → Col
  let paired := fun w : Fin n → Fin m => ∀ a, (Finset.univ.filter (fun i => w i = a)).card = 2
  let next := fun x y : Fin n => y.val = (x.val+1) % n
  let works := fun (w : Fin n → Fin m) (P : ListOfScans) =>
    (∀ j, (P j).card ≤ 1 ∨ ∃ x y, next x y ∧ P j = {x,y}) ∧
    (∀ x : Fin n, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ 1) ∧
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)),
      (∀ x, w (π x) = w x) → (∀ x, w (ρ x) = w x) →
      let A := U.image (fun x => π x)
      let B := U.image (fun x => ρ x)
      A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
        (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
  let possible := fun (w : Fin n → Fin m) (S : Col) =>
    ∃ P, works w P ∧ (Finset.univ.filter (fun x : Fin n => ∃ j, P j = {x})) = S
  let localPair := fun a : Fin n => Finset.univ.filter (fun z : Fin n =>
    z = a ∨ z.val = (a.val+3) % n)
  ∀ a b : Fin n, a ≠ b → a.val % 2 = b.val % 2 →
    ∃ w, paired w ∧ ∀ S, possible w S ↔ S = localPair a ∨ S = localPair b := by
  intro m hm n Col ListOfScans paired next works possible localPair a b hab hpar
  letI inst : ∀ p : Prop, Decidable p := Classical.propDecidable
  haveI : NeZero (2*m) := ⟨PEqualNP.Outside.L_lib_1953.ne2 m hm⟩
  let A0 : Fin (2*m) := ⟨2*m-2, PEqualNP.Outside.L_lib_1953.lt22 m hm⟩
  let three : Fin (2*m) := ⟨3, PEqualNP.Outside.L_lib_1953.lt3 m hm⟩
  let c : Fin (2*m) := A0 - a
  obtain ⟨he, he4⟩ := PEqualNP.Outside.L_lib_1953.normab m hm a b hab hpar A0 rfl
  have hac : (a + c).val = 2*m-2 := by
    show (a + (A0 - a)).val = 2*m-2
    rw [add_sub_cancel]
  have hLP : ∀ z : Fin (2*m), localPair z = {z, z + three} := by
    intro z
    ext y
    show y ∈ Finset.univ.filter (fun y : Fin (2*m) => y = z ∨ y.val = (z.val + 3) % (2*m)) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [Fin.ext_iff (a := y) (b := z + three), Fin.val_add]
  refine ⟨fun x => PEqualNP.Outside.L_lib_1953.w0 m (b + c).val (x + c), ?_, ?_⟩
  · show PEqualNP.Outside.L_lib_1953.Paired m (fun x => PEqualNP.Outside.L_lib_1953.w0 m (b + c).val (x + c))
    apply PEqualNP.Outside.L_lib_1953.pairedOf
    intro col
    obtain ⟨x, y, hxy, h⟩ := PEqualNP.Outside.L_lib_1953.paired0 m (b + c).val hm he he4 col
    refine ⟨x - c, y - c, fun h' => hxy (sub_left_injective h'), fun z => ?_⟩
    rw [h (z + c), eq_sub_iff_add_eq, eq_sub_iff_add_eq]
  · intro S
    show PEqualNP.Outside.L_lib_1953.Possible m
      (fun x => PEqualNP.Outside.L_lib_1953.w0 m (b + c).val (x + c)) S ↔ S = localPair a ∨ S = localPair b
    rw [hLP a, hLP b]
    have key1 : PEqualNP.Outside.L_lib_1953.Possible m
        (fun x => PEqualNP.Outside.L_lib_1953.w0 m (b + c).val (x + c)) S ↔
        PEqualNP.Outside.L_lib_1953.Possible m (PEqualNP.Outside.L_lib_1953.w0 m (b + c).val)
          (S.image (fun x => x + c)) := by
      constructor
      · intro h
        have h2 := PEqualNP.Outside.L_lib_1953.transP _ S c h
        have hw : (fun x => (fun x => PEqualNP.Outside.L_lib_1953.w0 m (b + c).val (x + c)) (x - c)) =
            PEqualNP.Outside.L_lib_1953.w0 m (b + c).val := by
          funext x; simp
        rw [hw] at h2
        exact h2
      · intro h
        have h2 := PEqualNP.Outside.L_lib_1953.transP _ _ (-c) h
        have hw : (fun x => PEqualNP.Outside.L_lib_1953.w0 m (b + c).val (x - -c)) =
            (fun x => PEqualNP.Outside.L_lib_1953.w0 m (b + c).val (x + c)) := by
          funext x; simp [sub_neg_eq_add]
        have hS : (S.image (fun x => x + c)).image (fun x => x + -c) = S := by
          rw [Finset.image_image]
          have : ((fun x : Fin (2*m) => x + -c) ∘ (fun x => x + c)) = id := by
            funext x; simp
          rw [this, Finset.image_id]
        rw [hw, hS] at h2
        exact h2
    rw [key1, PEqualNP.Outside.L_lib_1953.NT m (b + c).val hm he he4 (a + c) (b + c) three hac rfl rfl]
    have hi : ∀ T : Finset (Fin (2*m)), S.image (fun x => x + c) = T.image (fun x => x + c) ↔ S = T :=
      fun T => (Finset.image_injective (add_left_injective c)).eq_iff
    have e1 : ∀ z : Fin (2*m), ({z, z + three} : Finset (Fin (2*m))).image (fun x => x + c) =
        {z + c, z + c + three} := by
      intro z
      rw [Finset.image_insert, Finset.image_singleton, add_right_comm]
    rw [← hi, ← hi, e1, e1]
