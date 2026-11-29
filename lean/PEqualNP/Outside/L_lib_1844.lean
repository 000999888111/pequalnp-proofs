import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1844

open Finset

def ps (n a b : ℕ) : ℕ := if a ≤ b then b - a else b + n - a

theorem ps_lt {n a b : ℕ} (ha : a < n) (hb : b < n) : ps n a b < n := by
  unfold ps; split_ifs <;> omega

theorem smod {n y : ℕ} (h : y < n) : (y + 1) % n = if y + 1 = n then 0 else y + 1 := by
  split_ifs with h1
  · rw [h1, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

def sc {n : ℕ} (y : Fin n) : Fin n := ⟨(y.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt y.isLt)⟩

theorem sc_val {n : ℕ} (y : Fin n) : (sc y).val = if y.val + 1 = n then 0 else y.val + 1 :=
  smod y.isLt

def Edge {n : ℕ} (P : Finset (Fin n)) (a e : Fin n) : Prop :=
  a ≠ e ∧ ∀ z : Fin n, z ∈ P ↔ (0 < ps n a.val z.val ∧ ps n a.val z.val ≤ ps n a.val e.val)

theorem ex_pt {n : ℕ} (a : Fin n) (t : ℕ) (ht : t < n) : ∃ z : Fin n, ps n a.val z.val = t := by
  refine ⟨⟨if a.val + t < n then a.val + t else a.val + t - n, by split_ifs <;> omega⟩, ?_⟩
  have := a.isLt
  dsimp only; unfold ps; split_ifs <;> omega

theorem ps_inj {n : ℕ} (a z1 z2 : Fin n) (h : ps n a.val z1.val = ps n a.val z2.val) : z1 = z2 := by
  apply Fin.ext
  have := z1.isLt; have := z2.isLt; have := a.isLt
  unfold ps at h; split_ifs at h <;> omega

theorem edge_card {n : ℕ} {P : Finset (Fin n)} {a e : Fin n} (h : Edge P a e) :
    P.card = ps n a.val e.val := by
  have : P.card = (Finset.Icc 1 (ps n a.val e.val)).card := by
    apply Finset.card_bij (fun z _ => ps n a.val z.val)
    · intro z hz; rw [h.2] at hz; simp only [Finset.mem_Icc]; omega
    · intro z1 _ z2 _ hq; exact ps_inj a z1 z2 hq
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      have hen : ps n a.val e.val < n := ps_lt a.isLt e.isLt
      obtain ⟨z, hz⟩ := ex_pt a t (by omega)
      exact ⟨z, by rw [h.2]; omega, hz⟩
  rw [this, Nat.card_Icc]; omega

theorem edge_differ {n : ℕ} [DecidableEq (Fin n)] {P : Finset (Fin n)} {a e : Fin n}
    (h : Edge P a e) (U Q : Finset (Fin n))
    (hQ : ∀ x : Fin n, x ∈ Q ↔ ∃ y ∈ U, x.val = (y.val + 1) % n) :
    ((U ∩ P).card % 2 ≠ (Q ∩ P).card % 2) ↔ (a ∈ U ↔ e ∉ U) := by
  have hae := h.1
  have hne : ps n a.val e.val ≠ 0 := by
    intro h0; apply hae; exact Fin.ext (by have := a.isLt; have := e.isLt; unfold ps at h0; split_ifs at h0 <;> omega)
  have hen : ps n a.val e.val < n := ps_lt a.isLt e.isLt
  have haa : ps n a.val a.val = 0 := by unfold ps; simp
  set C := P.filter (fun z => z ≠ e) with hC
  have heP : e ∈ P := by rw [h.2]; omega
  have haP : a ∉ P := by rw [h.2]; omega
  have haC : a ∉ C := by rw [hC, mem_filter]; tauto
  have heC : e ∉ C := by rw [hC, mem_filter]; tauto
  have e1 : U ∩ P = (U ∩ C) ∪ (U ∩ {e}) := by
    ext z; simp only [mem_inter, mem_union, mem_singleton, hC, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; by_cases hz : z = e
      · right; exact ⟨h1, hz⟩
      · left; exact ⟨h1, h2, hz⟩
    · rintro (⟨h1, h2, _⟩ | ⟨h1, rfl⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, heP⟩
  have c1 : (U ∩ P).card = (U ∩ C).card + (if e ∈ U then 1 else 0) := by
    rw [e1, card_union_of_disjoint]
    · congr 1
      split_ifs with he
      · rw [inter_singleton_of_mem he, card_singleton]
      · rw [inter_singleton_of_notMem he, card_empty]
    · rw [disjoint_left]; intro z hz hz'
      simp only [mem_inter, mem_singleton] at hz hz'
      rw [hz'.2] at hz; exact heC hz.2
  have c2 : (Q ∩ P).card = (U ∩ insert a C).card := by
    symm
    apply Finset.card_bij (fun y _ => sc y)
    · intro y hy
      simp only [mem_inter, mem_insert, hC, mem_filter] at hy
      simp only [mem_inter]
      refine ⟨(hQ _).2 ⟨y, hy.1, rfl⟩, ?_⟩
      rw [h.2]
      have := sc_val y; have := y.isLt; have := a.isLt; have := e.isLt
      rcases hy.2 with rfl | ⟨hy2, hy3⟩
      · unfold ps at *; split_ifs at * <;> omega
      · rw [h.2] at hy2
        have hye : y.val ≠ e.val := fun q => hy3 (Fin.ext q)
        unfold ps at *; split_ifs at * <;> omega
    · intro y1 _ y2 _ hq
      apply Fin.ext
      have h1 := sc_val y1; have h2 := sc_val y2
      have := congrArg Fin.val hq
      have := y1.isLt; have := y2.isLt
      split_ifs at h1 h2 <;> omega
    · intro z hz
      simp only [mem_inter] at hz
      obtain ⟨y, hy, hyz⟩ := (hQ z).1 hz.1
      have hzs : z = sc y := Fin.ext hyz
      refine ⟨y, ?_, hzs.symm⟩
      simp only [mem_inter, mem_insert, hC, mem_filter]
      refine ⟨hy, ?_⟩
      have hz2 := (h.2 z).1 hz.2
      rw [hzs] at hz2
      by_cases hya : y = a
      · left; exact hya
      · right
        have hya' : y.val ≠ a.val := fun q => hya (Fin.ext q)
        refine ⟨?_, ?_⟩
        · rw [h.2]
          have := sc_val y; have := y.isLt; have := a.isLt; have := e.isLt
          unfold ps at *; split_ifs at * <;> omega
        · intro hye
          rw [hye] at hz2
          have := sc_val e; have := a.isLt; have := e.isLt
          unfold ps at *; split_ifs at * <;> omega
  have c3 : (U ∩ insert a C).card = (U ∩ C).card + (if a ∈ U then 1 else 0) := by
    split_ifs with ha
    · rw [inter_insert_of_mem ha, card_insert_of_notMem (fun q => haC (mem_inter.1 q).2)]
    · rw [inter_insert_of_notMem ha]; simp
  rw [c1, c2, c3]
  split_ifs <;> simp_all <;> omega

theorem card_shift {n : ℕ} (U Q : Finset (Fin n))
    (hQ : ∀ x : Fin n, x ∈ Q ↔ ∃ y ∈ U, x.val = (y.val + 1) % n) : Q.card = U.card := by
  symm
  apply Finset.card_bij (fun y _ => sc y)
  · intro y hy; exact (hQ _).2 ⟨y, hy, rfl⟩
  · intro y1 _ y2 _ hq
    apply Fin.ext
    have h1 := sc_val y1; have h2 := sc_val y2
    have := congrArg Fin.val hq
    have := y1.isLt; have := y2.isLt
    split_ifs at h1 h2 <;> omega
  · intro z hz
    obtain ⟨y, hy, hyz⟩ := (hQ z).1 hz
    exact ⟨y, hy, (Fin.ext hyz).symm⟩

theorem sc_ps {n : ℕ} (s y : Fin n) (h : sc y ≠ s) : ps n s.val (sc y).val = ps n s.val y.val + 1 := by
  have h1 := sc_val y; have := y.isLt; have := s.isLt
  have h2 : (sc y).val ≠ s.val := fun q => h (Fin.ext q)
  unfold ps at *; split_ifs at * <;> omega

theorem classify {n : ℕ} [DecidableEq (Fin n)] (P Q : Finset (Fin n))
    (hQ : ∀ x : Fin n, x ∈ Q ↔ ∃ y ∈ P, x.val = (y.val + 1) % n) (hI : (P \ Q).card ≤ 1) :
    (P = ∅ ∨ P = univ) ∨ ∃ a e, Edge P a e := by
  by_cases hP : P = ∅
  · exact Or.inl (Or.inl hP)
  have hPn : P.Nonempty := nonempty_iff_ne_empty.2 hP
  have hs : ∃ s ∈ P, ∀ z ∈ P, z ≠ s → ∃ y ∈ P, z = sc y := by
    by_cases hD : (P \ Q).Nonempty
    · obtain ⟨s, hs⟩ := hD
      refine ⟨s, (mem_sdiff.1 hs).1, fun z hz hzs => ?_⟩
      by_cases hzQ : z ∈ Q
      · obtain ⟨y, hy, hyz⟩ := (hQ z).1 hzQ
        exact ⟨y, hy, Fin.ext hyz⟩
      · exact absurd (card_le_one.1 hI z (mem_sdiff.2 ⟨hz, hzQ⟩) s hs) hzs
    · obtain ⟨s, hs⟩ := hPn
      refine ⟨s, hs, fun z hz _ => ?_⟩
      by_cases hzQ : z ∈ Q
      · obtain ⟨y, hy, hyz⟩ := (hQ z).1 hzQ
        exact ⟨y, hy, Fin.ext hyz⟩
      · exact absurd ⟨z, mem_sdiff.2 ⟨hz, hzQ⟩⟩ hD
  obtain ⟨s, hsP, hpre⟩ := hs
  have hss : ps n s.val s.val = 0 := by unfold ps; simp
  have down : ∀ m, ∀ z ∈ P, ps n s.val z.val = m → ∀ t ≤ m, ∃ w ∈ P, ps n s.val w.val = t := by
    intro m
    induction m with
    | zero => intro z hz hm t ht; exact ⟨z, hz, by omega⟩
    | succ m ih =>
      intro z hz hm t ht
      have hzs : z ≠ s := by rintro rfl; omega
      obtain ⟨y, hy, rfl⟩ := hpre z hz hzs
      rw [sc_ps s y hzs] at hm
      rcases Nat.lt_or_ge t (m + 1) with h1 | h1
      · exact ih y hy (by omega) t (by omega)
      · exact ⟨sc y, hz, by rw [sc_ps s y hzs]; omega⟩
  have inj : Set.InjOn (fun w : Fin n => ps n s.val w.val) (P : Set (Fin n)) :=
    fun w1 _ w2 _ hq => ps_inj s w1 w2 hq
  have hfw : ∀ z ∈ P, ps n s.val z.val < P.card := by
    intro z hz
    have sub : range (ps n s.val z.val + 1) ⊆ P.image (fun w => ps n s.val w.val) := by
      intro t ht
      rw [mem_range] at ht
      obtain ⟨w, hw, hwt⟩ := down _ z hz rfl t (by omega)
      exact mem_image.2 ⟨w, hw, hwt⟩
    have := card_le_card sub
    rw [card_range, card_image_of_injOn inj] at this
    omega
  have hbw : ∀ z : Fin n, ps n s.val z.val < P.card → z ∈ P := by
    intro z hz
    have sub : P.image (fun w => ps n s.val w.val) ⊆ range P.card := by
      intro t ht
      obtain ⟨w, hw, rfl⟩ := mem_image.1 ht
      exact mem_range.2 (hfw w hw)
    have eq := eq_of_subset_of_card_le sub (by rw [card_range, card_image_of_injOn inj])
    have : ps n s.val z.val ∈ P.image (fun w => ps n s.val w.val) := by
      rw [eq]; exact mem_range.2 hz
    obtain ⟨w, hw, hwz⟩ := mem_image.1 this
    rw [ps_inj s w z hwz] at hw; exact hw
  have hL1 : 1 ≤ P.card := card_pos.2 ⟨s, hsP⟩
  have hLn : P.card ≤ n := by
    have := card_le_univ P; simpa using this
  rcases Nat.lt_or_ge P.card n with hlt | hge
  · right
    obtain ⟨a, ha⟩ := ex_pt s (n - 1) (by omega)
    obtain ⟨e, he⟩ := ex_pt s (P.card - 1) (by omega)
    refine ⟨a, e, ?_, ?_⟩
    · rintro rfl; omega
    · intro z
      constructor
      · intro hz
        have := hfw z hz
        have := a.isLt; have := e.isLt; have := s.isLt; have := z.isLt
        unfold ps at *; split_ifs at * <;> omega
      · intro hz
        apply hbw
        have := a.isLt; have := e.isLt; have := s.isLt; have := z.isLt
        unfold ps at *; split_ifs at * <;> omega
  · left; right
    apply eq_univ_of_forall
    intro z; apply hbw
    have := ps_lt s.isLt z.isLt
    omega

theorem triv_differ {n : ℕ} [DecidableEq (Fin n)] (P U Q : Finset (Fin n))
    (hQ : ∀ x : Fin n, x ∈ Q ↔ ∃ y ∈ U, x.val = (y.val + 1) % n) (hP : P = ∅ ∨ P = univ) :
    (U ∩ P).card % 2 = (Q ∩ P).card % 2 := by
  rcases hP with rfl | rfl
  · simp
  · rw [inter_univ, inter_univ, card_shift U Q hQ]

theorem edge_interval {n : ℕ} [DecidableEq (Fin n)] {P Q : Finset (Fin n)} {a e : Fin n}
    (h : Edge P a e) (hQ : ∀ x : Fin n, x ∈ Q ↔ ∃ y ∈ P, x.val = (y.val + 1) % n) :
    (P \ Q).card ≤ 1 := by
  have one : ∀ x ∈ P \ Q, ps n a.val x.val = 1 := by
    intro x hx
    rw [mem_sdiff, h.2] at hx
    by_contra hne
    obtain ⟨y, hy⟩ := ex_pt a (ps n a.val x.val - 1) (by have := ps_lt a.isLt x.isLt; omega)
    apply hx.2
    rw [hQ]
    refine ⟨y, ?_, ?_⟩
    · rw [h.2]
      have := ps_lt a.isLt e.isLt
      omega
    · rw [smod y.isLt]
      have := a.isLt; have := x.isLt; have := y.isLt
      unfold ps at *; split_ifs at * <;> omega
  apply card_le_one.2
  intro x hx y hy
  exact ps_inj a x y (by rw [one x hx, one y hy])

theorem AR1 {n z0 z w0 w : ℕ} (h0 : z0 < n) (h1 : z < n) (h2 : w0 < n) (h3 : w < n) (hw : w ≠ w0)
    (a1 : ps n z w ≤ ps n z w0) (a2 : ps n z0 w0 ≤ ps n z0 w) :
    ps n z0 w0 < ps n z0 z ∧ ps n z0 z ≤ ps n z0 w := by
  unfold ps at *; split_ifs at * <;> omega

theorem AR3 {n z0 z a e : ℕ} (h0 : z0 < n) (h1 : z < n) (h2 : a < n) (h3 : e < n) (hz : z0 ≠ z)
    (hae : a ≠ e) (hx : ps n z0 a < ps n z0 z ↔ ¬ ps n z0 e < ps n z0 z) :
    ((0 < ps n a z0 ∧ ps n a z0 ≤ ps n a e) ↔ ¬(0 < ps n a z ∧ ps n a z ≤ ps n a e)) := by
  unfold ps at *; split_ifs at * <;> omega

theorem AR4 {n v w z : ℕ} (h0 : v < n) (h1 : w < n) (h2 : z < n) (hvw : v ≠ w)
    (a1 : ps n z w ≤ ps n z v) : 0 < ps n v z ∧ ps n v z ≤ ps n v w := by
  unfold ps at *; split_ifs at * <;> omega

theorem AR5 {n v w w' Lw Rv : ℕ} (h0 : v < n) (h1 : w < n) (h2 : w' < n) (hvw : v ≠ w) (hvw' : v ≠ w')
    (a1 : w' = w ∨ Lw ≤ ps n w' w) (a2 : Rv = ps n v w') (a3 : Lw = ps n v w) : Lw ≤ Rv := by
  unfold ps at *; split_ifs at * <;> omega

theorem AR6 {n b w a e Rb : ℕ} (h0 : b < n) (h1 : w < n) (h2 : a < n) (h3 : e < n) (hae : a ≠ e)
    (a1 : a = b ∨ Rb ≤ ps n b a) (a2 : e = b ∨ Rb ≤ ps n b e) (a3 : ps n b w = Rb)
    (a4 : ps n a e < Rb) (a5 : 0 < ps n a w) (a6 : ps n a w ≤ ps n a e) : False := by
  unfold ps at *; split_ifs at * <;> omega

theorem AR7 {n b1 b2 a e R1 R2 cap : ℕ} (h0 : b1 < n) (h1 : b2 < n) (h2 : a < n) (h3 : e < n)
    (hb : b1 ≠ b2) (hae : a ≠ e)
    (a1 : a = b1 ∨ R1 ≤ ps n b1 a) (a2 : e = b1 ∨ R1 ≤ ps n b1 e)
    (a3 : a = b2 ∨ R2 ≤ ps n b2 a) (a4 : e = b2 ∨ R2 ≤ ps n b2 e)
    (c1 : cap < R1) (c2 : cap < R2) (c3 : ps n a e ≤ cap)
    (hx : (0 < ps n b1 a ∧ ps n b1 a ≤ ps n b1 b2) ↔ ¬(0 < ps n b1 e ∧ ps n b1 e ≤ ps n b1 b2)) :
    False := by
  unfold ps at *; split_ifs at * <;> omega

theorem AR8 {n b x p q a e Lx Rx Rb cap : ℕ} (h0 : b < n) (h1 : x < n) (h2 : p < n) (h3 : q < n)
    (hpq : (a = p ∧ e = q) ∨ (a = q ∧ e = p)) (hpx : p ≠ x) (hqx : q ≠ x) (hxb : x ≠ b)
    (k1 : p ≠ b ∧ ps n b p < ps n b x) (k2 : q = b ∨ ps n b x < ps n b q)
    (r1 : Rx ≤ ps n x q) (r2 : Lx ≤ ps n p x) (r3 : Rb ≤ ps n b p)
    (c1 : cap < Lx + Rx) (c2 : cap < Rb) (c3 : ps n a e ≤ cap) : False := by
  unfold ps at *; split_ifs at * <;> omega

theorem fin_arith (n g c0 M k : ℕ) (hg : g ≤ n) (h1 : c0 ≤ M) (h2 : 2 * k ≤ c0 + M) :
    k * min n (2 * (n - g)) ≤ c0 * g + (n - g) * M := by
  obtain ⟨d, rfl⟩ : ∃ d, n = g + d := ⟨n - g, by omega⟩
  rw [Nat.add_sub_cancel_left]
  rcases Nat.lt_or_ge c0 k with hc | hc
  · rcases Nat.lt_or_ge g d with hd | hd
    · have : k * min (g + d) (2 * d) ≤ k * (g + d) := Nat.mul_le_mul_left _ (min_le_left _ _)
      nlinarith
    · have : k * min (g + d) (2 * d) ≤ k * (2 * d) := Nat.mul_le_mul_left _ (min_le_right _ _)
      nlinarith
  · have : k * min (g + d) (2 * d) ≤ k * (g + d) := Nat.mul_le_mul_left _ (min_le_left _ _)
    nlinarith

theorem cost_lb {n h k cap : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card)
    (P : Fin h → Finset (Fin n)) (a e : Fin h → Fin n) (T : Finset (Fin h))
    (hT : ∀ j ∈ T, a j ∈ S ∧ e j ∈ S ∧ a j ≠ e j ∧ (P j).card ≤ cap ∧
      ∀ z, z ∈ P j ↔ (0 < ps n (a j).val z.val ∧ ps n (a j).val z.val ≤ ps n (a j).val (e j).val))
    (hcut : ∀ A ⊆ S, A.Nonempty → (∃ y ∈ S, y ∉ A) →
      2 * k ≤ (T.filter (fun j => (a j ∈ A ↔ e j ∉ A))).card)
    (R Lf : Fin n → ℕ)
    (hR : ∀ x ∈ S, (∀ y ∈ S, y ≠ x → R x ≤ ps n x.val y.val) ∧ ∃ y ∈ S, y ≠ x ∧ R x = ps n x.val y.val)
    (hL : ∀ x ∈ S, (∀ y ∈ S, y ≠ x → Lf x ≤ ps n y.val x.val) ∧ ∃ y ∈ S, y ≠ x ∧ Lf x = ps n y.val x.val)
    (lg : ℕ) (hlg : (∀ x ∈ S, R x ≤ lg) ∧ ∃ x ∈ S, lg = R x) :
    k * min n (2 * (n - lg)) ≤ ∑ j ∈ T, (P j).card ∧
      ∀ β ∈ S, cap < R β → 2 * k * (n - lg) ≤ ∑ j ∈ T, (P j).card := by
  have hSne : S.Nonempty := card_pos.1 (by omega)
  have hν : ∀ z : Fin n, ∃ w ∈ S, ∀ y ∈ S, ps n z.val w.val ≤ ps n z.val y.val :=
    fun z => S.exists_min_image _ hSne
  choose ν hνS hνm using hν
  set c : Fin n → ℕ := fun z => (T.filter (fun j => z ∈ P j)).card with hc
  have hsum : ∑ j ∈ T, (P j).card = ∑ z, c z := by
    have : ∀ j, (P j).card = ∑ z, (if z ∈ P j then 1 else 0) := by
      intro j; rw [← card_filter]; congr 1; ext z; simp
    rw [sum_congr rfl (fun j _ => this j), sum_comm]
    apply sum_congr rfl; intro z _; rw [hc]; dsimp only; rw [card_filter]
  have pair : ∀ z0 z, ν z ≠ ν z0 → 2 * k ≤ c z0 + c z := by
    intro z0 z hne
    have hv : (ν z).val ≠ (ν z0).val := fun q => hne (Fin.ext q)
    have ar := AR1 z0.isLt z.isLt (ν z0).isLt (ν z).isLt hv (hνm z _ (hνS z0)) (hνm z0 _ (hνS z))
    have hz : z0 ≠ z := by rintro rfl; exact hne rfl
    have hz' : z0.val ≠ z.val := fun q => hz (Fin.ext q)
    set A := S.filter (fun y => ps n z0.val y.val < ps n z0.val z.val) with hA
    have h1 := hcut A (filter_subset _ _) ⟨ν z0, mem_filter.2 ⟨hνS z0, ar.1⟩⟩
      ⟨ν z, hνS z, fun q => by rw [hA, mem_filter] at q; omega⟩
    refine h1.trans ?_
    rw [hc]; dsimp only
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro j hj
    rw [mem_filter] at hj
    obtain ⟨ha, he, hae, _, hP⟩ := hT j hj.1
    have hae' : (a j).val ≠ (e j).val := fun q => hae (Fin.ext q)
    have hx : ps n z0.val (a j).val < ps n z0.val z.val ↔ ¬ ps n z0.val (e j).val < ps n z0.val z.val := by
      have := hj.2; simp only [hA, mem_filter, ha, he, true_and] at this; exact this
    have := AR3 z0.isLt z.isLt (a j).isLt (e j).isLt hz' hae' hx
    rw [mem_union, mem_filter, mem_filter, hP, hP]
    tauto
  have hG : ∀ z0, (univ.filter (fun z => ν z = ν z0)).card ≤ lg := by
    intro z0
    obtain ⟨_, v, hvS, hvw, hLv⟩ := hL (ν z0) (hνS z0)
    have hvw' : v.val ≠ (ν z0).val := fun q => hvw (Fin.ext q)
    have sub : univ.filter (fun z => ν z = ν z0) ⊆
        univ.filter (fun z => 0 < ps n v.val z.val ∧ ps n v.val z.val ≤ ps n v.val (ν z0).val) := by
      intro z hz
      rw [mem_filter] at hz ⊢
      refine ⟨mem_univ _, ?_⟩
      have := hνm z v hvS
      rw [hz.2] at this
      exact AR4 v.isLt (ν z0).isLt z.isLt hvw' this
    have ec := edge_card (P := univ.filter (fun z => 0 < ps n v.val z.val ∧
      ps n v.val z.val ≤ ps n v.val (ν z0).val)) (a := v) (e := ν z0) ⟨hvw, fun z => by simp⟩
    obtain ⟨_, w', hw'S, hw'v, hRv⟩ := (hR v hvS)
    have hle : Lf (ν z0) ≤ R v := by
      have hvw'' : v.val ≠ w'.val := fun q => hw'v (Fin.ext q).symm
      refine AR5 v.isLt (ν z0).isLt w'.isLt hvw' hvw'' ?_ hRv hLv
      by_cases hq : w' = ν z0
      · left; rw [hq]
      · right; exact (hL (ν z0) (hνS z0)).1 w' hw'S hq
    have := card_le_card sub
    rw [ec, ← hLv] at this
    exact this.trans (hle.trans (hlg.1 v hvS))
  have core : ∀ z0, (∀ z, c z0 ≤ c z) →
      c z0 * (univ.filter (fun z => ν z = ν z0)).card + (n - (univ.filter (fun z => ν z = ν z0)).card) *
        (2 * k - c z0 + c z0 - min (2 * k - c z0) (c z0)) ≤ ∑ z, c z := by
    intro z0 hmin
    set G := univ.filter (fun z => ν z = ν z0)
    rw [← sum_filter_add_sum_filter_not univ (fun z => ν z = ν z0)]
    apply add_le_add
    · rw [mul_comm]; exact card_nsmul_le_sum _ _ _ (fun z hz => hmin z)
    · have hcard : (univ.filter (fun z => ¬ ν z = ν z0)).card = n - G.card := by
        rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin]
      rw [← hcard]
      apply card_nsmul_le_sum
      intro z hz
      rw [mem_filter] at hz
      have := pair z0 z hz.2
      have := hmin z
      omega
  obtain ⟨z0, -, hz0⟩ := (univ : Finset (Fin n)).exists_min_image c ⟨⟨0, by
    obtain ⟨x, _⟩ := hSne; exact Nat.zero_lt_of_lt x.isLt⟩, mem_univ _⟩
  have hmin : ∀ z, c z0 ≤ c z := fun z => hz0 z (mem_univ _)
  have hc0 := core z0 hmin
  have hgl := hG z0
  have hlgn : lg ≤ n := by
    obtain ⟨x, hx, rfl⟩ := hlg.2
    obtain ⟨_, y, _, _, hy⟩ := hR x hx
    rw [hy]; exact (ps_lt x.isLt y.isLt).le
  rw [hsum]
  constructor
  · refine le_trans ?_ (le_trans (fin_arith n _ (c z0) (2 * k - c z0 + c z0 - min (2 * k - c z0) (c z0)) k
      (hgl.trans hlgn) (by omega) (by omega)) hc0)
    apply Nat.mul_le_mul_left
    apply min_le_min_left
    omega
  · intro β hβ hcap
    obtain ⟨_, w, hwS, hwβ, hRw⟩ := hR β hβ
    have hcw : c w = 0 := by
      rw [hc]; dsimp only
      rw [card_eq_zero, filter_eq_empty_iff]
      intro j hj hwj
      obtain ⟨ha, he, hae, hcj, hP⟩ := hT j hj
      rw [hP] at hwj
      have hae' : (a j).val ≠ (e j).val := fun q => hae (Fin.ext q)
      have e1 : (a j).val = β.val ∨ R β ≤ ps n β.val (a j).val := by
        by_cases hq : a j = β
        · left; rw [hq]
        · right; exact (hR β hβ).1 _ ha hq
      have e2 : (e j).val = β.val ∨ R β ≤ ps n β.val (e j).val := by
        by_cases hq : e j = β
        · left; rw [hq]
        · right; exact (hR β hβ).1 _ he hq
      have ec := edge_card (P := P j) ⟨hae, hP⟩
      exact AR6 β.isLt w.isLt (a j).isLt (e j).isLt hae' e1 e2 hRw.symm (by omega) hwj.1 hwj.2
    have h0 : c z0 = 0 := by have := hmin w; omega
    rw [h0] at hc0
    have : 2 * k * (n - lg) ≤ (n - (univ.filter (fun z => ν z = ν z0)).card) * (2 * k) := by
      rw [mul_comm]; apply Nat.mul_le_mul_right; omega
    refine this.trans (le_trans ?_ hc0)
    simp

theorem AR9 {n b x v Lx Rb cap : ℕ} (h0 : b < n) (h1 : x < n) (h2 : v < n) (hvx : v ≠ x) (hxb : x ≠ b)
    (a1 : Lx = ps n v x) (a2 : Lx ≤ cap) (a3 : Rb ≤ ps n b x) (a4 : cap < Rb) (a5 : v = b → Rb ≤ ps n v x) :
    v ≠ b ∧ ps n b v < ps n b x := by
  unfold ps at *; split_ifs at * <;> omega

theorem AR10 {n b x q : ℕ} (h0 : b < n) (h1 : x < n) (h2 : q < n) (hqx : q ≠ x)
    (a1 : ¬(q ≠ b ∧ ps n b q < ps n b x)) : q = b ∨ ps n b x < ps n b q := by
  unfold ps at *; split_ifs at * <;> omega

theorem AR11 {n b x p : ℕ} (h0 : b < n) (h1 : x < n) (h2 : p < n) (hpx : p ≠ x)
    (a1 : ¬(p = b ∨ ps n b x < ps n b p)) : p ≠ b ∧ ps n b p < ps n b x := by
  unfold ps at *; split_ifs at * <;> omega

theorem blocked_le {n h k cap : ℕ} (hk : 0 < k) (S : Finset (Fin n))
    (P : Fin h → Finset (Fin n)) (a e : Fin h → Fin n) (T : Finset (Fin h))
    (hT : ∀ j ∈ T, a j ∈ S ∧ e j ∈ S ∧ a j ≠ e j ∧ (P j).card ≤ cap ∧
      ∀ z, z ∈ P j ↔ (0 < ps n (a j).val z.val ∧ ps n (a j).val z.val ≤ ps n (a j).val (e j).val))
    (hcut : ∀ A ⊆ S, A.Nonempty → (∃ y ∈ S, y ∉ A) →
      2 * k ≤ (T.filter (fun j => (a j ∈ A ↔ e j ∉ A))).card)
    (R : Fin n → ℕ)
    (hR : ∀ x ∈ S, (∀ y ∈ S, y ≠ x → R x ≤ ps n x.val y.val))
    (b1 b2 : Fin n) (hb1 : b1 ∈ S) (hb2 : b2 ∈ S) (hne : b1 ≠ b2) (c1 : cap < R b1) (c2 : cap < R b2) :
    False := by
  set A := S.filter (fun y => 0 < ps n b1.val y.val ∧ ps n b1.val y.val ≤ ps n b1.val b2.val) with hA
  have hb12 : b1.val ≠ b2.val := fun q => hne (Fin.ext q)
  have hpos : 0 < ps n b1.val b2.val := by
    have := b1.isLt; have := b2.isLt; unfold ps; split_ifs <;> omega
  have h1 := hcut A (filter_subset _ _) ⟨b2, mem_filter.2 ⟨hb2, hpos, le_rfl⟩⟩
    ⟨b1, hb1, fun q => by
      rw [hA, mem_filter] at q; have : ps n b1.val b1.val = 0 := by unfold ps; simp
      omega⟩
  obtain ⟨j, hj⟩ : (T.filter (fun j => (a j ∈ A ↔ e j ∉ A))).Nonempty := card_pos.1 (by omega)
  rw [mem_filter] at hj
  obtain ⟨ha, he, hae, hcj, hP⟩ := hT j hj.1
  have ec := edge_card (P := P j) ⟨hae, hP⟩
  have hae' : (a j).val ≠ (e j).val := fun q => hae (Fin.ext q)
  have f : ∀ (b y : Fin n), b ∈ S → y ∈ S → (y.val = b.val ∨ R b ≤ ps n b.val y.val) := by
    intro b y hb hy
    by_cases hq : y = b
    · left; rw [hq]
    · right; exact hR b hb y hy hq
  have hx := hj.2
  simp only [hA, mem_filter, ha, he, true_and] at hx
  exact AR7 b1.isLt b2.isLt (a j).isLt (e j).isLt hb12 hae' (f b1 _ hb1 ha) (f b1 _ hb1 he)
    (f b2 _ hb2 ha) (f b2 _ hb2 he) c1 c2 (by omega) hx

theorem count_lb {n h k cap : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card)
    (P : Fin h → Finset (Fin n)) (a e : Fin h → Fin n) (T : Finset (Fin h))
    (hT : ∀ j ∈ T, a j ∈ S ∧ e j ∈ S ∧ a j ≠ e j ∧ (P j).card ≤ cap ∧
      ∀ z, z ∈ P j ↔ (0 < ps n (a j).val z.val ∧ ps n (a j).val z.val ≤ ps n (a j).val (e j).val))
    (hcut : ∀ A ⊆ S, A.Nonempty → (∃ y ∈ S, y ∉ A) →
      2 * k ≤ (T.filter (fun j => (a j ∈ A ↔ e j ∉ A))).card)
    (R Lf : Fin n → ℕ)
    (hR : ∀ x ∈ S, (∀ y ∈ S, y ≠ x → R x ≤ ps n x.val y.val) ∧ ∃ y ∈ S, y ≠ x ∧ R x = ps n x.val y.val)
    (hL : ∀ x ∈ S, (∀ y ∈ S, y ≠ x → Lf x ≤ ps n y.val x.val) ∧ ∃ y ∈ S, y ≠ x ∧ Lf x = ps n y.val x.val)
    (JS : Finset (Fin n)) (hJS : ∀ x, x ∈ JS ↔ x ∈ S ∧ Lf x ≤ cap ∧ R x ≤ cap ∧ cap < Lf x + R x)
    (jnt : ℕ) (hj : jnt = 0 ∨ ((∃ β ∈ S, cap < R β) ∧ jnt = JS.card)) :
    k * (S.card + jnt) ≤ T.card := by
  set deg : Fin n → ℕ := fun x => (T.filter (fun j => a j = x ∨ e j = x)).card with hdeg
  have up : ∑ x ∈ S, deg x ≤ 2 * T.card := by
    rw [hdeg]; dsimp only
    simp only [card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro j _
    rw [← card_filter]
    refine (card_le_card (t := {a j, e j}) ?_).trans (card_le_two)
    intro x hx; rw [mem_filter] at hx; rw [mem_insert, mem_singleton]
    rcases hx.2 with q | q
    · left; exact q.symm
    · right; exact q.symm
  have d1 : ∀ x ∈ S, 2 * k ≤ deg x := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ S, y ≠ x := by
      by_contra hc; push Not at hc
      have : S ⊆ {x} := fun y hy => mem_singleton.2 (hc y hy)
      have := card_le_card this; simp at this; omega
    refine (hcut {x} (singleton_subset_iff.2 hx) ⟨x, mem_singleton_self x⟩
      ⟨y, hy, fun q => hyx (mem_singleton.1 q)⟩).trans (card_le_card ?_)
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    simp only [mem_singleton] at hj
    tauto
  have d2 : ∀ β ∈ S, cap < R β → ∀ x ∈ JS, 4 * k ≤ deg x := by
    intro β hβ hcb x hx
    obtain ⟨hxS, hLx, hRx, hJx⟩ := (hJS x).1 hx
    have hxb : x ≠ β := by rintro rfl; omega
    have hxb' : x.val ≠ β.val := fun q => hxb (Fin.ext q)
    set AL := S.filter (fun y => y ≠ β ∧ ps n β.val y.val < ps n β.val x.val) with hAL
    set AR := S.filter (fun y => y = β ∨ ps n β.val x.val < ps n β.val y.val) with hAR
    have hxAL : x ∉ AL := by rw [hAL, mem_filter]; omega
    have hxAR : x ∉ AR := by rw [hAR, mem_filter]; omega
    have hRbx := (hR β hβ).1 x hxS hxb
    obtain ⟨-, v, hvS, hvx, hLv⟩ := hL x hxS
    have hvx' : v.val ≠ x.val := fun q => hvx (Fin.ext q)
    have hv := AR9 β.isLt x.isLt v.isLt hvx' hxb' hLv hLx hRbx hcb (by
      intro q; rw [show v = β from Fin.ext q]; exact hRbx)
    have hvAL : v ∈ AL := by
      rw [hAL, mem_filter]; exact ⟨hvS, fun q => hv.1 (congrArg Fin.val q), hv.2⟩
    have key : ∀ j ∈ T, ∀ p q : Fin n, ((a j = p ∧ e j = q) ∨ (a j = q ∧ e j = p)) →
        p ∈ AL → q ∈ AR → False := by
      intro j hjT p q hpq hp hq
      obtain ⟨ha, he, hae, hcj, hP⟩ := hT j hjT
      have ec := edge_card (P := P j) ⟨hae, hP⟩
      rw [hAL, mem_filter] at hp
      rw [hAR, mem_filter] at hq
      have hpx : p.val ≠ x.val := fun q' => by rw [Fin.ext q'] at hp; omega
      have hqx : q.val ≠ x.val := fun q' => by rw [Fin.ext q'] at hq; omega
      have r1 := (hR x hxS).1 q hq.1 (fun q' => hqx (congrArg Fin.val q'))
      have r2 := (hL x hxS).1 p hp.1 (fun q' => hpx (congrArg Fin.val q'))
      have r3 := (hR β hβ).1 p hp.1 hp.2.1
      have hpq' : ((a j).val = p.val ∧ (e j).val = q.val) ∨ ((a j).val = q.val ∧ (e j).val = p.val) := by
        rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [h1, h2]; exact ⟨rfl, rfl⟩
        · right; rw [h1, h2]; exact ⟨rfl, rfl⟩
      have k2 : q.val = β.val ∨ ps n β.val x.val < ps n β.val q.val := by
        rcases hq.2 with h | h
        · left; rw [h]
        · right; exact h
      exact AR8 β.isLt x.isLt p.isLt q.isLt hpq' hpx hqx hxb'
        ⟨fun q' => hp.2.1 (Fin.ext q'), hp.2.2⟩ k2 r1 r2 r3 hJx hcb (by omega)
    have cL : (T.filter (fun j => (a j ∈ AL ↔ e j ∉ AL))) ⊆
        T.filter (fun j => (a j = x ∧ e j ∈ AL) ∨ (e j = x ∧ a j ∈ AL)) := by
      intro j hj
      rw [mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      obtain ⟨ha, he, hae, _, _⟩ := hT j hj.1
      by_cases h1 : a j ∈ AL
      · have h2 : e j ∉ AL := hj.2.1 h1
        by_cases h3 : e j = x
        · right; exact ⟨h3, h1⟩
        · exfalso
          have := AR10 β.isLt x.isLt (e j).isLt (fun q => h3 (Fin.ext q)) (by
            intro q; apply h2; rw [hAL, mem_filter]; exact ⟨he, fun q' => q.1 (congrArg Fin.val q'), q.2⟩)
          refine key j hj.1 (a j) (e j) (Or.inl ⟨rfl, rfl⟩) h1 ?_
          rw [hAR, mem_filter]
          rcases this with q | q
          · exact ⟨he, Or.inl (Fin.ext q)⟩
          · exact ⟨he, Or.inr q⟩
      · have h2 : e j ∈ AL := by tauto
        by_cases h3 : a j = x
        · left; exact ⟨h3, h2⟩
        · exfalso
          have := AR10 β.isLt x.isLt (a j).isLt (fun q => h3 (Fin.ext q)) (by
            intro q; apply h1; rw [hAL, mem_filter]; exact ⟨ha, fun q' => q.1 (congrArg Fin.val q'), q.2⟩)
          refine key j hj.1 (e j) (a j) (Or.inr ⟨rfl, rfl⟩) h2 ?_
          rw [hAR, mem_filter]
          rcases this with q | q
          · exact ⟨ha, Or.inl (Fin.ext q)⟩
          · exact ⟨ha, Or.inr q⟩
    have cR : (T.filter (fun j => (a j ∈ AR ↔ e j ∉ AR))) ⊆
        T.filter (fun j => (a j = x ∧ e j ∈ AR) ∨ (e j = x ∧ a j ∈ AR)) := by
      intro j hj
      rw [mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      obtain ⟨ha, he, hae, _, _⟩ := hT j hj.1
      by_cases h1 : a j ∈ AR
      · have h2 : e j ∉ AR := hj.2.1 h1
        by_cases h3 : e j = x
        · right; exact ⟨h3, h1⟩
        · exfalso
          have := AR11 β.isLt x.isLt (e j).isLt (fun q => h3 (Fin.ext q)) (by
            intro q; apply h2; rw [hAR, mem_filter]
            rcases q with q | q
            · exact ⟨he, Or.inl (Fin.ext q)⟩
            · exact ⟨he, Or.inr q⟩)
          refine key j hj.1 (e j) (a j) (Or.inr ⟨rfl, rfl⟩) ?_ h1
          rw [hAL, mem_filter]; exact ⟨he, fun q' => this.1 (congrArg Fin.val q'), this.2⟩
      · have h2 : e j ∈ AR := by tauto
        by_cases h3 : a j = x
        · left; exact ⟨h3, h2⟩
        · exfalso
          have := AR11 β.isLt x.isLt (a j).isLt (fun q => h3 (Fin.ext q)) (by
            intro q; apply h1; rw [hAR, mem_filter]
            rcases q with q | q
            · exact ⟨ha, Or.inl (Fin.ext q)⟩
            · exact ⟨ha, Or.inr q⟩)
          refine key j hj.1 (a j) (e j) (Or.inl ⟨rfl, rfl⟩) ?_ h2
          rw [hAL, mem_filter]; exact ⟨ha, fun q' => this.1 (congrArg Fin.val q'), this.2⟩
    have nL := hcut AL (filter_subset _ _) ⟨v, hvAL⟩ ⟨x, hxS, hxAL⟩
    have nR := hcut AR (filter_subset _ _) ⟨β, by rw [hAR, mem_filter]; exact ⟨hβ, Or.inl rfl⟩⟩
      ⟨x, hxS, hxAR⟩
    have disj : Disjoint (T.filter (fun j => (a j = x ∧ e j ∈ AL) ∨ (e j = x ∧ a j ∈ AL)))
        (T.filter (fun j => (a j = x ∧ e j ∈ AR) ∨ (e j = x ∧ a j ∈ AR))) := by
      rw [disjoint_left]
      intro j h1 h2
      rw [mem_filter] at h1 h2
      have hd : ∀ y, y ∈ AL → y ∈ AR → False := by
        intro y h3 h4
        rw [hAL, mem_filter] at h3; rw [hAR, mem_filter] at h4
        rcases h4.2 with q | q
        · exact h3.2.1 q
        · omega
      obtain ⟨_, _, hae, _, _⟩ := hT j h1.1
      rcases h1.2 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases h2.2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · exact hd _ p2 q2
      · exact hae (p1.trans q1.symm)
      · exact hae (q1.trans p1.symm)
      · exact hd _ p2 q2
    have := card_union_of_disjoint disj
    have sub : (T.filter (fun j => (a j = x ∧ e j ∈ AL) ∨ (e j = x ∧ a j ∈ AL))) ∪
        (T.filter (fun j => (a j = x ∧ e j ∈ AR) ∨ (e j = x ∧ a j ∈ AR))) ⊆
        T.filter (fun j => a j = x ∨ e j = x) := by
      intro j hj
      simp only [mem_union, mem_filter] at hj
      rw [mem_filter]
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by tauto⟩
      · exact ⟨h1, by tauto⟩
    have := card_le_card sub
    have := card_le_card cL
    have := card_le_card cR
    rw [hdeg]; dsimp only
    omega
  have hJS' : JS ⊆ S := fun x hx => ((hJS x).1 hx).1
  rcases hj with rfl | ⟨⟨β, hβ, hcb⟩, rfl⟩
  · have : ∑ x ∈ S, 2 * k ≤ ∑ x ∈ S, deg x := sum_le_sum d1
    rw [sum_const, smul_eq_mul] at this
    nlinarith
  · have : ∑ x ∈ S, (2 * k + if x ∈ JS then 2 * k else 0) ≤ ∑ x ∈ S, deg x := by
      apply sum_le_sum
      intro x hx
      split_ifs with hq
      · have := d2 β hβ hcb x hq; omega
      · have := d1 x hx; omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul,
      filter_mem_eq_inter, inter_eq_right.2 hJS'] at this
    nlinarith

theorem LR (g : ℕ → ℕ) (r : ℕ) : ((List.range r).map g).sum = ∑ i ∈ range r, g i := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem LC {α : Type} (p : α → Bool) (L : List α) :
    L.countP p = (L.map (fun x => if p x then 1 else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.countP_cons, ih, List.map_cons, List.sum_cons]; omega

theorem LF {α : Type} (q : α → Bool) (g : α → ℕ) (L : List α) :
    ((L.filter q).map g).sum = (L.map (fun x => if q x then g x else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.filter_cons]
    split_ifs with h
    · rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]; simp [h]
    · rw [ih, List.map_cons, List.sum_cons]; simp [h]

theorem tele (tt : ℕ → ℕ) (m : ℕ) (h : ∀ i < m, tt i ≤ tt (i + 1)) :
    ∑ i ∈ range m, (tt (i + 1) - tt i) = tt m - tt 0 ∧ tt 0 ≤ tt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (by omega))
    have := h m (by omega)
    rw [sum_range_succ, h1]; omega

theorem noSw (f : ℕ → Bool) (a b : ℕ) (hab : a ≤ b) (h : ∀ i, a ≤ i → i < b → f i = f (i + 1)) :
    f a = f b := by
  induction b with
  | zero => have : a = 0 := by omega
            rw [this]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h1 | h1
    · rw [ih (by omega) (fun i h2 h3 => h i h2 (by omega)), h b (by omega) (by omega)]
    · have : a = b + 1 := by omega
      rw [this]

theorem two_le (φ : ℕ → ℕ) (r i1 i2 : ℕ) (h1 : i1 < r) (h2 : i2 < r) (hne : i1 ≠ i2)
    (a1 : 1 ≤ φ i1) (a2 : 1 ≤ φ i2) : 2 ≤ ∑ i ∈ range r, φ i := by
  have : ∑ i ∈ ({i1, i2} : Finset ℕ), φ i ≤ ∑ i ∈ range r, φ i := by
    apply sum_le_sum_of_subset
    intro x hx; rw [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
  rw [sum_pair hne] at this; omega

theorem cyc (m cap : ℕ) (tt : ℕ → ℕ) (hm : 2 ≤ m) (hmono : ∀ i, i < m → tt i < tt (i + 1))
    (hgap : ∀ i < m, tt (i + 1) - tt i ≤ cap) :
    let E := (List.range m).map (fun i => (i, i + 1))
    (∀ p ∈ E, p.1 < p.2 ∧ p.2 ≤ m ∧ ¬(p.1 = 0 ∧ p.2 = m) ∧ tt p.2 - tt p.1 ≤ cap) ∧ E.length = m ∧
      (E.map (fun p => tt p.2 - tt p.1)).sum = tt m - tt 0 ∧
      ∀ f : ℕ → Bool, f m = f 0 → (∃ i < m, f i ≠ f 0) → 2 ≤ E.countP (fun p => f p.1 != f p.2) := by
  intro E
  refine ⟨?_, by simp [E], ?_, ?_⟩
  · intro p hp
    simp only [E, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact ⟨by omega, by omega, by omega, hgap i hi⟩
  · simp only [E, List.map_map]
    rw [show ((fun p : ℕ × ℕ => tt p.2 - tt p.1) ∘ fun i => (i, i + 1)) = fun i => tt (i + 1) - tt i from rfl,
      LR]
    exact (tele tt m (fun i hi => (hmono i hi).le)).1
  · intro f hfm ⟨i0, hi0, hf0⟩
    simp only [E, List.countP_map]
    rw [LC, LR]
    have s1 : ∃ s, s < i0 ∧ f s ≠ f (s + 1) := by
      by_contra hc; push Not at hc
      exact hf0 (noSw f 0 i0 (by omega) (fun i _ h3 => hc i h3)).symm
    have s2 : ∃ s, i0 ≤ s ∧ s < m ∧ f s ≠ f (s + 1) := by
      by_contra hc; push Not at hc
      exact hf0 ((noSw f i0 m hi0.le (fun i h2 h3 => hc i h2 h3)).trans hfm)
    obtain ⟨s, hs, hfs⟩ := s1
    obtain ⟨s', hs1, hs2, hfs'⟩ := s2
    apply two_le _ m s s' (by omega) hs2 (by omega)
    · simp [hfs]
    · simp [hfs']

theorem line (m cap : ℕ) (tt : ℕ → ℕ) (hm : 2 ≤ m) (hmono : ∀ i, i + 1 < m → tt i < tt (i + 1))
    (hgap : ∀ i, i + 1 < m → tt (i + 1) - tt i ≤ cap) :
    let J := fun v => 1 ≤ v ∧ v + 2 ≤ m ∧ cap < tt (v + 1) - tt (v - 1)
    let B := fun v => v = 0 ∨ v + 1 = m ∨ J v
    let d1 := fun v => if B (v - 1) then (v - 1, v) else (v - 2, v)
    let E := (List.range (m - 1)).map (fun i => d1 (i + 1)) ++
      ((List.range (m - 1)).filter (fun i => B (i + 1))).map (fun i => (i, i + 1))
    (∀ p ∈ E, p.1 < p.2 ∧ p.2 < m ∧ tt p.2 - tt p.1 ≤ cap) ∧
      E.length = m + ((range m).filter J).card ∧
      (E.map (fun p => tt p.2 - tt p.1)).sum = 2 * (tt (m - 1) - tt 0) ∧
      ∀ f : ℕ → Bool, (∃ i < m, f i ≠ f 0) → 2 ≤ E.countP (fun p => f p.1 != f p.2) := by
  intro J B d1 E
  have hd1 : ∀ v, 1 ≤ v → v < m → (d1 v).2 = v ∧ (d1 v).1 < v ∧ (B (v - 1) → (d1 v).1 = v - 1) ∧
      (¬ B (v - 1) → (d1 v).1 = v - 2 ∧ 2 ≤ v) := by
    intro v h1 h2
    simp only [d1]
    split_ifs with hb
    · exact ⟨rfl, by omega, fun _ => rfl, fun h => absurd hb h⟩
    · refine ⟨rfl, ?_, fun h => absurd h hb, fun _ => ⟨rfl, ?_⟩⟩
      · simp only [B] at hb; omega
      · simp only [B] at hb; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [E, List.mem_append, List.mem_map, List.mem_range, List.mem_filter] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, ⟨hi, _⟩, rfl⟩
    · obtain ⟨e2, e1, e3, e4⟩ := hd1 (i + 1) (by omega) (by omega)
      refine ⟨by omega, by omega, ?_⟩
      by_cases hb : B i
      · have := e3 (by simpa using hb); rw [e2, this]; simp only [Nat.add_sub_cancel]
        exact hgap i (by omega)
      · have := e4 (by simpa using hb); rw [e2, this.1]
        simp only [B, J, not_or, not_and, not_lt] at hb
        have := hb.2.2 (by omega) (by omega)
        rw [show i + 1 - 2 = i - 1 by omega]
        exact this
    · exact ⟨by omega, by omega, hgap i (by omega)⟩
  · simp only [E, List.length_append, List.length_map, List.length_range]
    rw [← List.countP_eq_length_filter, LC, LR, card_filter]
    obtain ⟨r, hr⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    subst hr
    rw [sum_range_succ' (fun v => if J v then 1 else 0)]
    have hJ0 : ¬ J 0 := by simp [J]
    have : ∀ i ∈ range (r + 2 - 1), (if decide (B (i + 1)) = true then 1 else 0) =
        (if J (i + 1) then 1 else 0) + (if i = r then 1 else 0) := by
      intro i hi
      rw [mem_range] at hi
      by_cases h1 : i = r
      · subst h1
        have : ¬ J (i + 1) := by simp only [J]; omega
        simp [B, this]
      · have : B (i + 1) ↔ J (i + 1) := by simp only [B]; omega
        simp [this, h1]
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq' (range (r + 2 - 1)) r (fun _ => 1)]
    simp [hJ0]
    omega
  · simp only [E, List.map_append, List.sum_append, List.map_map]
    rw [LF, LR, LR]
    have hg : ∀ i, i + 1 < m → tt i ≤ tt (i + 1) := fun i hi => (hmono i hi).le
    have p1 : ∀ i ∈ range (m - 1), ((fun p : ℕ × ℕ => tt p.2 - tt p.1) ∘ fun i => d1 (i + 1)) i =
        (tt (i + 1) - tt i) + (if B i then 0 else tt i - tt (i - 1)) := by
      intro i hi
      rw [mem_range] at hi
      obtain ⟨e2, e1, e3, e4⟩ := hd1 (i + 1) (by omega) (by omega)
      simp only [Function.comp, e2]
      split_ifs with hb
      · rw [e3 (by simpa using hb)]; simp
      · rw [(e4 (by simpa using hb)).1]
        simp only [B] at hb
        have := hg i (by omega); have := hg (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at this
        rw [show i + 1 - 2 = i - 1 by omega]
        omega
    rw [sum_congr rfl p1, sum_add_distrib]
    obtain ⟨r, hr⟩ : ∃ r, m - 1 = r + 1 := ⟨m - 2, by omega⟩
    have shift : ∑ i ∈ range (m - 1), (if B i then 0 else tt i - tt (i - 1)) =
        ∑ i ∈ range (m - 1), (if B (i + 1) then 0 else tt (i + 1) - tt i) := by
      rw [hr, sum_range_succ', sum_range_succ]
      have h0 : B 0 := Or.inl rfl
      have h1 : B (r + 1) := Or.inr (Or.inl (by omega))
      simp only [h0, h1, if_true, add_zero]
      apply sum_congr rfl; intro i _; simp
    rw [shift]
    have comb : ∑ i ∈ range (m - 1), (if B (i + 1) then 0 else tt (i + 1) - tt i) +
        ∑ i ∈ range (m - 1), (if decide (B (i + 1)) = true then
            ((fun p : ℕ × ℕ => tt p.2 - tt p.1) ∘ fun i => (i, i + 1)) i else 0) =
        ∑ i ∈ range (m - 1), (tt (i + 1) - tt i) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro i _
      by_cases hb : B (i + 1) <;> simp [hb]
    have tl := tele tt (m - 1) (fun i hi => hg i (by omega))
    omega
  · intro f ⟨i0, hi0, hf0⟩
    simp only [E, List.countP_append, List.countP_map, List.countP_filter]
    rw [LC, LR, LC, LR]
    have ex1 : ∃ v, v < m ∧ f v ≠ f 0 := ⟨i0, hi0, hf0⟩
    have hv1s := Nat.find_spec ex1
    have hv1m : ∀ v < Nat.find ex1, f v = f 0 := fun v hv => by
      have := Nat.find_min ex1 hv; simp only [not_and, not_not] at this; exact this (by omega)
    have hv1p : 1 ≤ Nat.find ex1 := by
      by_contra hc; have : Nat.find ex1 = 0 := by omega
      rw [this] at hv1s; exact hv1s.2 rfl
    have ex2 : ∃ d, d < m ∧ f (m - 1 - d) ≠ f (m - 1) := by
      by_cases hc : f (m - 1) = f 0
      · exact ⟨m - 1 - i0, by omega, by rw [show m - 1 - (m - 1 - i0) = i0 by omega, hc]; exact hf0⟩
      · exact ⟨m - 1, by omega, by rw [show m - 1 - (m - 1) = 0 by omega]; exact fun q => hc q.symm⟩
    have hws := Nat.find_spec ex2
    have hwm : ∀ v, m - 1 - Nat.find ex2 < v → v < m → f v = f (m - 1) := fun v h1 h2 => by
      have := Nat.find_min ex2 (show m - 1 - v < Nat.find ex2 by omega)
      simp only [not_and, not_not] at this
      have := this (by omega); rwa [show m - 1 - (m - 1 - v) = v by omega] at this
    have hw1 : 1 ≤ Nat.find ex2 := by
      by_contra hc; have : Nat.find ex2 = 0 := by omega
      rw [this] at hws; exact hws.2 rfl
    set v1 := Nat.find ex1
    set v2 := m - 1 - Nat.find ex2 with hv2
    obtain ⟨e2, e1, _, _⟩ := hd1 v1 hv1p hv1s.1
    have c1 : (if ((fun p : ℕ × ℕ => f p.1 != f p.2) ∘ fun i => d1 (i + 1)) (v1 - 1) = true
        then 1 else 0) = 1 := by
      have : f (d1 v1).1 = f 0 := hv1m _ e1
      simp only [Function.comp, show v1 - 1 + 1 = v1 by omega, e2, this]
      simp [Ne.symm hv1s.2]
    have hsl := fun (φ : ℕ → ℕ) (i : ℕ) (hi : i < m - 1) =>
      single_le_sum (f := φ) (fun j _ => Nat.zero_le _) (mem_range.2 hi)
    by_cases hb : B (v2 + 1)
    · have c2 : (if (((fun p : ℕ × ℕ => f p.1 != f p.2) ∘ fun i => (i, i + 1)) v2 &&
          decide (B (v2 + 1))) = true then 1 else 0) = 1 := by
        have : f (v2 + 1) = f (m - 1) := by
          by_cases hq : v2 + 1 = m - 1
          · rw [hq]
          · exact hwm _ (by omega) (by omega)
        have hne := hws.2
        simp only [Function.comp, this, hb]
        simp [hne]
      have a1 := hsl (fun i => if ((fun p : ℕ × ℕ => f p.1 != f p.2) ∘ fun i => d1 (i + 1)) i = true
          then 1 else 0) (v1 - 1) (by omega)
      have a2 := hsl (fun i => if (((fun p : ℕ × ℕ => f p.1 != f p.2) ∘ fun i => (i, i + 1)) i &&
          decide (B (i + 1))) = true then 1 else 0) v2 (by omega)
      beta_reduce at a1 a2
      rw [c1] at a1; rw [c2] at a2
      omega
    · have hlt : v2 + 2 ≤ m - 1 := by simp only [B, not_or] at hb; omega
      obtain ⟨f2, _, _, f4⟩ := hd1 (v2 + 2) (by omega) (by omega)
      have hq := (f4 (by rw [show v2 + 2 - 1 = v2 + 1 by omega]; exact hb)).1
      rw [show v2 + 2 - 2 = v2 by omega] at hq
      have c3 : (if ((fun p : ℕ × ℕ => f p.1 != f p.2) ∘ fun i => d1 (i + 1)) (v2 + 1) = true
          then 1 else 0) = 1 := by
        have : f (v2 + 2) = f (m - 1) := hwm _ (by omega) (by omega)
        simp only [Function.comp, show v2 + 1 + 1 = v2 + 2 by omega, f2, hq, this]
        simp [hws.2]
      have hne : v1 - 1 ≠ v2 + 1 := by
        intro hq'
        have h1 : f v2 = f 0 := hv1m _ (by omega)
        have h2 : f (v2 + 1) = f 0 := hv1m _ (by omega)
        have h3 : f (v2 + 1) = f (m - 1) := hwm _ (by omega) (by omega)
        exact hws.2 (h1.trans (h2.symm.trans h3))
      have := two_le (fun i => if ((fun p : ℕ × ℕ => f p.1 != f p.2) ∘ fun i => d1 (i + 1)) i = true
          then 1 else 0) (m - 1) (v1 - 1) (v2 + 1) (by omega) (by omega) hne c1.symm.le c3.symm.le
      omega

theorem md {x n : ℕ} (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem OK1 {n o y : ℕ} (ho : o < n) (hy : y < n) : (o + ps n o y) % n = y := by
  have := @ps_lt n o y ho hy
  rw [md (by omega)]; unfold ps at *; split_ifs at * <;> omega

theorem OK2 {n o a b : ℕ} (ho : o < n) (ha : a < n) (hb : b < n) :
    ps n ((o + a) % n) ((o + b) % n) = ps n a b := by
  rw [md (by omega), md (by omega)]; unfold ps; split_ifs <;> omega

theorem geoL {n : ℕ} (S : Finset (Fin n)) (o : Fin n) (ho : o ∈ S) (hS : 2 ≤ S.card) :
    ∃ (tt : ℕ → ℕ) (pt : ℕ → Fin n),
      tt 0 = 0 ∧ tt S.card = n ∧ (∀ i j, i < j → j ≤ S.card → tt i < tt j) ∧
      (∀ i ≤ S.card, pt i ∈ S) ∧ pt S.card = pt 0 ∧ (∀ y ∈ S, ∃ i < S.card, pt i = y) ∧
      (∀ i j, i < S.card → j < S.card → ps n (pt i).val (pt j).val = ps n (tt i) (tt j)) ∧ pt 0 = o := by
  have hn : 0 < n := Nat.zero_lt_of_lt o.isLt
  set m := S.card with hm
  set T := S.image (fun y : Fin n => ps n o.val y.val) with hTd
  have hinj : Set.InjOn (fun y : Fin n => ps n o.val y.val) (S : Set (Fin n)) :=
    fun a _ b _ h => ps_inj o a b h
  have hT : T.card = m := card_image_of_injOn hinj
  set t := T.orderEmbOfFin hT with htd
  let tt : ℕ → ℕ := fun i => if h : i < m then t ⟨i, h⟩ else n
  let pt : ℕ → Fin n := fun i => ⟨(o.val + tt i) % n, Nat.mod_lt _ hn⟩
  have ttT : ∀ i (h : i < m), tt i ∈ T := by
    intro i h; simp only [tt, h, dif_pos]; exact T.orderEmbOfFin_mem hT _
  have ttn : ∀ i < m, tt i < n := by
    intro i h
    obtain ⟨y, _, hy⟩ := mem_image.1 (ttT i h)
    rw [← hy]; exact ps_lt o.isLt y.isLt
  have strict : ∀ i j, i < j → j ≤ m → tt i < tt j := by
    intro i j hij hj
    rcases Nat.lt_or_ge j m with h1 | h1
    · simp only [tt, h1, show i < m by omega, dif_pos]
      exact t.strictMono (Fin.mk_lt_mk.2 hij)
    · have : tt j = n := by simp only [tt]; rw [dif_neg (by omega)]
      rw [this]; exact ttn i (by omega)
  have hrng : (0 : ℕ) ∈ Set.range t := by
    rw [htd, Finset.range_orderEmbOfFin]
    exact mem_image.2 ⟨o, ho, by unfold ps; simp⟩
  have tt0 : tt 0 = 0 := by
    obtain ⟨j, hj⟩ := hrng
    have h0 : 0 < m := by omega
    have : tt 0 ≤ t j := by
      simp only [tt, h0, dif_pos]
      exact t.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
    omega
  have ttm : tt m = n := by simp only [tt]; rw [dif_neg (by omega)]
  have back : ∀ y ∈ S, ∀ i, tt i = ps n o.val y.val → pt i = y := by
    intro y _ i hi
    apply Fin.ext
    simp only [pt]
    rw [hi]; exact OK1 o.isLt y.isLt
  refine ⟨tt, pt, tt0, ttm, strict, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge i m with h1 | h1
    · obtain ⟨y, hy, hy2⟩ := mem_image.1 (ttT i h1)
      rw [back y hy i hy2.symm]; exact hy
    · have : i = m := by omega
      have e : pt i = o := by
        apply Fin.ext; simp only [pt]; rw [this, ttm, Nat.add_mod_right, Nat.mod_eq_of_lt o.isLt]
      rw [e]; exact ho
  · apply Fin.ext; simp only [pt]; rw [ttm, tt0, Nat.add_mod_right, add_zero]
  · intro y hy
    have : ps n o.val y.val ∈ Set.range t := by
      rw [htd, Finset.range_orderEmbOfFin]; exact mem_image.2 ⟨y, hy, rfl⟩
    obtain ⟨j, hj⟩ := this
    refine ⟨j.val, j.isLt, back y hy j.val ?_⟩
    simp only [tt, j.isLt, dif_pos]; exact hj
  · intro i j hi hj
    exact OK2 o.isLt (ttn i hi) (ttn j hj)
  · apply Fin.ext; simp only [pt]; rw [tt0, add_zero, Nat.mod_eq_of_lt o.isLt]

theorem lineE (m cap : ℕ) (tt : ℕ → ℕ) (hm : 2 ≤ m) (hmono : ∀ i, i + 1 < m → tt i < tt (i + 1))
    (hgap : ∀ i, i + 1 < m → tt (i + 1) - tt i ≤ cap) :
    ∃ E : List (ℕ × ℕ), (∀ p ∈ E, p.1 < p.2 ∧ p.2 < m ∧ tt p.2 - tt p.1 ≤ cap) ∧
      E.length = m + ((range m).filter (fun v => 1 ≤ v ∧ v + 2 ≤ m ∧ cap < tt (v + 1) - tt (v - 1))).card ∧
      (E.map (fun p => tt p.2 - tt p.1)).sum = 2 * (tt (m - 1) - tt 0) ∧
      ∀ f : ℕ → Bool, (∃ i < m, f i ≠ f 0) → 2 ≤ E.countP (fun p => f p.1 != f p.2) :=
  ⟨_, line m cap tt hm hmono hgap⟩

theorem cycE (m cap : ℕ) (tt : ℕ → ℕ) (hm : 2 ≤ m) (hmono : ∀ i, i < m → tt i < tt (i + 1))
    (hgap : ∀ i < m, tt (i + 1) - tt i ≤ cap) :
    ∃ E : List (ℕ × ℕ), (∀ p ∈ E, p.1 < p.2 ∧ p.2 ≤ m ∧ ¬(p.1 = 0 ∧ p.2 = m) ∧ tt p.2 - tt p.1 ≤ cap) ∧
      E.length = m ∧ (E.map (fun p => tt p.2 - tt p.1)).sum = tt m - tt 0 ∧
      ∀ f : ℕ → Bool, f m = f 0 → (∃ i < m, f i ≠ f 0) → 2 ≤ E.countP (fun p => f p.1 != f p.2) :=
  ⟨_, cyc m cap tt hm hmono hgap⟩

theorem group_con {n cap : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) (R Lf : Fin n → ℕ)
    (hR : ∀ x ∈ S, (∀ y ∈ S, y ≠ x → R x ≤ ps n x.val y.val) ∧ ∃ y ∈ S, y ≠ x ∧ R x = ps n x.val y.val)
    (hL : ∀ x ∈ S, (∀ y ∈ S, y ≠ x → Lf x ≤ ps n y.val x.val) ∧ ∃ y ∈ S, y ≠ x ∧ Lf x = ps n y.val x.val)
    (lg : ℕ) (hlg : (∀ x ∈ S, R x ≤ lg) ∧ ∃ x ∈ S, lg = R x)
    (hblk : ∀ b1 ∈ S, ∀ b2 ∈ S, cap < R b1 → cap < R b2 → b1 = b2)
    (JS : Finset (Fin n)) (hJS : ∀ x, x ∈ JS ↔ x ∈ S ∧ Lf x ≤ cap ∧ R x ≤ cap ∧ cap < Lf x + R x)
    (jnt : ℕ) (hj1 : (∃ β ∈ S, cap < R β) → jnt = JS.card) (hj0 : ¬(∃ β ∈ S, cap < R β) → jnt = 0)
    (price : ℕ) (hp : price = if lg ≤ cap then min n (2 * (n - lg)) else 2 * (n - lg)) :
    ∃ Ls : List (Fin n × Fin n), (∀ p ∈ Ls, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ps n p.1.val p.2.val ≤ cap) ∧
      Ls.length = S.card + jnt ∧ (Ls.map (fun p => ps n p.1.val p.2.val)).sum = price ∧
      ∀ U : Finset (Fin n), (∃ x ∈ S, x ∈ U) → (∃ y ∈ S, y ∉ U) →
        2 ≤ Ls.countP (fun p => decide (p.1 ∈ U) != decide (p.2 ∈ U)) := by
  obtain ⟨β, hβS, hlgβ⟩ := hlg.2
  obtain ⟨-, w, hwS, hwβ, hRw⟩ := hR β hβS
  obtain ⟨tt, pt, t0, tm, ts, ptS, ptm, surj, psf, pt0⟩ := geoL S w hwS hS
  set m := S.card with hm
  have ttn : ∀ i < m, tt i < n := fun i hi => tm ▸ ts i m hi le_rfl
  have pe2 : ∀ i j, i < j → j ≤ m → ¬(i = 0 ∧ j = m) → ps n (pt i).val (pt j).val = tt j - tt i := by
    intro i j hij hj hc
    rcases Nat.lt_or_ge j m with h1 | h1
    · rw [psf i j (by omega) h1]
      have := ts i j hij hj
      unfold ps; split_ifs <;> omega
    · have hjm : j = m := by omega
      subst hjm
      rw [ptm, psf i 0 (by omega) (by omega), t0, tm]
      have := ts 0 i (by omega) (by omega)
      rw [t0] at this
      unfold ps; split_ifs <;> omega
  have ptinj : ∀ i j, i < m → j < m → pt i = pt j → i = j := by
    intro i j hi hj he
    have h1 := psf i j hi hj
    rw [he] at h1
    have h0 : ps n (pt j).val (pt j).val = 0 := by unfold ps; simp
    rw [h0] at h1
    by_contra hc
    rcases Nat.lt_or_gt_of_ne hc with h2 | h2
    · have := ts i j h2 hj.le; have := ttn i hi; have := ttn j hj
      unfold ps at h1; split_ifs at h1 <;> omega
    · have := ts j i h2 hi.le; have := ttn i hi; have := ttn j hj
      unfold ps at h1; split_ifs at h1 <;> omega
  have mono_le : ∀ i j, i ≤ j → j ≤ m → tt i ≤ tt j := by
    intro i j hij hj
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (ts i j h hj).le
  have hRi : ∀ i < m, R (pt i) = tt (i + 1) - tt i := by
    intro i hi
    obtain ⟨hR1, y, hyS, hyx, hRy⟩ := hR (pt i) (ptS i hi.le)
    obtain ⟨j, hj, rfl⟩ := surj y hyS
    have hji : j ≠ i := fun h => hyx (by rw [h])
    have hp1 := pe2 i (i + 1) (by omega) (by omega) (by omega)
    have hts := ts i (i + 1) (by omega) (by omega)
    have hne : pt (i + 1) ≠ pt i := by
      intro h; rw [h] at hp1; have : ps n (pt i).val (pt i).val = 0 := by unfold ps; simp
      omega
    have up := hR1 (pt (i + 1)) (ptS _ (by omega)) hne
    rw [hp1] at up
    rw [psf i j hi hj] at hRy
    have := ttn i hi; have := ttn j hj
    rcases Nat.lt_or_gt_of_ne hji with h2 | h2
    · have := ts j i h2 hi.le
      have := mono_le (i + 1) m (by omega) le_rfl
      unfold ps at hRy; split_ifs at hRy <;> omega
    · have := mono_le (i + 1) j (by omega) hj.le
      unfold ps at hRy; split_ifs at hRy <;> omega
  have hLi : ∀ i, 1 ≤ i → i < m → Lf (pt i) = tt i - tt (i - 1) := by
    intro i h1 hi
    obtain ⟨hL1, y, hyS, hyx, hLy⟩ := hL (pt i) (ptS i hi.le)
    obtain ⟨j, hj, rfl⟩ := surj y hyS
    have hji : j ≠ i := fun h => hyx (by rw [h])
    have hp1 := pe2 (i - 1) i (by omega) (by omega) (by omega)
    have hts := ts (i - 1) i (by omega) (by omega)
    have hne : pt (i - 1) ≠ pt i := by
      intro h; rw [h] at hp1; have : ps n (pt i).val (pt i).val = 0 := by unfold ps; simp
      omega
    have up := hL1 (pt (i - 1)) (ptS _ (by omega)) hne
    rw [hp1] at up
    rw [psf j i hj hi] at hLy
    have := ttn i hi; have := ttn j hj
    rcases Nat.lt_or_gt_of_ne hji with h2 | h2
    · have := mono_le j (i - 1) (by omega) (by omega)
      unfold ps at hLy; split_ifs at hLy <;> omega
    · have := ts i j h2 hj.le
      unfold ps at hLy; split_ifs at hLy <;> omega
  have hL0 : Lf (pt 0) = n - tt (m - 1) := by
    obtain ⟨hL1, y, hyS, hyx, hLy⟩ := hL (pt 0) (ptS 0 (by omega))
    obtain ⟨j, hj, rfl⟩ := surj y hyS
    have hj0 : j ≠ 0 := fun h => hyx (by rw [h])
    have hp1 := pe2 (m - 1) m (by omega) le_rfl (by omega)
    rw [ptm] at hp1
    have hts := ts (m - 1) m (by omega) le_rfl
    have hne : pt (m - 1) ≠ pt 0 := by
      intro h; have := ptinj _ _ (by omega) (by omega) h; omega
    have up := hL1 (pt (m - 1)) (ptS _ (by omega)) hne
    rw [hp1, tm] at up
    rw [psf j 0 hj (by omega), t0] at hLy
    have := ttn j hj
    have h0j := ts 0 j (by omega) hj.le
    have := mono_le j (m - 1) (by omega) (by omega)
    rw [t0] at h0j
    unfold ps at hLy; split_ifs at hLy <;> omega
  obtain ⟨jb, hjb, hjbe⟩ := surj β hβS
  have hjb1 : jb + 1 = m := by
    have h1 := hRi jb hjb
    rw [hjbe, hRw, ← pt0, ← hjbe, psf jb 0 hjb (by omega), t0] at h1
    have hj0 : jb ≠ 0 := by
      intro h; apply hwβ; rw [← pt0, ← hjbe, h]
    have := ts 0 jb (by omega) hjb.le
    rw [t0] at this
    by_contra hc
    have := ttn (jb + 1) (by omega)
    have := ttn jb hjb
    unfold ps at h1; split_ifs at h1 <;> omega
  have hlgv : lg = n - tt (m - 1) := by
    rw [hlgβ, ← hjbe, hRi jb hjb, show jb + 1 = m from hjb1, tm, show jb = m - 1 by omega]
  have hmap : ∀ (E : List (ℕ × ℕ)), (∀ p ∈ E, p.1 < p.2 ∧ p.2 ≤ m ∧ ¬(p.1 = 0 ∧ p.2 = m) ∧
      tt p.2 - tt p.1 ≤ cap) →
      (∀ p ∈ E.map (fun q => (pt q.1, pt q.2)), p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
        ps n p.1.val p.2.val ≤ cap) ∧
      ((E.map (fun q => (pt q.1, pt q.2))).map (fun p => ps n p.1.val p.2.val)).sum =
        (E.map (fun p => tt p.2 - tt p.1)).sum := by
    intro E hE
    constructor
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨q1, q2, q3, q4⟩ := hE q hq
      have e := pe2 q.1 q.2 q1 q2 q3
      have := ts q.1 q.2 q1 q2
      refine ⟨ptS _ (by omega), ptS _ q2, ?_, by dsimp only; rw [e]; exact q4⟩
      intro h; dsimp only at h; rw [h] at e
      have : ps n (pt q.2).val (pt q.2).val = 0 := by unfold ps; simp
      omega
    · rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro q hq
      obtain ⟨q1, q2, q3, _⟩ := hE q hq
      exact pe2 q.1 q.2 q1 q2 q3
  have hcut : ∀ (E : List (ℕ × ℕ)), (∀ f : ℕ → Bool, (∃ i < m, f i ≠ f 0) → (f m = f 0) →
      2 ≤ E.countP (fun p => f p.1 != f p.2)) →
      ∀ U : Finset (Fin n), (∃ x ∈ S, x ∈ U) → (∃ y ∈ S, y ∉ U) →
        2 ≤ (E.map (fun q => (pt q.1, pt q.2))).countP (fun p => decide (p.1 ∈ U) != decide (p.2 ∈ U)) := by
    intro E hE U ⟨x, hxS, hxU⟩ ⟨y, hyS, hyU⟩
    rw [List.countP_map]
    obtain ⟨i, hi, rfl⟩ := surj x hxS
    obtain ⟨i', hi', rfl⟩ := surj y hyS
    apply hE (fun i => decide (pt i ∈ U))
    · by_cases h0 : pt 0 ∈ U
      · exact ⟨i', hi', by simp [h0, hyU]⟩
      · exact ⟨i, hi, by simp [h0, hxU]⟩
    · simp [ptm]
  have hmono : ∀ i, i < m → tt i < tt (i + 1) := fun i hi => ts i (i + 1) (by omega) (by omega)
  have gapB : ¬(∃ β ∈ S, cap < R β) → ∀ i < m, tt (i + 1) - tt i ≤ cap := by
    intro hc i hi
    rw [← hRi i hi]
    by_contra h; push Not at h
    exact hc ⟨pt i, ptS i hi.le, h⟩
  have ttm1 : tt (m - 1) < n := ttn (m - 1) (by omega)
  have doLine : (∀ i, i + 1 < m → tt (i + 1) - tt i ≤ cap) →
      ((range m).filter (fun v => 1 ≤ v ∧ v + 2 ≤ m ∧ cap < tt (v + 1) - tt (v - 1))).card = jnt →
      2 * (n - lg) = price →
      ∃ Ls : List (Fin n × Fin n), (∀ p ∈ Ls, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ps n p.1.val p.2.val ≤ cap) ∧
        Ls.length = m + jnt ∧ (Ls.map (fun p => ps n p.1.val p.2.val)).sum = price ∧
        ∀ U : Finset (Fin n), (∃ x ∈ S, x ∈ U) → (∃ y ∈ S, y ∉ U) →
          2 ≤ Ls.countP (fun p => decide (p.1 ∈ U) != decide (p.2 ∈ U)) := by
    intro hg hJ hpr
    obtain ⟨E, e1, e2, e3, e4⟩ := lineE m cap tt hS (fun i hi => hmono i (by omega)) hg
    have hE : ∀ p ∈ E, p.1 < p.2 ∧ p.2 ≤ m ∧ ¬(p.1 = 0 ∧ p.2 = m) ∧ tt p.2 - tt p.1 ≤ cap := by
      intro p hp; obtain ⟨a1, a2, a3⟩ := e1 p hp; exact ⟨a1, a2.le, by omega, a3⟩
    refine ⟨E.map (fun q => (pt q.1, pt q.2)), (hmap E hE).1, by rw [List.length_map, e2, hJ], ?_,
      hcut E (fun f h1 _ => e4 f h1)⟩
    rw [(hmap E hE).2, e3, t0, ← hpr, hlgv, Nat.sub_zero, Nat.sub_sub_self ttm1.le]
  by_cases hA : ∃ β ∈ S, cap < R β
  · have hjA := hj1 hA
    obtain ⟨β', hβ'S, hβ'⟩ := hA
    have e1 : cap < R β := by rw [← hlgβ]; exact lt_of_lt_of_le hβ' (hlg.1 β' hβ'S)
    have gapA : ∀ i, i + 1 < m → R (pt i) ≤ cap := by
      intro i hi
      by_contra hcon; push Not at hcon
      have := hblk _ (ptS i (by omega)) β hβS hcon e1
      rw [← hjbe] at this
      have := ptinj _ _ (by omega) hjb this
      omega
    apply doLine (fun i hi => by rw [← hRi i (by omega)]; exact gapA i hi)
    · rw [hjA]
      apply Finset.card_bij (fun v _ => pt v)
      · intro v hv
        rw [mem_filter, mem_range] at hv
        rw [hJS]
        have r1 := hRi v hv.1
        have r2 := hLi v hv.2.1 hv.1
        have r3 := gapA v (by omega)
        have r4 := gapA (v - 1) (by omega)
        rw [hRi (v - 1) (by omega), show v - 1 + 1 = v by omega] at r4
        have := mono_le (v - 1) v (by omega) (by omega)
        have := mono_le v (v + 1) (by omega) (by omega)
        refine ⟨ptS v hv.1.le, by omega, by omega, by omega⟩
      · intro v1 hv1 v2 hv2 he
        rw [mem_filter, mem_range] at hv1 hv2
        exact ptinj v1 v2 hv1.1 hv2.1 he
      · intro x hx
        obtain ⟨hxS, hLx, hRx, hJx⟩ := (hJS x).1 hx
        obtain ⟨v, hv, rfl⟩ := surj x hxS
        refine ⟨v, ?_, rfl⟩
        rw [mem_filter, mem_range]
        have hv0 : v ≠ 0 := by
          rintro rfl; rw [hL0] at hLx
          have : R β = n - tt (m - 1) := by rw [← hlgβ, hlgv]
          omega
        have hvm : v + 1 ≠ m := by
          intro h; rw [hRi v hv, h, tm, show v = m - 1 by omega] at hRx
          have : R β = n - tt (m - 1) := by rw [← hlgβ, hlgv]
          omega
        refine ⟨hv, by omega, by omega, ?_⟩
        rw [hRi v hv, hLi v (by omega) hv] at hJx
        have := mono_le (v - 1) v (by omega) (by omega)
        have := mono_le v (v + 1) (by omega) (by omega)
        omega
    · rw [hp, if_neg (by omega)]
  · have hjB := hj0 hA
    have hlgc : lg ≤ cap := by
      rw [hlgβ]; by_contra h; push Not at h; exact hA ⟨β, hβS, h⟩
    by_cases hc : n ≤ 2 * (n - lg)
    · obtain ⟨E, e1, e2, e3, e4⟩ := cycE m cap tt hS hmono (gapB hA)
      refine ⟨E.map (fun q => (pt q.1, pt q.2)), (hmap E e1).1, by rw [List.length_map, e2, hjB]; rfl, ?_,
        hcut E (fun f h1 h2 => e4 f h2 h1)⟩
      rw [(hmap E e1).2, e3, t0, tm, hp, if_pos hlgc]
      omega
    · apply doLine (fun i hi => gapB hA i (by omega))
      · rw [hjB, card_eq_zero, filter_eq_empty_iff]
        intro v hv hJ
        rw [mem_range] at hv
        have := mono_le (v + 1) (m - 1) (by omega) (by omega)
        omega
      · rw [hp, if_pos hlgc]; omega

theorem fmin {n : ℕ} (S : Finset (Fin n)) (x : Fin n) (hS : 2 ≤ S.card)
    (g d : Fin n → ℕ) (hg1 : g x = n) (hg2 : ∀ y, y ≠ x → g y = d y) (hd : ∀ y, d y < n) :
    (∀ y ∈ S, y ≠ x → S.fold min n g ≤ d y) ∧ ∃ y ∈ S, y ≠ x ∧ S.fold min n g = d y := by
  have h1 : ∀ y ∈ S, S.fold min n g ≤ g y := fun y hy => (Finset.fold_min_le (g y)).2 (Or.inr ⟨y, hy, le_rfl⟩)
  have h2 := (Finset.fold_min_le (s := S) (b := n) (f := g) (S.fold min n g)).1 le_rfl
  obtain ⟨y0, hy0, hy0x⟩ : ∃ y ∈ S, y ≠ x := by
    by_contra hc; push Not at hc
    have : S ⊆ {x} := fun y hy => mem_singleton.2 (hc y hy)
    have := card_le_card this; simp at this; omega
  have hlt : S.fold min n g < n := lt_of_le_of_lt (h1 y0 hy0) (by rw [hg2 y0 hy0x]; exact hd y0)
  constructor
  · intro y hy hyx; have := h1 y hy; rwa [hg2 y hyx] at this
  · rcases h2 with h2 | ⟨y, hy, hle⟩
    · omega
    · have := h1 y hy
      by_cases hyx : y = x
      · rw [hyx, hg1] at hle; omega
      · refine ⟨y, hy, hyx, ?_⟩
        rw [hg2 y hyx] at hle this; omega

theorem fmax {n : ℕ} (S : Finset (Fin n)) (R : Fin n → ℕ) (hne : S.Nonempty) :
    (∀ x ∈ S, R x ≤ S.fold max 0 R) ∧ ∃ x ∈ S, S.fold max 0 R = R x := by
  have h1 : ∀ x ∈ S, R x ≤ S.fold max 0 R := fun x hx => (Finset.le_fold_max (R x)).2 (Or.inr ⟨x, hx, le_rfl⟩)
  refine ⟨h1, ?_⟩
  rcases (Finset.le_fold_max (s := S) (b := 0) (f := R) (S.fold max 0 R)).1 le_rfl with h2 | ⟨x, hx, h2⟩
  · obtain ⟨x, hx⟩ := hne
    have := h1 x hx
    exact ⟨x, hx, by omega⟩
  · exact ⟨x, hx, le_antisymm h2 (h1 x hx)⟩

theorem LS {α : Type} (g : α → ℕ) (d : α) (hd : g d = 0) (L : List α) (h : ℕ) (hl : L.length ≤ h) :
    ∑ j : Fin h, g (L.getD j.val d) = (L.map g).sum := by
  rw [Fin.sum_univ_eq_sum_range (fun i => g (L.getD i d)) h]
  induction L generalizing h with
  | nil => simp [hd]
  | cons x L ih =>
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by simp at hl; omega⟩
    rw [sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih h' (by simp at hl; omega)]; omega

theorem SF {ι α : Type} (G : ι → List α) (l : List ι) (φ : α → ℕ) :
    ((l.flatMap G).map φ).sum = (l.map (fun i => ((G i).map φ).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem getD_mem {α : Type} (L : List α) (i : ℕ) (d : α) : L.getD i d = d ∨ L.getD i d ∈ L := by
  induction L generalizing i with
  | nil => left; simp
  | cons x L ih =>
    cases i with
    | zero => right; simp
    | succ i =>
      rw [List.getD_cons_succ]
      rcases ih i with h | h
      · left; exact h
      · right; exact List.mem_cons_of_mem _ h

theorem step_ps {n x y : ℕ} [d : Decidable (x < y)] (hx : x < n) (hy : y < n) (h : y ≠ x) :
    @ite _ (x < y) d (y - x) (n + y - x) = ps n x y := by
  split_ifs <;> unfold ps <;> split_ifs <;> omega

theorem two_pos {a : ℕ} (h : 2 ≤ a) : 0 < a := by omega

theorem LEN {α : Type} (l : List α) : (l.map (fun _ => (1 : ℕ))).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]

theorem main :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ (n k cap h budget : Nat) (F : Fin n → Fin n), 0 < n → 0 < k →
      let Col := Finset (Fin n)
      let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
        ∃ y ∈ U, x.val = (y.val + 1) % n)
      let interval := fun p : Col => (p \ shift p).card ≤ 1
      let hidden := fun U : Col => ∀ x y : Fin n, F x = F y → (x ∈ U ↔ y ∈ U)
      let groups := (Finset.univ.image (fun x : Fin n =>
        Finset.univ.filter (fun y : Fin n => F y = F x))).filter (fun S => 2 ≤ S.card)
      let step := fun x y : Fin n => if x.val < y.val then y.val - x.val else n + y.val - x.val
      let right := fun (S : Col) (x : Fin n) => S.fold min n (fun y => step x y)
      let left := fun (S : Col) (x : Fin n) => S.fold min n (fun y => step y x)
      let largest := fun S : Col => S.fold max 0 (right S)
      let blocked := fun S : Col => S.filter (fun x => cap < right S x)
      let joints := fun S : Col => if (blocked S).card = 0 then 0 else
        (S.filter (fun x => left S x ≤ cap ∧ right S x ≤ cap ∧ cap < left S x + right S x)).card
      let price := fun S : Col => if largest S ≤ cap then min n (2*(n-largest S)) else 2*(n-largest S)
      (∃ P : Fin h → Col, (∀ j, interval (P j) ∧ (P j).card ≤ cap) ∧
        (∑ j, (P j).card) ≤ budget ∧ ∀ U : Col,
          let d := (Finset.univ.filter (fun j =>
            (U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2)).card
          if hidden U then d = 0 else 2*k ≤ d) ↔
        (∀ S ∈ groups, (blocked S).card ≤ 1) ∧
          k * (∑ S ∈ groups, (S.card + joints S)) ≤ h ∧ k * (∑ S ∈ groups, price S) ≤ budget := by
  letI inst : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro n k cap h budget F hn hk Col shift interval hidden groups step right left largest blocked
    joints price
  have hsh : ∀ U : Finset (Fin n), ∀ x : Fin n, x ∈ shift U ↔ ∃ y ∈ U, x.val = (y.val + 1) % n := by
    intro U x; simp only [shift, mem_filter, mem_univ, true_and]
  have hst1 : ∀ x : Fin n, step x x = n := by intro x; simp [step]
  have hst2 : ∀ x y : Fin n, y ≠ x → step x y = ps n x.val y.val := by
    intro x y hxy
    exact step_ps x.isLt y.isLt (fun q => hxy (Fin.ext q))
  have hgrp : ∀ S, S ∈ groups ↔ (∃ x, ∀ y, y ∈ S ↔ F y = F x) ∧ 2 ≤ S.card := by
    intro S
    simp only [groups, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, rfl⟩, h2⟩; exact ⟨⟨x, fun y => by simp⟩, h2⟩
    · rintro ⟨⟨x, hx⟩, h2⟩; refine ⟨⟨x, ?_⟩, h2⟩; ext y; simp [hx]
  have hRc : ∀ S ∈ groups, ∀ x ∈ S, (∀ y ∈ S, y ≠ x → right S x ≤ ps n x.val y.val) ∧
      ∃ y ∈ S, y ≠ x ∧ right S x = ps n x.val y.val := fun S hS x _ =>
    fmin S x ((hgrp S).1 hS).2 (fun y => step x y) (fun y => ps n x.val y.val) (hst1 x)
      (fun y hy => hst2 x y hy) (fun y => ps_lt x.isLt y.isLt)
  have hLc : ∀ S ∈ groups, ∀ x ∈ S, (∀ y ∈ S, y ≠ x → left S x ≤ ps n y.val x.val) ∧
      ∃ y ∈ S, y ≠ x ∧ left S x = ps n y.val x.val := fun S hS x _ =>
    fmin S x ((hgrp S).1 hS).2 (fun y => step y x) (fun y => ps n y.val x.val) (hst1 x)
      (fun y hy => hst2 y x (Ne.symm hy)) (fun y => ps_lt y.isLt x.isLt)
  have hne : ∀ S ∈ groups, S.Nonempty := fun S hS => card_pos.1 (two_pos ((hgrp S).1 hS).2)
  have hlgc : ∀ S ∈ groups, (∀ x ∈ S, right S x ≤ largest S) ∧ ∃ x ∈ S, largest S = right S x :=
    fun S hS => fmax S (right S) (hne S hS)
  have hbl : ∀ S x, x ∈ blocked S ↔ x ∈ S ∧ cap < right S x := by
    intro S x; simp only [blocked, mem_filter]
  have hbl0 : ∀ S, (blocked S).card = 0 ↔ ¬ ∃ x ∈ S, cap < right S x := by
    intro S
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    constructor
    · rintro h ⟨x, hx, hc⟩; exact h x ((hbl S x).2 ⟨hx, hc⟩)
    · intro h x hx; exact h ⟨x, ((hbl S x).1 hx).1, ((hbl S x).1 hx).2⟩
  have hjS : ∀ S, ∃ JS : Finset (Fin n), (∀ x, x ∈ JS ↔ x ∈ S ∧ left S x ≤ cap ∧ right S x ≤ cap ∧
      cap < left S x + right S x) ∧ joints S = if (blocked S).card = 0 then 0 else JS.card :=
    fun S => ⟨_, fun x => by simp only [mem_filter], rfl⟩
  have hpr : ∀ S, price S = if largest S ≤ cap then min n (2 * (n - largest S)) else 2 * (n - largest S) := by
    intro S; by_cases hc : largest S ≤ cap <;> simp [price, hc]
  constructor
  · rintro ⟨P, hP1, hP2, hP3⟩
    have cl : ∀ j, ∃ a e : Fin n, (P j = ∅ ∨ P j = univ) ∨ Edge (P j) a e := by
      intro j
      rcases classify (P j) (shift (P j)) (hsh (P j)) (hP1 j).1 with h1 | ⟨a, e, h2⟩
      · exact ⟨⟨0, hn⟩, ⟨0, hn⟩, Or.inl h1⟩
      · exact ⟨a, e, Or.inr h2⟩
    choose a e hae using cl
    have hdiff : ∀ U j, ((U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2) ↔
        (Edge (P j) (a j) (e j) ∧ (a j ∈ U ↔ e j ∉ U)) := by
      intro U j
      by_cases hE : Edge (P j) (a j) (e j)
      · rw [edge_differ hE U (shift U) (hsh U)]; tauto
      · have := triv_differ (P j) U (shift U) (hsh U) ((hae j).resolve_right hE)
        tauto
    have hd : ∀ U, (univ.filter (fun j => (U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2)).card =
        (univ.filter (fun j => Edge (P j) (a j) (e j) ∧ (a j ∈ U ↔ e j ∉ U))).card := fun U => by
      congr 1; exact filter_congr (fun j _ => hdiff U j)
    have hc0 : ∀ U, hidden U →
        (univ.filter (fun j => Edge (P j) (a j) (e j) ∧ (a j ∈ U ↔ e j ∉ U))).card = 0 := by
      intro U hU
      have := hP3 U
      dsimp only at this
      rw [if_pos hU, hd U] at this
      exact this
    have hc1 : ∀ U, ¬ hidden U →
        2 * k ≤ (univ.filter (fun j => Edge (P j) (a j) (e j) ∧ (a j ∈ U ↔ e j ∉ U))).card := by
      intro U hU
      have := hP3 U
      dsimp only at this
      rw [if_neg hU, hd U] at this
      exact this
    have mono : ∀ j, Edge (P j) (a j) (e j) → F (a j) = F (e j) := by
      intro j hE
      have hU : hidden (univ.filter (fun y => F y = F (a j))) := by
        intro x y hxy; rw [mem_filter, mem_filter, hxy]
        exact ⟨fun q => ⟨mem_univ _, q.2⟩, fun q => ⟨mem_univ _, q.2⟩⟩
      have := hc0 _ hU
      rw [card_eq_zero, filter_eq_empty_iff] at this
      have h1 := this (mem_univ j)
      by_contra hc
      apply h1
      refine ⟨hE, ?_⟩
      rw [mem_filter, mem_filter]
      constructor
      · intro _ q; exact hc q.2.symm
      · intro _; exact ⟨mem_univ _, rfl⟩
    have cutA : ∀ A : Finset (Fin n), ∀ x ∈ A, ∀ y, y ∉ A → F x = F y →
        2 * k ≤ (univ.filter (fun j => Edge (P j) (a j) (e j) ∧ (a j ∈ A ↔ e j ∉ A))).card := by
      intro A x hx y hy hxy
      apply hc1
      intro hh
      exact hy ((hh x y hxy).1 hx)
    have grp : ∀ S ∈ groups, (blocked S).card ≤ 1 ∧ k * (S.card + joints S) ≤
        (univ.filter (fun j => Edge (P j) (a j) (e j) ∧ e j ∈ S)).card ∧
        k * price S ≤ ∑ j ∈ univ.filter (fun j => Edge (P j) (a j) (e j) ∧ e j ∈ S), (P j).card := by
      intro S hS
      obtain ⟨⟨x0, hx0⟩, hS2⟩ := (hgrp S).1 hS
      set T := univ.filter (fun j => Edge (P j) (a j) (e j) ∧ e j ∈ S) with hTd
      have hT : ∀ j ∈ T, a j ∈ S ∧ e j ∈ S ∧ a j ≠ e j ∧ (P j).card ≤ cap ∧
          ∀ z, z ∈ P j ↔ (0 < ps n (a j).val z.val ∧ ps n (a j).val z.val ≤ ps n (a j).val (e j).val) := by
        intro j hj
        rw [hTd, mem_filter] at hj
        obtain ⟨_, hE, he⟩ := hj
        refine ⟨?_, he, hE.1, (hP1 j).2, hE.2⟩
        rw [hx0] at he ⊢; rw [mono j hE]; exact he
      have hcutS : ∀ A ⊆ S, A.Nonempty → (∃ y ∈ S, y ∉ A) →
          2 * k ≤ (T.filter (fun j => (a j ∈ A ↔ e j ∉ A))).card := by
        intro A hA ⟨x, hx⟩ ⟨y, hy1, hy2⟩
        have hy : y ∈ S ∧ y ∉ A := ⟨hy1, hy2⟩
        have hxy : F x = F y := by rw [(hx0 x).1 (hA hx), (hx0 y).1 hy.1]
        refine (cutA A x hx y hy.2 hxy).trans (card_le_card ?_)
        intro j hj
        rw [mem_filter] at hj ⊢
        obtain ⟨_, hE, hxr⟩ := hj
        refine ⟨?_, hxr⟩
        rw [hTd, mem_filter]
        refine ⟨mem_univ _, hE, ?_⟩
        by_cases ha : a j ∈ A
        · rw [hx0, ← mono j hE]; exact (hx0 _).1 (hA ha)
        · have : e j ∈ A := by tauto
          exact hA this
      have hR' := hRc S hS
      have hL' := hLc S hS
      obtain ⟨JS, hJS, hjt⟩ := hjS S
      refine ⟨?_, ?_, ?_⟩
      · apply card_le_one.2
        intro b1 h1 b2 h2
        by_contra hne'
        rw [hbl] at h1 h2
        exact blocked_le hk S P a e T hT (fun A hA h1 h2 => by convert hcutS A hA h1 h2) (right S) (fun x hx => (hR' x hx).1) b1 b2 h1.1 h2.1
          hne' h1.2 h2.2
      · apply count_lb S hS2 P a e T hT (fun A hA h1 h2 => by convert hcutS A hA h1 h2) (right S) (left S) hR' hL' JS hJS
        rw [hjt]
        split_ifs with hc
        · left; rfl
        · right; exact ⟨by_contra fun q => hc ((hbl0 S).2 q), rfl⟩
      · obtain ⟨c1, c2⟩ := cost_lb S hS2 P a e T hT (k := k) (fun A hA h1 h2 => by convert hcutS A hA h1 h2) (right S) (left S) hR' hL' (largest S) (hlgc S hS)
        rw [hpr S]
        split_ifs with hc
        · exact c1
        · obtain ⟨x, hx, hxe⟩ := (hlgc S hS).2
          have := c2 x hx (by rw [← hxe]; exact lt_of_not_ge hc)
          rw [← mul_assoc, mul_comm k 2]; exact this
    have disjT : ∀ S1 ∈ groups, ∀ S2 ∈ groups, S1 ≠ S2 →
        Disjoint (univ.filter (fun j => Edge (P j) (a j) (e j) ∧ e j ∈ S1))
          (univ.filter (fun j => Edge (P j) (a j) (e j) ∧ e j ∈ S2)) := by
      intro S1 h1 S2 h2 hne'
      rw [disjoint_left]
      intro j hj1 hj2
      rw [mem_filter] at hj1 hj2
      obtain ⟨⟨x1, hx1⟩, _⟩ := (hgrp S1).1 h1
      obtain ⟨⟨x2, hx2⟩, _⟩ := (hgrp S2).1 h2
      apply hne'
      ext y
      have e1 := (hx1 _).1 hj1.2.2
      have e2 := (hx2 _).1 hj2.2.2
      rw [hx1, hx2, ← e1, ← e2]
    refine ⟨fun S hS => (grp S hS).1, ?_, ?_⟩
    · calc k * ∑ S ∈ groups, (S.card + joints S) = ∑ S ∈ groups, k * (S.card + joints S) := mul_sum _ _ _
        _ ≤ ∑ S ∈ groups, (univ.filter (fun j => Edge (P j) (a j) (e j) ∧ e j ∈ S)).card :=
          sum_le_sum (fun S hS => (grp S hS).2.1)
        _ = (groups.biUnion (fun S => univ.filter (fun j => Edge (P j) (a j) (e j) ∧ e j ∈ S))).card :=
          (card_biUnion disjT).symm
        _ ≤ h := by
          have := card_le_univ (groups.biUnion (fun S => univ.filter (fun j => Edge (P j) (a j) (e j) ∧ e j ∈ S)))
          simpa using this
    · calc k * ∑ S ∈ groups, price S = ∑ S ∈ groups, k * price S := mul_sum _ _ _
        _ ≤ ∑ S ∈ groups, ∑ j ∈ univ.filter (fun j => Edge (P j) (a j) (e j) ∧ e j ∈ S), (P j).card :=
          sum_le_sum (fun S hS => (grp S hS).2.2)
        _ = ∑ j ∈ groups.biUnion (fun S => univ.filter (fun j => Edge (P j) (a j) (e j) ∧ e j ∈ S)),
            (P j).card := (sum_biUnion (fun S1 h1 S2 h2 hne' => disjT S1 h1 S2 h2 hne')).symm
        _ ≤ ∑ j, (P j).card := sum_le_sum_of_subset (subset_univ _)
        _ ≤ budget := hP2
  · rintro ⟨hb, hh, hbud⟩
    have gc := fun (S : Finset (Fin n)) (hS : S ∈ groups) => group_con S ((hgrp S).1 hS).2 (right S) (left S)
      (hRc S hS) (hLc S hS) (largest S) (hlgc S hS)
      (fun b1 h1 b2 h2 c1 c2 => card_le_one.1 (hb S hS) b1 ((hbl S b1).2 ⟨h1, c1⟩) b2 ((hbl S b2).2 ⟨h2, c2⟩))
      (S.filter (fun x => left S x ≤ cap ∧ right S x ≤ cap ∧ cap < left S x + right S x))
      (fun x => by simp only [mem_filter]) (joints S)
      (fun hA => by simp only [joints]; rw [if_neg (fun q => (hbl0 S).1 q hA)])
      (fun hA => by simp only [joints]; rw [if_pos ((hbl0 S).2 hA)]) (price S)
      (by rw [hpr S]; split_ifs <;> rfl)
    choose! L hL using gc
    set base := groups.toList.flatMap L with hbase
    set big := (List.range k).flatMap (fun _ => base) with hbig
    let mk : Fin n × Fin n → Finset (Fin n) := fun p =>
      univ.filter (fun z => 0 < ps n p.1.val z.val ∧ ps n p.1.val z.val ≤ ps n p.1.val p.2.val)
    set PL := big.map mk with hPL
    have hmem : ∀ p ∈ big, ∃ S ∈ groups, p ∈ L S := by
      intro p hp
      rw [hbig, List.mem_flatMap] at hp
      obtain ⟨_, _, hp⟩ := hp
      rw [hbase, List.mem_flatMap] at hp
      obtain ⟨S, hS, hp⟩ := hp
      exact ⟨S, Finset.mem_toList.1 hS, hp⟩
    have hpp : ∀ p ∈ big, p.1 ≠ p.2 ∧ ps n p.1.val p.2.val ≤ cap ∧ F p.1 = F p.2 := by
      intro p hp
      obtain ⟨S, hS, hpS⟩ := hmem p hp
      obtain ⟨h1, h2, h3, h4⟩ := (hL S hS).1 p hpS
      obtain ⟨⟨x0, hx0⟩, _⟩ := (hgrp S).1 hS
      exact ⟨h3, h4, by rw [(hx0 _).1 h1, (hx0 _).1 h2]⟩
    have hEd : ∀ p ∈ big, Edge (mk p) p.1 p.2 := fun p hp =>
      ⟨(hpp p hp).1, fun z => by simp only [mk, mem_filter, mem_univ, true_and]⟩
    have hsumB : ∀ φ : Fin n × Fin n → ℕ, (big.map φ).sum = k * ∑ S ∈ groups, ((L S).map φ).sum := by
      intro φ
      rw [hbig, SF, LR, sum_const, card_range, smul_eq_mul, hbase, SF, Finset.sum_map_toList]
    have hlh : big.length ≤ h := by
      rw [← LEN, hsumB]
      refine le_trans (le_of_eq ?_) hh
      congr 1
      apply sum_congr rfl
      intro S hS
      rw [LEN, (hL S hS).2.1]
    have hPLl : PL.length ≤ h := by rw [hPL, List.length_map]; exact hlh
    refine ⟨fun j => PL.getD j.val ∅, ?_, ?_, ?_⟩
    · intro j
      show interval (PL.getD j.val ∅) ∧ (PL.getD j.val ∅).card ≤ cap
      rcases getD_mem PL j.val ∅ with hq | hq
      · rw [hq]
        exact ⟨by show ((∅ : Finset (Fin n)) \ shift ∅).card ≤ 1; rw [empty_sdiff, card_empty]; exact Nat.zero_le _,
          by rw [card_empty]; exact Nat.zero_le _⟩
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hq
        rw [← hpe]
        exact ⟨edge_interval (hEd p hp) (hsh (mk p)), by rw [edge_card (hEd p hp)]; exact (hpp p hp).2.1⟩
    · show ∑ j : Fin h, (PL.getD j.val ∅).card ≤ budget
      rw [LS (fun X => X.card) ∅ card_empty PL h hPLl, hPL, List.map_map]
      have : big.map ((fun X : Finset (Fin n) => X.card) ∘ mk) = big.map (fun p => ps n p.1.val p.2.val) :=
        List.map_congr_left (fun p hp => edge_card (hEd p hp))
      rw [this, hsumB]
      refine le_trans (le_of_eq ?_) hbud
      congr 1
      apply sum_congr rfl
      intro S hS
      exact (hL S hS).2.2.1
    · intro U d
      have hdU : d = (big.map (fun p => if (p.1 ∈ U ↔ p.2 ∉ U) then 1 else 0)).sum := by
        simp only [d]
        rw [card_filter]
        rw [LS (fun X => if (U ∩ X).card % 2 ≠ (shift U ∩ X).card % 2 then 1 else 0) ∅
          (if_neg (not_not.2 (triv_differ ∅ U (shift U) (hsh U) (Or.inl rfl)))) PL h hPLl,
          hPL, List.map_map]
        apply congrArg
        apply List.map_congr_left
        intro p hp
        simp only [Function.comp, edge_differ (hEd p hp) U (shift U) (hsh U)]
      split_ifs with hU
      · rw [hdU]
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        have := hU p.1 p.2 (hpp p hp).2.2
        rw [if_neg (by tauto)]
      · rw [hdU]
        have hU' : ∃ x y, F x = F y ∧ ¬(x ∈ U ↔ y ∈ U) := by
          by_contra hc; push Not at hc; exact hU (fun x y hxy => hc x y hxy)
        obtain ⟨x, y, hxy, hxU⟩ := hU'
        have hxy' : x ≠ y := by rintro rfl; exact hxU Iff.rfl
        have hS : univ.filter (fun z => F z = F x) ∈ groups := by
          refine (hgrp _).2 ⟨⟨x, fun z => by simp only [mem_filter, mem_univ, true_and]⟩, ?_⟩
          have : ({x, y} : Finset (Fin n)) ⊆ univ.filter (fun z => F z = F x) := by
            intro z hz
            rw [mem_insert, mem_singleton] at hz
            rw [mem_filter]
            rcases hz with rfl | rfl
            · exact ⟨mem_univ _, rfl⟩
            · exact ⟨mem_univ _, hxy.symm⟩
          have := card_le_card this
          rw [card_pair hxy'] at this
          exact this
        have hxS : x ∈ univ.filter (fun z => F z = F x) := by rw [mem_filter]; exact ⟨mem_univ _, rfl⟩
        have hyS : y ∈ univ.filter (fun z => F z = F x) := by rw [mem_filter]; exact ⟨mem_univ _, hxy.symm⟩
        have h2 : 2 ≤ (L (univ.filter (fun z => F z = F x))).countP
            (fun p => decide (p.1 ∈ U) != decide (p.2 ∈ U)) := by
          by_cases hx : x ∈ U
          · convert (hL _ hS).2.2.2 U ⟨x, hxS, hx⟩ ⟨y, hyS, fun q => hxU ⟨fun _ => q, fun _ => hx⟩⟩
          · convert (hL _ hS).2.2.2 U ⟨y, hyS, by by_contra q; exact hxU ⟨fun h' => absurd h' hx,
              fun h' => absurd h' q⟩⟩ ⟨x, hxS, hx⟩
        have hconv : ((L (univ.filter (fun z => F z = F x))).map
            (fun p => if (p.1 ∈ U ↔ p.2 ∉ U) then 1 else 0)).sum =
            (L (univ.filter (fun z => F z = F x))).countP (fun p => decide (p.1 ∈ U) != decide (p.2 ∈ U)) := by
          rw [LC]
          congr 1
          apply List.map_congr_left
          intro p _
          by_cases h1 : p.1 ∈ U <;> by_cases h2 : p.2 ∈ U <;> simp [h1, h2]
        rw [hsumB]
        have := single_le_sum (f := fun S' => ((L S').map (fun p => if (p.1 ∈ U ↔ p.2 ∉ U) then 1 else 0)).sum)
          (fun _ _ => Nat.zero_le _) hS
        calc 2 * k = k * 2 := mul_comm _ _
          _ ≤ k * ((L (univ.filter (fun z => F z = F x))).map
              (fun p => if (p.1 ∈ U ↔ p.2 ∉ U) then 1 else 0)).sum := Nat.mul_le_mul_left _ (hconv ▸ h2)
          _ ≤ _ := Nat.mul_le_mul_left _ this

end PEqualNP.Outside.L_lib_1844

theorem PEqualNP.Outside.L_lib_1844 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ (n k cap h budget : Nat) (F : Fin n → Fin n), 0 < n → 0 < k →
      let Col := Finset (Fin n)
      let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
        ∃ y ∈ U, x.val = (y.val + 1) % n)
      let interval := fun p : Col => (p \ shift p).card ≤ 1
      let hidden := fun U : Col => ∀ x y : Fin n, F x = F y → (x ∈ U ↔ y ∈ U)
      let groups := (Finset.univ.image (fun x : Fin n =>
        Finset.univ.filter (fun y : Fin n => F y = F x))).filter (fun S => 2 ≤ S.card)
      let step := fun x y : Fin n => if x.val < y.val then y.val - x.val else n + y.val - x.val
      let right := fun (S : Col) (x : Fin n) => S.fold min n (fun y => step x y)
      let left := fun (S : Col) (x : Fin n) => S.fold min n (fun y => step y x)
      let largest := fun S : Col => S.fold max 0 (right S)
      let blocked := fun S : Col => S.filter (fun x => cap < right S x)
      let joints := fun S : Col => if (blocked S).card = 0 then 0 else
        (S.filter (fun x => left S x ≤ cap ∧ right S x ≤ cap ∧ cap < left S x + right S x)).card
      let price := fun S : Col => if largest S ≤ cap then min n (2*(n-largest S)) else 2*(n-largest S)
      (∃ P : Fin h → Col, (∀ j, interval (P j) ∧ (P j).card ≤ cap) ∧
        (∑ j, (P j).card) ≤ budget ∧ ∀ U : Col,
          let d := (Finset.univ.filter (fun j =>
            (U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2)).card
          if hidden U then d = 0 else 2*k ≤ d) ↔
        (∀ S ∈ groups, (blocked S).card ≤ 1) ∧
          k * (∑ S ∈ groups, (S.card + joints S)) ≤ h ∧ k * (∑ S ∈ groups, price S) ≤ budget :=
  PEqualNP.Outside.L_lib_1844.main
