import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2745_aux

open Finset

def Spar (m n k : ℕ) (I : Finset (Fin m × Fin n)) : Prop :=
  ∃ G : Finset (Fin m × Fin n), G.card ≤ k ∧
    ∀ x : Fin m × Fin n, x ∈ I ↔ ∃ y ∈ G, (x.1 ≤ y.1 ∧ x.2 ≤ y.2)

def Enough (m n k d : ℕ) : Prop :=
  ∃ ranks : Fin d → Fin m × Fin n → ℕ,
    (∀ i, Function.Injective (ranks i) ∧
      ∀ x y : Fin m × Fin n, (x.1 ≤ y.1 ∧ x.2 ≤ y.2) → ranks i x ≤ ranks i y) ∧
    ∀ I J : Finset (Fin m × Fin n), Spar m n k I → Spar m n k J →
      (∀ i : Fin d, I.sup (fun x => ranks i x + 1) = J.sup (fun x => ranks i x + 1)) → I = J

def Cover (m n k d : ℕ) (ranks : Fin d → Fin m × Fin n → ℕ) : Prop :=
  ∀ I : Finset (Fin m × Fin n), Spar m n k I → ∀ x ∈ I, ∃ c ∈ I,
    (x.1 ≤ c.1 ∧ x.2 ≤ c.2) ∧ ∃ i : Fin d, ∀ z ∈ I, ranks i z ≤ ranks i c

theorem spar_down {m n k : ℕ} {I : Finset (Fin m × Fin n)} (hI : Spar m n k I)
    {x c : Fin m × Fin n} (hc : c ∈ I) (hxc : x.1 ≤ c.1 ∧ x.2 ≤ c.2) : x ∈ I := by
  obtain ⟨G, -, hG⟩ := hI
  obtain ⟨y, hy, hcy⟩ := (hG c).1 hc
  exact (hG x).2 ⟨y, hy, le_trans hxc.1 hcy.1, le_trans hxc.2 hcy.2⟩

theorem sub_of_cover {m n k d : ℕ} (ranks : Fin d → Fin m × Fin n → ℕ)
    (hinj : ∀ i, Function.Injective (ranks i)) (hcov : Cover m n k d ranks)
    {I J : Finset (Fin m × Fin n)} (hI : Spar m n k I) (hJ : Spar m n k J)
    (hs : ∀ i : Fin d, I.sup (fun x => ranks i x + 1) = J.sup (fun x => ranks i x + 1)) :
    I ⊆ J := by
  intro x hx
  obtain ⟨c, hc, hxc, i, htop⟩ := hcov I hI x hx
  have h1 : I.sup (fun x => ranks i x + 1) = ranks i c + 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro z hz
      exact Nat.succ_le_succ (htop z hz)
    · exact Finset.le_sup (f := fun x => ranks i x + 1) hc
  have h2 : J.sup (fun x => ranks i x + 1) = ranks i c + 1 := (hs i).symm.trans h1
  have hne : J.Nonempty := by
    rcases J.eq_empty_or_nonempty with h | h
    · rw [h, Finset.sup_empty] at h2
      exact absurd h2 (Nat.succ_ne_zero _).symm
    · exact h
  obtain ⟨c', hc', hc'eq⟩ := Finset.exists_mem_eq_sup J hne (fun x => ranks i x + 1)
  rw [h2] at hc'eq
  have h3 : ranks i c' = ranks i c := by omega
  have hcc : c' = c := hinj i h3
  subst hcc
  exact spar_down hJ hc' hxc

theorem enough_of_cover {m n k d : ℕ} (ranks : Fin d → Fin m × Fin n → ℕ)
    (hinj : ∀ i, Function.Injective (ranks i))
    (hmono : ∀ i, ∀ x y : Fin m × Fin n, (x.1 ≤ y.1 ∧ x.2 ≤ y.2) → ranks i x ≤ ranks i y)
    (hcov : Cover m n k d ranks) : Enough m n k d := by
  refine ⟨ranks, fun i => ⟨hinj i, hmono i⟩, ?_⟩
  intro I J hI hJ hs
  exact Finset.Subset.antisymm (sub_of_cover ranks hinj hcov hI hJ hs)
    (sub_of_cover ranks hinj hcov hJ hI (fun i => (hs i).symm))

def R (m n j a b : ℕ) : ℕ := if b < j then b * m + a else m * n + a * n + b

theorem dig_le {m q q' u u' : ℕ} (hu' : u' < m) (h : q * m + u ≤ q' * m + u') : q ≤ q' := by
  by_contra hq0
  have hq : q' + 1 ≤ q := by omega
  have h3 : (q' + 1) * m ≤ q * m := Nat.mul_le_mul_right m hq
  rw [add_mul, one_mul] at h3
  omega

theorem lt_mn {m n a b : ℕ} (ha : a < m) (hb : b < n) : b * m + a < m * n := by
  have h3 : (b + 1) * m ≤ n * m := Nat.mul_le_mul_right m hb
  rw [add_mul, one_mul, Nat.mul_comm n m] at h3
  omega

theorem R_mono {m n j a b a' b' : ℕ} (ha' : a' < m) (hb' : b' < n) (ha : a ≤ a')
    (hb : b ≤ b') : R m n j a b ≤ R m n j a' b' := by
  unfold R
  have h1 : b * m ≤ b' * m := Nat.mul_le_mul_right m hb
  have h2 : a * n ≤ a' * n := Nat.mul_le_mul_right n ha
  have h3 : b * m + a < m * n := lt_mn (by omega) (by omega)
  split_ifs <;> omega

theorem R_inj {m n j a b a' b' : ℕ} (ha : a < m) (hb : b < n) (ha' : a' < m) (hb' : b' < n)
    (h : R m n j a b = R m n j a' b') : a = a' ∧ b = b' := by
  unfold R at h
  have h3 : b * m + a < m * n := lt_mn ha hb
  have h4 : b' * m + a' < m * n := lt_mn ha' hb'
  by_cases h5 : b < j <;> by_cases h6 : b' < j
  · simp only [h5, h6, ↓reduceIte] at h
    have e1 := dig_le ha' h.le
    have e2 := dig_le ha h.ge
    have e : b = b' := le_antisymm e1 e2
    subst e
    omega
  · simp only [h5, h6, ↓reduceIte] at h
    omega
  · simp only [h5, h6, ↓reduceIte] at h
    omega
  · simp only [h5, h6, ↓reduceIte] at h
    have e1 := dig_le (m := n) hb' (show a * n + b ≤ a' * n + b' by omega)
    have e2 := dig_le (m := n) hb (show a' * n + b' ≤ a * n + b by omega)
    have e : a = a' := le_antisymm e1 e2
    subst e
    omega

theorem R_top {m n a b a' b' : ℕ} (ha' : a' < m) (hb' : b' < n)
    (h : ¬(a ≤ a' ∧ b ≤ b')) : R m n b a' b' < R m n b a b := by
  unfold R
  have h4 : b' * m + a' < m * n := lt_mn ha' hb'
  simp only [lt_irrefl b, ↓reduceIte]
  split_ifs with h5
  · omega
  · have ha2 : a' + 1 ≤ a := by omega
    have h6 : (a' + 1) * n ≤ a * n := Nat.mul_le_mul_right n ha2
    rw [add_mul, one_mul] at h6
    omega

theorem R0_le {m n a b a' b' : ℕ} (hb' : b' < n) (h : R m n 0 a b ≤ R m n 0 a' b') :
    a ≤ a' := by
  unfold R at h
  simp only [Nat.not_lt_zero, ↓reduceIte] at h
  exact dig_le (q := a) (q' := a') (u := b) (u' := b') hb' (by omega)

theorem Rn_le {m n a b a' b' : ℕ} (hb : b < n) (hb' : b' < n) (ha' : a' < m)
    (h : R m n n a b ≤ R m n n a' b') : b ≤ b' := by
  unfold R at h
  simp only [hb, hb', ↓reduceIte] at h
  exact dig_le ha' h

def rk (m n j : ℕ) (x : Fin m × Fin n) : ℕ := R m n j x.1.val x.2.val

def rk' (m n j : ℕ) (x : Fin m × Fin n) : ℕ := R n m j x.2.val x.1.val

theorem rk_mono {m n j : ℕ} {x y : Fin m × Fin n} (h : x.1 ≤ y.1 ∧ x.2 ≤ y.2) :
    rk m n j x ≤ rk m n j y :=
  R_mono y.1.isLt y.2.isLt (Fin.le_def.mp h.1) (Fin.le_def.mp h.2)

theorem rk'_mono {m n j : ℕ} {x y : Fin m × Fin n} (h : x.1 ≤ y.1 ∧ x.2 ≤ y.2) :
    rk' m n j x ≤ rk' m n j y :=
  R_mono y.2.isLt y.1.isLt (Fin.le_def.mp h.2) (Fin.le_def.mp h.1)

theorem rk_inj {m n j : ℕ} : Function.Injective (rk m n j) := by
  intro x y h
  obtain ⟨h1, h2⟩ := R_inj x.1.isLt x.2.isLt y.1.isLt y.2.isLt h
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem rk'_inj {m n j : ℕ} : Function.Injective (rk' m n j) := by
  intro x y h
  obtain ⟨h1, h2⟩ := R_inj x.2.isLt x.1.isLt y.2.isLt y.1.isLt h
  exact Prod.ext (Fin.ext h2) (Fin.ext h1)

theorem up_one {m n k d : ℕ} (hk : k ≤ 1) (hd : 1 ≤ d) : Enough m n k d := by
  apply enough_of_cover (fun _ => rk m n 0) (fun _ => rk_inj) (fun _ _ _ h => rk_mono h)
  intro I hI x hx
  obtain ⟨G, hGk, hG⟩ := hI
  obtain ⟨g, hg, hxg⟩ := (hG x).1 hx
  refine ⟨g, (hG g).2 ⟨g, hg, le_rfl, le_rfl⟩, hxg, ⟨0, by omega⟩, ?_⟩
  intro z hz
  obtain ⟨g', hg', hzg'⟩ := (hG z).1 hz
  have e : g' = g := Finset.card_le_one.mp (hGk.trans hk) g' hg' g hg
  rw [e] at hzg'
  exact rk_mono hzg'

def jtwo (n i : ℕ) : ℕ := if i = 0 then 0 else n

theorem jtwo_zero (n : ℕ) : jtwo n 0 = 0 := by simp [jtwo]

theorem jtwo_one (n : ℕ) : jtwo n 1 = n := by simp [jtwo]

theorem up_two {m n k d : ℕ} (hk : k ≤ 2) (hd : 2 ≤ d) : Enough m n k d := by
  apply enough_of_cover (fun i => rk m n (jtwo n i.val)) (fun _ => rk_inj)
    (fun _ _ _ h => rk_mono h)
  intro I hI x hx
  obtain ⟨G, hGk, hG⟩ := hI
  obtain ⟨g, hg, hxg⟩ := (hG x).1 hx
  have hGne : G.Nonempty := ⟨g, hg⟩
  obtain ⟨cr, hcr, hcrmax⟩ := Finset.exists_max_image G (rk m n 0) hGne
  obtain ⟨cc, hcc, hccmax⟩ := Finset.exists_max_image G (rk m n n) hGne
  have hmemG : ∀ c ∈ G, c ∈ I := fun c hc => (hG c).2 ⟨c, hc, le_rfl, le_rfl⟩
  have htop : ∀ (j : ℕ) (c : Fin m × Fin n), (∀ g' ∈ G, rk m n j g' ≤ rk m n j c) →
      ∀ z ∈ I, rk m n j z ≤ rk m n j c := by
    intro j c hc z hz
    obtain ⟨g', hg', hzg'⟩ := (hG z).1 hz
    exact le_trans (rk_mono hzg') (hc g' hg')
  have use0 : ∀ c ∈ G, (x.1 ≤ c.1 ∧ x.2 ≤ c.2) → (∀ g' ∈ G, rk m n 0 g' ≤ rk m n 0 c) →
      ∃ c ∈ I, (x.1 ≤ c.1 ∧ x.2 ≤ c.2) ∧ ∃ i : Fin d, ∀ z ∈ I,
        rk m n (jtwo n i.val) z ≤ rk m n (jtwo n i.val) c := by
    intro c hc hxc hmax
    refine ⟨c, hmemG c hc, hxc, ⟨0, by omega⟩, ?_⟩
    intro z hz
    show rk m n (jtwo n 0) z ≤ rk m n (jtwo n 0) c
    rw [jtwo_zero]
    exact htop 0 c hmax z hz
  have use1 : ∀ c ∈ G, (x.1 ≤ c.1 ∧ x.2 ≤ c.2) → (∀ g' ∈ G, rk m n n g' ≤ rk m n n c) →
      ∃ c ∈ I, (x.1 ≤ c.1 ∧ x.2 ≤ c.2) ∧ ∃ i : Fin d, ∀ z ∈ I,
        rk m n (jtwo n i.val) z ≤ rk m n (jtwo n i.val) c := by
    intro c hc hxc hmax
    refine ⟨c, hmemG c hc, hxc, ⟨1, by omega⟩, ?_⟩
    intro z hz
    show rk m n (jtwo n 1) z ≤ rk m n (jtwo n 1) c
    rw [jtwo_one]
    exact htop n c hmax z hz
  by_cases h1 : g = cr
  · subst h1
    exact use0 g hg hxg hcrmax
  by_cases h2 : g = cc
  · subst h2
    exact use1 g hg hxg hccmax
  by_cases h3 : cr = cc
  · subst h3
    have e1 : g.1.val ≤ cr.1.val := R0_le cr.2.isLt (hcrmax g hg)
    have e2 : g.2.val ≤ cr.2.val := Rn_le g.2.isLt cr.2.isLt cr.1.isLt (hccmax g hg)
    have hxc : x.1 ≤ cr.1 ∧ x.2 ≤ cr.2 :=
      ⟨le_trans hxg.1 (Fin.le_def.mpr e1), le_trans hxg.2 (Fin.le_def.mpr e2)⟩
    exact use0 cr hcr hxc hcrmax
  exfalso
  have h4 : ({g, cr, cc} : Finset (Fin m × Fin n)).card = 3 :=
    Finset.card_eq_three.mpr ⟨g, cr, cc, h1, h2, h3, rfl⟩
  have h5 : ({g, cr, cc} : Finset (Fin m × Fin n)) ⊆ G := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have h6 := Finset.card_le_card h5
  omega

theorem cover_gen_le {m n k d : ℕ} (hd : n ≤ d) :
    Cover m n k d (fun i => rk m n i.val) := by
  intro I hI x hx
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image
    (I.filter (fun z => x.1 ≤ z.1 ∧ x.2 ≤ z.2)) (fun z : Fin m × Fin n => z.1.val + z.2.val)
    ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl, le_rfl⟩⟩
  rw [Finset.mem_filter] at hc
  refine ⟨c, hc.1, hc.2, ⟨c.2.val, lt_of_lt_of_le c.2.isLt hd⟩, ?_⟩
  intro z hz
  show R m n c.2.val z.1.val z.2.val ≤ R m n c.2.val c.1.val c.2.val
  by_cases hcz : c.1 ≤ z.1 ∧ c.2 ≤ z.2
  · have hz2 : z ∈ I.filter (fun z => x.1 ≤ z.1 ∧ x.2 ≤ z.2) :=
      Finset.mem_filter.mpr ⟨hz, le_trans hc.2.1 hcz.1, le_trans hc.2.2 hcz.2⟩
    have h7 := hmax z hz2
    have e1 := Fin.le_def.mp hcz.1
    have e2 := Fin.le_def.mp hcz.2
    have e : z = c := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [e]
  · apply le_of_lt
    apply R_top z.1.isLt z.2.isLt
    rwa [Fin.le_def, Fin.le_def] at hcz

theorem cover_gen_ge {m n k d : ℕ} (hd : m ≤ d) :
    Cover m n k d (fun i => rk' m n i.val) := by
  intro I hI x hx
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image
    (I.filter (fun z => x.1 ≤ z.1 ∧ x.2 ≤ z.2)) (fun z : Fin m × Fin n => z.1.val + z.2.val)
    ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl, le_rfl⟩⟩
  rw [Finset.mem_filter] at hc
  refine ⟨c, hc.1, hc.2, ⟨c.1.val, lt_of_lt_of_le c.1.isLt hd⟩, ?_⟩
  intro z hz
  show R n m c.1.val z.2.val z.1.val ≤ R n m c.1.val c.2.val c.1.val
  by_cases hcz : c.1 ≤ z.1 ∧ c.2 ≤ z.2
  · have hz2 : z ∈ I.filter (fun z => x.1 ≤ z.1 ∧ x.2 ≤ z.2) :=
      Finset.mem_filter.mpr ⟨hz, le_trans hc.2.1 hcz.1, le_trans hc.2.2 hcz.2⟩
    have h7 := hmax z hz2
    have e1 := Fin.le_def.mp hcz.1
    have e2 := Fin.le_def.mp hcz.2
    have e : z = c := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [e]
  · apply le_of_lt
    apply R_top z.2.isLt z.1.isLt
    rw [Fin.le_def, Fin.le_def] at hcz
    tauto

theorem up_gen {m n k d : ℕ} (hd : min m n ≤ d) : Enough m n k d := by
  by_cases hnm : n ≤ m
  · exact enough_of_cover (fun i => rk m n i.val) (fun _ => rk_inj) (fun _ _ _ h => rk_mono h)
      (cover_gen_le (by omega))
  · exact enough_of_cover (fun i => rk' m n i.val) (fun _ => rk'_inj)
      (fun _ _ _ h => rk'_mono h) (cover_gen_ge (by omega))

def Jset (m n t i : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (fun x => x.1.val < i ∨ x.2.val < t - 1 - i)

def Iset (m n t i : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (fun x => x.1.val < i ∨ x.2.val < t - 1 - i ∨
    (x.1.val ≤ i ∧ x.2.val ≤ t - 1 - i))

theorem mem_Jset {m n t i : ℕ} (x : Fin m × Fin n) :
    x ∈ Jset m n t i ↔ (x.1.val < i ∨ x.2.val < t - 1 - i) := by
  simp [Jset]

theorem mem_Iset {m n t i : ℕ} (x : Fin m × Fin n) :
    x ∈ Iset m n t i ↔ (x.1.val < i ∨ x.2.val < t - 1 - i ∨
      (x.1.val ≤ i ∧ x.2.val ≤ t - 1 - i)) := by
  simp [Iset]

theorem spar_IJ {m n k t i : ℕ} (hi : i < t) (htm : t ≤ m) (htn : t ≤ n)
    (hk : min t 3 ≤ k) : Spar m n k (Jset m n t i) ∧ Spar m n k (Iset m n t i) := by
  let c : Fin m × Fin n := (⟨i, by omega⟩, ⟨t - 1 - i, by omega⟩)
  by_cases h1 : 0 < i <;> by_cases h2 : i + 1 < t
  · let a : Fin m × Fin n := (⟨i - 1, by omega⟩, ⟨n - 1, by omega⟩)
    let b : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨t - 2 - i, by omega⟩)
    refine ⟨⟨{a, b}, Finset.card_le_two.trans (by omega), fun x => ?_⟩,
      ⟨{c, a, b}, Finset.card_le_three.trans (by omega), fun x => ?_⟩⟩
    · have := x.1.isLt; have := x.2.isLt
      simp only [mem_Jset, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, a, b, Fin.le_def]
      omega
    · have := x.1.isLt; have := x.2.isLt
      simp only [mem_Iset, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, a, b, c, Fin.le_def]
      omega
  · let a : Fin m × Fin n := (⟨i - 1, by omega⟩, ⟨n - 1, by omega⟩)
    refine ⟨⟨{a}, by rw [Finset.card_singleton]; omega, fun x => ?_⟩,
      ⟨{c, a}, Finset.card_le_two.trans (by omega), fun x => ?_⟩⟩
    · have := x.1.isLt; have := x.2.isLt
      simp only [mem_Jset, Finset.mem_singleton, exists_eq_left, a, Fin.le_def]
      omega
    · have := x.1.isLt; have := x.2.isLt
      simp only [mem_Iset, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, a, c, Fin.le_def]
      omega
  · let b : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨t - 2 - i, by omega⟩)
    refine ⟨⟨{b}, by rw [Finset.card_singleton]; omega, fun x => ?_⟩,
      ⟨{c, b}, Finset.card_le_two.trans (by omega), fun x => ?_⟩⟩
    · have := x.1.isLt; have := x.2.isLt
      simp only [mem_Jset, Finset.mem_singleton, exists_eq_left, b, Fin.le_def]
      omega
    · have := x.1.isLt; have := x.2.isLt
      simp only [mem_Iset, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, b, c, Fin.le_def]
      omega
  · refine ⟨⟨∅, by rw [Finset.card_empty]; omega, fun x => ?_⟩,
      ⟨{c}, by rw [Finset.card_singleton]; omega, fun x => ?_⟩⟩
    · have := x.1.isLt; have := x.2.isLt
      simp only [mem_Jset, Finset.notMem_empty, false_and, exists_false, iff_false]
      omega
    · have := x.1.isLt; have := x.2.isLt
      simp only [mem_Iset, Finset.mem_singleton, exists_eq_left, c, Fin.le_def]
      omega

theorem lower {m n k d t : ℕ} (hE : Enough m n k d) (htm : t ≤ m) (htn : t ≤ n)
    (hk : min t 3 ≤ k) : t ≤ d := by
  obtain ⟨ranks, hr, hsep⟩ := hE
  obtain ⟨cell, hcell⟩ : ∃ cell : Fin t → Fin m × Fin n,
      ∀ i, (cell i).1.val = i.val ∧ (cell i).2.val = t - 1 - i.val :=
    ⟨fun i => (⟨i.val, by omega⟩, ⟨t - 1 - i.val, by omega⟩), fun i => ⟨rfl, rfl⟩⟩
  have hsel : ∀ i : Fin t, ∃ p : Fin d,
      ∀ z ∈ Jset m n t i.val, ranks p z < ranks p (cell i) := by
    intro i
    have hne : Iset m n t i.val ≠ Jset m n t i.val := by
      intro hIJ
      have h1 : cell i ∈ Iset m n t i.val := by
        rw [mem_Iset, (hcell i).1, (hcell i).2]
        omega
      have h2 : cell i ∉ Jset m n t i.val := by
        rw [mem_Jset, (hcell i).1, (hcell i).2]
        omega
      rw [hIJ] at h1
      exact h2 h1
    by_contra hcon
    push Not at hcon
    apply hne
    apply hsep _ _ (spar_IJ i.isLt htm htn hk).2 (spar_IJ i.isLt htm htn hk).1
    intro p
    obtain ⟨z, hz, hzc⟩ := hcon p
    apply le_antisymm
    · apply Finset.sup_le
      intro y hy
      by_cases hyJ : y ∈ Jset m n t i.val
      · exact Finset.le_sup (f := fun x => ranks p x + 1) hyJ
      · have hyc : y.1 ≤ (cell i).1 ∧ y.2 ≤ (cell i).2 := by
          rw [mem_Iset] at hy
          rw [mem_Jset] at hyJ
          rw [Fin.le_def, Fin.le_def, (hcell i).1, (hcell i).2]
          omega
        have h1 := (hr p).2 y (cell i) hyc
        have h2 : ranks p z + 1 ≤ (Jset m n t i.val).sup (fun x => ranks p x + 1) :=
          Finset.le_sup (f := fun x => ranks p x + 1) hz
        show ranks p y + 1 ≤ _
        omega
    · apply Finset.sup_mono
      intro y hy
      rw [mem_Jset] at hy
      rw [mem_Iset]
      omega
  choose p hp using hsel
  have key : ∀ a b : Fin t, a.val < b.val → p a = p b → False := by
    intro a b hab hpab
    have hb := b.isLt
    have h1 := hp b (cell a) (by rw [mem_Jset, (hcell a).1]; omega)
    have h2 := hp a (cell b) (by rw [mem_Jset, (hcell b).2]; omega)
    rw [hpab] at h2
    omega
  have hinj : Function.Injective p := by
    intro i i' hii'
    rcases lt_trichotomy i.val i'.val with h | h | h
    · exact (key i i' h hii').elim
    · exact Fin.ext h
    · exact (key i' i h hii'.symm).elim
  have := Fintype.card_le_of_injective p hinj
  simpa using this

end PEqualNP.Outside.L_lib_2745_aux

open PEqualNP.Outside.L_lib_2745_aux in
theorem PEqualNP.Outside.L_lib_2745 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n k d : Nat, 0 < m → 0 < n → 0 < k →
  let X := Fin m × Fin n
  let below := fun (x y : X) => x.1 ≤ y.1 ∧ x.2 ≤ y.2
  let sparse := fun (I : Finset X) => ∃ G : Finset X, G.card ≤ k ∧
    ∀ x : X, x ∈ I ↔ ∃ y ∈ G, below x y
  let enough := ∃ ranks : Fin d → X → Nat,
    (∀ i, Function.Injective (ranks i) ∧
      ∀ x y : X, below x y → ranks i x ≤ ranks i y) ∧
    ∀ I J : Finset X, sparse I → sparse J →
      (∀ i : Fin d, I.sup (fun x => ranks i x + 1) =
        J.sup (fun x => ranks i x + 1)) → I = J
  enough ↔ (if k=1 then 1 else if k=2 then min 2 (min m n) else min m n) ≤ d) := by
  intro m n k d hm hn hk
  show Enough m n k d ↔ _
  constructor
  · intro hE
    split_ifs with h1 h2
    · exact lower (t := 1) hE (by omega) (by omega) (by omega)
    · exact lower (t := min 2 (min m n)) hE (by omega) (by omega) (by omega)
    · exact lower (t := min m n) hE (by omega) (by omega) (by omega)
  · intro hd
    split_ifs at hd with h1 h2
    · exact up_one (by omega) hd
    · by_cases h3 : 2 ≤ min m n
      · exact up_two (by omega) (by omega)
      · exact up_gen (by omega)
    · exact up_gen hd
