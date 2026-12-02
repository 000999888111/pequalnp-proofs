import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_534

open Finset

theorem hall_perm {n : ℕ} (N : Fin n → Finset (Fin n))
    (h : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion N).card) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, p i ∈ N i := by
  obtain ⟨f, hf, hfN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).1 h
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), hfN⟩

theorem fiber_count {n r : ℕ} (D : Finset (Fin n × Fin n)) (f : Fin n × Fin n → Fin n)
    (S : Finset (Fin n)) (hreg : ∀ i, (D.filter (fun u => f u = i)).card = r) :
    (D.filter (fun u => f u ∈ S)).card = r * S.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := S)
    (by intro x hx; exact (Finset.mem_filter.1 hx).2)]
  have : ∀ i ∈ S, ((D.filter (fun u => f u ∈ S)).filter (fun u => f u = i)).card = r := by
    intro i hi
    rw [Finset.filter_filter, ← hreg i]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨h ▸ hi, h⟩
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]

theorem hall_cond {n r : ℕ} (D : Finset (Fin n × Fin n))
    (hreg : ∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
      (D.filter (fun u => u.2 = i)).card = r) (hr : 0 < r) (s : Finset (Fin n)) :
    s.card ≤ (s.biUnion (fun i => (D.filter (fun u => u.1 = i)).image Prod.snd)).card := by
  have h1 := fiber_count D Prod.fst s (fun i => (hreg i).1)
  have h2 := fiber_count D Prod.snd
    (s.biUnion (fun i => (D.filter (fun u => u.1 = i)).image Prod.snd)) (fun i => (hreg i).2)
  have h3 : D.filter (fun u => u.1 ∈ s) ⊆ D.filter (fun u => u.2 ∈
      s.biUnion (fun i => (D.filter (fun u => u.1 = i)).image Prod.snd)) := by
    intro u hu
    have hu' := Finset.mem_filter.1 hu
    apply Finset.mem_filter.2
    refine ⟨hu'.1, ?_⟩
    apply Finset.mem_biUnion.2
    refine ⟨u.1, hu'.2, ?_⟩
    apply Finset.mem_image.2
    exact ⟨u, Finset.mem_filter.2 ⟨hu'.1, rfl⟩, rfl⟩
  have h4 := Finset.card_le_card h3
  have h5 : r * s.card ≤ r * (s.biUnion (fun i => (D.filter (fun u => u.1 = i)).image Prod.snd)).card := by
    rw [← h1, ← h2]; exact h4
  exact Nat.le_of_mul_le_mul_left h5 hr

theorem rh1 {n r : ℕ} (D : Finset (Fin n × Fin n))
    (hreg : ∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
      (D.filter (fun u => u.2 = i)).card = r) (hr : 0 < r) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, p i ∈ (D.filter (fun u => u.1 = i)).image Prod.snd := by
  have hc := hall_cond D hreg hr
  exact hall_perm _ hc

theorem rh2 {n : ℕ} (D : Finset (Fin n × Fin n)) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, p i ∈ (D.filter (fun u => u.1 = i)).image Prod.snd) :
    ∀ i, (i, p i) ∈ D := by
  intro i
  obtain ⟨u, hu, hu2⟩ := Finset.mem_image.1 (hp i)
  have hu' := Finset.mem_filter.1 hu
  have : u = (i, p i) := Prod.ext hu'.2 hu2
  rw [← this]; exact hu'.1

theorem regular_hall {n r : ℕ} (D : Finset (Fin n × Fin n))
    (hreg : ∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
      (D.filter (fun u => u.2 = i)).card = r) (hr : 0 < r) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, (i, p i) ∈ D := by
  obtain ⟨p, hp⟩ := rh1 D hreg hr
  exact ⟨p, rh2 D p hp⟩

theorem decomp {n : ℕ} : ∀ (r : ℕ) (D : Finset (Fin n × Fin n)),
    (∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
      (D.filter (fun u => u.2 = i)).card = r) →
    ∃ P : Fin r → Equiv.Perm (Fin n), (∀ t i, (i, P t i) ∈ D) ∧
      (∀ t s i, P t i = P s i → t = s) ∧ ∀ u ∈ D, ∃ t, P t u.1 = u.2 := by
  intro r
  induction r with
  | zero =>
    intro D hreg
    refine ⟨fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, ?_⟩
    intro u hu
    have h0 := (hreg u.1).1
    rw [Finset.card_eq_zero] at h0
    have : u ∈ D.filter (fun v => v.1 = u.1) := Finset.mem_filter.2 ⟨hu, rfl⟩
    rw [h0] at this
    simp at this
  | succ r ih =>
    intro D hreg
    obtain ⟨p, hp⟩ := regular_hall D hreg (Nat.succ_pos r)
    set D' := D.filter (fun u => p u.1 ≠ u.2) with hD'
    have hreg' : ∀ i : Fin n, (D'.filter (fun u => u.1 = i)).card = r ∧
        (D'.filter (fun u => u.2 = i)).card = r := by
      intro i
      constructor
      · have : D'.filter (fun u => u.1 = i) = (D.filter (fun u => u.1 = i)).erase (i, p i) := by
          ext u
          simp only [hD', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨?_, h1, h3⟩
            rintro rfl; exact h2 rfl
          · rintro ⟨h1, h2, h3⟩
            refine ⟨⟨h2, ?_⟩, h3⟩
            intro h; apply h1; subst h3; exact Prod.ext rfl h.symm
        have hm : (i, p i) ∈ D.filter (fun u => u.1 = i) := Finset.mem_filter.2 ⟨hp i, rfl⟩
        rw [this, Finset.card_erase_of_mem hm, (hreg i).1]; rfl
      · have : D'.filter (fun u => u.2 = i) = (D.filter (fun u => u.2 = i)).erase (p.symm i, i) := by
          ext u
          simp only [hD', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨?_, h1, h3⟩
            rintro rfl; exact h2 (by simp)
          · rintro ⟨h1, h2, h3⟩
            refine ⟨⟨h2, ?_⟩, h3⟩
            intro h; apply h1; subst h3; refine Prod.ext ?_ rfl; rw [← h]; simp
        have hm : (p.symm i, i) ∈ D.filter (fun u => u.2 = i) :=
          Finset.mem_filter.2 ⟨by simpa using hp (p.symm i), rfl⟩
        rw [this, Finset.card_erase_of_mem hm, (hreg i).2]; rfl
    obtain ⟨P', hP1, hP2, hP3⟩ := ih D' hreg'
    refine ⟨Fin.cons p P', ?_, ?_, ?_⟩
    · intro t i
      refine Fin.cases ?_ (fun t => ?_) t
      · simpa using hp i
      · simp only [Fin.cons_succ]; exact (Finset.mem_filter.1 (hP1 t i)).1
    · intro t s i
      refine Fin.cases ?_ (fun t => ?_) t <;> refine Fin.cases ?_ (fun s => ?_) s
      · intro _; rfl
      · simp only [Fin.cons_zero, Fin.cons_succ]
        intro h; exact absurd h (Finset.mem_filter.1 (hP1 s i)).2
      · simp only [Fin.cons_zero, Fin.cons_succ]
        intro h; exact absurd h.symm (Finset.mem_filter.1 (hP1 t i)).2
      · simp only [Fin.cons_succ]
        intro h; rw [hP2 t s i h]
    · intro u hu
      by_cases h : p u.1 = u.2
      · exact ⟨0, by simpa using h⟩
      · obtain ⟨t, ht⟩ := hP3 u (Finset.mem_filter.2 ⟨hu, h⟩)
        exact ⟨t.succ, by simpa using ht⟩

theorem pm_graph {n : ℕ} (p : Equiv.Perm (Fin n)) (X : Finset (Fin n × Fin n)) :
    (∃ q : Equiv.Perm (Fin n), ∀ i, (i, q i) ∈ univ.image (fun i => (i, p i)) \ X) ↔
      ∀ x ∈ X, p x.1 ≠ x.2 := by
  constructor
  · rintro ⟨q, hq⟩ x hx hpx
    have h := hq x.1
    rw [Finset.mem_sdiff, Finset.mem_image] at h
    obtain ⟨⟨j, -, hj⟩, hnot⟩ := h
    have hj1 : j = x.1 := congrArg Prod.fst hj
    subst hj1
    have : (x.1, q x.1) = x := by rw [← hj, hpx]
    rw [this] at hnot
    exact hnot hx
  · intro h
    refine ⟨p, fun i => ?_⟩
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_image.2 ⟨i, mem_univ _, rfl⟩, fun hm => h _ hm rfl⟩

theorem pm_graph' {n : ℕ} (p : Equiv.Perm (Fin n)) (X B : Finset (Fin n × Fin n))
    (hB : ∀ u, u ∈ B ↔ u ∈ univ.image (fun i => (i, p i)) ∧ u ∉ X) :
    (¬ ∃ q : Equiv.Perm (Fin n), ∀ i, (i, q i) ∈ B) ↔ ∃ x ∈ X, p x.1 = x.2 := by
  have e : (∃ q : Equiv.Perm (Fin n), ∀ i, (i, q i) ∈ B) ↔
      ∃ q : Equiv.Perm (Fin n), ∀ i, (i, q i) ∈ univ.image (fun i => (i, p i)) \ X :=
    exists_congr (fun q => forall_congr' (fun i => by rw [hB, mem_sdiff]))
  rw [e, pm_graph]
  constructor
  · intro h1; by_contra h2; push_neg at h2; exact h1 h2
  · rintro ⟨x, hx, hpx⟩ h1; exact h1 x hx hpx

def sel {n K : ℕ} (U : Finset (Fin n × Fin n)) (c : Fin n × Fin n → Fin K) :
    Finset (Fin n × Fin n) :=
  U.filter (fun e => (c e).val = 0 ∧
    ∀ e' ∈ U, e' ≠ e → (e'.1 = e.1 ∨ e'.2 = e.2) → (c e').val ≠ 0)

theorem sel_sub {n K : ℕ} (U : Finset (Fin n × Fin n)) (c : Fin n × Fin n → Fin K) :
    sel U c ⊆ U := Finset.filter_subset _ _

theorem sel_row {n K : ℕ} {U : Finset (Fin n × Fin n)} {c : Fin n × Fin n → Fin K}
    {x y : Fin n × Fin n} (hx : x ∈ sel U c) (hy : y ∈ sel U c) (h : x.1 = y.1) : x = y := by
  by_contra hne
  have hx' := (mem_filter.1 hx).2.2 y (mem_filter.1 hy).1 (Ne.symm hne) (Or.inl h.symm)
  exact hx' (mem_filter.1 hy).2.1

theorem sel_col {n K : ℕ} {U : Finset (Fin n × Fin n)} {c : Fin n × Fin n → Fin K}
    {x y : Fin n × Fin n} (hx : x ∈ sel U c) (hy : y ∈ sel U c) (h : x.2 = y.2) : x = y := by
  by_contra hne
  have hx' := (mem_filter.1 hx).2.2 y (mem_filter.1 hy).1 (Ne.symm hne) (Or.inr h.symm)
  exact hx' (mem_filter.1 hy).2.1

theorem bern (k w : ℕ) (hk : 0 < k) (hw : w ≤ 3 * k) :
    ((4 * k : ℕ) : ℝ) ^ w ≤ 4 * (((4 * k : ℕ) : ℝ) - 1) ^ w := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hw' : (w:ℝ) ≤ 3 * k := by exact_mod_cast hw
  push_cast
  have hK : (0:ℝ) < 4 * k := by linarith
  have h1 : (-2:ℝ) ≤ -1 / (4 * k) := by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ hK]; linarith
  have hb := one_add_mul_le_pow h1 w
  have h2 : (1:ℝ) / 4 ≤ 1 + (w:ℝ) * (-1 / (4 * k)) := by
    have : (w:ℝ) * (-1 / (4 * k)) = -((w:ℝ) / (4 * k)) := by ring
    rw [this]
    have : (w:ℝ) / (4 * k) ≤ 3 / 4 := by
      rw [div_le_iff₀ hK]; linarith
    linarith
  have h3 : (4 * (k:ℝ) - 1) = (4 * k) * (1 + -1 / (4 * k)) := by
    field_simp; ring
  rw [h3, mul_pow (4 * (k:ℝ)) (1 + -1 / (4 * k)) w]
  have h4 : (0:ℝ) ≤ (4 * k) ^ w := by positivity
  have h5 := mul_le_mul_of_nonneg_left (h2.trans hb) h4
  linarith

theorem one_color {n k : ℕ} (hk : 0 < k) (U : Finset (Fin n × Fin n))
    (hrow : ∀ i, ∀ s ⊆ U, (∀ u ∈ s, u.1 = i) → s.card ≤ k)
    (hcol : ∀ j, ∀ s ⊆ U, (∀ u ∈ s, u.2 = j) → s.card ≤ k)
    (e : Fin n × Fin n) (he : e ∈ U) (g : Fin k → Fin n × Fin n) :
    ((4 * k : ℕ) : ℝ) ^ (n * n) ≤ 16 * k * ((univ.filter (fun c : Fin n × Fin n → Fin (4 * k) =>
        e ∈ sel U c ∧ ∀ l, g l ≠ e → g l ∉ sel U c)).card : ℝ) := by
  set W := U.filter (fun u => u.1 = e.1) ∪ U.filter (fun u => u.2 = e.2) ∪ univ.image g with hW
  have hWc : W.card ≤ 3 * k := by
    have h1 := card_union_le (U.filter (fun u => u.1 = e.1) ∪ U.filter (fun u => u.2 = e.2))
      (univ.image g)
    have h2 := card_union_le (U.filter (fun u => u.1 = e.1)) (U.filter (fun u => u.2 = e.2))
    have h3 : (univ.image g).card ≤ k :=
      (card_image_le).trans (by rw [card_univ, Fintype.card_fin])
    have h4 := hrow e.1 _ (filter_subset _ _) (fun u hu => (mem_filter.1 hu).2)
    have h5 := hcol e.2 _ (filter_subset _ _) (fun u hu => (mem_filter.1 hu).2)
    rw [hW]; omega
  let A : (Fin n × Fin n) → Finset (Fin (4 * k)) := fun x =>
    if x = e then univ.filter (fun a => a.val = 0)
    else if x ∈ W then univ.filter (fun a => ¬ (a.val = 0)) else univ
  have hsub : Fintype.piFinset A ⊆ univ.filter (fun c : Fin n × Fin n → Fin (4 * k) =>
      e ∈ sel U c ∧ ∀ l, g l ≠ e → g l ∉ sel U c) := by
    intro c hc
    rw [Fintype.mem_piFinset] at hc
    have hce : (c e).val = 0 := by
      have := hc e; simp only [A, if_pos rfl, mem_filter] at this; exact this.2
    have hcW : ∀ x ∈ W, x ≠ e → (c x).val ≠ 0 := by
      intro x hx hxe; have := hc x; simp only [A, if_neg hxe, if_pos hx, mem_filter] at this
      exact this.2
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · rw [sel, mem_filter]
      refine ⟨he, hce, fun e' he' hne hrc => hcW e' ?_ hne⟩
      rw [hW, mem_union, mem_union, mem_filter, mem_filter]
      rcases hrc with h | h
      · exact Or.inl (Or.inl ⟨he', h⟩)
      · exact Or.inl (Or.inr ⟨he', h⟩)
    · intro l hl hs
      exact hcW (g l) (mem_union.2 (Or.inr (mem_image.2 ⟨l, mem_univ _, rfl⟩))) hl
        (mem_filter.1 hs).2.1
  have hcard := card_le_card hsub
  rw [Fintype.card_piFinset] at hcard
  have hc0 : (univ.filter (fun a : Fin (4 * k) => a.val = 0)).card = 1 := by
    rw [card_eq_one]; exact ⟨⟨0, by omega⟩, by ext a; simp [Fin.ext_iff]⟩
  have hc1 : (univ.filter (fun a : Fin (4 * k) => ¬ (a.val = 0))).card = 4 * k - 1 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (4 * k))))
      (fun a : Fin (4 * k) => a.val = 0)
    rw [hc0, card_univ, Fintype.card_fin] at this
    omega
  have hprod : ∏ x, (A x).card = (4 * k - 1) ^ ((univ.erase e).filter (fun x => x ∈ W)).card *
      (4 * k) ^ ((univ.erase e).filter (fun x => ¬ (x ∈ W))).card := by
    rw [← mul_prod_erase univ (fun x => (A x).card) (mem_univ e)]
    have hAe : (A e).card = 1 := by simp only [A, if_pos rfl]; exact hc0
    rw [hAe, one_mul, prod_congr rfl (g := fun x => if x ∈ W then 4 * k - 1 else 4 * k)]
    · rw [prod_ite, prod_const, prod_const]
    · intro x hx
      have hxe : x ≠ e := ne_of_mem_erase hx
      simp only [A, if_neg hxe]
      by_cases hxW : x ∈ W
      · rw [if_pos hxW, if_pos hxW, hc1]
      · rw [if_neg hxW, if_neg hxW, card_univ, Fintype.card_fin]
  set w1 := ((univ.erase e).filter (fun x => x ∈ W)).card with hw1def
  set w2 := ((univ.erase e).filter (fun x => ¬ (x ∈ W))).card with hw2def
  have hw12 : w1 + w2 + 1 = n * n := by
    rw [hw1def, hw2def, card_filter_add_card_filter_not, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_prod, Fintype.card_fin]
    have : 0 < n := Fin.pos e.1
    have : 0 < n * n := Nat.mul_pos this this
    omega
  have hw1 : w1 ≤ 3 * k :=
    (card_le_card (fun x hx => (mem_filter.1 hx).2 : _ ⊆ W)).trans hWc
  have hb := bern k w1 hk hw1
  rw [hprod] at hcard
  have hcardR : ((((4 * k - 1) ^ w1 * (4 * k) ^ w2 : ℕ)) : ℝ) ≤
      ((univ.filter (fun c : Fin n × Fin n → Fin (4 * k) =>
        e ∈ sel U c ∧ ∀ l, g l ≠ e → g l ∉ sel U c)).card : ℝ) := by exact_mod_cast hcard
  have hcast : (((4 * k - 1 : ℕ)) : ℝ) = ((4 * k : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hpos : (0:ℝ) ≤ ((4 * k : ℕ) : ℝ) := by positivity
  calc ((4 * k : ℕ) : ℝ) ^ (n * n)
      = ((4 * k : ℕ) : ℝ) ^ w1 * ((4 * k : ℕ) : ℝ) ^ w2 * ((4 * k : ℕ) : ℝ) := by
        rw [← hw12, pow_succ, pow_add]
    _ ≤ 4 * (((4 * k : ℕ) : ℝ) - 1) ^ w1 * ((4 * k : ℕ) : ℝ) ^ w2 * ((4 * k : ℕ) : ℝ) := by
        gcongr
    _ = 16 * k * ((((4 * k - 1) ^ w1 * (4 * k) ^ w2 : ℕ)) : ℝ) := by
        simp only [Nat.cast_mul, Nat.cast_pow, hcast, Nat.cast_ofNat]; ring
    _ ≤ _ := by gcongr

theorem ineq (n k L : ℕ) (hk : 0 < k) (hn : n < 2 ^ L) :
    ((n * n : ℕ) : ℝ) ^ (k + 1) * (1 - 1 / (16 * (k:ℝ))) ^ (32 * k * (k + 1) * L) < 1 := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hx : (0:ℝ) ≤ 1 - 1 / (16 * k) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have h1 : (1 - 1 / (16 * (k:ℝ))) ≤ Real.exp (-(1 / (16 * k))) := by
    have := Real.add_one_le_exp (-(1 / (16 * (k:ℝ)))); linarith
  have h2 : (1 - 1 / (16 * (k:ℝ))) ^ (32 * k * (k + 1) * L) ≤
      Real.exp (-(2 * (((k + 1) * L : ℕ) : ℝ))) := by
    calc _ ≤ (Real.exp (-(1 / (16 * k)))) ^ (32 * k * (k + 1) * L) := pow_le_pow_left₀ hx h1 _
      _ = Real.exp (((32 * k * (k + 1) * L : ℕ) : ℝ) * (-(1 / (16 * k)))) :=
          (Real.exp_nat_mul _ _).symm
      _ = _ := by congr 1; push_cast; field_simp; ring
  have h3 : ((n * n : ℕ) : ℝ) ^ (k + 1) < Real.exp (2 * (((k + 1) * L : ℕ) : ℝ)) := by
    have hnn : n * n < 4 ^ L := by
      calc n * n < 2 ^ L * 2 ^ L := Nat.mul_lt_mul'' hn hn
        _ = 4 ^ L := by rw [← mul_pow]; norm_num
    have h5 : (n * n) ^ (k + 1) < (4 ^ L) ^ (k + 1) := Nat.pow_lt_pow_left hnn (by omega)
    have h4 : (4:ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 1
      have h22 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h22]; nlinarith
    calc ((n * n : ℕ) : ℝ) ^ (k + 1) < (((4 ^ L) ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast h5
      _ = (4:ℝ) ^ ((k + 1) * L) := by push_cast; rw [← pow_mul, mul_comm]
      _ ≤ (Real.exp 2) ^ ((k + 1) * L) := pow_le_pow_left₀ (by norm_num) h4 _
      _ = Real.exp (2 * (((k + 1) * L : ℕ) : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  calc _ ≤ ((n * n : ℕ) : ℝ) ^ (k + 1) * Real.exp (-(2 * (((k + 1) * L : ℕ) : ℝ))) := by
        gcongr
    _ < Real.exp (2 * (((k + 1) * L : ℕ) : ℝ)) * Real.exp (-(2 * (((k + 1) * L : ℕ) : ℝ))) := by
        exact mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp

theorem design (n k L : ℕ) (hk : 0 < k) (hn : n < 2 ^ L) (U : Finset (Fin n × Fin n))
    (hrow : ∀ i, ∀ s ⊆ U, (∀ u ∈ s, u.1 = i) → s.card ≤ k)
    (hcol : ∀ j, ∀ s ⊆ U, (∀ u ∈ s, u.2 = j) → s.card ≤ k) :
    ∃ ω : Fin (32 * k * (k + 1) * L) → (Fin n × Fin n → Fin (4 * k)),
      ∀ e ∈ U, ∀ g : Fin k → Fin n × Fin n,
        ∃ q, e ∈ sel U (ω q) ∧ ∀ l, g l ≠ e → g l ∉ sel U (ω q) := by
  set m := 32 * k * (k + 1) * L with hm
  set M := (4 * k) ^ (n * n) with hM
  let good : (Fin n × Fin n) × (Fin k → Fin n × Fin n) → Finset (Fin n × Fin n → Fin (4 * k)) :=
    fun p => univ.filter (fun c => p.1 ∈ sel U c ∧ ∀ l, p.2 l ≠ p.1 → p.2 l ∉ sel U c)
  let Bad : (Fin n × Fin n) × (Fin k → Fin n × Fin n) →
      Finset (Fin m → Fin n × Fin n → Fin (4 * k)) :=
    fun p => Fintype.piFinset (fun _ => (good p)ᶜ)
  let I := U ×ˢ (univ : Finset (Fin k → Fin n × Fin n))
  have hF : Fintype.card (Fin n × Fin n → Fin (4 * k)) = M := by
    rw [hM, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hρ : (0:ℝ) ≤ 1 - 1 / (16 * k) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hBad : ∀ p ∈ I, ((Bad p).card : ℝ) ≤ ((M:ℝ) * (1 - 1 / (16 * k))) ^ m := by
    intro p hp
    have he : p.1 ∈ U := (mem_product.1 hp).1
    have h1 := one_color hk U hrow hcol p.1 he p.2
    have hG : (good p).card ≤ M := by rw [← hF]; exact card_le_univ _
    have h2 : (Bad p).card = (M - (good p).card) ^ m := by
      simp only [Bad, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_compl,
        hF]
    rw [h2, Nat.cast_pow, Nat.cast_sub hG]
    apply pow_le_pow_left₀
    · have : ((good p).card : ℝ) ≤ M := by exact_mod_cast hG
      linarith
    · have h3 : ((M : ℕ) : ℝ) ≤ 16 * k * ((good p).card : ℝ) := by
        rw [hM]; push_cast; exact_mod_cast h1
      have h16 : (0:ℝ) < 16 * k := by positivity
      have : (M:ℝ) / (16 * k) ≤ (good p).card := by rw [div_le_iff₀ h16]; linarith
      have : (M:ℝ) * (1 - 1 / (16 * k)) = M - M / (16 * k) := by ring
      linarith
  have hI : (I.card : ℝ) ≤ ((n * n : ℕ) : ℝ) ^ (k + 1) := by
    have : I.card ≤ (n * n) ^ (k + 1) := by
      simp only [I, card_product, card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin]
      rw [pow_succ']
      apply Nat.mul_le_mul_right
      calc U.card ≤ (univ : Finset (Fin n × Fin n)).card := card_le_univ _
        _ = n * n := by simp
    exact_mod_cast this
  have hineq := ineq n k L hk hn
  have hMpos : (0:ℝ) < M := by rw [hM]; push_cast; positivity
  have key : (I.biUnion Bad).card < (univ : Finset (Fin m → Fin n × Fin n → Fin (4 * k))).card := by
    have h1 := card_biUnion_le (s := I) (t := Bad)
    have h3 : ((univ : Finset (Fin m → Fin n × Fin n → Fin (4 * k))).card : ℝ) = (M:ℝ) ^ m := by
      rw [card_univ, Fintype.card_fun, hF, Fintype.card_fin]; push_cast; rfl
    have : ((I.biUnion Bad).card : ℝ) <
        ((univ : Finset (Fin m → Fin n × Fin n → Fin (4 * k))).card : ℝ) := by
      calc ((I.biUnion Bad).card : ℝ) ≤ ∑ p ∈ I, ((Bad p).card : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ p ∈ I, ((M:ℝ) * (1 - 1 / (16 * k))) ^ m := sum_le_sum hBad
        _ = I.card * ((M:ℝ) * (1 - 1 / (16 * k))) ^ m := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((n * n : ℕ) : ℝ) ^ (k + 1) * ((M:ℝ) * (1 - 1 / (16 * k))) ^ m := by gcongr
        _ = (((n * n : ℕ) : ℝ) ^ (k + 1) * (1 - 1 / (16 * k)) ^ m) * (M:ℝ) ^ m := by
            rw [mul_pow]; ring
        _ < 1 * (M:ℝ) ^ m := mul_lt_mul_of_pos_right hineq (pow_pos hMpos m)
        _ = _ := by rw [one_mul, h3]
    exact_mod_cast this
  obtain ⟨ω, -, hω⟩ := exists_mem_notMem_of_card_lt_card key
  refine ⟨ω, fun e he g => ?_⟩
  by_contra hcon
  push_neg at hcon
  apply hω
  refine mem_biUnion.2 ⟨(e, g), mem_product.2 ⟨he, mem_univ _⟩, ?_⟩
  rw [Fintype.mem_piFinset]
  intro q
  rw [mem_compl, mem_filter]
  rintro ⟨-, h1, h2⟩
  obtain ⟨l, hl1, hl2⟩ := hcon q h1
  exact h2 l hl1 hl2

def pad {n : ℕ} (T : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  T ∪ univ.filter (fun u => (∀ v ∈ T, v.1 ≠ u.1) ∧ ∀ v ∈ T, v.2 ≠ u.2)

theorem free_card {n : ℕ} (T : Finset (Fin n × Fin n)) (f : Fin n × Fin n → Fin n)
    (hinj : Set.InjOn f (T : Set (Fin n × Fin n))) :
    (univ.filter (fun i : Fin n => ∀ v ∈ T, f v ≠ i)).card + T.card = n := by
  rw [← card_image_of_injOn hinj]
  have : univ.filter (fun i : Fin n => ∀ v ∈ T, f v ≠ i) = univ \ T.image f := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists, not_and, ne_eq]
  rw [this, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]

theorem free_rows {n k : ℕ} (T : Finset (Fin n × Fin n)) (c : Prop) (hn : 2 * k + 2 ≤ n)
    (hT : ∀ v ∈ T, (v.1.val < n / 2 ↔ c)) :
    k + 1 ≤ (univ.filter (fun i : Fin n => ∀ v ∈ T, v.1 ≠ i)).card := by
  have key : ∀ a : ℕ, a + k + 1 ≤ n → (∀ v ∈ T, ∀ l < k + 1, v.1.val ≠ a + l) →
      k + 1 ≤ (univ.filter (fun i : Fin n => ∀ v ∈ T, v.1 ≠ i)).card := by
    intro a ha hfree
    have := card_le_card_of_injOn (s := (univ : Finset (Fin (k + 1))))
      (t := univ.filter (fun i : Fin n => ∀ v ∈ T, v.1 ≠ i))
      (fun l => (⟨a + l.val, by omega⟩ : Fin n)) ?_ ?_
    · simpa using this
    · intro l _
      refine mem_filter.2 ⟨mem_univ _, fun v hv h => hfree v hv l.val l.isLt ?_⟩
      rw [h]
    · intro l1 _ l2 _ h
      simp only [Fin.mk.injEq] at h
      exact Fin.ext (by omega)
  by_cases hc : c
  · apply key (n / 2) (by omega)
    intro v hv l hl h
    have := (hT v hv).2 hc
    omega
  · apply key 0 (by omega)
    intro v hv l hl h
    have : ¬ (v.1.val < n / 2) := fun h' => hc ((hT v hv).1 h')
    omega

theorem pm_pad {n k : ℕ} (T X : Finset (Fin n × Fin n))
    (hT1 : ∀ v ∈ T, ∀ w ∈ T, v.1 = w.1 → v = w) (hT2 : ∀ v ∈ T, ∀ w ∈ T, v.2 = w.2 → v = w)
    (hX : X.card ≤ k) (hfree : k + 1 ≤ (univ.filter (fun i : Fin n => ∀ v ∈ T, v.1 ≠ i)).card) :
    (∃ q : Equiv.Perm (Fin n), ∀ i, (i, q i) ∈ pad T \ X) ↔ ∀ x ∈ X, x ∉ T := by
  constructor
  · rintro ⟨q, hq⟩ x hxX hxT
    have h := hq x.1
    rw [mem_sdiff, pad, mem_union, mem_filter] at h
    obtain ⟨h1 | ⟨-, h2, -⟩, h3⟩ := h
    · have := hT1 _ h1 x hxT rfl
      rw [this] at h3; exact h3 hxX
    · exact h2 x hxT rfl
  · intro hXT
    let N : Fin n → Finset (Fin n) := fun i => ((pad T \ X).filter (fun u => u.1 = i)).image Prod.snd
    have hN : ∀ i j, (i, j) ∈ pad T \ X → j ∈ N i := by
      intro i j h
      exact mem_image.2 ⟨(i, j), mem_filter.2 ⟨h, rfl⟩, rfl⟩
    have hN' : ∀ i j, j ∈ N i → (i, j) ∈ pad T \ X := by
      intro i j h
      obtain ⟨u, hu, hu2⟩ := mem_image.1 h
      rw [mem_filter] at hu
      have : (i, j) = u := Prod.ext hu.2.symm hu2.symm
      rw [this]; exact hu.1
    suffices hH : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion N).card by
      obtain ⟨p, hp⟩ := hall_perm N hH
      exact ⟨p, fun i => hN' i (p i) (hp i)⟩
    intro s
    have hinj1 : Set.InjOn Prod.fst (T : Set (Fin n × Fin n)) :=
      fun v hv w hw h => hT1 v (mem_coe.1 hv) w (mem_coe.1 hw) h
    have hinj2 : Set.InjOn Prod.snd (T : Set (Fin n × Fin n)) :=
      fun v hv w hw h => hT2 v (mem_coe.1 hv) w (mem_coe.1 hw) h
    have hfr : (univ.filter (fun i : Fin n => ∀ v ∈ T, v.1 ≠ i)).card + T.card = n :=
      free_card T Prod.fst hinj1
    have hfc : (univ.filter (fun i : Fin n => ∀ v ∈ T, v.2 ≠ i)).card + T.card = n :=
      free_card T Prod.snd hinj2
    set freeR := univ.filter (fun i : Fin n => ∀ v ∈ T, v.1 ≠ i) with hfreeR
    set freeC := univ.filter (fun i : Fin n => ∀ v ∈ T, v.2 ≠ i) with hfreeC
    set s2 := s.filter (fun i => ¬ ∃ v ∈ T, v.1 = i) with hs2
    set C1 := (T.filter (fun v => v.1 ∈ s)).image Prod.snd with hC1
    set Z := freeC.filter (fun j => ∀ i ∈ s2, (i, j) ∈ X) with hZ
    have hs : (s.filter (fun i => ∃ v ∈ T, v.1 = i)).card + s2.card = s.card :=
      card_filter_add_card_filter_not _
    have ha : (s.filter (fun i => ∃ v ∈ T, v.1 = i)).card ≤ C1.card := by
      have e1 : s.filter (fun i => ∃ v ∈ T, v.1 = i) ⊆ (T.filter (fun v => v.1 ∈ s)).image Prod.fst := by
        intro i hi
        obtain ⟨his, v, hv, hvi⟩ := mem_filter.1 hi
        exact mem_image.2 ⟨v, mem_filter.2 ⟨hv, hvi ▸ his⟩, hvi⟩
      have e2 : C1.card = (T.filter (fun v => v.1 ∈ s)).card :=
        card_image_of_injOn (fun v hv w hw h =>
          hT2 v (mem_filter.1 (mem_coe.1 hv)).1 w (mem_filter.1 (mem_coe.1 hw)).1 h)
      rw [e2]; exact (card_le_card e1).trans card_image_le
    have hb : C1 ⊆ s.biUnion N := by
      intro j hj
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
      obtain ⟨hvT, hvs⟩ := mem_filter.1 hv
      refine mem_biUnion.2 ⟨v.1, hvs, hN _ _ ?_⟩
      rw [mem_sdiff]
      exact ⟨mem_union.2 (Or.inl hvT), fun hvX => hXT v hvX hvT⟩
    have hc : freeC \ Z ⊆ s.biUnion N := by
      intro j hj
      obtain ⟨hjC, hjZ⟩ := mem_sdiff.1 hj
      have hjC' := (mem_filter.1 hjC).2
      have : ∃ i ∈ s2, (i, j) ∉ X := by
        by_contra hcon
        push_neg at hcon
        exact hjZ (mem_filter.2 ⟨hjC, hcon⟩)
      obtain ⟨i, hi2, hiX⟩ := this
      obtain ⟨his, hiT⟩ := mem_filter.1 hi2
      refine mem_biUnion.2 ⟨i, his, hN _ _ ?_⟩
      rw [mem_sdiff, pad, mem_union, mem_filter]
      exact ⟨Or.inr ⟨mem_univ _, fun v hv h => hiT ⟨v, hv, h⟩, hjC'⟩, hiX⟩
    have hd : Disjoint C1 (freeC \ Z) := by
      rw [disjoint_left]
      intro j hj1 hj2
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hj1
      exact (mem_filter.1 (mem_sdiff.1 hj2).1).2 v (mem_filter.1 hv).1 rfl
    have hZc : (freeC \ Z).card + Z.card = freeC.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have hsZ : s2.card * Z.card ≤ k := by
      have : s2 ×ˢ Z ⊆ X := by
        intro p hp
        obtain ⟨h1, h2⟩ := mem_product.1 hp
        exact (mem_filter.1 h2).2 p.1 h1
      rw [← card_product]; exact (card_le_card this).trans hX
    have hs2R : s2.card ≤ freeR.card := card_le_card (by
      intro i hi
      obtain ⟨-, hiT⟩ := mem_filter.1 hi
      exact mem_filter.2 ⟨mem_univ _, fun v hv h => hiT ⟨v, hv, h⟩⟩)
    have hZC : Z.card ≤ freeC.card := card_le_card (filter_subset _ _)
    have hunion := card_le_card (union_subset hb hc)
    rw [card_union_of_disjoint hd] at hunion
    have hRC : freeR.card = freeC.card := by omega
    have hmain : s2.card + Z.card ≤ freeC.card := by
      rcases Nat.eq_zero_or_pos s2.card with h0 | h0
      · omega
      rcases Nat.eq_zero_or_pos Z.card with h1 | h1
      · omega
      have : s2.card + Z.card ≤ s2.card * Z.card + 1 := by nlinarith
      omega
    omega

theorem pm_pad' {n k : ℕ} (T X B : Finset (Fin n × Fin n))
    (hB : ∀ u, u ∈ B ↔ u ∈ pad T ∧ u ∉ X)
    (hT1 : ∀ v ∈ T, ∀ w ∈ T, v.1 = w.1 → v = w) (hT2 : ∀ v ∈ T, ∀ w ∈ T, v.2 = w.2 → v = w)
    (hX : X.card ≤ k) (hfree : k + 1 ≤ (univ.filter (fun i : Fin n => ∀ v ∈ T, v.1 ≠ i)).card) :
    (¬ ∃ q : Equiv.Perm (Fin n), ∀ i, (i, q i) ∈ B) ↔ ∃ x ∈ X, x ∈ T := by
  have e : (∃ q : Equiv.Perm (Fin n), ∀ i, (i, q i) ∈ B) ↔
      ∃ q : Equiv.Perm (Fin n), ∀ i, (i, q i) ∈ pad T \ X :=
    exists_congr (fun q => forall_congr' (fun i => by rw [hB, mem_sdiff]))
  rw [e, pm_pad T X hT1 hT2 hX hfree]
  constructor
  · intro h1; by_contra h2; push_neg at h2; exact h1 h2
  · rintro ⟨x, hx, hxT⟩ h1; exact h1 x hx hxT

theorem mem_sdiff' {α : Type} {d : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ s \ t ↔ a ∈ s ∧ a ∉ t := Finset.mem_sdiff

theorem decomp' {n r : ℕ} (D : Finset (Fin n × Fin n))
    (hreg : ∀ i : Fin n,
      (∀ s : Finset (Fin n × Fin n), (∀ u, u ∈ s ↔ u ∈ D ∧ u.1 = i) → s.card = r) ∧
      (∀ s : Finset (Fin n × Fin n), (∀ u, u ∈ s ↔ u ∈ D ∧ u.2 = i) → s.card = r)) :
    ∃ P : Fin r → Equiv.Perm (Fin n), (∀ t i, (i, P t i) ∈ D) ∧
      (∀ t s i, P t i = P s i → t = s) ∧ ∀ u ∈ D, ∃ t, P t u.1 = u.2 :=
  decomp r D (fun i => ⟨(hreg i).1 _ (fun _ => mem_filter), (hreg i).2 _ (fun _ => mem_filter)⟩)

end PEqualNP.Outside.L_pcx_534

open PEqualNP.Outside.L_pcx_534 Finset

theorem PEqualNP.Outside.L_pcx_534 : (letI : ∀ a : Prop, Decidable a := Classical.propDecidable
∀ (n r k : Nat) (D : Finset (Fin n × Fin n)),
  0 < r → 0 < k → 2*k+2 ≤ n →
  (∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
                (D.filter (fun u => u.2 = i)).card = r) →
  let E := Fin n × Fin n
  let pm := fun A : Finset E => ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A
  let b := 64*k*(k+1)*(Nat.log2 n + 1)
  ∃ (first : Fin r → Finset E) (second : (Fin r → Bool) → Fin b → Finset E)
    (decode : (Fin r → Bool) → (Fin b → Bool) → Finset E),
    ∀ X ⊆ D, X.card ≤ k →
      let y := fun i : Fin r => decide (pm (first i \ X))
      let z := fun i : Fin b => decide (pm (second y i \ X))
      decode y z = X) := by
  intro n r k D hr hk hn hreg E pm b
  obtain ⟨P, hP1, hP2, hP3⟩ := decomp' (r := r) D (fun i => ⟨fun s hs => by
      rw [show s = D.filter (fun u => u.1 = i) from Finset.ext (fun u => by rw [hs, mem_filter])]
      convert (hreg i).1, fun s hs => by
      rw [show s = D.filter (fun u => u.2 = i) from Finset.ext (fun u => by rw [hs, mem_filter])]
      convert (hreg i).2⟩)
  obtain ⟨m, hm⟩ : ∃ m, m = 32 * k * (k + 1) * (Nat.log2 n + 1) := ⟨_, rfl⟩
  have hbm : b = 2 * m := by
    rw [hm]; show 64 * k * (k + 1) * (Nat.log2 n + 1) = _; ring
  let F : (Fin r → Bool) → Finset (Fin r) := fun y => univ.filter (fun t => y t = false)
  let U : (Fin r → Bool) → Finset (Fin n × Fin n) :=
    fun y => D.filter (fun u => ∃ t, y t = false ∧ P t u.1 = u.2)
  have hdes : ∀ y : Fin r → Bool, ∃ ω : Fin (32 * k * (k + 1) * (Nat.log2 n + 1)) →
      (Fin n × Fin n → Fin (4 * k)),
      (F y).card ≤ k → ∀ e ∈ U y, ∀ g : Fin k → Fin n × Fin n,
        ∃ q, e ∈ sel (U y) (ω q) ∧ ∀ l, g l ≠ e → g l ∉ sel (U y) (ω q) := by
    intro y
    by_cases hF : (F y).card ≤ k
    · have hrowU : ∀ i, ∀ s ⊆ U y, (∀ u ∈ s, u.1 = i) → s.card ≤ k := by
        intro i s hs hsi
        calc s.card ≤ ((F y).image (fun t => (i, P t i))).card := by
              apply card_le_card
              intro u hu
              obtain ⟨-, t, ht, htu⟩ := mem_filter.1 (hs hu)
              refine mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩,
                Prod.ext (hsi u hu).symm ?_⟩
              show P t i = u.2
              rw [← hsi u hu, htu]
          _ ≤ (F y).card := card_image_le
          _ ≤ k := hF
      have hcolU : ∀ j, ∀ s ⊆ U y, (∀ u ∈ s, u.2 = j) → s.card ≤ k := by
        intro j s hs hsj
        calc s.card ≤ ((F y).image (fun t => ((P t).symm j, j))).card := by
              apply card_le_card
              intro u hu
              obtain ⟨-, t, ht, htu⟩ := mem_filter.1 (hs hu)
              refine mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩,
                Prod.ext ?_ (hsj u hu).symm⟩
              show (P t).symm j = u.1
              rw [← hsj u hu, ← htu, Equiv.symm_apply_apply]
          _ ≤ (F y).card := card_image_le
          _ ≤ k := hF
      obtain ⟨ω, hω⟩ := design n k (Nat.log2 n + 1) hk Nat.lt_log2_self (U y) hrowU hcolU
      exact ⟨ω, fun _ => hω⟩
    · exact ⟨fun _ _ => ⟨0, by omega⟩, fun h => absurd h hF⟩
  choose ω hω using hdes
  let pool : (Fin r → Bool) → ℕ → Finset (Fin n × Fin n) := fun y q =>
    if h : q < 32 * k * (k + 1) * (Nat.log2 n + 1) then sel (U y) (ω y ⟨q, h⟩) else ∅
  let T : (Fin r → Bool) → Fin b → Finset (Fin n × Fin n) := fun y j =>
    (pool y (j.val / 2)).filter (fun u => (u.1.val < n / 2 ↔ j.val % 2 = 0))
  refine ⟨fun t => univ.image (fun i => (i, P t i)), fun y j => pad (T y j),
    fun y z => (U y).filter (fun e => ∀ j, e ∈ T y j → z j = false), ?_⟩
  intro X hXD hXk y z
  have hy : ∀ t, y t = false ↔ ∃ x ∈ X, P t x.1 = x.2 := by
    intro t
    simp only [y, pm, decide_eq_false_iff_not]
    exact pm_graph' (P t) X _ (fun u => mem_sdiff')
  have hXU : X ⊆ U y := by
    intro x hx
    obtain ⟨t, ht⟩ := hP3 x (hXD hx)
    exact mem_filter.2 ⟨hXD hx, t, (hy t).2 ⟨x, hx, ht⟩, ht⟩
  have hFk : (F y).card ≤ k := by
    haveI : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    have : ∀ t ∈ F y, ∃ x ∈ X, P t x.1 = x.2 := fun t ht => (hy t).1 (mem_filter.1 ht).2
    choose! f hf using this
    calc (F y).card ≤ X.card := card_le_card_of_injOn f (fun t ht => (hf t ht).1)
          (fun t1 ht1 t2 ht2 h => hP2 t1 t2 (f t1).1 (by
            rw [(hf t1 ht1).2, h, (hf t2 ht2).2]))
      _ ≤ k := hXk
  have hTsel : ∀ j, ∀ u ∈ T y j, ∃ q, u ∈ sel (U y) (ω y q) ∧ q.val = j.val / 2 := by
    intro j u hu
    have h1 : u ∈ pool y (j.val / 2) := (mem_filter.1 hu).1
    simp only [pool] at h1
    split_ifs at h1 with h
    · exact ⟨⟨_, h⟩, h1, rfl⟩
    · simp at h1
  have hz : ∀ j, z j = false ↔ ∃ x ∈ X, x ∈ T y j := by
    intro j
    simp only [z, pm, decide_eq_false_iff_not]
    refine pm_pad' (k := k) (T y j) X _ (fun u => mem_sdiff') ?_ ?_ hXk ?_
    · intro v hv w hw h
      obtain ⟨q1, h1, e1⟩ := hTsel j v hv
      obtain ⟨q2, h2, e2⟩ := hTsel j w hw
      have : q1 = q2 := Fin.ext (by rw [e1, e2])
      subst this
      exact sel_row h1 h2 h
    · intro v hv w hw h
      obtain ⟨q1, h1, e1⟩ := hTsel j v hv
      obtain ⟨q2, h2, e2⟩ := hTsel j w hw
      have : q1 = q2 := Fin.ext (by rw [e1, e2])
      subst this
      exact sel_col h1 h2 h
    · exact free_rows (T y j) (j.val % 2 = 0) hn (fun v hv => (mem_filter.1 hv).2)
  show (U y).filter (fun e => ∀ j, e ∈ T y j → z j = false) = X
  ext e
  rw [mem_filter]
  constructor
  · rintro ⟨heU, hall⟩
    by_contra heX
    let g : Fin k → Fin n × Fin n := fun l =>
      if h : l.val < X.card then (X.equivFin.symm ⟨l.val, h⟩ : Fin n × Fin n) else e
    have hg : ∀ x ∈ X, ∃ l, g l = x := by
      intro x hx
      refine ⟨⟨(X.equivFin ⟨x, hx⟩).val, by have := (X.equivFin ⟨x, hx⟩).isLt; omega⟩, ?_⟩
      simp only [g, dif_pos (X.equivFin ⟨x, hx⟩).isLt]
      simp
    obtain ⟨q, hq1, hq2⟩ := hω y hFk e heU g
    obtain ⟨c, hc1, hc2⟩ : ∃ c : ℕ, c ≤ 1 ∧ (e.1.val < n / 2 ↔ (2 * q.val + c) % 2 = 0) := by
      by_cases h : e.1.val < n / 2
      · exact ⟨0, by omega, iff_of_true h (by omega)⟩
      · exact ⟨1, le_refl _, iff_of_false h (by omega)⟩
    have hj : 2 * q.val + c < b := by
      have hq : q.val < m := by rw [hm]; exact q.isLt
      rw [hbm]; omega
    have h2 : (2 * q.val + c) / 2 = q.val := by omega
    have heT : e ∈ T y ⟨2 * q.val + c, hj⟩ := by
      show e ∈ (pool y ((2 * q.val + c) / 2)).filter
        (fun u => (u.1.val < n / 2 ↔ (2 * q.val + c) % 2 = 0))
      rw [mem_filter, h2]
      refine ⟨?_, hc2⟩
      show e ∈ (if h : q.val < 32 * k * (k + 1) * (Nat.log2 n + 1) then
        sel (U y) (ω y ⟨q.val, h⟩) else ∅)
      rw [dif_pos q.isLt]
      exact hq1
    have hzj := hall _ heT
    obtain ⟨x, hx, hxT⟩ := (hz _).1 hzj
    obtain ⟨l, rfl⟩ := hg x hx
    have hne : g l ≠ e := fun h => heX (h ▸ hx)
    obtain ⟨q', hq', e'⟩ := hTsel _ _ hxT
    have : q' = q := Fin.ext (by rw [e']; exact h2)
    subst this
    exact hq2 l hne hq'
  · intro heX
    exact ⟨hXU heX, fun j hj => (hz j).2 ⟨e, heX, hj⟩⟩
