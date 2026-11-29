import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.L_lib_2350_aux

def step3 (a c : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = c.val then 1 else -1

def hx3 (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, step3 (f (x + i) y) (f (x + i + 1) y)

def vy3 (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, step3 (f x (y + i)) (f x (y + i + 1))

def around3 (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  hx3 l f x y + vy3 l f (x + l) y - hx3 l f x (y + l) - vy3 l f x y

def cellAround (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  step3 (f x y) (f (x + 1) y) + step3 (f (x + 1) y) (f (x + 1) (y + 1)) -
  step3 (f x (y + 1)) (f (x + 1) (y + 1)) - step3 (f x y) (f x (y + 1))

lemma step3_le_one (a c : Fin 3) : step3 a c ≤ 1 := by
  unfold step3; split_ifs <;> omega

lemma step3_ge_neg_one (a c : Fin 3) : -1 ≤ step3 a c := by
  unfold step3; split_ifs <;> omega

lemma cellAround_eq_zero (f : ℕ → ℕ → Fin 3) (x y : ℕ)
    (h1 : f x y ≠ f (x + 1) y) (h2 : f (x + 1) y ≠ f (x + 1) (y + 1))
    (h3 : f x (y + 1) ≠ f (x + 1) (y + 1)) (h4 : f x y ≠ f x (y + 1)) :
    cellAround f x y = 0 := by
  unfold cellAround step3
  generalize f x y = a at h1 h4
  generalize f (x + 1) y = b at h1 h2
  generalize f (x + 1) (y + 1) = c at h2 h3
  generalize f x (y + 1) = d at h3 h4
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

lemma sum_cellAround_rect (f : ℕ → ℕ → Fin 3) (x0 y0 lx ly : ℕ) :
    ∑ x ∈ Finset.range lx, ∑ y ∈ Finset.range ly, cellAround f (x0 + x) (y0 + y) =
      (∑ i ∈ Finset.range lx, step3 (f (x0 + i) y0) (f (x0 + i + 1) y0)) +
      (∑ j ∈ Finset.range ly, step3 (f (x0 + lx) (y0 + j)) (f (x0 + lx) (y0 + j + 1))) -
      (∑ i ∈ Finset.range lx, step3 (f (x0 + i) (y0 + ly)) (f (x0 + i + 1) (y0 + ly))) -
      (∑ j ∈ Finset.range ly, step3 (f x0 (y0 + j)) (f x0 (y0 + j + 1))) := by
  have htele_y : ∀ x,
      ∑ y ∈ Finset.range ly,
        (step3 (f (x0 + x) (y0 + y)) (f (x0 + x + 1) (y0 + y)) -
         step3 (f (x0 + x) (y0 + y + 1)) (f (x0 + x + 1) (y0 + y + 1))) =
      step3 (f (x0 + x) y0) (f (x0 + x + 1) y0) -
      step3 (f (x0 + x) (y0 + ly)) (f (x0 + x + 1) (y0 + ly)) := by
    intro x
    induction ly with
    | zero => simp
    | succ ly ih =>
      rw [Finset.sum_range_succ, ih]; ring
  have htele_x : ∀ y,
      ∑ x ∈ Finset.range lx,
        (step3 (f (x0 + x + 1) (y0 + y)) (f (x0 + x + 1) (y0 + y + 1)) -
         step3 (f (x0 + x) (y0 + y)) (f (x0 + x) (y0 + y + 1))) =
      step3 (f (x0 + lx) (y0 + y)) (f (x0 + lx) (y0 + y + 1)) -
      step3 (f x0 (y0 + y)) (f x0 (y0 + y + 1)) := by
    intro y
    induction lx with
    | zero => simp
    | succ lx ih =>
      rw [Finset.sum_range_succ, ih]; ring
  have hsplit : ∀ x y, cellAround f (x0 + x) (y0 + y) =
      (step3 (f (x0 + x) (y0 + y)) (f (x0 + x + 1) (y0 + y)) -
       step3 (f (x0 + x) (y0 + y + 1)) (f (x0 + x + 1) (y0 + y + 1))) +
      (step3 (f (x0 + x + 1) (y0 + y)) (f (x0 + x + 1) (y0 + y + 1)) -
       step3 (f (x0 + x) (y0 + y)) (f (x0 + x) (y0 + y + 1))) := by
    intro x y; unfold cellAround; ring
  have h1 : ∑ x ∈ Finset.range lx, ∑ y ∈ Finset.range ly, cellAround f (x0 + x) (y0 + y) =
      (∑ x ∈ Finset.range lx, ∑ y ∈ Finset.range ly,
        (step3 (f (x0 + x) (y0 + y)) (f (x0 + x + 1) (y0 + y)) -
         step3 (f (x0 + x) (y0 + y + 1)) (f (x0 + x + 1) (y0 + y + 1)))) +
      (∑ y ∈ Finset.range ly, ∑ x ∈ Finset.range lx,
        (step3 (f (x0 + x + 1) (y0 + y)) (f (x0 + x + 1) (y0 + y + 1)) -
         step3 (f (x0 + x) (y0 + y)) (f (x0 + x) (y0 + y + 1)))) := by
    simp only [hsplit, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [h1]
  simp only [htele_y, htele_x, Finset.sum_sub_distrib]
  ring

lemma sum_cellAround_hole (l : ℕ) (f : ℕ → ℕ → Fin 3) (x0 y0 : ℕ) :
    ∑ x ∈ Finset.range l, ∑ y ∈ Finset.range l, cellAround f (x0 + x) (y0 + y) =
      around3 l f x0 y0 := by
  rw [sum_cellAround_rect]; rfl

lemma fits_zero (s b l : ℕ) (hb : 0 < b) (hl : 2 ≤ l) :
    let p := b + l
    let D := s * p + b
    let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
    ∃ f : ℕ → ℕ → Fin 3,
      (∀ x ≤ D, ∀ y ≤ D, mesh x y →
        (x < D → mesh (x + 1) y → f x y ≠ f (x + 1) y) ∧
        (y < D → mesh x (y + 1) → f x y ≠ f x (y + 1))) ∧
      (∀ x ≤ D, ∀ y ≤ D, x = 0 ∨ x = D ∨ y = 0 ∨ y = D → (f x y).val = (x + y) % 3) ∧
      ∀ i : Fin s × Fin s, around3 l f (i.1.val * p + b) (i.2.val * p + b) = 0 := by
  intro p D mesh
  let f : ℕ → ℕ → Fin 3 := fun x y => ⟨(x + y) % 3, Nat.mod_lt _ (by omega)⟩
  have hstep_x : ∀ x y, step3 (f x y) (f (x + 1) y) = 1 := by
    intro x y; unfold step3; dsimp only [f]; rw [if_pos]; omega
  have hstep_y : ∀ x y, step3 (f x y) (f x (y + 1)) = 1 := by
    intro x y; unfold step3; dsimp only [f]; rw [if_pos]; omega
  refine ⟨f, ?_, fun _ _ _ _ _ => rfl, ?_⟩
  · intro x _ y _ _
    constructor
    · intro _ _ h; have := congrArg Fin.val h; dsimp only [f] at this; omega
    · intro _ _ h; have := congrArg Fin.val h; dsimp only [f] at this; omega
  · intro i
    unfold around3 hx3 vy3
    simp only [hstep_x, hstep_y]
    ring

lemma fits_sum_zero_and_nw_le (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (w : Fin s × Fin s → ℤ)
    (f : ℕ → ℕ → Fin 3)
    (hleg : ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      (x % (b + l) ≤ b ∨ y % (b + l) ≤ b) →
      (x < s * (b + l) + b → ((x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b) → f x y ≠ f (x + 1) y) ∧
      (y < s * (b + l) + b → (x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b) → f x y ≠ f x (y + 1)))
    (hrim : ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      x = 0 ∨ x = s * (b + l) + b ∨ y = 0 ∨ y = s * (b + l) + b → (f x y).val = (x + y) % 3)
    (hw : ∀ i : Fin s × Fin s, around3 l f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b) = 6 * w i) :
    (∑ i : Fin s × Fin s, w i = 0) ∧
    (∀ (c r : ℕ), c ≤ s → r ≤ s →
      ∑ i ∈ Finset.univ.filter (fun i : Fin s × Fin s => i.1.val < c ∧ r ≤ i.2.val), w i ≤ 0) := by
  let p := b + l
  let D := s * p + b
  have hp : 0 < p := by dsimp only [p]; omega
  have hcell_zero : ∀ x < D, ∀ y < D, (x % p < b ∨ y % p < b) → cellAround f x y = 0 := by
    intro x hx y hy hxy
    have hm : ∀ dx dy, dx ≤ 1 → dy ≤ 1 → (x + dx) % p ≤ b ∨ (y + dy) % p ≤ b := by
      intro dx dy hdx hdy
      rcases hxy with hx' | hy'
      · left
        have : (x + dx) % p = x % p + dx := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show dx < p by dsimp only [p]; omega),
              Nat.mod_eq_of_lt (by dsimp only [p] at hx' ⊢; omega)]
        omega
      · right
        have : (y + dy) % p = y % p + dy := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show dy < p by dsimp only [p]; omega),
              Nat.mod_eq_of_lt (by dsimp only [p] at hy' ⊢; omega)]
        omega
    exact cellAround_eq_zero f x y
      ((hleg x (le_of_lt hx) y (le_of_lt hy) (hm 0 0 (by omega) (by omega))).1 hx (hm 1 0 (by omega) (by omega)))
      ((hleg (x + 1) hx y (le_of_lt hy) (hm 1 0 (by omega) (by omega))).2 hy (hm 1 1 (by omega) (by omega)))
      ((hleg x (le_of_lt hx) (y + 1) hy (hm 0 1 (by omega) (by omega))).1 hx (hm 1 1 (by omega) (by omega)))
      ((hleg x (le_of_lt hx) y (le_of_lt hy) (hm 0 0 (by omega) (by omega))).2 hy (hm 0 1 (by omega) (by omega)))
  have htile_sum : ∀ (cx cy : Fin s),
      ∑ dx ∈ Finset.range p, ∑ dy ∈ Finset.range p, cellAround f (cx.val * p + dx) (cy.val * p + dy) =
        6 * w (cx, cy) := by
    intro cx cy
    have hcxD : cx.val * p + p ≤ D := by
      have : (cx.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p cx.isLt
      dsimp only [D]; linarith
    have hcyD : cy.val * p + p ≤ D := by
      have : (cy.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p cy.isLt
      dsimp only [D]; linarith
    have hdx_split : ∑ dx ∈ Finset.range p, ∑ dy ∈ Finset.range p, cellAround f (cx.val * p + dx) (cy.val * p + dy) =
        (∑ dx ∈ Finset.range b, ∑ dy ∈ Finset.range p, cellAround f (cx.val * p + dx) (cy.val * p + dy)) +
        (∑ dx ∈ Finset.range l, ∑ dy ∈ Finset.range p, cellAround f (cx.val * p + b + dx) (cy.val * p + dy)) := by
      dsimp only [p]; rw [Finset.sum_range_add]
      congr 1; refine Finset.sum_congr rfl fun dx _ => Finset.sum_congr rfl fun dy _ => ?_
      rw [Nat.add_assoc]
    have hpart1 : ∑ dx ∈ Finset.range b, ∑ dy ∈ Finset.range p, cellAround f (cx.val * p + dx) (cy.val * p + dy) = 0 := by
      refine Finset.sum_eq_zero fun dx hdx => Finset.sum_eq_zero fun dy hdy => ?_
      rw [Finset.mem_range] at hdx hdy
      refine hcell_zero _ (by dsimp only [p] at *; omega) _ (by dsimp only [p] at *; omega) (Or.inl ?_)
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]; exact hdx
    have hpart2 : ∀ dx < l,
        ∑ dy ∈ Finset.range p, cellAround f (cx.val * p + b + dx) (cy.val * p + dy) =
        ∑ dy ∈ Finset.range l, cellAround f (cx.val * p + b + dx) (cy.val * p + b + dy) := by
      intro dx hdx
      dsimp only [p]; rw [Finset.sum_range_add]
      have hz : ∑ dy ∈ Finset.range b, cellAround f (cx.val * p + b + dx) (cy.val * p + dy) = 0 := by
        refine Finset.sum_eq_zero fun dy hdy => ?_
        rw [Finset.mem_range] at hdy
        refine hcell_zero _ (by dsimp only [p] at *; omega) _ (by dsimp only [p] at *; omega) (Or.inr ?_)
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]; exact hdy
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun dy _ => ?_
      rw [← Nat.add_assoc]
    rw [hdx_split, hpart1, zero_add]
    have hsum_eq : ∑ dx ∈ Finset.range l, ∑ dy ∈ Finset.range p, cellAround f (cx.val * p + b + dx) (cy.val * p + dy) =
        ∑ dx ∈ Finset.range l, ∑ dy ∈ Finset.range l, cellAround f (cx.val * p + b + dx) (cy.val * p + b + dy) :=
      Finset.sum_congr rfl fun dx hdx => hpart2 dx (Finset.mem_range.mp hdx)
    rw [hsum_eq, sum_cellAround_hole, hw (cx, cy)]
  have hrect_holes : ∀ (c r : ℕ), c ≤ s → r ≤ s →
      ∑ x ∈ Finset.range (c * p), ∑ y ∈ Finset.range (D - r * p), cellAround f (0 + x) (r * p + y) =
        6 * ∑ i ∈ Finset.univ.filter (fun i : Fin s × Fin s => i.1.val < c ∧ r ≤ i.2.val), w i := by
    intro c r hc hr
    have hDy : D - r * p = (s - r) * p + b := by
      have hrp : r * p ≤ s * p := Nat.mul_le_mul_right p hr
      dsimp only [D]; rw [Nat.sub_mul]; omega
    have hstrip_top : ∀ x < c * p,
        ∑ y ∈ Finset.range (D - r * p), cellAround f x (r * p + y) =
        ∑ y ∈ Finset.range ((s - r) * p), cellAround f x (r * p + y) := by
      intro x hx
      rw [hDy, Finset.sum_range_add]
      have hz : ∑ dy ∈ Finset.range b, cellAround f x (r * p + ((s - r) * p + dy)) = 0 := by
        refine Finset.sum_eq_zero fun dy hdy => ?_
        rw [Finset.mem_range] at hdy
        have hy_eq : r * p + ((s - r) * p + dy) = s * p + dy := by
          have : r * p + (s - r) * p = s * p := by rw [← Nat.add_mul, Nat.add_sub_of_le hr]
          omega
        rw [hy_eq]
        have hxD : x < D := by
          have : c * p ≤ s * p := Nat.mul_le_mul_right p hc
          dsimp only [D]; omega
        refine hcell_zero x hxD (s * p + dy) (by dsimp only [D]; omega) (Or.inr ?_)
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]; exact hdy
      rw [hz, add_zero]
    have hstep1 : ∑ x ∈ Finset.range (c * p), ∑ y ∈ Finset.range (D - r * p), cellAround f (0 + x) (r * p + y) =
        ∑ x ∈ Finset.range (c * p), ∑ y ∈ Finset.range ((s - r) * p), cellAround f x (r * p + y) :=
      Finset.sum_congr rfl fun x hx => by simp only [Nat.zero_add]; exact hstrip_top x (Finset.mem_range.mp hx)
    rw [hstep1]
    have hblock : ∀ (m : ℕ) (g : ℕ → ℤ),
        ∑ x ∈ Finset.range (m * p), g x = ∑ q ∈ Finset.range m, ∑ d ∈ Finset.range p, g (q * p + d) := by
      intro m g
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    rw [hblock c]
    have hinner : ∀ q ∈ Finset.range c,
        ∑ d ∈ Finset.range p, ∑ y ∈ Finset.range ((s - r) * p), cellAround f (q * p + d) (r * p + y) =
        ∑ t ∈ Finset.range (s - r),
          ∑ dx ∈ Finset.range p, ∑ dy ∈ Finset.range p, cellAround f (q * p + dx) ((r + t) * p + dy) := by
      intro q _
      have h1 : ∀ d, ∑ y ∈ Finset.range ((s - r) * p), cellAround f (q * p + d) (r * p + y) =
          ∑ t ∈ Finset.range (s - r), ∑ dy ∈ Finset.range p, cellAround f (q * p + d) ((r + t) * p + dy) := by
        intro d
        rw [hblock (s - r)]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun dy _ => ?_
        have : r * p + (t * p + dy) = (r + t) * p + dy := by ring
        rw [this]
      simp only [h1]
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.mul_sum]
    have hbij : ∑ q ∈ Finset.range c, ∑ t ∈ Finset.range (s - r),
        ∑ dx ∈ Finset.range p, ∑ dy ∈ Finset.range p, cellAround f (q * p + dx) ((r + t) * p + dy) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s × Fin s => i.1.val < c ∧ r ≤ i.2.val), 6 * w i := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun qt hqt =>
          (⟨qt.1, by simp at hqt; omega⟩, ⟨r + qt.2, by simp at hqt; omega⟩)) ?_ ?_ ?_ ?_
      · intro qt hqt; simp at hqt ⊢; omega
      · intro a ha b' hb' h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        exact Prod.ext h.1 (by omega)
      · intro i hi; simp at hi
        refine ⟨(i.1.val, i.2.val - r), by simp; omega, ?_⟩
        ext <;> simp <;> omega
      · intro qt hqt; simp at hqt
        exact htile_sum ⟨qt.1, by omega⟩ ⟨r + qt.2, by omega⟩
    exact hbij
  have hrim_step_x : ∀ x < D, step3 (f x D) (f (x + 1) D) = 1 ∧ step3 (f x 0) (f (x + 1) 0) = 1 := by
    intro x hx
    have h1 := hrim x (le_of_lt hx) D le_rfl (Or.inr (Or.inr (Or.inr rfl)))
    have h2 := hrim (x + 1) hx D le_rfl (Or.inr (Or.inr (Or.inr rfl)))
    have h3 := hrim x (le_of_lt hx) 0 (Nat.zero_le _) (Or.inr (Or.inr (Or.inl rfl)))
    have h4 := hrim (x + 1) hx 0 (Nat.zero_le _) (Or.inr (Or.inr (Or.inl rfl)))
    unfold step3
    constructor <;> (rw [if_pos]; omega)
  have hrim_step_y : ∀ y < D, step3 (f 0 y) (f 0 (y + 1)) = 1 ∧ step3 (f D y) (f D (y + 1)) = 1 := by
    intro y hy
    have h1 := hrim 0 (Nat.zero_le _) y (le_of_lt hy) (Or.inl rfl)
    have h2 := hrim 0 (Nat.zero_le _) (y + 1) hy (Or.inl rfl)
    have h3 := hrim D le_rfl y (le_of_lt hy) (Or.inr (Or.inl rfl))
    have h4 := hrim D le_rfl (y + 1) hy (Or.inr (Or.inl rfl))
    unfold step3
    constructor <;> (rw [if_pos]; omega)
  constructor
  ·
    have hfull_eq : ∑ x ∈ Finset.range D, ∑ y ∈ Finset.range D, cellAround f (0 + x) (0 + y) =
        6 * ∑ i : Fin s × Fin s, w i := by
      have hDx : D = s * p + b := rfl
      have hstrip_r : ∑ x ∈ Finset.range D, ∑ y ∈ Finset.range D, cellAround f (0 + x) (0 + y) =
          ∑ x ∈ Finset.range (s * p), ∑ y ∈ Finset.range D, cellAround f (0 + x) (0 + y) := by
        rw [hDx, Finset.sum_range_add]
        have hz : ∑ dx ∈ Finset.range b, ∑ y ∈ Finset.range D, cellAround f (0 + (s * p + dx)) (0 + y) = 0 := by
          refine Finset.sum_eq_zero fun dx hdx => Finset.sum_eq_zero fun y hy => ?_
          rw [Finset.mem_range] at hdx hy
          simp only [Nat.zero_add]
          refine hcell_zero (s * p + dx) (by dsimp only [D]; omega) y hy (Or.inl ?_)
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]; exact hdx
        rw [hz, add_zero]
      rw [hstrip_r]
      have hr0 := hrect_holes s 0 le_rfl (Nat.zero_le s)
      simp only [Nat.zero_mul, Nat.sub_zero] at hr0
      have hfilt : Finset.univ.filter (fun i : Fin s × Fin s => i.1.val < s ∧ 0 ≤ i.2.val) = Finset.univ := by
        ext i; simp [i.1.isLt]
      rw [hfilt] at hr0
      exact hr0
    have htele := sum_cellAround_rect f 0 0 D D
    rw [hfull_eq] at htele
    simp only [Nat.zero_add] at htele
    have s1 : ∑ i ∈ Finset.range D, step3 (f i 0) (f (i + 1) 0) = D := by
      have : ∀ i ∈ Finset.range D, step3 (f i 0) (f (i + 1) 0) = 1 :=
        fun i hi => (hrim_step_x i (Finset.mem_range.mp hi)).2
      rw [Finset.sum_congr rfl this]; simp
    have s2 : ∑ j ∈ Finset.range D, step3 (f D j) (f D (j + 1)) = D := by
      have : ∀ j ∈ Finset.range D, step3 (f D j) (f D (j + 1)) = 1 :=
        fun j hj => (hrim_step_y j (Finset.mem_range.mp hj)).2
      rw [Finset.sum_congr rfl this]; simp
    have s3 : ∑ i ∈ Finset.range D, step3 (f i D) (f (i + 1) D) = D := by
      have : ∀ i ∈ Finset.range D, step3 (f i D) (f (i + 1) D) = 1 :=
        fun i hi => (hrim_step_x i (Finset.mem_range.mp hi)).1
      rw [Finset.sum_congr rfl this]; simp
    have s4 : ∑ j ∈ Finset.range D, step3 (f 0 j) (f 0 (j + 1)) = D := by
      have : ∀ j ∈ Finset.range D, step3 (f 0 j) (f 0 (j + 1)) = 1 :=
        fun j hj => (hrim_step_y j (Finset.mem_range.mp hj)).1
      rw [Finset.sum_congr rfl this]; simp
    rw [s1, s2, s3, s4] at htele
    omega
  ·
    intro c r hc hr
    have hrp_le : r * p ≤ D := by
      have : r * p ≤ s * p := Nat.mul_le_mul_right p hr
      dsimp only [D]; omega
    have hcp_le : c * p ≤ D := by
      have : c * p ≤ s * p := Nat.mul_le_mul_right p hc
      dsimp only [D]; omega
    have hsum := hrect_holes c r hc hr
    have htele := sum_cellAround_rect f 0 (r * p) (c * p) (D - r * p)
    rw [hsum] at htele
    have hy_top : r * p + (D - r * p) = D := Nat.add_sub_of_le hrp_le
    rw [hy_top] at htele
    simp only [Nat.zero_add] at htele
    have s1 : ∑ i ∈ Finset.range (c * p), step3 (f i (r * p)) (f (i + 1) (r * p)) ≤ (c * p : ℕ) := by
      calc ∑ i ∈ Finset.range (c * p), step3 (f i (r * p)) (f (i + 1) (r * p))
          ≤ ∑ _i ∈ Finset.range (c * p), (1 : ℤ) := Finset.sum_le_sum fun _ _ => step3_le_one _ _
        _ = (c * p : ℕ) := by simp
    have s2 : ∑ j ∈ Finset.range (D - r * p), step3 (f (c * p) (r * p + j)) (f (c * p) (r * p + j + 1)) ≤
        (D - r * p : ℕ) := by
      calc ∑ j ∈ Finset.range (D - r * p), step3 (f (c * p) (r * p + j)) (f (c * p) (r * p + j + 1))
          ≤ ∑ _j ∈ Finset.range (D - r * p), (1 : ℤ) := Finset.sum_le_sum fun _ _ => step3_le_one _ _
        _ = (D - r * p : ℕ) := by simp
    have s3 : ∑ i ∈ Finset.range (c * p), step3 (f i D) (f (i + 1) D) = (c * p : ℕ) := by
      have : ∀ i ∈ Finset.range (c * p), step3 (f i D) (f (i + 1) D) = 1 :=
        fun i hi => (hrim_step_x i (lt_of_lt_of_le (Finset.mem_range.mp hi) hcp_le)).1
      rw [Finset.sum_congr rfl this]; simp
    have s4 : ∑ j ∈ Finset.range (D - r * p), step3 (f 0 (r * p + j)) (f 0 (r * p + j + 1)) = (D - r * p : ℕ) := by
      have : ∀ j ∈ Finset.range (D - r * p), step3 (f 0 (r * p + j)) (f 0 (r * p + j + 1)) = 1 := by
        intro j hj; rw [Finset.mem_range] at hj
        exact (hrim_step_y (r * p + j) (by omega)).1
      rw [Finset.sum_congr rfl this]; simp
    omega


lemma fits_dipole (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (u v : Fin s × Fin s) (hux : u.1.val < v.1.val) (hvy : v.2.val < u.2.val) :
    let p := b + l
    let D := s * p + b
    let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
    ∃ f : ℕ → ℕ → Fin 3,
      (∀ x ≤ D, ∀ y ≤ D, mesh x y →
        (x < D → mesh (x + 1) y → f x y ≠ f (x + 1) y) ∧
        (y < D → mesh x (y + 1) → f x y ≠ f x (y + 1))) ∧
      (∀ x ≤ D, ∀ y ≤ D, x = 0 ∨ x = D ∨ y = 0 ∨ y = D → (f x y).val = (x + y) % 3) ∧
      ∀ h : Fin s × Fin s, around3 l f (h.1.val * p + b) (h.2.val * p + b) =
        6 * (if h = u then (-1 : ℤ) else if h = v then 1 else 0) := by
  intro p D mesh
  let x1 := u.1.val * p + b
  let y1 := u.2.val * p + b
  let x2 := v.1.val * p + b
  let y2 := v.2.val * p + b
  have hx1_pos : 0 < x1 := by dsimp only [x1]; omega
  have hy2_pos : 0 < y2 := by dsimp only [y2]; omega
  have hx2l_lt : x2 + l < D := by
    have : (v.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p v.1.isLt
    dsimp only [x2, D, p] at *; linarith
  have hy1l_lt : y1 + l < D := by
    have : (u.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p u.2.isLt
    dsimp only [y1, D, p] at *; linarith
  have hx12 : x1 + p ≤ x2 := by
    have : (u.1.val + 1) * p ≤ v.1.val * p := Nat.mul_le_mul_right p hux
    dsimp only [x1, x2] at *; linarith
  have hy21 : y2 + p ≤ y1 := by
    have : (v.2.val + 1) * p ≤ u.2.val * p := Nat.mul_le_mul_right p hvy
    dsimp only [y1, y2] at *; linarith
  let c : ℕ → ℕ → ℕ := fun x y =>
    if x1 < x ∧ x < x2 + l ∧ y2 < y ∧ y < y1 + l then min 3 (min (x - x1) (y - y2)) else 0
  let f : ℕ → ℕ → Fin 3 := fun x y =>
    ⟨(x + y + c x y) % 3, Nat.mod_lt _ (by omega)⟩
  have hf_val : ∀ x y, (f x y).val = (x + y + c x y) % 3 := fun _ _ => rfl
  have hstep_mod : ∀ (x y x' y' : ℕ), x' + y' = x + y + 1 →
      ((c x' y' : ℤ) - (c x y : ℤ)) % 3 = 0 ∨ ((c x' y' : ℤ) - (c x y : ℤ)) % 3 = 1 →
      f x y ≠ f x' y' ∧ step3 (f x y) (f x' y') = if ((c x' y' : ℤ) - (c x y : ℤ)) % 3 = 0 then 1 else -1 := by
    intro x y x' y' hxy hmod
    have hv1 := hf_val x y
    have hv2 := hf_val x' y'
    rcases hmod with h0 | h1
    · constructor
      · intro heq; have := congrArg Fin.val heq; rw [hv1, hv2] at this; omega
      · rw [if_pos h0]; unfold step3; rw [hv1, hv2]; rw [if_pos]; omega
    · constructor
      · intro heq; have := congrArg Fin.val heq; rw [hv1, hv2] at this; omega
      · rw [if_neg (by omega)]; unfold step3; rw [hv1, hv2]; rw [if_neg]; omega
  have hdx_mod : ∀ x y, mesh x y → mesh (x + 1) y →
      ((c (x + 1) y : ℤ) - (c x y : ℤ)) % 3 = 0 ∨ ((c (x + 1) y : ℤ) - (c x y : ℤ)) % 3 = 1 := by
    intro x y hmx _
    dsimp only [c]
    by_cases hy : y2 < y ∧ y < y1 + l
    · by_cases hx1' : x < x1
      · simp only [show ¬(x1 < x) by omega, show ¬(x1 < x + 1) by omega, false_and, ↓reduceIte]; left; omega
      · by_cases hxe1 : x = x1
        · subst hxe1
          have hlt : x1 + 1 < x2 + l := by dsimp only [p] at *; omega
          simp only [lt_irrefl, false_and, ↓reduceIte, show x1 < x1 + 1 by omega, hlt, hy.1, hy.2, and_self]
          right; omega
        · by_cases hxin : x + 1 < x2 + l
          · simp only [show x1 < x by omega, show x < x2 + l by omega, show x1 < x + 1 by omega, hxin, hy.1, hy.2, and_self, ↓reduceIte]
            omega
          · by_cases hxe2 : x + 1 = x2 + l
            ·
              have hxm : ¬(x % p ≤ b) := by
                have hxeq : x = v.1.val * p + (b + l - 1) := by dsimp only [x2] at *; omega
                rw [hxeq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]
                omega
              have hym : y % p ≤ b := hmx.resolve_left hxm
              have hyge : y2 + l ≤ y := by
                by_contra hlt
                have hylt : y - v.2.val * p < p := by dsimp only [y2, p] at hlt hy ⊢; omega
                have hy' : y = v.2.val * p + (y - v.2.val * p) := by dsimp only [y2] at *; omega
                have hmod : y % p = y - v.2.val * p := by
                  conv_lhs => rw [hy']
                  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hylt]
                dsimp only [y2] at *; omega
              simp only [show x1 < x by omega, show x < x2 + l by omega, show ¬(x + 1 < x2 + l) by omega,
                hy.1, hy.2, and_self, false_and, and_false, ↓reduceIte]
              have hxbig : 3 ≤ x - x1 := by dsimp only [p] at *; omega
              have hybig : 2 ≤ y - y2 := by omega
              by_cases hy3 : 3 ≤ y - y2
              · left; omega
              · right; omega
            · simp only [show ¬(x < x2 + l) by omega, show ¬(x + 1 < x2 + l) by omega, false_and, and_false, ↓reduceIte]; left; omega
    · simp only [hy, and_false, ↓reduceIte]; left; omega
  have hdy_mod : ∀ x y, mesh x y → mesh x (y + 1) →
      ((c x (y + 1) : ℤ) - (c x y : ℤ)) % 3 = 0 ∨ ((c x (y + 1) : ℤ) - (c x y : ℤ)) % 3 = 1 := by
    intro x y hmx _
    dsimp only [c]
    by_cases hx : x1 < x ∧ x < x2 + l
    · by_cases hy2' : y < y2
      · simp only [show ¬(y2 < y) by omega, show ¬(y2 < y + 1) by omega, false_and, and_false, ↓reduceIte]; left; omega
      · by_cases hye2 : y = y2
        · subst hye2
          have hlt : y2 + 1 < y1 + l := by dsimp only [p] at *; omega
          simp only [lt_irrefl, false_and, and_false, ↓reduceIte, show y2 < y2 + 1 by omega, hlt, hx.1, hx.2, and_self]
          right; omega
        · by_cases hyin : y + 1 < y1 + l
          · simp only [show y2 < y by omega, show y < y1 + l by omega, show y2 < y + 1 by omega, hyin, hx.1, hx.2, and_self, ↓reduceIte]
            omega
          · by_cases hye1 : y + 1 = y1 + l
            · have hym : ¬(y % p ≤ b) := by
                have hyeq : y = u.2.val * p + (b + l - 1) := by dsimp only [y1] at *; omega
                rw [hyeq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]
                omega
              have hxm : x % p ≤ b := hmx.resolve_right hym
              have hxge : x1 + l ≤ x := by
                by_contra hlt
                have hxlt : x - u.1.val * p < p := by dsimp only [x1, p] at hlt hx ⊢; omega
                have hx' : x = u.1.val * p + (x - u.1.val * p) := by dsimp only [x1] at *; omega
                have hmod : x % p = x - u.1.val * p := by
                  conv_lhs => rw [hx']
                  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxlt]
                dsimp only [x1] at *; omega
              simp only [show y2 < y by omega, show y < y1 + l by omega, show ¬(y + 1 < y1 + l) by omega,
                hx.1, hx.2, and_self, false_and, and_false, ↓reduceIte]
              have hybig : 3 ≤ y - y2 := by dsimp only [p] at *; omega
              have hxbig : 2 ≤ x - x1 := by omega
              by_cases hx3 : 3 ≤ x - x1
              · left; omega
              · right; omega
            · simp only [show ¬(y < y1 + l) by omega, show ¬(y + 1 < y1 + l) by omega, false_and, and_false, ↓reduceIte]; left; omega
    · have hnot : ¬(x1 < x ∧ x < x2 + l ∧ y2 < y ∧ y < y1 + l) := fun h => hx ⟨h.1, h.2.1⟩
      have hnot' : ¬(x1 < x ∧ x < x2 + l ∧ y2 < y + 1 ∧ y + 1 < y1 + l) := fun h => hx ⟨h.1, h.2.1⟩
      simp only [hnot, hnot', ↓reduceIte]; left; omega
  have hseg_x : ∀ (x0 y0 : ℕ), (∀ i ≤ l, mesh (x0 + i) y0) →
      (∀ i < l, c (x0 + i) y0 ≤ c (x0 + i + 1) y0 ∧ c (x0 + i + 1) y0 ≤ c (x0 + i) y0 + 1) →
      hx3 l f x0 y0 = (l : ℤ) - 2 * ((c (x0 + l) y0 : ℤ) - (c x0 y0 : ℤ)) := by
    intro x0 y0 hm hmono
    have htele : ∀ m ≤ l, ∑ i ∈ Finset.range m, step3 (f (x0 + i) y0) (f (x0 + i + 1) y0) =
        (m : ℤ) - 2 * ((c (x0 + m) y0 : ℤ) - (c x0 y0 : ℤ)) := by
      intro m hml
      induction m with
      | zero => simp
      | succ m ih =>
        have hlt : m < l := Nat.lt_of_succ_le hml
        rw [Finset.sum_range_succ, ih (Nat.le_of_lt hlt)]
        have hmo := hmono m hlt
        have hst := (hstep_mod (x0 + m) y0 (x0 + m + 1) y0 (by omega)
          (hdx_mod _ _ (hm m (le_of_lt hlt)) (hm (m + 1) hml))).2
        have hstep_eq : step3 (f (x0 + m) y0) (f (x0 + m + 1) y0) =
            1 - 2 * ((c (x0 + m + 1) y0 : ℤ) - (c (x0 + m) y0 : ℤ)) := by
          rw [hst]; split_ifs <;> omega
        rw [hstep_eq]; push_cast; ring
    exact htele l le_rfl
  have hseg_y : ∀ (x0 y0 : ℕ), (∀ i ≤ l, mesh x0 (y0 + i)) →
      (∀ i < l, c x0 (y0 + i) ≤ c x0 (y0 + i + 1) ∧ c x0 (y0 + i + 1) ≤ c x0 (y0 + i) + 1) →
      vy3 l f x0 y0 = (l : ℤ) - 2 * ((c x0 (y0 + l) : ℤ) - (c x0 y0 : ℤ)) := by
    intro x0 y0 hm hmono
    have htele : ∀ m ≤ l, ∑ i ∈ Finset.range m, step3 (f x0 (y0 + i)) (f x0 (y0 + i + 1)) =
        (m : ℤ) - 2 * ((c x0 (y0 + m) : ℤ) - (c x0 y0 : ℤ)) := by
      intro m hml
      induction m with
      | zero => simp
      | succ m ih =>
        have hlt : m < l := Nat.lt_of_succ_le hml
        rw [Finset.sum_range_succ, ih (Nat.le_of_lt hlt)]
        have hmo := hmono m hlt
        have hst := (hstep_mod x0 (y0 + m) x0 (y0 + m + 1) (by omega)
          (hdy_mod _ _ (hm m (le_of_lt hlt)) (hm (m + 1) hml))).2
        have hstep_eq : step3 (f x0 (y0 + m)) (f x0 (y0 + m + 1)) =
            1 - 2 * ((c x0 (y0 + m + 1) : ℤ) - (c x0 (y0 + m) : ℤ)) := by
          rw [hst]; split_ifs <;> omega
        rw [hstep_eq]; push_cast; ring
    exact htele l le_rfl
  have hseg_x_const : ∀ (x0 y0 val : ℕ), (∀ i ≤ l, mesh (x0 + i) y0) →
      (∀ i ≤ l, c (x0 + i) y0 = val) → hx3 l f x0 y0 = (l : ℤ) := by
    intro x0 y0 val hm hconst
    rw [hseg_x x0 y0 hm (fun i hi => by
      have h1 := hconst i (le_of_lt hi)
      have h2 := hconst (i + 1) hi
      rw [Nat.add_assoc, h1, h2]; omega)]
    have h0 := hconst 0 (Nat.zero_le l)
    rw [Nat.add_zero] at h0
    rw [h0, hconst l le_rfl]; ring
  have hseg_y_const : ∀ (x0 y0 val : ℕ), (∀ i ≤ l, mesh x0 (y0 + i)) →
      (∀ i ≤ l, c x0 (y0 + i) = val) → vy3 l f x0 y0 = (l : ℤ) := by
    intro x0 y0 val hm hconst
    rw [hseg_y x0 y0 hm (fun i hi => by
      have h1 := hconst i (le_of_lt hi)
      have h2 := hconst (i + 1) hi
      rw [Nat.add_assoc, h1, h2]; omega)]
    have h0 := hconst 0 (Nat.zero_le l)
    rw [Nat.add_zero] at h0
    rw [h0, hconst l le_rfl]; ring
  have hseg_x_drop : ∀ (x0 y0 : ℕ) (val : ℕ), (∀ i ≤ l, mesh (x0 + i) y0) →
      (∀ i < l, c (x0 + i) y0 = val) → c (x0 + l) y0 = 0 → (val = 2 ∨ val = 3) →
      hx3 l f x0 y0 = if val = 3 then (l : ℤ) else (l : ℤ) - 2 := by
    intro x0 y0 val hm hconst hlast hval
    unfold hx3
    have hlast_split : Finset.range l = insert (l - 1) (Finset.range (l - 1)) := by
      ext i; simp [Finset.mem_range]; omega
    rw [hlast_split, Finset.sum_insert (by simp)]
    have hinit : ∑ i ∈ Finset.range (l - 1), step3 (f (x0 + i) y0) (f (x0 + i + 1) y0) = (l - 1 : ℕ) := by
      have h1 : ∀ i ∈ Finset.range (l - 1), step3 (f (x0 + i) y0) (f (x0 + i + 1) y0) = 1 := by
        intro i hi; rw [Finset.mem_range] at hi
        have hst := (hstep_mod (x0 + i) y0 (x0 + i + 1) y0 (by omega)
          (hdx_mod _ _ (hm i (by omega)) (by rw [Nat.add_assoc]; exact hm (i + 1) (by omega)))).2
        rw [Nat.add_assoc] at hst
        rw [hconst i (by omega), hconst (i + 1) (by omega)] at hst
        simp at hst; rw [← Nat.add_assoc] at hst; exact hst
      rw [Finset.sum_congr rfl h1]; simp
    have hfin : step3 (f (x0 + (l - 1)) y0) (f (x0 + (l - 1) + 1) y0) = if val = 3 then 1 else -1 := by
      have heq : x0 + (l - 1) + 1 = x0 + l := by omega
      have hst := (hstep_mod (x0 + (l - 1)) y0 (x0 + (l - 1) + 1) y0 (by omega)
        (hdx_mod _ _ (hm (l - 1) (by omega)) (heq ▸ hm l le_rfl))).2
      rw [heq, hconst (l - 1) (by omega), hlast] at hst
      rw [heq]
      rcases hval with rfl | rfl <;> (simp only [Nat.cast_ofNat, zero_sub, ↓reduceIte] at hst ⊢; exact hst)
    rw [hinit, hfin]
    rcases hval with rfl | rfl <;> simp <;> omega
  have hseg_y_drop : ∀ (x0 y0 : ℕ) (val : ℕ), (∀ i ≤ l, mesh x0 (y0 + i)) →
      (∀ i < l, c x0 (y0 + i) = val) → c x0 (y0 + l) = 0 → (val = 2 ∨ val = 3) →
      vy3 l f x0 y0 = if val = 3 then (l : ℤ) else (l : ℤ) - 2 := by
    intro x0 y0 val hm hconst hlast hval
    unfold vy3
    have hlast_split : Finset.range l = insert (l - 1) (Finset.range (l - 1)) := by
      ext i; simp [Finset.mem_range]; omega
    rw [hlast_split, Finset.sum_insert (by simp)]
    have hinit : ∑ i ∈ Finset.range (l - 1), step3 (f x0 (y0 + i)) (f x0 (y0 + i + 1)) = (l - 1 : ℕ) := by
      have h1 : ∀ i ∈ Finset.range (l - 1), step3 (f x0 (y0 + i)) (f x0 (y0 + i + 1)) = 1 := by
        intro i hi; rw [Finset.mem_range] at hi
        have hst := (hstep_mod x0 (y0 + i) x0 (y0 + i + 1) (by omega)
          (hdy_mod _ _ (hm i (by omega)) (by rw [Nat.add_assoc]; exact hm (i + 1) (by omega)))).2
        rw [Nat.add_assoc] at hst
        rw [hconst i (by omega), hconst (i + 1) (by omega)] at hst
        simp at hst; rw [← Nat.add_assoc] at hst; exact hst
      rw [Finset.sum_congr rfl h1]; simp
    have hfin : step3 (f x0 (y0 + (l - 1))) (f x0 (y0 + (l - 1) + 1)) = if val = 3 then 1 else -1 := by
      have heq : y0 + (l - 1) + 1 = y0 + l := by omega
      have hst := (hstep_mod x0 (y0 + (l - 1)) x0 (y0 + (l - 1) + 1) (by omega)
        (hdy_mod _ _ (hm (l - 1) (by omega)) (heq ▸ hm l le_rfl))).2
      rw [heq, hconst (l - 1) (by omega), hlast] at hst
      rw [heq]
      rcases hval with rfl | rfl <;> (simp only [Nat.cast_ofNat, zero_sub, ↓reduceIte] at hst ⊢; exact hst)
    rw [hinit, hfin]
    rcases hval with rfl | rfl <;> simp <;> omega
  have hhole_mesh : ∀ (h : Fin s × Fin s),
      (∀ i ≤ l, mesh (h.1.val * p + b + i) (h.2.val * p + b)) ∧
      (∀ i ≤ l, mesh (h.1.val * p + b + i) (h.2.val * p + b + l)) ∧
      (∀ i ≤ l, mesh (h.1.val * p + b) (h.2.val * p + b + i)) ∧
      (∀ i ≤ l, mesh (h.1.val * p + b + l) (h.2.val * p + b + i)) := by
    intro h
    have hmb : ∀ k : ℕ, (k * p + b) % p ≤ b := fun k => by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [p]; omega)]
    have hml : ∀ k : ℕ, (k * p + b + l) % p ≤ b := fun k => by
      have : k * p + b + l = (k + 1) * p := by dsimp only [p]; ring
      rw [this, Nat.mul_mod_left]; omega
    exact ⟨fun _ _ => Or.inr (hmb _), fun _ _ => Or.inr (hml _),
      fun _ _ => Or.inl (hmb _), fun _ _ => Or.inl (hml _)⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x _ y _ hm
    exact ⟨fun _ hm' => (hstep_mod x y (x + 1) y (by omega) (hdx_mod x y hm hm')).1,
      fun _ hm' => (hstep_mod x y x (y + 1) (by omega) (hdy_mod x y hm hm')).1⟩
  · intro x hx y hy hbd
    have hc0 : c x y = 0 := by
      dsimp only [c]
      rcases hbd with rfl | rfl | rfl | rfl
      · simp [show ¬(x1 < 0) by omega]
      · simp [show ¬(D < x2 + l) by omega]
      · simp [show ¬(y2 < 0) by omega]
      · simp [show ¬(D < y1 + l) by omega]
    rw [hf_val, hc0]; omega
  · intro h
    let hx0 := h.1.val * p + b
    let hy0 := h.2.val * p + b
    obtain ⟨hmB, hmT, hmL, hmR⟩ := hhole_mesh h
    have hne_uv : u ≠ v := fun he => by have := congrArg (fun q : Fin s × Fin s => q.1.val) he; omega
    by_cases hbox : u.1.val ≤ h.1.val ∧ h.1.val ≤ v.1.val ∧ v.2.val ≤ h.2.val ∧ h.2.val ≤ u.2.val
    · rcases hbox with ⟨h1L, h1R, h2B, h2T⟩
      by_cases hhu : h = u
      · subst hhu
        rw [if_pos rfl]
        have hbot : hx3 l f x1 y1 = (l : ℤ) - 2 * (min 3 l : ℤ) := by
          have hm : ∀ i < l, c (x1 + i) y1 ≤ c (x1 + i + 1) y1 ∧ c (x1 + i + 1) y1 ≤ c (x1 + i) y1 + 1 := by
            intro i hi; dsimp only [c]; dsimp only [p] at *; split_ifs <;> omega
          rw [hseg_x x1 y1 hmB hm]
          have hc0 : c x1 y1 = 0 := by dsimp only [c]; simp
          have hcl : c (x1 + l) y1 = min 3 l := by
            dsimp only [c]
            rw [if_pos ⟨by omega, by dsimp only [p] at *; omega, by dsimp only [p] at *; omega, by omega⟩]
            dsimp only [p] at *; omega
          rw [hc0, hcl]; omega
        have htop : hx3 l f x1 (y1 + l) = (l : ℤ) :=
          hseg_x_const x1 (y1 + l) 0 hmT (fun i _ => by dsimp only [c]; simp)
        have hlft : vy3 l f x1 y1 = (l : ℤ) :=
          hseg_y_const x1 y1 0 hmL (fun i _ => by dsimp only [c]; simp)
        have hrgt : vy3 l f (x1 + l) y1 = if min 3 l = 3 then (l : ℤ) else (l : ℤ) - 2 := by
          refine hseg_y_drop (x1 + l) y1 (min 3 l) hmR ?_ ?_ (by omega)
          · intro i hi; dsimp only [c]
            rw [if_pos ⟨by omega, by dsimp only [p] at *; omega, by dsimp only [p] at *; omega, by omega⟩]
            dsimp only [p] at *; omega
          · dsimp only [c]; simp
        unfold around3
        change hx3 l f x1 y1 + vy3 l f (x1 + l) y1 - hx3 l f x1 (y1 + l) - vy3 l f x1 y1 = 6 * (-1)
        rw [hbot, htop, hlft, hrgt]
        by_cases hl3 : 3 ≤ l
        · have h3 : min 3 l = 3 := Nat.min_eq_left hl3
          rw [h3]; split_ifs <;> omega
        · have hl2 : l = 2 := by omega
          subst hl2; decide
      · by_cases hhv : h = v
        · subst hhv
          rw [if_neg (Ne.symm hne_uv), if_pos rfl]
          have hbot : hx3 l f x2 y2 = (l : ℤ) :=
            hseg_x_const x2 y2 0 hmB (fun i _ => by dsimp only [c]; simp)
          have hrgt : vy3 l f (x2 + l) y2 = (l : ℤ) :=
            hseg_y_const (x2 + l) y2 0 hmR (fun i _ => by dsimp only [c]; simp)
          have hlft : vy3 l f x2 y2 = (l : ℤ) - 2 * (min 3 l : ℤ) := by
            have hm : ∀ i < l, c x2 (y2 + i) ≤ c x2 (y2 + i + 1) ∧ c x2 (y2 + i + 1) ≤ c x2 (y2 + i) + 1 := by
              intro i hi; dsimp only [c]; dsimp only [p] at *; split_ifs <;> omega
            rw [hseg_y x2 y2 hmL hm]
            have hc0 : c x2 y2 = 0 := by dsimp only [c]; simp
            have hcl : c x2 (y2 + l) = min 3 l := by
              dsimp only [c]
              rw [if_pos ⟨by dsimp only [p] at *; omega, by omega, by omega, by dsimp only [p] at *; omega⟩]
              dsimp only [p] at *; omega
            rw [hc0, hcl]; omega
          have htop : hx3 l f x2 (y2 + l) = if min 3 l = 3 then (l : ℤ) else (l : ℤ) - 2 := by
            refine hseg_x_drop x2 (y2 + l) (min 3 l) hmT ?_ ?_ (by omega)
            · intro i hi; dsimp only [c]
              rw [if_pos ⟨by dsimp only [p] at *; omega, by omega, by omega, by dsimp only [p] at *; omega⟩]
              dsimp only [p] at *; omega
            · dsimp only [c]; simp
          unfold around3
          change hx3 l f x2 y2 + vy3 l f (x2 + l) y2 - hx3 l f x2 (y2 + l) - vy3 l f x2 y2 = 6 * 1
          rw [hbot, htop, hlft, hrgt]
          by_cases hl3 : 3 ≤ l
          · have h3 : min 3 l = 3 := Nat.min_eq_left hl3
            rw [h3]; split_ifs <;> omega
          · have hl2 : l = 2 := by omega
            subst hl2; decide
        ·
          rw [if_neg hhu, if_neg hhv, mul_zero]
          have hcx_le : ∀ i < l, x1 ≤ hx0 + i ∧ hx0 + i + 1 ≤ x2 + l := by
            intro i hi
            have h1 : u.1.val * p ≤ h.1.val * p := Nat.mul_le_mul_right p h1L
            have h2 : h.1.val * p ≤ v.1.val * p := Nat.mul_le_mul_right p h1R
            dsimp only [hx0, x1, x2] at *; omega
          have hcy_le : ∀ i < l, y2 ≤ hy0 + i ∧ hy0 + i + 1 ≤ y1 + l := by
            intro i hi
            have h1 : v.2.val * p ≤ h.2.val * p := Nat.mul_le_mul_right p h2B
            have h2 : h.2.val * p ≤ u.2.val * p := Nat.mul_le_mul_right p h2T
            dsimp only [hy0, y1, y2] at *; omega
          by_cases hright_edge : h.1.val = v.1.val
          ·
            have h2B_strict : v.2.val < h.2.val := by
              by_contra hle; apply hhv; ext <;> [exact hright_edge; omega]
            have hy_big : y2 + p ≤ hy0 := by
              have : (v.2.val + 1) * p ≤ h.2.val * p := Nat.mul_le_mul_right p h2B_strict
              dsimp only [hy0, y2] at *; linarith
            have hx_eq : hx0 = x2 := by dsimp only [hx0, x2]; rw [hright_edge]
            by_cases htop_edge : h.2.val = u.2.val
            ·
              have hy_eq : hy0 = y1 := by dsimp only [hy0, y1]; rw [htop_edge]
              have hbot : hx3 l f hx0 hy0 = (l : ℤ) := by
                have h := hseg_x_drop hx0 hy0 3 hmB (fun i hi => by
                  dsimp only [c]; rw [hx_eq, hy_eq]
                  rw [if_pos ⟨by dsimp only [p] at *; omega, by omega, by dsimp only [p] at *; omega, by omega⟩]
                  dsimp only [p] at *; omega) (by dsimp only [c]; rw [hx_eq]; simp) (Or.inr rfl)
                simpa using h
              have htop : hx3 l f hx0 (hy0 + l) = (l : ℤ) :=
                hseg_x_const hx0 (hy0 + l) 0 hmT (fun i _ => by dsimp only [c]; rw [hy_eq]; simp)
              have hlft : vy3 l f hx0 hy0 = (l : ℤ) := by
                have h := hseg_y_drop hx0 hy0 3 hmL (fun i hi => by
                  dsimp only [c]; rw [hx_eq, hy_eq]
                  rw [if_pos ⟨by dsimp only [p] at *; omega, by omega, by dsimp only [p] at *; omega, by omega⟩]
                  dsimp only [p] at *; omega) (by dsimp only [c]; rw [hy_eq]; simp) (Or.inr rfl)
                simpa using h
              have hrgt : vy3 l f (hx0 + l) hy0 = (l : ℤ) :=
                hseg_y_const (hx0 + l) hy0 0 hmR (fun i _ => by dsimp only [c]; rw [hx_eq]; simp)
              unfold around3; rw [hbot, htop, hlft, hrgt]; ring
            ·
              have hy_top_lt : hy0 + l < y1 + l := by
                have : (h.2.val + 1) * p ≤ u.2.val * p := Nat.mul_le_mul_right p (by omega)
                dsimp only [hy0, y1, p] at *; linarith
              have hbot : hx3 l f hx0 hy0 = (l : ℤ) := by
                have h := hseg_x_drop hx0 hy0 3 hmB (fun i hi => by
                  dsimp only [c]; rw [hx_eq]
                  rw [if_pos ⟨by dsimp only [p] at *; omega, by omega, by dsimp only [p] at *; omega, by omega⟩]
                  dsimp only [p] at *; omega) (by dsimp only [c]; rw [hx_eq]; simp) (Or.inr rfl)
                simpa using h
              have htop : hx3 l f hx0 (hy0 + l) = (l : ℤ) := by
                have h := hseg_x_drop hx0 (hy0 + l) 3 hmT (fun i hi => by
                  dsimp only [c]; rw [hx_eq]
                  rw [if_pos ⟨by dsimp only [p] at *; omega, by omega, by dsimp only [p] at *; omega, by omega⟩]
                  dsimp only [p] at *; omega) (by dsimp only [c]; rw [hx_eq]; simp) (Or.inr rfl)
                simpa using h
              have hlft : vy3 l f hx0 hy0 = (l : ℤ) :=
                hseg_y_const hx0 hy0 3 hmL (fun i hi => by
                  dsimp only [c]; rw [hx_eq]
                  rw [if_pos ⟨by dsimp only [p] at *; omega, by omega, by dsimp only [p] at *; omega, by omega⟩]
                  dsimp only [p] at *; omega)
              have hrgt : vy3 l f (hx0 + l) hy0 = (l : ℤ) :=
                hseg_y_const (hx0 + l) hy0 0 hmR (fun i _ => by dsimp only [c]; rw [hx_eq]; simp)
              unfold around3; rw [hbot, htop, hlft, hrgt]; ring
          ·
            have hx_rgt_lt : hx0 + l < x2 + l := by
              have : (h.1.val + 1) * p ≤ v.1.val * p := Nat.mul_le_mul_right p (by omega)
              dsimp only [hx0, x2, p] at *; linarith
            by_cases htop_edge : h.2.val = u.2.val
            ·
              have h1L_strict : u.1.val < h.1.val := by
                by_contra hle; apply hhu; ext <;> [omega; exact htop_edge]
              have hx_big : x1 + p ≤ hx0 := by
                have : (u.1.val + 1) * p ≤ h.1.val * p := Nat.mul_le_mul_right p h1L_strict
                dsimp only [hx0, x1] at *; linarith
              have hy_eq : hy0 = y1 := by dsimp only [hy0, y1]; rw [htop_edge]
              have hbot : hx3 l f hx0 hy0 = (l : ℤ) :=
                hseg_x_const hx0 hy0 3 hmB (fun i hi => by
                  dsimp only [c]; rw [hy_eq]
                  rw [if_pos ⟨by dsimp only [p] at *; omega, by omega, by dsimp only [p] at *; omega, by omega⟩]
                  dsimp only [p] at *; omega)
              have htop : hx3 l f hx0 (hy0 + l) = (l : ℤ) :=
                hseg_x_const hx0 (hy0 + l) 0 hmT (fun i _ => by dsimp only [c]; rw [hy_eq]; simp)
              have hlft : vy3 l f hx0 hy0 = (l : ℤ) := by
                have h := hseg_y_drop hx0 hy0 3 hmL (fun i hi => by
                  dsimp only [c]; rw [hy_eq]
                  rw [if_pos ⟨by dsimp only [p] at *; omega, by omega, by dsimp only [p] at *; omega, by omega⟩]
                  dsimp only [p] at *; omega) (by dsimp only [c]; rw [hy_eq]; simp) (Or.inr rfl)
                simpa using h
              have hrgt : vy3 l f (hx0 + l) hy0 = (l : ℤ) := by
                have h := hseg_y_drop (hx0 + l) hy0 3 hmR (fun i hi => by
                  dsimp only [c]; rw [hy_eq]
                  rw [if_pos ⟨by dsimp only [p] at *; omega, by omega, by dsimp only [p] at *; omega, by omega⟩]
                  dsimp only [p] at *; omega) (by dsimp only [c]; rw [hy_eq]; simp) (Or.inr rfl)
                simpa using h
              unfold around3; rw [hbot, htop, hlft, hrgt]; ring
            ·
              have hy_top_lt : hy0 + l < y1 + l := by
                have : (h.2.val + 1) * p ≤ u.2.val * p := Nat.mul_le_mul_right p (by omega)
                dsimp only [hy0, y1, p] at *; linarith
              have hm_x : ∀ y, y2 ≤ y → y < y1 + l →
                  ∀ i < l, c (hx0 + i) y ≤ c (hx0 + i + 1) y ∧ c (hx0 + i + 1) y ≤ c (hx0 + i) y + 1 := by
                intro y hy2' hy1' i hi
                have hx_ge := (hcx_le i hi).1
                dsimp only [c]; split_ifs <;> omega
              have hm_y : ∀ x, x1 ≤ x → x < x2 + l →
                  ∀ i < l, c x (hy0 + i) ≤ c x (hy0 + i + 1) ∧ c x (hy0 + i + 1) ≤ c x (hy0 + i) + 1 := by
                intro x hx1' hx2' i hi
                have hy_ge := (hcy_le i hi).1
                dsimp only [c]; split_ifs <;> omega
              have hbot := hseg_x hx0 hy0 hmB (hm_x hy0 (hcy_le 0 (by omega)).1 (by omega))
              have htop := hseg_x hx0 (hy0 + l) hmT (hm_x (hy0 + l) (by have := (hcy_le 0 (by omega)).1; omega) hy_top_lt)
              have hlft := hseg_y hx0 hy0 hmL (hm_y hx0 (hcx_le 0 (by omega)).1 (by omega))
              have hrgt := hseg_y (hx0 + l) hy0 hmR (hm_y (hx0 + l) (by have := (hcx_le 0 (by omega)).1; omega) hx_rgt_lt)
              unfold around3; rw [hbot, htop, hlft, hrgt]; ring
    ·
      have hne_u : h ≠ u := fun he => hbox (by rw [he]; exact ⟨le_rfl, le_of_lt hux, le_of_lt hvy, le_rfl⟩)
      have hne_v : h ≠ v := fun he => hbox (by rw [he]; exact ⟨le_of_lt hux, le_rfl, le_rfl, le_of_lt hvy⟩)
      rw [if_neg hne_u, if_neg hne_v, mul_zero]
      have hc_zero : ∀ x y, hx0 ≤ x → x ≤ hx0 + l → hy0 ≤ y → y ≤ hy0 + l → c x y = 0 := by
        intro x y hxL hxR hyB hyT
        dsimp only [c]
        rw [if_neg]
        rintro ⟨h1, h2, h3, h4⟩
        apply hbox
        have c1 : u.1.val ≤ h.1.val := by
          by_contra hlt
          have : (h.1.val + 1) * p ≤ u.1.val * p := Nat.mul_le_mul_right p (by omega)
          dsimp only [hx0, x1, p] at *; linarith
        have c2 : h.1.val ≤ v.1.val := by
          by_contra hlt
          have : (v.1.val + 1) * p ≤ h.1.val * p := Nat.mul_le_mul_right p (by omega)
          dsimp only [hx0, x2, p] at *; linarith
        have c3 : v.2.val ≤ h.2.val := by
          by_contra hlt
          have : (h.2.val + 1) * p ≤ v.2.val * p := Nat.mul_le_mul_right p (by omega)
          dsimp only [hy0, y2, p] at *; linarith
        have c4 : h.2.val ≤ u.2.val := by
          by_contra hlt
          have : (u.2.val + 1) * p ≤ h.2.val * p := Nat.mul_le_mul_right p (by omega)
          dsimp only [hy0, y1, p] at *; linarith
        exact ⟨c1, c2, c3, c4⟩
      have hbot : hx3 l f hx0 hy0 = (l : ℤ) := by
        rw [hseg_x hx0 hy0 hmB (fun i hi => by
          rw [hc_zero _ _ (by omega) (by omega) le_rfl (by omega),
              hc_zero _ _ (by omega) (by omega) le_rfl (by omega)]; omega),
          hc_zero _ _ le_rfl (by omega) le_rfl (by omega),
          hc_zero _ _ (by omega) le_rfl le_rfl (by omega)]; ring
      have htop : hx3 l f hx0 (hy0 + l) = (l : ℤ) := by
        rw [hseg_x hx0 (hy0 + l) hmT (fun i hi => by
          rw [hc_zero _ _ (by omega) (by omega) (by omega) le_rfl,
              hc_zero _ _ (by omega) (by omega) (by omega) le_rfl]; omega),
          hc_zero _ _ le_rfl (by omega) (by omega) le_rfl,
          hc_zero _ _ (by omega) le_rfl (by omega) le_rfl]; ring
      have hlft : vy3 l f hx0 hy0 = (l : ℤ) := by
        rw [hseg_y hx0 hy0 hmL (fun i hi => by
          rw [hc_zero _ _ le_rfl (by omega) (by omega) (by omega),
              hc_zero _ _ le_rfl (by omega) (by omega) (by omega)]; omega),
          hc_zero _ _ le_rfl (by omega) le_rfl (by omega),
          hc_zero _ _ le_rfl (by omega) (by omega) le_rfl]; ring
      have hrgt : vy3 l f (hx0 + l) hy0 = (l : ℤ) := by
        rw [hseg_y (hx0 + l) hy0 hmR (fun i hi => by
          rw [hc_zero _ _ (by omega) le_rfl (by omega) (by omega),
              hc_zero _ _ (by omega) le_rfl (by omega) (by omega)]; omega),
          hc_zero _ _ (by omega) le_rfl le_rfl (by omega),
          hc_zero _ _ (by omega) le_rfl (by omega) le_rfl]; ring
      unfold around3; rw [hbot, htop, hlft, hrgt]; ring


lemma perm_exists_inversion {s : ℕ} (a : Equiv.Perm (Fin s) × Equiv.Perm (Fin s)) (hne : a.1 ≠ a.2) :
    ∃ u v : Fin s, (a.1 u).val < (a.1 v).val ∧ (a.2 v).val < (a.2 u).val := by
  by_contra hall
  push_neg at hall
  have hmono : ∀ x y : Fin s, x.val < y.val → (a.2 (a.1.symm x)).val < (a.2 (a.1.symm y)).val := by
    intro x y hxy
    have h1 := hall (a.1.symm x) (a.1.symm y)
    simp only [Equiv.apply_symm_apply] at h1
    have hge := h1 hxy
    have hne' : a.2 (a.1.symm x) ≠ a.2 (a.1.symm y) := fun he => by
      have := a.2.injective he
      have := a.1.symm.injective this
      omega
    have : (a.2 (a.1.symm x)).val ≠ (a.2 (a.1.symm y)).val := fun he => hne' (Fin.ext he)
    omega
  let φ : Equiv.Perm (Fin s) := a.1.symm.trans a.2
  have hle : ∀ k (hk : k < s), k ≤ (φ ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 := hmono ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k)
      dsimp only [φ, Equiv.trans_apply] at h1 ⊢
      omega
  have hsum : ∑ x : Fin s, (φ x).val = ∑ x : Fin s, x.val :=
    Fintype.sum_equiv φ (fun x => (φ x).val) (fun x => x.val) (fun _ => rfl)
  have heq_all : ∀ x : Fin s, φ x = x := by
    intro x
    by_contra hx
    have hlt : x.val < (φ x).val := by
      have h1 := hle x.val x.isLt
      simp only [Fin.eta] at h1
      have h2 : x.val ≠ (φ x).val := fun h => hx (Fin.ext h.symm)
      omega
    have hstrict : ∑ y : Fin s, y.val < ∑ y : Fin s, (φ y).val :=
      Finset.sum_lt_sum (fun y _ => hle y.val y.isLt) ⟨x, Finset.mem_univ x, hlt⟩
    omega
  apply hne
  ext i
  have h := heq_all (a.1 i)
  simp only [φ, Equiv.trans_apply, Equiv.symm_apply_apply] at h
  exact (congrArg Fin.val h).symm

lemma exists_single_inv_perm {s : ℕ} (hs : 2 ≤ s) (u v : Fin s) (huv : u ≠ v) :
    ∃ a : Equiv.Perm (Fin s) × Equiv.Perm (Fin s),
      (a.1 u).val = 0 ∧ (a.1 v).val = 1 ∧
      (a.2 u).val = 1 ∧ (a.2 v).val = 0 ∧
      ∀ i : Fin s, i ≠ u → i ≠ v → a.1 i = a.2 i ∧ 2 ≤ (a.1 i).val := by
  let z0 : Fin s := ⟨0, by omega⟩
  let z1 : Fin s := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
  let π1 : Equiv.Perm (Fin s) := Equiv.swap u z0
  let v' : Fin s := π1 v
  have hv'0 : v' ≠ z0 := by
    intro h
    have : v = u := by
      have h1 : π1 v = π1 u := by simp [v', h, π1]
      exact π1.injective h1
    exact huv this.symm
  let π : Equiv.Perm (Fin s) := π1.trans (Equiv.swap v' z1)
  have hπu : π u = z0 := by
    simp only [π, Equiv.trans_apply, π1, Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne hv'0.symm hz01]
  have hπv : π v = z1 := by
    simp only [π, Equiv.trans_apply, v', Equiv.swap_apply_left]
  refine ⟨(π, π.trans (Equiv.swap z0 z1)), ?_, ?_, ?_, ?_, ?_⟩
  · simp [hπu, z0]
  · simp [hπv, z1]
  · simp [hπu, z1]
  · simp [hπv, z0]
  · intro i hiu hiv
    have h0 : π i ≠ z0 := fun h => hiu (π.injective (h.trans hπu.symm))
    have h1 : π i ≠ z1 := fun h => hiv (π.injective (h.trans hπv.symm))
    refine ⟨?_, ?_⟩
    · simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
    · dsimp only
      have h0' : (π i).val ≠ 0 := fun h => h0 (Fin.ext h)
      have h1' : (π i).val ≠ 1 := fun h => h1 (Fin.ext h)
      omega

def fits3 (s b l : ℕ) (w : Fin s × Fin s → ℤ) : Prop :=
  let p := b + l
  let D := s * p + b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  ∃ f : ℕ → ℕ → Fin 3,
    (∀ x ≤ D, ∀ y ≤ D, mesh x y →
      (x < D → mesh (x + 1) y → f x y ≠ f (x + 1) y) ∧
      (y < D → mesh x (y + 1) → f x y ≠ f x (y + 1))) ∧
    (∀ x ≤ D, ∀ y ≤ D, x = 0 ∨ x = D ∨ y = 0 ∨ y = D → (f x y).val = (x + y) % 3) ∧
    ∀ i : Fin s × Fin s, around3 l f (i.1.val * p + b) (i.2.val * p + b) = 6 * w i

def answers3 (s b l : ℕ) (a : Equiv.Perm (Fin s) × Equiv.Perm (Fin s)) (z : Fin s → ℤ) : Prop :=
  fits3 s b l (fun h => if a.2 (a.1.symm h.1) = h.2 then z (a.1.symm h.1) else 0)

def accepts3 (s b l : ℕ) (a : Equiv.Perm (Fin s) × Equiv.Perm (Fin s)) (m : Fin s → Set ℤ) : Prop :=
  ∃ z : Fin s → ℤ, answers3 s b l a z ∧ ∀ i, z i ∈ m i

def sep3 (s b l : ℕ) (Q : (Fin s → Set ℤ) → Prop) (t : ℕ) : Prop :=
  ∃ f : Fin t → (Fin s → Set ℤ), (∀ j, Q (f j)) ∧ ∀ a : Equiv.Perm (Fin s) × Equiv.Perm (Fin s),
    (∀ z : Fin s → ℤ, answers3 s b l a z → z = 0) ↔ (∀ j, accepts3 s b l a (f j) ↔ ∀ i, (0 : ℤ) ∈ f j i)

def fixed3 (s : ℕ) (m : Fin s → Set ℤ) : Prop := ∀ i, ∃ v : ℤ, m i = {v}

def interval3 (s : ℕ) (m : Fin s → Set ℤ) : Prop :=
  ∀ i (x y z : ℤ), x ≤ y → y ≤ z → x ∈ m i → z ∈ m i → y ∈ m i

open Classical in
lemma main_proof_2350 (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l) (t : ℕ) :
    (sep3 s b l (fixed3 s) t ↔ s * (s - 1) ≤ t) ∧
    (sep3 s b l (interval3 s) t ↔ s ≤ t) ∧
    (sep3 s b l (fun _ => True) t ↔ s - 1 ≤ t) := by
  let F := Fin s × Fin s
  let J := Fin s
  let P := (Equiv.Perm (Fin s)) × (Equiv.Perm (Fin s))
  let W := Fin s → ℤ
  let Menu := Fin s → Set ℤ
  have hans_zero : ∀ a : P, answers3 s b l a 0 := by
    intro a
    obtain ⟨f, hfleg, hfrim, hfar⟩ := fits_zero s b l hb hl
    refine ⟨f, hfleg, hfrim, fun i => ?_⟩
    rw [hfar i]; simp
  have hans_dip : ∀ (a : P) (u v : Fin s), (a.1 u).val < (a.1 v).val → (a.2 v).val < (a.2 u).val →
      answers3 s b l a (fun i => if i = u then (-1 : ℤ) else if i = v then 1 else 0) := by
    intro a u v hux hvy
    obtain ⟨f, hfleg, hfrim, hfar⟩ := fits_dipole s b l hs hb hl (a.1 u, a.2 u) (a.1 v, a.2 v) hux hvy
    refine ⟨f, hfleg, hfrim, fun h => ?_⟩
    rw [hfar h]
    congr 1
    by_cases h1 : h = (a.1 u, a.2 u)
    · rw [h1, if_pos rfl]
      have : a.1.symm (a.1 u) = u := a.1.symm_apply_apply u
      simp [this]
    · by_cases h2 : h = (a.1 v, a.2 v)
      · rw [h2, if_neg (by rw [← h2]; exact h1), if_pos rfl]
        have huv : u ≠ v := fun he => by rw [he] at hux; omega
        have : a.1.symm (a.1 v) = v := a.1.symm_apply_apply v
        simp [this, huv.symm]
      · rw [if_neg h1, if_neg h2]
        by_cases hm : a.2 (a.1.symm h.1) = h.2
        · simp only [hm, ↓reduceIte]
          have hnu : a.1.symm h.1 ≠ u := fun he => h1 (Prod.ext (by rw [← he, a.1.apply_symm_apply]) (by rw [← hm, he]))
          have hnv : a.1.symm h.1 ≠ v := fun he => h2 (Prod.ext (by rw [← he, a.1.apply_symm_apply]) (by rw [← hm, he]))
          simp [hnu, hnv]
        · simp only [hm, ↓reduceIte]
  have hzero_only_iff : ∀ a : P, (∀ z : W, answers3 s b l a z → z = 0) ↔ a.1 = a.2 := by
    intro a
    constructor
    · intro hall
      by_contra hne
      obtain ⟨u, v, hux, hvy⟩ := perm_exists_inversion a hne
      have hz := hall (fun i => if i = u then (-1 : ℤ) else if i = v then 1 else 0) (hans_dip a u v hux hvy)
      have h0 := congrFun hz u
      simp at h0
    · intro heq z ⟨f, hfleg, hfrim, hfar⟩
      let w : F → ℤ := fun h => if a.2 (a.1.symm h.1) = h.2 then z (a.1.symm h.1) else 0
      obtain ⟨hsum0, hnw⟩ := fits_sum_zero_and_nw_le s b l hs hb hl w f hfleg hfrim hfar
      have hw_diag : ∀ h : F, w h = if h.1 = h.2 then z (a.1.symm h.1) else 0 := by
        intro h; dsimp only [w]; rw [← heq, a.1.apply_symm_apply]
      have hz_le0 : ∀ k : Fin s, z (a.1.symm k) ≤ 0 := by
        intro k
        have h := hnw (k.val + 1) k.val k.isLt (le_of_lt k.isLt)
        have hsum_single : ∑ i ∈ Finset.univ.filter (fun i : F => i.1.val < k.val + 1 ∧ k.val ≤ i.2.val), w i =
            z (a.1.symm k) := by
          rw [Finset.sum_eq_single (k, k)]
          · rw [hw_diag]; simp
          · intro i hi hne
            rw [Finset.mem_filter] at hi
            rcases hi with ⟨_, h1, h2⟩
            rw [hw_diag]; rw [if_neg]
            intro he; apply hne
            have he' : i.1.val = i.2.val := congrArg Fin.val he
            have hi1 : i.1 = k := Fin.ext (by omega)
            have hi2 : i.2 = k := Fin.ext (by omega)
            exact Prod.ext hi1 hi2
          · intro hnot; exfalso; apply hnot; simp
        rw [hsum_single] at h; exact h
      have hz_sum0 : ∑ k : Fin s, z (a.1.symm k) = 0 := by
        have h1 : ∑ h : F, w h = ∑ k : Fin s, z (a.1.symm k) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · rw [hw_diag]; simp
          · intro y _ hne; rw [hw_diag, if_neg (Ne.symm hne)]
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        rw [← h1]; exact hsum0
      have hz_zero : ∀ k : Fin s, z (a.1.symm k) = 0 := by
        intro k
        by_contra hne
        have hlt : z (a.1.symm k) < 0 := lt_of_le_of_ne (hz_le0 k) hne
        have hstrict : ∑ x : Fin s, z (a.1.symm x) < ∑ _x : Fin s, (0 : ℤ) :=
          Finset.sum_lt_sum (fun x _ => hz_le0 x) ⟨k, Finset.mem_univ k, hlt⟩
        simp at hstrict; linarith
      funext i
      have h := hz_zero (a.1 i)
      rw [a.1.symm_apply_apply] at h
      exact h
  have hsingle_ans : ∀ (u v : Fin s) (huv : u ≠ v),
      ∃ a : P, a.1 ≠ a.2 ∧
        ∀ z : W, answers3 s b l a z →
          (∀ i, i ≠ u → i ≠ v → z i = 0) ∧ z u ≤ 0 ∧ z u + z v = 0 := by
    intro u v huv
    obtain ⟨a, hau1, hav1, hau2, hav2, hrest⟩ := exists_single_inv_perm hs u v huv
    have hne : a.1 ≠ a.2 := fun h => by have := congrFun (congrArg DFunLike.coe h) u; have := congrArg Fin.val this; omega
    refine ⟨a, hne, fun z ⟨f, hfleg, hfrim, hfar⟩ => ?_⟩
    let w : F → ℤ := fun h => if a.2 (a.1.symm h.1) = h.2 then z (a.1.symm h.1) else 0
    obtain ⟨hsum0, hnw⟩ := fits_sum_zero_and_nw_le s b l hs hb hl w f hfleg hfrim hfar
    have hw_sum : ∑ h : F, w h = ∑ i : Fin s, z i := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x : Fin s, ∑ y : Fin s, w (x, y) = z (a.1.symm x) := by
        intro x
        rw [Finset.sum_eq_single (a.2 (a.1.symm x))]
        · simp [w]
        · intro y _ hne'; simp [w, Ne.symm hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      simp only [h1]
      exact Fintype.sum_equiv a.1.symm (fun x => z (a.1.symm x)) z (fun _ => rfl)
    have hzu_le : z u ≤ 0 := by
      have h := hnw 1 1 (by omega) (by omega)
      have hs1 : ∑ i ∈ Finset.univ.filter (fun i : F => i.1.val < 1 ∧ 1 ≤ i.2.val), w i = z u := by
        rw [Finset.sum_eq_single (a.1 u, a.2 u)]
        · simp [w]
        · intro q hq hneq; simp at hq
          dsimp only [w]
          split_ifs with hm
          · exfalso; apply hneq
            have hq1 : q.1 = a.1 u := Fin.ext (by omega)
            have hq2 : q.2 = a.2 u := by rw [← hm, hq1, a.1.symm_apply_apply]
            exact Prod.ext hq1 hq2
          · rfl
        · intro hnot; exfalso; apply hnot; simp [hau1, hau2]
      rw [hs1] at h; exact h
    have hzuv_le : z u + z v ≤ 0 := by
      have h := hnw 2 0 hs (Nat.zero_le s)
      have hs2 : ∑ i ∈ Finset.univ.filter (fun i : F => i.1.val < 2 ∧ 0 ≤ i.2.val), w i = z u + z v := by
        have hsub : ({(a.1 u, a.2 u), (a.1 v, a.2 v)} : Finset F) ⊆
            Finset.univ.filter (fun i : F => i.1.val < 2 ∧ 0 ≤ i.2.val) := by
          intro q hq; simp at hq ⊢; rcases hq with rfl | rfl
          · simp [hau1]
          · simp [hav1]
        rw [← Finset.sum_sdiff hsub]
        have hzero : ∑ q ∈ Finset.univ.filter (fun i : F => i.1.val < 2 ∧ 0 ≤ i.2.val) \
            {(a.1 u, a.2 u), (a.1 v, a.2 v)}, w q = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          rw [Finset.mem_sdiff] at hq
          simp at hq
          dsimp only [w]
          split_ifs with hm
          · exfalso
            set i := a.1.symm q.1
            have hi1 : a.1 i = q.1 := a.1.apply_symm_apply q.1
            have hi2 : a.2 i = q.2 := hm
            by_cases hiu : i = u
            · exact hq.2.1 (Prod.ext (by rw [← hi1, hiu]) (by rw [← hi2, hiu]))
            · by_cases hiv : i = v
              · exact hq.2.2 (Prod.ext (by rw [← hi1, hiv]) (by rw [← hi2, hiv]))
              · have := (hrest i hiu hiv).2; rw [hi1] at this; omega
          · rfl
        rw [hzero, zero_add]
        have hne_uv : (a.1 u, a.2 u) ≠ (a.1 v, a.2 v) := fun he => by
          have h1 : (a.1 u).val = (a.1 v).val := congrArg (fun q : F => q.1.val) he
          omega
        rw [Finset.sum_pair hne_uv]; simp [w]
      rw [hs2] at h; exact h
    have hz_rest_le : ∀ i, i ≠ u → i ≠ v → z i ≤ 0 := by
      intro i hiu hiv
      obtain ⟨heq_i, hge2⟩ := hrest i hiu hiv
      have h := hnw ((a.1 i).val + 1) (a.1 i).val (a.1 i).isLt (le_of_lt (a.1 i).isLt)
      have hsi : ∑ q ∈ Finset.univ.filter (fun q : F => q.1.val < (a.1 i).val + 1 ∧ (a.1 i).val ≤ q.2.val), w q = z i := by
        rw [Finset.sum_eq_single (a.1 i, a.2 i)]
        · simp [w]
        · intro q hq hneq; simp at hq
          dsimp only [w]
          split_ifs with hm
          · exfalso
            set k := a.1.symm q.1
            have hk1 : a.1 k = q.1 := a.1.apply_symm_apply q.1
            have hk2 : a.2 k = q.2 := hm
            by_cases hku : k = u
            · rw [← hk2, hku] at hq; omega
            · by_cases hkv : k = v
              · rw [← hk2, hkv] at hq; omega
              · have hkeq := (hrest k hku hkv).1
                rw [hk1, hk2] at hkeq
                have hq1 : q.1 = a.1 i := Fin.ext (by rw [← hkeq] at hq; omega)
                have hq2 : q.2 = a.2 i := by rw [← hkeq, hq1, heq_i]
                exact hneq (Prod.ext hq1 hq2)
          · rfl
        · intro hnot; exfalso; apply hnot; simp [← heq_i]
      rw [hsi] at h; exact h
    have hsplit_sum : ∑ i : J, z i = (z u + z v) + ∑ i ∈ Finset.univ.filter (fun i : J => i ≠ u ∧ i ≠ v), z i := by
      have hpart : (Finset.univ : Finset J) = insert u (insert v (Finset.univ.filter (fun i : J => i ≠ u ∧ i ≠ v))) := by
        ext i; simp; tauto
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert (by simp [huv]), Finset.sum_insert (by simp)]; ring
    have hrest_sum_le : ∑ i ∈ Finset.univ.filter (fun i : J => i ≠ u ∧ i ≠ v), z i ≤ 0 :=
      Finset.sum_nonpos fun i hi => by simp at hi; exact hz_rest_le i hi.1 hi.2
    rw [hw_sum, hsplit_sum] at hsum0
    have hrest_zero : ∀ i, i ≠ u → i ≠ v → z i = 0 := by
      intro i hiu hiv
      by_contra hne0
      have hlt : z i < 0 := lt_of_le_of_ne (hz_rest_le i hiu hiv) hne0
      have hstrict : ∑ x ∈ Finset.univ.filter (fun x : J => x ≠ u ∧ x ≠ v), z x <
          ∑ _x ∈ Finset.univ.filter (fun x : J => x ≠ u ∧ x ≠ v), (0 : ℤ) :=
        Finset.sum_lt_sum (fun x hx => by simp at hx; exact hz_rest_le x hx.1 hx.2)
          ⟨i, by simp [hiu, hiv], hlt⟩
      simp at hstrict; linarith
    exact ⟨hrest_zero, hzu_le, by linarith⟩
  have hpad : ∀ (Q : Menu → Prop) (t0 : ℕ), Q (fun _ => {(0 : ℤ)}) → t0 ≤ t → sep3 s b l Q t0 → sep3 s b l Q t := by
    intro Q t0 hQ0 hle ⟨f0, hf0Q, hf0sep⟩
    let f : Fin t → Menu := fun j => if hj : j.val < t0 then f0 ⟨j.val, hj⟩ else fun _ => {(0 : ℤ)}
    refine ⟨f, fun j => by dsimp only [f]; split_ifs; exact hf0Q _; exact hQ0, fun a => ?_⟩
    rw [hf0sep a]
    constructor
    · intro hall j
      dsimp only [f]
      split_ifs with hj
      · exact hall ⟨j.val, hj⟩
      · constructor
        · intro _ _; rfl
        · intro _; exact ⟨0, hans_zero a, fun _ => rfl⟩
    · intro hall j
      have h := hall ⟨j.val, lt_of_lt_of_le j.isLt hle⟩
      dsimp only [f] at h
      rw [dif_pos j.isLt] at h
      exact h
  have hsep_cov : ∀ (Q : Menu → Prop) (f : Fin t → Menu),
      (∀ a : P, (∀ z : W, answers3 s b l a z → z = 0) ↔ (∀ j, accepts3 s b l a (f j) ↔ ∀ i, (0 : ℤ) ∈ f j i)) →
      ∀ a : P, a.1 ≠ a.2 → ∃ j : Fin t, (∃ i, (0 : ℤ) ∉ f j i) ∧ accepts3 s b l a (f j) := by
    intro Q f hsep a hne
    have hnot : ¬(∀ j, accepts3 s b l a (f j) ↔ ∀ i, (0 : ℤ) ∈ f j i) := by
      intro h; exact hne ((hzero_only_iff a).mp ((hsep a).mpr h))
    push_neg at hnot
    rcases hnot with ⟨j, hj⟩
    rcases hj with ⟨hacc, h0⟩ | ⟨hna, h0⟩
    · exact ⟨j, h0, hacc⟩
    · exact absurd ⟨0, hans_zero a, h0⟩ hna
  let pairs : Finset (Fin s × Fin s) := Finset.univ.filter (fun q : Fin s × Fin s => q.1 ≠ q.2)
  have hcard_pairs : pairs.card = s * (s - 1) := by
    have hpart : (Finset.univ : Finset (Fin s × Fin s)) = pairs ∪ Finset.univ.image (fun i : Fin s => (i, i)) := by
      ext ⟨x, y⟩; simp [pairs]; tauto
    have hdisj : Disjoint pairs (Finset.univ.image (fun i : Fin s => (i, i))) := by
      rw [Finset.disjoint_left]; intro q h1 h2; simp [pairs] at h1 h2; rcases h2 with ⟨i, rfl⟩; exact h1 rfl
    have h1 := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)] at h1
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
    have h2 : s * (s - 1) + s = s * s := by
      calc s * (s - 1) + s = s * (s - 1 + 1) := by ring
        _ = s * s := by rw [Nat.sub_add_cancel (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  ·
    constructor
    · rintro ⟨f, hfQ, hfsep⟩
      let cov (j : Fin t) : Finset (Fin s × Fin s) :=
        pairs.filter (fun q => (∃ i, (0 : ℤ) ∉ f j i) ∧
          ∃ z : W, (∀ i, i ≠ q.1 → i ≠ q.2 → z i = 0) ∧ z q.1 ≤ 0 ∧ z q.1 + z q.2 = 0 ∧ ∀ i, z i ∈ f j i)
      have hcov_card : ∀ j : Fin t, (cov j).card ≤ 1 := by
        intro j
        refine Finset.card_le_one.mpr ?_
        intro q1 hq1 q2 hq2
        simp only [cov, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
        rcases hq1 with ⟨_, ⟨i0, hi0⟩, z1, hz1rest, hz1u, hz1uv, hz1m⟩
        rcases hq2 with ⟨_, _, z2, hz2rest, hz2u, hz2uv, hz2m⟩
        have hzz : ∀ i, z1 i = z2 i := by
          intro i
          obtain ⟨v0, hv0⟩ := hfQ j i
          have h1 := hz1m i; have h2 := hz2m i
          rw [hv0, Set.mem_singleton_iff] at h1 h2
          exact h1.trans h2.symm
        have hz1_neg : z1 q1.1 < 0 := by
          by_contra hge
          have h0 : z1 q1.1 = 0 := by omega
          have h1 : z1 q1.2 = 0 := by omega
          have hall0 : z1 i0 = 0 := by
            by_cases hu : i0 = q1.1
            · rw [hu]; exact h0
            · by_cases hv : i0 = q1.2
              · rw [hv]; exact h1
              · exact hz1rest i0 hu hv
          exact hi0 (hall0 ▸ hz1m i0)
        have hu_eq : q1.1 = q2.1 := by
          by_contra hneq
          have h1 : z2 q1.1 < 0 := by rw [← hzz q1.1]; exact hz1_neg
          by_cases h2 : q1.1 = q2.2
          · rw [h2] at h1; omega
          · have := hz2rest q1.1 hneq h2; omega
        have hv_eq : q1.2 = q2.2 := by
          by_contra hneq
          have h1 : 0 < z2 q1.2 := by rw [← hzz q1.2]; omega
          by_cases h2 : q1.2 = q2.1
          · rw [h2] at h1; omega
          · have := hz2rest q1.2 h2 hneq; omega
        exact Prod.ext hu_eq hv_eq
      have hunion : pairs ⊆ Finset.univ.biUnion cov := by
        intro q hq
        have hne_q : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
        obtain ⟨a, hne, hans⟩ := hsingle_ans q.1 q.2 hne_q
        obtain ⟨j, hact, ⟨z, hza, hzm⟩⟩ := hsep_cov (fixed3 s) f hfsep a hne
        obtain ⟨hzrest, hzu, hzuv⟩ := hans z hza
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨j, by simp only [cov, Finset.mem_filter]; exact ⟨hq, hact, z, hzrest, hzu, hzuv, hzm⟩⟩
      calc s * (s - 1) = pairs.card := hcard_pairs.symm
        _ ≤ (Finset.univ.biUnion cov).card := Finset.card_le_card hunion
        _ ≤ ∑ j : Fin t, (cov j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin t, 1 := Finset.sum_le_sum fun j _ => hcov_card j
        _ = t := by simp
    ·
      intro hle
      let eqv : Fin (s * (s - 1)) ≃ {q : Fin s × Fin s // q ∈ pairs} :=
        Fintype.equivOfCardEq (by simp [hcard_pairs])
      refine hpad (fixed3 s) (s * (s - 1)) (fun _ => ⟨0, rfl⟩) hle ?_
      let f0 : Fin (s * (s - 1)) → Menu := fun j i =>
        let q := (eqv j).1
        {if i = q.1 then (-1 : ℤ) else if i = q.2 then 1 else 0}
      refine ⟨f0, fun j i => ⟨_, rfl⟩, fun a => ?_⟩
      rw [hzero_only_iff]
      constructor
      · intro heq j
        have hall0 : ∀ z : W, answers3 s b l a z → z = 0 := (hzero_only_iff a).mpr heq
        constructor
        · rintro ⟨z, hza, hzm⟩
          rw [hall0 z hza] at hzm; exact hzm
        · intro h0; exact ⟨0, hans_zero a, h0⟩
      · intro hall
        by_contra hne
        obtain ⟨u, v, hux, hvy⟩ := perm_exists_inversion a hne
        have huv : u ≠ v := fun h => by rw [h] at hux; omega
        have hmem : (u, v) ∈ pairs := by simp [pairs, huv]
        let j := eqv.symm ⟨(u, v), hmem⟩
        have hj_eq : (eqv j).1 = (u, v) := congrArg Subtype.val (eqv.apply_symm_apply ⟨(u, v), hmem⟩)
        have hacc : accepts3 s b l a (f0 j) := by
          refine ⟨fun i => if i = u then (-1 : ℤ) else if i = v then 1 else 0, hans_dip a u v hux hvy, fun i => ?_⟩
          simp [f0, hj_eq]
        have h0 := (hall j).mp hacc u
        simp [f0, hj_eq] at h0
  ·
    constructor
    · rintro ⟨f, hfQ, hfsep⟩
      let cov (j : Fin t) : Finset (Fin s × Fin s) :=
        pairs.filter (fun q => (∃ i, (0 : ℤ) ∉ f j i) ∧
          ∃ z : W, (∀ i, i ≠ q.1 → i ≠ q.2 → z i = 0) ∧ z q.1 ≤ 0 ∧ z q.1 + z q.2 = 0 ∧ ∀ i, z i ∈ f j i)
      have hcov_card : ∀ j : Fin t, (cov j).card ≤ s - 1 := by
        intro j
        by_cases hact : ∃ i, (0 : ℤ) ∉ f j i
        · rcases hact with ⟨i0, hi0⟩
          have hsign : (∀ x ∈ f j i0, x < 0) ∨ (∀ x ∈ f j i0, 0 < x) := by
            by_contra hboth
            push_neg at hboth
            rcases hboth with ⟨⟨x, hxm, hxge⟩, ⟨y, hym, hyle⟩⟩
            exact hi0 (hfQ j i0 y 0 x hyle hxge hym hxm)
          have hne_card : (Finset.univ.filter (fun v : Fin s => v ≠ i0)).card = s - 1 := by
            have hpart : (Finset.univ : Finset (Fin s)) = insert i0 (Finset.univ.filter (fun v : Fin s => v ≠ i0)) := by
              ext v; simp; tauto
            have h1 := congrArg Finset.card hpart
            rw [Finset.card_insert_of_notMem (by simp)] at h1
            simp only [Finset.card_univ, Fintype.card_fin] at h1
            omega
          rcases hsign with hneg | hpos
          · have hsub : cov j ⊆ (Finset.univ.filter (fun v : Fin s => v ≠ i0)).image (fun v => (i0, v)) := by
              intro q hq
              simp only [cov, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
              rcases hq with ⟨hne, _, z, hzrest, hzu, hzuv, hzm⟩
              have hzi0 : z i0 < 0 := hneg (z i0) (hzm i0)
              have hq1 : q.1 = i0 := by
                by_contra h1
                by_cases h2 : i0 = q.2
                · rw [h2] at hzi0; omega
                · have := hzrest i0 (Ne.symm h1) h2; omega
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨q.2, by rw [← hq1]; exact Ne.symm hne, Prod.ext hq1.symm rfl⟩
            calc (cov j).card ≤ ((Finset.univ.filter (fun v : Fin s => v ≠ i0)).image (fun v => (i0, v))).card :=
                  Finset.card_le_card hsub
              _ ≤ (Finset.univ.filter (fun v : Fin s => v ≠ i0)).card := Finset.card_image_le
              _ = s - 1 := hne_card
          · have hsub : cov j ⊆ (Finset.univ.filter (fun u : Fin s => u ≠ i0)).image (fun u => (u, i0)) := by
              intro q hq
              simp only [cov, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
              rcases hq with ⟨hne, _, z, hzrest, hzu, hzuv, hzm⟩
              have hzi0 : 0 < z i0 := hpos (z i0) (hzm i0)
              have hq2 : q.2 = i0 := by
                by_contra h1
                by_cases h2 : i0 = q.1
                · rw [h2] at hzi0; omega
                · have := hzrest i0 h2 (Ne.symm h1); omega
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨q.1, by rw [← hq2]; exact hne, Prod.ext rfl hq2.symm⟩
            calc (cov j).card ≤ ((Finset.univ.filter (fun u : Fin s => u ≠ i0)).image (fun u => (u, i0))).card :=
                  Finset.card_le_card hsub
              _ ≤ (Finset.univ.filter (fun u : Fin s => u ≠ i0)).card := Finset.card_image_le
              _ = s - 1 := hne_card
        · have hempty : cov j = ∅ := by
            ext q; simp only [cov, Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨_, h, _⟩; exact hact h
          rw [hempty]; simp
      have hunion : pairs ⊆ Finset.univ.biUnion cov := by
        intro q hq
        have hne_q : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
        obtain ⟨a, hne, hans⟩ := hsingle_ans q.1 q.2 hne_q
        obtain ⟨j, hact, ⟨z, hza, hzm⟩⟩ := hsep_cov (interval3 s) f hfsep a hne
        obtain ⟨hzrest, hzu, hzuv⟩ := hans z hza
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨j, by simp only [cov, Finset.mem_filter]; exact ⟨hq, hact, z, hzrest, hzu, hzuv, hzm⟩⟩
      have hle : pairs.card ≤ t * (s - 1) := by
        calc pairs.card ≤ (Finset.univ.biUnion cov).card := Finset.card_le_card hunion
          _ ≤ ∑ j : Fin t, (cov j).card := Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin t, (s - 1) := Finset.sum_le_sum fun j _ => hcov_card j
          _ = t * (s - 1) := by simp
      rw [hcard_pairs] at hle
      have hpos : 0 < s - 1 := by omega
      exact Nat.le_of_mul_le_mul_right hle hpos
    ·
      intro hle
      refine hpad (interval3 s) s (fun _ _ _ _ h1 h2 hx hz => by simp at hx hz ⊢; omega) hle ?_
      let f0 : Fin s → Menu := fun u i => if i = u then {x : ℤ | x ≤ -1} else Set.univ
      refine ⟨f0, ?_, fun a => ?_⟩
      · intro u i x y z hxy hyz hx hz
        dsimp only [f0] at hx hz ⊢
        split_ifs at hx hz ⊢
        · simp at hx hz ⊢; omega
        · trivial
      · rw [hzero_only_iff]
        constructor
        · intro heq u
          have hall0 : ∀ z : W, answers3 s b l a z → z = 0 := (hzero_only_iff a).mpr heq
          constructor
          · rintro ⟨z, hza, hzm⟩; rw [hall0 z hza] at hzm; exact hzm
          · intro h0; exact ⟨0, hans_zero a, h0⟩
        · intro hall
          by_contra hne
          obtain ⟨u, v, hux, hvy⟩ := perm_exists_inversion a hne
          have hacc : accepts3 s b l a (f0 u) := by
            refine ⟨fun i => if i = u then (-1 : ℤ) else if i = v then 1 else 0, hans_dip a u v hux hvy, fun i => ?_⟩
            dsimp only [f0]
            by_cases h : i = u
            · subst h; simp
            · rw [if_neg h]; trivial
          have h0 := (hall u).mp hacc u
          simp [f0] at h0
  ·
    constructor
    · rintro ⟨f, _, hfsep⟩
      by_contra hlt
      have hlt' : t + 1 < s := by omega
      let active : Finset (Fin t) := Finset.univ.filter (fun j => ∃ i, (0 : ℤ) ∉ f j i)
      let bad : Finset (Fin s) := active.image (fun j => if h : ∃ i, (0 : ℤ) ∉ f j i then h.choose else ⟨0, by omega⟩)
      have hbad_card : bad.card ≤ t := by
        calc bad.card ≤ active.card := Finset.card_image_le
          _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_univ active
          _ = t := by simp
      have hgood_card : 2 ≤ (Finset.univ \ bad).card := by
        rw [Finset.card_sdiff, Finset.inter_univ]
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ \ bad).card by omega)
      rw [Finset.mem_sdiff] at hu hv
      obtain ⟨a, hne, hans⟩ := hsingle_ans u v huv
      obtain ⟨j, hact, ⟨z, hza, hzm⟩⟩ := hsep_cov (fun _ => True) f hfsep a hne
      obtain ⟨hzrest, _, _⟩ := hans z hza
      set i0 := hact.choose
      have hi0_bad : i0 ∈ bad := by
        simp only [bad, Finset.mem_image, active, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, hact, by rw [dif_pos hact]⟩
      have hi0_ne_u : i0 ≠ u := fun h => hu.2 (h ▸ hi0_bad)
      have hi0_ne_v : i0 ≠ v := fun h => hv.2 (h ▸ hi0_bad)
      have hz0 : z i0 = 0 := hzrest i0 hi0_ne_u hi0_ne_v
      have hmem : z i0 ∈ f j i0 := hzm i0
      rw [hz0] at hmem
      exact hact.choose_spec hmem
    ·
      intro hle
      refine hpad (fun _ => True) (s - 1) trivial hle ?_
      let f0 : Fin (s - 1) → Menu := fun r i => if i.val = r.val then {x : ℤ | x ≠ 0} else Set.univ
      refine ⟨f0, fun _ => trivial, fun a => ?_⟩
      rw [hzero_only_iff]
      constructor
      · intro heq r
        have hall0 : ∀ z : W, answers3 s b l a z → z = 0 := (hzero_only_iff a).mpr heq
        constructor
        · rintro ⟨z, hza, hzm⟩; rw [hall0 z hza] at hzm; exact hzm
        · intro h0; exact ⟨0, hans_zero a, h0⟩
      · intro hall
        by_contra hne
        obtain ⟨u, v, hux, hvy⟩ := perm_exists_inversion a hne
        have huv : u ≠ v := fun h => by rw [h] at hux; omega
        have hlt_one : u.val < s - 1 ∨ v.val < s - 1 := by
          have : u.val ≠ v.val := fun h => huv (Fin.ext h); omega
        rcases hlt_one with hu | hv
        · let r : Fin (s - 1) := ⟨u.val, hu⟩
          have hacc : accepts3 s b l a (f0 r) := by
            refine ⟨fun i => if i = u then (-1 : ℤ) else if i = v then 1 else 0, hans_dip a u v hux hvy, fun i => ?_⟩
            dsimp only [f0]
            by_cases h : i.val = r.val
            · have hi : i = u := Fin.ext h
              rw [if_pos h, hi]; simp
            · rw [if_neg h]; trivial
          have h0 := (hall r).mp hacc u
          simp [f0, r] at h0
        · let r : Fin (s - 1) := ⟨v.val, hv⟩
          have hacc : accepts3 s b l a (f0 r) := by
            refine ⟨fun i => if i = u then (-1 : ℤ) else if i = v then 1 else 0, hans_dip a u v hux hvy, fun i => ?_⟩
            dsimp only [f0]
            by_cases h : i.val = r.val
            · have hi : i = v := Fin.ext h
              rw [if_pos h, hi, if_neg huv.symm, if_pos rfl]; simp
            · rw [if_neg h]; trivial
          have h0 := (hall r).mp hacc v
          simp [f0, r] at h0


lemma ite_dec_eq {α : Type*} (P : Prop) (d1 d2 : Decidable P) (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b := by
  rw [Subsingleton.elim d1 d2]

end PEqualNP.Outside.L_lib_2350_aux

theorem PEqualNP.Outside.L_lib_2350 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : ℕ, 2 ≤ s → 0 < b → 2 ≤ l →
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
  let J := Fin s
  let P := (Equiv.Perm J) × (Equiv.Perm J)
  let W := J → ℤ
  let answers := fun (a : P) (z : W) =>
    fits (fun h => if a.2 (a.1.symm h.1) = h.2 then z (a.1.symm h.1) else 0)
  let Menu := J → Set ℤ
  let accepts := fun (a : P) (m : Menu) => ∃ z : W, answers a z ∧ ∀ i, z i ∈ m i
  let sep := fun (Q : Menu → Prop) (t : ℕ) =>
    ∃ f : Fin t → Menu, (∀ j, Q (f j)) ∧ ∀ a : P,
      (∀ z : W, answers a z → z = 0) ↔ (∀ j, accepts a (f j) ↔ ∀ i, (0 : ℤ) ∈ f j i)
  let fixed := fun (m : Menu) => ∀ i, ∃ v : ℤ, m i = {v}
  let interval := fun (m : Menu) => ∀ i (x y z : ℤ),
    x ≤ y → y ≤ z → x ∈ m i → z ∈ m i → y ∈ m i
  ∀ t : ℕ, (sep fixed t ↔ s*(s-1) ≤ t) ∧
    (sep interval t ↔ s ≤ t) ∧ (sep (fun _ => True) t ↔ s-1 ≤ t)) := by
  intro s b l hs hb hl p D mesh C legal rim step hx vy around F V fits J P W answers Menu accepts sep fixed interval t
  have hstep_eq : step = PEqualNP.Outside.L_lib_2350_aux.step3 := by
    funext a c
    exact PEqualNP.Outside.L_lib_2350_aux.ite_dec_eq _ _ _ _ _
  have haround_eq : around = PEqualNP.Outside.L_lib_2350_aux.around3 l := by
    funext f x y
    dsimp only [around, hx, vy, PEqualNP.Outside.L_lib_2350_aux.around3,
      PEqualNP.Outside.L_lib_2350_aux.hx3, PEqualNP.Outside.L_lib_2350_aux.vy3]
    rw [hstep_eq]
  have hfits_eq : fits = PEqualNP.Outside.L_lib_2350_aux.fits3 s b l := by
    funext w
    dsimp only [fits, legal, rim, mesh, D, p, PEqualNP.Outside.L_lib_2350_aux.fits3]
    rw [haround_eq]
  have hans_eq : answers = PEqualNP.Outside.L_lib_2350_aux.answers3 s b l := by
    funext a z
    dsimp only [answers, PEqualNP.Outside.L_lib_2350_aux.answers3]
    rw [hfits_eq]
    congr 1; funext h
    exact PEqualNP.Outside.L_lib_2350_aux.ite_dec_eq _ _ _ _ _
  have hacc_eq : accepts = PEqualNP.Outside.L_lib_2350_aux.accepts3 s b l := by
    funext a m
    dsimp only [accepts, PEqualNP.Outside.L_lib_2350_aux.accepts3]
    rw [hans_eq]
  have hsep_eq : sep = PEqualNP.Outside.L_lib_2350_aux.sep3 s b l := by
    funext Q t'
    dsimp only [sep, PEqualNP.Outside.L_lib_2350_aux.sep3]
    rw [hans_eq, hacc_eq]
  have hfixed_eq : fixed = PEqualNP.Outside.L_lib_2350_aux.fixed3 s := rfl
  have hint_eq : interval = PEqualNP.Outside.L_lib_2350_aux.interval3 s := rfl
  rw [hsep_eq, hfixed_eq, hint_eq]
  exact PEqualNP.Outside.L_lib_2350_aux.main_proof_2350 s b l hs hb hl t
