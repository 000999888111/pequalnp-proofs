import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_602

open Finset

def Cl {α : Type*} (p : α → α) (X : Finset α) : Prop := ∀ i, i ∈ X ↔ p i ∈ X

noncomputable def cnt {α : Type*} (a b : α → α) (X : Finset α) : ℕ :=
  (@ite ℕ (Cl a X) (Classical.propDecidable _) 1 0) + (@ite ℕ (Cl b X) (Classical.propDecidable _) 1 0)

def IsM {α : Type*} (p : Equiv.Perm α) : Prop := (∀ i, p (p i) = i) ∧ ∀ i, p i ≠ i

theorem cl_pair {α : Type*} [DecidableEq α] {p : Equiv.Perm α} (hp : IsM p) {x y : α} (hxy : x ≠ y) :
    Cl p {x, y} ↔ p x = y := by
  constructor
  · intro h
    have h1 := (h x).1 (Finset.mem_insert_self x {y})
    rw [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (hp.2 x)
    · exact h1
  · intro h i
    have h' : p y = x := by rw [← h, hp.1]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr h
      · exact Or.inl h'
    · rintro (h1 | h1)
      · right
        have := hp.1 i
        rw [h1, h] at this
        exact this.symm
      · left
        have := hp.1 i
        rw [h1, h'] at this
        exact this.symm

theorem local_struct {α : Type*} [DecidableEq α] {a1 a2 b1 b2 : Equiv.Perm α} (ha1 : IsM a1) (ha2 : IsM a2) (hb1 : IsM b1)
    (hb2 : IsM b2) (hE : ∀ X : Finset α, X.card = 2 → cnt a1 a2 X = cnt b1 b2 X) (x : α) :
    (b1 x = a1 x ∧ b2 x = a2 x) ∨ (b1 x = a2 x ∧ b2 x = a1 x) := by
  have n1 : x ≠ a1 x := (ha1.2 x).symm
  have n2 : x ≠ a2 x := (ha2.2 x).symm
  have h1 := hE {x, a1 x} (Finset.card_pair n1)
  have h2 := hE {x, a2 x} (Finset.card_pair n2)
  unfold cnt at h1 h2
  rw [propext (cl_pair ha1 n1), propext (cl_pair ha2 n1), propext (cl_pair hb1 n1),
    propext (cl_pair hb2 n1)] at h1
  rw [propext (cl_pair ha1 n2), propext (cl_pair ha2 n2), propext (cl_pair hb1 n2),
    propext (cl_pair hb2 n2)] at h2
  by_cases c : a1 x = a2 x
  · left
    rw [← c] at h1
    by_cases d1 : b1 x = a1 x
    · by_cases d2 : b2 x = a1 x
      · exact ⟨d1, d2.trans c⟩
      · simp [d1, d2] at h1
    · by_cases d2 : b2 x = a1 x
      · simp [d1, d2] at h1
      · simp [d1, d2] at h1
  · by_cases d1 : b1 x = a1 x
    · left
      have d3 : b1 x ≠ a2 x := fun h => c (d1.symm.trans h)
      by_cases d4 : b2 x = a2 x
      · exact ⟨d1, d4⟩
      · simp [d3, d4] at h2
    · right
      by_cases d2 : b2 x = a1 x
      · have d4 : b2 x ≠ a2 x := fun h => c (d2.symm.trans h)
        by_cases d3 : b1 x = a2 x
        · exact ⟨d3, d2⟩
        · simp [d3, d4] at h2
      · simp [Ne.symm c, d1, d2] at h1

def TT {α : Type*} (a1 a2 c1 c2 : Equiv.Perm α) (x : α) : Prop := c1 x = a1 x ∧ c2 x = a2 x ∧ a1 x ≠ a2 x

theorem TT_prop {α : Type*} {a1 a2 c1 c2 : Equiv.Perm α} (ha1 : IsM a1) (ha2 : IsM a2) (hc1 : IsM c1)
    (hc2 : IsM c2) (hL : ∀ x, (c1 x = a1 x ∧ c2 x = a2 x) ∨ (c1 x = a2 x ∧ c2 x = a1 x)) {x : α}
    (hx : TT a1 a2 c1 c2 x) : TT a1 a2 c1 c2 (a1 x) ∧ TT a1 a2 c1 c2 (a2 x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  constructor
  · have e1 : c1 (a1 x) = a1 (a1 x) := by rw [ha1.1, ← h1, hc1.1]
    have e3 : a1 (a1 x) ≠ a2 (a1 x) := by
      rw [ha1.1]
      intro h
      apply h3
      have := congrArg a2 h
      rw [ha2.1] at this
      exact this.symm
    rcases hL (a1 x) with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exact ⟨e1, d2, e3⟩
    · exact absurd (e1.symm.trans d1) e3
  · have e2 : c2 (a2 x) = a2 (a2 x) := by rw [ha2.1, ← h2, hc2.1]
    have e3 : a1 (a2 x) ≠ a2 (a2 x) := by
      rw [ha2.1]
      intro h
      apply h3
      have := congrArg a1 h
      rw [ha1.1] at this
      exact this.symm
    rcases hL (a2 x) with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exact ⟨d1, e2, e3⟩
    · exact absurd (d2.symm.trans e2) e3

theorem cl4 {α : Type*} [DecidableEq α] {p : Equiv.Perm α} (hp : IsM p) {S T : α → Prop} (hST : ∀ i, S i → ¬ T i)
    (hS : ∀ i, S i → S (p i)) (hT : ∀ i, T i → T (p i)) {x x' y y' : α}
    (hx : S x) (hx' : S x') (hy : T y) (hy' : T y') :
    Cl p {x, x', y, y'} ↔ (p x = x' ∧ p y = y') := by
  constructor
  · intro h
    have h1 := (h x).1 (by simp)
    have h2 := (h y).1 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | h1 | h1 | h1
      · exact absurd h1 (hp.2 x)
      · exact h1
      · have := hS x hx
        rw [h1] at this
        exact absurd hy (hST _ this)
      · have := hS x hx
        rw [h1] at this
        exact absurd hy' (hST _ this)
    · rcases h2 with h2 | h2 | h2 | h2
      · have := hT y hy
        rw [h2] at this
        exact absurd this (hST _ hx)
      · have := hT y hy
        rw [h2] at this
        exact absurd this (hST _ hx')
      · exact absurd h2 (hp.2 y)
      · exact h2
  · rintro ⟨h1, h2⟩ i
    have h1' : p x' = x := by rw [← h1, hp.1]
    have h2' : p y' = y := by rw [← h2, hp.1]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> simp [h1, h2, h1', h2']
    · rintro (h | h | h | h)
      · right; left; rw [← hp.1 i, h, h1]
      · left; rw [← hp.1 i, h, h1']
      · right; right; right; rw [← hp.1 i, h, h2]
      · right; right; left; rw [← hp.1 i, h, h2']

theorem four {α : Type*} [DecidableEq α] {a1 a2 b1 b2 : Equiv.Perm α} (ha1 : IsM a1) (ha2 : IsM a2) (hb1 : IsM b1)
    (hb2 : IsM b2) (hL : ∀ x, (b1 x = a1 x ∧ b2 x = a2 x) ∨ (b1 x = a2 x ∧ b2 x = a1 x))
    {x x' y y' : α} (hx : TT a1 a2 b1 b2 x) (hx' : x' = a1 x ∨ x' = a2 x)
    (hy : TT a1 a2 b2 b1 y) (hy' : y' = a1 y ∨ y' = a2 y) :
    ({x, x', y, y'} : Finset α).card = 4 ∧
      cnt a1 a2 {x, x', y, y'} ≠ cnt b1 b2 {x, x', y, y'} := by
  have hL' : ∀ x, (b2 x = a1 x ∧ b1 x = a2 x) ∨ (b2 x = a2 x ∧ b1 x = a1 x) :=
    fun x => (hL x).symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
  have hST : ∀ i, TT a1 a2 b1 b2 i → ¬ TT a1 a2 b2 b1 i := by
    intro i h h'
    exact h.2.2 (h.1.symm.trans h'.2.1)
  have pS := fun i (h : TT a1 a2 b1 b2 i) => TT_prop ha1 ha2 hb1 hb2 hL h
  have pT := fun i (h : TT a1 a2 b2 b1 i) => TT_prop ha1 ha2 hb2 hb1 hL' h
  have sx' : TT a1 a2 b1 b2 x' := by
    rcases hx' with rfl | rfl
    · exact (pS x hx).1
    · exact (pS x hx).2
  have sy' : TT a1 a2 b2 b1 y' := by
    rcases hy' with rfl | rfl
    · exact (pT y hy).1
    · exact (pT y hy).2
  have c1 := cl4 ha1 hST (fun i h => (pS i h).1) (fun i h => (pT i h).1) hx sx' hy sy'
  have c2 := cl4 ha2 hST (fun i h => (pS i h).2) (fun i h => (pT i h).2) hx sx' hy sy'
  have c3 := cl4 hb1 hST (fun i h => by rw [h.1]; exact (pS i h).1)
    (fun i h => by rw [h.2.1]; exact (pT i h).2) hx sx' hy sy'
  have c4 := cl4 hb2 hST (fun i h => by rw [h.2.1]; exact (pS i h).2)
    (fun i h => by rw [h.1]; exact (pT i h).1) hx sx' hy sy'
  constructor
  · have nxx : x ≠ x' := by
      rcases hx' with rfl | rfl
      · exact (ha1.2 x).symm
      · exact (ha2.2 x).symm
    have nyy : y ≠ y' := by
      rcases hy' with rfl | rfl
      · exact (ha1.2 y).symm
      · exact (ha2.2 y).symm
    have nxy : ∀ z z', TT a1 a2 b1 b2 z → TT a1 a2 b2 b1 z' → z ≠ z' := by
      intro z z' hz hz' h
      rw [h] at hz
      exact hST _ hz hz'
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair nyy]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨nxy _ _ sx' hy, nxy _ _ sx' sy'⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨nxx, nxy _ _ hx hy, nxy _ _ hx sy'⟩
  · unfold cnt
    rw [propext c1, propext c2, propext c3, propext c4, hx.1, hx.2.1, hy.1, hy.2.1]
    have n1 := hx.2.2
    have n2 := hy.2.2
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp [n1, n2, Ne.symm n1, Ne.symm n2]

def E4 {α : Type*} [DecidableEq α] (a1 a2 : Equiv.Perm α) (v : α) : Finset (Finset α) :=
  {{v, a1 v}, {v, a2 v}, {a2 v, a1 (a2 v)}, {a1 v, a2 (a1 v)}}

theorem fne {α : Type*} {s t : Finset α} {z : α} (h1 : z ∈ s) (h2 : z ∉ t) : s ≠ t := fun h => h2 (h ▸ h1)

theorem E4_card {α : Type*} [DecidableEq α] {a1 a2 : Equiv.Perm α} (ha1 : IsM a1) (ha2 : IsM a2) {v : α} (h : a1 v ≠ a2 v) :
    (E4 a1 a2 v).card = 4 := by
  have f1 : a1 v ≠ v := ha1.2 v
  have f2 : a2 v ≠ v := ha2.2 v
  have f4 : a1 (a2 v) ≠ v := by
    intro h'
    apply h
    have := congrArg a1 h'
    rw [ha1.1] at this
    exact this.symm
  have f5 : a2 (a1 v) ≠ v := by
    intro h'
    apply h
    have := congrArg a2 h'
    rw [ha2.1] at this
    exact this
  have f6 : a2 (a1 v) ≠ a2 v := by
    intro h'
    apply f1
    have := congrArg a2 h'
    rw [ha2.1, ha2.1] at this
    exact this
  have nv2 : v ∉ ({a2 v, a1 (a2 v)} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm f2, Ne.symm f4⟩
  have nv3 : v ∉ ({a1 v, a2 (a1 v)} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm f1, Ne.symm f5⟩
  have mv : ∀ w : α, v ∈ ({v, w} : Finset α) := fun w => Finset.mem_insert_self v {w}
  unfold E4
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · refine fne (z := a2 v) (Finset.mem_insert_self _ _) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h, Ne.symm f6⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fne (mv _) nv2, fne (mv _) nv3⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fne (z := a1 v) (by simp) ?_, fne (mv _) nv2, fne (mv _) nv3⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨f1, h⟩

theorem E4_mem {α : Type*} [DecidableEq α] {a1 a2 c1 c2 : Equiv.Perm α} (ha1 : IsM a1) (ha2 : IsM a2) (hc1 : IsM c1)
    (hc2 : IsM c2) (hL : ∀ x, (c1 x = a1 x ∧ c2 x = a2 x) ∨ (c1 x = a2 x ∧ c2 x = a1 x)) {v : α}
    (hv : TT a1 a2 c1 c2 v) : ∀ e ∈ E4 a1 a2 v, ∃ x x', e = {x, x'} ∧ TT a1 a2 c1 c2 x ∧
      TT a1 a2 c1 c2 x' ∧ (x' = a1 x ∨ x' = a2 x) := by
  have p := TT_prop ha1 ha2 hc1 hc2 hL hv
  intro e he
  unfold E4 at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨v, a1 v, rfl, hv, p.1, Or.inl rfl⟩
  · exact ⟨v, a2 v, rfl, hv, p.2, Or.inr rfl⟩
  · exact ⟨a2 v, a1 (a2 v), rfl, p.2, (TT_prop ha1 ha2 hc1 hc2 hL p.2).1, Or.inl rfl⟩
  · exact ⟨a1 v, a2 (a1 v), rfl, p.1, (TT_prop ha1 ha2 hc1 hc2 hL p.1).2, Or.inr rfl⟩

theorem part1_gen {α : Type*} [Fintype α] [DecidableEq α] (a1 a2 b1 b2 : Equiv.Perm α)
    (ha1 : IsM a1) (ha2 : IsM a2) (hb1 : IsM b1) (hb2 : IsM b2)
    (hE : ∀ X : Finset α, X.card = 2 → cnt a1 a2 X = cnt b1 b2 X)
    (hn1 : ¬(a1 = b1 ∧ a2 = b2)) (hn2 : ¬(a1 = b2 ∧ a2 = b1))
    {dp : DecidablePred (fun X : Finset α => X.card = 4 ∧ cnt a1 a2 X ≠ cnt b1 b2 X)} :
    16 ≤ (Finset.univ.filter (fun X : Finset α => X.card = 4 ∧ cnt a1 a2 X ≠ cnt b1 b2 X)).card := by
  have hL := local_struct ha1 ha2 hb1 hb2 hE
  have hL' : ∀ x, (b2 x = a1 x ∧ b1 x = a2 x) ∨ (b2 x = a2 x ∧ b1 x = a1 x) :=
    fun x => (hL x).symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
  have hv : ∃ v, TT a1 a2 b1 b2 v := by
    by_contra hcon
    apply hn2
    have : ∀ x, b1 x = a2 x ∧ b2 x = a1 x := by
      intro x
      rcases hL x with ⟨d1, d2⟩ | ⟨d1, d2⟩
      · have c : a1 x = a2 x := by
          by_contra c
          exact hcon ⟨x, d1, d2, c⟩
        exact ⟨d1.trans c, d2.trans c.symm⟩
      · exact ⟨d1, d2⟩
    exact ⟨Equiv.ext (fun x => (this x).2.symm), Equiv.ext (fun x => (this x).1.symm)⟩
  have hu : ∃ u, TT a1 a2 b2 b1 u := by
    by_contra hcon
    apply hn1
    have : ∀ x, b1 x = a1 x ∧ b2 x = a2 x := by
      intro x
      rcases hL x with ⟨d1, d2⟩ | ⟨d1, d2⟩
      · exact ⟨d1, d2⟩
      · have c : a1 x = a2 x := by
          by_contra c
          exact hcon ⟨x, d2, d1, c⟩
        exact ⟨d1.trans c.symm, d2.trans c⟩
    exact ⟨Equiv.ext (fun x => (this x).1.symm), Equiv.ext (fun x => (this x).2.symm)⟩
  obtain ⟨v, hv⟩ := hv
  obtain ⟨u, hu⟩ := hu
  have hST : ∀ i, TT a1 a2 b1 b2 i → ¬ TT a1 a2 b2 b1 i := by
    intro i h h'
    exact h.2.2 (h.1.symm.trans h'.2.1)
  have m1 := E4_mem ha1 ha2 hb1 hb2 hL hv
  have m2 := E4_mem ha1 ha2 hb2 hb1 hL' hu
  have s1 : ∀ e ∈ E4 a1 a2 v, ∀ z ∈ e, TT a1 a2 b1 b2 z := by
    intro e he z hz
    obtain ⟨x, x', rfl, hx, hx', -⟩ := m1 e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hx'
  have s2 : ∀ f ∈ E4 a1 a2 u, ∀ z ∈ f, TT a1 a2 b2 b1 z := by
    intro f hf z hz
    obtain ⟨y, y', rfl, hy, hy', -⟩ := m2 f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hy
    · exact hy'
  calc 16 = (E4 a1 a2 v ×ˢ E4 a1 a2 u).card := by
        rw [Finset.card_product, E4_card ha1 ha2 hv.2.2, E4_card ha1 ha2 hu.2.2]
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (fun p => p.1 ∪ p.2)
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_product] at hp
        obtain ⟨x, x', he, hx, -, hx'⟩ := m1 _ hp.1
        obtain ⟨y, y', hf, hy, -, hy'⟩ := m2 _ hp.2
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show (p.1 ∪ p.2).card = 4 ∧ cnt a1 a2 (p.1 ∪ p.2) ≠ cnt b1 b2 (p.1 ∪ p.2)
        rw [he, hf, Finset.insert_union, Finset.singleton_union]
        exact four ha1 ha2 hb1 hb2 hL hx hx' hy hy'
      · intro p hp p' hp' h
        rw [Finset.mem_coe, Finset.mem_product] at hp hp'
        have h' : p.1 ∪ p.2 = p'.1 ∪ p'.2 := h
        have k1 : p.1 = p'.1 := by
          ext z
          constructor
          · intro hz
            have : z ∈ p'.1 ∪ p'.2 := h' ▸ Finset.mem_union_left _ hz
            rcases Finset.mem_union.1 this with h1 | h1
            · exact h1
            · exact absurd (s2 _ hp'.2 z h1) (hST z (s1 _ hp.1 z hz))
          · intro hz
            have : z ∈ p.1 ∪ p.2 := h' ▸ Finset.mem_union_left _ hz
            rcases Finset.mem_union.1 this with h1 | h1
            · exact h1
            · exact absurd (s2 _ hp.2 z h1) (hST z (s1 _ hp'.1 z hz))
        have k2 : p.2 = p'.2 := by
          ext z
          constructor
          · intro hz
            have : z ∈ p'.1 ∪ p'.2 := h' ▸ Finset.mem_union_right _ hz
            rcases Finset.mem_union.1 this with h1 | h1
            · exact absurd (s2 _ hp.2 z hz) (hST z (s1 _ hp'.1 z h1))
            · exact h1
          · intro hz
            have : z ∈ p.1 ∪ p.2 := h' ▸ Finset.mem_union_right _ hz
            rcases Finset.mem_union.1 this with h1 | h1
            · exact absurd (s2 _ hp'.2 z hz) (hST z (s1 _ hp.1 z h1))
            · exact h1
        exact Prod.ext k1 k2

theorem cnt_congr {α β : Type*} {a b : α → α} {a' b' : β → β} {X : Finset α} {Y : Finset β}
    (h1 : Cl a X ↔ Cl a' Y) (h2 : Cl b X ↔ Cl b' Y) : cnt a b X = cnt a' b' Y := by
  unfold cnt; rw [propext h1, propext h2]

def conj {W α : Type*} (τ : W ≃ α) (p : Equiv.Perm W) : Equiv.Perm α := (τ.symm.trans p).trans τ

theorem conj_apply {W α : Type*} (τ : W ≃ α) (p : Equiv.Perm W) (x : α) :
    conj τ p x = τ (p (τ.symm x)) := rfl

theorem IsM_conj {W α : Type*} (τ : W ≃ α) {p : Equiv.Perm W} (hp : IsM p) : IsM (conj τ p) := by
  refine ⟨fun i => ?_, fun i h => ?_⟩
  · simp only [conj_apply, Equiv.symm_apply_apply, hp.1, Equiv.apply_symm_apply]
  · rw [conj_apply] at h
    exact hp.2 (τ.symm i) ((Equiv.eq_symm_apply τ).2 h)

theorem Cl_conj {W α : Type*} (τ : W ≃ α) (p : Equiv.Perm W) (X : Finset α) :
    Cl (conj τ p) X ↔ Cl p (X.map τ.symm.toEmbedding) := by
  simp only [Cl, Finset.mem_map_equiv, Equiv.symm_symm, conj_apply]
  constructor
  · intro h j
    have := h (τ j)
    simpa using this
  · intro h i
    have := h (τ.symm i)
    simpa using this

theorem cnt_conj {W α : Type*} (τ : W ≃ α) (a b : Equiv.Perm W) (X : Finset α) :
    cnt (conj τ a) (conj τ b) X = cnt a b (X.map τ.symm.toEmbedding) :=
  cnt_congr (Cl_conj τ a X) (Cl_conj τ b X)

theorem conj_inj {W α : Type*} (τ : W ≃ α) {p p' : Equiv.Perm W} (h : conj τ p = conj τ p') :
    p = p' := by
  ext y
  have := congrArg (fun f : Equiv.Perm α => τ.symm (f (τ y))) h
  simpa [conj_apply] using this

theorem binom_step (i b : ℕ) (hb : i + 2 ≤ b) (h3 : 3 ≤ b) :
    b * ((2*i+5) * (2*i+6)) ≤ (i+1) * ((2*b+4) * (2*b+3)) := by
  have h1 : ((i:ℤ) + 1) ≤ b := by exact_mod_cast (by omega : i + 1 ≤ b)
  have h2 : (3:ℤ) ≤ ((i:ℤ)+1) * b := by nlinarith
  have h4 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  zify
  nlinarith [h4]

theorem binom_half (n : ℕ) (hn : 3 ≤ n) (i : ℕ) (hi : 2 * i ≤ n) :
    (2*n+8).choose 4 * n.choose i ≤ (2*n+8).choose (2*i+4) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ih' := ih (by omega)
    obtain ⟨b, rfl⟩ : ∃ b, n = i + b := ⟨n - i, by omega⟩
    have e1 : (i+b).choose (i+1) * (i+1) = (i+b).choose i * b := by
      rw [Nat.choose_succ_right_eq]; congr 1; omega
    have e2 : (2*(i+b)+8).choose (2*i+5) * (2*i+5) = (2*(i+b)+8).choose (2*i+4) * (2*b+4) := by
      rw [show 2*i+5 = (2*i+4)+1 by ring, Nat.choose_succ_right_eq]; congr 1; omega
    have e3 : (2*(i+b)+8).choose (2*i+6) * (2*i+6) = (2*(i+b)+8).choose (2*i+5) * (2*b+3) := by
      rw [show 2*i+6 = (2*i+5)+1 by ring, Nat.choose_succ_right_eq]; congr 1; omega
    have hs := binom_step i b (by omega) (by omega)
    rw [show 2*(i+1)+4 = 2*i+6 by ring]
    have hpos : 0 < (i+1)*((2*i+5)*(2*i+6)) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc (2*(i+b)+8).choose 4 * (i+b).choose (i+1) * ((i+1)*((2*i+5)*(2*i+6)))
        = (2*(i+b)+8).choose 4 * ((i+b).choose (i+1) * (i+1)) * ((2*i+5)*(2*i+6)) := by ring
      _ = ((2*(i+b)+8).choose 4 * (i+b).choose i) * (b * ((2*i+5)*(2*i+6))) := by rw [e1]; ring
      _ ≤ (2*(i+b)+8).choose (2*i+4) * (b * ((2*i+5)*(2*i+6))) := Nat.mul_le_mul_right _ ih'
      _ ≤ (2*(i+b)+8).choose (2*i+4) * ((i+1) * ((2*b+4)*(2*b+3))) := Nat.mul_le_mul_left _ hs
      _ = ((2*(i+b)+8).choose (2*i+4) * (2*b+4)) * (2*b+3) * (i+1) := by ring
      _ = ((2*(i+b)+8).choose (2*i+5) * (2*i+5)) * (2*b+3) * (i+1) := by rw [e2]
      _ = ((2*(i+b)+8).choose (2*i+5) * (2*b+3)) * (2*i+5) * (i+1) := by ring
      _ = ((2*(i+b)+8).choose (2*i+6) * (2*i+6)) * (2*i+5) * (i+1) := by rw [e3]
      _ = (2*(i+b)+8).choose (2*i+6) * ((i+1)*((2*i+5)*(2*i+6))) := by ring

theorem binom (n i : ℕ) (hn : 3 ≤ n) :
    (2*n+8).choose 4 * n.choose i ≤ (2*n+8).choose (2*i+4) := by
  by_cases hi : n < i
  · rw [Nat.choose_eq_zero_of_lt hi]; simp
  by_cases h2 : 2 * i ≤ n
  · exact binom_half n hn i h2
  · have hj := binom_half n hn (n - i) (by omega)
    rw [Nat.choose_symm (by omega : i ≤ n)] at hj
    rw [← Nat.choose_symm (by omega : 2*i+4 ≤ 2*n+8), show 2*n+8 - (2*i+4) = 2*(n-i)+4 by omega]
    exact hj

theorem avg {W α : Type*} [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
    (e : W ≃ α) (P : Finset W → Prop) [DecidablePred P] (K c : ℝ)
    (hP : ∀ k, K * (∑ Z : Finset W, if Z.card = k ∧ P Z then (1:ℝ) else 0) ≤
      c * ((Fintype.card α).choose k : ℝ))
    (w : Finset α → ℝ) (hw0 : ∀ X, 0 ≤ w X) :
    ∃ τ : W ≃ α, K * (∑ X : Finset α, if P (X.map τ.symm.toEmbedding) then w X else 0) ≤
      c * Finset.univ.sum w := by
  set n := Fintype.card α with hn
  have hcardE : Fintype.card (W ≃ α) = n.factorial := by
    rw [Fintype.card_equiv e, Fintype.card_congr e]
  set N : Finset α → ℝ := fun X => ∑ τ : W ≃ α, if P (X.map τ.symm.toEmbedding) then (1:ℝ) else 0
    with hNdef
  have hN : ∀ X X' : Finset α, X.card = X'.card → N X' = N X := by
    intro X X' h
    have hc : Fintype.card {x // x ∈ X} = Fintype.card {x // x ∈ X'} := by
      rw [Fintype.card_coe, Fintype.card_coe, h]
    let e0 : {x // x ∈ X} ≃ {x // x ∈ X'} := Fintype.equivOfCardEq hc
    let π : Equiv.Perm α := e0.extendSubtype
    have hπ : ∀ x, π x ∈ X' ↔ x ∈ X := by
      intro x
      by_cases hx : x ∈ X
      · exact ⟨fun _ => hx, fun _ => Equiv.extendSubtype_mem e0 x hx⟩
      · exact ⟨fun h' => absurd h' (Equiv.extendSubtype_not_mem e0 x hx), fun h' => absurd h' hx⟩
    let E : (W ≃ α) ≃ (W ≃ α) :=
      ⟨fun τ => τ.trans π.symm, fun τ => τ.trans π, fun τ => by ext; simp, fun τ => by ext; simp⟩
    have key : ∀ τ : W ≃ α, X'.map τ.symm.toEmbedding = X.map (E τ).symm.toEmbedding := by
      intro τ; ext y
      simp only [Finset.mem_map_equiv, Equiv.symm_symm]
      show τ y ∈ X' ↔ π.symm (τ y) ∈ X
      rw [← hπ (π.symm (τ y)), Equiv.apply_symm_apply]
    simp only [hNdef, key]
    exact Equiv.sum_comp E (fun τ => if P (X.map τ.symm.toEmbedding) then (1:ℝ) else 0)
  have hcount : ∀ X : Finset α, (n.choose X.card : ℝ) * N X =
      (n.factorial : ℝ) * ∑ Z : Finset W, if Z.card = X.card ∧ P Z then (1:ℝ) else 0 := by
    intro X
    have h1 : ∑ X' : Finset α, (if X'.card = X.card then N X' else 0) =
        (n.choose X.card : ℝ) * N X := by
      have : ∀ X' : Finset α, (if X'.card = X.card then N X' else 0) =
          (if X'.card = X.card then (1:ℝ) else 0) * N X := by
        intro X'
        by_cases h : X'.card = X.card
        · simp only [h, ↓reduceIte, one_mul, hN X X' h.symm]
        · simp only [h, ↓reduceIte, zero_mul]
      rw [Finset.sum_congr rfl (fun X' _ => this X'), ← Finset.sum_mul, Finset.sum_boole]
      congr 2
      rw [univ_filter_card_eq, Finset.card_powersetCard, Finset.card_univ]
    have h2 : ∑ X' : Finset α, (if X'.card = X.card then N X' else 0) =
        (n.factorial : ℝ) * ∑ Z : Finset W, if Z.card = X.card ∧ P Z then (1:ℝ) else 0 := by
      have h3 : ∀ X' : Finset α, (if X'.card = X.card then N X' else 0) =
          ∑ τ : W ≃ α, if X'.card = X.card ∧ P (X'.map τ.symm.toEmbedding) then (1:ℝ) else 0 := by
        intro X'
        by_cases h : X'.card = X.card
        · simp only [hNdef, h, true_and, ↓reduceIte]
        · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl (fun X' _ => h3 X'), Finset.sum_comm]
      have h4 : ∀ τ : W ≃ α, (∑ X' : Finset α,
          if X'.card = X.card ∧ P (X'.map τ.symm.toEmbedding) then (1:ℝ) else 0) =
          ∑ Z : Finset W, if Z.card = X.card ∧ P Z then (1:ℝ) else 0 := by
        intro τ
        rw [← Equiv.sum_comp τ.symm.finsetCongr]
        simp only [Equiv.finsetCongr_apply, Finset.card_map]
      rw [Finset.sum_congr rfl (fun τ _ => h4 τ), Finset.sum_const, Finset.card_univ, hcardE,
        nsmul_eq_mul]
    rw [← h1, h2]
  have hK : ∀ X : Finset α, K * N X ≤ c * n.factorial := by
    intro X
    have hpos : (0:ℝ) < n.choose X.card := by exact_mod_cast Nat.choose_pos (Finset.card_le_univ X)
    have hf : (0:ℝ) ≤ n.factorial := by positivity
    have h1 := hcount X
    have h2 := hP X.card
    refine le_of_mul_le_mul_right ?_ hpos
    calc K * N X * n.choose X.card
        = n.factorial * (K * ∑ Z : Finset W, if Z.card = X.card ∧ P Z then (1:ℝ) else 0) := by
          linear_combination K * h1
      _ ≤ n.factorial * (c * n.choose X.card) := mul_le_mul_of_nonneg_left h2 hf
      _ = c * n.factorial * n.choose X.card := by ring
  have hsum : ∑ τ : W ≃ α, K * (∑ X : Finset α, if P (X.map τ.symm.toEmbedding) then w X else 0) ≤
      ∑ τ : W ≃ α, c * Finset.univ.sum w := by
    have h1 : ∑ τ : W ≃ α, K * (∑ X : Finset α, if P (X.map τ.symm.toEmbedding) then w X else 0) =
        ∑ X : Finset α, w X * (K * N X) := by
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro X _
      simp only [hNdef, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      split_ifs <;> ring
    rw [h1, Finset.sum_const, Finset.card_univ, hcardE, nsmul_eq_mul]
    calc ∑ X : Finset α, w X * (K * N X) ≤ ∑ X : Finset α, w X * (c * n.factorial) :=
          Finset.sum_le_sum (fun X _ => mul_le_mul_of_nonneg_left (hK X) (hw0 X))
      _ = n.factorial * (c * Finset.univ.sum w) := by rw [← Finset.sum_mul]; ring
  have : Nonempty (W ≃ α) := ⟨e⟩
  obtain ⟨τ, -, hτ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨τ, hτ⟩

abbrev L3 := Bool × Bool × Bool

def fx : L3 → L3 := fun t => (!t.1, t.2.1, t.2.2)
def fy : L3 → L3 := fun t => (t.1, !t.2.1, t.2.2)
def g1 : L3 → L3 := fun t => if t.2.2 then fy t else fx t
def g2 : L3 → L3 := fun t => if t.2.2 then fx t else fy t

def cntD (a b : L3 → L3) (Z : Finset L3) : ℕ :=
  (if (∀ i, i ∈ Z ↔ a i ∈ Z) then 1 else 0) + (if (∀ i, i ∈ Z ↔ b i ∈ Z) then 1 else 0)

set_option maxRecDepth 100000 in
theorem G1 : ∀ Z : Finset L3, cntD fx fy Z ≠ cntD g1 g2 Z → Z.card = 4 := by decide

set_option maxRecDepth 100000 in
theorem G2 : (Finset.univ.filter (fun Z : Finset L3 => cntD fx fy Z ≠ cntD g1 g2 Z)).card = 16 := by
  decide

theorem cnt_eq_cntD (a b : L3 → L3) (Z : Finset L3) : cnt a b Z = cntD a b Z := by
  unfold cnt cntD Cl
  congr 1 <;> split_ifs <;> rfl

theorem fx_inv : Function.Involutive fx := by unfold Function.Involutive; decide
theorem fy_inv : Function.Involutive fy := by unfold Function.Involutive; decide
theorem g1_inv : Function.Involutive g1 := by unfold Function.Involutive; decide
theorem g2_inv : Function.Involutive g2 := by unfold Function.Involutive; decide
theorem fx_ne : ∀ t, fx t ≠ t := by decide
theorem fy_ne : ∀ t, fy t ≠ t := by decide
theorem g1_ne : ∀ t, g1 t ≠ t := by decide
theorem g2_ne : ∀ t, g2 t ≠ t := by decide

def fl {m : ℕ} : Bool × Fin m → Bool × Fin m := fun t => (!t.1, t.2)

theorem fl_inv (m : ℕ) : Function.Involutive (@fl m) := fun t => by simp [fl]

def PW (m : ℕ) (f : L3 → L3) (hf : Function.Involutive f) : Equiv.Perm (L3 ⊕ (Bool × Fin m)) :=
  Equiv.sumCongr (Function.Involutive.toPerm f hf) (Function.Involutive.toPerm fl (fl_inv m))

theorem IsM_PW (m : ℕ) (f : L3 → L3) (hf : Function.Involutive f) (hfp : ∀ t, f t ≠ t) :
    IsM (PW m f hf) := by
  constructor
  · rintro (t | t)
    · simp [PW, hf t]
    · simp [PW, fl]
  · rintro (t | ⟨b, i⟩)
    · simp [PW, hfp t]
    · cases b <;> simp [PW, fl]

theorem Cl_sum {β γ : Type*} (f : Equiv.Perm β) (g : Equiv.Perm γ) (Z : Finset (β ⊕ γ)) :
    Cl (Equiv.sumCongr f g) Z ↔ Cl f Z.toLeft ∧ Cl g Z.toRight := by
  simp only [Cl, Sum.forall, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Finset.mem_toLeft,
    Finset.mem_toRight]

theorem cnt_sum_pos {β γ : Type*} (f1 f2 : Equiv.Perm β) (g : Equiv.Perm γ) (Z : Finset (β ⊕ γ))
    (h : Cl g Z.toRight) :
    cnt (Equiv.sumCongr f1 g) (Equiv.sumCongr f2 g) Z = cnt f1 f2 Z.toLeft :=
  cnt_congr (by rw [Cl_sum]; simp [h]) (by rw [Cl_sum]; simp [h])

theorem cnt_sum_neg {β γ : Type*} (f1 f2 : Equiv.Perm β) (g : Equiv.Perm γ) (Z : Finset (β ⊕ γ))
    (h : ¬ Cl g Z.toRight) :
    cnt (Equiv.sumCongr f1 g) (Equiv.sumCongr f2 g) Z = 0 := by
  unfold cnt; simp [Cl_sum, h]

theorem P_iff (m : ℕ) (Z : Finset (L3 ⊕ (Bool × Fin m))) :
    cnt (PW m fx fx_inv) (PW m fy fy_inv) Z ≠ cnt (PW m g1 g1_inv) (PW m g2 g2_inv) Z ↔
      Cl fl Z.toRight ∧ cntD fx fy Z.toLeft ≠ cntD g1 g2 Z.toLeft := by
  by_cases h : Cl (Function.Involutive.toPerm fl (fl_inv m)) Z.toRight
  · simp only [PW]
    rw [cnt_sum_pos _ _ _ _ h, cnt_sum_pos _ _ _ _ h]
    simp only [Function.Involutive.coe_toPerm, cnt_eq_cntD]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [PW]
    rw [cnt_sum_neg _ _ _ _ h, cnt_sum_neg _ _ _ _ h]
    exact ⟨fun h' => absurd rfl h', fun h' => absurd h'.1 h⟩

theorem base_edge (m : ℕ) (Z : Finset (L3 ⊕ (Bool × Fin m))) (hZ : Z.card = 2) :
    cnt (PW m fx fx_inv) (PW m fy fy_inv) Z = cnt (PW m g1 g1_inv) (PW m g2 g2_inv) Z := by
  by_contra h
  have h1 := (P_iff m Z).1 h
  have h4 := G1 _ h1.2
  have := Finset.card_toLeft_le (u := Z)
  omega

theorem ne1 (m : ℕ) : PW m fx fx_inv ≠ PW m g1 g1_inv := by
  intro h
  have := congrArg (fun p : Equiv.Perm _ => p (Sum.inl (false, false, true))) h
  simp [PW, fx, fy, g1] at this

theorem ne2 (m : ℕ) : PW m fx fx_inv ≠ PW m g2 g2_inv := by
  intro h
  have := congrArg (fun p : Equiv.Perm _ => p (Sum.inl (false, false, false))) h
  simp [PW, fx, fy, g2] at this

theorem closed_prod {m : ℕ} (R : Finset (Bool × Fin m)) (h : Cl fl R) :
    R = (Finset.univ : Finset Bool) ×ˢ R.image Prod.snd := by
  ext ⟨b, i⟩
  simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hb; exact ⟨(b, i), hb, rfl⟩
  · rintro ⟨⟨b', i'⟩, hb', rfl⟩
    by_cases hbb : b' = b
    · subst hbb; exact hb'
    · have : b = !b' := by cases b <;> cases b' <;> simp_all
      rw [this]; exact (h (b', i')).1 hb'

theorem countW (m k : ℕ) :
    (Finset.univ.filter (fun Z : Finset (L3 ⊕ (Bool × Fin m)) => Z.card = k ∧
      cnt (PW m fx fx_inv) (PW m fy fy_inv) Z ≠ cnt (PW m g1 g1_inv) (PW m g2 g2_inv) Z)).card ≤
    16 * (Finset.univ.filter (fun I : Finset (Fin m) => 4 + 2 * I.card = k)).card := by
  rw [← G2, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun Z => (Z.toLeft, Z.toRight.image Prod.snd))
  · intro Z hZ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hZ
    obtain ⟨hk, hP⟩ := hZ
    rw [P_iff] at hP
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_prod,
      Set.mem_ofPred_eq]
    refine ⟨hP.2, ?_⟩
    have h4 := G1 _ hP.2
    have hc := Finset.card_toLeft_add_card_toRight (u := Z)
    have hR := closed_prod _ hP.1
    have : Z.toRight.card = 2 * (Z.toRight.image Prod.snd).card := by
      conv_lhs => rw [hR]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    omega
  · intro Z1 hZ1 Z2 hZ2 h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hZ1 hZ2
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hR1 := closed_prod _ ((P_iff m Z1).1 hZ1.2).1
    have hR2 := closed_prod _ ((P_iff m Z2).1 hZ2.2).1
    have hR : Z1.toRight = Z2.toRight := by
      calc Z1.toRight = _ := hR1
        _ = _ := by rw [h2]
        _ = Z2.toRight := hR2.symm
    rw [← Finset.toLeft_disjSum_toRight (u := Z1), ← Finset.toLeft_disjSum_toRight (u := Z2), h1, hR]

theorem countI (q : ℕ) (hq : 7 ≤ q) (k : ℕ) :
    (2*q).choose 4 * (Finset.univ.filter (fun I : Finset (Fin (q-4)) => 4 + 2 * I.card = k)).card ≤
      (2*q).choose k := by
  by_cases hex : ∃ I : Finset (Fin (q-4)), 4 + 2 * I.card = k
  · obtain ⟨I, hI⟩ := hex
    have : (Finset.univ.filter (fun I' : Finset (Fin (q-4)) => 4 + 2 * I'.card = k)) =
        Finset.univ.powersetCard I.card := by
      ext I'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard_univ]
      omega
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hb := binom (q-4) I.card (by omega)
    rw [show 2*(q-4)+8 = 2*q by omega, show 2 * I.card + 4 = k by omega] at hb
    exact hb
  · have : (Finset.univ.filter (fun I' : Finset (Fin (q-4)) => 4 + 2 * I'.card = k)) = ∅ := by
      ext I'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hex ⟨I', h⟩
    rw [this]; simp

theorem part2_gen {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (hq : 7 ≤ q)
    (hα : Fintype.card α = 2 * q) (w : Finset α → ℝ) (hw0 : ∀ X, 0 ≤ w X)
    (hw1 : Finset.univ.sum w = 1) :
    ∃ a1 a2 b1 b2 : Equiv.Perm α, IsM a1 ∧ IsM a2 ∧ IsM b1 ∧ IsM b2 ∧
      (∀ X : Finset α, X.card = 2 → cnt a1 a2 X = cnt b1 b2 X) ∧
      ¬(a1 = b1 ∧ a2 = b2) ∧ ¬(a1 = b2 ∧ a2 = b1) ∧
      ((2*q).choose 4 : ℝ) * (@Finset.filter _ (fun X : Finset α => cnt a1 a2 X ≠ cnt b1 b2 X)
        (fun _ => Classical.propDecidable _) Finset.univ).sum w ≤ 16 := by
  have hW : Fintype.card (L3 ⊕ (Bool × Fin (q-4))) = Fintype.card α := by
    simp only [hα, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  let e : (L3 ⊕ (Bool × Fin (q-4))) ≃ α := Fintype.equivOfCardEq hW
  have hP : ∀ k, ((2*q).choose 4 : ℝ) * (∑ Z : Finset (L3 ⊕ (Bool × Fin (q-4))),
      if Z.card = k ∧ cnt (PW (q-4) fx fx_inv) (PW (q-4) fy fy_inv) Z ≠
        cnt (PW (q-4) g1 g1_inv) (PW (q-4) g2 g2_inv) Z then (1:ℝ) else 0) ≤
      16 * ((Fintype.card α).choose k : ℝ) := by
    intro k
    rw [Finset.sum_boole, hα]
    have h1 := countW (q-4) k
    have h2 := countI q hq k
    have h3 : (2*q).choose 4 * (Finset.univ.filter (fun Z : Finset (L3 ⊕ (Bool × Fin (q-4))) =>
        Z.card = k ∧ cnt (PW (q-4) fx fx_inv) (PW (q-4) fy fy_inv) Z ≠
          cnt (PW (q-4) g1 g1_inv) (PW (q-4) g2 g2_inv) Z)).card ≤ 16 * (2*q).choose k := by
      calc _ ≤ (2*q).choose 4 * (16 * (Finset.univ.filter
              (fun I : Finset (Fin (q-4)) => 4 + 2 * I.card = k)).card) := Nat.mul_le_mul_left _ h1
        _ = 16 * ((2*q).choose 4 * (Finset.univ.filter
              (fun I : Finset (Fin (q-4)) => 4 + 2 * I.card = k)).card) := by ring
        _ ≤ 16 * (2*q).choose k := Nat.mul_le_mul_left _ h2
    exact_mod_cast h3
  obtain ⟨τ, hτ⟩ := avg e _ _ _ hP w hw0
  refine ⟨conj τ (PW (q-4) fx fx_inv), conj τ (PW (q-4) fy fy_inv), conj τ (PW (q-4) g1 g1_inv),
    conj τ (PW (q-4) g2 g2_inv), IsM_conj τ (IsM_PW _ _ _ fx_ne), IsM_conj τ (IsM_PW _ _ _ fy_ne),
    IsM_conj τ (IsM_PW _ _ _ g1_ne), IsM_conj τ (IsM_PW _ _ _ g2_ne), ?_, ?_, ?_, ?_⟩
  · intro X hX
    rw [cnt_conj, cnt_conj]
    exact base_edge _ _ (by rw [Finset.card_map]; exact hX)
  · rintro ⟨h, -⟩; exact ne1 _ (conj_inj τ h)
  · rintro ⟨h, -⟩; exact ne2 _ (conj_inj τ h)
  · calc ((2*q).choose 4 : ℝ) * (@Finset.filter _ _ (fun X => Classical.propDecidable _)
          Finset.univ).sum w
        = ((2*q).choose 4 : ℝ) * ∑ X : Finset α,
            if cnt (PW (q-4) fx fx_inv) (PW (q-4) fy fy_inv) (X.map τ.symm.toEmbedding) ≠
              cnt (PW (q-4) g1 g1_inv) (PW (q-4) g2 g2_inv) (X.map τ.symm.toEmbedding)
            then w X else 0 := by
          congr 1
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro X _
          rw [cnt_conj, cnt_conj]
          split_ifs <;> rfl
      _ ≤ 16 * Finset.univ.sum w := hτ
      _ = 16 := by rw [hw1, mul_one]

end PEqualNP.Outside.L_pcx_602

theorem PEqualNP.Outside.L_pcx_602 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ q : Nat, 7 ≤ q →
      let V := Fin (2*q)
      let M := {p : Equiv.Perm V // (∀ i, p (p i) = i) ∧ ∀ i, p i ≠ i}
      let hit := fun (p : M) (X : Finset V) =>
        if ∀ i : V, i ∈ X ↔ p.val i ∈ X then (1 : Nat) else 0
      let count := fun (A : M × M) (X : Finset V) => hit A.1 X + hit A.2 X
      let same := fun (A B : M × M) => A = B ∨ (A.1 = B.2 ∧ A.2 = B.1)
      let edgeEq := fun (A B : M × M) =>
        ∀ X : Finset V, X.card = 2 → count A X = count B X
      let K := (2*q).choose 4
      (∀ A B : M × M, edgeEq A B → ¬same A B →
        16 ≤ (Finset.univ.filter (fun X : Finset V => X.card = 4 ∧ count A X ≠ count B X)).card) ∧
      ∀ w : Finset V → ℝ, (∀ X, 0 ≤ w X) → Finset.univ.sum w = 1 →
        ∃ A B : M × M, edgeEq A B ∧ ¬same A B ∧
          (K : ℝ) * (Finset.univ.filter (fun X : Finset V => count A X ≠ count B X)).sum w ≤ 16 := by
  intro q hq V M hit count same edgeEq K
  refine ⟨?_, ?_⟩
  · intro A B hE hns
    exact PEqualNP.Outside.L_pcx_602.part1_gen A.1.val A.2.val B.1.val B.2.val A.1.2 A.2.2 B.1.2
      B.2.2 hE (fun h => hns (Or.inl (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))))
      (fun h => hns (Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩))
  · intro w hw0 hw1
    obtain ⟨a1, a2, b1, b2, h1, h2, h3, h4, hE, hn1, hn2, hw⟩ :=
      PEqualNP.Outside.L_pcx_602.part2_gen q hq (Fintype.card_fin _) w hw0 hw1
    refine ⟨(⟨a1, h1⟩, ⟨a2, h2⟩), (⟨b1, h3⟩, ⟨b2, h4⟩), hE, ?_, hw⟩
    rintro (h | ⟨h, h'⟩)
    · exact hn1 ⟨congrArg (fun p => p.1.val) h, congrArg (fun p => p.2.val) h⟩
    · exact hn2 ⟨congrArg Subtype.val h, congrArg Subtype.val h'⟩
