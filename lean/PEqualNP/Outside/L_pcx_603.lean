import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_603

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

theorem hcountR {W α : Type*} [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
    (e : W ≃ α) (P : Finset W → Prop) [DecidablePred P] (X : Finset α) :
    ((Fintype.card α).choose X.card : ℝ) *
      (∑ τ : W ≃ α, if P (X.map τ.symm.toEmbedding) then (1:ℝ) else 0) =
      ((Fintype.card α).factorial : ℝ) * ∑ Z : Finset W, if Z.card = X.card ∧ P Z then (1:ℝ) else 0 := by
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
  exact hcount X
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


theorem fiber_sets {W α : Type*} [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
    (e : W ≃ α) (P : Finset W → Prop) [DecidablePred P] (X : Finset α) :
    (Fintype.card α).choose X.card *
      (Finset.univ.filter (fun τ : W ≃ α => P (X.map τ.symm.toEmbedding))).card =
      (Fintype.card α).factorial * (Finset.univ.filter (fun Z : Finset W => Z.card = X.card ∧ P Z)).card := by
  have h := hcountR e P X
  rw [Finset.sum_boole, Finset.sum_boole] at h
  exact_mod_cast h

def qd (e1 e2 e3 e4 : Bool) : Finset L3 :=
  {(e1, e1, false), (!e2, e2, false), (e3, e3, true), (!e4, e4, true)}

set_option maxRecDepth 100000 in
theorem G3 : ∀ Z : Finset L3, cntD fx fy Z ≠ cntD g1 g2 Z →
    ∃ e1 e2 e3 e4 : Bool, ∀ t, t ∈ Z ↔ t ∈ qd e1 e2 e3 e4 := by decide

set_option maxRecDepth 100000 in
theorem qd_card : ∀ e1 e2 e3 e4 : Bool, (qd e1 e2 e3 e4).card = 4 := by decide

theorem rstep (i b : ℕ) (hi : 1 ≤ i) (hb : i + 1 ≤ b) :
    b * ((2*i+5) * (2*i+6)) ≤ (i+1) * ((2*b+4) * (2*b+3)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = j + 2 + d := ⟨b - (j + 2), by omega⟩
  nlinarith [Nat.zero_le (d * j * j), Nat.zero_le (d * j), Nat.zero_le (d * d * j), Nat.zero_le (d * d),
    Nat.zero_le d, Nat.zero_le (j * j), Nat.zero_le j]

theorem bhalf (m : ℕ) (hm : 3 ≤ m) : ∀ k : ℕ, 2 * k + 1 ≤ m →
    m.choose (k+1) * (2*m+8).choose 6 ≤ m * (2*m+8).choose (2*k+6) := by
  intro k
  induction k with
  | zero => intro _; simp [Nat.choose_one_right]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    obtain ⟨b, rfl⟩ : ∃ b, m = (k+1) + b := ⟨m - (k+1), by omega⟩
    have e1 : (k+1+b).choose (k+2) * (k+2) = (k+1+b).choose (k+1) * b := by
      rw [Nat.choose_succ_right_eq]; congr 1; omega
    have e2 : (2*(k+1+b)+8).choose (2*k+7) * (2*k+7) = (2*(k+1+b)+8).choose (2*k+6) * (2*b+4) := by
      rw [show 2*k+7 = (2*k+6)+1 by ring, Nat.choose_succ_right_eq]; congr 1; omega
    have e3 : (2*(k+1+b)+8).choose (2*k+8) * (2*k+8) = (2*(k+1+b)+8).choose (2*k+7) * (2*b+3) := by
      rw [show 2*k+8 = (2*k+7)+1 by ring, Nat.choose_succ_right_eq]; congr 1; omega
    have hs : b * ((2*k+7) * (2*k+8)) ≤ (k+2) * ((2*b+4) * (2*b+3)) := rstep (k+1) b (by omega) (by omega)
    have ratio : (k+1+b).choose (k+2) * (2*(k+1+b)+8).choose (2*k+6) ≤
        (k+1+b).choose (k+1) * (2*(k+1+b)+8).choose (2*k+8) := by
      have hpos : 0 < (k+2) * ((2*k+7) * (2*k+8)) := by positivity
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc (k+1+b).choose (k+2) * (2*(k+1+b)+8).choose (2*k+6) * ((k+2) * ((2*k+7) * (2*k+8)))
          = ((k+1+b).choose (k+2) * (k+2)) * (2*(k+1+b)+8).choose (2*k+6) * ((2*k+7) * (2*k+8)) := by
            ring
        _ = (k+1+b).choose (k+1) * (2*(k+1+b)+8).choose (2*k+6) * (b * ((2*k+7) * (2*k+8))) := by
            rw [e1]; ring
        _ ≤ (k+1+b).choose (k+1) * (2*(k+1+b)+8).choose (2*k+6) * ((k+2) * ((2*b+4) * (2*b+3))) :=
            Nat.mul_le_mul_left _ hs
        _ = (k+1+b).choose (k+1) * (((2*(k+1+b)+8).choose (2*k+6) * (2*b+4)) * (2*b+3)) * (k+2) := by
            ring
        _ = (k+1+b).choose (k+1) * (((2*(k+1+b)+8).choose (2*k+7) * (2*k+7)) * (2*b+3)) * (k+2) := by
            rw [e2]
        _ = (k+1+b).choose (k+1) * (((2*(k+1+b)+8).choose (2*k+7) * (2*b+3)) * (2*k+7)) * (k+2) := by
            ring
        _ = (k+1+b).choose (k+1) * (((2*(k+1+b)+8).choose (2*k+8) * (2*k+8)) * (2*k+7)) * (k+2) := by
            rw [e3]
        _ = (k+1+b).choose (k+1) * (2*(k+1+b)+8).choose (2*k+8) * ((k+2) * ((2*k+7) * (2*k+8))) := by
            ring
    have hpos2 : 0 < (k+1+b).choose (k+1) := Nat.choose_pos (by omega)
    show (k+1+b).choose (k+2) * (2*(k+1+b)+8).choose 6 ≤ (k+1+b) * (2*(k+1+b)+8).choose (2*k+8)
    refine Nat.le_of_mul_le_mul_left ?_ hpos2
    calc (k+1+b).choose (k+1) * ((k+1+b).choose (k+2) * (2*(k+1+b)+8).choose 6)
        = (k+1+b).choose (k+2) * ((k+1+b).choose (k+1) * (2*(k+1+b)+8).choose 6) := by ring
      _ ≤ (k+1+b).choose (k+2) * ((k+1+b) * (2*(k+1+b)+8).choose (2*k+6)) := Nat.mul_le_mul_left _ ih'
      _ = (k+1+b) * ((k+1+b).choose (k+2) * (2*(k+1+b)+8).choose (2*k+6)) := by ring
      _ ≤ (k+1+b) * ((k+1+b).choose (k+1) * (2*(k+1+b)+8).choose (2*k+8)) := Nat.mul_le_mul_left _ ratio
      _ = (k+1+b).choose (k+1) * ((k+1+b) * (2*(k+1+b)+8).choose (2*k+8)) := by ring

theorem bbase (m : ℕ) : (m+4) * (2*m+8).choose 4 * m ≤ 30 * (2*m+8).choose 6 := by
  have e5 : (2*m+8).choose 5 * 5 = (2*m+8).choose 4 * (2*m+4) := by
    rw [show (5:ℕ) = 4 + 1 by rfl, Nat.choose_succ_right_eq]; congr 1
  have e6 : (2*m+8).choose 6 * 6 = (2*m+8).choose 5 * (2*m+3) := by
    rw [show (6:ℕ) = 5 + 1 by rfl, Nat.choose_succ_right_eq]; congr 1
  have h : (m+4) * m ≤ (2*m+4) * (2*m+3) := by nlinarith
  calc (m+4) * (2*m+8).choose 4 * m = (2*m+8).choose 4 * ((m+4) * m) := by ring
    _ ≤ (2*m+8).choose 4 * ((2*m+4) * (2*m+3)) := Nat.mul_le_mul_left _ h
    _ = ((2*m+8).choose 4 * (2*m+4)) * (2*m+3) := by ring
    _ = (2*m+8).choose 5 * 5 * (2*m+3) := by rw [e5]
    _ = 5 * ((2*m+8).choose 5 * (2*m+3)) := by ring
    _ = 5 * ((2*m+8).choose 6 * 6) := by rw [e6]
    _ = 30 * (2*m+8).choose 6 := by ring

theorem bmid (m i : ℕ) (hm : 3 ≤ m) (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ m) :
    (m+4) * (2*m+8).choose 4 * m.choose i ≤ 30 * (2*m+8).choose (2*i+4) := by
  have key : ∀ j, 1 ≤ j → 2 * j ≤ m + 1 →
      m.choose j * (2*m+8).choose 6 ≤ m * (2*m+8).choose (2*j+4) := by
    intro j hj1 hj2
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have := bhalf m hm k (by omega)
    rw [show 2*(k+1)+4 = 2*k+6 by ring]
    exact this
  have hsym : m.choose i * (2*m+8).choose 6 ≤ m * (2*m+8).choose (2*i+4) := by
    by_cases h : 2 * i ≤ m + 1
    · exact key i hi1 h
    · have := key (m - i) (by omega) (by omega)
      rw [Nat.choose_symm (by omega : i ≤ m)] at this
      rw [← Nat.choose_symm (by omega : 2*i+4 ≤ 2*m+8), show 2*m+8 - (2*i+4) = 2*(m-i)+4 by omega]
      exact this
  have hb := bbase m
  have hpos : 0 < (2*m+8).choose 6 := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (m+4) * (2*m+8).choose 4 * m.choose i * (2*m+8).choose 6
      = (m+4) * (2*m+8).choose 4 * (m.choose i * (2*m+8).choose 6) := by ring
    _ ≤ (m+4) * (2*m+8).choose 4 * (m * (2*m+8).choose (2*i+4)) := Nat.mul_le_mul_left _ hsym
    _ = ((m+4) * (2*m+8).choose 4 * m) * (2*m+8).choose (2*i+4) := by ring
    _ ≤ (30 * (2*m+8).choose 6) * (2*m+8).choose (2*i+4) := Nat.mul_le_mul_right _ hb
    _ = 30 * (2*m+8).choose (2*i+4) * (2*m+8).choose 6 := by ring

theorem countI2 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (hk4 : k ≠ 4) (hk' : k ≠ 2*q - 4) :
    q * (2*q).choose 4 * (Finset.univ.filter (fun I : Finset (Fin (q-4)) => 4 + 2 * I.card = k)).card ≤
      30 * (2*q).choose k := by
  by_cases hex : ∃ I : Finset (Fin (q-4)), 4 + 2 * I.card = k
  · obtain ⟨I, hI⟩ := hex
    have : (Finset.univ.filter (fun I' : Finset (Fin (q-4)) => 4 + 2 * I'.card = k)) =
        Finset.univ.powersetCard I.card := by
      ext I'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard_univ]
      omega
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hIle : I.card ≤ q - 4 := by
      have := Finset.card_le_univ I; rwa [Fintype.card_fin] at this
    have hb := bmid (q-4) I.card (by omega) (by omega) (by omega)
    rw [show 2*(q-4)+8 = 2*q by omega, show 2 * I.card + 4 = k by omega,
      show q - 4 + 4 = q by omega] at hb
    exact hb
  · have : (Finset.univ.filter (fun I' : Finset (Fin (q-4)) => 4 + 2 * I'.card = k)) = ∅ := by
      ext I'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hex ⟨I', h⟩
    rw [this]; simp

def P1 {V : Type*} (g : V → ℕ) (a a' : V) : ℕ := g a * g a'
def P2 {V : Type*} (g : V → V → ℕ) (a a' b b' : V) : ℕ := P1 (g a) b b' * P1 (g a') b b'
def P3 {V : Type*} (g : V → V → V → ℕ) (a a' b b' c c' : V) : ℕ :=
  P2 (g a) b b' c c' * P2 (g a') b b' c c'
def P4 {V : Type*} (g : V → V → V → V → ℕ) (a a' b b' c c' d d' : V) : ℕ :=
  P3 (g a) b b' c c' d d' * P3 (g a') b b' c c' d d'

theorem csw {V R : Type*} [Fintype V] [Fintype R] (Q : V → R → ℕ) :
    (∑ a, ∑ r, Q a r)^2 ≤ Fintype.card R * ∑ a, ∑ a', ∑ r, Q a r * Q a' r := by
  have e : ∀ r, (∑ a, Q a r)^2 = ∑ a, ∑ a', Q a r * Q a' r := fun r => by
    rw [sq, Finset.sum_mul_sum]
  have h1 : ∑ a, ∑ a', ∑ r, Q a r * Q a' r = ∑ r, (∑ a, Q a r)^2 := by
    calc ∑ a, ∑ a', ∑ r, Q a r * Q a' r = ∑ a, ∑ r, ∑ a', Q a r * Q a' r :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ r, ∑ a, ∑ a', Q a r * Q a' r := Finset.sum_comm
      _ = ∑ r, (∑ a, Q a r)^2 := Finset.sum_congr rfl (fun r _ => (e r).symm)
  rw [h1, Finset.sum_comm]
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset R)) (f := fun r => ∑ a, Q a r)
  rwa [Finset.card_univ] at this

theorem pm2 {V : Type*} [Fintype V] (y : V → ℕ) :
    (∑ a, y a)^2 ≤ Fintype.card V * ∑ a, (y a)^2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := y)
  rwa [Finset.card_univ] at this

theorem pm4 {V : Type*} [Fintype V] (y : V → ℕ) :
    (∑ a, y a)^4 ≤ (Fintype.card V)^3 * ∑ a, (y a)^4 := by
  have h1 := pm2 y
  have h2 := pm2 (fun a => (y a)^2)
  calc (∑ a, y a)^4 = ((∑ a, y a)^2)^2 := by ring
    _ ≤ (Fintype.card V * ∑ a, (y a)^2)^2 := Nat.pow_le_pow_left h1 2
    _ = (Fintype.card V)^2 * (∑ a, (y a)^2)^2 := by ring
    _ ≤ (Fintype.card V)^2 * (Fintype.card V * ∑ a, ((y a)^2)^2) := Nat.mul_le_mul_left _ h2
    _ = (Fintype.card V)^3 * ∑ a, (y a)^4 := by
        rw [show (fun a => ((y a)^2)^2) = (fun a => (y a)^4) by funext a; ring]; ring

theorem pm8 {V : Type*} [Fintype V] (y : V → ℕ) :
    (∑ a, y a)^8 ≤ (Fintype.card V)^7 * ∑ a, (y a)^8 := by
  have h1 := pm4 y
  have h2 := pm2 (fun a => (y a)^4)
  calc (∑ a, y a)^8 = ((∑ a, y a)^4)^2 := by ring
    _ ≤ ((Fintype.card V)^3 * ∑ a, (y a)^4)^2 := Nat.pow_le_pow_left h1 2
    _ = (Fintype.card V)^6 * (∑ a, (y a)^4)^2 := by ring
    _ ≤ (Fintype.card V)^6 * (Fintype.card V * ∑ a, ((y a)^4)^2) := Nat.mul_le_mul_left _ h2
    _ = (Fintype.card V)^7 * ∑ a, (y a)^8 := by
        rw [show (fun a => ((y a)^4)^2) = (fun a => (y a)^8) by funext a; ring]; ring

theorem bx2 {V : Type*} [Fintype V] (g : V → V → ℕ) :
    (∑ a, ∑ b, g a b)^4 ≤ (Fintype.card V)^4 * ∑ a, ∑ a', ∑ b, ∑ b', P2 g a a' b b' := by
  have h1 := csw (fun a (r : V × V) => P1 (g a) r.1 r.2)
  have e1 : ∑ a, ∑ a', ∑ r : V × V, P1 (g a) r.1 r.2 * P1 (g a') r.1 r.2 =
      ∑ a, ∑ a', ∑ b, ∑ b', P2 g a a' b b' := by
    simp only [Fintype.sum_prod_type, P2]
  have e2 : ∀ a, ∑ r : V × V, P1 (g a) r.1 r.2 = (∑ b, g a b)^2 := by
    intro a
    simp only [Fintype.sum_prod_type, P1]
    rw [sq, Finset.sum_mul_sum]
  rw [e1] at h1
  simp only [e2, Fintype.card_prod] at h1
  have h2 := pm2 (fun a => ∑ b, g a b)
  calc (∑ a, ∑ b, g a b)^4 = ((∑ a, ∑ b, g a b)^2)^2 := by ring
    _ ≤ (Fintype.card V * ∑ a, (∑ b, g a b)^2)^2 := Nat.pow_le_pow_left h2 2
    _ = (Fintype.card V)^2 * (∑ a, (∑ b, g a b)^2)^2 := by ring
    _ ≤ (Fintype.card V)^2 * (Fintype.card V * Fintype.card V *
          ∑ a, ∑ a', ∑ b, ∑ b', P2 g a a' b b') := Nat.mul_le_mul_left _ h1
    _ = (Fintype.card V)^4 * ∑ a, ∑ a', ∑ b, ∑ b', P2 g a a' b b' := by ring

theorem bx3 {V : Type*} [Fintype V] (g : V → V → V → ℕ) :
    (∑ a, ∑ b, ∑ c, g a b c)^8 ≤ (Fintype.card V)^18 *
      ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c', P3 g a a' b b' c c' := by
  have h1 := csw (fun a (r : V × V × V × V) => P2 (g a) r.1 r.2.1 r.2.2.1 r.2.2.2)
  have e1 : ∑ a, ∑ a', ∑ r : V × V × V × V, P2 (g a) r.1 r.2.1 r.2.2.1 r.2.2.2 *
      P2 (g a') r.1 r.2.1 r.2.2.1 r.2.2.2 = ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c', P3 g a a' b b' c c' := by
    simp only [Fintype.sum_prod_type, P3]
  have e2 : ∀ a, ∑ r : V × V × V × V, P2 (g a) r.1 r.2.1 r.2.2.1 r.2.2.2 =
      ∑ b, ∑ b', ∑ c, ∑ c', P2 (g a) b b' c c' := by
    intro a
    simp only [Fintype.sum_prod_type]
  rw [e1] at h1
  simp only [e2, Fintype.card_prod] at h1
  have h3 := pm4 (fun a => ∑ b, ∑ c, g a b c)
  have h4 : ∑ a, (∑ b, ∑ c, g a b c)^4 ≤
      ∑ a, (Fintype.card V)^4 * ∑ b, ∑ b', ∑ c, ∑ c', P2 (g a) b b' c c' :=
    Finset.sum_le_sum (fun a _ => bx2 (g a))
  rw [← Finset.mul_sum] at h4
  calc (∑ a, ∑ b, ∑ c, g a b c)^8 = ((∑ a, ∑ b, ∑ c, g a b c)^4)^2 := by ring
    _ ≤ ((Fintype.card V)^3 * ∑ a, (∑ b, ∑ c, g a b c)^4)^2 := Nat.pow_le_pow_left h3 2
    _ ≤ ((Fintype.card V)^3 * ((Fintype.card V)^4 *
          ∑ a, ∑ b, ∑ b', ∑ c, ∑ c', P2 (g a) b b' c c'))^2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h4) 2
    _ = (Fintype.card V)^14 * (∑ a, ∑ b, ∑ b', ∑ c, ∑ c', P2 (g a) b b' c c')^2 := by ring
    _ ≤ (Fintype.card V)^14 * (Fintype.card V * (Fintype.card V * (Fintype.card V * Fintype.card V)) *
          ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c', P3 g a a' b b' c c') := Nat.mul_le_mul_left _ h1
    _ = (Fintype.card V)^18 * ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c', P3 g a a' b b' c c' := by ring

theorem bx4 {V : Type*} [Fintype V] (g : V → V → V → V → ℕ) :
    (∑ a, ∑ b, ∑ c, ∑ d, g a b c d)^16 ≤ (Fintype.card V)^56 *
      ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c', ∑ d, ∑ d', P4 g a a' b b' c c' d d' := by
  have h1 := csw (fun a (r : V × V × V × V × V × V) =>
    P3 (g a) r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2)
  have e1 : ∑ a, ∑ a', ∑ r : V × V × V × V × V × V,
      P3 (g a) r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 *
      P3 (g a') r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 =
      ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c', ∑ d, ∑ d', P4 g a a' b b' c c' d d' := by
    simp only [Fintype.sum_prod_type, P4]
  have e2 : ∀ a, ∑ r : V × V × V × V × V × V,
      P3 (g a) r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 =
      ∑ b, ∑ b', ∑ c, ∑ c', ∑ d, ∑ d', P3 (g a) b b' c c' d d' := by
    intro a
    simp only [Fintype.sum_prod_type]
  rw [e1] at h1
  simp only [e2, Fintype.card_prod] at h1
  have h3 := pm8 (fun a => ∑ b, ∑ c, ∑ d, g a b c d)
  have h4 : ∑ a, (∑ b, ∑ c, ∑ d, g a b c d)^8 ≤
      ∑ a, (Fintype.card V)^18 * ∑ b, ∑ b', ∑ c, ∑ c', ∑ d, ∑ d', P3 (g a) b b' c c' d d' :=
    Finset.sum_le_sum (fun a _ => bx3 (g a))
  rw [← Finset.mul_sum] at h4
  calc (∑ a, ∑ b, ∑ c, ∑ d, g a b c d)^16 = ((∑ a, ∑ b, ∑ c, ∑ d, g a b c d)^8)^2 := by ring
    _ ≤ ((Fintype.card V)^7 * ∑ a, (∑ b, ∑ c, ∑ d, g a b c d)^8)^2 := Nat.pow_le_pow_left h3 2
    _ ≤ ((Fintype.card V)^7 * ((Fintype.card V)^18 *
          ∑ a, ∑ b, ∑ b', ∑ c, ∑ c', ∑ d, ∑ d', P3 (g a) b b' c c' d d'))^2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h4) 2
    _ = (Fintype.card V)^50 * (∑ a, ∑ b, ∑ b', ∑ c, ∑ c', ∑ d, ∑ d', P3 (g a) b b' c c' d d')^2 := by
        ring
    _ ≤ (Fintype.card V)^50 * (Fintype.card V * (Fintype.card V * (Fintype.card V *
          (Fintype.card V * (Fintype.card V * Fintype.card V)))) *
          ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c', ∑ d, ∑ d', P4 g a a' b b' c c' d d') :=
        Nat.mul_le_mul_left _ h1
    _ = (Fintype.card V)^56 * ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c', ∑ d, ∑ d', P4 g a a' b b' c c' d d' := by
        ring

theorem m1 {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a * b ≤ 1 := by
  calc a * b ≤ 1 * 1 := Nat.mul_le_mul ha hb
    _ = 1 := rfl

theorem P4_le {V : Type*} {g : V → V → V → V → ℕ} (hg : ∀ a b c d, g a b c d ≤ 1)
    (a a' b b' c c' d d' : V) : P4 g a a' b b' c c' d d' ≤ 1 := by
  simp only [P4, P3, P2, P1]
  repeat' apply m1
  all_goals exact hg _ _ _ _

theorem P1_ne {V : Type*} {g : V → ℕ} {a a' : V} (h : P1 g a a' ≠ 0) {x : V} (hx : x = a ∨ x = a') :
    g x ≠ 0 := by
  unfold P1 at h
  rcases hx with rfl | rfl
  · exact left_ne_zero_of_mul h
  · exact right_ne_zero_of_mul h

theorem P2_ne {V : Type*} {g : V → V → ℕ} {a a' b b' : V} (h : P2 g a a' b b' ≠ 0) {x : V}
    (hx : x = a ∨ x = a') : P1 (g x) b b' ≠ 0 := by
  unfold P2 at h
  rcases hx with rfl | rfl
  · exact left_ne_zero_of_mul h
  · exact right_ne_zero_of_mul h

theorem P3_ne {V : Type*} {g : V → V → V → ℕ} {a a' b b' c c' : V} (h : P3 g a a' b b' c c' ≠ 0)
    {x : V} (hx : x = a ∨ x = a') : P2 (g x) b b' c c' ≠ 0 := by
  unfold P3 at h
  rcases hx with rfl | rfl
  · exact left_ne_zero_of_mul h
  · exact right_ne_zero_of_mul h

theorem P4_ne' {V : Type*} {g : V → V → V → V → ℕ} {a a' b b' c c' d d' : V}
    (h : P4 g a a' b b' c c' d d' ≠ 0) {x : V} (hx : x = a ∨ x = a') : P3 (g x) b b' c c' d d' ≠ 0 := by
  unfold P4 at h
  rcases hx with rfl | rfl
  · exact left_ne_zero_of_mul h
  · exact right_ne_zero_of_mul h

theorem P4_ne {V : Type*} {g : V → V → V → V → ℕ} {a a' b b' c c' d d' : V}
    (h : P4 g a a' b b' c c' d d' ≠ 0) {x1 x2 x3 x4 : V} (h1 : x1 = a ∨ x1 = a')
    (h2 : x2 = b ∨ x2 = b') (h3 : x3 = c ∨ x3 = c') (h4 : x4 = d ∨ x4 = d') : g x1 x2 x3 x4 ≠ 0 :=
  P1_ne (P2_ne (P3_ne (P4_ne' h h1) h2) h3) h4

def quad {α : Type*} [DecidableEq α] (t : α × α × α × α) : Finset α := {t.1, t.2.1, t.2.2.1, t.2.2.2}

theorem quad_map {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (t : α × α × α × α) :
    quad (π t.1, π t.2.1, π t.2.2.1, π t.2.2.2) = (quad t).map π.toEmbedding := by
  simp [quad, Finset.map_insert, Finset.map_singleton]

theorem quad_fib {α : Type*} [Fintype α] [DecidableEq α] (Y Y' : Finset α) (h : Y.card = Y'.card) :
    (Finset.univ.filter (fun t : α × α × α × α => quad t = Y)).card ≤
      (Finset.univ.filter (fun t : α × α × α × α => quad t = Y')).card := by
  have hc : Fintype.card {x // x ∈ Y} = Fintype.card {x // x ∈ Y'} := by
    rw [Fintype.card_coe, Fintype.card_coe, h]
  let e0 : {x // x ∈ Y} ≃ {x // x ∈ Y'} := Fintype.equivOfCardEq hc
  let π : Equiv.Perm α := e0.extendSubtype
  have hπ : ∀ x, π x ∈ Y' ↔ x ∈ Y := by
    intro x
    by_cases hx : x ∈ Y
    · exact ⟨fun _ => hx, fun _ => Equiv.extendSubtype_mem e0 x hx⟩
    · exact ⟨fun h' => absurd h' (Equiv.extendSubtype_not_mem e0 x hx), fun h' => absurd h' hx⟩
  have hY : Y.map π.toEmbedding = Y' := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (hπ x).2 hx
    · rw [Finset.card_map, h]
  apply Finset.card_le_card_of_injOn (fun t => (π t.1, π t.2.1, π t.2.2.1, π t.2.2.2))
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [quad_map, ht.2, hY]
  · intro t _ t' _ htt
    simp only [Prod.mk.injEq] at htt
    obtain ⟨h1, h2, h3, h4⟩ := htt
    exact Prod.ext (π.injective h1) (Prod.ext (π.injective h2) (Prod.ext (π.injective h3)
      (π.injective h4)))

theorem quad_count {α : Type*} [Fintype α] [DecidableEq α] (H4 : Finset (Finset α))
    (hH : ∀ Y ∈ H4, Y.card = 4) :
    (Fintype.card α).choose 4 * (Finset.univ.filter (fun t : α × α × α × α => quad t ∈ H4)).card ≤
      H4.card * (Fintype.card α)^4 := by
  rcases H4.eq_empty_or_nonempty with h0 | ⟨Y0, hY0⟩
  · subst h0; simp
  set c := (Finset.univ.filter (fun t : α × α × α × α => quad t = Y0)).card with hc
  have hcY : ∀ Y : Finset α, Y.card = 4 →
      (Finset.univ.filter (fun t : α × α × α × α => quad t = Y)).card = c := by
    intro Y hY
    apply le_antisymm
    · exact quad_fib Y Y0 (by rw [hY, hH Y0 hY0])
    · exact quad_fib Y0 Y (by rw [hY, hH Y0 hY0])
  have hA : (Finset.univ.filter (fun t : α × α × α × α => quad t ∈ H4)).card = H4.card * c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := quad) (t := H4)]
    · rw [Finset.sum_congr rfl (fun Y hY => ?_), Finset.sum_const, smul_eq_mul]
      rw [Finset.filter_filter]
      have : (Finset.univ.filter (fun t : α × α × α × α => quad t ∈ H4 ∧ quad t = Y)) =
          Finset.univ.filter (fun t : α × α × α × α => quad t = Y) := by
        apply Finset.filter_congr
        intro t _
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ hY, h⟩
      rw [this, hcY Y (hH Y hY)]
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      exact ht.2
  have hB : (Fintype.card α).choose 4 * c ≤ (Fintype.card α)^4 := by
    have h1 : (Finset.univ.filter (fun t : α × α × α × α => (quad t).card = 4)).card =
        ∑ Y ∈ (Finset.univ : Finset α).powersetCard 4,
          (Finset.univ.filter (fun t : α × α × α × α => quad t = Y)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := quad) (t := (Finset.univ : Finset α).powersetCard 4)]
      · apply Finset.sum_congr rfl
        intro Y hY
        rw [Finset.filter_filter]
        apply congrArg
        apply Finset.filter_congr
        intro t _
        rw [Finset.mem_powersetCard] at hY
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ hY.2, h⟩
      · intro t ht
        rw [Finset.mem_coe, Finset.mem_filter] at ht
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, ht.2⟩
    have h2 : ∑ Y ∈ (Finset.univ : Finset α).powersetCard 4,
        (Finset.univ.filter (fun t : α × α × α × α => quad t = Y)).card =
        (Fintype.card α).choose 4 * c := by
      rw [Finset.sum_congr rfl (fun Y hY => hcY Y (Finset.mem_powersetCard.1 hY).2), Finset.sum_const,
        smul_eq_mul, Finset.card_powersetCard, Finset.card_univ]
    have h3 : (Finset.univ.filter (fun t : α × α × α × α => (quad t).card = 4)).card ≤
        (Fintype.card α)^4 := by
      calc _ ≤ (Finset.univ : Finset (α × α × α × α)).card := Finset.card_filter_le _ _
        _ = (Fintype.card α)^4 := by
          rw [Finset.card_univ]; simp only [Fintype.card_prod]; ring
    omega
  rw [hA]
  calc (Fintype.card α).choose 4 * (H4.card * c) = H4.card * ((Fintype.card α).choose 4 * c) := by ring
    _ ≤ H4.card * (Fintype.card α)^4 := Nat.mul_le_mul_left _ hB

theorem desc_bound (n : ℕ) : ∀ j : ℕ, 2 * n^(j+1) ≤ 2 * n.descFactorial (j+1) + j * (j+1) * n^j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ]
    by_cases hn : j + 1 ≤ n
    · obtain ⟨r, rfl⟩ : ∃ r, n = j + 1 + r := ⟨n - (j+1), by omega⟩
      rw [show j + 1 + r - (j + 1) = r by omega]
      have e1 : (j+1+r)^(j+1+1) = (j+1+r) * (j+1+r)^(j+1) := by ring
      have e2 : (j+1+r)^(j+1) = (j+1+r) * (j+1+r)^j := by ring
      rw [e1]
      rw [e2] at ih ⊢
      have h3 := Nat.mul_le_mul_left r ih
      have h4 : r * (j * (j+1) * (j+1+r)^j) ≤ (j+1+r) * (j * (j+1) * (j+1+r)^j) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith [h3, h4]
    · have hn' : n ≤ j := by omega
      rw [show n - (j+1) = 0 by omega, zero_mul, mul_zero, zero_add]
      have e1 : n^(j+1+1) = n * n^(j+1) := by ring
      rw [e1]
      have h5 : n * n^(j+1) ≤ j * n^(j+1) := Nat.mul_le_mul_right _ hn'
      nlinarith [h5, Nat.zero_le (n^(j+1)), Nat.zero_le (j * n^(j+1))]

theorem desc8 (n : ℕ) : n^8 ≤ n.descFactorial 8 + 28 * n^7 := by
  have h : 2 * n^8 ≤ 2 * n.descFactorial 8 + 7 * 8 * n^7 := desc_bound n 7
  omega

def Phi {m : ℕ} {α : Type*} (τ : (L3 ⊕ (Bool × Fin m)) ≃ α) : L3 ↪ α :=
  ⟨fun x => τ (Sum.inl x), fun _ _ h => Sum.inl_injective (τ.injective h)⟩

theorem Phi_surj {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (e : (L3 ⊕ (Bool × Fin m)) ≃ α)
    (φ : L3 ↪ α) : ∃ τ : (L3 ⊕ (Bool × Fin m)) ≃ α, Phi τ = φ := by
  let ψ : L3 → α := fun x => e (Sum.inl x)
  have hψ : Function.Injective ψ := fun x y h => Sum.inl_injective (e.injective h)
  let ρ : {a // a ∈ Set.range ψ} ≃ {a // a ∈ Set.range φ} :=
    (Equiv.ofInjective ψ hψ).symm.trans (Equiv.ofInjective φ φ.injective)
  refine ⟨e.trans ρ.extendSubtype, ?_⟩
  ext x
  show ρ.extendSubtype (e (Sum.inl x)) = φ x
  rw [Equiv.extendSubtype_apply_of_mem ρ _ ⟨x, rfl⟩]
  have h1 : (Equiv.ofInjective ψ hψ).symm ⟨e (Sum.inl x), ⟨x, rfl⟩⟩ = x :=
    Equiv.ofInjective_symm_apply hψ x
  show ((Equiv.ofInjective φ φ.injective) ((Equiv.ofInjective ψ hψ).symm ⟨e (Sum.inl x), ⟨x, rfl⟩⟩) : α) = φ x
  rw [h1]
  rfl

theorem Phi_fiber {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (e : (L3 ⊕ (Bool × Fin m)) ≃ α)
    (φ φ' : L3 ↪ α) :
    (Finset.univ.filter (fun τ : (L3 ⊕ (Bool × Fin m)) ≃ α => Phi τ = φ)).card =
      (Finset.univ.filter (fun τ : (L3 ⊕ (Bool × Fin m)) ≃ α => Phi τ = φ')).card := by
  obtain ⟨τ1, h1⟩ := Phi_surj e φ
  obtain ⟨τ2, h2⟩ := Phi_surj e φ'
  let π : α ≃ α := τ1.symm.trans τ2
  have key : ∀ τ : (L3 ⊕ (Bool × Fin m)) ≃ α, Phi τ = φ → Phi (τ.trans π) = φ' := by
    intro τ hτ
    ext x
    show τ2 (τ1.symm (τ (Sum.inl x))) = φ' x
    have hx : τ (Sum.inl x) = τ1 (Sum.inl x) := congrArg (fun f : L3 ↪ α => f x) (hτ.trans h1.symm)
    rw [hx, Equiv.symm_apply_apply]
    exact congrArg (fun f : L3 ↪ α => f x) h2
  have key' : ∀ τ : (L3 ⊕ (Bool × Fin m)) ≃ α, Phi τ = φ' → Phi (τ.trans π.symm) = φ := by
    intro τ hτ
    ext x
    show τ1 (τ2.symm (τ (Sum.inl x))) = φ x
    have hx : τ (Sum.inl x) = τ2 (Sum.inl x) := congrArg (fun f : L3 ↪ α => f x) (hτ.trans h2.symm)
    rw [hx, Equiv.symm_apply_apply]
    exact congrArg (fun f : L3 ↪ α => f x) h1
  refine Finset.card_bij' (fun τ _ => τ.trans π) (fun τ _ => τ.trans π.symm) (fun τ hτ => ?_)
    (fun τ hτ => ?_) (fun τ _ => ?_) (fun τ _ => ?_)
  · rw [Finset.mem_filter] at hτ ⊢
    exact ⟨Finset.mem_univ _, key τ hτ.2⟩
  · rw [Finset.mem_filter] at hτ ⊢
    exact ⟨Finset.mem_univ _, key' τ hτ.2⟩
  · ext x
    simp
  · ext x
    simp

theorem Phi_count {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (e : (L3 ⊕ (Bool × Fin m)) ≃ α) :
    ∃ c : ℕ, 0 < c ∧ (Fintype.card α).factorial = c * Fintype.card (L3 ↪ α) ∧
      ∀ F : (L3 ↪ α) → ℕ, ∑ τ : (L3 ⊕ (Bool × Fin m)) ≃ α, F (Phi τ) = c * ∑ φ, F φ := by
  have hsum : ∀ F : (L3 ↪ α) → ℕ, ∑ τ : (L3 ⊕ (Bool × Fin m)) ≃ α, F (Phi τ) =
      (Finset.univ.filter (fun τ : (L3 ⊕ (Bool × Fin m)) ≃ α => Phi τ = Phi e)).card * ∑ φ, F φ := by
    intro F
    rw [← Finset.sum_fiberwise' Finset.univ Phi F, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro φ _
    rw [Finset.sum_const, smul_eq_mul, Phi_fiber e φ (Phi e)]
  refine ⟨_, ?_, ?_, hsum⟩
  · exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  · have h := hsum (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
    rw [← h, Fintype.card_equiv e, Fintype.card_congr e]

def tupleE {α : Type*} (φ : L3 ↪ α) : α × α × α × α × α × α × α × α :=
  (φ (false, false, false), φ (true, true, false), φ (true, false, false), φ (false, true, false),
   φ (false, false, true), φ (true, true, true), φ (true, false, true), φ (false, true, true))

theorem tupleE_inj {α : Type*} : Function.Injective (@tupleE α) := by
  intro φ ψ h
  simp only [tupleE, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ext ⟨b1, b2, b3⟩
  cases b1 <;> cases b2 <;> cases b3 <;> assumption

theorem tuple_sum {α : Type*} [Fintype α] [DecidableEq α] (G : α × α × α × α × α × α × α × α → ℕ)
    (hG : ∀ t, G t ≤ 1) :
    ∑ t, G t ≤ ∑ φ : L3 ↪ α, G (tupleE φ) + ((Fintype.card α)^8 - Fintype.card (L3 ↪ α)) := by
  classical
  have himg : ∑ φ : L3 ↪ α, G (tupleE φ) = ∑ t ∈ Finset.univ.image tupleE, G t := by
    rw [Finset.sum_image (fun x _ y _ h => tupleE_inj h)]
  have hcard : (Finset.univ.image (@tupleE α)).card = Fintype.card (L3 ↪ α) := by
    rw [Finset.card_image_of_injective _ tupleE_inj, Finset.card_univ]
  have hsplit := Finset.sum_sdiff (f := G) (Finset.subset_univ (Finset.univ.image (@tupleE α)))
  have hle : ∑ x ∈ Finset.univ \ Finset.univ.image (@tupleE α), G x ≤
      (Finset.univ \ Finset.univ.image (@tupleE α)).card := by
    calc _ ≤ ∑ x ∈ Finset.univ \ Finset.univ.image (@tupleE α), 1 := Finset.sum_le_sum (fun x _ => hG x)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hc2 : (Finset.univ \ Finset.univ.image (@tupleE α)).card =
      (Fintype.card α)^8 - Fintype.card (L3 ↪ α) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard, Finset.card_univ]
    simp only [Fintype.card_prod]
    ring_nf
  rw [himg]
  omega

theorem tupleE_ne {α : Type*} {f : α → α → α → α → ℕ} {φ : L3 ↪ α}
    (h : P4 f (tupleE φ).1 (tupleE φ).2.1 (tupleE φ).2.2.1 (tupleE φ).2.2.2.1 (tupleE φ).2.2.2.2.1
      (tupleE φ).2.2.2.2.2.1 (tupleE φ).2.2.2.2.2.2.1 (tupleE φ).2.2.2.2.2.2.2 ≠ 0)
    (e1 e2 e3 e4 : Bool) :
    f (φ (e1, e1, false)) (φ (!e2, e2, false)) (φ (e3, e3, true)) (φ (!e4, e4, true)) ≠ 0 := by
  simp only [tupleE] at h
  apply P4_ne h
  · cases e1 <;> simp
  · cases e2 <;> simp
  · cases e3 <;> simp
  · cases e4 <;> simp

abbrev PP (m : ℕ) (Z : Finset (L3 ⊕ (Bool × Fin m))) : Prop :=
  cnt (PW m fx fx_inv) (PW m fy fy_inv) Z ≠ cnt (PW m g1 g1_inv) (PW m g2 g2_inv) Z

theorem quad_hit {m : ℕ} {α : Type*} [DecidableEq α] (τ : (L3 ⊕ (Bool × Fin m)) ≃ α) (Y : Finset α)
    (hY : Y.card = 4) (hP : PP m (Y.map τ.symm.toEmbedding)) :
    ∃ e1 e2 e3 e4 : Bool, Y = quad (Phi τ (e1, e1, false), Phi τ (!e2, e2, false), Phi τ (e3, e3, true),
      Phi τ (!e4, e4, true)) := by
  have h1 := (P_iff m _).1 hP
  obtain ⟨e1, e2, e3, e4, he⟩ := G3 _ h1.2
  refine ⟨e1, e2, e3, e4, ?_⟩
  have hq : quad (Phi τ (e1, e1, false), Phi τ (!e2, e2, false), Phi τ (e3, e3, true),
      Phi τ (!e4, e4, true)) = (qd e1 e2 e3 e4).map (Phi τ) := by
    simp [quad, qd, Finset.map_insert, Finset.map_singleton]
  rw [hq]
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hw' : Sum.inl w ∈ Y.map τ.symm.toEmbedding := by
      rw [← Finset.mem_toLeft, he]; exact hw
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hw'
    exact hw'
  · rw [hY, Finset.card_map, qd_card]

theorem Cl_compl {α : Type*} [Fintype α] [DecidableEq α] (p : α → α) (X : Finset α) :
    Cl p Xᶜ ↔ Cl p X := by
  simp only [Cl, Finset.mem_compl, not_iff_not]

theorem PP_compl {m : ℕ} (Z : Finset (L3 ⊕ (Bool × Fin m))) : PP m Zᶜ ↔ PP m Z := by
  have h : ∀ a b : Equiv.Perm (L3 ⊕ (Bool × Fin m)), cnt a b Zᶜ = cnt a b Z :=
    fun a b => cnt_congr (Cl_compl _ _) (Cl_compl _ _)
  simp only [PP, h]

theorem map_compl_eq {W α : Type*} [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
    (τ : W ≃ α) (X : Finset α) : Xᶜ.map τ.symm.toEmbedding = (X.map τ.symm.toEmbedding)ᶜ := by
  ext y
  simp [Finset.mem_map_equiv]

theorem part1_603 {α : Type*} [Fintype α] [DecidableEq α] (a1 a2 b1 b2 : Equiv.Perm α)
    (ha1 : IsM a1) (ha2 : IsM a2) (hb1 : IsM b1) (hb2 : IsM b2)
    (hE : ∀ X : Finset α, X.card = 2 → cnt a1 a2 X = cnt b1 b2 X)
    (h4 : ∀ X : Finset α, X.card = 4 → cnt a1 a2 X = cnt b1 b2 X) :
    (a1 = b1 ∧ a2 = b2) ∨ (a1 = b2 ∧ a2 = b1) := by
  by_contra hns
  have hn1 : ¬(a1 = b1 ∧ a2 = b2) := fun h => hns (Or.inl h)
  have hn2 : ¬(a1 = b2 ∧ a2 = b1) := fun h => hns (Or.inr h)
  have h16 : 16 ≤ (Finset.univ.filter (fun X : Finset α => X.card = 4 ∧ cnt a1 a2 X ≠ cnt b1 b2 X)).card :=
    part1_gen a1 a2 b1 b2 ha1 ha2 hb1 hb2 hE hn1 hn2
  have h0 : (Finset.univ.filter (fun X : Finset α => X.card = 4 ∧ cnt a1 a2 X ≠ cnt b1 b2 X)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro X _ hX
    exact hX.2 (h4 X hX.1)
  omega

theorem part2_gen {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (hq : 7 ≤ q)
    (hα : Fintype.card α = 2 * q) (H : Finset (Finset α))
    (hres : ∀ a1 a2 b1 b2 : Equiv.Perm α, IsM a1 → IsM a2 → IsM b1 → IsM b2 →
      (∀ X : Finset α, X.card = 2 → cnt a1 a2 X = cnt b1 b2 X) →
      (∀ X ∈ H, cnt a1 a2 X = cnt b1 b2 X) → (a1 = b1 ∧ a2 = b2) ∨ (a1 = b2 ∧ a2 = b1)) :
    q * ((2*q).choose 4 - H.card)^16 ≤ 494 * ((2*q).choose 4)^16 := by
  by_cases hq494 : q ≤ 494
  · exact Nat.mul_le_mul hq494 (Nat.pow_le_pow_left (Nat.sub_le _ _) 16)
  by_cases hHK : (2*q).choose 4 ≤ H.card
  · rw [Nat.sub_eq_zero_of_le hHK]; simp
  have hHK' : H.card < (2*q).choose 4 := by omega
  have hKpos : 0 < (2*q).choose 4 := Nat.choose_pos (by omega)
  have hW : Fintype.card (L3 ⊕ (Bool × Fin (q-4))) = Fintype.card α := by
    simp only [hα, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
  let e : (L3 ⊕ (Bool × Fin (q-4))) ≃ α := Fintype.equivOfCardEq hW
  have hall : ∀ τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α, ∃ X ∈ H, PP (q-4) (X.map τ.symm.toEmbedding) := by
    intro τ
    by_contra hcon
    have hcon' : ∀ X ∈ H, ¬ PP (q-4) (X.map τ.symm.toEmbedding) := fun X hX h => hcon ⟨X, hX, h⟩
    have h := hres (conj τ (PW (q-4) fx fx_inv)) (conj τ (PW (q-4) fy fy_inv))
      (conj τ (PW (q-4) g1 g1_inv)) (conj τ (PW (q-4) g2 g2_inv))
      (IsM_conj τ (IsM_PW _ _ _ fx_ne)) (IsM_conj τ (IsM_PW _ _ _ fy_ne))
      (IsM_conj τ (IsM_PW _ _ _ g1_ne)) (IsM_conj τ (IsM_PW _ _ _ g2_ne))
      (fun X hX => by
        rw [cnt_conj, cnt_conj]
        exact base_edge _ _ (by rw [Finset.card_map]; exact hX))
      (fun X hX => by
        rw [cnt_conj, cnt_conj]
        exact not_not.mp (hcon' X hX))
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact ne1 _ (conj_inj τ h)
    · exact ne2 _ (conj_inj τ h)
  set H4 : Finset (Finset α) := H.filter (fun X => X.card = 4) ∪
    (H.filter (fun X => X.card = 2*q - 4)).image (fun X => Xᶜ) with hH4
  set Ho : Finset (Finset α) := H.filter (fun X => X.card ≠ 4 ∧ X.card ≠ 2*q - 4) with hHo
  have hH4c : ∀ Y ∈ H4, Y.card = 4 := by
    intro Y hY
    rw [hH4, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hY
    rcases hY with ⟨_, h⟩ | ⟨X, hX, rfl⟩
    · exact h
    · rw [Finset.mem_filter] at hX
      rw [Finset.card_compl, hα, hX.2]; omega
  have hH4card : H4.card ≤ H.card := by
    calc H4.card ≤ (H.filter (fun X => X.card = 4)).card +
          ((H.filter (fun X => X.card = 2*q - 4)).image (fun X => Xᶜ)).card := Finset.card_union_le _ _
      _ ≤ (H.filter (fun X => X.card = 4)).card + (H.filter (fun X => X.card = 2*q - 4)).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = (H.filter (fun X => X.card = 4) ∪ H.filter (fun X => X.card = 2*q - 4)).card := by
          rw [Finset.card_union_of_disjoint]
          rw [Finset.disjoint_filter]
          intro X _ h1 h2
          omega
      _ ≤ H.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
  have hHocard : Ho.card ≤ H.card := Finset.card_le_card (Finset.filter_subset _ _)
  let f : α → α → α → α → ℕ := fun a b c d => if quad (a, b, c, d) ∈ H4 then 0 else 1
  have hf1 : ∀ a b c d, f a b c d ≤ 1 := by
    intro a b c d
    show (if quad (a, b, c, d) ∈ H4 then 0 else 1) ≤ 1
    split_ifs <;> omega
  let G : α × α × α × α × α × α × α × α → ℕ := fun t =>
    P4 f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2
  have hG1 : ∀ t, G t ≤ 1 := fun t => P4_le hf1 _ _ _ _ _ _ _ _
  have hkey : ∀ τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α, G (tupleE (Phi τ)) ≠ 0 →
      ∃ X ∈ Ho, PP (q-4) (X.map τ.symm.toEmbedding) := by
    intro τ hGτ
    have hno : ∀ Y ∈ H4, ¬ PP (q-4) (Y.map τ.symm.toEmbedding) := by
      intro Y hY hP
      obtain ⟨e1, e2, e3, e4, hYeq⟩ := quad_hit τ Y (hH4c Y hY) hP
      have hne := tupleE_ne (f := f) hGτ e1 e2 e3 e4
      apply hne
      show (if quad _ ∈ H4 then 0 else 1) = 0
      rw [← hYeq]
      simp [hY]
    obtain ⟨X, hXH, hXP⟩ := hall τ
    by_cases h4 : X.card = 4
    · exact absurd hXP (hno X (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hXH, h4⟩)))
    by_cases h4' : X.card = 2*q - 4
    · exfalso
      apply hno Xᶜ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨X, Finset.mem_filter.2 ⟨hXH, h4'⟩, rfl⟩))
      rw [map_compl_eq, PP_compl]
      exact hXP
    · exact ⟨X, Finset.mem_filter.2 ⟨hXH, h4, h4'⟩, hXP⟩
  have hT2le : ∑ τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α, G (tupleE (Phi τ)) ≤
      ∑ X ∈ Ho, (Finset.univ.filter (fun τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α =>
        PP (q-4) (X.map τ.symm.toEmbedding))).card := by
    calc ∑ τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α, G (tupleE (Phi τ))
        = ∑ τ ∈ Finset.univ.filter (fun τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α => G (tupleE (Phi τ)) ≠ 0),
            G (tupleE (Phi τ)) := (Finset.sum_filter_ne_zero _).symm
      _ ≤ ∑ τ ∈ Finset.univ.filter (fun τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α => G (tupleE (Phi τ)) ≠ 0),
            1 := Finset.sum_le_sum (fun τ _ => hG1 _)
      _ = (Finset.univ.filter (fun τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α => G (tupleE (Phi τ)) ≠ 0)).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ (Ho.biUnion (fun X => Finset.univ.filter (fun τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α =>
            PP (q-4) (X.map τ.symm.toEmbedding)))).card := by
          apply Finset.card_le_card
          intro τ hτ
          rw [Finset.mem_filter] at hτ
          obtain ⟨X, hX, hP⟩ := hkey τ hτ.2
          rw [Finset.mem_biUnion]
          exact ⟨X, hX, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩⟩
      _ ≤ _ := Finset.card_biUnion_le
  have hmid : ∀ X ∈ Ho, q * (2*q).choose 4 * (Finset.univ.filter
      (fun τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α => PP (q-4) (X.map τ.symm.toEmbedding))).card ≤
      480 * (2*q).factorial := by
    intro X hX
    rw [Finset.mem_filter] at hX
    have hfs := fiber_sets e (PP (q-4)) X
    rw [hα] at hfs
    have hcW := countW (q-4) X.card
    have hcI := countI2 q hq X.card hX.2.1 hX.2.2
    have hXle : X.card ≤ 2 * q := by have := Finset.card_le_univ X; omega
    have hpos : 0 < (2*q).choose X.card := Nat.choose_pos hXle
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc q * (2*q).choose 4 * (Finset.univ.filter
          (fun τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α => PP (q-4) (X.map τ.symm.toEmbedding))).card *
          (2*q).choose X.card
        = q * (2*q).choose 4 * ((2*q).choose X.card * (Finset.univ.filter
          (fun τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α => PP (q-4) (X.map τ.symm.toEmbedding))).card) := by
          ring
      _ = q * (2*q).choose 4 * ((2*q).factorial * (Finset.univ.filter
          (fun Z : Finset (L3 ⊕ (Bool × Fin (q-4))) => Z.card = X.card ∧ PP (q-4) Z)).card) := by
          rw [hfs]
      _ ≤ q * (2*q).choose 4 * ((2*q).factorial * (16 * (Finset.univ.filter
          (fun I : Finset (Fin (q-4)) => 4 + 2 * I.card = X.card)).card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcW)
      _ = 16 * (2*q).factorial * (q * (2*q).choose 4 * (Finset.univ.filter
          (fun I : Finset (Fin (q-4)) => 4 + 2 * I.card = X.card)).card) := by ring
      _ ≤ 16 * (2*q).factorial * (30 * (2*q).choose X.card) := Nat.mul_le_mul_left _ hcI
      _ = 480 * (2*q).factorial * (2*q).choose X.card := by ring
  obtain ⟨c, hc0, hfact, hsumF⟩ := Phi_count e
  rw [hα] at hfact
  have hD8 : Fintype.card (L3 ↪ α) = (2*q).descFactorial 8 := by
    rw [Fintype.card_embedding_eq, hα]
    rfl
  have h1 : c * ∑ φ : L3 ↪ α, G (tupleE φ) ≤
      ∑ X ∈ Ho, (Finset.univ.filter (fun τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α =>
        PP (q-4) (X.map τ.symm.toEmbedding))).card := by
    calc c * ∑ φ : L3 ↪ α, G (tupleE φ) = ∑ τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α, G (tupleE (Phi τ)) :=
          (hsumF (fun φ => G (tupleE φ))).symm
      _ ≤ _ := hT2le
  have h2 : q * (2*q).choose 4 * ∑ X ∈ Ho, (Finset.univ.filter
      (fun τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α => PP (q-4) (X.map τ.symm.toEmbedding))).card ≤
      480 * Ho.card * (2*q).factorial := by
    rw [Finset.mul_sum]
    calc ∑ X ∈ Ho, q * (2*q).choose 4 * (Finset.univ.filter
          (fun τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α => PP (q-4) (X.map τ.symm.toEmbedding))).card
        ≤ ∑ X ∈ Ho, 480 * (2*q).factorial := Finset.sum_le_sum hmid
      _ = 480 * Ho.card * (2*q).factorial := by rw [Finset.sum_const, smul_eq_mul]; ring
  have h3 := tuple_sum G hG1
  rw [hα, hD8] at h3
  have h4 := bx4 f
  rw [hα] at h4
  have h4' : ∑ t, G t = ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c', ∑ d, ∑ d', P4 f a a' b b' c c' d d' := by
    simp only [G, Fintype.sum_prod_type]
  rw [← h4'] at h4
  have h5 := quad_count H4 hH4c
  rw [hα] at h5
  have h6 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d +
      (Finset.univ.filter (fun t : α × α × α × α => quad t ∈ H4)).card = (2*q)^4 := by
    have hs : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d =
        ∑ t : α × α × α × α, (if quad t ∈ H4 then 0 else 1) := by
      simp only [f, Fintype.sum_prod_type]
    have e1 : ∀ t : α × α × α × α, (if quad t ∈ H4 then 0 else 1) + (if quad t ∈ H4 then 1 else 0) = 1 := by
      intro t; split_ifs <;> rfl
    rw [hs, Finset.card_filter, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun t _ => e1 t),
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
    simp only [Fintype.card_prod, hα]
    ring
  have h7 := desc8 (2*q)
  have h8 := Nat.descFactorial_le_pow (2*q) 8
  rw [hD8] at hfact
  generalize hS0 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = S0 at h4 h6
  generalize hS4 : ∑ t, G t = S4 at h3 h4
  generalize hSp : ∑ φ : L3 ↪ α, G (tupleE φ) = Sp at h1 h3
  generalize hA : (Finset.univ.filter (fun t : α × α × α × α => quad t ∈ H4)).card = A at h5 h6
  generalize hT : ∑ X ∈ Ho, (Finset.univ.filter (fun τ : (L3 ⊕ (Bool × Fin (q-4))) ≃ α =>
        PP (q-4) (X.map τ.symm.toEmbedding))).card = T2 at h1 h2
  generalize hDD : (2*q).descFactorial 8 = D8 at h3 h7 h8 hfact
  generalize hKK : (2*q).choose 4 = K at hKpos hHK' h5 h2 ⊢
  generalize hnn : 2 * q = n at h3 h4 h5 h6 h7 h8 hfact h2
  have hj1 : q * K * Sp ≤ 480 * Ho.card * D8 := by
    have : c * (q * K * Sp) ≤ c * (480 * Ho.card * D8) := by
      calc c * (q * K * Sp) = q * K * (c * Sp) := by ring
        _ ≤ q * K * T2 := Nat.mul_le_mul_left _ h1
        _ ≤ 480 * Ho.card * n.factorial := h2
        _ = c * (480 * Ho.card * D8) := by rw [hfact]; ring
    exact Nat.le_of_mul_le_mul_left this hc0
  have hsub : n^8 - D8 ≤ 28 * n^7 := by omega
  have hj : q * K * S4 ≤ 480 * Ho.card * n^8 + 28 * q * K * n^7 := by
    calc q * K * S4 ≤ q * K * (Sp + (n^8 - D8)) := Nat.mul_le_mul_left _ h3
      _ = q * K * Sp + q * K * (n^8 - D8) := by ring
      _ ≤ 480 * Ho.card * D8 + q * K * (28 * n^7) := Nat.add_le_add hj1 (Nat.mul_le_mul_left _ hsub)
      _ ≤ 480 * Ho.card * n^8 + q * K * (28 * n^7) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ h8) _
      _ = 480 * Ho.card * n^8 + 28 * q * K * n^7 := by ring
  have hk : n^4 * (K - H4.card) ≤ K * S0 := by
    have hAle : A ≤ n^4 := by omega
    have hH4K : H4.card ≤ K := by omega
    have hS0e : S0 = n^4 - A := by omega
    rw [hS0e]
    zify [hAle, hH4K]
    have h5' : ((K : ℤ) * (A : ℤ)) ≤ (H4.card : ℤ) * ((n : ℤ)^4) := by exact_mod_cast h5
    nlinarith [h5']
  have hl : n^8 * (K - H4.card)^16 ≤ K^16 * S4 := by
    have h16 : (n^4 * (K - H4.card))^16 ≤ (K * S0)^16 := Nat.pow_le_pow_left hk 16
    have hnpos : 0 < n := by omega
    have hpos : 0 < n^56 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc n^56 * (n^8 * (K - H4.card)^16) = (n^4 * (K - H4.card))^16 := by ring
      _ ≤ (K * S0)^16 := h16
      _ = K^16 * S0^16 := by ring
      _ ≤ K^16 * (n^56 * S4) := Nat.mul_le_mul_left _ h4
      _ = n^56 * (K^16 * S4) := by ring
  have hfin : q * (K - H4.card)^16 ≤ 494 * K^16 := by
    have hHoK : Ho.card ≤ K := by omega
    have hm2 : 480 * Ho.card * n^8 + 28 * q * K * n^7 ≤ 480 * K * n^8 + 28 * q * K * n^7 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hHoK)) _
    have hpos : 0 < q * K * n^7 := by
      have hnpos : 0 < n := by omega
      have : 0 < n^7 := by positivity
      exact Nat.mul_pos (Nat.mul_pos (by omega) hKpos) this
    have hm4 : (q * K * n^7) * (2 * (q * (K - H4.card)^16)) ≤ (q * K * n^7) * (2 * (494 * K^16)) := by
      calc (q * K * n^7) * (2 * (q * (K - H4.card)^16))
          = q * K * (n^8 * (K - H4.card)^16) := by rw [← hnn]; ring
        _ ≤ q * K * (K^16 * S4) := Nat.mul_le_mul_left _ hl
        _ = K^16 * (q * K * S4) := by ring
        _ ≤ K^16 * (480 * Ho.card * n^8 + 28 * q * K * n^7) := Nat.mul_le_mul_left _ hj
        _ ≤ K^16 * (480 * K * n^8 + 28 * q * K * n^7) := Nat.mul_le_mul_left _ hm2
        _ = (q * K * n^7) * (2 * (494 * K^16)) := by rw [← hnn]; ring
    have := Nat.le_of_mul_le_mul_left hm4 hpos
    omega
  calc q * (K - H.card)^16 ≤ q * (K - H4.card)^16 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 16)
    _ ≤ 494 * K^16 := hfin

end PEqualNP.Outside.L_pcx_603

theorem PEqualNP.Outside.L_pcx_603 :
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
      let resolves := fun (H : Finset (Finset V)) =>
        ∀ A B : M × M, edgeEq A B → (∀ X ∈ H, count A X = count B X) → same A B
      resolves (Finset.univ.filter (fun X : Finset V => X.card = 4)) ∧
        ∀ H : Finset (Finset V), resolves H → q * (K-H.card)^16 ≤ 494 * K^16 := by
  intro q hq V M hit count same edgeEq K resolves
  refine ⟨?_, ?_⟩
  · intro A B hE hH
    rcases PEqualNP.Outside.L_pcx_603.part1_603 A.1.val A.2.val B.1.val B.2.val A.1.2 A.2.2 B.1.2
      B.2.2 hE (fun X hX => hH X ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).2 ⟨Finset.mem_univ _, hX⟩)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  · intro H hres
    exact PEqualNP.Outside.L_pcx_603.part2_gen q hq (Fintype.card_fin _) H
      (fun a1 a2 b1 b2 h1 h2 h3 h4 hE hH => by
        rcases hres (⟨a1, h1⟩, ⟨a2, h2⟩) (⟨b1, h3⟩, ⟨b2, h4⟩) hE hH with h | ⟨h, h'⟩
        · exact Or.inl ⟨congrArg (fun p => p.1.val) h, congrArg (fun p => p.2.val) h⟩
        · exact Or.inr ⟨congrArg Subtype.val h, congrArg Subtype.val h'⟩)
