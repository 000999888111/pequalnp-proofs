import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2063

open Finset

section gen

variable {V : Type} [DecidableEq V]

theorem inter_eq_iff {x e s : Finset V} (hs : s ⊆ e) :
    x ∩ e = s ↔ ∀ v ∈ e, (v ∈ x ↔ v ∈ s) := by
  constructor
  · rintro rfl v hv
    simp [hv]
  · intro h
    ext v
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2⟩
      exact (h v h2).1 h1
    · intro hv
      exact ⟨(h v (hs hv)).2 hv, hs hv⟩

theorem fires_pair (x y e s : Finset V) :
    (∃ w ∈ ({x, y} : Finset (Finset V)), w ∩ e = s) ↔ (x ∩ e = s ∨ y ∩ e = s) := by
  simp

abbrev tagG (X : Finset V) (v : V) (z : Finset V × Finset V) : Prop :=
  X ∩ z.1 ≠ z.2 ∧ insert v X ∩ z.1 = z.2

theorem tag_mem {X : Finset V} {v : V} {z : Finset V × Finset V} (h : tagG X v z) :
    v ∈ z.1 := by
  by_contra hv
  apply h.1
  rw [← h.2, Finset.insert_inter_of_notMem hv]

theorem tag_snd {X : Finset V} {v : V} {z : Finset V × Finset V} (h : tagG X v z) :
    z.2 = insert v (X ∩ z.1) := by
  rw [← h.2, Finset.insert_inter_of_mem (tag_mem h)]

theorem tag_uniq {X : Finset V} {u v : V} {z : Finset V × Finset V} (hu : u ∉ X)
    (h1 : tagG X u z) (h2 : tagG X v z) : u = v := by
  have hu1 : u ∈ z.2 := by
    rw [tag_snd h1]
    exact Finset.mem_insert_self _ _
  rw [tag_snd h2] at hu1
  rcases Finset.mem_insert.1 hu1 with h | h
  · exact h
  · exact absurd (Finset.mem_inter.1 h).1 hu

theorem dist_tag (X : Finset V) (u v : V) (z : Finset V × Finset V)
    (h : ¬ ((∃ w ∈ ({X, insert u X} : Finset (Finset V)), w ∩ z.1 = z.2) ↔
      (∃ w ∈ ({X, insert v X} : Finset (Finset V)), w ∩ z.1 = z.2))) :
    tagG X u z ∨ tagG X v z := by
  rw [fires_pair, fires_pair] at h
  unfold tagG
  tauto

theorem tag_fires {X : Finset V} {u v : V} {z : Finset V × Finset V} (hu : u ∉ X)
    (huv : u ≠ v) (h : tagG X u z) :
    (∃ w ∈ ({X, insert u X} : Finset (Finset V)), w ∩ z.1 = z.2) ∧
      ¬ (∃ w ∈ ({X, insert v X} : Finset (Finset V)), w ∩ z.1 = z.2) := by
  rw [fires_pair, fires_pair]
  refine ⟨Or.inr h.2, ?_⟩
  rintro (h3 | h3)
  · exact h.1 h3
  · exact huv (tag_uniq hu h ⟨h.1, h3⟩)

theorem base_no_tag {X : Finset V} {v : V} (hv : v ∉ X) (cr : Finset V → Prop)
    (hcr : ∀ e : Finset V, v ∈ e → (cr e ↔ ¬ Disjoint e X)) {z : Finset V × Finset V}
    (hb : z.2 = ∅ ∨ (z.1.card = 2 ∧ ((cr z.1 ∧ z.2.card = 1) ∨ (¬ cr z.1 ∧ z.2 = z.1)))) :
    ¬ tagG X v z := by
  intro h
  have hm := tag_mem h
  have hs := tag_snd h
  rcases hb with hb | ⟨hc, hb⟩
  · rw [hs] at hb
    exact Finset.insert_ne_empty _ _ hb
  rcases hb with ⟨hcr1, hc1⟩ | ⟨hcr1, he⟩
  · rw [hcr z.1 hm, Finset.not_disjoint_iff] at hcr1
    obtain ⟨w, hw1, hw2⟩ := hcr1
    have : 1 < z.2.card := by
      rw [Finset.one_lt_card]
      refine ⟨v, ?_, w, ?_, ?_⟩
      · rw [hs]; exact Finset.mem_insert_self _ _
      · rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_inter.2 ⟨hw2, hw1⟩)
      · rintro rfl; exact hv hw2
    omega
  · rw [hcr z.1 hm, not_not] at hcr1
    have h0 : X ∩ z.1 = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty]
      exact hcr1.symm
    rw [h0] at hs
    rw [← he, hs] at hc
    simp at hc

theorem tag_shape {X : Finset V} {v : V} {z : Finset V × Finset V}
    (hp : (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1) (h : tagG X v z) :
    ∃ w, z = (({v, w} : Finset V), insert v X ∩ {v, w}) := by
  have hm := tag_mem h
  have key : ∃ w, z.1 = {v, w} := by
    rcases hp.1 with h1 | h2
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
      rw [ha, Finset.mem_singleton] at hm
      subst hm
      exact ⟨v, by rw [ha, Finset.pair_eq_singleton]⟩
    · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h2
      rw [he] at hm
      rcases Finset.mem_insert.1 hm with h3 | h3
      · subst h3
        exact ⟨b, he⟩
      · rw [Finset.mem_singleton] at h3
        subst h3
        exact ⟨a, by rw [he, Finset.pair_comm]⟩
  obtain ⟨w, hw⟩ := key
  refine ⟨w, ?_⟩
  ext1
  · exact hw
  · rw [← h.2, hw]

theorem cross_pair {A B : Finset V} (hcov : ∀ v, v ∈ A ∨ v ∈ B) (hdis : ∀ v, v ∈ A → v ∉ B)
    (u v : V) : (¬ Disjoint ({u, v} : Finset V) A ∧ ¬ Disjoint ({u, v} : Finset V) B) ↔
      ¬ (u ∈ A ↔ v ∈ A) := by
  rw [Finset.not_disjoint_iff, Finset.not_disjoint_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  have h1 := hcov u
  have h2 := hcov v
  have h3 := hdis u
  have h4 := hdis v
  tauto

theorem pair_inter (x : Finset V) {u v : V} {s : Finset V} (hs : s ⊆ {u, v}) :
    x ∩ {u, v} = s ↔ ((u ∈ x ↔ u ∈ s) ∧ (v ∈ x ↔ v ∈ s)) := by
  rw [inter_eq_iff hs]
  simp

theorem extract {A B : Finset V} (hcov : ∀ v, v ∈ A ∨ v ∈ B) (hdis : ∀ v, v ∈ A → v ∉ B)
    {x y x' y' : Finset V}
    (h : ∀ z : Finset V × Finset V, ((z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1) →
      (z.2 = ∅ ∨ (z.1.card = 2 ∧
        (((¬ Disjoint z.1 A ∧ ¬ Disjoint z.1 B) ∧ z.2.card = 1) ∨
          (¬ (¬ Disjoint z.1 A ∧ ¬ Disjoint z.1 B) ∧ z.2 = z.1)))) →
      ((x ∩ z.1 = z.2 ∨ y ∩ z.1 = z.2) ↔ (x' ∩ z.1 = z.2 ∨ y' ∩ z.1 = z.2))) :
    (∀ v, (v ∉ x ∨ v ∉ y) ↔ (v ∉ x' ∨ v ∉ y')) ∧
    (∀ u v, u ≠ v → (((u ∉ x ∧ v ∉ x) ∨ (u ∉ y ∧ v ∉ y)) ↔
      ((u ∉ x' ∧ v ∉ x') ∨ (u ∉ y' ∧ v ∉ y')))) ∧
    (∀ u v, u ≠ v → (u ∈ A ↔ v ∈ A) → (((u ∈ x ∧ v ∈ x) ∨ (u ∈ y ∧ v ∈ y)) ↔
      ((u ∈ x' ∧ v ∈ x') ∨ (u ∈ y' ∧ v ∈ y')))) ∧
    (∀ u v, u ≠ v → ¬ (u ∈ A ↔ v ∈ A) → (((u ∈ x ∧ v ∉ x) ∨ (u ∈ y ∧ v ∉ y)) ↔
      ((u ∈ x' ∧ v ∉ x') ∨ (u ∈ y' ∧ v ∉ y')))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    have := h ({v}, ∅) ⟨Or.inl (Finset.card_singleton v), Finset.empty_subset _⟩ (Or.inl rfl)
    simpa [inter_eq_iff (Finset.empty_subset _)] using this
  · intro u v huv
    have := h ({u, v}, ∅) ⟨Or.inr (Finset.card_pair huv), Finset.empty_subset _⟩ (Or.inl rfl)
    simp only [pair_inter _ (Finset.empty_subset _)] at this
    simpa using this
  · intro u v huv hs
    have := h ({u, v}, {u, v}) ⟨Or.inr (Finset.card_pair huv), subset_refl _⟩
      (Or.inr ⟨Finset.card_pair huv, Or.inr ⟨by rw [cross_pair hcov hdis]; tauto, rfl⟩⟩)
    simp only [pair_inter _ (subset_refl _)] at this
    simpa using this
  · intro u v huv hs
    have hsub : ({u} : Finset V) ⊆ {u, v} := by simp
    have := h ({u, v}, {u}) ⟨Or.inr (Finset.card_pair huv), hsub⟩
      (Or.inr ⟨Finset.card_pair huv, Or.inl ⟨by rw [cross_pair hcov hdis]; exact hs,
        Finset.card_singleton u⟩⟩)
    simp only [pair_inter _ hsub] at this
    simpa [Ne.symm huv] using this


def HH (A x y x' y' : Finset V) : Prop :=
    (∀ v, (v ∉ x ∨ v ∉ y) ↔ (v ∉ x' ∨ v ∉ y')) ∧
    (∀ u v, u ≠ v → (((u ∉ x ∧ v ∉ x) ∨ (u ∉ y ∧ v ∉ y)) ↔
      ((u ∉ x' ∧ v ∉ x') ∨ (u ∉ y' ∧ v ∉ y')))) ∧
    (∀ u v, u ≠ v → (u ∈ A ↔ v ∈ A) → (((u ∈ x ∧ v ∈ x) ∨ (u ∈ y ∧ v ∈ y)) ↔
      ((u ∈ x' ∧ v ∈ x') ∨ (u ∈ y' ∧ v ∈ y')))) ∧
    (∀ u v, u ≠ v → ¬ (u ∈ A ↔ v ∈ A) → (((u ∈ x ∧ v ∉ x) ∨ (u ∈ y ∧ v ∉ y)) ↔
      ((u ∈ x' ∧ v ∉ x') ∨ (u ∈ y' ∧ v ∉ y'))))

theorem HH_swap {A x y x' y' : Finset V} (h : HH A x y x' y') : HH A y x x' y' :=
  ⟨fun v => or_comm.trans (h.1 v), fun u v huv => or_comm.trans (h.2.1 u v huv),
    fun u v huv hs => or_comm.trans (h.2.2.1 u v huv hs),
    fun u v huv hs => or_comm.trans (h.2.2.2 u v huv hs)⟩

theorem HH_symm {A x y x' y' : Finset V} (h : HH A x y x' y') : HH A x' y' x y :=
  ⟨fun v => (h.1 v).symm, fun u v huv => (h.2.1 u v huv).symm,
    fun u v huv hs => (h.2.2.1 u v huv hs).symm,
    fun u v huv hs => (h.2.2.2 u v huv hs).symm⟩

theorem lemU00 {A x y x' y' : Finset V} {u0 : V} (h1 : u0 ∈ x) (h2 : u0 ∉ y) (h3 : u0 ∈ x')
    (h4 : u0 ∉ y') (H : HH A x y x' y') (HU : ∀ v, (v ∈ x ∨ v ∈ y) ↔ (v ∈ x' ∨ v ∈ y')) :
    x = x' ∧ y = y' := by
  have hy : ∀ v, v ∈ y ↔ v ∈ y' := by
    intro v
    by_cases hv : u0 = v
    · subst hv; tauto
    · have := H.2.1 u0 v hv; tauto
  refine ⟨?_, Finset.ext hy⟩
  ext v
  have := H.1 v; have := HU v; have := hy v; tauto

theorem lemU {A x y x' y' : Finset V} (hxy : x ≠ y) (H : HH A x y x' y')
    (HU : ∀ v, (v ∈ x ∨ v ∈ y) ↔ (v ∈ x' ∨ v ∈ y')) :
    ({x, y} : Finset (Finset V)) = {x', y'} := by
  have core : ∀ x y x' y' : Finset V, HH A x y x' y' →
      (∀ v, (v ∈ x ∨ v ∈ y) ↔ (v ∈ x' ∨ v ∈ y')) → ∀ u0, u0 ∈ x → u0 ∉ y →
      ({x, y} : Finset (Finset V)) = {x', y'} := by
    intro x y x' y' H HU u0 h1 h2
    have a1 := HU u0
    have a2 := H.1 u0
    by_cases h3 : u0 ∈ x'
    · have h4 : u0 ∉ y' := ((a2.1 (Or.inr h2)).resolve_left (not_not.2 h3))
      obtain ⟨rfl, rfl⟩ := lemU00 h1 h2 h3 h4 H HU
      rfl
    · have h4 : u0 ∈ y' := (a1.1 (Or.inl h1)).resolve_left h3
      have H' : HH A x y y' x' := HH_symm (HH_swap (HH_symm H))
      obtain ⟨rfl, rfl⟩ := lemU00 h1 h2 h4 h3 H' (fun v => (HU v).trans or_comm)
      exact Finset.pair_comm _ _
  obtain ⟨v, hv⟩ : ∃ v, ¬ (v ∈ x ↔ v ∈ y) := by
    by_contra hc
    exact hxy (Finset.ext fun v => by by_contra h; exact hc ⟨v, h⟩)
  by_cases hvx : v ∈ x
  · exact core x y x' y' H HU v hvx (fun h => hv (iff_of_true hvx h))
  · rw [Finset.pair_comm x y]
    exact core y x x' y' (HH_swap H) (fun w => or_comm.trans (HU w)) v
      (by by_contra h; exact hv (iff_of_false hvx h)) hvx

theorem pB {U Uy Ux' Uy' X Y X' Y' : Prop} (hx : U) (hy : ¬ Uy) (hx' : ¬ Ux') (hy' : ¬ Uy')
    (a1 : (U ∧ ¬ X) ∨ (Uy ∧ ¬ Y) ↔ (Ux' ∧ ¬ X') ∨ (Uy' ∧ ¬ Y'))
    (a2 : (¬ U ∧ ¬ X) ∨ (¬ Uy ∧ ¬ Y) ↔ (¬ Ux' ∧ ¬ X') ∨ (¬ Uy' ∧ ¬ Y'))
    (a3 : (X ∧ ¬ U) ∨ (Y ∧ ¬ Uy) ↔ (X' ∧ ¬ Ux') ∨ (Y' ∧ ¬ Uy')) :
    X ∧ (Y → X' ∧ Y') ∧ (¬ Y → ¬ X' ∧ ¬ Y') := by
  have hX : X := by
    by_contra hX
    rcases a1.1 (Or.inl ⟨hx, hX⟩) with ⟨h, -⟩ | ⟨h, -⟩
    · exact hx' h
    · exact hy' h
  refine ⟨hX, fun hY => ⟨?_, ?_⟩, fun hY => ⟨fun hX' => ?_, fun hY' => ?_⟩⟩
  · by_contra hX'
    rcases a2.2 (Or.inl ⟨hx', hX'⟩) with ⟨h, -⟩ | ⟨-, h⟩
    · exact h hx
    · exact h hY
  · by_contra hY'
    rcases a2.2 (Or.inr ⟨hy', hY'⟩) with ⟨h, -⟩ | ⟨-, h⟩
    · exact h hx
    · exact h hY
  · rcases a3.2 (Or.inl ⟨hX', hx'⟩) with ⟨-, h⟩ | ⟨h, -⟩
    · exact h hx
    · exact hY h
  · rcases a3.2 (Or.inr ⟨hY', hy'⟩) with ⟨-, h⟩ | ⟨h, -⟩
    · exact h hx
    · exact hY h

theorem pA {U Uy Ux' Uy' X Y X' Y' : Prop} (hx : U) (hy : ¬ Uy) (hx' : ¬ Ux') (hy' : ¬ Uy')
    (a1 : (U ∧ X) ∨ (Uy ∧ Y) ↔ (Ux' ∧ X') ∨ (Uy' ∧ Y'))
    (a2 : (¬ X ∨ ¬ Y) ↔ (¬ X' ∨ ¬ Y'))
    (a3 : (¬ U ∧ ¬ X) ∨ (¬ Uy ∧ ¬ Y) ↔ (¬ Ux' ∧ ¬ X') ∨ (¬ Uy' ∧ ¬ Y')) :
    ¬ X ∧ ¬ Y ∧ (¬ X' ∨ ¬ Y') := by
  have hnX : ¬ X := by
    intro hX
    rcases a1.1 (Or.inl ⟨hx, hX⟩) with ⟨h, -⟩ | ⟨h, -⟩
    · exact hx' h
    · exact hy' h
  have h2 := a2.1 (Or.inl hnX)
  refine ⟨hnX, ?_, h2⟩
  rcases h2 with h | h
  · rcases a3.2 (Or.inl ⟨hx', h⟩) with ⟨h', -⟩ | ⟨-, h'⟩
    · exact absurd hx h'
    · exact h'
  · rcases a3.2 (Or.inr ⟨hy', h⟩) with ⟨h', -⟩ | ⟨-, h'⟩
    · exact absurd hx h'
    · exact h'

theorem pC {W Wy Wx' Wy' Z Zy Zx' Zy' : Prop} (h1 : ¬ W) (h2 : ¬ Wy) (h3 : ¬ Zx') (h4 : ¬ Zy')
    (a : (W ∧ ¬ Z) ∨ (Wy ∧ ¬ Zy) ↔ (Wx' ∧ ¬ Zx') ∨ (Wy' ∧ ¬ Zy')) : (Wx' ↔ Wy') := by
  have k1 : ¬ Wx' := fun h => by
    rcases a.2 (Or.inl ⟨h, h3⟩) with ⟨h', -⟩ | ⟨h', -⟩
    · exact h1 h'
    · exact h2 h'
  have k2 : ¬ Wy' := fun h => by
    rcases a.2 (Or.inr ⟨h, h4⟩) with ⟨h', -⟩ | ⟨h', -⟩
    · exact h1 h'
    · exact h2 h'
  exact iff_of_false k1 k2

theorem pD {Y X' Y' : Prop} (h1 : Y → X' ∧ Y') (h2 : ¬ Y → ¬ X' ∧ ¬ Y') : (X' ↔ Y') := by
  by_cases hY : Y
  · exact iff_of_true (h1 hY).1 (h1 hY).2
  · exact iff_of_false (h2 hY).1 (h2 hY).2

theorem lemK {A x y x' y' : Finset V} {u : V} (H : HH A x y x' y')
    (hx : u ∈ x) (hy : u ∉ y) (hx' : u ∉ x') (hy' : u ∉ y') (hne : x' ≠ y') :
    (∀ v, v ∈ y ↔ ¬ (u ∈ A ↔ v ∈ A)) ∧ (∀ v, v ∈ x ↔ (v = u ∨ ¬ (u ∈ A ↔ v ∈ A))) := by
  obtain ⟨H1, H2, H3, H4⟩ := H
  have hB : ∀ v, ¬ (u ∈ A ↔ v ∈ A) → v ∈ x ∧ (v ∈ y → v ∈ x' ∧ v ∈ y') ∧
      (v ∉ y → v ∉ x' ∧ v ∉ y') := by
    intro v hv
    have huv : u ≠ v := by rintro rfl; exact hv Iff.rfl
    exact pB hx hy hx' hy' (H4 u v huv hv) (H2 u v huv) (H4 v u huv.symm (fun h => hv h.symm))
  have hA : ∀ w, w ≠ u → (u ∈ A ↔ w ∈ A) → w ∉ x ∧ w ∉ y ∧ (w ∉ x' ∨ w ∉ y') := by
    intro w hw hs
    exact pA hx hy hx' hy' (H3 u w (Ne.symm hw) hs) (H1 w) (H2 u w (Ne.symm hw))
  have hBy : ∀ v, ¬ (u ∈ A ↔ v ∈ A) → v ∈ y := by
    intro v0 hv0
    by_contra hyv0
    obtain ⟨hx0, hy0⟩ := (hB v0 hv0).2.2 hyv0
    apply hne
    ext w
    by_cases hw : w = u
    · rw [hw]; exact iff_of_false hx' hy'
    · by_cases hs : (u ∈ A ↔ w ∈ A)
      · obtain ⟨b1, b2, -⟩ := hA w hw hs
        have hwv : w ≠ v0 := by rintro rfl; exact hv0 hs
        have hs2 : ¬ (w ∈ A ↔ v0 ∈ A) := fun h => hv0 (hs.trans h)
        exact pC b1 b2 hx0 hy0 (H4 w v0 hwv hs2)
      · exact pD (hB w hs).2.1 (hB w hs).2.2
  refine ⟨fun v => ?_, fun v => ?_⟩
  · by_cases hs : (u ∈ A ↔ v ∈ A)
    · by_cases hv : v = u
      · rw [hv]; exact iff_of_false hy (fun h => h Iff.rfl)
      · exact iff_of_false (hA v hv hs).2.1 (fun h => h hs)
    · exact iff_of_true (hBy v hs) hs
  · by_cases hs : (u ∈ A ↔ v ∈ A)
    · by_cases hv : v = u
      · rw [hv]; exact iff_of_true hx (Or.inl rfl)
      · exact iff_of_false (hA v hv hs).1 (fun h => h.elim hv (fun h' => h' hs))
    · exact iff_of_true (hB v hs).1 (Or.inr hs)

theorem lemK2 {A x y x' y' : Finset V} {u : V} (O : Finset V)
    (hO : ∀ v, v ∈ O ↔ ¬ (u ∈ A ↔ v ∈ A)) (H : HH A x y x' y')
    (hu : u ∈ x ∨ u ∈ y) (hx' : u ∉ x') (hy' : u ∉ y') (hne : x' ≠ y') :
    (x = insert u O ∧ y = O) ∨ (x = O ∧ y = insert u O) := by
  have a1 := (H.1 u).2 (Or.inl hx')
  rcases hu with hu | hu
  · have hy : u ∉ y := a1.resolve_left (not_not.2 hu)
    obtain ⟨k1, k2⟩ := lemK H hu hy hx' hy' hne
    left
    constructor
    · ext v; rw [k2, Finset.mem_insert, hO]
    · ext v; rw [k1, hO]
  · have hx : u ∉ x := a1.resolve_right (not_not.2 hu)
    obtain ⟨k1, k2⟩ := lemK (HH_swap H) hu hx hx' hy' hne
    right
    constructor
    · ext v; rw [k1, hO]
    · ext v; rw [k2, Finset.mem_insert, hO]

theorem charHalf {A x y x' y' : Finset V} {u : V} (O : Finset V)
    (hO : ∀ v, v ∈ O ↔ ¬ (u ∈ A ↔ v ∈ A)) (H : HH A x y x' y') (hxy : x ≠ y) (hne : x' ≠ y')
    (hu : u ∈ x ∨ u ∈ y) (hx' : u ∉ x') (hy' : u ∉ y') :
    ∃ u', u' ≠ u ∧ (u ∈ A ↔ u' ∈ A) ∧
      ((x = insert u O ∧ y = O) ∨ (x = O ∧ y = insert u O)) ∧
      ((x' = insert u' O ∧ y' = O) ∨ (x' = O ∧ y' = insert u' O)) := by
  have hR := lemK2 O hO H hu hx' hy' hne
  have hU : ∀ w, w ∈ x ∨ w ∈ y ↔ w = u ∨ w ∈ O := by
    intro w
    rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Finset.mem_insert, or_assoc, or_self]
    · rw [Finset.mem_insert, or_left_comm, or_self]
  have hI : ∀ w, w ∈ O → w ∈ x ∧ w ∈ y := by
    intro w hw
    rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem hw, hw⟩
    · exact ⟨hw, Finset.mem_insert_of_mem hw⟩
  obtain ⟨u', hu'1, hu'2⟩ : ∃ u', (u' ∈ x' ∨ u' ∈ y') ∧ ¬ (u' ∈ x ∨ u' ∈ y) := by
    by_contra hc
    apply hne
    ext w
    by_cases hw : w ∈ x' ∨ w ∈ y'
    · have a4 : w ∈ x ∨ w ∈ y := by by_contra h; exact hc ⟨w, hw, h⟩
      have a5 : w ≠ u := by
        rintro rfl
        rcases hw with hw | hw
        · exact hx' hw
        · exact hy' hw
      have a7 := hI w (((hU w).1 a4).resolve_left a5)
      have a8 : ¬ (w ∉ x' ∨ w ∉ y') := fun h =>
        ((H.1 w).2 h).elim (fun h' => h' a7.1) (fun h' => h' a7.2)
      rcases not_or.1 a8 with ⟨b1, b2⟩
      exact iff_of_true (not_not.1 b1) (not_not.1 b2)
    · rcases not_or.1 hw with ⟨b1, b2⟩
      exact iff_of_false b1 b2
  have hside : (u ∈ A ↔ u' ∈ A) :=
    not_not.1 (fun h => hu'2 ((hU u').2 (Or.inr ((hO u').2 h))))
  have hne' : u' ≠ u := by
    rintro rfl
    rcases hu'1 with h | h
    · exact hx' h
    · exact hy' h
  refine ⟨u', hne', hside, hR, ?_⟩
  have hO' : ∀ v, v ∈ O ↔ ¬ (u' ∈ A ↔ v ∈ A) := by
    intro v; rw [hO]; exact not_congr (iff_congr hside Iff.rfl)
  exact lemK2 O hO' (HH_symm H) hu'1 (not_or.1 hu'2).1 (not_or.1 hu'2).2 hxy

theorem pair_of {x y O : Finset V} {u : V}
    (h : (x = insert u O ∧ y = O) ∨ (x = O ∧ y = insert u O)) :
    ({x, y} : Finset (Finset V)) = {O, insert u O} := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Finset.pair_comm _ _
  · rfl

theorem charF {A x y x' y' : Finset V} (hxy : x ≠ y) (hxy' : x' ≠ y') (H : HH A x y x' y')
    (hne : ({x, y} : Finset (Finset V)) ≠ {x', y'}) (Os : V → Finset V)
    (hO : ∀ u v, v ∈ Os u ↔ ¬ (u ∈ A ↔ v ∈ A)) :
    ∃ u u', u ≠ u' ∧ (u ∈ A ↔ u' ∈ A) ∧
      ({x, y} : Finset (Finset V)) = {Os u, insert u (Os u)} ∧
      ({x', y'} : Finset (Finset V)) = {Os u, insert u' (Os u)} := by
  obtain ⟨v0, hv0⟩ : ∃ v0, ¬ ((v0 ∈ x ∨ v0 ∈ y) ↔ (v0 ∈ x' ∨ v0 ∈ y')) := by
    by_contra hc
    exact hne (lemU hxy H (fun v => by by_contra h; exact hc ⟨v, h⟩))
  by_cases h1 : v0 ∈ x ∨ v0 ∈ y
  · have h2 : ¬ (v0 ∈ x' ∨ v0 ∈ y') := fun h => hv0 (iff_of_true h1 h)
    obtain ⟨u', hu'1, hu'2, hR, hR'⟩ := charHalf (Os v0) (hO v0) H hxy hxy' h1
      (not_or.1 h2).1 (not_or.1 h2).2
    exact ⟨v0, u', Ne.symm hu'1, hu'2, pair_of hR, pair_of hR'⟩
  · have h2 : v0 ∈ x' ∨ v0 ∈ y' := by by_contra h; exact hv0 (iff_of_false h1 h)
    obtain ⟨u', hu'1, hu'2, hR', hR⟩ := charHalf (Os v0) (hO v0) (HH_symm H) hxy' hxy h2
      (not_or.1 h1).1 (not_or.1 h1).2
    have hOs : Os u' = Os v0 := by
      ext v; rw [hO, hO]; exact not_congr (iff_congr hu'2.symm Iff.rfl)
    refine ⟨u', v0, hu'1, hu'2.symm, ?_, ?_⟩
    · rw [hOs]; exact pair_of hR
    · rw [hOs]; exact pair_of hR'


theorem good_of_read {base P : Finset (Finset V × Finset V)} {t : ℕ}
    (rep : Finset (Finset V × Finset V) → Finset (Finset V) → Finset (Finset V × Finset V))
    (h : ∃ read : Finset (Finset V × Finset V) → Finset (Finset V × Finset V) →
        Finset (Finset V × Finset V) → Finset (Finset V) → Prop,
      ∀ R : Finset (Finset V), R.card = 2 → ∀ F : Finset (Finset V × Finset V), F ⊆ P →
        F.card < t → ∀ C : Finset (Finset V),
          read (rep base R) F (rep (P \ F) R) C ↔ (R ∩ C).Nonempty) :
    ∀ F, F ⊆ P → F.card < t → ∀ R R' : Finset (Finset V), R.card = 2 → R'.card = 2 →
      rep base R = rep base R' → rep (P \ F) R = rep (P \ F) R' → R = R' := by
  obtain ⟨read, hread⟩ := h
  intro F hF hFt R R' hR hR' h1 h2
  have key : ∀ C, (R ∩ C).Nonempty ↔ (R' ∩ C).Nonempty := by
    intro C
    rw [← hread R hR F hF hFt C, ← hread R' hR' F hF hFt C, h1, h2]
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨w', hw'⟩ := (key {w}).1 ⟨w, Finset.mem_inter.2 ⟨hw, Finset.mem_singleton_self w⟩⟩
    rw [Finset.mem_inter, Finset.mem_singleton] at hw'
    rw [← hw'.2]
    exact hw'.1
  · rw [hR, hR']

theorem read_of_good {base P : Finset (Finset V × Finset V)} {t : ℕ}
    (rep : Finset (Finset V × Finset V) → Finset (Finset V) → Finset (Finset V × Finset V))
    (h : ∀ F, F ⊆ P → F.card < t → ∀ R R' : Finset (Finset V), R.card = 2 → R'.card = 2 →
      rep base R = rep base R' → rep (P \ F) R = rep (P \ F) R' → R = R') :
    ∃ read : Finset (Finset V × Finset V) → Finset (Finset V × Finset V) →
        Finset (Finset V × Finset V) → Finset (Finset V) → Prop,
      ∀ R : Finset (Finset V), R.card = 2 → ∀ F : Finset (Finset V × Finset V), F ⊆ P →
        F.card < t → ∀ C : Finset (Finset V),
          read (rep base R) F (rep (P \ F) R) C ↔ (R ∩ C).Nonempty := by
  refine ⟨fun X F Y C => ∃ R : Finset (Finset V), R.card = 2 ∧ rep base R = X ∧
    rep (P \ F) R = Y ∧ (R ∩ C).Nonempty, ?_⟩
  intro R hR F hF hFt C
  constructor
  · rintro ⟨R', hR', h1, h2, h3⟩
    rw [h F hF hFt R' R hR' hR h1 h2] at h3
    exact h3
  · intro h3
    exact ⟨R, hR, rfl, rfl, h3⟩

theorem side_low {base P : Finset (Finset V × Finset V)} {t k : ℕ}
    (rep : Finset (Finset V × Finset V) → Finset (Finset V) → Finset (Finset V × Finset V))
    (hrep : ∀ Q R z, z ∈ rep Q R ↔ z ∈ Q ∧ ∃ w ∈ R, w ∩ z.1 = z.2)
    (X : Finset V) (f : Fin k → V) (hf : Function.Injective f) (hX : ∀ i, f i ∉ X)
    (hb : ∀ z ∈ base, ∀ i, ¬ tagG X (f i) z)
    (hgood : ∀ F, F ⊆ P → F.card < t → ∀ R R' : Finset (Finset V), R.card = 2 → R'.card = 2 →
      rep base R = rep base R' → rep (P \ F) R = rep (P \ F) R' → R = R')
    (i j : Fin k) (hij : i ≠ j) :
    t ≤ (P.filter (tagG X (f i))).card + (P.filter (tagG X (f j))).card := by
  by_contra hlt
  have hD : (P.filter (fun z => tagG X (f i) z ∨ tagG X (f j) z)).card < t := by
    rw [Finset.filter_or]
    exact lt_of_le_of_lt (Finset.card_union_le _ _) (not_le.1 hlt)
  have hDP : P.filter (fun z => tagG X (f i) z ∨ tagG X (f j) z) ⊆ P := Finset.filter_subset _ _
  have hne : ∀ v, v ∉ X → X ≠ insert v X := fun v hv h => hv (h ▸ Finset.mem_insert_self v X)
  have hc2 : ∀ v, v ∉ X → ({X, insert v X} : Finset (Finset V)).card = 2 :=
    fun v hv => Finset.card_pair (hne v hv)
  have hb1 : rep base {X, insert (f i) X} = rep base {X, insert (f j) X} := by
    ext z
    rw [hrep, hrep]
    apply and_congr_right
    intro hz
    by_contra hc
    rcases dist_tag X (f i) (f j) z hc with h | h
    · exact hb z hz i h
    · exact hb z hz j h
  have hb2 : rep (P \ P.filter (fun z => tagG X (f i) z ∨ tagG X (f j) z)) {X, insert (f i) X} =
      rep (P \ P.filter (fun z => tagG X (f i) z ∨ tagG X (f j) z)) {X, insert (f j) X} := by
    ext z
    rw [hrep, hrep]
    apply and_congr_right
    intro hz
    by_contra hc
    have hzD : z ∈ P.filter (fun z => tagG X (f i) z ∨ tagG X (f j) z) := by
      rw [Finset.mem_filter]
      exact ⟨(Finset.mem_sdiff.1 hz).1, dist_tag X (f i) (f j) z hc⟩
    exact (Finset.mem_sdiff.1 hz).2 hzD
  have e := hgood _ hDP hD _ _ (hc2 _ (hX i)) (hc2 _ (hX j)) hb1 hb2
  have hm : insert (f i) X ∈ ({X, insert (f j) X} : Finset (Finset V)) := by
    rw [← e]; simp
  rw [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h
  · exact hne _ (hX i) h.symm
  · have : f i ∈ insert (f j) X := by rw [← h]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 this with h' | h'
    · exact hij (hf h')
    · exact hX i h'

theorem side_up {P F : Finset (Finset V × Finset V)} {t k : ℕ}
    (rep : Finset (Finset V × Finset V) → Finset (Finset V) → Finset (Finset V × Finset V))
    (hrep : ∀ Q R z, z ∈ rep Q R ↔ z ∈ Q ∧ ∃ w ∈ R, w ∩ z.1 = z.2)
    (X : Finset V) (f : Fin k → V) (hf : Function.Injective f) (hX : ∀ i, f i ∉ X)
    (hFt : F.card < t) (i j : Fin k) (hij : i ≠ j)
    (hpair : t ≤ (P.filter (tagG X (f i))).card + (P.filter (tagG X (f j))).card) :
    rep (P \ F) {X, insert (f i) X} ≠ rep (P \ F) {X, insert (f j) X} := by
  intro heq
  have hdisj : Disjoint (P.filter (tagG X (f i))) (P.filter (tagG X (f j))) :=
    Finset.disjoint_filter.2 (fun z _ h1 h2 => hij (hf (tag_uniq (hX i) h1 h2)))
  have hcard := Finset.card_union_of_disjoint hdisj
  obtain ⟨z, hz, hzF⟩ : ∃ z ∈ P.filter (tagG X (f i)) ∪ P.filter (tagG X (f j)), z ∉ F := by
    by_contra hc
    have hsub : P.filter (tagG X (f i)) ∪ P.filter (tagG X (f j)) ⊆ F := by
      intro z hz; by_contra h; exact hc ⟨z, hz, h⟩
    have := Finset.card_le_card hsub
    omega
  have hne : f i ≠ f j := fun h => hij (hf h)
  rcases Finset.mem_union.1 hz with hz | hz
  · rw [Finset.mem_filter] at hz
    obtain ⟨k1, k2⟩ := tag_fires (hX i) hne hz.2
    have : z ∈ rep (P \ F) {X, insert (f i) X} :=
      (hrep _ _ _).2 ⟨Finset.mem_sdiff.2 ⟨hz.1, hzF⟩, k1⟩
    rw [heq, hrep] at this
    exact k2 this.2
  · rw [Finset.mem_filter] at hz
    obtain ⟨k1, k2⟩ := tag_fires (hX j) (Ne.symm hne) hz.2
    have : z ∈ rep (P \ F) {X, insert (f j) X} :=
      (hrep _ _ _).2 ⟨Finset.mem_sdiff.2 ⟨hz.1, hzF⟩, k1⟩
    rw [← heq, hrep] at this
    exact k2 this.2

theorem tag_card_le [Fintype V] (X : Finset V) (v : V) (P : Finset (Finset V × Finset V))
    (hP : ∀ z ∈ P, (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1) :
    (P.filter (tagG X v)).card ≤ Fintype.card V := by
  calc (P.filter (tagG X v)).card
      ≤ (Finset.univ.image (fun w : V => (({v, w} : Finset V), insert v X ∩ {v, w}))).card := by
        apply Finset.card_le_card
        intro z hz
        rw [Finset.mem_filter] at hz
        obtain ⟨w, hw⟩ := tag_shape (hP z hz.1) hz.2
        exact Finset.mem_image.2 ⟨w, Finset.mem_univ _, hw.symm⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card V := Finset.card_univ

theorem sum_lb {k t : ℕ} (hk : 2 ≤ k) (c : Fin k → ℕ) (h : ∀ i j, i ≠ j → t ≤ c i + c j) :
    k * ((t + 1) / 2) - t % 2 ≤ ∑ i, c i := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ c ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  obtain ⟨j0, hj0⟩ := exists_ne i0
  have hT : ∀ j, j ≠ i0 → (t + 1) / 2 ≤ c j := by
    intro j hj
    have h1 := h j i0 hj
    have h2 := hi0 j (Finset.mem_univ _)
    omega
  have hmem : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.2 ⟨hj0, Finset.mem_univ _⟩
  have hsplit : ∑ i, c i = c i0 + (c j0 + ∑ i ∈ (Finset.univ.erase i0).erase j0, c i) := by
    rw [Finset.add_sum_erase _ _ hmem, Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hcard : ((Finset.univ.erase i0).erase j0).card = k - 2 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hrest : (k - 2) * ((t + 1) / 2) ≤ ∑ i ∈ (Finset.univ.erase i0).erase j0, c i := by
    rw [← hcard, ← smul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro i hi
    exact hT i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))
  have h3 := h i0 j0 (Ne.symm hj0)
  have h4 : k * ((t + 1) / 2) = (k - 2) * ((t + 1) / 2) + 2 * ((t + 1) / 2) := by
    rw [← add_mul, Nat.sub_add_cancel hk]
  omega

theorem sum_tag_eq {k : ℕ} (X : Finset V) (f : Fin k → V) (hf : Function.Injective f)
    (hX : ∀ i, f i ∉ X) (P : Finset (Finset V × Finset V)) :
    ∑ i, (P.filter (tagG X (f i))).card =
      (Finset.univ.biUnion (fun i => P.filter (tagG X (f i)))).card := by
  rw [Finset.card_biUnion]
  intro i _ j _ hij
  exact Finset.disjoint_filter.2 (fun z _ h1 h2 => hij (hf (tag_uniq (hX i) h1 h2)))

theorem inter_le {p q : ℕ} (fa : Fin p → V) (fb : Fin q → V) (hab : ∀ i a, fa i ≠ fb a)
    (A B : Finset V) (hB : ∀ v, v ∈ B ↔ ∃ a, fb a = v)
    (P : Finset (Finset V × Finset V))
    (hP : ∀ z ∈ P, (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1) :
    ((Finset.univ.biUnion (fun i => P.filter (tagG B (fa i)))) ∩
      (Finset.univ.biUnion (fun a => P.filter (tagG A (fb a))))).card ≤ p * q := by
  calc _ ≤ (Finset.univ.image (fun x : Fin p × Fin q =>
          (({fa x.1, fb x.2} : Finset V), ({fa x.1, fb x.2} : Finset V)))).card := by
        apply Finset.card_le_card
        intro z hz
        rw [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_biUnion] at hz
        obtain ⟨⟨i, -, hi⟩, ⟨a, -, ha⟩⟩ := hz
        rw [Finset.mem_filter] at hi ha
        have m1 := tag_mem hi.2
        have m2 := tag_mem ha.2
        have hfbB : fb a ∈ B := (hB _).2 ⟨a, rfl⟩
        have e1 : z.1 = {fa i, fb a} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro v hv
            rw [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact m1
            · exact m2
          · rw [Finset.card_pair (hab i a)]
            rcases (hP z hi.1).1 with h | h <;> omega
        have e2 : z.2 = {fa i, fb a} := by
          rw [tag_snd hi.2, e1]
          ext v
          simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro (h | ⟨-, h⟩)
            · exact Or.inl h
            · exact h
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr ⟨by rw [h]; exact hfbB, Or.inr h⟩
        exact Finset.mem_image.2 ⟨(i, a), Finset.mem_univ _, Prod.ext e1.symm e2.symm⟩
    _ ≤ (Finset.univ : Finset (Fin p × Fin q)).card := Finset.card_image_le
    _ = p * q := by simp


def fm (n : ℕ) (h : 0 < n) (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt k h⟩

def crP {p q : ℕ} (fa : Fin p → V) (fb : Fin q → V) (i : Fin p) (a : Fin q) :
    Finset V × Finset V := ({fa i, fb a}, {fa i, fb a})

def prP {p : ℕ} (fa : Fin p → V) (i j : Fin p) : Finset V × Finset V := ({fa i, fa j}, {fa i})

def posA {p q : ℕ} (fa : Fin p → V) (fb : Fin q → V) (hp0 : 0 < p) (hq0 : 0 < q) (c h s : ℕ) :
    Finset V × Finset V :=
  if s < h then crP fa fb (fm p hp0 s) (fm q hq0 (s / c))
  else prP fa (fm p hp0 s) (fm p hp0 (s / p))

def posB {q : ℕ} (fb : Fin q → V) (hq0 : 0 < q) (s : ℕ) : Finset V × Finset V :=
  prP fb (fm q hq0 s) (fm q hq0 (s / q))

theorem crP_pin {p q : ℕ} (fa : Fin p → V) (fb : Fin q → V) (hab : ∀ i a, fa i ≠ fb a)
    (i : Fin p) (a : Fin q) :
    ((crP fa fb i a).1.card = 1 ∨ (crP fa fb i a).1.card = 2) ∧
      (crP fa fb i a).2 ⊆ (crP fa fb i a).1 :=
  ⟨Or.inr (Finset.card_pair (hab i a)), subset_refl _⟩

theorem prP_pin {p : ℕ} (fa : Fin p → V) (i j : Fin p) :
    ((prP fa i j).1.card = 1 ∨ (prP fa i j).1.card = 2) ∧ (prP fa i j).2 ⊆ (prP fa i j).1 := by
  refine ⟨?_, ?_⟩
  · by_cases h : fa i = fa j
    · left
      show ({fa i, fa j} : Finset V).card = 1
      rw [h, Finset.pair_eq_singleton, Finset.card_singleton]
    · right
      exact Finset.card_pair h
  · show ({fa i} : Finset V) ⊆ {fa i, fa j}
    intro v hv
    rw [Finset.mem_singleton] at hv
    rw [hv]
    exact Finset.mem_insert_self _ _

theorem crP_tagA {p q : ℕ} (fa : Fin p → V) (fb : Fin q → V) (B : Finset V) (i : Fin p)
    (a : Fin q) (h1 : fa i ∉ B) (h2 : fb a ∈ B) : tagG B (fa i) (crP fa fb i a) := by
  refine ⟨fun h => ?_, ?_⟩
  · have : fa i ∈ B ∩ (crP fa fb i a).1 := by rw [h]; simp [crP]
    exact h1 (Finset.mem_inter.1 this).1
  · show insert (fa i) B ∩ {fa i, fb a} = {fa i, fb a}
    rw [Finset.inter_eq_right]
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem h2

theorem crP_tagB {p q : ℕ} (fa : Fin p → V) (fb : Fin q → V) (A : Finset V) (i : Fin p)
    (a : Fin q) (h1 : fb a ∉ A) (h2 : fa i ∈ A) : tagG A (fb a) (crP fa fb i a) := by
  refine ⟨fun h => ?_, ?_⟩
  · have : fb a ∈ A ∩ (crP fa fb i a).1 := by rw [h]; simp [crP]
    exact h1 (Finset.mem_inter.1 this).1
  · show insert (fb a) A ∩ {fa i, fb a} = {fa i, fb a}
    rw [Finset.inter_eq_right]
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_insert_of_mem h2
    · exact Finset.mem_insert_self _ _

theorem prP_tag {p : ℕ} (fa : Fin p → V) (X : Finset V) (hX : ∀ j, fa j ∉ X) (i j : Fin p) :
    tagG X (fa i) (prP fa i j) := by
  refine ⟨fun h => ?_, ?_⟩
  · have : fa i ∈ X ∩ (prP fa i j).1 := by rw [h]; simp [prP]
    exact hX i (Finset.mem_inter.1 this).1
  · show insert (fa i) X ∩ {fa i, fa j} = {fa i}
    ext v
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact h1
      · exact h1
      · exact h2
      · exact absurd (h2 ▸ h1) (hX j)
    · intro h
      exact ⟨Or.inl h, Or.inl h⟩

theorem crP_inj {p q : ℕ} {fa : Fin p → V} {fb : Fin q → V} (hfa : Function.Injective fa)
    (hfb : Function.Injective fb) (hab : ∀ i a, fa i ≠ fb a) {i i' : Fin p} {a a' : Fin q}
    (h : crP fa fb i a = crP fa fb i' a') : i = i' ∧ a = a' := by
  have h1 : ({fa i, fb a} : Finset V) = {fa i', fb a'} := congrArg Prod.fst h
  have m1 : fa i ∈ ({fa i', fb a'} : Finset V) := by rw [← h1]; simp
  have m2 : fb a ∈ ({fa i', fb a'} : Finset V) := by rw [← h1]; simp
  rw [Finset.mem_insert, Finset.mem_singleton] at m1 m2
  constructor
  · rcases m1 with m1 | m1
    · exact hfa m1
    · exact absurd m1 (hab i a')
  · rcases m2 with m2 | m2
    · exact absurd m2.symm (hab i' a)
    · exact hfb m2

theorem prP_inj {p : ℕ} {fa : Fin p → V} (hfa : Function.Injective fa) {i i' j j' : Fin p}
    (h : prP fa i j = prP fa i' j') : i = i' ∧ j = j' := by
  have h2 : ({fa i} : Finset V) = {fa i'} := congrArg Prod.snd h
  have hi : i = i' := hfa (Finset.singleton_inj.1 h2)
  subst hi
  have h1 : ({fa i, fa j} : Finset V) = {fa i, fa j'} := congrArg Prod.fst h
  refine ⟨rfl, ?_⟩
  have m1 : fa j ∈ ({fa i, fa j'} : Finset V) := by rw [← h1]; simp
  have m2 : fa j' ∈ ({fa i, fa j} : Finset V) := by rw [h1]; simp
  rw [Finset.mem_insert, Finset.mem_singleton] at m1 m2
  rcases m1 with m1 | m1
  · rcases m2 with m2 | m2
    · exact hfa (m1.trans m2.symm)
    · exact (hfa m2).symm
  · exact hfa m1

theorem crP_ne_prA {p q : ℕ} (fa : Fin p → V) (fb : Fin q → V) (hab : ∀ i a, fa i ≠ fb a)
    (i i' j : Fin p) (a : Fin q) : crP fa fb i a ≠ prP fa i' j := by
  intro h
  have h2 : ({fa i, fb a} : Finset V) = {fa i'} := congrArg Prod.snd h
  have : fb a ∈ ({fa i'} : Finset V) := by rw [← h2]; simp
  rw [Finset.mem_singleton] at this
  exact hab i' a this.symm

theorem crP_ne_prB {p q : ℕ} (fa : Fin p → V) (fb : Fin q → V) (hab : ∀ i a, fa i ≠ fb a)
    (i : Fin p) (a b c : Fin q) : crP fa fb i a ≠ prP fb b c := by
  intro h
  have h2 : ({fa i, fb a} : Finset V) = {fb b} := congrArg Prod.snd h
  have : fa i ∈ ({fb b} : Finset V) := by rw [← h2]; simp
  rw [Finset.mem_singleton] at this
  exact hab i b this

theorem window {a b lo n : ℕ} (h : a % n = b % n) (ha : lo ≤ a) (hb : lo ≤ b)
    (ha' : a < lo + n) (hb' : b < lo + n) : a = b := by
  rcases le_total a b with hab | hab
  · have h1 : (b - a) % n = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    omega
  · have h1 : (a - b) % n = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    omega

theorem fm_eq {n : ℕ} (h : 0 < n) (i : Fin n) (k : ℕ) : fm n h (k * n + i.val) = i := by
  apply Fin.ext
  show (k * n + i.val) % n = i.val
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

theorem fm_eq' {n : ℕ} (h : 0 < n) (i : Fin n) : fm n h i.val = i := by
  apply Fin.ext
  show i.val % n = i.val
  exact Nat.mod_eq_of_lt i.isLt

theorem posA_lt {p q : ℕ} (fa : Fin p → V) (fb : Fin q → V) (hp0 : 0 < p) (hq0 : 0 < q)
    {c h s : ℕ} (hs : s < h) :
    posA fa fb hp0 hq0 c h s = crP fa fb (fm p hp0 s) (fm q hq0 (s / c)) := by
  simp only [posA, hs, ↓reduceIte]

theorem posA_ge {p q : ℕ} (fa : Fin p → V) (fb : Fin q → V) (hp0 : 0 < p) (hq0 : 0 < q)
    {c h s : ℕ} (hs : ¬ s < h) :
    posA fa fb hp0 hq0 c h s = prP fa (fm p hp0 s) (fm p hp0 (s / p)) := by
  simp only [posA, hs, ↓reduceIte]

theorem posA_prop {p q : ℕ} (fa : Fin p → V) (fb : Fin q → V) (hp0 : 0 < p) (hq0 : 0 < q)
    (hab : ∀ i a, fa i ≠ fb a) (B : Finset V) (faB : ∀ i, fa i ∉ B) (fbB : ∀ a, fb a ∈ B)
    (c h s : ℕ) :
    (((posA fa fb hp0 hq0 c h s).1.card = 1 ∨ (posA fa fb hp0 hq0 c h s).1.card = 2) ∧
      (posA fa fb hp0 hq0 c h s).2 ⊆ (posA fa fb hp0 hq0 c h s).1) ∧
    tagG B (fa (fm p hp0 s)) (posA fa fb hp0 hq0 c h s) := by
  by_cases hs : s < h
  · rw [posA_lt fa fb hp0 hq0 hs]
    exact ⟨crP_pin fa fb hab _ _, crP_tagA fa fb B _ _ (faB _) (fbB _)⟩
  · rw [posA_ge fa fb hp0 hq0 hs]
    exact ⟨prP_pin fa _ _, prP_tag fa B faB _ _⟩

theorem upper {p q : ℕ} (fa : Fin p → V) (fb : Fin q → V) (hfa : Function.Injective fa)
    (hfb : Function.Injective fb) (hab : ∀ i a, fa i ≠ fb a)
    (A B : Finset V) (hA : ∀ v, v ∈ A ↔ ∃ i, fa i = v) (hB : ∀ v, v ∈ B ↔ ∃ a, fb a = v)
    (t : ℕ) (hq2 : 2 ≤ q) (hqp : q ≤ p) (ht : 0 < t) (ht2 : t ≤ 2 * (p + q)) :
    ∃ P : Finset (Finset V × Finset V),
      (∀ z ∈ P, ((z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1) ∧
        ((∃ i, tagG B (fa i) z) ∨ (∃ a, tagG A (fb a) z))) ∧
      P.card ≤ max (max (p * ((t + 1) / 2) - t % 2) (q * ((t + 1) / 2) - t % 2))
        (p * ((t + 1) / 2) - t % 2 + (q * ((t + 1) / 2) - t % 2) - p * q) ∧
      (∀ i j : Fin p, i ≠ j →
        t ≤ (P.filter (tagG B (fa i))).card + (P.filter (tagG B (fa j))).card) ∧
      (∀ a b : Fin q, a ≠ b →
        t ≤ (P.filter (tagG A (fb a))).card + (P.filter (tagG A (fb b))).card) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  obtain ⟨T, hT⟩ : ∃ T, T = (t + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = t % 2 := ⟨_, rfl⟩
  rw [← hT, ← he]
  have hT1 : 1 ≤ T := by omega
  have hTe : 2 * T = t + e := by omega
  have he1 : e ≤ 1 := by omega
  have hTpq : T ≤ p + q := by omega
  have faB : ∀ i, fa i ∉ B := fun i hi => by
    obtain ⟨a, ha⟩ := (hB _).1 hi
    exact hab i a ha.symm
  have fbA : ∀ a, fb a ∉ A := fun a ha => by
    obtain ⟨i, hi⟩ := (hA _).1 ha
    exact hab i a hi
  have faA : ∀ i, fa i ∈ A := fun i => (hA _).2 ⟨i, rfl⟩
  have fbB : ∀ a, fb a ∈ B := fun a => (hB _).2 ⟨a, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = p * T - e := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = q * T - e := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = min T p := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = min r (p * q) := ⟨_, rfl⟩
  rw [← hl, ← hr]
  have hqT : q * T ≤ p * T := Nat.mul_le_mul_right T hqp
  have hpT1 : p ≤ p * T := Nat.le_mul_of_pos_right p hT1
  have hqT1 : q ≤ q * T := Nat.le_mul_of_pos_right q hT1
  have hcomm1 : q * p = p * q := Nat.mul_comm q p
  have hcomm2 : T * p = p * T := Nat.mul_comm T p
  have hcomm3 : T * q = q * T := Nat.mul_comm T q
  have hrl : r ≤ l := by omega
  have hhl : h ≤ l := by omega
  have case1 : T ≤ p → c = T ∧ h = r := by
    intro hTp
    have : q * T ≤ q * p := Nat.mul_le_mul_left q hTp
    constructor <;> omega
  have case2 : p < T → c = p ∧ h = p * q := by
    intro hTp
    have h1 : q * (p + 1) ≤ q * T := Nat.mul_le_mul_left q hTp
    have h2 : q * (p + 1) = p * q + q := by ring
    constructor <;> omega
  have hc0 : 0 < c := by omega
  have hcp : c ≤ p := by omega
  have hcq : h ≤ c * q := by
    rcases le_or_gt T p with hTp | hTp
    · obtain ⟨h1, h2⟩ := case1 hTp
      rw [h1, h2, hcomm3]
      omega
    · obtain ⟨h1, h2⟩ := case2 hTp
      rw [h1, h2]
  have key : T - p ≤ h / p := by
    rcases le_or_gt T p with hTp | hTp
    · rw [Nat.sub_eq_zero_of_le hTp]
      exact Nat.zero_le _
    · obtain ⟨-, h2⟩ := case2 hTp
      rw [h2, Nat.mul_div_cancel_left q hp0]
      omega
  have injA : ∀ s s', s < l → s' < l →
      posA fa fb hp0 hq0 c h s = posA fa fb hp0 hq0 c h s' → s = s' := by
    intro s s' hs hs' heq
    by_cases h1 : s < h <;> by_cases h2 : s' < h
    · rw [posA_lt fa fb hp0 hq0 h1, posA_lt fa fb hp0 hq0 h2] at heq
      obtain ⟨k1, k2⟩ := crP_inj hfa hfb hab heq
      have m1 : s % p = s' % p := congrArg Fin.val k1
      have m2 : (s / c) % q = (s' / c) % q := congrArg Fin.val k2
      have d1 : s / c < q := Nat.div_lt_of_lt_mul (by omega)
      have d2 : s' / c < q := Nat.div_lt_of_lt_mul (by omega)
      rw [Nat.mod_eq_of_lt d1, Nat.mod_eq_of_lt d2] at m2
      have w1 := Nat.div_add_mod s c
      have w2 := Nat.div_add_mod s' c
      have w3 := Nat.mod_lt s hc0
      have w4 := Nat.mod_lt s' hc0
      rw [← m2] at w2
      exact window (lo := c * (s / c)) m1 (by omega) (by omega) (by omega) (by omega)
    · rw [posA_lt fa fb hp0 hq0 h1, posA_ge fa fb hp0 hq0 h2] at heq
      exact absurd heq (crP_ne_prA fa fb hab _ _ _ _)
    · rw [posA_ge fa fb hp0 hq0 h1, posA_lt fa fb hp0 hq0 h2] at heq
      exact absurd heq.symm (crP_ne_prA fa fb hab _ _ _ _)
    · rw [posA_ge fa fb hp0 hq0 h1, posA_ge fa fb hp0 hq0 h2] at heq
      obtain ⟨k1, k2⟩ := prP_inj hfa heq
      have m1 : s % p = s' % p := congrArg Fin.val k1
      have m2 : (s / p) % p = (s' / p) % p := congrArg Fin.val k2
      have d1 : s / p < T := Nat.div_lt_of_lt_mul (by omega)
      have d2 : s' / p < T := Nat.div_lt_of_lt_mul (by omega)
      have g1 : h / p ≤ s / p := Nat.div_le_div_right (by omega)
      have g2 : h / p ≤ s' / p := Nat.div_le_div_right (by omega)
      have m3 : s / p = s' / p :=
        window (lo := T - p) m2 (by omega) (by omega) (by omega) (by omega)
      have w1 := Nat.div_add_mod s p
      have w2 := Nat.div_add_mod s' p
      rw [← m3] at w2
      omega
  have injB : ∀ s s', h ≤ s → s < r → h ≤ s' → s' < r →
      posB fb hq0 s = posB fb hq0 s' → s = s' := by
    intro s s' hs1 hs2 hs1' hs2' heq
    obtain ⟨k1, k2⟩ := prP_inj hfb heq
    have m1 : s % q = s' % q := congrArg Fin.val k1
    have m2 : (s / q) % q = (s' / q) % q := congrArg Fin.val k2
    have hTp : p < T := by
      by_contra hc'
      have := (case1 (by omega)).2
      omega
    obtain ⟨-, hh2⟩ := case2 hTp
    have g1 : p ≤ s / q := (Nat.le_div_iff_mul_le hq0).2 (by omega)
    have g2 : p ≤ s' / q := (Nat.le_div_iff_mul_le hq0).2 (by omega)
    have d1 : s / q < T := Nat.div_lt_of_lt_mul (by omega)
    have d2 : s' / q < T := Nat.div_lt_of_lt_mul (by omega)
    have m3 : s / q = s' / q := window (lo := p) m2 g1 g2 (by omega) (by omega)
    have w1 := Nat.div_add_mod s q
    have w2 := Nat.div_add_mod s' q
    rw [← m3] at w2
    omega
  obtain ⟨P, hP⟩ : ∃ P : Finset (Finset V × Finset V),
      P = (Finset.range l).image (posA fa fb hp0 hq0 c h) ∪ (Finset.Ico h r).image (posB fb hq0) :=
    ⟨_, rfl⟩
  have cntA : ∀ i : Fin p, (if i.val + 1 = p then T - e else T) ≤
      (P.filter (tagG B (fa i))).card := by
    intro i
    have hpos : ∀ k, k < (if i.val + 1 = p then T - e else T) → k * p + i.val < l := by
      intro k hk
      by_cases hi : i.val + 1 = p
      · rw [if_pos hi] at hk
        have h1 : (k + 1 + e) * p ≤ T * p := Nat.mul_le_mul_right p (by omega)
        have h2 : (k + 1 + e) * p = k * p + p + e * p := by ring
        have h3 : e ≤ e * p := Nat.le_mul_of_pos_right e hp0
        omega
      · rw [if_neg hi] at hk
        have h1 : (k + 1) * p ≤ T * p := Nat.mul_le_mul_right p (by omega)
        have h2 : (k + 1) * p = k * p + p := by ring
        have := i.isLt
        omega
    calc (if i.val + 1 = p then T - e else T)
        = (Finset.range (if i.val + 1 = p then T - e else T)).card := (Finset.card_range _).symm
      _ ≤ _ := by
        apply Finset.card_le_card_of_injOn (fun k => posA fa fb hp0 hq0 c h (k * p + i.val))
        · intro k hk
          simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range, Finset.mem_coe] at hk ⊢
          rw [Finset.mem_filter, hP]
          refine ⟨Finset.mem_union_left _ (Finset.mem_image.2
            ⟨k * p + i.val, Finset.mem_range.2 (hpos k hk), rfl⟩), ?_⟩
          have := (posA_prop fa fb hp0 hq0 hab B faB fbB c h (k * p + i.val)).2
          rw [fm_eq hp0 i k] at this
          exact this
        · intro k1 hk1 k2 hk2 heq
          simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range, Finset.mem_coe] at hk1 hk2
          have := injA _ _ (hpos k1 hk1) (hpos k2 hk2) heq
          exact Nat.eq_of_mul_eq_mul_right hp0 (by omega)
  have cntB : ∀ a : Fin q, (if a.val + 1 = q then T - e else T) ≤
      (P.filter (tagG A (fb a))).card := by
    intro a
    have ha := a.isLt
    have hpos1 : ∀ k, k < (if a.val + 1 = q then T - e else T) → k < c → a.val * c + k < h := by
      intro k hk hkc
      rcases le_or_gt T p with hTp | hTp
      · obtain ⟨h1, h2⟩ := case1 hTp
        rw [h1] at hkc ⊢
        rw [h2]
        by_cases hia : a.val + 1 = q
        · rw [if_pos hia] at hk
          have h3 : (a.val + 1) * T = a.val * T + T := by ring
          have h4 : (a.val + 1) * T = q * T := by rw [hia]
          omega
        · rw [if_neg hia] at hk
          have h3 : (a.val + 2) * T = a.val * T + 2 * T := by ring
          have h4 : (a.val + 2) * T ≤ q * T := Nat.mul_le_mul_right T (by omega)
          omega
      · obtain ⟨h1, h2⟩ := case2 hTp
        rw [h1] at hkc ⊢
        rw [h2]
        have h3 : (a.val + 1) * p = a.val * p + p := by ring
        have h4 : (a.val + 1) * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
        omega
    have hpos2 : ∀ k, k < (if a.val + 1 = q then T - e else T) → ¬ k < c →
        h ≤ k * q + a.val ∧ k * q + a.val < r := by
      intro k hk hkc
      rcases le_or_gt T p with hTp | hTp
      · obtain ⟨h1, -⟩ := case1 hTp
        exfalso
        split_ifs at hk <;> omega
      · obtain ⟨h1, h2⟩ := case2 hTp
        rw [h1] at hkc
        rw [h2]
        have h5 : p * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
        by_cases hia : a.val + 1 = q
        · rw [if_pos hia] at hk
          have h6 : (k + 1 + e) * q ≤ T * q := Nat.mul_le_mul_right q (by omega)
          have h7 : (k + 1 + e) * q = k * q + q + e * q := by ring
          have h8 : e ≤ e * q := Nat.le_mul_of_pos_right e hq0
          constructor <;> omega
        · rw [if_neg hia] at hk
          have h6 : (k + 1) * q ≤ T * q := Nat.mul_le_mul_right q (by omega)
          have h7 : (k + 1) * q = k * q + q := by ring
          constructor <;> omega
    calc (if a.val + 1 = q then T - e else T)
        = (Finset.range (if a.val + 1 = q then T - e else T)).card := (Finset.card_range _).symm
      _ ≤ _ := by
        apply Finset.card_le_card_of_injOn (fun k => if k < c then
          posA fa fb hp0 hq0 c h (a.val * c + k) else posB fb hq0 (k * q + a.val))
        · intro k hk
          simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range, Finset.mem_coe] at hk ⊢
          rw [Finset.mem_filter, hP]
          by_cases hkc : k < c
          · rw [if_pos hkc]
            have hs := hpos1 k hk hkc
            refine ⟨Finset.mem_union_left _ (Finset.mem_image.2
              ⟨a.val * c + k, Finset.mem_range.2 (by omega), rfl⟩), ?_⟩
            rw [posA_lt fa fb hp0 hq0 hs]
            have hd : (a.val * c + k) / c = a.val := by
              rw [add_comm, Nat.add_mul_div_right _ _ hc0, Nat.div_eq_of_lt hkc, zero_add]
            rw [hd, fm_eq' hq0 a]
            exact crP_tagB fa fb A _ _ (fbA a) (faA _)
          · rw [if_neg hkc]
            obtain ⟨hs1, hs2⟩ := hpos2 k hk hkc
            refine ⟨Finset.mem_union_right _ (Finset.mem_image.2
              ⟨k * q + a.val, Finset.mem_Ico.2 ⟨hs1, hs2⟩, rfl⟩), ?_⟩
            show tagG A (fb a) (prP fb (fm q hq0 (k * q + a.val)) (fm q hq0 ((k * q + a.val) / q)))
            rw [fm_eq hq0 a k]
            exact prP_tag fb A fbA a _
        · intro k1 hk1 k2 hk2 heq
          simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range, Finset.mem_coe] at hk1 hk2
          simp only at heq
          by_cases c1 : k1 < c <;> by_cases c2 : k2 < c
          · rw [if_pos c1, if_pos c2] at heq
            have := injA _ _ (by have := hpos1 k1 hk1 c1; omega)
              (by have := hpos1 k2 hk2 c2; omega) heq
            omega
          · rw [if_pos c1, if_neg c2, posA_lt fa fb hp0 hq0 (hpos1 k1 hk1 c1)] at heq
            exact absurd heq (crP_ne_prB fa fb hab _ _ _ _)
          · rw [if_neg c1, if_pos c2, posA_lt fa fb hp0 hq0 (hpos1 k2 hk2 c2)] at heq
            exact absurd heq.symm (crP_ne_prB fa fb hab _ _ _ _)
          · rw [if_neg c1, if_neg c2] at heq
            obtain ⟨a1, a2⟩ := hpos2 k1 hk1 c1
            obtain ⟨b1, b2⟩ := hpos2 k2 hk2 c2
            have := injB _ _ a1 a2 b1 b2 heq
            exact Nat.eq_of_mul_eq_mul_right hq0 (by omega)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hP] at hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨k1, k2⟩ := posA_prop fa fb hp0 hq0 hab B faB fbB c h s
      exact ⟨k1, Or.inl ⟨_, k2⟩⟩
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨prP_pin fb _ _, Or.inr ⟨_, prP_tag fb A fbA _ _⟩⟩
  · rw [hP]
    calc _ ≤ ((Finset.range l).image (posA fa fb hp0 hq0 c h)).card +
          ((Finset.Ico h r).image (posB fb hq0)).card := Finset.card_union_le _ _
      _ ≤ l + (r - h) := by
        apply Nat.add_le_add
        · exact Finset.card_image_le.trans (by rw [Finset.card_range])
        · exact Finset.card_image_le.trans (by rw [Nat.card_Ico])
      _ ≤ _ := by
        rcases le_or_gt T p with hTp | hTp
        · have := (case1 hTp).2
          omega
        · have := (case2 hTp).2
          omega
  · intro i j hij
    have h1 := cntA i
    have h2 := cntA j
    have hne : ¬ (i.val + 1 = p ∧ j.val + 1 = p) := fun ⟨k1, k2⟩ => hij (Fin.ext (by omega))
    by_cases hi : i.val + 1 = p <;> by_cases hj : j.val + 1 = p
    · exact absurd ⟨hi, hj⟩ hne
    · rw [if_pos hi] at h1; rw [if_neg hj] at h2; omega
    · rw [if_neg hi] at h1; rw [if_pos hj] at h2; omega
    · rw [if_neg hi] at h1; rw [if_neg hj] at h2; omega
  · intro a b hab'
    have h1 := cntB a
    have h2 := cntB b
    have hne : ¬ (a.val + 1 = q ∧ b.val + 1 = q) := fun ⟨k1, k2⟩ => hab' (Fin.ext (by omega))
    by_cases hi : a.val + 1 = q <;> by_cases hj : b.val + 1 = q
    · exact absurd ⟨hi, hj⟩ hne
    · rw [if_pos hi] at h1; rw [if_neg hj] at h2; omega
    · rw [if_neg hi] at h1; rw [if_pos hj] at h2; omega
    · rw [if_neg hi] at h1; rw [if_neg hj] at h2; omega

theorem bud_swap (x y m n d : ℕ) (h : d ≤ max (max y x) (y + x - n * m)) :
    d ≤ max (max x y) (x + y - m * n) := by
  rw [max_comm x y, Nat.add_comm x y, Nat.mul_comm m n]
  exact h

theorem mainG [Fintype V] {p q : ℕ} (fa : Fin p → V) (fb : Fin q → V)
    (hfa : Function.Injective fa) (hfb : Function.Injective fb) (hab : ∀ i a, fa i ≠ fb a)
    (hcard : Fintype.card V = p + q)
    (A B : Finset V) (hA : ∀ v, v ∈ A ↔ ∃ i, fa i = v) (hB : ∀ v, v ∈ B ↔ ∃ a, fb a = v)
    (hcovAB : ∀ v, v ∈ A ∨ v ∈ B)
    (pins base : Finset (Finset V × Finset V))
    (hpins : ∀ z, z ∈ pins ↔ (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1)
    (hbase : ∀ z, z ∈ base ↔ z ∈ pins ∧ (z.2 = ∅ ∨ (z.1.card = 2 ∧
        (((¬ Disjoint z.1 A ∧ ¬ Disjoint z.1 B) ∧ z.2.card = 1) ∨
          (¬ (¬ Disjoint z.1 A ∧ ¬ Disjoint z.1 B) ∧ z.2 = z.1)))))
    (rep : Finset (Finset V × Finset V) → Finset (Finset V) → Finset (Finset V × Finset V))
    (hrep : ∀ Q R z, z ∈ rep Q R ↔ z ∈ Q ∧ ∃ w ∈ R, w ∩ z.1 = z.2)
    (t budget : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (ht : 0 < t) :
    (∃ P : Finset (Finset V × Finset V), P ⊆ pins \ base ∧ P.card ≤ budget ∧
      ∃ read : Finset (Finset V × Finset V) → Finset (Finset V × Finset V) →
          Finset (Finset V × Finset V) → Finset (Finset V) → Prop,
        ∀ R : Finset (Finset V), R.card = 2 → ∀ F : Finset (Finset V × Finset V), F ⊆ P →
          F.card < t → ∀ C : Finset (Finset V),
            read (rep base R) F (rep (P \ F) R) C ↔ (R ∩ C).Nonempty) ↔
      t ≤ 2 * (p + q) ∧ max (max (p * ((t + 1) / 2) - t % 2) (q * ((t + 1) / 2) - t % 2))
        (p * ((t + 1) / 2) - t % 2 + (q * ((t + 1) / 2) - t % 2) - p * q) ≤ budget := by
  have faB : ∀ i, fa i ∉ B := fun i hi => by
    obtain ⟨a, ha⟩ := (hB _).1 hi
    exact hab i a ha.symm
  have fbA : ∀ a, fb a ∉ A := fun a ha => by
    obtain ⟨i, hi⟩ := (hA _).1 ha
    exact hab i a hi
  have faA : ∀ i, fa i ∈ A := fun i => (hA _).2 ⟨i, rfl⟩
  have fbB : ∀ a, fb a ∈ B := fun a => (hB _).2 ⟨a, rfl⟩
  have hdisAB : ∀ v, v ∈ A → v ∉ B := by
    intro v hvA hvB
    obtain ⟨i, rfl⟩ := (hA v).1 hvA
    exact faB i hvB
  have hbA : ∀ z ∈ base, ∀ i, ¬ tagG B (fa i) z := by
    intro z hz i
    exact base_no_tag (faB i) (fun e => ¬ Disjoint e A ∧ ¬ Disjoint e B)
      (fun e he => and_iff_right (Finset.not_disjoint_iff.2 ⟨fa i, he, faA i⟩))
      ((hbase z).1 hz).2
  have hbB : ∀ z ∈ base, ∀ a, ¬ tagG A (fb a) z := by
    intro z hz a
    exact base_no_tag (fbA a) (fun e => ¬ Disjoint e A ∧ ¬ Disjoint e B)
      (fun e he => and_iff_left (Finset.not_disjoint_iff.2 ⟨fb a, he, fbB a⟩))
      ((hbase z).1 hz).2
  constructor
  · rintro ⟨P, hPsub, hPcard, hread⟩
    have hgood := good_of_read rep hread
    have hPp : ∀ z ∈ P, (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1 := fun z hz =>
      (hpins z).1 (Finset.mem_sdiff.1 (hPsub hz)).1
    have sA := side_low rep hrep B fa hfa faB hbA hgood
    have sB := side_low rep hrep A fb hfb fbA hbB hgood
    obtain ⟨j0, j1, hj⟩ : ∃ j0 j1 : Fin p, j0 ≠ j1 :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    have k1 := sA j0 j1 hj
    have k2 := tag_card_le B (fa j0) P hPp
    have k3 := tag_card_le B (fa j1) P hPp
    have sum1 : p * ((t + 1) / 2) - t % 2 ≤
        (Finset.univ.biUnion (fun i => P.filter (tagG B (fa i)))).card := by
      rw [← sum_tag_eq B fa hfa faB P]
      exact sum_lb hp _ sA
    have sum2 : q * ((t + 1) / 2) - t % 2 ≤
        (Finset.univ.biUnion (fun a => P.filter (tagG A (fb a)))).card := by
      rw [← sum_tag_eq A fb hfb fbA P]
      exact sum_lb hq _ sB
    have hsub : (Finset.univ.biUnion (fun i => P.filter (tagG B (fa i)))) ∪
        (Finset.univ.biUnion (fun a => P.filter (tagG A (fb a)))) ⊆ P := by
      intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hz
        exact (Finset.mem_filter.1 hi).1
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hz
        exact (Finset.mem_filter.1 hi).1
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_union_add_card_inter
      (Finset.univ.biUnion (fun i => P.filter (tagG B (fa i))))
      (Finset.univ.biUnion (fun a => P.filter (tagG A (fb a))))
    have c3 := inter_le fa fb hab A B hB P hPp
    have c4 : (Finset.univ.biUnion (fun i => P.filter (tagG B (fa i)))).card ≤ P.card :=
      Finset.card_le_card (fun z hz => hsub (Finset.mem_union_left _ hz))
    have c5 : (Finset.univ.biUnion (fun a => P.filter (tagG A (fb a)))).card ≤ P.card :=
      Finset.card_le_card (fun z hz => hsub (Finset.mem_union_right _ hz))
    refine ⟨by omega, max_le (max_le ?_ ?_) ?_⟩ <;> omega
  · rintro ⟨ht2, hbud⟩
    obtain ⟨P, hP1, hPc, hPA, hPB⟩ : ∃ P : Finset (Finset V × Finset V),
        (∀ z ∈ P, ((z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1) ∧
          ((∃ i, tagG B (fa i) z) ∨ (∃ a, tagG A (fb a) z))) ∧
        P.card ≤ max (max (p * ((t + 1) / 2) - t % 2) (q * ((t + 1) / 2) - t % 2))
          (p * ((t + 1) / 2) - t % 2 + (q * ((t + 1) / 2) - t % 2) - p * q) ∧
        (∀ i j : Fin p, i ≠ j →
          t ≤ (P.filter (tagG B (fa i))).card + (P.filter (tagG B (fa j))).card) ∧
        (∀ a b : Fin q, a ≠ b →
          t ≤ (P.filter (tagG A (fb a))).card + (P.filter (tagG A (fb b))).card) := by
      rcases le_total q p with hqp | hpq
      · exact upper fa fb hfa hfb hab A B hA hB t hq hqp ht ht2
      · obtain ⟨P, h1, h2, h3, h4⟩ := upper fb fa hfb hfa (fun a i => (hab i a).symm) B A hB hA t
          hp hpq ht (by omega)
        exact ⟨P, fun z hz => ⟨(h1 z hz).1, (h1 z hz).2.symm⟩, bud_swap _ _ _ _ _ h2, h4, h3⟩
    obtain ⟨Os, hOs⟩ : ∃ Os : V → Finset V, ∀ u v, v ∈ Os u ↔ ¬ (u ∈ A ↔ v ∈ A) :=
      ⟨fun u => Finset.univ.filter (fun v => ¬ (u ∈ A ↔ v ∈ A)), fun u v => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
    have hOsA : ∀ u, u ∈ A → Os u = B := by
      intro u hu
      ext v
      rw [hOs]
      constructor
      · intro h
        exact (hcovAB v).resolve_left (fun hv => h (iff_of_true hu hv))
      · intro hv h
        exact hdisAB v (h.1 hu) hv
    have hOsB : ∀ u, u ∉ A → Os u = A := by
      intro u hu
      ext v
      rw [hOs]
      constructor
      · intro h
        by_contra hv
        exact h (iff_of_false hu hv)
      · intro hv h
        exact hu (h.2 hv)
    refine ⟨P, ?_, le_trans hPc hbud, read_of_good rep ?_⟩
    · intro z hz
      obtain ⟨hz1, hz2⟩ := hP1 z hz
      refine Finset.mem_sdiff.2 ⟨(hpins z).2 hz1, fun hzb => ?_⟩
      rcases hz2 with ⟨i, hi⟩ | ⟨a, ha⟩
      · exact hbA z hzb i hi
      · exact hbB z hzb a ha
    · intro F hF hFt R R' hR hR' h1 h2
      by_contra hne
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hR
      obtain ⟨x', y', hxy', rfl⟩ := Finset.card_eq_two.1 hR'
      have H : HH A x y x' y' := extract hcovAB hdisAB (fun z hz1 hz2 => by
        have hzb : z ∈ base := (hbase z).2 ⟨(hpins z).2 hz1, hz2⟩
        have k : z ∈ rep base {x, y} ↔ z ∈ rep base {x', y'} := by rw [h1]
        rw [hrep, hrep, fires_pair, fires_pair] at k
        exact (and_congr_right_iff.1 k) hzb)
      obtain ⟨u, u', huu, hs, e1, e2⟩ := charF hxy hxy' H hne Os hOs
      rw [e1, e2] at h2
      by_cases hu : u ∈ A
      · have hu' : u' ∈ A := hs.1 hu
        rw [hOsA u hu] at h2
        obtain ⟨i, rfl⟩ := (hA u).1 hu
        obtain ⟨j, rfl⟩ := (hA u').1 hu'
        have hij : i ≠ j := fun h => huu (congrArg fa h)
        exact side_up rep hrep B fa hfa faB hFt i j hij (hPA i j hij) h2
      · have hu' : u' ∉ A := fun h => hu (hs.2 h)
        rw [hOsB u hu] at h2
        obtain ⟨a, rfl⟩ := (hB u).1 ((hcovAB u).resolve_left hu)
        obtain ⟨b, rfl⟩ := (hB u').1 ((hcovAB u').resolve_left hu')
        have hab' : a ≠ b := fun h => huu (congrArg fb h)
        exact side_up rep hrep A fb hfb fbA hFt a b hab' (hPB a b hab') h2

end gen

theorem aux : ∀ p q t budget : Nat, 2 ≤ p → 2 ≤ q → 0 < t →
  let V := Fin p ⊕ Fin q
  let W := Finset V
  let left := Finset.univ.image (Sum.inl : Fin p → V)
  let right := Finset.univ.image (Sum.inr : Fin q → V)
  let pins := (Finset.univ : Finset (W × W)).filter (fun z =>
    (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1)
  let cross := fun (e : W) => ¬ Disjoint e left ∧ ¬ Disjoint e right
  let base := pins.filter (fun z => z.2 = ∅ ∨ (z.1.card = 2 ∧
    ((cross z.1 ∧ z.2.card = 1) ∨ (¬ cross z.1 ∧ z.2 = z.1))))
  let report := fun (P : Finset (W × W)) (R : Finset W) =>
    P.filter (fun z => ∃ w ∈ R, w ∩ z.1 = z.2)
  let l := p*((t+1)/2) - t % 2
  let r := q*((t+1)/2) - t % 2
  (∃ P : Finset (W × W), P ⊆ pins \ base ∧ P.card ≤ budget ∧
    ∃ read : Finset (W × W) → Finset (W × W) → Finset (W × W) → Finset W → Prop,
      ∀ R : Finset W, R.card = 2 → ∀ F : Finset (W × W), F ⊆ P → F.card < t →
        ∀ C : Finset W, read (report base R) F (report (P \ F) R) C ↔ (R ∩ C).Nonempty) ↔
    t ≤ 2*(p+q) ∧ max (max l r) (l+r-p*q) ≤ budget := by
  intro p q t budget hp hq ht V W left right pins cross base report l r
  have hA : ∀ v, v ∈ left ↔ ∃ i, Sum.inl i = v := fun v => by
    simp only [left, Finset.mem_image, Finset.mem_univ, true_and]
  have hB : ∀ v, v ∈ right ↔ ∃ a, Sum.inr a = v := fun v => by
    simp only [right, Finset.mem_image, Finset.mem_univ, true_and]
  have hcov : ∀ v, v ∈ left ∨ v ∈ right := by
    intro v
    rcases v with i | a
    · exact Or.inl ((hA _).2 ⟨i, rfl⟩)
    · exact Or.inr ((hB _).2 ⟨a, rfl⟩)
  have hpins : ∀ z, z ∈ pins ↔ (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1 := fun z => by
    simp only [pins, Finset.mem_filter, Finset.mem_univ, true_and]
  have hbase : ∀ z, z ∈ base ↔ z ∈ pins ∧ (z.2 = ∅ ∨ (z.1.card = 2 ∧
      (((¬ Disjoint z.1 left ∧ ¬ Disjoint z.1 right) ∧ z.2.card = 1) ∨
        (¬ (¬ Disjoint z.1 left ∧ ¬ Disjoint z.1 right) ∧ z.2 = z.1)))) := fun z => by
    simp only [base, cross, Finset.mem_filter]
  have hrep : ∀ Q R z, z ∈ report Q R ↔ z ∈ Q ∧ ∃ w ∈ R, w ∩ z.1 = z.2 := fun Q R z => by
    simp only [report, Finset.mem_filter]
  have hcard : Fintype.card (Fin p ⊕ Fin q) = p + q := by simp
  exact mainG (V := Fin p ⊕ Fin q) Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
    (fun i a => Sum.inl_ne_inr) hcard left right hA hB hcov pins base hpins hbase report hrep
    t budget hp hq ht

abbrev cPins (V : Type) [DecidableEq V] : DecidablePred (fun z : Finset V × Finset V =>
    (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1) := fun _ => inferInstance

abbrev cBase (p q : ℕ) : DecidablePred (fun z : Finset (Fin p ⊕ Fin q) × Finset (Fin p ⊕ Fin q) =>
      z.2 = ∅ ∨ (z.1.card = 2 ∧
        (((¬ Disjoint z.1 (Finset.univ.image (Sum.inl : Fin p → Fin p ⊕ Fin q)) ∧
            ¬ Disjoint z.1 (Finset.univ.image (Sum.inr : Fin q → Fin p ⊕ Fin q))) ∧ z.2.card = 1) ∨
         (¬ (¬ Disjoint z.1 (Finset.univ.image (Sum.inl : Fin p → Fin p ⊕ Fin q)) ∧
            ¬ Disjoint z.1 (Finset.univ.image (Sum.inr : Fin q → Fin p ⊕ Fin q))) ∧ z.2 = z.1)))) :=
  fun _ => inferInstance

abbrev cRep (V : Type) [DecidableEq V] : ∀ R : Finset (Finset V),
    DecidablePred (fun z : Finset V × Finset V => ∃ w ∈ R, w ∩ z.1 = z.2) := fun _ _ => inferInstance

theorem aux2 (p q t budget : ℕ) {dV : DecidableEq (Fin p ⊕ Fin q)}
    {dW : DecidableEq (Finset (Fin p ⊕ Fin q))}
    {dWW : DecidableEq (Finset (Fin p ⊕ Fin q) × Finset (Fin p ⊕ Fin q))}
    {dpins : DecidablePred (fun z : Finset (Fin p ⊕ Fin q) × Finset (Fin p ⊕ Fin q) =>
      (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1)}
    {dbase : DecidablePred (fun z : Finset (Fin p ⊕ Fin q) × Finset (Fin p ⊕ Fin q) =>
      z.2 = ∅ ∨ (z.1.card = 2 ∧
        (((¬ Disjoint z.1 (Finset.univ.image (Sum.inl : Fin p → Fin p ⊕ Fin q)) ∧
            ¬ Disjoint z.1 (Finset.univ.image (Sum.inr : Fin q → Fin p ⊕ Fin q))) ∧ z.2.card = 1) ∨
         (¬ (¬ Disjoint z.1 (Finset.univ.image (Sum.inl : Fin p → Fin p ⊕ Fin q)) ∧
            ¬ Disjoint z.1 (Finset.univ.image (Sum.inr : Fin q → Fin p ⊕ Fin q))) ∧ z.2 = z.1))))}
    {drep : ∀ R : Finset (Finset (Fin p ⊕ Fin q)),
      DecidablePred (fun z : Finset (Fin p ⊕ Fin q) × Finset (Fin p ⊕ Fin q) => ∃ w ∈ R, w ∩ z.1 = z.2)} :
    2 ≤ p → 2 ≤ q → 0 < t →
  let V := Fin p ⊕ Fin q
  let W := Finset V
  let left := Finset.univ.image (Sum.inl : Fin p → V)
  let right := Finset.univ.image (Sum.inr : Fin q → V)
  let pins := (Finset.univ : Finset (W × W)).filter (fun z =>
    (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1)
  let cross := fun (e : W) => ¬ Disjoint e left ∧ ¬ Disjoint e right
  let base := pins.filter (fun z => z.2 = ∅ ∨ (z.1.card = 2 ∧
    ((cross z.1 ∧ z.2.card = 1) ∨ (¬ cross z.1 ∧ z.2 = z.1))))
  let report := fun (P : Finset (W × W)) (R : Finset W) =>
    P.filter (fun z => ∃ w ∈ R, w ∩ z.1 = z.2)
  let l := p*((t+1)/2) - t % 2
  let r := q*((t+1)/2) - t % 2
  (∃ P : Finset (W × W), P ⊆ pins \ base ∧ P.card ≤ budget ∧
    ∃ read : Finset (W × W) → Finset (W × W) → Finset (W × W) → Finset W → Prop,
      ∀ R : Finset W, R.card = 2 → ∀ F : Finset (W × W), F ⊆ P → F.card < t →
        ∀ C : Finset W, read (report base R) F (report (P \ F) R) C ↔ (R ∩ C).Nonempty) ↔
    t ≤ 2*(p+q) ∧ max (max l r) (l+r-p*q) ≤ budget  := by
  intro hp hq ht
  obtain rfl : dV = instDecidableEqSum := Subsingleton.elim _ _
  obtain rfl : dW = Finset.decidableEq := Subsingleton.elim _ _
  obtain rfl : dWW = instDecidableEqProd := Subsingleton.elim _ _
  obtain rfl : dpins = cPins _ := Subsingleton.elim _ _
  obtain rfl : dbase = cBase p q := Subsingleton.elim _ _
  obtain rfl : drep = cRep _ := Subsingleton.elim _ _
  exact aux p q t budget hp hq ht

end PEqualNP.Outside.L_lib_2063

theorem PEqualNP.Outside.L_lib_2063 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ p q t budget : Nat, 2 ≤ p → 2 ≤ q → 0 < t →
  let V := Fin p ⊕ Fin q
  let W := Finset V
  let left := Finset.univ.image (Sum.inl : Fin p → V)
  let right := Finset.univ.image (Sum.inr : Fin q → V)
  let pins := (Finset.univ : Finset (W × W)).filter (fun z =>
    (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1)
  let cross := fun (e : W) => ¬ Disjoint e left ∧ ¬ Disjoint e right
  let base := pins.filter (fun z => z.2 = ∅ ∨ (z.1.card = 2 ∧
    ((cross z.1 ∧ z.2.card = 1) ∨ (¬ cross z.1 ∧ z.2 = z.1))))
  let report := fun (P : Finset (W × W)) (R : Finset W) =>
    P.filter (fun z => ∃ w ∈ R, w ∩ z.1 = z.2)
  let l := p*((t+1)/2) - t % 2
  let r := q*((t+1)/2) - t % 2
  (∃ P : Finset (W × W), P ⊆ pins \ base ∧ P.card ≤ budget ∧
    ∃ read : Finset (W × W) → Finset (W × W) → Finset (W × W) → Finset W → Prop,
      ∀ R : Finset W, R.card = 2 → ∀ F : Finset (W × W), F ⊆ P → F.card < t →
        ∀ C : Finset W, read (report base R) F (report (P \ F) R) C ↔ (R ∩ C).Nonempty) ↔
    t ≤ 2*(p+q) ∧ max (max l r) (l+r-p*q) ≤ budget := by
  intro p q t budget hp hq ht
  exact PEqualNP.Outside.L_lib_2063.aux2 p q t budget hp hq ht

