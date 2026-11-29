import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_54354

section Crit
open Classical PEqualNP GraphInversionSeeds GraphSampleDistance

theorem valCrit {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (onto : Function.Surjective color) (sorted : ∀ e ∈ E, e.1 < e.2)
    (part : ∀ V : Finset (Fin n), (∀ e∈E, e.1∈V ↔ e.2∈V) ↔
      ∀ i k, color i=color k → (i∈V ↔ k∈V))
    (w : Finset (Fin n) → ℕ) (D : ℕ) (hD : 0 < D) :
    (∀ lost : Finset (Fin n) → ℕ, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x)) E color) ↔
    (∀ j, D ≤ (Finset.univ.filter (fun u => Disjoint u (GraphSeedSamples.block color j))).sum
        (fun u => min (w u) (w (u ∪ GraphSeedSamples.block color j)))) ∧
    (∀ f ∈ target E, ∀ g ∈ target E, f ≠ g → D ≤ margin Finset.univ w f g) ∧
    (∀ f ∈ target E, ∀ g ∈ raw E, D ≤ margin Finset.univ w f g) := by
  set A := Finset.univ.filter (fun x : Finset (Fin n) => 0 < w x) with hA
  have pos : ∀ u ∈ A, 0 < w u := fun u hu => by simpa [hA] using hu
  have cr := GraphSampleDistance.criterion n c E color onto sorted part A w (D-1) pos
  have lhs : (∀ lost : Finset (Fin n) → ℕ, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x)) E color) ↔
      (∀ lost : Finset (Fin n) → ℕ, A.sum lost ≤ D-1 →
        keeps (A.filter (fun u => lost u < w u)) E color) := by
    have fe : ∀ lost : Finset (Fin n) → ℕ, A.filter (fun u => lost u < w u) =
        Finset.univ.filter (fun x => lost x < w x) := by
      intro lost; ext x; simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    constructor
    · intro h lost hl
      rw [fe]
      have e2 : Finset.univ.filter (fun x => lost x < w x) =
          Finset.univ.filter (fun x => (if x ∈ A then lost x else 0) < w x) := by
        ext x; by_cases hx : x ∈ A
        · simp [hx]
        · have : w x = 0 := by simpa [hA] using hx
          simp [hx, this]
      rw [e2]
      apply h
      rw [← Finset.sum_filter]
      have : Finset.univ.filter (fun x => x ∈ A) = A := by ext; simp
      rw [this]
      have hl' : (∑ a ∈ A, lost a) ≤ D - 1 := hl
      omega
    · intro h lost hl
      rw [← fe]
      apply h
      have := Finset.sum_le_sum_of_subset (f := lost) (Finset.subset_univ A)
      change (∑ a ∈ A, lost a) ≤ D - 1
      omega
  rw [lhs]
  refine cr.trans ?_
  have m : ∀ f g : F n, margin A w f g = margin Finset.univ w f g := by
    intro f g
    unfold margin
    apply Finset.sum_subset
    · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, hx.2⟩
    · intro x hx hx'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, hA] at hx hx'
      by_contra hw
      exact hx' (Nat.pos_of_ne_zero hw) hx
  have l : ∀ j, (lows A (GraphSeedSamples.block color j)).sum
      (fun u => min (w u) (w (u ∪ GraphSeedSamples.block color j))) =
      (Finset.univ.filter (fun u => Disjoint u (GraphSeedSamples.block color j))).sum
        (fun u => min (w u) (w (u ∪ GraphSeedSamples.block color j))) := by
    intro j
    apply Finset.sum_subset
    · intro x hx; simp only [lows, Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, hx.2.1⟩
    · intro x hx hx'
      simp only [lows, Finset.mem_filter, Finset.mem_univ, true_and, not_and, hA] at hx hx'
      by_cases h1 : 0 < w x
      · have : ¬ 0 < w (x ∪ GraphSeedSamples.block color j) := hx' h1 hx
        simp [Nat.eq_zero_of_not_pos this]
      · simp [Nat.eq_zero_of_not_pos h1]
  change ((∀ j, D-1 < (lows A (GraphSeedSamples.block color j)).sum
      (fun u => min (w u) (w (u ∪ GraphSeedSamples.block color j)))) ∧
    (∀ f ∈ target E, ∀ g ∈ target E, f ≠ g → D-1 < margin A w f g) ∧
    (∀ f ∈ target E, ∀ g ∈ raw E, D-1 < margin A w f g)) ↔ _
  simp only [l, m]
  have e : ∀ x, D - 1 < x ↔ D ≤ x := fun x => by omega
  simp only [e]

end Crit

section Core

open Classical
variable {n c : ℕ}

def cp (color : Fin n → Fin c) (j : Fin c) : Finset (Fin n) :=
  Finset.univ.filter (fun i => color i = j)

def nm (color : Fin n → Fin c) (x : Finset (Fin n)) : Finset (Fin n) :=
  x.filter (fun i => ¬ cp color (color i) ⊆ x)

theorem mem_cp (color : Fin n → Fin c) (i : Fin n) (j : Fin c) :
    i ∈ cp color j ↔ color i = j := by
  simp [cp]

theorem cp_disj (color : Fin n → Fin c) (j j' : Fin c) (h : j ≠ j') :
    Disjoint (cp color j) (cp color j') := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  exact h (((mem_cp _ _ _).1 h1).symm.trans ((mem_cp _ _ _).1 h2))

theorem nm_sub (color : Fin n → Fin c) (x : Finset (Fin n)) : nm color x ⊆ x :=
  Finset.filter_subset _ _

theorem nm_union (color : Fin n → Fin c) (u : Finset (Fin n)) (j : Fin c)
    (h : Disjoint u (cp color j)) : nm color (u ∪ cp color j) = nm color u := by
  ext i
  simp only [nm, Finset.mem_filter, Finset.mem_union]
  by_cases hi : color i = j
  · have h1 : i ∈ cp color j := (mem_cp _ _ _).2 hi
    have hu : i ∉ u := fun h' => Finset.disjoint_left.1 h h' h1
    have h2 : cp color (color i) ⊆ u ∪ cp color j := by
      rw [hi]; exact Finset.subset_union_right
    simp [hu, h2]
  · have hi' : i ∉ cp color j := fun h' => hi ((mem_cp _ _ _).1 h')
    have key : cp color (color i) ⊆ u ∪ cp color j ↔ cp color (color i) ⊆ u := by
      constructor
      · intro hs k hk
        rcases Finset.mem_union.1 (hs hk) with h1 | h1
        · exact h1
        · exact absurd (((mem_cp _ _ _).1 hk).symm.trans ((mem_cp _ _ _).1 h1)) hi
      · intro hs; exact hs.trans Finset.subset_union_left
    simp [hi', key]

theorem nm_disj (color : Fin n → Fin c) (x : Finset (Fin n)) (j : Fin c) :
    Disjoint (nm color x) (cp color j) ↔ Disjoint x (cp color j) ∨ cp color j ⊆ x := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    rw [Finset.not_disjoint_iff] at h1
    obtain ⟨i, hx, hj⟩ := h1
    have hci := (mem_cp _ _ _).1 hj
    have : i ∈ nm color x := by
      simp only [nm, Finset.mem_filter]; rw [hci]; exact ⟨hx, h2⟩
    exact Finset.disjoint_left.1 h this hj
  · rintro (h | h)
    · exact Finset.disjoint_of_subset_left (nm_sub _ _) h
    · rw [Finset.disjoint_left]
      intro i hi hj
      simp only [nm, Finset.mem_filter] at hi
      rw [(mem_cp _ _ _).1 hj] at hi
      exact hi.2 h

theorem nm_nm (color : Fin n → Fin c) (x : Finset (Fin n)) : nm color (nm color x) = nm color x := by
  ext i
  constructor
  · intro h; exact nm_sub _ _ h
  · intro h
    have h' := h
    simp only [nm, Finset.mem_filter] at h'
    exact Finset.mem_filter.2 ⟨h, fun hs => h'.2 (hs.trans (nm_sub _ _))⟩

theorem pair_sum (color : Fin n → Fin c) (j : Fin c) (hne : (cp color j).Nonempty)
    (h : Finset (Fin n) → ℕ) :
    (Finset.univ.filter (fun x => Disjoint (nm color x) (cp color j))).sum h =
      (Finset.univ.filter (fun x => Disjoint x (cp color j))).sum
        (fun u => h u + h (u ∪ cp color j)) := by
  have split : Finset.univ.filter (fun x => Disjoint (nm color x) (cp color j)) =
      Finset.univ.filter (fun x => Disjoint x (cp color j)) ∪
        Finset.univ.filter (fun x => cp color j ⊆ x) := by
    ext x; simp [nm_disj]
  have dj : Disjoint (Finset.univ.filter (fun x => Disjoint x (cp color j)))
      (Finset.univ.filter (fun x : Finset (Fin n) => cp color j ⊆ x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨i, hi⟩ := hne
    exact Finset.disjoint_left.1 h1 (h2 hi) hi
  rw [split, Finset.sum_union dj, Finset.sum_add_distrib]
  congr 1
  symm
  apply Finset.sum_nbij' (fun u => u ∪ cp color j) (fun x => x \ cp color j)
  · intro u hu; simp
  · intro x hx; simp [Finset.sdiff_disjoint]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [Finset.sdiff_eq_self_of_disjoint hu]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [Finset.sdiff_union_of_subset hx]
  · intro u hu; rfl

theorem halve_step (color : Fin n → Fin c) (hne : ∀ j, (cp color j).Nonempty) (z : Finset (Fin n))
    (h : Finset (Fin n) → ℕ) (T : Finset (Fin c)) (j : Fin c) (hj : j ∉ T)
    (hz : Disjoint z (cp color j))
    (hinv : ∀ u, nm color u = z → Disjoint u (cp color j) → h (u ∪ cp color j) = h u) :
    (Finset.univ.filter (fun x => nm color x = z ∧ ∀ j' ∈ T, Disjoint x (cp color j'))).sum h =
      2 * (Finset.univ.filter (fun x => nm color x = z ∧
        ∀ j' ∈ insert j T, Disjoint x (cp color j'))).sum h := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => Disjoint x (cp color j))]
  have e1 : (Finset.univ.filter (fun x => nm color x = z ∧ ∀ j' ∈ T, Disjoint x (cp color j'))).filter
      (fun x => Disjoint x (cp color j)) = Finset.univ.filter (fun x => nm color x = z ∧
        ∀ j' ∈ insert j T, Disjoint x (cp color j')) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      forall_eq_or_imp]; tauto
  rw [e1, two_mul]
  congr 1
  symm
  apply Finset.sum_nbij' (fun u => u ∪ cp color j) (fun x => x \ cp color j)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      forall_eq_or_imp] at hu ⊢
    obtain ⟨h1, h2, h3⟩ := hu
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [nm_union _ _ _ h2, h1]
    · intro j' hj'
      rw [Finset.disjoint_union_left]
      exact ⟨h3 j' hj', cp_disj _ _ _ (fun e => hj (e ▸ hj'))⟩
    · rw [Finset.disjoint_union_left, not_and_or]
      right
      obtain ⟨i, hi⟩ := hne j
      exact Finset.not_disjoint_iff.2 ⟨i, hi, hi⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      forall_eq_or_imp] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have sub : cp color j ⊆ x := by
      have := (nm_disj color x j).1 (h1 ▸ hz)
      tauto
    have hd : Disjoint (x \ cp color j) (cp color j) := Finset.sdiff_disjoint
    refine ⟨?_, hd, ?_⟩
    · rw [← h1, ← nm_union _ _ _ hd, Finset.sdiff_union_of_subset sub]
    · intro j' hj'
      exact Finset.disjoint_of_subset_left Finset.sdiff_subset (h2 j' hj')
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      forall_eq_or_imp] at hu
    simp [Finset.sdiff_eq_self_of_disjoint hu.2.1]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have sub : cp color j ⊆ x := by
      have := (nm_disj color x j).1 (hx.1.1 ▸ hz)
      tauto
    simp [Finset.sdiff_union_of_subset sub]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      forall_eq_or_imp] at hu
    exact (hinv u hu.1 hu.2.1).symm

theorem halve (color : Fin n → Fin c) (hne : ∀ j, (cp color j).Nonempty) (z : Finset (Fin n))
    (h : Finset (Fin n) → ℕ) (T : Finset (Fin c)) (hT : ∀ j ∈ T, Disjoint z (cp color j))
    (hinv : ∀ j ∈ T, ∀ u, nm color u = z → Disjoint u (cp color j) → h (u ∪ cp color j) = h u) :
    (Finset.univ.filter (fun x => nm color x = z)).sum h =
      2 ^ T.card * (Finset.univ.filter (fun x => nm color x = z ∧
        ∀ j ∈ T, Disjoint x (cp color j))).sum h := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    rw [ih (fun j' hj' => hT j' (Finset.mem_insert_of_mem hj'))
      (fun j' hj' => hinv j' (Finset.mem_insert_of_mem hj')),
      halve_step color hne z h T j hj (hT j (Finset.mem_insert_self _ _))
        (hinv j (Finset.mem_insert_self _ _)), Finset.card_insert_of_notMem hj, pow_succ]
    ring

theorem mem_nm (color : Fin n → Fin c) (x : Finset (Fin n)) (a : Fin n) :
    a ∈ nm color x ↔ a ∈ x ∧ ¬ cp color (color a) ⊆ x := by
  simp [nm]

def Loc (color : Fin n → Fin c) (f : Finset (Fin n) → Bool) : Prop :=
  (∃ v, ∀ x, f x = v) ∨ ∃ a b : Fin n, ∃ φ : Bool → Bool → Bool, color a = color b ∧
    ∀ x, f x = φ (decide (a ∈ x)) (decide (b ∈ x))

theorem bool_eq (p q r s : Bool) (h : ((p.toNat : ℤ) - q.toNat = r.toNat - s.toNat)) :
    (p ≠ r ↔ q ≠ s) := by
  cases p <;> cases q <;> cases r <;> cases s <;> simp_all

theorem loc_step (color : Fin n → Fin c) (f : Finset (Fin n) → Bool) (hf : Loc color f)
    (u : Finset (Fin n)) (j : Fin c) (hd : Disjoint u (cp color j)) :
    ((f (u ∪ cp color j)).toNat : ℤ) - (f u).toNat = (f (cp color j)).toNat - (f ∅).toNat := by
  rcases hf with ⟨v, hv⟩ | ⟨a, b, φ, hab, hf⟩
  · simp [hv]
  · have ha : a ∈ u → color a ≠ j := fun h e => Finset.disjoint_left.1 hd h ((mem_cp _ _ _).2 e)
    have hb : b ∈ u → color b ≠ j := fun h e => Finset.disjoint_left.1 hd h ((mem_cp _ _ _).2 e)
    rw [hf, hf, hf, hf]
    by_cases hj : color a = j
    · have hb' : color b = j := hab ▸ hj
      have ha' : a ∉ u := fun h => ha h hj
      have hb'' : b ∉ u := fun h => hb h hb'
      simp [mem_cp, hj, hb', ha', hb'']
    · have hb' : color b ≠ j := hab ▸ hj
      simp [mem_cp, hj, hb']

theorem loc_cases (color : Fin n → Fin c) (f : Finset (Fin n) → Bool) (hf : Loc color f) :
    (∀ x y, f x = f y) ∨ ∃ j0 : Fin c,
      (∀ x, ¬ cp color j0 ⊆ x → f (nm color x) = f x) ∧
      (∀ x, cp color j0 ⊆ x → f x = f (cp color j0) ∧ f (nm color x) = f ∅) ∧
      (∀ j, j ≠ j0 → f (cp color j) = f ∅) := by
  rcases hf with ⟨v, hv⟩ | ⟨a, b, φ, hab, hf⟩
  · left; intro x y; rw [hv, hv]
  · right
    refine ⟨color a, ?_, ?_, ?_⟩
    · intro x hx
      rw [hf, hf]
      simp only [mem_nm, ← hab, hx, not_false_eq_true, and_true]
    · intro x hx
      have ha : a ∈ x := hx ((mem_cp _ _ _).2 rfl)
      have hb : b ∈ x := hx ((mem_cp _ _ _).2 hab.symm)
      rw [hf, hf, hf, hf]
      simp [mem_nm, ← hab, hx, ha, hb, mem_cp]
    · intro j hj
      rw [hf, hf]
      have ha : color a ≠ j := Ne.symm hj
      have hb : color b ≠ j := hab ▸ ha
      simp [mem_cp, ha, hb]

theorem loc_norm (color : Fin n → Fin c) (hne : ∀ j, (cp color j).Nonempty)
    (f g : Finset (Fin n) → Bool) (hf : Loc color f) (hg : Loc color g)
    (hdelta : ∀ j, ((f (cp color j)).toNat : ℤ) - (f ∅).toNat =
      ((g (cp color j)).toNat : ℤ) - (g ∅).toNat) (x : Finset (Fin n)) :
    (f x ≠ g x ↔ f (nm color x) ≠ g (nm color x)) := by
  have stable : ∀ h : Finset (Fin n) → Bool, Loc color h → (∀ j, h (cp color j) = h ∅) →
      ∀ y, h (nm color y) = h y := by
    intro h hh hz y
    rcases loc_cases color h hh with hc | ⟨j0, h1, h2, h3⟩
    · exact hc _ _
    · by_cases hy : cp color j0 ⊆ y
      · rw [(h2 y hy).1, (h2 y hy).2, hz]
      · exact h1 y hy
  have zero : ∀ p q : Bool, ((p.toNat : ℤ) - q.toNat = 0) → p = q := by
    intro p q; cases p <;> cases q <;> simp
  rcases loc_cases color f hf with hcf | ⟨j0, f1, f2, f3⟩
  · have fz : ∀ j, f (cp color j) = f ∅ := fun j => hcf _ _
    have gz : ∀ j, g (cp color j) = g ∅ := fun j => zero _ _ (by rw [← hdelta j, fz j]; simp)
    rw [stable f hf fz, stable g hg gz]
  · rcases loc_cases color g hg with hcg | ⟨j1, g1, g2, g3⟩
    · have gz : ∀ j, g (cp color j) = g ∅ := fun j => hcg _ _
      have fz : ∀ j, f (cp color j) = f ∅ := fun j => zero _ _ (by rw [hdelta j, gz j]; simp)
      rw [stable f hf fz, stable g hg gz]
    · by_cases e : j0 = j1
      · subst e
        by_cases hx : cp color j0 ⊆ x
        · rw [(f2 x hx).1, (f2 x hx).2, (g2 x hx).1, (g2 x hx).2]
          exact bool_eq _ _ _ _ (hdelta j0)
        · rw [f1 x hx, g1 x hx]
      · have fz : ∀ j, f (cp color j) = f ∅ := by
          intro j
          by_cases hj : j = j0
          · subst hj
            exact zero _ _ (by rw [hdelta j, g3 j e]; simp)
          · exact f3 j hj
        have gz : ∀ j, g (cp color j) = g ∅ := by
          intro j
          by_cases hj : j = j1
          · subst hj
            exact zero _ _ (by rw [← hdelta j, f3 j (Ne.symm e)]; simp)
          · exact g3 j hj
        rw [stable f hf fz, stable g hg gz]

def up (u B : Finset (Fin n)) : Finset (Fin n) := u ∪ B

theorem fiber_sum (color : Fin n → Fin c) (P : Finset (Fin n) → Prop) (h : Finset (Fin n) → ℕ) :
    (Finset.univ.filter (fun x => P (nm color x))).sum h =
      (Finset.univ.filter P).sum (fun z => (Finset.univ.filter (fun x => nm color x = z)).sum h) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := nm color) (t := Finset.univ.filter P)
    (s := Finset.univ.filter (fun x => P (nm color x)))]
  · apply Finset.sum_congr rfl
    intro z hz
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨h ▸ hz, h⟩
  · intro x hx; simpa using hx

theorem cube (h : Finset (Fin c) → ℕ) (T : Finset (Fin c))
    (uniq : ∀ i ∈ T, ∀ S S', S ⊆ T → S' ⊆ T → i ∉ S → i ∉ S' →
      h S ≠ h (insert i S) → h S' ≠ h (insert i S') → S = S')
    (small : ∀ i ∈ T, ∀ S, S ⊆ T → i ∉ S → h (insert i S) ≤ h S + 1 ∧ h S ≤ h (insert i S) + 1) :
    (∀ S, S ⊆ T → h S = h ∅) ∨ ∃ p v, p ⊆ T ∧ (∀ S, S ⊆ T → S ≠ p → h S = v) ∧
      (h p = v + 1 ∨ h p + 1 = v) := by
  induction T using Finset.induction_on generalizing h with
  | empty =>
    left; intro S hS; rw [Finset.subset_empty.1 hS]
  | insert j T hj ih =>
    have jm : j ∈ insert j T := Finset.mem_insert_self _ _
    have sub : ∀ S, S ⊆ T → S ⊆ insert j T := fun S hS => hS.trans (Finset.subset_insert _ _)
    have nj : ∀ S, S ⊆ T → j ∉ S := fun S hS h' => hj (hS h')
    have dec : ∀ S, S ⊆ insert j T → (S ⊆ T) ∨ ∃ R, R ⊆ T ∧ S = insert j R := by
      intro S hS
      by_cases hjs : j ∈ S
      · right
        refine ⟨S.erase j, ?_, (Finset.insert_erase hjs).symm⟩
        intro a ha
        obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ha
        exact (Finset.mem_insert.1 (hS h2)).resolve_left h1
      · left
        intro a ha
        exact (Finset.mem_insert.1 (hS ha)).resolve_left (fun e => hjs (e ▸ ha))
    have twice : ∀ i ∈ T, ∀ S, S ⊆ T → i ∉ S → h S ≠ h (insert i S) →
        h (insert j S) ≠ h (insert i (insert j S)) → False := by
      intro i hi S hS hiS a b
      have ij : i ≠ j := fun e => hj (e ▸ hi)
      have e := uniq i (Finset.mem_insert_of_mem hi) S (insert j S) (sub S hS)
        (Finset.insert_subset_insert j hS) hiS
        (by simp [ij, hiS]) a b
      exact nj S hS (e ▸ Finset.mem_insert_self j S)
    by_cases hv : ∃ a, a ⊆ T ∧ h a ≠ h (insert j a)
    · obtain ⟨a, haT, ha⟩ := hv
      have same : ∀ S, S ⊆ T → S ≠ a → h (insert j S) = h S := by
        intro S hS hne
        by_contra hc
        exact hne (uniq j jm S a (sub S hS) (sub a haT) (nj S hS) (nj a haT) (Ne.symm hc) ha)
      have sm := small j jm a (sub a haT) (nj a haT)
      rcases T.eq_empty_or_nonempty with hT | ⟨i0, hi0⟩
      · subst hT
        have a0 : a = ∅ := Finset.subset_empty.1 haT
        subst a0
        right
        refine ⟨∅, h (insert j ∅), Finset.empty_subset _, ?_, by omega⟩
        intro S hS hne
        rcases dec S hS with h1 | ⟨R, hR, rfl⟩
        · exact absurd (Finset.subset_empty.1 h1) hne
        · rw [Finset.subset_empty.1 hR]
      · have flip : ∀ i ∈ T, ∀ x, x ⊆ T → x ≠ a → ∀ y, y = insert i x → i ∉ x → y ⊆ T → y ≠ a →
            h x = h y := by
          intro i hi x hx hxa y hy hix hyT hya
          subst hy
          by_contra hc
          apply twice i hi x hx hix hc
          rw [Finset.insert_comm, same x hx hxa, same _ hyT hya]
          exact hc
        set far := T \ a with hfar
        have farT : far ⊆ T := Finset.sdiff_subset
        have conn : ∀ m x, x ⊆ T → x ≠ a → (T.filter (fun i => i ∈ x ↔ i ∈ a)).card = m →
            h x = h far := by
          intro m
          induction m using Nat.strong_induction_on with
          | _ m ihm =>
            intro x hx hxa hm
            rcases (T.filter (fun i => i ∈ x ↔ i ∈ a)).eq_empty_or_nonempty with he | ⟨i, hi⟩
            · have : x = far := by
                ext i
                simp only [hfar, Finset.mem_sdiff]
                constructor
                · intro hix
                  refine ⟨hx hix, fun hia => ?_⟩
                  have : i ∈ T.filter (fun i => i ∈ x ↔ i ∈ a) :=
                    Finset.mem_filter.2 ⟨hx hix, by simp [hix, hia]⟩
                  rw [he] at this; simp at this
                · rintro ⟨hiT, hia⟩
                  by_contra hix
                  have : i ∈ T.filter (fun i => i ∈ x ↔ i ∈ a) :=
                    Finset.mem_filter.2 ⟨hiT, by simp [hix, hia]⟩
                  rw [he] at this; simp at this
              rw [this]
            · obtain ⟨hiT, hiff⟩ := Finset.mem_filter.1 hi
              have key : ∀ x' : Finset (Fin c), x' ⊆ T → ¬ (i ∈ x' ↔ i ∈ a) →
                  (∀ k, k ≠ i → (k ∈ x' ↔ k ∈ x)) → h x' = h far := by
                intro x' hx' hni hoth
                have hx'a : x' ≠ a := fun e => hni (by rw [e])
                refine ihm _ ?_ x' hx' hx'a rfl
                rw [← hm]
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_of_subset]
                · refine ⟨i, hi, fun hc => hni (Finset.mem_filter.1 hc).2⟩
                · intro k hk
                  obtain ⟨hkT, hk'⟩ := Finset.mem_filter.1 hk
                  have ki : k ≠ i := fun e => hni (e ▸ hk')
                  exact Finset.mem_filter.2 ⟨hkT, (hoth k ki).symm.trans hk'⟩
              by_cases hix : i ∈ x
              · have hia : i ∈ a := hiff.1 hix
                have e1 : x.erase i ⊆ T := (Finset.erase_subset _ _).trans hx
                have n1 : x.erase i ≠ a := fun e => (Finset.notMem_erase i x) (e ▸ hia)
                have step := flip i hiT (x.erase i) e1 n1 x (Finset.insert_erase hix).symm
                  (Finset.notMem_erase _ _) hx hxa
                rw [← step]
                exact key _ e1 (by simp [hia]) (fun k hk => by simp [hk])
              · have hia : i ∉ a := fun h' => hix (hiff.2 h')
                have e1 : insert i x ⊆ T := Finset.insert_subset hiT hx
                have n1 : insert i x ≠ a := fun e => hia (e ▸ Finset.mem_insert_self i x)
                rw [flip i hiT x hx hxa _ rfl hix e1 n1]
                exact key _ e1 (by simp [hia]) (fun k hk => by simp [hk])
        have off : ∀ x, x ⊆ T → x ≠ a → h x = h far := fun x hx hxa => conn _ x hx hxa rfl
        have one : h a = h far ∨ h (insert j a) = h far := by
          by_contra hc
          push Not at hc
          obtain ⟨c1, c2⟩ := hc
          have mk : ∀ b : Finset (Fin c), b ⊆ T → b ≠ a →
              h b = h far ∧ h (insert j b) = h far := fun b hb hba =>
            ⟨off b hb hba, (same b hb hba).trans (off b hb hba)⟩
          by_cases hia : i0 ∈ a
          · have e1 : a.erase i0 ⊆ T := (Finset.erase_subset _ _).trans haT
            have n1 : a.erase i0 ≠ a := fun e => (Finset.notMem_erase i0 a) (e.symm ▸ hia)
            have m := mk _ e1 n1
            apply twice i0 hi0 (a.erase i0) e1 (Finset.notMem_erase _ _)
            · rw [Finset.insert_erase hia, m.1]; exact Ne.symm c1
            · rw [Finset.insert_comm, Finset.insert_erase hia, m.2]; exact Ne.symm c2
          · have e1 : insert i0 a ⊆ T := Finset.insert_subset hi0 haT
            have n1 : insert i0 a ≠ a := fun e => hia (e ▸ Finset.mem_insert_self i0 a)
            have m := mk _ e1 n1
            apply twice i0 hi0 a haT hia
            · rw [m.1]; exact c1
            · rw [Finset.insert_comm, m.2]; exact c2
        right
        have all : ∀ S, S ⊆ insert j T → S ≠ a → S ≠ insert j a → h S = h far := by
          intro S hS h1 h2
          rcases dec S hS with hS' | ⟨R, hR, rfl⟩
          · exact off S hS' h1
          · have Ra : R ≠ a := fun e => h2 (by rw [e])
            rw [same R hR Ra]; exact off R hR Ra
        rcases one with o | o
        · refine ⟨insert j a, h far, Finset.insert_subset_insert j haT, ?_, by omega⟩
          intro S hS hne
          by_cases hSa : S = a
          · rw [hSa]; exact o
          · exact all S hS hSa hne
        · refine ⟨a, h far, sub a haT, ?_, by omega⟩
          intro S hS hne
          by_cases hSa : S = insert j a
          · rw [hSa]; exact o
          · exact all S hS hne hSa
    · push Not at hv
      have u0 : ∀ i ∈ T, ∀ S S', S ⊆ T → S' ⊆ T → i ∉ S → i ∉ S' →
          h S ≠ h (insert i S) → h S' ≠ h (insert i S') → S = S' :=
        fun i hi S S' hS hS' a b d e =>
          uniq i (Finset.mem_insert_of_mem hi) S S' (sub S hS) (sub S' hS') a b d e
      rcases ih h u0 (fun i hi S hS hiS => small i (Finset.mem_insert_of_mem hi) S (sub S hS) hiS)
        with hc | ⟨p, v, hp, hoff, hpv⟩
      · left
        intro S hS
        rcases dec S hS with h1 | ⟨R, hR, rfl⟩
        · exact hc S h1
        · rw [← hv R hR]; exact hc R hR
      · rcases T.eq_empty_or_nonempty with hT | ⟨i, hi⟩
        · left
          subst hT
          intro S hS
          rcases dec S hS with h1 | ⟨R, hR, rfl⟩
          · rw [Finset.subset_empty.1 h1]
          · rw [Finset.subset_empty.1 hR]
            exact (hv ∅ (Finset.empty_subset _)).symm
        · exfalso
          have hpne : h p ≠ v := by omega
          have e1 : p.erase i ⊆ T := (Finset.erase_subset _ _).trans hp
          have e2 : insert i (p.erase i) ⊆ T := Finset.insert_subset hi e1
          have vary : h (p.erase i) ≠ h (insert i (p.erase i)) := by
            by_cases hip : i ∈ p
            · rw [Finset.insert_erase hip, hoff _ e1 (fun e => (Finset.notMem_erase i p) (e.symm ▸ hip))]
              exact Ne.symm hpne
            · rw [Finset.erase_eq_of_notMem hip] at e2 ⊢
              rw [hoff _ e2 (fun e => hip (e ▸ Finset.mem_insert_self i p))]
              exact hpne
          apply twice i hi _ e1 (Finset.notMem_erase _ _) vary
          rw [Finset.insert_comm, ← hv _ e1, ← hv _ e2]
          exact vary

def U (color : Fin n → Fin c) (S : Finset (Fin c)) : Finset (Fin n) := S.biUnion (cp color)

def strip (color : Fin n → Fin c) (T : Finset (Fin c)) (x : Finset (Fin n)) : Finset (Fin n) :=
  x.filter (fun i => color i ∉ T)

theorem U_insert (color : Fin n → Fin c) (S : Finset (Fin c)) (j : Fin c) :
    U color (insert j S) = U color S ∪ cp color j := by
  unfold U; rw [Finset.biUnion_insert, Finset.union_comm]

theorem mem_U (color : Fin n → Fin c) (S : Finset (Fin c)) (i : Fin n) :
    i ∈ U color S ↔ color i ∈ S := by
  simp [U, mem_cp]

theorem disj_cp (color : Fin n → Fin c) (x : Finset (Fin n)) (j : Fin c) :
    Disjoint x (cp color j) ↔ ∀ i ∈ x, color i ≠ j := by
  rw [Finset.disjoint_left]
  simp only [mem_cp]

theorem nm_U (color : Fin n → Fin c) (y : Finset (Fin n)) (S : Finset (Fin c))
    (h : ∀ j ∈ S, Disjoint y (cp color j)) : nm color (y ∪ U color S) = nm color y := by
  induction S using Finset.induction_on with
  | empty => simp [U]
  | insert j S hj ih =>
    rw [U_insert, ← Finset.union_assoc, nm_union, ih]
    · exact fun k hk => h k (Finset.mem_insert_of_mem hk)
    · rw [Finset.disjoint_union_left]
      refine ⟨h j (Finset.mem_insert_self _ _), ?_⟩
      rw [disj_cp]
      intro i hi e
      rw [mem_U, e] at hi
      exact hj hi

theorem decomp (color : Fin n → Fin c) (T : Finset (Fin c)) (z x : Finset (Fin n))
    (hz : ∀ j ∈ T, Disjoint z (cp color j)) (hx : nm color x = z) :
    strip color T x ∪ U color (T.filter (fun j => cp color j ⊆ x)) = x := by
  ext i
  simp only [strip, Finset.mem_union, Finset.mem_filter, mem_U]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact h
    · exact h ((mem_cp _ _ _).2 rfl)
  · intro hi
    by_cases ht : color i ∈ T
    · right
      refine ⟨ht, ?_⟩
      by_contra hc
      have : i ∈ nm color x := (mem_nm _ _ _).2 ⟨hi, hc⟩
      rw [hx] at this
      exact (disj_cp _ _ _).1 (hz _ ht) i this rfl
    · exact Or.inl ⟨hi, ht⟩

theorem strip_up (color : Fin n → Fin c) (T : Finset (Fin c)) (u : Finset (Fin n)) (j : Fin c)
    (hj : j ∈ T) : strip color T (u ∪ cp color j) = strip color T u := by
  ext i
  simp only [strip, Finset.mem_union, Finset.mem_filter, mem_cp]
  constructor
  · rintro ⟨h | h, k⟩
    · exact ⟨h, k⟩
    · exact absurd (h ▸ hj) k
  · rintro ⟨h, k⟩; exact ⟨Or.inl h, k⟩

theorem strip_disj (color : Fin n → Fin c) (T : Finset (Fin c)) (x : Finset (Fin n)) (j : Fin c)
    (hj : j ∈ T) : Disjoint (strip color T x) (cp color j) := by
  rw [disj_cp]
  intro i hi e
  exact (Finset.mem_filter.1 hi).2 (e ▸ hj)

theorem tight (color : Fin n → Fin c) (hne : ∀ j, (cp color j).Nonempty) (z : Finset (Fin n))
    (w : Finset (Fin n) → ℕ) (T : Finset (Fin c)) (hz : ∀ j ∈ T, Disjoint z (cp color j))
    (H1 : ∀ j ∈ T, ∀ u u', Disjoint u (cp color j) → Disjoint u' (cp color j) →
      w u ≠ w (u ∪ cp color j) → w u' ≠ w (u' ∪ cp color j) → u = u')
    (H2 : ∀ j ∈ T, ∀ u, Disjoint u (cp color j) →
      w (u ∪ cp color j) ≤ w u + 1 ∧ w u ≤ w (u ∪ cp color j) + 1)
    (u0 : Finset (Fin n)) (j0 : Fin c) (hj0 : j0 ∈ T) (hu0 : nm color u0 = z)
    (hd0 : Disjoint u0 (cp color j0)) (hv0 : w u0 ≠ w (u0 ∪ cp color j0)) :
    (((Finset.univ.filter (fun x => nm color x = z)).sum w % 2 ^ T.card = 1 ∨
      (Finset.univ.filter (fun x => nm color x = z)).sum w % 2 ^ T.card + 1 = 2 ^ T.card) ∧
      ¬ 2 ^ T.card ∣ (Finset.univ.filter (fun x => nm color x = z)).sum w) ∧
    ∀ i ∈ T, ∃ u, nm color u = z ∧ Disjoint u (cp color i) ∧ w u ≠ w (u ∪ cp color i) := by
  set y := strip color T u0 with hy
  set S0 := T.filter (fun j => cp color j ⊆ u0) with hS0
  have e0 : y ∪ U color S0 = u0 := decomp color T z u0 hz hu0
  have yd : ∀ j ∈ T, Disjoint y (cp color j) := fun j hj => strip_disj color T u0 j hj
  have dj : ∀ S : Finset (Fin c), ∀ i ∈ T, i ∉ S → Disjoint (y ∪ U color S) (cp color i) := by
    intro S i hi hiS
    rw [Finset.disjoint_union_left]
    refine ⟨yd i hi, (disj_cp _ _ _).2 (fun a ha e => hiS ?_)⟩
    rw [mem_U, e] at ha; exact ha
  have nmy : ∀ S, S ⊆ T → nm color (y ∪ U color S) = z := by
    intro S hS
    rw [nm_U color y S (fun j hj => yd j (hS hj)), ← hu0, ← e0,
      nm_U color y S0 (fun j hj => yd j (Finset.mem_filter.1 hj).1)]
  have inj : ∀ S S', S ⊆ T → S' ⊆ T → y ∪ U color S = y ∪ U color S' → S = S' := by
    have half : ∀ S S', S ⊆ T → y ∪ U color S = y ∪ U color S' → S ⊆ S' := by
      intro S S' hS e j hj
      obtain ⟨i, hi⟩ := hne j
      have ci := (mem_cp _ _ _).1 hi
      have : i ∈ y ∪ U color S' := by
        rw [← e]
        exact Finset.mem_union_right _ ((mem_U _ _ _).2 (ci ▸ hj))
      rcases Finset.mem_union.1 this with h | h
      · exact absurd ci ((disj_cp _ _ _).1 (yd j (hS hj)) i h)
      · rwa [mem_U, ci] at h
    intro S S' hS hS' e
    exact Finset.Subset.antisymm (half S S' hS e) (half S' S hS' e.symm)
  have up' : ∀ (S : Finset (Fin c)) (i : Fin c),
      y ∪ U color (insert i S) = (y ∪ U color S) ∪ cp color i := by
    intro S i; rw [U_insert, Finset.union_assoc]
  have cb := cube (fun S => w (y ∪ U color S)) T
    (fun i hi S S' hS hS' a b d e => by
      rw [up'] at d e
      exact inj S S' hS hS' (H1 i hi _ _ (dj S i hi a) (dj S' i hi b) d e))
    (fun i hi S _ a => by rw [up']; exact H2 i hi _ (dj S i hi a))
  have j0S : j0 ∉ S0 := by
    intro h
    obtain ⟨i, hi⟩ := hne j0
    exact Finset.disjoint_left.1 hd0 ((Finset.mem_filter.1 h).2 hi) hi
  have S0T : S0 ⊆ T := Finset.filter_subset _ _
  rcases cb with hc | ⟨p, v, hp, hoff, hpv⟩
  · exfalso
    apply hv0
    have a := hc S0 S0T
    have b := hc (insert j0 S0) (Finset.insert_subset hj0 S0T)
    rw [up'] at b
    rw [e0] at a b
    exact a.trans b.symm
  set P := y ∪ U color p with hP
  have edge : ∀ i ∈ T, ∃ u, nm color u = z ∧ Disjoint u (cp color i) ∧ w u ≠ w (u ∪ cp color i) ∧
      (u = P ∨ u ∪ cp color i = P) := by
    intro i hi
    have e1 : p.erase i ⊆ T := (Finset.erase_subset _ _).trans hp
    have e2 : insert i (p.erase i) ⊆ T := Finset.insert_subset hi e1
    refine ⟨y ∪ U color (p.erase i), nmy _ e1, dj _ i hi (Finset.notMem_erase _ _), ?_⟩
    rw [← up']
    have hpne : w (y ∪ U color p) ≠ v := by
      change w P ≠ v
      have : w P = v + 1 ∨ w P + 1 = v := hpv
      omega
    by_cases hip : i ∈ p
    · rw [Finset.insert_erase hip]
      have o : w (y ∪ U color (p.erase i)) = v :=
        hoff _ e1 (fun e => (Finset.notMem_erase i p) (e.symm ▸ hip))
      exact ⟨by rw [o]; exact Ne.symm hpne, Or.inr rfl⟩
    · rw [Finset.erase_eq_of_notMem hip] at e2 ⊢
      have o : w (y ∪ U color (insert i p)) = v :=
        hoff _ e2 (fun e => hip (e ▸ Finset.mem_insert_self i p))
      exact ⟨by rw [o]; exact hpne, Or.inl rfl⟩
  refine ⟨?_, fun i hi => ?_⟩
  swap
  · obtain ⟨u, a, b, d, _⟩ := edge i hi
    exact ⟨u, a, b, d⟩
  set w' : Finset (Fin n) → ℕ := fun x => if x = P then v else w x with hw'
  have inv : ∀ i ∈ T, ∀ x, nm color x = z → Disjoint x (cp color i) →
      w' (x ∪ cp color i) = w' x := by
    intro i hi x _ hxd
    obtain ⟨u, _, ud, uv, uP⟩ := edge i hi
    have ne : x ∪ cp color i ≠ x := by
      intro e
      obtain ⟨a, ha⟩ := hne i
      have : a ∈ x := e ▸ Finset.mem_union_right x ha
      exact Finset.disjoint_left.1 hxd this ha
    have back : ∀ a : Finset (Fin n), Disjoint a (cp color i) → (a ∪ cp color i) \ cp color i = a :=
      fun a ha => Finset.union_sdiff_cancel_right ha
    by_cases hxu : x = u
    · subst hxu
      rcases uP with h | h
      · have o : w (x ∪ cp color i) = v := by
          have e1 : p.erase i ⊆ T := (Finset.erase_subset _ _).trans hp
          have ip : i ∉ p := by
            intro hip
            obtain ⟨a, ha⟩ := hne i
            have : a ∈ P := Finset.mem_union_right _ ((mem_U _ _ _).2 (((mem_cp _ _ _).1 ha) ▸ hip))
            rw [← h] at this
            exact Finset.disjoint_left.1 hxd this ha
          rw [h, hP, ← up']
          exact hoff _ (Finset.insert_subset hi hp) (fun e => ip (e ▸ Finset.mem_insert_self i p))
        simp only [w']
        rw [if_neg (fun e => ne (e.trans h.symm)), if_pos h, o]
      · have xP : x ≠ P := fun e => ne (h.trans e.symm)
        have ip : i ∈ p := by
          obtain ⟨a, ha⟩ := hne i
          have : a ∈ P := h ▸ Finset.mem_union_right x ha
          rcases Finset.mem_union.1 this with k | k
          · exact absurd ha (Finset.disjoint_left.1 (yd i hi) k)
          · rwa [mem_U, (mem_cp _ _ _).1 ha] at k
        have xe : x = y ∪ U color (p.erase i) := by
          have e1 : y ∪ U color p = (y ∪ U color (p.erase i)) ∪ cp color i := by
            rw [← up', Finset.insert_erase ip]
          rw [← back x hxd, h, hP, e1, back _ (dj _ i hi (Finset.notMem_erase _ _))]
        have o : w x = v := by
          rw [xe]
          exact hoff _ ((Finset.erase_subset _ _).trans hp)
            (fun e => (Finset.notMem_erase i p) (e.symm ▸ ip))
        simp only [w']
        rw [if_pos h, if_neg xP, o]
    · have n1 : x ≠ P := by
        intro e
        rcases uP with h | h
        · exact hxu (e.trans h.symm)
        · have : cp color i ⊆ x := by rw [e, ← h]; exact Finset.subset_union_right
          obtain ⟨a, ha⟩ := hne i
          exact Finset.disjoint_left.1 hxd (this ha) ha
      have n2 : x ∪ cp color i ≠ P := by
        intro e
        rcases uP with h | h
        · have : cp color i ⊆ u := by rw [h, ← e]; exact Finset.subset_union_right
          obtain ⟨a, ha⟩ := hne i
          exact Finset.disjoint_left.1 ud (this ha) ha
        · exact hxu (by rw [← back x hxd, e, ← h, back u ud])
      simp only [w']
      rw [if_neg n1, if_neg n2]
      by_contra hc
      exact hxu (H1 i hi x u hxd ud (Ne.symm hc) uv)
  have hal := halve color hne z w' T hz inv
  have Pm : P ∈ Finset.univ.filter (fun x => nm color x = z) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact nmy p hp
  have s1 : (Finset.univ.filter (fun x => nm color x = z)).sum w + v =
      (Finset.univ.filter (fun x => nm color x = z)).sum w' + w P := by
    rw [← Finset.add_sum_erase _ w Pm, ← Finset.add_sum_erase _ w' Pm]
    have : ((Finset.univ.filter (fun x => nm color x = z)).erase P).sum w' =
        ((Finset.univ.filter (fun x => nm color x = z)).erase P).sum w :=
      Finset.sum_congr rfl (fun x hx => if_neg (Finset.mem_erase.1 hx).1)
    rw [this]
    have : w' P = v := if_pos rfl
    rw [this]; ring
  rw [hal] at s1
  have t2 : 2 ≤ 2 ^ T.card := by
    have : 0 < T.card := Finset.card_pos.2 ⟨j0, hj0⟩
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by omega) this
  have hpv' : w P = v + 1 ∨ w P + 1 = v := hpv
  generalize (Finset.univ.filter (fun x => nm color x = z ∧
    ∀ j ∈ T, Disjoint x (cp color j))).sum w' = K at s1
  generalize (Finset.univ.filter (fun x => nm color x = z)).sum w = M at s1 ⊢
  generalize 2 ^ T.card = Q at s1 t2 ⊢
  have res : M % Q = 1 ∨ M % Q + 1 = Q := by
    rcases hpv' with h | h
    · left
      have : M = 1 + Q * K := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · right
      have e : M + 1 = Q * K := by omega
      have Kpos : 0 < K := by
        rcases Nat.eq_zero_or_pos K with k | k
        · rw [k, Nat.mul_zero] at e; omega
        · exact k
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      rw [Nat.mul_add, Nat.mul_one] at e
      have : M = (Q - 1) + Q * K' := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨res, fun hd => ?_⟩
  have := Nat.mod_eq_zero_of_dvd hd
  omega

theorem build2 (color : Fin n → Fin c) (hne : ∀ j, (cp color j).Nonempty)
    (M : Finset (Fin n) → ℕ) (T : Finset (Fin n) → Finset (Fin c))
    (hT : ∀ z, ∀ j ∈ T z, Disjoint z (cp color j))
    (hM : ∀ z, nm color z ≠ z → M z = 0)
    (h3 : ∀ z, nm color z = z → ¬ 2 ^ (T z).card ∣ M z →
      M z % 2 ^ (T z).card = 1 ∨ M z % 2 ^ (T z).card + 1 = 2 ^ (T z).card) :
    ∃ (w : Finset (Fin n) → ℕ) (p : Finset (Fin n) → Finset (Fin n)),
      (∀ z, (Finset.univ.filter (fun x => nm color x = z)).sum w = M z) ∧
      (∀ u u', nm color u = nm color u' → w u ≤ w u' + 1) ∧
      (∀ u, M (nm color u) = 0 → w u = 0) ∧
      (∀ u j, j ∈ T (nm color u) → Disjoint u (cp color j) → w u ≠ w (u ∪ cp color j) →
        ¬ 2 ^ (T (nm color u)).card ∣ M (nm color u) ∧ u = p (nm color u)) := by
  let Qt : Finset (Fin n) → ℕ := fun z => 2 ^ (T z).card
  let base : Finset (Fin n) → Finset (Finset (Fin n)) := fun z =>
    Finset.univ.filter (fun y => nm color y = z ∧ ∀ j ∈ T z, Disjoint y (cp color j))
  let plus : Finset (Fin n) → Prop := fun z => M z % Qt z = 1
  let minus : Finset (Fin n) → Prop := fun z => M z % Qt z + 1 = Qt z ∧ M z % Qt z ≠ 1 ∧
    M z % Qt z ≠ 0
  let q : Finset (Fin n) → ℕ := fun z => M z / Qt z + (if minus z then 1 else 0)
  let N : Finset (Fin n) → ℕ := fun z => (base z).card
  have exR : ∀ z, ∃ R ⊆ base z, R.card = min (q z % N z) (N z) :=
    fun z => Finset.exists_subset_card_eq (min_le_right _ _)
  choose R hRsub hRcard using exR
  let vals : Finset (Fin n) → Finset (Fin n) → ℕ := fun z y =>
    q z / N z + (if y ∈ R z then 1 else 0)
  have zb : ∀ z, nm color z = z → z ∈ base z := by
    intro z hz
    simp only [base, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hz, hT z⟩
  have exp : ∀ z, ∃ y, nm color z = z → y ∈ base z ∧ (plus z → y ∉ R z) ∧
      (minus z → 1 ≤ vals z y ∧ ∀ y', vals z y' ≤ vals z y) := by
    intro z
    by_cases hz : nm color z = z
    swap
    · exact ⟨z, fun h => absurd h hz⟩
    have Npos : 0 < N z := Finset.card_pos.2 ⟨z, zb z hz⟩
    have Rc : (R z).card = q z % N z := by
      rw [hRcard, min_eq_left (Nat.mod_lt _ Npos).le]
    by_cases hp : plus z
    · have : (R z).card < (base z).card := by rw [Rc]; exact Nat.mod_lt _ Npos
      obtain ⟨y, hy, hyR⟩ := Finset.exists_mem_notMem_of_card_lt_card this
      refine ⟨y, fun _ => ⟨hy, fun _ => hyR, fun hm => absurd hp hm.2.1⟩⟩
    rcases (R z).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · refine ⟨z, fun _ => ⟨zb z hz, fun h => absurd h hp, fun hm => ?_⟩⟩
      have q1 : 1 ≤ q z := by simp only [q, if_pos hm]; exact Nat.le_add_left 1 _
      have r0 : q z % N z = 0 := by rw [← Rc, he]; rfl
      have d := Nat.div_add_mod (q z) (N z)
      rw [r0, Nat.add_zero] at d
      refine ⟨?_, fun y' => by simp [vals, he]⟩
      have : q z / N z ≠ 0 := by
        intro h0; rw [h0, Nat.mul_zero] at d; omega
      exact le_trans (Nat.one_le_iff_ne_zero.2 this) (Nat.le_add_right _ _)
    · refine ⟨y, fun _ => ⟨hRsub z hy, fun h => absurd h hp, fun _ => ?_⟩⟩
      refine ⟨by simp [vals, hy], fun y' => ?_⟩
      simp only [vals, if_pos hy]
      split_ifs <;> omega
  choose p hp using exp
  let w : Finset (Fin n) → ℕ := fun x =>
    vals (nm color x) (strip color (T (nm color x)) x) +
      (if plus (nm color x) ∧ x = p (nm color x) then 1 else 0) -
      (if minus (nm color x) ∧ x = p (nm color x) then 1 else 0)
  have nz : ∀ x : Finset (Fin n), nm color (nm color x) = nm color x := nm_nm color
  have stripb : ∀ x, strip color (T (nm color x)) x ∈ base (nm color x) := by
    intro x
    have d := decomp color (T (nm color x)) (nm color x) x (hT _) rfl
    simp only [base, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun j hj => strip_disj _ _ _ _ hj⟩
    conv_rhs => rw [← d]
    rw [nm_U]
    exact fun j hj => strip_disj _ _ _ _ (Finset.mem_filter.1 hj).1
  have stripid : ∀ z y, y ∈ base z → strip color (T z) y = y := by
    intro z y hy
    simp only [base, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    apply Finset.filter_true_of_mem
    intro i hi h
    exact (disj_cp _ _ _).1 (hy.2 _ h) i hi rfl
  have pfacts : ∀ z, nm color z = z → nm color (p z) = z ∧ strip color (T z) (p z) = p z := by
    intro z hz
    have h := (hp z hz).1
    refine ⟨?_, stripid z _ h⟩
    simp only [base, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.1
  have zeroM : ∀ z, M z = 0 → q z = 0 ∧ ¬ plus z ∧ ¬ minus z := by
    intro z h
    have a : ¬ minus z := fun hm => hm.2.2 (by rw [h, Nat.zero_mod])
    have b : ¬ plus z := by
      intro hm
      have : M z % Qt z = 1 := hm
      rw [h, Nat.zero_mod] at this
      exact absurd this (by omega)
    exact ⟨by simp only [q, if_neg a, h, Nat.zero_div], b, a⟩
  refine ⟨w, p, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : nm color z = z
    swap
    · rw [hM z hz]
      apply Finset.sum_eq_zero
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact absurd (hx ▸ nm_nm color x) hz
    have Npos : 0 < N z := Finset.card_pos.2 ⟨z, zb z hz⟩
    set F := Finset.univ.filter (fun x => nm color x = z) with hF
    set h : Finset (Fin n) → ℕ := fun x => vals z (strip color (T z) x) with hh
    have sumh : F.sum h = Qt z * q z := by
      have hal := halve color hne z h (T z) (hT z) (fun j hj u _ _ => by
        simp only [h]; rw [strip_up color (T z) u j hj])
      refine hal.trans ?_
      congr 1
      have : (base z).sum h = q z := by
        have e : ∀ y ∈ base z, h y = q z / N z + if y ∈ R z then 1 else 0 := by
          intro y hy
          simp only [h, vals, stripid z y hy]
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hRsub z),
          Nat.cast_id, hRcard, min_eq_left (Nat.mod_lt _ Npos).le]
        exact Nat.div_add_mod _ _
      refine Eq.trans ?_ this
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext y
      simp only [base, Finset.mem_filter, Finset.mem_univ, true_and]
    have pF : p z ∈ F := by
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]; exact (pfacts z hz).1
    have eqw : ∀ x ∈ F, w x + (if x = p z then (if minus z then 1 else 0) else 0) =
        h x + (if x = p z then (if plus z then 1 else 0) else 0) := by
      intro x hx
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [w, h, hx]
      by_cases e : x = p z
      · have big : minus z → 1 ≤ vals z (strip color (T z) x) := by
          intro hm
          rw [e, (pfacts z hz).2]
          exact ((hp z hz).2.2 hm).1
        by_cases a : plus z
        · have b : ¬ minus z := fun hm => hm.2.1 a
          simp only [if_pos e, if_pos (And.intro a e), if_neg (fun k : minus z ∧ x = p z => b k.1),
            if_pos a, if_neg b]
          omega
        · by_cases b : minus z
          · have := big b
            simp only [if_pos e, if_neg (fun k : plus z ∧ x = p z => a k.1), if_pos (And.intro b e),
              if_neg a, if_pos b]
            omega
          · simp only [if_neg (fun k : plus z ∧ x = p z => a k.1),
              if_neg (fun k : minus z ∧ x = p z => b k.1), if_neg a, if_neg b, ite_self]
            omega
      · simp only [if_neg e, if_neg (fun k : plus z ∧ x = p z => e k.2),
          if_neg (fun k : minus z ∧ x = p z => e k.2)]
        omega
    have tot := Finset.sum_congr rfl eqw
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' F, Finset.sum_ite_eq' F,
      if_pos pF, if_pos pF, sumh] at tot
    have eta : (∑ x ∈ F, w x) = F.sum w := rfl
    rw [eta] at tot
    have dm := Nat.div_add_mod (M z) (Qt z)
    have res : M z % Qt z = 0 ∨ plus z ∨ minus z := by
      by_cases a : M z % Qt z = 0
      · exact Or.inl a
      by_cases b : M z % Qt z = 1
      · exact Or.inr (Or.inl b)
      rcases h3 z hz (fun d => a (Nat.mod_eq_zero_of_dvd d)) with k | k
      · exact absurd k b
      · exact Or.inr (Or.inr ⟨k, b, a⟩)
    rcases res with r | a | b
    · have a : ¬ plus z := fun k => by
        have : M z % Qt z = 1 := k
        omega
      have b : ¬ minus z := fun k => k.2.2 r
      simp only [q, if_neg a, if_neg b, Nat.add_zero] at tot
      omega
    · have b : ¬ minus z := fun hm => hm.2.1 a
      simp only [q, if_pos a, if_neg b, Nat.add_zero] at tot
      have : M z % Qt z = 1 := a
      omega
    · have a : ¬ plus z := fun k => b.2.1 k
      simp only [q, if_neg a, if_pos b, Nat.add_zero] at tot
      rw [Nat.mul_add, Nat.mul_one] at tot
      have := b.1
      omega
  · intro u u' e
    simp only [w, ← e]
    set z := nm color u with hz
    have zz : nm color z = z := nz u
    have P := hp z zz
    have v1 : ∀ y y', vals z y ≤ vals z y' + 1 := by
      intro y y'; simp only [vals]; split_ifs <;> omega
    by_cases a : plus z
    · have b : ¬ minus z := fun hm => hm.2.1 a
      simp only [if_neg (fun k : minus z ∧ u = p z => b k.1),
        if_neg (fun k : minus z ∧ u' = p z => b k.1), Nat.sub_zero]
      have low : ∀ y, vals z (p z) ≤ vals z y := by
        intro y; simp only [vals, if_neg (P.2.1 a)]; omega
      have s := (pfacts z zz).2
      by_cases k : u = p z
      · rw [if_pos (And.intro a k), k, s]
        have := low (strip color (T z) u')
        omega
      · rw [if_neg (fun h : plus z ∧ u = p z => k h.2)]
        have := v1 (strip color (T z) u) (strip color (T z) u')
        omega
    · simp only [if_neg (fun k : plus z ∧ u = p z => a k.1),
        if_neg (fun k : plus z ∧ u' = p z => a k.1), Nat.add_zero]
      by_cases b : minus z
      · have high := (P.2.2 b).2
        have s := (pfacts z zz).2
        by_cases k : u' = p z
        · rw [if_pos (And.intro b k), k, s]
          have := high (strip color (T z) u)
          omega
        · rw [if_neg (fun h : minus z ∧ u' = p z => k h.2)]
          have := v1 (strip color (T z) u) (strip color (T z) u')
          omega
      · simp only [if_neg (fun k : minus z ∧ u = p z => b k.1),
          if_neg (fun k : minus z ∧ u' = p z => b k.1), Nat.sub_zero]
        exact v1 _ _
  · intro u h
    obtain ⟨q0, a, b⟩ := zeroM _ h
    have R0 : R (nm color u) = ∅ := by
      apply Finset.card_eq_zero.1
      rw [hRcard, q0, Nat.zero_mod, Nat.zero_min]
    simp only [w, vals, q0, R0, Nat.zero_div, Finset.notMem_empty, if_false,
      if_neg (fun k : plus (nm color u) ∧ u = p (nm color u) => a k.1), Nat.add_zero, Nat.zero_sub]
  · intro u j hj hd hv
    have e : nm color (u ∪ cp color j) = nm color u := nm_union color u j hd
    simp only [w, e, strip_up color _ u j hj] at hv
    set z := nm color u with hz
    have zz : nm color z = z := nz u
    have notp : u ∪ cp color j ≠ p z := by
      intro k
      have h := (hp z zz).1
      simp only [base, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨a, ha⟩ := hne j
      have : a ∈ p z := k ▸ Finset.mem_union_right u ha
      exact Finset.disjoint_left.1 (h.2 j hj) this ha
    simp only [if_neg (fun k : plus z ∧ u ∪ cp color j = p z => notp k.2),
      if_neg (fun k : minus z ∧ u ∪ cp color j = p z => notp k.2), Nat.add_zero, Nat.sub_zero] at hv
    have up1 : u = p z := by
      by_contra k
      apply hv
      simp only [if_neg (fun h : plus z ∧ u = p z => k h.2),
        if_neg (fun h : minus z ∧ u = p z => k h.2), Nat.add_zero, Nat.sub_zero]
    refine ⟨fun d => ?_, up1⟩
    have r := Nat.mod_eq_zero_of_dvd d
    have a : ¬ plus z := fun k => by
      have : M z % Qt z = 1 := k
      have : M z % Qt z = 0 := r
      omega
    have b : ¬ minus z := fun k => k.2.2 r
    apply hv
    simp only [if_neg (fun k : plus z ∧ u = p z => a k.1),
      if_neg (fun k : minus z ∧ u = p z => b k.1), Nat.add_zero, Nat.sub_zero]

end Core

end PEqualNP.Outside.L_meta_54354

open Classical in
theorem PEqualNP.Outside.L_meta_54354 : (∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
  let delta := fun (f : W → Bool) (j : Fin c) =>
    ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)
  let canonMass := fun (w : W → Nat) (z : W) =>
    (Finset.univ.filter (fun x : W => norm x = z)).sum w
  let comparable := fun (f g : W → Bool) =>
    f ∈ need ∧ (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) ∧ delta f = delta g
  let dist := fun (M : W → Nat) (f g : W → Bool) =>
    (Finset.univ.filter (fun z : W => f z ≠ g z)).sum M
  let low := fun j : Fin c => Finset.univ.filter (fun x : W => Disjoint x (comp j))
  let neutral := fun (M : W → Nat) (j : Fin c) => (low j).sum M
  ∀ (M : W → Nat) (D : Nat), (∀ z, norm z ≠ z → M z = 0) →
    let J := Finset.univ.filter (fun j : Fin c => neutral M j ≤ 2*D+1)
    let orbit := fun z : W => 2^((J.filter (fun j => Disjoint z (comp j))).card)
    let exc := Finset.univ.filter (fun z : W => norm z = z ∧ ¬ orbit z ∣ M z)
    (∀ j, 2*D+1 < neutral M j →
      ((low j).filter (fun x => 0 < M (norm x))).card ≤ neutral M j-2*D) →
    ((∃ w : W → Nat, canonMass w = M ∧ valid D w) ↔
      (∀ j, 2*D ≤ neutral M j) ∧
      (∀ f g, comparable f g → D ≤ dist M f g) ∧
      (∀ z ∈ exc, M z % orbit z = 1 ∨ M z % orbit z + 1 = orbit z) ∧
      ∀ j ∈ J, (exc.filter (fun z => Disjoint z (comp j))).card = neutral M j-2*D)) := by

  intro n c E color sorted onto part W bit neg same raw need keeps valid comp norm delta
    canonMass comparable dist low neutral M D hM J orbit exc hslack
  have hne : ∀ j, (L_meta_54354.cp color j).Nonempty := by
    intro j; obtain ⟨i, hi⟩ := onto j; exact ⟨i, (L_meta_54354.mem_cp _ _ _).2 hi⟩
  have valEq (i : Fin n) (x : W) (d : Decidable (i∈x)) : @decide _ d = bit i x := by
    dsimp only [bit]; congr 1
  have valN (i : Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.neg i) = neg i := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.neg, neg]
    simp only [valEq]
  have valZ (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.zz e) =
      (fun x => neg e.1 x && neg e.2 x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.zz, neg]
    simp only [valEq]
  have valO (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.oz e) =
      (fun x => bit e.1 x && neg e.2 x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.oz, neg]
    simp only [valEq]
  have valT (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.zo e) =
      (fun x => neg e.1 x && bit e.2 x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.zo, neg]
    simp only [valEq]
  have valP (i : Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.pos i) = bit i := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.pos]
    simp only [valEq]
  have valQ (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.eqBit e) =
      same e := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.eqBit, same]
    simp only [valEq]
    cases bit e.1 x <;> cases bit e.2 x <;> simp
  have valX (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.xorBit e) =
      (fun x => !(same e x)) := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.xorBit, same]
    simp only [valEq]
    cases bit e.1 x <;> cases bit e.2 x <;> simp
  have reqEq : GraphSampleDistance.req E = need := by
    ext f
    simp only [GraphSampleDistance.req, GraphInversionSeeds.target, Finset.image_union,
      Finset.image_image, Function.comp_def, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, need, valN, valZ, valO, valT]
  have rawEq : (GraphInversionSeeds.raw E).image GraphSampleDistance.asWord = raw := by
    ext f
    simp only [GraphInversionSeeds.raw, Finset.image_union, Finset.image_insert,
      Finset.image_singleton, Finset.image_image, Function.comp_def, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, raw, valP, valQ, valX]
    rfl
  have sameEq (e : Fin n × Fin n) : same e = GraphSeedSamples.same e := by
    funext x; by_cases h : e.1 ∈ x <;> by_cases k : e.2 ∈ x <;>
      simp [same, bit, GraphSeedSamples.same, h, k]
  have negEq (i : Fin n) : neg i = GraphSeedSamples.inv i := by
    funext x; by_cases h : i ∈ x <;> simp [neg, bit, GraphSeedSamples.inv, h]
  have bitEq (i : Fin n) (x : W) : bit i x = GraphSeedSamples.bit i x := by
    dsimp only [bit, GraphSeedSamples.bit]; congr 1
  have keepEq (A : Finset W) : keeps A ↔ GraphSampleDistance.keeps A E color := by
    unfold keeps GraphSampleDistance.keeps
    apply forall_congr'; intro S
    apply forall_congr'; intro p
    dsimp only
    generalize hl : Finset.toList _ = actual
    have eq : actual = GraphSampleDistance.wire E S := by
      rw [← hl]
      congr 1
      ext f
      simp only [raw, GraphSeedSamples.bank, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and,
        funext (fun i => funext (bitEq i)), funext negEq, funext sameEq, GraphSeedSamples.cross]
      rfl
    rw [eq]
    simp only [GraphSampleDistance.fitsAt, reqEq, GraphSeedSamples.cover]
    rfl
  have injW : Function.Injective (GraphSampleDistance.asWord (n := n)) := by
    intro f g h
    funext x
    have := congrFun h (Finset.univ.filter (fun i => x i = true))
    have hx : (fun i => decide (i ∈ Finset.univ.filter (fun i => x i = true))) = x := by
      funext i; simp
    simpa only [GraphSampleDistance.asWord, hx] using this
  have hcomp : ∀ j, comp j = L_meta_54354.cp color j := by
    intro j; ext i; simp [comp, L_meta_54354.cp]
  have hnorm : ∀ x, norm x = L_meta_54354.nm color x := by
    intro x; ext i; simp [norm, L_meta_54354.nm, hcomp]
  have blockEq (j : Fin c) : GraphSeedSamples.block color j = L_meta_54354.cp color j := by
    ext i; simp [GraphSeedSamples.block, L_meta_54354.cp]
  let lw : Fin c → Finset (Finset (Fin n)) := fun j =>
    Finset.univ.filter (fun x => Disjoint x (L_meta_54354.cp color j))
  have mlw : ∀ j u, u ∈ lw j ↔ Disjoint u (L_meta_54354.cp color j) := by
    intro j u; simp [lw]
  have hlow : ∀ j, low j = lw j := by
    intro j; ext x; simp [low, lw, hcomp]
  let Ne : Fin c → ℕ := fun j => (lw j).sum M
  have hNe : ∀ j, neutral M j = Ne j := by
    intro j; exact Finset.sum_congr (hlow j) (fun _ _ => rfl)
  let T : Finset (Fin n) → Finset (Fin c) := fun z =>
    J.filter (fun j => Disjoint z (L_meta_54354.cp color j))
  have hJ : ∀ j, j ∈ J ↔ Ne j ≤ 2*D+1 := by
    intro j; rw [← hNe]; simp [J]
  have mT : ∀ z j, j ∈ T z ↔ j ∈ J ∧ Disjoint z (L_meta_54354.cp color j) := by
    intro z j; simp [T]
  have horb : ∀ z, orbit z = 2 ^ (T z).card := by
    intro z
    show 2 ^ _ = 2 ^ _
    congr 2
    ext j; simp [T, hcomp]
  have mexc : ∀ z, z ∈ exc ↔ L_meta_54354.nm color z = z ∧ ¬ 2 ^ (T z).card ∣ M z := by
    intro z; rw [← horb, ← hnorm]; simp [exc]
  let A : Fin c → Finset (Finset (Fin n)) := fun j =>
    Finset.univ.filter (fun z => (L_meta_54354.nm color z = z ∧ ¬ 2 ^ (T z).card ∣ M z) ∧
      Disjoint z (L_meta_54354.cp color j))
  have hA : ∀ j, (exc.filter (fun z => Disjoint z (comp j))).card = (A j).card := by
    intro j; congr 1; ext z
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, mexc, hcomp]
  have hM' : ∀ z, L_meta_54354.nm color z ≠ z → M z = 0 := by
    intro z h; apply hM; rwa [hnorm]
  have hcm : ∀ (w : W → ℕ) z, canonMass w z =
      (Finset.univ.filter (fun x => L_meta_54354.nm color x = z)).sum w := by
    intro w z
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x; simp [hnorm]
  have hdist : ∀ f g : W → Bool, dist M f g =
      (Finset.univ.filter (fun z : Finset (Fin n) => f z ≠ g z)).sum M := by
    intro f g
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x; simp
  have VAL : ∀ (D : ℕ) (w : W → ℕ), 0 < D → (valid D w ↔
      (∀ j, D ≤ (lw j).sum (fun u => min (w u) (w (u ∪ L_meta_54354.cp color j)))) ∧
      (∀ f ∈ need, ∀ g ∈ need, f ≠ g → D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w) ∧
      (∀ f ∈ need, ∀ g ∈ raw, D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w)) := by
    intro D w hD
    have h1 : valid D w ↔ ∀ lost : W → ℕ, (∑ x, lost x) < D →
        GraphSampleDistance.keeps (Finset.univ.filter (fun x => lost x < w x)) E color := by
      apply forall_congr'; intro lost
      refine imp_congr (Iff.of_eq (by congr 1)) ?_
      rw [keepEq]
      exact Iff.of_eq (by congr 1; ext x; simp)
    rw [h1, L_meta_54354.valCrit E color onto sorted part w D hD]
    have mg : ∀ f g, GraphSampleDistance.margin Finset.univ w f g =
        (Finset.univ.filter (fun x => GraphSampleDistance.asWord f x ≠
          GraphSampleDistance.asWord g x)).sum w := by
      intro f g; unfold GraphSampleDistance.margin
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp
    refine and_congr ?_ (and_congr ?_ ?_)
    · apply forall_congr'; intro j
      rw [blockEq]
    · rw [← reqEq]
      constructor
      · intro h f' hf' g' hg' ne
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hf'
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
        have := h f hf g hg (fun e => ne (e ▸ rfl))
        rw [mg] at this; convert this using 3
      · intro h f hf g hg ne
        rw [mg]
        have := h _ (Finset.mem_image_of_mem GraphSampleDistance.asWord hf)
          _ (Finset.mem_image_of_mem GraphSampleDistance.asWord hg) (fun e => ne (injW e))
        convert this using 3
    · rw [← reqEq, ← rawEq]
      constructor
      · intro h f' hf' g' hg'
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hf'
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
        have := h f hf g hg
        rw [mg] at this; convert this using 3
      · intro h f hf g hg
        rw [mg]
        have := h _ (Finset.mem_image_of_mem GraphSampleDistance.asWord hf)
          _ (Finset.mem_image_of_mem GraphSampleDistance.asWord hg)
        convert this using 3
  have edgeColor : ∀ e ∈ E, color e.1 = color e.2 := by
    intro e he
    have := (part (Finset.univ.filter (fun i => color i = color e.1))).2
      (fun i j h => by simp [h]) e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_iff] at this
    exact this.symm
  have bitD : ∀ (i : Fin n) (x : Finset (Fin n)), bit i x = decide (i ∈ x) := by
    intro i x; exact (valEq i x _).symm
  have locN : ∀ f ∈ need, L_meta_54354.Loc color f := by
    intro f hf
    rw [← reqEq] at hf
    simp only [GraphSampleDistance.req, GraphInversionSeeds.target, Finset.image_union,
      Finset.image_image, Function.comp_def, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, valN, valZ, valO, valT] at hf
    rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact Or.inr ⟨i, i, fun p _ => !p, rfl, fun x => by simp only [neg, bitD]⟩
    · exact Or.inr ⟨e.1, e.2, fun p q => !p && !q, edgeColor e he, fun x => by simp only [neg, bitD]⟩
    · exact Or.inr ⟨e.1, e.2, fun p q => p && !q, edgeColor e he, fun x => by simp only [neg, bitD]⟩
    · exact Or.inr ⟨e.1, e.2, fun p q => !p && q, edgeColor e he, fun x => by simp only [neg, bitD]⟩
  have locR : ∀ g ∈ raw, L_meta_54354.Loc color g := by
    intro g hg
    simp only [raw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hg
    rcases hg with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact Or.inl ⟨false, fun x => rfl⟩
    · exact Or.inl ⟨true, fun x => rfl⟩
    · exact Or.inr ⟨i, i, fun p _ => p, rfl, fun x => by simp only [bitD]⟩
    · refine Or.inr ⟨e.1, e.2, fun p q => p == q, edgeColor e he, fun x => ?_⟩
      simp only [same, bitD]
      generalize decide (e.1 ∈ x) = p
      generalize decide (e.2 ∈ x) = q
      cases p <;> cases q <;> simp
    · refine Or.inr ⟨e.1, e.2, fun p q => !(p == q), edgeColor e he, fun x => ?_⟩
      simp only [same, bitD]
      generalize decide (e.1 ∈ x) = p
      generalize decide (e.2 ∈ x) = q
      cases p <;> cases q <;> simp
  have pairK : ∀ w : W → ℕ, (∀ z, canonMass w z = M z) → ∀ j,
      (lw j).sum (fun u => w u + w (u ∪ L_meta_54354.cp color j)) = Ne j := by
    intro w hw j
    have e1 := L_meta_54354.pair_sum color j (hne j) w
    have e2 := L_meta_54354.fiber_sum color
      (fun z => Disjoint z (L_meta_54354.cp color j)) w
    have e3 : Ne j = (Finset.univ.filter (fun z => Disjoint z (L_meta_54354.cp color j))).sum
        (fun z => (Finset.univ.filter (fun x => L_meta_54354.nm color x = z)).sum w) := by
      refine Finset.sum_congr ?_ (fun z _ => ?_)
      · ext x; simp [lw]
      · rw [← hcm, hw]
    rw [e3]
    refine Eq.trans ?_ (e1.symm.trans (Eq.trans ?_ (e2.trans ?_)))
    · exact Finset.sum_congr (by ext x; simp [lw]) (fun _ _ => rfl)
    · exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
    · exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
  have margK : ∀ w : W → ℕ, (∀ z, canonMass w z = M z) → ∀ f g,
      L_meta_54354.Loc color f → L_meta_54354.Loc color g → delta f = delta g →
      (Finset.univ.filter (fun x => f x ≠ g x)).sum w = dist M f g := by
    intro w hw f g hf hg hd
    have e2 := L_meta_54354.fiber_sum color (fun z => f z ≠ g z) w
    rw [hdist]
    have a : (Finset.univ.filter (fun x => f x ≠ g x)).sum w =
        (Finset.univ.filter (fun x => f (L_meta_54354.nm color x) ≠
          g (L_meta_54354.nm color x))).sum w := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine L_meta_54354.loc_norm color hne f g hf hg (fun j => ?_) x
      have := congrFun hd j
      simp only [delta, hcomp] at this
      exact this
    rw [a]
    refine Eq.trans (Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)) (e2.trans ?_)
    refine Finset.sum_congr (by ext x; simp) (fun z _ => ?_)
    rw [← hw z, hcm]
  have pairDis : ∀ f g, L_meta_54354.Loc color f → L_meta_54354.Loc color g → ∀ j,
      delta f j ≠ delta g j → ∀ u, Disjoint u (L_meta_54354.cp color j) →
        f u ≠ g u ∨ f (u ∪ L_meta_54354.cp color j) ≠ g (u ∪ L_meta_54354.cp color j) := by
    intro f g hf hg j hj u hu
    have s1 := L_meta_54354.loc_step color f hf u j hu
    have s2 := L_meta_54354.loc_step color g hg u j hu
    by_contra hc
    push Not at hc
    apply hj
    simp only [delta, hcomp]
    rw [← s1, ← s2, hc.1, hc.2]
  have dis : ∀ w : W → ℕ, ∀ f g, L_meta_54354.Loc color f → L_meta_54354.Loc color g → ∀ j,
      delta f j ≠ delta g j →
      (lw j).sum (fun u => min (w u) (w (u ∪ L_meta_54354.cp color j))) ≤
        (Finset.univ.filter (fun x => f x ≠ g x)).sum w := by
    intro w f g hf hg j hj
    have e1 := L_meta_54354.pair_sum color j (hne j) (fun x => if f x ≠ g x then w x else 0)
    calc (lw j).sum (fun u => min (w u) (w (u ∪ L_meta_54354.cp color j)))
        ≤ (lw j).sum (fun u => (if f u ≠ g u then w u else 0) +
            (if f (u ∪ L_meta_54354.cp color j) ≠ g (u ∪ L_meta_54354.cp color j)
              then w (u ∪ L_meta_54354.cp color j) else 0)) := by
          apply Finset.sum_le_sum
          intro u hu
          rcases pairDis f g hf hg j hj u ((mlw _ _).1 hu) with h | h
          · rw [if_pos h]; exact (min_le_left _ _).trans (Nat.le_add_right _ _)
          · rw [if_pos h]; exact (min_le_right _ _).trans (Nat.le_add_left _ _)
      _ = (Finset.univ.filter (fun x => Disjoint (L_meta_54354.nm color x)
            (L_meta_54354.cp color j))).sum (fun x => if f x ≠ g x then w x else 0) := by
          refine Eq.trans ?_ (e1.symm.trans (Finset.sum_congr (by ext x; simp)
            (fun _ _ => by split_ifs <;> rfl)))
          refine Finset.sum_congr (by ext x; simp [lw]) (fun _ _ => by split_ifs <;> rfl)
      _ ≤ Finset.univ.sum (fun x => if f x ≠ g x then w x else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _)
      _ = _ := (Finset.sum_filter _ _).symm
  have split2 : ∀ (w : Finset (Fin n) → ℕ) (j : Fin c),
      (lw j).sum (fun u => (w u - w (u ∪ L_meta_54354.cp color j)) +
          (w (u ∪ L_meta_54354.cp color j) - w u)) +
        2 * (lw j).sum (fun u => min (w u) (w (u ∪ L_meta_54354.cp color j))) =
      (lw j).sum (fun u => w u + w (u ∪ L_meta_54354.cp color j)) := by
    intro w j
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    omega
  simp only [hNe, hlow, hA, horb] at hslack ⊢
  constructor
  · rintro ⟨w, hwM, hv⟩
    have hw : ∀ z, canonMass w z = M z := fun z => congrFun hwM z
    rcases Nat.eq_zero_or_pos D with hD0 | hDpos
    · have le1 : ∀ z j, j ∈ T z → M z ≤ 1 := by
        intro z j hj
        obtain ⟨h1, h2⟩ := (mT z j).1 hj
        have a : M z ≤ Ne j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ((mlw _ _).2 h2)
        have := (hJ j).1 h1
        omega
      have two : ∀ z j, j ∈ T z → 2 ≤ 2 ^ (T z).card := by
        intro z j hj
        have : 0 < (T z).card := Finset.card_pos.2 ⟨j, hj⟩
        calc 2 = 2 ^ 1 := rfl
          _ ≤ _ := Nat.pow_le_pow_right (by omega) this
      refine ⟨fun j => by omega, fun f g _ => by omega, ?_, ?_⟩
      · intro z hz
        obtain ⟨_, hnd⟩ := (mexc z).1 hz
        rcases (T z).eq_empty_or_nonempty with he | ⟨j, hj⟩
        · exact absurd (by rw [he]; simp) hnd
        have a := le1 z j hj
        have b := two z j hj
        have M0 : M z ≠ 0 := fun h => hnd (by rw [h]; exact dvd_zero _)
        have M1 : M z = 1 := by omega
        left
        rw [M1]
        exact Nat.mod_eq_of_lt (by omega)
      · intro j hj
        have N1 := (hJ j).1 hj
        have e : A j = (lw j).filter (fun z => M z = 1) := by
          ext z
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, mlw]
          constructor
          · rintro ⟨⟨_, hnd⟩, hd⟩
            have jT : j ∈ T z := (mT z j).2 ⟨hj, hd⟩
            have a := le1 z j jT
            have M0 : M z ≠ 0 := fun h => hnd (by rw [h]; exact dvd_zero _)
            exact ⟨hd, by omega⟩
          · rintro ⟨hd, h1⟩
            have jT : j ∈ T z := (mT z j).2 ⟨hj, hd⟩
            refine ⟨⟨?_, fun h => ?_⟩, hd⟩
            · by_contra k
              have := hM' z k
              omega
            · rw [h1] at h
              have := Nat.le_of_dvd Nat.one_pos h
              have := two z j jT
              omega
        have s : (lw j).sum M = ((lw j).filter (fun z => M z = 1)).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro z hz
          have := le1 z j ((mT z j).2 ⟨hj, (mlw _ _).1 hz⟩)
          split_ifs <;> omega
        refine Eq.trans (show _ = (A j).card by convert hA j) ?_
        rw [e, ← s, hD0]
        rfl
    · obtain ⟨h1, h2, h3⟩ := (VAL D w hDpos).1 hv
      have pk := pairK w hw
      have N2 : ∀ j, 2 * D ≤ Ne j := by
        intro j
        have a := split2 w j
        rw [pk j] at a
        have := h1 j
        omega
      have dsum : ∀ j ∈ J, (lw j).sum (fun u => (w u - w (u ∪ L_meta_54354.cp color j)) +
          (w (u ∪ L_meta_54354.cp color j) - w u)) = Ne j - 2 * D ∧ Ne j - 2 * D ≤ 1 := by
        intro j hj
        have a := split2 w j
        rw [pk j] at a
        have := h1 j
        have := (hJ j).1 hj
        omega
      have H2 : ∀ j ∈ J, ∀ u, Disjoint u (L_meta_54354.cp color j) →
          w (u ∪ L_meta_54354.cp color j) ≤ w u + 1 ∧
            w u ≤ w (u ∪ L_meta_54354.cp color j) + 1 := by
        intro j hj u hu
        obtain ⟨a, b⟩ := dsum j hj
        have s := Finset.single_le_sum (f := fun u => (w u - w (u ∪ L_meta_54354.cp color j)) +
          (w (u ∪ L_meta_54354.cp color j) - w u)) (fun _ _ => Nat.zero_le _) ((mlw j u).2 hu)
        have s2 := le_trans (le_trans s (le_of_eq a)) b
        beta_reduce at s2
        omega
      have H1 : ∀ j ∈ J, ∀ u u', Disjoint u (L_meta_54354.cp color j) →
          Disjoint u' (L_meta_54354.cp color j) →
          w u ≠ w (u ∪ L_meta_54354.cp color j) → w u' ≠ w (u' ∪ L_meta_54354.cp color j) →
          u = u' := by
        intro j hj u u' hu hu' d d'
        by_contra k
        obtain ⟨a, b⟩ := dsum j hj
        have s : ∑ x ∈ ({u, u'} : Finset (Finset (Fin n))),
            ((w x - w (x ∪ L_meta_54354.cp color j)) + (w (x ∪ L_meta_54354.cp color j) - w x)) ≤
            (lw j).sum (fun u => (w u - w (u ∪ L_meta_54354.cp color j)) +
              (w (u ∪ L_meta_54354.cp color j) - w u)) := by
          apply Finset.sum_le_sum_of_subset
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact (mlw _ _).2 hu
          · rw [Finset.mem_singleton.1 hx]; exact (mlw _ _).2 hu'
        rw [Finset.sum_pair k] at s
        omega
      have fib : ∀ z, (Finset.univ.filter (fun x => L_meta_54354.nm color x = z)).sum w = M z :=
        fun z => by rw [← hcm, hw]
      have tg : ∀ z u0 j0, j0 ∈ T z → L_meta_54354.nm color u0 = z →
          Disjoint u0 (L_meta_54354.cp color j0) → w u0 ≠ w (u0 ∪ L_meta_54354.cp color j0) →
          ((M z % 2 ^ (T z).card = 1 ∨ M z % 2 ^ (T z).card + 1 = 2 ^ (T z).card) ∧
            ¬ 2 ^ (T z).card ∣ M z) ∧
          ∀ i ∈ T z, ∃ u, L_meta_54354.nm color u = z ∧ Disjoint u (L_meta_54354.cp color i) ∧
            w u ≠ w (u ∪ L_meta_54354.cp color i) := by
        intro z u0 j0 hj0 hu0 hd0 hv0
        have t := L_meta_54354.tight color hne z w (T z) (fun j hj => ((mT z j).1 hj).2)
          (fun j hj => H1 j ((mT z j).1 hj).1) (fun j hj => H2 j ((mT z j).1 hj).1)
          u0 j0 hj0 hu0 hd0 hv0
        have f : ∀ s : Finset (Finset (Fin n)), (∀ x, x ∈ s ↔ L_meta_54354.nm color x = z) →
            s.sum w = M z := by
          intro s hs
          rw [← fib z]
          exact Finset.sum_congr (by ext x; simp [hs]) (fun _ _ => rfl)
        rw [f _ (fun x => by simp)] at t
        exact t
      have ex : ∀ z, ¬ 2 ^ (T z).card ∣ M z → ∃ u j, j ∈ T z ∧ L_meta_54354.nm color u = z ∧
          Disjoint u (L_meta_54354.cp color j) ∧ w u ≠ w (u ∪ L_meta_54354.cp color j) := by
        intro z hnd
        by_contra k
        push Not at k
        apply hnd
        have hal := L_meta_54354.halve color hne z w (T z) (fun j hj => ((mT z j).1 hj).2)
          (fun j hj u hu hd => (k u j hj hu hd).symm)
        have f : (Finset.univ.filter (fun x => L_meta_54354.nm color x = z)).sum w = M z := fib z
        rw [← f]
        refine ⟨_, Eq.trans (Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)) hal⟩
      refine ⟨N2, ?_, ?_, ?_⟩
      · rintro f g ⟨hf, hg', hd⟩
        have hlg : L_meta_54354.Loc color g := by
          rcases hg' with hg | ⟨hg, _⟩
          · exact locR g hg
          · exact locN g hg
        rw [← margK w hw f g (locN f hf) hlg hd]
        rcases hg' with hg | ⟨hg, hfg⟩
        · exact h3 f hf g hg
        · exact h2 f hf g hg hfg
      · intro z hz
        obtain ⟨_, hnd⟩ := (mexc z).1 hz
        obtain ⟨u, j, hj, hu, hd, hv'⟩ := ex z hnd
        exact (tg z u j hj hu hd hv').1.1
      · intro j hj
        set B := (lw j).filter (fun u => w u ≠ w (u ∪ L_meta_54354.cp color j)) with hB
        obtain ⟨a, b⟩ := dsum j hj
        have cB : B.card = Ne j - 2 * D := by
          rw [← a, hB, Finset.card_filter]
          apply Finset.sum_congr rfl
          intro u hu
          have := H2 j hj u ((mlw _ _).1 hu)
          split_ifs <;> omega
        have e : A j = B.image (L_meta_54354.nm color) := by
          ext z
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨⟨_, hnd⟩, hd⟩
            have jT : j ∈ T z := (mT z j).2 ⟨hj, hd⟩
            obtain ⟨u, i, hi, hu, hd', hv'⟩ := ex z hnd
            obtain ⟨u1, h1', h2', h3'⟩ := (tg z u i hi hu hd' hv').2 j jT
            exact ⟨u1, Finset.mem_filter.2 ⟨(mlw _ _).2 h2', h3'⟩, h1'⟩
          · rintro ⟨u, hu, rfl⟩
            obtain ⟨hl, hv'⟩ := Finset.mem_filter.1 hu
            have hd := (mlw _ _).1 hl
            have dz : Disjoint (L_meta_54354.nm color u) (L_meta_54354.cp color j) :=
              Finset.disjoint_of_subset_left (L_meta_54354.nm_sub _ _) hd
            have jT : j ∈ T (L_meta_54354.nm color u) := (mT _ j).2 ⟨hj, dz⟩
            exact ⟨⟨L_meta_54354.nm_nm _ _, (tg _ u j jT rfl hd hv').1.2⟩, dz⟩
        refine Eq.trans (show _ = (A j).card by convert hA j) ?_
        rw [e, Finset.card_image_of_injOn, cB]
        intro x hx y hy _
        exact Finset.card_le_one.1 (by omega : B.card ≤ 1) x hx y hy
  · rintro ⟨ha, hb, h3, h4⟩
    obtain ⟨w, p, canon, width, zero, vary⟩ := L_meta_54354.build2 color hne M T
      (fun z j hj => ((mT z j).1 hj).2) hM'
      (fun z hz hnd => h3 z ((mexc z).2 ⟨hz, hnd⟩))
    have hw : ∀ z, canonMass w z = M z := by
      intro z
      rw [hcm, ← canon z]
    refine ⟨w, funext hw, ?_⟩
    rcases Nat.eq_zero_or_pos D with hD0 | hDpos
    · intro lost hl; omega
    have pk := pairK w hw
    have one : ∀ j, D ≤ (lw j).sum (fun u => min (w u) (w (u ∪ L_meta_54354.cp color j))) := by
      intro j
      have a := split2 w j
      rw [pk j] at a
      have d1 : ∀ u ∈ lw j, (w u - w (u ∪ L_meta_54354.cp color j)) +
          (w (u ∪ L_meta_54354.cp color j) - w u) ≤ 1 := by
        intro u hu
        have e := L_meta_54354.nm_union color u j ((mlw _ _).1 hu)
        have := width u _ e.symm
        have := width _ u e
        omega
      have sb : ∀ B : Finset (Finset (Fin n)), (∀ u ∈ lw j,
            w u ≠ w (u ∪ L_meta_54354.cp color j) → u ∈ B) →
          (lw j).sum (fun u => (w u - w (u ∪ L_meta_54354.cp color j)) +
            (w (u ∪ L_meta_54354.cp color j) - w u)) ≤ B.card := by
        intro B hB
        calc _ ≤ (lw j).sum (fun u => if u ∈ B then 1 else 0) := by
              apply Finset.sum_le_sum
              intro u hu
              have := d1 u hu
              by_cases k : w u = w (u ∪ L_meta_54354.cp color j)
              · omega
              · rw [if_pos (hB u hu k)]; exact this
          _ ≤ B.card := by
              rw [Finset.sum_boole, Nat.cast_id]
              apply Finset.card_le_card
              intro u hu
              exact (Finset.mem_filter.1 hu).2
      have := ha j
      by_cases hj : j ∈ J
      · have s := sb ((A j).image p) (fun u hu k => by
          have hd := (mlw _ _).1 hu
          have dz : Disjoint (L_meta_54354.nm color u) (L_meta_54354.cp color j) :=
            Finset.disjoint_of_subset_left (L_meta_54354.nm_sub _ _) hd
          obtain ⟨v1, v2⟩ := vary u j ((mT _ j).2 ⟨hj, dz⟩) hd k
          refine Finset.mem_image.2 ⟨L_meta_54354.nm color u, ?_, v2.symm⟩
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨L_meta_54354.nm_nm _ _, v1⟩, dz⟩)
        have c1 := Finset.card_image_le (s := A j) (f := p)
        have c2 : (A j).card = Ne j - 2 * D := Eq.trans (by convert (hA j).symm) (h4 j hj)
        omega
      · have s := sb ((lw j).filter (fun x => 0 < M (norm x))) (fun u hu k => by
          refine Finset.mem_filter.2 ⟨hu, ?_⟩
          rw [hnorm]
          by_contra k0
          have z0 : M (L_meta_54354.nm color u) = 0 := by omega
          have e := L_meta_54354.nm_union color u j ((mlw _ _).1 hu)
          apply k
          rw [zero u z0, zero _ (by rw [e]; exact z0)])
        have big : 2 * D + 1 < Ne j := by
          have := (hJ j).not.1 hj
          omega
        have c2 := hslack j big
        have s' : (lw j).sum (fun u => (w u - w (u ∪ L_meta_54354.cp color j)) +
            (w (u ∪ L_meta_54354.cp color j) - w u)) ≤ Ne j - 2 * D := by
          refine le_trans s (le_trans (le_of_eq ?_) c2)
          congr 1
          ext x
          simp
        omega
    have gap : ∀ f g, L_meta_54354.Loc color f → L_meta_54354.Loc color g →
        (delta f = delta g → D ≤ dist M f g) →
        D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w := by
      intro f g hf hg hcmp
      by_cases hd : delta f = delta g
      · rw [margK w hw f g hf hg hd]; exact hcmp hd
      · obtain ⟨j, hj⟩ : ∃ j, delta f j ≠ delta g j := by
          by_contra h
          push Not at h
          exact hd (funext h)
        exact (one j).trans (dis w f g hf hg j hj)
    refine (VAL D w hDpos).2 ⟨one, ?_, ?_⟩
    · intro f hf g hg hfg
      exact gap f g (locN f hf) (locN g hg) (fun hd => hb f g ⟨hf, Or.inr ⟨hg, hfg⟩, hd⟩)
    · intro f hf g hg
      exact gap f g (locN f hf) (locR g hg) (fun hd => hb f g ⟨hf, Or.inl hg, hd⟩)
