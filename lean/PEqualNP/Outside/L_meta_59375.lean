import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_59375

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

variable {n c : ℕ} [inst : ∀ Q : Prop, Decidable Q]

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

end Core

end PEqualNP.Outside.L_meta_59375

namespace PEqualNP.Outside.L_meta_59375

def digit (m j : ℕ) : ℕ := m / (2^(j+1)) * 2^j + (m % (2^(j+1)) - 2^j)

theorem bit_iff (t r : ℕ) : t.testBit r = true ↔ 2^r ≤ t % 2^(r+1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, pow_succ,
    ← Nat.mod_mul_right_div_self]
  have hq : 0 < 2^r := pow_pos (by norm_num) r
  generalize 2^r = q at hq ⊢
  have hy : t % (q*2) < q*2 := Nat.mod_lt _ (by omega)
  generalize t % (q*2) = y at hy ⊢
  have h1 : 1 ≤ y / q ↔ 1 * q ≤ y := Nat.le_div_iff_mul_le hq
  have h2 : y / q < 2 := (Nat.div_lt_iff_lt_mul hq).2 (by linarith)
  generalize y / q = d at h1 h2 ⊢
  omega

theorem digit_succ (m r : ℕ) :
    digit (m+1) r = digit m r + if 2^r ≤ m % 2^(r+1) then 1 else 0 := by
  unfold digit
  have hq : 0 < 2^r := pow_pos (by norm_num) r
  have hQ : 2^(r+1) = 2 * 2^r := by rw [pow_succ]; ring
  rw [hQ]
  generalize 2^r = q at hq ⊢
  have hm := Nat.div_add_mod m (2*q)
  have hb : m % (2*q) < 2*q := Nat.mod_lt _ (by omega)
  generalize m / (2*q) = a at hm ⊢
  generalize m % (2*q) = b at hm hb ⊢
  subst hm
  rcases Nat.lt_or_ge (b+1) (2*q) with h | h
  · have e1 : (2*q*a + b + 1) / (2*q) = a := by
      rw [add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero]
    have e2 : (2*q*a + b + 1) % (2*q) = b+1 := by
      rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
    have e3 : (2*q*a + b) % (2*q) = b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rw [e1, e2]
    generalize a * q = A
    split_ifs <;> omega
  · have hb' : b + 1 = 2*q := by omega
    have e1 : (2*q*a + b + 1) / (2*q) = a + 1 := by
      rw [add_assoc, hb', ← Nat.mul_succ, Nat.mul_div_cancel_left _ (by omega)]
    have e2 : (2*q*a + b + 1) % (2*q) = 0 := by
      rw [add_assoc, hb', ← Nat.mul_succ, Nat.mul_mod_right]
    have e3 : (2*q*a + b) % (2*q) = b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rw [e1, e2, Nat.add_mul, one_mul]
    generalize a * q = A
    split_ifs <;> omega

theorem count_bits (m r : ℕ) :
    ((Finset.range m).filter (fun t => t.testBit r = true)).card = digit m r := by
  induction m with
  | zero => simp [digit]
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert, digit_succ, ← ih]
    by_cases h : m.testBit r = true
    · rw [if_pos h, if_pos ((bit_iff m r).1 h), Finset.card_insert_of_notMem]
      simp
    · rw [if_neg h, if_neg (fun h' => h ((bit_iff m r).2 h'))]
      simp

theorem abel (n : ℕ) : ∀ (l a : ℕ → ℝ), (∀ i j, i ≤ j → j < n → l j ≤ l i) → (∀ i < n, 0 ≤ l i) →
    (∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, a i) → 0 ≤ ∑ i ∈ Finset.range n, l i * a i := by
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro l a hl hl0 ha
    have key : ∑ i ∈ Finset.range (n+1), l i * a i =
        ∑ i ∈ Finset.range n, (l i - l n) * a i + l n * ∑ i ∈ Finset.range (n+1), a i := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [key]
    have h1 : 0 ≤ ∑ i ∈ Finset.range n, (l i - l n) * a i := by
      apply ih (fun i => l i - l n) a
      · intro i j hij hj
        have := hl i j hij (by omega)
        linarith
      · intro i hi
        have := hl i n hi.le (by omega)
        linarith
      · intro k hk; exact ha k (by omega)
    have h2 : 0 ≤ l n * ∑ i ∈ Finset.range (n+1), a i :=
      mul_nonneg (hl0 n (by omega)) (ha (n+1) le_rfl)
    linarith

end PEqualNP.Outside.L_meta_59375

namespace PEqualNP.Outside.L_meta_59375

theorem fsum {ι : Type} [Fintype ι] (f : (ι → ℝ) →L[ℝ] ℝ) (y : ι → ℝ) [DecidableEq ι] :
    f y = ∑ s, y s * f (Pi.single s 1) := by
  conv_lhs => rw [pi_eq_sum_univ' y]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [map_smul, smul_eq_mul]

theorem lp {α β : Type} [DecidableEq α] [Fintype β] [Nonempty β] (P : Finset α) (c : ℕ)
    (x : α → β → Fin c → ℕ) (tot : α → ℕ) (htot : ∀ z b, ∑ j, x z b j = tot z)
    (D N : ℕ)
    (dual : ∀ lam : Fin c → ℝ, (∀ j, 0 ≤ lam j) →
      ∃ b : β, (D:ℝ) * ∑ j, lam j ≤ ∑ z ∈ P, ∑ j, lam j * (x z b j : ℝ)) :
    ∃ (ι : Type) (_ : Fintype ι) (zi : ι → α) (bi : ι → β) (k : ι → ℕ),
      (∀ i, zi i ∈ P) ∧ (∀ z ∈ P, N ≤ ∑ i ∈ Finset.univ.filter (fun i => zi i = z), k i) ∧
      (∑ i, k i) ≤ N * P.card + (c - 1) ∧
      ∀ j, N * D ≤ ∑ i, k i * x (zi i) (bi i) j := by
  classical
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    obtain ⟨b⟩ := ‹Nonempty β›
    refine ⟨{z // z ∈ P}, inferInstance, fun i => i.1, fun _ => b, fun _ => N, fun i => i.2, ?_, ?_,
      fun j => j.elim0⟩
    · intro z hz
      have : (Finset.univ.filter (fun i : {z // z ∈ P} => i.1 = z)) = {⟨z, hz⟩} := by
        ext i; simp [Subtype.ext_iff]
      rw [this]; simp
    · simp [Finset.card_univ, Fintype.card_coe, mul_comm]
  rcases P.eq_empty_or_nonempty with hP | hP
  · obtain ⟨b, hb⟩ := dual (fun _ => 1) (fun _ => zero_le_one)
    simp only [hP, Finset.sum_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hb
    have hD : D = 0 := by
      have : (D:ℝ) * c ≤ 0 := hb
      have hc' : (0:ℝ) < c := by exact_mod_cast hc
      have : (D:ℝ) ≤ 0 := by nlinarith
      exact_mod_cast le_antisymm this (Nat.cast_nonneg D)
    obtain ⟨b⟩ := ‹Nonempty β›
    refine ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, ?_, ?_, ?_⟩
    · intro z hz; rw [hP] at hz; simp at hz
    · simp
    · intro j; simp [hD]
  let Z := {z // z ∈ P}
  have hZc : Fintype.card Z = P.card := Fintype.card_coe P
  let pc : ℝ := P.card
  have hpc : 0 < pc := by
    show (0:ℝ) < (P.card : ℝ)
    exact_mod_cast Finset.card_pos.2 hP
  let φ : Z × β → (Fin c ⊕ Z → ℝ) := fun p => Sum.elim (fun j => (x p.1.1 p.2 j : ℝ)) (fun z => if z = p.1 then 1 else 0)
  let K : Set (Fin c ⊕ Z → ℝ) := convexHull ℝ (Set.range φ)
  let C : Set (Fin c ⊕ Z → ℝ) := (⋂ j : Fin c, {y : (Fin c ⊕ Z → ℝ) | (D:ℝ)/pc ≤ y (Sum.inl j)}) ∩
    ⋂ z : Z, {y : (Fin c ⊕ Z → ℝ) | y (Sum.inr z) = 1/pc}
  have memC : ∀ y : (Fin c ⊕ Z → ℝ), y ∈ C ↔ (∀ j, (D:ℝ)/pc ≤ y (Sum.inl j)) ∧ ∀ z, y (Sum.inr z) = 1/pc := by
    intro y; simp [C]
  have hCconv : Convex ℝ C := by
    intro a ha b hb s t hs ht hst
    rw [memC] at ha hb ⊢
    refine ⟨fun j => ?_, fun z => ?_⟩
    · have h1 := ha.1 j
      have h2 := hb.1 j
      change (D:ℝ)/pc ≤ s * a (Sum.inl j) + t * b (Sum.inl j)
      have e : (D:ℝ)/pc = s * (D/pc) + t * (D/pc) := by rw [← add_mul, hst, one_mul]
      have e1 := mul_le_mul_of_nonneg_left h1 hs
      have e2 := mul_le_mul_of_nonneg_left h2 ht
      linarith
    · change s * a (Sum.inr z) + t * b (Sum.inr z) = 1/pc
      rw [ha.2 z, hb.2 z, ← add_mul, hst, one_mul]
  have hCclosed : IsClosed C := by
    apply IsClosed.inter
    · exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply _)
    · exact isClosed_iInter fun z => isClosed_eq (continuous_apply _) continuous_const
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  have hKcomp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range φ)
  let c0 : (Fin c ⊕ Z → ℝ) := Sum.elim (fun _ => (D:ℝ)/pc) (fun _ => 1/pc)
  have hc0 : c0 ∈ C := by
    rw [memC]; exact ⟨fun j => le_refl _, fun z => rfl⟩
  have hKC : ¬ Disjoint K C := by
    intro hdis
    obtain ⟨f, u, v, hu, huv, hv⟩ :=
      geometric_hahn_banach_compact_closed hKconv hKcomp hCconv hCclosed hdis
    let lam : Fin c → ℝ := fun j => f (Pi.single (Sum.inl j) 1)
    let nu : Z → ℝ := fun z => f (Pi.single (Sum.inr z) 1)
    have fdec : ∀ y : (Fin c ⊕ Z → ℝ), f y = (∑ j, y (Sum.inl j) * lam j) + ∑ z, y (Sum.inr z) * nu z := by
      intro y
      rw [fsum f y, Fintype.sum_sum_type]
    have hlam : ∀ j, 0 ≤ lam j := by
      intro j
      by_contra hneg
      push Not at hneg
      let t : ℝ := (|f c0| + |v| + 1) / (-lam j)
      have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
      have hy : c0 + t • Pi.single (Sum.inl j) 1 ∈ C := by
        rw [memC]
        refine ⟨fun j' => ?_, fun z => ?_⟩
        · change (D:ℝ)/pc ≤ c0 (Sum.inl j') + t * (Pi.single (Sum.inl j) (1:ℝ) : (Fin c ⊕ Z → ℝ)) (Sum.inl j')
          simp only [c0, Sum.elim_inl]
          have : 0 ≤ t * (Pi.single (Sum.inl j) (1:ℝ) : (Fin c ⊕ Z → ℝ)) (Sum.inl j') := by
            apply mul_nonneg ht
            by_cases h : j' = j
            · subst h; simp
            · rw [Pi.single_apply]; simp [h]
          linarith
        · change c0 (Sum.inr z) + t * (Pi.single (Sum.inl j) (1:ℝ) : (Fin c ⊕ Z → ℝ)) (Sum.inr z) = 1/pc
          simp [c0]
      have h1 := hv _ hy
      rw [map_add, map_smul, smul_eq_mul] at h1
      have h2 : t * lam j = -(|f c0| + |v| + 1) := by
        have hl : lam j ≠ 0 := ne_of_lt hneg
        simp only [t]
        rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.2 hl)]
        ring
      have h3 : f c0 ≤ |f c0| := le_abs_self _
      have h4 : -|v| ≤ v := neg_abs_le v
      change v < f c0 + t * lam j at h1
      linarith
    obtain ⟨b, hb⟩ := dual lam hlam
    let kk : (Fin c ⊕ Z → ℝ) := ∑ z : Z, (1/pc) • φ (z, b)
    have hkk : kk ∈ K := by
      apply hKconv.sum_mem
      · intro z _; exact div_nonneg zero_le_one hpc.le
      · rw [Finset.sum_const, Finset.card_univ, hZc, nsmul_eq_mul]
        exact mul_one_div_cancel hpc.ne'
      · intro z _; exact subset_convexHull ℝ _ ⟨(z, b), rfl⟩
    have h1 := hu kk hkk
    have h2 := hv c0 hc0
    have fphi : ∀ z : Z, f (φ (z, b)) = (∑ j, (x z.1 b j : ℝ) * lam j) + nu z := by
      intro z
      rw [fdec]
      congr 1
      simp [φ]
    have fk : f kk = (1/pc) * ((∑ z : Z, ∑ j, (x z.1 b j : ℝ) * lam j) + ∑ z : Z, nu z) := by
      simp only [kk, map_sum, map_smul, smul_eq_mul, fphi]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have fc : f c0 = (D/pc) * (∑ j, lam j) + (1/pc) * ∑ z : Z, nu z := by
      rw [fdec]
      simp only [c0, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.mul_sum, Finset.mul_sum]
    have hb' : (D:ℝ) * ∑ j, lam j ≤ ∑ z : Z, ∑ j, (x z.1 b j : ℝ) * lam j := by
      refine hb.trans (le_of_eq ?_)
      rw [← Finset.sum_coe_sort P]
      refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))
    have : f c0 ≤ f kk := by
      rw [fk, fc]
      have : (D/pc) * (∑ j, lam j) ≤ (1/pc) * ∑ z : Z, ∑ j, (x z.1 b j : ℝ) * lam j := by
        rw [div_eq_mul_one_div, mul_comm (D:ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left hb' (div_nonneg zero_le_one hpc.le)
      linarith
    linarith
  obtain ⟨q, hqK, hqC⟩ := Set.not_disjoint_iff.1 hKC
  obtain ⟨ι, hι, pts, wt, hrange, hind, hpos, hsum1, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hqK
  have hp : ∀ i, ∃ p, φ p = pts i := fun i => hrange ⟨i, rfl⟩
  choose p hpe using hp
  have qcoord : ∀ s, q s = ∑ i, wt i * φ (p i) s := by
    intro s
    rw [← hcomb, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hpe]; rfl
  rw [memC] at hqC
  obtain ⟨hqj, hqz⟩ := hqC
  let S : Z → Finset ι := fun z => Finset.univ.filter (fun i => (p i).1 = z)
  have wz : ∀ z, ∑ i ∈ S z, wt i = 1/pc := by
    intro z
    rw [← hqz z, qcoord, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [φ, Sum.elim_inr]
    by_cases h : z = (p i).1
    · simp [h]
    · simp [h, Ne.symm h]
  let k : ι → ℕ := fun i => ⌈(N:ℝ) * pc * wt i⌉₊
  have kge : ∀ i, (N:ℝ) * pc * wt i ≤ k i := fun i => Nat.le_ceil _
  have klt : ∀ i, (k i : ℝ) < (N:ℝ) * pc * wt i + 1 :=
    fun i => Nat.ceil_lt_add_one (by have := hpos i; positivity)
  have blockLo : ∀ z, N ≤ ∑ i ∈ S z, k i := by
    intro z
    have : (N:ℝ) ≤ ∑ i ∈ S z, (k i : ℝ) := by
      calc (N:ℝ) = ∑ i ∈ S z, (N:ℝ) * pc * wt i := by
            rw [← Finset.mul_sum, wz]; field_simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => kge i)
    exact_mod_cast this
  have blockHi : ∀ z, (∑ i ∈ S z, k i) + 1 ≤ N + (S z).card := by
    intro z
    have hne : (S z).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := wz z
      rw [h, Finset.sum_empty] at this
      have : (0:ℝ) < 1/pc := by positivity
      linarith
    have : (∑ i ∈ S z, (k i : ℝ)) < N + (S z).card := by
      calc (∑ i ∈ S z, (k i : ℝ)) < ∑ i ∈ S z, ((N:ℝ) * pc * wt i + 1) :=
            Finset.sum_lt_sum_of_nonempty hne (fun i _ => klt i)
        _ = N + (S z).card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, wz]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            field_simp
    have : (∑ i ∈ S z, k i) < N + (S z).card := by exact_mod_cast this
    omega
  have hιne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum1
    exact zero_ne_one hsum1
  let L : (Fin c ⊕ Z → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun y => (∑ z, y (Sum.inr z), (∑ j, y (Sum.inl j)) - ∑ z, (tot z.1 : ℝ) * y (Sum.inr z))
      map_add' := by
        intro a b
        simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add, Prod.mk_add_mk]
        congr 1
        ring
      map_smul' := by
        intro r a
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk]
        congr 1
        · rw [Finset.mul_sum]
        · rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun z _ => by ring) }
  have Lphi : ∀ pr : Z × β, L (φ pr) = (1, 0) := by
    intro pr
    show (∑ z, φ pr (Sum.inr z), (∑ j, φ pr (Sum.inl j)) - ∑ z, (tot z.1 : ℝ) * φ pr (Sum.inr z)) = (1, 0)
    simp only [φ, Sum.elim_inr, Sum.elim_inl]
    have e1 : (∑ j, (x pr.1.1 pr.2 j : ℝ)) = tot pr.1.1 := by exact_mod_cast htot pr.1.1 pr.2
    rw [e1]
    simp
  have hle : vectorSpan ℝ (Set.range pts) ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ⟨i, rfl⟩, b, ⟨i', rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, ← hpe, Lphi, sub_self]
  have hsurj : Function.Surjective L := by
    rintro ⟨a, b⟩
    obtain ⟨z0⟩ : Nonempty Z := ⟨⟨hP.choose, hP.choose_spec⟩⟩
    let j0 : Fin c := ⟨0, hc⟩
    refine ⟨Sum.elim (fun j => if j = j0 then b + a * tot z0.1 else 0) (fun z => if z = z0 then a else 0), ?_⟩
    show (∑ z, (Sum.elim (fun j => if j = j0 then b + a * tot z0.1 else 0) (fun z => if z = z0 then a else 0) : (Fin c ⊕ Z → ℝ)) (Sum.inr z), _) = _
    simp
    ring
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, hZc] at hrk
  have hmono := Submodule.finrank_mono hle
  have hcard := hind.finrank_vectorSpan_add_one
  have cardι : Fintype.card ι + 1 ≤ c + P.card := by omega
  refine ⟨ι, hι, fun i => (p i).1.1, fun i => (p i).2, k, fun i => (p i).1.2, ?_, ?_, ?_⟩
  · intro z hz
    have : Finset.univ.filter (fun i => (p i).1.1 = z) = S ⟨z, hz⟩ := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
    rw [this]; exact blockLo _
  · have e1 : ∑ i, k i = ∑ z : Z, ∑ i ∈ S z, k i :=
      (Finset.sum_fiberwise Finset.univ (fun i => (p i).1) k).symm
    have e2 : Fintype.card ι = ∑ z : Z, (S z).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ ((p i).1))
    have e3 : (∑ z : Z, ((∑ i ∈ S z, k i) + 1)) ≤ ∑ z : Z, (N + (S z).card) :=
      Finset.sum_le_sum (fun z _ => blockHi z)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e3
    simp only [Finset.sum_const, Finset.card_univ, hZc, smul_eq_mul, mul_one] at e3
    rw [← e1, ← e2] at e3
    have : N * P.card = P.card * N := mul_comm _ _
    omega
  · intro j
    have h := hqj j
    rw [qcoord] at h
    simp only [φ, Sum.elim_inl] at h
    have : ((N * D : ℕ) : ℝ) ≤ ∑ i, (k i : ℝ) * (x (p i).1.1 (p i).2 j : ℝ) := by
      calc ((N * D : ℕ) : ℝ) = (N:ℝ) * pc * ((D:ℝ)/pc) := by push_cast; field_simp
        _ ≤ (N:ℝ) * pc * ∑ i, wt i * (x (p i).1.1 (p i).2 j : ℝ) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = ∑ i, ((N:ℝ) * pc * wt i) * (x (p i).1.1 (p i).2 j : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
        _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (kge i) (by positivity))
    exact_mod_cast this

end PEqualNP.Outside.L_meta_59375

namespace PEqualNP.Outside.L_meta_59375

theorem xor_back (t a : ℕ) : (t ^^^ a) ^^^ a = t := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem flip_lt (t r : ℕ) (h : t.testBit r = true) : t ^^^ 2^r < t := by
  apply Nat.lt_of_testBit r
  · rw [Nat.testBit_xor, Nat.testBit_two_pow_self, h]; rfl
  · exact h
  · intro j hj
    rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (by omega)]
    simp

theorem pool {ι W : Type} (s : Finset ι) (k : ι → ℕ) (f : ι → W → ℕ) (L : Finset W) (g : W → W) :
    ∑ i ∈ s, k i * ∑ u ∈ L, min (f i u) (f i (g u)) ≤
      ∑ u ∈ L, min (∑ i ∈ s, k i * f i u) (∑ i ∈ s, k i * f i (g u)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  apply le_min
  · exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (min_le_left _ _))
  · exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (min_le_right _ _))

section Pl

variable {n c : ℕ} [inst : ∀ Q : Prop, Decidable Q]

def Fz (color : Fin n → Fin c) (z : Finset (Fin n)) : Finset (Fin c) :=
  Finset.univ.filter (fun j => Disjoint z (cp color j))

def rk (color : Fin n → Fin c) (z : Finset (Fin n)) (σ : Equiv.Perm (Fin c)) (j : Fin c) : ℕ :=
  ((Fz color z).filter (fun j' => σ.symm j' < σ.symm j)).card

def place (color : Fin n → Fin c) (z : Finset (Fin n)) (σ : Equiv.Perm (Fin c)) (t : ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => i ∈ z ∨ (color i ∈ Fz color z ∧ t.testBit (rk color z σ (color i)) = true))

def cnt (color : Fin n → Fin c) (z : Finset (Fin n)) (σ : Equiv.Perm (Fin c)) (m : ℕ)
    (x : Finset (Fin n)) : ℕ :=
  ((Finset.range m).filter (fun t => place color z σ t = x)).card

def gx (color : Fin n → Fin c) (M : Finset (Fin n) → ℕ) (z : Finset (Fin n))
    (σ : Equiv.Perm (Fin c)) (j : Fin c) : ℕ :=
  if j ∈ Fz color z then digit (M z) (rk color z σ j) else 0

theorem mem_Fz (color : Fin n → Fin c) (z : Finset (Fin n)) (j : Fin c) :
    j ∈ Fz color z ↔ Disjoint z (cp color j) := by
  simp [Fz]

theorem mem_place (color : Fin n → Fin c) (z : Finset (Fin n)) (σ : Equiv.Perm (Fin c)) (t : ℕ)
    (i : Fin n) : i ∈ place color z σ t ↔
      (i ∈ z ∨ (color i ∈ Fz color z ∧ t.testBit (rk color z σ (color i)) = true)) := by
  simp [place]

theorem rk_lt (color : Fin n → Fin c) (z : Finset (Fin n)) (σ : Equiv.Perm (Fin c)) (j1 j2 : Fin c)
    (h1 : j1 ∈ Fz color z) (h : σ.symm j1 < σ.symm j2) : rk color z σ j1 < rk color z σ j2 := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro j' hj'
    simp only [Finset.mem_filter] at hj' ⊢
    exact ⟨hj'.1, hj'.2.trans h⟩
  · intro hs
    have : j1 ∈ (Fz color z).filter (fun j' => σ.symm j' < σ.symm j2) := by
      simp only [Finset.mem_filter]; exact ⟨h1, h⟩
    have := hs this
    simp only [Finset.mem_filter] at this
    exact lt_irrefl _ this.2

theorem rk_inj (color : Fin n → Fin c) (z : Finset (Fin n)) (σ : Equiv.Perm (Fin c)) (j1 j2 : Fin c)
    (h1 : j1 ∈ Fz color z) (h2 : j2 ∈ Fz color z) (h : rk color z σ j1 = rk color z σ j2) :
    j1 = j2 := by
  by_contra hne
  have hne' : σ.symm j1 ≠ σ.symm j2 := fun e => hne (σ.symm.injective e)
  rcases lt_or_gt_of_ne hne' with hl | hl
  · have := rk_lt color z σ j1 j2 h1 hl; exact absurd h (ne_of_lt this)
  · have := rk_lt color z σ j2 j1 h2 hl; exact absurd h (ne_of_gt this)

theorem nm_place (color : Fin n → Fin c) (z : Finset (Fin n)) (hz : nm color z = z)
    (σ : Equiv.Perm (Fin c)) (t : ℕ) : nm color (place color z σ t) = z := by
  ext i
  rw [mem_nm, mem_place]
  constructor
  · rintro ⟨h1 | ⟨h1, h2⟩, h3⟩
    · exact h1
    · exfalso; apply h3
      intro k hk
      have hk' : color k = color i := (mem_cp _ _ _).1 hk
      rw [mem_place, hk']
      exact Or.inr ⟨h1, h2⟩
  · intro hi
    refine ⟨Or.inl hi, ?_⟩
    have hi' : i ∈ nm color z := by rw [hz]; exact hi
    rw [mem_nm] at hi'
    intro hs
    apply hi'.2
    intro k hk
    have hk' := hs hk
    rw [mem_place] at hk'
    rcases hk' with h | ⟨h, _⟩
    · exact h
    · exfalso
      have hc : color k = color i := (mem_cp _ _ _).1 hk
      rw [hc, mem_Fz] at h
      exact Finset.disjoint_left.1 h hi ((mem_cp _ _ _).2 rfl)

theorem canon_cnt (color : Fin n → Fin c) (z : Finset (Fin n)) (hz : nm color z = z)
    (σ : Equiv.Perm (Fin c)) (m : ℕ) (z' : Finset (Fin n)) :
    (Finset.univ.filter (fun x => nm color x = z')).sum (cnt color z σ m) = if z = z' then m else 0 := by
  have e1 : ∀ x, cnt color z σ m x = ∑ t ∈ Finset.range m, if place color z σ t = x then 1 else 0 := by
    intro x; unfold cnt; rw [Finset.card_filter]
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, nm_place color z hz]
  split_ifs <;> simp

theorem flip_place (color : Fin n → Fin c) (z : Finset (Fin n)) (σ : Equiv.Perm (Fin c)) (j : Fin c)
    (hj : j ∈ Fz color z) (t : ℕ) (hb : t.testBit (rk color z σ j) = true) :
    place color z σ (t ^^^ 2^(rk color z σ j)) = place color z σ t \ cp color j := by
  ext i
  rw [Finset.mem_sdiff, mem_place, mem_place, mem_cp]
  by_cases hc : color i = j
  · have hz : i ∉ z := by
      intro hi
      rw [mem_Fz] at hj
      exact Finset.disjoint_left.1 hj hi ((mem_cp _ _ _).2 hc)
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact absurd h hz
      · rw [hc, Nat.testBit_xor, Nat.testBit_two_pow_self, hb] at h
        exact (Bool.false_ne_true h).elim
    · rintro ⟨_, h⟩
      exact absurd hc h
  · simp only [hc, not_false_eq_true, and_true]
    by_cases hf : color i ∈ Fz color z
    · have hne : rk color z σ j ≠ rk color z σ (color i) :=
        fun e => hc (rk_inj color z σ _ _ hf hj e.symm)
      rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne hne]
      simp
    · simp [hf]

theorem mu_cnt (color : Fin n → Fin c) (z : Finset (Fin n)) (σ : Equiv.Perm (Fin c)) (j : Fin c)
    (hj : j ∈ Fz color z) (hne : (cp color j).Nonempty) (m : ℕ) :
    digit m (rk color z σ j) ≤ (Finset.univ.filter (fun u => Disjoint u (cp color j))).sum
      (fun u => min (cnt color z σ m u) (cnt color z σ m (u ∪ cp color j))) := by
  set r := rk color z σ j with hr
  obtain ⟨i0, hi0⟩ := hne
  have hi0z : i0 ∉ z := by
    intro h; rw [mem_Fz] at hj; exact Finset.disjoint_left.1 hj h hi0
  have bitOf : ∀ t, cp color j ⊆ place color z σ t → t.testBit r = true := by
    intro t hs
    have := hs hi0
    rw [mem_place] at this
    rcases this with h | ⟨_, h⟩
    · exact absurd h hi0z
    · rw [(mem_cp _ _ _).1 hi0] at h; exact h
  have subOf : ∀ t, t.testBit r = true → cp color j ⊆ place color z σ t := by
    intro t ht k hk
    rw [mem_place, (mem_cp _ _ _).1 hk]
    exact Or.inr ⟨hj, ht⟩
  have le1 : ∀ u, Disjoint u (cp color j) → cnt color z σ m (u ∪ cp color j) ≤ cnt color z σ m u := by
    intro u hu
    unfold cnt
    apply Finset.card_le_card_of_injOn (fun t => t ^^^ 2^r)
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, Finset.mem_filter] at ht ⊢
      have hb := bitOf t (by rw [ht.2]; exact Finset.subset_union_right)
      refine ⟨(flip_lt t r hb).trans ht.1, ?_⟩
      rw [hr, flip_place color z σ j hj t hb, ht.2, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hu]
    · intro a _ b _ hab
      have := congrArg (fun t => t ^^^ 2^r) hab
      simp only [xor_back] at this
      exact this
  rw [← count_bits]
  calc _ ≤ ((Finset.univ.filter (fun u => Disjoint u (cp color j))).biUnion
          (fun u => (Finset.range m).filter (fun t => place color z σ t = u ∪ cp color j))).card := by
        apply Finset.card_le_card
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        refine ⟨place color z σ t \ cp color j, Finset.sdiff_disjoint, ht.1, ?_⟩
        rw [Finset.sdiff_union_of_subset (subOf t ht.2)]
    _ ≤ (Finset.univ.filter (fun u => Disjoint u (cp color j))).sum
          (fun u => ((Finset.range m).filter (fun t => place color z σ t = u ∪ cp color j)).card) :=
        Finset.card_biUnion_le
    _ = (Finset.univ.filter (fun u => Disjoint u (cp color j))).sum
          (fun u => min (cnt color z σ m u) (cnt color z σ m (u ∪ cp color j))) := by
        apply Finset.sum_congr rfl
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [min_eq_right (le1 u hu)]
        rfl

theorem prefix_sum (color : Fin n → Fin c) (M : Finset (Fin n) → ℕ) (z : Finset (Fin n))
    (σ : Equiv.Perm (Fin c)) (T : Finset (Fin c))
    (hT : ∀ j ∈ T, ∀ j', σ.symm j' < σ.symm j → j' ∈ T) :
    ∑ j ∈ T, gx color M z σ j =
      (Finset.range ((T.filter (fun j => Disjoint z (cp color j))).card)).sum (digit (M z)) := by
  set S := T.filter (fun j => Disjoint z (cp color j)) with hS
  have e1 : ∑ j ∈ T, gx color M z σ j = ∑ j ∈ S, digit (M z) (rk color z σ j) := by
    rw [hS, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    simp only [gx, mem_Fz]
  rw [e1]
  have inj : Set.InjOn (rk color z σ) S := by
    intro a ha b hb e
    simp only [hS, Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    exact rk_inj color z σ a b ((mem_Fz _ _ _).2 ha.2) ((mem_Fz _ _ _).2 hb.2) e
  rw [← Finset.sum_image (g := rk color z σ) (f := digit (M z)) inj]
  congr 1
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    simp only [Finset.mem_image] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    rw [Finset.mem_range]
    unfold rk
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro j' hj'
      simp only [Finset.mem_filter, mem_Fz] at hj'
      have hjT : j ∈ T := (Finset.mem_filter.1 hj).1
      rw [hS, Finset.mem_filter]
      exact ⟨hT j hjT j' hj'.2, hj'.1⟩
    · intro hs
      have := hs hj
      simp only [Finset.mem_filter] at this
      exact lt_irrefl _ this.2
  · rw [Finset.card_range, Finset.card_image_of_injOn inj]

end Pl

end PEqualNP.Outside.L_meta_59375

namespace PEqualNP.Outside.L_meta_59375

section Du

variable {n c : ℕ} [inst : ∀ Q : Prop, Decidable Q]

theorem dualH (color : Fin n → Fin c) (M : Finset (Fin n) → ℕ) (P : Finset (Finset (Fin n))) (D : ℕ)
    (hcut : ∀ T : Finset (Fin c), D * T.card ≤ P.sum (fun z =>
      (Finset.range ((T.filter (fun j => Disjoint z (cp color j))).card)).sum (digit (M z))))
    (lam : Fin c → ℝ) (hlam : ∀ j, 0 ≤ lam j) :
    ∃ σ : Equiv.Perm (Fin c), (D:ℝ) * ∑ j, lam j ≤ ∑ z ∈ P, ∑ j, lam j * (gx color M z σ j : ℝ) := by
  let σ := Tuple.sortDesc lam
  have anti : Antitone (lam ∘ σ) := Tuple.antitone_sortDesc lam
  refine ⟨σ, ?_⟩
  let X : Fin c → ℝ := fun j => ∑ z ∈ P, (gx color M z σ j : ℝ)
  have e1 : ∑ z ∈ P, ∑ j, lam j * (gx color M z σ j : ℝ) = ∑ j, lam j * X j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
  rw [e1]
  suffices h : 0 ≤ ∑ j, lam j * (X j - D) by
    have : ∑ j, lam j * (X j - D) = ∑ j, lam j * X j - (D:ℝ) * ∑ j, lam j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  let l : ℕ → ℝ := fun i => if h : i < c then lam (σ ⟨i, h⟩) else 0
  let a : ℕ → ℝ := fun i => if h : i < c then X (σ ⟨i, h⟩) - D else 0
  have hl : ∀ b : Fin c, l b = lam (σ b) := by
    intro b; simp only [l, dif_pos b.2]
  have ha : ∀ b : Fin c, a b = X (σ b) - D := by
    intro b; simp only [a, dif_pos b.2]
  have e2 : ∑ j, lam j * (X j - D) = ∑ i ∈ Finset.range c, l i * a i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => l i * a i) c]
    rw [← Equiv.sum_comp σ (fun j => lam j * (X j - D))]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hl, ha]
  rw [e2]
  apply abel c l a
  · intro i j hij hj
    have hi : i < c := lt_of_le_of_lt hij hj
    simp only [l, dif_pos hi, dif_pos hj]
    exact anti (show (⟨i, hi⟩ : Fin c) ≤ ⟨j, hj⟩ from hij)
  · intro i hi
    simp only [l, dif_pos hi]
    exact hlam _
  · intro k hk
    let T : Finset (Fin c) := Finset.univ.filter (fun j => ((σ.symm j : Fin c) : ℕ) < k)
    have e3 : ∑ i ∈ Finset.range k, a i = ∑ j ∈ T, (X j - D) := by
      have r1 : Finset.range k = (Finset.range c).filter (fun i => i < k) := by
        ext i; simp only [Finset.mem_range, Finset.mem_filter]
        exact ⟨fun h => ⟨lt_of_lt_of_le h hk, h⟩, fun h => h.2⟩
      rw [r1, Finset.sum_filter]
      rw [← Fin.sum_univ_eq_sum_range (fun i => if i < k then a i else 0) c]
      rw [Finset.sum_filter, ← Equiv.sum_comp σ (fun j => if ((σ.symm j : Fin c) : ℕ) < k then X j - D else 0)]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [Equiv.symm_apply_apply, ha]
    rw [e3]
    have down : ∀ j ∈ T, ∀ j', σ.symm j' < σ.symm j → j' ∈ T := by
      intro j hj j' hj'
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_trans (Fin.lt_def.1 hj') hj
    have e4 : ∑ j ∈ T, X j = ∑ z ∈ P, (((Finset.range ((T.filter (fun j => Disjoint z (cp color j))).card)).sum
        (digit (M z)) : ℕ) : ℝ) := by
      simp only [X]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [← prefix_sum color M z σ T down]
      push_cast
      rfl
    have h5 : ((D * T.card : ℕ) : ℝ) ≤ ∑ z ∈ P, (((Finset.range ((T.filter (fun j => Disjoint z (cp color j))).card)).sum
        (digit (M z)) : ℕ) : ℝ) := by
      have := hcut T
      exact_mod_cast this
    rw [Finset.sum_sub_distrib, e4, Finset.sum_const, nsmul_eq_mul]
    rw [Nat.cast_mul] at h5
    linarith

end Du

end PEqualNP.Outside.L_meta_59375

open Classical in
theorem PEqualNP.Outside.L_meta_59375 : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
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
  ∀ (P : Finset W) (M : W → Nat) (D : Nat)
    (_hP : ∀ z ∈ P, norm z = z) (_hM : ∀ z, 0 < M z ↔ z ∈ P),
    let digit := fun (m j : Nat) =>
      m / (2^(j+1)) * 2^j + (m % (2^(j+1)) - 2^j)
    let cap := fun (z : W) (T : Finset (Fin c)) =>
      (Finset.range ((T.filter (fun j => Disjoint z (comp j))).card)).sum (digit (M z))
    (∀ f g, comparable f g → D ≤ dist M f g) →
    (∀ T : Finset (Fin c), D * T.card ≤ P.sum (fun z => cap z T)) →
    ∀ N : Nat, 0 < N →
      ∃ e : W → Nat, (∀ z, z ∉ P → e z = 0) ∧ P.sum e ≤ c - 1 ∧
      ∃ w : W → Nat, canonMass w = (fun z => (N + e z) * M z) ∧ valid (N*D) w := by
  intro n c E color sorted onto part W bit neg same raw need keeps valid comp norm delta
    canonMass comparable dist P M D hP hM digit cap hcmpH hcut N hN
  let low := fun j : Fin c => @Finset.filter W (fun x => Disjoint x (comp j)) (fun x => Classical.propDecidable _) Finset.univ
  have hne : ∀ j, (L_meta_59375.cp color j).Nonempty := by
    intro j; obtain ⟨i, hi⟩ := onto j; exact ⟨i, (L_meta_59375.mem_cp _ _ _).2 hi⟩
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
  have blockEq (j : Fin c) : GraphSeedSamples.block color j = comp j := by
    ext i; simp [GraphSeedSamples.block, comp]
  have VAL : ∀ (D : ℕ) (w : W → ℕ), 0 < D → (valid D w ↔
      (∀ j, D ≤ (low j).sum (fun u => min (w u) (w (u ∪ comp j)))) ∧
      (∀ f ∈ need, ∀ g ∈ need, f ≠ g → D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w) ∧
      (∀ f ∈ need, ∀ g ∈ raw, D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w)) := by
    intro D w hD
    have h1 : valid D w ↔ ∀ lost : W → ℕ, (∑ x, lost x) < D →
        GraphSampleDistance.keeps (Finset.univ.filter (fun x => lost x < w x)) E color := by
      apply forall_congr'; intro lost; apply imp_congr_right; intro _
      rw [keepEq]
      exact Iff.of_eq (by congr 1; ext x; simp)
    rw [h1, L_meta_59375.valCrit E color onto sorted part w D hD]
    have mg : ∀ f g, GraphSampleDistance.margin Finset.univ w f g =
        (Finset.univ.filter (fun x => GraphSampleDistance.asWord f x ≠
          GraphSampleDistance.asWord g x)).sum w := by
      intro f g; unfold GraphSampleDistance.margin; congr 1
    refine and_congr ?_ (and_congr ?_ ?_)
    · apply forall_congr'; intro j
      rw [blockEq]
      exact Iff.of_eq (by congr 2; ext x; simp [low])
    · rw [← reqEq]
      constructor
      · intro h f' hf' g' hg' ne
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hf'
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
        have := h f hf g hg (fun e => ne (e ▸ rfl))
        rw [mg] at this; exact this
      · intro h f hf g hg ne
        rw [mg]
        exact h _ (Finset.mem_image_of_mem _ hf) _ (Finset.mem_image_of_mem _ hg)
          (fun e => ne (injW e))
    · rw [← reqEq, ← rawEq]
      constructor
      · intro h f' hf' g' hg'
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hf'
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
        have := h f hf g hg
        rw [mg] at this; exact this
      · intro h f hf g hg
        rw [mg]
        exact h _ (Finset.mem_image_of_mem _ hf) _ (Finset.mem_image_of_mem _ hg)
  have hcomp : ∀ j, comp j = L_meta_59375.cp color j := fun j => rfl
  have hnorm : ∀ x, norm x = L_meta_59375.nm color x := fun x => rfl
  have unionEq : ∀ u B : Finset (Fin n), u ∪ B = L_meta_59375.up u B := by
    intro u B; ext i; simp [L_meta_59375.up]
  have edgeColor : ∀ e ∈ E, color e.1 = color e.2 := by
    intro e he
    have := (part (Finset.univ.filter (fun i => color i = color e.1))).2
      (fun i j h => by simp [h]) e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_iff] at this
    exact this.symm
  have locN : ∀ f ∈ need, L_meta_59375.Loc color f := by
    intro f hf
    simp only [need, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact Or.inr ⟨i, i, fun p _ => !p, rfl, fun x => rfl⟩
    · exact Or.inr ⟨e.1, e.2, fun p q => !p && !q, edgeColor e he, fun x => rfl⟩
    · exact Or.inr ⟨e.1, e.2, fun p q => p && !q, edgeColor e he, fun x => rfl⟩
    · exact Or.inr ⟨e.1, e.2, fun p q => !p && q, edgeColor e he, fun x => rfl⟩
  have locR : ∀ g ∈ raw, L_meta_59375.Loc color g := by
    intro g hg
    simp only [raw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hg
    rcases hg with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact Or.inl ⟨false, fun x => rfl⟩
    · exact Or.inl ⟨true, fun x => rfl⟩
    · exact Or.inr ⟨i, i, fun p _ => p, rfl, fun x => rfl⟩
    · refine Or.inr ⟨e.1, e.2, fun p q => decide (p = q), edgeColor e he, fun x => ?_⟩
      simp only [same, bit]
      generalize decide (e.1 ∈ x) = p
      generalize decide (e.2 ∈ x) = q
      cases p <;> cases q <;> simp
    · refine Or.inr ⟨e.1, e.2, fun p q => !decide (p = q), edgeColor e he, fun x => ?_⟩
      simp only [same, bit]
      generalize decide (e.1 ∈ x) = p
      generalize decide (e.2 ∈ x) = q
      cases p <;> cases q <;> simp
  have pairDis : ∀ f g, L_meta_59375.Loc color f → L_meta_59375.Loc color g → ∀ j,
      delta f j ≠ delta g j → ∀ u, Disjoint u (comp j) →
        f u ≠ g u ∨ f (L_meta_59375.up u (comp j)) ≠ g (L_meta_59375.up u (comp j)) := by
    intro f g hf hg j hj u hu
    have s1 := L_meta_59375.loc_step color f hf u j hu
    have s2 := L_meta_59375.loc_step color g hg u j hu
    by_contra hc
    push Not at hc
    apply hj
    show ((f (comp j)).toNat : ℤ) - (f ∅).toNat = ((g (comp j)).toNat : ℤ) - (g ∅).toNat
    unfold L_meta_59375.up at hc
    rw [hcomp] at hc
    rw [hcomp, ← s1, ← s2, hc.1, hc.2]
  have dis : ∀ w : W → ℕ, ∀ f g, L_meta_59375.Loc color f → L_meta_59375.Loc color g → ∀ j,
      delta f j ≠ delta g j →
      (low j).sum (fun u => min (w u) (w (L_meta_59375.up u (comp j)))) ≤
        (Finset.univ.filter (fun x => f x ≠ g x)).sum w := by
    intro w f g hf hg j hj
    have e1 := L_meta_59375.pair_sum color j (hne j) (fun x => if f x ≠ g x then w x else 0)
    calc (low j).sum (fun u => min (w u) (w (L_meta_59375.up u (comp j))))
        ≤ (low j).sum (fun u => (if f u ≠ g u then w u else 0) +
            (if f (L_meta_59375.up u (comp j)) ≠ g (L_meta_59375.up u (comp j))
              then w (L_meta_59375.up u (comp j)) else 0)) := by
          apply Finset.sum_le_sum
          intro u hu
          have hu' : Disjoint u (comp j) := by simpa [low] using hu
          rcases pairDis f g hf hg j hj u hu' with h | h
          · simp only [h, ite_true, ne_eq, not_false_eq_true]
            exact (min_le_left _ _).trans (Nat.le_add_right _ _)
          · simp only [h, ne_eq, not_false_eq_true, ite_true]
            exact (min_le_right _ _).trans (Nat.le_add_left _ _)
      _ = _ := e1.symm
      _ ≤ Finset.univ.sum (fun x => if f x ≠ g x then w x else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _)
      _ = _ := (Finset.sum_filter _ _).symm
  have margN : ∀ (w : W → ℕ) (e : W → ℕ), (∀ z, canonMass w z = (N + e z) * M z) → ∀ f g,
      L_meta_59375.Loc color f → L_meta_59375.Loc color g → delta f = delta g →
      N * dist M f g ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w := by
    intro w e hw f g hf hg hd
    have e2 := L_meta_59375.fiber_sum color (fun z => f z ≠ g z) w
    refine le_trans ?_ (le_of_eq ((Finset.sum_congr (by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact L_meta_59375.loc_norm color hne f g hf hg (fun j => congrFun hd j) x) (fun _ _ => rfl)).trans e2).symm)
    dsimp only [dist]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (le_of_eq (hw z).symm)
  obtain ⟨ι, hι, zi, bi, k, hzi, hlo, hsum, hND⟩ := L_meta_59375.lp P c
    (fun z σ j => L_meta_59375.gx color M z σ j)
    (fun z => ∑ j, L_meta_59375.gx color M z 1 j)
    (fun z σ => (L_meta_59375.prefix_sum color M z σ Finset.univ (fun _ _ _ _ => Finset.mem_univ _)).trans
      (L_meta_59375.prefix_sum color M z 1 Finset.univ (fun _ _ _ _ => Finset.mem_univ _)).symm)
    D N (fun lam hlam => L_meta_59375.dualH color M P D hcut lam hlam)
  let S : W → ℕ := fun z => ∑ i ∈ Finset.univ.filter (fun i => zi i = z), k i
  let e : W → ℕ := fun z => S z - N
  let w : W → ℕ := fun x => ∑ i, k i * L_meta_59375.cnt color (zi i) (bi i) (M (zi i)) x
  have hSout : ∀ z, z ∉ P → S z = 0 := by
    intro z hz
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter] at hi
    exact absurd (hi.2 ▸ hzi i) hz
  have hMout : ∀ z, z ∉ P → M z = 0 := by
    intro z hz
    have := (hM z).not.2 hz
    omega
  have hwc : ∀ z, canonMass w z = (N + e z) * M z := by
    intro z
    have hi : ∀ i, canonMass (L_meta_59375.cnt color (zi i) (bi i) (M (zi i))) z =
        if zi i = z then M z else 0 := by
      intro i
      refine (L_meta_59375.canon_cnt color (zi i) (hP (zi i) (hzi i)) (bi i) (M (zi i)) z).trans ?_
      split_ifs with h1
      · rw [h1]
      · rfl
    have hcm0 : canonMass w z = ∑ i, k i * canonMass (L_meta_59375.cnt color (zi i) (bi i) (M (zi i))) z := by
      dsimp only [canonMass, w]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    have hcm : canonMass w z = S z * M z := by
      rw [hcm0]
      simp only [hi, S]
      rw [Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    rw [hcm]
    by_cases hz : z ∈ P
    · show S z * M z = (N + (S z - N)) * M z
      rw [Nat.add_sub_cancel' (hlo z hz)]
    · rw [hMout z hz]; simp
  refine ⟨e, ?_, ?_, w, funext hwc, ?_⟩
  · intro z hz
    show S z - N = 0
    rw [hSout z hz]
    simp
  · have h1 : ∑ z ∈ P, (e z + N) = ∑ z ∈ P, S z :=
      Finset.sum_congr rfl (fun z hz => Nat.sub_add_cancel (hlo z hz))
    have h2 : ∑ z ∈ P, S z = ∑ i, k i :=
      Finset.sum_fiberwise_of_maps_to (fun i _ => hzi i) k
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
    have h3 : N * P.card = P.card * N := mul_comm _ _
    have h4 : ∑ z ∈ P, e z = P.sum e := rfl
    omega
  rcases Nat.eq_zero_or_pos (N * D) with h0 | hpos
  · intro lost hl
    rw [h0] at hl
    exact absurd hl (Nat.not_lt_zero _)
  have one : ∀ j, N * D ≤ (low j).sum (fun u => min (w u) (w (L_meta_59375.up u (comp j)))) := by
    intro j
    refine le_trans (hND j) ?_
    refine le_trans ?_ (L_meta_59375.pool Finset.univ k
      (fun i => L_meta_59375.cnt color (zi i) (bi i) (M (zi i))) (low j) (fun u => L_meta_59375.up u (comp j)))
    apply Finset.sum_le_sum
    intro i _
    apply Nat.mul_le_mul_left
    unfold L_meta_59375.gx
    split_ifs with hf
    · exact L_meta_59375.mu_cnt color (zi i) (bi i) j hf (hne j) (M (zi i))
    · exact Nat.zero_le _
  have gap : ∀ f g, L_meta_59375.Loc color f → L_meta_59375.Loc color g →
      (delta f = delta g → D ≤ dist M f g) →
      N * D ≤ (Finset.univ.filter (fun x => f x ≠ g x)).sum w := by
    intro f g hf hg hcmp
    by_cases hd : delta f = delta g
    · exact le_trans (Nat.mul_le_mul_left N (hcmp hd)) (margN w e hwc f g hf hg hd)
    · obtain ⟨j, hj'⟩ : ∃ j, delta f j ≠ delta g j := by
        by_contra h
        push Not at h
        exact hd (funext h)
      exact (one j).trans (dis w f g hf hg j hj')
  refine (VAL (N*D) w hpos).2 ⟨?_, ?_, ?_⟩
  · intro j
    rw [show (fun u => min (w u) (w (u ∪ comp j))) =
      (fun u => min (w u) (w (L_meta_59375.up u (comp j)))) from by simp only [unionEq]]
    exact one j
  · intro f hf g hg hfg
    exact gap f g (locN f hf) (locN g hg) (fun hd => hcmpH f g ⟨hf, Or.inr ⟨hg, hfg⟩, hd⟩)
  · intro f hf g hg
    exact gap f g (locN f hf) (locR g hg) (fun hd => hcmpH f g ⟨hf, Or.inl hg, hd⟩)
