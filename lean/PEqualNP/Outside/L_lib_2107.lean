import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2107

noncomputable local instance (priority := 100000) cdec (P : Prop) : Decidable P :=
  Classical.propDecidable P

local instance (priority := 100001) cdecBool : DecidableEq Bool := instDecidableEqBool

noncomputable def pins (k : ℕ) : Finset (Finset (Fin k) × Finset (Fin k)) :=
  Finset.univ.filter (fun z => (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1)

def edge {k : ℕ} (G : Fin k → Finset (Fin k)) (e : Finset (Fin k)) : Prop :=
  ∃ i ∈ e, ∃ j ∈ e, j ∈ G i

noncomputable def base {k : ℕ} (G : Fin k → Finset (Fin k)) :
    Finset (Finset (Fin k) × Finset (Fin k)) :=
  (pins k).filter (fun z => z.2 = ∅ ∨ (z.1.card = 2 ∧
    ((edge G z.1 ∧ z.2.card = 1) ∨ (¬ edge G z.1 ∧ z.2 = z.1))))

noncomputable def report {k : ℕ} (P : Finset (Finset (Fin k) × Finset (Fin k)))
    (R : Finset (Finset (Fin k))) : Finset (Finset (Fin k) × Finset (Fin k)) :=
  P.filter (fun z => ∃ w ∈ R, w ∩ z.1 = z.2)

noncomputable def cls {k : ℕ} (G : Fin k → Finset (Fin k)) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun j => insert i (G i) = insert j (G j))

noncomputable def bd {k : ℕ} (G : Fin k → Finset (Fin k)) (A : Finset (Fin k)) : Finset (Fin k) :=
  A.biUnion G \ A

noncomputable def live {k : ℕ} (G : Fin k → Finset (Fin k)) (d : ℕ) : Finset (Finset (Fin k)) :=
  (Finset.univ.image (cls G)).filter (fun A => d ≤ A.card)

def ok {k : ℕ} (d : ℕ) (R : Finset (Finset (Fin k))) : Prop :=
  ∃ x y : Finset (Fin k), R = {x, y} ∧ d ≤ ((x \ y) ∪ (y \ x)).card

noncomputable def links {k : ℕ} (G : Fin k → Finset (Fin k)) (d : ℕ) :
    Finset (Finset (Finset (Fin k))) :=
  ((live G d).powersetCard 2).filter (fun e => ∀ A ∈ e, ∀ B ∈ e, A ≠ B → B ⊆ bd G A)

noncomputable def tagset {k : ℕ} (G : Fin k → Finset (Fin k)) (A : Finset (Fin k)) :
    Finset (Finset (Fin k) × Finset (Fin k)) :=
  (pins k \ base G).filter (fun z => (z.2 ∩ A).Nonempty)

noncomputable def xset {k : ℕ} (G : Fin k → Finset (Fin k)) (e : Finset (Finset (Fin k))) :
    Finset (Finset (Fin k) × Finset (Fin k)) :=
  (pins k \ base G).filter (fun z => ∀ A ∈ e, (z.2 ∩ A).Nonempty)

theorem mem_cls {k : ℕ} (G : Fin k → Finset (Fin k)) (i j : Fin k) :
    j ∈ cls G i ↔ insert i (G i) = insert j (G j) := by
  simp [cls]

theorem self_cls {k : ℕ} (G : Fin k → Finset (Fin k)) (i : Fin k) : i ∈ cls G i :=
  (mem_cls G i i).2 rfl

theorem cls_eq {k : ℕ} (G : Fin k → Finset (Fin k)) (i j : Fin k) (h : j ∈ cls G i) :
    cls G j = cls G i := by
  have h' := (mem_cls G i j).1 h
  ext v
  rw [mem_cls, mem_cls, h']

theorem cls_disj {k : ℕ} (G : Fin k → Finset (Fin k)) (i j v : Fin k) (hi : v ∈ cls G i)
    (hj : v ∈ cls G j) : cls G i = cls G j := by
  rw [← cls_eq G i v hi, ← cls_eq G j v hj]

theorem nbhd {k : ℕ} (G : Fin k → Finset (Fin k)) (i a : Fin k) (ha : a ∈ cls G i) :
    insert a (G a) = cls G i ∪ bd G (cls G i) := by
  have h' := (mem_cls G i a).1 ha
  ext v
  simp only [Finset.mem_insert, Finset.mem_union, bd, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · intro hv
    by_cases hc : v ∈ cls G i
    · exact Or.inl hc
    · refine Or.inr ⟨⟨a, ha, ?_⟩, hc⟩
      rcases hv with hv | hv
      · rw [hv] at hc; exact absurd ha hc
      · exact hv
  · rintro (hv | ⟨⟨b, hb, hvb⟩, -⟩)
    · have h2 := (mem_cls G i v).1 hv
      have h3 : v ∈ insert v (G v) := Finset.mem_insert_self _ _
      rw [← h2, h'] at h3
      exact Finset.mem_insert.1 h3
    · have h2 := (mem_cls G i b).1 hb
      have h3 : v ∈ insert b (G b) := Finset.mem_insert_of_mem hvb
      rw [← h2, h'] at h3
      exact Finset.mem_insert.1 h3

theorem adj_of_mem {k : ℕ} (G : Fin k → Finset (Fin k)) (i a w : Fin k) (ha : a ∈ cls G i)
    (hw : w ∈ cls G i ∪ bd G (cls G i)) (hne : w ≠ a) : w ∈ G a := by
  rw [← nbhd G i a ha] at hw
  rcases Finset.mem_insert.1 hw with h | h
  · exact absurd h hne
  · exact h

theorem mem_of_adj {k : ℕ} (G : Fin k → Finset (Fin k)) (i a w : Fin k) (ha : a ∈ cls G i)
    (hw : w ∈ G a) : w ∈ cls G i ∪ bd G (cls G i) := by
  rw [← nbhd G i a ha]
  exact Finset.mem_insert_of_mem hw

theorem bd_notMem {k : ℕ} (G : Fin k → Finset (Fin k)) (A : Finset (Fin k)) (v : Fin k)
    (hv : v ∈ bd G A) : v ∉ A := (Finset.mem_sdiff.1 hv).2

theorem mem_pins {k : ℕ} (z : Finset (Fin k) × Finset (Fin k)) :
    z ∈ pins k ↔ (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1 := by
  simp [pins]

theorem mem_base {k : ℕ} (G : Fin k → Finset (Fin k)) (z : Finset (Fin k) × Finset (Fin k)) :
    z ∈ base G ↔ z ∈ pins k ∧ (z.2 = ∅ ∨ (z.1.card = 2 ∧
      ((edge G z.1 ∧ z.2.card = 1) ∨ (¬ edge G z.1 ∧ z.2 = z.1)))) := by
  rw [base, Finset.mem_filter]

theorem two_elts {k : ℕ} (s : Finset (Fin k)) (i j w : Fin k) (hs : s.card ≤ 2) (hi : i ∈ s)
    (hj : j ∈ s) (hij : i ≠ j) (hw : w ∈ s) : w = i ∨ w = j := by
  have hsub : ({i, j} : Finset (Fin k)) ⊆ s := by
    intro v hv
    rcases Finset.mem_insert.1 hv with hv | hv
    · rw [hv]; exact hi
    · rw [Finset.mem_singleton.1 hv]; exact hj
  have hc : ({i, j} : Finset (Fin k)).card = 2 := Finset.card_pair hij
  have he := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← he] at hw
  simpa using hw

theorem pair_sub {k : ℕ} (s : Finset (Fin k)) (i j : Fin k) (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) : 2 ≤ s.card := by
  have hsub : ({i, j} : Finset (Fin k)) ⊆ s := by
    intro v hv
    rcases Finset.mem_insert.1 hv with hv | hv
    · rw [hv]; exact hi
    · rw [Finset.mem_singleton.1 hv]; exact hj
  have h := Finset.card_le_card hsub
  rw [Finset.card_pair hij] at h
  exact h

theorem ps1 {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (z : Finset (Fin k) × Finset (Fin k))
    (hz : z ∈ pins k) (hb : z ∉ base G) (a w : Fin k) (ha : a ∈ z.2) (hw : w ∈ z.2)
    (hne : w ≠ a) : w ∈ G a := by
  obtain ⟨hcard, hsub⟩ := (mem_pins z).1 hz
  have h1 : z.1.card ≤ 2 := by omega
  have h3 : 2 ≤ z.2.card := pair_sub z.2 w a hw ha hne
  have h4 := Finset.card_le_card hsub
  have h2 : z.2 = z.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hedge : edge G z.1 := by
    by_contra hne'
    exact hb ((mem_base G z).2 ⟨hz, Or.inr ⟨by omega, Or.inr ⟨hne', h2⟩⟩⟩)
  obtain ⟨i, hi, j, hj, hij⟩ := hedge
  have hne2 : i ≠ j := by
    intro h; rw [h] at hij; exact hloop _ hij
  have ha1 := hsub ha
  have hw1 := hsub hw
  rcases two_elts z.1 a w i h1 ha1 hw1 (Ne.symm hne) hi with h5 | h5 <;>
    rcases two_elts z.1 a w j h1 ha1 hw1 (Ne.symm hne) hj with h6 | h6
  · exact absurd (h5.trans h6.symm) hne2
  · rw [h5, h6] at hij; exact hij
  · rw [h5, h6] at hij; exact (hsym w a).1 hij
  · exact absurd (h5.trans h6.symm) hne2

theorem ps2 {k : ℕ} (G : Fin k → Finset (Fin k))
    (z : Finset (Fin k) × Finset (Fin k))
    (hz : z ∈ pins k) (hb : z ∉ base G) (a w : Fin k) (ha : a ∈ z.2) (hw1 : w ∈ z.1)
    (hw2 : w ∉ z.2) : w ∉ G a := by
  intro hwa
  obtain ⟨hcard, hsub⟩ := (mem_pins z).1 hz
  have hne : w ≠ a := by
    intro h; rw [h] at hw2; exact hw2 ha
  have ha1 := hsub ha
  have hc2 : 2 ≤ z.1.card := pair_sub z.1 w a hw1 ha1 hne
  have h2 : z.2 = {a} := by
    ext v
    constructor
    · intro hv
      rcases two_elts z.1 a w v (by omega) ha1 hw1 (Ne.symm hne) (hsub hv) with h | h
      · rw [h]; exact Finset.mem_singleton_self _
      · rw [h] at hv; exact absurd hv hw2
    · intro hv; rw [Finset.mem_singleton.1 hv]; exact ha
  exact hb ((mem_base G z).2 ⟨hz, Or.inr ⟨by omega,
    Or.inl ⟨⟨a, ha1, w, hw1, hwa⟩, by rw [h2]; exact Finset.card_singleton _⟩⟩⟩)

theorem trig {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (i : Fin k) (z : Finset (Fin k) × Finset (Fin k))
    (hz : z ∈ pins k) (hb : z ∉ base G) (a : Fin k) (ha : a ∈ z.2) (haA : a ∈ cls G i) :
    (bd G (cls G i) ∪ cls G i) ∩ z.1 = z.2 := by
  have hsub := ((mem_pins z).1 hz).2
  ext w
  rw [Finset.mem_inter]
  constructor
  · rintro ⟨hw, hw1⟩
    by_contra hw2
    have h1 := ps2 G z hz hb a w ha hw1 hw2
    have hne : w ≠ a := by
      intro h; rw [h] at hw2; exact hw2 ha
    rw [Finset.union_comm] at hw
    exact h1 (adj_of_mem G i a w haA hw hne)
  · intro hw
    refine ⟨?_, hsub hw⟩
    rw [Finset.union_comm]
    by_cases hne : w = a
    · rw [hne]; exact Finset.mem_union_left _ haA
    · exact mem_of_adj G i a w haA (ps1 G hloop hsym z hz hb a w ha hw hne)

theorem base_trig {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (i : Fin k) (z : Finset (Fin k) × Finset (Fin k))
    (hz : z ∈ base G) (h : (bd G (cls G i) ∪ cls G i) ∩ z.1 = z.2) :
    bd G (cls G i) ∩ z.1 = z.2 := by
  have hdis : ∀ a ∈ cls G i, a ∉ z.1 := by
    intro a haA ha1
    have ha2 : a ∈ z.2 := by
      rw [← h]; exact Finset.mem_inter.2 ⟨Finset.mem_union_right _ haA, ha1⟩
    rcases ((mem_base G z).1 hz).2 with h0 | ⟨hc2, ⟨hedge, hc1⟩ | ⟨hnedge, h21⟩⟩
    · rw [h0] at ha2; exact absurd ha2 (Finset.notMem_empty _)
    · obtain ⟨u, hu, v, hv, huv⟩ := hedge
      have hne : u ≠ v := by
        intro h'; rw [h'] at huv; exact hloop _ huv
      have key : ∀ w, w ∈ z.1 → w ∈ G a → False := by
        intro w hw1 hwa
        have hw2 : w ∈ z.2 := by
          rw [← h]
          refine Finset.mem_inter.2 ⟨?_, hw1⟩
          rw [Finset.union_comm]; exact mem_of_adj G i a w haA hwa
        have h5 := (Finset.card_le_one (s := z.2)).1 (by omega) w hw2 a ha2
        rw [h5] at hwa; exact hloop _ hwa
      rcases two_elts z.1 u v a (by omega) hu hv hne ha1 with h5 | h5
      · rw [h5] at key; exact key v hv huv
      · rw [h5] at key; exact key u hu ((hsym u v).1 huv)
    · obtain ⟨w, hw1, hwne⟩ := Finset.exists_mem_ne (s := z.1) (by omega) a
      apply hnedge
      have hw : w ∈ bd G (cls G i) ∪ cls G i := by
        have h5 : w ∈ z.2 := by rw [h21]; exact hw1
        rw [← h] at h5; exact (Finset.mem_inter.1 h5).1
      rw [Finset.union_comm] at hw
      exact ⟨a, ha1, w, hw1, adj_of_mem G i a w haA hw hwne⟩
  rw [← h]
  ext w
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hw, hw1⟩; exact ⟨Or.inl hw, hw1⟩
  · rintro ⟨hw | hw, hw1⟩
    · exact ⟨hw, hw1⟩
    · exact absurd hw1 (hdis w hw)

theorem inter_single_empty {k : ℕ} (w : Finset (Fin k)) (i : Fin k) : w ∩ {i} = ∅ ↔ i ∉ w := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h hi
    exact h i (Finset.mem_inter.2 ⟨hi, Finset.mem_singleton_self i⟩)
  · intro h v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_inter.1 hv
    rw [Finset.mem_singleton.1 hv2] at hv1
    exact h hv1

theorem inter_pair_empty {k : ℕ} (w : Finset (Fin k)) (i j : Fin k) :
    w ∩ {i, j} = ∅ ↔ i ∉ w ∧ j ∉ w := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    exact ⟨fun hi => h i (Finset.mem_inter.2 ⟨hi, by simp⟩),
      fun hj => h j (Finset.mem_inter.2 ⟨hj, by simp⟩)⟩
  · rintro ⟨h1, h2⟩ v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_inter.1 hv
    rcases Finset.mem_insert.1 hv2 with hv2 | hv2
    · rw [hv2] at hv1; exact h1 hv1
    · rw [Finset.mem_singleton.1 hv2] at hv1; exact h2 hv1

theorem inter_pair_full {k : ℕ} (w : Finset (Fin k)) (i j : Fin k) :
    w ∩ {i, j} = {i, j} ↔ i ∈ w ∧ j ∈ w := by
  rw [Finset.inter_eq_right, Finset.insert_subset_iff, Finset.singleton_subset_iff]

theorem inter_pair_left {k : ℕ} (w : Finset (Fin k)) (i j : Fin k) (hij : i ≠ j) :
    w ∩ {i, j} = {i} ↔ i ∈ w ∧ j ∉ w := by
  constructor
  · intro h
    have h1 : i ∈ w ∩ {i, j} := by rw [h]; exact Finset.mem_singleton_self i
    refine ⟨(Finset.mem_inter.1 h1).1, fun hj => ?_⟩
    have h2 : j ∈ w ∩ {i, j} := Finset.mem_inter.2 ⟨hj, by simp⟩
    rw [h] at h2
    exact hij (Finset.mem_singleton.1 h2).symm
  · rintro ⟨h1, h2⟩
    ext v
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hv2 | hv2⟩
      · exact Finset.mem_singleton.2 hv2
      · rw [hv2] at hv; exact absurd hv h2
    · intro hv; rw [Finset.mem_singleton.1 hv]; exact ⟨h1, Or.inl rfl⟩

theorem info {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (x y x' y' : Finset (Fin k))
    (h : report (base G) {x, y} = report (base G) {x', y'}) :
    (∀ i, (i ∉ x ∨ i ∉ y) ↔ (i ∉ x' ∨ i ∉ y')) ∧
    (∀ i j, i ≠ j → ((i ∉ x ∧ j ∉ x) ∨ (i ∉ y ∧ j ∉ y) ↔ (i ∉ x' ∧ j ∉ x') ∨ (i ∉ y' ∧ j ∉ y'))) ∧
    (∀ i j, j ∈ G i → ((i ∈ x ∧ j ∉ x) ∨ (i ∈ y ∧ j ∉ y) ↔ (i ∈ x' ∧ j ∉ x') ∨ (i ∈ y' ∧ j ∉ y'))) ∧
    (∀ i j, i ≠ j → j ∉ G i →
      ((i ∈ x ∧ j ∈ x) ∨ (i ∈ y ∧ j ∈ y) ↔ (i ∈ x' ∧ j ∈ x') ∨ (i ∈ y' ∧ j ∈ y'))) := by
  have hrep : ∀ e s : Finset (Fin k), (e, s) ∈ base G →
      ((x ∩ e = s ∨ y ∩ e = s) ↔ (x' ∩ e = s ∨ y' ∩ e = s)) := by
    intro e s hz
    have h1 := Finset.ext_iff.1 h (e, s)
    simp only [report, Finset.mem_filter, hz, true_and, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hz : (({i} : Finset (Fin k)), (∅ : Finset (Fin k))) ∈ base G :=
      (mem_base G _).2 ⟨(mem_pins _).2 ⟨Or.inl (Finset.card_singleton i), Finset.empty_subset _⟩,
        Or.inl rfl⟩
    have h1 := hrep _ _ hz
    simp only [inter_single_empty] at h1
    exact h1
  · intro i j hij
    have hz : (({i, j} : Finset (Fin k)), (∅ : Finset (Fin k))) ∈ base G :=
      (mem_base G _).2 ⟨(mem_pins _).2 ⟨Or.inr (Finset.card_pair hij), Finset.empty_subset _⟩,
        Or.inl rfl⟩
    have h1 := hrep _ _ hz
    simp only [inter_pair_empty] at h1
    exact h1
  · intro i j hj
    have hij : i ≠ j := by
      intro h'; rw [h'] at hj; exact hloop _ hj
    have hz : (({i, j} : Finset (Fin k)), ({i} : Finset (Fin k))) ∈ base G :=
      (mem_base G _).2 ⟨(mem_pins _).2 ⟨Or.inr (Finset.card_pair hij), by simp⟩,
        Or.inr ⟨Finset.card_pair hij, Or.inl ⟨⟨i, by simp, j, by simp, hj⟩,
          Finset.card_singleton i⟩⟩⟩
    have h1 := hrep _ _ hz
    simp only [inter_pair_left _ _ _ hij] at h1
    exact h1
  · intro i j hij hj
    have hne : ¬ edge G {i, j} := by
      rintro ⟨u, hu, v, hv, huv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at huv
      · exact hloop _ huv
      · exact hj huv
      · exact hj ((hsym i j).2 huv)
      · exact hloop _ huv
    have hz : (({i, j} : Finset (Fin k)), ({i, j} : Finset (Fin k))) ∈ base G :=
      (mem_base G _).2 ⟨(mem_pins _).2 ⟨Or.inr (Finset.card_pair hij), Finset.Subset.refl _⟩,
        Or.inr ⟨Finset.card_pair hij, Or.inr ⟨hne, rfl⟩⟩⟩
    have h1 := hrep _ _ hz
    simp only [inter_pair_full] at h1
    exact h1

theorem n0 {k : ℕ} (x y x' y' : Finset (Fin k))
    (I1 : ∀ i, (i ∉ x ∨ i ∉ y) ↔ (i ∉ x' ∨ i ∉ y'))
    (I2 : ∀ i j, i ≠ j →
      ((i ∉ x ∧ j ∉ x) ∨ (i ∉ y ∧ j ∉ y) ↔ (i ∉ x' ∧ j ∉ x') ∨ (i ∉ y' ∧ j ∉ y')))
    (j0 : Fin k) (hj0 : j0 ∈ y) (hj0x : j0 ∉ x) (hj0' : j0 ∈ y') : x = x' := by
  have h0 := I1 j0
  have hj0x' : j0 ∉ x' := by tauto
  ext i
  have h1 := I1 i
  constructor
  · intro hi
    by_cases hiy : i ∈ y
    · tauto
    · have hne : i ≠ j0 := by
        intro h; rw [h] at hiy; exact hiy hj0
      have h2 := I2 i j0 hne
      tauto
  · intro hi
    by_cases hiy : i ∈ y'
    · tauto
    · have hne : i ≠ j0 := by
        intro h; rw [h] at hiy; exact hiy hj0'
      have h2 := I2 i j0 hne
      tauto

theorem nn {k : ℕ} (x y x' y' : Finset (Fin k))
    (I1 : ∀ i, (i ∉ x ∨ i ∉ y) ↔ (i ∉ x' ∨ i ∉ y'))
    (I2 : ∀ i j, i ≠ j →
      ((i ∉ x ∧ j ∉ x) ∨ (i ∉ y ∧ j ∉ y) ↔ (i ∉ x' ∧ j ∉ x') ∨ (i ∉ y' ∧ j ∉ y')))
    (hxy : ¬ x ⊆ y) (hyx : ¬ y ⊆ x) :
    ({x, y} : Finset (Finset (Fin k))) = {x', y'} := by
  obtain ⟨i0, hi0, hi0y⟩ := Finset.not_subset.1 hxy
  obtain ⟨j0, hj0, hj0x⟩ := Finset.not_subset.1 hyx
  have hne : i0 ≠ j0 := by
    intro h; rw [h] at hi0y; exact hi0y hj0
  have h2 := I2 i0 j0 hne
  have h1 := I1 i0
  have h1' := I1 j0
  have hA : ¬ (i0 ∉ x' ∧ j0 ∉ x') := fun h =>
    (h2.2 (Or.inl h)).elim (fun a => a.1 hi0) (fun a => a.2 hj0)
  have hB : ¬ (i0 ∉ y' ∧ j0 ∉ y') := fun h =>
    (h2.2 (Or.inr h)).elim (fun a => a.1 hi0) (fun a => a.2 hj0)
  have hC : i0 ∉ x' ∨ i0 ∉ y' := h1.1 (Or.inr hi0y)
  have hD : j0 ∉ x' ∨ j0 ∉ y' := h1'.1 (Or.inl hj0x)
  clear h2 h1 h1'
  have I1s : ∀ i, (i ∉ y ∨ i ∉ x) ↔ (i ∉ y' ∨ i ∉ x') := fun i => by
    rw [or_comm, I1 i, or_comm]
  have I2s : ∀ i j, i ≠ j →
      ((i ∉ y ∧ j ∉ y) ∨ (i ∉ x ∧ j ∉ x) ↔ (i ∉ y' ∧ j ∉ y') ∨ (i ∉ x' ∧ j ∉ x')) :=
    fun i j h => by rw [or_comm, I2 i j h, or_comm]
  have I1t : ∀ i, (i ∉ x ∨ i ∉ y) ↔ (i ∉ y' ∨ i ∉ x') := fun i => by
    rw [I1 i, or_comm]
  have I2t : ∀ i j, i ≠ j →
      ((i ∉ x ∧ j ∉ x) ∨ (i ∉ y ∧ j ∉ y) ↔ (i ∉ y' ∧ j ∉ y') ∨ (i ∉ x' ∧ j ∉ x')) :=
    fun i j h => by rw [I2 i j h, or_comm]
  have I1st : ∀ i, (i ∉ y ∨ i ∉ x) ↔ (i ∉ x' ∨ i ∉ y') := fun i => by
    rw [or_comm, I1 i]
  have I2st : ∀ i j, i ≠ j →
      ((i ∉ y ∧ j ∉ y) ∨ (i ∉ x ∧ j ∉ x) ↔ (i ∉ x' ∧ j ∉ x') ∨ (i ∉ y' ∧ j ∉ y')) :=
    fun i j h => by rw [or_comm, I2 i j h]
  by_cases hc : j0 ∈ y'
  · have hj0x' : j0 ∉ x' := hD.resolve_right (not_not.2 hc)
    have hi0' : i0 ∈ x' := by
      by_contra hn; exact hA ⟨hn, hj0x'⟩
    have e1 := n0 x y x' y' I1 I2 j0 hj0 hj0x hc
    have e2 := n0 y x y' x' I1s I2s i0 hi0 hi0y hi0'
    rw [e1, e2]
  · have hi0' : i0 ∈ y' := by
      by_contra hn; exact hB ⟨hn, hc⟩
    have hi0x' : i0 ∉ x' := hC.resolve_right (not_not.2 hi0')
    have hj0' : j0 ∈ x' := by
      by_contra hn; exact hA ⟨hi0x', hn⟩
    have e1 := n0 x y y' x' I1t I2t j0 hj0 hj0x hj0'
    have e2 := n0 y x x' y' I1st I2st i0 hi0 hi0y hi0'
    rw [e1, e2]
    exact Finset.pair_comm _ _

theorem kk {k : ℕ} (G : Fin k → Finset (Fin k)) (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (c y y' : Finset (Fin k)) (hcy : c ⊆ y) (hcy' : c ⊆ y')
    (I3 : ∀ i j, j ∈ G i → ((i ∈ c ∧ j ∉ c) ∨ (i ∈ y ∧ j ∉ y) ↔ (i ∈ c ∧ j ∉ c) ∨ (i ∈ y' ∧ j ∉ y')))
    (I4 : ∀ i j, i ≠ j → j ∉ G i →
      ((i ∈ c ∧ j ∈ c) ∨ (i ∈ y ∧ j ∈ y) ↔ (i ∈ c ∧ j ∈ c) ∨ (i ∈ y' ∧ j ∈ y')))
    (j : Fin k) (hj : j ∈ y) (hj' : j ∉ y') :
    (∀ i ∈ c, i ∈ G j) ∧ (∀ i, i ∉ c → i ≠ j → (i ∈ y ↔ i ∈ G j)) ∧
      (∀ i, i ∉ c → i ∈ G j → i ∉ y') := by
  have hjc : j ∉ c := fun h => hj' (hcy' h)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_contra hn
    have hne : i ≠ j := by
      intro h; rw [h] at hi; exact hjc hi
    have hn' : j ∉ G i := fun h => hn ((hsym i j).1 h)
    have h4 := I4 i j hne hn'
    have h5 := hcy hi
    tauto
  · intro i hic hne
    constructor
    · intro hiy
      by_contra hn
      have hn' : j ∉ G i := fun h => hn ((hsym i j).1 h)
      have h4 := I4 i j hne hn'
      tauto
    · intro hij
      have h3 := I3 j i hij
      tauto
  · intro i hic hij hiy'
    have h3 := I3 i j ((hsym i j).2 hij)
    tauto

theorem kk_nbhd {k : ℕ} (G : Fin k → Finset (Fin k)) (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (c y y' : Finset (Fin k)) (hcy : c ⊆ y) (hcy' : c ⊆ y')
    (I3 : ∀ i j, j ∈ G i → ((i ∈ c ∧ j ∉ c) ∨ (i ∈ y ∧ j ∉ y) ↔ (i ∈ c ∧ j ∉ c) ∨ (i ∈ y' ∧ j ∉ y')))
    (I4 : ∀ i j, i ≠ j → j ∉ G i →
      ((i ∈ c ∧ j ∈ c) ∨ (i ∈ y ∧ j ∈ y) ↔ (i ∈ c ∧ j ∈ c) ∨ (i ∈ y' ∧ j ∈ y')))
    (j : Fin k) (hj : j ∈ y) (hj' : j ∉ y') : y = insert j (G j) := by
  obtain ⟨K1, K2, K3⟩ := kk G hsym c y y' hcy hcy' I3 I4 j hj hj'
  ext i
  rw [Finset.mem_insert]
  by_cases hij : i = j
  · rw [hij]; exact ⟨fun _ => Or.inl rfl, fun _ => hj⟩
  · by_cases hic : i ∈ c
    · exact ⟨fun _ => Or.inr (K1 i hic), fun _ => hcy hic⟩
    · rw [K2 i hic hij]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exact absurd h hij
        · exact h

theorem kk_other {k : ℕ} (G : Fin k → Finset (Fin k)) (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (c y y' : Finset (Fin k)) (hcy : c ⊆ y) (hcy' : c ⊆ y') (hc' : c ≠ y')
    (I3 : ∀ i j, j ∈ G i → ((i ∈ c ∧ j ∉ c) ∨ (i ∈ y ∧ j ∉ y) ↔ (i ∈ c ∧ j ∉ c) ∨ (i ∈ y' ∧ j ∉ y')))
    (I4 : ∀ i j, i ≠ j → j ∉ G i →
      ((i ∈ c ∧ j ∈ c) ∨ (i ∈ y ∧ j ∈ y) ↔ (i ∈ c ∧ j ∈ c) ∨ (i ∈ y' ∧ j ∈ y')))
    (j : Fin k) (hj : j ∈ y) (hj' : j ∉ y') : ∃ j', j' ∈ y' ∧ j' ∉ y := by
  obtain ⟨K1, K2, K3⟩ := kk G hsym c y y' hcy hcy' I3 I4 j hj hj'
  have hex : ∃ j', j' ∈ y' ∧ j' ∉ c := by
    by_contra hcon
    apply hc'
    apply Finset.Subset.antisymm hcy'
    intro v hv
    by_contra hv'
    exact hcon ⟨v, hv, hv'⟩
  obtain ⟨j', h1, h2⟩ := hex
  refine ⟨j', h1, fun h3 => ?_⟩
  by_cases hij : j' = j
  · rw [hij] at h1; exact hj' h1
  · exact K3 j' h2 ((K2 j' h2 hij).1 h3) h1

theorem kk_cls {k : ℕ} (G : Fin k → Finset (Fin k)) (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (c y y' : Finset (Fin k)) (hcy : c ⊆ y) (hcy' : c ⊆ y')
    (I3 : ∀ i j, j ∈ G i → ((i ∈ c ∧ j ∉ c) ∨ (i ∈ y ∧ j ∉ y) ↔ (i ∈ c ∧ j ∉ c) ∨ (i ∈ y' ∧ j ∉ y')))
    (I4 : ∀ i j, i ≠ j → j ∉ G i →
      ((i ∈ c ∧ j ∈ c) ∨ (i ∈ y ∧ j ∈ y) ↔ (i ∈ c ∧ j ∈ c) ∨ (i ∈ y' ∧ j ∈ y')))
    (j : Fin k) (hj : j ∈ y) (hj' : j ∉ y') (j' : Fin k) (hj1 : j' ∈ y') (hj1' : j' ∉ y) :
    cls G j = y \ c ∧ bd G (cls G j) = c := by
  have I3s : ∀ i j, j ∈ G i →
      ((i ∈ c ∧ j ∉ c) ∨ (i ∈ y' ∧ j ∉ y') ↔ (i ∈ c ∧ j ∉ c) ∨ (i ∈ y ∧ j ∉ y)) :=
    fun i j h => (I3 i j h).symm
  have I4s : ∀ i j, i ≠ j → j ∉ G i →
      ((i ∈ c ∧ j ∈ c) ∨ (i ∈ y' ∧ j ∈ y') ↔ (i ∈ c ∧ j ∈ c) ∨ (i ∈ y ∧ j ∈ y)) :=
    fun i j h h' => (I4 i j h h').symm
  obtain ⟨K1, K2, K3⟩ := kk G hsym c y y' hcy hcy' I3 I4 j hj hj'
  obtain ⟨K1', -, -⟩ := kk G hsym c y' y hcy' hcy I3s I4s j' hj1 hj1'
  have hN : ∀ i, i ∈ y → i ∉ c → y = insert i (G i) := by
    intro i hiy hic
    have hiy' : i ∉ y' := by
      by_cases hij : i = j
      · rw [hij]; exact hj'
      · exact K3 i hic ((K2 i hic hij).1 hiy)
    exact kk_nbhd G hsym c y y' hcy hcy' I3 I4 i hiy hiy'
  have hjc : j ∉ c := fun h => hj' (hcy' h)
  have h1 : cls G j = y \ c := by
    ext i
    rw [mem_cls, Finset.mem_sdiff]
    constructor
    · intro h
      have hy : y = insert i (G i) := by rw [← h]; exact hN j hj hjc
      have hiy : i ∈ y := by rw [hy]; exact Finset.mem_insert_self _ _
      refine ⟨hiy, fun hic => hj1' ?_⟩
      rw [hy]
      exact Finset.mem_insert_of_mem ((hsym j' i).1 (K1' i hic))
    · rintro ⟨hiy, hic⟩
      rw [← hN j hj hjc, ← hN i hiy hic]
  refine ⟨h1, ?_⟩
  rw [h1]
  ext v
  simp only [bd, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨a, ⟨hay, hac⟩, hva⟩, hv⟩
    have hvy : v ∈ y := by rw [hN a hay hac]; exact Finset.mem_insert_of_mem hva
    by_contra hvc
    exact hv ⟨hvy, hvc⟩
  · intro hvc
    exact ⟨⟨j, ⟨hj, hjc⟩, K1 v hvc⟩, fun h => h.2 hvc⟩

theorem nested {k : ℕ} (G : Fin k → Finset (Fin k)) (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (c y y' : Finset (Fin k)) (hcy : c ⊆ y) (hcy' : c ⊆ y') (hc : c ≠ y) (hc' : c ≠ y')
    (hyy : y ≠ y')
    (I3 : ∀ i j, j ∈ G i → ((i ∈ c ∧ j ∉ c) ∨ (i ∈ y ∧ j ∉ y) ↔ (i ∈ c ∧ j ∉ c) ∨ (i ∈ y' ∧ j ∉ y')))
    (I4 : ∀ i j, i ≠ j → j ∉ G i →
      ((i ∈ c ∧ j ∈ c) ∨ (i ∈ y ∧ j ∈ y) ↔ (i ∈ c ∧ j ∈ c) ∨ (i ∈ y' ∧ j ∈ y'))) :
    ∃ j j', cls G j ≠ cls G j' ∧ bd G (cls G j) = c ∧ bd G (cls G j') = c ∧
      y = c ∪ cls G j ∧ y' = c ∪ cls G j' := by
  have I3s : ∀ i j, j ∈ G i →
      ((i ∈ c ∧ j ∉ c) ∨ (i ∈ y' ∧ j ∉ y') ↔ (i ∈ c ∧ j ∉ c) ∨ (i ∈ y ∧ j ∉ y)) :=
    fun i j h => (I3 i j h).symm
  have I4s : ∀ i j, i ≠ j → j ∉ G i →
      ((i ∈ c ∧ j ∈ c) ∨ (i ∈ y' ∧ j ∈ y') ↔ (i ∈ c ∧ j ∈ c) ∨ (i ∈ y ∧ j ∈ y)) :=
    fun i j h h' => (I4 i j h h').symm
  have hex : (∃ j, j ∈ y ∧ j ∉ y') ∨ (∃ j, j ∈ y' ∧ j ∉ y) := by
    by_contra hcon
    rw [not_or] at hcon
    apply hyy
    apply Finset.Subset.antisymm
    · intro v hv; by_contra hv'; exact hcon.1 ⟨v, hv, hv'⟩
    · intro v hv; by_contra hv'; exact hcon.2 ⟨v, hv, hv'⟩
  have hboth : ∃ j j', j ∈ y ∧ j ∉ y' ∧ j' ∈ y' ∧ j' ∉ y := by
    rcases hex with ⟨j, hj, hj'⟩ | ⟨j', hj1, hj1'⟩
    · obtain ⟨j', h1, h2⟩ := kk_other G hsym c y y' hcy hcy' hc' I3 I4 j hj hj'
      exact ⟨j, j', hj, hj', h1, h2⟩
    · obtain ⟨j, h1, h2⟩ := kk_other G hsym c y' y hcy' hcy hc I3s I4s j' hj1 hj1'
      exact ⟨j, j', h1, h2, hj1, hj1'⟩
  obtain ⟨j, j', hj, hj', hj1, hj1'⟩ := hboth
  obtain ⟨e1, e2⟩ := kk_cls G hsym c y y' hcy hcy' I3 I4 j hj hj' j' hj1 hj1'
  obtain ⟨e3, e4⟩ := kk_cls G hsym c y' y hcy' hcy I3s I4s j' hj1 hj1' j hj hj'
  refine ⟨j, j', ?_, e2, e4, ?_, ?_⟩
  · intro h
    have h5 : j ∈ cls G j' := by rw [← h]; exact self_cls G j
    rw [e3] at h5
    exact hj' (Finset.mem_sdiff.1 h5).1
  · rw [e1]; exact (Finset.union_sdiff_of_subset hcy).symm
  · rw [e3]; exact (Finset.union_sdiff_of_subset hcy').symm

def Conf {k : ℕ} (G : Fin k → Finset (Fin k)) (R R' : Finset (Finset (Fin k))) : Prop :=
  R = R' ∨ ∃ i j, cls G i ≠ cls G j ∧ bd G (cls G i) = bd G (cls G j) ∧
    R = {bd G (cls G i), bd G (cls G i) ∪ cls G i} ∧
    R' = {bd G (cls G j), bd G (cls G j) ∪ cls G j}

theorem conf_nested {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (x y x' y' : Finset (Fin k)) (hxy : x ≠ y)
    (hxy' : x' ≠ y') (hs : x ⊆ y) (hs' : x' ⊆ y')
    (h : report (base G) {x, y} = report (base G) {x', y'}) : Conf G {x, y} {x', y'} := by
  obtain ⟨I1, I2, I3, I4⟩ := info G hloop hsym x y x' y' h
  have hx : x = x' := by
    ext i
    have h1 := I1 i
    constructor
    · intro hi; have h2 := hs hi; by_contra hn; tauto
    · intro hi; have h2 := hs' hi; by_contra hn; tauto
  subst hx
  by_cases hyy : y = y'
  · left; rw [hyy]
  · right
    obtain ⟨j, j', h1, h2, h3, h4, h5⟩ := nested G hsym x y y' hs hs' hxy hxy' hyy I3 I4
    refine ⟨j, j', h1, h2.trans h3.symm, ?_, ?_⟩
    · rw [h2, ← h4]
    · rw [h3, ← h5]

theorem confusable {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (x y x' y' : Finset (Fin k)) (hxy : x ≠ y)
    (hxy' : x' ≠ y')
    (h : report (base G) {x, y} = report (base G) {x', y'}) : Conf G {x, y} {x', y'} := by
  by_cases hn : ¬ x ⊆ y ∧ ¬ y ⊆ x
  · obtain ⟨I1, I2, -, -⟩ := info G hloop hsym x y x' y' h
    exact Or.inl (nn x y x' y' I1 I2 hn.1 hn.2)
  by_cases hn' : ¬ x' ⊆ y' ∧ ¬ y' ⊆ x'
  · obtain ⟨I1, I2, -, -⟩ := info G hloop hsym x' y' x y h.symm
    exact Or.inl (nn x' y' x y I1 I2 hn'.1 hn'.2).symm
  have h1 : x ⊆ y ∨ y ⊆ x := by tauto
  have h2 : x' ⊆ y' ∨ y' ⊆ x' := by tauto
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact conf_nested G hloop hsym x y x' y' hxy hxy' h1 h2 h
  · have h3 := conf_nested G hloop hsym x y y' x' hxy (Ne.symm hxy') h1 h2
      (by rw [Finset.pair_comm y' x']; exact h)
    rw [Finset.pair_comm y' x'] at h3; exact h3
  · have h3 := conf_nested G hloop hsym y x x' y' (Ne.symm hxy) hxy' h1 h2
      (by rw [Finset.pair_comm y x]; exact h)
    rw [Finset.pair_comm y x] at h3; exact h3
  · have h3 := conf_nested G hloop hsym y x y' x' (Ne.symm hxy) (Ne.symm hxy') h1 h2
      (by rw [Finset.pair_comm y x, Finset.pair_comm y' x']; exact h)
    rw [Finset.pair_comm y x, Finset.pair_comm y' x'] at h3; exact h3

theorem mem_tagset {k : ℕ} (G : Fin k → Finset (Fin k)) (A : Finset (Fin k))
    (z : Finset (Fin k) × Finset (Fin k)) :
    z ∈ tagset G A ↔ (z ∈ pins k ∧ z ∉ base G) ∧ (z.2 ∩ A).Nonempty := by
  rw [tagset, Finset.mem_filter, Finset.mem_sdiff]

theorem forced {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (i j : Fin k) (hne : cls G i ≠ cls G j)
    (hbd : bd G (cls G i) = bd G (cls G j)) (z : Finset (Fin k) × Finset (Fin k))
    (hz : z ∈ tagset G (cls G i)) :
    (∃ w ∈ ({bd G (cls G i), bd G (cls G i) ∪ cls G i} : Finset (Finset (Fin k))),
      w ∩ z.1 = z.2) ∧
    ¬ (∃ w ∈ ({bd G (cls G j), bd G (cls G j) ∪ cls G j} : Finset (Finset (Fin k))),
      w ∩ z.1 = z.2) := by
  obtain ⟨⟨hz1, hz2⟩, a, ha⟩ := (mem_tagset G _ z).1 hz
  obtain ⟨ha2, haA⟩ := Finset.mem_inter.1 ha
  constructor
  · exact ⟨_, by simp, trig G hloop hsym i z hz1 hz2 a ha2 haA⟩
  · rintro ⟨w, hw, hwz⟩
    have haw : a ∈ w := by
      have h5 : a ∈ w ∩ z.1 := by rw [hwz]; exact ha2
      exact (Finset.mem_inter.1 h5).1
    rw [← hbd] at hw
    rcases Finset.mem_insert.1 hw with hw | hw
    · rw [hw] at haw; exact bd_notMem G _ a haw haA
    · rw [Finset.mem_singleton.1 hw] at haw
      rcases Finset.mem_union.1 haw with h | h
      · exact bd_notMem G _ a h haA
      · exact hne (cls_disj G i j a haA h)

theorem hit_other {k : ℕ} (c A : Finset (Fin k)) (z : Finset (Fin k) × Finset (Fin k))
    (h : ¬ (z.2 ∩ A).Nonempty) :
    (∃ w ∈ ({c, c ∪ A} : Finset (Finset (Fin k))), w ∩ z.1 = z.2) ↔ c ∩ z.1 = z.2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro (h1 | h1)
    · exact h1
    · have hd : ∀ v ∈ A, v ∉ z.1 := by
        intro v hv hv1
        apply h
        refine ⟨v, Finset.mem_inter.2 ⟨?_, hv⟩⟩
        rw [← h1]
        exact Finset.mem_inter.2 ⟨Finset.mem_union_right _ hv, hv1⟩
      rw [← h1]
      ext v
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hv, hv1⟩; exact ⟨Or.inl hv, hv1⟩
      · rintro ⟨hv | hv, hv1⟩
        · exact ⟨hv, hv1⟩
        · exact absurd hv1 (hd v hv)
  · exact Or.inl

theorem hit_base {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (i : Fin k) (z : Finset (Fin k) × Finset (Fin k))
    (hz : z ∈ base G) :
    (∃ w ∈ ({bd G (cls G i), bd G (cls G i) ∪ cls G i} : Finset (Finset (Fin k))),
      w ∩ z.1 = z.2) ↔ bd G (cls G i) ∩ z.1 = z.2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro (h1 | h1)
    · exact h1
    · exact base_trig G hloop hsym i z hz h1
  · exact Or.inl

theorem symm_card {k : ℕ} (G : Fin k → Finset (Fin k)) (A : Finset (Fin k)) :
    ((bd G A \ (bd G A ∪ A)) ∪ ((bd G A ∪ A) \ bd G A)) = A := by
  ext v
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1 | h1, h2⟩)
    · exact absurd (Or.inl h1) h2
    · exact absurd h1 h2
    · exact h1
  · intro hv
    exact Or.inr ⟨Or.inr hv, fun h => bd_notMem G A v h hv⟩

theorem ok_ne {k : ℕ} (d : ℕ) (hd : 0 < d) (x y : Finset (Fin k))
    (hc : d ≤ ((x \ y) ∪ (y \ x)).card) : x ≠ y := by
  intro e
  rw [e] at hc
  simp at hc
  omega

theorem ok_live {k : ℕ} (G : Fin k → Finset (Fin k)) (d : ℕ) (hd : 0 < d) (A : Finset (Fin k))
    (x y : Finset (Fin k))
    (h : ({x, y} : Finset (Finset (Fin k))) = {bd G A, bd G A ∪ A})
    (hc : d ≤ ((x \ y) ∪ (y \ x)).card) : d ≤ A.card := by
  have hx : x ∈ ({bd G A, bd G A ∪ A} : Finset (Finset (Fin k))) := by rw [← h]; simp
  have hy : y ∈ ({bd G A, bd G A ∪ A} : Finset (Finset (Fin k))) := by rw [← h]; simp
  have hxy : x ≠ y := ok_ne d hd x y hc
  rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact absurd (hx.trans hy.symm) hxy
  · rw [hx, hy, symm_card] at hc; exact hc
  · rw [hx, hy, Finset.union_comm, symm_card] at hc; exact hc
  · exact absurd (hx.trans hy.symm) hxy

theorem mem_live {k : ℕ} (G : Fin k → Finset (Fin k)) (d : ℕ) (A : Finset (Fin k)) :
    A ∈ live G d ↔ (∃ i, cls G i = A) ∧ d ≤ A.card := by
  rw [live, Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

theorem sib_bound {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (d t : ℕ)
    (P : Finset (Finset (Fin k) × Finset (Fin k)))
    (read : Finset (Finset (Fin k) × Finset (Fin k)) → Finset (Finset (Fin k) × Finset (Fin k)) →
      Finset (Finset (Fin k) × Finset (Fin k)) → Finset (Finset (Fin k)) → Prop)
    (hread : ∀ R : Finset (Finset (Fin k)), ok d R →
      ∀ F : Finset (Finset (Fin k) × Finset (Fin k)), F ⊆ P → F.card < t →
        ∀ C : Finset (Finset (Fin k)),
          read (report (base G) R) F (report (P \ F) R) C ↔ (R ∩ C).Nonempty)
    (i j : Fin k) (hi : d ≤ (cls G i).card) (hj : d ≤ (cls G j).card)
    (hne : cls G i ≠ cls G j) (hbd : bd G (cls G i) = bd G (cls G j)) :
    t ≤ (P.filter (fun z => (z.2 ∩ cls G i).Nonempty)).card +
      (P.filter (fun z => (z.2 ∩ cls G j).Nonempty)).card := by
  by_contra hlt
  have hFc : (P.filter (fun z => (z.2 ∩ cls G i).Nonempty ∨ (z.2 ∩ cls G j).Nonempty)).card
      < t := by
    have h5 : (P.filter (fun z => (z.2 ∩ cls G i).Nonempty ∨ (z.2 ∩ cls G j).Nonempty)).card
        ≤ (P.filter (fun z => (z.2 ∩ cls G i).Nonempty)).card +
          (P.filter (fun z => (z.2 ∩ cls G j).Nonempty)).card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro z hz
      obtain ⟨hzP, hz'⟩ := Finset.mem_filter.1 hz
      rcases hz' with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hzP, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hzP, h⟩)
    omega
  have okR : ∀ i' : Fin k, d ≤ (cls G i').card →
      ok d {bd G (cls G i'), bd G (cls G i') ∪ cls G i'} := by
    intro i' hi'
    refine ⟨_, _, rfl, ?_⟩
    rw [symm_card]; exact hi'
  have h1 := hread _ (okR i hi) _ (Finset.filter_subset _ P) hFc
    {bd G (cls G i) ∪ cls G i}
  have h2 := hread _ (okR j hj) _ (Finset.filter_subset _ P) hFc
    {bd G (cls G i) ∪ cls G i}
  have e1 : report (base G) {bd G (cls G i), bd G (cls G i) ∪ cls G i} =
      report (base G) {bd G (cls G j), bd G (cls G j) ∪ cls G j} := by
    simp only [report]
    apply Finset.filter_congr
    intro z hz
    rw [hit_base G hloop hsym i z hz, hit_base G hloop hsym j z hz, hbd]
  have e2 : report (P \ (P.filter (fun z => (z.2 ∩ cls G i).Nonempty ∨ (z.2 ∩ cls G j).Nonempty)))
        {bd G (cls G i), bd G (cls G i) ∪ cls G i} =
      report (P \ (P.filter (fun z => (z.2 ∩ cls G i).Nonempty ∨ (z.2 ∩ cls G j).Nonempty)))
        {bd G (cls G j), bd G (cls G j) ∪ cls G j} := by
    simp only [report]
    apply Finset.filter_congr
    intro z hz
    obtain ⟨hzP, hzF⟩ := Finset.mem_sdiff.1 hz
    have hnot : ¬ ((z.2 ∩ cls G i).Nonempty ∨ (z.2 ∩ cls G j).Nonempty) :=
      fun h => hzF (Finset.mem_filter.2 ⟨hzP, h⟩)
    rw [not_or] at hnot
    rw [hit_other _ _ z hnot.1, hit_other _ _ z hnot.2, hbd]
  rw [e1, e2] at h1
  have h3 := h1.symm.trans h2
  have h4 : (({bd G (cls G i), bd G (cls G i) ∪ cls G i} : Finset (Finset (Fin k))) ∩
      {bd G (cls G i) ∪ cls G i}).Nonempty :=
    ⟨bd G (cls G i) ∪ cls G i, Finset.mem_inter.2 ⟨by simp, Finset.mem_singleton_self _⟩⟩
  obtain ⟨w, hw⟩ := h3.1 h4
  obtain ⟨hw1, hw2⟩ := Finset.mem_inter.1 hw
  rw [Finset.mem_singleton.1 hw2] at hw1
  have hiw : i ∈ bd G (cls G i) ∪ cls G i := Finset.mem_union_right _ (self_cls G i)
  rw [← hbd] at hw1
  rcases Finset.mem_insert.1 hw1 with h5 | h5
  · rw [h5] at hiw; exact bd_notMem G _ i hiw (self_cls G i)
  · have h6 := Finset.mem_singleton.1 h5
    rw [h6] at hiw
    rcases Finset.mem_union.1 hiw with h | h
    · exact bd_notMem G _ i h (self_cls G i)
    · exact hne (cls_disj G i j i (self_cls G i) h)

theorem reader_ok {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (d t : ℕ) (hd : 0 < d)
    (P : Finset (Finset (Fin k) × Finset (Fin k)))
    (T : Finset (Fin k) → Finset (Finset (Fin k) × Finset (Fin k))) (r : Finset (Fin k) → ℕ)
    (hT1 : ∀ A ∈ live G d, T A ⊆ P) (hT2 : ∀ A ∈ live G d, T A ⊆ tagset G A)
    (hT3 : ∀ A ∈ live G d, (T A).card = r A)
    (hr : ∀ A ∈ live G d, ∀ B ∈ live G d, A ≠ B → bd G A = bd G B → t ≤ r A + r B)
    (R R' : Finset (Finset (Fin k))) (hR : ok d R) (hR' : ok d R')
    (F : Finset (Finset (Fin k) × Finset (Fin k))) (hF : F.card < t)
    (e1 : report (base G) R = report (base G) R')
    (e2 : report (P \ F) R = report (P \ F) R') : R = R' := by
  obtain ⟨x, y, hRe, hxy⟩ := hR
  obtain ⟨x', y', hRe', hxy'⟩ := hR'
  rw [hRe, hRe'] at e1 e2 ⊢
  have hne : x ≠ y := ok_ne d hd x y hxy
  have hne' : x' ≠ y' := ok_ne d hd x' y' hxy'
  rcases confusable G hloop hsym x y x' y' hne hne' e1 with h | ⟨i, j, hij, hbd, h1, h2⟩
  · exact h
  · exfalso
    have hA : cls G i ∈ live G d :=
      (mem_live G d _).2 ⟨⟨i, rfl⟩, ok_live G d hd _ x y h1 hxy⟩
    have hB : cls G j ∈ live G d :=
      (mem_live G d _).2 ⟨⟨j, rfl⟩, ok_live G d hd _ x' y' h2 hxy'⟩
    rw [h1, h2] at e2
    have hsubF : T (cls G i) ∪ T (cls G j) ⊆ F := by
      intro z hz
      by_contra hzF
      have e3 := Finset.ext_iff.1 e2 z
      simp only [report, Finset.mem_filter] at e3
      rcases Finset.mem_union.1 hz with hz | hz
      · obtain ⟨f1, f2⟩ := forced G hloop hsym i j hij hbd z (hT2 _ hA hz)
        have hzPF : z ∈ P \ F := Finset.mem_sdiff.2 ⟨hT1 _ hA hz, hzF⟩
        exact f2 (e3.1 ⟨hzPF, f1⟩).2
      · obtain ⟨f1, f2⟩ := forced G hloop hsym j i (Ne.symm hij) hbd.symm z (hT2 _ hB hz)
        have hzPF : z ∈ P \ F := Finset.mem_sdiff.2 ⟨hT1 _ hB hz, hzF⟩
        exact f2 (e3.2 ⟨hzPF, f1⟩).2
    have hdisj : Disjoint (T (cls G i)) (T (cls G j)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨f1, -⟩ := forced G hloop hsym i j hij hbd z (hT2 _ hA hz1)
      obtain ⟨-, f2⟩ := forced G hloop hsym j i (Ne.symm hij) hbd.symm z (hT2 _ hB hz2)
      exact f2 f1
    have hcard := Finset.card_le_card hsubF
    rw [Finset.card_union_of_disjoint hdisj, hT3 _ hA, hT3 _ hB] at hcard
    have h5 := hr _ hA _ hB hij hbd
    omega

theorem not_edge_pair {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (u v : Fin k) (hv : v ∉ G u) : ¬ edge G {u, v} := by
  rintro ⟨a, ha, b, hb, hab⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab
  · exact hloop _ hab
  · exact hv hab
  · exact hv ((hsym u v).2 hab)
  · exact hloop _ hab

theorem nb1 {k : ℕ} (G : Fin k → Finset (Fin k)) (u : Fin k) :
    (({u} : Finset (Fin k)), ({u} : Finset (Fin k))) ∈ pins k ∧
    (({u} : Finset (Fin k)), ({u} : Finset (Fin k))) ∉ base G := by
  refine ⟨(mem_pins _).2 ⟨Or.inl (Finset.card_singleton u), Finset.Subset.refl _⟩, fun h => ?_⟩
  have h' := ((mem_base G _).1 h).2
  dsimp only at h'
  rcases h' with h0 | ⟨hc2, -⟩
  · exact Finset.singleton_ne_empty u h0
  · rw [Finset.card_singleton] at hc2; omega

theorem nb2 {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i) (u v : Fin k)
    (hv : v ∈ G u) :
    (({u, v} : Finset (Fin k)), ({u, v} : Finset (Fin k))) ∈ pins k ∧
    (({u, v} : Finset (Fin k)), ({u, v} : Finset (Fin k))) ∉ base G := by
  have huv : u ≠ v := by
    intro h; rw [h] at hv; exact hloop _ hv
  refine ⟨(mem_pins _).2 ⟨Or.inr (Finset.card_pair huv), Finset.Subset.refl _⟩, fun h => ?_⟩
  have h' := ((mem_base G _).1 h).2
  dsimp only at h'
  rcases h' with h0 | ⟨-, ⟨-, hc1⟩ | ⟨hne, -⟩⟩
  · exact Finset.insert_ne_empty _ _ h0
  · rw [Finset.card_pair huv] at hc1; omega
  · exact hne ⟨u, by simp, v, by simp, hv⟩

theorem nb3 {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (u v : Fin k) (huv : u ≠ v) (hv : v ∉ G u) :
    (({u, v} : Finset (Fin k)), ({u} : Finset (Fin k))) ∈ pins k ∧
    (({u, v} : Finset (Fin k)), ({u} : Finset (Fin k))) ∉ base G := by
  refine ⟨(mem_pins _).2 ⟨Or.inr (Finset.card_pair huv), by simp⟩, fun h => ?_⟩
  have h' := ((mem_base G _).1 h).2
  dsimp only at h'
  rcases h' with h0 | ⟨-, ⟨he, -⟩ | ⟨-, h21⟩⟩
  · exact Finset.singleton_ne_empty u h0
  · exact not_edge_pair G hloop hsym u v hv he
  · have h5 : v ∈ ({u} : Finset (Fin k)) := by rw [h21]; simp
    exact huv (Finset.mem_singleton.1 h5).symm

theorem pair_inj {k : ℕ} (a b a' b' : Fin k) (h : ({a, b} : Finset (Fin k)) = {a', b'})
    (h1 : a ≠ b') (h2 : b ≠ a') : a = a' ∧ b = b' := by
  have ha : a ∈ ({a', b'} : Finset (Fin k)) := by rw [← h]; simp
  have hb : b ∈ ({a', b'} : Finset (Fin k)) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact absurd hb h2
    · exact ⟨ha, hb⟩
  · exact absurd ha h1

theorem eq_pair {k : ℕ} (s : Finset (Fin k)) (a b : Fin k) (hs : s.card ≤ 2) (ha : a ∈ s)
    (hb : b ∈ s) (hab : a ≠ b) : s = {a, b} := by
  have hsub : ({a, b} : Finset (Fin k)) ⊆ s := by
    intro v hv
    rcases Finset.mem_insert.1 hv with hv | hv
    · rw [hv]; exact ha
    · rw [Finset.mem_singleton.1 hv]; exact hb
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact hs)).symm

theorem mem_xset {k : ℕ} (G : Fin k → Finset (Fin k)) (e : Finset (Finset (Fin k)))
    (z : Finset (Fin k) × Finset (Fin k)) :
    z ∈ xset G e ↔ (z ∈ pins k ∧ z ∉ base G) ∧ ∀ A ∈ e, (z.2 ∩ A).Nonempty := by
  rw [xset, Finset.mem_filter, Finset.mem_sdiff]

theorem x_shape {k : ℕ} (G : Fin k → Finset (Fin k)) (i j : Fin k) (hne : cls G i ≠ cls G j)
    (z : Finset (Fin k) × Finset (Fin k)) (hz1 : z ∈ pins k) (a b : Fin k) (ha : a ∈ z.2)
    (haA : a ∈ cls G i) (hb : b ∈ z.2) (hbB : b ∈ cls G j) :
    a ≠ b ∧ z = ({a, b}, {a, b}) := by
  have hab : a ≠ b := by
    intro h; rw [h] at haA; exact hne (cls_disj G i j b haA hbB)
  obtain ⟨hcard, hsub⟩ := (mem_pins z).1 hz1
  have h3 := Finset.card_le_card hsub
  have h1 : z.1 = {a, b} := eq_pair z.1 a b (by omega) (hsub ha) (hsub hb) hab
  have h2 : z.2 = {a, b} := eq_pair z.2 a b (by omega) ha hb hab
  exact ⟨hab, Prod.ext h1 h2⟩

noncomputable def g2 {k : ℕ} (p : Fin k × Fin k) : Finset (Fin k) × Finset (Fin k) :=
  ({p.1, p.2}, {p.1, p.2})

theorem x_le {k : ℕ} (G : Fin k → Finset (Fin k)) (i j : Fin k) (hne : cls G i ≠ cls G j) :
    (xset G {cls G i, cls G j}).card ≤ (cls G i).card * (cls G j).card := by
  have hsub : xset G {cls G i, cls G j} ⊆ ((cls G i) ×ˢ (cls G j)).image g2 := by
    intro z hz
    obtain ⟨⟨hz1, hz2⟩, hm⟩ := (mem_xset G _ z).1 hz
    obtain ⟨a, ha⟩ := hm (cls G i) (by simp)
    obtain ⟨b, hb⟩ := hm (cls G j) (by simp)
    obtain ⟨ha2, haA⟩ := Finset.mem_inter.1 ha
    obtain ⟨hb2, hbB⟩ := Finset.mem_inter.1 hb
    obtain ⟨-, hzeq⟩ := x_shape G i j hne z hz1 a b ha2 haA hb2 hbB
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨haA, hbB⟩, hzeq.symm⟩
  calc (xset G {cls G i, cls G j}).card ≤ (((cls G i) ×ˢ (cls G j)).image g2).card :=
        Finset.card_le_card hsub
    _ ≤ ((cls G i) ×ˢ (cls G j)).card := Finset.card_image_le
    _ = (cls G i).card * (cls G j).card := Finset.card_product _ _

theorem x_ge {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i) (i j : Fin k)
    (hne : cls G i ≠ cls G j) (hlink : cls G j ⊆ bd G (cls G i)) :
    (cls G i).card * (cls G j).card ≤ (xset G {cls G i, cls G j}).card := by
  have hinj : Set.InjOn (g2 (k := k)) (↑((cls G i) ×ˢ (cls G j)) : Set (Fin k × Fin k)) := by
    intro p hp q hq hpq
    have hp' := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    have hq' := Finset.mem_product.1 (Finset.mem_coe.1 hq)
    have h1 : ({p.1, p.2} : Finset (Fin k)) = {q.1, q.2} := congrArg Prod.fst hpq
    obtain ⟨e1, e2⟩ := pair_inj p.1 p.2 q.1 q.2 h1
      (fun h => hne (cls_disj G i j p.1 hp'.1 (by rw [h]; exact hq'.2)))
      (fun h => hne (cls_disj G i j p.2 (by rw [h]; exact hq'.1) hp'.2))
    exact Prod.ext e1 e2
  rw [← Finset.card_product, ← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨p, hp, hpz⟩ := Finset.mem_image.1 hz
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
  have hne2 : p.2 ≠ p.1 := fun h => bd_notMem G _ p.2 (hlink hp2) (by rw [h]; exact hp1)
  have hadj : p.2 ∈ G p.1 :=
    adj_of_mem G i p.1 p.2 hp1 (Finset.mem_union_right _ (hlink hp2)) hne2
  rw [← hpz]
  refine (mem_xset G _ _).2 ⟨nb2 G hloop p.1 p.2 hadj, ?_⟩
  intro A hA
  rw [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with hA | hA
  · rw [hA]; exact ⟨p.1, Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, hp1⟩⟩
  · rw [hA]
    exact ⟨p.2, Finset.mem_inter.2
      ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hp2⟩⟩

def f1 {k : ℕ} (u : Fin k) : Finset (Fin k) × Finset (Fin k) := ({u}, {u})

def f2 {k : ℕ} (e : Finset (Fin k)) : Finset (Fin k) × Finset (Fin k) := (e, e)

noncomputable def f3 {k : ℕ} (G : Fin k → Finset (Fin k)) (p : Fin k × Fin k) :
    Finset (Fin k) × Finset (Fin k) :=
  ({p.1, p.2}, if p.2 ∈ G p.1 then {p.1, p.2} else {p.1})

theorem tag_decomp {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (i : Fin k) :
    tagset G (cls G i) = ((cls G i).image f1 ∪ ((cls G i).powersetCard 2).image f2) ∪
      ((cls G i) ×ˢ (cls G i)ᶜ).image (f3 G) := by
  have hA : ∀ u ∈ cls G i, ∀ v ∈ cls G i, v ≠ u → v ∈ G u := fun u hu v hv hvu =>
    adj_of_mem G i u v hu (Finset.mem_union_left _ hv) hvu
  ext z
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_powersetCard, Finset.mem_product,
    Finset.mem_compl]
  rw [mem_tagset]
  constructor
  · rintro ⟨⟨hz1, hz2⟩, a, ha⟩
    obtain ⟨ha2, haA⟩ := Finset.mem_inter.1 ha
    obtain ⟨hcard, hsub⟩ := (mem_pins z).1 hz1
    have ha1 := hsub ha2
    have h4 := Finset.card_le_card hsub
    rcases hcard with hc | hc
    · left; left
      refine ⟨a, haA, ?_⟩
      have h1 : z.1 = {a} := by
        obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hc
        rw [hu] at ha1 ⊢
        rw [Finset.mem_singleton.1 ha1]
      have h2 : z.2 = {a} := by
        have h5 := Finset.card_pos.2 ⟨a, ha2⟩
        have h3 : z.2 = z.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [h3, h1]
      exact (Prod.ext h1 h2).symm
    · obtain ⟨w, hw1, hwa⟩ := Finset.exists_mem_ne (s := z.1) (by omega) a
      have h1 : z.1 = {a, w} := eq_pair z.1 a w (by omega) ha1 hw1 (Ne.symm hwa)
      by_cases hwA : w ∈ cls G i
      · left; right
        have hw2 : w ∈ z.2 := by
          by_contra hw2
          exact ps2 G z hz1 hz2 a w ha2 hw1 hw2 (hA a haA w hwA hwa)
        have h5 := pair_sub z.2 a w ha2 hw2 (Ne.symm hwa)
        have h2 : z.2 = z.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
        have h6 : f2 z.1 = z := Prod.ext (rfl : (f2 z.1).1 = z.1) h2.symm
        refine ⟨z.1, ⟨?_, hc⟩, h6⟩
        rw [h1]
        intro v hv
        rcases Finset.mem_insert.1 hv with hv | hv
        · rw [hv]; exact haA
        · rw [Finset.mem_singleton.1 hv]; exact hwA
      · right
        refine ⟨(a, w), ⟨haA, hwA⟩, ?_⟩
        apply Prod.ext
        · exact h1.symm
        · show (if w ∈ G a then ({a, w} : Finset (Fin k)) else {a}) = z.2
          by_cases hwG : w ∈ G a
          · rw [if_pos hwG]
            have hw2 : w ∈ z.2 := by
              by_contra hw2
              exact ps2 G z hz1 hz2 a w ha2 hw1 hw2 hwG
            exact (eq_pair z.2 a w (by omega) ha2 hw2 (Ne.symm hwa)).symm
          · rw [if_neg hwG]
            have hw2 : w ∉ z.2 := fun hw2 =>
              hwG (ps1 G hloop hsym z hz1 hz2 a w ha2 hw2 hwa)
            ext v
            rw [Finset.mem_singleton]
            constructor
            · intro hv; rw [hv]; exact ha2
            · intro hv
              have hv1 := hsub hv
              rw [h1] at hv1
              rcases Finset.mem_insert.1 hv1 with hv1 | hv1
              · exact hv1
              · rw [Finset.mem_singleton.1 hv1] at hv; exact absurd hv hw2
  · rintro ((⟨u, hu, hz⟩ | ⟨e, ⟨he, hec⟩, hz⟩) | ⟨p, ⟨hp1, hp2⟩, hz⟩)
    · rw [← hz]
      exact ⟨nb1 G u, u, Finset.mem_inter.2 ⟨Finset.mem_singleton_self u, hu⟩⟩
    · rw [← hz]
      obtain ⟨u, v, huv, he2⟩ := Finset.card_eq_two.1 hec
      rw [he2] at he ⊢
      have hu : u ∈ cls G i := he (Finset.mem_insert_self _ _)
      have hv : v ∈ cls G i := he (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact ⟨nb2 G hloop u v (hA u hu v hv (Ne.symm huv)), u,
        Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, hu⟩⟩
    · rw [← hz]
      have hne : p.1 ≠ p.2 := by
        intro h; rw [h] at hp1; exact hp2 hp1
      by_cases hG : p.2 ∈ G p.1
      · have h3 : f3 G p = ({p.1, p.2}, {p.1, p.2}) := by rw [f3, if_pos hG]
        rw [h3]
        exact ⟨nb2 G hloop p.1 p.2 hG, p.1, Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, hp1⟩⟩
      · have h3 : f3 G p = ({p.1, p.2}, {p.1}) := by rw [f3, if_neg hG]
        rw [h3]
        exact ⟨nb3 G hloop hsym p.1 p.2 hne hG, p.1,
          Finset.mem_inter.2 ⟨Finset.mem_singleton_self _, hp1⟩⟩

theorem tag_card {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (i : Fin k) :
    (tagset G (cls G i)).card =
      (cls G i).card * (k - (cls G i).card + 1) + Nat.choose (cls G i).card 2 := by
  rw [tag_decomp G hloop hsym i]
  have c1 : ((cls G i).image (f1 (k := k))).card = (cls G i).card := by
    apply Finset.card_image_of_injective
    intro u v huv
    exact Finset.singleton_injective (congrArg Prod.fst huv)
  have c2 : (((cls G i).powersetCard 2).image (f2 (k := k))).card =
      Nat.choose (cls G i).card 2 := by
    rw [Finset.card_image_of_injective _ (fun e e' h => congrArg Prod.fst h),
      Finset.card_powersetCard]
  have c3 : (((cls G i) ×ˢ (cls G i)ᶜ).image (f3 G)).card =
      (cls G i).card * (k - (cls G i).card) := by
    have hinj : Set.InjOn (f3 G) (↑((cls G i) ×ˢ (cls G i)ᶜ) : Set (Fin k × Fin k)) := by
      intro p hp q hq hpq
      have hp' := Finset.mem_product.1 (Finset.mem_coe.1 hp)
      have hq' := Finset.mem_product.1 (Finset.mem_coe.1 hq)
      have h1 : ({p.1, p.2} : Finset (Fin k)) = {q.1, q.2} := congrArg Prod.fst hpq
      obtain ⟨e1, e2⟩ := pair_inj p.1 p.2 q.1 q.2 h1
        (fun h => Finset.mem_compl.1 hq'.2 (by rw [← h]; exact hp'.1))
        (fun h => Finset.mem_compl.1 hp'.2 (by rw [h]; exact hq'.1))
      exact Prod.ext e1 e2
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_compl,
      Fintype.card_fin]
  have d1 : Disjoint ((cls G i).image (f1 (k := k)))
      (((cls G i).powersetCard 2).image (f2 (k := k))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hz1
    obtain ⟨e, he, h⟩ := Finset.mem_image.1 hz2
    have h5 : e = {u} := congrArg Prod.fst (h.trans hu.symm)
    have h6 := (Finset.mem_powersetCard.1 he).2
    rw [h5, Finset.card_singleton] at h6
    omega
  have d2 : Disjoint ((cls G i).image (f1 (k := k)) ∪
      ((cls G i).powersetCard 2).image (f2 (k := k)))
      (((cls G i) ×ˢ (cls G i)ᶜ).image (f3 G)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨p, hp, hpz⟩ := Finset.mem_image.1 hz2
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    have hp2' := Finset.mem_compl.1 hp2
    have hne : p.1 ≠ p.2 := by
      intro h; rw [h] at hp1; exact hp2' hp1
    rcases Finset.mem_union.1 hz1 with hz1 | hz1
    · obtain ⟨u, -, h⟩ := Finset.mem_image.1 hz1
      have h5 : ({u} : Finset (Fin k)) = {p.1, p.2} := congrArg Prod.fst (h.trans hpz.symm)
      have h6 := congrArg Finset.card h5
      rw [Finset.card_singleton, Finset.card_pair hne] at h6
      omega
    · obtain ⟨e, he, h⟩ := Finset.mem_image.1 hz1
      have h5 : e = {p.1, p.2} := congrArg Prod.fst (h.trans hpz.symm)
      have h6 := (Finset.mem_powersetCard.1 he).1
      rw [h5] at h6
      exact hp2' (h6 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, c1, c2, c3]
  have h7 : (cls G i).card * (k - (cls G i).card + 1) =
      (cls G i).card * (k - (cls G i).card) + (cls G i).card := Nat.mul_succ _ _
  omega

theorem mem_links {k : ℕ} (G : Fin k → Finset (Fin k)) (d : ℕ) (e : Finset (Finset (Fin k))) :
    e ∈ links G d ↔ (e ⊆ live G d ∧ e.card = 2) ∧ ∀ A ∈ e, ∀ B ∈ e, A ≠ B → B ⊆ bd G A := by
  rw [links, Finset.mem_filter, Finset.mem_powersetCard]

theorem link_pair {k : ℕ} (G : Fin k → Finset (Fin k)) (d : ℕ) (e : Finset (Finset (Fin k)))
    (he : e ∈ links G d) :
    ∃ i j, cls G i ≠ cls G j ∧ e = {cls G i, cls G j} ∧ cls G j ⊆ bd G (cls G i) := by
  obtain ⟨⟨hsub, hc⟩, hl⟩ := (mem_links G d e).1 he
  obtain ⟨A, B, hAB, hE⟩ := Finset.card_eq_two.1 hc
  have hAe : A ∈ e := by rw [hE]; exact Finset.mem_insert_self _ _
  have hBe : B ∈ e := by rw [hE]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨⟨i, hi⟩, -⟩ := (mem_live G d A).1 (hsub hAe)
  obtain ⟨⟨j, hj⟩, -⟩ := (mem_live G d B).1 (hsub hBe)
  subst hi; subst hj
  exact ⟨i, j, hAB, hE, hl _ hAe _ hBe hAB⟩

theorem link_disj {k : ℕ} (G : Fin k → Finset (Fin k)) (d : ℕ) (e e' : Finset (Finset (Fin k)))
    (he : e ∈ links G d) (he' : e' ∈ links G d) (hne : e ≠ e')
    (z : Finset (Fin k) × Finset (Fin k)) (hz : z ∈ pins k)
    (h1 : ∀ A ∈ e, (z.2 ∩ A).Nonempty) (h2 : ∀ A ∈ e', (z.2 ∩ A).Nonempty) : False := by
  obtain ⟨⟨hsub, hc⟩, -⟩ := (mem_links G d e).1 he
  obtain ⟨⟨hsub', hc'⟩, -⟩ := (mem_links G d e').1 he'
  have hex : ∃ C ∈ e', C ∉ e := by
    by_contra hcon
    apply hne
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro C hC; by_contra hCe; exact hcon ⟨C, hC, hCe⟩
    · omega
  obtain ⟨C, hC, hCe⟩ := hex
  obtain ⟨A, B, hAB, hE⟩ := Finset.card_eq_two.1 hc
  have hAe : A ∈ e := by rw [hE]; exact Finset.mem_insert_self _ _
  have hBe : B ∈ e := by rw [hE]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨⟨i, hi⟩, -⟩ := (mem_live G d A).1 (hsub hAe)
  obtain ⟨⟨j, hj⟩, -⟩ := (mem_live G d B).1 (hsub hBe)
  obtain ⟨⟨l, hl⟩, -⟩ := (mem_live G d C).1 (hsub' hC)
  obtain ⟨a, ha⟩ := h1 A hAe
  obtain ⟨b, hb⟩ := h1 B hBe
  obtain ⟨c, hc3⟩ := h2 C hC
  subst hi; subst hj; subst hl
  rw [Finset.mem_inter] at ha hb hc3
  have hab : a ≠ b := by
    intro h; rw [h] at ha; exact hAB (cls_disj G i j b ha.2 hb.2)
  have hca : c ≠ a := by
    intro h; rw [h] at hc3
    exact hCe (by rw [cls_disj G l i a hc3.2 ha.2]; exact hAe)
  have hcb : c ≠ b := by
    intro h; rw [h] at hc3
    exact hCe (by rw [cls_disj G l j b hc3.2 hb.2]; exact hBe)
  obtain ⟨hcard, hsubz⟩ := (mem_pins z).1 hz
  have h4 := Finset.card_le_card hsubz
  rcases two_elts z.2 a b c (by omega) ha.1 hb.1 hab hc3.1 with h | h
  · exact hca h
  · exact hcb h

theorem adj_classes {k : ℕ} (G : Fin k → Finset (Fin k)) (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (i j a b : Fin k) (ha : a ∈ cls G i) (hb : b ∈ cls G j) (hne : cls G i ≠ cls G j)
    (hab : b ∈ G a) : cls G j ⊆ bd G (cls G i) := by
  intro b' hb'
  have h1 := (mem_cls G j b).1 hb
  have h2 := (mem_cls G j b').1 hb'
  have h3 : a ∈ insert b' (G b') := by
    rw [← h2, h1]; exact Finset.mem_insert_of_mem ((hsym a b).1 hab)
  have hnb : b' ∉ cls G i := fun h => hne (cls_disj G i j b' h hb')
  rw [bd, Finset.mem_sdiff, Finset.mem_biUnion]
  refine ⟨⟨a, ha, ?_⟩, hnb⟩
  rcases Finset.mem_insert.1 h3 with h | h
  · rw [h] at ha; exact absurd ha hnb
  · exact (hsym b' a).1 h

theorem point {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (d : ℕ) (z : Finset (Fin k) × Finset (Fin k))
    (hz1 : z ∈ pins k) (hz2 : z ∉ base G) :
    ((live G d).filter (fun A => (z.2 ∩ A).Nonempty)).card ≤
      1 + ((links G d).filter (fun e => ∀ A ∈ e, (z.2 ∩ A).Nonempty)).card := by
  by_cases h : ((live G d).filter (fun A => (z.2 ∩ A).Nonempty)).card ≤ 1
  · omega
  · have h' : 1 < ((live G d).filter (fun A => (z.2 ∩ A).Nonempty)).card := by omega
    obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.1 h'
    obtain ⟨hAl, a, ha⟩ := Finset.mem_filter.1 hA
    obtain ⟨hBl, b, hb⟩ := Finset.mem_filter.1 hB
    obtain ⟨⟨i, hi⟩, -⟩ := (mem_live G d A).1 hAl
    obtain ⟨⟨j, hj⟩, -⟩ := (mem_live G d B).1 hBl
    subst hi; subst hj
    obtain ⟨ha2, haA⟩ := Finset.mem_inter.1 ha
    obtain ⟨hb2, hbB⟩ := Finset.mem_inter.1 hb
    obtain ⟨hab, hzeq⟩ := x_shape G i j hAB z hz1 a b ha2 haA hb2 hbB
    obtain ⟨hcard, hsubz⟩ := (mem_pins z).1 hz1
    have h4 := Finset.card_le_card hsubz
    have hsub2 : (live G d).filter (fun A => (z.2 ∩ A).Nonempty) ⊆ {cls G i, cls G j} := by
      intro C hC
      obtain ⟨hCl, c, hc⟩ := Finset.mem_filter.1 hC
      obtain ⟨⟨l, hl⟩, -⟩ := (mem_live G d C).1 hCl
      obtain ⟨hc2, hcC⟩ := Finset.mem_inter.1 hc
      rw [← hl] at hcC ⊢
      rcases two_elts z.2 a b c (by omega) ha2 hb2 hab hc2 with h5 | h5
      · rw [h5] at hcC; rw [cls_disj G l i a hcC haA]; exact Finset.mem_insert_self _ _
      · rw [h5] at hcC; rw [cls_disj G l j b hcC hbB]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h6 := (Finset.card_le_card hsub2).trans Finset.card_le_two
    have hlink : ({cls G i, cls G j} : Finset (Finset (Fin k))) ∈
        (links G d).filter (fun e => ∀ A ∈ e, (z.2 ∩ A).Nonempty) := by
      refine Finset.mem_filter.2 ⟨(mem_links G d _).2 ⟨⟨?_, Finset.card_pair hAB⟩, ?_⟩, ?_⟩
      · intro C hC
        rcases Finset.mem_insert.1 hC with hC | hC
        · rw [hC]; exact hAl
        · rw [Finset.mem_singleton.1 hC]; exact hBl
      · intro X hX Y hY hXY
        rw [Finset.mem_insert, Finset.mem_singleton] at hX hY
        rcases hX with hX | hX <;> rcases hY with hY | hY
        · exact absurd (hX.trans hY.symm) hXY
        · rw [hX, hY]
          exact adj_classes G hsym i j a b haA hbB hAB
            (ps1 G hloop hsym z hz1 hz2 a b ha2 hb2 (Ne.symm hab))
        · rw [hX, hY]
          exact adj_classes G hsym j i b a hbB haA (Ne.symm hAB)
            (ps1 G hloop hsym z hz1 hz2 b a hb2 ha2 hab)
        · exact absurd (hX.trans hY.symm) hXY
      · intro C hC
        rcases Finset.mem_insert.1 hC with hC | hC
        · rw [hC]; exact ⟨a, ha⟩
        · rw [Finset.mem_singleton.1 hC]; exact ⟨b, hb⟩
    have h7 := Finset.card_pos.2 ⟨_, hlink⟩
    omega

theorem forward {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (d t budget : ℕ)
    (P : Finset (Finset (Fin k) × Finset (Fin k))) (hP : P ⊆ pins k \ base G)
    (hPc : P.card ≤ budget)
    (read : Finset (Finset (Fin k) × Finset (Fin k)) → Finset (Finset (Fin k) × Finset (Fin k)) →
      Finset (Finset (Fin k) × Finset (Fin k)) → Finset (Finset (Fin k)) → Prop)
    (hread : ∀ R : Finset (Finset (Fin k)), ok d R →
      ∀ F : Finset (Finset (Fin k) × Finset (Fin k)), F ⊆ P → F.card < t →
        ∀ C : Finset (Finset (Fin k)),
          read (report (base G) R) F (report (P \ F) R) C ↔ (R ∩ C).Nonempty) :
    ∃ (r : Finset (Fin k) → Nat) (m : Finset (Finset (Fin k)) → Nat),
      (∀ A ∈ live G d, r A ≤ A.card * (k - A.card + 1) + Nat.choose A.card 2) ∧
      (∀ A ∈ live G d, ∀ B ∈ live G d, A ≠ B → bd G A = bd G B → t ≤ r A + r B) ∧
      (∀ e ∈ links G d, m e ≤ e.prod (fun A => A.card)) ∧
      (∀ A ∈ live G d, ((links G d).filter (fun e => A ∈ e)).sum m ≤ r A) ∧
      (live G d).sum r ≤ budget + (links G d).sum m := by
  have hPp : ∀ z ∈ P, z ∈ pins k ∧ z ∉ base G := fun z hz => Finset.mem_sdiff.1 (hP hz)
  refine ⟨fun A => (P.filter (fun z => (z.2 ∩ A).Nonempty)).card,
    fun e => (P.filter (fun z => ∀ A ∈ e, (z.2 ∩ A).Nonempty)).card, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨⟨i, hi⟩, -⟩ := (mem_live G d A).1 hA
    subst hi
    rw [← tag_card G hloop hsym i]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hzP, hm⟩ := Finset.mem_filter.1 hz
    exact (mem_tagset G _ z).2 ⟨hPp z hzP, hm⟩
  · intro A hA B hB hAB hbd
    obtain ⟨⟨i, hi⟩, hdi⟩ := (mem_live G d A).1 hA
    obtain ⟨⟨j, hj⟩, hdj⟩ := (mem_live G d B).1 hB
    subst hi; subst hj
    exact sib_bound G hloop hsym d t P read hread i j hdi hdj hAB hbd
  · intro e he
    obtain ⟨i, j, hij, hE, -⟩ := link_pair G d e he
    rw [hE, Finset.prod_pair hij]
    refine le_trans (Finset.card_le_card ?_) (x_le G i j hij)
    intro z hz
    obtain ⟨hzP, hm⟩ := Finset.mem_filter.1 hz
    exact (mem_xset G _ z).2 ⟨hPp z hzP, hm⟩
  · intro A hA
    have hdisj : (↑((links G d).filter (fun e => A ∈ e)) : Set (Finset (Finset (Fin k)))).PairwiseDisjoint
        (fun e => P.filter (fun z => ∀ B ∈ e, (z.2 ∩ B).Nonempty)) := by
      intro e he e' he' hne
      show Disjoint (P.filter (fun z => ∀ B ∈ e, (z.2 ∩ B).Nonempty))
        (P.filter (fun z => ∀ B ∈ e', (z.2 ∩ B).Nonempty))
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨hzP, hm⟩ := Finset.mem_filter.1 hz
      obtain ⟨-, hm'⟩ := Finset.mem_filter.1 hz'
      exact link_disj G d e e' (Finset.mem_filter.1 (Finset.mem_coe.1 he)).1
        (Finset.mem_filter.1 (Finset.mem_coe.1 he')).1 hne z (hPp z hzP).1 hm hm'
    have h9 := Finset.card_biUnion hdisj
    show ((links G d).filter (fun e => A ∈ e)).sum
      (fun e => (P.filter (fun z => ∀ B ∈ e, (z.2 ∩ B).Nonempty)).card) ≤ _
    rw [← h9]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨e, he, hze⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨hzP, hm⟩ := Finset.mem_filter.1 hze
    exact Finset.mem_filter.2 ⟨hzP, hm A (Finset.mem_filter.1 he).2⟩
  · show (live G d).sum (fun A => (P.filter (fun z => (z.2 ∩ A).Nonempty)).card) ≤
      budget + (links G d).sum (fun e => (P.filter (fun z => ∀ A ∈ e, (z.2 ∩ A).Nonempty)).card)
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_comm (s := links G d)]
    have hpt : ∀ z ∈ P, (∑ A ∈ live G d, if (z.2 ∩ A).Nonempty then 1 else 0) ≤
        1 + ∑ e ∈ links G d, if (∀ A ∈ e, (z.2 ∩ A).Nonempty) then 1 else 0 := by
      intro z hz
      have h8 := point G hloop hsym d z (hPp z hz).1 (hPp z hz).2
      simp only [Finset.card_filter] at h8
      exact h8
    have h8 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h8
    omega

theorem dbl {k : ℕ} (G : Fin k → Finset (Fin k)) (d : ℕ) (m : Finset (Finset (Fin k)) → ℕ) :
    (live G d).sum (fun A => ((links G d).filter (fun e => A ∈ e)).sum m) =
      2 * (links G d).sum m := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨⟨hsub, hc⟩, -⟩ := (mem_links G d e).1 he
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have h1 : (live G d).filter (fun A => A ∈ e) = e := by
    ext A
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  rw [h1, hc]

theorem backward {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (d t budget : ℕ) (hd : 0 < d)
    (r : Finset (Fin k) → Nat) (m : Finset (Finset (Fin k)) → Nat)
    (h1 : ∀ A ∈ live G d, r A ≤ A.card * (k - A.card + 1) + Nat.choose A.card 2)
    (h2 : ∀ A ∈ live G d, ∀ B ∈ live G d, A ≠ B → bd G A = bd G B → t ≤ r A + r B)
    (h3 : ∀ e ∈ links G d, m e ≤ e.prod (fun A => A.card))
    (h4 : ∀ A ∈ live G d, ((links G d).filter (fun e => A ∈ e)).sum m ≤ r A)
    (h5 : (live G d).sum r ≤ budget + (links G d).sum m) :
    ∃ P : Finset (Finset (Fin k) × Finset (Fin k)), P ⊆ pins k \ base G ∧ P.card ≤ budget ∧
      ∃ read : Finset (Finset (Fin k) × Finset (Fin k)) → Finset (Finset (Fin k) × Finset (Fin k)) →
          Finset (Finset (Fin k) × Finset (Fin k)) → Finset (Finset (Fin k)) → Prop,
        ∀ R : Finset (Finset (Fin k)), ok d R → ∀ F : Finset (Finset (Fin k) × Finset (Fin k)),
          F ⊆ P → F.card < t →
          ∀ C : Finset (Finset (Fin k)),
            read (report (base G) R) F (report (P \ F) R) C ↔ (R ∩ C).Nonempty := by
  have hS : ∀ e, ∃ S : Finset (Finset (Fin k) × Finset (Fin k)),
      e ∈ links G d → S ⊆ xset G e ∧ S.card = m e := by
    intro e
    by_cases he : e ∈ links G d
    · obtain ⟨i, j, hij, hE, hl⟩ := link_pair G d e he
      have h6 := h3 e he
      rw [hE, Finset.prod_pair hij] at h6
      have h7 := x_ge G hloop i j hij hl
      obtain ⟨S, hS1, hS2⟩ := Finset.exists_subset_card_eq (h6.trans h7)
      exact ⟨S, fun _ => ⟨by rw [hE]; exact hS1, by rw [hE]; exact hS2⟩⟩
    · exact ⟨∅, fun h => absurd h he⟩
  choose S hS using hS
  have hU1 : ∀ A ∈ live G d, ((links G d).filter (fun e => A ∈ e)).biUnion S ⊆ tagset G A := by
    intro A hA z hz
    obtain ⟨e, he, hze⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨hel, hAe⟩ := Finset.mem_filter.1 he
    obtain ⟨hzp, hm⟩ := (mem_xset G e z).1 ((hS e hel).1 hze)
    exact (mem_tagset G A z).2 ⟨hzp, hm A hAe⟩
  have hU2 : ∀ A ∈ live G d, (((links G d).filter (fun e => A ∈ e)).biUnion S).card =
      ((links G d).filter (fun e => A ∈ e)).sum m := by
    intro A hA
    have hdisj : (↑((links G d).filter (fun e => A ∈ e)) :
        Set (Finset (Finset (Fin k)))).PairwiseDisjoint S := by
      intro e he e' he' hne
      show Disjoint (S e) (S e')
      rw [Finset.disjoint_left]
      intro z hz hz'
      have hel := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).1
      have hel' := (Finset.mem_filter.1 (Finset.mem_coe.1 he')).1
      obtain ⟨hzp, hm⟩ := (mem_xset G e z).1 ((hS e hel).1 hz)
      obtain ⟨-, hm'⟩ := (mem_xset G e' z).1 ((hS e' hel').1 hz')
      exact link_disj G d e e' hel hel' hne z hzp.1 hm hm'
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro e he
    exact (hS e (Finset.mem_filter.1 he).1).2
  have hT : ∀ A, ∃ T : Finset (Finset (Fin k) × Finset (Fin k)), A ∈ live G d →
      ((links G d).filter (fun e => A ∈ e)).biUnion S ⊆ T ∧ T ⊆ tagset G A ∧ T.card = r A := by
    intro A
    by_cases hA : A ∈ live G d
    · obtain ⟨⟨i, hi⟩, -⟩ := (mem_live G d A).1 hA
      have hcap := h1 A hA
      have htc := tag_card G hloop hsym i
      rw [hi] at htc
      obtain ⟨T, hT1, hT2, hT3⟩ := Finset.exists_subsuperset_card_eq (n := r A) (hU1 A hA)
        (by rw [hU2 A hA]; exact h4 A hA) (by rw [htc]; exact hcap)
      exact ⟨T, fun _ => ⟨hT1, hT2, hT3⟩⟩
    · exact ⟨∅, fun h => absurd h hA⟩
  choose T hT using hT
  have hsm : (links G d).sum (fun e => (S e).card) = (links G d).sum m :=
    Finset.sum_congr rfl (fun e he => (hS e he).2)
  have hD : (live G d).sum (fun A => (T A \ ((links G d).filter (fun e => A ∈ e)).biUnion S).card)
      + (live G d).sum (fun A => ((links G d).filter (fun e => A ∈ e)).sum m) =
      (live G d).sum r := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A hA
    have h6 := Finset.card_sdiff_add_card_eq_card (hT A hA).1
    rw [hU2 A hA, (hT A hA).2.2] at h6
    exact h6
  have hdbl := dbl G d m
  refine ⟨(live G d).biUnion T, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨A, hA, hzA⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨hzp, -⟩ := (mem_tagset G A z).1 ((hT A hA).2.1 hzA)
    exact Finset.mem_sdiff.2 hzp
  · have hsub : (live G d).biUnion T ⊆ (links G d).biUnion S ∪ (live G d).biUnion
        (fun A => T A \ ((links G d).filter (fun e => A ∈ e)).biUnion S) := by
      intro z hz
      obtain ⟨A, hA, hzA⟩ := Finset.mem_biUnion.1 hz
      by_cases hzU : z ∈ ((links G d).filter (fun e => A ∈ e)).biUnion S
      · obtain ⟨e, he, hze⟩ := Finset.mem_biUnion.1 hzU
        exact Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨e, (Finset.mem_filter.1 he).1, hze⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨A, hA, Finset.mem_sdiff.2 ⟨hzA, hzU⟩⟩)
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le ((links G d).biUnion S) ((live G d).biUnion
        (fun A => T A \ ((links G d).filter (fun e => A ∈ e)).biUnion S))
    have hc3 : ((links G d).biUnion S).card ≤ (links G d).sum (fun e => (S e).card) :=
      Finset.card_biUnion_le
    have hc4 : ((live G d).biUnion
        (fun A => T A \ ((links G d).filter (fun e => A ∈ e)).biUnion S)).card ≤
        (live G d).sum (fun A => (T A \ ((links G d).filter (fun e => A ∈ e)).biUnion S).card) :=
      Finset.card_biUnion_le
    linarith
  · refine ⟨fun a b c C => ∃ (R : Finset (Finset (Fin k)))
        (F : Finset (Finset (Fin k) × Finset (Fin k))), ok d R ∧ F ⊆ (live G d).biUnion T ∧
        F.card < t ∧ a = report (base G) R ∧ b = F ∧
        c = report ((live G d).biUnion T \ F) R ∧ (R ∩ C).Nonempty, ?_⟩
    intro R hR F hF hFc C
    constructor
    · rintro ⟨R', F', hR', hF', hFc', e1, e2, e3, hne⟩
      subst e2
      have hRR : R = R' := reader_ok G hloop hsym d t hd _ T r
        (fun A hA => Finset.subset_biUnion_of_mem T hA) (fun A hA => (hT A hA).2.1)
        (fun A hA => (hT A hA).2.2) h2 R R' hR hR' F hFc e1 e3
      rw [hRR]; exact hne
    · intro hne
      exact ⟨R, F, hR, hF, hFc, rfl, rfl, rfl, hne⟩

theorem main {k : ℕ} (G : Fin k → Finset (Fin k)) (hloop : ∀ i, i ∉ G i)
    (hsym : ∀ i j, j ∈ G i ↔ i ∈ G j) (d t budget : ℕ) (hd : 0 < d) (ht : 0 < t) :
    (∃ P : Finset (Finset (Fin k) × Finset (Fin k)), P ⊆ pins k \ base G ∧ P.card ≤ budget ∧
      ∃ read : Finset (Finset (Fin k) × Finset (Fin k)) → Finset (Finset (Fin k) × Finset (Fin k)) →
          Finset (Finset (Fin k) × Finset (Fin k)) → Finset (Finset (Fin k)) → Prop,
        ∀ R : Finset (Finset (Fin k)), ok d R → ∀ F : Finset (Finset (Fin k) × Finset (Fin k)),
          F ⊆ P → F.card < t →
          ∀ C : Finset (Finset (Fin k)),
            read (report (base G) R) F (report (P \ F) R) C ↔ (R ∩ C).Nonempty) ↔
    ∃ (r : Finset (Fin k) → Nat) (m : Finset (Finset (Fin k)) → Nat),
      (∀ A ∈ live G d, r A ≤ A.card * (k - A.card + 1) + Nat.choose A.card 2) ∧
      (∀ A ∈ live G d, ∀ B ∈ live G d, A ≠ B → bd G A = bd G B → t ≤ r A + r B) ∧
      (∀ e ∈ links G d, m e ≤ e.prod (fun A => A.card)) ∧
      (∀ A ∈ live G d, ((links G d).filter (fun e => A ∈ e)).sum m ≤ r A) ∧
      (live G d).sum r ≤ budget + (links G d).sum m := by
  constructor
  · rintro ⟨P, hP, hPc, read, hread⟩
    exact forward G hloop hsym d t budget P hP hPc read hread
  · rintro ⟨r, m, h1, h2, h3, h4, h5⟩
    exact backward G hloop hsym d t budget hd r m h1 h2 h3 h4 h5

end PEqualNP.Outside.L_lib_2107

theorem PEqualNP.Outside.L_lib_2107 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat,
  let W := Finset (Fin k)
  ∀ G : Fin k → W, (∀ i, i ∉ G i) → (∀ i j, j ∈ G i ↔ i ∈ G j) →
  let pins := (Finset.univ : Finset (W × W)).filter (fun z =>
    (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1)
  let edge := fun (e : W) => ∃ i ∈ e, ∃ j ∈ e, j ∈ G i
  let base := pins.filter (fun z => z.2 = ∅ ∨ (z.1.card = 2 ∧
    ((edge z.1 ∧ z.2.card = 1) ∨ (¬ edge z.1 ∧ z.2 = z.1))))
  let report := fun (P : Finset (W × W)) (R : Finset W) =>
    P.filter (fun z => ∃ w ∈ R, w ∩ z.1 = z.2)
  let cls := fun (i : Fin k) =>
    Finset.univ.filter (fun j => insert i (G i) = insert j (G j))
  let classes := Finset.univ.image cls
  let ext := fun (A : W) => A.biUnion G \ A
  ∀ d t budget : Nat, 0 < d → 0 < t →
    let live := classes.filter (fun A => d ≤ A.card)
    let ok := fun (R : Finset W) =>
      ∃ x y : W, R = {x,y} ∧ d ≤ ((x \ y) ∪ (y \ x)).card
    let links := (live.powersetCard 2).filter (fun e =>
      ∀ A ∈ e, ∀ B ∈ e, A ≠ B → B ⊆ ext A)
    (∃ P : Finset (W × W), P ⊆ pins \ base ∧ P.card ≤ budget ∧
      ∃ read : Finset (W × W) → Finset (W × W) → Finset (W × W) → Finset W → Prop,
        ∀ R : Finset W, ok R → ∀ F : Finset (W × W), F ⊆ P → F.card < t →
          ∀ C : Finset W, read (report base R) F (report (P \ F) R) C ↔ (R ∩ C).Nonempty) ↔
    ∃ (r : W → Nat) (m : Finset W → Nat),
      (∀ A ∈ live, r A ≤ A.card * (k - A.card + 1) + Nat.choose A.card 2) ∧
      (∀ A ∈ live, ∀ B ∈ live, A ≠ B → ext A = ext B → t ≤ r A + r B) ∧
      (∀ e ∈ links, m e ≤ e.prod (fun A => A.card)) ∧
      (∀ A ∈ live, (links.filter (fun e => A ∈ e)).sum m ≤ r A) ∧
      live.sum r ≤ budget + links.sum m) := by
  intro k W G hloop hsym pins edge base report cls classes ext d t budget hd ht live ok links
  exact PEqualNP.Outside.L_lib_2107.main G hloop hsym d t budget hd ht
