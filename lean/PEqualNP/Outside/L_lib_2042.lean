import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_2042_aux

section Main
open Classical
variable {k : ℕ}

abbrev Pin (k : ℕ) := Finset (Fin k) × Finset (Fin k)

def Mt (x y : Finset (Fin k)) (p : Pin k) : Prop :=
  x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2

noncomputable def Dset (P : Finset (Pin k)) (x y x' y' : Finset (Fin k)) : Finset (Pin k) :=
  P.filter (fun p => ¬ (Mt x y p ↔ Mt x' y' p))

def Sep (d t : ℕ) (P : Finset (Pin k)) : Prop :=
  ∀ x y x' y' : Finset (Fin k), d ≤ ((x \ y) ∪ (y \ x)).card → d ≤ ((x' \ y') ∪ (y' \ x')).card →
    ¬ ((x = x' ∧ y = y') ∨ (x = y' ∧ y = x')) → t ≤ (Dset P x y x' y').card

theorem works_iff (d t : ℕ) (P : Finset (Pin k)) :
    (∃ read : Finset (Pin k) → Finset (Pin k) → Finset (Finset (Fin k)) → Prop,
      ∀ x y : Finset (Fin k), d ≤ ((x \ y) ∪ (y \ x)).card →
        ∀ F : Finset (Pin k), F ⊆ P → F.card < t →
          ∀ C : Finset (Finset (Fin k)),
            read F ((P \ F).filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2)) C ↔ x ∈ C ∨ y ∈ C)
    ↔ Sep d t P := by
  constructor
  · rintro ⟨read, hr⟩ x y x' y' hxy hxy' hne
    by_contra hlt
    push Not at hlt
    have hFP : Dset P x y x' y' ⊆ P := Finset.filter_subset _ _
    have hyes : (P \ Dset P x y x' y').filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2) =
        (P \ Dset P x y x' y').filter (fun p => x' ∩ p.1 = p.2 ∨ y' ∩ p.1 = p.2) := by
      apply Finset.filter_congr
      intro p hp
      simp only [Finset.mem_sdiff, Dset, Finset.mem_filter, not_and, not_not] at hp
      exact hp.2 hp.1
    have h1 := hr x y hxy _ hFP hlt
    have h2 := hr x' y' hxy' _ hFP hlt
    rw [hyes] at h1
    have key : ∀ C, (x ∈ C ∨ y ∈ C) ↔ (x' ∈ C ∨ y' ∈ C) := fun C => (h1 C).symm.trans (h2 C)
    apply hne
    have c1 := (key {x}).mp (Or.inl (Finset.mem_singleton_self _))
    have c2 := (key {y}).mp (Or.inr (Finset.mem_singleton_self _))
    have c3 := (key {x'}).mpr (Or.inl (Finset.mem_singleton_self _))
    have c4 := (key {y'}).mpr (Or.inr (Finset.mem_singleton_self _))
    simp only [Finset.mem_singleton] at c1 c2 c3 c4
    rcases c1 with c1 | c1
    · rcases c2 with c2 | c2
      · left; refine ⟨c1.symm, ?_⟩
        rcases c4 with c4 | c4
        · rw [← c4, ← c1, c2]
        · exact c4
      · left; exact ⟨c1.symm, c2.symm⟩
    · rcases c2 with c2 | c2
      · right; exact ⟨c1.symm, c2.symm⟩
      · right; refine ⟨c1.symm, ?_⟩
        rcases c3 with c3 | c3
        · rw [← c3, ← c2, c1]
        · exact c3
  · intro hS
    refine ⟨fun F yes C => ∃ x y : Finset (Fin k), d ≤ ((x \ y) ∪ (y \ x)).card ∧
      (P \ F).filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2) = yes ∧ (x ∈ C ∨ y ∈ C), ?_⟩
    intro x y hxy F hFP hFt C
    constructor
    · rintro ⟨x', y', hxy', heq, hC⟩
      have hsub : Dset P x' y' x y ⊆ F := by
        intro p hp
        simp only [Dset, Finset.mem_filter] at hp
        by_contra hpF
        apply hp.2
        have h3 : p ∈ (P \ F).filter (fun p => x' ∩ p.1 = p.2 ∨ y' ∩ p.1 = p.2) ↔
            p ∈ (P \ F).filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_sdiff] at h3
        unfold Mt
        constructor
        · intro h; exact (h3.mp ⟨⟨hp.1, hpF⟩, h⟩).2
        · intro h; exact (h3.mpr ⟨⟨hp.1, hpF⟩, h⟩).2
      have hcard := Finset.card_le_card hsub
      by_cases hsame : (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)
      · rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hC
        · exact hC.symm
      · have := hS x' y' x y hxy' hxy hsame
        omega
    · intro hC
      exact ⟨x, y, hxy, rfl, hC⟩

theorem inter_eq_iff {z e a : Finset (Fin k)} (ha : a ⊆ e) :
    z ∩ e = a ↔ ∀ i ∈ e, (i ∈ z ↔ i ∈ a) := by
  constructor
  · rintro rfl i hi
    simp only [Finset.mem_inter, hi, and_true]
  · intro h
    ext i
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2⟩; exact (h i h2).mp h1
    · intro hi; exact ⟨(h i (ha hi)).mpr hi, ha hi⟩

theorem inter_congr' {z z' e : Finset (Fin k)} (h : ∀ i ∈ e, (i ∈ z ↔ i ∈ z')) :
    z ∩ e = z' ∩ e := by
  ext i
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(h i h2).mp h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(h i h2).mpr h1, h2⟩

theorem Mt_congr {x y x' y' : Finset (Fin k)} (p : Pin k)
    (h : ∀ i ∈ p.1, (i ∈ x ↔ i ∈ x') ∧ (i ∈ y ↔ i ∈ y')) : (Mt x y p ↔ Mt x' y' p) := by
  unfold Mt
  rw [inter_congr' (fun i hi => (h i hi).1), inter_congr' (fun i hi => (h i hi).2)]

theorem Mt_pair {x y a : Finset (Fin k)} {v w : Fin k} (ha : a ⊆ {v, w}) :
    Mt x y ({v, w}, a) ↔ (((v ∈ x ↔ v ∈ a) ∧ (w ∈ x ↔ w ∈ a)) ∨
      ((v ∈ y ↔ v ∈ a) ∧ (w ∈ y ↔ w ∈ a))) := by
  unfold Mt
  dsimp only
  rw [inter_eq_iff ha, inter_eq_iff ha]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]

theorem Mt_pair_inter {x y z : Finset (Fin k)} {v w : Fin k} :
    Mt x y ({v, w}, z ∩ {v, w}) ↔ (((v ∈ x ↔ v ∈ z) ∧ (w ∈ x ↔ w ∈ z)) ∨
      ((v ∈ y ↔ v ∈ z) ∧ (w ∈ y ↔ w ∈ z))) := by
  rw [Mt_pair Finset.inter_subset_right]
  have h1 : v ∈ z ∩ {v, w} ↔ v ∈ z := by simp
  have h2 : w ∈ z ∩ {v, w} ↔ w ∈ z := by simp
  rw [h1, h2]

theorem Mt_one {x y : Finset (Fin k)} (u : Fin k) :
    Mt x y ({u}, {u}) ↔ (u ∈ x ∨ u ∈ y) := by
  unfold Mt
  dsimp only
  rw [inter_eq_iff (subset_refl _), inter_eq_iff (subset_refl _)]
  simp only [Finset.mem_singleton, forall_eq, iff_true]

theorem Mt_zero {x y : Finset (Fin k)} (u : Fin k) :
    Mt x y ({u}, ∅) ↔ (u ∉ x ∨ u ∉ y) := by
  unfold Mt
  dsimp only
  rw [inter_eq_iff (Finset.empty_subset _), inter_eq_iff (Finset.empty_subset _)]
  simp only [Finset.mem_singleton, forall_eq, Finset.notMem_empty, iff_false]

def keysC (E : Finset (Finset (Fin k))) (U : Finset (Fin k × Bool)) : Finset (Pin k) :=
  (E.biUnion (fun e => e.powerset.image (fun a => (e,a)))) ∪
    U.image (fun u => (({u.1} : Finset (Fin k)), if u.2 then ({u.1} : Finset (Fin k)) else ∅))

theorem mem_keysC {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)} {p : Pin k} :
    p ∈ keysC E U ↔ (p.1 ∈ E ∧ p.2 ⊆ p.1) ∨
      (∃ u ∈ U, p = (({u.1} : Finset (Fin k)), if u.2 then ({u.1} : Finset (Fin k)) else ∅)) := by
  unfold keysC
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro (⟨e, he, a, ha, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact Or.inl ⟨he, ha⟩
    · exact Or.inr ⟨u, hu, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨u, hu, rfl⟩)
    · exact Or.inl ⟨p.1, h1, p.2, h2, rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩

theorem pair_mem_keysC {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)}
    {e a : Finset (Fin k)} (he : e ∈ E) (ha : a ⊆ e) : (e, a) ∈ keysC E U :=
  mem_keysC.mpr (Or.inl ⟨he, ha⟩)

theorem one_mem_keysC {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)} {u : Fin k}
    (hu : (u, true) ∈ U) : (({u} : Finset (Fin k)), ({u} : Finset (Fin k))) ∈ keysC E U :=
  mem_keysC.mpr (Or.inr ⟨(u, true), hu, by simp⟩)

theorem zero_mem_keysC {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)} {u : Fin k}
    (hu : (u, false) ∈ U) : (({u} : Finset (Fin k)), (∅ : Finset (Fin k))) ∈ keysC E U :=
  mem_keysC.mpr (Or.inr ⟨(u, false), hu, by simp⟩)

theorem Dset_comm (P : Finset (Pin k)) (x y x' y' : Finset (Fin k)) :
    Dset P x y x' y' = Dset P x' y' x y :=
  Finset.filter_congr (fun _ _ => not_congr iff_comm)

theorem Dset_swap (P : Finset (Pin k)) (x y x' y' : Finset (Fin k)) :
    Dset P x y x' y' = Dset P x y y' x' :=
  Finset.filter_congr (fun _ _ => by unfold Mt; rw [or_comm (a := x' ∩ _ = _)])

def Nb (E : Finset (Finset (Fin k))) (v : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun w => w ≠ v ∧ ({v, w} : Finset (Fin k)) ∈ E)

theorem mem_Nb {E : Finset (Finset (Fin k))} {v w : Fin k} :
    w ∈ Nb E v ↔ w ≠ v ∧ ({v, w} : Finset (Fin k)) ∈ E := by
  simp [Nb]

theorem card_two_mem {e : Finset (Fin k)} (he : e.card = 2) {v : Fin k} (hv : v ∈ e) :
    ∃ w, w ≠ v ∧ e = {v, w} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨b, Ne.symm hab, rfl⟩
  · exact ⟨a, hab, Finset.pair_comm _ _⟩

theorem pair_inj {u w1 w2 : Fin k} (h1 : w1 ≠ u)
    (h : ({u, w1} : Finset (Fin k)) = {u, w2}) : w1 = w2 := by
  have : w1 ∈ ({u, w2} : Finset (Fin k)) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h' | h'
  · exact absurd h' h1
  · exact h'

theorem Nb_sub (E : Finset (Finset (Fin k))) (v : Fin k) : Nb E v ⊆ Finset.univ.erase v := by
  intro w hw
  exact Finset.mem_erase.mpr ⟨(mem_Nb.mp hw).1, Finset.mem_univ _⟩

theorem card_univ_erase (v : Fin k) : (Finset.univ.erase v).card = k - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

theorem card_Nb_le (E : Finset (Finset (Fin k))) (v : Fin k) : (Nb E v).card ≤ k - 1 :=
  (Finset.card_le_card (Nb_sub E v)).trans (card_univ_erase v).le

theorem card_Nb_eq {E : Finset (Finset (Fin k))} (hE : ∀ e ∈ E, e.card = 2) (v : Fin k) :
    (Nb E v).card = (E.filter (fun e => v ∈ e)).card := by
  have h : E.filter (fun e => v ∈ e) = (Nb E v).image (fun w => ({v, w} : Finset (Fin k))) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, mem_Nb]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨w, hw, rfl⟩ := card_two_mem (hE e he) hv
      exact ⟨w, ⟨hw, he⟩, rfl⟩
    · rintro ⟨w, ⟨_, he⟩, rfl⟩
      exact ⟨he, by simp⟩
  rw [h, Finset.card_image_of_injOn]
  intro w1 hw1 w2 _ hh
  exact pair_inj (mem_Nb.mp (Finset.mem_coe.mp hw1)).1 hh

theorem handshake {E : Finset (Finset (Fin k))} (hE : ∀ e ∈ E, e.card = 2) :
    ∑ v : Fin k, (Nb E v).card = 2 * E.card := by
  simp_rw [card_Nb_eq hE, Finset.card_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ E, (∑ v : Fin k, if v ∈ e then 1 else 0) = 2 := by
    intro e he
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hE e he]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_fiber (U : Finset (Fin k × Bool)) :
    ∑ v : Fin k, (U.filter (fun p => p.1 = v)).card = U.card :=
  (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)).symm

theorem choose_avoid {α : Type*} [DecidableEq α] (A B : Finset α) (m : ℕ) (hm : m ≤ B.card) :
    ∃ D ⊆ B, D.card = m ∧ (D ∩ A).card ≤ m - (B \ A).card := by
  by_cases h : m ≤ (B \ A).card
  · obtain ⟨D, hD, hc⟩ := Finset.exists_subset_card_eq h
    refine ⟨D, hD.trans Finset.sdiff_subset, hc, ?_⟩
    have : D ∩ A = ∅ := by
      ext i
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hi hA
      exact (Finset.mem_sdiff.mp (hD hi)).2 hA
    rw [this]; simp
  · push Not at h
    have hBA : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
    obtain ⟨A0, hA0, hc⟩ := Finset.exists_subset_card_eq
      (show m - (B \ A).card ≤ (B ∩ A).card by omega)
    refine ⟨(B \ A) ∪ A0, Finset.union_subset Finset.sdiff_subset
      (hA0.trans Finset.inter_subset_left), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint]
      · omega
      · rw [Finset.disjoint_left]
        intro i hi hi0
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp (hA0 hi0)).2
    · have : ((B \ A) ∪ A0) ∩ A ⊆ A0 := by
        intro i hi
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hi
        rcases hi with ⟨⟨_, hn⟩ | h0, hA⟩
        · exact absurd hA hn
        · exact h0
      calc _ ≤ A0.card := Finset.card_le_card this
        _ = _ := hc

theorem vary_card_eq {x y T : Finset (Fin k)} (h : ∀ i, (i ∈ x ↔ i ∈ y) ↔ i ∉ T) :
    ((x \ y) ∪ (y \ x)).card = T.card := by
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_sdiff]
  have := h i
  tauto

theorem inter_pair_eq {z a : Finset (Fin k)} {v w : Fin k} (ha : a ⊆ {v, w})
    (hv : v ∈ z ↔ v ∈ a) (hw : w ∈ z ↔ w ∈ a) : z ∩ {v, w} = a := by
  rw [inter_eq_iff ha]
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact hv
  · exact hw

theorem swap_test {d t : ℕ} {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)}
    (hE : ∀ e ∈ E, e.card = 2) (hS : Sep d t (keysC E U)) (hd : 2 ≤ d) (hdk : d < k)
    (v : Fin k) : t ≤ 4 * ((d - 1) - (k - 1 - (Nb E v).card)) := by
  obtain ⟨D0, hD0, hc, hint⟩ := choose_avoid (Nb E v) (Finset.univ.erase v) (d - 1)
    (by rw [card_univ_erase]; omega)
  have hsd : ((Finset.univ.erase v) \ Nb E v).card = k - 1 - (Nb E v).card := by
    rw [Finset.card_sdiff_of_subset (Nb_sub E v), card_univ_erase]
  rw [hsd] at hint
  have hvD0 : v ∉ D0 := fun h => by simpa using hD0 h
  have hvar1 : ((∅ : Finset (Fin k)) \ insert v D0 ∪ (insert v D0 \ ∅)).card = d := by
    rw [vary_card_eq (T := insert v D0) (fun i => by simp)]
    rw [Finset.card_insert_of_notMem hvD0]; omega
  have hvar2 : (({v} : Finset (Fin k)) \ D0 ∪ (D0 \ {v})).card = d := by
    rw [vary_card_eq (T := insert v D0) (fun i => by
      by_cases hi : i = v
      · subst hi; simp [hvD0]
      · simp [hi])]
    rw [Finset.card_insert_of_notMem hvD0]; omega
  have hne : ¬ ((∅ = ({v} : Finset (Fin k)) ∧ insert v D0 = D0) ∨
      (∅ = D0 ∧ insert v D0 = {v})) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact Finset.singleton_ne_empty v h.symm
    · rw [← h] at hc; simp at hc; omega
  have key := hS ∅ (insert v D0) {v} D0 hvar1.ge hvar2.ge hne
  have hsub : Dset (keysC E U) ∅ (insert v D0) {v} D0 ⊆ (D0 ∩ Nb E v).biUnion
      (fun w => (({v, w} : Finset (Fin k)).powerset.image
        (fun a => (({v, w} : Finset (Fin k)), a)))) := by
    intro p hp
    simp only [Dset, Finset.mem_filter] at hp
    obtain ⟨hpk, hpm⟩ := hp
    rcases mem_keysC.mp hpk with ⟨he, ha⟩ | ⟨u, hu, rfl⟩
    · obtain ⟨e, a⟩ := p
      dsimp only at he ha
      by_cases hv : v ∈ e
      · obtain ⟨w, hwv, rfl⟩ := card_two_mem (hE _ he) hv
        by_cases hw : w ∈ D0
        · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset, Finset.mem_inter]
          exact ⟨w, ⟨hw, mem_Nb.mpr ⟨hwv, he⟩⟩, a, ha, rfl⟩
        · exfalso; apply hpm
          rw [Mt_pair ha, Mt_pair ha]
          by_cases hva : v ∈ a <;> by_cases hwa : w ∈ a <;> simp [hw, hvD0, hwv, hva, hwa]
      · exfalso; apply hpm
        apply Mt_congr
        intro i hi
        have hiv : i ≠ v := fun h => hv (h ▸ hi)
        simp [hiv]
    · exfalso; apply hpm
      rcases u with ⟨u1, _ | _⟩
      · dsimp only
        rw [if_neg (by simp), Mt_zero, Mt_zero]
        by_cases h : u1 = v
        · subst h; simp [hvD0]
        · simp [h]
      · dsimp only
        rw [if_pos rfl, Mt_one, Mt_one]
        simp
  calc t ≤ _ := key
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ D0 ∩ Nb E v, (({v, w} : Finset (Fin k)).powerset.image
          (fun a => (({v, w} : Finset (Fin k)), a))).card := Finset.card_biUnion_le
    _ ≤ ∑ w ∈ D0 ∩ Nb E v, 4 := Finset.sum_le_sum (fun w hw => by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_powerset]
        have hwv : w ≠ v := (mem_Nb.mp (Finset.mem_inter.mp hw).2).1
        rw [Finset.card_pair (Ne.symm hwv)]
        norm_num)
    _ = 4 * (D0 ∩ Nb E v).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 4 * ((d - 1) - (k - 1 - (Nb E v).card)) := by omega

theorem flipP_test {d t : ℕ} {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)}
    (hE : ∀ e ∈ E, e.card = 2) (hS : Sep d t (keysC E U)) (hdk : d < k) (v : Fin k) :
    t ≤ (Nb E v).card + (d - (k - 1 - (Nb E v).card)) +
      (if (v, true) ∈ U then 1 else 0) := by
  obtain ⟨D, hD, hc, hint⟩ := choose_avoid (Nb E v) (Finset.univ.erase v) d
    (by rw [card_univ_erase]; omega)
  have hsd : ((Finset.univ.erase v) \ Nb E v).card = k - 1 - (Nb E v).card := by
    rw [Finset.card_sdiff_of_subset (Nb_sub E v), card_univ_erase]
  rw [hsd] at hint
  have hvD : v ∉ D := fun h => by simpa using hD h
  have hvar1 : ((∅ : Finset (Fin k)) \ D ∪ (D \ ∅)).card = d := by
    rw [vary_card_eq (T := D) (fun i => by simp)]; exact hc
  have hvar2 : d ≤ ((∅ : Finset (Fin k)) \ insert v D ∪ (insert v D \ ∅)).card := by
    rw [vary_card_eq (T := insert v D) (fun i => by simp)]
    rw [Finset.card_insert_of_notMem hvD]; omega
  have hne : ¬ ((∅ = (∅ : Finset (Fin k)) ∧ D = insert v D) ∨ (∅ = insert v D ∧ D = ∅)) := by
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hvD (h ▸ Finset.mem_insert_self v D)
    · exact Finset.insert_ne_empty v D h.symm
  have key := hS ∅ D ∅ (insert v D) hvar1.ge hvar2 hne
  set T1 := (Nb E v).image (fun w => (({v, w} : Finset (Fin k)), insert v D ∩ {v, w})) with hT1
  set T2 := (D ∩ Nb E v).image (fun w => (({v, w} : Finset (Fin k)), D ∩ {v, w})) with hT2
  set T3 : Finset (Pin k) := if (v, true) ∈ U then
    {(({v} : Finset (Fin k)), ({v} : Finset (Fin k)))} else ∅ with hT3
  have hsub : Dset (keysC E U) ∅ D ∅ (insert v D) ⊆ T1 ∪ T2 ∪ T3 := by
    intro p hp
    simp only [Dset, Finset.mem_filter] at hp
    obtain ⟨hpk, hpm⟩ := hp
    rcases mem_keysC.mp hpk with ⟨he, ha⟩ | ⟨u, hu, rfl⟩
    · obtain ⟨e, a⟩ := p
      dsimp only at he ha
      by_cases hv : v ∈ e
      · obtain ⟨w, hwv, rfl⟩ := card_two_mem (hE _ he) hv
        have hwN : w ∈ Nb E v := mem_Nb.mpr ⟨hwv, he⟩
        rw [Mt_pair ha, Mt_pair ha] at hpm
        by_cases h1 : v ∈ a ∧ (w ∈ D ↔ w ∈ a)
        · apply Finset.mem_union_left; apply Finset.mem_union_left
          rw [hT1, Finset.mem_image]
          refine ⟨w, hwN, Prod.ext rfl (inter_pair_eq ha ?_ ?_)⟩
          · exact iff_of_true (Finset.mem_insert_self _ _) h1.1
          · rw [Finset.mem_insert, or_iff_right hwv]; exact h1.2
        · have hfacts : w ∈ D ∧ v ∉ a ∧ w ∈ a := by
            by_cases hva : v ∈ a <;> by_cases hwa : w ∈ a <;> by_cases hwD : w ∈ D <;>
              simp [hva, hwa, hwD, hvD, hwv] at hpm h1 ⊢
          apply Finset.mem_union_left; apply Finset.mem_union_right
          rw [hT2, Finset.mem_image]
          refine ⟨w, Finset.mem_inter.mpr ⟨hfacts.1, hwN⟩, Prod.ext rfl (inter_pair_eq ha ?_ ?_)⟩
          · exact iff_of_false hvD hfacts.2.1
          · exact iff_of_true hfacts.1 hfacts.2.2
      · exfalso; apply hpm
        apply Mt_congr
        intro i hi
        have hiv : i ≠ v := fun h => hv (h ▸ hi)
        simp [hiv]
    · rcases u with ⟨u1, u2⟩
      by_cases h : u1 = v
      · subst h
        cases u2
        · exfalso; apply hpm
          dsimp only
          rw [if_neg (by simp), Mt_zero, Mt_zero]
          simp
        · apply Finset.mem_union_right
          rw [hT3, if_pos hu]
          simp
      · exfalso; apply hpm
        apply Mt_congr
        intro i hi
        have hi' : i = u1 := by simpa using hi
        subst hi'
        simp [h]
  have hc3 : T3.card = if (v, true) ∈ U then 1 else 0 := by
    rw [hT3]; split_ifs <;> simp
  have hc1 : T1.card ≤ (Nb E v).card := Finset.card_image_le
  have hc2 : T2.card ≤ (D ∩ Nb E v).card := Finset.card_image_le
  have hu1 := Finset.card_union_le (T1 ∪ T2) T3
  have hu2 := Finset.card_union_le T1 T2
  have hk2 := Finset.card_le_card hsub
  omega

theorem flipM_test {d t : ℕ} {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)}
    (hE : ∀ e ∈ E, e.card = 2) (hS : Sep d t (keysC E U)) (hd : 2 ≤ d) (hdk : d < k)
    (v : Fin k) :
    t ≤ (Nb E v).card + (d - (k - 1 - (Nb E v).card)) +
      (if (v, false) ∈ U then 1 else 0) := by
  obtain ⟨D, hD, hc, hint⟩ := choose_avoid (Nb E v) (Finset.univ.erase v) d
    (by rw [card_univ_erase]; omega)
  have hsd : ((Finset.univ.erase v) \ Nb E v).card = k - 1 - (Nb E v).card := by
    rw [Finset.card_sdiff_of_subset (Nb_sub E v), card_univ_erase]
  rw [hsd] at hint
  have hvD : v ∉ D := fun h => by simpa using hD h
  have hvar1 : (({v} : Finset (Fin k)) \ insert v D ∪ (insert v D \ {v})).card = d := by
    rw [vary_card_eq (T := D) (fun i => by
      by_cases hi : i = v
      · subst hi; simp [hvD]
      · simp [hi])]
    exact hc
  have hvar2 : d ≤ (({v} : Finset (Fin k)) \ D ∪ (D \ {v})).card := by
    rw [vary_card_eq (T := insert v D) (fun i => by
      by_cases hi : i = v
      · subst hi; simp [hvD]
      · simp [hi])]
    rw [Finset.card_insert_of_notMem hvD]; omega
  have hne : ¬ ((({v} : Finset (Fin k)) = {v} ∧ insert v D = D) ∨
      (({v} : Finset (Fin k)) = D ∧ insert v D = {v})) := by
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hvD (h ▸ Finset.mem_insert_self v D)
    · exact hvD (h ▸ Finset.mem_singleton_self v)
  have key := hS {v} (insert v D) {v} D hvar1.ge hvar2 hne
  set T1 := (Nb E v).image (fun w => (({v, w} : Finset (Fin k)), D ∩ {v, w})) with hT1
  set T2 := (D ∩ Nb E v).image (fun w => (({v, w} : Finset (Fin k)), insert v D ∩ {v, w}))
    with hT2
  set T3 : Finset (Pin k) := if (v, false) ∈ U then
    {(({v} : Finset (Fin k)), (∅ : Finset (Fin k)))} else ∅ with hT3
  have hsub : Dset (keysC E U) {v} (insert v D) {v} D ⊆ T1 ∪ T2 ∪ T3 := by
    intro p hp
    simp only [Dset, Finset.mem_filter] at hp
    obtain ⟨hpk, hpm⟩ := hp
    rcases mem_keysC.mp hpk with ⟨he, ha⟩ | ⟨u, hu, rfl⟩
    · obtain ⟨e, a⟩ := p
      dsimp only at he ha
      by_cases hv : v ∈ e
      · obtain ⟨w, hwv, rfl⟩ := card_two_mem (hE _ he) hv
        have hwN : w ∈ Nb E v := mem_Nb.mpr ⟨hwv, he⟩
        rw [Mt_pair ha, Mt_pair ha] at hpm
        by_cases h1 : v ∉ a ∧ (w ∈ D ↔ w ∈ a)
        · apply Finset.mem_union_left; apply Finset.mem_union_left
          rw [hT1, Finset.mem_image]
          refine ⟨w, hwN, Prod.ext rfl (inter_pair_eq ha ?_ ?_)⟩
          · exact iff_of_false hvD h1.1
          · exact h1.2
        · have hfacts : w ∈ D ∧ v ∈ a ∧ w ∈ a := by
            by_cases hva : v ∈ a <;> by_cases hwa : w ∈ a <;> by_cases hwD : w ∈ D <;>
              simp [hva, hwa, hwD, hvD, hwv] at hpm h1 ⊢
          apply Finset.mem_union_left; apply Finset.mem_union_right
          rw [hT2, Finset.mem_image]
          refine ⟨w, Finset.mem_inter.mpr ⟨hfacts.1, hwN⟩, Prod.ext rfl (inter_pair_eq ha ?_ ?_)⟩
          · exact iff_of_true (Finset.mem_insert_self _ _) hfacts.2.1
          · exact iff_of_true (Finset.mem_insert_of_mem hfacts.1) hfacts.2.2
      · exfalso; apply hpm
        apply Mt_congr
        intro i hi
        have hiv : i ≠ v := fun h => hv (h ▸ hi)
        simp [hiv]
    · rcases u with ⟨u1, u2⟩
      by_cases h : u1 = v
      · subst h
        cases u2
        · apply Finset.mem_union_right
          rw [hT3, if_pos hu]
          simp
        · exfalso; apply hpm
          dsimp only
          rw [if_pos rfl, Mt_one, Mt_one]
          simp
      · exfalso; apply hpm
        apply Mt_congr
        intro i hi
        have hi' : i = u1 := by simpa using hi
        subst hi'
        simp [h]
  have hc3 : T3.card = if (v, false) ∈ U then 1 else 0 := by
    rw [hT3]; split_ifs <;> simp
  have hc1 : T1.card ≤ (Nb E v).card := Finset.card_image_le
  have hc2 : T2.card ≤ (D ∩ Nb E v).card := Finset.card_image_le
  have hu1 := Finset.card_union_le (T1 ∪ T2) T3
  have hu2 := Finset.card_union_le T1 T2
  have hk2 := Finset.card_le_card hsub
  omega

theorem vertex_facts {d t : ℕ} {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)}
    (hE : ∀ e ∈ E, e.card = 2) (hS : Sep d t (keysC E U)) (hd : 2 ≤ d) (hdk : d < k)
    (v : Fin k) :
    t ≤ 4 * ((d - 1) - (k - 1 - (Nb E v).card)) ∧
    t ≤ (Nb E v).card + (d - (k - 1 - (Nb E v).card)) + (if (v, true) ∈ U then 1 else 0) ∧
    t ≤ (Nb E v).card + (d - (k - 1 - (Nb E v).card)) + (if (v, false) ∈ U then 1 else 0) ∧
    (Nb E v).card ≤ k - 1 ∧
    ((v, true) ∈ U → (v, false) ∈ U → 2 ≤ (U.filter (fun p => p.1 = v)).card) := by
  refine ⟨swap_test hE hS hd hdk v, flipP_test hE hS hdk v, flipM_test hE hS hd hdk v,
    card_Nb_le E v, ?_⟩
  intro h1 h2
  have : ({(v, true), (v, false)} : Finset (Fin k × Bool)) ⊆ U.filter (fun p => p.1 = v) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨h1, rfl⟩
    · exact Finset.mem_filter.mpr ⟨h2, rfl⟩
  have h3 := Finset.card_le_card this
  rw [Finset.card_pair (by simp)] at h3
  exact h3


theorem mem_vary_iff {x y : Finset (Fin k)} (i : Fin k) :
    i ∈ (x \ y) ∪ (y \ x) ↔ ¬ (i ∈ x ↔ i ∈ y) := by
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem prop_h4 {a b c d : Prop} (hu : ¬ (((c ↔ a) ∧ (d ↔ b)) ∨ ((c ↔ b) ∧ (d ↔ a))))
    (h1 : ¬ (a ↔ b)) : (c ↔ d) := by tauto

theorem prop_hZ {a b c d : Prop} (hA : (c ↔ a) ∧ (d ↔ b)) (hB : (c ↔ b) ∧ (d ↔ a)) :
    ¬ ((a ∧ ¬ b) ∨ (b ∧ ¬ a)) := by tauto

theorem prop_fp4 {a b c d : Prop} (hA : (c ↔ a) ∧ (d ↔ b)) (hnB : ¬ ((c ↔ b) ∧ (d ↔ a))) :
    (b ↔ ¬ a) := by tauto

theorem prop_fq4 {a b c d : Prop} (hB : (c ↔ b) ∧ (d ↔ a)) (hnA : ¬ ((c ↔ a) ∧ (d ↔ b))) :
    (b ↔ ¬ a) := by tauto

theorem pair_eq_PQ {P Q : Finset (Fin k)} (hPQ : Disjoint P Q) {p1 q1 p2 q2 : Fin k}
    (hp1 : p1 ∈ P) (hq1 : q1 ∈ Q) (hp2 : p2 ∈ P) (hq2 : q2 ∈ Q)
    (h : ({p1, q1} : Finset (Fin k)) = {p2, q2}) : p1 = p2 ∧ q1 = q2 := by
  have m1 : p1 ∈ ({p2, q2} : Finset (Fin k)) := by rw [← h]; simp
  have m2 : q1 ∈ ({p2, q2} : Finset (Fin k)) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
  have hne : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb hab =>
    Finset.disjoint_left.mp hPQ ha (hab ▸ hb)
  refine ⟨?_, ?_⟩
  · rcases m1 with m1 | m1
    · exact m1
    · exact absurd m1 (hne p1 hp1 q2 hq2)
  · rcases m2 with m2 | m2
    · exact absurd m2.symm (hne p2 hp2 q1 hq1)
    · exact m2

set_option maxHeartbeats 1000000 in
theorem flip_lower {d t : ℕ} {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)}
    (hflip : ∀ u : Fin k, ∀ D : Finset (Fin k), u ∉ D → d ≤ D.card →
       t ≤ (Nb E u).card + (Nb E u ∩ D).card +
         (if (u, true) ∈ U ∧ (u, false) ∈ U then 1 else 0))
    {x y x' y' : Finset (Fin k)} (hxy : d ≤ ((x \ y) ∪ (y \ x)).card) (u : Fin k)
    (hu : u ∈ x ↔ u ∈ y) (hu' : ¬ (u ∈ y' ↔ u ∈ x)) :
    t ≤ (Dset (keysC E U) x y x' y').card := by
  set D := (x \ y) ∪ (y \ x) with hD
  have hmemD : ∀ i, i ∈ D ↔ ¬ (i ∈ x ↔ i ∈ y) := fun i => mem_vary_iff i
  have huD : u ∉ D := by rw [hmemD]; exact not_not.mpr hu
  have hb := hflip u D huD hxy
  set N := Nb E u with hN
  set T1 := N.image (fun w => (({u, w} : Finset (Fin k)), y' ∩ {u, w})) with hT1
  set T2 := (N ∩ D).image (fun w => if (w ∈ x' ↔ w ∈ x) then
    (({u, w} : Finset (Fin k)), y ∩ {u, w}) else (({u, w} : Finset (Fin k)), x ∩ {u, w}))
    with hT2
  have hT1mem : ∀ p ∈ T1, p ∈ keysC E U ∧ ¬ Mt x y p ∧ Mt x' y' p ∧ p.1.card = 2 := by
    intro p hp
    rw [hT1, Finset.mem_image] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    have hw' := mem_Nb.mp hw
    refine ⟨pair_mem_keysC hw'.2 Finset.inter_subset_right, ?_, ?_,
      Finset.card_pair (Ne.symm hw'.1)⟩
    · rw [Mt_pair_inter]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hu' h1.symm
      · exact hu' (hu.trans h1).symm
    · rw [Mt_pair_inter]
      exact Or.inr ⟨Iff.rfl, Iff.rfl⟩
  have hT2mem : ∀ p ∈ T2, p ∈ keysC E U ∧ Mt x y p ∧ ¬ Mt x' y' p ∧ p.1.card = 2 := by
    intro p hp
    rw [hT2, Finset.mem_image] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    rw [Finset.mem_inter] at hw
    have hw' := mem_Nb.mp hw.1
    have hwD := (hmemD w).mp hw.2
    by_cases hc : (w ∈ x' ↔ w ∈ x)
    · rw [if_pos hc]
      refine ⟨pair_mem_keysC hw'.2 Finset.inter_subset_right, ?_, ?_,
        Finset.card_pair (Ne.symm hw'.1)⟩
      · rw [Mt_pair_inter]
        exact Or.inr ⟨Iff.rfl, Iff.rfl⟩
      · rw [Mt_pair_inter]
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hwD (hc.symm.trans h2)
        · exact hu' (h1.trans hu.symm)
    · rw [if_neg hc]
      refine ⟨pair_mem_keysC hw'.2 Finset.inter_subset_right, ?_, ?_,
        Finset.card_pair (Ne.symm hw'.1)⟩
      · rw [Mt_pair_inter]
        exact Or.inl ⟨Iff.rfl, Iff.rfl⟩
      · rw [Mt_pair_inter]
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hc h2
        · exact hu' h1
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (hT1mem p hp1).2.1 (hT2mem p hp2).2.1
  have hcard1 : T1.card = N.card := by
    rw [hT1, Finset.card_image_of_injOn]
    intro w1 hw1 w2 _ h
    exact pair_inj (mem_Nb.mp (Finset.mem_coe.mp hw1)).1 (congrArg Prod.fst h)
  have hf : ∀ w, (if (w ∈ x' ↔ w ∈ x) then (({u, w} : Finset (Fin k)), y ∩ {u, w})
      else (({u, w} : Finset (Fin k)), x ∩ {u, w})).1 = {u, w} := by
    intro w; split_ifs <;> rfl
  have hcard2 : T2.card = (N ∩ D).card := by
    rw [hT2, Finset.card_image_of_injOn]
    intro w1 hw1 w2 _ h
    have hw1' := (mem_Nb.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hw1)).1).1
    exact pair_inj hw1' ((hf w1).symm.trans ((congrArg Prod.fst h).trans (hf w2)))
  have hsub12 : T1 ∪ T2 ⊆ Dset (keysC E U) x y x' y' := by
    intro p hp
    unfold Dset
    rw [Finset.mem_filter]
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨h1, h2, h3, _⟩ := hT1mem p h
      exact ⟨h1, fun hh => h2 (hh.mpr h3)⟩
    · obtain ⟨h1, h2, h3, _⟩ := hT2mem p h
      exact ⟨h1, fun hh => h3 (hh.mp h2)⟩
  have h12 : (T1 ∪ T2).card = N.card + (N ∩ D).card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
  split_ifs at hb with hU
  · obtain ⟨q, hqD, hq1⟩ : ∃ q ∈ Dset (keysC E U) x y x' y', q.1.card = 1 := by
      by_cases hx : u ∈ x
      · refine ⟨(({u} : Finset (Fin k)), ∅), ?_, Finset.card_singleton u⟩
        unfold Dset
        rw [Finset.mem_filter]
        refine ⟨zero_mem_keysC hU.2, ?_⟩
        rw [Mt_zero, Mt_zero]
        intro h
        have hy : u ∈ y := hu.mp hx
        have hy' : u ∉ y' := fun h' => hu' (iff_of_true h' hx)
        rcases h.mpr (Or.inr hy') with h1 | h1
        · exact h1 hx
        · exact h1 hy
      · refine ⟨(({u} : Finset (Fin k)), {u}), ?_, Finset.card_singleton u⟩
        unfold Dset
        rw [Finset.mem_filter]
        refine ⟨one_mem_keysC hU.1, ?_⟩
        rw [Mt_one, Mt_one]
        intro h
        have hy : u ∉ y := fun h' => hx (hu.mpr h')
        have hy' : u ∈ y' := by
          by_contra h'
          exact hu' (iff_of_false h' hx)
        rcases h.mpr (Or.inr hy') with h1 | h1
        · exact hx h1
        · exact hy h1
    have hqn : q ∉ T1 ∪ T2 := by
      intro hq
      rcases Finset.mem_union.mp hq with h | h
      · have := (hT1mem q h).2.2.2; omega
      · have := (hT2mem q h).2.2.2; omega
    have := Finset.card_le_card (Finset.insert_subset hqD hsub12)
    rw [Finset.card_insert_of_notMem hqn, h12] at this
    omega
  · have := Finset.card_le_card hsub12
    rw [h12] at this
    omega

set_option maxHeartbeats 1000000 in
theorem suff {d t : ℕ} {E : Finset (Finset (Fin k))} {U : Finset (Fin k × Bool)}
    (hcut : ∀ P Q : Finset (Fin k), Disjoint P Q → P.Nonempty → Q.Nonempty →
       (Finset.univ \ (P ∪ Q)).card ≤ k - d →
       t ≤ 4 * ((P ×ˢ Q).filter (fun pq => ({pq.1, pq.2} : Finset (Fin k)) ∈ E)).card)
    (hflip : ∀ u : Fin k, ∀ D : Finset (Fin k), u ∉ D → d ≤ D.card →
       t ≤ (Nb E u).card + (Nb E u ∩ D).card +
         (if (u, true) ∈ U ∧ (u, false) ∈ U then 1 else 0)) :
    Sep d t (keysC E U) := by
  intro x y x' y' hxy hxy' hne
  by_cases hR : ∃ u, ¬ (((u ∈ x' ↔ u ∈ x) ∧ (u ∈ y' ↔ u ∈ y)) ∨
      ((u ∈ x' ↔ u ∈ y) ∧ (u ∈ y' ↔ u ∈ x)))
  · obtain ⟨u, hu⟩ := hR
    by_cases h1 : (u ∈ x ↔ u ∈ y)
    · by_cases h2 : (u ∈ y' ↔ u ∈ x)
      · have h3 : ¬ (u ∈ x' ↔ u ∈ x) := fun h => hu (Or.inl ⟨h, h2.trans h1⟩)
        rw [Dset_swap]
        exact flip_lower hflip hxy u h1 h3
      · exact flip_lower hflip hxy u h1 h2
    · have h4 : (u ∈ x' ↔ u ∈ y') := prop_h4 hu h1
      by_cases h5 : (u ∈ y ↔ u ∈ x')
      · have h6 : ¬ (u ∈ x ↔ u ∈ x') := fun h => h1 (h.trans h5.symm)
        rw [Dset_comm, Dset_swap]
        exact flip_lower hflip hxy' u h4 h6
      · rw [Dset_comm]
        exact flip_lower hflip hxy' u h4 h5
  · simp only [not_exists, not_not] at hR
    set P := Finset.univ.filter (fun u => ¬ ((u ∈ x' ↔ u ∈ y) ∧ (u ∈ y' ↔ u ∈ x))) with hP
    set Q := Finset.univ.filter (fun u => ¬ ((u ∈ x' ↔ u ∈ x) ∧ (u ∈ y' ↔ u ∈ y))) with hQ
    have hmP : ∀ u, u ∈ P ↔ ¬ ((u ∈ x' ↔ u ∈ y) ∧ (u ∈ y' ↔ u ∈ x)) := by
      intro u; rw [hP, Finset.mem_filter]; simp
    have hmQ : ∀ u, u ∈ Q ↔ ¬ ((u ∈ x' ↔ u ∈ x) ∧ (u ∈ y' ↔ u ∈ y)) := by
      intro u; rw [hQ, Finset.mem_filter]; simp
    have hPQ : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [hmP] at hu1
      rw [hmQ] at hu2
      rcases hR u with h | h
      · exact hu2 h
      · exact hu1 h
    have hPn : P.Nonempty := by
      by_contra hPe
      apply hne
      right
      have hall : ∀ u, (u ∈ x' ↔ u ∈ y) ∧ (u ∈ y' ↔ u ∈ x) := by
        intro u
        by_contra hc
        exact hPe ⟨u, (hmP u).mpr hc⟩
      constructor
      · ext u; exact (hall u).2.symm
      · ext u; exact (hall u).1.symm
    have hQn : Q.Nonempty := by
      by_contra hQe
      apply hne
      left
      have hall : ∀ u, (u ∈ x' ↔ u ∈ x) ∧ (u ∈ y' ↔ u ∈ y) := by
        intro u
        by_contra hc
        exact hQe ⟨u, (hmQ u).mpr hc⟩
      constructor
      · ext u; exact (hall u).1.symm
      · ext u; exact (hall u).2.symm
    have hZ : (Finset.univ \ (P ∪ Q)).card ≤ k - d := by
      have hsub : Finset.univ \ (P ∪ Q) ⊆ Finset.univ \ ((x \ y) ∪ (y \ x)) := by
        intro i hi
        rw [Finset.mem_sdiff, Finset.mem_union, hmP, hmQ, not_or, not_not, not_not] at hi
        rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, prop_hZ hi.2.2 hi.2.1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ ((x \ y) ∪ (y \ x))),
        Finset.card_univ, Fintype.card_fin] at this
      omega
    have hc := hcut P Q hPQ hPn hQn hZ
    set F := (P ×ˢ Q).filter (fun pq => ({pq.1, pq.2} : Finset (Fin k)) ∈ E) with hF
    set T := F.biUnion (fun pq => ({pq.1, pq.2} : Finset (Fin k)).powerset.image
      (fun a => (({pq.1, pq.2} : Finset (Fin k)), a))) with hT
    have hmF : ∀ pq ∈ F, pq.1 ∈ P ∧ pq.2 ∈ Q ∧ ({pq.1, pq.2} : Finset (Fin k)) ∈ E := by
      intro pq hpq
      rw [hF, Finset.mem_filter, Finset.mem_product] at hpq
      exact ⟨hpq.1.1, hpq.1.2, hpq.2⟩
    have hneq : ∀ pq ∈ F, pq.1 ≠ pq.2 := by
      intro pq hpq heq
      obtain ⟨h1, h2, _⟩ := hmF pq hpq
      exact Finset.disjoint_left.mp hPQ h1 (heq ▸ h2)
    have hTsub : T ⊆ Dset (keysC E U) x y x' y' := by
      intro p hp
      rw [hT, Finset.mem_biUnion] at hp
      obtain ⟨⟨p0, q0⟩, hpq, hp⟩ := hp
      rw [Finset.mem_image] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      rw [Finset.mem_powerset] at ha
      obtain ⟨hp0, hq0, he⟩ := hmF _ hpq
      dsimp only at hp0 hq0 he ha ⊢
      unfold Dset
      rw [Finset.mem_filter]
      refine ⟨pair_mem_keysC he ha, ?_⟩
      rw [Mt_pair ha, Mt_pair ha]
      have hp1 := (hmP p0).mp hp0
      have hq1 := (hmQ q0).mp hq0
      have hAp := (hR p0).resolve_right hp1
      have hBq := (hR q0).resolve_left hq1
      have fp1 : (p0 ∈ x' ↔ p0 ∈ x) := hAp.1
      have fp2 : (p0 ∈ y' ↔ p0 ∈ y) := hAp.2
      have fp4 : (p0 ∈ y ↔ ¬ p0 ∈ x) := prop_fp4 hAp hp1
      have fq1 : (q0 ∈ x' ↔ q0 ∈ y) := hBq.1
      have fq2 : (q0 ∈ y' ↔ q0 ∈ x) := hBq.2
      have fq4 : (q0 ∈ y ↔ ¬ q0 ∈ x) := prop_fq4 hBq hq1
      rw [fp1, fp2, fq1, fq2, fp4, fq4]
      by_cases hpx : p0 ∈ x <;> by_cases hqx : q0 ∈ x <;> by_cases hpa : p0 ∈ a <;>
        by_cases hqa : q0 ∈ a <;> simp [hpx, hqx, hpa, hqa]
    have hTcard : T.card = 4 * F.card := by
      rw [hT, Finset.card_biUnion]
      · have h4 : ∀ pq ∈ F, (({pq.1, pq.2} : Finset (Fin k)).powerset.image
            (fun a => (({pq.1, pq.2} : Finset (Fin k)), a))).card = 4 := by
          intro pq hpq
          rw [Finset.card_image_of_injective _ (fun a1 a2 h => congrArg Prod.snd h),
            Finset.card_powerset, Finset.card_pair (hneq pq hpq)]
          norm_num
        rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro pq1 hpq1 pq2 hpq2 hne12
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_image] at hp1 hp2
        obtain ⟨a1, _, rfl⟩ := hp1
        obtain ⟨a2, _, heq⟩ := hp2
        have h1 := congrArg Prod.fst heq
        dsimp only at h1
        obtain ⟨hp1', hq1', _⟩ := hmF pq1 (Finset.mem_coe.mp hpq1)
        obtain ⟨hp2', hq2', _⟩ := hmF pq2 (Finset.mem_coe.mp hpq2)
        obtain ⟨e1, e2⟩ := pair_eq_PQ hPQ hp2' hq2' hp1' hq1' h1
        exact hne12 (Prod.ext e1.symm e2.symm)
    have := Finset.card_le_card hTsub
    omega


def step (E : Finset (Finset (Fin k))) (S : Finset (Fin k)) (i j : Fin k) : Prop :=
  i ∉ S ∧ j ∉ S ∧ ({i, j} : Finset (Fin k)) ∈ E

def Conn (E : Finset (Finset (Fin k))) (c : ℕ) : Prop :=
  ∀ S : Finset (Fin k), S.card < c → ∀ u v : Fin k, u ∉ S → v ∉ S →
    Relation.ReflTransGen (step E S) u v

theorem rtg_closed {E : Finset (Finset (Fin k))} {S : Finset (Fin k)} {X : Finset (Fin k)}
    (hX : ∀ i j, i ∈ X → step E S i j → j ∈ X) {u v : Fin k}
    (h : Relation.ReflTransGen (step E S) u v) (hu : u ∈ X) : v ∈ X := by
  induction h with
  | refl => exact hu
  | tail _ hst ih => exact hX _ _ ih hst

theorem step_symm' {E : Finset (Finset (Fin k))} {S : Finset (Fin k)} {i j : Fin k}
    (h : step E S i j) : step E S j i :=
  ⟨h.2.1, h.1, by rw [Finset.pair_comm]; exact h.2.2⟩

theorem rtg_symm {E : Finset (Finset (Fin k))} {S : Finset (Fin k)} {i j : Fin k}
    (h : Relation.ReflTransGen (step E S) i j) : Relation.ReflTransGen (step E S) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (step_symm' hst) ih

theorem mindeg {E : Finset (Finset (Fin k))} {c : ℕ} (hC : Conn E c) (hck : c < k) (v : Fin k) :
    c ≤ (Nb E v).card := by
  by_contra h
  push Not at h
  have hvN : v ∉ Nb E v := by simp [Nb]
  obtain ⟨w, hw⟩ : ∃ w, w ∉ insert v (Nb E v) := by
    by_contra hall
    push Not at hall
    have h1 : insert v (Nb E v) = Finset.univ := Finset.eq_univ_of_forall hall
    have h2 := congrArg Finset.card h1
    rw [Finset.card_insert_of_notMem hvN, Finset.card_univ, Fintype.card_fin] at h2
    omega
  simp only [Finset.mem_insert, not_or] at hw
  have hr := hC (Nb E v) h v w hvN hw.2
  have hwX := rtg_closed (X := {v}) (fun i j hi hst => ?_) hr (Finset.mem_singleton_self v)
  · exact hw.1 (Finset.mem_singleton.mp hwX)
  · rw [Finset.mem_singleton] at hi ⊢
    subst hi
    obtain ⟨_, hj, he⟩ := hst
    by_contra hjv
    exact hj (mem_Nb.mpr ⟨hjv, he⟩)

theorem cut_bound {E : Finset (Finset (Fin k))} {c τ : ℕ} (hC : Conn E c)
    (P Q : Finset (Fin k)) (hPQ : Disjoint P Q) (hPn : P.Nonempty) (hQn : Q.Nonempty)
    (hZ : (Finset.univ \ (P ∪ Q)).card + τ ≤ c) (hτ : τ + 1 ≤ P.card + Q.card) :
    τ ≤ ((P ×ˢ Q).filter (fun pq => ({pq.1, pq.2} : Finset (Fin k)) ∈ E)).card := by
  set F := (P ×ˢ Q).filter (fun pq => ({pq.1, pq.2} : Finset (Fin k)) ∈ E) with hF
  by_contra hlt
  push Not at hlt
  by_cases hall : ∀ u ∈ P, ∀ v ∈ Q, ({u, v} : Finset (Fin k)) ∈ E
  · have hFe : F = P ×ˢ Q := by
      rw [hF]
      apply Finset.filter_true_of_mem
      intro pq hpq
      rw [Finset.mem_product] at hpq
      exact hall _ hpq.1 _ hpq.2
    rw [hFe, Finset.card_product] at hlt
    have hp := hPn.card_pos
    have hq := hQn.card_pos
    obtain ⟨p', hp'⟩ : ∃ p', P.card = p' + 1 := ⟨P.card - 1, by omega⟩
    obtain ⟨q', hq'⟩ : ∃ q', Q.card = q' + 1 := ⟨Q.card - 1, by omega⟩
    rw [hp', hq'] at hlt hτ
    have : (p' + 1) * (q' + 1) = p' * q' + p' + q' + 1 := by ring
    omega
  · push Not at hall
    obtain ⟨u, hu, v, hv, huv⟩ := hall
    set S := (Finset.univ \ (P ∪ Q)) ∪ F.image (fun pq => if pq.1 = u then pq.2 else pq.1)
      with hS
    have hScard : S.card < c := by
      have h1 : S.card ≤ (Finset.univ \ (P ∪ Q)).card +
          (F.image (fun pq => if pq.1 = u then pq.2 else pq.1)).card :=
        Finset.card_union_le _ _
      have h2 : (F.image (fun pq => if pq.1 = u then pq.2 else pq.1)).card ≤ F.card :=
        Finset.card_image_le
      omega
    have huS : u ∉ S := by
      rw [hS, Finset.mem_union, not_or]
      refine ⟨fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hu), ?_⟩
      rw [Finset.mem_image]
      rintro ⟨pq, hpq, heq⟩
      rw [hF, Finset.mem_filter, Finset.mem_product] at hpq
      split_ifs at heq with h1
      · exact Finset.disjoint_left.mp hPQ hu (heq ▸ hpq.1.2)
      · exact h1 heq
    have hvS : v ∉ S := by
      rw [hS, Finset.mem_union, not_or]
      refine ⟨fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hv), ?_⟩
      rw [Finset.mem_image]
      rintro ⟨pq, hpq, heq⟩
      rw [hF, Finset.mem_filter, Finset.mem_product] at hpq
      split_ifs at heq with h1
      · apply huv
        have := hpq.2
        rw [h1, heq] at this
        exact this
      · exact Finset.disjoint_left.mp hPQ (heq ▸ hpq.1.1) hv
    have hr := hC S hScard u v huS hvS
    have hvP := rtg_closed (X := P) ?_ hr hu
    · exact Finset.disjoint_left.mp hPQ hvP hv
    · intro i j hi hst
      obtain ⟨hiS, hjS, hij⟩ := hst
      have hjZ : j ∈ P ∪ Q := by
        by_contra h
        apply hjS
        rw [hS]
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      rcases Finset.mem_union.mp hjZ with hj | hj
      · exact hj
      · exfalso
        have hmem : (i, j) ∈ F := by
          rw [hF, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hi, hj⟩, hij⟩
        by_cases h1 : i = u
        · apply hjS
          rw [hS]
          apply Finset.mem_union_right
          rw [Finset.mem_image]
          exact ⟨(i, j), hmem, by simp [h1]⟩
        · apply hiS
          rw [hS]
          apply Finset.mem_union_right
          rw [Finset.mem_image]
          exact ⟨(i, j), hmem, by simp [h1]⟩

def sh (u : Fin k) (o : ℕ) : Fin k := ⟨(u.val + o) % k, Nat.mod_lt _ (Fin.pos u)⟩

theorem sh_val (u : Fin k) (o : ℕ) : (sh u o).val = (u.val + o) % k := rfl

theorem sh_sh (u : Fin k) (o s : ℕ) : sh (sh u o) s = sh u (o + s) := by
  apply Fin.ext
  simp only [sh_val]
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem sh_zero (u : Fin k) : sh u 0 = u := by
  apply Fin.ext
  simp [sh_val, Nat.mod_eq_of_lt u.isLt]

theorem sh_k (u : Fin k) : sh u k = u := by
  apply Fin.ext
  rw [sh_val, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]

theorem sh_add_k (u : Fin k) (o : ℕ) : sh u (o + k) = sh u o := by
  apply Fin.ext
  simp only [sh_val]
  rw [← Nat.add_assoc, Nat.add_mod_right]

theorem mod_cases {a k : ℕ} (h : a < 2 * k) :
    (a < k ∧ a % k = a) ∨ (k ≤ a ∧ a % k = a - k) := by
  by_cases ha : a < k
  · exact Or.inl ⟨ha, Nat.mod_eq_of_lt ha⟩
  · push Not at ha
    right
    refine ⟨ha, ?_⟩
    rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega)]

theorem sh_surj (u v : Fin k) : ∃ m, m < k ∧ sh u m = v := by
  have hu := u.isLt
  have hv := v.isLt
  by_cases h : u.val ≤ v.val
  · refine ⟨v.val - u.val, by omega, Fin.ext ?_⟩
    rw [sh_val, Nat.add_sub_cancel' h, Nat.mod_eq_of_lt v.isLt]
  · refine ⟨v.val + k - u.val, by omega, Fin.ext ?_⟩
    rw [sh_val]
    have : u.val + (v.val + k - u.val) = v.val + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]

theorem sh_inj (u : Fin k) {o1 o2 : ℕ} (h1 : o1 < k) (h2 : o2 < k) (h : sh u o1 = sh u o2) :
    o1 = o2 := by
  have h3 := congrArg Fin.val h
  simp only [sh_val] at h3
  have hu := u.isLt
  rcases mod_cases (a := u.val + o1) (k := k) (by omega) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
  rcases mod_cases (a := u.val + o2) (k := k) (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;> omega

def circ (k r : ℕ) : Finset (Finset (Fin k)) :=
  (Finset.univ ×ˢ Finset.range r).image
    (fun is : Fin k × ℕ => ({is.1, sh is.1 (is.2 + 1)} : Finset (Fin k)))

def mat (k : ℕ) : Finset (Finset (Fin k)) :=
  (Finset.univ.filter (fun i : Fin k => i.val < (k + 1) / 2)).image
    (fun i => ({i, sh i (k / 2)} : Finset (Fin k)))

def har (k c : ℕ) : Finset (Finset (Fin k)) :=
  circ k (c / 2) ∪ (if c % 2 = 1 then mat k else ∅)

theorem card_circ (k r : ℕ) : (circ k r).card ≤ k * r := by
  unfold circ
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range]

theorem card_mat (k : ℕ) : (mat k).card ≤ (k + 1) / 2 := by
  unfold mat
  refine Finset.card_image_le.trans ?_
  have : (Finset.univ.filter (fun i : Fin k => i.val < (k + 1) / 2)).card ≤
      (Finset.range ((k + 1) / 2)).card := by
    apply Finset.card_le_card_of_injOn (fun i => i.val)
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
      simpa using hi
    · intro i1 _ i2 _ h
      exact Fin.ext h
  simpa using this

theorem card_har (k c : ℕ) : (har k c).card ≤ (k * c + 1) / 2 := by
  unfold har
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := card_circ k (c / 2)
  split_ifs with hc
  · have h2 := card_mat k
    have : k * c = 2 * (k * (c / 2)) + k := by
      conv_lhs => rw [← Nat.div_add_mod c 2, hc]
      ring
    omega
  · have hc0 : c % 2 = 0 := by omega
    have : k * c = 2 * (k * (c / 2)) := by
      conv_lhs => rw [← Nat.div_add_mod c 2, hc0]
      ring
    rw [Finset.card_empty]
    omega

theorem har_card2 {k c : ℕ} (hc : c < k) : ∀ e ∈ har k c, e.card = 2 := by
  intro e he
  unfold har at he
  rcases Finset.mem_union.mp he with h | h
  · unfold circ at h
    obtain ⟨⟨i, s⟩, hs, rfl⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hs
    dsimp only
    apply Finset.card_pair
    intro heq
    have h3 := congrArg Fin.val heq
    rw [sh_val] at h3
    have hi := i.isLt
    rcases mod_cases (a := i.val + (s + 1)) (k := k) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  · split_ifs at h with hc2
    · unfold mat at h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      apply Finset.card_pair
      intro heq
      have h3 := congrArg Fin.val heq
      rw [sh_val] at h3
      have hi := i.isLt
      rcases mod_cases (a := i.val + k / 2) (k := k) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · simp at h

theorem circ_mem {k r : ℕ} (i : Fin k) {s : ℕ} (h1 : 1 ≤ s) (h2 : s ≤ r) :
    ({i, sh i s} : Finset (Fin k)) ∈ circ k r := by
  unfold circ
  rw [Finset.mem_image]
  refine ⟨(i, s - 1), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    omega
  · dsimp only
    rw [Nat.sub_add_cancel h1]

theorem mat_nb {k : ℕ} (hk : 2 ≤ k) (z : Fin k) :
    ({z, sh z (k / 2)} : Finset (Fin k)) ∈ mat k ∨
    ({z, sh z (k - k / 2)} : Finset (Fin k)) ∈ mat k := by
  by_cases hz : z.val < (k + 1) / 2
  · left
    unfold mat
    rw [Finset.mem_image]
    exact ⟨z, by simp [hz], rfl⟩
  · right
    unfold mat
    rw [Finset.mem_image]
    refine ⟨sh z (k - k / 2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sh_val]
      have := z.isLt
      rcases mod_cases (a := z.val + (k - k / 2)) (k := k) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        omega
    · rw [sh_sh, show k - k / 2 + k / 2 = k by omega, sh_k, Finset.pair_comm]

theorem walk {E : Finset (Finset (Fin k))} {S : Finset (Fin k)} {r : ℕ} (u : Fin k)
    (hE : ∀ o s, 1 ≤ s → s ≤ r → ({sh u o, sh u (o + s)} : Finset (Fin k)) ∈ E)
    (lo hi : ℕ) (hlohi : lo ≤ hi) (hlo : sh u lo ∉ S) (hhi : sh u hi ∉ S)
    (hA : ((Finset.Ioo lo hi).filter (fun o => sh u o ∈ S)).card < r) :
    Relation.ReflTransGen (step E S) (sh u lo) (sh u hi) := by
  suffices H : ∀ n, ∀ c, hi - c = n → lo ≤ c → c ≤ hi → sh u c ∉ S →
      Relation.ReflTransGen (step E S) (sh u c) (sh u hi) from
    H _ lo rfl le_rfl hlohi hlo
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hn hc1 hc2 hcS
    by_cases hcl : hi - c ≤ r
    · by_cases hch : c = hi
      · subst hch
        exact Relation.ReflTransGen.refl
      · apply Relation.ReflTransGen.single
        refine ⟨hcS, hhi, ?_⟩
        have := hE c (hi - c) (by omega) hcl
        rwa [show c + (hi - c) = hi by omega] at this
    · have hex : ∃ c', c < c' ∧ c' ≤ c + r ∧ sh u c' ∉ S := by
        by_contra hno
        push Not at hno
        have hsub : Finset.Ioc c (c + r) ⊆ (Finset.Ioo lo hi).filter (fun o => sh u o ∈ S) := by
          intro o ho
          rw [Finset.mem_Ioc] at ho
          rw [Finset.mem_filter, Finset.mem_Ioo]
          exact ⟨⟨by omega, by omega⟩, hno o ho.1 ho.2⟩
        have := Finset.card_le_card hsub
        rw [Nat.card_Ioc] at this
        omega
      obtain ⟨c', hc'1, hc'2, hc'S⟩ := hex
      apply Relation.ReflTransGen.head (b := sh u c')
      · refine ⟨hcS, hc'S, ?_⟩
        have := hE c (c' - c) (by omega) (by omega)
        rwa [show c + (c' - c) = c' by omega] at this
      · exact ih (hi - c') (by omega) c' rfl (by omega) (by omega) hc'S

theorem har_conn {k c : ℕ} (hc2 : 2 ≤ c) (hck : c < k) : Conn (har k c) c := by
  intro S hS u v hu hv
  set r := c / 2 with hr
  have hr1 : 1 ≤ r := by omega
  have hEc : ∀ (w : Fin k) o s, 1 ≤ s → s ≤ r →
      ({sh w o, sh w (o + s)} : Finset (Fin k)) ∈ har k c := by
    intro w o s h1 h2
    rw [← sh_sh]
    exact Finset.mem_union_left _ (circ_mem _ h1 h2)
  obtain ⟨m, hmk, rfl⟩ := sh_surj u v
  by_cases hm0 : m = 0
  · subst hm0
    rw [sh_zero]
  set A1 := (Finset.Ioo 0 m).filter (fun o => sh u o ∈ S) with hA1
  set A2 := (Finset.Ioo m k).filter (fun o => sh u o ∈ S) with hA2
  have hsum : A1.card + A2.card ≤ S.card := by
    have hdis : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      intro o h1 h2
      rw [hA1, Finset.mem_filter, Finset.mem_Ioo] at h1
      rw [hA2, Finset.mem_filter, Finset.mem_Ioo] at h2
      omega
    rw [← Finset.card_union_of_disjoint hdis]
    have hinj : Set.InjOn (sh u) ↑(A1 ∪ A2) := by
      intro o1 ho1 o2 ho2 h
      rw [Finset.mem_coe, Finset.mem_union, hA1, hA2, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_Ioo, Finset.mem_Ioo] at ho1 ho2
      exact sh_inj u (by omega) (by omega) h
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_union, hA1, hA2, Finset.mem_filter, Finset.mem_filter] at ho
    rcases ho with h | h
    · exact h.2
    · exact h.2
  have hu0 : sh u 0 ∉ S := by rw [sh_zero]; exact hu
  have huk : sh u k ∉ S := by rw [sh_k]; exact hu
  by_cases h1 : A1.card < r
  · have := walk u (hEc u) 0 m (by omega) hu0 hv h1
    rwa [sh_zero] at this
  by_cases h2 : A2.card < r
  · have := walk u (hEc u) m k hmk.le hv huk h2
    rw [sh_k] at this
    exact rtg_symm this
  have hodd : c % 2 = 1 := by omega
  have hA1r : A1.card = r := by omega
  have hA2r : A2.card = r := by omega
  have hne1 : A1.Nonempty := Finset.card_pos.mp (by omega)
  have hne2 : A2.Nonempty := Finset.card_pos.mp (by omega)
  have hmemA1 : ∀ o, o ∈ A1 ↔ (0 < o ∧ o < m) ∧ sh u o ∈ S := by
    intro o; rw [hA1, Finset.mem_filter, Finset.mem_Ioo]
  have hmemA2 : ∀ o, o ∈ A2 ↔ (m < o ∧ o < k) ∧ sh u o ∈ S := by
    intro o; rw [hA2, Finset.mem_filter, Finset.mem_Ioo]
  obtain ⟨β1, hβ1A, hβ1le⟩ : ∃ β1 ∈ A1, ∀ o ∈ A1, β1 ≤ o :=
    ⟨A1.min' hne1, Finset.min'_mem _ _, fun o ho => Finset.min'_le _ _ ho⟩
  obtain ⟨γ1, hγ1A, hγ1ge⟩ : ∃ γ1 ∈ A1, ∀ o ∈ A1, o ≤ γ1 :=
    ⟨A1.max' hne1, Finset.max'_mem _ _, fun o ho => Finset.le_max' _ _ ho⟩
  obtain ⟨β2, hβ2A, hβ2le⟩ : ∃ β2 ∈ A2, ∀ o ∈ A2, β2 ≤ o :=
    ⟨A2.min' hne2, Finset.min'_mem _ _, fun o ho => Finset.min'_le _ _ ho⟩
  obtain ⟨γ2, hγ2A, hγ2ge⟩ : ∃ γ2 ∈ A2, ∀ o ∈ A2, o ≤ γ2 :=
    ⟨A2.max' hne2, Finset.max'_mem _ _, fun o ho => Finset.le_max' _ _ ho⟩
  have hb1 := (hmemA1 β1).mp hβ1A
  have hg1 := (hmemA1 γ1).mp hγ1A
  have hb2 := (hmemA2 β2).mp hβ2A
  have hg2 := (hmemA2 γ2).mp hγ2A
  by_cases gap1 : ∃ o, β1 < o ∧ o < γ1 ∧ sh u o ∉ S
  · obtain ⟨o, ho1, ho2, hoS⟩ := gap1
    have w1 := walk u (hEc u) 0 o (by omega) hu0 hoS (by
      calc _ ≤ (A1.erase γ1).card := Finset.card_le_card (by
              intro o' ho'
              rw [Finset.mem_filter, Finset.mem_Ioo] at ho'
              rw [Finset.mem_erase, hmemA1]
              exact ⟨by omega, ⟨by omega, by omega⟩, ho'.2⟩)
        _ < r := by rw [Finset.card_erase_of_mem hγ1A]; omega)
    have w2 := walk u (hEc u) o m (by omega) hoS hv (by
      calc _ ≤ (A1.erase β1).card := Finset.card_le_card (by
              intro o' ho'
              rw [Finset.mem_filter, Finset.mem_Ioo] at ho'
              rw [Finset.mem_erase, hmemA1]
              exact ⟨by omega, ⟨by omega, by omega⟩, ho'.2⟩)
        _ < r := by rw [Finset.card_erase_of_mem hβ1A]; omega)
    rw [sh_zero] at w1
    exact w1.trans w2
  by_cases gap2 : ∃ o, β2 < o ∧ o < γ2 ∧ sh u o ∉ S
  · obtain ⟨o, ho1, ho2, hoS⟩ := gap2
    have w1 := walk u (hEc u) m o (by omega) hv hoS (by
      calc _ ≤ (A2.erase γ2).card := Finset.card_le_card (by
              intro o' ho'
              rw [Finset.mem_filter, Finset.mem_Ioo] at ho'
              rw [Finset.mem_erase, hmemA2]
              exact ⟨by omega, ⟨by omega, by omega⟩, ho'.2⟩)
        _ < r := by rw [Finset.card_erase_of_mem hγ2A]; omega)
    have w2 := walk u (hEc u) o k (by omega) hoS huk (by
      calc _ ≤ (A2.erase β2).card := Finset.card_le_card (by
              intro o' ho'
              rw [Finset.mem_filter, Finset.mem_Ioo] at ho'
              rw [Finset.mem_erase, hmemA2]
              exact ⟨by omega, ⟨by omega, by omega⟩, ho'.2⟩)
        _ < r := by rw [Finset.card_erase_of_mem hβ2A]; omega)
    rw [sh_k] at w2
    exact rtg_symm (w1.trans w2)
  push Not at gap1 gap2
  have L1 : γ1 + 1 - β1 ≤ r := by
    have hsub : Finset.Icc β1 γ1 ⊆ A1 := by
      intro o ho
      rw [Finset.mem_Icc] at ho
      by_cases hob : o = β1
      · rw [hob]; exact hβ1A
      by_cases hog : o = γ1
      · rw [hog]; exact hγ1A
      rw [hmemA1]
      exact ⟨⟨by omega, by omega⟩, gap1 o (by omega) (by omega)⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  have L2 : γ2 + 1 - β2 ≤ r := by
    have hsub : Finset.Icc β2 γ2 ⊆ A2 := by
      intro o ho
      rw [Finset.mem_Icc] at ho
      by_cases hob : o = β2
      · rw [hob]; exact hβ2A
      by_cases hog : o = γ2
      · rw [hog]; exact hγ2A
      rw [hmemA2]
      exact ⟨⟨by omega, by omega⟩, gap2 o (by omega) (by omega)⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  have hfree : ∀ o, (o < β1 ∨ (γ1 < o ∧ o < β2) ∨ (γ2 < o ∧ o < k + β1)) → sh u o ∉ S := by
    intro o ho
    rcases ho with ho | ho | ho
    · by_cases h0 : o = 0
      · rw [h0]; exact hu0
      · intro hS'
        have h5 : o ∈ A1 := (hmemA1 o).mpr ⟨⟨by omega, by omega⟩, hS'⟩
        have := hβ1le o h5
        omega
    · rcases lt_trichotomy o m with h | h | h
      · intro hS'
        have h5 : o ∈ A1 := (hmemA1 o).mpr ⟨⟨by omega, h⟩, hS'⟩
        have := hγ1ge o h5
        omega
      · rw [h]; exact hv
      · intro hS'
        have h5 : o ∈ A2 := (hmemA2 o).mpr ⟨⟨h, by omega⟩, hS'⟩
        have := hβ2le o h5
        omega
    · rcases lt_trichotomy o k with h | h | h
      · intro hS'
        have h5 : o ∈ A2 := (hmemA2 o).mpr ⟨⟨by omega, h⟩, hS'⟩
        have := hγ2ge o h5
        omega
      · rw [h]; exact huk
      · have h6 : sh u o = sh u (o - k) := by
          rw [← sh_add_k u (o - k), Nat.sub_add_cancel h.le]
        rw [h6]
        by_cases h0 : o - k = 0
        · rw [h0]; exact hu0
        · intro hS'
          have h5 : o - k ∈ A1 := (hmemA1 _).mpr ⟨⟨by omega, by omega⟩, hS'⟩
          have := hβ1le _ h5
          omega
  have wfree : ∀ lo hi, lo ≤ hi → (∀ o, lo ≤ o → o ≤ hi → sh u o ∉ S) →
      Relation.ReflTransGen (step (har k c) S) (sh u lo) (sh u hi) := by
    intro lo hi hlh hall
    apply walk u (hEc u) lo hi hlh (hall lo le_rfl hlh) (hall hi hlh le_rfl)
    have h7 : (Finset.Ioo lo hi).filter (fun o => sh u o ∈ S) = ∅ := by
      apply Finset.filter_false_of_mem
      intro o ho
      rw [Finset.mem_Ioo] at ho
      exact hall o (by omega) (by omega)
    rw [h7, Finset.card_empty]
    omega
  set h := k / 2 with hh
  have hmat : ∀ o0, ∃ s, (s = h ∨ s = k - h) ∧
      ({sh u o0, sh u (o0 + s)} : Finset (Fin k)) ∈ har k c := by
    intro o0
    rcases mat_nb (by omega) (sh u o0) with hm | hm
    · refine ⟨h, Or.inl rfl, ?_⟩
      rw [← sh_sh]
      exact Finset.mem_union_right _ (by rw [if_pos hodd]; exact hm)
    · refine ⟨k - h, Or.inr rfl, ?_⟩
      rw [← sh_sh]
      exact Finset.mem_union_right _ (by rw [if_pos hodd]; exact hm)
  rcases Nat.lt_or_ge h (β2 - β1) with hcase | hcase
  · obtain ⟨s, hs, hedge⟩ := hmat (β1 - 1)
    have p1 : Relation.ReflTransGen (step (har k c) S) u (sh u (β1 - 1)) := by
      have := wfree 0 (β1 - 1) (by omega) (fun o _ ho => hfree o (Or.inl (by omega)))
      rwa [sh_zero] at this
    have p2 : step (har k c) S (sh u (β1 - 1)) (sh u (β1 - 1 + s)) :=
      ⟨hfree _ (Or.inl (by omega)), hfree _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), hedge⟩
    have p3 : Relation.ReflTransGen (step (har k c) S) (sh u (β1 - 1 + s)) (sh u m) := by
      rcases le_total (β1 - 1 + s) m with hle | hle
      · exact wfree _ _ hle (fun o h1 h2 => hfree o (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact rtg_symm (wfree _ _ hle
          (fun o h1 h2 => hfree o (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    exact (p1.tail p2).trans p3
  · obtain ⟨s, hs, hedge⟩ := hmat (β2 - 1)
    have p1 : Relation.ReflTransGen (step (har k c) S) (sh u m) (sh u (β2 - 1)) :=
      wfree m (β2 - 1) (by omega) (fun o h1 h2 => hfree o (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have p2 : step (har k c) S (sh u (β2 - 1)) (sh u (β2 - 1 + s)) :=
      ⟨hfree _ (Or.inr (Or.inl ⟨by omega, by omega⟩)),
        hfree _ (Or.inr (Or.inr ⟨by omega, by omega⟩)), hedge⟩
    have p3 : Relation.ReflTransGen (step (har k c) S) (sh u (β2 - 1 + s)) u := by
      rcases le_or_gt (β2 - 1 + s) k with hle | hlt
      · have := wfree _ _ hle (fun o h1 h2 => hfree o (Or.inr (Or.inr ⟨by omega, by omega⟩)))
        rwa [sh_k] at this
      · have heq : sh u (β2 - 1 + s) = sh u (β2 - 1 + s - k) := by
          rw [← sh_add_k u (β2 - 1 + s - k), Nat.sub_add_cancel hlt.le]
        rw [heq]
        have := wfree 0 (β2 - 1 + s - k) (by omega) (fun o h1 h2 => hfree o (Or.inl (by omega)))
        rw [sh_zero] at this
        exact rtg_symm this
    exact rtg_symm ((p1.tail p2).trans p3)


theorem upper {d t c : ℕ} (hd : 1 ≤ d) (hdk : d < k) (ht4 : t ≤ 4 * (d - 1))
    (hc2 : 2 ≤ c) (hck : c < k) (ha : (k - d) + (t + 3) / 4 ≤ c) (U : Finset (Fin k × Bool))
    (hL : ∀ u : Fin k, t + (k - 1 - d) ≤
      2 * c + (if (u, true) ∈ U ∧ (u, false) ∈ U then 1 else 0)) :
    Sep d t (keysC (har k c) U) := by
  have hC := har_conn (k := k) hc2 hck
  apply suff
  · intro P Q hPQ hPn hQn hZ
    have hPQc : (P ∪ Q).card + (Finset.univ \ (P ∪ Q)).card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ (P ∪ Q)
      rw [Fintype.card_fin] at this
      omega
    rw [Finset.card_union_of_disjoint hPQ] at hPQc
    have := cut_bound (τ := (t + 3) / 4) hC P Q hPQ hPn hQn (by omega) (by omega)
    omega
  · intro u D huD hD
    have hN := mindeg hC hck u
    have h1 := Finset.card_union_add_card_inter (Nb (har k c) u) D
    have h2 : (Nb (har k c) u ∪ D).card ≤ k - 1 := by
      rw [← card_univ_erase u]
      apply Finset.card_le_card
      apply Finset.union_subset (Nb_sub _ u)
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => huD (h ▸ hi), Finset.mem_univ _⟩
    have h3 := hL u
    omega

theorem arith_false {k d t n : ℕ} (hd : 2 ≤ d) (hdk : d < k) (ht : 0 < t)
    (h1 : t ≤ 4 * ((d - 1) - (k - 1 - n))) (h2 : t ≤ n + (d - (k - 1 - n)) + 0)
    (hn : n ≤ k - 1) :
    (k - d) + (t + 3) / 4 ≤ n ∧ (t + (k - 1 - d) + 1) / 2 ≤ n := by
  omega

theorem odd_mul_parts {m n : ℕ} (h : (m * n) % 2 = 1) : m % 2 = 1 ∧ n % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one m with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;>
  simp [Nat.mul_mod, h1, h2] at h ⊢

theorem mainStd : ∀ (k d t budget : Nat), 2 ≤ d → d < k → 0 < t →
  let W := Finset (Fin k)
  let varying := fun (x y : W) => (x \ y) ∪ (y \ x)
  let keys := fun (E : Finset W) (U : Finset (Fin k × Bool)) =>
    (E.biUnion (fun e => e.powerset.image (fun a => (e,a)))) ∪
    U.image (fun u => (({u.1} : W), if u.2 then ({u.1} : W) else ∅))
  let works := fun (P : Finset (W × W)) =>
    ∃ read : Finset (W × W) → Finset (W × W) → Finset W → Prop,
      ∀ x y : W, d ≤ (varying x y).card →
        ∀ F : Finset (W × W), F ⊆ P → F.card < t →
          let yes := (P \ F).filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2)
          ∀ C : Finset W, read F yes C ↔ x ∈ C ∨ y ∈ C
  let fits := fun (unary : Bool) =>
    ∃ (E : Finset W) (U : Finset (Fin k × Bool)),
      (∀ e ∈ E, e.card = 2) ∧ (unary = true ∨ U = ∅) ∧
      4 * E.card + U.card ≤ budget ∧ works (keys E U)
  let a := (k-d) + (t+3)/4
  let L := t + (k-1-d)
  let b := max a ((L+1)/2)
  let pairCost := 4 * ((k*b+1)/2)
  (fits false ↔ t ≤ 4*(d-1) ∧ t ≤ k-1+d ∧ pairCost ≤ budget) ∧
  (fits true ↔ t ≤ 4*(d-1) ∧ t ≤ k+d ∧
    (if L % 2 = 1 ∧ a < b then 2*k*b else pairCost) ≤ budget) := by
  intro k d t budget hd hdk ht W varying keys works fits a L b pairCost
  have hworks : ∀ P, works P ↔ Sep d t P := fun P => works_iff d t P
  have hb1 : a ≤ b := le_max_left _ _
  have hb2 : (L + 1) / 2 ≤ b := le_max_right _ _
  have hb3 : b = a ∨ b = (L + 1) / 2 := by
    rcases le_total a ((L + 1) / 2) with h | h
    · right; exact max_eq_right h
    · left; exact max_eq_left h
  have ha_def : a = (k - d) + (t + 3) / 4 := rfl
  have hL_def : L = t + (k - 1 - d) := rfl
  have hpc : pairCost = 4 * ((k * b + 1) / 2) := rfl
  have v0 : Fin k := ⟨0, by omega⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨E, U, hE, hU, hcost, hw⟩
    have hU0 : U = ∅ := by simpa using hU
    subst hU0
    have hS : Sep d t (keysC E ∅) := (hworks _).mp hw
    have hnb : ∀ v, b ≤ (Nb E v).card := by
      intro v
      obtain ⟨g1, g2, -, g4, -⟩ := vertex_facts hE hS hd hdk v
      rw [if_neg (Finset.notMem_empty _)] at g2
      have := arith_false hd hdk ht g1 g2 g4
      exact max_le this.1 this.2
    obtain ⟨g1, g2, -, g4, -⟩ := vertex_facts hE hS hd hdk v0
    rw [if_neg (Finset.notMem_empty _)] at g2
    have hsum := handshake hE
    have hge : ∑ v : Fin k, b ≤ ∑ v : Fin k, (Nb E v).card :=
      Finset.sum_le_sum (fun v _ => hnb v)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
    rw [Finset.card_empty] at hcost
    refine ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    have hbk : b < k := by omega
    have hb2' : 2 ≤ b := by omega
    refine ⟨har k b, ∅, har_card2 hbk, Or.inr rfl, ?_, ?_⟩
    · have := card_har k b
      rw [Finset.card_empty]
      omega
    · apply (hworks _).mpr
      apply upper (by omega) hdk h1 hb2' hbk hb1 ∅
      intro u
      rw [if_neg (by simp)]
      omega
  · rintro ⟨E, U, hE, -, hcost, hw⟩
    have hS : Sep d t (keysC E U) := (hworks _).mp hw
    have hsum := handshake hE
    have hsumU := sum_fiber U
    obtain ⟨g1, g2, g3, g4, -⟩ := vertex_facts hE hS hd hdk v0
    have hi : (if (v0, true) ∈ U then 1 else 0) ≤ 1 := by split_ifs <;> omega
    refine ⟨by omega, by omega, ?_⟩
    by_cases hflex : L % 2 = 1 ∧ a < b
    · rw [if_pos hflex]
      have hper : ∀ v, 2 * b ≤ 2 * (Nb E v).card + (U.filter (fun p => p.1 = v)).card := by
        intro v
        obtain ⟨f1, f2, f3, f4, f5⟩ := vertex_facts hE hS hd hdk v
        by_cases hT : (v, true) ∈ U <;> by_cases hF : (v, false) ∈ U
        · rw [if_pos hT] at f2
          rw [if_pos hF] at f3
          have := f5 hT hF
          omega
        · rw [if_neg hF] at f3
          omega
        · rw [if_neg hT] at f2
          omega
        · rw [if_neg hT] at f2
          omega
      have hge : ∑ v : Fin k, 2 * b ≤
          ∑ v : Fin k, (2 * (Nb E v).card + (U.filter (fun p => p.1 = v)).card) :=
        Finset.sum_le_sum (fun v _ => hper v)
      have hl : ∑ v : Fin k, 2 * b = k * (2 * b) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hr : ∑ v : Fin k, (2 * (Nb E v).card + (U.filter (fun p => p.1 = v)).card) =
          2 * ∑ v : Fin k, (Nb E v).card + ∑ v : Fin k, (U.filter (fun p => p.1 = v)).card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have : 2 * k * b = k * (2 * b) := by ring
      omega
    · rw [if_neg hflex]
      have hper : ∀ v, b ≤ (Nb E v).card := by
        intro v
        obtain ⟨f1, f2, f3, f4, f5⟩ := vertex_facts hE hS hd hdk v
        by_cases hT : (v, true) ∈ U <;> by_cases hF : (v, false) ∈ U
        · rw [if_pos hT] at f2
          rw [if_pos hF] at f3
          omega
        · rw [if_neg hF] at f3
          omega
        · rw [if_neg hT] at f2
          omega
        · rw [if_neg hT] at f2
          omega
      have hge : ∑ v : Fin k, b ≤ ∑ v : Fin k, (Nb E v).card :=
        Finset.sum_le_sum (fun v _ => hper v)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
      omega
  · rintro ⟨h1, h2, h3⟩
    have hb2' : 2 ≤ b := by omega
    by_cases hflex : L % 2 = 1 ∧ a < b
    · rw [if_pos hflex] at h3
      have hbL : 2 * b = L + 1 := by omega
      have hbk : b ≤ k := by omega
      have hm : k * (b - 1) = k * b - k := Nat.mul_sub_one k b
      have hkb : k ≤ k * b := Nat.le_mul_of_pos_right k (by omega)
      have h2kb : 2 * k * b = 2 * (k * b) := by ring
      by_cases hpar : (k * (b - 1)) % 2 = 0
      · have hc2 : 2 ≤ b - 1 := by omega
        refine ⟨har k (b - 1), Finset.univ, har_card2 (by omega), Or.inl rfl, ?_, ?_⟩
        · have hc := card_har k (b - 1)
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
          omega
        · apply (hworks _).mpr
          apply upper (by omega) hdk h1 hc2 (by omega) (by omega) Finset.univ
          intro u
          rw [if_pos ⟨Finset.mem_univ _, Finset.mem_univ _⟩]
          omega
      · have hodd := odd_mul_parts (show (k * (b - 1)) % 2 = 1 by omega)
        have hbk' : b < k := by omega
        refine ⟨har k b, ∅, har_card2 hbk', Or.inr rfl, ?_, ?_⟩
        · have hc := card_har k b
          rw [Finset.card_empty]
          omega
        · apply (hworks _).mpr
          apply upper (by omega) hdk h1 hb2' hbk' hb1 ∅
          intro u
          rw [if_neg (by simp)]
          omega
    · rw [if_neg hflex] at h3
      have hbk : b < k := by omega
      refine ⟨har k b, ∅, har_card2 hbk, Or.inr rfl, ?_, ?_⟩
      · have := card_har k b
        rw [Finset.card_empty]
        omega
      · apply (hworks _).mpr
        apply upper (by omega) hdk h1 hb2' hbk hb1 ∅
        intro u
        rw [if_neg (by simp)]
        omega

end Main

end PEqualNP.Outside.L_lib_2042_aux

theorem PEqualNP.Outside.L_lib_2042 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k d t budget : Nat), 2 ≤ d → d < k → 0 < t →
  let W := Finset (Fin k)
  let varying := fun (x y : W) => (x \ y) ∪ (y \ x)
  let keys := fun (E : Finset W) (U : Finset (Fin k × Bool)) =>
    (E.biUnion (fun e => e.powerset.image (fun a => (e,a)))) ∪
    U.image (fun u => (({u.1} : W), if u.2 then ({u.1} : W) else ∅))
  let works := fun (P : Finset (W × W)) =>
    ∃ read : Finset (W × W) → Finset (W × W) → Finset W → Prop,
      ∀ x y : W, d ≤ (varying x y).card →
        ∀ F : Finset (W × W), F ⊆ P → F.card < t →
          let yes := (P \ F).filter (fun p => x ∩ p.1 = p.2 ∨ y ∩ p.1 = p.2)
          ∀ C : Finset W, read F yes C ↔ x ∈ C ∨ y ∈ C
  let fits := fun (unary : Bool) =>
    ∃ (E : Finset W) (U : Finset (Fin k × Bool)),
      (∀ e ∈ E, e.card = 2) ∧ (unary = true ∨ U = ∅) ∧
      4 * E.card + U.card ≤ budget ∧ works (keys E U)
  let a := (k-d) + (t+3)/4
  let L := t + (k-1-d)
  let b := max a ((L+1)/2)
  let pairCost := 4 * ((k*b+1)/2)
  (fits false ↔ t ≤ 4*(d-1) ∧ t ≤ k-1+d ∧ pairCost ≤ budget) ∧
  (fits true ↔ t ≤ 4*(d-1) ∧ t ≤ k+d ∧
    (if L % 2 = 1 ∧ a < b then 2*k*b else pairCost) ≤ budget) := by
  intro k d t budget hd hdk ht
  have h := PEqualNP.Outside.L_lib_2042_aux.mainStd k d t budget hd hdk ht
  dsimp only at h ⊢
  convert h
