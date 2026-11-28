import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1549

def Cov {n : ℕ} (G : Finset (Fin n × Fin n)) (I O C : Finset (Fin n)) : Prop :=
  (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ I ⊆ C ∧ Disjoint C O

def Ok {n k l : ℕ} (G : Finset (Fin n × Fin n)) (w : Fin n → ℕ) (I O : Finset (Fin n))
    (p : Fin k → Fin n) (q : Fin l → Fin n) (b : ℕ)
    (z : Finset (Fin k) × Finset (Fin l)) : Prop :=
  ∃ C : Finset (Fin n), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
    I ⊆ C ∧ Disjoint C O ∧ C.sum w ≤ b ∧
    (∀ i, i ∈ z.1 ↔ p i ∈ C) ∧ (∀ j, j ∈ z.2 ↔ q j ∈ C)

def hyb {n : ℕ} (A D C1 C2 : Finset (Fin n)) : Finset (Fin n) :=
  C1.filter (fun x => x ∈ A ∨ x ∈ D) ∪ C2.filter (fun x => ¬(x ∈ A ∨ x ∈ D))

theorem mem_hyb_pos {n : ℕ} {A D C1 C2 : Finset (Fin n)} {x : Fin n} (hx : x ∈ A ∨ x ∈ D) :
    x ∈ hyb A D C1 C2 ↔ x ∈ C1 := by
  simp only [hyb, Finset.mem_union, Finset.mem_filter]
  tauto

theorem mem_hyb_neg {n : ℕ} {A D C1 C2 : Finset (Fin n)} {x : Fin n}
    (hx : ¬(x ∈ A ∨ x ∈ D)) : x ∈ hyb A D C1 C2 ↔ x ∈ C2 := by
  simp only [hyb, Finset.mem_union, Finset.mem_filter]
  tauto

theorem sum_hyb {n : ℕ} (w : Fin n → ℕ) (A D C1 C2 : Finset (Fin n)) :
    (hyb A D C1 C2).sum w = (C1.filter (fun x => x ∈ A ∨ x ∈ D)).sum w +
      (C2.filter (fun x => ¬(x ∈ A ∨ x ∈ D))).sum w := by
  unfold hyb
  exact Finset.sum_union (Finset.disjoint_filter_filter_not C1 C2 _)

theorem sum_split {n : ℕ} (w : Fin n → ℕ) (A D C : Finset (Fin n)) :
    C.sum w = (C.filter (fun x => x ∈ A ∨ x ∈ D)).sum w +
      (C.filter (fun x => ¬(x ∈ A ∨ x ∈ D))).sum w :=
  (Finset.sum_filter_add_sum_filter_not C _ w).symm

theorem inter_hyb {n : ℕ} (A D C1 C2 : Finset (Fin n)) : hyb A D C1 C2 ∩ D = C1 ∩ D := by
  ext x
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_hyb_pos (Or.inr h2)).mp h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_hyb_pos (Or.inr h2)).mpr h1, h2⟩

theorem cov_hyb {n : ℕ} {G : Finset (Fin n × Fin n)} {I O A D C1 C2 : Finset (Fin n)}
    (hG : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (h1 : Cov G I O C1) (h2 : Cov G I O C2) (hag : ∀ x ∈ D, (x ∈ C1 ↔ x ∈ C2)) :
    Cov G I O (hyb A D C1 C2) := by
  obtain ⟨e1, i1, o1⟩ := h1
  obtain ⟨e2, i2, o2⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    by_cases ha : e.1 ∈ A ∨ e.1 ∈ D <;> by_cases hc : e.2 ∈ A ∨ e.2 ∈ D
    · rw [mem_hyb_pos ha, mem_hyb_pos hc]
      exact e1 e he
    · rw [mem_hyb_pos ha, mem_hyb_neg hc]
      have hc' : e.2 ∉ A ∧ e.2 ∉ D := not_or.mp hc
      have haD : e.1 ∈ D := by
        by_contra hnd
        exact hc'.1 ((hG e he hnd hc'.2).mp (ha.resolve_right hnd))
      rcases e2 e he with h | h
      · exact Or.inl ((hag _ haD).mpr h)
      · exact Or.inr h
    · rw [mem_hyb_neg ha, mem_hyb_pos hc]
      have ha' : e.1 ∉ A ∧ e.1 ∉ D := not_or.mp ha
      have hcD : e.2 ∈ D := by
        by_contra hnd
        exact ha'.1 ((hG e he ha'.2 hnd).mpr (hc.resolve_right hnd))
      rcases e2 e he with h | h
      · exact Or.inl h
      · exact Or.inr ((hag _ hcD).mpr h)
    · rw [mem_hyb_neg ha, mem_hyb_neg hc]
      exact e2 e he
  · intro x hx
    by_cases h : x ∈ A ∨ x ∈ D
    · rw [mem_hyb_pos h]
      exact i1 hx
    · rw [mem_hyb_neg h]
      exact i2 hx
  · rw [Finset.disjoint_left]
    intro x hx
    by_cases h : x ∈ A ∨ x ∈ D
    · rw [mem_hyb_pos h] at hx
      exact Finset.disjoint_left.mp o1 hx
    · rw [mem_hyb_neg h] at hx
      exact Finset.disjoint_left.mp o2 hx

noncomputable def cands {n : ℕ} (G : Finset (Fin n × Fin n)) (I O D S : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun C => Cov G I O C ∧ C ∩ D = S)

theorem mem_cands {n : ℕ} {G : Finset (Fin n × Fin n)} {I O D S C : Finset (Fin n)} :
    C ∈ cands G I O D S ↔ Cov G I O C ∧ C ∩ D = S := by
  unfold cands
  simp

theorem main {n k l : ℕ} (G : Finset (Fin n × Fin n)) (w : Fin n → ℕ)
    (I O D A : Finset (Fin n)) (p : Fin k → Fin n) (q : Fin l → Fin n)
    (hG : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (hp : ∀ i, p i ∈ D ∨ p i ∈ A) (hq : ∀ j, q j ∈ D ∨ q j ∉ A) :
    ∃ H : Finset (Finset (Fin k) × Finset (Fin l)), H.card ≤ 2 ^ D.card ∧
      (∀ h ∈ H, ∃ b, Ok G w I O p q b h) ∧
      ∀ (b : ℕ) (z : Finset (Fin k) × Finset (Fin l)), Ok G w I O p q b z →
        ∃ h ∈ H, Ok G w I O p q b h ∧ Ok G w I O p q b (h.1, z.2) ∧
          Ok G w I O p q b (z.1, h.2) := by
  classical
  have hex : ∀ S : Finset (Fin n), (cands G I O D S).Nonempty →
      ∃ B, B ∈ cands G I O D S ∧ ∀ C' ∈ cands G I O D S, B.sum w ≤ C'.sum w :=
    fun S hS => Finset.exists_min_image _ (fun C => C.sum w) hS
  choose! best hbm hbmin using hex
  refine ⟨((D.powerset).filter (fun S => (cands G I O D S).Nonempty)).image
      (fun S => (Finset.univ.filter (fun i => p i ∈ best S),
        Finset.univ.filter (fun j => q j ∈ best S))), ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans (Finset.card_powerset D).le)
  · intro h hh
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hh
    have hB := mem_cands.mp (hbm S (Finset.mem_filter.mp hS).2)
    exact ⟨(best S).sum w, best S, hB.1.1, hB.1.2.1, hB.1.2.2, le_rfl,
      fun i => by simp, fun j => by simp⟩
  · rintro b z ⟨C, hCe, hCI, hCO, hCw, hz1, hz2⟩
    have hC : Cov G I O C := ⟨hCe, hCI, hCO⟩
    have hCm : C ∈ cands G I O D (C ∩ D) := mem_cands.mpr ⟨hC, rfl⟩
    have hne : (cands G I O D (C ∩ D)).Nonempty := ⟨C, hCm⟩
    have hB := mem_cands.mp (hbm _ hne)
    have hmin := hbmin _ hne
    have hag : ∀ x ∈ D, (x ∈ best (C ∩ D) ↔ x ∈ C) := by
      intro x hx
      have := Finset.ext_iff.mp hB.2 x
      simp only [Finset.mem_inter] at this
      constructor
      · intro h
        exact (this.mp ⟨h, hx⟩).1
      · intro h
        exact (this.mpr ⟨h, hx⟩).1
    have hag' : ∀ x ∈ D, (x ∈ C ↔ x ∈ best (C ∩ D)) := fun x hx => (hag x hx).symm
    have hCB : hyb A D C (best (C ∩ D)) ∈ cands G I O D (C ∩ D) :=
      mem_cands.mpr ⟨cov_hyb hG hC hB.1 hag', inter_hyb A D C _⟩
    have hBC : hyb A D (best (C ∩ D)) C ∈ cands G I O D (C ∩ D) :=
      mem_cands.mpr ⟨cov_hyb hG hB.1 hC hag, (inter_hyb A D _ C).trans hB.2⟩
    have s1 := hmin _ hCB
    have s2 := hmin _ hBC
    rw [sum_hyb] at s1 s2
    rw [sum_split w A D (best (C ∩ D))] at s1 s2
    have sC := sum_split w A D C
    have hP : ∀ i, p i ∈ A ∨ p i ∈ D := fun i => (hp i).symm
    refine ⟨(Finset.univ.filter (fun i => p i ∈ best (C ∩ D)),
        Finset.univ.filter (fun j => q j ∈ best (C ∩ D))),
      Finset.mem_image.mpr ⟨C ∩ D, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hne⟩, rfl⟩, ?_, ?_, ?_⟩
    · refine ⟨best (C ∩ D), hB.1.1, hB.1.2.1, hB.1.2.2, ?_, fun i => by simp, fun j => by simp⟩
      rw [sum_split w A D (best (C ∩ D))]
      omega
    · obtain ⟨c1, c2, c3⟩ := cov_hyb (A := A) hG hB.1 hC hag
      refine ⟨hyb A D (best (C ∩ D)) C, c1, c2, c3, ?_, ?_, ?_⟩
      · rw [sum_hyb]
        omega
      · intro i
        rw [mem_hyb_pos (hP i)]
        simp
      · intro j
        dsimp only
        rw [hz2 j]
        by_cases hj : q j ∈ D
        · rw [mem_hyb_pos (Or.inr hj)]
          exact (hag _ hj).symm
        · have hn : ¬(q j ∈ A ∨ q j ∈ D) := fun h => h.elim ((hq j).resolve_left hj) hj
          rw [mem_hyb_neg hn]
    · obtain ⟨c1, c2, c3⟩ := cov_hyb (A := A) hG hC hB.1 hag'
      refine ⟨hyb A D C (best (C ∩ D)), c1, c2, c3, ?_, ?_, ?_⟩
      · rw [sum_hyb]
        omega
      · intro i
        dsimp only
        rw [hz1 i, mem_hyb_pos (hP i)]
      · intro j
        dsimp only
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hj : q j ∈ D
        · rw [mem_hyb_pos (Or.inr hj)]
          exact hag _ hj
        · have hn : ¬(q j ∈ A ∨ q j ∈ D) := fun h => h.elim ((hq j).resolve_left hj) hj
          rw [mem_hyb_neg hn]

end PEqualNP.Outside.L_lib_1549

theorem PEqualNP.Outside.L_lib_1549 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k l : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
  (I O D A : Finset (Fin n)) (p : Fin k → Fin n) (q : Fin l → Fin n),
(∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) →
(∀ i, p i ∈ D ∨ p i ∈ A) → (∀ j, q j ∈ D ∨ q j ∉ A) →
let W := Finset (Fin k) × Finset (Fin l)
let ok := fun (b : Nat) (z : W) =>
  ∃ C : Finset (Fin n), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
    I ⊆ C ∧ Disjoint C O ∧ C.sum w ≤ b ∧
    (∀ i, i ∈ z.1 ↔ p i ∈ C) ∧ (∀ j, j ∈ z.2 ↔ q j ∈ C)
∃ H : Finset W, H.card ≤ 2 ^ D.card ∧
  (∀ h ∈ H, ∃ b, ok b h) ∧
  ∀ (b : Nat) (z : W), ok b z →
    ∃ h ∈ H, ok b h ∧ ok b (h.1, z.2) ∧ ok b (z.1, h.2)) := by
  intro n k l G w I O D A p q hG hp hq
  exact PEqualNP.Outside.L_lib_1549.main G w I O D A p q hG hp hq
