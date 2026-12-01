import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace PEqualNP.Outside.L_pcx_080

private noncomputable def mixedLines {m : ℕ} (p : Fin m → Fin m → Prop) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => (∃ j, p i j) ∧ ∃ j, ¬ p i j)

private theorem mem_mixedLines {m : ℕ} {p : Fin m → Fin m → Prop} {i : Fin m} :
    i ∈ mixedLines p ↔ (∃ j, p i j) ∧ ∃ j, ¬ p i j := by
  simp [mixedLines]

private theorem mixedLines_neg {m : ℕ} (p : Fin m → Fin m → Prop) :
    mixedLines (fun i j => ¬ p i j) = mixedLines p := by
  classical
  ext i
  simp only [mem_mixedLines, not_not, and_comm]

private theorem constant_of_not_mixed {m : ℕ} {p : Fin m → Fin m → Prop}
    {i : Fin m} (hi : i ∉ mixedLines p) :
    (∀ j, p i j) ∨ (∀ j, ¬ p i j) := by
  classical
  by_cases h : ∃ j, p i j
  · left
    intro j
    by_contra hj
    exact hi (mem_mixedLines.mpr ⟨h, ⟨j, hj⟩⟩)
  · exact Or.inr (fun j hj => h ⟨j, hj⟩)

private theorem adjacent_of_mixed {m : ℕ} {p : Fin m → Prop}
    (hpos : ∃ a, p a) (hneg : ∃ b, ¬ p b) :
    ∃ a b : Fin m, a.val + 1 = b.val ∧ ¬ (p a ↔ p b) := by
  classical
  by_contra h
  have hadj (a b : Fin m) (hab : a.val + 1 = b.val) : p a ↔ p b := by
    by_contra hdiff
    exact h ⟨a, b, hab, hdiff⟩
  obtain ⟨x, hx⟩ := hpos
  obtain ⟨y, hy⟩ := hneg
  have hzero : 0 < m := Nat.zero_lt_of_lt x.isLt
  have connected (k : ℕ) (hk : k < m) : p ⟨0, hzero⟩ ↔ p ⟨k, hk⟩ := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      have hkm : k < m := Nat.lt_of_succ_lt hk
      exact (ih hkm).trans (hadj ⟨k, hkm⟩ ⟨k + 1, hk⟩ rfl)
  exact hy ((connected y.val y.isLt).mp ((connected x.val x.isLt).mpr hx))

private def boundary {m : ℕ} (U : Finset (Fin m × Fin m)) :
    Finset ((Fin m × Fin m) × (Fin m × Fin m)) :=
  Finset.univ.filter (fun e =>
    ((e.1.1 = e.2.1 ∧ e.1.2.val + 1 = e.2.2.val) ∨
      (e.1.2 = e.2.2 ∧ e.1.1.val + 1 = e.2.1.val)) ∧ ¬ (e.1 ∈ U ↔ e.2 ∈ U))

private theorem mixed_count_le_boundary {m : ℕ} (U : Finset (Fin m × Fin m)) :
    (mixedLines fun i j => (i, j) ∈ U).card +
      (mixedLines fun j i => (i, j) ∈ U).card ≤ (boundary U).card := by
  classical
  let R := mixedLines fun i j => (i, j) ∈ U
  let C := mixedLines fun j i => (i, j) ∈ U
  have row (i : ↥R) : ∃ e : ↥(boundary U),
      e.val.1.1 = i.val ∧ e.val.1.2.val + 1 = e.val.2.2.val := by
    have hi := mem_mixedLines.mp i.property
    obtain ⟨a, b, hab, hdiff⟩ := adjacent_of_mixed hi.1 hi.2
    have he : ((i.val, a), (i.val, b)) ∈ boundary U := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, hab⟩, hdiff⟩
    exact ⟨⟨_, he⟩, rfl, hab⟩
  have col (j : ↥C) : ∃ e : ↥(boundary U), e.val.1.2 = j.val ∧ e.val.2.2 = j.val := by
    have hj := mem_mixedLines.mp j.property
    obtain ⟨a, b, hab, hdiff⟩ := adjacent_of_mixed hj.1 hj.2
    have he : ((a, j.val), (b, j.val)) ∈ boundary U := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, hab⟩, hdiff⟩
    exact ⟨⟨_, he⟩, rfl, rfl⟩
  let f : ↥R ⊕ ↥C → ↥(boundary U) :=
    Sum.elim (fun i => Classical.choose (row i)) (fun j => Classical.choose (col j))
  have rowFirst (i : ↥R) : (f (.inl i)).val.1.1 = i.val :=
    (Classical.choose_spec (row i)).1
  have colFirst (j : ↥C) : (f (.inr j)).val.1.2 = j.val :=
    (Classical.choose_spec (col j)).1
  have distinct (i : ↥R) (j : ↥C) : f (.inl i) ≠ f (.inr j) := by
    intro h
    have hstep : (f (.inl i)).val.1.2.val + 1 = (f (.inl i)).val.2.2.val :=
      (Classical.choose_spec (row i)).2
    have hsame : (f (.inr j)).val.1.2 = (f (.inr j)).val.2.2 :=
      (colFirst j).trans (Classical.choose_spec (col j)).2.symm
    rw [h, hsame] at hstep
    omega
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl k =>
        apply congrArg Sum.inl
        apply Subtype.ext
        exact (rowFirst i).symm.trans
          ((congrArg (fun e : ↥(boundary U) => e.val.1.1) hab).trans (rowFirst k))
      | inr j => exact (distinct i j hab).elim
    | inr j =>
      cases b with
      | inl i => exact (distinct i j hab.symm).elim
      | inr k =>
        apply congrArg Sum.inr
        apply Subtype.ext
        exact (colFirst j).symm.trans
          ((congrArg (fun e : ↥(boundary U) => e.val.1.2) hab).trans (colFirst k))
  simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_le_of_injective f hf

private theorem rectangle_bound {m : ℕ} (U : Finset (Fin m × Fin m)) (i j : Fin m)
    (hi : ∀ k, (i, k) ∉ U) (hj : ∀ k, (k, j) ∉ U) :
    U.card ≤ (mixedLines fun a b => (a, b) ∈ U).card *
      (mixedLines fun b a => (a, b) ∈ U).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card
  rintro ⟨a, b⟩ hab
  exact Finset.mem_product.mpr
    ⟨mem_mixedLines.mpr ⟨⟨b, hab⟩, ⟨j, hj a⟩⟩,
      mem_mixedLines.mpr ⟨⟨a, hab⟩, ⟨i, hi b⟩⟩⟩

private theorem quarter_bound {m q r c : ℕ}
    (hq : q ≤ r * c) (hrc : r + c < m) : 4 * q ≤ m * m := by
  calc
    4 * q ≤ 4 * (r * c) := Nat.mul_le_mul_left 4 hq
    _ ≤ (r + c) * (r + c) := by
      simpa only [Nat.mul_assoc, pow_two] using four_mul_le_sq_add r c
    _ ≤ m * m := Nat.mul_le_mul (Nat.le_of_lt hrc) (Nat.le_of_lt hrc)

private theorem missing_index {m : ℕ} (s : Finset (Fin m)) (hs : s.card < m) :
    ∃ i, i ∉ s := by
  classical
  by_contra h
  have huniv : s = Finset.univ := Finset.eq_univ_of_forall fun i => by
    by_contra hi
    exact h ⟨i, hi⟩
  rw [huniv, Finset.card_fin] at hs
  exact (Nat.lt_irrefl m) hs

private theorem mixed_count_ge_width {m : ℕ} (U : Finset (Fin m × Fin m))
    (hlo : m * m < 4 * U.card) (hhi : 2 * U.card ≤ m * m) :
    m ≤ (mixedLines fun i j => (i, j) ∈ U).card +
      (mixedLines fun j i => (i, j) ∈ U).card := by
  classical
  let R := mixedLines fun i j => (i, j) ∈ U
  let C := mixedLines fun j i => (i, j) ∈ U
  change m ≤ R.card + C.card
  by_contra h
  have hsmall : R.card + C.card < m := Nat.lt_of_not_ge h
  obtain ⟨i, hi⟩ := missing_index R (by omega)
  obtain ⟨j, hj⟩ := missing_index C (by omega)
  rcases constant_of_not_mixed hi with hiFull | hiEmpty <;>
    rcases constant_of_not_mixed hj with hjFull | hjEmpty
  · have hrect := rectangle_bound Uᶜ i j
      (fun k => by simpa only [Finset.mem_compl, not_not] using hiFull k)
      (fun k => by simpa only [Finset.mem_compl, not_not] using hjFull k)
    have hrect' : Uᶜ.card ≤ R.card * C.card := by
      simpa only [Finset.mem_compl, mixedLines_neg, R, C] using hrect
    have hquarter := quarter_bound hrect' hsmall
    have hcards := Finset.card_add_card_compl U
    rw [Fintype.card_prod, Fintype.card_fin] at hcards
    omega
  · exact hjEmpty i (hiFull j)
  · exact hiEmpty j (hjFull i)
  · exact (Nat.not_le_of_lt hlo) (quarter_bound (rectangle_bound U i j hiEmpty hjEmpty) hsmall)

end PEqualNP.Outside.L_pcx_080

theorem PEqualNP.Outside.L_pcx_080 : ∀ (m : ℕ) (U : Finset (Fin m × Fin m)), m * m < 4 * U.card → 2 * U.card ≤ m * m → m ≤ ((Finset.univ : Finset ((Fin m × Fin m) × (Fin m × Fin m))).filter (fun e => ((e.1.1 = e.2.1 ∧ e.1.2.val + 1 = e.2.2.val) ∨ (e.1.2 = e.2.2 ∧ e.1.1.val + 1 = e.2.1.val)) ∧ ¬ (e.1 ∈ U ↔ e.2 ∈ U))).card := by
  intro m U hlo hhi
  exact (PEqualNP.Outside.L_pcx_080.mixed_count_ge_width U hlo hhi).trans
    (PEqualNP.Outside.L_pcx_080.mixed_count_le_boundary U)
