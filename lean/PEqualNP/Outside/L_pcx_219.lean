import PEqualNP.Defs
import PEqualNP.Defs.ProofComplexity

namespace PEqualNP.Outside.L_pcx_219

open ProofComplexity

section Ledger

variable {V : Type} [DecidableEq V] {F : Set (Clause V)} {W : ℕ}

private def Good (F : Set (Clause V)) (W : ℕ) (π : List (Clause V)) : Prop :=
  IsDerivation F π ∧ ∀ C ∈ π, C.card ≤ W

private def Keeps (π ρ : List (Clause V)) : Prop :=
  ∀ C ∈ π, C ∈ ρ

private structure Extension (F : Set (Clause V)) (W : ℕ)
    (π ρ : List (Clause V)) (k : ℕ) : Prop where
  good : Good F W ρ
  keeps : Keeps π ρ
  length : ρ.length ≤ π.length + k

private theorem Extension.refl {π : List (Clause V)} (h : Good F W π) (k : ℕ) :
    Extension F W π π k :=
  ⟨h, fun _ hC => hC, by omega⟩

private theorem Extension.trans {π ρ σ : List (Clause V)} {k l : ℕ}
    (h : Extension F W π ρ k) (g : Extension F W ρ σ l) :
    Extension F W π σ (k + l) :=
  ⟨g.good, fun C hC => g.keeps C (h.keeps C hC), by
    have h₁ := h.length
    have h₂ := g.length
    omega⟩

private theorem Extension.increase {π ρ : List (Clause V)} {k l : ℕ}
    (h : Extension F W π ρ k) (hkl : k ≤ l) : Extension F W π ρ l :=
  ⟨h.good, h.keeps, by have := h.length; omega⟩

private theorem Good.prepend {π : List (Clause V)} {C : Clause V}
    (h : Good F W π) (hd : IsDerivation F (C :: π)) (hC : C.card ≤ W) :
    Extension F W π (C :: π) 1 := by
  refine ⟨⟨hd, ?_⟩, fun D hD => List.mem_cons_of_mem C hD, by simp⟩
  intro D hD
  rcases List.mem_cons.mp hD with rfl | hD
  · exact hC
  · exact h.2 D hD

private def Hits (π : List (Clause V)) (C : Clause V) : Prop :=
  ∃ D ∈ π, D ⊆ C

private theorem Hits.self {π : List (Clause V)} {C : Clause V} (h : C ∈ π) :
    Hits π C :=
  ⟨C, h, Finset.Subset.refl _⟩

private theorem Hits.keep {π ρ : List (Clause V)} {C : Clause V}
    (h : Hits π C) (g : Keeps π ρ) : Hits ρ C := by
  obtain ⟨D, hD, hsub⟩ := h
  exact ⟨D, g D hD, hsub⟩

private theorem Hits.enlarge {π : List (Clause V)} {C D : Clause V}
    (h : Hits π C) (g : C ⊆ D) : Hits π D := by
  obtain ⟨E, hE, hsub⟩ := h
  exact ⟨E, hE, hsub.trans g⟩

private theorem pivot_mem {B C : Clause V} {l : Literal V}
    (h : C ⊆ insert l B) (hn : ¬ C ⊆ B) : l ∈ C := by
  by_contra hl
  apply hn
  intro x hx
  rcases Finset.mem_insert.mp (h hx) with rfl | hx'
  · exact (hl hx).elim
  · exact hx'

private theorem erase_in {B C : Clause V} {l : Literal V}
    (h : C ⊆ insert l B) : C.erase l ⊆ B := by
  intro x hx
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hx
  exact (Finset.mem_insert.mp (h hm)).resolve_left hne

-- Reuse a subclause already contained in the goal, or add one resolvent.
private theorem cutTo {π : List (Clause V)} {B : Clause V} (p : V)
    (g : Good F W π) (hB : B.card ≤ W)
    (hp : Hits π (insert (p, true) B)) (hm : Hits π (insert (p, false) B)) :
    ∃ ρ, Extension F W π ρ 1 ∧ Hits ρ B := by
  classical
  obtain ⟨C, hC, hCt⟩ := hp
  obtain ⟨D, hD, hDf⟩ := hm
  by_cases hc : C ⊆ B
  · exact ⟨π, Extension.refl g 1, C, hC, hc⟩
  by_cases hd : D ⊆ B
  · exact ⟨π, Extension.refl g 1, D, hD, hd⟩
  let R := C.erase (p, true) ∪ D.erase (p, false)
  have hR : R ⊆ B := Finset.union_subset (erase_in hCt) (erase_in hDf)
  have deriv := IsDerivation.res g.1 hC hD
    (show IsResolvent C D R from ⟨p, pivot_mem hCt hc, pivot_mem hDf hd, rfl⟩)
  exact ⟨R :: π, g.prepend deriv ((Finset.card_le_card hR).trans hB),
    R, List.mem_cons_self, hR⟩

private theorem collect {α : Type} (s : Finset α) (π : List (Clause V))
    (g : Good F W π) (k : ℕ) (P : α → List (Clause V) → Prop)
    (mono : ∀ i ρ σ, Keeps ρ σ → P i ρ → P i σ)
    (step : ∀ i ∈ s, ∀ ρ, Good F W ρ → Keeps π ρ →
      ∃ σ, Extension F W ρ σ k ∧ P i σ) :
    ∃ ρ, Extension F W π ρ (s.card * k) ∧ ∀ i ∈ s, P i ρ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨π, Extension.refl g _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨ρ, hρ, hprev⟩ := ih (fun j hj => step j (Finset.mem_insert_of_mem hj))
    obtain ⟨σ, hσ, hnew⟩ := step i (Finset.mem_insert_self _ _) ρ hρ.good hρ.keeps
    refine ⟨σ, ?_, ?_⟩
    · simpa only [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
        using hρ.trans hσ
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hnew
      · exact mono j ρ σ hσ.keeps (hprev j hj)

private theorem collectKeys {α β : Type} [Fintype β] (key : α → β)
    (goal : β → Clause V) (π : List (Clause V)) (g : Good F W π) (k : ℕ)
    (step : ∀ x, ∀ ρ, Good F W ρ → Keeps π ρ →
      ∃ σ, Extension F W ρ σ k ∧ Hits σ (goal (key x))) :
    ∃ ρ, Extension F W π ρ (Fintype.card β * k) ∧ ∀ x, Hits ρ (goal (key x)) := by
  classical
  let P := fun (i : β) (ρ : List (Clause V)) => (∃ x, key x = i) → Hits ρ (goal i)
  have hmono : ∀ i ρ σ, Keeps ρ σ → P i ρ → P i σ :=
    fun _ _ _ hkeep hp hx => (hp hx).keep hkeep
  have hstep : ∀ i ∈ (Finset.univ : Finset β), ∀ ρ, Good F W ρ → Keeps π ρ →
      ∃ σ, Extension F W ρ σ k ∧ P i σ := by
    intro i _ ρ hg hk
    by_cases hi : ∃ x, key x = i
    · obtain ⟨x, rfl⟩ := hi
      obtain ⟨σ, hs, hh⟩ := step x ρ hg hk
      exact ⟨σ, hs, fun _ => hh⟩
    · exact ⟨ρ, Extension.refl hg k, fun h => (hi h).elim⟩
  obtain ⟨ρ, he, hh⟩ := collect Finset.univ π g k P hmono hstep
  exact ⟨ρ, by simpa only [Finset.card_univ] using he,
    fun x => hh (key x) (Finset.mem_univ _) ⟨x, rfl⟩⟩

end Ledger

private abbrev Bits (k : ℕ) := Fin k → Bool

private abbrev Vars (n w : ℕ) :=
  Fin (n * 2 ^ (w + 1)) ⊕ (Fin n ⊕ (Fin (n + 1) × Bits w × Bits w))

private abbrev Entry (n w : ℕ) := Fin n → Bits (w + 1) → Fin (n * 2 ^ (w + 1))

section Cyclic

variable {n w : ℕ} [DecidableEq (Vars n w)]

private def wordVar (z : Fin n) : Vars n w := Sum.inr (Sum.inl z)

private def marker (t : Fin (n + 1)) (a s : Bits w) : Vars n w :=
  Sum.inr (Sum.inr (t, a, s))

private def position {k : ℕ} (hn : 0 < n) (t : ℕ) (j : Fin k) : Fin n :=
  ⟨(t + j.val) % n, Nat.mod_lt _ hn⟩

private def readAt (hn : 0 < n) (x : Bits n) (t k : ℕ) : Bits k :=
  fun j => x (position hn t j)

private def lower (u : Bits (w + 1)) : Bits w := fun j => u j.castSucc

private def upper (u : Bits (w + 1)) : Bits w := fun j => u j.succ

private def window {k : ℕ} (hn : 0 < n) (t : ℕ) (a : Bits k) : Clause (Vars n w) :=
  Finset.univ.image (fun j : Fin k => (wordVar (position hn t j), !a j))

private def wordAx (hn : 0 < n) (e : Entry n w) (i : Fin n) (u : Bits (w + 1)) :
    Clause (Vars n w) :=
  insert (Sum.inl (e i u), true) (window hn i.val u)

private def edgeAx (e : Entry n w) (i : Fin n) (a : Bits w) (u : Bits (w + 1)) :
    Clause (Vars n w) :=
  {(marker i.castSucc a (lower u), false), (Sum.inl (e i u), false),
    (marker i.succ a (upper u), true)}

private def cnf (hn : 0 < n) (e : Entry n w) : Set (Clause (Vars n w)) :=
  {C | ∃ i u, C = wordAx hn e i u} ∪
  {C | ∃ a : Bits w, C = {(marker 0 a a, true)} ∨
    C = {(marker (Fin.last n) a a, false)}} ∪
  {C | ∃ i a u, C = edgeAx e i a u}

private def stateGoal (hn : 0 < n) (t : Fin (n + 1)) (b : Bits w × Bits w) :
    Clause (Vars n w) :=
  insert (marker t b.1 b.2, true) (window hn 0 b.1 ∪ window hn t.val b.2)

private def midGoal (hn : 0 < n) (i : Fin n) (b : Bits w × Bits (w + 1)) :
    Clause (Vars n w) :=
  insert (marker i.succ b.1 (upper b.2), true) (window hn 0 b.1 ∪ window hn i.val b.2)

private def positions (hn : 0 < n) (t k : ℕ) : Finset (Fin n) :=
  Finset.univ.image (position hn t : Fin k → Fin n)

private def mismatch (s : Finset (Fin n)) (x : Bits n) : Clause (Vars n w) :=
  s.image (fun z => (wordVar z, !x z))

private theorem window_read (hn : 0 < n) (x : Bits n) (t k : ℕ) :
    window (w := w) hn t (readAt hn x t k) = mismatch (positions hn t k) x := by
  unfold window readAt positions mismatch
  rw [Finset.image_image]
  rfl

private theorem window_card {k : ℕ} (hn : 0 < n) (t : ℕ) (a : Bits k) :
    (window (w := w) hn t a).card ≤ k :=
  Finset.card_image_le.trans (by simp)

private theorem window_lower (hn : 0 < n) (t : ℕ) (u : Bits (w + 1)) :
    window (w := w) hn t (lower u) ⊆ window hn t u := by
  intro l hl
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
  exact Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, rfl⟩

private theorem upper_read (hn : 0 < n) (x : Bits n) (t : ℕ) :
    upper (readAt hn x t (w + 1)) = readAt hn x (t + 1) w := by
  funext j
  unfold upper readAt
  congr 1
  apply Fin.ext
  change (t + (j.val + 1)) % n = (t + 1 + j.val) % n
  congr 1
  omega

private theorem positions_step (hn : 0 < n) (t k : ℕ) :
    positions hn t (k + 1) =
      insert (position hn t (0 : Fin (k + 1))) (positions hn (t + 1) k) := by
  have hs (j : Fin k) : position hn t j.succ = position hn (t + 1) j := by
    apply Fin.ext
    change (t + (j.val + 1)) % n = (t + 1 + j.val) % n
    congr 1
    omega
  ext z
  constructor
  · intro hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    refine Fin.cases ?_ (fun j => ?_) j
    · exact Finset.mem_insert_self _ _
    · rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  · intro hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, hs j⟩

private theorem read_update (hn : 0 < n) (t k : ℕ) (x : Bits n) {p : Fin n}
    (hp : p ∉ positions hn t k) (v : Bool) :
    readAt hn (Function.update x p v) t k = readAt hn x t k := by
  funext j
  apply Function.update_of_ne
  intro h
  apply hp
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩

private theorem mid_state (hn : 0 < n) (i : Fin n) (x : Bits n) :
    midGoal hn i (readAt hn x 0 w, readAt hn x i.val (w + 1)) =
      insert (wordVar (position hn i.val (0 : Fin (w + 1))),
        !x (position hn i.val (0 : Fin (w + 1))))
        (stateGoal hn i.succ (readAt hn x 0 w, readAt hn x i.succ.val w)) := by
  unfold midGoal stateGoal
  simp only [upper_read, Fin.val_succ, window_read]
  simp only [positions_step hn i.val w, mismatch, Finset.image_insert, Finset.union_insert]
  exact Finset.insert_comm _ _ _

private theorem state_width (hn : 0 < n) (t : Fin (n + 1)) (b : Bits w × Bits w) :
    (stateGoal hn t b).card ≤ 2 * w + 3 := by
  unfold stateGoal
  apply (Finset.card_insert_le _ _).trans
  have h := Finset.card_union_le (window (w := w) hn 0 b.1) (window hn t.val b.2)
  have h₁ := window_card (w := w) hn 0 b.1
  have h₂ := window_card (w := w) hn t.val b.2
  omega

private theorem mid_width (hn : 0 < n) (i : Fin n) (b : Bits w × Bits (w + 1)) :
    (midGoal hn i b).card ≤ 2 * w + 3 := by
  unfold midGoal
  apply (Finset.card_insert_le _ _).trans
  have h := Finset.card_union_le (window (w := w) hn 0 b.1) (window hn i.val b.2)
  have h₁ := window_card (w := w) hn 0 b.1
  have h₂ := window_card (w := w) hn i.val b.2
  omega

private theorem midLine (hn : 0 < n) (e : Entry n w) (i : Fin n) (x : Bits n)
    (π : List (Clause (Vars n w))) (g : Good (cnf hn e) (2 * w + 3) π)
    (hprev : Hits π (stateGoal hn i.castSucc (readAt hn x 0 w, readAt hn x i.val w))) :
    ∃ ρ, Extension (cnf hn e) (2 * w + 3) π ρ 4 ∧
      Hits ρ (midGoal hn i (readAt hn x 0 w, readAt hn x i.val (w + 1))) := by
  let a := readAt hn x 0 w
  let u := readAt hn x i.val (w + 1)
  let p : Vars n w := Sum.inl (e i u)
  let m := marker i.castSucc a (lower u)
  let q := marker i.succ a (upper u)
  let A := wordAx hn e i u
  let B := edgeAx e i a u
  let D := window (w := w) hn i.val u
  let R := insert (q, true) (insert (m, false) D)
  let T := midGoal hn i (a, u)
  have hD : D.card ≤ w + 1 := window_card hn i.val u
  have hA : A.card ≤ 2 * w + 3 := by
    change (insert (p, true) D).card ≤ _
    have h := Finset.card_insert_le (p, true) D
    omega
  have hB : B.card ≤ 2 * w + 3 := by
    change (insert (m, false) (insert (p, false) {(q, true)}) : Clause (Vars n w)).card ≤ _
    have h₁ := Finset.card_insert_le (m, false) (insert (p, false) {(q, true)})
    have h₂ := Finset.card_insert_le (p, false) ({(q, true)} : Clause (Vars n w))
    simp only [Finset.card_singleton] at h₂
    omega
  have hR : R.card ≤ 2 * w + 3 := by
    have h₁ := Finset.card_insert_le (q, true) (insert (m, false) D)
    have h₂ := Finset.card_insert_le (m, false) D
    dsimp only [R]
    omega
  have e₁ : Extension (cnf hn e) (2 * w + 3) π (A :: π) 1 :=
    g.prepend (IsDerivation.ax g.1 (Or.inl (Or.inl ⟨i, u, rfl⟩))) hA
  have e₂ : Extension (cnf hn e) (2 * w + 3) (A :: π) (B :: A :: π) 1 :=
    e₁.good.prepend (IsDerivation.ax e₁.good.1 (Or.inr ⟨i, a, u, rfl⟩)) hB
  have ha : Hits (B :: A :: π) (insert (p, true) R) := by
    apply (Hits.self (List.mem_cons_of_mem B List.mem_cons_self)).enlarge
    change insert (p, true) D ⊆ insert (p, true) (insert (q, true) (insert (m, false) D))
    intro l hl
    simp only [Finset.mem_insert] at hl ⊢
    tauto
  have hb : Hits (B :: A :: π) (insert (p, false) R) := by
    apply (Hits.self (List.mem_cons_self (a := B) (l := A :: π))).enlarge
    change insert (m, false) (insert (p, false) {(q, true)}) ⊆
      insert (p, false) (insert (q, true) (insert (m, false) D))
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl ⊢
    tauto
  obtain ⟨σ, e₃, hr⟩ := cutTo p e₂.good hR ha hb
  have hbefore := (e₁.trans e₂).trans e₃
  have hpos : Hits σ (insert (m, true) T) := by
    apply (hprev.keep hbefore.keeps).enlarge
    change insert (m, true) (window hn 0 a ∪ window hn i.val (lower u)) ⊆
      insert (m, true) (insert (q, true) (window hn 0 a ∪ D))
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_union] at hl ⊢
    rcases hl with he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr (window_lower hn i.val u he)))
  have hneg : Hits σ (insert (m, false) T) := by
    apply hr.enlarge
    change insert (q, true) (insert (m, false) D) ⊆
      insert (m, false) (insert (q, true) (window hn 0 a ∪ D))
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_union] at hl ⊢
    tauto
  obtain ⟨ρ, e₄, hhit⟩ := cutTo m hbefore.good (mid_width hn i (a, u)) hpos hneg
  exact ⟨ρ, hbefore.trans e₄, hhit⟩

private theorem nextLine (hn : 0 < n) (e : Entry n w) (i : Fin n) (x : Bits n)
    (π : List (Clause (Vars n w))) (g : Good (cnf hn e) (2 * w + 3) π)
    (hm : ∀ y : Bits n, Hits π (midGoal hn i (readAt hn y 0 w, readAt hn y i.val (w + 1)))) :
    ∃ ρ, Extension (cnf hn e) (2 * w + 3) π ρ 1 ∧
      Hits ρ (stateGoal hn i.succ (readAt hn x 0 w, readAt hn x i.succ.val w)) := by
  let p := position hn i.val (0 : Fin (w + 1))
  let T := stateGoal hn i.succ (readAt hn x 0 w, readAt hn x i.succ.val w)
  -- A position that recurs in either retained window keeps its literal.
  by_cases h : p ∈ positions hn 0 w ∪ positions hn i.succ.val w
  · have hmem : (wordVar p, !x p) ∈ T := by
      unfold T stateGoal
      simp only [window_read, Finset.mem_insert, Finset.mem_union]
      apply Or.inr
      exact (Finset.mem_union.mp h).imp
        (fun hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        (fun hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    have hx := hm x
    rw [mid_state hn i x] at hx
    change Hits π (insert (wordVar p, !x p) T) at hx
    rw [Finset.insert_eq_of_mem hmem] at hx
    exact ⟨π, Extension.refl g 1, hx⟩
  · have h₀ : p ∉ positions hn 0 w := fun hp => h (Finset.mem_union_left _ hp)
    have h₁ : p ∉ positions hn i.succ.val w := fun hp => h (Finset.mem_union_right _ hp)
    have hv (v : Bool) : Hits π (insert (wordVar p, !v) T) := by
      have hy := hm (Function.update x p v)
      rw [mid_state hn i] at hy
      change Hits π (insert (wordVar p, !(Function.update x p v p))
        (stateGoal hn i.succ (readAt hn (Function.update x p v) 0 w,
          readAt hn (Function.update x p v) i.succ.val w))) at hy
      rwa [Function.update_self, read_update hn 0 w x h₀ v,
        read_update hn i.succ.val w x h₁ v] at hy
    exact cutTo (wordVar p) g (state_width hn i.succ _) (hv false) (hv true)

private theorem bits_card (k : ℕ) : Fintype.card (Bits k) = 2 ^ k := by
  simp only [Bits, Fintype.card_pi_const, Fintype.card_bool]

private theorem pair_card (w : ℕ) : Fintype.card (Bits w × Bits w) = 4 ^ w := by
  simp only [Fintype.card_prod, bits_card, ← mul_pow] <;> rfl

private theorem wide_pair_card (w : ℕ) :
    Fintype.card (Bits w × Bits (w + 1)) = 2 * 4 ^ w := by
  simp only [Fintype.card_prod, bits_card, pow_succ]
  rw [← mul_assoc, ← mul_pow, Nat.mul_comm] <;> rfl

private theorem advance (hn : 0 < n) (e : Entry n w) (i : Fin n)
    (π : List (Clause (Vars n w))) (g : Good (cnf hn e) (2 * w + 3) π)
    (hprev : ∀ x : Bits n,
      Hits π (stateGoal hn i.castSucc (readAt hn x 0 w, readAt hn x i.val w))) :
    ∃ ρ, Extension (cnf hn e) (2 * w + 3) π ρ (9 * 4 ^ w) ∧
      ∀ x : Bits n, Hits ρ (stateGoal hn i.succ (readAt hn x 0 w, readAt hn x i.succ.val w)) := by
  obtain ⟨σ, es, hm⟩ := collectKeys
    (fun x : Bits n => (readAt hn x 0 w, readAt hn x i.val (w + 1))) (midGoal hn i) π g 4
    (fun x ρ hρ hk => midLine hn e i x ρ hρ ((hprev x).keep hk))
  obtain ⟨ρ, er, hf⟩ := collectKeys
    (fun x : Bits n => (readAt hn x 0 w, readAt hn x i.succ.val w)) (stateGoal hn i.succ) σ es.good 1
    (fun x ρ hρ hk => nextLine hn e i x ρ hρ (fun y => (hm y).keep hk))
  refine ⟨ρ, (es.trans er).increase ?_, hf⟩
  rw [wide_pair_card, pair_card]
  omega

private theorem start (hn : 0 < n) (e : Entry n w) :
    ∃ π : List (Clause (Vars n w)), Good (cnf hn e) (2 * w + 3) π ∧ π.length ≤ 2 ^ w ∧
      ∀ x : Bits n, Hits π (stateGoal hn 0 (readAt hn x 0 w, readAt hn x 0 w)) := by
  have g : Good (cnf hn e) (2 * w + 3) [] := ⟨IsDerivation.nil, by simp⟩
  have step (x : Bits n) (ρ : List (Clause (Vars n w))) (hρ : Good (cnf hn e) (2 * w + 3) ρ) :
      ∃ σ, Extension (cnf hn e) (2 * w + 3) ρ σ 1 ∧
        Hits σ (stateGoal hn 0 (readAt hn x 0 w, readAt hn x 0 w)) := by
    let a := readAt hn x 0 w
    let C : Clause (Vars n w) := {(marker 0 a a, true)}
    have hC : C ∈ cnf hn e := Or.inl (Or.inr ⟨a, Or.inl rfl⟩)
    have hsize : C.card ≤ 2 * w + 3 := by
      simp only [C, Finset.card_singleton]
      omega
    refine ⟨C :: ρ, hρ.prepend (IsDerivation.ax hρ.1 hC) hsize,
      (Hits.self List.mem_cons_self).enlarge ?_⟩
    intro l hl
    rw [Finset.mem_singleton.mp hl]
    exact Finset.mem_insert_self _ _
  obtain ⟨π, hp, hh⟩ := collectKeys (fun x : Bits n => readAt hn x 0 w)
    (fun a => stateGoal hn 0 (a, a)) [] g 1 (fun x ρ hρ _ => step x ρ hρ)
  refine ⟨π, hp.good, ?_, hh⟩
  simpa only [List.length_nil, Nat.zero_add, bits_card, Nat.mul_one] using hp.length

private theorem reach (hn : 0 < n) (e : Entry n w) (t : ℕ) (ht : t ≤ n) :
    ∃ π : List (Clause (Vars n w)), Good (cnf hn e) (2 * w + 3) π ∧
      π.length ≤ 2 ^ w + t * (9 * 4 ^ w) ∧
      ∀ x : Bits n, Hits π
        (stateGoal hn ⟨t, Nat.lt_succ_of_le ht⟩ (readAt hn x 0 w, readAt hn x t w)) := by
  induction t with
  | zero =>
    obtain ⟨π, hg, hs, hh⟩ := start hn e
    exact ⟨π, hg, by simpa only [Nat.zero_mul, Nat.add_zero] using hs, hh⟩
  | succ t ih =>
    obtain ⟨π, hg, hs, hh⟩ := ih (by omega)
    let i : Fin n := ⟨t, by omega⟩
    obtain ⟨ρ, hr, hf⟩ := advance hn e i π hg hh
    refine ⟨ρ, hr.good, ?_, hf⟩
    have hl := hr.length
    rw [Nat.succ_mul]
    omega

private theorem position_cycle {k : ℕ} (hn : 0 < n) (j : Fin k) :
    position hn n j = position hn 0 j := by
  apply Fin.ext
  change (n + j.val) % n = (0 + j.val) % n
  rw [Nat.zero_add, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]

private theorem read_cycle (hn : 0 < n) (x : Bits n) (k : ℕ) :
    readAt hn x n k = readAt hn x 0 k := by
  funext j
  exact congrArg x (position_cycle hn j)

private theorem window_cycle {k : ℕ} (hn : 0 < n) (a : Bits k) :
    window (w := w) hn n a = window hn 0 a := by
  simp only [window, position_cycle]

private theorem terminalLine (hn : 0 < n) (e : Entry n w) (x : Bits n)
    (π : List (Clause (Vars n w))) (g : Good (cnf hn e) (2 * w + 3) π)
    (hf : Hits π (stateGoal hn (Fin.last n) (readAt hn x 0 w, readAt hn x n w))) :
    ∃ ρ, Extension (cnf hn e) (2 * w + 3) π ρ 2 ∧
      Hits ρ (window hn 0 (readAt hn x 0 w)) := by
  let a := readAt hn x 0 w
  let p := marker (Fin.last n) a a
  let U : Clause (Vars n w) := {(p, false)}
  let T := window (w := w) hn 0 a
  have hU : U ∈ cnf hn e := Or.inl (Or.inr ⟨a, Or.inr rfl⟩)
  have hsize : U.card ≤ 2 * w + 3 := by
    simp only [U, Finset.card_singleton]
    omega
  have hu := g.prepend (IsDerivation.ax g.1 hU) hsize
  have hp : Hits (U :: π) (insert (p, true) T) := by
    have hh := hf.keep hu.keeps
    simpa only [read_cycle, stateGoal, Fin.val_last, window_cycle, Finset.union_self] using hh
  have hm : Hits (U :: π) (insert (p, false) T) := by
    apply (Hits.self (List.mem_cons_self (a := U) (l := π))).enlarge
    intro l hl
    rw [Finset.mem_singleton.mp hl]
    exact Finset.mem_insert_self _ _
  have hT : T.card ≤ 2 * w + 3 := by
    have := window_card (w := w) hn 0 a
    dsimp only [T]
    omega
  obtain ⟨ρ, hr, ht⟩ := cutTo p hu.good hT hp hm
  exact ⟨ρ, hu.trans hr, ht⟩

private theorem mismatch_insert (s : Finset (Fin n)) (p : Fin n) (x : Bits n) :
    mismatch (w := w) (insert p s) x = insert (wordVar p, !x p) (mismatch s x) := by
  simp only [mismatch, Finset.image_insert]

private theorem mismatch_update (s : Finset (Fin n)) (x : Bits n) {p : Fin n}
    (hp : p ∉ s) (v : Bool) :
    mismatch (w := w) s (Function.update x p v) = mismatch s x := by
  unfold mismatch
  apply Finset.image_congr
  intro z hz
  have hne : z ≠ p := by
    rintro rfl
    exact hp hz
  simp only [Function.update_of_ne hne]

-- Split on each distinct initial position, then resolve the two branch clauses.
private theorem eliminate {F : Set (Clause (Vars n w))} {W : ℕ}
    (s : Finset (Fin n)) (P : Clause (Vars n w)) (π : List (Clause (Vars n w)))
    (g : Good F W π) (hW : P.card + s.card ≤ W)
    (hit : ∀ x : Bits n, Hits π (P ∪ mismatch s x)) :
    ∃ ρ, Extension F W π ρ (2 ^ s.card - 1) ∧ Hits ρ P := by
  induction s using Finset.induction_on generalizing P π with
  | empty =>
    let x : Bits n := fun _ => false
    refine ⟨π, Extension.refl g _, ?_⟩
    simpa only [mismatch, Finset.image_empty, Finset.union_empty] using hit x
  | @insert p s hp ih =>
    rw [Finset.card_insert_of_notMem hp] at hW ⊢
    have branch (v : Bool) (x : Bits n) :
        Hits π (insert (wordVar p, !v) P ∪ mismatch s x) := by
      have hh := hit (Function.update x p v)
      rw [mismatch_insert, Function.update_self, mismatch_update s x hp v, Finset.union_insert] at hh
      simpa only [Finset.insert_union] using hh
    have bound (v : Bool) : (insert (wordVar p, v) P).card + s.card ≤ W := by
      have := Finset.card_insert_le (wordVar p, v) P
      omega
    obtain ⟨ρ, er, hr⟩ := ih (insert (wordVar p, true) P) π g (bound true) (branch false)
    obtain ⟨σ, es, hs⟩ := ih (insert (wordVar p, false) P) ρ er.good (bound false)
      (fun x => (branch true x).keep er.keeps)
    obtain ⟨τ, et, ht⟩ := cutTo (wordVar p) es.good (by omega)
      (hr.keep es.keeps) hs
    refine ⟨τ, ((er.trans es).trans et).increase ?_, ht⟩
    rw [pow_succ]
    have := Nat.two_pow_pos s.card
    omega

private theorem solve (hn : 0 < n) (e : Entry n w) :
    ∃ π : List (Clause (Vars n w)),
      IsRefutation (cnf hn e) π ∧ π.length ≤ 9 * n * 4 ^ w + 5 * 2 ^ w + 1 ∧
        ∀ C ∈ π, C.card ≤ 2 * w + 3 := by
  obtain ⟨π, gp, lp, hp⟩ := reach hn e n (Nat.le_refl n)
  obtain ⟨ρ, er, hr⟩ := collectKeys (fun x : Bits n => readAt hn x 0 w)
    (window hn 0) π gp 2
    (fun x σ hg hk => terminalLine hn e x σ hg ((hp x).keep hk))
  let s := positions hn 0 w
  have hcard : s.card ≤ w := Finset.card_image_le.trans (by simp)
  have hit : ∀ x : Bits n, Hits ρ (∅ ∪ mismatch (w := w) s x) := by
    intro x
    simpa only [window_read, Finset.empty_union] using hr x
  obtain ⟨σ, es, he⟩ := eliminate s ∅ ρ er.good (by
    rw [Finset.card_empty, Nat.zero_add]
    omega) hit
  obtain ⟨C, hC, heC⟩ := he
  have hEmpty : C = ∅ := Finset.subset_empty.mp heC
  refine ⟨σ, ⟨es.good.1, hEmpty ▸ hC⟩, ?_, es.good.2⟩
  have lr := er.length
  rw [bits_card] at lr
  have ls := es.length
  have hpow : 2 ^ s.card ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hcard
  rw [Nat.mul_left_comm n 9, ← Nat.mul_assoc] at lp
  omega

end Cyclic

end PEqualNP.Outside.L_pcx_219

theorem PEqualNP.Outside.L_pcx_219 : ∀ (n w : ℕ) (hn : 0 < n),
    let stride := 2 ^ (w + 1)
    let I := n * stride
    let State := Fin w → Bool
    let Pattern := Fin (w + 1) → Bool
    let V := Fin I ⊕ (Fin n ⊕ (Fin (n + 1) × State × State))
    letI : DecidableEq V := Classical.typeDecidableEq V
    let shared := fun e : Fin I => (Sum.inl e : V)
    let word := fun z : Fin n => (Sum.inr (Sum.inl z) : V)
    let mark := fun (t : Fin (n + 1)) (a s : State) => (Sum.inr (Sum.inr (t, a, s)) : V)
    let pack := fun pat : Pattern => ∑ j : Fin (w + 1), if pat j then 2 ^ j.val else 0
    let entry := fun (i : Fin n) (u : Pattern) =>
      (⟨(i.val * stride + pack u) % I, Nat.mod_lt _ (Nat.mul_pos hn (Nat.two_pow_pos _))⟩ : Fin I)
    let F : Set (PEqualNP.ProofComplexity.Clause V) :=
      {C | ∃ (i : Fin n) (u : Pattern), C = insert (shared (entry i u), true)
        (Finset.univ.image (fun j : Fin (w + 1) =>
          (word ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩, !u j)))} ∪
      {C | ∃ a : State, C = {(mark 0 a a, true)} ∨
        C = {(mark (Fin.last n) a a, false)}} ∪
      {C | ∃ (i : Fin n) (a : State) (u : Pattern),
        C = {(mark i.castSucc a (fun j => u j.castSucc), false), (shared (entry i u), false),
             (mark i.succ a (fun k => u k.succ), true)}}
    ∃ π : List (PEqualNP.ProofComplexity.Clause V),
      PEqualNP.ProofComplexity.IsRefutation F π ∧ π.length ≤ 9 * n * 4 ^ w + 5 * 2 ^ w + 1 ∧
        ∀ C ∈ π, C.card ≤ 2 * w + 3 := by
  intro n w hn
  letI : DecidableEq (PEqualNP.Outside.L_pcx_219.Vars n w) := Classical.typeDecidableEq _
  let e : PEqualNP.Outside.L_pcx_219.Entry n w := fun i u =>
    ⟨(i.val * 2 ^ (w + 1) + ∑ j : Fin (w + 1), if u j then 2 ^ j.val else 0) %
      (n * 2 ^ (w + 1)), Nat.mod_lt _ (Nat.mul_pos hn (Nat.two_pow_pos _))⟩
  exact PEqualNP.Outside.L_pcx_219.solve hn e
