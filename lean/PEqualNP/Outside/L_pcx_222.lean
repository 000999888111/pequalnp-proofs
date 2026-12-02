import Mathlib
import PEqualNP.Defs.ProofComplexity

namespace PEqualNP.Outside.L_pcx_222_aux

open ProofComplexity

section Ledger

variable {V : Type} [DecidableEq V] {F : Set (Clause V)} {W H : ℕ} {bad : V → Prop}
variable {π ρ σ : List (Clause V × ℕ)}

-- Lines are newest first; the two parents of a resolution line belong to its tail.
def Good (F : Set (Clause V)) (W H : ℕ) (bad : V → Prop) :
    List (Clause V × ℕ) → Prop
  | [] => True
  | C :: π =>
      C.1.card ≤ W ∧ C.2 ≤ H ∧
      ((C.1 ∈ F ∧ C.2 = 0) ∨ ∃ (A B : Clause V × ℕ) (v : V),
        A ∈ π ∧ B ∈ π ∧ A.2 < C.2 ∧ B.2 < C.2 ∧
        (v, true) ∈ A.1 ∧ (v, false) ∈ B.1 ∧
        C.1 = A.1.erase (v, true) ∪ B.1.erase (v, false) ∧
        (bad v → A.2 = 0 ∧ B.2 = 0)) ∧
      Good F W H bad π

theorem Good.nil : Good F W H bad [] := trivial

theorem Good.deriv (g : Good F W H bad π) : IsDerivation F (π.map Prod.fst) := by
  induction π with
  | nil => exact IsDerivation.nil
  | cons C π ih =>
    obtain ⟨_, _, hstep, ht⟩ := g
    obtain ⟨hC, _⟩ | ⟨A, B, v, hA, hB, _, _, hvA, hvB, hC, _⟩ := hstep
    · exact IsDerivation.ax (ih ht) hC
    · exact IsDerivation.res (ih ht) (List.mem_map.mpr ⟨A, hA, rfl⟩)
        (List.mem_map.mpr ⟨B, hB, rfl⟩) ⟨v, hvA, hvB, hC⟩

theorem Good.valid (g : Good F W H bad π) :
    ∀ i : Fin π.length, let C := π.get i
      C.1.card ≤ W ∧ C.2 ≤ H ∧
      ((C.1 ∈ F ∧ C.2 = 0) ∨ ∃ (j k : Fin π.length) (v : V),
        let A := π.get j
        let B := π.get k
        i < j ∧ i < k ∧ A.2 < C.2 ∧ B.2 < C.2 ∧
        (v, true) ∈ A.1 ∧ (v, false) ∈ B.1 ∧
        C.1 = A.1.erase (v, true) ∪ B.1.erase (v, false) ∧
        (bad v → A.2 = 0 ∧ B.2 = 0)) := by
  induction π with
  | nil => exact fun i => Fin.elim0 i
  | cons C π ih =>
    obtain ⟨hw, hd, hstep, ht⟩ := g
    intro i
    refine Fin.cases ?_ (fun t => ?_) i
    · refine ⟨hw, hd, ?_⟩
      obtain hC | ⟨A, B, v, hA, hB, hAd, hBd, hvA, hvB, hC, hb⟩ := hstep
      · exact Or.inl hC
      · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hA
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hB
        exact Or.inr ⟨j.succ, k.succ, v, Fin.succ_pos j, Fin.succ_pos k,
          hAd, hBd, hvA, hvB, hC, hb⟩
    · obtain ⟨hw', hd', hstep'⟩ := ih ht t
      refine ⟨hw', hd', ?_⟩
      obtain hC | ⟨j, k, v, hj, hk, hAd, hBd, hvA, hvB, hC, hb⟩ := hstep'
      · exact Or.inl hC
      · exact Or.inr ⟨j.succ, k.succ, v, Fin.succ_lt_succ_iff.mpr hj,
          Fin.succ_lt_succ_iff.mpr hk, hAd, hBd, hvA, hvB, hC, hb⟩

-- Extension, subclause search, and finite collection are adapted from
-- 566b09632ab394e28d144de271f1f4bcbabb378e:lean/PEqualNP/Outside/L_pcx_219.lean
-- to keep the derivation depths and the extra restriction on resolution pivots.
def Keeps (π ρ : List (Clause V × ℕ)) : Prop := ∀ C ∈ π, C ∈ ρ

def Extension (F : Set (Clause V)) (W H : ℕ) (bad : V → Prop)
    (π ρ : List (Clause V × ℕ)) (k : ℕ) : Prop :=
  Good F W H bad ρ ∧ Keeps π ρ ∧ ρ.length ≤ π.length + k

theorem Extension.good {k : ℕ} (e : Extension F W H bad π ρ k) : Good F W H bad ρ := e.1

theorem Extension.keeps {k : ℕ} (e : Extension F W H bad π ρ k) : Keeps π ρ := e.2.1

theorem Extension.length {k : ℕ} (e : Extension F W H bad π ρ k) :
    ρ.length ≤ π.length + k := e.2.2

theorem Extension.refl (g : Good F W H bad π) (k : ℕ) : Extension F W H bad π π k :=
  ⟨g, fun _ hC => hC, Nat.le_add_right _ _⟩

theorem Extension.trans {k l : ℕ} (e₁ : Extension F W H bad π ρ k)
    (e₂ : Extension F W H bad ρ σ l) : Extension F W H bad π σ (k + l) :=
  ⟨e₂.good, fun C hC => e₂.keeps C (e₁.keeps C hC), by
    have h₁ := e₁.length
    have h₂ := e₂.length
    omega⟩

theorem Extension.increase {k l : ℕ} (e : Extension F W H bad π ρ k) (hkl : k ≤ l) :
    Extension F W H bad π ρ l :=
  ⟨e.good, e.keeps, e.length.trans (Nat.add_le_add_left hkl _)⟩

theorem Extension.cons {C : Clause V} {d : ℕ} (g : Good F W H bad ((C, d) :: π)) :
    Extension F W H bad π ((C, d) :: π) 1 :=
  ⟨g, fun A hA => List.mem_cons_of_mem (C, d) hA, by simp⟩

theorem Good.addAx {C : Clause V} (g : Good F W H bad π) (hC : C ∈ F) (hw : C.card ≤ W) :
    Extension F W H bad π ((C, 0) :: π) 1 :=
  Extension.cons ⟨hw, Nat.zero_le H, Or.inl ⟨hC, rfl⟩, g⟩

def Hits (π : List (Clause V × ℕ)) (C : Clause V) (d : ℕ) : Prop :=
  ∃ D k, (D, k) ∈ π ∧ D ⊆ C ∧ k ≤ d

theorem Hits.self {C : Clause V} {d : ℕ} (h : (C, d) ∈ π) : Hits π C d :=
  ⟨C, d, h, Finset.Subset.refl _, le_rfl⟩

theorem Hits.keep {C : Clause V} {d : ℕ} (h : Hits π C d) (g : Keeps π ρ) : Hits ρ C d := by
  obtain ⟨D, k, hD, hsub, hk⟩ := h
  exact ⟨D, k, g _ hD, hsub, hk⟩

theorem Hits.enlarge {C D : Clause V} {d : ℕ} (h : Hits π C d) (g : C ⊆ D) : Hits π D d := by
  obtain ⟨E, k, hE, hsub, hk⟩ := h
  exact ⟨E, k, hE, hsub.trans g, hk⟩

theorem Hits.increase {C : Clause V} {d d' : ℕ} (h : Hits π C d) (hdd' : d ≤ d') :
    Hits π C d' := by
  obtain ⟨D, k, hD, hsub, hk⟩ := h
  exact ⟨D, k, hD, hsub, hk.trans hdd'⟩

theorem pivot_mem {B C : Clause V} {l : Literal V}
    (h : C ⊆ insert l B) (hn : ¬ C ⊆ B) : l ∈ C := by
  by_contra hl
  apply hn
  intro x hx
  rcases Finset.mem_insert.mp (h hx) with rfl | hx'
  · exact (hl hx).elim
  · exact hx'

theorem erase_in {B C : Clause V} {l : Literal V}
    (h : C ⊆ insert l B) : C.erase l ⊆ B := by
  intro x hx
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hx
  exact (Finset.mem_insert.mp (h hm)).resolve_left hne

-- Reuse a subclause already contained in the goal, or add one exact resolvent.
theorem cutTo {B : Clause V} {d : ℕ} (p : V) (g : Good F W H bad π)
    (hB : B.card ≤ W) (hD : d + 1 ≤ H) (hbad : bad p → d = 0)
    (hp : Hits π (insert (p, true) B) d) (hm : Hits π (insert (p, false) B) d) :
    ∃ ρ, Extension F W H bad π ρ 1 ∧ Hits ρ B (d + 1) := by
  classical
  obtain ⟨A, a, hA, hAt, ha⟩ := hp
  obtain ⟨D, b, hDb, hDf, hb⟩ := hm
  by_cases hAs : A ⊆ B
  · exact ⟨π, Extension.refl g 1, A, a, hA, hAs, by omega⟩
  by_cases hDs : D ⊆ B
  · exact ⟨π, Extension.refl g 1, D, b, hDb, hDs, by omega⟩
  let R := A.erase (p, true) ∪ D.erase (p, false)
  have hR : R ⊆ B := Finset.union_subset (erase_in hAt) (erase_in hDf)
  have g' : Good F W H bad ((R, d + 1) :: π) := by
    refine ⟨(Finset.card_le_card hR).trans hB, hD, Or.inr ?_, g⟩
    refine ⟨(A, a), (D, b), p, hA, hDb, Nat.lt_succ_of_le ha, Nat.lt_succ_of_le hb,
      pivot_mem hAt hAs, pivot_mem hDf hDs, rfl, ?_⟩
    intro hbp
    have h0 := hbad hbp
    exact ⟨by omega, by omega⟩
  exact ⟨_, Extension.cons g', R, d + 1, List.mem_cons_self, hR, le_rfl⟩

theorem collect {α : Type} (s : Finset α) (π : List (Clause V × ℕ))
    (g : Good F W H bad π) (k : ℕ) (P : α → List (Clause V × ℕ) → Prop)
    (mono : ∀ i ρ σ, Keeps ρ σ → P i ρ → P i σ)
    (step : ∀ i ∈ s, ∀ ρ, Good F W H bad ρ → Keeps π ρ →
      ∃ σ, Extension F W H bad ρ σ k ∧ P i σ) :
    ∃ ρ, Extension F W H bad π ρ (s.card * k) ∧ ∀ i ∈ s, P i ρ := by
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

theorem collectKeys {α β : Type} [Fintype β] (key : α → β)
    (goal : β → Clause V) (π : List (Clause V × ℕ)) (g : Good F W H bad π) (k d : ℕ)
    (step : ∀ x, ∀ ρ, Good F W H bad ρ → Keeps π ρ →
      ∃ σ, Extension F W H bad ρ σ k ∧ Hits σ (goal (key x)) d) :
    ∃ ρ, Extension F W H bad π ρ (Fintype.card β * k) ∧ ∀ x, Hits ρ (goal (key x)) d := by
  classical
  let P := fun (i : β) (ρ : List (Clause V × ℕ)) => (∃ x, key x = i) → Hits ρ (goal i) d
  have hmono : ∀ i ρ σ, Keeps ρ σ → P i ρ → P i σ :=
    fun _ _ _ hkeep hp hx => (hp hx).keep hkeep
  have hstep : ∀ i ∈ (Finset.univ : Finset β), ∀ ρ, Good F W H bad ρ → Keeps π ρ →
      ∃ σ, Extension F W H bad ρ σ k ∧ P i σ := by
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

-- Adapted from 566b09632ab394e28d144de271f1f4bcbabb378e,
-- lean/PEqualNP/Outside/L_pcx_219.lean (mismatch_insert, mismatch_update, eliminate).
-- Generalized to arbitrary positions and word variables, with depth-annotated resolution.

def badBits {X V : Type} [DecidableEq V] (word : X → V) (s : Finset X)
    (x : X → Bool) : Clause V :=
  s.image (fun z => (word z, Bool.not (x z)))

theorem badBits_insert {X V : Type} [DecidableEq X] [DecidableEq V]
    (word : X → V) (s : Finset X) (p : X) (x : X → Bool) :
    badBits word (insert p s) x = insert (word p, Bool.not (x p)) (badBits word s x) := by
  simp only [badBits, Finset.image_insert]

theorem badBits_update {X V : Type} [DecidableEq X] [DecidableEq V]
    (word : X → V) (s : Finset X) (x : X → Bool) {p : X}
    (hp : p ∉ s) (v : Bool) :
    badBits word s (Function.update x p v) = badBits word s x := by
  unfold badBits
  apply Finset.image_congr
  intro z hz
  have hne : z ≠ p := by
    rintro rfl
    exact hp hz
  simp only [Function.update_of_ne hne]

theorem eliminate {X V : Type} [DecidableEq V] {F : Set (Clause V)} {W H d : ℕ}
    {bad : V → Prop} (word : X → V) (notBad : ∀ p, ¬ bad (word p)) (s : Finset X)
    (P : Clause V) (π : List (Clause V × ℕ)) (g : Good F W H bad π)
    (hW : P.card + s.card ≤ W) (hD : d + s.card ≤ H)
    (hit : ∀ x : X → Bool, Hits π (P ∪ badBits word s x) d) :
    ∃ ρ, Extension F W H bad π ρ (2 ^ s.card - 1) ∧ Hits ρ P (d + s.card) := by
  classical
  induction s using Finset.induction_on generalizing P π with
  | empty =>
    refine ⟨π, Extension.refl g _, ?_⟩
    simpa only [badBits, Finset.image_empty, Finset.union_empty, Finset.card_empty,
      Nat.add_zero] using hit (fun _ => false)
  | @insert p s hp ih =>
    rw [Finset.card_insert_of_notMem hp] at hW hD ⊢
    have branch (v : Bool) (x : X → Bool) :
        Hits π (insert (word p, Bool.not v) P ∪ badBits word s x) d := by
      have hh := hit (Function.update x p v)
      rw [badBits_insert, Function.update_self, badBits_update word s x hp v,
        Finset.union_insert] at hh
      simpa only [Finset.insert_union] using hh
    have bound (v : Bool) : (insert (word p, v) P).card + s.card ≤ W := by
      have := Finset.card_insert_le (word p, v) P
      omega
    have hPrev : d + s.card ≤ H := by omega
    have hNext : d + s.card + 1 ≤ H := by omega
    obtain ⟨ρ, er, hr⟩ := ih (insert (word p, true) P) π g (bound true) hPrev (branch false)
    obtain ⟨σ, es, hs⟩ := ih (insert (word p, false) P) ρ er.good (bound false) hPrev
      (fun x => (branch true x).keep er.keeps)
    obtain ⟨τ, et, ht⟩ := cutTo (word p) es.good (by omega) hNext
      (fun hp' => (notBad p hp').elim) (hr.keep es.keeps) hs
    refine ⟨τ, ((er.trans es).trans et).increase ?_, ?_⟩
    · rw [pow_succ]
      have := Nat.two_pow_pos s.card
      omega
    · simpa only [Nat.add_assoc] using ht

-- The window definitions and modular successor argument are adapted from
-- lean/PEqualNP/Outside/L_pcx_219.lean at 566b09632ab394e28d144de271f1f4bcbabb378e.
private abbrev Bits (k : ℕ) := Fin k → Bool

private abbrev Vars (n w : ℕ) :=
  Fin (n * 2 ^ (w + 1)) ⊕ (Fin n ⊕ (Fin (n + 1) × Bits w × Bits w))

private abbrev Entry (n w : ℕ) := Fin n → Bits (w + 1) → Fin (n * 2 ^ (w + 1))

section Cyclic

variable {n w : ℕ} [DecidableEq (Vars n w)]

private def wordVar (z : Fin n) : Vars n w := Sum.inr (Sum.inl z)

private def marker (t : Fin (n + 1)) (a s : Bits w) : Vars n w :=
  Sum.inr (Sum.inr (t, a, s))

private def sharedVar (e : Fin (n * 2 ^ (w + 1))) : Vars n w := Sum.inl e

private def Shared (v : Vars n w) : Prop := ∃ e, v = sharedVar e

private theorem word_not_shared (z : Fin n) : ¬ Shared (wordVar (w := w) z) := by
  rintro ⟨e, he⟩
  cases he

private theorem marker_not_shared (t : Fin (n + 1)) (a s : Bits w) :
    ¬ Shared (marker t a s) := by
  rintro ⟨e, he⟩
  cases he

private def position {k : ℕ} (hn : 0 < n) (t : ℕ) (j : Fin k) : Fin n :=
  ⟨(t + j.val) % n, Nat.mod_lt _ hn⟩

private def readAt (hn : 0 < n) (x : Bits n) (t k : ℕ) : Bits k :=
  fun j => x (position hn t j)

private def lower (u : Bits (w + 1)) : Bits w := fun j => u j.castSucc

private def upper (u : Bits (w + 1)) : Bits w := fun j => u j.succ

private def window {k : ℕ} (hn : 0 < n) (t : ℕ) (a : Bits k) : Clause (Vars n w) :=
  Finset.univ.image (fun j => (wordVar (position hn t j), Bool.not (a j)))

private def slots (hn : 0 < n) (t k : ℕ) : Finset (Fin n) :=
  Finset.univ.image (position hn t : Fin k → Fin n)

private def mis (s : Finset (Fin n)) (x : Bits n) : Clause (Vars n w) :=
  s.image (fun z => (wordVar z, Bool.not (x z)))

private def wordAx (hn : 0 < n) (e : Entry n w) (i : Fin n) (u : Bits (w + 1)) :
    Clause (Vars n w) :=
  insert (sharedVar (e i u), true) (window hn i.val u)

private def edgeAx (e : Entry n w) (i : Fin n) (a : Bits w) (u : Bits (w + 1)) :
    Clause (Vars n w) :=
  {(marker i.castSucc a (lower u), false), (sharedVar (e i u), false),
    (marker i.succ a (upper u), true)}

private def cnf (hn : 0 < n) (e : Entry n w) : Set (Clause (Vars n w)) :=
  {C | ∃ i u, C = wordAx hn e i u} ∪
  {C | ∃ a, C = {(marker 0 a a, true)} ∨ C = {(marker (Fin.last n) a a, false)}} ∪
  {C | ∃ i a u, C = edgeAx e i a u}

private def width (w : ℕ) : ℕ := max (w + 3) (3 * w + 2)

private theorem mis_card (s : Finset (Fin n)) (x : Bits n) :
    (mis (w := w) s x).card ≤ s.card := Finset.card_image_le

private theorem slots_card (hn : 0 < n) (t k : ℕ) : (slots hn t k).card ≤ k :=
  Finset.card_image_le.trans (by simp)

private theorem window_card {k : ℕ} (hn : 0 < n) (t : ℕ) (a : Bits k) :
    (window (w := w) hn t a).card ≤ k := Finset.card_image_le.trans (by simp)

private theorem window_read (hn : 0 < n) (x : Bits n) (t k : ℕ) :
    window (w := w) hn t (readAt hn x t k) = mis (slots hn t k) x := by
  unfold window readAt slots mis
  rw [Finset.image_image]
  rfl

private theorem mis_union (s t : Finset (Fin n)) (x : Bits n) :
    mis (w := w) (s ∪ t) x = mis s x ∪ mis t x := Finset.image_union _ _

private theorem mis_congr (s : Finset (Fin n)) {x y : Bits n}
    (h : ∀ z ∈ s, x z = y z) : mis (w := w) s x = mis s y := by
  apply Finset.image_congr
  intro z hz
  exact congrArg (fun b => (wordVar z, Bool.not b)) (h z hz)

private theorem mis_mono {s t : Finset (Fin n)} (h : s ⊆ t) (x : Bits n) :
    mis (w := w) s x ⊆ mis t x := Finset.image_subset_image h

private theorem lower_read (hn : 0 < n) (x : Bits n) (t : ℕ) :
    lower (readAt hn x t (w + 1)) = readAt hn x t w := rfl

private theorem upper_read (hn : 0 < n) (x : Bits n) (t : ℕ) :
    upper (readAt hn x t (w + 1)) = readAt hn x (t + 1) w := by
  funext j
  unfold upper readAt
  congr 1
  apply Fin.ext
  change (t + (j.val + 1)) % n = (t + 1 + j.val) % n
  congr 1
  omega

private theorem slots_step (hn : 0 < n) (t k : ℕ) :
    slots hn t (k + 1) = insert (position hn t (0 : Fin (k + 1))) (slots hn (t + 1) k) := by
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

private def patch (s : Finset (Fin n)) (x y : Bits n) : Bits n :=
  fun p => if p ∈ s then y p else x p

private theorem patch_read (hn : 0 < n) (t k : ℕ) (s : Finset (Fin n)) (x y : Bits n)
    (h : Disjoint (slots hn t k) s) : readAt hn (patch s x y) t k = readAt hn x t k := by
  funext j
  have hj : position hn t j ∈ slots hn t k := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  exact if_neg (fun hp => Finset.disjoint_left.mp h hj hp)

private theorem mis_patch_in (s : Finset (Fin n)) (x y : Bits n) :
    mis (w := w) s (patch s x y) = mis s y := by
  apply mis_congr
  intro z hz
  exact if_pos hz

private theorem mis_patch_out (E s : Finset (Fin n)) (x y : Bits n) (h : Disjoint E s) :
    mis (w := w) E (patch s x y) = mis E x := by
  apply mis_congr
  intro z hz
  exact if_neg (fun hp => Finset.disjoint_left.mp h hz hp)

private theorem cover_patch {E M : Finset (Fin n)} (x y : Bits n) :
    mis (w := w) M (patch (M \ E) x y) ⊆ mis E x ∪ mis (M \ E) y := by
  classical
  intro l hl
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hl
  by_cases he : z ∈ E
  · have hs : z ∉ M \ E := fun hs => (Finset.mem_sdiff.mp hs).2 he
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, he, by simp [patch, hs]⟩)
  · have hs : z ∈ M \ E := Finset.mem_sdiff.mpr ⟨hz, he⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hs, by simp [patch, hs]⟩)

private theorem disjoint_extra (E M : Finset (Fin n)) : Disjoint E (M \ E) := by
  rw [Finset.disjoint_left]
  exact fun _ hE hM => (Finset.mem_sdiff.mp hM).2 hE

private def endpointSlots (hn : 0 < n) (l r : Fin (n + 1)) (w : ℕ) : Finset (Fin n) :=
  slots hn l.val w ∪ slots hn r.val w

private theorem endpoint_card (hn : 0 < n) (l r : Fin (n + 1)) (w : ℕ) :
    (endpointSlots hn l r w).card ≤ 2 * w := by
  unfold endpointSlots
  have h₁ := Finset.card_union_le (slots hn l.val w) (slots hn r.val w)
  have h₂ := slots_card hn l.val w
  have h₃ := slots_card hn r.val w
  omega

private def Decor (p q : Vars n w) (B : Clause (Vars n w)) : Clause (Vars n w) :=
  insert (p, false) (insert (q, true) B)

private theorem decor_card (p q : Vars n w) (B : Clause (Vars n w)) :
    (Decor p q B).card ≤ B.card + 2 := by
  have h₁ := Finset.card_insert_le (p, false) (insert (q, true) B)
  have h₂ := Finset.card_insert_le (q, true) B
  unfold Decor
  omega

private abbrev Key (w : ℕ) := Bits w × Bits w × Bits w

private def key (hn : 0 < n) (l r : Fin (n + 1)) (a : Bits w) (x : Bits n) : Key w :=
  (a, readAt hn x l.val w, readAt hn x r.val w)

private def goal (hn : 0 < n) (l r : Fin (n + 1)) (b : Key w) : Clause (Vars n w) :=
  Decor (marker l b.1 b.2.1) (marker r b.1 b.2.2)
    (window hn l.val b.2.1 ∪ window hn r.val b.2.2)

private theorem goal_eq (hn : 0 < n) (l r : Fin (n + 1)) (a : Bits w) (x : Bits n) :
    goal hn l r (key hn l r a x) =
      Decor (marker l a (readAt hn x l.val w)) (marker r a (readAt hn x r.val w))
        (mis (endpointSlots hn l r w) x) := by
  unfold goal key endpointSlots
  rw [window_read, window_read, mis_union]

private theorem goal_card (hn : 0 < n) (l r : Fin (n + 1)) (a : Bits w) (x : Bits n) :
    (goal hn l r (key hn l r a x)).card ≤ 2*w+2 := by
  rw [goal_eq]
  exact (decor_card _ _ _).trans (Nat.add_le_add_right
    ((mis_card _ _).trans (endpoint_card hn l r w)) _)

private theorem patch_key (hn : 0 < n) (l r : Fin (n + 1)) (a : Bits w)
    (M : Finset (Fin n)) (x y : Bits n) :
    key hn l r a (patch (M \ endpointSlots hn l r w) x y) = key hn l r a x := by
  have h := disjoint_extra (endpointSlots hn l r w) M
  change Disjoint (slots hn l.val w ∪ slots hn r.val w) _ at h
  rw [Finset.disjoint_union_left] at h
  unfold key
  rw [patch_read hn _ _ _ _ _ h.1, patch_read hn _ _ _ _ _ h.2]

private abbrev Lines (n w : ℕ) := List (Clause (Vars n w) × ℕ)

private abbrev Fine (hn : 0 < n) (e : Entry n w) (H : ℕ) :=
  Good (cnf hn e) (width w) H Shared

private abbrev Grows (hn : 0 < n) (e : Entry n w) (H : ℕ) :=
  Extension (cnf hn e) (width w) H Shared

private theorem casesThenHide {α : Type} [Fintype α] {e : Entry n w} {H : ℕ}
    {hn : 0 < n} (s : Finset (Fin n)) (P : Clause (Vars n w)) (π : Lines n w)
    (g : Fine hn e H π) (cost d : ℕ) (hW : P.card + s.card ≤ width w) (hD : d + s.card ≤ H)
    (k : Bits n → α) (B : α → Clause (Vars n w)) (hB : ∀ y, B (k y) = P ∪ mis s y)
    (step : ∀ y, ∀ ρ, Fine hn e H ρ → Keeps π ρ →
      ∃ σ, Grows hn e H ρ σ cost ∧ Hits σ (P ∪ mis s y) d) :
    ∃ ρ, Grows hn e H π ρ (Fintype.card α * cost + (2 ^ s.card - 1)) ∧ Hits ρ P (d + s.card) := by
  obtain ⟨ρ, er, hr⟩ := collectKeys k B π g cost d (fun y ρ gr hk => by
    rw [hB]
    exact step y ρ gr hk)
  obtain ⟨σ, es, hs⟩ := eliminate wordVar word_not_shared s P ρ er.good hW hD
    (fun y => by simpa only [hB, badBits, mis] using hr y)
  exact ⟨σ, er.trans es, hs⟩

private theorem edgeCut {H : ℕ} (hn : 0 < n) (e : Entry n w) (i : Fin n) (a : Bits w)
    (x : Bits n) (π : Lines n w) (g : Fine hn e H π) (hH : 1 ≤ H) :
    ∃ ρ, Grows hn e H π ρ 3 ∧ Hits ρ
      (Decor (marker i.castSucc a (readAt hn x i.val w))
        (marker i.succ a (readAt hn x (i.val + 1) w)) (mis (slots hn i.val (w + 1)) x)) 1 := by
  let u := readAt hn x i.val (w + 1)
  let p := sharedVar (w := w) (n := n) (e i u)
  let A := wordAx hn e i u
  let B := edgeAx e i a u
  let p₀ := marker i.castSucc a (lower u)
  let p₁ := marker i.succ a (upper u)
  let D := window (w := w) hn i.val u
  let R := Decor p₀ p₁ D
  have hD : D.card ≤ w + 1 := window_card hn i.val u
  have hwA : A.card ≤ width w := by
    change (insert (p, true) D).card ≤ _
    exact (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right hD 1).trans (by
      unfold width; omega))
  have hwB : B.card ≤ width w := by
    change (insert (p₀, false) (insert (p, false) {(p₁, true)}) : Clause (Vars n w)).card ≤ _
    have h₁ := Finset.card_insert_le (p₀, false) (insert (p, false) {(p₁, true)})
    have h₂ := Finset.card_insert_le (p, false) ({(p₁, true)} : Clause (Vars n w))
    simp only [Finset.card_singleton] at h₂
    unfold width
    omega
  have hwR : R.card ≤ width w := by
    have h := decor_card p₀ p₁ D
    change R.card ≤ D.card + 2 at h
    unfold width
    omega
  have e₁ := g.addAx (C := A) (Or.inl (Or.inl ⟨i, u, rfl⟩)) hwA
  have e₂ := e₁.good.addAx (C := B) (Or.inr ⟨i, a, u, rfl⟩) hwB
  have hp : Hits ((B,0) :: (A,0) :: π) (insert (p,true) R) 0 := by
    apply (Hits.self (List.mem_cons_of_mem (B,0) List.mem_cons_self)).enlarge
    change (insert (p,true) D) ⊆ insert (p,true) (Decor p₀ p₁ D)
    intro z hz
    simp only [Decor, Finset.mem_insert] at hz ⊢
    tauto
  have hm : Hits ((B,0) :: (A,0) :: π) (insert (p,false) R) 0 := by
    apply (Hits.self (List.mem_cons_self (a := (B,0)) (l := (A,0) :: π))).enlarge
    change (insert (p₀,false) (insert (p,false) {(p₁,true)})) ⊆ insert (p,false) (Decor p₀ p₁ D)
    intro z hz
    simp only [Decor, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    tauto
  obtain ⟨ρ, er, hr⟩ := cutTo p e₂.good hwR hH (fun _ => rfl) hp hm
  refine ⟨ρ, (e₁.trans e₂).trans er, ?_⟩
  simpa only [R, p₀, p₁, D, u, lower_read, upper_read, window_read] using hr

private theorem bitExtra_small (hn : 0 < n) (i : Fin n) :
    slots hn i.val (w + 1) \ endpointSlots hn i.castSucc i.succ w ⊆
      {position hn i.val (0 : Fin (w + 1))} := by
  intro z hz
  obtain ⟨hM, hE⟩ := Finset.mem_sdiff.mp hz
  rw [slots_step] at hM
  obtain hz | hz := Finset.mem_insert.mp hM
  · exact Finset.mem_singleton.mpr hz
  · exact (hE (Finset.mem_union_right _ hz)).elim

private theorem stepFor {H : ℕ} (hn : 0 < n) (e : Entry n w) (i : Fin n) (a : Bits w)
    (x : Bits n) (π : Lines n w) (g : Fine hn e H π) (hH : 2 ≤ H) :
    ∃ ρ, Grows hn e H π ρ 7 ∧ Hits ρ (goal hn i.castSucc i.succ (key hn i.castSucc i.succ a x)) 2 := by
  let E := endpointSlots hn i.castSucc i.succ w
  let M := slots hn i.val (w + 1)
  let s := M \ E
  let q := position hn i.val (0 : Fin (w + 1))
  let P := goal hn i.castSucc i.succ (key hn i.castSucc i.succ a x)
  have hsub : s ⊆ {q} := bitExtra_small hn i
  have hs : s.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  have hW : P.card + s.card ≤ width w := by
    have hp := goal_card hn i.castSucc i.succ a x
    change P.card ≤ 2*w+2 at hp
    unfold width
    omega
  have hB (y : Bits n) : P ∪ mis s (fun _ => y q) = P ∪ mis s y := by
    congr 1
    exact mis_congr s (fun z hz => congrArg y (Finset.mem_singleton.mp (hsub hz)).symm)
  have step (y : Bits n) (ρ : Lines n w) (gr : Fine hn e H ρ) (_ : Keeps π ρ) :
      ∃ σ, Grows hn e H ρ σ 3 ∧ Hits σ (P ∪ mis s y) 1 := by
    let z := patch s x y
    obtain ⟨σ, er, hr⟩ := edgeCut hn e i a z ρ gr (by omega)
    refine ⟨σ, er, hr.enlarge ?_⟩
    have hk := patch_key hn i.castSucc i.succ a M x y
    have hl := congrArg (fun b : Key w => b.2.1) hk
    have hr' := congrArg (fun b : Key w => b.2.2) hk
    change readAt hn z i.val w = readAt hn x i.val w at hl
    change readAt hn z (i.val + 1) w = readAt hn x (i.val + 1) w at hr'
    dsimp only [P]
    rw [goal_eq, hl, hr']
    have hc : mis (w := w) M z ⊆ mis E x ∪ mis s y := cover_patch x y
    intro v hv
    simp only [Decor, Finset.mem_insert, Finset.mem_union] at hv ⊢
    rcases hv with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · rcases Finset.mem_union.mp (hc h) with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
  obtain ⟨ρ, er, hr⟩ := casesThenHide s P π g 3 1 hW (by omega) (fun y => y q)
    (fun b : Bool => P ∪ mis s (fun _ => b)) hB step
  have hpow : 2 ^ s.card ≤ 2 := (Nat.pow_le_pow_right (by decide) hs).trans (by decide)
  refine ⟨ρ, er.increase ?_, hr.increase (by omega)⟩
  simp only [Fintype.card_bool]
  omega

private noncomputable def restrict (s : Finset (Fin n)) (C : Clause (Vars n w)) :
    Clause (Vars n w) := by
  classical
  exact C.filter (fun v => ∃ z ∈ s, v.1 = wordVar z)

private theorem restrict_mis {s M : Finset (Fin n)} (h : s ⊆ M) (x : Bits n) :
    restrict s (mis (w := w) M x) = mis s x := by
  classical
  ext l
  change l ∈ (mis (w := w) M x).filter (fun v => ∃ z ∈ s, v.1 = wordVar z) ↔ l ∈ mis s x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hM, z, hz, he⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hM
    have hj : j = z := Sum.inl.inj (Sum.inr.inj he)
    exact Finset.mem_image.mpr ⟨j, hj ▸ hz, rfl⟩
  · intro hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨Finset.mem_image.mpr ⟨z, h hz, rfl⟩, z, hz, rfl⟩

set_option maxHeartbeats 1000000 in
private theorem branchCut {H d : ℕ} {hn : 0 < n} {e : Entry n w}
    (l m r : Fin (n + 1)) (a : Bits w) (x y : Bits n) (π : Lines n w)
    (g : Fine hn e H π) (hH : d + 1 ≤ H)
    (L : ∀ b z, Hits π (goal hn l m (key hn l m b z)) d)
    (R : ∀ b z, Hits π (goal hn m r (key hn m r b z)) d) :
    ∃ ρ, Grows hn e H π ρ 1 ∧
      Hits ρ (goal hn l r (key hn l r a x) ∪
        mis (slots hn m.val w \ endpointSlots hn l r w) y) (d + 1) := by
  let E := endpointSlots hn l r w
  let M := slots hn m.val w
  let s := M \ E
  let z := patch s x y
  let p := marker m a (readAt hn z m.val w)
  let B := goal hn l r (key hn l r a x) ∪ mis s y
  have hs : s.card ≤ w := (Finset.card_le_card Finset.sdiff_subset).trans (slots_card hn m.val w)
  have hB : B.card ≤ width w := by
    have hu := Finset.card_union_le (goal hn l r (key hn l r a x)) (mis (w := w) s y)
    change B.card ≤ _ at hu
    have hg := goal_card hn l r a x
    have hm := mis_card (w := w) s y
    unfold width
    omega
  have hd := disjoint_extra E M
  have hlE : slots hn l.val w ⊆ E := Finset.subset_union_left
  have hrE : slots hn r.val w ⊆ E := Finset.subset_union_right
  have hlD := Finset.disjoint_left.mpr (fun _ h => Finset.disjoint_left.mp hd (hlE h))
  have hrD := Finset.disjoint_left.mpr (fun _ h => Finset.disjoint_left.mp hd (hrE h))
  have hl := patch_read hn l.val w s x y hlD
  have hr := patch_read hn r.val w s x y hrD
  have hm : mis (w := w) M z ⊆ mis E x ∪ mis s y := cover_patch x y
  have hlm : mis (w := w) (slots hn l.val w) z ⊆ mis E x := by
    change mis _ (patch s x y) ⊆ _
    rw [mis_patch_out _ _ _ _ hlD]
    exact mis_mono hlE x
  have hrm : mis (w := w) (slots hn r.val w) z ⊆ mis E x := by
    change mis _ (patch s x y) ⊆ _
    rw [mis_patch_out _ _ _ _ hrD]
    exact mis_mono hrE x
  have hpos : Hits π (insert (p, true) B) d := by
    apply (L a z).enlarge
    intro v hv
    rw [goal_eq, endpointSlots, mis_union, hl] at hv
    change v ∈ insert (p, true) (goal hn l r (key hn l r a x) ∪ mis s y)
    rw [goal_eq]
    change v ∈ Decor (marker l a (readAt hn x l.val w)) p
      (mis (slots hn l.val w) z ∪ mis M z) at hv
    change v ∈ insert (p,true) (Decor (marker l a (readAt hn x l.val w))
      (marker r a (readAt hn x r.val w)) (mis E x) ∪ mis s y)
    simp only [Decor, Finset.mem_insert, Finset.mem_union] at hv ⊢
    have h1 : v ∈ mis (w := w) (slots hn l.val w) z → v ∈ mis E x := fun h => hlm h
    have h2 : v ∈ mis (w := w) M z → v ∈ mis E x ∨ v ∈ mis s y :=
      fun h => Finset.mem_union.mp (hm h)
    tauto
  have hneg : Hits π (insert (p, false) B) d := by
    apply (R a z).enlarge
    intro v hv
    rw [goal_eq, endpointSlots, mis_union, hr] at hv
    change v ∈ insert (p, false) (goal hn l r (key hn l r a x) ∪ mis s y)
    rw [goal_eq]
    change v ∈ Decor p (marker r a (readAt hn x r.val w))
      (mis M z ∪ mis (slots hn r.val w) z) at hv
    change v ∈ insert (p,false) (Decor (marker l a (readAt hn x l.val w))
      (marker r a (readAt hn x r.val w)) (mis E x) ∪ mis s y)
    simp only [Decor, Finset.mem_insert, Finset.mem_union] at hv ⊢
    have h1 : v ∈ mis (w := w) (slots hn r.val w) z → v ∈ mis E x := fun h => hrm h
    have h2 : v ∈ mis (w := w) M z → v ∈ mis E x ∨ v ∈ mis s y :=
      fun h => Finset.mem_union.mp (hm h)
    tauto
  exact cutTo p g hB hH (fun hp => (marker_not_shared _ _ _ hp).elim) hpos hneg

private theorem bits_card (w : ℕ) : Fintype.card (Bits w) = 2 ^ w := by
  simp [Bits, Fintype.card_fun]

private theorem key_card (w : ℕ) : Fintype.card (Key w) = 8 ^ w := by
  simp only [Key, Fintype.card_prod, bits_card]
  calc
    2 ^ w * (2 ^ w * 2 ^ w) = (2 * (2 * 2)) ^ w := by simp only [Nat.mul_pow]
    _ = 8 ^ w := rfl

private theorem joinFor {H d : ℕ} {hn : 0 < n} {e : Entry n w}
    (l m r : Fin (n + 1)) (a : Bits w) (x : Bits n) (π : Lines n w)
    (g : Fine hn e H π) (hH : d + 1 + w ≤ H)
    (L : ∀ b z, Hits π (goal hn l m (key hn l m b z)) d)
    (R : ∀ b z, Hits π (goal hn m r (key hn m r b z)) d) :
    ∃ ρ, Grows hn e H π ρ (2 * 2 ^ w) ∧
      Hits ρ (goal hn l r (key hn l r a x)) (d + 1 + w) := by
  let M := slots hn m.val w
  let E := endpointSlots hn l r w
  let s := M \ E
  let P := goal hn l r (key hn l r a x)
  let k := fun y : Bits n => readAt hn (patch s x y) m.val w
  let B := fun b : Bits w => P ∪ restrict s (window hn m.val b)
  have hsM : s ⊆ M := Finset.sdiff_subset
  have hs : s.card ≤ w := (Finset.card_le_card hsM).trans (slots_card hn m.val w)
  have hW : P.card + s.card ≤ width w := by
    have hg := goal_card hn l r a x
    change P.card ≤ _ at hg
    unfold width
    omega
  have hB (y : Bits n) : B (k y) = P ∪ mis s y := by
    dsimp only [B, k]
    rw [window_read]
    change P ∪ restrict s (mis M (patch s x y)) = P ∪ mis s y
    rw [restrict_mis hsM, mis_patch_in]
  obtain ⟨ρ, er, hr⟩ := casesThenHide s P π g 1 (d+1) hW (by omega) k B hB
    (fun y σ gs hk => branchCut l m r a x y σ gs (by omega)
      (fun b z => (L b z).keep hk) (fun b z => (R b z).keep hk))
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hpos := Nat.two_pow_pos w
  refine ⟨ρ, er.increase ?_, hr.increase (by omega)⟩
  simp only [bits_card, Nat.mul_one, Nat.two_mul]
  omega

private theorem joinAll {H d : ℕ} {hn : 0 < n} {e : Entry n w}
    (l m r : Fin (n + 1)) (π : Lines n w) (g : Fine hn e H π) (hH : d + 1 + w ≤ H)
    (L : ∀ b z, Hits π (goal hn l m (key hn l m b z)) d)
    (R : ∀ b z, Hits π (goal hn m r (key hn m r b z)) d) :
    ∃ ρ, Grows hn e H π ρ (2 * 16 ^ w) ∧
      ∀ a x, Hits ρ (goal hn l r (key hn l r a x)) (d + 1 + w) := by
  obtain ⟨ρ, er, hr⟩ := collectKeys (fun z : Bits w × Bits n => key hn l r z.1 z.2)
    (goal hn l r) π g (2 * 2 ^ w) (d+1+w)
    (fun z ρ gr hk => joinFor l m r z.1 z.2 ρ gr hH
      (fun b x => (L b x).keep hk) (fun b x => (R b x).keep hk))
  refine ⟨ρ, ?_, fun a x => hr (a, x)⟩
  have h : 16 ^ w = 8 ^ w * 2 ^ w := by
    rw [← Nat.mul_pow]
  simpa only [key_card, h, Nat.mul_left_comm (8 ^ w) 2, Nat.mul_assoc] using er

private theorem stepAll {H : ℕ} (hn : 0 < n) (e : Entry n w) (i : Fin n)
    (π : Lines n w) (g : Fine hn e H π) (hH : 2 ≤ H) :
    ∃ ρ, Grows hn e H π ρ (7 * 16 ^ w) ∧
      ∀ a x, Hits ρ (goal hn i.castSucc i.succ (key hn i.castSucc i.succ a x)) 2 := by
  obtain ⟨ρ, er, hr⟩ := collectKeys (fun z : Bits w × Bits n => key hn i.castSucc i.succ z.1 z.2)
    (goal hn i.castSucc i.succ) π g 7 2
    (fun z ρ gr _ => stepFor hn e i z.1 z.2 ρ gr hH)
  refine ⟨ρ, er.increase ?_, fun a x => hr (a, x)⟩
  rw [key_card, Nat.mul_comm (8 ^ w) 7]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

private def fuelDepth (w k : ℕ) : ℕ := (w+1)*k + 2

private theorem depth_succ (w k : ℕ) : fuelDepth w (k+1) = fuelDepth w k + 1 + w := by
  unfold fuelDepth
  rw [Nat.mul_succ]
  omega

private def budget (w len : ℕ) : ℕ := len * (7 * 16 ^ w) + (len-1) * (2 * 16 ^ w)

private theorem budget_split (w a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    budget w a + budget w b + 2*16^w = budget w (a+b) := by
  have he : a + b - 1 = (a-1)+(b-1)+1 := by omega
  unfold budget
  rw [he]
  simp only [Nat.add_mul, Nat.one_mul]
  ac_rfl

private theorem intervals {H : ℕ} (hn : 0 < n) (e : Entry n w) (k : ℕ)
    (hH : fuelDepth w k ≤ H) (l r : Fin (n + 1)) (hlt : l.val < r.val)
    (hk : r.val - l.val ≤ 2 ^ k) (π : Lines n w) (g : Fine hn e H π) :
    ∃ ρ, Grows hn e H π ρ (budget w (r.val-l.val)) ∧
      ∀ a x, Hits ρ (goal hn l r (key hn l r a x)) (fuelDepth w k) := by
  induction k generalizing l r π with
  | zero =>
    simp only [pow_zero] at hk
    have hs : r.val = l.val+1 := by omega
    let i : Fin n := ⟨l.val, by have := r.isLt; omega⟩
    have hl : i.castSucc = l := Fin.ext rfl
    have hr : i.succ = r := Fin.ext hs.symm
    have hb : budget w (r.val-l.val) = 7 * 16 ^ w := by
      rw [show r.val-l.val = 1 by omega]
      simp [budget]
    rw [hb, ← hl, ← hr]
    exact stepAll hn e i π g (by simpa only [fuelDepth, Nat.mul_zero, Nat.zero_add] using hH)
  | succ k ih =>
    rw [depth_succ] at hH ⊢
    by_cases hb : r.val-l.val ≤ 2 ^ k
    · obtain ⟨ρ, er, hr⟩ := ih (by omega) l r hlt hb π g
      exact ⟨ρ, er, fun a x => (hr a x).increase (by omega)⟩
    · have hpow := Nat.two_pow_pos k
      have hsum : r.val-l.val ≤ 2^k + 2^k := by
        simpa only [pow_succ, Nat.mul_two] using hk
      let m : Fin (n+1) := ⟨l.val+2^k, by have := r.isLt; omega⟩
      have hlm : l.val < m.val := by change l.val < l.val + 2^k; omega
      have hmr : m.val < r.val := by change l.val + 2^k < r.val; omega
      have hml : m.val-l.val ≤ 2^k := by change (l.val+2^k)-l.val ≤ 2^k; omega
      have hrm : r.val-m.val ≤ 2^k := by change r.val-(l.val+2^k) ≤ 2^k; omega
      obtain ⟨ρ, el, hl⟩ := ih (by omega) l m hlm hml π g
      obtain ⟨σ, er, hr⟩ := ih (by omega) m r hmr hrm ρ el.good
      obtain ⟨τ, ej, hj⟩ := joinAll l m r σ er.good hH (fun a x => (hl a x).keep er.keeps) hr
      refine ⟨τ, ?_, hj⟩
      have hsplit := budget_split w (m.val-l.val) (r.val-m.val) (by omega) (by omega)
      rw [show (m.val-l.val)+(r.val-m.val) = r.val-l.val by omega] at hsplit
      exact hsplit ▸ (el.trans er).trans ej

private theorem position_cycle {k : ℕ} (hn : 0 < n) (j : Fin k) :
    position hn n j = position hn 0 j := by
  apply Fin.ext
  change (n + j.val) % n = (0 + j.val) % n
  rw [Nat.zero_add, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]

private theorem read_cycle (hn : 0 < n) (x : Bits n) (k : ℕ) :
    readAt hn x n k = readAt hn x 0 k := by
  funext j
  exact congrArg x (position_cycle hn j)

private theorem window_cycle (hn : 0 < n) (b : Bits w) :
    window (w := w) hn n b = window hn 0 b := by
  simp only [window, position_cycle]

private theorem unit_hit {C : Clause (Vars n w)} {p : Vars n w} {v : Bool}
    {π : Lines n w} {d : ℕ} (h : ({(p,v)},0) ∈ π) : Hits π (insert (p,v) C) d := by
  refine ((Hits.self h).enlarge ?_).increase (Nat.zero_le d)
  intro l hl
  rw [Finset.mem_singleton.mp hl]
  exact Finset.mem_insert_self _ _

private theorem terminalFor {H d : ℕ} (hn : 0 < n) (e : Entry n w) (x : Bits n)
    (π : Lines n w) (g : Fine hn e H π) (hH : d+2 ≤ H)
    (h : Hits π (goal hn 0 (Fin.last n) (key hn 0 (Fin.last n) (readAt hn x 0 w) x)) d) :
    ∃ ρ, Grows hn e H π ρ 4 ∧ Hits ρ (window hn 0 (readAt hn x 0 w)) (d+2) := by
  let a := readAt hn x 0 w
  let p := marker (n := n) 0 a a
  let q := marker (Fin.last n) a a
  let A : Clause (Vars n w) := {(p,true)}
  let B : Clause (Vars n w) := {(q,false)}
  let T := window (w := w) hn 0 a
  have hw₁ : 1 ≤ width w := by unfold width; omega
  have hwT : T.card ≤ w := window_card _ _ _
  have hw₂ : (insert (q,true) T).card ≤ width w := by
    have hc := Finset.card_insert_le (q,true) T
    unfold width
    omega
  have hw₃ : T.card ≤ width w := by unfold width; omega
  have ha := g.addAx (C := A) (Or.inl (Or.inr ⟨a, Or.inl rfl⟩)) (by simpa only [A, Finset.card_singleton] using hw₁)
  have hb := ha.good.addAx (C := B) (Or.inl (Or.inr ⟨a, Or.inr rfl⟩)) (by simpa only [B, Finset.card_singleton] using hw₁)
  have hp : Hits ((B,0)::(A,0)::π) (insert (p,true) (insert (q,true) T)) d :=
    unit_hit (List.mem_cons_of_mem (B,0) List.mem_cons_self)
  have hm : Hits ((B,0)::(A,0)::π) (insert (p,false) (insert (q,true) T)) d := by
    have h' := h.keep (ha.trans hb).keeps
    simpa only [goal, key, Fin.val_zero, Fin.val_last, read_cycle, a, window_cycle,
      Finset.union_self, Decor, p, q, T] using h'
  obtain ⟨σ, es, hs⟩ := cutTo p hb.good hw₂ (by omega)
    (fun hp => (marker_not_shared _ _ _ hp).elim) hp hm
  have hq : Hits σ (insert (q,false) T) (d+1) :=
    unit_hit (es.keeps (B,0) List.mem_cons_self)
  obtain ⟨ρ, er, hr⟩ := cutTo q es.good hw₃ (by omega)
    (fun hq => (marker_not_shared _ _ _ hq).elim) hs hq
  exact ⟨ρ, ((ha.trans hb).trans es).trans er, hr⟩

private def cap (n w : ℕ) := (w+1) * Nat.clog 2 n + w + 4

private theorem solve (hn : 0 < n) (e : Entry n w) :
    ∃ π : Lines n w, IsRefutation (cnf hn e) (π.map Prod.fst) ∧
      π.length ≤ 10*n*16^w + 5*2^w + 1 ∧
      Good (cnf hn e) (width w) (cap n w) Shared π := by
  let k := Nat.clog 2 n
  let d := fuelDepth w k
  let H := cap n w
  have hH : d + 2 + w = H := by
    dsimp only [d, H, fuelDepth, cap, k]
    omega
  have g : Fine hn e H [] := Good.nil
  obtain ⟨π, ep, hp⟩ := intervals hn e k (by change d ≤ H; omega) 0 (Fin.last n) (by simpa using hn)
    (by simpa only [Fin.val_last, Fin.val_zero, Nat.sub_zero] using Nat.le_pow_clog (by decide : 1 < 2) n) [] g
  obtain ⟨ρ, er, hr⟩ := collectKeys (fun x : Bits n => readAt hn x 0 w) (window hn 0) π ep.good 4 (d+2)
    (fun x σ gs hk => terminalFor hn e x σ gs (by change d+2 ≤ H; omega) ((hp _ x).keep hk))
  let s := slots hn 0 w
  have hcard : s.card ≤ w := slots_card hn 0 w
  have hit (x : Bits n) : Hits ρ (∅ ∪ badBits (wordVar (w := w)) s x) (d+2) := by
    simpa only [window_read, Finset.empty_union, badBits, mis, s] using hr x
  have hwidth : (∅ : Clause (Vars n w)).card + s.card ≤ width w := by
    rw [Finset.card_empty, Nat.zero_add]
    unfold width
    omega
  obtain ⟨σ, es, C, z, hC, hEmpty, _⟩ := eliminate wordVar word_not_shared s ∅ ρ er.good
    hwidth (by omega) hit
  have he : C = ∅ := Finset.subset_empty.mp hEmpty
  refine ⟨σ, ⟨es.good.deriv, ?_⟩, ?_, es.good⟩
  · exact List.mem_map.mpr ⟨(C,z), hC, he⟩
  · have lp := ep.length
    simp only [List.length_nil, Nat.zero_add, Fin.val_zero, Fin.val_last, Nat.sub_zero] at lp
    have lr := er.length
    rw [bits_card, Nat.mul_comm (2^w) 4] at lr
    have ls := es.length
    have hpow : 2 ^ s.card ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hcard
    have hb : budget w n ≤ 9 * (n * 16^w) := by
      unfold budget
      calc
        _ ≤ n * (7*16^w) + n * (2*16^w) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
        _ = _ := by ring
    rw [Nat.mul_assoc 10]
    have hnon : 0 < n * 16^w := Nat.mul_pos hn (Nat.pow_pos (by decide))
    omega

private theorem solveIndexed (hn : 0 < n) (e : Entry n w) :
    ∃ π : Lines n w, IsRefutation (cnf hn e) (π.map Prod.fst) ∧
      π.length ≤ 10*n*16^w + 5*2^w + 1 ∧
      ∀ i : Fin π.length, let C := π.get i
        C.1.card ≤ width w ∧ C.2 ≤ cap n w ∧
        ((C.1 ∈ cnf hn e ∧ C.2 = 0) ∨ ∃ (j k : Fin π.length) (v : Vars n w),
          let A := π.get j
          let B := π.get k
          i < j ∧ i < k ∧ A.2 < C.2 ∧ B.2 < C.2 ∧
          (v, true) ∈ A.1 ∧ (v, false) ∈ B.1 ∧
          C.1 = A.1.erase (v, true) ∪ B.1.erase (v, false) ∧
          (Shared v → A.2 = 0 ∧ B.2 = 0)) := by
  obtain ⟨π, hr, hl, hg⟩ := solve hn e
  exact ⟨π, hr, hl, hg.valid⟩

end Cyclic

end PEqualNP.Outside.L_pcx_222_aux

theorem PEqualNP.Outside.L_pcx_222 : ∀ (n w : ℕ) (hn : 0 < n),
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
    ∃ π : List (PEqualNP.ProofComplexity.Clause V × ℕ),
      PEqualNP.ProofComplexity.IsRefutation F (π.map Prod.fst) ∧
      π.length ≤ 10 * n * 16 ^ w + 5 * 2 ^ w + 1 ∧
      ∀ i : Fin π.length, let C := π.get i
        C.1.card ≤ max (w + 3) (3 * w + 2) ∧
        C.2 ≤ (w + 1) * Nat.clog 2 n + w + 4 ∧
        ((C.1 ∈ F ∧ C.2 = 0) ∨ ∃ (j k : Fin π.length) (v : V),
          let A := π.get j
          let B := π.get k
          i < j ∧ i < k ∧ A.2 < C.2 ∧ B.2 < C.2 ∧
          (v, true) ∈ A.1 ∧ (v, false) ∈ B.1 ∧
          C.1 = A.1.erase (v, true) ∪ B.1.erase (v, false) ∧
          ((∃ e : Fin I, v = shared e) → A.2 = 0 ∧ B.2 = 0)) := by
  intro n w hn
  letI : DecidableEq (PEqualNP.Outside.L_pcx_222_aux.Vars n w) := Classical.typeDecidableEq _
  let e : PEqualNP.Outside.L_pcx_222_aux.Entry n w := fun i u =>
    ⟨(i.val * 2 ^ (w + 1) + ∑ j : Fin (w + 1), if u j then 2 ^ j.val else 0) %
      (n * 2 ^ (w + 1)), Nat.mod_lt _ (Nat.mul_pos hn (Nat.two_pow_pos _))⟩
  exact PEqualNP.Outside.L_pcx_222_aux.solveIndexed hn e
