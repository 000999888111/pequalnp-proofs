import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115561

section

open Classical

noncomputable section

namespace FormulaBound

variable {n : ℕ}

abbrev MForm (n : ℕ) : Type := PEqualNP.MetaComplexity.DMFormula n

namespace MForm

def eval : MForm n → Finset (Fin n) → Prop
  | PEqualNP.MetaComplexity.DMFormula.lit v _, x => v ∈ x
  | PEqualNP.MetaComplexity.DMFormula.and F G, x => eval F x ∧ eval G x
  | PEqualNP.MetaComplexity.DMFormula.or F G, x => eval F x ∨ eval G x

def leaves : MForm n → ℕ
  | PEqualNP.MetaComplexity.DMFormula.lit _ _ => 1
  | PEqualNP.MetaComplexity.DMFormula.and F G => leaves F + leaves G
  | PEqualNP.MetaComplexity.DMFormula.or F G => leaves F + leaves G

def Leaf : MForm n → Type
  | PEqualNP.MetaComplexity.DMFormula.lit _ _ => Unit
  | PEqualNP.MetaComplexity.DMFormula.and F G => Leaf F ⊕ Leaf G
  | PEqualNP.MetaComplexity.DMFormula.or F G => Leaf F ⊕ Leaf G

def leafFintype : (F : MForm n) → Fintype (Leaf F)
  | PEqualNP.MetaComplexity.DMFormula.lit _ _ => (inferInstance : Fintype Unit)
  | PEqualNP.MetaComplexity.DMFormula.and F G =>
      haveI := leafFintype F
      haveI := leafFintype G
      (inferInstance : Fintype (Leaf F ⊕ Leaf G))
  | PEqualNP.MetaComplexity.DMFormula.or F G =>
      haveI := leafFintype F
      haveI := leafFintype G
      (inferInstance : Fintype (Leaf F ⊕ Leaf G))

theorem card_leaf (F : MForm n) : @Fintype.card (Leaf F) (leafFintype F) = leaves F := by
  induction F with
  | lit _ _ => rfl
  | and F G ihF ihG =>
      show @Fintype.card (Leaf F ⊕ Leaf G) (@instFintypeSum _ _ (leafFintype F) (leafFintype G))
        = leaves F + leaves G
      rw [@Fintype.card_sum _ _ (leafFintype F) (leafFintype G), ihF, ihG]
  | or F G ihF ihG =>
      show @Fintype.card (Leaf F ⊕ Leaf G) (@instFintypeSum _ _ (leafFintype F) (leafFintype G))
        = leaves F + leaves G
      rw [@Fintype.card_sum _ _ (leafFintype F) (leafFintype G), ihF, ihG]

def lab : (F : MForm n) → Leaf F → Fin n
  | PEqualNP.MetaComplexity.DMFormula.lit v _, _ => v
  | PEqualNP.MetaComplexity.DMFormula.and F _, Sum.inl i => lab F i
  | PEqualNP.MetaComplexity.DMFormula.and _ G, Sum.inr i => lab G i
  | PEqualNP.MetaComplexity.DMFormula.or F _, Sum.inl i => lab F i
  | PEqualNP.MetaComplexity.DMFormula.or _ G, Sum.inr i => lab G i

def cell : (F : MForm n) → Finset (Fin n) → Finset (Fin n) → Leaf F
  | PEqualNP.MetaComplexity.DMFormula.lit _ _, _, _ => ()
  | PEqualNP.MetaComplexity.DMFormula.and F G, x, y =>
      if eval F y then (Sum.inr (cell G x y) : Leaf F ⊕ Leaf G) else Sum.inl (cell F x y)
  | PEqualNP.MetaComplexity.DMFormula.or F G, x, y =>
      if eval F x then (Sum.inl (cell F x y) : Leaf F ⊕ Leaf G) else Sum.inr (cell G x y)

theorem cell_and_pos {F G : MForm n} {x y : Finset (Fin n)} (h : eval F y) :
    cell (PEqualNP.MetaComplexity.DMFormula.and F G) x y = Sum.inr (cell G x y) := by
  show (if eval F y then (Sum.inr (cell G x y) : Leaf F ⊕ Leaf G) else Sum.inl (cell F x y)) = _
  rw [ite_eq_left h]

theorem cell_and_neg {F G : MForm n} {x y : Finset (Fin n)} (h : ¬ eval F y) :
    cell (PEqualNP.MetaComplexity.DMFormula.and F G) x y = Sum.inl (cell F x y) := by
  show (if eval F y then (Sum.inr (cell G x y) : Leaf F ⊕ Leaf G) else Sum.inl (cell F x y)) = _
  rw [ite_eq_right h]

theorem cell_or_pos {F G : MForm n} {x y : Finset (Fin n)} (h : eval F x) :
    cell (PEqualNP.MetaComplexity.DMFormula.or F G) x y = Sum.inl (cell F x y) := by
  show (if eval F x then (Sum.inl (cell F x y) : Leaf F ⊕ Leaf G) else Sum.inr (cell G x y)) = _
  rw [ite_eq_left h]

theorem cell_or_neg {F G : MForm n} {x y : Finset (Fin n)} (h : ¬ eval F x) :
    cell (PEqualNP.MetaComplexity.DMFormula.or F G) x y = Sum.inr (cell G x y) := by
  show (if eval F x then (Sum.inl (cell F x y) : Leaf F ⊕ Leaf G) else Sum.inr (cell G x y)) = _
  rw [ite_eq_right h]

theorem cell_mono (F : MForm n) (x y : Finset (Fin n)) (hx : eval F x) (hy : ¬ eval F y) :
    lab F (cell F x y) ∈ x ∧ lab F (cell F x y) ∉ y := by
  induction F with
  | lit _ _ => exact ⟨hx, hy⟩
  | and F G ihF ihG =>
      obtain ⟨hxF, hxG⟩ := hx
      by_cases h : eval F y
      · have hG : ¬ eval G y := fun hG => hy ⟨h, hG⟩
        have hc : cell (PEqualNP.MetaComplexity.DMFormula.and F G) x y = Sum.inr (cell G x y) := cell_and_pos h
        rw [hc]
        exact ihG hxG hG
      · have hc : cell (PEqualNP.MetaComplexity.DMFormula.and F G) x y = Sum.inl (cell F x y) := cell_and_neg h
        rw [hc]
        exact ihF hxF h
  | or F G ihF ihG =>
      have hyF : ¬ eval F y := fun h => hy (Or.inl h)
      have hyG : ¬ eval G y := fun h => hy (Or.inr h)
      by_cases h : eval F x
      · have hc : cell (PEqualNP.MetaComplexity.DMFormula.or F G) x y = Sum.inl (cell F x y) := cell_or_pos h
        rw [hc]
        exact ihF h hyF
      · have hG : eval G x := hx.resolve_left h
        have hc : cell (PEqualNP.MetaComplexity.DMFormula.or F G) x y = Sum.inr (cell G x y) := cell_or_neg h
        rw [hc]
        exact ihG hG hyG

theorem cell_rect (F : MForm n) (x x' y y' : Finset (Fin n))
    (hx : eval F x) (hx' : eval F x') (hy : ¬ eval F y) (hy' : ¬ eval F y')
    (h : cell F x y = cell F x' y') : cell F x y' = cell F x y := by
  induction F with
  | lit _ _ => rfl
  | and F G ihF ihG =>
      obtain ⟨hxF, hxG⟩ := hx
      obtain ⟨hxF', hxG'⟩ := hx'
      by_cases h1 : eval F y <;> by_cases h2 : eval F y'
      · have hG : ¬ eval G y := fun hG => hy ⟨h1, hG⟩
        have hG' : ¬ eval G y' := fun hG => hy' ⟨h2, hG⟩
        have e1 : cell (PEqualNP.MetaComplexity.DMFormula.and F G) x y = Sum.inr (cell G x y) := cell_and_pos h1
        have e2 : cell (PEqualNP.MetaComplexity.DMFormula.and F G) x' y' = Sum.inr (cell G x' y') := cell_and_pos h2
        have e3 : cell (PEqualNP.MetaComplexity.DMFormula.and F G) x y' = Sum.inr (cell G x y') := cell_and_pos h2
        rw [e1, e2] at h
        rw [e3, e1, ihG hxG hxG' hG hG' (Sum.inr.inj h)]
      · have e1 : cell (PEqualNP.MetaComplexity.DMFormula.and F G) x y = Sum.inr (cell G x y) := cell_and_pos h1
        have e2 : cell (PEqualNP.MetaComplexity.DMFormula.and F G) x' y' = Sum.inl (cell F x' y') := cell_and_neg h2
        rw [e1, e2] at h
        exact absurd h (by simp)
      · have e1 : cell (PEqualNP.MetaComplexity.DMFormula.and F G) x y = Sum.inl (cell F x y) := cell_and_neg h1
        have e2 : cell (PEqualNP.MetaComplexity.DMFormula.and F G) x' y' = Sum.inr (cell G x' y') := cell_and_pos h2
        rw [e1, e2] at h
        exact absurd h (by simp)
      · have e1 : cell (PEqualNP.MetaComplexity.DMFormula.and F G) x y = Sum.inl (cell F x y) := cell_and_neg h1
        have e2 : cell (PEqualNP.MetaComplexity.DMFormula.and F G) x' y' = Sum.inl (cell F x' y') := cell_and_neg h2
        have e3 : cell (PEqualNP.MetaComplexity.DMFormula.and F G) x y' = Sum.inl (cell F x y') := cell_and_neg h2
        rw [e1, e2] at h
        rw [e3, e1, ihF hxF hxF' h1 h2 (Sum.inl.inj h)]
  | or F G ihF ihG =>
      have hyF : ¬ eval F y := fun h => hy (Or.inl h)
      have hyG : ¬ eval G y := fun h => hy (Or.inr h)
      have hyF' : ¬ eval F y' := fun h => hy' (Or.inl h)
      have hyG' : ¬ eval G y' := fun h => hy' (Or.inr h)
      by_cases h1 : eval F x <;> by_cases h2 : eval F x'
      · have e1 : cell (PEqualNP.MetaComplexity.DMFormula.or F G) x y = Sum.inl (cell F x y) := cell_or_pos h1
        have e2 : cell (PEqualNP.MetaComplexity.DMFormula.or F G) x' y' = Sum.inl (cell F x' y') := cell_or_pos h2
        have e3 : cell (PEqualNP.MetaComplexity.DMFormula.or F G) x y' = Sum.inl (cell F x y') := cell_or_pos h1
        rw [e1, e2] at h
        rw [e3, e1, ihF h1 h2 hyF hyF' (Sum.inl.inj h)]
      · have e1 : cell (PEqualNP.MetaComplexity.DMFormula.or F G) x y = Sum.inl (cell F x y) := cell_or_pos h1
        have e2 : cell (PEqualNP.MetaComplexity.DMFormula.or F G) x' y' = Sum.inr (cell G x' y') := cell_or_neg h2
        rw [e1, e2] at h
        exact absurd h (by simp)
      · have e1 : cell (PEqualNP.MetaComplexity.DMFormula.or F G) x y = Sum.inr (cell G x y) := cell_or_neg h1
        have e2 : cell (PEqualNP.MetaComplexity.DMFormula.or F G) x' y' = Sum.inl (cell F x' y') := cell_or_pos h2
        rw [e1, e2] at h
        exact absurd h (by simp)
      · have hG : eval G x := hx.resolve_left h1
        have hG' : eval G x' := hx'.resolve_left h2
        have e1 : cell (PEqualNP.MetaComplexity.DMFormula.or F G) x y = Sum.inr (cell G x y) := cell_or_neg h1
        have e2 : cell (PEqualNP.MetaComplexity.DMFormula.or F G) x' y' = Sum.inr (cell G x' y') := cell_or_neg h2
        have e3 : cell (PEqualNP.MetaComplexity.DMFormula.or F G) x y' = Sum.inr (cell G x y') := cell_or_neg h1
        rw [e1, e2] at h
        rw [e3, e1, ihG hG hG' hyG hyG' (Sum.inr.inj h)]

end MForm

end FormulaBound

end

end

section

open Classical

noncomputable section

namespace FormulaBound

theorem card_le_of_linearIndependent_of_mem_span {M : Type*} [AddCommGroup M] [Module ℚ M]
    {κ ι : Type*} [Fintype κ] [Fintype ι] (w : κ → M) (a : ι → M)
    (hw : LinearIndependent ℚ w) (hspan : ∀ k, w k ∈ Submodule.span ℚ (Set.range a)) :
    Fintype.card κ ≤ Fintype.card ι := by
  have h := linearIndependent_le_span' w hw (Set.range a)
    (by rintro _ ⟨k, rfl⟩; exact hspan k)
  rw [Cardinal.mk_fintype] at h
  have h' : Fintype.card κ ≤ Fintype.card (Set.range a) := by exact_mod_cast h
  exact h'.trans (Fintype.card_range_le a)

theorem sum_eq_of_offdiag_one {R : Type*} (K : Finset R) (g : R → R → ℚ)
    (hoff : ∀ j ∈ K, ∀ i ∈ K, i ≠ j → g j i = 1)
    (c : {j // j ∈ K} → ℚ) (hc : ∑ j : {j // j ∈ K}, c j • g j = 0) (i : R) (hi : i ∈ K) :
    ∑ j : {j // j ∈ K}, c j = c ⟨i, hi⟩ * (1 - g i i) := by
  have h1 : ∑ j : {j // j ∈ K}, c j * g j i = 0 := by
    have := congrFun hc i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have h3 : ∑ j : {j // j ∈ K}, c j * (g j i - 1) = c ⟨i, hi⟩ * (g i i - 1) := by
    rw [Finset.sum_eq_single (⟨i, hi⟩ : {j // j ∈ K})]
    · intro b _ hb
      have hne : i ≠ (b : R) := fun h => hb (Subtype.ext h.symm)
      rw [hoff b b.2 i hi hne]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h4 : ∑ j : {j // j ∈ K}, c j * (g j i - 1)
      = ∑ j : {j // j ∈ K}, c j * g j i - ∑ j : {j // j ∈ K}, c j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith

theorem linearIndependent_of_one_pos {R : Type*} (K : Finset R) (g : R → R → ℚ)
    (hoff : ∀ j ∈ K, ∀ i ∈ K, i ≠ j → g j i = 1)
    (j0 : R) (hj0 : j0 ∈ K) (h0 : g j0 j0 = 1) (hdiag : ∀ j ∈ K, j ≠ j0 → g j j = 0) :
    LinearIndependent ℚ (fun j : {j // j ∈ K} => g j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key := sum_eq_of_offdiag_one K g hoff c hc
  have hS : ∑ j : {j // j ∈ K}, c j = 0 := by
    rw [key j0 hj0, h0]; ring
  have hother : ∀ j : {j // j ∈ K}, (j : R) ≠ j0 → c j = 0 := by
    intro j hj
    have := key j j.2
    rw [hdiag j j.2 hj, hS] at this
    have h2 : c ⟨j, j.2⟩ = 0 := by linarith
    simpa using h2
  intro j
  by_cases hj : (j : R) = j0
  · have hsum : ∑ k : {j // j ∈ K}, c k = c j := by
      rw [Finset.sum_eq_single j]
      · intro b _ hb
        apply hother
        intro hb0
        exact hb (Subtype.ext (hb0.trans hj.symm))
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← hsum, hS]
  · exact hother j hj

theorem linearIndependent_of_diag_zero {R : Type*} (K : Finset R) (g : R → R → ℚ)
    (hoff : ∀ j ∈ K, ∀ i ∈ K, i ≠ j → g j i = 1)
    (hdiag : ∀ j ∈ K, g j j = 0) (hK : 2 ≤ K.card) :
    LinearIndependent ℚ (fun j : {j // j ∈ K} => g j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key := sum_eq_of_offdiag_one K g hoff c hc
  have hall : ∀ j : {j // j ∈ K}, c j = ∑ k : {j // j ∈ K}, c k := by
    intro j
    have := key j j.2
    rw [hdiag j j.2] at this
    have h2 : c ⟨j, j.2⟩ = ∑ k : {j // j ∈ K}, c k := by linarith
    simpa using h2
  have hS : ∑ k : {j // j ∈ K}, c k = 0 := by
    have hsum : ∑ k : {j // j ∈ K}, c k = (K.card : ℚ) * ∑ k : {j // j ∈ K}, c k := by
      conv_lhs => rw [Finset.sum_congr rfl (fun k _ => hall k)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hK' : (2 : ℚ) ≤ (K.card : ℚ) := by exact_mod_cast hK
    nlinarith
  intro j
  rw [hall j, hS]

section Count

variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]

def testCol (D : Finset (Sym2 V)) (e : Sym2 V) : Finset V :=
  Finset.univ.filter fun w => w ∉ e ∧ ∃ z ∈ e, s(z, w) ∈ D

def head (D : Finset (Sym2 V)) (lab : ι → V) (cell : Sym2 V → Finset V → ι) (e : Sym2 V) : V :=
  lab (cell e (testCol D e))

def rowVec (D : Finset (Sym2 V)) (Cols : Finset V → Prop) (cell : Sym2 V → Finset V → ι) (i : ι) :
    Sym2 V → ℚ :=
  fun e => if e ∈ D ∧ ∃ I, Cols I ∧ cell e I = i then 1 else 0

def colVec (D : Finset (Sym2 V)) (lab : ι → V) (cell : Sym2 V → Finset V → ι) (v : V)
    (ej : Sym2 V) : Sym2 V → ℚ :=
  fun e => if e ∈ D ∧ lab (cell e (testCol D ej)) = v then 1 else 0

def RectLabelling (D : Finset (Sym2 V)) (Cols : Finset V → Prop) (lab : ι → V)
    (cell : Sym2 V → Finset V → ι) : Prop :=
  (∀ e ∈ D, ¬ e.IsDiag) ∧ (∀ e ∈ D, Cols (testCol D e)) ∧ (∀ v : V, Cols {v}) ∧
  (∀ e ∈ D, ∀ I, Cols I → lab (cell e I) ∈ e ∧ lab (cell e I) ∉ I) ∧
  (∀ e ∈ D, ∀ e' ∈ D, ∀ I I', Cols I → Cols I' → cell e I = cell e' I' →
    cell e I' = cell e I)

variable {D : Finset (Sym2 V)} {Cols : Finset V → Prop} {lab : ι → V}
  {cell : Sym2 V → Finset V → ι}

omit [Fintype ι] in
theorem RectLabelling.nodiag (h : RectLabelling D Cols lab cell) : ∀ e ∈ D, ¬ e.IsDiag := by
  unfold RectLabelling at h
  exact h.1

omit [Fintype ι] in
theorem RectLabelling.test (h : RectLabelling D Cols lab cell) :
    ∀ e ∈ D, Cols (testCol D e) := by
  unfold RectLabelling at h
  exact h.2.1

omit [Fintype ι] in
theorem RectLabelling.sing (h : RectLabelling D Cols lab cell) : ∀ v : V, Cols {v} := by
  unfold RectLabelling at h
  exact h.2.2.1

omit [Fintype ι] in
theorem RectLabelling.mono (h : RectLabelling D Cols lab cell) :
    ∀ e ∈ D, ∀ I, Cols I → lab (cell e I) ∈ e ∧ lab (cell e I) ∉ I := by
  unfold RectLabelling at h
  exact h.2.2.2.1

omit [Fintype ι] in
theorem RectLabelling.rect (h : RectLabelling D Cols lab cell) :
    ∀ e ∈ D, ∀ e' ∈ D, ∀ I I', Cols I → Cols I' → cell e I = cell e' I' →
      cell e I' = cell e I := by
  unfold RectLabelling at h
  exact h.2.2.2.2

omit [Fintype ι] in
theorem RectLabelling.head_mem (h : RectLabelling D Cols lab cell) {e : Sym2 V} (he : e ∈ D) :
    head D lab cell e ∈ e :=
  (h.mono e he _ (h.test e he)).1

omit [Fintype ι] in

theorem colVec_offdiag (h : RectLabelling D Cols lab cell) {v : V} {e ej : Sym2 V}
    (he : e ∈ D) (hej : ej ∈ D) (hve : v ∈ e) (hvj : v ∈ ej) (hne : e ≠ ej) :
    colVec D lab cell v ej e = 1 := by
  have hm := h.mono e he _ (h.test ej hej)
  obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
  have hlab : lab (cell s(v, u) (testCol D ej)) = v := by
    rcases Sym2.mem_iff.mp hm.1 with h1 | h1
    · exact h1
    · exfalso
      apply hm.2
      rw [h1]
      simp only [testCol, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, v, hvj, he⟩
      intro hu
      obtain ⟨u', rfl⟩ := Sym2.mem_iff_exists.mp hvj
      rcases Sym2.mem_iff.mp hu with h2 | h2
      · exact h.nodiag _ he (Sym2.mk_isDiag_iff.mpr h2.symm)
      · exact hne (by rw [h2])
  simp [colVec, he, hlab]

omit [Fintype ι] in
theorem colVec_diag {v : V} {ej : Sym2 V} (hej : ej ∈ D) :
    colVec D lab cell v ej ej = if head D lab cell ej = v then 1 else 0 := by
  unfold colVec head
  by_cases hh : lab (cell ej (testCol D ej)) = v
  · rw [ite_eq_left (show ej ∈ D ∧ lab (cell ej (testCol D ej)) = v from ⟨hej, hh⟩), ite_eq_left hh]
  · rw [ite_eq_right (show ¬ (ej ∈ D ∧ lab (cell ej (testCol D ej)) = v) from fun hx => hh hx.2),
      ite_eq_right hh]

theorem colVec_mem_span (h : RectLabelling D Cols lab cell) (v : V) {ej : Sym2 V} (hej : ej ∈ D) :
    colVec D lab cell v ej ∈ Submodule.span ℚ
      (Set.range fun i : {i : ι // lab i = v} => rowVec D Cols cell i.1) := by
  let T : Finset {i : ι // lab i = v} :=
    Finset.univ.filter fun i => ∃ e' ∈ D, cell e' (testCol D ej) = i.1
  have hT : ∀ i : {i : ι // lab i = v}, i ∈ T → ∃ e' ∈ D, cell e' (testCol D ej) = i.1 :=
    fun i hi => (Finset.mem_filter.mp hi).2
  have hrow : ∀ (e : Sym2 V) (i : {i : ι // lab i = v}), i ∈ T →
      (e ∈ D ∧ ∃ I, Cols I ∧ cell e I = i.1) → e ∈ D ∧ cell e (testCol D ej) = i.1 := by
    rintro e i hi ⟨heD, I, hI, hcI⟩
    obtain ⟨e', he', hce'⟩ := hT i hi
    have := h.rect e heD e' he' I (testCol D ej) hI (h.test ej hej) (hcI.trans hce'.symm)
    exact ⟨heD, this.trans hcI⟩
  have hsum : colVec D lab cell v ej = ∑ i ∈ T, rowVec D Cols cell i.1 := by
    funext e
    rw [Finset.sum_apply]
    by_cases hc : e ∈ D ∧ lab (cell e (testCol D ej)) = v
    · obtain ⟨heD, hl⟩ := hc
      have hi0 : (⟨cell e (testCol D ej), hl⟩ : {i : ι // lab i = v}) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heD, rfl⟩
      rw [Finset.sum_eq_single_of_mem _ hi0]
      · have h1 : colVec D lab cell v ej e = 1 := by simp [colVec, heD, hl]
        have h2 : rowVec D Cols cell (cell e (testCol D ej)) e = 1 := by
          have : e ∈ D ∧ ∃ I, Cols I ∧ cell e I = cell e (testCol D ej) :=
            ⟨heD, _, h.test ej hej, rfl⟩
          simp only [rowVec]
          rw [ite_eq_left this]
        rw [h1, h2]
      · intro i hi hne
        by_cases hr : e ∈ D ∧ ∃ I, Cols I ∧ cell e I = i.1
        · exact absurd (Subtype.ext (hrow e i hi hr).2.symm) hne
        · simp only [rowVec]
          rw [ite_eq_right hr]
    · have hz : ∑ i ∈ T, rowVec D Cols cell i.1 e = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        by_cases hr : e ∈ D ∧ ∃ I, Cols I ∧ cell e I = i.1
        · exfalso
          obtain ⟨heD, hce⟩ := hrow e i hi hr
          exact hc ⟨heD, by rw [hce]; exact i.2⟩
        · simp only [rowVec]
          rw [ite_eq_right hr]
      rw [hz]
      simp only [colVec]
      rw [ite_eq_right hc]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩

theorem fiber_card_ge (h : RectLabelling D Cols lab cell) (v : V) :
    (D.filter fun e => v ∈ e ∧ head D lab cell e ≠ v).card
      + (if (D.filter fun e => v ∈ e ∧ head D lab cell e = v).Nonempty then 1 else 0)
      ≤ Fintype.card {i : ι // lab i = v} := by
  have hOutD : ∀ e ∈ D.filter (fun e => v ∈ e ∧ head D lab cell e ≠ v),
      e ∈ D ∧ v ∈ e ∧ head D lab cell e ≠ v := fun e he => by
    have := Finset.mem_filter.mp he
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hspan := fun (e : Sym2 V) (he : e ∈ D) => colVec_mem_span h v he
  by_cases hne : (D.filter fun e => v ∈ e ∧ head D lab cell e = v).Nonempty
  · rw [ite_eq_left hne]
    obtain ⟨e0, he0⟩ := hne
    have he0' := Finset.mem_filter.mp he0
    have he0Out : e0 ∉ D.filter (fun e => v ∈ e ∧ head D lab cell e ≠ v) :=
      fun hx => (hOutD e0 hx).2.2 he0'.2.2
    have hKD : ∀ e ∈ insert e0 (D.filter fun e => v ∈ e ∧ head D lab cell e ≠ v),
        e ∈ D ∧ v ∈ e := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ⟨he0'.1, he0'.2.1⟩
      · exact ⟨(hOutD e he).1, (hOutD e he).2.1⟩
    have hli := linearIndependent_of_one_pos
      (insert e0 (D.filter fun e => v ∈ e ∧ head D lab cell e ≠ v))
      (fun j => colVec D lab cell v j)
      (fun j hj i hi hij => colVec_offdiag h (hKD i hi).1 (hKD j hj).1 (hKD i hi).2 (hKD j hj).2 hij)
      e0 (Finset.mem_insert_self _ _)
      (by rw [colVec_diag he0'.1, ite_eq_left he0'.2.2])
      (by
        intro j hj hj0
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact absurd rfl hj0
        · rw [colVec_diag (hOutD j hj).1, ite_eq_right (hOutD j hj).2.2])
    have hcard := card_le_of_linearIndependent_of_mem_span _
      (fun i : {i : ι // lab i = v} => rowVec D Cols cell i.1) hli
      (fun k => hspan k.1 (hKD k.1 k.2).1)
    rw [Fintype.card_coe, Finset.card_insert_of_notMem he0Out] at hcard
    exact hcard
  · rw [ite_eq_right hne, add_zero]
    rcases Nat.lt_or_ge (D.filter fun e => v ∈ e ∧ head D lab cell e ≠ v).card 2 with hlt | hge
    · rcases Nat.eq_zero_or_pos (D.filter fun e => v ∈ e ∧ head D lab cell e ≠ v).card
        with h0 | hpos
      · rw [h0]
        exact Nat.zero_le _
      · obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
        obtain ⟨heD, hve, _⟩ := hOutD e he
        obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
        have hm := h.mono _ heD {u} (h.sing u)
        have hl : lab (cell s(v, u) {u}) = v := by
          rcases Sym2.mem_iff.mp hm.1 with h1 | h1
          · exact h1
          · exact absurd (by rw [h1]; exact Finset.mem_singleton_self u) hm.2
        have hposF : 0 < Fintype.card {i : ι // lab i = v} :=
          Fintype.card_pos_iff.mpr ⟨⟨_, hl⟩⟩
        omega
    · have hli := linearIndependent_of_diag_zero
        (D.filter fun e => v ∈ e ∧ head D lab cell e ≠ v)
        (fun j => colVec D lab cell v j)
        (fun j hj i hi hij => colVec_offdiag h (hOutD i hi).1 (hOutD j hj).1 (hOutD i hi).2.1
          (hOutD j hj).2.1 hij)
        (fun j hj => by rw [colVec_diag (hOutD j hj).1, ite_eq_right (hOutD j hj).2.2])
        hge
      have hcard := card_le_of_linearIndependent_of_mem_span _
        (fun i : {i : ι // lab i = v} => rowVec D Cols cell i.1) hli
        (fun k => hspan k.1 (hOutD k.1 k.2).1)
      rwa [Fintype.card_coe] at hcard

theorem count_rectangles (h : RectLabelling D Cols lab cell) :
    ∃ S : Finset V, (∀ e ∈ D, ∃ v ∈ S, v ∈ e) ∧ D.card + S.card ≤ Fintype.card ι := by
  refine ⟨D.image (head D lab cell), ?_, ?_⟩
  · intro e he
    exact ⟨_, Finset.mem_image_of_mem _ he, h.head_mem he⟩
  · have hfib : Fintype.card ι = ∑ v : V, Fintype.card {i : ι // lab i = v} := by
      rw [← Fintype.card_sigma]
      exact (Fintype.card_congr (Equiv.sigmaFiberEquiv lab)).symm
    have hout : ∑ v : V, (D.filter fun e => v ∈ e ∧ head D lab cell e ≠ v).card = D.card := by
      have h1 : ∀ v : V, (D.filter fun e => v ∈ e ∧ head D lab cell e ≠ v).card
          = ∑ e ∈ D, if v ∈ e ∧ head D lab cell e ≠ v then 1 else 0 :=
        fun v => Finset.card_filter _ _
      rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_comm, Finset.card_eq_sum_ones D]
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.card_filter, Finset.card_eq_one]
      obtain ⟨o, ho⟩ := Sym2.mem_iff_exists.mp (h.head_mem he)
      refine ⟨o, ?_⟩
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hwne⟩
        have hw' : w ∈ s(head D lab cell e, o) := ho ▸ hw
        rcases Sym2.mem_iff.mp hw' with h2 | h2
        · exact absurd h2.symm hwne
        · exact h2
      · rintro rfl
        refine ⟨by rw [ho]; exact Sym2.mem_mk_right _ _, ?_⟩
        intro heq
        apply h.nodiag e he
        rw [ho]
        exact Sym2.mk_isDiag_iff.mpr heq
    have hin : ∑ v : V,
        (if (D.filter fun e => v ∈ e ∧ head D lab cell e = v).Nonempty then 1 else 0)
        = (D.image (head D lab cell)).card := by
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨e, he⟩
        have he' := Finset.mem_filter.mp he
        exact ⟨e, he'.1, he'.2.2⟩
      · rintro ⟨e, heD, hh⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨heD, hh ▸ h.head_mem heD, hh⟩⟩
    calc D.card + (D.image (head D lab cell)).card
        = ∑ v : V, ((D.filter fun e => v ∈ e ∧ head D lab cell e ≠ v).card
            + (if (D.filter fun e => v ∈ e ∧ head D lab cell e = v).Nonempty then 1 else 0)) := by
          rw [Finset.sum_add_distrib, hout, hin]
      _ ≤ ∑ v : V, Fintype.card {i : ι // lab i = v} :=
          Finset.sum_le_sum fun v _ => fiber_card_ge h v
      _ = Fintype.card ι := hfib.symm

end Count

end FormulaBound

end

end

section

open Classical

noncomputable section

namespace FormulaBound

variable {n : ℕ}

def pairInput (e : Sym2 (Fin n)) : Finset (Fin n) := Finset.univ.filter fun v => v ∈ e

theorem mem_pairInput {e : Sym2 (Fin n)} {v : (Fin n)} : v ∈ pairInput e ↔ v ∈ e := by
  simp [pairInput]

theorem formula_leaves_ge_of_cols (F : MForm n) (D : Finset (Sym2 (Fin n))) (Cols : Finset (Fin n) → Prop)
    (hnodiag : ∀ e ∈ D, ¬ e.IsDiag)
    (htest : ∀ e ∈ D, Cols (testCol D e)) (hsing : ∀ v : (Fin n), Cols {v})
    (htrue : ∀ e ∈ D, F.eval (pairInput e)) (hfalse : ∀ I, Cols I → ¬ F.eval I) :
    ∃ S : Finset (Fin n), (∀ e ∈ D, ∃ v ∈ S, v ∈ e) ∧ D.card + S.card ≤ F.leaves := by
  have hlab : RectLabelling D Cols (MForm.lab F) (fun e I => MForm.cell F (pairInput e) I) := by
    unfold RectLabelling
    refine ⟨hnodiag, htest, hsing, ?_, ?_⟩
    · intro e he I hI
      have h := MForm.cell_mono F (pairInput e) I (htrue e he) (hfalse I hI)
      exact ⟨mem_pairInput.mp h.1, h.2⟩
    · intro e he e' he' I I' hI hI' hc
      exact MForm.cell_rect F (pairInput e) (pairInput e') I I' (htrue e he) (htrue e' he')
        (hfalse I hI) (hfalse I' hI') hc
  obtain ⟨S, hS, hcard⟩ := @count_rectangles (Fin n) _ (MForm.Leaf F) (MForm.leafFintype F) D Cols
    (MForm.lab F) (fun e I => MForm.cell F (pairInput e) I) hlab
  exact ⟨S, hS, by rwa [MForm.card_leaf] at hcard⟩

variable (G : SimpleGraph (Fin n))

def IsIndep (I : Finset (Fin n)) : Prop := ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b

def TriangleFree : Prop := ∀ a b c : (Fin n), G.Adj a b → G.Adj b c → ¬ G.Adj c a

def FourCycleFree : Prop :=
  ∀ a b c d : (Fin n), G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d

variable {G}

theorem isIndep_singleton (v : (Fin n)) : IsIndep G {v} := by
  intro a ha b hb hab
  rw [Finset.mem_singleton] at ha hb
  subst ha
  subst hb
  exact G.irrefl hab

theorem testCol_isIndep (htri : TriangleFree G) (hsq : FourCycleFree G) (D : Finset (Sym2 (Fin n)))
    (hD : ∀ e ∈ D, e ∈ G.edgeSet) {e : Sym2 (Fin n)} (he : e ∈ D) : IsIndep G (testCol D e) := by
  intro a ha b hb hab
  simp only [testCol, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  obtain ⟨hae, z, hz, hza⟩ := ha
  obtain ⟨hbe, z', hz', hzb⟩ := hb
  have hza' : G.Adj z a := (SimpleGraph.mem_edgeSet G).mp (hD _ hza)
  have hzb' : G.Adj z' b := (SimpleGraph.mem_edgeSet G).mp (hD _ hzb)
  by_cases hzz : z = z'
  · subst hzz
    exact htri z a b hza' hab hzb'.symm
  · have hez : e = s(z, z') := (Sym2.mem_and_mem_iff hzz).mp ⟨hz, hz'⟩
    have hzz' : G.Adj z z' := by
      have h1 := hD e he
      rw [hez] at h1
      exact (SimpleGraph.mem_edgeSet G).mp h1
    rcases hsq z a b z' hza' hab hzb'.symm hzz'.symm with h1 | h1
    · exact hbe (by rw [← h1]; exact hz)
    · exact hae (by rw [h1]; exact hz')

theorem formula_leaves_ge (htri : TriangleFree G) (hsq : FourCycleFree G) (F : MForm n)
    (hbelow : ∀ I : Finset (Fin n), IsIndep G I → ¬ F.eval I)
    (D : Finset (Sym2 (Fin n))) (hD : ∀ e ∈ D, e ∈ G.edgeSet)
    (hacc : ∀ e ∈ D, F.eval (pairInput e)) :
    ∃ S : Finset (Fin n), (∀ e ∈ D, ∃ v ∈ S, v ∈ e) ∧ D.card + S.card ≤ F.leaves :=
  formula_leaves_ge_of_cols F D (IsIndep G)
    (fun e he => SimpleGraph.not_isDiag_of_mem_edgeSet G (hD e he))
    (fun _ he => testCol_isIndep htri hsq D hD he)
    isIndep_singleton hacc hbelow

end FormulaBound

end

end

section

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.CleanedNonEdge

namespace FormulaBound

def wstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq_foldl (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl wstep x := rfl

theorem foldl_wstep_length (gs : List Gate) (w0 : List Bool) :
    (gs.foldl wstep w0).length = w0.length + gs.length := by
  induction gs generalizing w0 with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [wstep]
    omega

theorem foldl_wstep_prefix (gs : List Gate) (w0 : List Bool) (i : ℕ) (hi : i < w0.length) :
    (gs.foldl wstep w0).getD i false = w0.getD i false := by
  induction gs generalizing w0 with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp [wstep]; omega)]
    simp only [wstep]
    rw [List.getD_append _ _ _ _ hi]

theorem foldl_wstep_gate (gs : List Gate) (w0 : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl wstep w0).getD (w0.length + j) false
      = gs[j].op.eval (gs[j].inputs.map fun i => ((gs.take j).foldl wstep w0).getD i false) := by
  induction gs generalizing w0 j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero =>
      rw [List.foldl_cons, Nat.add_zero, foldl_wstep_prefix _ _ _ (by simp [wstep])]
      simp [wstep]
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      rw [List.foldl_cons]
      have hlen : w0.length + (j + 1) = (wstep w0 g).length + j := by simp [wstep]; omega
      rw [hlen, ih (wstep w0 g) j hj']
      simp

theorem foldl_wstep_take (gs : List Gate) (w0 : List Bool) (j : ℕ) (hj : j ≤ gs.length) (i : ℕ)
    (hi : i < w0.length + j) :
    ((gs.take j).foldl wstep w0).getD i false = (gs.foldl wstep w0).getD i false := by
  have h : gs.foldl wstep w0 = (gs.drop j).foldl wstep ((gs.take j).foldl wstep w0) := by
    conv_lhs => rw [← List.take_append_drop j gs, List.foldl_append]
  rw [h]
  symm
  apply foldl_wstep_prefix
  rw [foldl_wstep_length, List.length_take]
  omega

theorem foldl_wstep_gate' (gs : List Gate) (w0 : List Bool) (j : ℕ) (hj : j < gs.length)
    (hback : ∀ i ∈ gs[j].inputs, i < w0.length + j) :
    (gs.foldl wstep w0).getD (w0.length + j) false
      = gs[j].op.eval (gs[j].inputs.map fun i => (gs.foldl wstep w0).getD i false) := by
  rw [foldl_wstep_gate gs w0 j hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact foldl_wstep_take gs w0 j (Nat.le_of_lt hj) i (hback i hi)

variable {n : ℕ}

theorem wireVal_eq (C : Circuit) (w : ℕ) (x : Fin n → Bool) :
    wireVal n C w x = (C.gates.foldl wstep (List.ofFn x)).getD w false := rfl

theorem wireVal_input (C : Circuit) (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    wireVal n C i x = x ⟨i, hi⟩ := by
  rw [wireVal_eq, foldl_wstep_prefix _ _ _ (by simp [hi])]
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]

theorem gateAt_eq_getElem (C : Circuit) {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  unfold gateAt
  rw [List.getD_eq_getElem _ _ hj]

theorem inputs_eq_opnd (C : Circuit) (ao : IsAO2 n C) {j : ℕ} (hj : j < C.gates.length) :
    (gateAt C j).inputs = [opnd C j 0, opnd C j 1] := by
  have hmem : gateAt C j ∈ C.gates := by
    rw [gateAt_eq_getElem C hj]
    exact List.getElem_mem hj
  have hlen := ao.2.2 _ hmem
  unfold opnd
  match h : (gateAt C j).inputs, hlen with
  | [a, b], _ => simp

theorem opnd_lt (C : Circuit) (ao : IsAO2 n C) {j : ℕ} (hj : j < C.gates.length) (s : Fin 2) :
    opnd C j s < n + j := by
  apply ao.2.1 j hj
  rw [inputs_eq_opnd C ao hj]
  fin_cases s <;> simp

theorem wireVal_gate (C : Circuit) (ao : IsAO2 n C) (x : Fin n → Bool) {j : ℕ}
    (hj : j < C.gates.length) :
    wireVal n C (n + j) x
      = (gateAt C j).op.eval [wireVal n C (opnd C j 0) x, wireVal n C (opnd C j 1) x] := by
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  have hback : ∀ i ∈ C.gates[j].inputs, i < (List.ofFn x).length + j := by
    intro i hi
    rw [hlen]
    exact ao.2.1 j hj i (by rw [gateAt_eq_getElem C hj]; exact hi)
  have h := foldl_wstep_gate' C.gates (List.ofFn x) j hj hback
  rw [hlen] at h
  rw [wireVal_eq, h, ← gateAt_eq_getElem C hj, inputs_eq_opnd C ao hj]
  rfl

theorem wireVal_and (C : Circuit) (ao : IsAO2 n C) (x : Fin n → Bool) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.and) :
    wireVal n C (n + j) x = (wireVal n C (opnd C j 0) x && wireVal n C (opnd C j 1) x) := by
  rw [wireVal_gate C ao x hj, hop]
  simp [GateOp.eval]

theorem wireVal_or (C : Circuit) (ao : IsAO2 n C) (x : Fin n → Bool) {j : ℕ}
    (hj : j < C.gates.length) (hop : (gateAt C j).op = GateOp.or) :
    wireVal n C (n + j) x = (wireVal n C (opnd C j 0) x || wireVal n C (opnd C j 1) x) := by
  rw [wireVal_gate C ao x hj, hop]
  simp [GateOp.eval]

theorem gateAt_op (C : Circuit) (ao : IsAO2 n C) {j : ℕ} (hj : j < C.gates.length) :
    (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or := by
  apply ao.1
  rw [gateAt_eq_getElem C hj]
  exact List.getElem_mem hj

end FormulaBound

end

section

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.CleanedNonEdge

namespace FormulaBound

theorem foldl_snoc_prefix {α β : Type _} (F : List α → β → α) (gs : List β) (init : List α) :
    init <+: gs.foldl (fun R g => R ++ [F R g]) init := by
  induction gs generalizing init with
  | nil => exact List.prefix_refl _
  | cons g gs ih => exact (List.prefix_append init [F init g]).trans (ih _)

theorem foldl_snoc_length {α β : Type _} (F : List α → β → α) (gs : List β) (init : List α) :
    (gs.foldl (fun R g => R ++ [F R g]) init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih => simp [ih]; omega

theorem getD_of_prefix {α : Type _} {P L : List α} (h : P <+: L) {i : ℕ} (hi : i < P.length)
    (d : α) : L.getD i d = P.getD i d := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem foldl_snoc_split {α β : Type _} (F : List α → β → α) (gs : List β) (init : List α)
    (j : ℕ) (hj : j < gs.length) (d : α) :
    (gs.foldl (fun R g => R ++ [F R g]) init).getD (init.length + j) d
      = F ((gs.take j).foldl (fun R g => R ++ [F R g]) init) gs[j] ∧
    ((gs.take j).foldl (fun R g => R ++ [F R g]) init) <+:
      gs.foldl (fun R g => R ++ [F R g]) init ∧
    ((gs.take j).foldl (fun R g => R ++ [F R g]) init).length = init.length + j := by
  have hsplit : gs = gs.take j ++ gs[j] :: gs.drop (j + 1) := by simp
  set P := (gs.take j).foldl (fun R g => R ++ [F R g]) init with hP
  have hPl : P.length = init.length + j := by
    rw [hP, foldl_snoc_length F]; simp; omega
  have hpre : (P ++ [F P gs[j]]) <+: gs.foldl (fun R g => R ++ [F R g]) init := by
    conv_rhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
    exact foldl_snoc_prefix F _ _
  refine ⟨?_, (List.prefix_append P _).trans hpre, hPl⟩
  rw [getD_of_prefix hpre (by simp; omega), ← hPl]
  simp

variable (n : ℕ) (C : Circuit)

def coneF (cs : List (List ℕ)) (g : Gate) : List ℕ :=
  (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
    (fun w => (w - n) :: cs.getD (w - n) [])

theorem cones_eq : cones n C = C.gates.foldl (fun R g => R ++ [coneF n R g]) [] := rfl

theorem flatMap_congr' {α β : Type _} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem cone_getD {j : ℕ} (hj : j < C.gates.length) :
    (cones n C).getD j [] = ((gateAt C j).inputs.filter
      (fun w => decide (n ≤ w ∧ w < n + j))).flatMap
        (fun w => (w - n) :: (cones n C).getD (w - n) []) := by
  obtain ⟨h1, h2, h3⟩ := foldl_snoc_split (coneF n) C.gates [] j hj []
  simp only [List.length_nil, zero_add] at h1 h3
  rw [← cones_eq] at h1 h2
  generalize (C.gates.take j).foldl (fun R g => R ++ [coneF n R g]) [] = P at h1 h2 h3
  rw [h1, gateAt_eq_getElem C hj]
  unfold coneF
  rw [h3]
  apply flatMap_congr'
  intro w hw
  rw [List.mem_filter] at hw
  have : w - n < j := by simp at hw; omega
  rw [getD_of_prefix h2 (by rw [h3]; exact this)]

theorem inCone_iff (hrb : ReadsBack n C) {i j : ℕ} (hj : j < C.gates.length) :
    InCone n C i j ↔ ∃ w ∈ (gateAt C j).inputs, n ≤ w ∧ (w - n = i ∨ InCone n C i (w - n)) := by
  unfold InCone
  rw [cone_getD n C hj]
  constructor
  · intro h
    obtain ⟨w, hw, hi⟩ := List.mem_flatMap.1 h
    rw [List.mem_filter] at hw
    simp only [decide_eq_true_eq] at hw
    rcases List.mem_cons.1 hi with h' | h'
    · exact ⟨w, hw.1, hw.2.1, Or.inl h'.symm⟩
    · exact ⟨w, hw.1, hw.2.1, Or.inr h'⟩
  · rintro ⟨w, hw, hnw, h⟩
    refine List.mem_flatMap.2 ⟨w, List.mem_filter.2 ⟨hw, ?_⟩, ?_⟩
    · simp only [decide_eq_true_eq]; exact ⟨hnw, hrb j hj w hw⟩
    · rcases h with h | h
      · exact List.mem_cons.2 (Or.inl h.symm)
      · exact List.mem_cons.2 (Or.inr h)

end FormulaBound

end

section

open Classical

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.CleanedNonEdge

noncomputable section

namespace FormulaBound

variable {n : ℕ}

def occ (n : ℕ) (C : Circuit) (w : ℕ) : Multiset ℕ :=
  if w < n then 0
  else if h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w then
    have _h0 : opnd C (w - n) 0 < w := h.1
    have _h1 : opnd C (w - n) 1 < w := h.2
    (w - n) ::ₘ (occ n C (opnd C (w - n) 0) + occ n C (opnd C (w - n) 1))
  else 0
termination_by w
decreasing_by
  all_goals assumption

theorem occ_input (C : Circuit) {w : ℕ} (hw : w < n) : occ n C w = 0 := by
  rw [occ]
  simp [hw]

theorem occ_gate (C : Circuit) {w : ℕ} (hw : ¬ w < n)
    (h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w) :
    occ n C w = (w - n) ::ₘ (occ n C (opnd C (w - n) 0) + occ n C (opnd C (w - n) 1)) := by
  rw [occ]
  simp [hw, h]

theorem occ_junk (C : Circuit) {w : ℕ} (hw : ¬ w < n)
    (h : ¬ (opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w)) : occ n C w = 0 := by
  rw [occ]
  simp [hw, h]

def assign (S : Finset (Fin n)) : Fin n → Bool := fun v => decide (v ∈ S)

theorem mem_occ_le (C : Circuit) : ∀ w, ∀ g ∈ occ n C w, n + g ≤ w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro g hg
    by_cases hw : w < n
    · rw [occ_input C hw] at hg
      simp at hg
    · by_cases h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w
      · rw [occ_gate C hw h, Multiset.mem_cons, Multiset.mem_add] at hg
        rcases hg with rfl | hg | hg
        · omega
        · have := ih _ h.1 g hg
          omega
        · have := ih _ h.2 g hg
          omega
      · rw [occ_junk C hw h] at hg
        simp at hg

theorem mem_occ_parent (C : Circuit) : ∀ w, ∀ g ∈ occ n C w, n + g ≠ w →
    ∃ p ∈ occ n C w, ∃ s : Fin 2, opnd C p s = n + g := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro g hg hne
    by_cases hw : w < n
    · rw [occ_input C hw] at hg
      simp at hg
    · by_cases h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w
      · have hocc := occ_gate C hw h
        rw [hocc, Multiset.mem_cons, Multiset.mem_add] at hg
        rcases hg with rfl | hg | hg
        · exact absurd (by omega) hne
        · by_cases hA : n + g = opnd C (w - n) 0
          · exact ⟨w - n, by rw [hocc]; exact Multiset.mem_cons_self _ _, 0, hA.symm⟩
          · obtain ⟨p, hp, s, hs⟩ := ih _ h.1 g hg hA
            refine ⟨p, ?_, s, hs⟩
            rw [hocc, Multiset.mem_cons, Multiset.mem_add]
            exact Or.inr (Or.inl hp)
        · by_cases hB : n + g = opnd C (w - n) 1
          · exact ⟨w - n, by rw [hocc]; exact Multiset.mem_cons_self _ _, 1, hB.symm⟩
          · obtain ⟨p, hp, s, hs⟩ := ih _ h.2 g hg hB
            refine ⟨p, ?_, s, hs⟩
            rw [hocc, Multiset.mem_cons, Multiset.mem_add]
            exact Or.inr (Or.inr hp)
      · rw [occ_junk C hw h] at hg
        simp at hg

end FormulaBound

end

end

section

open Classical

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.CleanedNonEdge

noncomputable section

namespace FormulaBound

variable {n : ℕ}

theorem fourCycleFree_of_noFourCycle (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (sq : NoFourCycle G) : FourCycleFree G := by
  intro a b c d hab hbc hcd hda
  by_contra hcon
  obtain ⟨hac, hbd⟩ := not_or.mp hcon
  exact hbd ((Finset.card_le_one.mp (sq a c hac)) b
    (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab, hbc.symm⟩) d
    (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hda.symm, hcd⟩))

theorem triangleFree_of_bipartite (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (bip : ∀ a b, G.Adj a b → side a ≠ side b) : TriangleFree G := by
  intro a b c hab hbc hca
  have h1 := bip a b hab
  have h2 := bip b c hbc
  have h3 := bip c a hca
  revert h1 h2 h3
  cases side a <;> cases side b <;> cases side c <;> simp

theorem output_lt_of_edge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (hexact : circuitFun n C = graphFun G ∅) {u v : Fin n} (huv : G.Adj u v) :
    C.output < n + C.gates.length := by
  by_contra hge
  have hfalse : circuitFun n C (assign {u, v}) = false := by
    show (C.wires (List.ofFn (assign {u, v}))).getD C.output false = false
    apply List.getD_eq_default
    rw [wires_eq_foldl, foldl_wstep_length, List.length_ofFn]
    omega
  have htrue : graphFun G ∅ (assign {u, v}) = true := by
    unfold graphFun
    rw [Bool.or_eq_true]
    right
    rw [decide_eq_true_iff]
    exact ⟨u, v, huv, by simp [assign], by simp [assign]⟩
  rw [hexact, htrue] at hfalse
  exact Bool.noConfusion hfalse

end FormulaBound

end

end

section

open Classical

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.CleanedNonEdge PEqualNP.Core

noncomputable section

namespace FormulaBound

variable {n : ℕ}

theorem occ_subset_cone (C : Circuit) (ao : IsAO2 n C) :
    ∀ j, j < C.gates.length → ∀ g ∈ occ n C (n + j), g = j ∨ InCone n C g j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj g hg
    have hw : ¬ n + j < n := by omega
    have hsub : n + j - n = j := by omega
    have ha := opnd_lt C ao hj 0
    have hb := opnd_lt C ao hj 1
    have hocc := occ_gate C hw
      (show opnd C (n + j - n) 0 < n + j ∧ opnd C (n + j - n) 1 < n + j by
        rw [hsub]
        exact ⟨by omega, by omega⟩)
    rw [hsub] at hocc
    rw [hocc, Multiset.mem_cons, Multiset.mem_add] at hg
    have key : ∀ s : Fin 2, g ∈ occ n C (opnd C j s) → InCone n C g j := by
      intro s hgs
      by_cases hin : opnd C j s < n
      · rw [occ_input C hin] at hgs
        simp at hgs
      · have hlt := opnd_lt C ao hj s
        have hi : opnd C j s - n < j := by omega
        have hrw : n + (opnd C j s - n) = opnd C j s := by omega
        rw [← hrw] at hgs
        have hrec := ih _ hi (by omega) g hgs
        rw [inCone_iff n C ao.2.1 hj]
        refine ⟨opnd C j s, ?_, by omega, ?_⟩
        · rw [inputs_eq_opnd C ao hj]
          fin_cases s <;> simp
        · rcases hrec with h | h
          · left
            omega
          · right
            exact h
    rcases hg with h | h | h
    · left
      exact h
    · right
      exact key 0 h
    · right
      exact key 1 h

theorem assign_pairInput (u v : Fin n) :
    assign (FormulaBound.pairInput s(u, v)) = PEqualNP.EdgeOwnership.pairInput u v := by
  funext w
  simp [assign, FormulaBound.pairInput, PEqualNP.EdgeOwnership.pairInput]

end FormulaBound

end

end

section

open Classical

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.CleanedNonEdge PEqualNP.Core

noncomputable section

namespace FormulaBound

variable {n : ℕ}

def combine {n : ℕ} (isAnd : Prop) (a b : Option (MForm n)) : Option (MForm n) :=
  if isAnd then
    match a, b with
    | some F, some F' => some (PEqualNP.MetaComplexity.DMFormula.and F F')
    | _, _ => none
  else
    match a, b with
    | some F, some F' => some (PEqualNP.MetaComplexity.DMFormula.or F F')
    | some F, none => some F
    | none, some F' => some F'
    | none, none => none

def evalO {n : ℕ} (o : Option (MForm n)) (S : Finset (Fin n)) : Prop :=
  match o with
  | some F => F.eval S
  | none => False

def leavesO {n : ℕ} (o : Option (MForm n)) : ℕ :=
  match o with
  | some F => F.leaves
  | none => 0

theorem evalO_combine_and {n : ℕ} {isAnd : Prop} (h : isAnd) (a b : Option (MForm n))
    (S : Finset (Fin n)) : evalO (combine isAnd a b) S ↔ evalO a S ∧ evalO b S := by
  cases a <;> cases b <;> simp [combine, evalO, h, MForm.eval]

theorem evalO_combine_or {n : ℕ} {isAnd : Prop} (h : ¬ isAnd) (a b : Option (MForm n))
    (S : Finset (Fin n)) : evalO (combine isAnd a b) S ↔ evalO a S ∨ evalO b S := by
  cases a <;> cases b <;> simp [combine, evalO, h, MForm.eval]

theorem leavesO_combine {n : ℕ} (isAnd : Prop) (a b : Option (MForm n)) :
    leavesO (combine isAnd a b) ≤ leavesO a + leavesO b := by
  by_cases h : isAnd <;> cases a <;> cases b <;> simp [combine, leavesO, h, MForm.leaves]

def cutForm (n : ℕ) (C : Circuit) (St : ℕ → Prop) (w : ℕ) : Option (MForm n) :=
  if hw : w < n then some (PEqualNP.MetaComplexity.DMFormula.lit ⟨w, hw⟩ true)
  else if h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w then
    have _h0 : opnd C (w - n) 0 < w := h.1
    have _h1 : opnd C (w - n) 1 < w := h.2
    combine ((gateAt C (w - n)).op = GateOp.and)
      (if n ≤ opnd C (w - n) 0 ∧ St (opnd C (w - n) 0 - n) then none
        else cutForm n C St (opnd C (w - n) 0))
      (if n ≤ opnd C (w - n) 1 ∧ St (opnd C (w - n) 1 - n) then none
        else cutForm n C St (opnd C (w - n) 1))
  else none
termination_by w
decreasing_by
  all_goals assumption

def occCut (n : ℕ) (C : Circuit) (St : ℕ → Prop) (w : ℕ) : Multiset ℕ :=
  if w < n then 0
  else if h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w then
    have _h0 : opnd C (w - n) 0 < w := h.1
    have _h1 : opnd C (w - n) 1 < w := h.2
    (w - n) ::ₘ
      ((if n ≤ opnd C (w - n) 0 ∧ St (opnd C (w - n) 0 - n) then 0
          else occCut n C St (opnd C (w - n) 0)) +
        (if n ≤ opnd C (w - n) 1 ∧ St (opnd C (w - n) 1 - n) then 0
          else occCut n C St (opnd C (w - n) 1)))
  else 0
termination_by w
decreasing_by
  all_goals assumption

def cutOcc (n : ℕ) (C : Circuit) (St : ℕ → Prop) (w : ℕ) : Multiset ℕ :=
  if w < n then 0
  else if h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w then
    have _h0 : opnd C (w - n) 0 < w := h.1
    have _h1 : opnd C (w - n) 1 < w := h.2
    (if n ≤ opnd C (w - n) 0 ∧ St (opnd C (w - n) 0 - n) then {opnd C (w - n) 0 - n}
        else cutOcc n C St (opnd C (w - n) 0)) +
      (if n ≤ opnd C (w - n) 1 ∧ St (opnd C (w - n) 1 - n) then {opnd C (w - n) 1 - n}
        else cutOcc n C St (opnd C (w - n) 1))
  else 0
termination_by w
decreasing_by
  all_goals assumption

def cutChildF (n : ℕ) (C : Circuit) (St : ℕ → Prop) (x : ℕ) : Option (MForm n) :=
  if n ≤ x ∧ St (x - n) then none else cutForm n C St x

def occChild (n : ℕ) (C : Circuit) (St : ℕ → Prop) (x : ℕ) : Multiset ℕ :=
  if n ≤ x ∧ St (x - n) then 0 else occCut n C St x

def cutChild (n : ℕ) (C : Circuit) (St : ℕ → Prop) (x : ℕ) : Multiset ℕ :=
  if n ≤ x ∧ St (x - n) then {x - n} else cutOcc n C St x

theorem cutForm_input (C : Circuit) (St : ℕ → Prop) {w : ℕ} (hw : w < n) :
    cutForm n C St w = some (PEqualNP.MetaComplexity.DMFormula.lit ⟨w, hw⟩ true) := by
  rw [cutForm]
  simp [hw]

theorem cutForm_gate (C : Circuit) (St : ℕ → Prop) {w : ℕ} (hw : ¬ w < n)
    (h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w) :
    cutForm n C St w = combine ((gateAt C (w - n)).op = GateOp.and)
      (cutChildF n C St (opnd C (w - n) 0)) (cutChildF n C St (opnd C (w - n) 1)) := by
  rw [cutForm]
  simp only [dite_eq_right hw, dite_eq_left h, cutChildF]

theorem cutForm_junk (C : Circuit) (St : ℕ → Prop) {w : ℕ} (hw : ¬ w < n)
    (h : ¬ (opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w)) : cutForm n C St w = none := by
  rw [cutForm]
  simp only [dite_eq_right hw, dite_eq_right h]

theorem occCut_input (C : Circuit) (St : ℕ → Prop) {w : ℕ} (hw : w < n) :
    occCut n C St w = 0 := by
  rw [occCut]
  simp [hw]

theorem occCut_gate (C : Circuit) (St : ℕ → Prop) {w : ℕ} (hw : ¬ w < n)
    (h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w) :
    occCut n C St w = (w - n) ::ₘ
      (occChild n C St (opnd C (w - n) 0) + occChild n C St (opnd C (w - n) 1)) := by
  rw [occCut]
  simp only [ite_eq_right hw, dite_eq_left h, occChild]

theorem occCut_junk (C : Circuit) (St : ℕ → Prop) {w : ℕ} (hw : ¬ w < n)
    (h : ¬ (opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w)) : occCut n C St w = 0 := by
  rw [occCut]
  simp only [ite_eq_right hw, dite_eq_right h]

theorem cutOcc_input (C : Circuit) (St : ℕ → Prop) {w : ℕ} (hw : w < n) :
    cutOcc n C St w = 0 := by
  rw [cutOcc]
  simp [hw]

theorem cutOcc_gate (C : Circuit) (St : ℕ → Prop) {w : ℕ} (hw : ¬ w < n)
    (h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w) :
    cutOcc n C St w =
      cutChild n C St (opnd C (w - n) 0) + cutChild n C St (opnd C (w - n) 1) := by
  rw [cutOcc]
  simp only [ite_eq_right hw, dite_eq_left h, cutChild]

theorem cutOcc_junk (C : Circuit) (St : ℕ → Prop) {w : ℕ} (hw : ¬ w < n)
    (h : ¬ (opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w)) : cutOcc n C St w = 0 := by
  rw [cutOcc]
  simp only [ite_eq_right hw, dite_eq_right h]

theorem mem_occChild (C : Circuit) (St : ℕ → Prop) {x g : ℕ} (hg : g ∈ occChild n C St x) :
    ¬ (n ≤ x ∧ St (x - n)) ∧ g ∈ occCut n C St x := by
  unfold occChild at hg
  split_ifs at hg with hc
  · simp at hg
  · exact ⟨hc, hg⟩

theorem mem_occChild_of (C : Circuit) (St : ℕ → Prop) {x g : ℕ} (hc : ¬ (n ≤ x ∧ St (x - n)))
    (hg : g ∈ occCut n C St x) : g ∈ occChild n C St x := by
  unfold occChild
  rw [ite_eq_right hc]
  exact hg

theorem cutForm_sound (C : Circuit) (ao : IsAO2 n C) (St : ℕ → Prop) (S : Finset (Fin n)) :
    ∀ w, w < n + C.gates.length → evalO (cutForm n C St w) S →
      wireVal n C w (assign S) = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hwlen hev
    by_cases hw : w < n
    · rw [cutForm_input C St hw] at hev
      rw [wireVal_input C _ w hw]
      simpa [evalO, MForm.eval, assign] using hev
    · have hj : w - n < C.gates.length := by omega
      have hwj : n + (w - n) = w := by omega
      have ha : opnd C (w - n) 0 < w := by
        have := opnd_lt C ao hj 0
        omega
      have hb : opnd C (w - n) 1 < w := by
        have := opnd_lt C ao hj 1
        omega
      rw [cutForm_gate C St hw ⟨ha, hb⟩] at hev
      have hch : ∀ x, x < w → evalO (cutChildF n C St x) S →
          wireVal n C x (assign S) = true := by
        intro x hx hx1
        unfold cutChildF at hx1
        split_ifs at hx1 with hc
        · exact False.elim hx1
        · exact ih x hx (by omega) hx1
      rcases gateAt_op C ao hj with hop | hop
      · rw [evalO_combine_and hop] at hev
        have hv := wireVal_and C ao (assign S) hj hop
        rw [hwj] at hv
        rw [hv, Bool.and_eq_true]
        exact ⟨hch _ ha hev.1, hch _ hb hev.2⟩
      · have hne : ¬ (gateAt C (w - n)).op = GateOp.and := by
          rw [hop]
          intro h
          cases h
        rw [evalO_combine_or hne] at hev
        have hv := wireVal_or C ao (assign S) hj hop
        rw [hwj] at hv
        rw [hv, Bool.or_eq_true]
        exact hev.imp (hch _ ha) (hch _ hb)

theorem cutForm_complete (C : Circuit) (ao : IsAO2 n C) (St : ℕ → Prop) (S : Finset (Fin n)) :
    ∀ w, w < n + C.gates.length → wireVal n C w (assign S) = true →
      evalO (cutForm n C St w) S ∨ ∃ q ∈ cutOcc n C St w, gateVal n C q (assign S) = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hwlen hv
    by_cases hw : w < n
    · left
      rw [cutForm_input C St hw]
      rw [wireVal_input C _ w hw] at hv
      simpa [evalO, MForm.eval, assign] using hv
    · have hj : w - n < C.gates.length := by omega
      have hwj : n + (w - n) = w := by omega
      have ha : opnd C (w - n) 0 < w := by
        have := opnd_lt C ao hj 0
        omega
      have hb : opnd C (w - n) 1 < w := by
        have := opnd_lt C ao hj 1
        omega
      have hch : ∀ x, x < w → wireVal n C x (assign S) = true →
          evalO (cutChildF n C St x) S ∨
            ∃ q ∈ cutChild n C St x, gateVal n C q (assign S) = true := by
        intro x hx hx1
        unfold cutChildF cutChild
        split_ifs with hc
        · right
          refine ⟨x - n, Multiset.mem_singleton_self _, ?_⟩
          have hxx : n + (x - n) = x := by omega
          show wireVal n C (n + (x - n)) (assign S) = true
          rw [hxx]
          exact hx1
        · exact ih x hx (by omega) hx1
      rw [cutForm_gate C St hw ⟨ha, hb⟩, cutOcc_gate C St hw ⟨ha, hb⟩]
      rcases gateAt_op C ao hj with hop | hop
      · have hv' := wireVal_and C ao (assign S) hj hop
        rw [hwj] at hv'
        rw [hv', Bool.and_eq_true] at hv
        rcases hch _ ha hv.1 with h1 | ⟨q, hq, hq1⟩
        · rcases hch _ hb hv.2 with h2 | ⟨q, hq, hq1⟩
          · left
            rw [evalO_combine_and hop]
            exact ⟨h1, h2⟩
          · right
            exact ⟨q, Multiset.mem_add.mpr (Or.inr hq), hq1⟩
        · right
          exact ⟨q, Multiset.mem_add.mpr (Or.inl hq), hq1⟩
      · have hne : ¬ (gateAt C (w - n)).op = GateOp.and := by
          rw [hop]
          intro h
          cases h
        have hv' := wireVal_or C ao (assign S) hj hop
        rw [hwj] at hv'
        rw [hv', Bool.or_eq_true] at hv
        rcases hv with hv | hv
        · rcases hch _ ha hv with h1 | ⟨q, hq, hq1⟩
          · left
            rw [evalO_combine_or hne]
            exact Or.inl h1
          · right
            exact ⟨q, Multiset.mem_add.mpr (Or.inl hq), hq1⟩
        · rcases hch _ hb hv with h1 | ⟨q, hq, hq1⟩
          · left
            rw [evalO_combine_or hne]
            exact Or.inr h1
          · right
            exact ⟨q, Multiset.mem_add.mpr (Or.inr hq), hq1⟩

theorem cut_count (C : Circuit) (St : ℕ → Prop) :
    ∀ w, leavesO (cutForm n C St w) + Multiset.card (cutOcc n C St w)
      ≤ Multiset.card (occCut n C St w) + 1 := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases hw : w < n
    · rw [cutForm_input C St hw, cutOcc_input C St hw, occCut_input C St hw]
      simp [leavesO, MForm.leaves]
    · by_cases h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w
      · have hch : ∀ x, x < w →
            leavesO (cutChildF n C St x) + Multiset.card (cutChild n C St x)
              ≤ Multiset.card (occChild n C St x) + 1 := by
          intro x hx
          unfold cutChildF cutChild occChild
          split_ifs with hc
          · simp [leavesO]
          · exact ih x hx
        rw [cutForm_gate C St hw h, cutOcc_gate C St hw h, occCut_gate C St hw h,
          Multiset.card_cons, Multiset.card_add, Multiset.card_add]
        have h1 := leavesO_combine ((gateAt C (w - n)).op = GateOp.and)
          (cutChildF n C St (opnd C (w - n) 0)) (cutChildF n C St (opnd C (w - n) 1))
        have h2 := hch _ h.1
        have h3 := hch _ h.2
        omega
      · rw [cutForm_junk C St hw h, cutOcc_junk C St hw h, occCut_junk C St hw h]
        simp [leavesO]

theorem mem_occCut_le (C : Circuit) (St : ℕ → Prop) :
    ∀ w, ∀ g ∈ occCut n C St w, n + g ≤ w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro g hg
    by_cases hw : w < n
    · rw [occCut_input C St hw] at hg
      simp at hg
    · by_cases h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w
      · rw [occCut_gate C St hw h, Multiset.mem_cons, Multiset.mem_add] at hg
        rcases hg with rfl | hg | hg
        · omega
        · have := ih _ h.1 g (mem_occChild C St hg).2
          omega
        · have := ih _ h.2 g (mem_occChild C St hg).2
          omega
      · rw [occCut_junk C St hw h] at hg
        simp at hg

theorem occCut_subset_occ (C : Circuit) (St : ℕ → Prop) :
    ∀ w, ∀ g ∈ occCut n C St w, g ∈ occ n C w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro g hg
    by_cases hw : w < n
    · rw [occCut_input C St hw] at hg
      simp at hg
    · by_cases h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w
      · rw [occCut_gate C St hw h, Multiset.mem_cons, Multiset.mem_add] at hg
        rw [occ_gate C hw h, Multiset.mem_cons, Multiset.mem_add]
        rcases hg with h1 | hg | hg
        · exact Or.inl h1
        · exact Or.inr (Or.inl (ih _ h.1 g (mem_occChild C St hg).2))
        · exact Or.inr (Or.inr (ih _ h.2 g (mem_occChild C St hg).2))
      · rw [occCut_junk C St hw h] at hg
        simp at hg

theorem mem_occCut_parent (C : Circuit) (St : ℕ → Prop) :
    ∀ w, ∀ g ∈ occCut n C St w, n + g ≠ w →
      ¬ St g ∧ ∃ p ∈ occCut n C St w, ∃ s : Fin 2, opnd C p s = n + g := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro g hg hne
    by_cases hw : w < n
    · rw [occCut_input C St hw] at hg
      simp at hg
    · by_cases h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w
      · have hocc := occCut_gate C St hw h
        rw [hocc, Multiset.mem_cons, Multiset.mem_add] at hg
        have top : w - n ∈ occCut n C St w := by
          rw [hocc]
          exact Multiset.mem_cons_self _ _
        have key : ∀ s : Fin 2, opnd C (w - n) s < w →
            (∀ p ∈ occChild n C St (opnd C (w - n) s), p ∈ occCut n C St w) →
            g ∈ occChild n C St (opnd C (w - n) s) →
            ¬ St g ∧ ∃ p ∈ occCut n C St w, ∃ s : Fin 2, opnd C p s = n + g := by
          intro s hlt hup hgs
          obtain ⟨hc, hg'⟩ := mem_occChild C St hgs
          by_cases hA : n + g = opnd C (w - n) s
          · refine ⟨?_, w - n, top, s, hA.symm⟩
            intro hSt
            apply hc
            refine ⟨by omega, ?_⟩
            have hx : opnd C (w - n) s - n = g := by omega
            rw [hx]
            exact hSt
          · obtain ⟨hns, p, hp, s', hs'⟩ := ih _ hlt g hg' hA
            exact ⟨hns, p, hup p (mem_occChild_of C St hc hp), s', hs'⟩
        rcases hg with rfl | hg | hg
        · exact absurd (by omega) hne
        · refine key 0 h.1 ?_ hg
          intro p hp
          rw [hocc, Multiset.mem_cons, Multiset.mem_add]
          exact Or.inr (Or.inl hp)
        · refine key 1 h.2 ?_ hg
          intro p hp
          rw [hocc, Multiset.mem_cons, Multiset.mem_add]
          exact Or.inr (Or.inr hp)
      · rw [occCut_junk C St hw h] at hg
        simp at hg

theorem self_mem_occ (C : Circuit) (ao : IsAO2 n C) {j : ℕ} (hj : j < C.gates.length) :
    j ∈ occ n C (n + j) := by
  have hw : ¬ n + j < n := by omega
  have hsub : n + j - n = j := by omega
  have ha := opnd_lt C ao hj 0
  have hb := opnd_lt C ao hj 1
  have hocc := occ_gate C hw
    (show opnd C (n + j - n) 0 < n + j ∧ opnd C (n + j - n) 1 < n + j by
      rw [hsub]
      exact ⟨by omega, by omega⟩)
  rw [hsub] at hocc
  rw [hocc]
  exact Multiset.mem_cons_self _ _

theorem mem_cutOcc (C : Circuit) (St : ℕ → Prop) :
    ∀ w, ∀ q ∈ cutOcc n C St w, St q ∧ n + q < w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro q hq
    by_cases hw : w < n
    · rw [cutOcc_input C St hw] at hq
      simp at hq
    · by_cases h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w
      · rw [cutOcc_gate C St hw h, Multiset.mem_add] at hq
        have key : ∀ x, x < w → q ∈ cutChild n C St x → St q ∧ n + q < w := by
          intro x hx hqx
          unfold cutChild at hqx
          split_ifs at hqx with hc
          · rw [Multiset.mem_singleton] at hqx
            subst hqx
            exact ⟨hc.2, by omega⟩
          · have := ih x hx q hqx
            exact ⟨this.1, by omega⟩
        rcases hq with hq | hq
        · exact key _ h.1 hq
        · exact key _ h.2 hq
      · rw [cutOcc_junk C St hw h] at hq
        simp at hq

theorem mem_cutOcc_occ (C : Circuit) (ao : IsAO2 n C) (St : ℕ → Prop) :
    ∀ w, w < n + C.gates.length → ∀ q ∈ cutOcc n C St w, q ∈ occ n C w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hwlen q hq
    by_cases hw : w < n
    · rw [cutOcc_input C St hw] at hq
      simp at hq
    · have hj : w - n < C.gates.length := by omega
      have ha : opnd C (w - n) 0 < w := by
        have := opnd_lt C ao hj 0
        omega
      have hb : opnd C (w - n) 1 < w := by
        have := opnd_lt C ao hj 1
        omega
      rw [cutOcc_gate C St hw ⟨ha, hb⟩, Multiset.mem_add] at hq
      rw [occ_gate C hw ⟨ha, hb⟩, Multiset.mem_cons, Multiset.mem_add]
      have key : ∀ x, x < w → q ∈ cutChild n C St x → q ∈ occ n C x := by
        intro x hx hqx
        unfold cutChild at hqx
        split_ifs at hqx with hc
        · rw [Multiset.mem_singleton] at hqx
          subst hqx
          have hxl : x - n < C.gates.length := by omega
          have h1 := self_mem_occ C ao hxl
          have hxx : n + (x - n) = x := by omega
          rw [hxx] at h1
          exact h1
        · exact ih x hx (by omega) q hqx
      rcases hq with hq | hq
      · exact Or.inr (Or.inl (key _ ha hq))
      · exact Or.inr (Or.inr (key _ hb hq))

theorem occ_trans (C : Circuit) :
    ∀ w, ∀ q ∈ occ n C w, ∀ g ∈ occ n C (n + q), g ∈ occ n C w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro q hq g hg
    by_cases hw : w < n
    · rw [occ_input C hw] at hq
      simp at hq
    · by_cases h : opnd C (w - n) 0 < w ∧ opnd C (w - n) 1 < w
      · have hocc := occ_gate C hw h
        rw [hocc, Multiset.mem_cons, Multiset.mem_add] at hq
        rcases hq with rfl | hq | hq
        · have hwj : n + (w - n) = w := by omega
          rw [hwj] at hg
          exact hg
        · rw [hocc, Multiset.mem_cons, Multiset.mem_add]
          exact Or.inr (Or.inl (ih _ h.1 q hq g hg))
        · rw [hocc, Multiset.mem_cons, Multiset.mem_add]
          exact Or.inr (Or.inr (ih _ h.2 q hq g hg))
      · rw [occ_junk C hw h] at hq
        simp at hq

theorem cone_subset_occ (C : Circuit) (ao : IsAO2 n C) :
    ∀ j, j < C.gates.length → ∀ g, InCone n C g j → g ∈ occ n C (n + j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj g hg
    have hw : ¬ n + j < n := by omega
    have hsub : n + j - n = j := by omega
    have ha := opnd_lt C ao hj 0
    have hb := opnd_lt C ao hj 1
    have hocc := occ_gate C hw
      (show opnd C (n + j - n) 0 < n + j ∧ opnd C (n + j - n) 1 < n + j by
        rw [hsub]
        exact ⟨by omega, by omega⟩)
    rw [hsub] at hocc
    rw [inCone_iff n C ao.2.1 hj] at hg
    obtain ⟨x, hx, hnx, hgx⟩ := hg
    rw [inputs_eq_opnd C ao hj] at hx
    have hxlt : x < n + j := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    have hxl : x - n < C.gates.length := by omega
    have hxx : n + (x - n) = x := by omega
    have hgocc : g ∈ occ n C x := by
      rcases hgx with h | h
      · have h1 := self_mem_occ C ao hxl
        rw [hxx, h] at h1
        exact h1
      · have h1 := ih (x - n) (by omega) hxl g h
        rw [hxx] at h1
        exact h1
    rw [hocc, Multiset.mem_cons, Multiset.mem_add]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl hgocc)
    · exact Or.inr (Or.inr hgocc)

end FormulaBound

end

end

section

open Classical

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.CleanedNonEdge PEqualNP.Core

noncomputable section

namespace FormulaBound

variable {n : ℕ}

def sel (n : ℕ) (C : Circuit) (St Cr : ℕ → Prop) (h : ℕ) (X Y : Finset (Fin n)) : Fin 2 :=
  if (gateAt C h).op = GateOp.and then
    if n ≤ opnd C h 0 ∧ Cr (opnd C h 0 - n) ∧ wireVal n C (opnd C h 0) (assign Y) = false then 0
    else if n ≤ opnd C h 1 ∧ Cr (opnd C h 1 - n) ∧ wireVal n C (opnd C h 1) (assign Y) = false
      then 1
    else if wireVal n C (opnd C h 0) (assign Y) = false then 0 else 1
  else if evalO (cutChildF n C St (opnd C h 0)) X then 0 else 1

theorem sel_and (C : Circuit) (St Cr : ℕ → Prop) {h : ℕ} (hop : (gateAt C h).op = GateOp.and)
    (X X' Y : Finset (Fin n)) : sel n C St Cr h X Y = sel n C St Cr h X' Y := by
  unfold sel
  rw [ite_eq_left hop, ite_eq_left hop]

theorem sel_or (C : Circuit) (St Cr : ℕ → Prop) {h : ℕ} (hop : ¬ (gateAt C h).op = GateOp.and)
    (X Y Y' : Finset (Fin n)) : sel n C St Cr h X Y = sel n C St Cr h X Y' := by
  unfold sel
  rw [ite_eq_right hop, ite_eq_right hop]

def route (n : ℕ) (C : Circuit) (St Cr : ℕ → Prop) (h : ℕ) (X Y : Finset (Fin n)) : ℕ × Fin 2 :=
  if _hc : n ≤ opnd C h (sel n C St Cr h X Y) ∧ opnd C h (sel n C St Cr h X Y) - n < h then
    route n C St Cr (opnd C h (sel n C St Cr h X Y) - n) X Y
  else (h, sel n C St Cr h X Y)
termination_by h
decreasing_by exact _hc.2

theorem route_step (C : Circuit) (St Cr : ℕ → Prop) {h : ℕ} {X Y : Finset (Fin n)}
    (hc : n ≤ opnd C h (sel n C St Cr h X Y) ∧ opnd C h (sel n C St Cr h X Y) - n < h) :
    route n C St Cr h X Y = route n C St Cr (opnd C h (sel n C St Cr h X Y) - n) X Y := by
  rw [route]
  split
  · rfl
  · contradiction

theorem route_stop (C : Circuit) (St Cr : ℕ → Prop) {h : ℕ} {X Y : Finset (Fin n)}
    (hc : ¬ (n ≤ opnd C h (sel n C St Cr h X Y) ∧ opnd C h (sel n C St Cr h X Y) - n < h)) :
    route n C St Cr h X Y = (h, sel n C St Cr h X Y) := by
  rw [route]
  split
  · contradiction
  · rfl

def visits (n : ℕ) (C : Circuit) (St Cr : ℕ → Prop) (X Y : Finset (Fin n)) (h0 h : ℕ) : Prop :=
  if _hc : n ≤ opnd C h0 (sel n C St Cr h0 X Y) ∧ opnd C h0 (sel n C St Cr h0 X Y) - n < h0 then
    h = h0 ∨ visits n C St Cr X Y (opnd C h0 (sel n C St Cr h0 X Y) - n) h
  else h = h0
termination_by h0
decreasing_by exact _hc.2

theorem visits_step (C : Circuit) (St Cr : ℕ → Prop) {h0 h : ℕ} {X Y : Finset (Fin n)}
    (hc : n ≤ opnd C h0 (sel n C St Cr h0 X Y) ∧ opnd C h0 (sel n C St Cr h0 X Y) - n < h0) :
    visits n C St Cr X Y h0 h ↔
      h = h0 ∨ visits n C St Cr X Y (opnd C h0 (sel n C St Cr h0 X Y) - n) h := by
  rw [visits]
  split
  · rfl
  · contradiction

theorem visits_stop (C : Circuit) (St Cr : ℕ → Prop) {h0 h : ℕ} {X Y : Finset (Fin n)}
    (hc : ¬ (n ≤ opnd C h0 (sel n C St Cr h0 X Y) ∧ opnd C h0 (sel n C St Cr h0 X Y) - n < h0)) :
    visits n C St Cr X Y h0 h ↔ h = h0 := by
  rw [visits]
  split
  · contradiction
  · rfl

theorem visits_self (C : Circuit) (St Cr : ℕ → Prop) (X Y : Finset (Fin n)) (h0 : ℕ) :
    visits n C St Cr X Y h0 h0 := by
  by_cases hc : n ≤ opnd C h0 (sel n C St Cr h0 X Y) ∧ opnd C h0 (sel n C St Cr h0 X Y) - n < h0
  · exact (visits_step C St Cr hc).mpr (Or.inl rfl)
  · exact (visits_stop C St Cr hc).mpr rfl

theorem visits_le (C : Circuit) (St Cr : ℕ → Prop) (X Y : Finset (Fin n)) :
    ∀ h0 h, visits n C St Cr X Y h0 h → h ≤ h0 := by
  intro h0
  induction h0 using Nat.strong_induction_on with
  | _ h0 ih =>
    intro h hv
    by_cases hc : n ≤ opnd C h0 (sel n C St Cr h0 X Y) ∧ opnd C h0 (sel n C St Cr h0 X Y) - n < h0
    · rcases (visits_step C St Cr hc).mp hv with rfl | hv'
      · exact le_rfl
      · have := ih _ hc.2 h hv'
        omega
    · rw [(visits_stop C St Cr hc).mp hv]

theorem route_of_visits (C : Circuit) (St Cr : ℕ → Prop) (X Y : Finset (Fin n)) :
    ∀ h0 h, visits n C St Cr X Y h0 h → route n C St Cr h0 X Y = route n C St Cr h X Y := by
  intro h0
  induction h0 using Nat.strong_induction_on with
  | _ h0 ih =>
    intro h hv
    by_cases hc : n ≤ opnd C h0 (sel n C St Cr h0 X Y) ∧ opnd C h0 (sel n C St Cr h0 X Y) - n < h0
    · rcases (visits_step C St Cr hc).mp hv with rfl | hv'
      · rfl
      · rw [route_step C St Cr hc]
        exact ih _ hc.2 h hv'
    · rw [(visits_stop C St Cr hc).mp hv]

theorem route_end (C : Circuit) (St Cr : ℕ → Prop) (X Y : Finset (Fin n)) :
    ∀ h0, visits n C St Cr X Y h0 (route n C St Cr h0 X Y).1 ∧
      (route n C St Cr h0 X Y).2 = sel n C St Cr (route n C St Cr h0 X Y).1 X Y ∧
      ¬ (n ≤ opnd C (route n C St Cr h0 X Y).1 (route n C St Cr h0 X Y).2 ∧
        opnd C (route n C St Cr h0 X Y).1 (route n C St Cr h0 X Y).2 - n
          < (route n C St Cr h0 X Y).1) := by
  intro h0
  induction h0 using Nat.strong_induction_on with
  | _ h0 ih =>
    by_cases hc : n ≤ opnd C h0 (sel n C St Cr h0 X Y) ∧ opnd C h0 (sel n C St Cr h0 X Y) - n < h0
    · rw [route_step C St Cr hc]
      obtain ⟨h1, h2, h3⟩ := ih _ hc.2
      exact ⟨(visits_step C St Cr hc).mpr (Or.inr h1), h2, h3⟩
    · rw [route_stop C St Cr hc]
      exact ⟨visits_self C St Cr X Y h0, rfl, hc⟩

theorem visits_pred (C : Circuit) (St Cr : ℕ → Prop) (X Y : Finset (Fin n)) :
    ∀ h0 h, visits n C St Cr X Y h0 h → h ≠ h0 →
      ∃ p, visits n C St Cr X Y h0 p ∧ n ≤ opnd C p (sel n C St Cr p X Y) ∧
        opnd C p (sel n C St Cr p X Y) - n = h ∧ h < p := by
  intro h0
  induction h0 using Nat.strong_induction_on with
  | _ h0 ih =>
    intro h hv hne
    by_cases hc : n ≤ opnd C h0 (sel n C St Cr h0 X Y) ∧ opnd C h0 (sel n C St Cr h0 X Y) - n < h0
    · rcases (visits_step C St Cr hc).mp hv with rfl | hv'
      · exact absurd rfl hne
      · by_cases hh : h = opnd C h0 (sel n C St Cr h0 X Y) - n
        · exact ⟨h0, visits_self C St Cr X Y h0, hc.1, hh.symm, by rw [hh]; exact hc.2⟩
        · obtain ⟨p, hp, h1, h2, h3⟩ := ih _ hc.2 h hv' hh
          exact ⟨p, (visits_step C St Cr hc).mpr (Or.inr hp), h1, h2, h3⟩
    · exact absurd ((visits_stop C St Cr hc).mp hv) hne

def Inv (n : ℕ) (C : Circuit) (St : ℕ → Prop) (h : ℕ) (X Y : Finset (Fin n)) : Prop :=
  evalO (cutForm n C St (n + h)) X ∧ wireVal n C (n + h) (assign Y) = false

theorem sel_spec (C : Circuit) (ao : IsAO2 n C) (St Cr : ℕ → Prop) {h : ℕ}
    (hh : h < C.gates.length) {X Y : Finset (Fin n)} (hI : Inv n C St h X Y) :
    evalO (cutChildF n C St (opnd C h (sel n C St Cr h X Y))) X ∧
      wireVal n C (opnd C h (sel n C St Cr h X Y)) (assign Y) = false := by
  have hw : ¬ n + h < n := by omega
  have hsub : n + h - n = h := by omega
  have ha := opnd_lt C ao hh 0
  have hb := opnd_lt C ao hh 1
  have hcf := cutForm_gate C St hw
    (show opnd C (n + h - n) 0 < n + h ∧ opnd C (n + h - n) 1 < n + h by
      rw [hsub]
      exact ⟨by omega, by omega⟩)
  rw [hsub] at hcf
  obtain ⟨h1, h2⟩ := hI
  rw [hcf] at h1
  rcases gateAt_op C ao hh with hop | hop
  · rw [evalO_combine_and hop] at h1
    have hv := wireVal_and C ao (assign Y) hh hop
    rw [hv, Bool.and_eq_false_iff] at h2
    unfold sel
    rw [ite_eq_left hop]
    split_ifs with c1 c2 c3
    · exact ⟨h1.1, c1.2.2⟩
    · exact ⟨h1.2, c2.2.2⟩
    · exact ⟨h1.1, c3⟩
    · exact ⟨h1.2, h2.resolve_left c3⟩
  · have hne : ¬ (gateAt C h).op = GateOp.and := by
      rw [hop]
      intro h
      cases h
    rw [evalO_combine_or hne] at h1
    have hv := wireVal_or C ao (assign Y) hh hop
    rw [hv, Bool.or_eq_false_iff] at h2
    unfold sel
    rw [ite_eq_right hne]
    split_ifs with c1
    · exact ⟨c1, h2.1⟩
    · exact ⟨h1.resolve_left c1, h2.2⟩

theorem inv_step (C : Circuit) (ao : IsAO2 n C) (St Cr : ℕ → Prop) {h : ℕ}
    (hh : h < C.gates.length) {X Y : Finset (Fin n)} (hI : Inv n C St h X Y)
    (hc : n ≤ opnd C h (sel n C St Cr h X Y)) :
    Inv n C St (opnd C h (sel n C St Cr h X Y) - n) X Y ∧
      ¬ St (opnd C h (sel n C St Cr h X Y) - n) := by
  obtain ⟨h1, h2⟩ := sel_spec C ao St Cr hh hI
  have hxx : n + (opnd C h (sel n C St Cr h X Y) - n) = opnd C h (sel n C St Cr h X Y) := by omega
  by_cases hs : St (opnd C h (sel n C St Cr h X Y) - n)
  · unfold cutChildF at h1
    rw [ite_eq_left ⟨hc, hs⟩] at h1
    exact False.elim h1
  · unfold cutChildF at h1
    rw [ite_eq_right (fun hx => hs hx.2)] at h1
    refine ⟨⟨?_, ?_⟩, hs⟩
    · rw [hxx]
      exact h1
    · rw [hxx]
      exact h2

theorem inv_visits (C : Circuit) (ao : IsAO2 n C) (St Cr : ℕ → Prop) (X Y : Finset (Fin n)) :
    ∀ h0, h0 < C.gates.length → Inv n C St h0 X Y → ∀ h, visits n C St Cr X Y h0 h →
      Inv n C St h X Y ∧ (h ≠ h0 → ¬ St h) := by
  intro h0
  induction h0 using Nat.strong_induction_on with
  | _ h0 ih =>
    intro hlen hI h hv
    by_cases hc : n ≤ opnd C h0 (sel n C St Cr h0 X Y) ∧ opnd C h0 (sel n C St Cr h0 X Y) - n < h0
    · rcases (visits_step C St Cr hc).mp hv with rfl | hv'
      · exact ⟨hI, fun hne => absurd rfl hne⟩
      · obtain ⟨hI', hns⟩ := inv_step C ao St Cr hlen hI hc.1
        obtain ⟨hI2, hns2⟩ := ih _ hc.2 (by omega) hI' h hv'
        refine ⟨hI2, fun _ => ?_⟩
        by_cases hh : h = opnd C h0 (sel n C St Cr h0 X Y) - n
        · rw [hh]
          exact hns
        · exact hns2 hh
    · rw [(visits_stop C St Cr hc).mp hv]
      exact ⟨hI, fun hne => absurd rfl hne⟩

theorem route_leaf (C : Circuit) (ao : IsAO2 n C) (St Cr : ℕ → Prop) (X Y : Finset (Fin n))
    {h0 : ℕ} (hlen : h0 < C.gates.length) (hI : Inv n C St h0 X Y) :
    ∃ hlt : opnd C (route n C St Cr h0 X Y).1 (route n C St Cr h0 X Y).2 < n,
      (⟨opnd C (route n C St Cr h0 X Y).1 (route n C St Cr h0 X Y).2, hlt⟩ : Fin n) ∈ X ∧
      (⟨opnd C (route n C St Cr h0 X Y).1 (route n C St Cr h0 X Y).2, hlt⟩ : Fin n) ∉ Y := by
  obtain ⟨hv, hs, hstop⟩ := route_end C St Cr X Y h0
  have hple := visits_le C St Cr X Y h0 _ hv
  have hpl : (route n C St Cr h0 X Y).1 < C.gates.length := by omega
  obtain ⟨hIp, _⟩ := inv_visits C ao St Cr X Y h0 hlen hI _ hv
  obtain ⟨h1, h2⟩ := sel_spec C ao St Cr hpl hIp
  rw [← hs] at h1 h2
  have hop := opnd_lt C ao hpl (route n C St Cr h0 X Y).2
  have hlt : opnd C (route n C St Cr h0 X Y).1 (route n C St Cr h0 X Y).2 < n := by
    by_contra hge
    exact hstop ⟨by omega, by omega⟩
  refine ⟨hlt, ?_, ?_⟩
  · unfold cutChildF at h1
    rw [ite_eq_right (fun hx => by omega), cutForm_input C St hlt] at h1
    simpa [evalO, MForm.eval] using h1
  · rw [wireVal_input C _ _ hlt] at h2
    simpa [assign] using h2

end FormulaBound

end

end

section

open Classical

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.CleanedNonEdge PEqualNP.Core

noncomputable section

namespace FormulaBound

variable {n : ℕ}

theorem fin_two_cases (s : Fin 2) : s = 0 ∨ s = 1 := by
  fin_cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem visits_mem (C : Circuit) (St Cr P : ℕ → Prop)
    (hPcl : ∀ h, P h → ∀ s : Fin 2, n ≤ opnd C h s → P (opnd C h s - n))
    (X Y : Finset (Fin n)) :
    ∀ h0, P h0 → ∀ h, visits n C St Cr X Y h0 h → P h := by
  intro h0
  induction h0 using Nat.strong_induction_on with
  | _ h0 ih =>
    intro hP h hv
    by_cases hc : n ≤ opnd C h0 (sel n C St Cr h0 X Y) ∧ opnd C h0 (sel n C St Cr h0 X Y) - n < h0
    · rcases (visits_step C St Cr hc).mp hv with rfl | hv'
      · exact hP
      · exact ih _ hc.2 (hPcl h0 hP _ hc.1) h hv'
    · rw [(visits_stop C St Cr hc).mp hv]
      exact hP

end FormulaBound

end

end

section

open Classical

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.CleanedNonEdge PEqualNP.Core

noncomputable section

namespace FormulaBound

variable {n : ℕ}

theorem below_indep (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit) {q : ℕ}
    (hbelow : BelowF G C q) {I : Finset (Fin n)} (hI : IsIndep G I) :
    wireVal n C (n + q) (assign I) = false := by
  by_contra hne
  have h0 : gateVal n C q (assign I) = true := by
    show wireVal n C (n + q) (assign I) = true
    simpa using hne
  have h1 := hbelow (assign I) h0
  unfold graphFun at h1
  rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h1
  rcases h1 with ⟨a, ha, _⟩ | ⟨u, v, huv, hu, hv⟩
  · exact absurd ha (Finset.notMem_empty a)
  · exact hI u (by simpa [assign] using hu) v (by simpa [assign] using hv) huv

def cellAt (L : Finset (ℕ × Fin 2)) (dflt : ↥L) (x : ℕ × Fin 2) : ↥L :=
  if h : x ∈ L then ⟨x, h⟩ else dflt

theorem cellAt_val {L : Finset (ℕ × Fin 2)} {dflt : ↥L} {x : ℕ × Fin 2} (h : x ∈ L) :
    (cellAt L dflt x).1 = x := by
  unfold cellAt
  split
  · rfl
  · contradiction

def labAt (C : Circuit) (L : Finset (ℕ × Fin 2)) (hL : ∀ x ∈ L, opnd C x.1 x.2 < n) (x : ↥L) :
    Fin n :=
  ⟨opnd C x.1.1 x.1.2, hL x.1 x.2⟩

end FormulaBound

end

end

section

open Classical

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.CleanedNonEdge PEqualNP.Core

noncomputable section

namespace FormulaBound

variable {n : ℕ}

def OneReader (n : ℕ) (C : Circuit) (St P : ℕ → Prop) : Prop :=
  ∀ g p p' : ℕ, ∀ s s' : Fin 2, P p → P p' → ¬ St g → opnd C p s = n + g →
    opnd C p' s' = n + g → p = p'

theorem routes_meet_one (C : Circuit) (ao : IsAO2 n C) (St Cr P : ℕ → Prop)
    (hPlen : ∀ h, P h → h < C.gates.length)
    (hPcl : ∀ h, P h → ∀ s : Fin 2, n ≤ opnd C h s → P (opnd C h s - n))
    (hT : OneReader n C St P) (X Y X' Y' : Finset (Fin n)) :
    ∀ k h1 h2 g, h1 - g = k → P h1 → P h2 → Inv n C St h1 X Y →
      visits n C St Cr X Y h1 g → visits n C St Cr X' Y' h2 g →
      visits n C St Cr X' Y' h2 h1 ∨ visits n C St Cr X Y h1 h2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro h1 h2 g hk hP1 hP2 hI1 hv1 hv2
    by_cases hg1 : g = h1
    · left
      rw [← hg1]
      exact hv2
    · by_cases hg2 : g = h2
      · right
        rw [← hg2]
        exact hv1
      · obtain ⟨p1, hp1, ho1, he1, hlt1⟩ := visits_pred C St Cr X Y h1 g hv1 hg1
        obtain ⟨p2, hp2, ho2, he2, hlt2⟩ := visits_pred C St Cr X' Y' h2 g hv2 hg2
        have hns : ¬ St g := (inv_visits C ao St Cr X Y h1 (hPlen h1 hP1) hI1 g hv1).2 hg1
        have hPp1 := visits_mem C St Cr P hPcl X Y h1 hP1 p1 hp1
        have hPp2 := visits_mem C St Cr P hPcl X' Y' h2 hP2 p2 hp2
        have hpp : p1 = p2 := hT g p1 p2 (sel n C St Cr p1 X Y) (sel n C St Cr p2 X' Y')
          hPp1 hPp2 hns (by omega) (by omega)
        have hle := visits_le C St Cr X Y h1 p1 hp1
        have hp2' : visits n C St Cr X' Y' h2 p1 := by
          rw [hpp]
          exact hp2
        exact ih (h1 - p1) (by omega) h1 h2 p1 rfl hP1 hP2 hI1 hp1 hp2'

theorem route_rect_same_one (C : Circuit) (ao : IsAO2 n C) (St Cr P : ℕ → Prop)
    (hPlen : ∀ h, P h → h < C.gates.length)
    (hPcl : ∀ h, P h → ∀ s : Fin 2, n ≤ opnd C h s → P (opnd C h s - n))
    (hT : OneReader n C St P) (X Y X' Y' : Finset (Fin n)) :
    ∀ t, P t → Inv n C St t X Y → Inv n C St t X' Y' →
      route n C St Cr t X Y = route n C St Cr t X' Y' →
      route n C St Cr t X Y' = route n C St Cr t X Y := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro hP hI hI' heq
    have hlen := hPlen t hP
    have hlt := fun s => opnd_lt C ao hlen s

    have hsm : sel n C St Cr t X Y' = sel n C St Cr t X Y ∨
        sel n C St Cr t X Y' = sel n C St Cr t X' Y' := by
      by_cases hop : (gateAt C t).op = GateOp.and
      · exact Or.inr (sel_and C St Cr hop X X' Y')
      · exact Or.inl (sel_or C St Cr hop X Y Y').symm
    by_cases hc : n ≤ opnd C t (sel n C St Cr t X Y)
    · have hcc : n ≤ opnd C t (sel n C St Cr t X Y) ∧ opnd C t (sel n C St Cr t X Y) - n < t :=
        ⟨hc, by have := hlt (sel n C St Cr t X Y); omega⟩
      obtain ⟨hv1, _, _⟩ := route_end C St Cr X Y (opnd C t (sel n C St Cr t X Y) - n)
      have hle1 := visits_le C St Cr X Y _ _ hv1
      by_cases hc' : n ≤ opnd C t (sel n C St Cr t X' Y')
      · have hcc' : n ≤ opnd C t (sel n C St Cr t X' Y') ∧
            opnd C t (sel n C St Cr t X' Y') - n < t :=
          ⟨hc', by have := hlt (sel n C St Cr t X' Y'); omega⟩
        obtain ⟨hI1, hns1⟩ := inv_step C ao St Cr hlen hI hc
        obtain ⟨hI2, hns2⟩ := inv_step C ao St Cr hlen hI' hc'
        have hP1 := hPcl t hP _ hc
        have hP2 := hPcl t hP _ hc'
        rw [route_step C St Cr hcc, route_step C St Cr hcc'] at heq

        have hww : opnd C t (sel n C St Cr t X Y) = opnd C t (sel n C St Cr t X' Y') := by
          obtain ⟨hv2, _, _⟩ := route_end C St Cr X' Y' (opnd C t (sel n C St Cr t X' Y') - n)
          rw [← heq] at hv2
          by_contra hne
          have hne' : opnd C t (sel n C St Cr t X Y) - n ≠
              opnd C t (sel n C St Cr t X' Y') - n := by omega
          rcases routes_meet_one C ao St Cr P hPlen hPcl hT X Y X' Y' _ _ _ _ rfl hP1 hP2 hI1
            hv1 hv2 with h | h
          · obtain ⟨p, hp, hpo, hpe, _⟩ := visits_pred C St Cr X' Y' _ _ h hne'
            have hple := visits_le C St Cr X' Y' _ _ hp
            have hPp := visits_mem C St Cr P hPcl X' Y' _ hP2 p hp
            have htp := hT _ t p (sel n C St Cr t X Y) (sel n C St Cr p X' Y') hP hPp hns1
              (by omega) (by omega)
            omega
          · obtain ⟨p, hp, hpo, hpe, _⟩ := visits_pred C St Cr X Y _ _ h (fun h => hne' h.symm)
            have hple := visits_le C St Cr X Y _ _ hp
            have hPp := visits_mem C St Cr P hPcl X Y _ hP1 p hp
            have htp := hT _ t p (sel n C St Cr t X' Y') (sel n C St Cr p X Y) hP hPp hns2
              (by omega) (by omega)
            omega

        have hwm : opnd C t (sel n C St Cr t X Y') = opnd C t (sel n C St Cr t X Y) := by
          rcases hsm with h | h
          · rw [h]
          · rw [h, hww]
        have hcm : n ≤ opnd C t (sel n C St Cr t X Y') ∧
            opnd C t (sel n C St Cr t X Y') - n < t := by
          rw [hwm]
          exact hcc
        rw [route_step C St Cr hcm, route_step C St Cr hcc, hwm]
        rw [← hww] at hI2 heq
        exact ih _ hcc.2 hP1 hI1 hI2 heq
      ·
        exfalso
        have hstop : ¬ (n ≤ opnd C t (sel n C St Cr t X' Y') ∧
            opnd C t (sel n C St Cr t X' Y') - n < t) := fun h => hc' h.1
        rw [route_step C St Cr hcc, route_stop C St Cr hstop] at heq
        have h1 : (route n C St Cr (opnd C t (sel n C St Cr t X Y) - n) X Y).1 = t := by
          rw [heq]
        omega
    · have hstop : ¬ (n ≤ opnd C t (sel n C St Cr t X Y) ∧
          opnd C t (sel n C St Cr t X Y) - n < t) := fun h => hc h.1
      by_cases hc' : n ≤ opnd C t (sel n C St Cr t X' Y')
      · exfalso
        have hcc' : n ≤ opnd C t (sel n C St Cr t X' Y') ∧
            opnd C t (sel n C St Cr t X' Y') - n < t :=
          ⟨hc', by have := hlt (sel n C St Cr t X' Y'); omega⟩
        obtain ⟨hv2, _, _⟩ := route_end C St Cr X' Y' (opnd C t (sel n C St Cr t X' Y') - n)
        have hle2 := visits_le C St Cr X' Y' _ _ hv2
        rw [route_stop C St Cr hstop, route_step C St Cr hcc'] at heq
        have h1 : (route n C St Cr (opnd C t (sel n C St Cr t X' Y') - n) X' Y').1 = t := by
          rw [← heq]
        omega
      · have hstop' : ¬ (n ≤ opnd C t (sel n C St Cr t X' Y') ∧
            opnd C t (sel n C St Cr t X' Y') - n < t) := fun h => hc' h.1
        rw [route_stop C St Cr hstop, route_stop C St Cr hstop'] at heq
        have hss : sel n C St Cr t X Y = sel n C St Cr t X' Y' := (Prod.mk.inj heq).2
        have hsm' : sel n C St Cr t X Y' = sel n C St Cr t X Y := by
          rcases hsm with h | h
          · exact h
          · rw [h, hss]
        have hcm : ¬ (n ≤ opnd C t (sel n C St Cr t X Y') ∧
            opnd C t (sel n C St Cr t X Y') - n < t) := by
          rw [hsm']
          exact hstop
        rw [route_stop C St Cr hcm, route_stop C St Cr hstop, hsm']

theorem route_rect_one (C : Circuit) (ao : IsAO2 n C) (St Cr P : ℕ → Prop)
    (hPlen : ∀ h, P h → h < C.gates.length)
    (hPcl : ∀ h, P h → ∀ s : Fin 2, n ≤ opnd C h s → P (opnd C h s - n))
    (hT : OneReader n C St P)
    (X Y X' Y' : Finset (Fin n)) {q q' : ℕ} (hq : P q) (hq' : P q') (hSq : St q) (hSq' : St q')
    (hI : Inv n C St q X Y) (hI' : Inv n C St q' X' Y')
    (heq : route n C St Cr q X Y = route n C St Cr q' X' Y') :
    route n C St Cr q X Y' = route n C St Cr q X Y := by
  by_cases hqq : q = q'
  · subst hqq
    exact route_rect_same_one C ao St Cr P hPlen hPcl hT X Y X' Y' q hq hI hI' heq
  · exfalso
    obtain ⟨hv1, _, _⟩ := route_end C St Cr X Y q
    obtain ⟨hv2, _, _⟩ := route_end C St Cr X' Y' q'
    rw [← heq] at hv2
    rcases routes_meet_one C ao St Cr P hPlen hPcl hT X Y X' Y' _ _ _ _ rfl hq hq' hI
      hv1 hv2 with h | h
    · exact (inv_visits C ao St Cr X' Y' q' (hPlen q' hq') hI' q h).2 hqq hSq
    · exact (inv_visits C ao St Cr X Y q (hPlen q hq) hI q' h).2 (fun h => hqq h.symm) hSq'

theorem routed_count_one (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (side : Fin n → Bool) (bip : ∀ a b, G.Adj a b → side a ≠ side b) (sq : NoFourCycle G)
    (ao : IsAO2 n C) (R U : Finset ℕ) (St : ℕ → Prop)
    (hRlen : ∀ j ∈ R, j < C.gates.length) (hRSt : ∀ j ∈ R, St j)
    (hStB : ∀ g, St g → BelowF G C g)
    (hUocc : ∀ j ∈ R, ∀ g ∈ occ n C (n + j), g ∈ U)
    (hUR : ∀ g ∈ U, ∃ j ∈ R, g ∈ occ n C (n + j))
    (hT : ∀ g p p' : ℕ, ∀ s s' : Fin 2, p ∈ U → p' ∈ U → g ∈ U → ¬ St g →
      opnd C p s = n + g → opnd C p' s' = n + g → p = p') :
    ∃ S : Finset (Fin n),
      (∀ j ∈ R, ∀ u v : Fin n, G.Adj u v →
        gateVal n C j (PEqualNP.EdgeOwnership.pairInput u v) = true → u ∈ S ∨ v ∈ S) ∧
      (G.edgeFinset.filter fun e => ∃ j ∈ R, ∃ u v : Fin n, e = s(u, v) ∧
          gateVal n C j (PEqualNP.EdgeOwnership.pairInput u v) = true).card + S.card
        ≤ U.card + R.card := by

  have hUlen : ∀ q, q ∈ U → q < C.gates.length := by
    intro q hq
    obtain ⟨j, hj, hqj⟩ := hUR q hq
    have := mem_occ_le C _ q hqj
    have := hRlen j hj
    omega
  have hRU : ∀ j ∈ R, j ∈ U := fun j hj => hUocc j hj j (self_mem_occ C ao (hRlen j hj))
  have hQocc : ∀ q ∈ U, ∀ g ∈ occ n C (n + q), g ∈ U := by
    intro q hq g hg
    obtain ⟨j, hj, hqj⟩ := hUR q hq
    exact hUocc j hj g (occ_trans C _ q hqj g hg)
  have hUcl : ∀ h, h ∈ U → ∀ s : Fin 2, n ≤ opnd C h s → opnd C h s - n ∈ U := by
    intro h hh s hc
    have hl := hUlen h hh
    have hlt := opnd_lt C ao hl s
    have hself := self_mem_occ C ao (by omega : opnd C h s - n < C.gates.length)
    have hxx : n + (opnd C h s - n) = opnd C h s := by omega
    rw [hxx] at hself
    have hw : ¬ n + h < n := by omega
    have hsub : n + h - n = h := by omega
    have ha := opnd_lt C ao hl 0
    have hb := opnd_lt C ao hl 1
    have hocc := occ_gate C hw
      (show opnd C (n + h - n) 0 < n + h ∧ opnd C (n + h - n) 1 < n + h by
        rw [hsub]
        exact ⟨by omega, by omega⟩)
    rw [hsub] at hocc
    apply hQocc h hh
    rw [hocc, Multiset.mem_cons, Multiset.mem_add]
    rcases fin_two_cases s with rfl | rfl
    · exact Or.inr (Or.inl hself)
    · exact Or.inr (Or.inr hself)
  have hT' : OneReader n C St (fun g => g ∈ U) := by
    intro g p p' s s' hp hp' hns h1 h2
    have hgU : g ∈ U := by
      have h3 := hUcl p hp s (by omega)
      have h4 : opnd C p s - n = g := by omega
      rw [h4] at h3
      exact h3
    exact hT g p p' s s' hp hp' hgU hns h1 h2
  have htri := triangleFree_of_bipartite G side bip
  have hsq := fourCycleFree_of_noFourCycle G sq

  have hdown : ∀ X : Finset (Fin n), ∀ q, q ∈ U → St q → gateVal n C q (assign X) = true →
      ∃ q', q' ∈ U ∧ St q' ∧ evalO (cutForm n C St (n + q')) X := by
    intro X q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro hqU hqSt hv
      have hl := hUlen q hqU
      rcases cutForm_complete C ao St X (n + q) (by omega) hv with h | ⟨q2, hq2, hv2⟩
      · exact ⟨q, hqU, hqSt, h⟩
      · have h2 := mem_cutOcc C St _ q2 hq2
        have h3 := mem_cutOcc_occ C ao St (n + q) (by omega) q2 hq2
        exact ih q2 (by omega) (hQocc q hqU q2 h3) h2.1 hv2

  have hDE : ∀ e ∈ (G.edgeFinset.filter fun e => ∃ j ∈ R, ∃ u v : Fin n, e = s(u, v) ∧
      gateVal n C j (PEqualNP.EdgeOwnership.pairInput u v) = true), e ∈ G.edgeSet :=
    fun e he => SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
  have hroot : ∀ e ∈ (G.edgeFinset.filter fun e => ∃ j ∈ R, ∃ u v : Fin n, e = s(u, v) ∧
      gateVal n C j (PEqualNP.EdgeOwnership.pairInput u v) = true),
      ∃ q, q ∈ U ∧ St q ∧ evalO (cutForm n C St (n + q)) (FormulaBound.pairInput e) := by
    intro e he
    obtain ⟨_, j, hj, u, v, rfl, huv⟩ := Finset.mem_filter.mp he
    apply hdown _ j (hRU j hj) (hRSt j hj)
    rw [assign_pairInput]
    exact huv
  choose! qf hqf using hroot
  by_cases hD0 : (G.edgeFinset.filter fun e => ∃ j ∈ R, ∃ u v : Fin n, e = s(u, v) ∧
      gateVal n C j (PEqualNP.EdgeOwnership.pairInput u v) = true) = ∅
  · refine ⟨∅, ?_, ?_⟩
    · intro j hj u v hadj huv
      have hmem : s(u, v) ∈ (G.edgeFinset.filter fun e => ∃ j ∈ R, ∃ u v : Fin n, e = s(u, v) ∧
          gateVal n C j (PEqualNP.EdgeOwnership.pairInput u v) = true) :=
        Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr hadj),
          j, hj, u, v, rfl, huv⟩
      rw [hD0] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · rw [hD0, Finset.card_empty, Finset.card_empty]
      omega
  ·
    have hLlt : ∀ x ∈ ((U ×ˢ (Finset.univ : Finset (Fin 2))).filter
        fun x : ℕ × Fin 2 => opnd C x.1 x.2 < n), opnd C x.1 x.2 < n :=
      fun x hx => (Finset.mem_filter.mp hx).2
    have hinv : ∀ e ∈ (G.edgeFinset.filter fun e => ∃ j ∈ R, ∃ u v : Fin n, e = s(u, v) ∧
        gateVal n C j (PEqualNP.EdgeOwnership.pairInput u v) = true),
        ∀ I : Finset (Fin n), IsIndep G I →
          Inv n C St (qf e) (FormulaBound.pairInput e) I := fun e he I hI =>
      ⟨(hqf e he).2.2, below_indep G C (hStB _ (hqf e he).2.1) hI⟩
    have hmemL : ∀ e ∈ (G.edgeFinset.filter fun e => ∃ j ∈ R, ∃ u v : Fin n, e = s(u, v) ∧
        gateVal n C j (PEqualNP.EdgeOwnership.pairInput u v) = true),
        ∀ I : Finset (Fin n), IsIndep G I →
          route n C St (fun _ : ℕ => False) (qf e) (FormulaBound.pairInput e) I ∈
            ((U ×ˢ (Finset.univ : Finset (Fin 2))).filter
              fun x : ℕ × Fin 2 => opnd C x.1 x.2 < n) := by
      intro e he I hI
      have hq := (hqf e he).1
      obtain ⟨hlt, _, _⟩ := route_leaf C ao St (fun _ : ℕ => False)
        (FormulaBound.pairInput e) I (hUlen _ hq) (hinv e he I hI)
      obtain ⟨hv, _, _⟩ := route_end C St (fun _ : ℕ => False)
        (FormulaBound.pairInput e) I (qf e)
      have hP := visits_mem C St (fun _ : ℕ => False) (fun g => g ∈ U) hUcl
        (FormulaBound.pairInput e) I (qf e) hq _ hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP, Finset.mem_univ _⟩, hlt⟩
    obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hD0
    have hI0 : IsIndep G (∅ : Finset (Fin n)) := fun a ha => absurd ha (Finset.notMem_empty a)
    have hlab : RectLabelling
        (G.edgeFinset.filter fun e => ∃ j ∈ R, ∃ u v : Fin n, e = s(u, v) ∧
          gateVal n C j (PEqualNP.EdgeOwnership.pairInput u v) = true)
        (IsIndep G)
        (labAt C _ hLlt)
        (fun e I => cellAt _ ⟨_, hmemL e0 he0 ∅ hI0⟩
          (route n C St (fun _ : ℕ => False) (qf e) (FormulaBound.pairInput e) I)) := by
      unfold RectLabelling
      exact ⟨fun e he => SimpleGraph.not_isDiag_of_mem_edgeSet G (hDE e he),
        fun e he => testCol_isIndep htri hsq _ hDE he,
        isIndep_singleton,
        fun e he I hI => by
          have hq := (hqf e he).1
          obtain ⟨hlt, h1, h2⟩ := route_leaf C ao St (fun _ : ℕ => False)
            (FormulaBound.pairInput e) I (hUlen _ hq) (hinv e he I hI)
          have hval : labAt C _ hLlt (cellAt _ ⟨_, hmemL e0 he0 ∅ hI0⟩
              (route n C St (fun _ : ℕ => False) (qf e) (FormulaBound.pairInput e) I))
              = ⟨_, hlt⟩ := by
            apply Fin.ext
            show opnd C (cellAt _ _ _).1.1 (cellAt _ _ _).1.2 = _
            rw [cellAt_val (hmemL e he I hI)]
          rw [hval]
          exact ⟨mem_pairInput.mp h1, h2⟩,
        fun e he e' he' I I' hI hI' hc => by
          have h1 := congrArg Subtype.val hc
          rw [cellAt_val (hmemL e he I hI), cellAt_val (hmemL e' he' I' hI')] at h1
          have h2 := route_rect_one C ao St (fun _ : ℕ => False) (fun g => g ∈ U) hUlen hUcl hT'
            (FormulaBound.pairInput e) I (FormulaBound.pairInput e') I'
            (hqf e he).1 (hqf e' he').1 (hqf e he).2.1 (hqf e' he').2.1
            (hinv e he I hI) (hinv e' he' I' hI') h1
          apply Subtype.ext
          rw [cellAt_val (hmemL e he I' hI'), cellAt_val (hmemL e he I hI)]
          exact h2⟩
    obtain ⟨S, hS, hcard⟩ := count_rectangles hlab
    rw [Fintype.card_coe] at hcard

    have hLcard : ((U ×ˢ (Finset.univ : Finset (Fin 2))).filter
        fun x : ℕ × Fin 2 => opnd C x.1 x.2 < n).card ≤ U.card + R.card := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := U ×ˢ (Finset.univ : Finset (Fin 2))) (fun x : ℕ × Fin 2 => opnd C x.1 x.2 < n)
      have htot : (U ×ˢ (Finset.univ : Finset (Fin 2))).card = U.card * 2 := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]

      have hread : ∀ g ∈ U \ R, ∃ x : ℕ × Fin 2,
          x ∈ ((U ×ˢ (Finset.univ : Finset (Fin 2))).filter
            fun x : ℕ × Fin 2 => ¬ opnd C x.1 x.2 < n) ∧ opnd C x.1 x.2 = n + g := by
        intro g hg
        obtain ⟨hgU, hgR⟩ := Finset.mem_sdiff.mp hg
        obtain ⟨j, hj, hgj⟩ := hUR g hgU
        have hne : n + g ≠ n + j := by
          intro h
          have : g = j := by omega
          exact hgR (this ▸ hj)
        obtain ⟨p, hp, s, hps⟩ := mem_occ_parent C _ g hgj hne
        refine ⟨(p, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hUocc j hj p hp, Finset.mem_univ _⟩, ?_⟩, hps⟩
        show ¬ opnd C p s < n
        omega
      choose! f hf using hread
      have hA : ((U \ R).image f).card = (U \ R).card := by
        apply Finset.card_image_of_injOn
        intro g hg g' hg' hgg
        have h1 := (hf g hg).2
        have h2 := (hf g' hg').2
        rw [hgg] at h1
        omega
      have hsubU : (U \ R).image f ⊆
          ((U ×ˢ (Finset.univ : Finset (Fin 2))).filter
            fun x : ℕ × Fin 2 => ¬ opnd C x.1 x.2 < n) := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
        exact (hf g hg).1
      have hcu := Finset.card_le_card hsubU
      rw [hA] at hcu
      have hsd := Finset.card_le_card_sdiff_add_card (s := U) (t := R)
      omega
    refine ⟨S, ?_, by omega⟩
    intro j hj u v hadj huv
    have hmem : s(u, v) ∈ (G.edgeFinset.filter fun e => ∃ j ∈ R, ∃ u v : Fin n, e = s(u, v) ∧
        gateVal n C j (PEqualNP.EdgeOwnership.pairInput u v) = true) :=
      Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr hadj),
        j, hj, u, v, rfl, huv⟩
    obtain ⟨w, hw, hwe⟩ := hS _ hmem
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr hw

theorem readers_two (C : Circuit) (ao : IsAO2 n C) {g p p' : ℕ} {s s' : Fin 2}
    (hp : p < C.gates.length) (hp' : p' < C.gates.length) (h1 : opnd C p s = n + g)
    (h2 : opnd C p' s' = n + g) (hne : p ≠ p') : 2 ≤ (readers n C g).card := by
  have hm : ∀ q : ℕ, ∀ t : Fin 2, q < C.gates.length → opnd C q t = n + g →
      q ∈ readers n C g := by
    intro q t hq hqt
    unfold readers
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, ?_⟩
    rw [inputs_eq_opnd C ao hq, ← hqt]
    rcases fin_two_cases t with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have hsub : ({p, p'} : Finset ℕ) ⊆ readers n C g := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hm _ s hp h1
    · rw [Finset.mem_singleton.mp hx]
      exact hm p' s' hp' h2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc
  exact hc

theorem coreCover_of_twiceRead (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (side : Fin n → Bool) (T T' : Finset (Fin n))
    (bip : ∀ a b, G.Adj a b → side a ≠ side b) (sq : NoFourCycle G) (ao : IsAO2 n C)
    (hRd : ∀ j ∈ (maximalCores G C).biUnion (coneSet n C), 2 ≤ (readers n C j).card →
      BelowF G C j)
    (minT : IsMinCover G T)
    (rest : IsMinCover (G.deleteEdges
      (((maximalCores G C).biUnion (gammaE G C) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))) T') :
    ((maximalCores G C).biUnion (gammaE G C)).card + T.card ≤
      ((maximalCores G C).biUnion (coneSet n C)).card + (maximalCores G C).card + T'.card := by
  have hR : ∀ j ∈ maximalCores G C, j < C.gates.length ∧ IsCore G C j := by
    intro j hj
    simp only [maximalCores, gatesWhere, Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨hj.1, hj.2.1⟩
  have hUocc : ∀ j ∈ maximalCores G C, ∀ g ∈ occ n C (n + j),
      g ∈ (maximalCores G C).biUnion (coneSet n C) := by
    intro j hj g hg
    have hjl := (hR j hj).1
    have hgle := mem_occ_le C _ g hg
    refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
    simp only [coneSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    rcases occ_subset_cone C ao j hjl g hg with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h⟩
  have hUR : ∀ g ∈ (maximalCores G C).biUnion (coneSet n C),
      ∃ j ∈ maximalCores G C, g ∈ occ n C (n + j) := by
    intro g hg
    obtain ⟨j, hj, hgj⟩ := Finset.mem_biUnion.mp hg
    have hjl := (hR j hj).1
    simp only [coneSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hgj
    refine ⟨j, hj, ?_⟩
    rcases hgj with rfl | ⟨_, h⟩
    · exact self_mem_occ C ao hjl
    · exact cone_subset_occ C ao j hjl g h
  have hUl : ∀ g, g ∈ (maximalCores G C).biUnion (coneSet n C) → g < C.gates.length := by
    intro g hg
    obtain ⟨j, hj, hgj⟩ := hUR g hg
    have := mem_occ_le C _ g hgj
    have := (hR j hj).1
    omega
  obtain ⟨S, hS, hcard⟩ := routed_count_one G C side bip sq ao (maximalCores G C)
    ((maximalCores G C).biUnion (coneSet n C)) (fun g => BelowF G C g)
    (fun j hj => (hR j hj).1) (fun j hj => (hR j hj).2.2.1.1) (fun _ h => h) hUocc hUR
    (fun g p p' s s' hp hp' hg hns h1 h2 => by
      by_contra hne
      exact hns (hRd g hg (readers_two C ao (hUl p hp) (hUl p' hp') h1 h2 hne)))
  have hDsub : (maximalCores G C).biUnion (gammaE G C) ⊆
      G.edgeFinset.filter fun e => ∃ j ∈ maximalCores G C, ∃ u v : Fin n, e = s(u, v) ∧
        gateVal n C j (PEqualNP.EdgeOwnership.pairInput u v) = true := by
    intro e he
    obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp he
    unfold gammaE at hej
    obtain ⟨heE, u, v, huv, hval⟩ := Finset.mem_filter.mp hej
    exact Finset.mem_filter.mpr ⟨heE, j, hj, u, v, huv, hval⟩
  have hDcard := Finset.card_le_card hDsub
  have hcover : G.IsVertexCover ((S ∪ T' : Finset (Fin n)) : Set (Fin n)) := by
    intro a b hab
    by_cases hD : s(a, b) ∈ (maximalCores G C).biUnion (gammaE G C)
    · obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp hD
      unfold gammaE at hej
      obtain ⟨_, u, v, huv, hval⟩ := Finset.mem_filter.mp hej
      have hadj : G.Adj u v := by
        have h1 : s(u, v) ∈ G.edgeSet := by
          rw [← huv]
          exact (SimpleGraph.mem_edgeSet G).mpr hab
        exact (SimpleGraph.mem_edgeSet G).mp h1
      have hmem : ∀ w : Fin n, w ∈ S → w ∈ s(u, v) → a ∈ S ∪ T' ∨ b ∈ S ∪ T' := by
        intro w hw hwe
        rw [← huv] at hwe
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact Or.inl (Finset.mem_union_left _ hw)
        · exact Or.inr (Finset.mem_union_left _ hw)
      rcases hS j hj u v hadj hval with h | h
      · rcases hmem u h (Sym2.mem_mk_left u v) with h' | h'
        · exact Or.inl (Finset.mem_coe.mpr h')
        · exact Or.inr (Finset.mem_coe.mpr h')
      · rcases hmem v h (Sym2.mem_mk_right u v) with h' | h'
        · exact Or.inl (Finset.mem_coe.mpr h')
        · exact Or.inr (Finset.mem_coe.mpr h')
    · have hadj : (G.deleteEdges
          (((maximalCores G C).biUnion (gammaE G C) : Finset (Sym2 (Fin n))) :
            Set (Sym2 (Fin n)))).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hab, fun h => hD (Finset.mem_coe.mp h)⟩
      rcases rest.1 hadj with h | h
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp h)))
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp h)))
  have hT := minT.2 _ hcover
  have hun := Finset.card_union_le S T'
  omega

end FormulaBound

end

end

end PEqualNP.Outside.L_meta_115561

theorem PEqualNP.Outside.L_meta_115561 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : PEqualNP.CircuitLowerBounds.Circuit) (s : Fin n → Bool) (T T' : Finset (Fin n)), (∀ u v : Fin n, G.Adj u v → s u ≠ s v) → PEqualNP.TopForm.NoFourCycle G → PEqualNP.TopForm.IsAO2 n C → PEqualNP.MetaComplexity.circuitFun n C = PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ → PEqualNP.Core.IsLiftFixedPoint G C → (∀ j ∈ (PEqualNP.Core.maximalCores G C).biUnion (PEqualNP.Core.coneSet n C), 2 ≤ (PEqualNP.TopForm.readers n C j).card → PEqualNP.TopForm.BelowF G C j) → PEqualNP.MetaComplexity.NestedCover.IsMinCover G T → PEqualNP.MetaComplexity.NestedCover.IsMinCover (G.deleteEdges (((PEqualNP.Core.maximalCores G C).biUnion (PEqualNP.TopForm.gammaE G C) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))) T' → ((PEqualNP.Core.maximalCores G C).biUnion (PEqualNP.TopForm.gammaE G C)).card + T.card ≤ ((PEqualNP.Core.maximalCores G C).biUnion (PEqualNP.Core.coneSet n C)).card + (PEqualNP.Core.maximalCores G C).card + T'.card := by
  intro n G _ C s T T' hbip hsq hao _ _ hR hT hT'
  exact PEqualNP.Outside.L_meta_115561.FormulaBound.coreCover_of_twiceRead G C s T T' hbip hsq hao hR hT hT'
