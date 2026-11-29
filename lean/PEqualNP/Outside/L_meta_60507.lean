import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60507.Q
open scoped Classical
open GraphInversionSeeds GraphSampleDistance

abbrev Word (n : ℕ) := Finset (Fin n)
def lowSet (C : Word n) := Finset.univ.filter (fun x : Word n => Disjoint x C)
noncomputable def overlap (C : Word n) (w : Word n → Nat) := (lowSet C).sum (fun x => min (w x) (w (x∪C)))
noncomputable def fullGap (w : Word n → Nat) (f g : Word n → Bool) :=
  (Finset.univ.filter (fun x => f x≠g x)).sum w
def valid (D : Nat) (w : Word n → Nat) :=
  ∀ lost : Word n → Nat, (∑x,lost x)<D → keeps (Finset.univ.filter (fun x => lost x<w x)) (∅ : Finset (Edge n)) (id : Fin n → Fin n)

theorem partId : GraphPriceCalibration.classes (∅ : Finset (Edge n)) (id : Fin n → Fin n) := by
  intro V; simp

theorem blockId (j : Fin n) : Finset.univ.filter (fun i : Fin n => id i = j) = {j} := by
  ext i; simp

theorem fullCriterion (w : Word n → Nat) (D : Nat) :
    valid D w ↔ (∀ j : Fin n, D≤overlap {j} w) ∧
    (∀ f∈target (∅ : Finset (Edge n)),∀g∈target (∅ : Finset (Edge n)),f≠g → D≤fullGap w (asWord f) (asWord g)) ∧
    ∀ f∈target (∅ : Finset (Edge n)),∀g∈raw (∅ : Finset (Edge n)),D≤fullGap w (asWord f) (asWord g) := by
  classical
  cases D with
  | zero => simp [valid]
  | succ d =>
    let A := Finset.univ.filter (fun x => 0<w x)
    have mem (x) : x∈A ↔ 0<w x := by simp [A]
    let gap (f g : F n) := (A.filter (fun x => asWord f x≠asWord g x)).sum w
    have h := GraphSampleDistance.criterion n n ∅ id Function.surjective_id (by simp) partId A w d
      (fun x hx => (mem x).mp hx)
    change (∀ lost : Word n → Nat, A.sum lost≤d → keeps (A.filter (fun x => lost x<w x)) ∅ id) ↔
      (∀ j,d<(A.filter (fun x => Disjoint x (Finset.univ.filter (fun i : Fin n => id i = j)) ∧
          x∪(Finset.univ.filter (fun i : Fin n => id i = j))∈A)).sum
        (fun x => min (w x) (w (x∪(Finset.univ.filter (fun i : Fin n => id i = j)))))) ∧
      (∀f∈target ∅,∀g∈target ∅,f≠g → d<gap f g) ∧ ∀f∈target ∅,∀g∈raw ∅,d<gap f g at h
    simp only [blockId] at h
    have geq (f g) : gap f g=fullGap w (asWord f) (asWord g) := by
      simp only [gap,fullGap,A,Finset.sum_filter]
      apply Finset.sum_congr rfl;intro x _
      by_cases hx : 0<w x
      · simp [hx]
      · have z : w x=0 := by omega
        simp [z]
    have oeq (j : Fin n) : (A.filter (fun x => Disjoint x {j} ∧ x∪{j}∈A)).sum
        (fun x => min (w x) (w (x∪{j}))) = overlap {j} w := by
      simp only [mem,A,overlap,lowSet,Finset.sum_filter]
      apply Finset.sum_congr rfl;intro x _
      have u : x ∪ {j} = insert j x := by ext a; simp [or_comm]
      rw [u]
      by_cases hj : j ∈ x <;> by_cases hx : 0 < w x <;> by_cases hy : 0 < w (insert j x) <;>
        simp_all <;> omega
    simp only [oeq,geq] at h
    apply Iff.trans _ h
    constructor
    · intro good lost cost
      let cut (x : Word n) := if x∈A then lost x else 0
      have bill : (∑x,cut x)=A.sum lost := by
        simp only [cut,←Finset.sum_filter]
        congr 1;ext x;simp
      have same : Finset.univ.filter (fun x => cut x<w x) = A.filter (fun x => lost x<w x) := by
        ext x;by_cases hx : x∈A
        · simp [cut,hx]
        · have z : w x=0 := by have := (mem x).not.mp hx;omega
          simp [cut,hx,z]
      rw [←same];exact good cut (by omega)
    · intro good lost cost
      have bill : A.sum lost≤∑x,lost x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have same : A.filter (fun x => lost x<w x)=Finset.univ.filter (fun x => lost x<w x) := by
        ext x;simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem];omega
      rw [←same];exact good lost (by omega)

open scoped Classical
open GraphInversionSeeds GraphSampleDistance

def tog (t : Fin n) (x : Word n) : Word n := if t ∈ x then x.erase t else insert t x

theorem mem_tog (t a : Fin n) (x : Word n) : a ∈ tog t x ↔ (a ∈ x ↔ a ≠ t) := by
  unfold tog; by_cases h : t ∈ x <;> by_cases e : a = t <;> simp_all

theorem tog_tog (t : Fin n) (x : Word n) : tog t (tog t x) = x := by
  ext a; simp only [mem_tog]; tauto

theorem tog_comm (t i : Fin n) (x : Word n) : tog t (tog i x) = tog i (tog t x) := by
  ext a; simp only [mem_tog]; tauto

theorem tog_self (t : Fin n) (x : Word n) : t ∈ tog t x ↔ t ∉ x := by
  simp [mem_tog]

theorem tog_ne {t a : Fin n} (h : a ≠ t) (x : Word n) : a ∈ tog t x ↔ a ∈ x := by
  simp [mem_tog, h]

theorem tog_ins {t : Fin n} {x : Word n} (h : t ∉ x) : tog t x = insert t x := by
  simp [tog, h]

theorem pairSum (t : Fin n) (U : Finset (Word n)) (cl : ∀ x, x ∈ U ↔ tog t x ∈ U) (g : Word n → ℕ) :
    U.sum g = (U.filter (fun x => t ∉ x)).sum (fun x => g x + g (tog t x)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not U (fun x => t ∉ x) g]
  congr 1
  apply Finset.sum_nbij' (tog t) (tog t)
  · intro x hx
    simp only [Finset.mem_filter, not_not] at hx ⊢
    exact ⟨(cl x).mp hx.1, by rw [tog_self]; exact not_not.mpr hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, not_not] at hx ⊢
    exact ⟨(cl x).mp hx.1, (tog_self t x).mpr hx.2⟩
  · intro x _; exact tog_tog t x
  · intro x _; exact tog_tog t x
  · intro x _; rw [tog_tog]

section pairs
variable (b : Fin n) (s : ℕ) (w : Word n → ℕ)

noncomputable def M (x : Word n) := min (w x) (w (tog b x))
noncomputable def S := (Finset.univ.filter (fun x : Word n => b ∉ x)).sum (M b w)

variable {b s w}

theorem overlapB : overlap {b} w = S b w := by
  unfold overlap lowSet S M
  apply Finset.sum_congr (by ext x; simp)
  intro x hx
  have hb : b ∉ x := by simpa using hx
  rw [tog_ins hb]; congr 2; ext a; simp [or_comm]

theorem twiceM (hw : ∀ x, w x + w (tog b x) = s) (x : Word n) : 2 * M b w x ≤ s := by
  have := hw x; unfold M; omega

theorem gapOne (_hw : ∀ x, w x + w (tog b x) = s) (Q : Word n → Prop) (cov : ∀ x, Q x ∨ Q (tog b x)) :
    S b w ≤ (Finset.univ.filter Q).sum w := by
  rw [Finset.sum_filter, pairSum b Finset.univ (by simp)]
  apply Finset.sum_le_sum; intro x _
  unfold M
  rcases cov x with q | q
  · have : min (w x) (w (tog b x)) ≤ w x := min_le_left _ _
    by_cases q' : Q (tog b x) <;> simp [q, q'] <;> omega
  · have : min (w x) (w (tog b x)) ≤ w (tog b x) := min_le_right _ _
    by_cases q' : Q x <;> simp [q, q'] <;> omega

theorem gapClosed (hw : ∀ x, w x + w (tog b x) = s) (Q : Word n → Prop)
    (cl : ∀ x, Q x ↔ Q (tog b x)) (t : Fin n) (tb : t ≠ b) (flip : ∀ x, Q x ↔ ¬ Q (tog t x)) :
    S b w ≤ (Finset.univ.filter Q).sum w := by
  let V := Finset.univ.filter (fun x : Word n => b ∉ x)
  have clV : ∀ x, x ∈ V ↔ tog t x ∈ V := by intro x; simp [V, tog_ne tb.symm]
  have lhs : (Finset.univ.filter Q).sum w = (V.filter (fun x => t ∉ x)).sum (fun _ => s) := by
    rw [Finset.sum_filter, pairSum b Finset.univ (by simp)]
    have step : ∀ x ∈ Finset.univ.filter (fun x : Word n => b ∉ x),
        ((if Q x then w x else 0) + if Q (tog b x) then w (tog b x) else 0) = if Q x then s else 0 := by
      intro x _; have := hw x; by_cases q : Q x <;> simp [q, ← cl x] <;> omega
    rw [Finset.sum_congr rfl step]
    change V.sum (fun x => if Q x then s else 0) = _
    rw [pairSum t V clV]
    apply Finset.sum_congr rfl; intro x _
    by_cases q : Q x
    · have q' : ¬ Q (tog t x) := (flip x).mp q
      simp only [q, q', ite_true, ite_false, add_zero]
    · have q' : Q (tog t x) := by by_contra h; exact q ((flip x).mpr h)
      simp only [q, q', ite_true, ite_false, zero_add]
  rw [lhs]
  unfold S; change V.sum (M b w) ≤ _
  rw [pairSum t V clV]
  apply Finset.sum_le_sum; intro x _
  have h1 := twiceM hw x; have h2 := twiceM hw (tog t x); omega

theorem overlapOther (hw : ∀ x, w x + w (tog b x) = s) (i : Fin n) (ib : i ≠ b) :
    S b w ≤ overlap {i} w := by
  let U := Finset.univ.filter (fun x : Word n => i ∉ x)
  let V := Finset.univ.filter (fun x : Word n => b ∉ x)
  have ov : overlap {i} w = U.sum (fun x => min (w x) (w (tog i x))) := by
    unfold overlap lowSet
    apply Finset.sum_congr (by ext x; simp [U])
    intro x hx
    have hi : i ∉ x := by simpa [U] using hx
    rw [tog_ins hi]; congr 2; ext a; simp [or_comm]
  have clU : ∀ x, x ∈ U ↔ tog b x ∈ U := by intro x; simp [U, tog_ne ib]
  have clV : ∀ x, x ∈ V ↔ tog i x ∈ V := by intro x; simp [V, tog_ne ib.symm]
  rw [ov, pairSum b U clU]
  unfold S; change V.sum (M b w) ≤ _
  rw [pairSum i V clV]
  have same : V.filter (fun x => i ∉ x) = U.filter (fun x => b ∉ x) := by
    ext x; simp [U, V, and_comm]
  rw [same]
  apply Finset.sum_le_sum; intro x _
  unfold M
  have e1 := hw x; have e2 := hw (tog i x)
  rw [tog_comm i b x]
  omega

end pairs
open scoped Classical
open GraphInversionSeeds GraphSampleDistance
section gaps
variable {b : Fin n} {s : ℕ} {w : Word n → ℕ}

theorem gapNotMem (hw : ∀ x, w x + w (tog b x) = s) (i : Fin n) :
    S b w ≤ (Finset.univ.filter (fun x : Word n => i ∉ x)).sum w := by
  by_cases ib : i = b
  · subst ib
    have cov : ∀ x : Word n, (i ∉ x) ∨ (i ∉ tog i x) := fun x => by rw [tog_self]; tauto
    convert gapOne hw _ cov using 2 <;> (ext; simp)
  · have cl : ∀ x : Word n, (i ∉ x) ↔ (i ∉ tog b x) := fun x => by rw [tog_ne ib]
    have fl : ∀ x : Word n, (i ∉ x) ↔ ¬ (i ∉ tog i x) := fun x => by rw [tog_self]; tauto
    convert gapClosed hw _ cl i ib fl using 2 <;> (ext; simp)

theorem gapMem (hw : ∀ x, w x + w (tog b x) = s) (i : Fin n) :
    S b w ≤ (Finset.univ.filter (fun x : Word n => i ∈ x)).sum w := by
  by_cases ib : i = b
  · subst ib
    have cov : ∀ x : Word n, (i ∈ x) ∨ (i ∈ tog i x) := fun x => by rw [tog_self]; tauto
    convert gapOne hw _ cov using 2 <;> (ext; simp)
  · have cl : ∀ x : Word n, (i ∈ x) ↔ (i ∈ tog b x) := fun x => by rw [tog_ne ib]
    have fl : ∀ x : Word n, (i ∈ x) ↔ ¬ (i ∈ tog i x) := fun x => by rw [tog_self]; tauto
    convert gapClosed hw _ cl i ib fl using 2 <;> (ext; simp)

theorem gapDiff (hw : ∀ x, w x + w (tog b x) = s) (i j : Fin n) (ij : i ≠ j) :
    S b w ≤ (Finset.univ.filter (fun x : Word n => (i ∈ x ↔ j ∉ x))).sum w := by
  by_cases ib : i = b
  · subst ib
    have cov : ∀ x : Word n, (i ∈ x ↔ j ∉ x) ∨ (i ∈ tog i x ↔ j ∉ tog i x) := fun x => by
      rw [tog_self, tog_ne (Ne.symm ij)]; tauto
    convert gapOne hw _ cov using 2 <;> (ext; simp)
  · by_cases jb : j = b
    · subst jb
      have cov : ∀ x : Word n, (i ∈ x ↔ j ∉ x) ∨ (i ∈ tog j x ↔ j ∉ tog j x) := fun x => by
        rw [tog_self, tog_ne ij]; tauto
      convert gapOne hw _ cov using 2 <;> (ext; simp)
    · have cl : ∀ x : Word n, (i ∈ x ↔ j ∉ x) ↔ (i ∈ tog b x ↔ j ∉ tog b x) := fun x => by
        rw [tog_ne ib, tog_ne jb]
      have fl : ∀ x : Word n, (i ∈ x ↔ j ∉ x) ↔ ¬ (i ∈ tog i x ↔ j ∉ tog i x) := fun x => by
        rw [tog_self, tog_ne (Ne.symm ij)]; tauto
      convert gapClosed hw _ cl i ib fl using 2 <;> (ext; simp)

theorem gapSame (hw : ∀ x, w x + w (tog b x) = s) (i j : Fin n) :
    S b w ≤ (Finset.univ.filter (fun x : Word n => (i ∈ x ↔ j ∈ x))).sum w := by
  by_cases ij : i = j
  · subst ij
    have cov : ∀ x : Word n, (i ∈ x ↔ i ∈ x) ∨ (i ∈ tog b x ↔ i ∈ tog b x) := fun x => Or.inl Iff.rfl
    convert gapOne hw _ cov using 2 <;> (ext; simp)
  by_cases ib : i = b
  · subst ib
    have cov : ∀ x : Word n, (i ∈ x ↔ j ∈ x) ∨ (i ∈ tog i x ↔ j ∈ tog i x) := fun x => by
      rw [tog_self, tog_ne (Ne.symm ij)]; tauto
    convert gapOne hw _ cov using 2 <;> (ext; simp)
  · by_cases jb : j = b
    · subst jb
      have cov : ∀ x : Word n, (i ∈ x ↔ j ∈ x) ∨ (i ∈ tog j x ↔ j ∈ tog j x) := fun x => by
        rw [tog_self, tog_ne ij]; tauto
      convert gapOne hw _ cov using 2 <;> (ext; simp)
    · have cl : ∀ x : Word n, (i ∈ x ↔ j ∈ x) ↔ (i ∈ tog b x ↔ j ∈ tog b x) := fun x => by
        rw [tog_ne ib, tog_ne jb]
      have fl : ∀ x : Word n, (i ∈ x ↔ j ∈ x) ↔ ¬ (i ∈ tog i x ↔ j ∈ tog i x) := fun x => by
        rw [tog_self, tog_ne (Ne.symm ij)]; tauto
      convert gapClosed hw _ cl i ib fl using 2 <;> (ext; simp)

theorem gapEq (w : Word n → ℕ) (f g : Word n → Bool) (Q : Word n → Prop) (h : ∀ x, f x ≠ g x ↔ Q x) :
    fullGap w f g = (Finset.univ.filter Q).sum w := by
  unfold fullGap; congr 1; ext x; simp [h x]

theorem validIff (hw : ∀ x, w x + w (tog b x) = s) (D : ℕ) : valid D w ↔ D ≤ S b w := by
  rw [fullCriterion]
  constructor
  · rintro ⟨ov, -, -⟩; have := ov b; rwa [overlapB] at this
  · intro hD
    refine ⟨?_, ?_, ?_⟩
    · intro j; by_cases jb : j = b
      · subst jb; rw [overlapB]; exact hD
      · exact hD.trans (overlapOther hw j jb)
    · intro f hf g hg ne
      simp only [target, Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_univ,
        true_and] at hf hg
      obtain ⟨i, rfl⟩ := hf; obtain ⟨j, rfl⟩ := hg
      have ij : i ≠ j := fun h => ne (h ▸ rfl)
      refine hD.trans ((gapDiff hw i j ij).trans (le_of_eq ?_))
      unfold fullGap; congr 1; ext x; by_cases a : i ∈ x <;> by_cases c : j ∈ x <;> simp [asWord, a, c]
    · intro f hf g hg
      simp only [target, Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_univ,
        true_and] at hf
      obtain ⟨i, rfl⟩ := hf
      simp only [raw, Finset.image_empty, Finset.union_empty, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hg
      rcases hg with (rfl | rfl) | ⟨j, rfl⟩
      · refine hD.trans ((gapNotMem hw i).trans (le_of_eq ?_))
        unfold fullGap; congr 1; ext x; by_cases a : i ∈ x <;> simp [asWord, a]
      · refine hD.trans ((gapMem hw i).trans (le_of_eq ?_))
        unfold fullGap; congr 1; ext x; by_cases a : i ∈ x <;> simp [asWord, a]
      · refine hD.trans ((gapSame hw i j).trans (le_of_eq ?_))
        unfold fullGap; congr 1; ext x; by_cases a : i ∈ x <;> by_cases c : j ∈ x <;> simp [asWord, a, c]

end gaps
open scoped Classical
section cols
variable {n P K : ℕ} (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})

def lo (j : Fin P) : Word n := (row j).val
def blk (c : Finset (Fin P)) : Finset (Word n) :=
  c.image (lo b row) ∪ (Finset.univ \ c).image (fun j => insert b (lo b row j))

theorem lo_nb (j : Fin P) : b ∉ lo b row j := (row j).2
theorem lo_inj : Function.Injective (lo b row) := fun i j h => row.injective (Subtype.ext h)

theorem mem_blk_lo (c : Finset (Fin P)) (j : Fin P) : lo b row j ∈ blk b row c ↔ j ∈ c := by
  unfold blk; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, hi, e⟩ | ⟨i, _, e⟩)
    · rwa [← lo_inj b row e]
    · exact absurd (e ▸ Finset.mem_insert_self b _) (lo_nb b row j)
  · intro h; exact Or.inl ⟨j, h, rfl⟩

theorem mem_blk_hi (c : Finset (Fin P)) (j : Fin P) : insert b (lo b row j) ∈ blk b row c ↔ j ∉ c := by
  unfold blk; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, _, e⟩ | ⟨i, hi, e⟩)
    · exact absurd (e ▸ Finset.mem_insert_self b _) (lo_nb b row i)
    · have : lo b row i = lo b row j := by
        have h1 := congrArg (fun y => y.erase b) e
        simpa [Finset.erase_insert (lo_nb b row i), Finset.erase_insert (lo_nb b row j)] using h1
      rwa [← lo_inj b row this]
  · intro h; exact Or.inr ⟨j, h, rfl⟩

variable (C : Fin K → Finset (Fin P)) (H : Finset (Fin K))

noncomputable def wt (x : Word n) : ℕ := (Finset.univ.filter (fun i => i ∉ H ∧ x ∈ blk b row (C i))).card
noncomputable def cin (j : Fin P) : ℕ := (Finset.univ.filter (fun i => i ∉ H ∧ j ∈ C i)).card
noncomputable def cout (j : Fin P) : ℕ := (Finset.univ.filter (fun i => i ∉ H ∧ j ∉ C i)).card

theorem split_card (j : Fin P) : cin C H j + cout C H j = (Finset.univ.filter (fun i : Fin K => i ∉ H)).card := by
  unfold cin cout
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun i : Fin K => i ∉ H))
    (fun i => j ∈ C i)]
  simp only [Finset.filter_filter]

theorem wt_lo (j : Fin P) : wt b row C H (lo b row j) = cin C H j := by
  unfold wt cin; congr 1; ext i; simp [mem_blk_lo]

theorem wt_hi (j : Fin P) : wt b row C H (insert b (lo b row j)) = cout C H j := by
  unfold wt cout; congr 1; ext i; simp [mem_blk_hi]

theorem pairW (x : Word n) :
    wt b row C H x + wt b row C H (tog b x) = (Finset.univ.filter (fun i : Fin K => i ∉ H)).card := by
  by_cases hb : b ∉ x
  · obtain ⟨j, hj⟩ : ∃ j, lo b row j = x := ⟨row.symm ⟨x, hb⟩, by simp [lo]⟩
    subst hj; rw [tog_ins (lo_nb b row j), wt_lo, wt_hi]; exact split_card C H j
  · have hb' : b ∉ tog b x := by rw [tog_self]; simpa using hb
    obtain ⟨j, hj⟩ : ∃ j, lo b row j = tog b x := ⟨row.symm ⟨_, hb'⟩, by simp [lo]⟩
    have e : x = tog b (lo b row j) := by rw [hj, tog_tog]
    rw [e, tog_tog, tog_ins (lo_nb b row j), wt_lo, wt_hi, add_comm]; exact split_card C H j

theorem S_cols : S b (wt b row C H) = ∑ j : Fin P, min (cin C H j) (cout C H j) := by
  unfold S M
  refine Finset.sum_bij' (fun x hx => row.symm ⟨x, by simpa using hx⟩) (fun j _ => lo b row j)
    ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_univ _
  · intro j _; simpa using lo_nb b row j
  · intro x hx; simp [lo]
  · intro j _; simp [lo]
  · intro x hx
    have hb : b ∉ x := by simpa using hx
    have e : lo b row (row.symm ⟨x, hb⟩) = x := by simp [lo]
    conv_lhs => rw [← e]
    rw [tog_ins (lo_nb b row _), wt_lo, wt_hi]

end cols

theorem colValue {k K : ℕ} (hk : 2 ≤ k) (hK : K = 2 * k + 1) (X H : Finset (Fin K)) (hX : X.card = k) (hH : H.card = 2) :
    min (Finset.univ.filter (fun i => i ∉ H ∧ i ∈ X)).card (Finset.univ.filter (fun i => i ∉ H ∧ i ∉ X)).card
      + (if H ⊆ X then 1 else 0) = k - 1 := by
  have e1 : (Finset.univ.filter (fun i => i ∉ H ∧ i ∈ X)) = X \ H := by ext i; simp [and_comm]
  have e2 : (Finset.univ.filter (fun i => i ∉ H ∧ i ∉ X)) = Finset.univ \ (X ∪ H) := by ext i; simp [and_comm]
  rw [e1, e2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have u := Finset.card_union_add_card_inter X H
  have d : (X \ H).card = X.card - (X ∩ H).card := by
    have := Finset.card_sdiff_add_card_inter X H; omega
  have t2 : (X ∩ H).card ≤ 2 := hH ▸ Finset.card_le_card Finset.inter_subset_right
  have sub : H ⊆ X ↔ (X ∩ H).card = 2 := by
    constructor
    · intro h; rw [Finset.inter_eq_right.mpr h, hH]
    · intro h
      have e : X ∩ H = H := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : X ∩ H ⊆ H) (by rw [hH, h])
      rw [← e]; exact Finset.inter_subset_left
  have ucard : (X ∪ H).card ≤ K := by
    have := Finset.card_le_univ (X ∪ H); rwa [Fintype.card_fin] at this
  rw [d]
  by_cases h : H ⊆ X
  · have := sub.mp h; simp only [h, ite_true]; omega
  · have := mt sub.mpr h; simp only [h, ite_false]; omega
open scoped Classical

theorem sumIdentity {k K P : ℕ} (hk : 2 ≤ k) (hK : K = 2 * k + 1) (T : Finset (Fin P)) (z : Fin P)
    (F : Fin P → Finset (Fin K)) (B H : Finset (Fin K)) (hzT : z ∈ T) (hFz : F z = ∅)
    (hcard : ∀ j ∈ T, j ≠ z → (F j).card = k) (hout : ∀ j ∉ T, F j = ∅) (hB : B.card = k) (hH : H.card = 2) :
    let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => if j = z then i ∈ B else i ∈ F j)
    (∑ j : Fin P, min (cin C H j) (cout C H j)) + (T.filter (fun j => j ≠ z ∧ H ⊆ F j)).card
      + (if H ⊆ B then 1 else 0) = (k - 1) * T.card := by
  intro C
  let X := fun j : Fin P => if j = z then B else F j
  have memC : ∀ i j, j ∈ C i ↔ i ∈ X j := by
    intro i j; by_cases h : j = z <;> simp [C, X, h]
  have cinX : ∀ j, cin C H j = (Finset.univ.filter (fun i => i ∉ H ∧ i ∈ X j)).card := by
    intro j; unfold cin; congr 1; ext i; simp [memC]
  have coutX : ∀ j, cout C H j = (Finset.univ.filter (fun i => i ∉ H ∧ i ∉ X j)).card := by
    intro j; unfold cout; congr 1; ext i; simp [memC]
  have outside : ∀ j ∉ T, min (cin C H j) (cout C H j) = 0 := by
    intro j hj
    have jz : j ≠ z := fun e => hj (e ▸ hzT)
    have : X j = ∅ := by simp [X, jz, hout j hj]
    rw [cinX, this]; simp
  have inside : ∀ j ∈ T, min (cin C H j) (cout C H j) + (if H ⊆ X j then 1 else 0) = k - 1 := by
    intro j hj
    rw [cinX, coutX]
    apply colValue hk hK (X j) H _ hH
    by_cases h : j = z
    · simp [X, h, hB]
    · simp only [X, h, ite_false]; exact hcard j hj h
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => outside j hj)]
  have cnt : (T.filter (fun j => j ≠ z ∧ H ⊆ F j)).card + (if H ⊆ B then 1 else 0)
      = ∑ j ∈ T, (if H ⊆ X j then 1 else 0) := by
    rw [← Finset.add_sum_erase T _ hzT]
    simp only [X, ite_true]
    rw [add_comm]; congr 1
    rw [Finset.card_filter]
    rw [← Finset.sum_erase T (a := z) (by simp)]
    apply Finset.sum_congr rfl; intro j hj
    have jz : j ≠ z := Finset.ne_of_mem_erase hj
    simp [jz]
  rw [add_assoc, cnt, ← Finset.sum_add_distrib, Finset.sum_congr rfl inside, Finset.sum_const, smul_eq_mul,
    mul_comm]

theorem place {τ : Type} [DecidableEq τ] {K P : ℕ} (Ix : Finset τ) (col : τ → Finset (Fin K))
    (hP : Ix.card + 1 ≤ P) :
    ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)),
      T.card = Ix.card + 1 ∧ z ∈ T ∧ F z = ∅ ∧ (∀ j ∈ T, j ≠ z → ∃ t ∈ Ix, F j = col t) ∧
      (∀ j ∉ T, F j = ∅) ∧
      ∀ H : Finset (Fin K), (T.filter (fun j => j ≠ z ∧ H ⊆ F j)).card = (Ix.filter (fun t => H ⊆ col t)).card := by
  have P0 : 0 < P := by omega
  let z : Fin P := ⟨0, P0⟩
  have hc : Fintype.card Ix ≤ Fintype.card {j : Fin P // j ≠ z} := by
    simp only [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : Ix → Fin P := fun t => (emb t).val
  have finj : Function.Injective f := fun a b h => emb.injective (Subtype.ext h)
  have fz : ∀ t, f t ≠ z := fun t => (emb t).2
  let F : Fin P → Finset (Fin K) := fun j => if h : ∃ t, f t = j then col (Classical.choose h).val else ∅
  have Ff : ∀ t, F (f t) = col t.val := by
    intro t
    have h : ∃ s, f s = f t := ⟨t, rfl⟩
    simp only [F, dif_pos h]
    rw [finj (Classical.choose_spec h)]
  let T : Finset (Fin P) := insert z (Finset.univ.image f)
  have zT : z ∉ Finset.univ.image f := by simp [fz]
  refine ⟨T, z, F, ?_, Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem zT, Finset.card_image_of_injective _ finj, Finset.card_univ,
      Fintype.card_coe]
  · simp only [F]; rw [dif_neg]; rintro ⟨t, ht⟩; exact fz t ht
  · intro j hj jz
    rcases Finset.mem_insert.mp hj with e | hj'
    · exact absurd e jz
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj'; exact ⟨t.val, t.2, Ff t⟩
  · intro j hj
    simp only [F]; rw [dif_neg]; rintro ⟨t, rfl⟩; exact hj (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
  · intro H
    have e : T.filter (fun j => j ≠ z ∧ H ⊆ F j) = (Finset.univ.filter (fun t : Ix => H ⊆ col t.val)).image f := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, T, Finset.mem_insert]
      constructor
      · rintro ⟨e | ⟨t, rfl⟩, jz, hs⟩
        · exact absurd e jz
        · exact ⟨t, by rwa [Ff] at hs, rfl⟩
      · rintro ⟨t, hs, rfl⟩; exact ⟨Or.inr ⟨t, rfl⟩, fz t, by rwa [Ff]⟩
    rw [e, Finset.card_image_of_injective _ finj]
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ Ix))]
    congr 1; ext t; simp [and_comm]
open scoped Classical
section affine
variable {q : ℕ} [Fact q.Prime] [NeZero q]

def Aff (q : ℕ) [NeZero q] : Finset (ZMod q × ZMod q) := (Finset.univ.filter (fun a : ZMod q => a ≠ 0)) ×ˢ Finset.univ
def ap (p : ZMod q × ZMod q) (u : ZMod q) : ZMod q := p.1 * u + p.2

theorem mem_Aff (p : ZMod q × ZMod q) : p ∈ Aff q ↔ p.1 ≠ 0 := by simp [Aff]

theorem ap_inj {p : ZMod q × ZMod q} (hp : p.1 ≠ 0) : Function.Injective (ap p) := by
  intro u v h; simp only [ap, add_left_inj] at h; exact mul_left_cancel₀ hp h

theorem card_nonzero : (Finset.univ.filter (fun a : ZMod q => a ≠ 0)).card = q - 1 := by
  rw [Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

theorem card_Aff : (Aff q).card = (q - 1) * q := by
  rw [Aff, Finset.card_product, card_nonzero, Finset.card_univ, ZMod.card]

theorem oneSol (u x : ZMod q) : ((Aff q).filter (fun p => ap p u = x)).card = q - 1 := by
  rw [← card_nonzero (q := q)]
  have e : (Aff q).filter (fun p => ap p u = x) =
      (Finset.univ.filter (fun a : ZMod q => a ≠ 0)).image (fun a => (a, x - a * u)) := by
    refine Finset.ext (fun p => ?_)
    rw [Finset.mem_filter, mem_Aff, Finset.mem_image]
    simp only [ap, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, h⟩; exact ⟨p.1, ha, Prod.ext rfl (by simp only; rw [← h]; ring)⟩
    · rintro ⟨a', ha', rfl⟩; exact ⟨ha', by simp only; ring⟩
  rw [e, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]

theorem twoSol (u v x y : ZMod q) (uv : u ≠ v) (xy : x ≠ y) :
    ((Aff q).filter (fun p => ap p u = x ∧ ap p v = y)).card = 1 := by
  have d : u - v ≠ 0 := sub_ne_zero.mpr uv
  let α := (x - y) / (u - v)
  have hα : α ≠ 0 := div_ne_zero (sub_ne_zero.mpr xy) d
  rw [Finset.card_eq_one]
  refine ⟨(α, x - α * u), ?_⟩
  refine Finset.ext (fun p => ?_)
  rw [Finset.mem_filter, mem_Aff, Finset.mem_singleton]
  simp only [ap]
  constructor
  · rintro ⟨_, h1, h2⟩
    have ha : p.1 = α := by
      have : p.1 * (u - v) = x - y := by rw [← h1, ← h2]; ring
      simp only [α]; field_simp; exact this
    exact Prod.ext ha (by simp only; rw [← h1, ha]; ring)
  · rintro rfl
    refine ⟨hα, by simp only; ring, ?_⟩
    simp only [α]; field_simp; ring

theorem oneHit (S : Finset (ZMod q)) (x : ZMod q) :
    ((Aff q).filter (fun p => x ∈ S.image (ap p))).card = S.card * (q - 1) := by
  have e : ((Aff q).filter (fun p => x ∈ S.image (ap p))).card =
      ((Aff q ×ˢ S).filter (fun pu => ap pu.1 pu.2 = x)).card := by
    symm
    apply Finset.card_bij (fun pu _ => pu.1)
    · intro pu h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at h ⊢
      exact ⟨h.1.1, pu.2, h.1.2, h.2⟩
    · intro pu h pv h' eq
      simp only [Finset.mem_filter, Finset.mem_product] at h h'
      have hp := (mem_Aff _).mp h.1.1
      have : pu.2 = pv.2 := ap_inj hp (by rw [h.2, eq, h'.2])
      exact Prod.ext eq this
    · intro p h
      simp only [Finset.mem_filter, Finset.mem_image] at h
      obtain ⟨hp, u, hu, hx⟩ := h
      exact ⟨(p, u), by simp [Finset.mem_product, hp, hu, hx], rfl⟩
  rw [e, Finset.card_filter, Finset.sum_product_right]
  simp_rw [← Finset.card_filter, oneSol, Finset.sum_const, smul_eq_mul]

theorem twoHit (S : Finset (ZMod q)) (x y : ZMod q) (xy : x ≠ y) :
    ((Aff q).filter (fun p => x ∈ S.image (ap p) ∧ y ∈ S.image (ap p))).card = S.card * (S.card - 1) := by
  have e : ((Aff q).filter (fun p => x ∈ S.image (ap p) ∧ y ∈ S.image (ap p))).card =
      ((Aff q ×ˢ S.offDiag).filter (fun pu => ap pu.1 pu.2.1 = x ∧ ap pu.1 pu.2.2 = y)).card := by
    symm
    apply Finset.card_bij (fun pu _ => pu.1)
    · intro pu h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_image] at h ⊢
      exact ⟨h.1.1, ⟨pu.2.1, h.1.2.1, h.2.1⟩, ⟨pu.2.2, h.1.2.2.1, h.2.2⟩⟩
    · intro pu h pv h' eq
      simp only [Finset.mem_filter, Finset.mem_product] at h h'
      have hp := (mem_Aff _).mp h.1.1
      have a1 : pu.2.1 = pv.2.1 := ap_inj hp (by rw [h.2.1, eq, h'.2.1])
      have a2 : pu.2.2 = pv.2.2 := ap_inj hp (by rw [h.2.2, eq, h'.2.2])
      exact Prod.ext eq (Prod.ext a1 a2)
    · intro p h
      simp only [Finset.mem_filter, Finset.mem_image] at h
      obtain ⟨hp, ⟨u, hu, hx⟩, ⟨v, hv, hy⟩⟩ := h
      have uv : u ≠ v := by rintro rfl; exact xy (hx.symm.trans hy)
      exact ⟨(p, (u, v)), by simp [Finset.mem_product, Finset.mem_offDiag, hp, hu, hv, uv, hx, hy], rfl⟩
  rw [e, Finset.card_filter, Finset.sum_product_right]
  have one : ∀ uv ∈ S.offDiag, (∑ p ∈ Aff q, if ap p uv.1 = x ∧ ap p uv.2 = y then 1 else 0) = 1 := by
    intro uv h
    rw [← Finset.card_filter]
    exact twoSol _ _ _ _ (Finset.mem_offDiag.mp h).2.2 xy
  rw [Finset.sum_congr rfl one, Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card,
    Nat.mul_sub_one]

end affine
open scoped Classical
section design
variable {q K : ℕ} [Fact q.Prime] [NeZero q]

noncomputable def lab (e : Finset (Fin K)) (h : (Finset.univ \ e).card = q) (x : ZMod q) : Fin K :=
  (Finset.univ \ e).orderEmbOfFin h ⟨x.val, ZMod.val_lt x⟩

theorem lab_inj (e : Finset (Fin K)) (h) : Function.Injective (lab (q := q) e h) := by
  intro x y hxy
  have := ((Finset.univ \ e).orderEmbOfFin h).injective hxy
  exact ZMod.val_injective q (congrArg Fin.val this)

theorem lab_out (e : Finset (Fin K)) (h) (x : ZMod q) : lab e h x ∉ e := by
  have := Finset.orderEmbOfFin_mem (Finset.univ \ e) h ⟨x.val, ZMod.val_lt x⟩
  rw [Finset.mem_sdiff] at this; exact this.2

theorem lab_onto (e : Finset (Fin K)) (h : (Finset.univ \ e).card = q) (y : Fin K) (hy : y ∉ e) :
    ∃ x : ZMod q, lab e h x = y := by
  have hy' : y ∈ ((Finset.univ \ e : Finset (Fin K)) : Set (Fin K)) := by simpa using hy
  rw [← Finset.range_orderEmbOfFin (Finset.univ \ e) h] at hy'
  obtain ⟨i, hi⟩ := hy'
  refine ⟨(i.val : ZMod q), ?_⟩
  simp only [lab]; rw [← hi]; congr 1; ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2]

noncomputable def colE (e : Finset (Fin K)) (h : (Finset.univ \ e).card = q) (S1 S2 : Finset (ZMod q))
    (a : ℕ) (r : ℕ) (p : ZMod q × ZMod q) : Finset (Fin K) :=
  if r < a then e ∪ S1.image (fun u => lab e h (ap p u)) else S2.image (fun u => lab e h (ap p u))

theorem sub_img (e : Finset (Fin K)) (h) (S : Finset (ZMod q)) (p : ZMod q × ZMod q) (x : ZMod q) :
    lab e h x ∈ S.image (fun u => lab e h (ap p u)) ↔ x ∈ S.image (ap p) := by
  simp only [Finset.mem_image]
  exact ⟨fun ⟨u, hu, e'⟩ => ⟨u, hu, lab_inj e h e'⟩, fun ⟨u, hu, e'⟩ => ⟨u, hu, by rw [e']⟩⟩

theorem out_img (e : Finset (Fin K)) (h) (S : Finset (ZMod q)) (p : ZMod q × ZMod q) (y : Fin K) (hy : y ∈ e) :
    y ∉ S.image (fun u => lab e h (ap p u)) := by
  simp only [Finset.mem_image, not_exists, not_and]; intro u _ e'; exact lab_out e h _ (e' ▸ hy)

theorem prodCount (A : Finset (ZMod q × ZMod q)) (a c : ℕ) (P1 P2 : ZMod q × ZMod q → Prop) :
    (((Finset.range (a + c)) ×ˢ A).filter (fun rp => if rp.1 < a then P1 rp.2 else P2 rp.2)).card
      = a * (A.filter P1).card + c * (A.filter P2).card := by
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_range_add]
  have h1 : ∀ r ∈ Finset.range a, (∑ p ∈ A, if (if r < a then P1 p else P2 p) then 1 else 0)
      = (A.filter P1).card := by
    intro r hr; have : r < a := Finset.mem_range.mp hr
    rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro p _; simp [this]
  have h2 : ∀ r ∈ Finset.range c, (∑ p ∈ A, if (if a + r < a then P1 p else P2 p) then 1 else 0)
      = (A.filter P2).card := by
    intro r _; have : ¬ a + r < a := by omega
    rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro p _; simp [this]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]; simp [mul_comm]

theorem cntE (e H : Finset (Fin K)) (h : (Finset.univ \ e).card = q) (he : e.card = 2) (hH : H.card = 2)
    (S1 S2 : Finset (ZMod q)) (a c : ℕ) :
    (((Finset.range (a + c)) ×ˢ Aff q).filter (fun rp => H ⊆ colE e h S1 S2 a rp.1 rp.2)).card =
      if H = e then a * ((q - 1) * q)
      else if Disjoint H e then a * (S1.card * (S1.card - 1)) + c * (S2.card * (S2.card - 1))
      else a * (S1.card * (q - 1)) := by
  have hc : ∀ rp : ℕ × (ZMod q × ZMod q), (H ⊆ colE e h S1 S2 a rp.1 rp.2) ↔
      (if rp.1 < a then H ⊆ e ∪ S1.image (fun u => lab e h (ap rp.2 u))
        else H ⊆ S2.image (fun u => lab e h (ap rp.2 u))) := by
    intro rp; unfold colE; split_ifs <;> rfl
  rw [Finset.filter_congr (fun rp _ => hc rp)]
  have rw' : (((Finset.range (a + c)) ×ˢ Aff q).filter (fun rp => if rp.1 < a then
      H ⊆ e ∪ S1.image (fun u => lab e h (ap rp.2 u)) else H ⊆ S2.image (fun u => lab e h (ap rp.2 u)))).card
      = a * ((Aff q).filter (fun p => H ⊆ e ∪ S1.image (fun u => lab e h (ap p u)))).card
        + c * ((Aff q).filter (fun p => H ⊆ S2.image (fun u => lab e h (ap p u)))).card := by
    convert prodCount (Aff q) a c (fun p => H ⊆ e ∪ S1.image (fun u => lab e h (ap p u)))
      (fun p => H ⊆ S2.image (fun u => lab e h (ap p u))) using 2 <;> try congr
  rw [rw']
  obtain ⟨h1, h2, h12, rfl⟩ := Finset.card_eq_two.mp hH
  by_cases m1 : h1 ∈ e <;> by_cases m2 : h2 ∈ e
  ·
    have He : ({h1, h2} : Finset (Fin K)) = e :=
      Finset.eq_of_subset_of_card_le (by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption)
        (by rw [he, hH])
    rw [if_pos He]
    have A1 : (Aff q).filter (fun p => ({h1, h2} : Finset (Fin K)) ⊆ e ∪ S1.image (fun u => lab e h (ap p u))) = Aff q := by
      apply Finset.filter_true_of_mem; intro p _; rw [He]; exact Finset.subset_union_left
    have A2 : (Aff q).filter (fun p => ({h1, h2} : Finset (Fin K)) ⊆ S2.image (fun u => lab e h (ap p u))) = ∅ := by
      apply Finset.filter_false_of_mem; intro p _ hs
      exact out_img e h S2 p h1 m1 (hs (by simp))
    rw [A1, A2, card_Aff]; simp
  ·
    have ne : ({h1, h2} : Finset (Fin K)) ≠ e := fun E => m2 (E ▸ (by simp))
    have nd : ¬ Disjoint ({h1, h2} : Finset (Fin K)) e := by
      rw [Finset.not_disjoint_iff]; exact ⟨h1, by simp, m1⟩
    rw [if_neg ne, if_neg nd]
    obtain ⟨x, rfl⟩ := lab_onto e h h2 m2
    have A1 : (Aff q).filter (fun p => ({h1, lab e h x} : Finset (Fin K)) ⊆ e ∪ S1.image (fun u => lab e h (ap p u)))
        = (Aff q).filter (fun p => x ∈ S1.image (ap p)) := by
      apply Finset.filter_congr; intro p _
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_union, Finset.mem_union,
        sub_img]
      simp only [m1, true_or, true_and, lab_out e h x, false_or]
    have A2 : (Aff q).filter (fun p => ({h1, lab e h x} : Finset (Fin K)) ⊆ S2.image (fun u => lab e h (ap p u))) = ∅ := by
      apply Finset.filter_false_of_mem; intro p _ hs
      exact out_img e h S2 p h1 m1 (hs (by simp))
    rw [A1, A2, oneHit]; simp
  ·
    have ne : ({h1, h2} : Finset (Fin K)) ≠ e := fun E => m1 (E ▸ (by simp))
    have nd : ¬ Disjoint ({h1, h2} : Finset (Fin K)) e := by
      rw [Finset.not_disjoint_iff]; exact ⟨h2, by simp, m2⟩
    rw [if_neg ne, if_neg nd]
    obtain ⟨x, rfl⟩ := lab_onto e h h1 m1
    have A1 : (Aff q).filter (fun p => ({lab e h x, h2} : Finset (Fin K)) ⊆ e ∪ S1.image (fun u => lab e h (ap p u)))
        = (Aff q).filter (fun p => x ∈ S1.image (ap p)) := by
      apply Finset.filter_congr; intro p _
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_union, Finset.mem_union,
        sub_img]
      simp only [m2, true_or, and_true, lab_out e h x, false_or]
    have A2 : (Aff q).filter (fun p => ({lab e h x, h2} : Finset (Fin K)) ⊆ S2.image (fun u => lab e h (ap p u))) = ∅ := by
      apply Finset.filter_false_of_mem; intro p _ hs
      exact out_img e h S2 p h2 m2 (hs (by simp))
    rw [A1, A2, oneHit]; simp
  ·
    have ne : ({h1, h2} : Finset (Fin K)) ≠ e := fun E => m1 (E ▸ (by simp))
    have dj : Disjoint ({h1, h2} : Finset (Fin K)) e := by
      rw [Finset.disjoint_left]; intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
    rw [if_neg ne, if_pos dj]
    obtain ⟨x, rfl⟩ := lab_onto e h h1 m1
    obtain ⟨y, rfl⟩ := lab_onto e h h2 m2
    have xy : x ≠ y := fun E => h12 (E ▸ rfl)
    have A1 : (Aff q).filter (fun p => ({lab e h x, lab e h y} : Finset (Fin K)) ⊆ e ∪ S1.image (fun u => lab e h (ap p u)))
        = (Aff q).filter (fun p => x ∈ S1.image (ap p) ∧ y ∈ S1.image (ap p)) := by
      apply Finset.filter_congr; intro p _
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_union, Finset.mem_union,
        sub_img, sub_img]
      simp only [lab_out e h x, lab_out e h y, false_or]
    have A2 : (Aff q).filter (fun p => ({lab e h x, lab e h y} : Finset (Fin K)) ⊆ S2.image (fun u => lab e h (ap p u)))
        = (Aff q).filter (fun p => x ∈ S2.image (ap p) ∧ y ∈ S2.image (ap p)) := by
      apply Finset.filter_congr; intro p _
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, sub_img, sub_img]
    rw [A1, A2, twoHit S1 x y xy, twoHit S2 x y xy]

end design
open scoped Classical

theorem castCard {q m : ℕ} [NeZero q] (hm : m ≤ q) :
    ((Finset.range m).image (fun n : ℕ => (n : ZMod q))).card = m := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro x hx y hy hxy
  have hx' : x < q := lt_of_lt_of_le (Finset.mem_range.mp hx) hm
  have hy' : y < q := lt_of_lt_of_le (Finset.mem_range.mp hy) hm
  have := congrArg ZMod.val hxy
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at this
  exact this

theorem arithEq (k : ℕ) (hk : 2 ≤ k) :
    k * (k - 1) * ((2 * k - 1 - 1) * (2 * k - 1)) = k * (k - 1) * (k - 2) * (2 * k - 1 - 1) + k * (k - 1) * (2 * k - 1 - 1) * (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have e1 : 2 * (m + 2) - 1 - 1 = 2 * m + 2 := by omega
  have e2 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  have e3 : m + 2 - 1 = m + 1 := by omega
  have e4 : m + 2 - 2 = m := by omega
  rw [e1, e2, e3, e4]; ring

theorem arithDisj (k : ℕ) (hk : 2 ≤ k) :
    k * (k - 1) * ((k - 2) * (k - 2 - 1)) + (k - 2) * (k + 1) * (k * (k - 1)) = k * (k - 1) * (k - 2) * (2 * k - 1 - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have e1 : 2 * (m + 2) - 1 - 1 = 2 * m + 2 := by omega
  have e3 : m + 2 - 1 = m + 1 := by omega
  have e4 : m + 2 - 2 = m := by omega
  rw [e1, e3, e4]
  cases m with
  | zero => simp
  | succ m => rw [show m + 1 - 1 = m by omega]; ring

theorem design (P k : ℕ) (hk : 2 ≤ k) (hq : (2 * k - 1).Prime) (N : Finset (Finset (Fin (2 * k + 1))))
    (hN : ∀ e ∈ N, e.card = 2)
    (hL : 1 + N.card * (k * (k - 1) + (k - 2) * (k + 1)) * ((2 * k - 1) * (2 * k - 1 - 1)) ≤ P) :
    ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin (2 * k + 1))),
      T.card = 1 + N.card * (k * (k - 1) + (k - 2) * (k + 1)) * ((2 * k - 1) * (2 * k - 1 - 1)) ∧
      z ∈ T ∧ F z = ∅ ∧ (∀ j ∈ T, j ≠ z → (F j).card = k) ∧ (∀ j ∉ T, F j = ∅) ∧
      ∀ H : Finset (Fin (2 * k + 1)), H.card = 2 →
        (T.filter (fun j => j ≠ z ∧ H ⊆ F j)).card =
          N.card * (k * (k - 1)) * (k - 2) * (2 * k - 1 - 1) +
            (if H ∈ N then k * (k - 1) * (2 * k - 1 - 1) * (k + 1) else 0) := by
  set q := 2 * k - 1 with hqdef
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  set a := k * (k - 1)
  set c := (k - 2) * (k + 1)
  let S1 : Finset (ZMod q) := (Finset.range (k - 2)).image (fun n : ℕ => (n : ZMod q))
  let S2 : Finset (ZMod q) := (Finset.range k).image (fun n : ℕ => (n : ZMod q))
  have hS1 : S1.card = k - 2 := castCard (by omega)
  have hS2 : S2.card = k := castCard (by omega)
  let Ix := N ×ˢ ((Finset.range (a + c)) ×ˢ Aff q)
  let col : Finset (Fin (2 * k + 1)) × ℕ × (ZMod q × ZMod q) → Finset (Fin (2 * k + 1)) := fun t =>
    if h : (Finset.univ \ t.1).card = q then colE t.1 h S1 S2 a t.2.1 t.2.2 else ∅
  have hcq : ∀ e ∈ N, (Finset.univ \ e).card = q := by
    intro e he
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hN e he]; omega
  have hIx : Ix.card + 1 = 1 + N.card * (a + c) * (q * (q - 1)) := by
    simp only [Ix, Finset.card_product, Finset.card_range, card_Aff]; ring
  obtain ⟨T, z, F, hT, hz, hFz, hcol, hout, hcnt⟩ := place (P := P) Ix col (by rw [hIx]; exact hL)
  refine ⟨T, z, F, by rw [hT, hIx], hz, hFz, ?_, hout, ?_⟩
  · intro j hj jz
    obtain ⟨t, ht, hFt⟩ := hcol j hj jz
    rw [hFt]
    simp only [Ix, Finset.mem_product] at ht
    obtain ⟨he, -, hp⟩ := ht
    have hp' : t.2.2.1 ≠ 0 := (mem_Aff _).mp hp
    have finj : Function.Injective (fun u => lab t.1 (hcq t.1 he) (ap t.2.2 u)) :=
      (lab_inj _ _).comp (ap_inj hp')
    simp only [col, dif_pos (hcq t.1 he), colE]
    split_ifs
    · rw [Finset.card_union_of_disjoint, hN _ he, Finset.card_image_of_injective _ finj, hS1]
      · omega
      · rw [Finset.disjoint_left]; intro y hy hy'; exact out_img _ _ _ _ y hy hy'
    · rw [Finset.card_image_of_injective _ finj, hS2]
  · intro H hH
    rw [hcnt H]
    have per : ∀ e ∈ N, ((((Finset.range (a + c)) ×ˢ Aff q)).filter (fun rp => H ⊆ col (e, rp))).card =
        a * (k - 2) * (q - 1) + (if H = e then a * (q - 1) * (k + 1) else 0) := by
      intro e he
      have : (((Finset.range (a + c)) ×ˢ Aff q)).filter (fun rp => H ⊆ col (e, rp)) =
          (((Finset.range (a + c)) ×ˢ Aff q)).filter (fun rp => H ⊆ colE e (hcq e he) S1 S2 a rp.1 rp.2) := by
        apply Finset.filter_congr; intro rp _; simp only [col, dif_pos (hcq e he)]
      rw [this, cntE e H (hcq e he) (hN e he) hH S1 S2 a c, hS1, hS2]
      by_cases h1 : H = e
      · rw [if_pos h1, if_pos h1]; exact arithEq k hk
      · rw [if_neg h1, if_neg h1, add_zero]
        by_cases h2 : Disjoint H e
        · rw [if_pos h2]; exact arithDisj k hk
        · rw [if_neg h2]; ring
    have split : (Ix.filter (fun t => H ⊆ col t)).card =
        ∑ e ∈ N, ((((Finset.range (a + c)) ×ˢ Aff q)).filter (fun rp => H ⊆ col (e, rp))).card := by
      simp only [Ix, Finset.card_filter]; rw [Finset.sum_product]
    rw [split, Finset.sum_congr rfl per, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.sum_ite_eq]
    ring

theorem bigIneq (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    n * (k * (k - 1)) * (k - 2) * (2 * k - 1 - 1) + k * (k - 1) * (2 * k - 1 - 1) * (k + 1) + 1 ≤
      (k - 1) * (1 + n * (k * (k - 1) + (k - 2) * (k + 1)) * ((2 * k - 1) * (2 * k - 1 - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (m + 2) - 1 - 1 = 2 * m + 2 := by omega
  have e2 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  have e3 : m + 2 - 1 = m + 1 := by omega
  have e4 : m + 2 - 2 = m := by omega
  rw [e1, e2, e3, e4]
  nlinarith [Nat.zero_le (n' * m), Nat.zero_le (m * m), Nat.zero_le (n' * m * m), Nat.zero_le (n' * m * m * m),
    Nat.zero_le (m * m * m), Nat.zero_le (m * m * m * m), Nat.zero_le (n' * m * m * m * m)]

theorem bonusPos (k : ℕ) (hk : 2 ≤ k) : 1 ≤ k * (k - 1) * (2 * k - 1 - 1) * (k + 1) := by
  have h1 : 1 ≤ k * (k - 1) := by have : 1 ≤ k - 1 := by omega
                                  nlinarith
  have h2 : 1 ≤ 2 * k - 1 - 1 := by omega
  calc 1 ≤ 1 * 1 * 1 := by norm_num
    _ ≤ k * (k - 1) * (2 * k - 1 - 1) * (k + 1) := by gcongr <;> omega
end PEqualNP.Outside.L_meta_60507.Q

namespace PEqualNP.Outside.L_meta_60507
open PEqualNP PEqualNP.Outside.L_meta_60507.Q GraphInversionSeeds GraphSampleDistance in
theorem compiler : ∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ k : Nat, 2 ≤ k →
        let q := 2*k-1
        Nat.Prime q →
        let K := 2*k+1
        let a := k*(k-1)
        let c := (k-2)*(k+1)
        let g := q*(q-1)
        ∀ N : Finset (Finset (Fin K)), (∀ e ∈ N, e.card = 2) →
          let L := 1 + N.card*(a+c)*g
          let base := N.card*a*(k-2)*(q-1)
          let bonus := a*(q-1)*(k+1)
          L ≤ P →
          ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)),
            T.card = L ∧ z ∈ T ∧ F z = ∅ ∧
            (∀ j ∈ T, j ≠ z → (F j).card = k) ∧ (∀ j : Fin P, j ∉ T → F j = ∅) ∧
            ∀ B : Finset (Fin K), B.card = k →
              let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P =>
                if j = z then i ∈ B else i ∈ F j)
              let works := fun (H : Finset (Fin K)) (d : Nat) => valid d (fun x =>
                (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card)
              (∀ (H : Finset (Fin K)) (d : Nat), H.card = 2 →
                (works H d ↔ d + base + (if H ∈ N then bonus else 0) +
                  (if H ⊆ B then 1 else 0) ≤ (k-1)*L)) ∧
              ((∀ H : Finset (Fin K), H.card = 2 → works H ((k-1)*L-base-bonus)) ↔
                ∀ e ∈ N, ¬ e ⊆ B) := by
  intro n W' bit' neg' raw' need' keeps' valid' b P row lo' hi' block' k hk q hq K a c g N hN L base bonus hLP
  obtain ⟨T, z, F, hT, hz, hFz, hcard, hout, hcnt⟩ := design P k hk hq N hN hLP
  refine ⟨T, z, F, hT, hz, hFz, hcard, hout, ?_⟩
  intro B hB C' works'
 
  have bitEq (i : Fin n) (x : W') : bit' i x = GraphSeedSamples.bit i x := by
    dsimp only [bit', GraphSeedSamples.bit]; congr 1
  have negEq (i : Fin n) : neg' i = GraphSeedSamples.inv i := by
    funext x; by_cases h : i ∈ x <;> simp [neg', bit', GraphSeedSamples.inv, h]
  have valEq (i : Fin n) (x : W') (dec : Decidable (i ∈ x)) : @decide _ dec = bit' i x := by
    dsimp only [bit']; congr 1
  have valN (i : Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.neg i) = (fun x => !bit' i x) := by
    funext x; dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.neg]; simp only [valEq]
  have reqEq : GraphSampleDistance.req (∅ : Finset (Fin n × Fin n)) = need' := by
    ext f
    simp only [GraphSampleDistance.req, GraphInversionSeeds.target, Finset.image_empty, Finset.union_empty,
      Finset.image_image, Function.comp_def, Finset.mem_image, Finset.mem_univ, true_and, need', neg', valN]
  have keepEq (A : Finset W') : keeps' A ↔ GraphSampleDistance.keeps A (∅ : Finset (Fin n × Fin n)) id := by
    unfold keeps' GraphSampleDistance.keeps
    apply forall_congr'; intro S
    apply forall_congr'; intro p
    dsimp only
    generalize hl : Finset.toList _ = actual
    have eq : actual = GraphSampleDistance.wire (∅ : Finset (Fin n × Fin n)) S := by
      rw [← hl]
      congr 1
      ext f
      simp only [raw', GraphSeedSamples.bank, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and, funext (fun i => funext (bitEq i)), funext negEq,
        Finset.image_empty, Finset.notMem_empty, or_false]
      rfl
    rw [eq]
    simp only [GraphSampleDistance.fitsAt, reqEq, GraphSeedSamples.cover, id, Finset.card_empty, mul_zero, add_zero,
      exists_eq_right]
    rfl
  have validEq (D : ℕ) (w : W' → ℕ) : valid' D w ↔ L_meta_60507.Q.valid D w := by
    unfold valid' L_meta_60507.Q.valid
    apply forall_congr'; intro lost
    apply imp_congr_right; intro _
    rw [keepEq]
    exact iff_of_eq (congrArg (fun A => GraphSampleDistance.keeps A (∅ : Finset (Fin n × Fin n)) id) (by ext x; simp))
  let C : Fin K → Finset (Fin P) := fun i => Finset.univ.filter (fun j : Fin P => if j = z then i ∈ B else i ∈ F j)
  have CEq : ∀ i x, x ∈ block' (C' i) ↔ x ∈ blk b row (C i) := by
    intro i x
    have cc : C' i = C i := by
      ext j; by_cases h : j = z <;> simp [C', C, h]
    rw [cc]
    simp only [block', blk, lo', hi', lo, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a, ha, by congr; exact Subsingleton.elim _ _⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a, ha, by congr; exact Subsingleton.elim _ _⟩
  have key : ∀ (H : Finset (Fin K)) (d : ℕ), H.card = 2 →
      (works' H d ↔ d ≤ ∑ j : Fin P, min (cin C H j) (cout C H j)) := by
    intro H d hH
    have v := validIff (pairW b row C H) d
    rw [S_cols] at v
    refine (validEq _ _).trans (Iff.trans (iff_of_eq (congrArg (fun w => L_meta_60507.Q.valid d w) ?_)) v)
    funext x; unfold wt; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, CEq]
  have count : ∀ H : Finset (Fin K), H.card = 2 →
      (∑ j : Fin P, min (cin C H j) (cout C H j)) + (base + (if H ∈ N then bonus else 0))
        + (if H ⊆ B then 1 else 0) = (k - 1) * L := by
    intro H hH
    have e := sumIdentity hk rfl T z F B H hz hFz hcard hout hB hH
    have hc : (T.filter (fun j => j ≠ z ∧ H ⊆ F j)).card = base + (if H ∈ N then bonus else 0) := hcnt H hH
    rw [hc, hT] at e; exact e
  have first : ∀ (H : Finset (Fin K)) (d : ℕ), H.card = 2 →
      (works' H d ↔ d + base + (if H ∈ N then bonus else 0) + (if H ⊆ B then 1 else 0) ≤ (k - 1) * L) := by
    intro H d hH
    rw [key H d hH]
    have e := count H hH
    by_cases h1 : H ∈ N <;> by_cases h2 : H ⊆ B <;> simp only [h1, h2, ite_true, ite_false] at e ⊢ <;> omega
  refine ⟨fun H d hH => ?_, ?_⟩
  · rw [first H d hH]
    by_cases h1 : H ∈ N <;> by_cases h2 : H ⊆ B <;> simp only [h1, h2, ite_true, ite_false]
  have bpos : 1 ≤ bonus := bonusPos k hk
  have Lpos : 1 ≤ (k - 1) * L := by
    have : 1 ≤ k - 1 := by omega
    have : 1 ≤ L := by simp only [L]; omega
    nlinarith
  · constructor
    · intro hall e he heB
      have big : base + bonus + 1 ≤ (k - 1) * L := bigIneq k N.card hk (Finset.card_pos.mpr ⟨e, he⟩)
      have := (first e _ (hN e he)).mp (hall e (hN e he))
      simp only [he, heB, ite_true] at this
      omega
    · intro hno H hH
      rw [first H _ hH]
      by_cases h1 : H ∈ N
      · have big : base + bonus + 1 ≤ (k - 1) * L := bigIneq k N.card hk (Finset.card_pos.mpr ⟨H, h1⟩)
        have h2 : ¬ H ⊆ B := hno H h1
        simp only [h1, h2, ite_true, ite_false]; omega
      · simp only [h1, ite_false]
        by_cases hN0 : N.card = 0
        · have : base = 0 := by simp only [base, hN0, zero_mul]
          by_cases h2 : H ⊆ B <;> simp only [h2, ite_true, ite_false] <;> omega
        · have big : base + bonus + 1 ≤ (k - 1) * L := bigIneq k N.card hk (by omega)
          by_cases h2 : H ⊆ B <;> simp only [h2, ite_true, ite_false] <;> omega
end PEqualNP.Outside.L_meta_60507

namespace PEqualNP.Outside.L_meta_60507.A
open scoped Classical
open Finset

variable {v K : ℕ}

noncomputable def lits (enc : (Fin v → Bool) → Finset (Fin K)) (a : Fin K) : Finset (Fin v × Bool) :=
  univ.filter (fun l => ∀ s, a ∈ enc s → s l.1 = l.2)

noncomputable def Y (X : Finset (Fin v)) (pat : Fin v → Bool) : Finset (Fin v × Bool) :=
  X.image (fun i => (i, pat i))

def Lab (enc : (Fin v → Bool) → Finset (Fin K)) (live : Finset (Fin K)) (U : Finset (Fin v))
    (p : Fin v → Bool) : Prop :=
  ∃ c ∈ live, ∀ s, c ∈ enc s ↔ ∀ j ∈ U, s j = p j

theorem memY (X : Finset (Fin v)) (pat : Fin v → Bool) (l : Fin v × Bool) :
    l ∈ Y X pat ↔ l.1 ∈ X ∧ l.2 = pat l.1 := by
  unfold Y
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hi, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_image.mpr ⟨l.1, h1, by rw [← h2]⟩

theorem cardY (X : Finset (Fin v)) (pat : Fin v → Bool) : (Y X pat).card = X.card := by
  unfold Y
  exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)

theorem fstY (X : Finset (Fin v)) (pat : Fin v → Bool) : (Y X pat).image Prod.fst = X := by
  ext i
  simp only [Finset.mem_image, memY, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨h, -⟩, rfl⟩
    exact h
  · intro h
    exact ⟨i, pat i, ⟨h, rfl⟩, rfl⟩

theorem memYt (X t : Finset (Fin v)) (ht : t ⊆ X) (i : Fin v) :
    (i, true) ∈ Y X (fun i => decide (i ∈ t)) ↔ i ∈ t := by
  rw [memY]
  constructor
  · rintro ⟨_, h⟩
    exact of_decide_eq_true h.symm
  · intro h
    exact ⟨ht h, (decide_eq_true h).symm⟩

theorem litsCyl (enc : (Fin v → Bool) → Finset (Fin K)) (a : Fin K) (U : Finset (Fin v))
    (pat : Fin v → Bool) (h : ∀ s, a ∈ enc s ↔ ∀ j ∈ U, s j = pat j) : lits enc a = Y U pat := by
  ext ⟨i, c⟩
  rw [memY]
  simp only [lits, Finset.mem_filter, Finset.mem_univ, true_and, h]
  constructor
  · intro hl
    have h1 : pat i = c := hl pat (fun j _ => rfl)
    refine ⟨?_, h1.symm⟩
    by_contra hi
    have h2 := hl (Function.update pat i (!c)) (fun j hj => by
      rw [Function.update_of_ne]
      rintro rfl
      exact hi hj)
    rw [Function.update_self] at h2
    cases c <;> simp at h2
  · rintro ⟨hi, hc⟩ s hs
    rw [hc]
    exact hs i hi

theorem split (enc : (Fin v → Bool) → Finset (Fin K)) (X : Finset (Fin v)) (pat : Fin v → Bool)
    (bad : Finset (Fin K)) (hc : bad.card ≤ 2)
    (hb : ∀ s : Fin v → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad) :
    (∃ a ∈ bad, lits enc a = Y X pat) ∨
    (∃ i, i ∉ X ∧ ∃ a ∈ bad, ∃ b ∈ bad, a ≠ b ∧
      (∀ s, a ∈ enc s ↔ ∀ j ∈ insert i X, s j = Function.update pat i true j) ∧
      (∀ s, b ∈ enc s ↔ ∀ j ∈ insert i X, s j = Function.update pat i false j)) := by
  have hb' : ∀ s : Fin v → Bool, (∀ i ∈ X, s i = pat i) ↔ ∃ a ∈ bad, a ∈ enc s := by
    intro s
    rw [hb s, Finset.not_disjoint_iff]
    constructor
    · rintro ⟨a, h1, h2⟩
      exact ⟨a, h2, h1⟩
    · rintro ⟨a, h1, h2⟩
      exact ⟨a, h2, h1⟩
  by_cases h1 : ∃ a ∈ bad, lits enc a = Y X pat
  · exact Or.inl h1
  right
  have sub : ∀ a ∈ bad, ∀ s0, a ∈ enc s0 → ∃ i, i ∉ X ∧ ∃ c, ∀ s, a ∈ enc s → s i = c := by
    intro a ha s0 hs0
    have hsub : Y X pat ⊆ lits enc a := by
      intro l hl
      rw [memY] at hl
      simp only [lits, Finset.mem_filter, Finset.mem_univ, true_and]
      intro s hs
      rw [hl.2]
      exact (hb' s).mpr ⟨a, ha, hs⟩ l.1 hl.1
    have hne : lits enc a ≠ Y X pat := fun h => h1 ⟨a, ha, h⟩
    have : ∃ l ∈ lits enc a, l ∉ Y X pat := by
      by_contra hcon
      push Not at hcon
      exact hne (Finset.Subset.antisymm hcon hsub)
    obtain ⟨l, hl, hnl⟩ := this
    simp only [lits, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    refine ⟨l.1, ?_, l.2, hl⟩
    intro hX
    apply hnl
    rw [memY]
    refine ⟨hX, ?_⟩
    rw [← hl s0 hs0]
    exact (hb' s0).mpr ⟨a, ha, hs0⟩ l.1 hX
  obtain ⟨a, ha, hpa⟩ := (hb' pat).mp (fun i _ => rfl)
  obtain ⟨i, hi, c, hac⟩ := sub a ha pat hpa
  have hc0 : pat i = c := hac pat hpa
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = Function.update pat i (!c) := ⟨_, rfl⟩
  have hs1Z : ∀ j ∈ X, s1 j = pat j := fun j hj => by
    rw [hs1, Function.update_of_ne]
    rintro rfl
    exact hi hj
  have hs1i : s1 i = !c := by rw [hs1, Function.update_self]
  obtain ⟨b, hbb, hpb⟩ := (hb' s1).mp hs1Z
  have hab : a ≠ b := by
    intro hab
    have := hac s1 (hab ▸ hpb)
    rw [hs1i] at this
    cases c <;> simp at this
  obtain ⟨j, hj, c', hbc⟩ := sub b hbb s1 hpb
  have hbad : ∀ x ∈ bad, x = a ∨ x = b := by
    have : ({a, b} : Finset (Fin K)) = bad := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hbb
      · rw [Finset.card_pair hab]
        exact hc
    intro x hx
    rw [← this] at hx
    simpa using hx
  have hji : j = i := by
    by_contra hji
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = Function.update s1 j (!c') := ⟨_, rfl⟩
    have hs2Z : ∀ t ∈ X, s2 t = pat t := fun t ht => by
      rw [hs2, Function.update_of_ne]
      · exact hs1Z t ht
      · rintro rfl
        exact hj ht
    have hs2i : s2 i = !c := by
      rw [hs2, Function.update_of_ne (Ne.symm hji)]
      exact hs1i
    have hs2j : s2 j = !c' := by rw [hs2, Function.update_self]
    obtain ⟨x, hx, hpx⟩ := (hb' s2).mp hs2Z
    rcases hbad x hx with rfl | rfl
    · have := hac s2 hpx
      rw [hs2i] at this
      cases c <;> simp at this
    · have := hbc s2 hpx
      rw [hs2j] at this
      cases c' <;> simp at this
  have hbc2 : ∀ s, b ∈ enc s → s i = c' := hji ▸ hbc
  have hc' : c' = !c := by rw [← hbc2 s1 hpb, hs1i]
  have cylA : ∀ s, a ∈ enc s ↔ (∀ t ∈ X, s t = pat t) ∧ s i = c := by
    intro s
    constructor
    · intro h
      exact ⟨(hb' s).mpr ⟨a, ha, h⟩, hac s h⟩
    · rintro ⟨hZ, hsj⟩
      obtain ⟨x, hx, hpx⟩ := (hb' s).mp hZ
      rcases hbad x hx with rfl | rfl
      · exact hpx
      · have := hbc2 s hpx
        rw [hsj, hc'] at this
        cases c <;> simp at this
  have cylB : ∀ s, b ∈ enc s ↔ (∀ t ∈ X, s t = pat t) ∧ s i = !c := by
    intro s
    constructor
    · intro h
      exact ⟨(hb' s).mpr ⟨b, hbb, h⟩, hc' ▸ hbc2 s h⟩
    · rintro ⟨hZ, hsj⟩
      obtain ⟨x, hx, hpx⟩ := (hb' s).mp hZ
      rcases hbad x hx with rfl | rfl
      · have := hac s hpx
        rw [hsj] at this
        cases c <;> simp at this
      · exact hpx
  have conv : ∀ (s : Fin v → Bool) (e : Bool), ((∀ t ∈ X, s t = pat t) ∧ s i = e) ↔
      ∀ t ∈ insert i X, s t = Function.update pat i e t := by
    intro s e
    constructor
    · rintro ⟨h1, h2⟩ t ht
      rcases Finset.mem_insert.mp ht with hti | ht'
      · rw [hti, Function.update_self]
        exact h2
      · rw [Function.update_of_ne]
        · exact h1 t ht'
        · intro hti
          exact hi (hti ▸ ht')
    · intro h
      refine ⟨fun t ht => ?_, ?_⟩
      · rw [h t (Finset.mem_insert_of_mem ht), Function.update_of_ne]
        rintro rfl
        exact hi ht
      · rw [h i (Finset.mem_insert_self _ _), Function.update_self]
  refine ⟨i, hi, ?_⟩
  cases c
  · exact ⟨b, hbb, a, ha, hab.symm, fun s => (cylB s).trans (conv s true),
      fun s => (cylA s).trans (conv s false)⟩
  · exact ⟨a, ha, b, hbb, hab, fun s => (cylA s).trans (conv s true),
      fun s => (cylB s).trans (conv s false)⟩

theorem core (enc : (Fin v → Bool) → Finset (Fin K)) (live : Finset (Fin K))
    (H : ∀ X ∈ (Finset.univ : Finset (Fin v)).powersetCard 3, ∀ pat : Fin v → Bool,
      ∃ bad ⊆ live, bad.card ≤ 2 ∧
        ∀ s : Fin v → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad) :
    4 * ((Finset.univ : Finset (Fin v)).powersetCard 3).card ≤ live.card ∧
    (live.card = 4 * ((Finset.univ : Finset (Fin v)).powersetCard 3).card →
      ∃ D : Finset (Finset (Fin v)), (∀ U ∈ D, U.card = 4) ∧
        ∀ X ∈ (Finset.univ : Finset (Fin v)).powersetCard 3,
          ∃! U : Finset (Fin v), U ∈ D ∧ X ⊆ U) := by
  obtain ⟨layer, hlayer⟩ : ∃ layer, layer = (Finset.univ : Finset (Fin v)).powersetCard 3 := ⟨_, rfl⟩
  rw [← hlayer] at H ⊢
  have h3 : ∀ X ∈ layer, X.card = 3 := fun X hX => by
    rw [hlayer] at hX
    exact (Finset.mem_powersetCard.mp hX).2
  have hA : ∀ X ∈ layer, ∀ pat : Fin v → Bool, (∃ a ∈ live, lits enc a = Y X pat) ∨
      (∃ i, i ∉ X ∧ ∃ a ∈ live, ∃ b ∈ live, a ≠ b ∧
        (∀ s, a ∈ enc s ↔ ∀ j ∈ insert i X, s j = Function.update pat i true j) ∧
        (∀ s, b ∈ enc s ↔ ∀ j ∈ insert i X, s j = Function.update pat i false j)) := by
    intro X hX pat
    obtain ⟨bad, hbl, hc, hb⟩ := H X hX pat
    rcases split enc X pat bad hc hb with ⟨a, ha, h⟩ | ⟨i, hi, a, ha, b, hb', hab, h1, h2⟩
    · exact Or.inl ⟨a, hbl ha, h⟩
    · exact Or.inr ⟨i, hi, a, hbl ha, b, hbl hb', hab, h1, h2⟩
  obtain ⟨YY, hYY⟩ : ∃ YY : Finset (Finset (Fin v × Bool)),
      YY = univ.filter (fun y => ∃ X ∈ layer, ∃ pat, y = Y X pat) := ⟨_, rfl⟩
  have memYY : ∀ y ∈ YY, ∃ X ∈ layer, ∃ pat, y = Y X pat := fun y hy => by
    rw [hYY] at hy
    exact (Finset.mem_filter.mp hy).2
  have hY8 : 8 * layer.card ≤ YY.card := by
    have hc : (layer.sigma (fun X => X.powerset)).card = 8 * layer.card := by
      rw [Finset.card_sigma, Finset.sum_congr rfl (fun X hX => by
        rw [Finset.card_powerset, h3 X hX] : ∀ X ∈ layer, (X.powerset).card = 2 ^ 3)]
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      norm_num
    rw [← hc]
    apply Finset.card_le_card_of_injOn (fun p => Y p.1 (fun i => decide (i ∈ p.2)))
    · intro p hp
      have hp := Finset.mem_sigma.mp (Finset.mem_coe.mp hp)
      rw [hYY]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, hp.1, _, rfl⟩)
    · rintro ⟨X, t⟩ hp ⟨X', t'⟩ hp' heq
      have hp := Finset.mem_sigma.mp (Finset.mem_coe.mp hp)
      have hp' := Finset.mem_sigma.mp (Finset.mem_coe.mp hp')
      simp only at heq hp hp'
      have hXX : X = X' := by
        rw [← fstY X (fun i => decide (i ∈ t)), heq, fstY]
      subst hXX
      have : t = t' := by
        ext i
        rw [← memYt X t (Finset.mem_powerset.mp hp.2), heq, memYt X t' (Finset.mem_powerset.mp hp'.2)]
      rw [this]
  obtain ⟨L1, hL1⟩ : ∃ L1, L1 = live.filter (fun a => (lits enc a).card = 3) := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2, L2 = live.filter (fun a => (lits enc a).card = 4) := ⟨_, rfl⟩
  have hL : L1.card + L2.card ≤ live.card := by
    rw [← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      rw [hL1, hL2]
      apply Finset.union_subset <;> exact Finset.filter_subset _ _
    · rw [Finset.disjoint_left]
      intro a h1 h2
      rw [hL1, Finset.mem_filter] at h1
      rw [hL2, Finset.mem_filter] at h2
      omega
  have hbel : ∀ S : Finset (Finset (Fin v × Bool)), S ⊆ YY → ∀ a ∈ L2,
      (S.bipartiteBelow (fun y a => y ⊆ lits enc a) a).card ≤ 4 := by
    intro S hS a ha
    rw [hL2] at ha
    have h4 : (lits enc a).card = 4 := (Finset.mem_filter.mp ha).2
    calc _ ≤ ((lits enc a).powersetCard 3).card := by
          apply Finset.card_le_card
          intro y hy
          rw [Finset.mem_bipartiteBelow] at hy
          obtain ⟨hyY, hsub⟩ := hy
          obtain ⟨X, hX, pat, rfl⟩ := memYY y (hS hyY)
          rw [Finset.mem_powersetCard]
          exact ⟨hsub, by rw [cardY]; exact h3 X hX⟩
      _ = 4 := by rw [Finset.card_powersetCard, h4]; rfl
  have memAbove : ∀ X ∈ layer, ∀ (pat : Fin v → Bool) (U : Finset (Fin v)) (p : Fin v → Bool),
      U.card = 4 → X ⊆ U → (∀ j ∈ X, p j = pat j) → ∀ c ∈ live,
      (∀ s, c ∈ enc s ↔ ∀ j ∈ U, s j = p j) →
      c ∈ L2.bipartiteAbove (fun y a => y ⊆ lits enc a) (Y X pat) := by
    intro X hX pat U p hU hXU hp c hc hcs
    have lc := litsCyl enc c U p hcs
    rw [Finset.mem_bipartiteAbove, hL2, Finset.mem_filter]
    refine ⟨⟨hc, by rw [lc, cardY, hU]⟩, ?_⟩
    rw [lc]
    intro l hl
    rw [memY] at hl ⊢
    exact ⟨hXU hl.1, by rw [hl.2, hp l.1 hl.1]⟩
  have hup : ∀ X ∈ layer, ∀ (pat : Fin v → Bool) (i : Fin v) (e : Bool), i ∉ X →
      ∀ j ∈ X, Function.update pat i e j = pat j := by
    intro X hX pat i e hi j hj
    rw [Function.update_of_ne]
    rintro rfl
    exact hi hj
  have hins : ∀ X ∈ layer, ∀ i : Fin v, i ∉ X → (insert i X).card = 4 := by
    intro X hX i hi
    rw [Finset.card_insert_of_notMem hi, h3 X hX]
  have hpair : ∀ X ∈ layer, ∀ (pat : Fin v → Bool) (i : Fin v), i ∉ X → ∀ a ∈ live, ∀ b ∈ live,
      (∀ s, a ∈ enc s ↔ ∀ j ∈ insert i X, s j = Function.update pat i true j) →
      (∀ s, b ∈ enc s ↔ ∀ j ∈ insert i X, s j = Function.update pat i false j) →
      ({a, b} : Finset (Fin K)) ⊆ L2.bipartiteAbove (fun y a => y ⊆ lits enc a) (Y X pat) := by
    intro X hX pat i hi a ha b hb h1 h2 x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact memAbove X hX pat _ _ (hins X hX i hi) (Finset.subset_insert _ _)
        (hup X hX pat i true hi) x ha h1
    · exact memAbove X hX pat _ _ (hins X hX i hi) (Finset.subset_insert _ _)
        (hup X hX pat i false hi) x hb h2
  have hab2 : ∀ X ∈ layer, ∀ pat : Fin v → Bool,
      (∃ i, i ∉ X ∧ ∃ a ∈ live, ∃ b ∈ live, a ≠ b ∧
        (∀ s, a ∈ enc s ↔ ∀ j ∈ insert i X, s j = Function.update pat i true j) ∧
        (∀ s, b ∈ enc s ↔ ∀ j ∈ insert i X, s j = Function.update pat i false j)) →
      2 ≤ (L2.bipartiteAbove (fun y a => y ⊆ lits enc a) (Y X pat)).card := by
    rintro X hX pat ⟨i, hi, a, ha, b, hb, hab, h1, h2⟩
    calc 2 = ({a, b} : Finset (Fin K)).card := (Finset.card_pair hab).symm
      _ ≤ _ := Finset.card_le_card (hpair X hX pat i hi a ha b hb h1 h2)
  obtain ⟨Y1, hY1⟩ : ∃ Y1, Y1 = YY.filter (fun y => ∃ a ∈ live, lits enc a = y) := ⟨_, rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ Y2, Y2 = YY.filter (fun y => ¬ ∃ a ∈ live, lits enc a = y) := ⟨_, rfl⟩
  have hsplit : Y1.card + Y2.card = YY.card := by
    rw [hY1, hY2]
    exact Finset.card_filter_add_card_filter_not _
  have h1 : Y1.card ≤ L1.card := by
    calc Y1.card ≤ (L1.image (lits enc)).card := by
          apply Finset.card_le_card
          intro y hy
          rw [hY1] at hy
          obtain ⟨hyY, a, ha, rfl⟩ := Finset.mem_filter.mp hy
          obtain ⟨X, hX, pat, hy⟩ := memYY _ hyY
          rw [hL1]
          exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, by rw [hy, cardY]; exact h3 X hX⟩, rfl⟩
      _ ≤ L1.card := Finset.card_image_le
  have h2 : Y2.card * 2 ≤ L2.card * 4 := by
    apply Finset.card_mul_le_card_mul (fun y a => y ⊆ lits enc a)
    · intro y hy
      rw [hY2] at hy
      obtain ⟨hyY, hn⟩ := Finset.mem_filter.mp hy
      obtain ⟨X, hX, pat, rfl⟩ := memYY _ hyY
      rcases hA X hX pat with h | h
      · exact absurd h hn
      · exact hab2 X hX pat h
    · intro a ha
      exact hbel Y2 (by rw [hY2]; exact Finset.filter_subset _ _) a ha
  constructor
  · omega
  intro heq
  have hL1c : L1.card = 0 := by omega
  have hL1e : L1 = ∅ := Finset.card_eq_zero.mp hL1c
  have hA2 : ∀ X ∈ layer, ∀ pat : Fin v → Bool,
      (∃ i, i ∉ X ∧ ∃ a ∈ live, ∃ b ∈ live, a ≠ b ∧
        (∀ s, a ∈ enc s ↔ ∀ j ∈ insert i X, s j = Function.update pat i true j) ∧
        (∀ s, b ∈ enc s ↔ ∀ j ∈ insert i X, s j = Function.update pat i false j)) := by
    intro X hX pat
    rcases hA X hX pat with ⟨a, ha, h⟩ | h
    · exfalso
      have : a ∈ L1 := by
        rw [hL1]
        exact Finset.mem_filter.mpr ⟨ha, by rw [h, cardY]; exact h3 X hX⟩
      rw [hL1e] at this
      exact absurd this (Finset.notMem_empty _)
    · exact h
  have hsum : ∑ y ∈ YY, (L2.bipartiteAbove (fun y a => y ⊆ lits enc a) y).card =
      ∑ a ∈ L2, (YY.bipartiteBelow (fun y a => y ⊆ lits enc a) a).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  have hle : ∑ a ∈ L2, (YY.bipartiteBelow (fun y a => y ⊆ lits enc a) a).card ≤ L2.card * 4 := by
    calc _ ≤ ∑ a ∈ L2, 4 := Finset.sum_le_sum (hbel YY subset_rfl)
      _ = L2.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
  have hge : ∀ y ∈ YY, 2 ≤ (L2.bipartiteAbove (fun y a => y ⊆ lits enc a) y).card := by
    intro y hy
    obtain ⟨X, hX, pat, rfl⟩ := memYY y hy
    exact hab2 X hX pat (hA2 X hX pat)
  have hsum2 : ∑ y ∈ YY, 2 = ∑ y ∈ YY, (L2.bipartiteAbove (fun y a => y ⊆ lits enc a) y).card := by
    apply le_antisymm (Finset.sum_le_sum hge)
    rw [hsum, Finset.sum_const, smul_eq_mul]
    omega
  have htwo : ∀ y ∈ YY, (L2.bipartiteAbove (fun y a => y ⊆ lits enc a) y).card = 2 :=
    fun y hy => ((Finset.sum_eq_sum_iff_of_le hge).mp hsum2 y hy).symm
  have inYY : ∀ X ∈ layer, ∀ pat : Fin v → Bool, Y X pat ∈ YY := by
    intro X hX pat
    rw [hYY]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, X, hX, pat, rfl⟩
  have uniq : ∀ X ∈ layer, ∀ pat : Fin v → Bool, ∃ i, i ∉ X ∧
      Lab enc live (insert i X) (Function.update pat i true) ∧
      Lab enc live (insert i X) (Function.update pat i false) ∧
      ∀ (U : Finset (Fin v)) (p : Fin v → Bool), U.card = 4 → X ⊆ U → (∀ j ∈ X, p j = pat j) →
        Lab enc live U p → U = insert i X := by
    intro X hX pat
    obtain ⟨i, hi, a, ha, b, hb, hab, h1, h2⟩ := hA2 X hX pat
    refine ⟨i, hi, ⟨a, ha, h1⟩, ⟨b, hb, h2⟩, ?_⟩
    rintro U p hU hXU hp ⟨c, hc, hcs⟩
    have hmem := memAbove X hX pat U p hU hXU hp c hc hcs
    have heq2 : ({a, b} : Finset (Fin K)) =
        L2.bipartiteAbove (fun y a => y ⊆ lits enc a) (Y X pat) := by
      apply Finset.eq_of_subset_of_card_le (hpair X hX pat i hi a ha b hb h1 h2)
      rw [htwo _ (inYY X hX pat), Finset.card_pair hab]
    rw [← heq2] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have lc := litsCyl enc c U p hcs
    rcases hmem with rfl | rfl
    · have la := litsCyl enc c _ _ h1
      rw [← fstY U p, ← lc, la, fstY]
    · have lb := litsCyl enc c _ _ h2
      rw [← fstY U p, ← lc, lb, fstY]
  have flip : ∀ (U : Finset (Fin v)) (p : Fin v → Bool), U.card = 4 → Lab enc live U p →
      ∀ i ∈ U, ∀ e, Lab enc live U (Function.update p i e) := by
    intro U p hU hl i hi e
    have hX : U.erase i ∈ layer := by
      rw [hlayer]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_erase_of_mem hi, hU]⟩
    obtain ⟨i', hi', ht, hf, hu⟩ := uniq (U.erase i) hX p
    have hUe := hu U p hU (Finset.erase_subset _ _) (fun _ _ => rfl) hl
    have hii : i' = i := by
      have : i' ∈ U := by
        rw [hUe]
        exact Finset.mem_insert_self _ _
      by_contra hne
      exact hi' (Finset.mem_erase.mpr ⟨hne, this⟩)
    rw [hii, Finset.insert_erase hi] at ht hf
    cases e
    · exact hf
    · exact ht
  have allp : ∀ (U : Finset (Fin v)) (p : Fin v → Bool), U.card = 4 → Lab enc live U p →
      ∀ p', Lab enc live U p' := by
    intro U p hU hl p'
    have key : ∀ S : Finset (Fin v), S ⊆ U →
        Lab enc live U (fun j => if j ∈ S then p' j else p j) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        simpa using hl
      | insert i S hiS ih =>
        intro hS
        have h := flip U _ hU (ih (fun x hx => hS (Finset.mem_insert_of_mem hx))) i
          (hS (Finset.mem_insert_self _ _)) (p' i)
        have e : Function.update (fun j => if j ∈ S then p' j else p j) i (p' i) =
            (fun j => if j ∈ insert i S then p' j else p j) := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp
          · simp [Function.update_of_ne hj, Finset.mem_insert, hj]
        rw [e] at h
        exact h
    obtain ⟨c, hc, hcs⟩ := key U subset_rfl
    refine ⟨c, hc, fun s => (hcs s).trans ?_⟩
    constructor
    · intro h j hj
      rw [h j hj]
      simp [hj]
    · intro h j hj
      rw [h j hj]
      simp [hj]
  refine ⟨univ.filter (fun U => U.card = 4 ∧ ∃ p, Lab enc live U p),
    fun U hU => (Finset.mem_filter.mp hU).2.1, ?_⟩
  intro X hX
  obtain ⟨i, hi, ht, hf, hu⟩ := uniq X hX (fun _ => false)
  refine ⟨insert i X, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins X hX i hi, _, ht⟩,
    Finset.subset_insert _ _⟩, ?_⟩
  rintro U ⟨hUD, hXU⟩
  obtain ⟨-, hU4, p, hp⟩ := Finset.mem_filter.mp hUD
  exact hu U (fun _ => false) hU4 hXU (fun _ _ => rfl) (allp U p hU4 hp _)

end PEqualNP.Outside.L_meta_60507.A

namespace PEqualNP.Outside.L_meta_60507.B
open scoped Classical
open Finset

variable {v : ℕ}

abbrev Vx (D : Finset (Finset (Fin v))) (p r : ℕ) :=
  (Fin v × Bool) ⊕ (({U // U ∈ D} × (Fin 4 → Bool)) ⊕ (Fin p ⊕ Fin r))

abbrev Slot (D : Finset (Finset (Fin v))) (p : ℕ) := Fin v ⊕ ({U // U ∈ D} ⊕ Fin p)

def inS (D : Finset (Finset (Fin v))) (hD : ∀ U ∈ D, U.card = 4) (p r : ℕ) (s : Fin v → Bool) :
    Vx D p r → Prop
  | Sum.inl (i, c) => s i = c
  | Sum.inr (Sum.inl (U, t)) => ∀ j : Fin 4, s (U.1.orderIsoOfFin (hD U.1 U.2) j).1 = t j
  | Sum.inr (Sum.inr (Sum.inl _)) => True
  | Sum.inr (Sum.inr (Sum.inr _)) => False

def gS (D : Finset (Finset (Fin v))) (hD : ∀ U ∈ D, U.card = 4) (p r : ℕ) (s : Fin v → Bool) :
    Slot D p → Vx D p r
  | Sum.inl i => Sum.inl (i, s i)
  | Sum.inr (Sum.inl U) => Sum.inr (Sum.inl (U, fun j => s (U.1.orderIsoOfFin (hD U.1 U.2) j).1))
  | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr (Sum.inl j))

def slot (D : Finset (Finset (Fin v))) (p r : ℕ) (i0 : Fin v) : Vx D p r → Slot D p
  | Sum.inl (i, _) => Sum.inl i
  | Sum.inr (Sum.inl (U, _)) => Sum.inr (Sum.inl U)
  | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inr (Sum.inr j)
  | Sum.inr (Sum.inr (Sum.inr _)) => Sum.inl i0

theorem slot_gS (D : Finset (Finset (Fin v))) (hD : ∀ U ∈ D, U.card = 4) (p r : ℕ) (i0 : Fin v)
    (s : Fin v → Bool) (σ : Slot D p) : slot D p r i0 (gS D hD p r s σ) = σ := by
  rcases σ with i | U | j <;> rfl

theorem inS_iff (D : Finset (Finset (Fin v))) (hD : ∀ U ∈ D, U.card = 4) (p r : ℕ) (i0 : Fin v)
    (s : Fin v → Bool) (x : Vx D p r) :
    inS D hD p r s x ↔ gS D hD p r s (slot D p r i0 x) = x := by
  rcases x with ⟨i, c⟩ | ⟨U, t⟩ | j | j
  · simp [inS, gS, slot]
  · simp [inS, gS, slot, funext_iff]
  · simp [inS, gS, slot]
  · simp [inS, gS, slot]

theorem cardFilter (D : Finset (Finset (Fin v))) (hD : ∀ U ∈ D, U.card = 4) (p r : ℕ) (i0 : Fin v)
    (s : Fin v → Bool) :
    (univ.filter (inS D hD p r s)).card = Fintype.card (Slot D p) := by
  have : univ.filter (inS D hD p r s) = univ.image (gS D hD p r s) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨slot D p r i0 x, (inS_iff D hD p r i0 s x).mp h⟩
    · rintro ⟨σ, rfl⟩
      rw [inS_iff D hD p r i0, slot_gS]
  rw [this, Finset.card_image_of_injective _
    (Function.LeftInverse.injective (slot_gS D hD p r i0 s)), Finset.card_univ]

theorem cardSlot (D : Finset (Finset (Fin v))) (p : ℕ) :
    Fintype.card (Slot D p) = v + (D.card + p) := by
  simp [Fintype.card_sum]

theorem cardVx (D : Finset (Finset (Fin v))) (p r : ℕ) :
    Fintype.card (Vx D p r) = 2 * v + (16 * D.card + (p + r)) := by
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

theorem indep (D : Finset (Finset (Fin v))) (hD : ∀ U ∈ D, U.card = 4) (p r : ℕ) (i0 : Fin v)
    (B : Finset (Vx D p r)) (hB : B.card = Fintype.card (Slot D p)) (h2 : 2 ≤ B.card)
    (hcompat : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ s, inS D hD p r s x ∧ inS D hD p r s y) :
    ∃ s, B = univ.filter (inS D hD p r s) := by
  have nodead : ∀ j, (Sum.inr (Sum.inr (Sum.inr j)) : Vx D p r) ∉ B := by
    intro j hj
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (show 1 < B.card by omega) (Sum.inr (Sum.inr (Sum.inr j)))
    obtain ⟨s, h1, _⟩ := hcompat _ hj y hy hne.symm
    exact h1
  have hinj : Set.InjOn (slot D p r i0) B := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨s, h1, h2⟩ := hcompat x hx y hy hne
    rcases x with ⟨i, c⟩ | ⟨U, t⟩ | j | j <;> rcases y with ⟨i', c'⟩ | ⟨U', t'⟩ | j' | j' <;>
      first
      | exact absurd hx (nodead _)
      | exact absurd hy (nodead _)
      | (simp [slot] at hxy; done)
      | skip
    · simp only [slot, Sum.inl.injEq] at hxy
      subst hxy
      simp only [inS] at h1 h2
      exact hne (by rw [← h1, ← h2])
    · simp only [slot, Sum.inr.injEq, Sum.inl.injEq] at hxy
      subst hxy
      simp only [inS] at h1 h2
      have : t = t' := funext (fun j => (h1 j).symm.trans (h2 j))
      exact hne (by rw [this])
    · simp only [slot, Sum.inr.injEq] at hxy
      subst hxy
      exact hne rfl
  have himg : B.image (slot D p r i0) = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hB]
  have hsur : ∀ σ, ∃ x ∈ B, slot D p r i0 x = σ := by
    intro σ
    have := Finset.mem_univ σ
    rw [← himg] at this
    exact Finset.mem_image.mp this
  have hvar : ∀ i, ∃ c, (Sum.inl (i, c) : Vx D p r) ∈ B := by
    intro i
    obtain ⟨x, hx, hs⟩ := hsur (Sum.inl i)
    rcases x with ⟨i', c⟩ | ⟨U, t⟩ | j | j
    · simp only [slot, Sum.inl.injEq] at hs
      subst hs
      exact ⟨c, hx⟩
    · simp [slot] at hs
    · simp [slot] at hs
    · exact absurd hx (nodead j)
  choose s hs using hvar
  refine ⟨s, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases x with ⟨i, c⟩ | ⟨U, t⟩ | j | j
    · have := hinj hx (hs i) rfl
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
      simp only [inS]
      exact this.symm
    · simp only [inS]
      intro j
      obtain ⟨s', h1, h2⟩ := hcompat _ hx _ (hs (U.1.orderIsoOfFin (hD U.1 U.2) j).1) (by simp)
      simp only [inS] at h1 h2
      rw [← h2, h1 j]
    · simp only [inS]
    · exact absurd hx (nodead j)
  · rw [cardFilter D hD p r i0, hB]

theorem graph (D : Finset (Finset (Fin v))) (hD : ∀ U ∈ D, U.card = 4)
    (hDu : ∀ X ∈ (Finset.univ : Finset (Fin v)).powersetCard 3, ∃! U : Finset (Fin v), U ∈ D ∧ X ⊆ U)
    (i0 : Fin v) (k : ℕ) (hk : v + 15 * D.card ≤ k + 1) (hD1 : 1 ≤ D.card) (hk2 : 2 ≤ k) :
    ∃ (enc : (Fin v → Bool) ↪ Finset (Fin (2*k+1))) (live : Finset (Fin (2*k+1))),
      live.card = 16 * D.card ∧
      (∀ B : Finset (Fin (2*k+1)), (B.card = k ∧ ∀ e : Finset (Fin (2*k+1)), e.card = 2 →
          (∀ s, ¬ e ⊆ enc s) → ¬ e ⊆ B) ↔ ∃ s, enc s = B) ∧
      (∀ X ∈ (Finset.univ : Finset (Fin v)).powersetCard 3, ∀ pat : Fin v → Bool,
        ∃ bad ⊆ live, bad.card ≤ 2 ∧
          ∀ s : Fin v → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad) := by
  obtain ⟨p, hp⟩ : ∃ p, p = k - v - D.card := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = k + 1 - v - 15 * D.card := ⟨_, rfl⟩
  have hcard : Fintype.card (Vx D p r) = 2*k+1 := by
    rw [cardVx]
    omega
  have hslot : Fintype.card (Slot D p) = k := by
    rw [cardSlot]
    omega
  obtain ⟨e⟩ : Nonempty (Vx D p r ≃ Fin (2*k+1)) := ⟨Fintype.equivFinOfCardEq hcard⟩
  obtain ⟨encF, hencF⟩ : ∃ encF : (Fin v → Bool) → Finset (Fin (2*k+1)),
      encF = fun s => (univ.filter (inS D hD p r s)).map e.toEmbedding := ⟨_, rfl⟩
  have memEnc : ∀ s x, x ∈ encF s ↔ inS D hD p r s (e.symm x) := by
    intro s x
    rw [hencF]
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
  have memEnc' : ∀ s y, e y ∈ encF s ↔ inS D hD p r s y := by
    intro s y
    rw [memEnc, Equiv.symm_apply_apply]
  have hinj : Function.Injective encF := by
    intro s s' h
    funext i
    have h1 : e (Sum.inl (i, s i)) ∈ encF s := (memEnc' s _).mpr (by simp only [inS])
    rw [h] at h1
    have h2 := (memEnc' s' _).mp h1
    simp only [inS] at h2
    exact h2.symm
  have hcardEnc : ∀ s, (encF s).card = k := by
    intro s
    rw [hencF]
    simp only [Finset.card_map]
    rw [cardFilter D hD p r i0, hslot]
  obtain ⟨live, hlive⟩ : ∃ live : Finset (Fin (2*k+1)),
      live = (univ : Finset ({U // U ∈ D} × (Fin 4 → Bool))).image
        (fun A => e (Sum.inr (Sum.inl A))) := ⟨_, rfl⟩
  refine ⟨⟨encF, hinj⟩, live, ?_, ?_, ?_⟩
  · rw [hlive, Finset.card_image_of_injective]
    · simp [Fintype.card_prod]
      ring
    · intro A A' h
      have := e.injective h
      simpa using this
  · intro B
    simp only [Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hBk, hN⟩
      obtain ⟨B', hB'⟩ : ∃ B' : Finset (Vx D p r), B' = B.map e.symm.toEmbedding := ⟨_, rfl⟩
      have memB' : ∀ x, x ∈ B' ↔ e x ∈ B := by
        intro x
        rw [hB']
        simp only [Finset.mem_map_equiv, Equiv.symm_symm]
      have hB'k : B'.card = k := by
        rw [hB', Finset.card_map, hBk]
      obtain ⟨s, hs⟩ := indep D hD p r i0 B' (by rw [hB'k, hslot]) (by omega) (by
        intro x hx y hy hne
        by_contra hcon
        push Not at hcon
        apply hN {e x, e y} (Finset.card_pair (fun h => hne (e.injective h)))
        · intro s hsub
          have hx' := (memEnc' s x).mp (hsub (Finset.mem_insert_self _ _))
          have hy' := (memEnc' s y).mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          exact hcon s hx' hy'
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (memB' x).mp hx
          · exact (memB' y).mp hy)
      refine ⟨s, ?_⟩
      ext x
      rw [memEnc]
      have : e.symm x ∈ B' ↔ x ∈ B := by rw [memB', Equiv.apply_symm_apply]
      rw [← this, hs, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
    · rintro ⟨s, rfl⟩
      exact ⟨hcardEnc s, fun e' _ h => h s⟩
  · intro X hX pat
    simp only [Function.Embedding.coeFn_mk]
    have hX3 : X.card = 3 := (Finset.mem_powersetCard.mp hX).2
    obtain ⟨U, ⟨hUD, hXU⟩, -⟩ := hDu X hX
    have hU4 := hD U hUD
    have hsd : (U \ X).card = 1 := by
      rw [Finset.card_sdiff_of_subset hXU, hU4, hX3]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hsd
    have honly : ∀ x ∈ U, x ∉ X → x = i := by
      intro x hxU hxX
      have : x ∈ U \ X := Finset.mem_sdiff.mpr ⟨hxU, hxX⟩
      rw [hi] at this
      exact Finset.mem_singleton.mp this
    obtain ⟨tt, htt⟩ : ∃ tt : Bool → Fin 4 → Bool, tt = fun c j =>
        if (U.orderIsoOfFin hU4 j).1 ∈ X then pat (U.orderIsoOfFin hU4 j).1 else c := ⟨_, rfl⟩
    obtain ⟨vtx, hvtx⟩ : ∃ vtx : Bool → Fin (2*k+1),
        vtx = fun c => e (Sum.inr (Sum.inl (⟨U, hUD⟩, tt c))) := ⟨_, rfl⟩
    have hmem : ∀ c s, vtx c ∈ encF s ↔ ∀ j : Fin 4, s (U.orderIsoOfFin hU4 j).1 = tt c j := by
      intro c s
      rw [hvtx, memEnc']
      simp only [inS]
    refine ⟨{vtx true, vtx false}, ?_, Finset.card_le_two, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [hlive]
      rcases hx with rfl | rfl
      · rw [hvtx]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      · rw [hvtx]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · intro s
      constructor
      · intro h
        have hin : vtx (s i) ∈ encF s := by
          rw [hmem]
          intro j
          rw [htt]
          by_cases hj : (U.orderIsoOfFin hU4 j).1 ∈ X
          · simp only [hj, ite_true]
            exact h _ hj
          · simp only [hj, ite_false]
            rw [honly _ (U.orderIsoOfFin hU4 j).2 hj]
        rw [Finset.not_disjoint_iff]
        refine ⟨vtx (s i), hin, ?_⟩
        cases s i <;> simp
      · intro h
        rw [Finset.not_disjoint_iff] at h
        obtain ⟨x, hx1, hx2⟩ := h
        have : ∃ c, vtx c ∈ encF s := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · exact ⟨true, hx1⟩
          · exact ⟨false, hx1⟩
        obtain ⟨c, hc⟩ := this
        rw [hmem] at hc
        intro x hx
        have h1 := hc ((U.orderIsoOfFin hU4).symm ⟨x, hXU hx⟩)
        rw [htt] at h1
        simp only [OrderIso.apply_symm_apply, hx, ite_true] at h1
        exact h1

theorem design_card (D : Finset (Finset (Fin v))) (hD : ∀ U ∈ D, U.card = 4)
    (hDu : ∀ X ∈ (Finset.univ : Finset (Fin v)).powersetCard 3, ∃! U : Finset (Fin v), U ∈ D ∧ X ⊆ U) :
    ((Finset.univ : Finset (Fin v)).powersetCard 3).card = 4 * D.card := by
  have := Finset.card_mul_eq_card_mul (s := (Finset.univ : Finset (Fin v)).powersetCard 3) (t := D)
    (fun X U => X ⊆ U) (m := 1) (n := 4) (by
      intro X hX
      obtain ⟨U, ⟨hUD, hXU⟩, hu⟩ := hDu X hX
      rw [Finset.card_eq_one]
      refine ⟨U, ?_⟩
      ext U'
      rw [Finset.mem_bipartiteAbove, Finset.mem_singleton]
      constructor
      · intro h
        exact hu U' h
      · rintro rfl
        exact ⟨hUD, hXU⟩) (by
      intro U hU
      have : Finset.bipartiteBelow (fun X U => X ⊆ U) ((Finset.univ : Finset (Fin v)).powersetCard 3) U
          = U.powersetCard 3 := by
        ext X
        rw [Finset.mem_bipartiteBelow, Finset.mem_powersetCard, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨-, h3⟩, hs⟩
          exact ⟨hs, h3⟩
        · rintro ⟨hs, h3⟩
          exact ⟨⟨Finset.subset_univ _, h3⟩, hs⟩
      rw [this, Finset.card_powersetCard, hD U hU]
      rfl)
  omega

theorem choose_ge (v : ℕ) (hv : 4 ≤ v) : v ≤ Nat.choose v 3 := by
  induction v, hv using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h : (n+1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ' n 2
    have : 0 < Nat.choose n 2 := Nat.choose_pos (by omega)
    omega

theorem sqs (u : ℕ) :
    ∃ D : Finset (Finset (Fin (2^u))), (∀ U ∈ D, U.card = 4) ∧
      ∀ X ∈ (Finset.univ : Finset (Fin (2^u))).powersetCard 3,
        ∃! U : Finset (Fin (2^u)), U ∈ D ∧ X ⊆ U := by
  have hcard : Fintype.card (Fin (2^u)) = Fintype.card (Fin u → ZMod 2) := by
    simp [ZMod.card]
  obtain ⟨φ⟩ : Nonempty (Fin (2^u) ≃ (Fin u → ZMod 2)) := ⟨Fintype.equivOfCardEq hcard⟩
  have two : ∀ x : Fin u → ZMod 2, x + x = 0 := by
    intro x
    funext i
    exact CharTwo.add_self_eq_zero (x i)
  have eqOf : ∀ x y : Fin u → ZMod 2, x + y = 0 → x = y := by
    intro x y h
    have : x = x + (y + y) := by rw [two y, add_zero]
    rw [this, ← add_assoc, h, zero_add]
  refine ⟨univ.filter (fun U => U.card = 4 ∧ ∑ i ∈ U, φ i = 0),
    fun U hU => (Finset.mem_filter.mp hU).2.1, ?_⟩
  intro X hX
  have hX3 : X.card = 3 := (Finset.mem_powersetCard.mp hX).2
  obtain ⟨w, hw⟩ : ∃ w, w = φ.symm (∑ i ∈ X, φ i) := ⟨_, rfl⟩
  have hφw : φ w = ∑ i ∈ X, φ i := by rw [hw, Equiv.apply_symm_apply]
  have hwX : w ∉ X := by
    intro hwX
    have h1 := Finset.add_sum_erase X (fun i => φ i) hwX
    rw [← hφw] at h1
    have h2 : ∑ i ∈ X.erase w, φ i = 0 := by
      have := congrArg (fun z => φ w + z) h1
      simp only [← add_assoc, two, zero_add] at this
      exact this
    have hc : (X.erase w).card = 2 := by rw [Finset.card_erase_of_mem hwX, hX3]
    obtain ⟨y, z, hyz, he⟩ := Finset.card_eq_two.mp hc
    rw [he, Finset.sum_pair hyz] at h2
    exact hyz (φ.injective (eqOf _ _ h2))
  refine ⟨insert w X, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [Finset.card_insert_of_notMem hwX, hX3], by
    rw [Finset.sum_insert hwX, hφw, two]⟩, Finset.subset_insert _ _⟩, ?_⟩
  rintro U ⟨hUD, hXU⟩
  obtain ⟨-, hU4, hsum⟩ := Finset.mem_filter.mp hUD
  have hsd : (U \ X).card = 1 := by
    rw [Finset.card_sdiff_of_subset hXU, hU4, hX3]
  obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp hsd
  have hw'm : w' ∈ U \ X := by rw [hw']; exact Finset.mem_singleton_self _
  have hU : U = insert w' X := by
    rw [← Finset.sdiff_union_of_subset hXU, hw']
    rfl
  rw [hU, Finset.sum_insert (Finset.mem_sdiff.mp hw'm).2] at hsum
  have : w' = w := by
    apply φ.injective
    rw [hφw]
    exact eqOf _ _ hsum
  rw [hU, this]

theorem rowExists (n : ℕ) (b : Fin n) :
    Nonempty (Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}) := by
  have : Fintype.card {x : Finset (Fin n) // b ∉ x} = 2^(n-1) := by
    rw [Fintype.card_subtype]
    have : (univ.filter (fun x : Finset (Fin n) => b ∉ x)) = (univ.erase b).powerset := by
      ext x
      simp [Finset.subset_erase]
    rw [this, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  exact ⟨(Fintype.equivFinOfCardEq this).symm⟩

theorem powBound (K : ℕ) : K^7 ≤ 2^(7*K+1-1) := by
  have h : K ≤ 2^K := Nat.lt_two_pow_self.le
  calc K^7 ≤ (2^K)^7 := Nat.pow_le_pow_left h 7
    _ = 2^(7*K+1-1) := by
      rw [← pow_mul]
      congr 1
      omega

theorem Lbound (k : ℕ) (hk : 2 ≤ k) (N : Finset (Finset (Fin (2*k+1))))
    (hN : ∀ e ∈ N, e.card = 2) :
    1 + N.card * (k*(k-1) + (k-2)*(k+1)) * ((2*k-1)*(2*k-1-1)) ≤ (2*k+1)^7 := by
  have h1 : N.card ≤ (2*k+1)*(2*k+1) := by
    calc N.card ≤ ((univ : Finset (Fin (2*k+1))).powersetCard 2).card :=
          Finset.card_le_card (fun e he =>
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hN e he⟩)
      _ = Nat.choose (2*k+1) 2 := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ (2*k+1)*(2*k+1) := by
          rw [Nat.choose_two_right]
          exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h2 : k*(k-1) + (k-2)*(k+1) ≤ (2*k+1)*(2*k+1) := by
    have a1 : k*(k-1) ≤ k*k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have a2 : (k-2)*(k+1) ≤ k*(k+1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    nlinarith
  have h3 : (2*k-1)*(2*k-1-1) ≤ (2*k+1)*(2*k+1) := Nat.mul_le_mul (by omega) (by omega)
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have h5 : (2*k+1)^7 =
      (2*k+1)*(2*k+1)*((2*k+1)*(2*k+1))*((2*k+1)*(2*k+1))*(2*k+1) := by ring
  have h6 : 1 ≤ (2*k+1)*(2*k+1)*((2*k+1)*(2*k+1))*((2*k+1)*(2*k+1)) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [h5]
  have h7 := Nat.mul_le_mul_left ((2*k+1)*(2*k+1)*((2*k+1)*(2*k+1))*((2*k+1)*(2*k+1)))
    (show 2 ≤ 2*k+1 by omega)
  omega

end PEqualNP.Outside.L_meta_60507.B

open PEqualNP.Outside.L_meta_60507 in
theorem PEqualNP.Outside.L_meta_60507 : (∀ v : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  4 ≤ v →
  let I := Fin v
  let layer := (Finset.univ : Finset I).powersetCard 3
  let design := ∃ D : Finset (Finset I), (∀ U ∈ D, U.card = 4) ∧
    ∀ X ∈ layer, ∃! U : Finset I, U ∈ D ∧ X ⊆ U
  let realizes := fun (m : Nat) => (
    ∃ k : Nat, 2 ≤ k ∧ 2*k+1 ≤ 8*(m+1) ∧ ∀ n : Nat,
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
  let K := 2*k+1
  let physical := fun (z : Fin P) (F : Fin P → Finset (Fin K))
      (d : Nat) (B : Finset (Fin K)) =>
    B.card = k ∧ ∀ H : Finset (Fin K), H.card = 2 →
      let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P =>
        if j = z then i ∈ B else i ∈ F j)
      valid d (fun x => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card)
  let uniform := fun (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)) =>
    T.card ≤ K^7 ∧ z ∈ T ∧ F z = ∅ ∧ (∀ j ∈ T, j ≠ z → (F j).card = k) ∧
      ∀ j : Fin P, j ∉ T → F j = ∅
  K^7 ≤ P →
    ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K))
      (d : Nat) (enc : (I → Bool) ↪ Finset (Fin K)) (live : Finset (Fin K)),
      uniform T z F ∧ live.card = m ∧ (∀ B, physical z F d B ↔ ∃ s, enc s = B) ∧
      ∀ X ∈ layer, ∀ pat : I → Bool, ∃ bad ⊆ live, bad.card ≤ 2 ∧
        ∀ s : I → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad)
  (∀ m, realizes m → 4*layer.card ≤ m) ∧
    (realizes (4*layer.card) ↔ design) ∧
    ((∃ u : Nat, v = 2^u) → realizes (4*layer.card))) := by
  intro v hv I layer design realizes
  have low : ∀ m, realizes m → 4 * layer.card ≤ m ∧ (m = 4 * layer.card → design) := by
    intro m hm
    obtain ⟨k, hk, hkm, h⟩ := hm
    obtain ⟨row⟩ := B.rowExists (7*(2*k+1)+1) ⟨0, by omega⟩
    obtain ⟨T, z, F, d, enc, live, -, hlive, -, hcov⟩ :=
      h (7*(2*k+1)+1) ⟨0, by omega⟩ row (B.powBound (2*k+1))
    have hcore := A.core (fun s => enc s) live hcov
    rw [hlive] at hcore
    exact hcore
  have real : ∀ D : Finset (Finset (Fin v)), (∀ U ∈ D, U.card = 4) →
      (∀ X ∈ layer, ∃! U : Finset (Fin v), U ∈ D ∧ X ⊆ U) → realizes (4 * layer.card) := by
    classical
    intro D hD hDu
    have hC : layer.card = 4 * D.card := B.design_card D hD hDu
    have hCv : v ≤ layer.card := by
      have h := B.choose_ge v hv
      have h2 : layer.card = Nat.choose v 3 := by
        simp only [layer, I, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨q, hq, hql, hqu⟩ := Nat.exists_prime_lt_and_le_two_mul (2*v + 30*D.card) (by omega)
    have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨k, hkq⟩ : ∃ k, 2*k = q+1 := ⟨(q+1)/2, by omega⟩
    have hq' : Nat.Prime (2*k-1) := by
      rwa [show 2*k-1 = q by omega]
    have hk2 : 2 ≤ k := by omega
    refine ⟨k, hk2, by omega, ?_⟩
    intro n W bit neg raw need keeps valid b P row lo hi block K physical uniform hKP
    obtain ⟨enc, live, hlive, hphys, hcov⟩ :=
      B.graph D hD hDu ⟨0, by omega⟩ k (by omega) (by omega) hk2
    obtain ⟨N, hNdef⟩ : ∃ N : Finset (Finset (Fin (2*k+1))),
        N = Finset.univ.filter (fun e => e.card = 2 ∧ ∀ s, ¬ e ⊆ enc s) := ⟨_, rfl⟩
    have hN : ∀ e ∈ N, e.card = 2 := fun e he => by
      rw [hNdef] at he
      exact (Finset.mem_filter.mp he).2.1
    have hL := B.Lbound k hk2 N hN
    obtain ⟨T, z, F, hT, hz, hFz, hcard, hout, hB⟩ :=
      compiler n b row k hk2 hq' N hN (hL.trans hKP)
    refine ⟨T, z, F,
      (k-1)*(1 + N.card * (k*(k-1) + (k-2)*(k+1)) * ((2*k-1)*(2*k-1-1)))
        - N.card*(k*(k-1))*(k-2)*(2*k-1-1) - (k*(k-1))*(2*k-1-1)*(k+1),
      enc, live, ⟨by rw [hT]; exact hL, hz, hFz, hcard, hout⟩, by rw [hlive]; omega, ?_, hcov⟩
    intro B
    rw [← hphys B]
    constructor
    · rintro ⟨hBk, hw⟩
      refine ⟨hBk, ?_⟩
      have h1 := ((hB B hBk).2).mp hw
      intro e he hns
      exact h1 e (by rw [hNdef]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hns⟩)
    · rintro ⟨hBk, hw⟩
      refine ⟨hBk, ((hB B hBk).2).mpr ?_⟩
      intro e he
      rw [hNdef] at he
      obtain ⟨-, h2, hns⟩ := Finset.mem_filter.mp he
      exact hw e h2 hns
  refine ⟨fun m hm => (low m hm).1, ⟨fun hm => (low _ hm).2 rfl, ?_⟩, ?_⟩
  · rintro ⟨D, hD, hDu⟩
    exact real D hD hDu
  · rintro ⟨u, hu⟩
    subst hu
    obtain ⟨D, hD, hDu⟩ := B.sqs u
    exact real D hD hDu
