import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60802
open scoped Classical
open GraphInversionSeeds GraphSampleDistance
open Finset

abbrev Word (n : ℕ) := Finset (Fin n)
def lowSet {n : ℕ} (C : Word n) := Finset.univ.filter (fun x : Word n => Disjoint x C)
noncomputable def overlap {n : ℕ} (C : Word n) (w : Word n → Nat) := (lowSet C).sum (fun x => min (w x) (w (x∪C)))
noncomputable def fullGap {n : ℕ} (w : Word n → Nat) (f g : Word n → Bool) :=
  (Finset.univ.filter (fun x => f x≠g x)).sum w
def valid {n : ℕ} (D : Nat) (w : Word n → Nat) :=
  ∀ lost : Word n → Nat, (∑x,lost x)<D → keeps (Finset.univ.filter (fun x => lost x<w x)) (∅ : Finset (Edge n)) (id : Fin n → Fin n)

theorem partId {n : ℕ} : GraphPriceCalibration.classes (∅ : Finset (Edge n)) (id : Fin n → Fin n) := by
  intro V; simp

theorem blockId {n : ℕ} (j : Fin n) : Finset.univ.filter (fun i : Fin n => id i = j) = {j} := by
  ext i; simp

theorem fullCriterion {n : ℕ} (w : Word n → Nat) (D : Nat) :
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

def tog {n : ℕ} (t : Fin n) (x : Word n) : Word n := if t ∈ x then x.erase t else insert t x

theorem mem_tog {n : ℕ} (t a : Fin n) (x : Word n) : a ∈ tog t x ↔ (a ∈ x ↔ a ≠ t) := by
  unfold tog; by_cases h : t ∈ x <;> by_cases e : a = t <;> simp_all

theorem tog_tog {n : ℕ} (t : Fin n) (x : Word n) : tog t (tog t x) = x := by
  ext a; simp only [mem_tog]; tauto

theorem tog_comm {n : ℕ} (t i : Fin n) (x : Word n) : tog t (tog i x) = tog i (tog t x) := by
  ext a; simp only [mem_tog]; tauto

theorem tog_self {n : ℕ} (t : Fin n) (x : Word n) : t ∈ tog t x ↔ t ∉ x := by
  simp [mem_tog]

theorem tog_ne {n : ℕ} {t a : Fin n} (h : a ≠ t) (x : Word n) : a ∈ tog t x ↔ a ∈ x := by
  simp [mem_tog, h]

theorem tog_ins {n : ℕ} {t : Fin n} {x : Word n} (h : t ∉ x) : tog t x = insert t x := by
  simp [tog, h]

theorem pairSum {n : ℕ} (t : Fin n) (U : Finset (Word n)) (cl : ∀ x, x ∈ U ↔ tog t x ∈ U) (g : Word n → ℕ) :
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
variable {n : ℕ} (b : Fin n) (s : ℕ) (w : Word n → ℕ)

noncomputable def Mn (x : Word n) := min (w x) (w (tog b x))
noncomputable def Sm := (Finset.univ.filter (fun x : Word n => b ∉ x)).sum (Mn b w)

variable {b s w}

theorem overlapB : overlap {b} w = Sm b w := by
  unfold overlap lowSet Sm Mn
  apply Finset.sum_congr (by ext x; simp)
  intro x hx
  have hb : b ∉ x := by simpa using hx
  rw [tog_ins hb]; congr 2; ext a; simp [or_comm]

theorem twiceM (hw : ∀ x, w x + w (tog b x) = s) (x : Word n) : 2 * Mn b w x ≤ s := by
  have := hw x; unfold Mn; omega

theorem gapOne (_hw : ∀ x, w x + w (tog b x) = s) (Q : Word n → Prop) (cov : ∀ x, Q x ∨ Q (tog b x)) :
    Sm b w ≤ (Finset.univ.filter Q).sum w := by
  rw [Finset.sum_filter, pairSum b Finset.univ (by simp)]
  apply Finset.sum_le_sum; intro x _
  unfold Mn
  rcases cov x with q | q
  · have : min (w x) (w (tog b x)) ≤ w x := min_le_left _ _
    by_cases q' : Q (tog b x) <;> simp [q, q'] <;> omega
  · have : min (w x) (w (tog b x)) ≤ w (tog b x) := min_le_right _ _
    by_cases q' : Q x <;> simp [q, q'] <;> omega

theorem gapClosed (hw : ∀ x, w x + w (tog b x) = s) (Q : Word n → Prop)
    (cl : ∀ x, Q x ↔ Q (tog b x)) (t : Fin n) (tb : t ≠ b) (flip : ∀ x, Q x ↔ ¬ Q (tog t x)) :
    Sm b w ≤ (Finset.univ.filter Q).sum w := by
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
  unfold Sm; change V.sum (Mn b w) ≤ _
  rw [pairSum t V clV]
  apply Finset.sum_le_sum; intro x _
  have h1 := twiceM hw x; have h2 := twiceM hw (tog t x); omega

theorem overlapOther (hw : ∀ x, w x + w (tog b x) = s) (i : Fin n) (ib : i ≠ b) :
    Sm b w ≤ overlap {i} w := by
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
  unfold Sm; change V.sum (Mn b w) ≤ _
  rw [pairSum i V clV]
  have same : V.filter (fun x => i ∉ x) = U.filter (fun x => b ∉ x) := by
    ext x; simp [U, V, and_comm]
  rw [same]
  apply Finset.sum_le_sum; intro x _
  unfold Mn
  have e1 := hw x; have e2 := hw (tog i x)
  rw [tog_comm i b x]
  omega

end pairs

section gaps
variable {n : ℕ} {b : Fin n} {s : ℕ} {w : Word n → ℕ}

theorem gapNotMem (hw : ∀ x, w x + w (tog b x) = s) (i : Fin n) :
    Sm b w ≤ (Finset.univ.filter (fun x : Word n => i ∉ x)).sum w := by
  by_cases ib : i = b
  · subst ib
    have cov : ∀ x : Word n, (i ∉ x) ∨ (i ∉ tog i x) := fun x => by rw [tog_self]; tauto
    convert gapOne hw _ cov using 2 <;> (ext; simp)
  · have cl : ∀ x : Word n, (i ∉ x) ↔ (i ∉ tog b x) := fun x => by rw [tog_ne ib]
    have fl : ∀ x : Word n, (i ∉ x) ↔ ¬ (i ∉ tog i x) := fun x => by rw [tog_self]; tauto
    convert gapClosed hw _ cl i ib fl using 2 <;> (ext; simp)

theorem gapMem (hw : ∀ x, w x + w (tog b x) = s) (i : Fin n) :
    Sm b w ≤ (Finset.univ.filter (fun x : Word n => i ∈ x)).sum w := by
  by_cases ib : i = b
  · subst ib
    have cov : ∀ x : Word n, (i ∈ x) ∨ (i ∈ tog i x) := fun x => by rw [tog_self]; tauto
    convert gapOne hw _ cov using 2 <;> (ext; simp)
  · have cl : ∀ x : Word n, (i ∈ x) ↔ (i ∈ tog b x) := fun x => by rw [tog_ne ib]
    have fl : ∀ x : Word n, (i ∈ x) ↔ ¬ (i ∈ tog i x) := fun x => by rw [tog_self]; tauto
    convert gapClosed hw _ cl i ib fl using 2 <;> (ext; simp)

theorem gapDiff (hw : ∀ x, w x + w (tog b x) = s) (i j : Fin n) (ij : i ≠ j) :
    Sm b w ≤ (Finset.univ.filter (fun x : Word n => (i ∈ x ↔ j ∉ x))).sum w := by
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
    Sm b w ≤ (Finset.univ.filter (fun x : Word n => (i ∈ x ↔ j ∈ x))).sum w := by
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

theorem validIff (hw : ∀ x, w x + w (tog b x) = s) (D : ℕ) : valid D w ↔ D ≤ Sm b w := by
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

theorem S_cols : Sm b (wt b row C H) = ∑ j : Fin P, min (cin C H j) (cout C H j) := by
  unfold Sm Mn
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

theorem bank : ∀ n : Nat,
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
        Nat.Prime (2*k-1) →
        let K := 2*k+1
        ∀ N : Finset (Finset (Fin K)), (∀ e ∈ N, e.card = 2) →
          1 + N.card*(k*(k-1)+(k-2)*(k+1))*((2*k-1)*(2*k-1-1)) ≤ P →
          ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)) (d : Nat),
            T.card = 1 + N.card*(k*(k-1)+(k-2)*(k+1))*((2*k-1)*(2*k-1-1)) ∧ z ∈ T ∧ F z = ∅ ∧
            (∀ j ∈ T, j ≠ z → (F j).card = k) ∧ (∀ j : Fin P, j ∉ T → F j = ∅) ∧
            ∀ B : Finset (Fin K), B.card = k →
              ((∀ H : Finset (Fin K), H.card = 2 →
                let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P =>
                  if j = z then i ∈ B else i ∈ F j)
                valid d (fun x =>
                  (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card)) ↔
                ∀ e ∈ N, ¬ e ⊆ B) := by
  intro n W' bit' neg' raw' need' keeps' valid' b P row lo' hi' block' k hk hq K N hN hLP
  obtain ⟨T, z, F, hT, hz, hFz, hcard, hout, hcnt⟩ := design P k hk hq N hN hLP
  let L := 1 + N.card*(k*(k-1)+(k-2)*(k+1))*((2*k-1)*(2*k-1-1))
  let base := N.card * (k * (k - 1)) * (k - 2) * (2 * k - 1 - 1)
  let bonus := k * (k - 1) * (2 * k - 1 - 1) * (k + 1)
  refine ⟨T, z, F, (k-1)*L-base-bonus, hT, hz, hFz, hcard, hout, ?_⟩
  intro B hB
  let C' : Fin K → Finset (Fin P) := fun i => Finset.univ.filter (fun j : Fin P =>
    if j = z then i ∈ B else i ∈ F j)
  let works' := fun (H : Finset (Fin K)) (d : Nat) => valid' d (fun x =>
    (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block' (C' i))).card)
  suffices main : (∀ H : Finset (Fin K), H.card = 2 → works' H ((k-1)*L-base-bonus)) ↔ ∀ e ∈ N, ¬ e ⊆ B by
    refine Iff.trans ?_ main
    apply forall_congr'; intro H
    apply imp_congr_right; intro _
    apply iff_of_eq
    dsimp only [works', C']
    congr!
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
  have validEq (D : ℕ) (w : W' → ℕ) : valid' D w ↔ L_meta_60802.valid D w := by
    unfold valid' L_meta_60802.valid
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
    simp only [block', blk, lo', hi', L_meta_60802.lo, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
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
    refine (validEq _ _).trans (Iff.trans (iff_of_eq (congrArg (fun w => L_meta_60802.valid d w) ?_)) v)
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
  have bpos : 1 ≤ bonus := bonusPos k hk
  have Lpos : 1 ≤ (k - 1) * L := by
    have : 1 ≤ k - 1 := by omega
    have : 1 ≤ L := by simp only [L]; omega
    nlinarith
  constructor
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

theorem sizeBound (k c : ℕ) (hk : 2 ≤ k) (hc : c ≤ (2*k+1).choose 2) :
    1 + c*(k*(k-1)+(k-2)*(k+1))*((2*k-1)*(2*k-1-1)) ≤ (2*k+1)^7 := by
  have h1 : c ≤ (2*k+1)^2 := hc.trans (Nat.choose_le_pow _ _)
  have h2 : k*(k-1)+(k-2)*(k+1) ≤ (2*k+1)^2 := by
    have a : k*(k-1) ≤ k*(k+1) := Nat.mul_le_mul_left _ (by omega)
    have b : (k-2)*(k+1) ≤ k*(k+1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h3 : (2*k-1)*(2*k-1-1) ≤ (2*k+1)^2 := by
    rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have e : (2*k+1)^7 = ((2*k+1)^2 * (2*k+1)^2 * (2*k+1)^2) * (2*k+1) := by ring
  have pos : 1 ≤ (2*k+1)^2 * (2*k+1)^2 * (2*k+1)^2 :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have big : (2*k+1)^2 * (2*k+1)^2 * (2*k+1)^2 * 2 ≤
      (2*k+1)^2 * (2*k+1)^2 * (2*k+1)^2 * (2*k+1) := Nat.mul_le_mul_left _ (by omega)
  omega

lemma lower {v m : Nat} (E : Finset (Finset (Fin v))) (hE : ∀ X ∈ E, X.card = 2)
    (code : (Fin v → Bool) → Finset (Fin m))
    (henc : ∀ X ∈ E, ∀ a : Fin v → Bool, ∃ B : Finset (Fin m), B.card ≤ 2 ∧
      ∀ s : Fin v → Bool, (∀ i ∈ X, s i = a i) ↔ ¬ Disjoint (code s) B) :
    8 * E.card ≤ 3 * m := by
  have key : ∀ (rows : Fin m → Finset (Fin v → Bool)), (∀ l s, s ∈ rows l ↔ l ∈ code s) →
      8 * E.card ≤ 3 * m := by
    intro rows hr
    let cyl (U : Finset (Fin v)) (p : Fin v → Bool) : Finset (Fin v → Bool) :=
      univ.filter fun s => ∀ i ∈ U, s i = p i
    have mcyl (U p s) : s ∈ cyl U p ↔ ∀ i ∈ U, s i = p i := by simp [cyl]
    have ccyl (U : Finset (Fin v)) (p) : (cyl U p).card = 2 ^ (v - U.card) := by
      let e : ↥(cyl U p) ≃ (↥(Uᶜ) → Bool) :=
        { toFun := fun s i => s.val i.val
          invFun := fun w =>
            ⟨fun i => if hi : i ∈ U then p i else w ⟨i, mem_compl.mpr hi⟩,
              (mcyl _ _ _).mpr fun i hi => dif_pos hi⟩
          left_inv := by
            intro s
            apply Subtype.ext
            funext i
            by_cases hi : i ∈ U
            · simpa only [dif_pos hi] using (((mcyl _ _ _).mp s.property) i hi).symm
            · simp only [dif_neg hi]
          right_inv := by
            intro w
            funext i
            exact dif_neg (mem_compl.mp i.property) }
      simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, card_compl, Fintype.card_fin]
        using Fintype.card_congr e
    let zero : Fin v → Bool := fun _ => false
    let center (l : Fin m) : Fin v → Bool :=
      if h : (rows l).Nonempty then h.choose else zero
    let scope (l : Fin m) : Finset (Fin v) :=
      univ.filter fun i => ∀ s ∈ rows l, s i = center l i
    have hcenter (l : Fin m) (h : (rows l).Nonempty) : center l ∈ rows l := by
      simpa only [center, dif_pos h] using h.choose_spec
    have hrows (l : Fin m) : rows l ⊆ cyl (scope l) (center l) := by
      intro s hs
      apply (mcyl _ _ _).mpr
      intro i hi
      exact (mem_filter.mp hi).2 s hs
    have hscope (l : Fin m) (X : Finset (Fin v)) (p : Fin v → Bool)
        (hne : (rows l).Nonempty) (h : rows l ⊆ cyl X p) : X ⊆ scope l := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, fun s hs => ?_⟩
      exact ((mcyl _ _ _).mp (h hs) i hi).trans
        ((mcyl _ _ _).mp (h (hcenter l hne)) i hi).symm
    let good (l : Fin m) := (rows l).Nonempty ∧ ((scope l).card = 2 ∨ (scope l).card = 3)
    let active (s : Fin v → Bool) : Finset (Fin m) :=
      univ.filter fun l => good l ∧ s ∈ cyl (scope l) (center l)
    have hcover (s : Fin v → Bool) (X : Finset (Fin v)) (hX : X ∈ E) :
        ∃ l ∈ active s, X ⊆ scope l := by
      obtain ⟨B, hB, hmatch⟩ := henc X hX s
      have hsub (l : Fin m) (hl : l ∈ B) : rows l ⊆ cyl X s := by
        intro t ht
        exact (mcyl _ _ _).mpr ((hmatch t).mpr
          (not_disjoint_iff.mpr ⟨l, (hr _ _).mp ht, hl⟩))
      have hxcard := hE X hX
      have hmin (l : Fin m) (hl : l ∈ B) (hne : (rows l).Nonempty) :
          2 ≤ (scope l).card := by
        rw [← hxcard]
        exact card_le_card (hscope l X s hne (hsub l hl))
      by_cases hex : ∃ l ∈ B, (rows l).Nonempty ∧ (scope l).card = 2
      · obtain ⟨l, hl, hne, hc⟩ := hex
        have hs := hscope l X s hne (hsub l hl)
        have heq : X = scope l := eq_of_subset_of_card_le hs (by omega)
        refine ⟨l, mem_filter.mpr ⟨mem_univ _, ⟨hne, Or.inl hc⟩, ?_⟩, hs⟩
        exact (mcyl _ _ _).mpr (fun i hi =>
          ((mcyl _ _ _).mp (hsub l hl (hcenter l hne)) i (heq ▸ hi)).symm)
      obtain ⟨l, hls, hlB⟩ := not_disjoint_iff.mp ((hmatch s).mp (fun _ _ => rfl))
      have hls' : s ∈ rows l := (hr _ _).mpr hls
      have hlne : (rows l).Nonempty := ⟨s, hls'⟩
      have hlarge (k : Fin m) (hk : k ∈ B) (hne : (rows k).Nonempty) :
          3 ≤ (scope k).card := by
        have := hmin k hk hne
        have : (scope k).card ≠ 2 := fun h => hex ⟨k, hk, hne, h⟩
        omega
      have hsv (k : Fin m) : (scope k).card ≤ v := by
        simpa using card_le_card (subset_univ (scope k))
      have hc : (scope l).card = 3 := by
        by_contra hne
        have hlbig := hlarge l hlB hlne
        have hlv := hsv l
        let K := 2 ^ (v - 3)
        have hbound (k : Fin m) (hk : k ∈ B) : (rows k).card ≤ K := by
          by_cases hn : (rows k).Nonempty
          · calc
              (rows k).card ≤ (cyl (scope k) (center k)).card := card_le_card (hrows k)
              _ = 2 ^ (v - (scope k).card) := ccyl _ _
              _ ≤ K := Nat.pow_le_pow_right (by omega) (by have := hlarge k hk hn; omega)
          · simp [not_nonempty_iff_eq_empty.mp hn]
        have hstrict : (rows l).card < K := by
          calc
            (rows l).card ≤ (cyl (scope l) (center l)).card := card_le_card (hrows l)
            _ = 2 ^ (v - (scope l).card) := ccyl _ _
            _ < K := Nat.pow_lt_pow_right (by omega) (by omega)
        have hu : cyl X s ⊆ B.biUnion rows := by
          intro t ht
          obtain ⟨k, hkt, hkB⟩ := not_disjoint_iff.mp ((hmatch t).mp ((mcyl _ _ _).mp ht))
          exact mem_biUnion.mpr ⟨k, hkB, (hr _ _).mpr hkt⟩
        have hpow : 2 ^ (v-2) = 2 * K := by
          have he : v-2 = (v-3)+1 := by omega
          rw [he, pow_succ, Nat.mul_comm]
        have hcontr : 2 * K < 2 * K := calc
          2 * K = (cyl X s).card := by rw [ccyl, hxcard, hpow]
          _ ≤ (B.biUnion rows).card := card_le_card hu
          _ ≤ ∑ k ∈ B, (rows k).card := card_biUnion_le
          _ < ∑ _k ∈ B, K := sum_lt_sum hbound ⟨l, hlB, hstrict⟩
          _ = B.card * K := by simp
          _ ≤ 2 * K := Nat.mul_le_mul_right _ hB
        exact (Nat.lt_irrefl _) hcontr
      exact ⟨l, mem_filter.mpr ⟨mem_univ _, ⟨hlne, Or.inr hc⟩, hrows l hls'⟩,
        hscope l X s hlne (hsub l hlB)⟩
    let cost (s : Fin v → Bool) := ∑ l ∈ active s, 2^(scope l).card
    have havg : ∑ s : Fin v → Bool, cost s ≤ ∑ _s : Fin v → Bool, m := by
      have hcalc : ∑ s : Fin v → Bool, cost s =
          ∑ l : Fin m, ∑ s : Fin v → Bool,
            if good l ∧ s ∈ cyl (scope l) (center l) then 2^(scope l).card else 0 := by
        simp only [cost, active, sum_filter]
        exact sum_comm
      rw [hcalc]
      have hsum (l : Fin m) : (∑ s : Fin v → Bool,
          if good l ∧ s ∈ cyl (scope l) (center l) then 2^(scope l).card else 0) ≤ 2^v := by
        by_cases hg : good l
        · simp only [hg, true_and]
          rw [← sum_filter]
          simp only [filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, ccyl]
          have hle : (scope l).card ≤ v := by
            simpa using card_le_card (subset_univ (scope l))
          rw [← pow_add, Nat.sub_add_cancel hle]
        · simp [hg]
      calc
        _ ≤ ∑ _l : Fin m, 2^v := sum_le_sum (fun l _ => hsum l)
        _ = ∑ _s : Fin v → Bool, m := by
          simp [Fintype.card_fun, Nat.mul_comm]
    have hn : (univ : Finset (Fin v → Bool)).Nonempty := ⟨zero, mem_univ _⟩
    obtain ⟨s, _, hs⟩ := exists_le_of_sum_le hn havg
    have one : ∀ l ∈ active s, 8 * (E.filter (fun X => X ⊆ scope l)).card ≤ 3 * 2^(scope l).card := by
      intro l hl
      have g : good l := (mem_filter.mp hl).2.1
      have le : (E.filter (fun X => X ⊆ scope l)).card ≤ (scope l).card.choose 2 := by
        rw [← card_powersetCard]
        apply card_le_card
        intro X hX
        rw [mem_filter] at hX
        exact mem_powersetCard.mpr ⟨hX.2, hE X hX.1⟩
      rcases g.2 with h | h
      · rw [h] at le ⊢
        have : Nat.choose 2 2 = 1 := by decide
        omega
      · rw [h] at le ⊢
        have : Nat.choose 3 2 = 3 := by decide
        omega
    have cover : E ⊆ (active s).biUnion (fun l => E.filter (fun X => X ⊆ scope l)) := by
      intro X hX
      obtain ⟨l, hl, sub⟩ := hcover s X hX
      exact mem_biUnion.mpr ⟨l, hl, mem_filter.mpr ⟨hX, sub⟩⟩
    calc 8 * E.card ≤ 8 * ∑ l ∈ active s, (E.filter (fun X => X ⊆ scope l)).card :=
          Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
      _ = ∑ l ∈ active s, 8 * (E.filter (fun X => X ⊆ scope l)).card := mul_sum _ _ _
      _ ≤ ∑ l ∈ active s, 3 * 2^(scope l).card := sum_le_sum one
      _ = 3 * cost s := (mul_sum _ _ _).symm
      _ ≤ 3 * m := Nat.mul_le_mul_left _ hs
  exact key (fun l => univ.filter (fun s => l ∈ code s)) (fun l s => by simp)

section tri
variable {w : ℕ}

abbrev T3 (w : ℕ) := {t : Finset (Fin w) // t.card = 3}
abbrev Vt (w : ℕ) := Fin w ⊕ (T3 w × Fin 3 × Bool)
abbrev Tri (w : ℕ) := T3 w × Option (Fin 3)

def el (t : T3 w) (p : Fin 3) : Fin w := t.1.orderEmbOfFin t.2 p

lemma el_inj (t : T3 w) : Function.Injective (el t) := fun a b h => (t.1.orderEmbOfFin t.2).injective h
lemma el_mem (t : T3 w) (p : Fin 3) : el t p ∈ t.1 := orderEmbOfFin_mem _ _ _
lemma el_surj (t : T3 w) (i : Fin w) (hi : i ∈ t.1) : ∃ p, el t p = i := by
  have h : i ∈ (t.1 : Set (Fin w)) := hi
  rw [← range_orderEmbOfFin t.1 t.2] at h
  exact h

def vert (τ : Tri w) (q : Fin 3) : Vt w :=
  match τ.2 with
  | none => Sum.inr (τ.1, q, false)
  | some p => ![Sum.inl (el τ.1 p), Sum.inr (τ.1, p, false), Sum.inr (τ.1, p, true)] q

lemma vert_inj (τ : Tri w) : Function.Injective (vert τ) := by
  obtain ⟨t, o⟩ := τ
  intro a b h
  cases o with
  | none => simpa [vert] using h
  | some p => fin_cases a <;> fin_cases b <;> simp [vert] at h ⊢

lemma share (τ τ' : Tri w) (q1 q2 a b : Fin 3) (ne : q1 ≠ q2) (h1 : vert τ q1 = vert τ' a)
    (h2 : vert τ q2 = vert τ' b) : τ = τ' := by
  obtain ⟨t, o⟩ := τ
  obtain ⟨t', o'⟩ := τ'
  cases o with
  | none =>
    cases o' with
    | none =>
      simp [vert] at h1
      rw [h1.1]
    | some p' =>
      exfalso
      have key : ∀ q c : Fin 3, vert (t, none) q = vert (t', some p') c → q = p' := by
        intro q c h
        fin_cases c <;> simp [vert] at h
        exact h.2
      exact ne ((key q1 a h1).trans (key q2 b h2).symm)
  | some p =>
    cases o' with
    | none =>
      exfalso
      have key : ∀ q c : Fin 3, vert (t, some p) q = vert (t', none) c → q = 1 := by
        intro q c h
        fin_cases q <;> simp [vert] at h ⊢
      exact ne ((key q1 a h1).trans (key q2 b h2).symm)
    | some p' =>
      have key : ∀ q c : Fin 3, q ≠ 0 → vert (t, some p) q = vert (t', some p') c → t = t' ∧ p = p' := by
        intro q c hq h
        fin_cases q <;> fin_cases c <;> simp [vert] at h hq <;> exact h
      have : t = t' ∧ p = p' := by
        by_cases h : q1 = 0
        · exact key q2 b (fun e => ne (h.trans e.symm)) h2
        · exact key q1 a h h1
      rw [this.1, this.2]

lemma cover_vert (hw : 3 ≤ w) (v : Vt w) : ∃ x : Tri w × Fin 3, vert x.1 x.2 = v := by
  rcases v with i | ⟨t, p, b⟩
  · obtain ⟨t, sub, ht⟩ := exists_superset_card_eq (s := ({i} : Finset (Fin w))) (n := 3)
      (by simp) (by simpa using hw)
    obtain ⟨p, hp⟩ := el_surj ⟨t, ht⟩ i (sub (mem_singleton_self i))
    exact ⟨((⟨t, ht⟩, some p), 0), by simp [vert, hp]⟩
  · cases b
    · exact ⟨((t, some p), 1), by simp [vert]⟩
    · exact ⟨((t, some p), 2), by simp [vert]⟩

lemma card_T3 : Fintype.card (T3 w) = w.choose 3 := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

end tri

lemma comb (w : ℕ) (hw : 3 ≤ w) :
  let I := Fin w
  let L := Nat.choose w 3
  let V := w + 6*L
  let J := Fin V
  let M := 32*L
  let Atom := {t : Finset I × Finset I // t.1.card = 3 ∧ t.2 ⊆ t.1}
  ∃ (E : Finset (Finset J)) (root : I ↪ J) (lift : Finset I ↪ (J → Bool)),
    E.card = 12*L ∧ (∀ e ∈ E, e.card = 2) ∧
    (∀ (s : Finset I) (i : I), lift s (root i) = decide (i ∈ s)) ∧
    (∀ (m : Nat) (code : (J → Bool) → Finset (Fin m)),
      (∀ e ∈ E, ∀ a : J → Bool, ∃ bad : Finset (Fin m), bad.card ≤ 2 ∧
        ∀ x : J → Bool, (∀ i ∈ e, x i = a i) ↔ ¬ Disjoint (code x) bad) → M ≤ m) ∧
    ∃ k : Nat, 2 ≤ k ∧ 2*k+1 ≤ 8*(M+1) ∧ Nat.Prime (2*k-1) ∧
      ∃ (N : Finset (Finset (Fin (2*k+1)))) (enc : (J → Bool) ↪ Finset (Fin (2*k+1)))
        (live lock : Finset (Fin (2*k+1))) (pin : Atom ↪ Fin (2*k+1)),
        (∀ e ∈ N, e.card = 2) ∧ live.card = M ∧ lock ⊆ live ∧ lock.card = 18*L ∧
        (∀ B : Finset (Fin (2*k+1)), (B.card = k ∧ ∀ e ∈ N, ¬ e ⊆ B) ↔ ∃ s, enc s = B) ∧
        (∀ e ∈ E, ∀ a : J → Bool, ∃ bad ⊆ live, bad.card = 2 ∧
          ∀ s : J → Bool, (∀ i ∈ e, s i = a i) ↔ ¬ Disjoint (enc s) bad) ∧
        (∀ t : Atom, pin t ∈ live ∧ pin t ∉ lock) ∧
        (∀ B, ((B.card = k ∧ ∀ e ∈ N, ¬ e ⊆ B) ∧ Disjoint B lock) ↔ ∃ s : Finset I, enc (lift s) = B) ∧
        ∀ (s : Finset I) (t : Atom), pin t ∈ enc (lift s) ↔ s ∩ t.val.1 = t.val.2 := by
  intro I L V J M Atom
  have hL : 1 ≤ L := Nat.choose_pos hw
  have cT : Fintype.card (T3 w) = L := card_T3
  have cV : Fintype.card (Vt w) = V := by
    simp only [Vt, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, cT, V]
    ring
  have cTri : Fintype.card (Tri w) = L * 4 := by
    simp only [Tri, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, cT]
  let ev : Vt w ≃ J := Fintype.equivFinOfCardEq cV
  let vj : Tri w → Fin 3 → J := fun τ q => ev (vert τ q)
  have vj_inj (τ) : Function.Injective (vj τ) := fun a b h => vert_inj τ (ev.injective h)
  let edge : Tri w → Fin 3 → Finset J := fun τ p => (univ.erase p).image (vj τ)
  have edge_card (τ p) : (edge τ p).card = 2 := by
    rw [card_image_of_injective _ (vj_inj τ), card_erase_of_mem (mem_univ _)]
    simp
  let E : Finset (Finset J) := univ.image (fun x : Tri w × Fin 3 => edge x.1 x.2)
  have two : ∀ p : Fin 3, ∃ q1 q2 : Fin 3, q1 ≠ q2 ∧ q1 ≠ p ∧ q2 ≠ p := by decide
  have edge_inj : Function.Injective (fun x : Tri w × Fin 3 => edge x.1 x.2) := by
    rintro ⟨τ, p⟩ ⟨τ', p'⟩ h
    change edge τ p = edge τ' p' at h
    obtain ⟨q1, q2, ne, n1, n2⟩ := two p
    have get : ∀ q, q ≠ p → ∃ a, vert τ q = vert τ' a := by
      intro q hq
      have : vj τ q ∈ edge τ' p' := h ▸ mem_image_of_mem _ (mem_erase.mpr ⟨hq, mem_univ _⟩)
      obtain ⟨a, _, ha⟩ := mem_image.mp this
      exact ⟨a, (ev.injective ha).symm⟩
    obtain ⟨a, ha⟩ := get q1 n1
    obtain ⟨b, hb⟩ := get q2 n2
    have : τ = τ' := share τ τ' q1 q2 a b ne ha hb
    subst this
    have : univ.erase p = univ.erase p' := image_injective (vj_inj τ) h
    have : p = p' := (erase_inj univ (mem_univ p)).mp this
    subst this
    rfl
  have Ecard : E.card = 12 * L := by
    rw [card_image_of_injective _ edge_inj, card_univ, Fintype.card_prod, cTri, Fintype.card_fin]
    omega
  have Etwo : ∀ e ∈ E, e.card = 2 := by
    intro e he
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    exact edge_card _ _
  let root : I ↪ J := ⟨fun i => ev (Sum.inl i), fun a b h => Sum.inl_injective (ev.injective h)⟩
  let lf : Finset I → Vt w → Bool := fun s v =>
    match v with
    | Sum.inl i => decide (i ∈ s)
    | Sum.inr x => !x.2.2 && decide (el x.1 x.2.1 ∈ s)
  have lf_inj : Function.Injective (fun (s : Finset I) (j : J) => lf s (ev.symm j)) := by
    intro s s' h
    ext i
    have := congrFun h (ev (Sum.inl i))
    simpa [lf] using this
  let lift : Finset I ↪ (J → Bool) := ⟨_, lf_inj⟩
  have lift_ev (s : Finset I) (v : Vt w) : lift s (ev v) = lf s v := by
    change lf s (ev.symm (ev v)) = lf s v
    rw [ev.symm_apply_apply]
  refine ⟨E, root, lift, Ecard, Etwo, ?_, ?_, ?_⟩
  · intro s i
    exact lift_ev s (Sum.inl i)
  · intro m code h
    have := lower E Etwo code h
    rw [Ecard] at this
    simp only [M]; omega
  obtain ⟨p, hp, plo, phi⟩ := Nat.exists_prime_lt_and_le_two_mul (56 * L) (by omega)
  have podd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k - 1 := ⟨(p + 1) / 2, by omega⟩
  have k2 : 2 ≤ k := by omega
  have kbig : 28 * L + 1 ≤ k := by omega
  refine ⟨k, k2, by simp only [M]; omega, hk ▸ hp, ?_⟩
  let r := k - 4 * L
  let dd := k + 1 - 28 * L
  let Lam := (Tri w × (Fin 3 → Bool)) ⊕ (Fin r ⊕ Fin dd)
  have cW : Fintype.card (Fin 3 → Bool) = 8 := by simp
  have cLive : Fintype.card (Tri w × (Fin 3 → Bool)) = M := by
    rw [Fintype.card_prod, cTri, cW]; simp only [M]; omega
  have cLam : Fintype.card Lam = 2 * k + 1 := by
    simp only [Lam, Fintype.card_sum (α := Tri w × (Fin 3 → Bool)), Fintype.card_sum (α := Fin r),
      cLive, Fintype.card_fin, M, r, dd]
    omega
  let eK : Lam ≃ Fin (2 * k + 1) := Fintype.equivFinOfCardEq cLam
  let lv : Tri w × (Fin 3 → Bool) → Lam := fun x => Sum.inl x
  let fo : Fin r → Lam := fun f => Sum.inr (Sum.inl f)
  let de : Fin dd → Lam := fun f => Sum.inr (Sum.inr f)
  have lv_inj : Function.Injective lv := fun a b h => Sum.inl_injective h
  have fo_inj : Function.Injective fo := fun a b h => Sum.inl_injective (Sum.inr_injective h)
  let wd : (J → Bool) → Tri w → (Fin 3 → Bool) := fun s τ q => s (vj τ q)
  let cd : (J → Bool) → Finset Lam := fun s => univ.image (fun τ => lv (τ, wd s τ)) ∪ univ.image fo
  have mlv (s) (τ : Tri w) (u : Fin 3 → Bool) : lv (τ, u) ∈ cd s ↔ u = wd s τ := by
    simp only [cd, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro (⟨σ, h⟩ | ⟨f, h⟩)
      · have := Prod.mk.inj (lv_inj h)
        rw [← this.2, this.1]
      · cases h
    · intro h
      exact Or.inl ⟨τ, by rw [h]⟩
  have mfo (s) (f : Fin r) : fo f ∈ cd s := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have mde (s) (f : Fin dd) : de f ∉ cd s := by
    simp only [cd, mem_union, mem_image, mem_univ, true_and]
    rintro (⟨σ, h⟩ | ⟨g, h⟩)
    · cases h
    · cases h
  have cases3 (x : Lam) : (∃ y, x = lv y) ∨ (∃ f, x = fo f) ∨ ∃ f, x = de f := by
    rcases x with y | f | f
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr (Or.inl ⟨f, rfl⟩)
    · exact Or.inr (Or.inr ⟨f, rfl⟩)
  have cd_inj : Function.Injective cd := by
    intro s s' h
    funext j
    obtain ⟨⟨τ, q⟩, hx⟩ := cover_vert hw (ev.symm j)
    have : lv (τ, wd s τ) ∈ cd s' := h ▸ (mlv s τ _).mpr rfl
    have := congrFun ((mlv s' τ _).mp this) q
    have e : vj τ q = j := by
      change ev (vert τ q) = j
      rw [hx, ev.apply_symm_apply]
    simpa only [wd, e] using this
  let enc : (J → Bool) ↪ Finset (Fin (2 * k + 1)) :=
    ⟨fun s => (cd s).map eK.toEmbedding, fun s s' h => cd_inj (map_injective _ h)⟩
  have menc (s) (x : Lam) : eK x ∈ enc s ↔ x ∈ cd s := mem_map' eK.toEmbedding
  let conf : Lam → Lam → Prop := fun x y =>
    match x, y with
    | Sum.inl a, Sum.inl b => a.1 = b.1 ∨ ∃ i j, vert a.1 i = vert b.1 j ∧ a.2 i ≠ b.2 j
    | Sum.inr (Sum.inr _), _ => True
    | _, Sum.inr (Sum.inr _) => True
    | _, _ => False
  let N : Finset (Finset (Fin (2 * k + 1))) := univ.filter (fun e => e.card = 2 ∧
    ∃ x y : Lam, x ≠ y ∧ conf x y ∧ e = {eK x, eK y})
  have Ntwo : ∀ e ∈ N, e.card = 2 := fun e he => (mem_filter.mp he).2.1
  have indep (C : Finset Lam) : (∀ e ∈ N, ¬ e ⊆ C.map eK.toEmbedding) ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ conf x y := by
    have mm (x : Lam) : eK x ∈ C.map eK.toEmbedding ↔ x ∈ C := mem_map' eK.toEmbedding
    constructor
    · intro h x hx y hy ne c
      refine h {eK x, eK y} (mem_filter.mpr ⟨mem_univ _, card_pair (fun e => ne (eK.injective e)),
        x, y, ne, c, rfl⟩) ?_
      rw [insert_subset_iff, singleton_subset_iff, mm, mm]
      exact ⟨hx, hy⟩
    · intro h e he sub
      obtain ⟨_, x, y, ne, c, rfl⟩ := (mem_filter.mp he).2
      rw [insert_subset_iff, singleton_subset_iff, mm, mm] at sub
      exact h x sub.1 y sub.2 ne c
  have char (C : Finset Lam) : (C.card = k ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ conf x y) ↔
      ∃ s, cd s = C := by
    constructor
    · rintro ⟨hc, hi⟩
      have nodead : ∀ f, de f ∉ C := by
        intro f hf
        obtain ⟨y, hy, ne⟩ := exists_mem_ne (s := C) (by omega) (de f)
        exact hi (de f) hf y hy ne.symm trivial
      let A : Finset (Tri w × (Fin 3 → Bool)) := univ.filter (fun x => lv x ∈ C)
      let Fo : Finset (Fin r) := univ.filter (fun f => fo f ∈ C)
      have split : C = A.image lv ∪ Fo.image fo := by
        ext x
        rcases cases3 x with ⟨y, rfl⟩ | ⟨f, rfl⟩ | ⟨f, rfl⟩
        · constructor
          · intro h
            exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩))
          · intro h
            rcases mem_union.mp h with h | h
            · obtain ⟨z, hz, e⟩ := mem_image.mp h
              exact e ▸ (mem_filter.mp hz).2
            · obtain ⟨z, _, e⟩ := mem_image.mp h
              cases e
        · constructor
          · intro h
            exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩))
          · intro h
            rcases mem_union.mp h with h | h
            · obtain ⟨z, _, e⟩ := mem_image.mp h
              cases e
            · obtain ⟨z, hz, e⟩ := mem_image.mp h
              exact e ▸ (mem_filter.mp hz).2
        · constructor
          · intro h
            exact absurd h (nodead f)
          · intro h
            rcases mem_union.mp h with h | h
            · obtain ⟨z, _, e⟩ := mem_image.mp h
              cases e
            · obtain ⟨z, _, e⟩ := mem_image.mp h
              cases e
      have dj : Disjoint (A.image lv) (Fo.image fo) := by
        rw [disjoint_left]
        intro x h h'
        obtain ⟨a, _, rfl⟩ := mem_image.mp h
        obtain ⟨b, _, e⟩ := mem_image.mp h'
        cases e
      have total : A.card + Fo.card = k := by
        rw [← card_image_of_injective A lv_inj, ← card_image_of_injective Fo fo_inj,
          ← card_union_of_disjoint dj, ← split, hc]
      have inj : Set.InjOn Prod.fst (A : Set (Tri w × (Fin 3 → Bool))) := by
        intro a ha b hb e
        by_contra ne
        exact hi (lv a) (mem_filter.mp ha).2 (lv b) (mem_filter.mp hb).2 (fun h => ne (lv_inj h))
          (Or.inl e)
      have cA : (A.image Prod.fst).card = A.card := card_image_of_injOn inj
      have le1 : (A.image Prod.fst).card ≤ L * 4 := cTri ▸ card_le_univ _
      have le2 : Fo.card ≤ r := by
        have := card_le_univ Fo
        rwa [Fintype.card_fin] at this
      have allF : Fo = univ := by
        apply eq_of_subset_of_card_le (subset_univ _)
        rw [card_univ, Fintype.card_fin]
        simp only [r] at le2 ⊢; omega
      have allT : A.image Prod.fst = univ := by
        apply eq_of_subset_of_card_le (subset_univ _)
        rw [card_univ, cTri]
        simp only [r] at le2; omega
      have ex : ∀ τ : Tri w, ∃ u : Fin 3 → Bool, lv (τ, u) ∈ C := by
        intro τ
        have : τ ∈ A.image Prod.fst := allT ▸ mem_univ _
        obtain ⟨a, ha, rfl⟩ := mem_image.mp this
        exact ⟨a.2, (mem_filter.mp ha).2⟩
      choose U hU using ex
      choose pick hpick using cover_vert (w := w) hw
      let s : J → Bool := fun j => U (pick (ev.symm j)).1 (pick (ev.symm j)).2
      have hs : ∀ τ, wd s τ = U τ := by
        intro τ
        funext a
        change U (pick (ev.symm (ev (vert τ a)))).1 (pick (ev.symm (ev (vert τ a)))).2 = U τ a
        rw [ev.symm_apply_apply]
        have hv := hpick (vert τ a)
        generalize pick (vert τ a) = x at hv ⊢
        obtain ⟨σ, c⟩ := x
        change U σ c = U τ a
        change vert σ c = vert τ a at hv
        by_contra ne
        by_cases e : σ = τ
        · subst e
          exact ne (by rw [vert_inj σ hv])
        · exact hi (lv (σ, U σ)) (hU σ) (lv (τ, U τ)) (hU τ) (fun h => e (Prod.mk.inj (lv_inj h)).1)
            (Or.inr ⟨c, a, hv, ne⟩)
      refine ⟨s, ?_⟩
      symm
      apply eq_of_subset_of_card_le
      · intro x hx
        rcases cases3 x with ⟨⟨τ, u⟩, rfl⟩ | ⟨f, rfl⟩ | ⟨f, rfl⟩
        · rw [mlv, hs]
          by_contra ne
          exact hi (lv (τ, u)) hx (lv (τ, U τ)) (hU τ) (fun h => ne (Prod.mk.inj (lv_inj h)).2)
            (Or.inl rfl)
        · exact mfo _ _
        · exact absurd hx (nodead f)
      · have : (cd s).card ≤ L * 4 + r := by
          refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
          · exact card_image_le.trans (by rw [card_univ, cTri])
          · exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
        rw [hc]
        simp only [r] at this; omega
    · rintro ⟨s, rfl⟩
      constructor
      · have dj : Disjoint (univ.image (fun τ => lv (τ, wd s τ))) (univ.image fo) := by
          rw [disjoint_left]
          intro x h h'
          obtain ⟨a, _, rfl⟩ := mem_image.mp h
          obtain ⟨b, _, e⟩ := mem_image.mp h'
          cases e
        have i1 : Function.Injective (fun τ => lv (τ, wd s τ)) :=
          fun a b h => (Prod.mk.inj (lv_inj h)).1
        change (univ.image (fun τ => lv (τ, wd s τ)) ∪ univ.image fo).card = k
        rw [card_union_of_disjoint dj, card_image_of_injective _ i1, card_image_of_injective _ fo_inj,
          card_univ, card_univ, cTri, Fintype.card_fin]
        simp only [r]; omega
      · intro x hx y hy ne c
        rcases cases3 x with ⟨⟨τ, u⟩, rfl⟩ | ⟨f, rfl⟩ | ⟨f, rfl⟩
        · rcases cases3 y with ⟨⟨σ, v⟩, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
          · rw [mlv] at hx hy
            change τ = σ ∨ ∃ i j, vert τ i = vert σ j ∧ u i ≠ v j at c
            rcases c with e | ⟨i, j, e, d⟩
            · subst e
              exact ne (by rw [hx, hy])
            · apply d
              rw [hx, hy]
              change s (ev (vert τ i)) = s (ev (vert σ j))
              rw [e]
          · exact c
          · exact mde _ _ hy
        · rcases cases3 y with ⟨⟨σ, v⟩, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
          · exact c
          · exact c
          · exact mde _ _ hy
        · exact mde _ _ hx
  have phys (B : Finset (Fin (2 * k + 1))) : (B.card = k ∧ ∀ e ∈ N, ¬ e ⊆ B) ↔ ∃ s, enc s = B := by
    have back : (B.map eK.symm.toEmbedding).map eK.toEmbedding = B := by
      ext x
      simp [mem_map_equiv]
    have h1 := char (B.map eK.symm.toEmbedding)
    rw [← indep, back, card_map] at h1
    rw [h1]
    apply exists_congr
    intro s
    constructor
    · intro h
      change (cd s).map eK.toEmbedding = B
      rw [h, back]
    · intro h
      apply map_injective eK.toEmbedding
      rw [back]
      exact h
  let live : Finset (Fin (2 * k + 1)) := univ.image (fun x => eK (lv x))
  have live_card : live.card = M := by
    rw [card_image_of_injective _ (fun a b h => lv_inj (eK.injective h)), card_univ, cLive]
  let badW : Finset (Fin 3 → Bool) := univ.filter (fun u => ¬ (u 0 = u 1 ∧ u 2 = false))
  have badW_card : badW.card = 6 := by
    have h : (univ.filter (fun u : Fin 3 → Bool => ¬ (u 0 = u 1 ∧ u 2 = false))).card = 6 := by decide
    convert h
  let lk : (T3 w × Fin 3) × (Fin 3 → Bool) → Fin (2 * k + 1) :=
    fun x => eK (lv ((x.1.1, some x.1.2), x.2))
  have lk_inj : Function.Injective lk := by
    rintro ⟨⟨t, p⟩, u⟩ ⟨⟨t', p'⟩, u'⟩ h
    have := Prod.mk.inj (lv_inj (eK.injective h))
    obtain ⟨h1, h2⟩ := this
    have h3 : t = t' := (Prod.mk.inj h1).1
    have h4 : p = p' := Option.some.inj (Prod.mk.inj h1).2
    subst h3 h4 h2
    rfl
  let lock : Finset (Fin (2 * k + 1)) := (univ ×ˢ badW).image lk
  have lock_sub : lock ⊆ live := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
  have lock_card : lock.card = 18 * L := by
    rw [card_image_of_injective _ lk_inj, card_product, card_univ, Fintype.card_prod, cT,
      Fintype.card_fin, badW_card]
    omega
  have unlocked (a : J → Bool) : Disjoint (enc a) lock ↔
      ∀ (t : T3 w) (p : Fin 3), a (vj (t, some p) 0) = a (vj (t, some p) 1) ∧
        a (vj (t, some p) 2) = false := by
    constructor
    · intro h t p
      by_contra bad
      have h1 : lk ((t, p), wd a (t, some p)) ∈ enc a := (menc _ _).mpr ((mlv _ _ _).mpr rfl)
      have h2 : lk ((t, p), wd a (t, some p)) ∈ lock := by
        refine mem_image_of_mem _ (mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
        exact bad
      exact disjoint_left.mp h h1 h2
    · intro h
      rw [disjoint_right]
      intro x hx hx'
      obtain ⟨⟨⟨t, p⟩, u⟩, hy, rfl⟩ := mem_image.mp hx
      have bad := (mem_filter.mp (mem_product.mp hy).2).2
      have e : u = wd a (t, some p) := (mlv _ _ _).mp ((menc _ _).mp hx')
      subst e
      exact bad (h t p)
  have lift_unlocked (s : Finset I) : Disjoint (enc (lift s)) lock := by
    rw [unlocked]
    intro t p
    simp only [vj, lift_ev]
    simp [vert, lf]
  have unlocked_lift (a : J → Bool) (h : Disjoint (enc a) lock) : ∃ s : Finset I, lift s = a := by
    rw [unlocked] at h
    refine ⟨univ.filter (fun i => a (ev (Sum.inl i)) = true), ?_⟩
    funext j
    obtain ⟨v, rfl⟩ := ev.surjective j
    rw [lift_ev]
    have mem (i : I) : decide (i ∈ univ.filter (fun i => a (ev (Sum.inl i)) = true)) =
        a (ev (Sum.inl i)) := by
      cases hh : a (ev (Sum.inl i)) <;> simp [hh]
    rcases v with i | ⟨t, p, b⟩
    · exact mem i
    · have hh := h t p
      have e0 : vj (t, some p) 0 = ev (Sum.inl (el t p)) := rfl
      have e1 : vj (t, some p) 1 = ev (Sum.inr (t, p, false)) := rfl
      have e2 : vj (t, some p) 2 = ev (Sum.inr (t, p, true)) := rfl
      rw [e0, e1, e2] at hh
      cases b
      · change (!false && decide (el t p ∈ univ.filter (fun i => a (ev (Sum.inl i)) = true))) = _
        rw [mem, Bool.not_false, Bool.true_and]
        exact hh.1
      · change (!true && decide (el t p ∈ univ.filter (fun i => a (ev (Sum.inl i)) = true))) = _
        rw [Bool.not_true, Bool.false_and]
        exact hh.2.symm
  let tr : Atom → T3 w := fun t => ⟨t.1.1, t.2.1⟩
  let pat : Atom → (Fin 3 → Bool) := fun t q => decide (el (tr t) q ∈ t.1.2)
  let pn : Atom → Fin (2 * k + 1) := fun t => eK (lv ((tr t, none), pat t))
  have pn_inj : Function.Injective pn := by
    intro a b h
    have := Prod.mk.inj (lv_inj (eK.injective h))
    obtain ⟨h1, h2⟩ := this
    have h3 : tr a = tr b := (Prod.mk.inj h1).1
    have h4 : a.1.1 = b.1.1 := congrArg Subtype.val h3
    have sub : ∀ x y : Atom, tr x = tr y → pat x = pat y → x.1.2 ⊆ y.1.2 := by
      intro x y e1 e2 i hi
      obtain ⟨q, hq⟩ := el_surj (tr x) i (x.2.2 hi)
      have := congrFun e2 q
      simp only [pat, ← e1, hq] at this
      exact of_decide_eq_true (this ▸ decide_eq_true hi)
    apply Subtype.ext
    exact Prod.ext h4 (Subset.antisymm (sub a b h3 h2) (sub b a h3.symm h2.symm))
  let pin : Atom ↪ Fin (2 * k + 1) := ⟨pn, pn_inj⟩
  refine ⟨N, enc, live, lock, pin, Ntwo, live_card, lock_sub, lock_card, phys, ?_, ?_, ?_, ?_⟩
  · intro e he a
    obtain ⟨⟨τ, p⟩, _, rfl⟩ := mem_image.mp he
    have two_words : ∀ (p : Fin 3) (g : Fin 3 → Bool),
        (univ.filter (fun u : Fin 3 → Bool => ∀ q, q ≠ p → u q = g q)).card = 2 := by decide
    let G : Finset (Fin 3 → Bool) := univ.filter (fun u => ∀ q, q ≠ p → u q = wd a τ q)
    have Gcard : G.card = 2 := by
      have h := two_words p (wd a τ)
      convert h
    refine ⟨G.image (fun u => eK (lv (τ, u))), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, _, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
    · rw [card_image_of_injective _ (fun u v h => (Prod.mk.inj (lv_inj (eK.injective h))).2), Gcard]
    · intro s
      have lhs : (∀ i ∈ edge τ p, s i = a i) ↔ wd s τ ∈ G := by
        simp only [G, mem_filter, mem_univ, true_and]
        constructor
        · intro h q hq
          exact h _ (mem_image_of_mem _ (mem_erase.mpr ⟨hq, mem_univ _⟩))
        · intro h i hi
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hi
          exact h q (mem_erase.mp hq).1
      rw [lhs, not_disjoint_iff]
      constructor
      · intro h
        exact ⟨eK (lv (τ, wd s τ)), (menc _ _).mpr ((mlv _ _ _).mpr rfl), mem_image_of_mem _ h⟩
      · rintro ⟨x, hx, hx'⟩
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hx'
        have e : u = wd s τ := (mlv _ _ _).mp ((menc _ _).mp hx)
        exact e ▸ hu
  · intro t
    refine ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, ?_⟩
    intro h
    obtain ⟨y, _, e⟩ := mem_image.mp h
    have := (Prod.mk.inj (Prod.mk.inj (lv_inj (eK.injective e))).1).2
    cases this
  · intro B
    rw [phys]
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩
      obtain ⟨s, rfl⟩ := unlocked_lift a h
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨⟨_, rfl⟩, lift_unlocked s⟩
  · intro s t
    change eK (lv ((tr t, none), pat t)) ∈ enc (lift s) ↔ _
    rw [menc, mlv]
    have e : wd (lift s) (tr t, none) = fun q => decide (el (tr t) q ∈ s) := by
      funext q
      change lift s (ev (Sum.inr (tr t, q, false))) = _
      rw [lift_ev]
      simp [lf]
    rw [e]
    constructor
    · intro h
      ext i
      rw [mem_inter]
      constructor
      · rintro ⟨hs, ht⟩
        obtain ⟨q, hq⟩ := el_surj (tr t) i ht
        have := congrFun h q
        simp only [pat, hq] at this
        exact of_decide_eq_true (this.symm ▸ decide_eq_true hs)
      · intro hi
        have ht : i ∈ t.1.1 := t.2.2 hi
        obtain ⟨q, hq⟩ := el_surj (tr t) i ht
        have := congrFun h q
        simp only [pat, hq] at this
        exact ⟨of_decide_eq_true (this ▸ decide_eq_true hi), ht⟩
    · intro h
      funext q
      simp only [pat, decide_eq_decide]
      rw [← h, mem_inter]
      exact ⟨fun x => x.1, fun x => ⟨x, el_mem (tr t) q⟩⟩

end PEqualNP.Outside.L_meta_60802

open PEqualNP PEqualNP.Outside.L_meta_60802 in
theorem PEqualNP.Outside.L_meta_60802 : ∀ w : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  3 ≤ w →
  let I := Fin w
  let L := Nat.choose w 3
  let V := w + 6*L
  let J := Fin V
  let M := 32*L
  let Atom := {t : Finset I × Finset I // t.1.card = 3 ∧ t.2 ⊆ t.1}
  ∃ (E : Finset (Finset J)) (root : I ↪ J) (lift : Finset I ↪ (J → Bool)),
    E.card = 12*L ∧ (∀ e ∈ E, e.card = 2) ∧
    (∀ (s : Finset I) (i : I), lift s (root i) = decide (i ∈ s)) ∧
    (∀ (m : Nat) (code : (J → Bool) → Finset (Fin m)),
      (∀ e ∈ E, ∀ a : J → Bool, ∃ bad : Finset (Fin m), bad.card ≤ 2 ∧
        ∀ x : J → Bool, (∀ i ∈ e, x i = a i) ↔ ¬ Disjoint (code x) bad) → M ≤ m) ∧
    ∃ k : Nat, 2 ≤ k ∧ 2*k+1 ≤ 8*(M+1) ∧ ∀ n : Nat,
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
  let valid := fun (D : Nat) (mass : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < mass x))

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
    ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)) (d : Nat)
      (enc : (J → Bool) ↪ Finset (Fin K)) (live lock : Finset (Fin K)) (pin : Atom ↪ Fin K),
      uniform T z F ∧ live.card = M ∧ lock ⊆ live ∧ lock.card = 18*L ∧
      (∀ B, physical z F d B ↔ ∃ s, enc s = B) ∧
      (∀ e ∈ E, ∀ a : J → Bool, ∃ bad ⊆ live, bad.card = 2 ∧
        ∀ s : J → Bool, (∀ i ∈ e, s i = a i) ↔ ¬ Disjoint (enc s) bad) ∧
      (∀ t : Atom, pin t ∈ live ∧ pin t ∉ lock) ∧
      (∀ B, (physical z F d B ∧ Disjoint B lock) ↔ ∃ s : Finset I, enc (lift s) = B) ∧
      ∀ (s : Finset I) (t : Atom), pin t ∈ enc (lift s) ↔ s ∩ t.val.1 = t.val.2 := by
  intro w hw I L V J M Atom
  obtain ⟨E, root, lift, h1, h2, h3, h4, k, k2, kM, hp, N, enc, live, lock, pin, Ntwo, c1, c2, c3,
    phys, cl, pins, locked, hpin⟩ := comb w hw
  refine ⟨E, root, lift, ?_, h2, ?_, ?_, k, k2, kM, ?_⟩
  · exact h1
  · intro s i
    convert h3 s i
  · intro m code h
    apply h4 m code
    intro e he a
    obtain ⟨bad, hb, hc⟩ := h e he a
    exact ⟨bad, hb, hc⟩
  intro n W bit neg raw need keeps valid b P row lo hi block K physical uniform hKP
  have Nle : N.card ≤ (2*k+1).choose 2 := by
    have sub : N ⊆ Finset.univ.powersetCard 2 := fun e he =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Ntwo e he⟩
    have := Finset.card_le_card sub
    rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
  have size := sizeBound k N.card k2 Nle
  obtain ⟨T, z, F, d, hT, hz, hFz, hcard, hout, good⟩ :=
    bank n b row k k2 hp N Ntwo (size.trans hKP)
  have phys' : ∀ B : Finset (Fin K), physical z F d B ↔ (B.card = k ∧ ∀ e ∈ N, ¬ e ⊆ B) := by
    intro B
    apply and_congr_right
    intro hB
    have g := good B hB
    refine Iff.trans ?_ g
    apply forall_congr'; intro H
    apply imp_congr_right; intro _
    apply iff_of_eq
    dsimp only [valid, keeps, need, raw, neg, bit, block, lo, hi]
  refine ⟨T, z, F, d, enc, live, lock, pin, ⟨hT ▸ size, hz, hFz, hcard, hout⟩, c1, c2, c3,
    fun B => (phys' B).trans (phys B), ?_, pins, fun B => ?_, ?_⟩
  · intro e he a
    obtain ⟨bad, s1, s2, s3⟩ := cl e he a
    exact ⟨bad, s1, s2, s3⟩
  · rw [phys' B]
    exact locked B
  · intro s t
    convert hpin s t
