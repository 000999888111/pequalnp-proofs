import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2397

open Finset

def GoodZ (k : ℕ) (z : Fin (2*k) → ℤ) : Prop :=
  (∀ i, -1 ≤ z i ∧ z i ≤ 1) ∧ ∑ i, z i = 0 ∧
    ∀ P : Finset (Fin (2*k)), ∑ i ∈ P, z i ≤ (k : ℤ) - 1

def EncP (k g r : ℕ) (Acc : (Fin (2*k) → ℤ) → Prop) : Prop :=
  ∃ (N : ℕ) (label : Fin r → Fin (2*k)) (src dst : Fin r → Fin N)
      (shift : Fin r → ℤ) (bound : Fin N → Fin N → Option ℤ) (part : Fin r → Fin g),
      Function.Surjective label ∧ Function.Surjective part ∧
      (∀ a b', part a = part b' ↔ Relation.EqvGen
        (fun u v => ∃ t : Fin r, src t = u ∧ dst t = v) (src a) (src b')) ∧
      ∀ z, Acc z ↔ ∃ H : Fin N → ℤ,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ a, z (label a) = shift a + H (dst a) - H (src a)

lemma encP_congr {k g r : ℕ} {A B : (Fin (2*k) → ℤ) → Prop} (h : ∀ z, A z ↔ B z)
    (hA : EncP k g r A) : EncP k g r B := by
  obtain ⟨N, label, src, dst, shift, bound, part, h1, h2, h3, h4⟩ := hA
  exact ⟨N, label, src, dst, shift, bound, part, h1, h2, h3, fun z => (h z).symm.trans (h4 z)⟩

def omin : Option ℤ → Option ℤ → Option ℤ
  | none, y => y
  | some a, none => some a
  | some a, some b => some (min a b)

lemma omin_some {x y : Option ℤ} {c : ℤ} (h : omin x y = some c) : x = some c ∨ y = some c := by
  match x, y, h with
  | none, y, h => exact Or.inr h
  | some a, none, h => exact Or.inl h
  | some a, some b, h =>
    simp only [omin, Option.some.injEq] at h
    rcases min_choice a b with h' | h'
    · left; rw [← h, h']
    · right; rw [← h, h']

lemma om_l {x y : Option ℤ} {b : ℤ} (hx : ∃ c, x = some c ∧ c ≤ b) :
    ∃ c, omin x y = some c ∧ c ≤ b := by
  obtain ⟨c, rfl, hc⟩ := hx
  cases y with
  | none => exact ⟨c, rfl, hc⟩
  | some d => exact ⟨min c d, rfl, (min_le_left _ _).trans hc⟩

lemma om_r {x y : Option ℤ} {b : ℤ} (hy : ∃ c, y = some c ∧ c ≤ b) :
    ∃ c, omin x y = some c ∧ c ≤ b := by
  obtain ⟨c, rfl, hc⟩ := hy
  cases x with
  | none => exact ⟨c, rfl, hc⟩
  | some d => exact ⟨min d c, rfl, (min_le_right _ _).trans hc⟩

lemma om_b {x : Option ℤ} {b : ℤ} (h : x = some b) : ∃ c, x = some c ∧ c ≤ b := ⟨b, h, le_rfl⟩

lemma ext_of {N : Type*} {H : N → ℤ} {bound : N → N → Option ℤ}
    (hb : ∀ u v c, bound u v = some c → H v - H u ≤ c) {u v : N} {a : ℤ}
    (h : ∃ c, bound u v = some c ∧ c ≤ a) : H v - H u ≤ a := by
  obtain ⟨c, h1, h2⟩ := h
  exact (hb u v c h1).trans h2

lemma eqv_map {α β : Type*} (f : α → β) {r : α → α → Prop} {s : β → β → Prop}
    (h : ∀ a b, r a b → s (f a) (f b)) {a b : α} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) := by
  induction hab with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (h x y hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma encP_of_types {k g : ℕ} {Acc : (Fin (2*k) → ℤ) → Prop} {Nd E : Type} [Fintype Nd] [Fintype E]
    (label : E → Fin (2*k)) (src dst : E → Nd) (shift : E → ℤ) (bound : Nd → Nd → Option ℤ)
    (part : E → Fin g) (h1 : Function.Surjective label) (h2 : Function.Surjective part)
    (h3 : ∀ a b', part a = part b' ↔ Relation.EqvGen
        (fun u v => ∃ t : E, src t = u ∧ dst t = v) (src a) (src b'))
    (h4 : ∀ z, Acc z ↔ ∃ H : Nd → ℤ,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ a, z (label a) = shift a + H (dst a) - H (src a)) :
    EncP k g (Fintype.card E) Acc := by
  classical
  let eN := Fintype.equivFin Nd
  let eE := Fintype.equivFin E
  refine ⟨Fintype.card Nd, fun a => label (eE.symm a), fun a => eN (src (eE.symm a)),
    fun a => eN (dst (eE.symm a)), fun a => shift (eE.symm a),
    fun u v => bound (eN.symm u) (eN.symm v), fun a => part (eE.symm a), ?_, ?_, ?_, ?_⟩
  · exact h1.comp eE.symm.surjective
  · exact h2.comp eE.symm.surjective
  · intro a b'
    rw [h3]
    constructor
    · intro h
      refine eqv_map eN (fun u v huv => ?_) h
      obtain ⟨t, rfl, rfl⟩ := huv
      exact ⟨eE t, by simp, by simp⟩
    · intro h
      have := eqv_map eN.symm (s := fun u v => ∃ t : E, src t = u ∧ dst t = v)
        (fun u v huv => ?_) h
      · simpa using this
      obtain ⟨t, rfl, rfl⟩ := huv
      exact ⟨eE.symm t, by simp, by simp⟩
  · intro z
    rw [h4]
    constructor
    · rintro ⟨H, hb, hr⟩
      refine ⟨fun u => H (eN.symm u), fun u v c h => hb _ _ c h, fun a => ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact hr _
    · rintro ⟨H, hb, hr⟩
      refine ⟨fun u => H (eN u), fun u v c h => ?_, fun a => ?_⟩
      · have := hb (eN u) (eN v) c (by simpa using h)
        simpa using this
      · have := hr (eE a)
        simpa using this

def Ac {k : ℕ} (i : Fin k) : Fin (2*k) := ⟨i.val, by have := i.isLt; omega⟩
def Bc {k : ℕ} (i : Fin k) : Fin (2*k) := ⟨k + i.val, by have := i.isLt; omega⟩

lemma coord_cases {k : ℕ} (x : Fin (2*k)) : (∃ i, x = Ac i) ∨ ∃ i, x = Bc i := by
  by_cases h : x.val < k
  · exact Or.inl ⟨⟨x.val, h⟩, Fin.ext rfl⟩
  · refine Or.inr ⟨⟨x.val - k, by have := x.isLt; omega⟩, Fin.ext ?_⟩
    simp only [Bc]
    omega

lemma sum_split {k : ℕ} (f : Fin (2*k) → ℤ) :
    ∑ x, f x = ∑ i : Fin k, f (Ac i) + ∑ i : Fin k, f (Bc i) := by
  rw [← Fintype.sum_equiv (finCongr (two_mul k)).symm
    (fun x : Fin (k+k) => f ((finCongr (two_mul k)).symm x)) f (fun x => rfl)]
  rw [Fin.sum_univ_add]
  rfl

lemma sum_split_P {k : ℕ} (f : Fin (2*k) → ℤ) (P : Finset (Fin (2*k))) :
    ∑ x ∈ P, f x = ∑ i ∈ univ.filter (fun i => Ac i ∈ P), f (Ac i)
      + ∑ i ∈ univ.filter (fun i => Bc i ∈ P), f (Bc i) := by
  have : ∑ x ∈ P, f x = ∑ x, if x ∈ P then f x else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [this, sum_split, Finset.sum_filter, Finset.sum_filter]

lemma sum_le_pos {α : Type*} (f : α → ℤ) (S D : Finset α) (h : S ⊆ D) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ D, max (f i) 0 :=
  (Finset.sum_le_sum (fun i _ => le_max_left _ _)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => le_max_right _ _))

lemma pos_total {k : ℕ} (z : Fin (2*k) → ℤ) (hz : GoodZ k z) :
    ∑ i : Fin k, max (z (Ac i)) 0 + ∑ i : Fin k, max (z (Bc i)) 0 ≤ (k : ℤ) - 1 := by
  rw [← sum_split (fun x => max (z x) 0)]
  have : ∑ x, max (z x) 0 = ∑ x ∈ univ.filter (fun x => 0 < z x), z x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> omega
  rw [this]
  exact hz.2.2 _

lemma diff_le {α : Type*} [DecidableEq α] (f : α → ℤ) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1)
    (U V : Finset α) :
    ∑ i ∈ V, f i - ∑ i ∈ U, f i ≤ (((U \ V).card + (V \ U).card : ℕ) : ℤ) := by
  rw [← Finset.sum_sdiff_sub_sum_sdiff]
  have h1 : ∑ i ∈ V \ U, f i ≤ ∑ i ∈ V \ U, (1 : ℤ) := Finset.sum_le_sum (fun i _ => (hf i).2)
  have h2 : ∑ i ∈ U \ V, (-1 : ℤ) ≤ ∑ i ∈ U \ V, f i := Finset.sum_le_sum (fun i _ => (hf i).1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at h1 h2
  push_cast
  linarith

lemma tree_sum {α N : Type*} [LinearOrder α] (node : Finset α → N) (H : N → ℤ) (w : α → ℤ)
    (D : Finset α)
    (hstep : ∀ S ⊆ D, ∀ h : S.Nonempty,
      H (node S) = H (node (S.erase (S.min' h))) + w (S.min' h)) :
    ∀ S ⊆ D, H (node S) = H (node ∅) + ∑ i ∈ S, w i := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [hstep S hS hne, ih _ (Finset.erase_ssubset (S.min'_mem hne))
        ((Finset.erase_subset _ _).trans hS),
        ← Finset.add_sum_erase S w (S.min'_mem hne)]
      ring

lemma tree_conn {α N : Type*} [LinearOrder α] (node : Finset α → N) (R : N → N → Prop)
    (D : Finset α)
    (hstep : ∀ S ⊆ D, ∀ h : S.Nonempty,
      R (node (S.erase (S.min' h))) (node S) ∨ R (node S) (node (S.erase (S.min' h)))) :
    ∀ S ⊆ D, Relation.EqvGen R (node S) (node ∅) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact Relation.EqvGen.refl _
    · have ih' := ih _ (Finset.erase_ssubset (S.min'_mem hne))
        ((Finset.erase_subset _ _).trans hS)
      refine Relation.EqvGen.trans _ _ _ ?_ ih'
      rcases hstep S hS hne with h | h
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)
      · exact Relation.EqvGen.rel _ _ h

lemma card_nonempty_sub (k : ℕ) :
    Fintype.card {S : Finset (Fin k) // S.Nonempty} = 2^k - 1 := by
  classical
  rw [Fintype.card_subtype]
  have : (univ.filter (fun S : Finset (Fin k) => S.Nonempty)) = univ.erase ∅ := by
    ext S
    simp [Finset.nonempty_iff_ne_empty]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

section P3
variable (k : ℕ)

abbrev N3 := Bool × Finset (Fin k)
abbrev E3 := Bool × {S : Finset (Fin k) // S.Nonempty}

def nB3 (T : Finset (Fin k)) : N3 k := if T = ∅ then (false, ∅) else (true, T)

def lab3 : E3 k → Fin (2*k)
  | (false, S) => Ac (S.1.min' S.2)
  | (true, S) => Bc (S.1.min' S.2)

def src3 : E3 k → N3 k
  | (false, S) => (false, S.1.erase (S.1.min' S.2))
  | (true, S) => nB3 k S.1

def dst3 : E3 k → N3 k
  | (false, S) => (false, S.1)
  | (true, S) => nB3 k (S.1.erase (S.1.min' S.2))

def wB3 (u v : N3 k) : Option ℤ :=
  if u.1 = v.1 then some ((((u.2 \ v.2).card + (v.2 \ u.2).card : ℕ) : ℤ)) else none
def tB3 (u v : N3 k) : Option ℤ :=
  if (u = (true, ∅) ∧ v = (false, ∅)) ∨ (u = (false, ∅) ∧ v = (true, ∅)) then some 0 else none
def aB3 (u v : N3 k) : Option ℤ :=
  if u.1 = true ∧ v.1 = false then some ((k : ℤ) - 1) else none
def bB3 (u v : N3 k) : Option ℤ :=
  if (u = (true, univ) ∧ v = (false, univ)) ∨ (u = (false, univ) ∧ v = (true, univ))
  then some 0 else none
def bnd3 (u v : N3 k) : Option ℤ :=
  omin (wB3 k u v) (omin (tB3 k u v) (omin (aB3 k u v) (bB3 k u v)))

def Hs3 (z : Fin (2*k) → ℤ) (u : N3 k) : ℤ :=
  if u.1 = true then -(∑ i ∈ u.2, z (Bc i)) else ∑ i ∈ u.2, z (Ac i)

end P3

lemma Hs3_nB3 (k : ℕ) (z : Fin (2*k) → ℤ) (T : Finset (Fin k)) :
    Hs3 k z (nB3 k T) = -(∑ i ∈ T, z (Bc i)) := by
  unfold nB3
  split_ifs with h
  · subst h; simp [Hs3]
  · simp [Hs3]

theorem upper_1 (k : ℕ) (hk : 2 ≤ k) : ∃ r ≤ 2*(2^k-1), EncP k 1 r (GoodZ k) := by
  classical
  refine ⟨Fintype.card (E3 k), ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, card_nonempty_sub, le_refl]
  refine encP_of_types (lab3 k) (src3 k) (dst3 k) (fun _ => 0) (bnd3 k) (fun _ => 0)
    ?_ ?_ ?_ ?_
  · intro x
    rcases coord_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨(false, ⟨{i}, singleton_nonempty i⟩), by simp [lab3]⟩
    · exact ⟨(true, ⟨{i}, singleton_nonempty i⟩), by simp [lab3]⟩
  · intro j
    exact ⟨(false, ⟨{⟨0, by omega⟩}, singleton_nonempty _⟩), Subsingleton.elim _ _⟩
  · intro a b'
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    have hA : ∀ S : Finset (Fin k), Relation.EqvGen
        (fun u v => ∃ t : E3 k, src3 k t = u ∧ dst3 k t = v) ((false, S) : N3 k) (false, ∅) :=
      fun S => tree_conn (fun S => ((false, S) : N3 k)) _ univ
        (fun S _ h => Or.inl ⟨(false, ⟨S, h⟩), rfl, rfl⟩) S (subset_univ _)
    have hB : ∀ T : Finset (Fin k), Relation.EqvGen
        (fun u v => ∃ t : E3 k, src3 k t = u ∧ dst3 k t = v) (nB3 k T) (nB3 k ∅) :=
      fun T => tree_conn (nB3 k) _ univ
        (fun T _ h => Or.inr ⟨(true, ⟨T, h⟩), rfl, rfl⟩) T (subset_univ _)
    have hroot : nB3 k ∅ = ((false, ∅) : N3 k) := by simp [nB3]
    have hsrc : ∀ a : E3 k, Relation.EqvGen
        (fun u v => ∃ t : E3 k, src3 k t = u ∧ dst3 k t = v) (src3 k a) (false, ∅) := by
      rintro ⟨_ | _, S, hS⟩
      · exact hA _
      · rw [← hroot]; exact hB _
    exact Relation.EqvGen.trans _ _ _ (hsrc a) (Relation.EqvGen.symm _ _ (hsrc b'))
  · intro z
    constructor
    · intro hz
      have hzA : ∀ i, -1 ≤ z (Ac i) ∧ z (Ac i) ≤ 1 := fun i => hz.1 _
      have hzB : ∀ i, -1 ≤ z (Bc i) ∧ z (Bc i) ≤ 1 := fun i => hz.1 _
      have hpos := pos_total z hz
      refine ⟨Hs3 k z, ?_, ?_⟩
      · intro u v c h
        unfold bnd3 at h
        rcases omin_some h with h | h
        · unfold wB3 at h
          split_ifs at h with h1
          cases h
          obtain ⟨bu, U⟩ := u
          obtain ⟨bv, V⟩ := v
          simp only at h1
          subst h1
          cases bu
          · simp only [Hs3, Bool.false_eq_true, ite_false]
            exact diff_le _ hzA U V
          · simp only [Hs3, ite_true]
            have := diff_le _ hzB V U
            push_cast at this ⊢
            linarith
        rcases omin_some h with h | h
        · unfold tB3 at h
          split_ifs at h with h1
          cases h
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Hs3]
        rcases omin_some h with h | h
        · unfold aB3 at h
          split_ifs at h with h1
          cases h
          obtain ⟨bu, U⟩ := u
          obtain ⟨bv, V⟩ := v
          obtain ⟨rfl, rfl⟩ := h1
          simp only [Hs3, Bool.false_eq_true, ite_false, ite_true]
          have e1 := sum_le_pos (fun i => z (Ac i)) V univ (subset_univ _)
          have e2 := sum_le_pos (fun i => z (Bc i)) U univ (subset_univ _)
          linarith
        · unfold bB3 at h
          split_ifs at h with h1
          cases h
          have hs := sum_split z
          rw [hz.2.1] at hs
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp only [Hs3, Bool.false_eq_true, ite_false, ite_true] <;> linarith
      · rintro ⟨_ | _, S, hS⟩
        · simp only [lab3, src3, dst3, Hs3, Bool.false_eq_true, ite_false]
          rw [← Finset.add_sum_erase S _ (S.min'_mem hS)]
          ring
        · simp only [lab3, src3, dst3, Hs3_nB3]
          rw [← Finset.add_sum_erase S _ (S.min'_mem hS)]
          ring
    · rintro ⟨H, hb, hr⟩
      have hAs := tree_sum (fun S => ((false, S) : N3 k)) H (fun i => z (Ac i)) univ
        (fun S _ h => by
          have := hr (false, ⟨S, h⟩)
          simp only [lab3, src3, dst3] at this
          linarith)
      have hBs := tree_sum (nB3 k) H (fun i => -z (Bc i)) univ
        (fun S _ h => by
          have := hr (true, ⟨S, h⟩)
          simp only [lab3, src3, dst3] at this
          linarith)
      have hroot : nB3 k ∅ = ((false, ∅) : N3 k) := by simp [nB3]
      have t1 : H ((true, ∅) : N3 k) - H (false, ∅) ≤ 0 :=
        ext_of hb (om_r (om_l (om_b (by simp [tB3]))))
      have t2 : H ((false, ∅) : N3 k) - H (true, ∅) ≤ 0 :=
        ext_of hb (om_r (om_l (om_b (by simp [tB3]))))
      have hS : ∀ S, H ((false, S) : N3 k) = H (false, ∅) + ∑ i ∈ S, z (Ac i) :=
        fun S => hAs S (subset_univ _)
      have hT : ∀ T, H ((true, T) : N3 k) = H (false, ∅) - ∑ i ∈ T, z (Bc i) := by
        intro T
        by_cases hT0 : T = ∅
        · subst hT0
          simp only [Finset.sum_empty, sub_zero]
          linarith
        · have := hBs T (subset_univ _)
          rw [hroot] at this
          simp only [nB3, if_neg hT0, Finset.sum_neg_distrib] at this
          linarith
      have uA1 : ∀ i, H ((false, {i}) : N3 k) - H (false, ∅) ≤ 1 :=
        fun i => ext_of hb (om_l (om_b (by simp [wB3])))
      have uA2 : ∀ i, H ((false, ∅) : N3 k) - H (false, {i}) ≤ 1 :=
        fun i => ext_of hb (om_l (om_b (by simp [wB3])))
      have uB1 : ∀ i, H ((true, {i}) : N3 k) - H (true, ∅) ≤ 1 :=
        fun i => ext_of hb (om_l (om_b (by simp [wB3])))
      have uB2 : ∀ i, H ((true, ∅) : N3 k) - H (true, {i}) ≤ 1 :=
        fun i => ext_of hb (om_l (om_b (by simp [wB3])))
      have al : ∀ S T, H ((false, S) : N3 k) - H (true, T) ≤ (k : ℤ) - 1 :=
        fun S T => ext_of hb (om_r (om_r (om_l (om_b (by simp [aB3])))))
      have b1 : H ((false, univ) : N3 k) - H (true, univ) ≤ 0 :=
        ext_of hb (om_r (om_r (om_r (om_b (by simp [bB3])))))
      have b2 : H ((true, univ) : N3 k) - H (false, univ) ≤ 0 :=
        ext_of hb (om_r (om_r (om_r (om_b (by simp [bB3])))))
      refine ⟨fun x => ?_, ?_, fun P => ?_⟩
      · rcases coord_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · have h1 := uA1 i
          have h2 := uA2 i
          rw [hS {i}] at h1 h2
          simp only [Finset.sum_singleton] at h1 h2
          constructor <;> linarith
        · have h1 := uB1 i
          have h2 := uB2 i
          rw [hT {i}, hT ∅] at h1 h2
          simp only [Finset.sum_singleton, Finset.sum_empty] at h1 h2
          constructor <;> linarith
      · rw [sum_split]
        rw [hS, hT] at b1 b2
        linarith
      · rw [sum_split_P]
        have := al (univ.filter (fun i => Ac i ∈ P)) (univ.filter (fun i => Bc i ∈ P))
        rw [hS, hT] at this
        linarith

lemma cyc_pot (G : ℕ) (d : Fin (G+1) → ℤ) (hd : ∑ j, d j ≤ 0) :
    ∃ t : Fin (G+1) → ℤ, ∀ j, d j ≤ t (j+1) - t j := by
  let d' : ℕ → ℤ := fun i => if h : i < G+1 then d ⟨i, h⟩ else 0
  have hd' : ∀ j : Fin (G+1), d' j.val = d j := fun j => by
    show (if h : j.val < G+1 then d ⟨j.val, h⟩ else 0) = d j
    rw [dif_pos j.isLt]
  refine ⟨fun j => ∑ i ∈ range j.val, d' i, fun j => ?_⟩
  have htot : ∑ j, d j = ∑ i ∈ range (G+1), d' i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun j _ => (hd' j).symm)
  by_cases hj : j = Fin.last G
  · subst hj
    simp only [Fin.last_add_one, Fin.val_zero, Finset.range_zero, Finset.sum_empty, Fin.val_last]
    rw [Finset.sum_range_succ] at htot
    have := hd' (Fin.last G)
    simp only [Fin.val_last] at this
    linarith
  · have hlt : j < Fin.last G := lt_of_le_of_ne (Fin.le_last j) hj
    simp only [Fin.val_add_one_of_lt hlt, Finset.sum_range_succ, hd']
    linarith

lemma sum_lt_succ {n : ℕ} (z : Fin n → ℤ) (m : Fin n) :
    ∑ x ∈ univ.filter (fun x : Fin n => x.val < m.val + 1), z x
      = ∑ x ∈ univ.filter (fun x : Fin n => x.val < m.val), z x + z m := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ x : Fin n, (if x.val < m.val + 1 then z x else 0)
      = (if x.val < m.val then z x else 0) + (if x = m then z x else 0) := by
    intro x
    by_cases h : x = m
    · subst h; simp
    · have : x.val ≠ m.val := fun e => h (Fin.ext e)
      by_cases h2 : x.val < m.val
      · simp [h, h2, show x.val < m.val + 1 by omega]
      · simp [h, h2, show ¬ x.val < m.val + 1 by omega]
  rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_add_distrib]
  simp

section P2
variable (k G : ℕ)

def bI (i : Fin k) : Fin (G+1) := ⟨i.val % (G+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
def blk (j : Fin (G+1)) : Finset (Fin k) := univ.filter (fun i => bI k G i = j)

abbrev N2 := (Fin (G+1) × Bool × Finset (Fin k)) ⊕ Fin (2*k)
abbrev E2 := (Bool × {p : Fin (G+1) × Finset (Fin k) // p.2.Nonempty ∧ p.2 ⊆ blk k G p.1})
  ⊕ Fin (2*k)

def nB2 (j : Fin (G+1)) (T : Finset (Fin k)) : N2 k G :=
  if T = ∅ then Sum.inl (j, false, ∅) else Sum.inl (j, true, T)

def cs2 (m : Fin (2*k)) : N2 k G := if m.val = 0 then Sum.inl (0, false, ∅) else Sum.inr m
def cd2 (m : Fin (2*k)) : N2 k G :=
  if h : m.val + 1 < 2*k then Sum.inr ⟨m.val + 1, h⟩ else Sum.inl (0, false, ∅)

def lab2 : E2 k G → Fin (2*k)
  | Sum.inl (false, p) => Ac (p.1.2.min' p.2.1)
  | Sum.inl (true, p) => Bc (p.1.2.min' p.2.1)
  | Sum.inr m => m

def src2 : E2 k G → N2 k G
  | Sum.inl (false, p) => Sum.inl (p.1.1, false, p.1.2.erase (p.1.2.min' p.2.1))
  | Sum.inl (true, p) => nB2 k G (p.1.1 + 1) p.1.2
  | Sum.inr m => cs2 k G m

def dst2 : E2 k G → N2 k G
  | Sum.inl (false, p) => Sum.inl (p.1.1, false, p.1.2)
  | Sum.inl (true, p) => nB2 k G (p.1.1 + 1) (p.1.2.erase (p.1.2.min' p.2.1))
  | Sum.inr m => cd2 k G m

def cmp2 : N2 k G → Fin (G+1)
  | Sum.inl (j, _, _) => j
  | Sum.inr _ => 0

def al2 (j : Fin (G+1)) : ℤ := if j = 0 then (k : ℤ) - 1 else 0

def wB2 : N2 k G → N2 k G → Option ℤ
  | Sum.inl (j, b, S), Sum.inl (j', b', S') =>
    if j = j' ∧ b = b' then some ((((S \ S').card + (S' \ S).card : ℕ) : ℤ)) else none
  | _, _ => none

def tB2 : N2 k G → N2 k G → Option ℤ
  | Sum.inl (j, b, S), Sum.inl (j', b', S') =>
    if j = j' ∧ S = ∅ ∧ S' = ∅ ∧ b ≠ b' then some 0 else none
  | _, _ => none

def aB2 : N2 k G → N2 k G → Option ℤ
  | Sum.inl (j', b', T), Sum.inl (j, b, S) =>
    if b' = true ∧ b = false ∧ j' = j + 1 ∧ S ⊆ blk k G j ∧ T ⊆ blk k G j
    then some (al2 k G j) else none
  | _, _ => none

def bnd2 (u v : N2 k G) : Option ℤ := omin (wB2 k G u v) (omin (tB2 k G u v) (aB2 k G u v))

def Hs2 (t : Fin (G+1) → ℤ) (z : Fin (2*k) → ℤ) : N2 k G → ℤ
  | Sum.inl (j, b, S) => t j + (if b = true then -(∑ i ∈ S, z (Bc i)) else ∑ i ∈ S, z (Ac i))
  | Sum.inr m => t 0 + ∑ x ∈ univ.filter (fun x : Fin (2*k) => x.val < m.val), z x

end P2

lemma Hs2_nB2 (k G : ℕ) (t : Fin (G+1) → ℤ) (z : Fin (2*k) → ℤ) (j : Fin (G+1))
    (T : Finset (Fin k)) : Hs2 k G t z (nB2 k G j T) = t j - ∑ i ∈ T, z (Bc i) := by
  unfold nB2
  split_ifs with h
  · subst h; simp [Hs2]
  · simp [Hs2, sub_eq_add_neg]

lemma Hs2_cs2 (k G : ℕ) (t : Fin (G+1) → ℤ) (z : Fin (2*k) → ℤ) (m : Fin (2*k)) :
    Hs2 k G t z (cs2 k G m) = t 0 + ∑ x ∈ univ.filter (fun x : Fin (2*k) => x.val < m.val), z x := by
  unfold cs2
  split_ifs with h
  · simp only [Hs2, Bool.false_eq_true, ite_false, Finset.sum_empty, h]
    simp
  · rfl

lemma sum_blk (k G : ℕ) (f : Fin k → ℤ) : ∑ j, ∑ i ∈ blk k G j, f i = ∑ i, f i :=
  Finset.sum_fiberwise _ _ _

lemma cmp2_edge (k G : ℕ) (t : E2 k G) : cmp2 k G (src2 k G t) = cmp2 k G (dst2 k G t) := by
  rcases t with ⟨_ | _, ⟨⟨j, S⟩, hS⟩⟩ | m
  · rfl
  · simp only [src2, dst2, nB2]
    split_ifs <;> rfl
  · simp only [src2, dst2, cs2, cd2]
    split_ifs <;> rfl

lemma blk_card (k G : ℕ) (hk : 1 ≤ k) (j : Fin (G+1)) : (blk k G j).card ≤ (k + (G+1) - 1) / (G+1) := by
  have hc : (k + (G+1) - 1) / (G+1) = (k-1) / (G+1) + 1 := by
    rw [show k + (G+1) - 1 = (k-1) + (G+1) by omega, Nat.add_div_right _ (Nat.succ_pos G)]
  calc (blk k G j).card ≤ (range ((k + (G+1) - 1) / (G+1))).card := by
        refine Finset.card_le_card_of_injOn (fun i => i.val / (G+1)) ?_ ?_
        · intro i _
          simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range, hc]
          have := Nat.div_le_div_right (c := G+1) (show i.val ≤ k-1 by have := i.isLt; omega)
          omega
        · intro a ha b hb hab
          simp only [blk, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
          simp only at hab
          have h1 : a.val % (G+1) = b.val % (G+1) := by
            have := congrArg Fin.val (ha.trans hb.symm)
            simpa [bI] using this
          apply Fin.ext
          rw [← Nat.div_add_mod a.val (G+1), ← Nat.div_add_mod b.val (G+1), hab, h1]
    _ = _ := Finset.card_range _

lemma card_E2 (k G : ℕ) (hk : 1 ≤ k) :
    Fintype.card (E2 k G) ≤ 2*k + 2*(G+1)*(2^((k+(G+1)-1)/(G+1))-1) := by
  classical
  set c := (k+(G+1)-1)/(G+1)
  have hX : Fintype.card {p : Fin (G+1) × Finset (Fin k) // p.2.Nonempty ∧ p.2 ⊆ blk k G p.1}
      ≤ (G+1) * (2^c - 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    calc ∑ j : Fin (G+1), ∑ S : Finset (Fin k), (if S.Nonempty ∧ S ⊆ blk k G j then 1 else 0)
        ≤ ∑ j : Fin (G+1), (2^c - 1) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [← Finset.card_filter]
          calc (univ.filter (fun S : Finset (Fin k) => S.Nonempty ∧ S ⊆ blk k G j)).card
              ≤ ((blk k G j).powerset.erase ∅).card := by
                refine Finset.card_le_card (fun S hS => ?_)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
                simp only [Finset.mem_erase, Finset.mem_powerset]
                exact ⟨Finset.nonempty_iff_ne_empty.1 hS.1, hS.2⟩
            _ = 2^(blk k G j).card - 1 := by
                rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
            _ ≤ 2^c - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num)
                (blk_card k G hk j)) 1
      _ = (G+1) * (2^c - 1) := by simp
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have : 2*(G+1)*(2^c-1) = 2*((G+1)*(2^c-1)) := by ring
  omega

abbrev rt2 (k G : ℕ) (j : Fin (G+1)) : N2 k G := Sum.inl (j, false, ∅)

lemma cd2_lt (k G : ℕ) (m : Fin (2*k)) (h : m.val + 1 < 2*k) :
    cd2 k G m = Sum.inr ⟨m.val + 1, h⟩ := by
  unfold cd2; rw [dif_pos h]

lemma cd2_last (k G : ℕ) (m : Fin (2*k)) (h : ¬ m.val + 1 < 2*k) :
    cd2 k G m = rt2 k G 0 := by
  unfold cd2; rw [dif_neg h]

lemma cs2_zero (k G : ℕ) (m : Fin (2*k)) (h : m.val = 0) : cs2 k G m = rt2 k G 0 := by
  unfold cs2; rw [if_pos h]

lemma cs2_pos (k G : ℕ) (m : Fin (2*k)) (h : m.val ≠ 0) : cs2 k G m = Sum.inr m := by
  unfold cs2; rw [if_neg h]

theorem upper_g' (k G : ℕ) (hk : 2 ≤ k) (hGk : G + 1 ≤ k) :
    ∃ r ≤ 2*k + 2*(G+1)*(2^((k+(G+1)-1)/(G+1))-1), EncP k (G+1) r (GoodZ k) := by
  classical
  refine ⟨Fintype.card (E2 k G), card_E2 k G (by omega), ?_⟩
  refine encP_of_types (lab2 k G) (src2 k G) (dst2 k G) (fun _ => 0) (bnd2 k G)
    (fun e => cmp2 k G (src2 k G e)) ?_ ?_ ?_ ?_
  · intro x
    exact ⟨Sum.inr x, rfl⟩
  · intro j
    have hi : j.val < k := by have := j.isLt; omega
    have hb : bI k G ⟨j.val, hi⟩ = j := by
      apply Fin.ext
      simp [bI, Nat.mod_eq_of_lt j.isLt]
    refine ⟨Sum.inl (false, ⟨(j, {⟨j.val, hi⟩}), singleton_nonempty _, ?_⟩), rfl⟩
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    simp [blk, hb]
  · have hconn : ∀ a : E2 k G, Relation.EqvGen
        (fun u v => ∃ t : E2 k G, src2 k G t = u ∧ dst2 k G t = v)
        (src2 k G a) (rt2 k G (cmp2 k G (src2 k G a))) := by
      rintro (⟨_ | _, ⟨⟨j, S⟩, hS, hSb⟩⟩ | m)
      · exact tree_conn (fun S => (Sum.inl (j, false, S) : N2 k G)) _ (blk k G j)
          (fun S hS' h => Or.inl ⟨Sum.inl (false, ⟨(j, S), h, hS'⟩), rfl, rfl⟩)
          (S.erase (S.min' hS)) ((Finset.erase_subset _ _).trans hSb)
      · have := tree_conn (nB2 k G (j+1)) (fun u v => ∃ t : E2 k G, src2 k G t = u ∧ dst2 k G t = v)
          (blk k G j)
          (fun T hT' h => Or.inr ⟨Sum.inl (true, ⟨(j, T), h, hT'⟩), rfl, rfl⟩) S hSb
        have e1 : nB2 k G (j+1) ∅ = rt2 k G (j+1) := by simp [nB2]
        have e2 : cmp2 k G (nB2 k G (j+1) S) = j + 1 := by
          unfold nB2; split_ifs <;> rfl
        show Relation.EqvGen _ (nB2 k G (j+1) S) (rt2 k G (cmp2 k G (nB2 k G (j+1) S)))
        rw [e2, ← e1]
        exact this
      · have key : ∀ n (hn : n < 2*k), Relation.EqvGen
            (fun u v => ∃ t : E2 k G, src2 k G t = u ∧ dst2 k G t = v)
            (cs2 k G ⟨n, hn⟩) (rt2 k G 0) := by
          intro n
          induction n with
          | zero =>
            intro hn
            rw [cs2_zero k G _ rfl]
            exact Relation.EqvGen.refl _
          | succ n ih =>
            intro hn
            have h1 := ih (by omega)
            have h2 : ∃ t : E2 k G, src2 k G t = cs2 k G ⟨n, by omega⟩ ∧
                dst2 k G t = cs2 k G ⟨n+1, hn⟩ := by
              refine ⟨Sum.inr ⟨n, by omega⟩, rfl, ?_⟩
              show cd2 k G ⟨n, by omega⟩ = _
              rw [cd2_lt k G _ hn, cs2_pos k G _ (by simp)]
            exact Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h2)) h1
        have e2 : cmp2 k G (cs2 k G m) = 0 := by unfold cs2; split_ifs <;> rfl
        show Relation.EqvGen _ (cs2 k G m) (rt2 k G (cmp2 k G (cs2 k G m)))
        rw [e2]
        exact key m.val m.isLt
    have hcmp : ∀ u v, Relation.EqvGen
        (fun u v => ∃ t : E2 k G, src2 k G t = u ∧ dst2 k G t = v) u v →
        cmp2 k G u = cmp2 k G v := by
      intro u v h
      induction h with
      | rel x y hxy =>
        obtain ⟨t, rfl, rfl⟩ := hxy
        exact cmp2_edge k G t
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    intro a b'
    constructor
    · intro h
      have h1 := hconn a
      have h2 := hconn b'
      have h' : cmp2 k G (src2 k G a) = cmp2 k G (src2 k G b') := h
      rw [h'] at h1
      exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
    · intro h
      exact hcmp _ _ h
  · intro z
    constructor
    · intro hz
      have hzA : ∀ i, -1 ≤ z (Ac i) ∧ z (Ac i) ≤ 1 := fun i => hz.1 _
      have hzB : ∀ i, -1 ≤ z (Bc i) ∧ z (Bc i) ≤ 1 := fun i => hz.1 _
      have hpos := pos_total z hz
      have hd : ∑ j, (∑ i ∈ blk k G j, max (z (Ac i)) 0 + ∑ i ∈ blk k G j, max (z (Bc i)) 0
          - al2 k G j) ≤ 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          sum_blk k G (fun i => max (z (Ac i)) 0), sum_blk k G (fun i => max (z (Bc i)) 0)]
        have : ∑ j : Fin (G+1), al2 k G j = (k : ℤ) - 1 := by simp [al2]
        linarith
      obtain ⟨t, ht⟩ := cyc_pot G _ hd
      refine ⟨Hs2 k G t z, ?_, ?_⟩
      · intro u v c h
        unfold bnd2 at h
        rcases omin_some h with hw | h'
        · clear h
          rcases u with ⟨j, bu, U⟩ | mu <;> rcases v with ⟨j', bv, V⟩ | mv <;>
            simp only [wB2] at hw
          · split_ifs at hw with h1
            obtain ⟨rfl, rfl⟩ := h1
            obtain rfl := Option.some.inj hw
            cases bu
            · simp only [Hs2, Bool.false_eq_true, ite_false]
              have := diff_le _ hzA U V
              linarith
            · simp only [Hs2, ite_true]
              have := diff_le _ hzB V U
              push_cast at this ⊢
              linarith
          all_goals simp at hw
        clear h
        rcases omin_some h' with htb | hab
        · clear h'
          rcases u with ⟨j, bu, U⟩ | mu <;> rcases v with ⟨j', bv, V⟩ | mv <;>
            simp only [tB2] at htb
          · split_ifs at htb with h1
            obtain ⟨rfl, rfl, rfl, h4⟩ := h1
            obtain rfl := Option.some.inj htb
            cases bu <;> cases bv <;> first | exact absurd rfl h4 | simp [Hs2]
          all_goals simp at htb
        · clear h'
          rcases u with ⟨j', bu, T⟩ | mu <;> rcases v with ⟨j, bv, S⟩ | mv <;>
            simp only [aB2] at hab
          · split_ifs at hab with h1
            obtain ⟨rfl, rfl, rfl, hS, hT⟩ := h1
            obtain rfl := Option.some.inj hab
            simp only [Hs2, Bool.false_eq_true, ite_false, ite_true]
            have e1 := sum_le_pos (fun i => z (Ac i)) S _ hS
            have e2 := sum_le_pos (fun i => z (Bc i)) T _ hT
            have e3 := ht j
            linarith
          all_goals simp at hab
      · rintro (⟨_ | _, ⟨⟨j, S⟩, hS, hSb⟩⟩ | m)
        · simp only [lab2, src2, dst2, Hs2, Bool.false_eq_true, ite_false]
          rw [← Finset.add_sum_erase S _ (S.min'_mem hS)]
          ring
        · simp only [lab2, src2, dst2, Hs2_nB2]
          rw [← Finset.add_sum_erase S _ (S.min'_mem hS)]
          ring
        · simp only [lab2, src2, dst2, Hs2_cs2]
          by_cases h : m.val + 1 < 2*k
          · rw [cd2_lt k G m h]
            simp only [Hs2]
            rw [sum_lt_succ]
            ring
          · rw [cd2_last k G m h]
            simp only [rt2, Hs2, Bool.false_eq_true, ite_false, Finset.sum_empty, add_zero]
            have hall : univ.filter (fun x : Fin (2*k) => x.val < m.val + 1) = univ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              have := x.isLt
              omega
            have := sum_lt_succ z m
            rw [hall, hz.2.1] at this
            linarith
    · rintro ⟨H, hb, hr⟩
      have hAs : ∀ j, ∀ S ⊆ blk k G j,
          H (Sum.inl (j, false, S)) = H (rt2 k G j) + ∑ i ∈ S, z (Ac i) := by
        intro j
        exact tree_sum (fun S => (Sum.inl (j, false, S) : N2 k G)) H (fun i => z (Ac i))
          (blk k G j)
          (fun S hS' h => by
            have := hr (Sum.inl (false, ⟨(j, S), h, hS'⟩))
            simp only [lab2, src2, dst2] at this
            linarith)
      have hBs : ∀ j, ∀ T ⊆ blk k G j,
          H (nB2 k G (j+1) T) = H (nB2 k G (j+1) ∅) + ∑ i ∈ T, -z (Bc i) := by
        intro j
        exact tree_sum (nB2 k G (j+1)) H (fun i => -z (Bc i)) (blk k G j)
          (fun T hT' h => by
            have := hr (Sum.inl (true, ⟨(j, T), h, hT'⟩))
            simp only [lab2, src2, dst2] at this
            linarith)
      have hroot : ∀ j, nB2 k G j ∅ = rt2 k G j := fun j => by simp [nB2]
      have tie : ∀ j, H (Sum.inl (j, true, ∅)) = H (rt2 k G j) := by
        intro j
        have t1 : H (rt2 k G j) - H (Sum.inl (j, true, ∅)) ≤ 0 :=
          ext_of hb (om_r (om_l (om_b (by simp [tB2]))))
        have t2 : H (Sum.inl (j, true, ∅)) - H (rt2 k G j) ≤ 0 :=
          ext_of hb (om_r (om_l (om_b (by simp [tB2]))))
        linarith
      have hT : ∀ j, ∀ T ⊆ blk k G j,
          H (Sum.inl (j+1, true, T)) = H (rt2 k G (j+1)) - ∑ i ∈ T, z (Bc i) := by
        intro j T hT
        by_cases hT0 : T = ∅
        · subst hT0
          simp only [Finset.sum_empty, sub_zero]
          exact tie (j+1)
        · have := hBs j T hT
          rw [hroot] at this
          simp only [nB2, if_neg hT0, Finset.sum_neg_distrib] at this
          linarith
      have hcyc : ∀ n (hn : n < 2*k), H (cs2 k G ⟨n, hn⟩)
          = H (rt2 k G 0) + ∑ x ∈ univ.filter (fun x : Fin (2*k) => x.val < n), z x := by
        intro n
        induction n with
        | zero =>
          intro hn
          rw [cs2_zero k G _ rfl]
          simp
        | succ n ih =>
          intro hn
          have h1 := ih (by omega)
          have h2 := hr (Sum.inr ⟨n, by omega⟩)
          simp only [lab2, src2, dst2] at h2
          rw [cd2_lt k G _ hn] at h2
          rw [cs2_pos k G _ (by simp)]
          have := sum_lt_succ z ⟨n, by omega⟩
          simp only [Fin.val_mk] at this h2
          rw [this]
          linarith
      have hsum : ∑ x, z x = 0 := by
        have hm : 2*k - 1 < 2*k := by omega
        have h2 := hr (Sum.inr ⟨2*k-1, hm⟩)
        simp only [lab2, src2, dst2] at h2
        rw [cd2_last k G _ (show ¬ (2*k - 1 + 1 < 2*k) by omega)] at h2
        have h1 := hcyc (2*k-1) hm
        have := sum_lt_succ z ⟨2*k-1, hm⟩
        have hall : univ.filter
            (fun x : Fin (2*k) => x.val < (⟨2*k-1, hm⟩ : Fin (2*k)).val + 1) = univ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := x.isLt
          show x.val < 2*k - 1 + 1
          omega
        rw [hall] at this
        linarith
      have al : ∀ j, ∀ S ⊆ blk k G j, ∀ T ⊆ blk k G j,
          H (Sum.inl (j, false, S)) - H (Sum.inl (j+1, true, T)) ≤ al2 k G j := by
        intro j S hS T hT
        exact ext_of hb (om_r (om_r (om_b (by simp [aB2, hS, hT]))))
      have hbI : ∀ i, ({i} : Finset (Fin k)) ⊆ blk k G (bI k G i) := by
        intro i x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        simp [blk]
      refine ⟨fun x => ?_, hsum, fun P => ?_⟩
      · rcases coord_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · have u1 : H (Sum.inl (bI k G i, false, {i})) - H (rt2 k G (bI k G i)) ≤ 1 :=
            ext_of hb (om_l (om_b (by simp [wB2])))
          have u2 : H (rt2 k G (bI k G i)) - H (Sum.inl (bI k G i, false, {i})) ≤ 1 :=
            ext_of hb (om_l (om_b (by simp [wB2])))
          rw [hAs _ _ (hbI i)] at u1 u2
          simp only [Finset.sum_singleton] at u1 u2
          constructor <;> linarith
        · have u1 : H (Sum.inl (bI k G i + 1, true, {i}))
              - H (Sum.inl (bI k G i + 1, true, ∅)) ≤ 1 :=
            ext_of hb (om_l (om_b (by simp [wB2])))
          have u2 : H (Sum.inl (bI k G i + 1, true, ∅))
              - H (Sum.inl (bI k G i + 1, true, {i})) ≤ 1 :=
            ext_of hb (om_l (om_b (by simp [wB2])))
          rw [hT _ _ (hbI i), hT _ _ (Finset.empty_subset _)] at u1 u2
          simp only [Finset.sum_singleton, Finset.sum_empty] at u1 u2
          constructor <;> linarith
      · rw [sum_split_P,
          ← Finset.sum_fiberwise (univ.filter (fun i => Ac i ∈ P)) (bI k G) (fun i => z (Ac i)),
          ← Finset.sum_fiberwise (univ.filter (fun i => Bc i ∈ P)) (bI k G) (fun i => z (Bc i)),
          ← Finset.sum_add_distrib]
        have key : ∀ j, ∑ i ∈ (univ.filter (fun i => Ac i ∈ P)).filter (fun i => bI k G i = j),
            z (Ac i) + ∑ i ∈ (univ.filter (fun i => Bc i ∈ P)).filter (fun i => bI k G i = j),
            z (Bc i) ≤ al2 k G j + (H (rt2 k G (j+1)) - H (rt2 k G j)) := by
          intro j
          have hS : (univ.filter (fun i => Ac i ∈ P)).filter (fun i => bI k G i = j)
              ⊆ blk k G j := by
            intro i hi
            simp only [Finset.mem_filter] at hi
            simp [blk, hi.2]
          have hT' : (univ.filter (fun i => Bc i ∈ P)).filter (fun i => bI k G i = j)
              ⊆ blk k G j := by
            intro i hi
            simp only [Finset.mem_filter] at hi
            simp [blk, hi.2]
          have := al j _ hS _ hT'
          rw [hAs j _ hS, hT j _ hT'] at this
          linarith
        calc _ ≤ ∑ j, (al2 k G j + (H (rt2 k G (j+1)) - H (rt2 k G j))) :=
              Finset.sum_le_sum (fun j _ => key j)
          _ = (k : ℤ) - 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Fintype.sum_equiv (Equiv.addRight 1) (fun j => H (rt2 k G (j+1)))
                (fun j => H (rt2 k G j)) (fun _ => rfl)]
            simp [al2]

theorem upper_g (k g : ℕ) (hk : 2 ≤ k) (hg : 0 < g) (hgk : g ≤ k) :
    ∃ r ≤ 2*k + 2*g*(2^((k+g-1)/g)-1), EncP k g r (GoodZ k) := by
  obtain ⟨G, rfl⟩ : ∃ G, g = G + 1 := ⟨g - 1, by omega⟩
  exact upper_g' k G hk hgk

noncomputable def stp (a c : Fin 3) : ℤ :=
  @ite ℤ ((a.val+1) % 3 = c.val) (Classical.propDecidable _) 1 (-1)

lemma stp_eq (a c : Fin 3) : stp a c = if (a.val+1) % 3 = c.val then 1 else -1 := by
  unfold stp
  split_ifs <;> rfl

lemma stp_le (a c : Fin 3) : stp a c ≤ 1 := by
  rw [stp_eq]; split_ifs <;> norm_num

lemma le_stp (a c : Fin 3) : -1 ≤ stp a c := by
  rw [stp_eq]; split_ifs <;> norm_num

lemma stp_plaq (a b c d : Fin 3) (h1 : a ≠ b) (h2 : b ≠ d) (h3 : a ≠ c) (h4 : c ≠ d) :
    stp a b + stp b d - stp c d - stp a c = 0 := by
  simp only [stp_eq]
  revert a b c d
  decide

lemma stp_succ (x : ℕ) : stp ⟨x % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨(x+1) % 3, Nat.mod_lt _ (by norm_num)⟩ = 1 := by
  rw [stp_eq]
  simp only
  simp

noncomputable def hs (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := stp (f x y) (f (x+1) y)
noncomputable def vs (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := stp (f x y) (f x (y+1))
noncomputable def pl (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  hs f x y + vs f (x+1) y - hs f x (y+1) - vs f x y
noncomputable def VV (f : ℕ → ℕ → Fin 3) (x m : ℕ) : ℤ := ∑ y ∈ Finset.range m, vs f x y

lemma col_sum (f : ℕ → ℕ → Fin 3) (x m : ℕ) :
    ∑ y ∈ Finset.range m, pl f x y = hs f x 0 - hs f x m + VV f (x+1) m - VV f x m := by
  have h := Finset.sum_range_sub' (fun y => hs f x y) m
  simp only [Finset.sum_sub_distrib] at h
  unfold pl VV
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

lemma VV_le (f : ℕ → ℕ → Fin 3) (x m m' : ℕ) (h : m ≤ m') :
    VV f x m' - VV f x m ≤ (m' : ℤ) - m := by
  unfold VV
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have : ∑ y ∈ Finset.range d, vs f x (m + y) ≤ ∑ y ∈ Finset.range d, (1 : ℤ) :=
    Finset.sum_le_sum (fun y _ => stp_le _ _)
  simp at this
  push_cast
  linarith

lemma VV_le' (f : ℕ → ℕ → Fin 3) (x m : ℕ) : VV f x m ≤ m := by
  have := VV_le f x 0 m (Nat.zero_le _)
  simp [VV] at this
  simpa [VV] using this

lemma region_ge (f : ℕ → ℕ → Fin 3) (φ : ℕ → ℕ) (hφ : Monotone φ) :
    ∀ n m, (∀ x < n, φ x ≤ m) →
      (∑ x ∈ Finset.range n, (hs f x 0 : ℤ)) - n + VV f n m - m ≤
        ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (φ x), pl f x y := by
  intro n
  induction n with
  | zero =>
    intro m _
    have := VV_le' f 0 m
    simp
    linarith
  | succ n ih =>
    intro m hm
    have h1 := ih (φ n) (fun x hx => hφ (by omega))
    have h2 := VV_le f (n+1) (φ n) m (hm n (by omega))
    have h3 := stp_le (f n (φ n)) (f (n+1) (φ n))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, col_sum]
    unfold hs at *
    push_cast
    linarith

lemma region_eq (f : ℕ → ℕ → Fin 3) (n m : ℕ) :
    ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range m, pl f x y =
      (∑ x ∈ Finset.range n, (hs f x 0 - hs f x m)) + VV f n m - VV f 0 m := by
  simp only [col_sum]
  have e : ∀ x, hs f x 0 - hs f x m + VV f (x+1) m - VV f x m
      = (hs f x 0 - hs f x m) + (VV f (x+1) m - VV f x m) := fun x => by ring
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_range_sub (fun x => VV f x m)]
  ring

lemma dm (p k r : ℕ) (h : r < p) : (k*p+r) % p = r ∧ (k*p+r) / p = k := by
  constructor
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  · have hp : 0 < p := by omega
    rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h, zero_add]

lemma mul_le_s (p k s : ℕ) (h : k < s) : k*p + p ≤ s*p := by
  have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  exact this

lemma mul_le_s' (p k s : ℕ) (h : k ≤ s) : k*p ≤ s*p := Nat.mul_le_mul_right p h

def Lg (b D : ℕ) (f : ℕ → ℕ → Fin 3) : Prop := ∀ x ≤ D, ∀ y ≤ D, (x % (b+2) ≤ b ∨ y % (b+2) ≤ b) →
    (x < D → ((x+1) % (b+2) ≤ b ∨ y % (b+2) ≤ b) → f x y ≠ f (x+1) y) ∧
    (y < D → (x % (b+2) ≤ b ∨ (y+1) % (b+2) ≤ b) → f x y ≠ f x (y+1))

def Rm (D : ℕ) (f : ℕ → ℕ → Fin 3) : Prop := ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3

lemma pl_zero (b D : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b D f) (x y : ℕ) (hx : x < D) (hy : y < D)
    (h : (x % (b+2) ≤ b ∧ (x+1) % (b+2) ≤ b) ∨ (y % (b+2) ≤ b ∧ (y+1) % (b+2) ≤ b)) :
    pl f x y = 0 := by
  have M1 : x % (b+2) ≤ b ∨ y % (b+2) ≤ b := by tauto
  have M2 : (x+1) % (b+2) ≤ b ∨ y % (b+2) ≤ b := by tauto
  have M3 : x % (b+2) ≤ b ∨ (y+1) % (b+2) ≤ b := by tauto
  have M4 : (x+1) % (b+2) ≤ b ∨ (y+1) % (b+2) ≤ b := by tauto
  have h1 := (hL x hx.le y hy.le M1).1 hx M2
  have h3 := (hL x hx.le y hy.le M1).2 hy M3
  have h2 := (hL (x+1) hx y hy.le M2).2 hy M4
  have h4 := (hL x hx.le (y+1) hy M3).1 hx M4
  unfold pl hs vs
  exact stp_plaq _ _ _ _ h1 h2 h3 h4

lemma band2 (b k r : ℕ) (h : r < b) :
    (k*(b+2)+r) % (b+2) ≤ b ∧ (k*(b+2)+r+1) % (b+2) ≤ b := by
  rw [(dm (b+2) k r (by omega)).1, Nat.add_assoc, (dm (b+2) k (r+1) (by omega)).1]
  omega

lemma sum_blocks (g : ℕ → ℤ) (p : ℕ) : ∀ c, ∑ y ∈ Finset.range (c*p), g y =
    ∑ c' ∈ Finset.range c, ∑ r ∈ Finset.range p, g (c'*p + r) := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.succ_mul, Finset.sum_range_add]

noncomputable def ar (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  pl f x y + pl f (x+1) y + pl f x (y+1) + pl f (x+1) (y+1)

lemma col_pair (b s : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b (s*(b+2)+b) f) (a : ℕ) (ha : a < s)
    (c : ℕ) (hc : c ≤ s) (e : ℕ) (he : e ≤ b) :
    ∑ y ∈ Finset.range (c*(b+2)+e), (pl f (a*(b+2)+b) y + pl f (a*(b+2)+b+1) y) =
      ∑ c' ∈ Finset.range c, ar f (a*(b+2)+b) (c'*(b+2)+b) := by
  have hA := mul_le_s (b+2) a s ha
  have hC := mul_le_s' (b+2) c s hc
  rw [Finset.sum_range_add, sum_blocks]
  have z : ∑ r ∈ Finset.range e, (pl f (a*(b+2)+b) (c*(b+2)+r) + pl f (a*(b+2)+b+1) (c*(b+2)+r)) = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    have bd := band2 b c r (by omega)
    rw [pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inr bd),
      pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inr bd)]
    simp
  rw [z, add_zero]
  refine Finset.sum_congr rfl (fun c' hc' => ?_)
  rw [Finset.mem_range] at hc'
  have hC' := mul_le_s (b+2) c' s (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have z2 : ∑ r ∈ Finset.range b, (pl f (a*(b+2)+b) (c'*(b+2)+r) + pl f (a*(b+2)+b+1) (c'*(b+2)+r)) = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    have bd := band2 b c' r hr
    rw [pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inr bd),
      pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inr bd)]
    simp
  rw [z2, zero_add]
  unfold ar
  have e1 : c'*(b+2)+(b+1) = c'*(b+2)+b+1 := by omega
  rw [e1]
  ring

lemma region_holes (b s : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b (s*(b+2)+b) f) (c : ℕ → ℕ)
    (hc : ∀ a, c a ≤ s) (e : ℕ) (he : e ≤ b) :
    ∑ x ∈ Finset.range (s*(b+2)+b), ∑ y ∈ Finset.range (c (x/(b+2)) * (b+2) + e), pl f x y =
      ∑ a ∈ Finset.range s, ∑ c' ∈ Finset.range (c a), ar f (a*(b+2)+b) (c'*(b+2)+b) := by
  rw [Finset.sum_range_add, sum_blocks]
  have z : ∑ r ∈ Finset.range b, ∑ y ∈ Finset.range (c ((s*(b+2)+r)/(b+2)) * (b+2) + e),
      pl f (s*(b+2)+r) y = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    refine Finset.sum_eq_zero (fun y hy => ?_)
    rw [Finset.mem_range] at hy
    have hC := mul_le_s' (b+2) (c ((s*(b+2)+r)/(b+2))) s (hc _)
    exact pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inl (band2 b s r hr))
  rw [z, add_zero]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.mem_range] at ha
  have hA := mul_le_s (b+2) a s ha
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have z2 : ∑ r ∈ Finset.range b, ∑ y ∈ Finset.range (c ((a*(b+2)+r)/(b+2)) * (b+2) + e),
      pl f (a*(b+2)+r) y = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    refine Finset.sum_eq_zero (fun y hy => ?_)
    rw [Finset.mem_range] at hy
    have hC := mul_le_s' (b+2) (c ((a*(b+2)+r)/(b+2))) s (hc _)
    exact pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inl (band2 b a r hr))
  rw [z2, zero_add, (dm (b+2) a b (by omega)).2, (dm (b+2) a (b+1) (by omega)).2,
    ← col_pair b s f hL a ha (c a) (hc a) e he, Finset.sum_add_distrib]
  have e1 : a*(b+2)+(b+1) = a*(b+2)+b+1 := by omega
  rw [e1]

lemma rim_one (a c : Fin 3) (n : ℕ) (ha : a.val = n % 3) (hc : c.val = (n+1) % 3) : stp a c = 1 := by
  rw [stp_eq, ha, hc]
  simp only [ite_eq_left_iff]
  omega

lemma bottom_sum (D : ℕ) (f : ℕ → ℕ → Fin 3) (hR : Rm D f) :
    ∑ x ∈ Finset.range D, hs f x 0 = D := by
  have : ∀ x ∈ Finset.range D, hs f x 0 = 1 := by
    intro x hx
    rw [Finset.mem_range] at hx
    exact rim_one _ _ x (by have := hR x hx.le 0 (Nat.zero_le _) (by omega); omega)
      (by have := hR (x+1) hx 0 (Nat.zero_le _) (by omega); omega)
  rw [Finset.sum_congr rfl this]
  simp

lemma top_sum (D : ℕ) (f : ℕ → ℕ → Fin 3) (hR : Rm D f) :
    ∑ x ∈ Finset.range D, hs f x D = D := by
  have : ∀ x ∈ Finset.range D, hs f x D = 1 := by
    intro x hx
    rw [Finset.mem_range] at hx
    exact rim_one _ _ (x+D) (hR x hx.le D le_rfl (by omega))
      (by have := hR (x+1) hx D le_rfl (by omega); omega)
  rw [Finset.sum_congr rfl this]
  simp

lemma right_sum (D : ℕ) (f : ℕ → ℕ → Fin 3) (hR : Rm D f) : VV f D D = D := by
  unfold VV
  have : ∀ y ∈ Finset.range D, vs f D y = 1 := by
    intro y hy
    rw [Finset.mem_range] at hy
    exact rim_one _ _ (D+y) (hR D le_rfl y hy.le (by omega))
      (by have := hR D le_rfl (y+1) hy (by omega); omega)
  rw [Finset.sum_congr rfl this]
  simp

lemma left_sum (D : ℕ) (f : ℕ → ℕ → Fin 3) (hR : Rm D f) : VV f 0 D = D := by
  unfold VV
  have : ∀ y ∈ Finset.range D, vs f 0 y = 1 := by
    intro y hy
    rw [Finset.mem_range] at hy
    exact rim_one _ _ y (by have := hR 0 (Nat.zero_le _) y hy.le (by omega); omega)
      (by have := hR 0 (Nat.zero_le _) (y+1) hy (by omega); omega)
  rw [Finset.sum_congr rfl this]
  simp

lemma staircase (b s : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b (s*(b+2)+b) f) (hR : Rm (s*(b+2)+b) f)
    (c : ℕ → ℕ) (hc : ∀ a, c a ≤ s) (hm : Monotone c) :
    0 ≤ ∑ a ∈ Finset.range s, ∑ c' ∈ Finset.range (c a), ar f (a*(b+2)+b) (c'*(b+2)+b) := by
  rw [← region_holes b s f hL c hc 0 (Nat.zero_le _)]
  have mono : Monotone (fun x => c (x/(b+2)) * (b+2) + 0) := by
    intro x y hxy
    have := hm (Nat.div_le_div_right (c := b+2) hxy)
    simp only [add_zero]
    exact Nat.mul_le_mul_right _ this
  have key := region_ge f _ mono (s*(b+2)+b) (s*(b+2)+b) (fun x _ => by
    have := mul_le_s' (b+2) (c (x/(b+2))) s (hc _)
    omega)
  rw [bottom_sum _ f hR, right_sum _ f hR] at key
  linarith

lemma total (b s : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b (s*(b+2)+b) f) (hR : Rm (s*(b+2)+b) f) :
    ∑ a ∈ Finset.range s, ∑ c' ∈ Finset.range s, ar f (a*(b+2)+b) (c'*(b+2)+b) = 0 := by
  have := region_holes b s f hL (fun _ => s) (fun _ => le_rfl) b le_rfl
  rw [← this, region_eq, Finset.sum_sub_distrib, bottom_sum _ f hR, top_sum _ f hR,
    right_sum _ f hR, left_sum _ f hR]
  ring

lemma ar_bound (f : ℕ → ℕ → Fin 3) (x y : ℕ) : -8 ≤ ar f x y ∧ ar f x y ≤ 8 := by
  have e : ar f x y = hs f x y + hs f (x+1) y + vs f (x+2) y + vs f (x+2) (y+1)
      - hs f x (y+2) - hs f (x+1) (y+2) - vs f x y - vs f x (y+1) := by
    unfold ar pl
    ring_nf
  rw [e]
  unfold hs vs
  have := stp_le (f x y) (f (x+1) y)
  have := stp_le (f (x+1) y) (f (x+1+1) y)
  have := stp_le (f (x+2) y) (f (x+2) (y+1))
  have := stp_le (f (x+2) (y+1)) (f (x+2) (y+1+1))
  have := le_stp (f x (y+2)) (f (x+1) (y+2))
  have := le_stp (f (x+1) (y+2)) (f (x+1+1) (y+2))
  have := le_stp (f x y) (f x (y+1))
  have := le_stp (f x (y+1)) (f x (y+1+1))
  have := le_stp (f x y) (f (x+1) y)
  have := le_stp (f (x+1) y) (f (x+1+1) y)
  have := le_stp (f (x+2) y) (f (x+2) (y+1))
  have := le_stp (f (x+2) (y+1)) (f (x+2) (y+1+1))
  have := stp_le (f x (y+2)) (f (x+1) (y+2))
  have := stp_le (f (x+1) (y+2)) (f (x+1+1) (y+2))
  have := stp_le (f x y) (f x (y+1))
  have := stp_le (f x (y+1)) (f x (y+1+1))
  constructor <;> linarith

noncomputable def Pr (k : ℕ) (z : Fin (2*k) → ℤ) (a c : ℕ) : ℤ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if a < k-1 ∧ c = 3*k+a then (-1 : ℤ)
  else if c < k-1 ∧ a = 3*k+c then 1
  else if a = c then
    ∑ i : Fin (2*k), if a = k+i.val then z i else 0
  else 0

theorem bridge : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ k b : ℕ, 2 ≤ k → 0 < b →
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  ∀ z, fits (profile z) → ∃ f : ℕ → ℕ → Fin 3, Lg b ((4*k)*(b+2)+b) f ∧ Rm ((4*k)*(b+2)+b) f ∧
    ∀ a c, a < 4*k → c < 4*k → ar f (a*(b+2)+b) (c*(b+2)+b) = 6 * Pr k z a c) := by
  intro k b hk hb
  dsimp only
  intro z hz
  obtain ⟨f, hleg, hrim, har⟩ := hz
  refine ⟨f, hleg, hrim, fun a c ha hc => ?_⟩
  have h := har (⟨a, ha⟩, ⟨c, hc⟩)
  refine Eq.trans ?_ h
  unfold ar pl hs vs stp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  ring_nf

def zz (k : ℕ) (z : Fin (2*k) → ℤ) (a : ℕ) : ℤ := ∑ i : Fin (2*k), if a = k+i.val then z i else 0

lemma Pr_split (k : ℕ) (hk : 1 ≤ k) (z : Fin (2*k) → ℤ) (a c : ℕ) :
    Pr k z a c = (if c = 3*k+a then (if a < k-1 then (-1 : ℤ) else 0) else 0)
      + (if c = a - 3*k then (if 3*k ≤ a ∧ a < 4*k-1 then (1 : ℤ) else 0) else 0)
      + (if c = a then zz k z a else 0) := by
  unfold Pr zz
  split_ifs <;> first | omega | (simp only [zero_add, add_zero]; exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> rfl)) | ring | skip

lemma sum_ind (m t : ℕ) (v : ℤ) : ∑ c ∈ Finset.range m, (if c = t then v else 0) = if t < m then v else 0 := by
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

lemma colsum (k : ℕ) (hk : 1 ≤ k) (z : Fin (2*k) → ℤ) (a m : ℕ) :
    ∑ c ∈ Finset.range m, Pr k z a c =
      (if 3*k+a < m then (if a < k-1 then (-1 : ℤ) else 0) else 0)
      + (if a - 3*k < m then (if 3*k ≤ a ∧ a < 4*k-1 then (1 : ℤ) else 0) else 0)
      + (if a < m then zz k z a else 0) := by
  simp only [Pr_split k hk, Finset.sum_add_distrib, sum_ind]

lemma cnt (m : ℕ) : ∀ n, ∑ a ∈ Finset.range n, (if a < m then (1 : ℤ) else 0) = min n m := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

lemma Pr_diag (k : ℕ) (z : Fin (2*k) → ℤ) (i : Fin (2*k)) : Pr k z (k+i.val) (k+i.val) = z i := by
  rw [Pr_split k (by have := i.isLt; omega)]
  have h1 : ¬ (k + i.val = 3*k + (k + i.val)) := by have := i.isLt; omega
  have h2 : zz k z (k+i.val) = z i := by
    unfold zz
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (Fin.ext (by omega))
    · simp
  rw [if_neg h1, h2]
  split_ifs <;> omega

lemma zz_sum (k : ℕ) (z : Fin (2*k) → ℤ) (ε : ℕ → ℤ) :
    ∑ a ∈ Finset.range (4*k), ε a * zz k z a = ∑ i : Fin (2*k), ε (k+i.val) * z i := by
  unfold zz
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : ∀ a, ε a * (if a = k + i.val then z i else 0) = if a = k + i.val then ε (k+i.val) * z i else 0 := by
    intro a
    split_ifs with h
    · rw [h]
    · ring
  simp only [this]
  rw [sum_ind, if_pos (by have := i.isLt; omega)]

lemma eps_ex (k : ℕ) (T : Finset (Fin (2*k))) : ∃ ε : ℕ → ℕ, (∀ a, ε a ≤ 1) ∧
    ∀ i : Fin (2*k), ε (k+i.val) = if i ∈ T then 1 else 0 := by
  refine ⟨fun a => if h : k ≤ a ∧ a - k < 2*k then (if (⟨a-k, h.2⟩ : Fin (2*k)) ∈ T then 1 else 0) else 0,
    fun a => ?_, fun i => ?_⟩
  · simp only
    split_ifs <;> omega
  · have h : k ≤ k + i.val ∧ k + i.val - k < 2*k := by have := i.isLt; omega
    simp only [dif_pos h]
    have e : (⟨k + i.val - k, h.2⟩ : Fin (2*k)) = i := Fin.ext (by simp)
    rw [e]

theorem char_nec (k b : ℕ) (hk : 2 ≤ k) (hb : 0 < b) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  ∀ z, fits (profile z) → GoodZ k z) := by
  have hbr := bridge k b hk hb
  dsimp only at hbr ⊢
  intro z hz
  obtain ⟨f, hL, hR, har⟩ := hbr z hz
  have hk1 : 1 ≤ k := by omega
  have key : ∀ c : ℕ → ℕ, (∀ a, c a ≤ 4*k) →
      ∑ a ∈ Finset.range (4*k), ∑ c' ∈ Finset.range (c a), ar f (a*(b+2)+b) (c'*(b+2)+b)
        = 6 * ∑ a ∈ Finset.range (4*k), ∑ c' ∈ Finset.range (c a), Pr k z a c' := by
    intro c hc
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c' hc' => ?_)
    rw [Finset.mem_range] at ha hc'
    exact har a c' ha (lt_of_lt_of_le hc' (hc a))
  have hsum : ∑ i, z i = 0 := by
    have t := total b (4*k) f hL hR
    have t2 := key (fun _ => 4*k) (fun _ => le_rfl)
    rw [t2] at t
    simp only [colsum k hk1] at t
    have e : ∀ a ∈ Finset.range (4*k),
        ((if 3*k+a < 4*k then (if a < k-1 then (-1 : ℤ) else 0) else 0)
        + (if a - 3*k < 4*k then (if 3*k ≤ a ∧ a < 4*k-1 then (1 : ℤ) else 0) else 0)
        + (if a < 4*k then zz k z a else 0)) =
        -(if a < k-1 then (1 : ℤ) else 0) + ((if a < 4*k-1 then (1 : ℤ) else 0) - (if a < 3*k then (1 : ℤ) else 0))
        + (fun _ => (1 : ℤ)) a * zz k z a := by
      intro a ha
      rw [Finset.mem_range] at ha
      simp only [one_mul]
      split_ifs <;> omega
    have zs1 : ∑ a ∈ Finset.range (4*k), zz k z a = ∑ i, z i := by
      have := zz_sum k z (fun _ => 1)
      simpa using this
    rw [Finset.sum_congr rfl e] at t
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, cnt,
      one_mul, zs1] at t
    omega
  refine ⟨fun i => ?_, hsum, fun P => ?_⟩
  · have h1 := ar_bound f ((k+i.val)*(b+2)+b) ((k+i.val)*(b+2)+b)
    rw [har _ _ (by omega) (by omega), Pr_diag] at h1
    omega
  · obtain ⟨ε, hε1, hεi⟩ := eps_ex k Pᶜ
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ a, c a = min (a + ε a) (4*k) := ⟨_, fun _ => rfl⟩
    have hc4 : ∀ a, c a ≤ 4*k := fun a => by rw [hc]; exact min_le_right _ _
    have mono : Monotone c := by
      intro a a' h
      rw [hc, hc]
      have := hε1 a
      rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [h']
      · omega
    have st := staircase b (4*k) f hL hR c hc4 mono
    rw [key c hc4] at st
    simp only [colsum k hk1] at st
    have e : ∀ a ∈ Finset.range (4*k),
        ((if 3*k+a < c a then (if a < k-1 then (-1 : ℤ) else 0) else 0)
        + (if a - 3*k < c a then (if 3*k ≤ a ∧ a < 4*k-1 then (1 : ℤ) else 0) else 0)
        + (if a < c a then zz k z a else 0)) =
        ((if a < 4*k-1 then (1 : ℤ) else 0) - (if a < 3*k then (1 : ℤ) else 0))
        + (fun a => ((ε a : ℕ) : ℤ)) a * zz k z a := by
      intro a ha
      rw [Finset.mem_range] at ha
      have h1 := hε1 a
      have h2 := hc a
      simp only
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h3 | h3
      · rw [h3] at h2 ⊢
        split_ifs <;> omega
      · rw [h3] at h2 ⊢
        split_ifs <;> omega
    rw [Finset.sum_congr rfl e] at st
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, cnt, zz_sum, hεi] at st
    have e2 : ∑ i : Fin (2*k), (((if i ∈ Pᶜ then 1 else 0 : ℕ)) : ℤ) * z i = ∑ i ∈ Pᶜ, z i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ Pᶜ)]
      have a1 : ∑ i ∈ Finset.univ.filter (fun i => i ∈ Pᶜ), (((if i ∈ Pᶜ then 1 else 0 : ℕ)) : ℤ) * z i
          = ∑ i ∈ Pᶜ, z i := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [if_pos hi]
        simp
      have a2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ Pᶜ), (((if i ∈ Pᶜ then 1 else 0 : ℕ)) : ℤ) * z i
          = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        rw [Finset.mem_filter] at hi
        rw [if_neg hi.2]
        simp
      rw [a1, a2, add_zero]
    rw [e2] at st
    have e3 := Finset.sum_add_sum_compl P z
    omega

def col (z : ℤ) : Fin 3 := ⟨(z % 3).toNat, by omega⟩

lemma col_val (z : ℤ) : ((col z).val : ℤ) = z % 3 := by
  show ((z % 3).toNat : ℤ) = z % 3
  omega

def fN (N : ℕ → ℕ → ℤ) (x y : ℕ) : Fin 3 := col ((x : ℤ) + y - 2 * N x y)

lemma stp_col (u v : ℤ) : stp (col u) (col v) = if (v - u) % 3 = 1 then 1 else -1 := by
  rw [stp_eq]
  have h1 := col_val u
  have h2 := col_val v
  have h3 := (col u).isLt
  have h4 := (col v).isLt
  split_ifs with c1 c2 c2 <;> omega

lemma hs_fN (N : ℕ → ℕ → ℤ) (x y : ℕ) (h : (N (x+1) y - N x y) % 3 ≠ 2) :
    hs (fN N) x y = 1 - 2 * ((N (x+1) y - N x y) % 3) := by
  unfold hs fN
  rw [stp_col]
  push_cast
  split_ifs with c <;> omega

lemma vs_fN (N : ℕ → ℕ → ℤ) (x y : ℕ) (h : (N x (y+1) - N x y) % 3 ≠ 2) :
    vs (fN N) x y = 1 - 2 * ((N x (y+1) - N x y) % 3) := by
  unfold vs fN
  rw [stp_col]
  push_cast
  split_ifs with c <;> omega

lemma fN_ne_h (N : ℕ → ℕ → ℤ) (x y : ℕ) (h : (N (x+1) y - N x y) % 3 ≠ 2) :
    fN N x y ≠ fN N (x+1) y := by
  intro e
  have := congrArg (fun a : Fin 3 => (a.val : ℤ)) e
  simp only [fN, col_val] at this
  push_cast at this
  omega

lemma fN_ne_v (N : ℕ → ℕ → ℤ) (x y : ℕ) (h : (N x (y+1) - N x y) % 3 ≠ 2) :
    fN N x y ≠ fN N x (y+1) := by
  intro e
  have := congrArg (fun a : Fin 3 => (a.val : ℤ)) e
  simp only [fN, col_val] at this
  push_cast at this
  omega

lemma fN_legal (b D : ℕ) (N : ℕ → ℕ → ℤ)
    (hH : ∀ x < D, ∀ y ≤ D, (x % (b+2) ≤ b ∨ y % (b+2) ≤ b) → ((x+1) % (b+2) ≤ b ∨ y % (b+2) ≤ b) →
      (N (x+1) y - N x y) % 3 ≠ 2)
    (hV : ∀ x ≤ D, ∀ y < D, (x % (b+2) ≤ b ∨ y % (b+2) ≤ b) → (x % (b+2) ≤ b ∨ (y+1) % (b+2) ≤ b) →
      (N x (y+1) - N x y) % 3 ≠ 2) : Lg b D (fN N) := by
  intro x hx y hy hm
  exact ⟨fun h1 h2 => fN_ne_h N x y (hH x h1 y hy hm h2), fun h1 h2 => fN_ne_v N x y (hV x hx y h1 hm h2)⟩

lemma fN_rim (D : ℕ) (N : ℕ → ℕ → ℤ)
    (h : ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D → N x y % 3 = 0) : Rm D (fN N) := by
  intro x hx y hy hb
  have h1 := h x hx y hy hb
  have h2 := col_val ((x : ℤ) + y - 2 * N x y)
  unfold fN
  omega

def Nr (Sx Sy Tx Ty : ℕ) (x y : ℕ) : ℤ :=
  if Sx ≤ x ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy ∧ (Tx ≤ x + 1 ∨ Sy ≤ y + 1) then
    (if x = Tx ∨ y = Sy then 2 else 1) else 0

lemma Nr_eq0 {Sx Sy Tx Ty x y : ℕ} (h : ¬ (Sx ≤ x ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy ∧ (Tx ≤ x + 1 ∨ Sy ≤ y + 1))) :
    Nr Sx Sy Tx Ty x y = 0 := by
  unfold Nr; rw [if_neg h]

lemma Nr_eq1 {Sx Sy Tx Ty x y : ℕ} (h : Sx ≤ x ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy ∧ (Tx ≤ x + 1 ∨ Sy ≤ y + 1))
    (h2 : ¬ (x = Tx ∨ y = Sy)) : Nr Sx Sy Tx Ty x y = 1 := by
  unfold Nr; rw [if_pos h, if_neg h2]

lemma Nr_eq2 {Sx Sy Tx Ty x y : ℕ} (h : Sx ≤ x ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy ∧ (Tx ≤ x + 1 ∨ Sy ≤ y + 1))
    (h2 : x = Tx ∨ y = Sy) : Nr Sx Sy Tx Ty x y = 2 := by
  unfold Nr; rw [if_pos h, if_pos h2]

lemma Nr_h (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (x y : ℕ)
    (hS : ¬ (x + 1 = Sx ∧ y = Sy)) :
    (Nr Sx Sy Tx Ty (x+1) y - Nr Sx Sy Tx Ty x y) % 3 ≠ 2 := by
  unfold Nr
  split_ifs <;> omega

lemma Nr_v (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (x y : ℕ)
    (hT : ¬ (x = Tx ∧ y + 1 = Ty)) :
    (Nr Sx Sy Tx Ty x (y+1) - Nr Sx Sy Tx Ty x y) % 3 ≠ 2 := by
  unfold Nr
  split_ifs <;> omega

lemma Nr_h_act (Sx Sy Tx Ty : ℕ) (x y : ℕ) (h : Nr Sx Sy Tx Ty (x+1) y ≠ Nr Sx Sy Tx Ty x y) :
    (Tx ≤ x + 2 ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy) ∨ (x + 1 = Sx ∧ Ty ≤ y ∧ y ≤ Sy) := by
  unfold Nr at h
  split_ifs at h <;> omega

lemma Nr_v_act (Sx Sy Tx Ty : ℕ) (x y : ℕ) (h : Nr Sx Sy Tx Ty x (y+1) ≠ Nr Sx Sy Tx Ty x y) :
    (Sy ≤ y + 2 ∧ y ≤ Sy ∧ Sx ≤ x ∧ x ≤ Tx) ∨ (y + 1 = Ty ∧ Sx ≤ x ∧ x ≤ Tx) := by
  unfold Nr at h
  split_ifs at h <;> omega

lemma Nr_zero_out (Sx Sy Tx Ty : ℕ) (x y : ℕ) (h : x < Sx ∨ Tx < x ∨ y < Ty ∨ Sy < y) :
    Nr Sx Sy Tx Ty x y = 0 := Nr_eq0 (by omega)

def dh (N : ℕ → ℕ → ℤ) (x y : ℕ) : ℤ := (N (x+1) y - N x y) % 3
def dv (N : ℕ → ℕ → ℤ) (x y : ℕ) : ℤ := (N x (y+1) - N x y) % 3
def W8 (N : ℕ → ℕ → ℤ) (X Y : ℕ) : ℤ :=
  dh N X Y + dh N (X+1) Y + dv N (X+2) Y + dv N (X+2) (Y+1)
    - dh N X (Y+2) - dh N (X+1) (Y+2) - dv N X Y - dv N X (Y+1)

lemma W8_S (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (X Y : ℕ)
    (h1 : X + 1 = Sx) (h2 : Y + 1 = Sy) : W8 (Nr Sx Sy Tx Ty) X Y = 3 := by
  unfold W8 dh dv
  simp (disch := omega) only [Nr_eq0, Nr_eq1, Nr_eq2]
  norm_num

lemma W8_T (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (X Y : ℕ)
    (h1 : X + 1 = Tx) (h2 : Y + 1 = Ty) : W8 (Nr Sx Sy Tx Ty) X Y = -3 := by
  unfold W8 dh dv
  simp (disch := omega) only [Nr_eq0, Nr_eq1, Nr_eq2]
  norm_num

lemma W8_O (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (X Y : ℕ)
    (a1 : X + 1 = Sx ∨ X + 4 ≤ Sx ∨ Sx + 3 ≤ X + 1) (a2 : X + 1 = Tx ∨ X + 4 ≤ Tx ∨ Tx + 3 ≤ X + 1)
    (a3 : Y + 1 = Sy ∨ Y + 4 ≤ Sy ∨ Sy + 3 ≤ Y + 1) (a4 : Y + 1 = Ty ∨ Y + 4 ≤ Ty ∨ Ty + 3 ≤ Y + 1)
    (nS : ¬ (X + 1 = Sx ∧ Y + 1 = Sy)) (nT : ¬ (X + 1 = Tx ∧ Y + 1 = Ty)) :
    W8 (Nr Sx Sy Tx Ty) X Y = 0 := by
  unfold W8 dh dv
  rcases a1 with a1|a1|a1 <;> rcases a2 with a2|a2|a2 <;> rcases a3 with a3|a3|a3 <;>
    rcases a4 with a4|a4|a4 <;>
    (try simp (disch := omega) only [Nr_eq0, Nr_eq1, Nr_eq2]) <;> omega

def sep (u v : ℕ) : Prop := u + 3 ≤ v ∨ v + 3 ≤ u

def NS (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (x y : ℕ) : ℤ :=
  ∑ r ∈ Finset.range R, Nr (Sx r) (Sy r) (Tx r) (Ty r) x y

def Fam (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) : Prop :=
  (∀ r < R, Sx r + 3 ≤ Tx r ∧ Ty r + 3 ≤ Sy r) ∧
  (∀ r < R, ∀ r' < R, r ≠ r' →
    sep (Sx r) (Sx r') ∧ sep (Sy r) (Sy r') ∧ sep (Tx r) (Tx r') ∧ sep (Ty r) (Ty r')) ∧
  (∀ r < R, ∀ r' < R, sep (Sx r) (Tx r') ∧ sep (Ty r) (Sy r'))

lemma uniq_h (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y r r' : ℕ)
    (hr : r < R) (hr' : r' < R)
    (h : Nr (Sx r) (Sy r) (Tx r) (Ty r) (x+1) y ≠ Nr (Sx r) (Sy r) (Tx r) (Ty r) x y)
    (h' : Nr (Sx r') (Sy r') (Tx r') (Ty r') (x+1) y ≠ Nr (Sx r') (Sy r') (Tx r') (Ty r') x y) :
    r = r' := by
  by_contra hne
  have a := Nr_h_act _ _ _ _ x y h
  have a' := Nr_h_act _ _ _ _ x y h'
  have b1 := hF.2.1 r hr r' hr' hne
  have b2 := hF.2.2 r hr r' hr'
  have b3 := hF.2.2 r' hr' r hr
  unfold sep at b1 b2 b3
  omega

lemma uniq_v (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y r r' : ℕ)
    (hr : r < R) (hr' : r' < R)
    (h : Nr (Sx r) (Sy r) (Tx r) (Ty r) x (y+1) ≠ Nr (Sx r) (Sy r) (Tx r) (Ty r) x y)
    (h' : Nr (Sx r') (Sy r') (Tx r') (Ty r') x (y+1) ≠ Nr (Sx r') (Sy r') (Tx r') (Ty r') x y) :
    r = r' := by
  by_contra hne
  have a := Nr_v_act _ _ _ _ x y h
  have a' := Nr_v_act _ _ _ _ x y h'
  have b1 := hF.2.1 r hr r' hr' hne
  have b2 := hF.2.2 r hr r' hr'
  have b3 := hF.2.2 r' hr' r hr
  unfold sep at b1 b2 b3
  omega

lemma NS_h (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ) :
    (NS R Sx Sy Tx Ty (x+1) y - NS R Sx Sy Tx Ty x y = 0 ∧
      ∀ r < R, Nr (Sx r) (Sy r) (Tx r) (Ty r) (x+1) y = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y) ∨
    ∃ r0 < R, NS R Sx Sy Tx Ty (x+1) y - NS R Sx Sy Tx Ty x y =
      Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) (x+1) y - Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x y ∧
      ∀ r < R, r ≠ r0 → Nr (Sx r) (Sy r) (Tx r) (Ty r) (x+1) y = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y := by
  unfold NS
  rw [← Finset.sum_sub_distrib]
  by_cases h : ∃ r0 < R, Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) (x+1) y ≠ Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x y
  · obtain ⟨r0, hr0, hne⟩ := h
    have key : ∀ r < R, r ≠ r0 →
        Nr (Sx r) (Sy r) (Tx r) (Ty r) (x+1) y = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y := by
      intro r hr hrr
      by_contra hc
      exact hrr (uniq_h R Sx Sy Tx Ty hF x y r r0 hr hr0 hc hne)
    refine Or.inr ⟨r0, hr0, ?_, key⟩
    rw [Finset.sum_eq_single r0]
    · intro r hr hrr
      rw [Finset.mem_range] at hr
      rw [key r hr hrr, sub_self]
    · intro hh
      exact absurd (Finset.mem_range.mpr hr0) hh
  · push_neg at h
    refine Or.inl ⟨?_, h⟩
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    rw [h r hr, sub_self]

lemma NS_v (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ) :
    (NS R Sx Sy Tx Ty x (y+1) - NS R Sx Sy Tx Ty x y = 0 ∧
      ∀ r < R, Nr (Sx r) (Sy r) (Tx r) (Ty r) x (y+1) = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y) ∨
    ∃ r0 < R, NS R Sx Sy Tx Ty x (y+1) - NS R Sx Sy Tx Ty x y =
      Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x (y+1) - Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x y ∧
      ∀ r < R, r ≠ r0 → Nr (Sx r) (Sy r) (Tx r) (Ty r) x (y+1) = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y := by
  unfold NS
  rw [← Finset.sum_sub_distrib]
  by_cases h : ∃ r0 < R, Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x (y+1) ≠ Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x y
  · obtain ⟨r0, hr0, hne⟩ := h
    have key : ∀ r < R, r ≠ r0 →
        Nr (Sx r) (Sy r) (Tx r) (Ty r) x (y+1) = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y := by
      intro r hr hrr
      by_contra hc
      exact hrr (uniq_v R Sx Sy Tx Ty hF x y r r0 hr hr0 hc hne)
    refine Or.inr ⟨r0, hr0, ?_, key⟩
    rw [Finset.sum_eq_single r0]
    · intro r hr hrr
      rw [Finset.mem_range] at hr
      rw [key r hr hrr, sub_self]
    · intro hh
      exact absurd (Finset.mem_range.mpr hr0) hh
  · push_neg at h
    refine Or.inl ⟨?_, h⟩
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    rw [h r hr, sub_self]

lemma NS_dh (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ) :
    dh (NS R Sx Sy Tx Ty) x y = ∑ r ∈ Finset.range R, dh (Nr (Sx r) (Sy r) (Tx r) (Ty r)) x y := by
  unfold dh
  rcases NS_h R Sx Sy Tx Ty hF x y with ⟨h1, h2⟩ | ⟨r0, hr0, h1, h2⟩
  · rw [h1, Finset.sum_eq_zero (fun r hr => by rw [h2 r (Finset.mem_range.mp hr), sub_self]; rfl)]
    rfl
  · rw [h1, Finset.sum_eq_single r0]
    · intro r hr hrr
      rw [h2 r (Finset.mem_range.mp hr) hrr, sub_self]
      rfl
    · intro hh
      exact absurd (Finset.mem_range.mpr hr0) hh

lemma NS_dv (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ) :
    dv (NS R Sx Sy Tx Ty) x y = ∑ r ∈ Finset.range R, dv (Nr (Sx r) (Sy r) (Tx r) (Ty r)) x y := by
  unfold dv
  rcases NS_v R Sx Sy Tx Ty hF x y with ⟨h1, h2⟩ | ⟨r0, hr0, h1, h2⟩
  · rw [h1, Finset.sum_eq_zero (fun r hr => by rw [h2 r (Finset.mem_range.mp hr), sub_self]; rfl)]
    rfl
  · rw [h1, Finset.sum_eq_single r0]
    · intro r hr hrr
      rw [h2 r (Finset.mem_range.mp hr) hrr, sub_self]
      rfl
    · intro hh
      exact absurd (Finset.mem_range.mpr hr0) hh

lemma NS_W8 (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (X Y : ℕ) :
    W8 (NS R Sx Sy Tx Ty) X Y = ∑ r ∈ Finset.range R, W8 (Nr (Sx r) (Sy r) (Tx r) (Ty r)) X Y := by
  unfold W8
  simp only [NS_dh R Sx Sy Tx Ty hF, NS_dv R Sx Sy Tx Ty hF, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

lemma lat_sep (p u v : ℕ) (hp : 3 ≤ p) (h : u % p = v % p) : u = v ∨ u + 3 ≤ v ∨ v + 3 ≤ u := by
  rcases lt_trichotomy u v with c | c | c
  · right; left
    have h1 : (v - u) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    have h2 : p ≤ v - u := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
    omega
  · left; exact c
  · right; right
    have h1 : (u - v) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
    have h2 : p ≤ u - v := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
    omega

lemma NS_dh_ne (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ)
    (h : ∀ r < R, ¬ (x + 1 = Sx r ∧ y = Sy r)) : dh (NS R Sx Sy Tx Ty) x y ≠ 2 := by
  unfold dh
  rcases NS_h R Sx Sy Tx Ty hF x y with ⟨h1, _⟩ | ⟨r0, hr0, h1, _⟩
  · rw [h1]; decide
  · rw [h1]
    exact Nr_h _ _ _ _ (hF.1 r0 hr0).1 (hF.1 r0 hr0).2 x y (h r0 hr0)

lemma NS_dv_ne (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ)
    (h : ∀ r < R, ¬ (x = Tx r ∧ y + 1 = Ty r)) : dv (NS R Sx Sy Tx Ty) x y ≠ 2 := by
  unfold dv
  rcases NS_v R Sx Sy Tx Ty hF x y with ⟨h1, _⟩ | ⟨r0, hr0, h1, _⟩
  · rw [h1]; decide
  · rw [h1]
    exact Nr_v _ _ _ _ (hF.1 r0 hr0).1 (hF.1 r0 hr0).2 x y (h r0 hr0)

lemma ar_fN (N : ℕ → ℕ → ℤ) (X Y : ℕ)
    (h1 : dh N X Y ≠ 2) (h2 : dh N (X+1) Y ≠ 2) (h3 : dv N (X+2) Y ≠ 2) (h4 : dv N (X+2) (Y+1) ≠ 2)
    (h5 : dh N X (Y+2) ≠ 2) (h6 : dh N (X+1) (Y+2) ≠ 2) (h7 : dv N X Y ≠ 2) (h8 : dv N X (Y+1) ≠ 2) :
    ar (fN N) X Y = -2 * W8 N X Y := by
  have e : ar (fN N) X Y = hs (fN N) X Y + hs (fN N) (X+1) Y + vs (fN N) (X+2) Y + vs (fN N) (X+2) (Y+1)
      - hs (fN N) X (Y+2) - hs (fN N) (X+1) (Y+2) - vs (fN N) X Y - vs (fN N) X (Y+1) := by
    unfold ar pl
    ring_nf
  unfold dh dv at *
  rw [e, hs_fN N _ _ h1, hs_fN N _ _ h2, vs_fN N _ _ h3, vs_fN N _ _ h4, hs_fN N _ _ h5,
    hs_fN N _ _ h6, vs_fN N _ _ h7, vs_fN N _ _ h8]
  unfold W8 dh dv
  ring

lemma W8_val (b : ℕ) (hb : 0 < b) (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (X Y : ℕ)
    (hl : Sx % (b+2) = b+1 ∧ Sy % (b+2) = b+1 ∧ Tx % (b+2) = b+1 ∧ Ty % (b+2) = b+1)
    (hX : (X+1) % (b+2) = b+1) (hY : (Y+1) % (b+2) = b+1) :
    W8 (Nr Sx Sy Tx Ty) X Y = 3 * (if X+1 = Sx ∧ Y+1 = Sy then 1 else 0)
      - 3 * (if X+1 = Tx ∧ Y+1 = Ty then 1 else 0) := by
  by_cases hS : X+1 = Sx ∧ Y+1 = Sy
  · have hT : ¬ (X+1 = Tx ∧ Y+1 = Ty) := by omega
    rw [if_pos hS, if_neg hT, W8_S Sx Sy Tx Ty hx hy X Y hS.1 hS.2]
    norm_num
  · by_cases hT : X+1 = Tx ∧ Y+1 = Ty
    · rw [if_neg hS, if_pos hT, W8_T Sx Sy Tx Ty hx hy X Y hT.1 hT.2]
      norm_num
    · rw [if_neg hS, if_neg hT]
      have a1 := lat_sep (b+2) (X+1) Sx (by omega) (by omega)
      have a2 := lat_sep (b+2) (X+1) Tx (by omega) (by omega)
      have a3 := lat_sep (b+2) (Y+1) Sy (by omega) (by omega)
      have a4 := lat_sep (b+2) (Y+1) Ty (by omega) (by omega)
      rw [W8_O Sx Sy Tx Ty hx hy X Y (by omega) (by omega) (by omega) (by omega) hS hT]
      norm_num

theorem NS_fits (b s R : ℕ) (hb : 0 < b) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty)
    (hlat : ∀ r < R, Sx r % (b+2) = b+1 ∧ Sy r % (b+2) = b+1 ∧ Tx r % (b+2) = b+1 ∧ Ty r % (b+2) = b+1)
    (hbd : ∀ r < R, 1 ≤ Sx r ∧ 1 ≤ Ty r ∧ Tx r < s*(b+2)+b ∧ Sy r < s*(b+2)+b) :
    Lg b (s*(b+2)+b) (fN (NS R Sx Sy Tx Ty)) ∧ Rm (s*(b+2)+b) (fN (NS R Sx Sy Tx Ty)) ∧
    ∀ a c : ℕ, ar (fN (NS R Sx Sy Tx Ty)) (a*(b+2)+b) (c*(b+2)+b) =
      6 * ∑ r ∈ Finset.range R, ((if a*(b+2)+b+1 = Tx r ∧ c*(b+2)+b+1 = Ty r then (1 : ℤ) else 0)
        - (if a*(b+2)+b+1 = Sx r ∧ c*(b+2)+b+1 = Sy r then (1 : ℤ) else 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine fN_legal b _ _ (fun x hx y hy hm hm' => ?_) (fun x hx y hy hm hm' => ?_)
    · have := NS_dh_ne R Sx Sy Tx Ty hF x y (fun r hr ⟨e1, e2⟩ => by
        have h1 := (hlat r hr).1
        have h2 := (hlat r hr).2.1
        rw [← e1] at h1
        rw [← e2] at h2
        omega)
      unfold dh at this
      exact this
    · have := NS_dv_ne R Sx Sy Tx Ty hF x y (fun r hr ⟨e1, e2⟩ => by
        have h1 := (hlat r hr).2.2.1
        have h2 := (hlat r hr).2.2.2
        rw [← e1] at h1
        rw [← e2] at h2
        omega)
      unfold dv at this
      exact this
  · refine fN_rim _ _ (fun x hx y hy hbd' => ?_)
    unfold NS
    rw [Finset.sum_eq_zero (fun r hr => Nr_zero_out _ _ _ _ x y (by
      have := hbd r (Finset.mem_range.mp hr)
      omega))]
    rfl
  · intro a c
    have m0 : ∀ t : ℕ, (t*(b+2)+b) % (b+2) = b := fun t => (dm (b+2) t b (by omega)).1
    have m1 : ∀ t : ℕ, (t*(b+2)+b+1) % (b+2) = b+1 := fun t => by
      rw [Nat.add_assoc]; exact (dm (b+2) t (b+1) (by omega)).1
    have m2 : ∀ t : ℕ, (t*(b+2)+b+2) % (b+2) = 0 := fun t => by
      have : t*(b+2)+b+2 = (t+1)*(b+2) + 0 := by ring
      rw [this]; exact (dm (b+2) (t+1) 0 (by omega)).1
    have nh : ∀ x y : ℕ, y % (b+2) ≠ b+1 → ∀ r < R, ¬ (x + 1 = Sx r ∧ y = Sy r) := by
      intro x y hy r hr ⟨_, e2⟩
      have h2 := (hlat r hr).2.1
      rw [← e2] at h2
      exact hy h2
    have nv : ∀ x y : ℕ, x % (b+2) ≠ b+1 → ∀ r < R, ¬ (x = Tx r ∧ y + 1 = Ty r) := by
      intro x y hx r hr ⟨e1, _⟩
      have h1 := (hlat r hr).2.2.1
      rw [← e1] at h1
      exact hx h1
    have b0 : b ≠ b+1 := by omega
    have b2 : (0 : ℕ) ≠ b+1 := by omega
    rw [ar_fN _ _ _
      (NS_dh_ne R Sx Sy Tx Ty hF _ _ (nh _ _ (by rw [m0]; exact b0)))
      (NS_dh_ne R Sx Sy Tx Ty hF _ _ (nh _ _ (by rw [m0]; exact b0)))
      (NS_dv_ne R Sx Sy Tx Ty hF _ _ (nv _ _ (by rw [m2]; exact b2)))
      (NS_dv_ne R Sx Sy Tx Ty hF _ _ (nv _ _ (by rw [m2]; exact b2)))
      (NS_dh_ne R Sx Sy Tx Ty hF _ _ (nh _ _ (by rw [m2]; exact b2)))
      (NS_dh_ne R Sx Sy Tx Ty hF _ _ (nh _ _ (by rw [m2]; exact b2)))
      (NS_dv_ne R Sx Sy Tx Ty hF _ _ (nv _ _ (by rw [m0]; exact b0)))
      (NS_dv_ne R Sx Sy Tx Ty hF _ _ (nv _ _ (by rw [m0]; exact b0))),
      NS_W8 R Sx Sy Tx Ty hF, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    rw [W8_val b hb _ _ _ _ (hF.1 r hr).1 (hF.1 r hr).2 _ _ (hlat r hr) (m1 a) (m1 c)]
    ring

theorem suff_reduce (k b : ℕ) (hk : 2 ≤ k) (hb : 0 < b) (z : Fin (2*k) → ℤ) (R : ℕ)
    (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty)
    (hlat : ∀ r < R, Sx r % (b+2) = b+1 ∧ Sy r % (b+2) = b+1 ∧ Tx r % (b+2) = b+1 ∧ Ty r % (b+2) = b+1)
    (hbd : ∀ r < R, 1 ≤ Sx r ∧ 1 ≤ Ty r ∧ Tx r < (4*k)*(b+2)+b ∧ Sy r < (4*k)*(b+2)+b)
    (hcount : ∀ a c, a < 4*k → c < 4*k →
      ∑ r ∈ Finset.range R, ((if a*(b+2)+b+1 = Tx r ∧ c*(b+2)+b+1 = Ty r then (1 : ℤ) else 0)
        - (if a*(b+2)+b+1 = Sx r ∧ c*(b+2)+b+1 = Sy r then (1 : ℤ) else 0)) = Pr k z a c) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  fits (profile z)) := by
  obtain ⟨hL, hR, hA⟩ := NS_fits b (4*k) R hb Sx Sy Tx Ty hF hlat hbd
  dsimp only
  refine ⟨fN (NS R Sx Sy Tx Ty), hL, hR, fun i => ?_⟩
  have e2 : ar (fN (NS R Sx Sy Tx Ty)) (i.1.val*(b+2)+b) (i.2.val*(b+2)+b) = 6 * Pr k z i.1.val i.2.val := by
    rw [hA, hcount _ _ i.1.isLt i.2.isLt]
  calc _ = ar (fN (NS R Sx Sy Tx Ty)) (i.1.val*(b+2)+b) (i.2.val*(b+2)+b) := by
          unfold ar pl hs vs stp
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
          ring_nf
    _ = 6 * Pr k z i.1.val i.2.val := e2
    _ = _ := rfl

def cl (b u : ℕ) : ℕ := u*(b+2)+b+1

lemma cl_lt (b u v : ℕ) (hb : 0 < b) (h : u < v) : cl b u + 3 ≤ cl b v := by
  have := mul_le_s (b+2) u v h
  unfold cl; omega

lemma cl_sep (b u v : ℕ) (hb : 0 < b) (h : u ≠ v) : sep (cl b u) (cl b v) := by
  unfold sep
  rcases Nat.lt_or_gt_of_ne h with c | c
  · left; exact cl_lt b u v hb c
  · right; exact cl_lt b v u hb c

lemma cl_inj (b u v : ℕ) (hb : 0 < b) : cl b u = cl b v ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    have := cl_sep b u v hb hne
    unfold sep at this; omega
  · intro h; rw [h]

lemma cl_mod (b u : ℕ) : cl b u % (b+2) = b+1 := by
  unfold cl; rw [Nat.add_assoc]; exact (dm (b+2) u (b+1) (by omega)).1

lemma cl_bd (b u s : ℕ) (h : u < s) : 1 ≤ cl b u ∧ cl b u < s*(b+2)+b := by
  have := mul_le_s (b+2) u s h
  unfold cl; omega

def SA (k : ℕ) (mm : ℕ → ℕ) (r : ℕ) : ℕ := if r < k-1 then r else k + mm (r-(k-1))
def SC (k : ℕ) (mm : ℕ → ℕ) (r : ℕ) : ℕ := if r < k-1 then 3*k + r else k + mm (r-(k-1))
def TA (k q : ℕ) (pp : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r < k-1 then (if r < q then k + pp r else 3*k + r) else 3*k + (r-(k-1))
def TC (k q : ℕ) (pp : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r < k-1 then (if r < q then k + pp r else r) else r - (k-1)

section FH
variable (k q : ℕ) (hk : 2 ≤ k) (hq : q ≤ k-1) (pp mm : ℕ → ℕ)
    (pl : ∀ i < q, pp i < 2*k) (ml : ∀ i < q, mm i < 2*k)
    (pi : ∀ i < q, ∀ j < q, pp i = pp j → i = j) (mi : ∀ i < q, ∀ j < q, mm i = mm j → i = j)
    (pm : ∀ i < q, ∀ j < q, pp i ≠ mm j)
include hk hq

include pl ml in
lemma fh1 (r : ℕ) (hr : r < k-1+q) :
    SA k mm r < TA k q pp r ∧ TC k q pp r < SC k mm r ∧ SC k mm r < 4*k ∧ TA k q pp r < 4*k := by
  have A1 : r < q → pp r < 2*k := pl r
  have A3 : r - (k-1) < q → mm (r-(k-1)) < 2*k := ml (r-(k-1))
  unfold SA SC TA TC
  split_ifs <;> omega

include mi in
lemma fhSA (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) (hne : r ≠ r') : SA k mm r ≠ SA k mm r' := by
  have A6 : r - (k-1) < q → r' - (k-1) < q → mm (r-(k-1)) = mm (r'-(k-1)) → r-(k-1) = r'-(k-1) :=
    fun a b => mi _ a _ b
  unfold SA
  split_ifs <;> omega

include ml mi in
lemma fhSC (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) (hne : r ≠ r') : SC k mm r ≠ SC k mm r' := by
  have A3 : r - (k-1) < q → mm (r-(k-1)) < 2*k := ml (r-(k-1))
  have A4 : r' - (k-1) < q → mm (r'-(k-1)) < 2*k := ml (r'-(k-1))
  have A6 : r - (k-1) < q → r' - (k-1) < q → mm (r-(k-1)) = mm (r'-(k-1)) → r-(k-1) = r'-(k-1) :=
    fun a b => mi _ a _ b
  unfold SC
  split_ifs <;> omega

include pl pi in
lemma fhTA (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) (hne : r ≠ r') :
    TA k q pp r ≠ TA k q pp r' := by
  have A1 : r < q → pp r < 2*k := pl r
  have A2 : r' < q → pp r' < 2*k := pl r'
  have A5 : r < q → r' < q → pp r = pp r' → r = r' := fun a b => pi r a r' b
  unfold TA
  split_ifs <;> omega

include pi in
lemma fhTC (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) (hne : r ≠ r') :
    TC k q pp r ≠ TC k q pp r' := by
  have A5 : r < q → r' < q → pp r = pp r' → r = r' := fun a b => pi r a r' b
  unfold TC
  split_ifs <;> omega

include pl ml pm in
lemma fhST (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) : SA k mm r ≠ TA k q pp r' := by
  have A2 : r' < q → pp r' < 2*k := pl r'
  have A3 : r - (k-1) < q → mm (r-(k-1)) < 2*k := ml (r-(k-1))
  have A8 : r' < q → r - (k-1) < q → pp r' ≠ mm (r-(k-1)) := fun a b => pm _ a _ b
  unfold SA TA
  split_ifs <;> omega

include pl ml pm in
lemma fhTS (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) : TC k q pp r ≠ SC k mm r' := by
  have A1 : r < q → pp r < 2*k := pl r
  have A4 : r' - (k-1) < q → mm (r'-(k-1)) < 2*k := ml (r'-(k-1))
  have A7 : r < q → r' - (k-1) < q → pp r ≠ mm (r'-(k-1)) := fun a b => pm _ a _ b
  unfold TC SC
  split_ifs <;> omega

end FH

lemma ind_sum2 (n a c : ℕ) (g : ℕ → ℕ) :
    ∑ r ∈ Finset.range n, (if a = r ∧ c = g r then (1 : ℤ) else 0) = if a < n ∧ c = g a then 1 else 0 := by
  have e : ∀ r ∈ Finset.range n, (if a = r ∧ c = g r then (1 : ℤ) else 0) =
      if r = a then (if c = g a then 1 else 0) else 0 := by
    intro r _
    by_cases h : r = a
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]
  rw [Finset.sum_congr rfl e, sum_ind]
  by_cases h1 : a < n <;> by_cases h2 : c = g a <;> simp [h1, h2]

lemma ind_sum3 (n a c k : ℕ) :
    ∑ j ∈ Finset.range n, (if a = 3*k + j ∧ c = j then (1 : ℤ) else 0) =
      if 3*k ≤ a ∧ a - 3*k < n ∧ c = a - 3*k then 1 else 0 := by
  have e : ∀ j ∈ Finset.range n, (if a = 3*k + j ∧ c = j then (1 : ℤ) else 0) =
      if j = a - 3*k then (if 3*k ≤ a ∧ c = a - 3*k then 1 else 0) else 0 := by
    intro j _
    by_cases h : j = a - 3*k
    · rw [if_pos h]
      by_cases h2 : 3*k ≤ a ∧ c = a - 3*k
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [Finset.sum_congr rfl e, sum_ind]
  split_ifs <;> omega

lemma count_holes (k q : ℕ) (hk : 2 ≤ k) (hq : q ≤ k-1) (pp mm : ℕ → ℕ) (z : Fin (2*k) → ℤ)
    (cnt : ∀ a, ∑ i ∈ Finset.range q, ((if a = k + pp i then (1 : ℤ) else 0)
      - (if a = k + mm i then (1 : ℤ) else 0)) = zz k z a) (a c : ℕ) :
    ∑ r ∈ Finset.range (k-1+q), ((if a = TA k q pp r ∧ c = TC k q pp r then (1 : ℤ) else 0)
      - (if a = SA k mm r ∧ c = SC k mm r then (1 : ℤ) else 0)) = Pr k z a c := by
  rw [Finset.sum_sub_distrib, Finset.sum_range_add, Finset.sum_range_add]
  have g2t : ∀ j ∈ Finset.range q, (if a = TA k q pp (k-1+j) ∧ c = TC k q pp (k-1+j) then (1 : ℤ) else 0)
      = if a = 3*k + j ∧ c = j then 1 else 0 := by
    intro j _
    have e1 : TA k q pp (k-1+j) = 3*k + j := by unfold TA; rw [if_neg (by omega)]; congr 1; omega
    have e2 : TC k q pp (k-1+j) = j := by unfold TC; rw [if_neg (by omega)]; omega
    rw [e1, e2]
  have g2s : ∀ j ∈ Finset.range q, (if a = SA k mm (k-1+j) ∧ c = SC k mm (k-1+j) then (1 : ℤ) else 0)
      = if a = c then (if a = k + mm j then 1 else 0) else 0 := by
    intro j _
    have e1 : SA k mm (k-1+j) = k + mm j := by unfold SA; rw [if_neg (by omega)]; congr 2; omega
    have e2 : SC k mm (k-1+j) = k + mm j := by unfold SC; rw [if_neg (by omega)]; congr 2; omega
    rw [e1, e2]
    split_ifs <;> omega
  have g1s : ∀ r ∈ Finset.range (k-1), (if a = SA k mm r ∧ c = SC k mm r then (1 : ℤ) else 0)
      = if a = r ∧ c = 3*k + r then 1 else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    unfold SA SC
    rw [if_pos hr, if_pos hr]
  have hsplit : k - 1 = q + (k-1-q) := by omega
  have g1t : ∑ r ∈ Finset.range (k-1), (if a = TA k q pp r ∧ c = TC k q pp r then (1 : ℤ) else 0) =
      ∑ r ∈ Finset.range q, (if a = c then (if a = k + pp r then (1 : ℤ) else 0) else 0) +
      ∑ j ∈ Finset.range (k-1-q), (if a = 3*k + (q+j) ∧ c = q + j then (1 : ℤ) else 0) := by
    rw [hsplit, Finset.sum_range_add]
    have e3 : q + (k - 1 - q) - q = k - 1 - q := by omega
    rw [e3]
    congr 1
    · refine Finset.sum_congr rfl (fun r hr => ?_)
      rw [Finset.mem_range] at hr
      have t1 : TA k q pp r = k + pp r := by simp [TA, hr, show r < k - 1 from by omega]
      have t2 : TC k q pp r = k + pp r := by simp [TC, hr, show r < k - 1 from by omega]
      rw [t1, t2]
      split_ifs <;> omega
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have t1 : TA k q pp (q+j) = 3*k + (q+j) := by
        simp [TA, show q + j < k - 1 from by omega]
      have t2 : TC k q pp (q+j) = q + j := by
        simp [TC, show q + j < k - 1 from by omega]
      rw [t1, t2]
  rw [Finset.sum_congr rfl g2t, Finset.sum_congr rfl g2s, Finset.sum_congr rfl g1s, g1t,
    ind_sum2 (k-1) a c (fun r => 3*k + r)]
  have comb : ∑ j ∈ Finset.range (k-1-q), (if a = 3*k + (q+j) ∧ c = q + j then (1 : ℤ) else 0) +
      ∑ j ∈ Finset.range q, (if a = 3*k + j ∧ c = j then (1 : ℤ) else 0) =
      ∑ j ∈ Finset.range (k-1), (if a = 3*k + j ∧ c = j then (1 : ℤ) else 0) := by
    rw [hsplit, Finset.sum_range_add, add_comm]
    have e3 : q + (k - 1 - q) - q = k - 1 - q := by omega
    rw [e3]
  rw [ind_sum3 (k-1) a c k] at comb
  have hc := cnt a
  rw [Finset.sum_sub_distrib] at hc
  rw [Pr_split k (by omega)]
  by_cases hac : a = c
  · subst hac
    simp only [if_pos (rfl : a = a)]
    split_ifs <;> omega
  · simp only [if_neg hac, if_neg (Ne.symm hac), Finset.sum_const_zero]
    split_ifs <;> omega

theorem suff_of (k b : ℕ) (hk : 2 ≤ k) (hb : 0 < b) (z : Fin (2*k) → ℤ) (q : ℕ) (hq : q ≤ k-1)
    (pp mm : ℕ → ℕ)
    (pl : ∀ i < q, pp i < 2*k) (ml : ∀ i < q, mm i < 2*k)
    (pi : ∀ i < q, ∀ j < q, pp i = pp j → i = j) (mi : ∀ i < q, ∀ j < q, mm i = mm j → i = j)
    (pm : ∀ i < q, ∀ j < q, pp i ≠ mm j)
    (cnt : ∀ a, ∑ i ∈ Finset.range q, ((if a = k + pp i then (1 : ℤ) else 0)
      - (if a = k + mm i then (1 : ℤ) else 0)) = zz k z a) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  fits (profile z)) := by
  have F1 := fun r hr => fh1 (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (mm := mm) (pl := pl)
    (ml := ml) r hr
  refine suff_reduce k b hk hb z (k-1+q) (fun r => cl b (SA k mm r)) (fun r => cl b (SC k mm r))
    (fun r => cl b (TA k q pp r)) (fun r => cl b (TC k q pp r)) ⟨?_, ?_, ?_⟩ ?_ ?_ ?_
  · intro r hr
    exact ⟨cl_lt b _ _ hb (F1 r hr).1, cl_lt b _ _ hb (F1 r hr).2.1⟩
  · intro r hr r' hr' hne
    exact ⟨cl_sep b _ _ hb (fhSA (k := k) (q := q) (hk := hk) (hq := hq) (mm := mm) (mi := mi) r r' hr hr' hne),
      cl_sep b _ _ hb (fhSC (k := k) (q := q) (hk := hk) (hq := hq) (mm := mm) (ml := ml) (mi := mi)
        r r' hr hr' hne),
      cl_sep b _ _ hb (fhTA (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (pl := pl) (pi := pi)
        r r' hr hr' hne),
      cl_sep b _ _ hb (fhTC (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (pi := pi)
        r r' hr hr' hne)⟩
  · intro r hr r' hr'
    exact ⟨cl_sep b _ _ hb (fhST (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (mm := mm) (pl := pl)
        (ml := ml) (pm := pm) r r' hr hr'),
      cl_sep b _ _ hb (fhTS (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (mm := mm) (pl := pl)
        (ml := ml) (pm := pm) r r' hr hr')⟩
  · intro r _
    exact ⟨cl_mod b _, cl_mod b _, cl_mod b _, cl_mod b _⟩
  · intro r hr
    have h := F1 r hr
    exact ⟨(cl_bd b _ (4*k) (by omega)).1, (cl_bd b _ (4*k) (by omega)).1,
      (cl_bd b _ (4*k) h.2.2.2).2, (cl_bd b _ (4*k) h.2.2.1).2⟩
  · intro a c _ _
    show ∑ r ∈ Finset.range (k-1+q), ((if cl b a = cl b (TA k q pp r) ∧ cl b c = cl b (TC k q pp r)
      then (1 : ℤ) else 0) - (if cl b a = cl b (SA k mm r) ∧ cl b c = cl b (SC k mm r) then (1 : ℤ) else 0))
      = Pr k z a c
    simp only [cl_inj b _ _ hb]
    exact count_holes k q hk hq pp mm z cnt a c

lemma enum (k : ℕ) (s : Finset (Fin (2*k))) (n : ℕ) (hn : s.card = n) : ∃ pp : ℕ → ℕ,
    (∀ i < n, pp i < 2*k) ∧ (∀ i < n, ∀ j < n, pp i = pp j → i = j) ∧
    (∀ i < n, ∃ t ∈ s, pp i = t.val) ∧
    (∀ a, ∑ i ∈ Finset.range n, (if a = k + pp i then (1 : ℤ) else 0) =
      ∑ t ∈ s, (if a = k + t.val then (1 : ℤ) else 0)) := by
  let e := s.equivFinOfCardEq hn
  refine ⟨fun i => if h : i < n then (e.symm ⟨i, h⟩).val.val else 0, fun i hi => ?_,
    fun i hi j hj hij => ?_, fun i hi => ?_, fun a => ?_⟩
  · simp only [dif_pos hi]
    exact (e.symm ⟨i, hi⟩).val.isLt
  · simp only [dif_pos hi, dif_pos hj] at hij
    have h1 : e.symm ⟨i, hi⟩ = e.symm ⟨j, hj⟩ := Subtype.ext (Fin.ext hij)
    have h2 := congrArg Fin.val (e.symm.injective h1)
    simpa using h2
  · refine ⟨(e.symm ⟨i, hi⟩).val, (e.symm ⟨i, hi⟩).prop, ?_⟩
    simp only [dif_pos hi]
  · rw [← Fin.sum_univ_eq_sum_range (fun i => if a = k + (if h : i < n then (e.symm ⟨i, h⟩).val.val else 0)
      then (1 : ℤ) else 0) n]
    have e1 : ∀ i : Fin n, (if a = k + (if h : i.val < n then (e.symm ⟨i.val, h⟩).val.val else 0)
        then (1 : ℤ) else 0) = (fun x : s => if a = k + x.val.val then (1 : ℤ) else 0) (e.symm i) := by
      intro i
      simp only [dif_pos i.isLt]
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Equiv.sum_comp e.symm
      (fun x : s => if a = k + x.val.val then (1 : ℤ) else 0)]
    exact Finset.sum_coe_sort s (fun t => if a = k + t.val then (1 : ℤ) else 0)

lemma good_data (k : ℕ) (z : Fin (2*k) → ℤ) (hz : GoodZ k z) : ∃ q : ℕ, ∃ pp mm : ℕ → ℕ, q ≤ k-1 ∧
    (∀ i < q, pp i < 2*k) ∧ (∀ i < q, mm i < 2*k) ∧
    (∀ i < q, ∀ j < q, pp i = pp j → i = j) ∧ (∀ i < q, ∀ j < q, mm i = mm j → i = j) ∧
    (∀ i < q, ∀ j < q, pp i ≠ mm j) ∧
    (∀ a, ∑ i ∈ Finset.range q, ((if a = k + pp i then (1 : ℤ) else 0)
      - (if a = k + mm i then (1 : ℤ) else 0)) = zz k z a) := by
  obtain ⟨h1, h2, h3⟩ := hz
  let P := Finset.univ.filter (fun t : Fin (2*k) => z t = 1)
  let M := Finset.univ.filter (fun t : Fin (2*k) => z t = -1)
  have tern : ∀ t, z t = (if z t = 1 then (1 : ℤ) else 0) - (if z t = -1 then (1 : ℤ) else 0) := by
    intro t
    have := h1 t
    split_ifs <;> omega
  have hPM : P.card = M.card := by
    have e : ∑ t, z t = (P.card : ℤ) - M.card := by
      rw [Finset.sum_congr rfl (fun t _ => tern t), Finset.sum_sub_distrib, Finset.sum_boole,
        Finset.sum_boole]
    rw [h2] at e
    omega
  have hq : P.card ≤ k-1 := by
    have e := h3 P
    have e2 : ∑ i ∈ P, z i = ∑ i ∈ P, (1 : ℤ) := Finset.sum_congr rfl (fun t ht => by
      simp only [P, Finset.mem_filter] at ht
      exact ht.2)
    rw [e2] at e
    simp at e
    omega
  obtain ⟨pp, pl, pi, pmem, psum⟩ := enum k P P.card rfl
  obtain ⟨mm, ml, mi, mmem, msum⟩ := enum k M P.card hPM.symm
  refine ⟨P.card, pp, mm, hq, pl, ml, pi, mi, fun i hi j hj hij => ?_, fun a => ?_⟩
  · obtain ⟨t, ht, e1⟩ := pmem i hi
    obtain ⟨t', ht', e2⟩ := mmem j hj
    have : t = t' := Fin.ext (by omega)
    subst this
    simp only [P, M, Finset.mem_filter] at ht ht'
    rw [ht.2] at ht'
    exact absurd ht'.2 (by norm_num)
  · rw [Finset.sum_sub_distrib, psum, msum]
    simp only [P, M, Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    unfold zz
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have := h1 t
    split_ifs <;> omega

theorem char_suf (k b : ℕ) (hk : 2 ≤ k) (hb : 0 < b) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  ∀ z, GoodZ k z → fits (profile z)) := by
  intro s l p D mesh C legal rim step hx vy around F V fits profile z hz
  obtain ⟨q, pp, mm, hq, pl, ml, pi, mi, pm, cnt⟩ := good_data k z hz
  exact suff_of k b hk hb z q hq pp mm pl ml pi mi pm cnt

theorem char_fits (k b : ℕ) (hk : 2 ≤ k) (hb : 0 < b) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  ∀ z, fits (profile z) ↔ GoodZ k z) := by
  have h1 := char_nec k b hk hb
  have h2 := char_suf k b hk hb
  dsimp only at h1 h2 ⊢
  exact fun z => ⟨h1 z, h2 z⟩

section DC
variable {Q A : Type} (tl hd : A → Q) (wt : A → ℤ)

def PFT : Q → Q → List A → Prop
  | q, q0, [] => q = q0
  | q, q0, a :: p => hd a = q ∧ PFT (tl a) q0 p

def wsum (l : List A) : ℤ := (l.map wt).sum

lemma wsum_cons (a : A) (l : List A) : wsum wt (a :: l) = wt a + wsum wt l := by
  simp [wsum]

lemma wsum_append (l1 l2 : List A) : wsum wt (l1 ++ l2) = wsum wt l1 + wsum wt l2 := by
  simp [wsum]

lemma pft_append (l1 l2 : List A) : ∀ q q0 : Q,
    PFT tl hd q q0 (l1 ++ l2) ↔ ∃ m, PFT tl hd q m l1 ∧ PFT tl hd m q0 l2 := by
  induction l1 with
  | nil =>
    intro q q0
    constructor
    · intro h; exact ⟨q, rfl, h⟩
    · rintro ⟨m, hm, h⟩
      have : q = m := hm
      subst this; exact h
  | cons a l ih =>
    intro q q0
    show (hd a = q ∧ PFT tl hd (tl a) q0 (l ++ l2)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h1, m, h2, h3⟩; exact ⟨m, ⟨h1, h2⟩, h3⟩
    · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨h1, m, h2, h3⟩

lemma pft_wsum (κ : Q → ℤ) (hκ : ∀ a, κ (hd a) - κ (tl a) ≤ wt a) :
    ∀ (p : List A) (q q0 : Q), PFT tl hd q q0 p → κ q - κ q0 ≤ wsum wt p := by
  intro p
  induction p with
  | nil =>
    intro q q0 h
    have : q = q0 := h
    subst this; simp [wsum]
  | cons a l ih =>
    intro q q0 h
    obtain ⟨h1, h2⟩ := h
    have := ih _ _ h2
    have := hκ a
    rw [wsum_cons]; subst h1; linarith

def IsCyc (c : List A) : Prop := c ≠ [] ∧ ∃ q, PFT tl hd q q c ∧ (c.map tl).Nodup

def SP (q : Q) (p : List A) : Prop := (∃ q0, PFT tl hd q q0 p) ∧ (q :: p.map tl).Nodup

theorem dc_feasible [Fintype A] (hc : ∀ c, IsCyc tl hd c → 0 ≤ wsum wt c) :
    ∃ κ : Q → ℤ, ∀ a, κ (hd a) - κ (tl a) ≤ wt a := by
  classical
  let S : Q → Finset ℤ := fun q =>
    ((Finset.univ : Finset {l : List A // l.Nodup}).filter (fun l => SP tl hd q l.1)).image
      (fun l => wsum wt l.1)
  have hne : ∀ q, (S q).Nonempty := by
    intro q
    refine ⟨wsum wt [], Finset.mem_image.2 ⟨⟨[], List.nodup_nil⟩, ?_, rfl⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨q, rfl⟩, by simp⟩
  let κ : Q → ℤ := fun q => (S q).min' (hne q)
  have hle : ∀ q p, SP tl hd q p → κ q ≤ wsum wt p := by
    intro q p hp
    apply Finset.min'_le
    have hnd : p.Nodup := List.Nodup.of_map tl (List.nodup_cons.1 hp.2).2
    exact Finset.mem_image.2 ⟨⟨p, hnd⟩, by simpa using hp, rfl⟩
  have hex : ∀ q, ∃ p, SP tl hd q p ∧ wsum wt p = κ q := by
    intro q
    have := Finset.min'_mem (S q) (hne q)
    obtain ⟨l, hl, he⟩ := Finset.mem_image.1 this
    exact ⟨l.1, by simpa using hl, he⟩
  refine ⟨κ, fun a => ?_⟩
  obtain ⟨p, ⟨⟨q0, hp⟩, hnd⟩, hw⟩ := hex (tl a)
  by_cases hm : hd a ∈ tl a :: p.map tl
  · rcases List.mem_cons.1 hm with h | h
    ·
      have hcyc : IsCyc tl hd [a] := by
        refine ⟨by simp, hd a, ?_, by simp⟩
        exact ⟨rfl, h.symm⟩
      have := hc _ hcyc
      rw [wsum_cons] at this
      simp [wsum] at this
      rw [h]; linarith
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
      obtain ⟨m, hs, hxt⟩ := (pft_append tl hd s (x :: t) _ _).1 hp
      obtain ⟨hxm, ht⟩ := hxt
      have hnd' : (tl a :: (s.map tl ++ tl x :: t.map tl)).Nodup := by simpa using hnd
      have hcyc : IsCyc tl hd (a :: (s ++ [x])) := by
        refine ⟨by simp, hd a, ?_, ?_⟩
        · refine ⟨rfl, (pft_append tl hd s [x] _ _).2 ⟨m, hs, hxm, ?_⟩⟩
          exact hxe
        · have hsub : (tl a :: (s.map tl ++ [tl x])).Sublist
              (tl a :: (s.map tl ++ tl x :: t.map tl)) := by
            apply List.Sublist.cons_cons
            apply List.Sublist.append_left
            simp
          have := hnd'.sublist hsub
          simpa using this
      have h1 := hc _ hcyc
      have hsp : SP tl hd (hd a) t := by
        refine ⟨⟨q0, by rw [← hxe]; exact ht⟩, ?_⟩
        have hsub : (tl x :: t.map tl).Sublist (tl a :: (s.map tl ++ tl x :: t.map tl)) := by
          apply List.Sublist.cons
          exact List.sublist_append_right _ _
        rw [← hxe]; exact hnd'.sublist hsub
      have h2 := hle _ _ hsp
      have hx1 : wsum wt [x] = wt x := by simp [wsum]
      rw [wsum_cons, wsum_append, hx1] at h1
      rw [wsum_append, wsum_cons] at hw
      linarith
  · have hsp : SP tl hd (hd a) (a :: p) := by
      refine ⟨⟨q0, rfl, hp⟩, ?_⟩
      rw [List.map_cons]; exact List.nodup_cons.2 ⟨hm, hnd⟩
    have := hle _ _ hsp
    rw [wsum_cons] at this
    linarith

theorem dc_cycle [Fintype A] (hinf : ¬ ∃ κ : Q → ℤ, ∀ a, κ (hd a) - κ (tl a) ≤ wt a) :
    ∃ c, IsCyc tl hd c ∧ wsum wt c < 0 := by
  by_contra h
  exact hinf (dc_feasible tl hd wt (fun c hc => by
    by_contra h'
    exact h ⟨c, hc, lt_of_not_ge h'⟩))

lemma pft_perm : ∀ (l : List A) (q q0 : Q), PFT tl hd q q0 l →
    (q0 :: l.map hd).Perm (q :: l.map tl) := by
  intro l
  induction l with
  | nil => intro q q0 h; have : q = q0 := h; subst this; exact List.Perm.refl _
  | cons a p ih =>
    intro q q0 h
    obtain ⟨h1, h2⟩ := h
    have := ih _ _ h2
    simp only [List.map_cons]
    subst h1
    exact (List.Perm.swap _ _ _).symm.trans (List.Perm.cons _ this)

lemma cyc_perm (c : List A) (hc : IsCyc tl hd c) : (c.map hd).Perm (c.map tl) := by
  obtain ⟨_, q, hq, _⟩ := hc
  exact (List.perm_cons q).1 (pft_perm tl hd c q q hq)

end DC

section Core
open Classical

variable {N r g : ℕ} (src dst : Fin r → Fin N) (bound : Fin N → Fin N → Option ℤ)

def ER : Fin N → Fin N → Prop := fun u v => ∃ t : Fin r, src t = u ∧ dst t = v

abbrev stE : Setoid (Fin N) := Relation.EqvGen.setoid (ER src dst)

abbrev Arc := {p : Fin N × Fin N // bound p.1 p.2 ≠ none}

def tlA (a : Arc bound) : Quotient (stE src dst) := Quotient.mk _ a.1.1
def hdA (a : Arc bound) : Quotient (stE src dst) := Quotient.mk _ a.1.2

def wtA (G : Fin N → ℤ) (a : Arc bound) : ℤ := (bound a.1.1 a.1.2).getD 0 - G a.1.2 + G a.1.1

def Fc (c : List (Arc bound)) : ℤ := (c.map (fun b => (bound b.1.1 b.1.2).getD 0)).sum

def dG (c : List (Arc bound)) (G : Fin N → ℤ) : ℤ := (c.map (fun b => G b.1.1 - G b.1.2)).sum

lemma wsum_split (G : Fin N → ℤ) (c : List (Arc bound)) :
    wsum (wtA bound G) c = Fc bound c + dG bound c G := by
  induction c with
  | nil => simp [wsum, Fc, dG]
  | cons a l ih =>
    simp only [wsum, Fc, dG, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; unfold wtA; ring

lemma dG_mid (c : List (Arc bound)) (G1 G2 G3 : Fin N → ℤ) (h : ∀ v, 2 * G3 v = G1 v + G2 v) :
    2 * dG bound c G3 = dG bound c G1 + dG bound c G2 := by
  induction c with
  | nil => simp [dG]
  | cons a l ih =>
    simp only [dG, List.map_cons, List.sum_cons] at ih ⊢
    have h1 := h a.1.1
    have h2 := h a.1.2
    linarith

variable {n : ℕ} (label : Fin r → Fin n) (shift : Fin r → ℤ)

def Feas (z : Fin n → ℤ) : Prop := ∃ H : Fin N → ℤ,
  (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧ ∀ a, z (label a) = shift a + H (dst a) - H (src a)

lemma feas_of_kappa (z : Fin n → ℤ) (G : Fin N → ℤ)
    (hG : ∀ a, G (dst a) - G (src a) = z (label a) - shift a)
    (κ : Quotient (stE src dst) → ℤ)
    (hκ : ∀ a, κ (hdA src dst bound a) - κ (tlA src dst bound a) ≤ wtA bound G a) :
    Feas src dst bound label shift z := by
  refine ⟨fun v => G v + κ (Quotient.mk _ v), ?_, ?_⟩
  · intro u v c huv
    have hne : bound u v ≠ none := by rw [huv]; simp
    have := hκ ⟨(u, v), hne⟩
    simp only [hdA, tlA, wtA, huv, Option.getD_some] at this
    linarith
  · intro a
    have hq : (Quotient.mk (stE src dst) (dst a)) = Quotient.mk _ (src a) :=
      Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨a, rfl, rfl⟩))
    have := hG a
    simp only [hq]
    linarith

lemma kappa_of_feas (z : Fin n → ℤ) (G : Fin N → ℤ)
    (hG : ∀ a, G (dst a) - G (src a) = z (label a) - shift a)
    (hF : Feas src dst bound label shift z) :
    ∃ κ : Quotient (stE src dst) → ℤ,
      ∀ a, κ (hdA src dst bound a) - κ (tlA src dst bound a) ≤ wtA bound G a := by
  obtain ⟨H, hb, hr⟩ := hF
  have hc : ∀ x y, Relation.EqvGen (ER src dst) x y → H x - G x = H y - G y := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      obtain ⟨t, rfl, rfl⟩ := h
      have := hr t; have := hG t; linarith
    | refl => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y w _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨Quotient.lift (fun v => H v - G v) (fun x y h => hc x y h), ?_⟩
  intro a
  obtain ⟨⟨u, v⟩, hne⟩ := a
  obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.1 hne
  have := hb u v c hc'
  simp only [hdA, tlA, wtA, Quotient.lift_mk, hc', Option.getD_some]
  linarith

end Core

section Core2
open Classical

variable {N r g : ℕ} (src dst : Fin r → Fin N) (bound : Fin N → Fin N → Option ℤ)
  (part : Fin r → Fin g)

noncomputable def rho (hsp : Function.Surjective part) (j : Fin g) : Fin N :=
  src (Classical.choose (hsp j))

noncomputable def cls (hsp : Function.Surjective part) (j : Fin g) : Quotient (stE src dst) :=
  Quotient.mk _ (rho src part hsp j)

lemma cls_src (hsp : Function.Surjective part)
    (hpart : ∀ a b', part a = part b' ↔ Relation.EqvGen (ER src dst) (src a) (src b'))
    (t : Fin r) : Quotient.mk (stE src dst) (src t) = cls src dst part hsp (part t) := by
  have hs := Classical.choose_spec (hsp (part t))
  apply Quotient.sound
  exact (hpart _ _).1 hs.symm

lemma cls_dst (hsp : Function.Surjective part)
    (hpart : ∀ a b', part a = part b' ↔ Relation.EqvGen (ER src dst) (src a) (src b'))
    (t : Fin r) : Quotient.mk (stE src dst) (dst t) = cls src dst part hsp (part t) := by
  rw [← cls_src src dst part hsp hpart t]
  exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨t, rfl, rfl⟩))

lemma cls_inj (hsp : Function.Surjective part)
    (hpart : ∀ a b', part a = part b' ↔ Relation.EqvGen (ER src dst) (src a) (src b')) :
    Function.Injective (cls src dst part hsp) := by
  intro j j' h
  have h1 := Classical.choose_spec (hsp j)
  have h2 := Classical.choose_spec (hsp j')
  have := (hpart _ _).2 (Quotient.exact h)
  rw [← h1, ← h2]; exact this

def Tch (v : Fin N) : Prop := ∃ t, src t = v ∨ dst t = v

lemma eqv_tch (x y : Fin N) (h : Relation.EqvGen (ER src dst) x y) :
    x = y ∨ (Tch src dst x ∧ Tch src dst y) := by
  induction h with
  | rel x y h => obtain ⟨t, rfl, rfl⟩ := h; exact Or.inr ⟨⟨t, Or.inl rfl⟩, ⟨t, Or.inr rfl⟩⟩
  | refl => exact Or.inl rfl
  | symm x y _ ih => rcases ih with h | h; exact Or.inl h.symm; exact Or.inr ⟨h.2, h.1⟩
  | trans x y w _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · subst h1; exact Or.inr h2
    · subst h2; exact Or.inr h1
    · exact Or.inr ⟨h1.1, h2.2⟩

noncomputable def xq (c : List (Arc bound)) (q : Quotient (stE src dst)) : Fin N :=
  if h : ∃ b ∈ c, tlA src dst bound b = q then (Classical.choose h).1.1 else q.out

noncomputable def eq' (c : List (Arc bound)) (q : Quotient (stE src dst)) : Fin N :=
  if h : ∃ b ∈ c, hdA src dst bound b = q then (Classical.choose h).1.2 else q.out

lemma xq_mem (c : List (Arc bound)) (q : Quotient (stE src dst)) :
    Quotient.mk _ (xq src dst bound c q) = q := by
  unfold xq
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact Quotient.out_eq q

lemma eq_mem (c : List (Arc bound)) (q : Quotient (stE src dst)) :
    Quotient.mk _ (eq' src dst bound c q) = q := by
  unfold eq'
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact Quotient.out_eq q

lemma xq_of_mem (c : List (Arc bound)) (hnd : (c.map (tlA src dst bound)).Nodup)
    (b : Arc bound) (hb : b ∈ c) : xq src dst bound c (tlA src dst bound b) = b.1.1 := by
  unfold xq
  have h : ∃ b' ∈ c, tlA src dst bound b' = tlA src dst bound b := ⟨b, hb, rfl⟩
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  have := List.inj_on_of_nodup_map hnd hs.1 hb hs.2
  rw [this]

lemma eq_of_mem (c : List (Arc bound)) (hnd : (c.map (hdA src dst bound)).Nodup)
    (b : Arc bound) (hb : b ∈ c) : eq' src dst bound c (hdA src dst bound b) = b.1.2 := by
  unfold eq'
  have h : ∃ b' ∈ c, hdA src dst bound b' = hdA src dst bound b := ⟨b, hb, rfl⟩
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  have := List.inj_on_of_nodup_map hnd hs.1 hb hs.2
  rw [this]

theorem dG_formula (hsp : Function.Surjective part)
    (hpart : ∀ a b', part a = part b' ↔ Relation.EqvGen (ER src dst) (src a) (src b'))
    (c : List (Arc bound)) (hc : IsCyc (tlA src dst bound) (hdA src dst bound) c)
    (G : Fin N → ℤ) :
    dG bound c G = ∑ j, (G (xq src dst bound c (cls src dst part hsp j)) -
      G (eq' src dst bound c (cls src dst part hsp j))) := by
  have hnd : (c.map (tlA src dst bound)).Nodup := hc.2.choose_spec.2
  have hperm := cyc_perm _ _ c hc
  have hnd2 : (c.map (hdA src dst bound)).Nodup := hperm.nodup_iff.2 hnd
  have hcn : c.Nodup := List.Nodup.of_map _ hnd
  set f : Quotient (stE src dst) → ℤ :=
    fun q => G (xq src dst bound c q) - G (eq' src dst bound c q) with hf
  have hA : dG bound c G = ∑ b ∈ c.toFinset, (G b.1.1 - G b.1.2) := by
    unfold dG; rw [List.sum_toFinset _ hcn]
  have hT : c.toFinset.image (hdA src dst bound) = c.toFinset.image (tlA src dst bound) := by
    ext q
    simp only [Finset.mem_image, List.mem_toFinset]
    have := hperm.mem_iff (a := q)
    simp only [List.mem_map] at this
    exact this
  have hB : ∑ b ∈ c.toFinset, G b.1.1 =
      ∑ q ∈ c.toFinset.image (tlA src dst bound), G (xq src dst bound c q) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro b hb
      rw [xq_of_mem src dst bound c hnd b (List.mem_toFinset.1 hb)]
    · intro x hx y hy hxy
      exact List.inj_on_of_nodup_map hnd (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hy) hxy
  have hB2 : ∑ b ∈ c.toFinset, G b.1.2 =
      ∑ q ∈ c.toFinset.image (tlA src dst bound), G (eq' src dst bound c q) := by
    rw [← hT, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro b hb
      rw [eq_of_mem src dst bound c hnd2 b (List.mem_toFinset.1 hb)]
    · intro x hx y hy hxy
      exact List.inj_on_of_nodup_map hnd2 (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hy) hxy
  have hC : dG bound c G = ∑ q ∈ c.toFinset.image (tlA src dst bound), f q := by
    rw [hA, Finset.sum_sub_distrib, hB, hB2, ← Finset.sum_sub_distrib]
  have hD : ∑ q ∈ c.toFinset.image (tlA src dst bound), f q = ∑ q, f q := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    have h1 : ¬ ∃ b ∈ c, tlA src dst bound b = q := by
      rintro ⟨b, hb, rfl⟩; exact hq (Finset.mem_image.2 ⟨b, List.mem_toFinset.2 hb, rfl⟩)
    have h2 : ¬ ∃ b ∈ c, hdA src dst bound b = q := by
      rintro ⟨b, hb, rfl⟩
      rw [← hT] at hq
      exact hq (Finset.mem_image.2 ⟨b, List.mem_toFinset.2 hb, rfl⟩)
    simp only [hf, xq, eq', dif_neg h1, dif_neg h2, sub_self]
  have hE : ∑ q, f q = ∑ q ∈ Finset.univ.image (cls src dst part hsp), f q := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    have hx := xq_mem src dst bound c q
    have he := eq_mem src dst bound c q
    have hxe : Relation.EqvGen (ER src dst) (xq src dst bound c q) (eq' src dst bound c q) :=
      Quotient.exact (hx.trans he.symm)
    rcases eqv_tch src dst _ _ hxe with h | h
    · simp only [hf, h, sub_self]
    · exfalso
      obtain ⟨t, ht⟩ := h.1
      apply hq
      refine Finset.mem_image.2 ⟨part t, Finset.mem_univ _, ?_⟩
      rcases ht with ht | ht
      · rw [← cls_src src dst part hsp hpart t, ht, hx]
      · rw [← cls_dst src dst part hsp hpart t, ht, hx]
  rw [hC, hD, hE, Finset.sum_image (fun x _ y _ h => cls_inj src dst part hsp hpart h)]

end Core2

section Tree
open Classical

variable {N r : ℕ} (src dst : Fin r → Fin N)

def Adj (t : Fin r) (u v : Fin N) : Prop := (src t = u ∧ dst t = v) ∨ (src t = v ∧ dst t = u)

def Rch (ρ : Fin N) : ℕ → Fin N → Prop
  | 0, v => v = ρ
  | n+1, v => Rch ρ n v ∨ ∃ t u, Adj src dst t u v ∧ Rch ρ n u

lemma rch_step (ρ : Fin N) (n : ℕ) (t : Fin r) (u v : Fin N) (h : Adj src dst t u v)
    (hu : Rch src dst ρ n u) : Rch src dst ρ (n+1) v := Or.inr ⟨t, u, h, hu⟩

lemma rch_eqv (ρ x y : Fin N) (h : Relation.EqvGen (ER src dst) x y) :
    (∃ n, Rch src dst ρ n x) ↔ (∃ n, Rch src dst ρ n y) := by
  induction h with
  | rel x y h =>
    obtain ⟨t, rfl, rfl⟩ := h
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n+1, rch_step src dst ρ n t _ _ (Or.inl ⟨rfl, rfl⟩) hn⟩
    · rintro ⟨n, hn⟩; exact ⟨n+1, rch_step src dst ρ n t _ _ (Or.inr ⟨rfl, rfl⟩) hn⟩
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y w _ _ ih1 ih2 => exact ih1.trans ih2

noncomputable def dst' (ρ v : Fin N) : ℕ :=
  if h : ∃ n, Rch src dst ρ n v then Nat.find h else 0

lemma parent_ex (ρ v : Fin N) (hv : ∃ n, Rch src dst ρ n v) (hne : v ≠ ρ) :
    ∃ t u, Adj src dst t u v ∧ (∃ n, Rch src dst ρ n u) ∧ dst' src dst ρ u + 1 = dst' src dst ρ v := by
  have hd : dst' src dst ρ v = Nat.find hv := dif_pos hv
  have hs := Nat.find_spec hv
  rcases hn : Nat.find hv with _ | d
  · rw [hn] at hs; exact absurd hs hne
  · rw [hn] at hs
    rcases hs with hs | ⟨t, u, ht, hu⟩
    · exact absurd hs (Nat.find_min hv (by omega))
    · refine ⟨t, u, ht, ⟨d, hu⟩, ?_⟩
      have hu' : ∃ n, Rch src dst ρ n u := ⟨d, hu⟩
      have hdu : dst' src dst ρ u = Nat.find hu' := dif_pos hu'
      have h1 : Nat.find hu' ≤ d := Nat.find_min' hu' hu
      have h2 : Nat.find hv ≤ Nat.find hu' + 1 :=
        Nat.find_min' hv (rch_step src dst ρ _ t u v ht (Nat.find_spec hu'))
      omega

noncomputable def tau (ρ v : Fin N) : Option (Fin r) :=
  if h : (∃ n, Rch src dst ρ n v) ∧ v ≠ ρ then some (Classical.choose (parent_ex src dst ρ v h.1 h.2))
  else none

lemma tau_inj (ρ v v' : Fin N) (hv : ∃ n, Rch src dst ρ n v) (hv' : ∃ n, Rch src dst ρ n v')
    (h : tau src dst ρ v = tau src dst ρ v') : v = v' := by
  by_contra hne
  unfold tau at h
  by_cases h1 : v = ρ <;> by_cases h2 : v' = ρ
  · exact hne (h1.trans h2.symm)
  · rw [dif_neg (by tauto), dif_pos ⟨hv', h2⟩] at h; exact absurd h (by simp)
  · rw [dif_pos ⟨hv, h1⟩, dif_neg (by tauto)] at h; exact absurd h (by simp)
  · rw [dif_pos ⟨hv, h1⟩, dif_pos ⟨hv', h2⟩] at h
    have h' := Option.some.inj h
    obtain ⟨u, hu, -, hd⟩ := Classical.choose_spec (parent_ex src dst ρ v hv h1)
    obtain ⟨u', hu', -, hd'⟩ := Classical.choose_spec (parent_ex src dst ρ v' hv' h2)
    rw [h'] at hu
    set t := Classical.choose (parent_ex src dst ρ v' hv' h2)
    unfold Adj at hu hu'
    rcases hu with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hu' with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact hne (a2.symm.trans b2)
    · have e1 : u = v' := a1.symm.trans b1
      have e2 : u' = v := b2.symm.trans a2
      rw [e1] at hd; rw [e2] at hd'; omega
    · have e1 : u = v' := a2.symm.trans b2
      have e2 : u' = v := b1.symm.trans a1
      rw [e1] at hd; rw [e2] at hd'; omega
    · exact hne (a1.symm.trans b1)

lemma tau_adj (ρ v : Fin N) (t : Fin r) (h : tau src dst ρ v = some t) : src t = v ∨ dst t = v := by
  unfold tau at h
  split_ifs at h with h1
  · have h' := Option.some.inj h
    obtain ⟨u, hu, -, -⟩ := Classical.choose_spec (parent_ex src dst ρ v h1.1 h1.2)
    rw [h'] at hu
    rcases hu with ⟨_, a⟩ | ⟨a, _⟩
    · exact Or.inr a
    · exact Or.inl a

end Tree

section Main
open Classical

variable {n N r g : ℕ} (label : Fin r → Fin n) (src dst : Fin r → Fin N) (shift : Fin r → ℤ)
  (bound : Fin N → Fin N → Option ℤ) (part : Fin r → Fin g)

noncomputable def sig (hsp : Function.Surjective part) (c : List (Arc bound)) (j : Fin g) :
    Option (Fin r) × Option (Fin r) :=
  if xq src dst bound c (cls src dst part hsp j) = eq' src dst bound c (cls src dst part hsp j)
  then (none, none)
  else (tau src dst (rho src part hsp j) (eq' src dst bound c (cls src dst part hsp j)),
        tau src dst (rho src part hsp j) (xq src dst bound c (cls src dst part hsp j)))

lemma reach_cls (hsp : Function.Surjective part) (j : Fin g) (v : Fin N)
    (hv : Quotient.mk (stE src dst) v = cls src dst part hsp j) :
    ∃ n, Rch src dst (rho src part hsp j) n v := by
  have h : Quotient.mk (stE src dst) (rho src part hsp j) = Quotient.mk (stE src dst) v := hv.symm
  exact (rch_eqv src dst _ _ v (Quotient.exact h)).1 ⟨0, rfl⟩

lemma sig_term (hsp : Function.Surjective part) (c c' : List (Arc bound)) (j : Fin g)
    (h : sig src dst bound part hsp c j = sig src dst bound part hsp c' j) (G : Fin N → ℤ) :
    G (xq src dst bound c (cls src dst part hsp j)) - G (eq' src dst bound c (cls src dst part hsp j)) =
    G (xq src dst bound c' (cls src dst part hsp j)) - G (eq' src dst bound c' (cls src dst part hsp j)) := by
  have rx := reach_cls src dst part hsp j _ (xq_mem src dst bound c (cls src dst part hsp j))
  have re := reach_cls src dst part hsp j _ (eq_mem src dst bound c (cls src dst part hsp j))
  have rx' := reach_cls src dst part hsp j _ (xq_mem src dst bound c' (cls src dst part hsp j))
  have re' := reach_cls src dst part hsp j _ (eq_mem src dst bound c' (cls src dst part hsp j))
  unfold sig at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]; ring
  · have := (Prod.mk.inj h)
    exact absurd (tau_inj src dst _ _ _ re' rx' (this.1.symm.trans this.2)).symm h2
  · have := (Prod.mk.inj h)
    exact absurd (tau_inj src dst _ _ _ re rx (this.1.trans this.2.symm)).symm h1
  · have := (Prod.mk.inj h)
    rw [tau_inj src dst _ _ _ re re' this.1, tau_inj src dst _ _ _ rx rx' this.2]

lemma sig_none_or (hsp : Function.Surjective part) (c : List (Arc bound)) (j : Fin g) :
    sig src dst bound part hsp c j = (none, none) ∨
      (sig src dst bound part hsp c j).1 ≠ (sig src dst bound part hsp c j).2 := by
  unfold sig
  split_ifs with h1
  · exact Or.inl rfl
  · right
    intro h
    exact h1 (tau_inj src dst _ _ _
      (reach_cls src dst part hsp j _ (xq_mem src dst bound c (cls src dst part hsp j)))
      (reach_cls src dst part hsp j _ (eq_mem src dst bound c (cls src dst part hsp j))) h.symm)

noncomputable def Oset (j : Fin g) : Finset (Option (Fin r)) :=
  insert none ((Finset.univ.filter (fun a => part a = j)).image some)

lemma tau_mem (hsp : Function.Surjective part)
    (hpart : ∀ a b', part a = part b' ↔ Relation.EqvGen (ER src dst) (src a) (src b'))
    (j : Fin g) (v : Fin N) (hv : Quotient.mk (stE src dst) v = cls src dst part hsp j) :
    tau src dst (rho src part hsp j) v ∈ Oset part j := by
  unfold Oset
  rcases h : tau src dst (rho src part hsp j) v with _ | t
  · exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    refine Finset.mem_image.2 ⟨t, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply cls_inj src dst part hsp hpart
    rcases tau_adj src dst _ v t h with ht | ht
    · rw [← cls_src src dst part hsp hpart t, ht, hv]
    · rw [← cls_dst src dst part hsp hpart t, ht, hv]

lemma sig_mem (hsp : Function.Surjective part)
    (hpart : ∀ a b', part a = part b' ↔ Relation.EqvGen (ER src dst) (src a) (src b'))
    (c : List (Arc bound)) (j : Fin g) :
    sig src dst bound part hsp c j ∈ Oset part j ×ˢ Oset part j := by
  unfold sig
  split_ifs
  · exact Finset.mem_product.2 ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
  · exact Finset.mem_product.2 ⟨tau_mem src dst part hsp hpart j _ (eq_mem _ _ _ _ _),
      tau_mem src dst part hsp hpart j _ (xq_mem _ _ _ _ _)⟩

lemma card_Oset (j : Fin g) :
    (Oset part j).card = (Finset.univ.filter (fun a => part a = j)).card + 1 := by
  unfold Oset
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Option.some_injective _)]

theorem lower_core (hn : 0 < n) (hsp : Function.Surjective part)
    (hpart : ∀ a b', part a = part b' ↔ Relation.EqvGen (ER src dst) (src a) (src b'))
    (Acc : (Fin n → ℤ) → Prop)
    (hacc : ∀ z, Acc z ↔ Feas src dst bound label shift z)
    (H1 : ∀ i j : Fin n, Acc (fun t => (if t = i then (1:ℤ) else 0) - (if t = j then 1 else 0)))
    (Bs : Finset (Fin n → ℤ))
    (hB : ∀ z ∈ Bs, (∀ i, z i = 1 ∨ z i = -1) ∧ ∑ i, z i = 0 ∧ ¬ Acc z)
    (hM : ∀ z ∈ Bs, ∀ z' ∈ Bs, z ≠ z' → Acc (fun i => (z i + z' i) / 2)) :
    Bs.card + 1 ≤ ∏ j, ((Finset.univ.filter (fun a => part a = j)).card + 1) ^ 2 ∧
    (g = 1 → Bs.card ≤ r * (r + 1)) := by
  set i0 : Fin n := ⟨0, hn⟩
  set e : Fin n → Fin n → ℤ := fun i t => (if t = i then (1:ℤ) else 0) - (if t = i0 then 1 else 0)
    with he
  have hF : ∀ i, Feas src dst bound label shift (e i) := fun i => (hacc _).1 (H1 i i0)
  choose Hd _ hHr using hF
  set G : (Fin n → ℤ) → Fin N → ℤ := fun z v => Hd i0 v + ∑ i, z i * (Hd i v - Hd i0 v) with hGdef
  have hG : ∀ z : Fin n → ℤ, ∑ i, z i = 0 →
      ∀ a, G z (dst a) - G z (src a) = z (label a) - shift a := by
    intro z hz a
    have key : ∀ i, Hd i (dst a) - Hd i (src a) = e i (label a) - shift a := by
      intro i; have := hHr i a; linarith
    have k0 : e i0 (label a) = 0 := by simp [he]
    have hs : ∀ i, z i * (Hd i (dst a) - Hd i0 (dst a)) - z i * (Hd i (src a) - Hd i0 (src a)) =
        (if label a = i then z i else 0) - (if label a = i0 then z i else 0) := by
      intro i
      have h1 := key i
      have h2 := key i0
      rw [k0] at h2
      have he' : e i (label a) = (if label a = i then 1 else 0) - (if label a = i0 then 1 else 0) := rfl
      rw [he'] at h1
      have : z i * (Hd i (dst a) - Hd i0 (dst a)) - z i * (Hd i (src a) - Hd i0 (src a)) =
          z i * ((if label a = i then 1 else 0) - (if label a = i0 then 1 else 0)) := by
        linear_combination z i * h1 - z i * h2
      rw [this]
      split_ifs <;> ring
    have : G z (dst a) - G z (src a) = (Hd i0 (dst a) - Hd i0 (src a)) +
        ∑ i, (z i * (Hd i (dst a) - Hd i0 (dst a)) - z i * (Hd i (src a) - Hd i0 (src a))) := by
      simp only [hGdef, Finset.sum_sub_distrib]; ring
    rw [this, Finset.sum_congr rfl (fun i _ => hs i), Finset.sum_sub_distrib, Finset.sum_ite_eq]
    have h0 := key i0
    rw [k0] at h0
    have : ∑ i, (if label a = i0 then z i else 0) = 0 := by
      split_ifs <;> simp [hz]
    rw [this]; simp; linarith
  have hGm : ∀ z z' m : Fin n → ℤ, (∀ i, z i + z' i = 2 * m i) →
      ∀ v, 2 * G m v = G z v + G z' v := by
    intro z z' m hm v
    simp only [hGdef]
    have : ∑ i, z i * (Hd i v - Hd i0 v) + ∑ i, z' i * (Hd i v - Hd i0 v) =
        2 * ∑ i, m i * (Hd i v - Hd i0 v) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; rw [← add_mul, hm i]; ring
    linarith

  have hpos : ∀ z : Fin n → ℤ, ∑ i, z i = 0 → Acc z →
      ∀ c, IsCyc (tlA src dst bound) (hdA src dst bound) c → 0 ≤ wsum (wtA bound (G z)) c := by
    intro z hz hA c hc
    obtain ⟨κ, hκ⟩ := kappa_of_feas src dst bound label shift z (G z) (hG z hz) ((hacc z).1 hA)
    obtain ⟨_, q, hq, _⟩ := hc
    have := pft_wsum _ _ _ κ hκ c q q hq
    linarith

  have hcyc : ∀ z ∈ Bs, ∃ c, IsCyc (tlA src dst bound) (hdA src dst bound) c ∧
      wsum (wtA bound (G z)) c < 0 := by
    intro z hz
    apply dc_cycle
    rintro ⟨κ, hκ⟩
    exact (hB z hz).2.2 ((hacc z).2
      (feas_of_kappa src dst bound label shift z (G z) (hG z (hB z hz).2.1) κ hκ))
  choose! cyc hc1 hc2 using hcyc
  set Ψ : (Fin n → ℤ) → (Fin g → Option (Fin r) × Option (Fin r)) :=
    fun z => sig src dst bound part hsp (cyc z) with hΨ

  set z0 : Fin n → ℤ := fun t => (if t = i0 then (1:ℤ) else 0) - (if t = i0 then 1 else 0)
  have hz0 : ∑ i, z0 i = 0 := by simp [z0]
  have hA0 : Acc z0 := H1 i0 i0
  have hnz : ∀ z ∈ Bs, Ψ z ≠ fun _ => (none, none) := by
    intro z hz hcon
    have hd : ∀ G' : Fin N → ℤ, dG bound (cyc z) G' = 0 := by
      intro G'
      rw [dG_formula src dst bound part hsp hpart (cyc z) (hc1 z hz) G']
      apply Finset.sum_eq_zero
      intro j _
      have hj : sig src dst bound part hsp (cyc z) j = (none, none) := congrFun hcon j
      unfold sig at hj
      split_ifs at hj with h1
      · rw [h1]; ring
      · exfalso; apply h1
        have := Prod.mk.inj hj
        exact tau_inj src dst _ _ _
          (reach_cls src dst part hsp j _ (xq_mem src dst bound _ (cls src dst part hsp j)))
          (reach_cls src dst part hsp j _ (eq_mem src dst bound _ (cls src dst part hsp j)))
          (this.2.trans this.1.symm)
    have h1 := hc2 z hz
    have h2 := hpos z0 hz0 hA0 (cyc z) (hc1 z hz)
    rw [wsum_split, hd] at h1 h2
    linarith
  have hinj : Set.InjOn Ψ Bs := by
    intro z hz z' hz' hzz
    by_contra hne
    set m : Fin n → ℤ := fun i => (z i + z' i) / 2 with hmdef
    have hAm := hM z hz z' hz' hne
    have hm2 : ∀ i, z i + z' i = 2 * m i := by
      intro i
      rcases (hB z hz).1 i with h | h <;> rcases (hB z' hz').1 i with h' | h' <;>
        simp only [hmdef, h, h'] <;> norm_num
    have hmsum : ∑ i, m i = 0 := by
      have : 2 * ∑ i, m i = ∑ i, z i + ∑ i, z' i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => (hm2 i).symm)
      rw [(hB z hz).2.1, (hB z' hz').2.1] at this
      linarith
    have hD : ∀ G' : Fin N → ℤ, dG bound (cyc z) G' = dG bound (cyc z') G' := by
      intro G'
      rw [dG_formula src dst bound part hsp hpart (cyc z) (hc1 z hz) G',
        dG_formula src dst bound part hsp hpart (cyc z') (hc1 z' hz') G']
      apply Finset.sum_congr rfl
      intro j _
      exact sig_term src dst bound part hsp _ _ j (congrFun hzz j) G'
    have e1 := hc2 z hz
    have e2 := hc2 z' hz'
    have e3 := hpos m hmsum hAm (cyc z) (hc1 z hz)
    have e4 := hpos m hmsum hAm (cyc z') (hc1 z' hz')
    rw [wsum_split] at e1 e2 e3 e4
    have e5 := dG_mid bound (cyc z) (G z) (G z') (G m) (hGm z z' m hm2)
    rw [← hD (G z')] at e2
    rw [← hD (G m)] at e4
    linarith
  constructor
  · set T := (Fintype.piFinset (fun j => Oset part j ×ˢ Oset part j)).erase (fun _ => (none, none))
    have hmaps : ∀ z ∈ Bs, Ψ z ∈ T := by
      intro z hz
      refine Finset.mem_erase.2 ⟨hnz z hz, Fintype.mem_piFinset.2 (fun j => ?_)⟩
      exact sig_mem src dst bound part hsp hpart _ j
    have hle := Finset.card_le_card_of_injOn Ψ hmaps hinj
    have hmem : (fun _ => ((none, none) : Option (Fin r) × Option (Fin r))) ∈
        Fintype.piFinset (fun j => Oset part j ×ˢ Oset part j) :=
      Fintype.mem_piFinset.2 (fun j => Finset.mem_product.2
        ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩)
    rw [Finset.card_erase_of_mem hmem, Fintype.card_piFinset] at hle
    have hpos' : 0 < ∏ j, (Oset part j ×ˢ Oset part j).card :=
      Finset.prod_pos (fun j _ => Finset.card_pos.2
        ⟨((none, none) : Option (Fin r) × Option (Fin r)), Finset.mem_product.2
        ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩)
    have : ∏ j, (Oset part j ×ˢ Oset part j).card =
        ∏ j, ((Finset.univ.filter (fun a => part a = j)).card + 1) ^ 2 := by
      apply Finset.prod_congr rfl; intro j _
      rw [Finset.card_product, card_Oset]; ring
    omega
  · intro hg1
    subst hg1
    have h0 : ∀ j : Fin 1, j = 0 := fun j => Subsingleton.elim _ _
    set T := (Oset part 0).offDiag
    have hmaps : ∀ z ∈ Bs, Ψ z 0 ∈ T := by
      intro z hz
      have hm := sig_mem src dst bound part hsp hpart (cyc z) 0
      rcases sig_none_or src dst bound part hsp (cyc z) 0 with h | h
      · exfalso; apply hnz z hz
        funext j; rw [h0 j]; exact h
      · exact Finset.mem_offDiag.2 ⟨(Finset.mem_product.1 hm).1, (Finset.mem_product.1 hm).2, h⟩
    have hinj0 : Set.InjOn (fun z => Ψ z 0) Bs := by
      intro z hz z' hz' h
      apply hinj hz hz'
      funext j; rw [h0 j]; exact h
    have hle := Finset.card_le_card_of_injOn (fun z => Ψ z 0) hmaps hinj0
    rw [Finset.offDiag_card, card_Oset] at hle
    have hr : (Finset.univ.filter (fun a => part a = 0)).card = r := by
      rw [Finset.filter_true_of_mem (fun a _ => h0 _)]; simp
    rw [hr] at hle
    have : (r+1) * (r+1) - (r+1) = r * (r+1) := by
      rw [show (r+1)*(r+1) = r*(r+1) + (r+1) by ring]; omega
    omega

end Main

lemma amgm_nat (g : ℕ) (x : Fin g → ℕ) : g ^ g * ∏ j, x j ≤ (∑ j, x j) ^ g := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg; simp
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin g))
    (fun _ => (g : ℝ)⁻¹) (fun j => (x j : ℝ)) (fun _ _ => by positivity)
    (by simp [Finset.card_univ]; field_simp) (fun _ _ => by positivity)
  have h2 := pow_le_pow_left₀ (Finset.prod_nonneg (fun j _ => by positivity)) h g
  rw [← Finset.prod_pow] at h2
  have h3 : ∀ j, ((x j : ℝ) ^ ((g : ℝ)⁻¹)) ^ g = (x j : ℝ) := fun j =>
    Real.rpow_inv_natCast_pow (by positivity) (by omega)
  simp only [h3] at h2
  rw [← Finset.mul_sum, mul_pow, inv_pow] at h2
  have h4 : (g : ℝ) ^ g * ∏ j, (x j : ℝ) ≤ (∑ j, (x j : ℝ)) ^ g := by
    have hp : (0 : ℝ) < (g : ℝ) ^ g := by positivity
    calc (g : ℝ) ^ g * ∏ j, (x j : ℝ) ≤ (g : ℝ) ^ g * (((g : ℝ) ^ g)⁻¹ * (∑ j, (x j : ℝ)) ^ g) :=
          mul_le_mul_of_nonneg_left h2 hp.le
      _ = (∑ j, (x j : ℝ)) ^ g := by field_simp
  exact_mod_cast h4

lemma part_a_of_prod (k g r : ℕ) (n : Fin g → ℕ) (hsum : ∑ j, n j = r)
    (hprod : Nat.choose (2*k) k + 1 ≤ ∏ j, (n j + 1) ^ 2) :
    (Nat.choose (2*k) k + 1) * g^(2*g) ≤ (r+g)^(2*g) := by
  have h1 := amgm_nat g (fun j => n j + 1)
  have hs : ∑ j, (n j + 1) = r + g := by
    rw [Finset.sum_add_distrib, hsum]; simp
  rw [hs] at h1
  rw [Finset.prod_pow] at hprod
  calc (Nat.choose (2*k) k + 1) * g^(2*g) ≤ (∏ j, (n j + 1)) ^ 2 * g ^ (2*g) :=
        Nat.mul_le_mul_right _ hprod
    _ = (g ^ g * ∏ j, (n j + 1)) ^ 2 := by ring
    _ ≤ ((r+g)^g) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = (r+g)^(2*g) := by ring

lemma sq_le_two_pow (q : ℕ) (hq : 12 ≤ q) : (4*q+5)^2 ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    calc (4*(n+1)+5)^2 ≤ 2*(4*n+5)^2 := by nlinarith
      _ ≤ 2 * 2^n := by omega
      _ = 2^(n+1) := by ring

lemma two_mul_add_one_le (k : ℕ) (hk : 3 ≤ k) : 2*k+1 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma two_pow_le_choose (k : ℕ) (hk : 3 ≤ k) : 2^k ≤ Nat.choose (2*k) k := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_central_binom k
  have h2 := two_mul_add_one_le k hk
  have h4 : (4:ℕ)^k = 2^k * 2^k := by rw [← mul_pow]; norm_num
  rw [h4] at h
  have h5 : 2^k * 2^k ≤ 2^k * Nat.choose (2*k) k :=
    le_trans h (Nat.mul_le_mul_right _ h2)
  exact Nat.le_of_mul_le_mul_left h5 (by positivity)

lemma part_b_of_a (k g r : ℕ) (hg : 0 < g)
    (ha : (Nat.choose (2*k) k + 1) * g^(2*g) ≤ (r+g)^(2*g)) : r ≤ 4*k → k < 12*g := by
  intro hr
  by_contra hk
  push Not at hk
  set q := k / g with hqdef
  have hq : 12 ≤ q := by
    rw [hqdef]; exact (Nat.le_div_iff_mul_le hg).2 (by linarith)
  have hk1 : k < (q+1) * g := by
    rw [hqdef]
    have := Nat.lt_div_mul_add hg (a := k)
    nlinarith [Nat.div_add_mod k g, Nat.mod_lt k hg]
  have hrg : r + g ≤ (4*q+5) * g := by nlinarith
  have hqg : q * g ≤ k := Nat.div_mul_le_self k g
  have hk3 : 3 ≤ k := by nlinarith
  have hC : (4*q+5)^(2*g) ≤ Nat.choose (2*k) k := by
    calc (4*q+5)^(2*g) = ((4*q+5)^2)^g := by rw [pow_mul]
      _ ≤ (2^q)^g := Nat.pow_le_pow_left (sq_le_two_pow q hq) g
      _ = 2^(q*g) := by ring
      _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hqg
      _ ≤ Nat.choose (2*k) k := two_pow_le_choose k hk3
  have hgp : 0 < g^(2*g) := by positivity
  have : (r+g)^(2*g) ≤ (4*q+5)^(2*g) * g^(2*g) := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hrg _
  have : (Nat.choose (2*k) k + 1) * g^(2*g) ≤ Nat.choose (2*k) k * g^(2*g) :=
    le_trans ha (le_trans this (Nat.mul_le_mul_right _ hC))
  nlinarith

section Lower
open Classical

def indS (k : ℕ) (S : Finset (Fin (2*k))) : Fin (2*k) → ℤ := fun i => if i ∈ S then 1 else -1

lemma sum_indS (k : ℕ) (S : Finset (Fin (2*k))) :
    ∑ i, indS k S i = 2 * (S.card : ℤ) - 2 * k := by
  have h : ∀ i, indS k S i = 2 * (if i ∈ S then (1:ℤ) else 0) - 1 := by
    intro i; unfold indS; split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

lemma goodZ_dip (k : ℕ) (hk : 2 ≤ k) (i j : Fin (2*k)) :
    GoodZ k (fun t => (if t = i then (1:ℤ) else 0) - (if t = j then 1 else 0)) := by
  refine ⟨fun t => ?_, ?_, fun P => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · rw [Finset.sum_sub_distrib]; simp
  · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have : (2:ℤ) ≤ k := by exact_mod_cast hk
    split_ifs <;> linarith

lemma not_goodZ_ind (k : ℕ) (S : Finset (Fin (2*k))) (hS : S.card = k) : ¬ GoodZ k (indS k S) := by
  intro h
  have := h.2.2 S
  have e : ∑ i ∈ S, indS k S i = S.card := by
    rw [Finset.sum_congr rfl (fun i hi => show indS k S i = 1 by simp [indS, hi])]; simp
  rw [e, hS] at this
  linarith

lemma goodZ_mid (k : ℕ) (S S' : Finset (Fin (2*k))) (hS : S.card = k) (hS' : S'.card = k)
    (hne : S ≠ S') : GoodZ k (fun i => (indS k S i + indS k S' i) / 2) := by
  have hv : ∀ i, (indS k S i + indS k S' i) / 2 =
      (if i ∈ S ∩ S' then 1 else 0) - (if i ∉ S ∧ i ∉ S' then 1 else 0) := by
    intro i; unfold indS
    by_cases a : i ∈ S <;> by_cases b : i ∈ S' <;> simp [a, b]
  refine ⟨fun i => ?_, ?_, fun P => ?_⟩
  · dsimp only; rw [hv]; split_ifs <;> norm_num
  · have h2 : ∀ i, 2 * ((indS k S i + indS k S' i) / 2) = indS k S i + indS k S' i := by
      intro i; unfold indS
      by_cases a : i ∈ S <;> by_cases b : i ∈ S' <;> simp [a, b]
    have : 2 * ∑ i, (indS k S i + indS k S' i) / 2 = ∑ i, indS k S i + ∑ i, indS k S' i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => h2 i)
    rw [sum_indS, sum_indS, hS, hS'] at this
    linarith
  · have hle : ∀ i ∈ P, (indS k S i + indS k S' i) / 2 ≤ if i ∈ S ∩ S' then 1 else 0 := by
      intro i _; rw [hv]; split_ifs <;> norm_num
    have h1 := Finset.sum_le_sum hle
    rw [Finset.sum_boole] at h1
    have hsub : P.filter (fun i => i ∈ S ∩ S') ⊆ S ∩ S' := fun x hx => (Finset.mem_filter.1 hx).2
    have hc1 := Finset.card_le_card hsub
    have hc2 : (S ∩ S').card < k := by
      by_contra hc
      push Not at hc
      have e1 : S ∩ S' = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have e2 : S ⊆ S' := by rw [← e1]; exact Finset.inter_subset_right
      exact hne (Finset.eq_of_subset_of_card_le e2 (by omega))
    have : ((P.filter (fun i => i ∈ S ∩ S')).card : ℤ) ≤ (k : ℤ) - 1 := by
      have : (P.filter (fun i => i ∈ S ∩ S')).card ≤ k - 1 := by omega
      have hk1 : 1 ≤ k := by omega
      push_cast [hk1] at this ⊢
      exact_mod_cast this
    linarith

theorem lower_enc (k g r : ℕ) (hk : 2 ≤ k) (hg : 0 < g) (h : EncP k g r (GoodZ k)) :
    (Nat.choose (2*k) k + 1) * g^(2*g) ≤ (r+g)^(2*g) ∧
    (r ≤ 4*k → k < 12*g) ∧ (g = 1 → Nat.choose (2*k) k ≤ r*(r+1)) := by
  obtain ⟨N, label, src, dst, shift, bound, part, _, hp, hpart, hacc⟩ := h
  set Bs : Finset (Fin (2*k) → ℤ) := (Finset.univ.powersetCard k).image (indS k) with hBs
  have hinj : Set.InjOn (indS k) (Finset.univ.powersetCard k : Finset (Finset (Fin (2*k)))) := by
    intro S _ S' _ hSS
    ext i
    have := congrFun hSS i
    unfold indS at this
    by_cases a : i ∈ S <;> by_cases b : i ∈ S' <;> simp [a, b] at this ⊢
  have hcard : Bs.card = Nat.choose (2*k) k := by
    rw [hBs, Finset.card_image_of_injOn hinj, Finset.card_powersetCard]; simp
  have hcore := lower_core label src dst shift bound part (by omega) hp hpart (GoodZ k)
    (fun z => hacc z) (goodZ_dip k hk) Bs ?_ ?_
  · rw [hcard] at hcore
    have ha : (Nat.choose (2*k) k + 1) * g^(2*g) ≤ (r+g)^(2*g) := by
      apply part_a_of_prod k g r (fun j => (Finset.univ.filter (fun a => part a = j)).card)
      · have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin r)))
          (t := (Finset.univ : Finset (Fin g))) (f := part) (fun _ _ => Finset.mem_univ _)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        exact this.symm
      · exact hcore.1
    exact ⟨ha, part_b_of_a k g r hg ha, hcore.2⟩
  · intro z hz
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hz
    have hSk : S.card = k := (Finset.mem_powersetCard.1 hS).2
    refine ⟨fun i => ?_, ?_, not_goodZ_ind k S hSk⟩
    · unfold indS; split_ifs <;> simp
    · rw [sum_indS, hSk]; ring
  · intro z hz z' hz' hne
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨S', hS', rfl⟩ := Finset.mem_image.1 hz'
    exact goodZ_mid k S S' (Finset.mem_powersetCard.1 hS).2 (Finset.mem_powersetCard.1 hS').2
      (fun h => hne (by rw [h]))

end Lower

end PEqualNP.Outside.L_lib_2397

theorem PEqualNP.Outside.L_lib_2397 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k b : ℕ, 2 ≤ k → 0 < b →
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  let I := Fin (2*k)
  let enc := fun (g r : ℕ) =>
    ∃ (N : ℕ) (label : Fin r → I) (src dst : Fin r → Fin N)
      (shift : Fin r → ℤ) (bound : Fin N → Fin N → Option ℤ) (part : Fin r → Fin g),
      Function.Surjective label ∧ Function.Surjective part ∧
      (∀ a b', part a = part b' ↔ Relation.EqvGen
        (fun u v => ∃ t : Fin r, src t = u ∧ dst t = v) (src a) (src b')) ∧
      ∀ z, fits (profile z) ↔ ∃ H : Fin N → ℤ,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ a, z (label a) = shift a + H (dst a) - H (src a)
  (∀ g r, 0 < g → enc g r →
    (Nat.choose (2*k) k + 1) * g^(2*g) ≤ (r+g)^(2*g) ∧
    (r ≤ 4*k → k < 12*g) ∧ (g = 1 → Nat.choose (2*k) k ≤ r*(r+1))) ∧
  (∀ g, 0 < g → g ≤ k →
    ∃ r ≤ 2*k + 2*g*(2^((k+g-1)/g)-1), enc g r) ∧
  (∃ r ≤ 2*(2^k-1), enc 1 r)) := by
  intro k b hk hb s l p D mesh C legal rim step hx vy around F V fits profile I enc
  have hchar : ∀ z, fits (profile z) ↔ PEqualNP.Outside.L_lib_2397.GoodZ k z :=
    PEqualNP.Outside.L_lib_2397.char_fits k b hk hb
  refine ⟨fun g r hg he => ?_, fun g hg hgk => ?_, ?_⟩
  · exact PEqualNP.Outside.L_lib_2397.lower_enc k g r hk hg
      (PEqualNP.Outside.L_lib_2397.encP_congr hchar he)
  · obtain ⟨r, hr, he⟩ := PEqualNP.Outside.L_lib_2397.upper_g k g hk hg hgk
    exact ⟨r, hr, PEqualNP.Outside.L_lib_2397.encP_congr (fun z => (hchar z).symm) he⟩
  · obtain ⟨r, hr, he⟩ := PEqualNP.Outside.L_lib_2397.upper_1 k hk
    exact ⟨r, hr, PEqualNP.Outside.L_lib_2397.encP_congr (fun z => (hchar z).symm) he⟩

