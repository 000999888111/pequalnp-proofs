import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3020

open Finset

variable {n d : Nat} (part : Fin n → Fin d)

abbrev Edge := {e : Fin n × Fin n // part e.1 < part e.2}

abbrev Ori := Edge part → Bool

def shore (i : Fin d) := univ.filter (fun v => part v = i)

def independent (A : Finset (Edge part)) (S : Finset (Fin n)) :=
  ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S

noncomputable def alpha (A : Finset (Edge part)) : Nat := by
  classical
  exact (univ.filter (independent part A)).sup card

def pick (o : Ori part) (e : Edge part) := if o e then e.val.1 else e.val.2

noncomputable def freeSet (o : Ori part) (A : Finset (Edge part)) : Finset (Fin n) :=
  (A.image (pick part o))ᶜ

def canonical (S : Finset (Fin n)) : Finset (Edge part) :=
  univ.filter (fun e => e.val.1 ∉ S ∨ e.val.2 ∉ S)

def serves (o : Ori part) (S : Finset (Fin n)) :=
  ∀ e ∈ canonical part S, pick part o e ∉ S

def Line (C : Finset (Finset (Fin n))) :=
  ∃ i : Fin d, ∀ S ∈ C, ∀ T ∈ C, ∀ v, part v ≠ i → (v ∈ S ↔ v ∈ T)

lemma free_independent (o : Ori part) (A : Finset (Edge part)) :
    independent part A (freeSet part o A) := by
  intro e he
  have h := mem_image_of_mem (pick part o) he
  cases hb : o e with
  | false =>
    right
    intro hh
    apply mem_compl.mp hh
    simpa only [pick,hb,Bool.false_eq_true,ite_false] using h
  | true =>
    left
    intro hh
    apply mem_compl.mp hh
    simpa only [pick,hb,ite_true] using h

lemma free_card (o : Ori part) (A : Finset (Edge part)) :
    (freeSet part o A).card = n - (A.image (pick part o)).card := by
  simp [freeSet, card_compl]

lemma le_alpha {A : Finset (Edge part)} {S : Finset (Fin n)} (h : independent part A S) :
    S.card ≤ alpha part A := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_univ _, h⟩)

lemma canonical_independent (S : Finset (Fin n)) : independent part (canonical part S) S := by
  intro e he
  exact (mem_filter.mp he).2

lemma canonical_dichotomy {S T : Finset (Fin n)} (h : independent part (canonical part S) T) :
    T ⊆ S ∨ ∃ i, T ⊆ shore part i := by
  classical
  by_cases ht : T ⊆ S
  · exact Or.inl ht
  right
  obtain ⟨x,hx,hxs⟩ := not_subset.mp ht
  refine ⟨part x, fun y hy => mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  rcases lt_trichotomy (part x) (part y) with hxy | heq | hyx
  · let e : Edge part := ⟨(x,y),hxy⟩
    have := h e (mem_filter.mpr ⟨mem_univ _, Or.inl hxs⟩)
    exact False.elim (this.elim (fun hh => hh hx) (fun hh => hh hy))
  · exact heq.symm
  · let e : Edge part := ⟨(y,x),hyx⟩
    have := h e (mem_filter.mpr ⟨mem_univ _, Or.inr hxs⟩)
    exact False.elim (this.elim (fun hh => hh hy) (fun hh => hh hx))

lemma canonical_alpha {S : Finset (Fin n)} (hs : ∀ i, (shore part i).card < S.card) :
    alpha part (canonical part S) = S.card := by
  classical
  apply le_antisymm _ (le_alpha part (canonical_independent part S))
  apply Finset.sup_le
  intro T ht
  rcases canonical_dichotomy part (mem_filter.mp ht).2 with h | ⟨i,hi⟩
  · exact card_le_card h
  · exact (card_le_card hi).trans (hs i).le

lemma canonical_winner {S : Finset (Fin n)} (o : Ori part) (hs : ∀ i, (shore part i).card < S.card)
    (h : (freeSet part o (canonical part S)).card = alpha part (canonical part S)) :
    serves part o S := by
  classical
  rw [canonical_alpha part hs] at h
  obtain ht | ⟨i,hi⟩ := canonical_dichotomy part (free_independent part o (canonical part S))
  · have heq := eq_of_subset_of_card_le ht h.ge
    intro e he hin
    rw [← heq] at hin
    exact (mem_compl.mp hin) (mem_image_of_mem _ he)
  · exact False.elim ((hs i).not_ge (h.symm.trans_le (card_le_card hi)))

lemma wins_of_serves {S : Finset (Fin n)} {A : Finset (Edge part)} {o : Ori part}
    (ho : serves part o S) (hi : independent part A S) (hm : S.card = alpha part A) :
    (freeSet part o A).card = alpha part A := by
  classical
  apply le_antisymm (le_alpha part (free_independent part o A))
  rw [← hm]
  apply card_le_card
  intro v hv
  apply mem_compl.mpr
  rintro h
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact ho e (mem_filter.mpr ⟨mem_univ _, hi e he⟩) hv

lemma opposed {S T : Finset (Fin n)} {o : Ori part} (hs : serves part o S) (ht : serves part o T)
    {x y : Fin n} (hx : x ∈ S) (hxt : x ∉ T) (hy : y ∈ T) (hys : y ∉ S) :
    part x = part y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · let e : Edge part := ⟨(x,y),h⟩
    have h₁ := hs e (mem_filter.mpr ⟨mem_univ _, Or.inr hys⟩)
    have h₂ := ht e (mem_filter.mpr ⟨mem_univ _, Or.inl hxt⟩)
    cases hb : o e <;> simp [pick, hb, e, hx, hy] at h₁ h₂
  · let e : Edge part := ⟨(y,x),h⟩
    have h₁ := hs e (mem_filter.mpr ⟨mem_univ _, Or.inl hys⟩)
    have h₂ := ht e (mem_filter.mpr ⟨mem_univ _, Or.inr hxt⟩)
    cases hb : o e <;> simp [pick, hb, e, hx, hy] at h₁ h₂

lemma both_diff {S T : Finset (Fin n)} {i : Fin d}
    (hr : (S ∩ shore part i).card = (T ∩ shore part i).card)
    {x : Fin n} (hx : x ∈ S) (hxt : x ∉ T) (hxi : part x = i) :
    ∃ y ∈ T, y ∉ S ∧ part y = i := by
  classical
  have hns : ¬ T ∩ shore part i ⊆ S ∩ shore part i := by
    intro h
    have he := eq_of_subset_of_card_le h hr.le
    have hm : x ∈ S ∩ shore part i := by simp [shore, hx, hxi]
    rw [← he] at hm
    exact hxt (mem_inter.mp hm).1
  obtain ⟨y,hy,hys⟩ := not_subset.mp hns
  obtain ⟨hyt,hyi⟩ := mem_inter.mp hy
  exact ⟨y,hyt, fun h => hys (mem_inter.mpr ⟨h,hyi⟩), (mem_filter.mp hyi).2⟩

lemma agree_of_serves {S T : Finset (Fin n)} {o : Ori part} (hs : serves part o S) (ht : serves part o T)
    (hr : ∀ i, (S ∩ shore part i).card = (T ∩ shore part i).card)
    {x : Fin n} (hx : x ∈ S) (hxt : x ∉ T) :
    ∀ v, part v ≠ part x → (v ∈ S ↔ v ∈ T) := by
  obtain ⟨y,hyt,hys,hy⟩ := both_diff part (hr (part x)) hx hxt rfl
  intro v hv
  constructor
  · intro h
    by_contra hh
    exact hv ((opposed part hs ht h hh hyt hys).trans hy)
  · intro h
    by_contra hh
    exact hv (opposed part ht hs h hh hx hxt)

lemma served_line {C : Finset (Finset (Fin n))} (o : Ori part) (hd : 0 < d)
    (hc : ∀ S ∈ C, serves part o S)
    (hr : ∀ S ∈ C, ∀ T ∈ C, ∀ i, (S ∩ shore part i).card = (T ∩ shore part i).card) :
    Line part C := by
  classical
  by_cases hh : ∃ S ∈ C, ∃ T ∈ C, ∃ x ∈ S, x ∉ T
  · obtain ⟨S,hS,T,hT,x,hx,hxt⟩ := hh
    have hST := agree_of_serves part (hc S hS) (hc T hT) (hr S hS T hT) hx hxt
    have allS : ∀ U ∈ C, ∀ v, part v ≠ part x → (v ∈ S ↔ v ∈ U) := by
      intro U hu
      by_cases hxu : x ∈ U
      · have hUT := agree_of_serves part (hc U hu) (hc T hT) (hr U hu T hT) hxu hxt
        exact fun v hv => (hST v hv).trans (hUT v hv).symm
      · exact agree_of_serves part (hc S hS) (hc U hu) (hr S hS U hu) hx hxu
    exact ⟨part x,fun U hu W hw v hv => (allS U hu v hv).symm.trans (allS W hw v hv)⟩
  · refine ⟨⟨0,hd⟩, fun S hS T hT v _ => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra h'
      exact hh ⟨S,hS,T,hT,v,h,h'⟩
    · by_contra h'
      exact hh ⟨T,hT,S,hS,v,h,h'⟩

lemma orientation_of_line {C : Finset (Finset (Fin n))} (h : Line part C) :
    ∃ o : Ori part, ∀ S ∈ C, serves part o S := by
  classical
  obtain ⟨i,hi⟩ := h
  let req (e : Edge part) (v : Fin n) := ∃ S ∈ C, e ∈ canonical part S ∧ v ∈ S
  refine ⟨fun e => decide (req e e.val.2), ?_⟩
  intro S hS e he
  by_cases h₂ : req e e.val.2
  · simp only [pick, decide_eq_true_eq, h₂, ite_true]
    intro hxS
    obtain ⟨T,hT,heT,hyT⟩ := h₂
    have h₁ := (mem_filter.mp he).2.resolve_left (not_not_intro hxS)
    have h₂ := (mem_filter.mp heT).2.resolve_right (not_not_intro hyT)
    by_cases hxi : part e.val.1 = i
    · have hyi : part e.val.2 ≠ i := by have := e.property; exact ne_of_gt (hxi ▸ this : i < part e.val.2)
      exact h₁ ((hi T hT S hS _ hyi).mp hyT)
    · exact h₂ ((hi S hS T hT _ hxi).mp hxS)
  · simpa [pick, h₂] using (fun hy => h₂ ⟨S,hS,he,hy⟩ : e.val.2 ∉ S)

variable {X : Type*} [Fintype X] [DecidableEq X]

def doubleGood (adj : X → X → Prop) (M : Finset (X × X)) :=
  (∀ e ∈ M, adj e.1 e.2) ∧ ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.2 = f.2) → e = f

noncomputable def doubleSize (adj : X → X → Prop) : Nat := by
  classical
  exact (univ.filter (doubleGood adj)).sup card

lemma dual_sets (adj : X → X → Prop) :
    ∃ U W : Finset X,
      2 * Fintype.card X - doubleSize adj ≤ U.card + W.card ∧
      ∀ x ∈ U, ∀ y ∈ W, ¬ adj x y := by
  classical
  let N := Fintype.card X
  let q := doubleSize adj
  by_cases hq : N ≤ q
  · refine ⟨univ,∅,?_,by simp⟩
    change 2 * N - q ≤ _
    simpa only [card_univ, card_empty, add_zero] using (show 2*N-q ≤ N by omega)
  let D := Fin (N-q-1)
  let nb := fun x => univ.filter (adj x)
  let t := fun x => (nb x).disjSum (univ : Finset D)
  have hhall : ¬ ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro hh
    obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hh
    let M := (univ : Finset (X × X)).filter (fun e => f e.1 = Sum.inl e.2)
    have hm : doubleGood adj M := by
      constructor
      · rintro ⟨x,y⟩ he
        have hxy : f x = Sum.inl y := (mem_filter.mp he).2
        have := hmem x
        simpa [t,nb,hxy] using this
      · rintro ⟨x,y⟩ he ⟨u,v⟩ hg h
        have hxy : f x = Sum.inl y := (mem_filter.mp he).2
        have huv : f u = Sum.inl v := (mem_filter.mp hg).2
        rcases h with rfl | rfl
        · exact Prod.ext rfl (Sum.inl.inj (hxy.symm.trans huv))
        · exact Prod.ext (hf (hxy.trans huv.symm)) rfl
    have hmq : M.card ≤ q := Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_univ _,hm⟩)
    let rest := (univ : Finset X).filter (fun x => ∃ z : D, f x = Sum.inr z)
    have hr' : rest.image f ⊆ (univ : Finset D).image Sum.inr := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨z,hz⟩ := (mem_filter.mp hx).2
      exact mem_image.mpr ⟨z,mem_univ _,hz.symm⟩
    have hr := (card_le_card hr').trans card_image_le
    rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin] at hr
    have hc : (univ : Finset X) ⊆ M.image Prod.fst ∪ rest := by
      intro x _
      cases he : f x with
      | inl y =>
        exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩)
      | inr z => exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,z,he⟩)
    have ht := (card_le_card hc).trans (card_union_le _ _)
    have him : (M.image Prod.fst).card ≤ M.card := card_image_le
    change N ≤ _ at ht
    omega
  push Not at hhall
  obtain ⟨s,hs⟩ := hhall
  let neighbors := s.biUnion nb
  have hne : s.Nonempty := by
    by_contra! h
    simp [h] at hs
  have heq : s.biUnion t = neighbors.disjSum (univ : Finset D) := by
    ext z
    cases z with
    | inl y => simp [neighbors,t]
    | inr z => simpa [t] using (show ∃ a, a ∈ s from hne)
  rw [heq, card_disjSum, card_univ, Fintype.card_fin] at hs
  refine ⟨s, neighborsᶜ, ?_, ?_⟩
  · rw [card_compl]
    change 2*N-q ≤ s.card + (N-neighbors.card)
    have hn : neighbors.card ≤ N := card_le_univ _
    omega
  · intro x hx y hy hxy
    exact (mem_compl.mp hy) (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩)

omit [Fintype X] in
lemma two_weights {adj : X → X → Prop} {U W C : Finset X}
    (hd : ∀ x ∈ U, ∀ y ∈ W, ¬ adj x y) (hc : C.card ≤ 2)
    (ha : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y) :
    (C ∩ U).card + (C ∩ W).card ≤ 2 := by
  classical
  have bound (P Q : Finset X) (h : 1 < (C ∩ P).card)
      (hd' : ∀ x ∈ P, ∀ y ∈ Q, ¬ adj x y) : C ∩ Q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨x,hx,z,hz,hxz⟩ := one_lt_card.mp h
    obtain ⟨hyC,hyQ⟩ := mem_inter.mp hy
    by_cases hxy : x = y
    · have hzy : z ≠ y := by aesop
      exact hd' z (mem_inter.mp hz).2 y hyQ (ha z (mem_inter.mp hz).1 y hyC hzy)
    · exact hd' x (mem_inter.mp hx).2 y hyQ (ha x (mem_inter.mp hx).1 y hyC hxy)
  have hU := card_le_card (inter_subset_left (s₁ := C) (s₂ := U))
  have hW := card_le_card (inter_subset_left (s₁ := C) (s₂ := W))
  by_cases hu : 1 < (C ∩ U).card
  · rw [bound U W hu hd,card_empty,add_zero]
    omega
  by_cases hw : 1 < (C ∩ W).card
  · have he : C ∩ U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp hw
      obtain ⟨hxc,hxu⟩ := mem_inter.mp hx
      by_cases hxy : x = y
      · have hxz : x ≠ z := by aesop
        exact hd x hxu z (mem_inter.mp hz).2 (ha x hxc z (mem_inter.mp hz).1 hxz)
      · exact hd x hxu y (mem_inter.mp hy).2 (ha x hxc y (mem_inter.mp hy).1 hxy)
    rw [he,card_empty,zero_add]
    omega
  omega

lemma covered_count {Y : Type*} [DecidableEq Y] {a h B k : Nat} (hk : 0 < k)
    (adj : X → X → Prop) (cov : Y → Finset X)
    (hcard : ∀ o, (cov o).card ≤ 2)
    (hadj : ∀ o, ∀ x ∈ cov o, ∀ y ∈ cov o, x ≠ y → adj x y)
    (M : Fin k → Finset Y) (hB : ∀ i, (M i).card ≤ B)
    (hs : ∀ x, a*k ≤ h*(univ.filter (fun i => x ∈ (M i).biUnion cov)).card) :
    a * (2 * Fintype.card X - doubleSize adj) ≤ 2*h*B := by
  classical
  obtain ⟨U,W,huw,hd⟩ := dual_sets adj
  let good i := (M i).biUnion cov
  have mass (S : Finset X) :
      S.card * (a*k) ≤ h * ∑ i, (good i ∩ S).card := by
    have hb := sum_le_sum (s := S) (fun x _ => hs x)
    simp only [sum_const,nsmul_eq_mul,← mul_sum] at hb
    apply hb.trans
    apply Nat.mul_le_mul_left
    have heq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S) (t := (univ : Finset (Fin k))) (fun x i => x ∈ good i)
    change (∑ x ∈ S, (univ.filter (fun i => x ∈ good i)).card) =
      ∑ i, (S.filter (fun x => x ∈ good i)).card at heq
    rw [heq]
    apply sum_le_sum
    intro i _
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hx).1⟩
  have each (i : Fin k) (S : Finset X) :
      (good i ∩ S).card ≤ ∑ o ∈ M i, (cov o ∩ S).card := by
    apply le_trans _ card_biUnion_le
    apply card_le_card
    intro x hx
    obtain ⟨hx,hsx⟩ := mem_inter.mp hx
    obtain ⟨o,ho,hxo⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨o,ho,mem_inter.mpr ⟨hxo,hsx⟩⟩
  have mm i : (good i ∩ U).card + (good i ∩ W).card ≤ 2*B := by
    apply (Nat.add_le_add (each i U) (each i W)).trans
    rw [← sum_add_distrib]
    have hh := sum_le_sum (s := M i) (fun o _ => two_weights hd (hcard o) (hadj o))
    exact hh.trans (by simpa [mul_comm] using Nat.mul_le_mul_right 2 (hB i))
  have hz := Nat.add_le_add (mass U) (mass W)
  rw [← Nat.add_mul, ← Nat.mul_add, ← sum_add_distrib] at hz
  have hp := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => mm i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hp
  have hfinal := (Nat.mul_le_mul_right (a*k) huw).trans (hz.trans (Nat.mul_le_mul_left h hp))
  exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.cast_id,mul_comm,mul_assoc,mul_left_comm] using hfinal :
    (a * (2 * Fintype.card X - doubleSize adj))*k ≤ (2*h*B)*k) hk

def link {F : Finset (Finset (Fin n))} (x y : F) :=
  x ≠ y ∧ Line part {x.val,y.val}

noncomputable def cover (F : Finset (Finset (Fin n))) (o : Ori part) : Finset F := by
  classical
  exact univ.filter (fun x => serves part o x.val)

lemma cover_image (F : Finset (Finset (Fin n))) (o : Ori part) (hd : 0 < d)
    (rank : Fin d → Nat) (hr : ∀ S ∈ F, ∀ i, (S ∩ shore part i).card = rank i) :
    Line part ((cover part F o).image Subtype.val) := by
  classical
  apply served_line part o hd
  · intro S hS
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
    exact (mem_filter.mp hx).2
  · intro S hS T hT i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hT
    exact (hr _ x.property i).trans (hr _ y.property i).symm

lemma necessary {a h B : Nat} (hd : 0 < d) (rank : Fin d → Nat)
    (F : Finset (Finset (Fin n)))
    (hr : ∀ S ∈ F, ∀ i, (S ∩ shore part i).card = rank i ∧ (shore part i).card < S.card)
    (hl : ∀ C : Finset (Finset (Fin n)), C ⊆ F → Line part C → C.card ≤ 2)
    (k : Nat) (hk : 0 < k) (M : Fin k → Finset (Ori part)) (hm : ∀ i, (M i).card ≤ B)
    (hs : ∀ A : Finset (Edge part), (∃ S ∈ F, independent part A S ∧ S.card = alpha part A) →
      a*k ≤ h*(univ.filter (fun i => ∃ o ∈ M i, (freeSet part o A).card = alpha part A)).card) :
    a * (2 * F.card - doubleSize (link part (F := F))) ≤ 2*h*B := by
  classical
  have hline o := cover_image part F o hd rank (fun S hS i => (hr S hS i).1)
  rw [← Fintype.card_coe]
  apply covered_count hk _ (cover part F) _ _ M hm
  · intro x
    have hw := hs (canonical part x.val) ⟨x.val,x.property,canonical_independent part _,
      (canonical_alpha part (fun i => (hr _ x.property i).2)).symm⟩
    apply hw.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    obtain ⟨o,ho,hw⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨o,ho,mem_filter.mpr ⟨mem_univ _,
      canonical_winner part o (fun j => (hr _ x.property j).2) hw⟩⟩⟩
  · intro o
    rw [← card_image_of_injective _ Subtype.val_injective]
    apply hl _ _ (hline o)
    rintro _ h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact x.property
  · intro o x hx y hy hne
    obtain ⟨i,hi⟩ := hline o
    refine ⟨hne,i,?_⟩
    have hsub : ({x.val,y.val} : Finset _) ⊆ (cover part F o).image Subtype.val := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
    exact fun S hS T hT => hi S (hsub hS) T (hsub hT)

def quota (D s l t : Nat) :=
  ((range l).filter (fun j => (s+j)%D = t)).card

lemma quota_add (D s l m t : Nat) :
    quota D s l t + quota D (s+l) m t = quota D s (l+m) t := by
  simp only [quota,card_eq_sum_ones,sum_filter,sum_range_add,Nat.add_assoc]

lemma quota_bound {D s l t c : Nat} (hD : 0 < D) (hl : l ≤ D*c) :
    quota D s l t ≤ c := by
  let S := (range l).filter (fun j => (s+j)%D = t)
  have hsub : (S.image (fun j => j/D)) ⊆ range c := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    apply mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hD).mpr (by
      rw [Nat.mul_comm]; exact (mem_range.mp (mem_filter.mp hj).1).trans_le hl)
  have hinj : Set.InjOn (fun j => j/D) S := by
    intro x hx y hy hxy
    have hmod := Nat.ModEq.add_left_cancel' s
      (show s+x ≡ s+y [MOD D] from (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    change x%D = y%D at hmod
    have hx' := Nat.mod_add_div x D
    have hy' := Nat.mod_add_div y D
    change x/D = y/D at hxy
    rw [hmod,hxy] at hx'
    omega
  change S.card ≤ c
  simpa only [card_image_of_injOn hinj,card_range] using card_le_card hsub

lemma sum_quota {D : Nat} (hD : 0 < D) (s l : Nat) :
    ∑ t : Fin D, quota D s l t.val = l := by
  have he := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := univ) (t := range l) (fun (t : Fin D) j => (s+j)%D = t.val)
  change (∑ t : Fin D, quota D s l t.val) =
    ∑ j ∈ range l, (univ.filter fun t : Fin D => (s+j)%D = t.val).card at he
  rw [he]
  have h1 (j : Nat) : (univ.filter fun t : Fin D => (s+j)%D = t.val) = {⟨(s+j)%D,Nat.mod_lt _ hD⟩} := by
    ext t
    simp [Fin.ext_iff,eq_comm]
  simp [h1]

def achieved {Y : Type*} [DecidableEq Y] (cov : Y → Finset X) (M : Finset Y) (x : X) : Nat :=
  if x ∈ M.biUnion cov then 1 else 0

def schedule {Y : Type} [DecidableEq Y] (cov : Y → Finset X) (D r s l : Nat) (U : Finset X) :=
  ∃ (K : Type) (_inst : Fintype K), 0 < Fintype.card K ∧
    ∃ M : Fin D → K → Finset Y,
      (∀ t j, (M t j).card ≤ quota D s l t.val) ∧
      ∀ x ∈ U, r*Fintype.card K ≤ ∑ t, ∑ j, achieved cov (M t j) x

omit [Fintype X] in
lemma sched_empty {Y : Type} [DecidableEq Y] (cov : Y → Finset X) (D r s : Nat) :
    schedule cov D r s 0 ∅ := by
  exact ⟨Unit,inferInstance,by simp,fun _ _ => ∅,by simp,by simp⟩

omit [Fintype X] in
lemma sched_join {Y : Type} [DecidableEq Y] {cov : Y → Finset X} {D r s l m : Nat}
    {U W : Finset X} (hs : schedule cov D r s l U) (ht : schedule cov D r (s+l) m W) :
    schedule cov D r s (l+m) (U ∪ W) := by
  classical
  obtain ⟨K,ik,hk,M,hm,hx⟩ := hs
  obtain ⟨J,ij,hj,P,hp,hy⟩ := ht
  refine ⟨K × J,inferInstance,by simpa using Nat.mul_pos hk hj,
    fun t z => M t z.1 ∪ P t z.2,?_,?_⟩
  · intro t z
    exact (card_union_le _ _).trans ((Nat.add_le_add (hm _ _) (hp _ _)).trans_eq (quota_add ..))
  intro x hmem
  have hmono (A B : Finset Y) (hh : A ⊆ B) : achieved cov A x ≤ achieved cov B x := by
    simp only [achieved]
    have hsub : A.biUnion cov ⊆ B.biUnion cov := by
      intro x hx
      obtain ⟨o,ho,hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨o,hh ho,hx⟩
    split_ifs <;> grind
  rw [Fintype.card_prod]
  simp only [Fintype.sum_prod_type]
  rcases mem_union.mp hmem with h | h
  · calc
      _ = r * Fintype.card K * Fintype.card J := by ring
      _ ≤ (∑ t, ∑ j, achieved cov (M t j) x) * Fintype.card J := Nat.mul_le_mul_right _ (hx x h)
      _ = ∑ t, ∑ j, ∑ _ : J, achieved cov (M t j) x := by simp [mul_sum,mul_comm]
      _ ≤ _ := sum_le_sum fun t _ => sum_le_sum fun j _ => sum_le_sum fun z _ => hmono _ _ subset_union_left
  · calc
      _ = Fintype.card K * (r * Fintype.card J) := by ring
      _ ≤ Fintype.card K * ∑ t, ∑ j, achieved cov (P t j) x := Nat.mul_le_mul_left _ (hy x h)
      _ = ∑ t, ∑ _ : K, ∑ j, achieved cov (P t j) x := by simp [mul_sum]
      _ ≤ _ := sum_le_sum fun t _ => sum_le_sum fun j _ => sum_le_sum fun z _ => hmono _ _ subset_union_right

omit [Fintype X] in
lemma cyclic_schedule {Y : Type} [DecidableEq Y] (cov : Y → Finset X)
    {D r s l g w : Nat} (hD : 0 < D) (hg : 0 < g) (hw : 0 < w)
    (hbudget : l ≤ D * (g/w)) (hmass : r*g ≤ w*l)
    (f : Fin g → X) (P : Fin g → Y)
    (hP : letI : NeZero g := ⟨hg.ne'⟩
          ∀ z : Fin g, ∀ i : Nat, i < w → f (z + Fin.ofNat g i) ∈ cov (P z)) :
    schedule cov D r s l (univ.image f) := by
  classical
  let _ : NeZero g := ⟨hg.ne'⟩
  let u (t : Fin D) := quota D s l t.val
  have hu t := quota_bound (s := s) (t := (t : Fin D).val) hD hbudget
  let M (t : Fin D) (z : Fin g) := (range (u t)).image (fun j => P (z + Fin.ofNat g (w*j)))
  refine ⟨Fin g,inferInstance,by simpa using hg,M,?_,?_⟩
  · intro t z
    exact (card_image_le.trans_eq (card_range _))
  intro x hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hx
  have hits (t : Fin D) : w*u t ≤ ∑ z : Fin g, achieved cov (M t z) (f b) := by
    have hcap : w*u t ≤ g := by
      have := Nat.mul_le_mul_left w (hu t)
      exact this.trans (Nat.mul_div_le _ _)
    let rot : Fin (w*u t) → Fin g := fun i => b - ⟨i.val,i.isLt.trans_le hcap⟩
    have hrot : Function.Injective rot := by
      intro i j he
      apply Fin.ext
      exact congrArg (@Fin.val g) (sub_right_injective (b := b) he)
    have hit (i : Fin (w*u t)) : achieved cov (M t (rot i)) (f b) = 1 := by
      unfold achieved
      suffices mem : f b ∈ (M t (rot i)).biUnion cov by simp only [mem,ite_true]
      let j := i.val / w
      have hj : j < u t := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa only [Nat.mul_comm (u t) w] using i.isLt)
      let z := rot i + Fin.ofNat g (w*j)
      refine mem_biUnion.mpr ⟨P z, mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩,?_⟩
      have hp := hP z (i.val % w) (Nat.mod_lt _ hw)
      have hi : z + Fin.ofNat g (i.val % w) = b := by
        have hsum : w*j + i.val % w = i.val := by simpa [j,Nat.add_comm] using Nat.mod_add_div i.val w
        have hcast : Fin.ofNat g i.val = ⟨i.val,i.isLt.trans_le hcap⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (i.isLt.trans_le hcap))
        dsimp only [z]
        rw [add_assoc, show Fin.ofNat g (w*j) + Fin.ofNat g (i.val % w) = Fin.ofNat g (w*j+i.val % w) by
          apply Fin.ext; simp [Fin.add_def, Nat.add_mod], hsum, hcast]
        exact sub_add_cancel _ _
      simpa only [hi] using hp
    have hle := sum_le_sum_of_subset_of_nonneg
      (s := univ.image rot) (t := univ) (f := fun z => achieved cov (M t z) (f b))
      (subset_univ _) (by intros; omega)
    rw [sum_image (fun i _ j _ he => hrot he)] at hle
    simpa [hit] using hle
  simpa only [Fintype.card_fin] using
    (hmass.trans ((by change w*l ≤ ∑ t : Fin D, w*quota D s l t.val; rw [←mul_sum,sum_quota hD s l] : w*l ≤ ∑ t : Fin D, w*u t).trans
    (sum_le_sum fun t _ => hits t)))


def Agree (i : Fin d) (S T : Finset (Fin n)) :=
  ∀ v, part v ≠ i → (v ∈ S ↔ v ∈ T)

lemma agree_link {F : Finset (Finset (Fin n))} {x y : F} (h : link part x y) :
    ∃ i, Agree part i x.val y.val := by
  obtain ⟨_,i,hi⟩ := h
  exact ⟨i,hi _ (by simp) _ (by simp)⟩

lemma thin_three {F : Finset (Finset (Fin n))}
    (thin : ∀ C : Finset (Finset (Fin n)), C ⊆ F → Line part C → C.card ≤ 2)
    (x y z : F) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {i : Fin d} (ha : Agree part i x.val y.val) (hb : Agree part i y.val z.val) : False := by
  classical
  let C : Finset (Finset (Fin n)) := {x.val,y.val,z.val}
  have hC : C ⊆ F := by
    simpa only [C,insert_subset_iff,singleton_subset_iff] using And.intro x.property (And.intro y.property z.property)
  have hline : Line part C := by
    refine ⟨i,?_⟩
    intro S hS T hT v hv
    have h1 := ha v hv
    have h2 := hb v hv
    simp only [C,mem_insert,mem_singleton] at hS hT
    rcases hS with rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl <;> tauto
  have hc := thin C hC hline
  have hxy' : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  have hxz' : x.val ≠ z.val := fun h => hxz (Subtype.ext h)
  have hyz' : y.val ≠ z.val := fun h => hyz (Subtype.ext h)
  simp [C,hxy',hxz',hyz'] at hc

lemma not_cycle3 {F : Finset (Finset (Fin n))}
    (thin : ∀ C : Finset (Finset (Fin n)), C ⊆ F → Line part C → C.card ≤ 2)
    (f : Fin 3 → F) (hinj : Function.Injective f)
    (h : ∀ j, link part (f j) (f (j+1))) : False := by
  classical
  obtain ⟨c0,h0⟩ := agree_link part (h (0 : Fin 3))
  change Agree part c0 (f 0).val (f 1).val at h0
  obtain ⟨c1,h1⟩ := agree_link part (h (1 : Fin 3))
  change Agree part c1 (f 1).val (f 2).val at h1
  obtain ⟨c2,h2⟩ := agree_link part (h (2 : Fin 3))
  change Agree part c2 (f 2).val (f 0).val at h2
  have hn0 : c0 ≠ c1 := by
    intro he
    exact thin_three part thin (f 0) (f 1) (f 2) (fun h => (by decide : (0 : Fin 3) ≠ 1) (hinj h)) (fun h => (by decide : (0 : Fin 3) ≠ 2) (hinj h)) (fun h => (by decide : (1 : Fin 3) ≠ 2) (hinj h)) (he ▸ h0) h1
  have hn1 : c1 ≠ c2 := by
    intro he
    exact thin_three part thin (f 1) (f 2) (f 0) (fun h => (by decide : (1 : Fin 3) ≠ 2) (hinj h)) (fun h => (by decide : (1 : Fin 3) ≠ 0) (hinj h)) (fun h => (by decide : (2 : Fin 3) ≠ 0) (hinj h)) (he ▸ h1) h2
  have hn2 : c2 ≠ c0 := by
    intro he
    exact thin_three part thin (f 2) (f 0) (f 1) (fun h => (by decide : (2 : Fin 3) ≠ 0) (hinj h)) (fun h => (by decide : (2 : Fin 3) ≠ 1) (hinj h)) (fun h => (by decide : (0 : Fin 3) ≠ 1) (hinj h)) (he ▸ h2) h0
  have hu0 : c0 = c1 ∨ c0 = c2 := by
    by_contra! hne
    have hh : f 0 = f 1 := by
      apply Subtype.ext
      ext v
      by_cases hv : part v = c0
      · have hv1 : part v ≠ c1 := by grind only
        have hv2 : part v ≠ c2 := by grind only
        exact ((h1 v hv1).trans (h2 v hv2)).symm
      · exact h0 v hv
    exact (by decide : (0 : Fin 3) ≠ 1) (hinj hh)
  have hu1 : c1 = c0 ∨ c1 = c2 := by
    by_contra! hne
    have hh : f 1 = f 2 := by
      apply Subtype.ext
      ext v
      by_cases hv : part v = c1
      · have hv0 : part v ≠ c0 := by grind only
        have hv2 : part v ≠ c2 := by grind only
        exact ((h2 v hv2).trans (h0 v hv0)).symm
      · exact h1 v hv
    exact (by decide : (1 : Fin 3) ≠ 2) (hinj hh)
  have hu2 : c2 = c0 ∨ c2 = c1 := by
    by_contra! hne
    have hh : f 2 = f 0 := by
      apply Subtype.ext
      ext v
      by_cases hv : part v = c2
      · have hv0 : part v ≠ c0 := by grind only
        have hv1 : part v ≠ c1 := by grind only
        exact ((h0 v hv0).trans (h1 v hv1)).symm
      · exact h2 v hv
    exact (by decide : (2 : Fin 3) ≠ 0) (hinj hh)
  grind only

lemma not_cycle5 {F : Finset (Finset (Fin n))}
    (thin : ∀ C : Finset (Finset (Fin n)), C ⊆ F → Line part C → C.card ≤ 2)
    (f : Fin 5 → F) (hinj : Function.Injective f)
    (h : ∀ j, link part (f j) (f (j+1))) : False := by
  classical
  obtain ⟨c0,h0⟩ := agree_link part (h (0 : Fin 5))
  change Agree part c0 (f 0).val (f 1).val at h0
  obtain ⟨c1,h1⟩ := agree_link part (h (1 : Fin 5))
  change Agree part c1 (f 1).val (f 2).val at h1
  obtain ⟨c2,h2⟩ := agree_link part (h (2 : Fin 5))
  change Agree part c2 (f 2).val (f 3).val at h2
  obtain ⟨c3,h3⟩ := agree_link part (h (3 : Fin 5))
  change Agree part c3 (f 3).val (f 4).val at h3
  obtain ⟨c4,h4⟩ := agree_link part (h (4 : Fin 5))
  change Agree part c4 (f 4).val (f 0).val at h4
  have hn0 : c0 ≠ c1 := by
    intro he
    exact thin_three part thin (f 0) (f 1) (f 2) (fun h => (by decide : (0 : Fin 5) ≠ 1) (hinj h)) (fun h => (by decide : (0 : Fin 5) ≠ 2) (hinj h)) (fun h => (by decide : (1 : Fin 5) ≠ 2) (hinj h)) (he ▸ h0) h1
  have hn1 : c1 ≠ c2 := by
    intro he
    exact thin_three part thin (f 1) (f 2) (f 3) (fun h => (by decide : (1 : Fin 5) ≠ 2) (hinj h)) (fun h => (by decide : (1 : Fin 5) ≠ 3) (hinj h)) (fun h => (by decide : (2 : Fin 5) ≠ 3) (hinj h)) (he ▸ h1) h2
  have hn2 : c2 ≠ c3 := by
    intro he
    exact thin_three part thin (f 2) (f 3) (f 4) (fun h => (by decide : (2 : Fin 5) ≠ 3) (hinj h)) (fun h => (by decide : (2 : Fin 5) ≠ 4) (hinj h)) (fun h => (by decide : (3 : Fin 5) ≠ 4) (hinj h)) (he ▸ h2) h3
  have hn3 : c3 ≠ c4 := by
    intro he
    exact thin_three part thin (f 3) (f 4) (f 0) (fun h => (by decide : (3 : Fin 5) ≠ 4) (hinj h)) (fun h => (by decide : (3 : Fin 5) ≠ 0) (hinj h)) (fun h => (by decide : (4 : Fin 5) ≠ 0) (hinj h)) (he ▸ h3) h4
  have hn4 : c4 ≠ c0 := by
    intro he
    exact thin_three part thin (f 4) (f 0) (f 1) (fun h => (by decide : (4 : Fin 5) ≠ 0) (hinj h)) (fun h => (by decide : (4 : Fin 5) ≠ 1) (hinj h)) (fun h => (by decide : (0 : Fin 5) ≠ 1) (hinj h)) (he ▸ h4) h0
  have hu0 : c0 = c1 ∨ c0 = c2 ∨ c0 = c3 ∨ c0 = c4 := by
    by_contra! hne
    have hh : f 0 = f 1 := by
      apply Subtype.ext
      ext v
      by_cases hv : part v = c0
      · have hv1 : part v ≠ c1 := by grind only
        have hv2 : part v ≠ c2 := by grind only
        have hv3 : part v ≠ c3 := by grind only
        have hv4 : part v ≠ c4 := by grind only
        exact ((((h1 v hv1).trans (h2 v hv2)).trans (h3 v hv3)).trans (h4 v hv4)).symm
      · exact h0 v hv
    exact (by decide : (0 : Fin 5) ≠ 1) (hinj hh)
  have hu1 : c1 = c0 ∨ c1 = c2 ∨ c1 = c3 ∨ c1 = c4 := by
    by_contra! hne
    have hh : f 1 = f 2 := by
      apply Subtype.ext
      ext v
      by_cases hv : part v = c1
      · have hv0 : part v ≠ c0 := by grind only
        have hv2 : part v ≠ c2 := by grind only
        have hv3 : part v ≠ c3 := by grind only
        have hv4 : part v ≠ c4 := by grind only
        exact ((((h2 v hv2).trans (h3 v hv3)).trans (h4 v hv4)).trans (h0 v hv0)).symm
      · exact h1 v hv
    exact (by decide : (1 : Fin 5) ≠ 2) (hinj hh)
  have hu2 : c2 = c0 ∨ c2 = c1 ∨ c2 = c3 ∨ c2 = c4 := by
    by_contra! hne
    have hh : f 2 = f 3 := by
      apply Subtype.ext
      ext v
      by_cases hv : part v = c2
      · have hv0 : part v ≠ c0 := by grind only
        have hv1 : part v ≠ c1 := by grind only
        have hv3 : part v ≠ c3 := by grind only
        have hv4 : part v ≠ c4 := by grind only
        exact ((((h3 v hv3).trans (h4 v hv4)).trans (h0 v hv0)).trans (h1 v hv1)).symm
      · exact h2 v hv
    exact (by decide : (2 : Fin 5) ≠ 3) (hinj hh)
  have hu3 : c3 = c0 ∨ c3 = c1 ∨ c3 = c2 ∨ c3 = c4 := by
    by_contra! hne
    have hh : f 3 = f 4 := by
      apply Subtype.ext
      ext v
      by_cases hv : part v = c3
      · have hv0 : part v ≠ c0 := by grind only
        have hv1 : part v ≠ c1 := by grind only
        have hv2 : part v ≠ c2 := by grind only
        have hv4 : part v ≠ c4 := by grind only
        exact ((((h4 v hv4).trans (h0 v hv0)).trans (h1 v hv1)).trans (h2 v hv2)).symm
      · exact h3 v hv
    exact (by decide : (3 : Fin 5) ≠ 4) (hinj hh)
  have hu4 : c4 = c0 ∨ c4 = c1 ∨ c4 = c2 ∨ c4 = c3 := by
    by_contra! hne
    have hh : f 4 = f 0 := by
      apply Subtype.ext
      ext v
      by_cases hv : part v = c4
      · have hv0 : part v ≠ c0 := by grind only
        have hv1 : part v ≠ c1 := by grind only
        have hv2 : part v ≠ c2 := by grind only
        have hv3 : part v ≠ c3 := by grind only
        exact ((((h0 v hv0).trans (h1 v hv1)).trans (h2 v hv2)).trans (h3 v hv3)).symm
      · exact h4 v hv
    exact (by decide : (4 : Fin 5) ≠ 0) (hinj hh)
  grind only

lemma match_block {adj : X → X → Prop}
    (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    {U : Finset X} (hun : U.Nonempty) {M : Finset (X × X)} (hm : doubleGood adj M)
    (hU : ∀ e ∈ M, e.1 ∈ U ∧ e.2 ∈ U) :
    ∃ (g : Nat) (hg : 0 < g) (f : Fin g → X),
      letI : NeZero g := ⟨hg.ne'⟩
      Function.Injective f ∧ (∀ j, f j ∈ U) ∧
      (g ≠ 1 → ∀ j, adj (f j) (f (j+1))) ∧
      (∀ e ∈ M, e.1 ∈ univ.image f → e.2 ∈ univ.image f) ∧
      (g = 1 → ∀ e ∈ M, e.2 ∉ univ.image f) := by
  classical
  by_cases h : ∀ x ∈ U, ∃ y, (x,y) ∈ M
  · let next (x : U) : U := ⟨(h x x.property).choose,(hU _ (h x x.property).choose_spec).2⟩
    have hnext (x : U) : (x.val,(next x).val) ∈ M := (h x x.property).choose_spec
    have hi : Function.Injective next := by
      intro x y hxy
      exact Subtype.ext (congrArg Prod.fst (hm.2 _ (hnext x) _ (hnext y) (Or.inr (congrArg Subtype.val hxy))))
    obtain ⟨x,hx⟩ := hun
    let b : U := ⟨x,hx⟩
    let g := Function.minimalPeriod next b
    have hg : 0 < g := Function.minimalPeriod_pos_of_mem_periodicPts (hi.mem_periodicPts b)
    let _ : NeZero g := ⟨hg.ne'⟩
    let v (j : Fin g) := next^[j.val] b
    let f (j : Fin g) := (v j).val
    have hv (j : Fin g) : v (j+1) = next (v j) := by
      change next^[(j+1 : Fin g).val] b = next (next^[j.val] b)
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← Function.iterate_succ_apply' next j.val b]
      exact Function.iterate_mod_minimalPeriod_eq
    have hmem (j : Fin g) : (f j,f (j+1)) ∈ M := by simpa only [f,hv] using hnext (v j)
    have hj : g ≠ 1 := by
      intro h1
      have he : (0 : Fin g) + 1 = 0 := Fin.ext (by simp [h1])
      have hh := hm.1 _ (hmem 0)
      rw [he] at hh
      exact hirr _ hh
    refine ⟨g,hg,f,?_,fun j => (v j).property,fun _ j => hm.1 _ (hmem j),?_,fun he => (hj he).elim⟩
    · intro i j he
      apply Fin.ext
      exact Function.iterate_injOn_Iio_minimalPeriod (f := next) (x := b) i.isLt j.isLt (Subtype.ext he)
    · rintro ⟨x,y⟩ he hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      have heq := hm.2 _ he _ (hmem j) (Or.inl rfl)
      exact mem_image.mpr ⟨j+1,mem_univ _,(congrArg Prod.snd heq).symm⟩
  · push Not at h
    obtain ⟨x,hx,hout⟩ := h
    by_cases hin : ∃ y, (y,x) ∈ M
    · obtain ⟨y,hy⟩ := hin
      have hxy : x ≠ y := by intro h; subst y; exact hout x hy
      let f : Fin 2 → X := ![x,y]
      have hf : Function.Injective f := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [f,hxy,hxy.symm]
      refine ⟨2,by decide,f,hf,?_,?_,?_,by simp⟩
      · intro j
        fin_cases j
        · exact hx
        · exact (hU _ hy).1
      · intro _ j
        fin_cases j
        · exact hsym _ _ (hm.1 _ hy)
        · exact hm.1 _ hy
      · rintro ⟨a,b⟩ he ha
        obtain ⟨j,_,rfl⟩ := mem_image.mp ha
        fin_cases j
        · exact (hout b he).elim
        · have heq := hm.2 _ he _ hy (Or.inl rfl)
          exact mem_image.mpr ⟨0,mem_univ _,(congrArg Prod.snd heq).symm⟩
    · refine ⟨1,by decide,fun _ => x,fun i j _ => Subsingleton.elim i j,fun _ => hx,
        fun hn => (hn rfl).elim,?_,?_⟩
      · rintro ⟨a,b⟩ he ha
        obtain ⟨_,_,rfl⟩ := mem_image.mp ha
        exact (hout b he).elim
      · rintro _ ⟨a,b⟩ he hb
        obtain ⟨_,_,rfl⟩ := mem_image.mp hb
        exact hin ⟨a,he⟩

omit [Fintype X] in
lemma card_match_target {adj : X → X → Prop} {M : Finset (X × X)} (hm : doubleGood adj M)
    {W : Finset X} (h : ∀ e ∈ M, e.2 ∈ W) : M.card ≤ W.card := by
  classical
  have hsub : M.image Prod.snd ⊆ W := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact h e he
  have hi : Set.InjOn Prod.snd M := fun e he f hf hh => hm.2 e he f hf (Or.inr hh)
  simpa only [card_image_of_injOn hi] using card_le_card hsub

omit [Fintype X] [DecidableEq X] in
lemma match_sub {adj : X → X → Prop} {M R : Finset (X × X)} (hm : doubleGood adj M) (hr : R ⊆ M) :
    doubleGood adj R :=
  ⟨fun e he => hm.1 e (hr he),fun e he f hf => hm.2 e (hr he) f (hr hf)⟩

lemma schedule_matching {Y : Type} [DecidableEq Y] (cov : Y → Finset X) (adj : X → X → Prop)
    {a h : Nat} (hh : 0 < h) (hah : a ≤ h)
    (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (single : ∀ x, ∃ o, x ∈ cov o)
    (pair : ∀ x y, adj x y → ∃ o, x ∈ cov o ∧ y ∈ cov o)
    (cap : ∀ (g : Nat) (hg : 0 < g) (f : Fin g → X),
      letI : NeZero g := ⟨hg.ne'⟩
      Function.Injective f → g ≠ 1 → (∀ j, adj (f j) (f (j+1))) → a*g ≤ 2*h*(g/2))
    (U : Finset X) (M : Finset (X × X)) (hm : doubleGood adj M) (hU : ∀ e ∈ M, e.1 ∈ U ∧ e.2 ∈ U)
    (s : Nat) : ∃ l ≤ a*(2*U.card-M.card), schedule cov (2*h) (2*a) s l U := by
  classical
  induction U using Finset.strongInductionOn generalizing M s with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hun
    · exact ⟨0,Nat.zero_le _,sched_empty ..⟩
    obtain ⟨g,hg,f,hi,hfu,hadj,hclosed,hsingle⟩ := match_block hsym hirr hun hm hU
    let _ : NeZero g := ⟨hg.ne'⟩
    let W := univ.image f
    have hw : W.card = g := by simp [W,card_image_of_injective _ hi]
    have hwu : W ⊆ U := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact hfu j
    let R := M.filter (fun e => e.2 ∉ W)
    have hr : doubleGood adj R := match_sub hm (filter_subset ..)
    have hru : ∀ e ∈ R, e.1 ∈ U \ W ∧ e.2 ∈ U \ W := by
      intro e he
      obtain ⟨he,hout⟩ := mem_filter.mp he
      exact ⟨mem_sdiff.mpr ⟨(hU _ he).1,fun hx => hout (hclosed e he hx)⟩,
        mem_sdiff.mpr ⟨(hU _ he).2,hout⟩⟩
    have hrc := card_match_target hr (fun e he => (hru e he).2)
    have hmc : M.card ≤ R.card + g := by
      have he := card_filter_add_card_filter_not (s := M) (fun e => e.2 ∈ W)
      have hl := card_match_target (match_sub hm (filter_subset (fun e => e.2 ∈ W) M))
        (fun e he => (mem_filter.mp he).2)
      change (M.filter (fun e => e.2 ∈ W)).card + R.card = M.card at he
      omega
    let v := if g = 1 then 2*g else g
    have hb : schedule cov (2*h) (2*a) s (a*v) W := by
      by_cases he : g = 1
      · choose P hP using fun z => single (f z)
        refine cyclic_schedule cov (w := 1) (by omega) hg (by decide) ?_ ?_ f P ?_
        · simp [v,he]; omega
        · simp [v,he]; omega
        · intro z i hlt
          have hi0 : i = 0 := by omega
          simpa [hi0] using hP z
      · choose P hP using fun j => pair _ _ (hadj he j)
        refine cyclic_schedule cov (w := 2) (by omega) hg (by decide) ?_ ?_ f P ?_
        · simpa [v,he] using cap g hg f hi he (hadj he)
        · simp [v,he,mul_assoc]
        · intro z i hlt
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · simpa using (hP z).1
          · simpa only [show Fin.ofNat g 1 = (1 : Fin g) by rfl] using (hP z).2
    have hlt := sdiff_ssubset hwu (card_pos.mp (hw ▸ hg))
    obtain ⟨l,hl,hsch⟩ := ih _ hlt R hr hru (s+a*v)
    have hj := sched_join hb hsch
    rw [Finset.union_sdiff_of_subset hwu] at hj
    refine ⟨a*v + l,?_,hj⟩
    apply (Nat.add_le_add_left hl _).trans
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have hWc := card_le_card hwu
    rw [card_sdiff_of_subset hwu,hw] at hrc ⊢
    by_cases he : g = 1
    · have hR : R = M := filter_true_of_mem (fun e he' => hsingle he e he')
      simp only [v,he,ite_true]
      rw [hR] at hrc ⊢
      omega
    · simp only [v,he,ite_false]; omega

lemma cycle_capacity {F : Finset (Finset (Fin n))}
    (thin : ∀ C : Finset (Finset (Fin n)), C ⊆ F → Line part C → C.card ≤ 2)
    {a h : Nat} (hah : a ≤ h) (hfrac : 7*a ≤ 6*h) (g : Nat) (hg : 0 < g) (f : Fin g → F) :
    letI : NeZero g := ⟨hg.ne'⟩
    Function.Injective f → g ≠ 1 → (∀ j, link part (f j) (f (j+1))) → a*g ≤ 2*h*(g/2) := by
  let _ : NeZero g := ⟨hg.ne'⟩
  intro hi hn hj
  have h3 : g ≠ 3 := by rintro rfl; exact not_cycle3 part thin f hi hj
  have h5 : g ≠ 5 := by rintro rfl; exact not_cycle5 part thin f hi hj
  let k := g/2
  change a*g ≤ 2*h*k
  by_cases he : g = 2*k
  · rw [he]; nlinarith [Nat.mul_le_mul_right k hah]
  · have he' : g = 2*k+1 := by dsimp [k] at *; omega
    have hk : 3 ≤ k := by omega
    have hh : 6*(h-a) ≤ (2*k)*(h-a) := Nat.mul_le_mul_right _ (by omega)
    have ha : h-a+a = h := Nat.sub_add_cancel hah
    rw [he']
    nlinarith [congrArg (fun v => v*k) ha]

noncomputable def Success (a h B : Nat) (F : Finset (Finset (Fin n))) : Prop := by
  classical
  exact ∃ k : Nat, 0 < k ∧ ∃ menus : Fin k → Finset (Ori part), (∀ i, (menus i).card ≤ B) ∧
    ∀ A : Finset (Edge part), (∃ S ∈ F, independent part A S ∧ S.card = alpha part A) →
      a*k ≤ h*(univ.filter (fun i => ∃ o ∈ menus i, n - (A.image (pick part o)).card = alpha part A)).card

lemma sufficient {a h B : Nat} (hh : 0 < h) (hah : a ≤ h) (hfrac : 7*a ≤ 6*h)
    (hd : 0 < d) (F : Finset (Finset (Fin n)))
    (thin : ∀ C : Finset (Finset (Fin n)), C ⊆ F → Line part C → C.card ≤ 2)
    (hp : a*(2*F.card-doubleSize (link part (F := F))) ≤ 2*h*B) : Success part a h B F := by
  classical
  let adj := link part (F := F)
  let cv := cover part F
  have hsym (x y : F) (h : adj x y) : adj y x := by
    exact ⟨h.1.symm,by simpa [Finset.pair_comm y.val x.val] using h.2⟩
  have single (x : F) : ∃ o, x ∈ cv o := by
    have hline : Line part {x.val} := ⟨⟨0,hd⟩,by simp⟩
    obtain ⟨o,ho⟩ := orientation_of_line part hline
    exact ⟨o,mem_filter.mpr ⟨mem_univ _,ho _ (by simp)⟩⟩
  have pair (x y : F) (hh : adj x y) : ∃ o, x ∈ cv o ∧ y ∈ cv o := by
    obtain ⟨o,ho⟩ := orientation_of_line part hh.2
    exact ⟨o,mem_filter.mpr ⟨mem_univ _,ho _ (by simp)⟩,mem_filter.mpr ⟨mem_univ _,ho _ (by simp)⟩⟩
  let A := (univ : Finset (Finset (F × F))).filter (doubleGood adj)
  have he : ∅ ∈ A := mem_filter.mpr ⟨mem_univ _, by simp [doubleGood]⟩
  obtain ⟨M,hM,hq⟩ := exists_mem_eq_sup A ⟨_,he⟩ card
  change doubleSize adj = M.card at hq
  obtain ⟨l,hl,K,ik,hk,P,hm,hcov⟩ := schedule_matching cv adj hh hah hsym
    (fun x hc => hc.1 rfl) single pair (cycle_capacity part thin hah hfrac) univ M
    (mem_filter.mp hM).2 (fun _ _ => ⟨mem_univ _,mem_univ _⟩) 0
  rw [card_univ,Fintype.card_coe,←hq] at hl
  have hlB : l ≤ (2*h)*B := hl.trans hp
  let Z := Fin (2*h) × K
  let E : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
  have hZ : Fintype.card Z = 2*h*Fintype.card K := by simp [Z]
  let menus (i : Fin (Fintype.card Z)) := P (E i).1 (E i).2
  refine ⟨Fintype.card Z,by rw [hZ]; positivity,menus,?_,?_⟩
  · intro i
    exact (hm _ _).trans (quota_bound (by omega) hlB)
  intro G hg
  obtain ⟨S,hS,hind,hmax⟩ := hg
  let x : F := ⟨S,hS⟩
  have hc := hcov x (mem_univ _)
  have hsum : ∑ t, ∑ j, achieved cv (P t j) x = ∑ i, achieved cv (menus i) x := by
    rw [← Fintype.sum_prod_type' (f := fun t j => achieved cv (P t j) x)]
    exact (E.sum_comp (fun z => achieved cv (P z.1 z.2) x)).symm
  rw [hsum] at hc
  have hwin : ∑ i, achieved cv (menus i) x ≤
      (univ.filter (fun i => ∃ o ∈ menus i, n - (G.image (pick part o)).card = alpha part G)).card := by
    rw [card_filter]
    apply sum_le_sum
    intro i _
    unfold achieved
    split_ifs with h1 h2 h2
    all_goals try omega
    exfalso
    obtain ⟨o,ho,hxo⟩ := mem_biUnion.mp h1
    exact h2 ⟨o,ho,(free_card part o G).symm.trans (wins_of_serves part (mem_filter.mp hxo).2 hind hmax)⟩
  conv_lhs => rw [hZ]
  nlinarith [Nat.mul_le_mul_left h (hc.trans hwin)]

def palette : Fin 7 → Fin 4 → Fin 3 :=
  ![![0,0,0,0],![1,0,0,0],![1,1,0,0],![2,1,0,0],![2,1,1,0],![0,1,1,0],![0,0,1,0]]

lemma palette_inj : Function.Injective palette := by decide

lemma palette_step : ∀ j : Fin 7, ∃ i : Fin 4, ∀ v ≠ i, palette j v = palette (j+1) v := by decide

lemma palette_line : ∀ (i : Fin 4) (x y z : Fin 7), x ≠ y → x ≠ z → y ≠ z →
    (∀ v ≠ i, palette x v = palette y v ∧ palette x v = palette z v) → False := by decide

abbrev Label (m : Nat) := Fin m × Fin 7

def word {m : Nat} (x : Label m) (i : Fin (4+m)) : Fin 3 :=
  Sum.elim (palette x.2) (fun j => if j = x.1 then 1 else 0) (finSumFinEquiv.symm i)

def groupPart (m : Nat) (v : Fin ((4+m)*3)) : Fin (4+m) := (finProdFinEquiv.symm v).1

def labelSet {m : Nat} (x : Label m) : Finset (Fin ((4+m)*3)) :=
  univ.image (fun i => finProdFinEquiv (i,word x i))

def family (m : Nat) : Finset (Finset (Fin ((4+m)*3))) := univ.image (@labelSet m)

lemma pixel {m : Nat} (x : Label m) (i : Fin (4+m)) (b : Fin 3) :
    finProdFinEquiv (i,b) ∈ labelSet x ↔ word x i = b := by
  simp [labelSet]

lemma group_card {m : Nat} (x : Label m) : (labelSet x).card = 4+m := by
  have hi : Function.Injective (fun i => finProdFinEquiv (i,word x i)) :=
    fun i j h => congrArg Prod.fst (finProdFinEquiv.injective h)
  simp [labelSet,card_image_of_injective _ hi]

lemma shore_card (m : Nat) (i : Fin (4+m)) : (shore (groupPart m) i).card = 3 := by
  let f (b : Fin 3) : Fin ((4+m)*3) := finProdFinEquiv (i,b)
  have he : shore (groupPart m) i = univ.image f := by
    apply Finset.ext
    intro v
    obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective v
    rw [show finProdFinEquiv (j,b) ∈ shore (groupPart m) i ↔ j = i by
      change _ ∈ univ.filter _ ↔ _; rw [mem_filter]; simp only [mem_univ,true_and,groupPart,Equiv.symm_apply_apply]]
    simp [f,eq_comm]
  have hi : Function.Injective f := fun _ _ hh => congrArg Prod.snd (finProdFinEquiv.injective hh)
  simp [he,card_image_of_injective _ hi]

lemma ranks {m : Nat} (x : Label m) (i : Fin (4+m)) :
    (labelSet x ∩ shore (groupPart m) i).card = 1 := by
  have he : labelSet x ∩ shore (groupPart m) i = {finProdFinEquiv (i,word x i)} := by
    apply Finset.ext
    intro v
    obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective v
    rw [mem_inter,pixel,mem_singleton,Equiv.apply_eq_iff_eq,Prod.ext_iff]
    have hp : finProdFinEquiv (j,b) ∈ shore (groupPart m) i ↔ j = i := by
      change _ ∈ univ.filter _ ↔ _; rw [mem_filter]; simp only [mem_univ,true_and,groupPart,Equiv.symm_apply_apply]
    rw [hp]; aesop
  simp [he]

lemma word_agree {m : Nat} (x y : Label m) (i : Fin (4+m)) :
    Agree (groupPart m) i (labelSet x) (labelSet y) ↔ ∀ v ≠ i, word x v = word y v := by
  constructor
  · intro h v hv
    have ht := h (finProdFinEquiv (v,word x v)) (by simpa [groupPart] using hv)
    exact ((pixel y _ _).mp (ht.mp ((pixel x _ _).mpr rfl))).symm
  · intro h v
    obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective v
    simp only [groupPart,Equiv.symm_apply_apply,pixel]
    intro hj
    rw [h j hj]

lemma same_copy {m : Nat} {x y : Label m} {i : Fin (4+m)}
    (h : ∀ v ≠ i, word x v = word y v) : x.1 = y.1 := by
  by_contra hne
  let p (c : Fin m) : Fin (4+m) := finSumFinEquiv (Sum.inr c)
  have hxy : p x.1 ≠ p y.1 := fun hh => hne (Sum.inr.inj (finSumFinEquiv.injective hh))
  by_cases hxi : p x.1 = i
  · have hyi : p y.1 ≠ i := by grind only
    have := h _ hyi
    simp [p,word,Ne.symm hne] at this
  · have := h _ hxi
    simp [p,word,hne] at this

lemma label_inj {m : Nat} : Function.Injective (@labelSet m) := by
  intro x y h
  have hw (v) : word x v = word y v := by
    have hmem := (pixel x v _).mpr rfl
    rw [h] at hmem
    exact ((pixel y v _).mp hmem).symm
  apply Prod.ext
  · exact same_copy (i := 0) (fun j _ => hw j)
  · apply palette_inj
    funext v
    simpa [word] using hw (finSumFinEquiv (Sum.inl v))

lemma family_card (m : Nat) : (family m).card = m*7 := by
  simp [family,card_image_of_injective _ label_inj,Label]

lemma family_thin (m : Nat) (C : Finset (Finset (Fin ((4+m)*3))))
    (hC : C ⊆ family m) (hline : Line (groupPart m) C) : C.card ≤ 2 := by
  classical
  by_contra! hh
  obtain ⟨S,hS,T,hT,V,hV,hST,hSV,hTV⟩ := Finset.two_lt_card.mp hh
  obtain ⟨x,_,hx⟩ := mem_image.mp (hC hS)
  obtain ⟨y,_,hy⟩ := mem_image.mp (hC hT)
  obtain ⟨z,_,hz⟩ := mem_image.mp (hC hV)
  obtain ⟨i,hi⟩ := hline
  have hxy := (word_agree x y i).mp (hx ▸ hy ▸ hi S hS T hT)
  have hxz := (word_agree x z i).mp (hx ▸ hz ▸ hi S hS V hV)
  have he := same_copy hxy
  have he' := same_copy hxz
  have h1 : x.2 ≠ y.2 := fun h => hST (hx.symm.trans ((congrArg labelSet (Prod.ext he h)).trans hy))
  have h2 : x.2 ≠ z.2 := fun h => hSV (hx.symm.trans ((congrArg labelSet (Prod.ext he' h)).trans hz))
  have h3 : y.2 ≠ z.2 := fun h => hTV (hy.symm.trans ((congrArg labelSet (Prod.ext (he.symm.trans he') h)).trans hz))
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl j =>
    apply palette_line j _ _ _ h1 h2 h3
    intro v hv
    have hh : (finSumFinEquiv (Sum.inl v) : Fin (4+m)) ≠ finSumFinEquiv (Sum.inl j) :=
      fun he => hv (Sum.inl.inj (finSumFinEquiv.injective he))
    simpa [word] using And.intro (hxy _ hh) (hxz _ hh)
  | inr c =>
    apply palette_line 0 _ _ _ h1 h2 h3
    intro v _
    have hh : (finSumFinEquiv (Sum.inl v) : Fin (4+m)) ≠ finSumFinEquiv (Sum.inr c) := fun he => Sum.inl_ne_inr (finSumFinEquiv.injective he)
    simpa [word] using And.intro (hxy _ hh) (hxz _ hh)

def member {m : Nat} (x : Label m) : family m := ⟨labelSet x,mem_image_of_mem _ (mem_univ _)⟩

def nextLabel {m : Nat} (x : Label m) : Label m := (x.1,x.2+1)

lemma next_link {m : Nat} (x : Label m) :
    link (groupPart m) (member x) (member (nextLabel x)) := by
  classical
  constructor
  · intro he
    have ht := label_inj (congrArg Subtype.val he)
    have hy := congrArg Prod.snd ht
    exact (by decide : ∀ j : Fin 7, j ≠ j+1) x.2 hy
  obtain ⟨i,h⟩ := palette_step x.2
  let v : Fin (4+m) := finSumFinEquiv (Sum.inl i)
  have ha : Agree (groupPart m) v (labelSet x) (labelSet (nextLabel x)) := by
    apply (word_agree ..).mpr
    intro j hj
    obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective j
    cases b with
    | inl k =>
      have hk : k ≠ i := by intro he; subst k; exact hj rfl
      simpa [word,nextLabel] using h k hk
    | inr c => simp [word,nextLabel]; rfl
  refine ⟨v,?_⟩
  intro S hS T hT w hw
  have ht := ha w hw
  simp only [mem_insert,mem_singleton,member] at hS hT
  rcases hS with rfl | rfl <;> rcases hT with rfl | rfl <;> tauto

lemma family_match (m : Nat) : (family m).card ≤ doubleSize (link (groupPart m) (F := family m)) := by
  classical
  let edge (x : Label m) := (member x,member (nextLabel x))
  let M := univ.image edge
  have he : Function.Injective edge := fun x y h => label_inj (congrArg (fun p => p.1.val) h)
  have hg : doubleGood (link (groupPart m)) M := by
    constructor
    · intro e hh
      obtain ⟨x,_,rfl⟩ := mem_image.mp hh
      exact next_link x
    · intro e he f hf hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      obtain ⟨y,_,rfl⟩ := mem_image.mp hf
      apply congrArg edge
      rcases hz with h | h
      · exact label_inj (congrArg Subtype.val h)
      · have hh := label_inj (congrArg Subtype.val h)
        have hx := congrArg (Prod.fst : Label m → Fin m) hh
        have hy : x.2 + 1 = y.2 + 1 := congrArg Prod.snd hh
        exact Prod.ext hx (add_right_cancel hy)
  have hle : M.card ≤ doubleSize (link (groupPart m) (F := family m)) :=
    Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_univ _,hg⟩)
  simpa [M,card_image_of_injective _ he,Label,family_card] using hle

lemma seed_limit {Y : Type} [DecidableEq Y] {m : Nat} (cv : Y → Finset (Label m))
    (hc : ∀ o, (cv o).card ≤ 2) (hone : ∀ o, ∀ x ∈ cv o, ∀ y ∈ cv o, x.1 = y.1)
    (M : Finset Y) : (M.biUnion cv).card ≤ M.card + 3*m := by
  classical
  let U := M.biUnion cv
  let fiber (c : Fin m) := U.filter (fun x => x.1 = c)
  let active (c : Fin m) := M.filter (fun o => ∃ x ∈ cv o, x.1 = c)
  have hlim (c : Fin m) : (fiber c).card ≤ (active c).card+3 := by
    have hsmall : (fiber c).card ≤ 7 := by
      have hi : Set.InjOn (Prod.snd : Label m → Fin 7) (↑(fiber c) : Set (Label m)) := by
        intro x hx y hy hh
        exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hh
      have he := card_le_univ ((fiber c).image Prod.snd)
      simpa only [Fintype.card_fin,card_image_of_injOn hi] using he
    have hsub : fiber c ⊆ (active c).biUnion cv := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      obtain ⟨o,ho,hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨o,mem_filter.mpr ⟨ho,x,hx,he⟩,hx⟩
    have htwo := (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum (s := active c) fun o _ => hc o))
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at htwo
    omega
  have ha : ∑ c, (active c).card ≤ M.card := by
    let p (c : Fin m) (o : Y) := ∃ x ∈ cv o, x.1 = c
    have hswap := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := M) p
    change (∑ c, (active c).card) = ∑ o ∈ M, (univ.filter (fun c => p c o)).card at hswap
    rw [hswap]
    have h1 o : (univ.filter (fun c => p c o)).card ≤ 1 := by
      apply card_le_one.mpr
      intro c hc d hd
      obtain ⟨x,hx,rfl⟩ := (mem_filter.mp hc).2
      obtain ⟨y,hy,rfl⟩ := (mem_filter.mp hd).2
      exact hone o x hx y hy
    simpa using sum_le_sum (s := M) (fun o _ => h1 o)
  have ht : ∑ c, (fiber c).card = U.card := by
    simpa [fiber] using (sum_card_fiberwise_eq_card_filter U univ Prod.fst)
  have hl := sum_le_sum (s := univ) (fun c _ => hlim c)
  rw [ht,sum_add_distrib] at hl
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hl
  change U.card ≤ _
  omega

lemma family_limit {a h B m : Nat} (hs : Success (groupPart m) a h B (family m)) :
    a * (m*7) ≤ h*(B+3*m) := by
  classical
  obtain ⟨k,hk,M,hm,hs⟩ := hs
  let part := groupPart m
  let cv (o : Ori part) := univ.filter (fun x : Label m => serves part o (labelSet x))
  let C (o : Ori part) := (cv o).image labelSet
  have hsub o : C o ⊆ family m := by
    intro S hS
    obtain ⟨x,_,rfl⟩ := mem_image.mp hS
    exact (member x).property
  have hline o : Line part (C o) := by
    apply served_line part o (by omega)
    · intro S hS
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
      exact (mem_filter.mp hx).2
    · intro S hS T hT i
      obtain ⟨x,_,rfl⟩ := mem_image.mp hS
      obtain ⟨y,_,rfl⟩ := mem_image.mp hT
      exact (ranks x i).trans (ranks y i).symm
  have hc o : (cv o).card ≤ 2 := by
    simpa only [C,card_image_of_injective _ label_inj] using family_thin m _ (hsub o) (hline o)
  have hone o (x : Label m) (hx : x ∈ cv o) (y : Label m) (hy : y ∈ cv o) : x.1 = y.1 := by
    obtain ⟨i,hi⟩ := hline o
    exact same_copy ((word_agree x y i).mp (hi _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)))
  let wins (i : Fin k) := (M i).biUnion cv
  have hmax (x : Label m) (i : Fin (4+m)) : (shore part i).card < (labelSet x).card := by
    rw [group_card,shore_card]
    omega
  have hpoint (x : Label m) : a*k ≤ h*(univ.filter (fun i => x ∈ wins i)).card := by
    have hw := hs (canonical part (labelSet x)) ⟨labelSet x,(member x).property,canonical_independent part (labelSet x),
      (canonical_alpha part (hmax x)).symm⟩
    apply hw.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    obtain ⟨o,ho,hw⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨o,ho,mem_filter.mpr ⟨mem_univ _,
      canonical_winner part o (hmax x) ((free_card ..).trans hw)⟩⟩⟩
  have ht := sum_le_sum (s := univ) (fun x _ => hpoint x)
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,←mul_sum] at ht
  have he := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := univ) (t := univ) (fun (x : Label m) (i : Fin k) => x ∈ wins i)
  change (∑ x, (univ.filter (fun i => x ∈ wins i)).card) =
    ∑ i, (univ.filter (fun x => x ∈ wins i)).card at he
  simp only [filter_mem_eq_inter,univ_inter] at he
  rw [he] at ht
  have hh := sum_le_sum (s := univ) (fun i _ => (seed_limit cv hc hone (M i)).trans (Nat.add_le_add_right (hm i) _))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hh
  have hz := ht.trans (Nat.mul_le_mul_left h hh)
  apply Nat.le_of_mul_le_mul_right (c := k) _ hk
  simpa only [Label,Fintype.card_prod,Fintype.card_fin,mul_comm,mul_assoc,mul_left_comm] using hz

def universal (a h : Nat) (necessity : Bool) :=
  ∀ (n d : Nat), 0 < d → ∀ (part : Fin n → Fin d) (rank : Fin d → Nat) (F : Finset (Finset (Fin n))),
    (∀ S ∈ F, ∀ i, (S ∩ shore part i).card = rank i ∧ (shore part i).card < S.card) →
    F.Nonempty → (∀ C : Finset (Finset (Fin n)), C ⊆ F → Line part C → C.card ≤ 2) →
    ∀ B : Nat, let passes := a*(2*F.card-doubleSize (link part (F := F))) ≤ 2*h*B
               if necessity then (Success part a h B F → passes) else (passes → Success part a h B F)

lemma cutoff {a h : Nat} (hh : 0 < h) (hU : universal a h false) : 7*a ≤ 6*h := by
  classical
  let m := 2*h
  have hm : 0 < m := by dsimp [m]; omega
  have hn : (family m).Nonempty := by
    apply card_pos.mp
    rw [family_card]; omega
  have hr : ∀ S ∈ family m, ∀ i, (S ∩ shore (groupPart m) i).card = 1 ∧ (shore (groupPart m) i).card < S.card := by
    intro S hS i
    obtain ⟨x,_,rfl⟩ := mem_image.mp hS
    exact ⟨ranks x i,by rw [shore_card,group_card]; omega⟩
  have hp : a*(2*(family m).card-doubleSize (link (groupPart m) (F := family m))) ≤ 2*h*(7*a) := by
    have hq := family_match m
    have hl : 2*(family m).card - doubleSize (link (groupPart m) (F := family m)) ≤ (family m).card := by omega
    apply (Nat.mul_le_mul_left a hl).trans
    rw [family_card]; dsimp [m]; nlinarith
  have hs := hU _ _ (by omega : 0 < 4+m) (groupPart m) (fun _ => 1) (family m) hr hn (family_thin m) (7*a)
  change (_ → Success (groupPart m) a h (7*a) (family m)) at hs
  have hz := family_limit (hs hp)
  dsimp [m] at hz
  exact Nat.le_of_mul_le_mul_left (by nlinarith : h*(7*a) ≤ h*(6*h)) hh

lemma full_equiv (a h : Nat) (hh : 0 < h) (hah : a ≤ h) (b : Bool) :
    universal a h b ↔ b = true ∨ 7*a ≤ 6*h := by
  classical
  cases b with
  | false =>
    constructor
    · exact fun hu => Or.inr (cutoff hh hu)
    · rintro (hf | hf)
      · contradiction
      · intro n d hd part rank F hr hn thin B
        exact sufficient part hh hah hf hd F thin
  | true =>
    constructor
    · exact fun _ => Or.inl rfl
    · intro _ n d hd part rank F hr hn thin B
      change Success part a h B F → _
      intro hs
      obtain ⟨k,hk,M,hm,hs⟩ := hs
      apply necessary part hd rank F hr thin k hk M hm
      simpa only [free_card] using hs

end PEqualNP.Outside.L_lib_3020

theorem PEqualNP.Outside.L_lib_3020 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a h : Nat, 0 < h → a ≤ h → ∀ necessity : Bool,
  ((∀ n d : Nat, 0 < d →
      ∀ (part : Fin n → Fin d) (rank : Fin d → Nat) (F : Finset (Finset (Fin n))),
      let V := Fin n
      let Edge := {v : V × V // part v.1 < part v.2}
      let O := Edge → Bool
      let shore := fun i => (Finset.univ : Finset V).filter (fun v => part v = i)
      let ind := fun (A : Finset Edge) (S : Finset V) =>
        ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S
      let alpha := fun (A : Finset Edge) =>
        ((Finset.univ : Finset (Finset V)).filter (ind A)).sup Finset.card
      let src := fun (o : O) (A : Finset Edge) =>
        n - (A.image (fun e => if o e then e.val.1 else e.val.2)).card
      let line := fun (C : Finset (Finset V)) =>
        ∃ i : Fin d, ∀ S ∈ C, ∀ T ∈ C, ∀ v, part v ≠ i → (v ∈ S ↔ v ∈ T)
      let promised := fun (A : Finset Edge) => ∃ S ∈ F, ind A S ∧ S.card = alpha A
      (∀ S ∈ F, ∀ i : Fin d, (S ∩ shore i).card = rank i ∧ (shore i).card < S.card) →
      F.Nonempty → (∀ C : Finset (Finset V), C ⊆ F → line C → C.card ≤ 2) →
      let X := {S : Finset V // S ∈ F}
      let adj := fun (x y : X) => x ≠ y ∧ line {x.val, y.val}
      let win := fun (M : Finset O) (A : Finset Edge) => ∃ o ∈ M, src o A = alpha A
      let doubleMatching := fun (M : Finset (X × X)) =>
        (∀ e ∈ M, adj e.1 e.2) ∧ ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ∨ e.2 = f.2) → e = f
      let q := ((Finset.univ : Finset (Finset (X × X))).filter doubleMatching).sup Finset.card
      ∀ B : Nat,
        let success : Prop := ∃ k : Nat, 0 < k ∧ ∃ menus : Fin k → Finset O, (∀ i, (menus i).card ≤ B) ∧
          ∀ A : Finset Edge, promised A → a*k ≤ h*((Finset.univ : Finset (Fin k)).filter (fun i => win (menus i) A)).card
        let passes : Prop := a*(2*F.card-q) ≤ 2*h*B
        if necessity then (success → passes) else (passes → success)) ↔
    (necessity = true ∨ 7*a ≤ 6*h))) := by
  classical
  intro a h hh hah b
  have H := PEqualNP.Outside.L_lib_3020.full_equiv a h hh hah b
  unfold PEqualNP.Outside.L_lib_3020.universal PEqualNP.Outside.L_lib_3020.Success PEqualNP.Outside.L_lib_3020.link PEqualNP.Outside.L_lib_3020.shore PEqualNP.Outside.L_lib_3020.doubleSize PEqualNP.Outside.L_lib_3020.doubleGood PEqualNP.Outside.L_lib_3020.Line PEqualNP.Outside.L_lib_3020.alpha PEqualNP.Outside.L_lib_3020.independent PEqualNP.Outside.L_lib_3020.pick at H
  convert! H using 30
  dsimp only
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> congr! 60
