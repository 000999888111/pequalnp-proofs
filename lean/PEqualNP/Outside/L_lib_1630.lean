import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1630_aux

namespace Lib1630Closure

variable {α : Type*} [DecidableEq α]

def Feasible (h : Finset α → Nat) (X : Finset α) (b : Nat) : Prop :=
  ∃ T ⊆ X, (X \ T).card + h T ≤ b

lemma feasible_exists (h : Finset α → Nat) (X : Finset α) :
    ∃ b, Feasible h X b :=
  ⟨X.card + h ∅, ∅, Finset.empty_subset X, by simp⟩

noncomputable def closure (h : Finset α → Nat) (X : Finset α) : Nat := by
  classical
  exact Nat.find (feasible_exists h X)

lemma closure_spec (h : Finset α → Nat) (X : Finset α) :
    Feasible h X (closure h X) := by
  classical
  exact Nat.find_spec (feasible_exists h X)

theorem closure_le_iff (h : Finset α → Nat) (X : Finset α) (b : Nat) :
    closure h X ≤ b ↔ ∃ T ⊆ X, (X \ T).card + h T ≤ b := by
  classical
  constructor
  · intro hb
    obtain ⟨T, hTX, hT⟩ := closure_spec h X
    exact ⟨T, hTX, hT.trans hb⟩
  · intro hb
    exact Nat.find_min' (feasible_exists h X) hb

theorem closure_empty (h : Finset α → Nat) : closure h ∅ = h ∅ := by
  apply Nat.le_antisymm
  · exact (closure_le_iff h ∅ (h ∅)).mpr ⟨∅, Finset.Subset.refl _, by simp⟩
  · obtain ⟨T, hT, hc⟩ := closure_spec h ∅
    have ht : T = ∅ := Finset.subset_empty.mp hT
    simpa only [ht, Finset.sdiff_self, Finset.card_empty, Nat.zero_add] using hc

theorem closure_mono (h : Finset α → Nat) (hm : Monotone h) :
    Monotone (closure h) := by
  intro X Y hXY
  obtain ⟨T, hTY, hc⟩ := closure_spec h Y
  apply (closure_le_iff h X (closure h Y)).mpr
  refine ⟨T ∩ X, Finset.inter_subset_right, ?_⟩
  have hd : X \ (T ∩ X) ⊆ Y \ T := by
    intro z hz
    obtain ⟨hzX, hn⟩ := Finset.mem_sdiff.mp hz
    refine Finset.mem_sdiff.mpr ⟨hXY hzX, ?_⟩
    intro hzT
    exact hn (Finset.mem_inter.mpr ⟨hzT, hzX⟩)
  have hcard := Finset.card_le_card hd
  have hh := hm (show T ∩ X ⊆ T from Finset.inter_subset_left)
  omega

theorem closure_increment (h : Finset α → Nat) {X Y : Finset α} (hXY : X ⊆ Y) :
    closure h Y ≤ closure h X + (Y \ X).card := by
  obtain ⟨T, hTX, hc⟩ := closure_spec h X
  apply (closure_le_iff h Y _).mpr
  refine ⟨T, hTX.trans hXY, ?_⟩
  have h1 := Finset.card_sdiff_add_card_eq_card hTX
  have h2 := Finset.card_sdiff_add_card_eq_card (hTX.trans hXY)
  have h3 := Finset.card_sdiff_add_card_eq_card hXY
  omega

theorem closure_bounds (h : Finset α → Nat) (hm : Monotone h)
    {X Y : Finset α} (hXY : X ⊆ Y) :
    closure h X ≤ closure h Y ∧ closure h Y ≤ closure h X + (Y \ X).card :=
  ⟨closure_mono h hm hXY, closure_increment h hXY⟩

theorem saturation (g : Finset α → Nat) (U : Finset α) (q : Nat)
    (hm : Monotone g)
    (hi : ∀ {X Y : Finset α}, X ⊆ Y → g Y ≤ g X + (Y \ X).card)
    (h0 : g ∅ = 0) (hU : g U = q)
    (hq : ∀ Q ⊆ U, Q.card = q → g Q = q) :
    ∀ X ⊆ U, g X = min q X.card := by
  have hqU : q ≤ U.card := by
    have hh := hi (Finset.empty_subset U)
    simpa [h0, hU] using hh
  intro X hX
  have hgcard : g X ≤ X.card := by
    have hh := hi (Finset.empty_subset X)
    simpa [h0] using hh
  have hgq : g X ≤ q := by simpa only [hU] using hm hX
  by_cases hlarge : q ≤ X.card
  · obtain ⟨Q, hQX, hQcard⟩ := Finset.exists_subset_card_eq hlarge
    have heq := hq Q (hQX.trans hX) hQcard
    have hh := hm hQX
    rw [heq] at hh
    rw [Nat.min_eq_left hlarge]
    omega
  · have hsmall : X.card ≤ q := by omega
    obtain ⟨Q, hXQ, hQU, hQcard⟩ :=
      Finset.exists_subsuperset_card_eq hX hsmall hqU
    have heq := hq Q hQU hQcard
    have hh := hi hXQ
    have hc := Finset.card_sdiff_add_card_eq_card hXQ
    rw [heq] at hh
    rw [hQcard] at hc
    rw [Nat.min_eq_right hsmall]
    omega

theorem closure_saturation (h : Finset α → Nat) (U : Finset α) (q : Nat)
    (hm : Monotone h) (h0 : h ∅ = 0) (hU : closure h U = q)
    (hq : ∀ Q ⊆ U, Q.card = q → closure h Q = q) :
    ∀ X ⊆ U, closure h X = min q X.card := by
  exact saturation (closure h) U q (closure_mono h hm)
    (fun {X Y} hXY => closure_increment h hXY)
    ((closure_empty h).trans h0) hU hq

end Lib1630Closure


namespace Lib1630Host

def hit {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

def missing {p n : Nat} (s : Fin p → Fin n) (C : Finset (Fin n)) : Finset (Fin p) :=
  Finset.univ.filter (fun i => s i ∉ C)

def extend {p n : Nat} (s : Fin p → Fin n) (C : Finset (Fin n))
    (S : Finset (Fin p)) : Finset (Fin n) := C ∪ S.image s

theorem mem_missing {p n : Nat} (s : Fin p → Fin n) (C : Finset (Fin n)) (i : Fin p) :
    i ∈ missing s C ↔ s i ∉ C := by simp [missing]

theorem mem_image_iff {p n : Nat} (s : Fin p → Fin n) (hs : Function.Injective s)
    (S : Finset (Fin p)) (i : Fin p) : s i ∈ S.image s ↔ i ∈ S := by
  constructor
  · rintro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    exact hs he ▸ hj
  · exact fun h => Finset.mem_image.mpr ⟨i,h,rfl⟩

theorem extend_hit {p n : Nat} (s : Fin p → Fin n) (G : Finset (Fin n × Fin n))
    (C : Finset (Fin n)) (S : Finset (Fin p)) (hc : hit G C) : hit G (extend s C S) := by
  intro e he
  rcases hc e he with h | h
  · exact Or.inl (Finset.mem_union_left _ h)
  · exact Or.inr (Finset.mem_union_left _ h)

theorem missing_extend {p n : Nat} (s : Fin p → Fin n) (hs : Function.Injective s)
    (C : Finset (Fin n)) (S : Finset (Fin p)) :
    missing s (extend s C S) = missing s C \ S := by
  ext i
  simp only [mem_missing,extend,Finset.mem_union,mem_image_iff s hs,not_or,
    Finset.mem_sdiff]

theorem extend_cost {p n : Nat} (s : Fin p → Fin n) (hs : Function.Injective s)
    (w : Fin n → Nat) (hw : ∀ i, w (s i) = 1)
    (C : Finset (Fin n)) (S : Finset (Fin p)) (hS : S ⊆ missing s C) :
    (extend s C S).sum w = C.sum w+S.card := by
  have hd : Disjoint C (S.image s) := by
    apply Finset.disjoint_left.mpr
    intro v hv him
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp him
    exact (mem_missing s C i).mp (hS hi) hv
  have him : (S.image s).sum w = S.sum (fun i => w (s i)) :=
    Finset.sum_image (fun i _ j _ he => hs he)
  rw [extend,Finset.sum_union hd,him]
  simp only [hw,Finset.sum_const,smul_eq_mul,mul_one]

theorem fill_all {p n : Nat} (s : Fin p → Fin n) (hs : Function.Injective s)
    (w : Fin n → Nat) (hw : ∀ i, w (s i) = 1)
    (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) (hc : hit G C) :
    ∃ D : Finset (Fin n), hit G D ∧ (∀ i, s i ∈ D) ∧
      missing s D = ∅ ∧ D.sum w = C.sum w+(missing s C).card := by
  refine ⟨extend s C (missing s C),extend_hit s G C _ hc,?_,?_,
    extend_cost s hs w hw C _ (fun _ hi => hi)⟩
  · intro i
    by_cases hi : s i ∈ C
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i,(mem_missing s C i).mpr hi,rfl⟩)
  · rw [missing_extend s hs C (missing s C)]
    simp

theorem forced_iff {p n : Nat} (s : Fin p → Fin n) (hs : Function.Injective s)
    (w : Fin n → Nat) (hw : ∀ i, w (s i) = 1)
    (G : Finset (Fin n × Fin n)) (b : Nat) :
    (∃ D : Finset (Fin n), hit G D ∧ (∀ i, s i ∈ D) ∧ D.sum w ≤ b) ↔
      ∃ C : Finset (Fin n), hit G C ∧ C.sum w+(missing s C).card ≤ b := by
  constructor
  · rintro ⟨D,hd,hterm,hb⟩
    have he : missing s D = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (mem_missing s D i).mp hi (hterm i)
    exact ⟨D,hd,by simpa only [he,Finset.card_empty,Nat.add_zero] using hb⟩
  · rintro ⟨C,hc,hb⟩
    obtain ⟨D,hd,hterm,_,hcost⟩ := fill_all s hs w hw G C hc
    exact ⟨D,hd,hterm,by simpa only [hcost] using hb⟩

end Lib1630Host

namespace Lib1630Attachment

open Lib1630Host Lib1630Closure

def Admissible {p t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (T : Finset (Fin p)) (I : Finset (Fin t)) : Prop :=
  hit F I ∧ ∀ e ∈ A, e.1 ∈ T → e.2 ∈ I

lemma budget_exists {p t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (T : Finset (Fin p)) :
    ∃ b, ∃ I : Finset (Fin t), Admissible A F T I ∧ I.card ≤ b := by
  refine ⟨t, Finset.univ, ?_, by simp⟩
  simp [Admissible, hit]

noncomputable def price {p t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (T : Finset (Fin p)) : Nat := by
  classical
  exact Nat.find (budget_exists A F T)

lemma price_spec {p t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (T : Finset (Fin p)) :
    ∃ I : Finset (Fin t), Admissible A F T I ∧ I.card ≤ price A F T := by
  classical
  exact Nat.find_spec (budget_exists A F T)

theorem price_le_iff {p t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (T : Finset (Fin p)) (b : Nat) :
    price A F T ≤ b ↔ ∃ I : Finset (Fin t), Admissible A F T I ∧ I.card ≤ b := by
  classical
  constructor
  · intro hb
    obtain ⟨I, hI, hc⟩ := price_spec A F T
    exact ⟨I, hI, hc.trans hb⟩
  · intro hb
    exact Nat.find_min' (budget_exists A F T) hb

theorem price_mono {p t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) : Monotone (price A F) := by
  intro T S hTS
  obtain ⟨I, ⟨hI, hedge⟩, hc⟩ := price_spec A F S
  apply (price_le_iff A F T _).mpr
  exact ⟨I, ⟨hI, fun e he hT => hedge e he (hTS hT)⟩, hc⟩

def Joined {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ (C : Finset (Fin n)) (I : Finset (Fin t)), hit G C ∧ hit F I ∧
    (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w + I.card ≤ b

theorem joined_closure_iff {p n t : Nat} (G : Finset (Fin n × Fin n))
    (s : Fin p → Fin n) (hs : Function.Injective s)
    (w : Fin n → Nat) (hw : ∀ i, w (s i) = 1)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) :
    Joined G s w A F b ↔ ∃ C : Finset (Fin n), hit G C ∧
      C.sum w + closure (price A F) (missing s C) ≤ b := by
  classical
  constructor
  · rintro ⟨C, I, hC, hI, hcross, hb⟩
    have hp : price A F (missing s C) ≤ I.card := by
      apply (price_le_iff A F _ _).mpr
      refine ⟨I, ⟨hI, ?_⟩, le_rfl⟩
      intro e he hm
      exact (hcross e he).resolve_left ((mem_missing s C e.1).mp hm)
    have hg : closure (price A F) (missing s C) ≤ price A F (missing s C) := by
      apply (closure_le_iff _ _ _).mpr
      exact ⟨missing s C, Finset.Subset.refl _, by simp⟩
    exact ⟨C, hC, by omega⟩
  · rintro ⟨C, hC, hb⟩
    obtain ⟨T, hT, hcost⟩ := closure_spec (price A F) (missing s C)
    obtain ⟨I, hI, hprice⟩ := price_spec A F T
    let S := missing s C \ T
    let D := extend s C S
    have hS : S ⊆ missing s C := Finset.sdiff_subset
    have hd : hit G D := extend_hit s G C S hC
    have hsum : D.sum w = C.sum w + (missing s C \ T).card :=
      extend_cost s hs w hw C S hS
    have hmissing : missing s D = T := by
      rw [show D = extend s C S from rfl, missing_extend s hs]
      dsimp [S]
      ext i
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hm, hn⟩
        by_contra hi
        exact hn ⟨hm, hi⟩
      · intro hi
        exact ⟨hT hi, fun h => h.2 hi⟩
    refine ⟨D, I, hd, hI.1, ?_, ?_⟩
    · intro e he
      by_cases hv : s e.1 ∈ D
      · exact Or.inl hv
      · apply Or.inr
        apply hI.2 e he
        rw [← hmissing]
        exact (mem_missing s D e.1).mpr hv
    · rw [hsum]
      omega

theorem cap_test {p n t : Nat} (G : Finset (Fin n × Fin n))
    (s : Fin p → Fin n) (hs : Function.Injective s)
    (w : Fin n → Nat) (hw : ∀ i, w (s i) = 1)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (q : Nat)
    (hcap : ∀ X, closure (price A F) X = min q X.card) (b : Nat) :
    Joined G s w A F b ↔
      (∃ C : Finset (Fin n), hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
      (∃ C : Finset (Fin n), hit G C ∧ C.sum w + q ≤ b) := by
  rw [joined_closure_iff G s hs w hw A F b, forced_iff s hs w hw G b]
  simp only [hcap]
  constructor
  · rintro ⟨C, hC, hb⟩
    by_cases hq : q ≤ (missing s C).card
    · exact Or.inr ⟨C, hC, by simpa only [Nat.min_eq_left hq] using hb⟩
    · have hmin : min q (missing s C).card = (missing s C).card :=
        Nat.min_eq_right (by omega)
      exact Or.inl ⟨C, hC, by simpa only [hmin] using hb⟩
  · rintro (⟨C, hC, hb⟩ | ⟨C, hC, hb⟩)
    · exact ⟨C, hC, (Nat.add_le_add_left (Nat.min_le_right _ _) _).trans hb⟩
    · exact ⟨C, hC, (Nat.add_le_add_left (Nat.min_le_left _ _) _).trans hb⟩

end Lib1630Attachment

namespace Lib1630Mask
open Lib1630Host

def left {p : Nat} (i : Fin p) : Fin (p+p) := i.castAdd p
def right {p : Nat} (i : Fin p) : Fin (p+p) := Fin.natAdd p i

theorem left_injective (p : Nat) : Function.Injective (left (p:=p)) := by
  intro i j h
  exact Fin.ext (congrArg (fun z : Fin (p+p) => z.val) h)

theorem right_injective (p : Nat) : Function.Injective (right (p:=p)) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  change p+i.val = p+j.val at he
  omega

theorem left_ne_right {p : Nat} (i j : Fin p) : left i ≠ right j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = p+j.val at he
  have := i.isLt
  omega

def encode {p : Nat} (C L : Finset (Fin p)) : Finset (Fin (p+p)) :=
  C.image left ∪ L.image right

def decodeLeft {p : Nat} (H : Finset (Fin (p+p))) : Finset (Fin p) :=
  Finset.univ.filter (fun i => left i ∈ H)

def decodeRight {p : Nat} (H : Finset (Fin (p+p))) : Finset (Fin p) :=
  Finset.univ.filter (fun i => right i ∈ H)

theorem mem_decodeLeft {p : Nat} (H : Finset (Fin (p+p))) (i : Fin p) :
    i ∈ decodeLeft H ↔ left i ∈ H := by simp [decodeLeft]

theorem mem_decodeRight {p : Nat} (H : Finset (Fin (p+p))) (i : Fin p) :
    i ∈ decodeRight H ↔ right i ∈ H := by simp [decodeRight]

theorem mem_encode_left {p : Nat} (C L : Finset (Fin p)) (i : Fin p) :
    left i ∈ encode C L ↔ i ∈ C := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
      exact left_injective p he ▸ hj
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
      exact (left_ne_right i j he.symm).elim
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,h,rfl⟩)

theorem mem_encode_right {p : Nat} (C L : Finset (Fin p)) (i : Fin p) :
    right i ∈ encode C L ↔ i ∈ L := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
      exact (left_ne_right j i he).elim
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
      exact right_injective p he ▸ hj
  · intro h
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,h,rfl⟩)

theorem encode_decode {p : Nat} (H : Finset (Fin (p+p))) :
    encode (decodeLeft H) (decodeRight H) = H := by
  ext z
  refine Fin.addCases (m:=p) (n:=p) ?_ ?_ z
  · intro i
    exact (mem_encode_left _ _ i).trans (mem_decodeLeft H i)
  · intro i
    exact (mem_encode_right _ _ i).trans (mem_decodeRight H i)

theorem card_encode {p : Nat} (C L : Finset (Fin p)) :
    (encode C L).card = C.card+L.card := by
  have hd : Disjoint (C.image left) (L.image right) := by
    apply Finset.disjoint_left.mpr
    intro z hc hl
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hc
    obtain ⟨j,hj,hjz⟩ := Finset.mem_image.mp hl
    exact left_ne_right i j (he.trans hjz.symm)
  rw [encode,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (left_injective p),
    Finset.card_image_of_injective _ (right_injective p)]

theorem card_decode {p : Nat} (H : Finset (Fin (p+p))) :
    H.card = (decodeLeft H).card+(decodeRight H).card := by
  rw [←card_encode,encode_decode]

def privateEdges {p : Nat} (X : Finset (Fin p)) : Finset (Fin (p+p) × Fin (p+p)) :=
  (Finset.univ \ X).image (fun i => (left i,right i))

theorem edges_sorted {p : Nat} (X : Finset (Fin p)) :
    ∀ e ∈ privateEdges X, e.1 < e.2 := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  change i.val < p+i.val
  have := i.isLt
  omega

theorem hit_private_iff {p : Nat} (X C L : Finset (Fin p)) :
    hit (privateEdges X) (encode C L) ↔ ∀ i, i ∉ X → i ∈ C ∨ i ∈ L := by
  constructor
  · intro h i hi
    have he : (left i,right i) ∈ privateEdges X :=
      Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
    simpa only [mem_encode_left,mem_encode_right] using h _ he
  · intro h e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    simpa only [mem_encode_left,mem_encode_right] using h i (Finset.mem_sdiff.mp hi).2

theorem eligible {p : Nat} (X : Finset (Fin p)) :
    (∀ e ∈ privateEdges X, e.1 < e.2) ∧ Function.Injective (left (p:=p)) ∧
      ∀ i : Fin p, (fun _ : Fin (p+p) => (1 : Nat)) (left i) = 1 :=
  ⟨edges_sorted X,left_injective p,fun _ => rfl⟩

theorem joined_mask_iff {p t : Nat} (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) :
    (∃ H : Finset (Fin (p+p)), ∃ I : Finset (Fin t),
      hit (privateEdges X) H ∧ hit F I ∧
      (∀ e ∈ A, left e.1 ∈ H ∨ e.2 ∈ I) ∧ H.sum (fun _ => 1)+I.card ≤ b) ↔
    ∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧
      (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧
      (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum (fun _ => 1)+L.sum (fun _ => 1)+I.card ≤ b := by
  constructor
  · rintro ⟨H,I,hH,hI,hA,hcost⟩
    refine ⟨decodeLeft H,decodeRight H,I,hI,?_,?_,?_⟩
    · apply (hit_private_iff X _ _).mp
      simpa only [encode_decode] using hH
    · intro e he
      simpa only [mem_decodeLeft] using hA e he
    · have hc := card_decode H
      simp only [Finset.sum_const,smul_eq_mul,mul_one] at hcost ⊢
      omega
  · rintro ⟨C,L,I,hI,hCL,hA,hcost⟩
    refine ⟨encode C L,I,(hit_private_iff X C L).mpr hCL,hI,?_,?_⟩
    · intro e he
      simpa only [mem_encode_left] using hA e he
    · simpa only [Finset.sum_const,smul_eq_mul,mul_one,card_encode] using hcost

end Lib1630Mask

namespace Lib1630Mask
open Lib1630Host

theorem cover_card_lower {p : Nat} (X : Finset (Fin p))
    (H : Finset (Fin (p+p))) (hH : hit (privateEdges X) H) :
    (Finset.univ \ X).card ≤ H.card := by
  have hc : ∀ i, i ∉ X → i ∈ decodeLeft H ∨ i ∈ decodeRight H := by
    apply (hit_private_iff X _ _).mp
    simpa only [encode_decode] using hH
  have hsub : Finset.univ \ X ⊆ decodeLeft H ∪ decodeRight H := by
    intro i hi
    exact Finset.mem_union.mpr (hc i (Finset.mem_sdiff.mp hi).2)
  calc
    (Finset.univ \ X).card ≤ (decodeLeft H ∪ decodeRight H).card :=
      Finset.card_le_card hsub
    _ ≤ (decodeLeft H).card+(decodeRight H).card := Finset.card_union_le _ _
    _ = H.card := (card_decode H).symm

theorem forced_card_lower {p : Nat} (H : Finset (Fin (p+p)))
    (h : ∀ i, left i ∈ H) : p ≤ H.card := by
  have he : decodeLeft H = Finset.univ := by
    ext i
    simp only [mem_decodeLeft,Finset.mem_univ,iff_true]
    exact h i
  have hc := card_decode H
  rw [he,Finset.card_univ,Fintype.card_fin] at hc
  omega

theorem forced_budget_iff {p : Nat} (X : Finset (Fin p)) (b : Nat) :
    (∃ H : Finset (Fin (p+p)), hit (privateEdges X) H ∧
      (∀ i, left i ∈ H) ∧ H.sum (fun _ => 1) ≤ b) ↔ p ≤ b := by
  constructor
  · rintro ⟨H,_,hfull,hb⟩
    have hc := forced_card_lower H hfull
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at hb
    exact hc.trans hb
  · intro hb
    refine ⟨encode Finset.univ ∅,?_,?_,?_⟩
    · exact (hit_private_iff _ _ _).mpr (fun i _ => Or.inl (Finset.mem_univ _))
    · intro i
      exact (mem_encode_left _ _ _).mpr (Finset.mem_univ _)
    · simpa only [Finset.sum_const,smul_eq_mul,mul_one,card_encode,
        Finset.card_univ,Fintype.card_fin,Finset.card_empty,Nat.add_zero] using hb

theorem cover_budget_iff {p : Nat} (X : Finset (Fin p)) (q b : Nat) :
    (∃ H : Finset (Fin (p+p)), hit (privateEdges X) H ∧
      H.sum (fun _ => 1)+q ≤ b) ↔ (Finset.univ \ X).card+q ≤ b := by
  constructor
  · rintro ⟨H,hH,hb⟩
    have hc := cover_card_lower X H hH
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at hb
    omega
  · intro hb
    refine ⟨encode (Finset.univ \ X) ∅,?_,?_⟩
    · exact (hit_private_iff _ _ _).mpr (fun i hi =>
        Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩))
    · simpa only [Finset.sum_const,smul_eq_mul,mul_one,card_encode,
        Finset.card_empty,Nat.add_zero] using hb

theorem ideal_budget_iff {p : Nat} (X : Finset (Fin p)) (q b : Nat) :
    ((∃ H : Finset (Fin (p+p)), hit (privateEdges X) H ∧
      (∀ i, left i ∈ H) ∧ H.sum (fun _ => 1) ≤ b) ∨
     (∃ H : Finset (Fin (p+p)), hit (privateEdges X) H ∧
      H.sum (fun _ => 1)+q ≤ b)) ↔
      (Finset.univ \ X).card + min q X.card ≤ b := by
  rw [forced_budget_iff,cover_budget_iff]
  have hc : (Finset.univ \ X).card+X.card = p := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
  by_cases hq : q ≤ X.card
  · rw [Nat.min_eq_left hq]
    omega
  · rw [Nat.min_eq_right (by omega : X.card ≤ q)]
    omega

end Lib1630Mask

namespace Lib1630MaskBudget

open Lib1630Host Lib1630Closure Lib1630Attachment

def MaskBudget {p t : Nat} (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ (C L : Finset (Fin p)) (I : Finset (Fin t)), hit F I ∧
    (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧
    (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧ C.card + L.card + I.card ≤ b

theorem mask_budget_iff {p t : Nat} (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) :
    MaskBudget X A F b ↔ (Finset.univ \ X).card + closure (price A F) X ≤ b := by
  classical
  constructor
  · rintro ⟨C, L, I, hI, hCL, hA, hb⟩
    let T := X \ C
    have hp : price A F T ≤ I.card := by
      apply (price_le_iff A F T _).mpr
      refine ⟨I, ⟨hI, ?_⟩, le_rfl⟩
      intro e he hT
      exact (hA e he).resolve_left (Finset.mem_sdiff.mp hT).2
    have hg : closure (price A F) X ≤ (X \ T).card + I.card := by
      apply (closure_le_iff _ _ _).mpr
      exact ⟨T, Finset.sdiff_subset, Nat.add_le_add_left hp _⟩
    have heq : X \ T = X ∩ C := by
      ext i
      simp only [T, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hd : Disjoint (Finset.univ \ X) (X ∩ C) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).1
    have hsub : (Finset.univ \ X) ∪ (X ∩ C) ⊆ C ∪ L := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union.mpr (hCL i (Finset.mem_sdiff.mp hi).2)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp hi).2
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le C L)
    rw [Finset.card_union_of_disjoint hd, ← heq] at hc
    omega
  · intro hb
    obtain ⟨T, hTX, hc⟩ := closure_spec (price A F) X
    obtain ⟨I, hI, hprice⟩ := price_spec A F T
    let C := Finset.univ \ T
    have hcount : C.card = (Finset.univ \ X).card + (X \ T).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card
        (show T ⊆ (Finset.univ : Finset (Fin p)) from Finset.subset_univ _)
      have h2 := Finset.card_sdiff_add_card_eq_card hTX
      have h3 := Finset.card_sdiff_add_card_eq_card
        (show X ⊆ (Finset.univ : Finset (Fin p)) from Finset.subset_univ _)
      dsimp [C]
      omega
    refine ⟨C, ∅, I, hI.1, ?_, ?_, ?_⟩
    · intro i hi
      apply Or.inl
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun ht => hi (hTX ht)⟩
    · intro e he
      by_cases ht : e.1 ∈ T
      · exact Or.inr (hI.2 e he ht)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩)
    · simp only [Finset.card_empty, Nat.add_zero]
      rw [hcount]
      omega

def MaskTest {p t : Nat} (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (q : Nat) : Prop :=
  ∀ b, MaskBudget X A F b ↔ (Finset.univ \ X).card + min q X.card ≤ b

theorem mask_test_iff {p t : Nat} (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (q : Nat) :
    MaskTest X A F q ↔ closure (price A F) X = min q X.card := by
  constructor
  · intro h
    have h1 := (h ((Finset.univ \ X).card + closure (price A F) X)).mp
      ((mask_budget_iff X A F _).mpr le_rfl)
    have h2 := (mask_budget_iff X A F _).mp
      ((h ((Finset.univ \ X).card + min q X.card)).mpr le_rfl)
    omega
  · intro he b
    rw [mask_budget_iff, he]

theorem layers_force_cap {p t : Nat} (q : Nat) (hqp : q ≤ p)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (hzero : MaskTest ∅ A F q) (hfull : MaskTest Finset.univ A F q)
    (hlayer : ∀ Q : Finset (Fin p), Q.card = q → MaskTest Q A F q) :
    ∀ X, closure (price A F) X = min q X.card := by
  have h0 : closure (price A F) ∅ = 0 := by
    simpa using (mask_test_iff ∅ A F q).mp hzero
  have hU : closure (price A F) Finset.univ = q := by
    simpa [Nat.min_eq_left hqp] using (mask_test_iff Finset.univ A F q).mp hfull
  have hh : ∀ Q ⊆ (Finset.univ : Finset (Fin p)), Q.card = q →
      closure (price A F) Q = q := by
    intro Q hQU hcard
    simpa only [hcard, Nat.min_self] using (mask_test_iff Q A F q).mp (hlayer Q hcard)
  intro X
  exact saturation (closure (price A F)) Finset.univ q
    (closure_mono _ (price_mono A F))
    (fun {X Y} hXY => closure_increment _ hXY) h0 hU hh X (Finset.subset_univ X)

theorem layers_suffice {p n t : Nat} (q : Nat) (hqp : q ≤ p)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (hzero : MaskTest ∅ A F q) (hfull : MaskTest Finset.univ A F q)
    (hlayer : ∀ Q : Finset (Fin p), Q.card = q → MaskTest Q A F q)
    (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (hs : Function.Injective s)
    (w : Fin n → Nat) (hw : ∀ i, w (s i) = 1) (b : Nat) :
    Joined G s w A F b ↔
      (∃ C : Finset (Fin n), hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
      (∃ C : Finset (Fin n), hit G C ∧ C.sum w + q ≤ b) :=
  cap_test G s hs w hw A F q (layers_force_cap q hqp A F hzero hfull hlayer) b

end Lib1630MaskBudget

namespace Lib1630ClosureProfiles

open Lib1630Closure

variable {α : Type*} [DecidableEq α]

theorem closure_card (X : Finset α) : closure (fun T => T.card) X = X.card := by
  apply Nat.le_antisymm
  · apply (closure_le_iff _ _ _).mpr
    exact ⟨X, Finset.Subset.refl _, by simp⟩
  · obtain ⟨T, hTX, hc⟩ := closure_spec (fun T : Finset α => T.card) X
    have hh := Finset.card_sdiff_add_card_eq_card hTX
    change (X \ T).card + T.card ≤ closure (fun T : Finset α => T.card) X at hc
    omega

def minusPrice (q : Nat) (T : Finset α) : Nat := if T = ∅ then 1 else q

theorem closure_minus (q : Nat) (hq : 0 < q) (X : Finset α) :
    closure (minusPrice q) X = min (X.card + 1) q := by
  classical
  have h1 : closure (minusPrice q) X ≤ X.card + 1 := by
    apply (closure_le_iff _ _ _).mpr
    exact ⟨∅, Finset.empty_subset X, by simp [minusPrice]⟩
  have h2 : closure (minusPrice q) X ≤ q := by
    by_cases hX : X = ∅
    · simp only [hX, Finset.card_empty] at h1 ⊢
      omega
    · apply (closure_le_iff _ _ _).mpr
      exact ⟨X, Finset.Subset.refl _, by simp [minusPrice, hX]⟩
  obtain ⟨T, hTX, hc⟩ := closure_spec (minusPrice q) X
  by_cases hT : T = ∅
  · simp only [hT, Finset.sdiff_empty, minusPrice, ite_true] at hc
    omega
  · simp only [minusPrice, if_neg hT] at hc
    omega

def holePrice (q : Nat) (Q T : Finset α) : Nat :=
  if T = ∅ then 0 else if T ⊆ Q then q - 1 else q

theorem closure_hole (q : Nat) (hq : 0 < q) (Q X : Finset α) (hQ : Q.card = q) :
    closure (holePrice q Q) X = min q X.card - (if X = Q then 1 else 0) := by
  classical
  have hupper : closure (holePrice q Q) X ≤ min q X.card := by
    have h1 : closure (holePrice q Q) X ≤ X.card := by
      apply (closure_le_iff _ _ _).mpr
      exact ⟨∅, Finset.empty_subset X, by simp [holePrice]⟩
    have h2 : closure (holePrice q Q) X ≤ q := by
      apply (closure_le_iff _ _ _).mpr
      refine ⟨X, Finset.Subset.refl _, ?_⟩
      simp only [Finset.sdiff_self, Finset.card_empty, Nat.zero_add]
      unfold holePrice
      split_ifs <;> omega
    exact Nat.le_min.mpr ⟨h2, h1⟩
  by_cases hX : X = Q
  · subst X
    have hQne : Q ≠ ∅ := by intro h; simp only [h, Finset.card_empty] at hQ; omega
    have hup : closure (holePrice q Q) Q ≤ q - 1 := by
      apply (closure_le_iff _ _ _).mpr
      exact ⟨Q, Finset.Subset.refl _, by simp [holePrice, hQne]⟩
    obtain ⟨T, hTQ, hc⟩ := closure_spec (holePrice q Q) Q
    by_cases hT : T = ∅
    · simp only [hT, Finset.sdiff_empty, holePrice, ite_true, Nat.add_zero] at hc
      simp only [hQ, Nat.min_self, ite_true]
      omega
    · simp only [holePrice, if_neg hT, if_pos hTQ] at hc
      simp only [hQ, Nat.min_self, ite_true]
      omega
  · simp only [if_neg hX, Nat.sub_zero]
    apply Nat.le_antisymm hupper
    by_contra hbad
    have hlt : closure (holePrice q Q) X < min q X.card := by omega
    have hltq : closure (holePrice q Q) X < q := lt_of_lt_of_le hlt (Nat.min_le_left _ _)
    have hltx : closure (holePrice q Q) X < X.card := lt_of_lt_of_le hlt (Nat.min_le_right _ _)
    obtain ⟨T, hTX, hc⟩ := closure_spec (holePrice q Q) X
    by_cases hT : T = ∅
    · simp only [hT, Finset.sdiff_empty, holePrice, ite_true, Nat.add_zero] at hc
      omega
    by_cases hTQ : T ⊆ Q
    · simp only [holePrice, if_neg hT, if_pos hTQ] at hc
      have hcardT := Finset.card_le_card hTQ
      have hdiff := Finset.card_sdiff_add_card_eq_card hTX
      have heqTQ : T = Q := Finset.eq_of_subset_of_card_le hTQ (by omega)
      have heqTX : T = X := Finset.eq_of_subset_of_card_le hTX (by omega)
      exact hX (heqTX.symm.trans heqTQ)
    · simp only [holePrice, if_neg hT, if_neg hTQ] at hc
      omega

end Lib1630ClosureProfiles

namespace Lib1630Probes
open Lib1630Host Lib1630Attachment

theorem price_eq {p t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (T : Finset (Fin p)) (v : Nat)
    (lower : ∀ I, Admissible A F T I → v ≤ I.card)
    (upper : ∃ I, Admissible A F T I ∧ I.card ≤ v) : price A F T = v := by
  apply Nat.le_antisymm ((price_le_iff A F T v).mpr upper)
  obtain ⟨I,hI,hc⟩ := price_spec A F T
  exact (lower I hI).trans hc

def star {p t : Nat} (B : Finset (Fin t)) : Finset (Fin p × Fin t) :=
  Finset.univ.product B

theorem star_condition {p t : Nat} (B I : Finset (Fin t)) (T : Finset (Fin p)) :
    (∀ e ∈ star (p:=p) B, e.1 ∈ T → e.2 ∈ I) ↔
      (T.Nonempty → B ⊆ I) := by
  constructor
  · intro h ⟨x,hx⟩ y hy
    exact h (x,y) (Finset.mem_product.mpr ⟨Finset.mem_univ _,hy⟩) hx
  · intro h e he ht
    exact h ⟨e.1,ht⟩ (Finset.mem_product.mp he).2

def plus (p : Nat) : Finset (Fin p × Fin p) :=
  Finset.univ.image (fun i => (i,i))

theorem price_plus {p : Nat} (T : Finset (Fin p)) :
    price (plus p) ∅ T = T.card := by
  apply price_eq
  · intro I h
    apply Finset.card_le_card
    intro i hi
    exact h.2 (i,i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) hi
  · refine ⟨T,⟨by simp [hit],?_⟩,le_rfl⟩
    intro e he ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact ht

def core {m : Nat} (i : Fin m) : Fin (m+2) := ⟨i.val,by omega⟩
def centres (m : Nat) : Finset (Fin (m+2)) := Finset.univ.image core
def extraA (m : Nat) : Fin (m+2) := ⟨m,by omega⟩
def extraB (m : Nat) : Fin (m+2) := ⟨m+1,by omega⟩

theorem core_injective (m : Nat) : Function.Injective (core (m:=m)) := by
  intro i j h
  exact Fin.ext (congrArg (fun z : Fin (m+2) => z.val) h)

theorem card_centres (m : Nat) : (centres m).card = m := by
  rw [centres,Finset.card_image_of_injective _ (core_injective m)]
  simp

theorem extraA_not_mem (m : Nat) : extraA m ∉ centres m := by
  intro h
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
  have hv := congrArg (fun z : Fin (m+2) => z.val) he
  change i.val = m at hv
  exact (Nat.ne_of_lt i.isLt) hv

theorem extraB_not_mem (m : Nat) : extraB m ∉ centres m := by
  intro h
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
  have hv := congrArg (fun z : Fin (m+2) => z.val) he
  change i.val = m+1 at hv
  have := i.isLt
  omega

def minusEdges (m : Nat) : Finset (Fin (m+2) × Fin (m+2)) :=
  {(extraA m,extraB m)}

theorem minusEdges_sorted (m : Nat) : ∀ e ∈ minusEdges m, e.1 < e.2 := by
  intro e he
  have he' : e = (extraA m,extraB m) := Finset.mem_singleton.mp he
  subst e
  change m < m+1
  omega

theorem price_minus {p : Nat} (m : Nat) (T : Finset (Fin p)) :
    price (star (centres m)) (minusEdges m) T = if T = ∅ then 1 else m+1 := by
  classical
  by_cases ht : T = ∅
  · subst T
    simp only [ite_true]
    apply price_eq
    · intro I h
      have he := h.1 (extraA m,extraB m) (Finset.mem_singleton_self _)
      exact Finset.card_pos.mpr (he.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩))
    · refine ⟨{extraA m},⟨?_,by simp⟩,by simp⟩
      intro e he
      have he' : e = (extraA m,extraB m) := Finset.mem_singleton.mp he
      subst e
      exact Or.inl (Finset.mem_singleton_self _)
  · simp only [if_neg ht]
    have hn := Finset.nonempty_iff_ne_empty.mpr ht
    apply price_eq
    · intro I h
      have hb := (star_condition (centres m) I T).mp h.2 hn
      have he := h.1 (extraA m,extraB m) (Finset.mem_singleton_self _)
      rcases he with ha | hb'
      · have hc := Finset.card_le_card (Finset.insert_subset ha hb)
        simpa only [Finset.card_insert_of_notMem (extraA_not_mem m),card_centres] using hc
      · have hc := Finset.card_le_card (Finset.insert_subset hb' hb)
        simpa only [Finset.card_insert_of_notMem (extraB_not_mem m),card_centres] using hc
    · refine ⟨insert (extraA m) (centres m),⟨?_,?_⟩,?_⟩
      · intro e he
        have he' : e = (extraA m,extraB m) := Finset.mem_singleton.mp he
        subst e
        exact Or.inl (Finset.mem_insert_self _ _)
      · exact (star_condition _ _ _).mpr (fun _ => Finset.subset_insert _ _)
      · simp only [Finset.card_insert_of_notMem (extraA_not_mem m),card_centres,le_refl]

def hole {p : Nat} (m : Nat) (Q : Finset (Fin p)) :
    Finset (Fin p × Fin (m+2)) :=
  star (centres m) ∪ (Finset.univ \ Q).product {extraA m}

theorem hole_condition {p : Nat} (m : Nat) (Q T : Finset (Fin p))
    (I : Finset (Fin (m+2))) :
    Admissible (hole m Q) ∅ T I ↔
      (T.Nonempty → centres m ⊆ I) ∧ (¬ T ⊆ Q → extraA m ∈ I) := by
  classical
  constructor
  · intro h
    constructor
    · apply (star_condition _ _ _).mp
      exact fun e he ht => h.2 e (Finset.mem_union_left _ he) ht
    · intro hn
      obtain ⟨x,hx,hq⟩ := Finset.not_subset.mp hn
      apply h.2 (x,extraA m) _ hx
      exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hq⟩,Finset.mem_singleton_self _⟩)
  · rintro ⟨hb,ha⟩
    refine ⟨by simp [hit],?_⟩
    intro e he ht
    rcases Finset.mem_union.mp he with he | he
    · exact (star_condition _ _ _).mpr hb e he ht
    · obtain ⟨hq,he⟩ := Finset.mem_product.mp he
      have he' := Finset.mem_singleton.mp he
      rw [he']
      exact ha (fun h => (Finset.mem_sdiff.mp hq).2 (h ht))

theorem price_hole {p : Nat} (m : Nat) (Q T : Finset (Fin p)) :
    price (hole m Q) ∅ T = if T = ∅ then 0 else if T ⊆ Q then m else m+1 := by
  classical
  by_cases ht : T = ∅
  · subst T
    simp only [ite_true]
    apply price_eq
    · exact fun _ _ => Nat.zero_le _
    · refine ⟨∅,(hole_condition m Q ∅ ∅).mpr ⟨?_,?_⟩,by simp⟩
      · simp
      · exact fun h => (h (Finset.empty_subset _)).elim
  · simp only [if_neg ht]
    have hn := Finset.nonempty_iff_ne_empty.mpr ht
    by_cases hq : T ⊆ Q
    · simp only [if_pos hq]
      apply price_eq
      · intro I h
        have hc := Finset.card_le_card (((hole_condition m Q T I).mp h).1 hn)
        simpa only [card_centres] using hc
      · exact ⟨centres m,(hole_condition m Q T _).mpr
          ⟨fun _ => Finset.Subset.refl _,fun h => (h hq).elim⟩,
          (card_centres m).le⟩
    · simp only [if_neg hq]
      apply price_eq
      · intro I h
        obtain ⟨hb,ha⟩ := (hole_condition m Q T I).mp h
        have hc := Finset.card_le_card (Finset.insert_subset (ha hq) (hb hn))
        simpa only [Finset.card_insert_of_notMem (extraA_not_mem m),card_centres] using hc
      · refine ⟨insert (extraA m) (centres m),(hole_condition m Q T _).mpr
          ⟨fun _ => Finset.subset_insert _ _,fun _ => Finset.mem_insert_self _ _⟩,?_⟩
        simp only [Finset.card_insert_of_notMem (extraA_not_mem m),card_centres,le_refl]

theorem joined_price_iff {p n t : Nat} (G : Finset (Fin n × Fin n))
    (s : Fin p → Fin n) (w : Fin n → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) :
    Joined G s w A F b ↔ ∃ C, hit G C ∧ C.sum w + price A F (missing s C) ≤ b := by
  classical
  constructor
  · rintro ⟨C,I,hC,hI,hA,hb⟩
    have hp : price A F (missing s C) ≤ I.card := by
      apply (price_le_iff _ _ _ _).mpr
      refine ⟨I,⟨hI,?_⟩,le_rfl⟩
      intro e he hm
      exact (hA e he).resolve_left ((mem_missing s C e.1).mp hm)
    exact ⟨C,hC,by omega⟩
  · rintro ⟨C,hC,hb⟩
    obtain ⟨I,hI,hp⟩ := price_spec A F (missing s C)
    refine ⟨C,I,hC,hI.1,?_,by omega⟩
    intro e he
    by_cases hc : s e.1 ∈ C
    · exact Or.inl hc
    · exact Or.inr (hI.2 e he ((mem_missing s C e.1).mpr hc))

end Lib1630Probes

namespace Lib1630Counting

theorem three_le_of_strata {k : Nat} (d : Fin k → Nat) (q : Nat)
    (hlo : ∃ i, d i < q) (heq : ∃ i, d i = q) (hhi : ∃ i, q < d i) :
    3 ≤ k := by
  classical
  obtain ⟨i, hi⟩ := hlo
  obtain ⟨j, hj⟩ := heq
  obtain ⟨l, hl⟩ := hhi
  have hij : i ≠ j := by intro h; subst j; omega
  have hil : i ≠ l := by intro h; subst l; omega
  have hjl : j ≠ l := by intro h; subst l; omega
  have hc := Finset.card_le_univ ({i, j, l} : Finset (Fin k))
  simpa [hij, hil, hjl] using hc

theorem layer_plus_two {p : Nat} (S : Finset (Finset (Fin p))) (q : Nat)
    (hall : ∀ A : Finset (Fin p), A.card = q → A ∈ S)
    (hlo : ∃ A ∈ S, A.card < q) (hhi : ∃ A ∈ S, q < A.card) :
    Nat.choose p q + 2 ≤ S.card := by
  classical
  obtain ⟨A, hAS, hA⟩ := hlo
  obtain ⟨B, hBS, hB⟩ := hhi
  let T : Finset (Finset (Fin p)) := Finset.powersetCard q Finset.univ
  have hcard : T.card = Nat.choose p q := by simp [T]
  have hsub : T ⊆ S := by
    intro C hC
    exact hall C (Finset.mem_powersetCard.mp hC).2
  have hAT : A ∉ T := by
    intro hm
    have hh := (Finset.mem_powersetCard.mp hm).2
    omega
  have hBT : B ∉ T := by
    intro hm
    have hh := (Finset.mem_powersetCard.mp hm).2
    omega
  have hAB : A ≠ B := by intro h; subst B; omega
  have hAins : A ∉ insert B T := by simp [hAB, hAT]
  have hc : (insert A (insert B T)).card = T.card + 2 := by
    rw [Finset.card_insert_of_notMem hAins, Finset.card_insert_of_notMem hBT]
  have hs : insert A (insert B T) ⊆ S := by
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact hAS
    · rcases Finset.mem_insert.mp hC with rfl | hC
      · exact hBS
      · exact hsub hC
  have bound := Finset.card_le_card hs
  omega

end Lib1630Counting


namespace Lib1630ProbePrices

variable {ι V : Type*} [DecidableEq V]

def plusCost (cost : ι → Nat) (missing : ι → Finset V) (c : ι) : Nat :=
  cost c + (missing c).card

def minusCost (cost : ι → Nat) (missing : ι → Finset V) (q : Nat) (c : ι) : Nat :=
  cost c + if missing c = ∅ then 1 else q

def holeCost (cost : ι → Nat) (missing : ι → Finset V)
    (Q : Finset V) (q : Nat) (c : ι) : Nat :=
  cost c + if missing c = ∅ then 0 else if missing c ⊆ Q then q - 1 else q

theorem plus_iff (cost : ι → Nat) (missing : ι → Finset V) (alpha b : Nat)
    (fill : ∀ c, alpha ≤ cost c + (missing c).card)
    (full : ∃ c, cost c = alpha ∧ missing c = ∅) :
    (∃ c, plusCost cost missing c ≤ b) ↔ alpha ≤ b := by
  constructor
  · rintro ⟨c,hc⟩
    exact le_trans (fill c) hc
  · intro h
    obtain ⟨c,hc,hm⟩ := full
    exact ⟨c,by simpa [plusCost,hc,hm] using h⟩

theorem minus_iff (cost : ι → Nat) (missing : ι → Finset V)
    (tau alpha q b : Nat) (hq : 0 < q)
    (lower : ∀ c, tau ≤ cost c)
    (allLower : ∀ c, missing c = ∅ → alpha ≤ cost c)
    (best : ∃ c, cost c = tau)
    (full : ∃ c, cost c = alpha ∧ missing c = ∅) :
    (∃ c, minusCost cost missing q c ≤ b) ↔ min (alpha + 1) (tau + q) ≤ b := by
  constructor
  · rintro ⟨c,hc⟩
    by_cases hm : missing c = ∅
    · have hh := allLower c hm
      simp only [minusCost,hm,ite_true] at hc
      omega
    · have hh := lower c
      simp only [minusCost,hm,ite_false] at hc
      omega
  · intro h
    by_cases ha : alpha + 1 ≤ b
    · obtain ⟨c,hc,hm⟩ := full
      exact ⟨c,by simpa [minusCost,hc,hm] using ha⟩
    · have ht : tau + q ≤ b := by omega
      obtain ⟨c,hc⟩ := best
      refine ⟨c,?_⟩
      by_cases hm : missing c = ∅ <;> simp only [minusCost,hm,ite_true,ite_false,hc] <;> omega

theorem hole_less_iff (cost : ι → Nat) (missing : ι → Finset V)
    (tau alpha q : Nat) (Q : Finset V) (hq : 0 < q) (hQ : Q.card = q)
    (lower : ∀ c, tau ≤ cost c)
    (fill : ∀ c, alpha ≤ cost c + (missing c).card) :
    (∃ c, holeCost cost missing Q q c < min alpha (tau + q)) ↔
      alpha = tau + q ∧ ∃ c, cost c = tau ∧ missing c = Q := by
  constructor
  · rintro ⟨c,hc⟩
    have hl := lower c
    have hf := fill c
    by_cases hm : missing c = ∅
    · simp only [holeCost,hm,ite_true,Finset.card_empty] at hc hf
      omega
    · by_cases hs : missing c ⊆ Q
      · have hn := Finset.card_le_card hs
        simp only [holeCost,hm,ite_false,hs,ite_true] at hc
        have he : missing c = Q := Finset.eq_of_subset_of_card_le hs (by omega)
        exact ⟨by omega,c,by omega,he⟩
      · simp only [holeCost,hm,ite_false,hs] at hc
        omega
  · rintro ⟨ha,c,hc,hm⟩
    have hne : Q ≠ ∅ := by intro he; simp [he] at hQ; omega
    refine ⟨c,?_⟩
    simp only [holeCost,hm,if_neg hne,Finset.Subset.refl,ite_true,hc]
    omega

end Lib1630ProbePrices

namespace Lib1630Profile
open Lib1630Host Lib1630Attachment Lib1630Probes

structure Profile {p n : Nat} (G : Finset (Fin n × Fin n))
    (s : Fin p → Fin n) (w : Fin n → Nat) where
  tau : Nat
  alpha : Nat
  lower : ∀ C, hit G C → tau ≤ C.sum w
  allLower : ∀ C, hit G C → missing s C = ∅ → alpha ≤ C.sum w
  best : ∃ C, hit G C ∧ C.sum w = tau
  full : ∃ C, hit G C ∧ C.sum w = alpha ∧ missing s C = ∅
  fill : ∀ C, hit G C → alpha ≤ C.sum w + (missing s C).card

theorem minimum_exists {n : Nat} (P : Finset (Fin n) → Prop) (w : Fin n → Nat)
    (hp : ∃ C, P C) : ∃ z, (∀ C, P C → z ≤ C.sum w) ∧ ∃ C, P C ∧ C.sum w = z := by
  classical
  have hex : ∃ z, ∃ C, P C ∧ C.sum w ≤ z := by
    obtain ⟨C,hC⟩ := hp
    exact ⟨C.sum w,C,hC,le_rfl⟩
  let z := Nat.find hex
  have lower : ∀ C, P C → z ≤ C.sum w := by
    intro C hC
    exact Nat.find_min' hex ⟨C,hC,le_rfl⟩
  obtain ⟨C,hC,hc⟩ := Nat.find_spec hex
  exact ⟨z,lower,C,hC,Nat.le_antisymm hc (lower C hC)⟩

theorem profile_exists {p n : Nat} (G : Finset (Fin n × Fin n))
    (s : Fin p → Fin n) (hs : Function.Injective s)
    (w : Fin n → Nat) (hw : ∀ i, w (s i) = 1) : Nonempty (Profile G s w) := by
  classical
  have hu : hit G Finset.univ := fun _ _ => Or.inl (Finset.mem_univ _)
  have hm : missing s Finset.univ = ∅ := by simp [missing]
  obtain ⟨t,ht,C,hC,hct⟩ := minimum_exists (hit G) w ⟨Finset.univ,hu⟩
  obtain ⟨a,ha,D,hD,hda⟩ := minimum_exists
    (fun C => hit G C ∧ missing s C = ∅) w ⟨Finset.univ,hu,hm⟩
  refine ⟨⟨t,a,ht,fun C hc hm => ha C ⟨hc,hm⟩,
    ⟨C,hC,hct⟩,⟨D,hD.1,hda,hD.2⟩,?_⟩⟩
  intro C hc
  obtain ⟨D,hd,_,hm,hcost⟩ := fill_all s hs w hw G C hc
  have hl := ha D ⟨hd,hm⟩
  omega

def Ideal {p n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (q b : Nat) : Prop :=
  (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
  (∃ C, hit G C ∧ C.sum w + q ≤ b)

def Test {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (q : Nat) (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) : Prop :=
  ∀ b, Joined G s w A F b ↔ Ideal G s w q b

theorem missing_empty_iff {p n : Nat} (s : Fin p → Fin n) (C : Finset (Fin n)) :
    missing s C = ∅ ↔ ∀ i, s i ∈ C := by
  classical
  constructor
  · intro h i
    by_contra hi
    have hm := (mem_missing s C i).mpr hi
    rw [h] at hm
    exact by simpa using hm
  · intro h
    apply Finset.ext
    intro i
    constructor
    · intro hi
      exact False.elim (((mem_missing s C i).mp hi) (h i))
    · intro hi
      exact False.elim (by simpa using hi)

theorem ideal_iff {p n : Nat} {G : Finset (Fin n × Fin n)} {s : Fin p → Fin n}
    {w : Fin n → Nat} (h : Profile G s w) (q b : Nat) :
    Ideal G s w q b ↔ min h.alpha (h.tau+q) ≤ b := by
  constructor
  · rintro (⟨C,hC,hf,hb⟩ | ⟨C,hC,hb⟩)
    · have hl := h.allLower C hC ((missing_empty_iff s C).mpr hf)
      omega
    · have hl := h.lower C hC
      omega
  · intro hb
    by_cases ha : h.alpha ≤ b
    · obtain ⟨C,hC,hca,hm⟩ := h.full
      exact Or.inl ⟨C,hC,(missing_empty_iff s C).mp hm,by omega⟩
    · obtain ⟨C,hC,hct⟩ := h.best
      exact Or.inr ⟨C,hC,by omega⟩

theorem plus_joined {p n : Nat} {G : Finset (Fin n × Fin n)} {s : Fin p → Fin n}
    {w : Fin n → Nat} (h : Profile G s w) (b : Nat) :
    Joined G s w (plus p) ∅ b ↔ h.alpha ≤ b := by
  rw [joined_price_iff]
  simp only [price_plus]
  constructor
  · rintro ⟨C,hC,hb⟩
    exact (h.fill C hC).trans hb
  · intro hb
    obtain ⟨C,hC,hca,hm⟩ := h.full
    exact ⟨C,hC,by simpa only [hca,hm,Finset.card_empty,Nat.add_zero] using hb⟩

theorem plus_test_iff {p n : Nat} {G : Finset (Fin n × Fin n)} {s : Fin p → Fin n}
    {w : Fin n → Nat} (h : Profile G s w) (q : Nat) :
    Test G s w q (plus p) ∅ ↔ h.alpha ≤ h.tau+q := by
  simp only [Test,plus_joined h,ideal_iff h]
  constructor
  · intro ht
    exact (ht (h.tau+q)).mpr (Nat.min_le_right _ _)
  · intro ht b
    rw [Nat.min_eq_left ht]

theorem minus_joined {p n : Nat} {G : Finset (Fin n × Fin n)} {s : Fin p → Fin n}
    {w : Fin n → Nat} (h : Profile G s w) (q b : Nat) (hq : 0 < q) :
    Joined G s w (star (centres (q-1))) (minusEdges (q-1)) b ↔
      min (h.alpha+1) (h.tau+q) ≤ b := by
  rw [joined_price_iff]
  simp only [price_minus,Nat.sub_add_cancel hq]
  constructor
  · rintro ⟨C,hC,hb⟩
    by_cases hm : missing s C = ∅
    · have hl := h.allLower C hC hm
      simp only [if_pos hm] at hb
      omega
    · have hl := h.lower C hC
      simp only [if_neg hm] at hb
      omega
  · intro hb
    by_cases ha : h.alpha+1 ≤ b
    · obtain ⟨C,hC,hca,hm⟩ := h.full
      exact ⟨C,hC,by simpa only [hca,if_pos hm] using ha⟩
    · obtain ⟨C,hC,hct⟩ := h.best
      refine ⟨C,hC,?_⟩
      by_cases hm : missing s C = ∅ <;> simp only [hct,hm,ite_true,ite_false] <;> omega

theorem minus_test_iff {p n : Nat} {G : Finset (Fin n × Fin n)} {s : Fin p → Fin n}
    {w : Fin n → Nat} (h : Profile G s w) (q : Nat) (hq : 0 < q) :
    Test G s w q (star (centres (q-1))) (minusEdges (q-1)) ↔ h.tau+q ≤ h.alpha := by
  simp only [Test,minus_joined h q _ hq,ideal_iff h]
  constructor
  · intro ht
    have hh := (ht h.alpha).mpr (Nat.min_le_left _ _)
    omega
  · intro ht b
    rw [Nat.min_eq_right (by omega : h.tau+q ≤ h.alpha+1),Nat.min_eq_right ht]

theorem hole_joined {p n : Nat} {G : Finset (Fin n × Fin n)} {s : Fin p → Fin n}
    {w : Fin n → Nat} (h : Profile G s w) (q b : Nat) (hq : 0 < q)
    (Q : Finset (Fin p)) :
    Joined G s w (hole (q-1) Q) ∅ b ↔
      ∃ C, hit G C ∧ C.sum w +
        (if missing s C = ∅ then 0 else if missing s C ⊆ Q then q-1 else q) ≤ b := by
  rw [joined_price_iff]
  simp only [price_hole,Nat.sub_add_cancel hq]

theorem hole_test_of_ne {p n : Nat} {G : Finset (Fin n × Fin n)} {s : Fin p → Fin n}
    {w : Fin n → Nat} (h : Profile G s w) (q : Nat) (hq : 0 < q)
    (Q : Finset (Fin p)) (hQ : Q.card = q) (hne : h.alpha ≠ h.tau+q) :
    Test G s w q (hole (q-1) Q) ∅ := by
  intro b
  rw [hole_joined h q b hq,ideal_iff h]
  constructor
  · rintro ⟨C,hC,hb⟩
    by_contra hh
    have hlt : ∃ c : {C // hit G C},
        Lib1630ProbePrices.holeCost (fun c => c.val.sum w)
          (fun c => missing s c.val) Q q c < min h.alpha (h.tau+q) := by
      exact ⟨⟨C,hC⟩,by
        change C.sum w + (if missing s C = ∅ then 0 else if missing s C ⊆ Q then q-1 else q) < min h.alpha (h.tau+q)
        omega⟩
    have he := (Lib1630ProbePrices.hole_less_iff
      (fun c : {C // hit G C} => c.val.sum w) (fun c => missing s c.val)
      h.tau h.alpha q Q hq hQ (fun c => h.lower c.val c.property)
      (fun c => h.fill c.val c.property)).mp hlt
    exact hne he.1
  · intro hb
    by_cases ha : h.alpha ≤ b
    · obtain ⟨C,hC,hca,hm⟩ := h.full
      exact ⟨C,hC,by simpa only [hm,ite_true,hca,Nat.add_zero] using ha⟩
    · obtain ⟨C,hC,hct⟩ := h.best
      refine ⟨C,hC,?_⟩
      by_cases hm : missing s C = ∅
      · simp only [hm,ite_true,hct,Nat.add_zero]
        omega
      · simp only [if_neg hm,hct]
        split_ifs <;> omega

end Lib1630Profile

namespace Lib1630Profile
open Lib1630Host Lib1630Probes

theorem tau_le_alpha {p n : Nat} {G : Finset (Fin n × Fin n)}
    {s : Fin p → Fin n} {w : Fin n → Nat} (H : Profile G s w) :
    H.tau ≤ H.alpha := by
  obtain ⟨C, hC, hc, _⟩ := H.full
  have hh := H.lower C hC
  omega

theorem family_three_of_failures {p k : Nat} (q : Nat) (hq : 0 < q)
    (Q : Finset (Fin p)) (hQ : Q.card = q)
    (n : Fin k → Nat) (G : (i : Fin k) → Finset (Fin (n i) × Fin (n i)))
    (s : (i : Fin k) → Fin p → Fin (n i)) (w : (i : Fin k) → Fin (n i) → Nat)
    (H : (i : Fin k) → Profile (G i) (s i) (w i))
    (hplus : ∃ i, ¬ Test (G i) (s i) (w i) q (plus p) ∅)
    (hminus : ∃ i, ¬ Test (G i) (s i) (w i) q
      (star (centres (q-1))) (minusEdges (q-1)))
    (hhole : ∃ i, ¬ Test (G i) (s i) (w i) q (hole (q-1) Q) ∅) : 3 ≤ k := by
  apply Lib1630Counting.three_le_of_strata (fun i => (H i).alpha - (H i).tau) q
  · obtain ⟨i, hi⟩ := hminus
    have hh : ¬ (H i).tau + q ≤ (H i).alpha := by
      intro hh
      exact hi ((minus_test_iff (H i) q hq).mpr hh)
    have hl := tau_le_alpha (H i)
    exact ⟨i, by omega⟩
  · obtain ⟨i, hi⟩ := hhole
    have hh : (H i).alpha = (H i).tau + q := by
      by_contra hne
      exact hi (hole_test_of_ne (H i) q hq Q hQ hne)
    exact ⟨i, by omega⟩
  · obtain ⟨i, hi⟩ := hplus
    have hh : ¬ (H i).alpha ≤ (H i).tau + q := by
      intro hh
      exact hi ((plus_test_iff (H i) q).mpr hh)
    exact ⟨i, by omega⟩

end Lib1630Profile

namespace Lib1630Main

open Lib1630Host Lib1630Attachment Lib1630MaskBudget

def Eligible {p n : Nat} (G : Finset (Fin n × Fin n))
    (s : Fin p → Fin n) (w : Fin n → Nat) : Prop :=
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i) = 1

def Test {p n t : Nat} (q : Nat) (G : Finset (Fin n × Fin n))
    (s : Fin p → Fin n) (w : Fin n → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) : Prop :=
  ∀ b, Joined G s w A F b ↔
    (∃ C : Finset (Fin n), hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
    (∃ C : Finset (Fin n), hit G C ∧ C.sum w + q ≤ b)

def Works {p t : Nat} (q : Nat) (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) : Prop :=
  ∀ n (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
    Eligible G s w → Test q G s w A F

def Detects {p : Nat} (q : Nat) (S : Finset (Finset (Fin p))) : Prop :=
  ∀ t (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
    (∀ e ∈ F, e.1 < e.2) → (Works q A F ↔ ∀ X ∈ S, MaskTest X A F q)

end Lib1630Main

namespace Lib1630Main

open Lib1630Host Lib1630Closure Lib1630Attachment Lib1630MaskBudget
open Lib1630Probes Lib1630ClosureProfiles

theorem private_test_iff {p t : Nat} (q : Nat) (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) :
    Test q (Lib1630Mask.privateEdges X) Lib1630Mask.left (fun _ => 1) A F ↔
      MaskTest X A F q := by
  have hj (b : Nat) : Joined (Lib1630Mask.privateEdges X)
      Lib1630Mask.left (fun _ => 1) A F b ↔ MaskBudget X A F b := by
    simpa only [Joined, MaskBudget, Finset.sum_const, smul_eq_mul, mul_one]
      using Lib1630Mask.joined_mask_iff X A F b
  constructor
  · intro h b
    exact (hj b).symm.trans ((h b).trans (Lib1630Mask.ideal_budget_iff X q b))
  · intro h b
    exact (hj b).trans ((h b).trans (Lib1630Mask.ideal_budget_iff X q b).symm)

theorem works_iff_all_masks {p t : Nat} (q : Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) :
    Works q A F ↔ ∀ X : Finset (Fin p), MaskTest X A F q := by
  constructor
  · intro h X
    apply (private_test_iff q X A F).mp
    exact h (p+p) (Lib1630Mask.privateEdges X) Lib1630Mask.left (fun _ => 1)
      (Lib1630Mask.eligible X)
  · intro h n G s w he b
    exact cap_test G s he.2.1 w he.2.2 A F q
      (fun X => (mask_test_iff X A F q).mp (h X)) b

theorem mask_plus_iff {p : Nat} (q : Nat) (X : Finset (Fin p)) :
    MaskTest X (plus p) ∅ q ↔ X.card ≤ q := by
  rw [mask_test_iff]
  have hf : price (plus p) ∅ = fun T : Finset (Fin p) => T.card :=
    funext fun T => price_plus T
  rw [hf, closure_card]
  omega

theorem mask_minus_iff {p : Nat} (q : Nat) (hq : 0 < q) (X : Finset (Fin p)) :
    MaskTest X (star (centres (q-1))) (minusEdges (q-1)) q ↔ q ≤ X.card := by
  classical
  rw [mask_test_iff]
  have hf : price (star (p:=p) (centres (q-1))) (minusEdges (q-1)) = minusPrice q := by
    funext T
    simpa only [minusPrice, show q-1+1=q by omega] using price_minus (q-1) T
  rw [hf, closure_minus q hq]
  omega

theorem mask_hole_iff {p : Nat} (q : Nat) (hq : 0 < q) (Q X : Finset (Fin p))
    (hQ : Q.card = q) : MaskTest X (hole (q-1) Q) ∅ q ↔ X ≠ Q := by
  classical
  rw [mask_test_iff]
  have hf : price (hole (q-1) Q) ∅ = holePrice q Q := by
    funext T
    simpa only [holePrice, show q-1+1=q by omega] using price_hole (q-1) Q T
  rw [hf, closure_hole q hq Q X hQ]
  by_cases hX : X = Q
  · subst X
    simp only [hQ, Nat.min_self, ite_true, ne_eq, not_true_eq_false, iff_false]
    omega
  · simp [hX]

theorem not_works_plus {p q : Nat} (hqp : q < p) : ¬Works q (plus p) ∅ := by
  intro h
  have hh := (mask_plus_iff q (Finset.univ : Finset (Fin p))).mp
    ((works_iff_all_masks q (plus p) ∅).mp h Finset.univ)
  simp only [Finset.card_univ, Fintype.card_fin] at hh
  omega

theorem not_works_minus {p q : Nat} (hq : 0 < q) :
    ¬Works q (star (p:=p) (centres (q-1))) (minusEdges (q-1)) := by
  intro h
  have hh := (mask_minus_iff q hq (∅ : Finset (Fin p))).mp
    ((works_iff_all_masks q _ _).mp h ∅)
  simp only [Finset.card_empty] at hh
  omega

theorem not_works_hole {p q : Nat} (hq : 0 < q) (Q : Finset (Fin p))
    (hQ : Q.card = q) : ¬Works q (hole (q-1) Q) ∅ := by
  intro h
  exact ((mask_hole_iff q hq Q Q hQ).mp ((works_iff_all_masks q _ _).mp h Q)) rfl

theorem detects_layer {p q : Nat} (hq : 0 < q) (S : Finset (Finset (Fin p)))
    (hd : Detects q S) : ∀ Q : Finset (Fin p), Q.card = q → Q ∈ S := by
  classical
  intro Q hQ
  by_contra hQS
  apply not_works_hole hq Q hQ
  apply (hd (q-1+2) (hole (q-1) Q) ∅ (by simp)).mpr
  intro X hXS
  apply (mask_hole_iff q hq Q X hQ).mpr
  intro hX
  exact hQS (hX ▸ hXS)

theorem detects_low {p q : Nat} (hq : 0 < q) (S : Finset (Finset (Fin p)))
    (hd : Detects q S) : ∃ X ∈ S, X.card < q := by
  classical
  by_contra hn
  push_neg at hn
  apply not_works_minus (p:=p) hq
  apply (hd (q-1+2) (star (centres (q-1))) (minusEdges (q-1))
    (minusEdges_sorted (q-1))).mpr
  intro X hXS
  exact (mask_minus_iff q hq X).mpr (hn X hXS)

theorem detects_high {p q : Nat} (hqp : q < p) (S : Finset (Finset (Fin p)))
    (hd : Detects q S) : ∃ X ∈ S, q < X.card := by
  classical
  by_contra hn
  push_neg at hn
  apply not_works_plus hqp
  apply (hd p (plus p) ∅ (by simp)).mpr
  intro X hXS
  exact (mask_plus_iff q X).mpr (hn X hXS)

theorem detects_lower {p q : Nat} (hq : 0 < q) (hqp : q < p)
    (S : Finset (Finset (Fin p))) (hd : Detects q S) :
    (∀ Q : Finset (Fin p), Q.card = q → Q ∈ S) ∧ Nat.choose p q + 2 ≤ S.card := by
  have h := detects_layer hq S hd
  exact ⟨h, Lib1630Counting.layer_plus_two S q h
    (detects_low hq S hd) (detects_high hqp S hd)⟩

theorem detects_canonical {p q : Nat} (hqp : q ≤ p) :
    Detects q ((Finset.univ : Finset (Fin p)).powersetCard q ∪ {∅, Finset.univ}) := by
  classical
  intro t A F hF
  constructor
  · intro h X hXS
    exact (works_iff_all_masks q A F).mp h X
  · intro h
    apply (works_iff_all_masks q A F).mpr
    intro X
    apply (mask_test_iff X A F q).mpr
    apply layers_force_cap q hqp A F
    · exact h ∅ (by simp)
    · exact h Finset.univ (by simp)
    · intro Q hQ
      apply h Q
      apply Finset.mem_union_left
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ⟩

end Lib1630Main

namespace Lib1630Main
open Lib1630Host Lib1630Probes

theorem family_three {p q k : Nat} (hq : 0 < q) (hqp : q < p)
    (n : Fin k → Nat) (G : (i : Fin k) → Finset (Fin (n i) × Fin (n i)))
    (s : (i : Fin k) → Fin p → Fin (n i)) (w : (i : Fin k) → Fin (n i) → Nat)
    (helig : ∀ i, Eligible (G i) (s i) (w i))
    (hfamily : ∀ t (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ e ∈ F, e.1 < e.2) → (Works q A F ↔ ∀ i, Test q (G i) (s i) (w i) A F)) :
    3 ≤ k := by
  classical
  have hp : ∀ i, Nonempty (Lib1630Profile.Profile (G i) (s i) (w i)) := by
    intro i
    exact Lib1630Profile.profile_exists (G i) (s i) (helig i).2.1 (w i) (helig i).2.2
  let H : (i : Fin k) → Lib1630Profile.Profile (G i) (s i) (w i) :=
    fun i => Classical.choice (hp i)
  obtain ⟨Q, _, hQ⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin p))) (n := q) (by simpa using hqp.le)
  apply Lib1630Profile.family_three_of_failures q hq Q hQ n G s w H
  · by_contra hn
    push_neg at hn
    apply not_works_plus hqp
    apply (hfamily p (plus p) ∅ (by simp)).mpr
    intro i
    exact hn i
  · by_contra hn
    push_neg at hn
    apply not_works_minus (p := p) hq
    apply (hfamily (q-1+2) (star (centres (q-1))) (minusEdges (q-1))
      (minusEdges_sorted (q-1))).mpr
    intro i
    exact hn i
  · by_contra hn
    push_neg at hn
    apply not_works_hole hq Q hQ
    apply (hfamily (q-1+2) (hole (q-1) Q) ∅ (by simp)).mpr
    intro i
    exact hn i

end Lib1630Main

namespace Lib1630Main

theorem conclusion (p q : Nat) (hq : 0 < q) (hqp : q < p) :
    (∀ (k : Nat) (n : Fin k → Nat)
      (G : (i : Fin k) → Finset (Fin (n i) × Fin (n i)))
      (s : (i : Fin k) → Fin p → Fin (n i)) (w : (i : Fin k) → Fin (n i) → Nat),
      (∀ i, Eligible (G i) (s i) (w i)) →
      (∀ t (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
        (∀ e ∈ F, e.1 < e.2) → (Works q A F ↔ ∀ i, Test q (G i) (s i) (w i) A F)) →
      3 ≤ k) ∧
    (∀ S : Finset (Finset (Fin p)), Detects q S →
      (∀ X : Finset (Fin p), X.card = q → X ∈ S) ∧ Nat.choose p q + 2 ≤ S.card) ∧
    Detects q ((Finset.univ : Finset (Fin p)).powersetCard q ∪ {∅, Finset.univ}) := by
  refine ⟨?_, ?_, detects_canonical hqp.le⟩
  · intro k n G s w he hf
    exact family_three hq hqp n G s w he hf
  · intro S hS
    exact detects_lower hq hqp S hS

end Lib1630Main

end PEqualNP.Outside.L_lib_1630_aux

open PEqualNP.Outside.L_lib_1630_aux
theorem PEqualNP.Outside.L_lib_1630 :
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  let hit := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
    ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  ∀ (p q : Nat), 0 < q →
  let joined := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
      (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
    ∃ C I, hit G C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w+I.card ≤ b
  let test := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
      (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) =>
    ∀ b : Nat, joined G s w A F b ↔
      (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
      (∃ C, hit G C ∧ C.sum w+q ≤ b)
  let eligible := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
      (w : Fin n → Nat) (a : Fin p → Nat) =>
    (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i)=a i
  let works := fun {t : Nat} (a : Fin p → Nat) (A : Finset (Fin p × Fin t))
      (F : Finset (Fin t × Fin t)) =>
    ∀ n (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
      eligible G s w a → test G s w A F
  let maskTest := fun {t : Nat} (a : Fin p → Nat) (X : Finset (Fin p))
      (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) =>
    ∀ b : Nat, (∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧
      (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧ (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧
      C.sum a + L.sum a + I.card ≤ b) ↔
      (Finset.univ \ X).sum a + min q (X.sum a) ≤ b
  q < p →
  let a := fun _ : Fin p => 1
  let detects := fun (S : Finset (Finset (Fin p))) =>
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ e ∈ F, e.1 < e.2) →
      (works a A F ↔ ∀ X ∈ S, maskTest a X A F)
  (∀ (k : Nat) (n : Fin k → Nat)
      (G : (j : Fin k) → Finset (Fin (n j) × Fin (n j)))
      (s : (j : Fin k) → Fin p → Fin (n j)) (w : (j : Fin k) → Fin (n j) → Nat),
      (∀ j, eligible (G j) (s j) (w j) a) →
      (∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
        (∀ e ∈ F, e.1 < e.2) →
        (works a A F ↔ ∀ j, test (G j) (s j) (w j) A F)) → 3 ≤ k) ∧
  (∀ S, detects S → (∀ X : Finset (Fin p), X.card=q → X ∈ S) ∧
      Nat.choose p q + 2 ≤ S.card) ∧
  detects ((Finset.univ : Finset (Fin p)).powersetCard q ∪ {∅, Finset.univ})
:= by
  classical
  dsimp only
  intro p q hq hqp
  have hall := Lib1630Main.conclusion p q hq hqp
  unfold Lib1630Main.Detects Lib1630Main.Works Lib1630Main.Test
    Lib1630Main.Eligible at hall
  unfold Lib1630MaskBudget.MaskTest Lib1630MaskBudget.MaskBudget
    Lib1630Attachment.Joined Lib1630Host.hit at hall
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hall ⊢
  convert hall using 1 <;> congr! 32
