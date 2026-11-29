import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61149

open Finset
open scoped BigOperators
open Classical

noncomputable section

abbrev Port (n : Nat) := Fin 3 × Fin n
abbrev Triple := Fin 3 → Nat

def flip {α : Type*} [DecidableEq α] (x d : Finset α) : Finset α :=
  (x \ d) ∪ (d \ x)

def balanced {n : Nat} (x : Finset (Port n)) : Prop :=
  ∀ i : Fin 3, (x.filter (fun p => p.1 = i)).card = (x.filter (fun p => p.1 = 0)).card

def shape {n : Nat} (F : Finset (Finset (Port n))) : Prop :=
  (∀ d ∈ F, d.Nonempty) ∧ ∀ d ∈ F, ∀ f ∈ F, d ≠ f → Disjoint d f

def bucket (B : Finset Triple) (i : Fin 3) (j : Nat) : Finset Triple :=
  B.filter (fun t => t i = j)

def legal (n q : Nat) (B : Finset Triple) : Prop :=
  (∀ t ∈ B, ∀ i, t i < n+q) ∧ ∀ (i : Fin 3) (j : Nat),
    (bucket B i j).card ≤ if j < n then 1 else 2

def covers {n : Nat} (q : Nat) (W : Finset Triple) (x : Finset (Port n)) : Prop :=
  ∀ (i : Fin 3) (j : Nat), (bucket W i j).card =
    if (∃ v : Fin n, (i,v) ∈ x ∧ v.val = j) ∨ (n ≤ j ∧ j < n+q) then 1 else 0

def count {n : Nat} (q : Nat) (B : Finset Triple) (x : Finset (Port n)) : Nat :=
  (B.powerset.filter (fun W => covers q W x)).card

def portsOf {n : Nat} (W : Finset Triple) : Finset (Port n) :=
  univ.filter (fun p => (bucket W p.1 p.2.val).Nonempty)

def privateCover (n q : Nat) (W : Finset Triple) : Prop :=
  ∀ (i : Fin 3) (j : Nat), n ≤ j → j < n+q → (bucket W i j).card = 1

@[simp] lemma mem_bucket {B : Finset Triple} {i : Fin 3} {j : Nat} {t : Triple} :
    t ∈ bucket B i j ↔ t ∈ B ∧ t i = j := mem_filter

@[simp] lemma mem_public {n : Nat} {W : Finset Triple} {p : Port n} :
    p ∈ portsOf W ↔ ∃ t ∈ W, t p.1 = p.2.val := by
  simp [portsOf, Finset.Nonempty]

lemma bucket_subset {W B : Finset Triple} (h : W ⊆ B) (i : Fin 3) (j : Nat) :
    bucket W i j ⊆ bucket B i j := by
  intro t ht
  exact mem_bucket.mpr ⟨h (mem_bucket.mp ht).1, (mem_bucket.mp ht).2⟩

lemma port_card_condition {n : Nat} (x : Finset (Port n)) {i : Fin 3} {j : Nat}
    (hj : j < n) :
    (∃ v : Fin n, (i,v) ∈ x ∧ v.val = j) ↔ (i, ⟨j,hj⟩) ∈ x := by
  constructor
  · rintro ⟨v,hv,he⟩
    rwa [show v = ⟨j,hj⟩ from Fin.ext he] at hv
  · exact fun h => ⟨⟨j,hj⟩, h, rfl⟩

lemma covers_iff {n q : Nat} {B W : Finset Triple} {x : Finset (Port n)}
    (hB : legal n q B) (hW : W ⊆ B) :
    covers q W x ↔ privateCover n q W ∧ portsOf W = x := by
  have pub_card (i : Fin 3) (j : Nat) (hj : j < n) :
      (bucket W i j).card = if (i, (⟨j,hj⟩ : Fin n)) ∈ portsOf W then 1 else 0 := by
    have hle := (card_le_card (bucket_subset hW i j)).trans (hB.2 i j)
    rw [if_pos hj] at hle
    by_cases hm : (i, (⟨j,hj⟩ : Fin n)) ∈ portsOf W
    · rw [if_pos hm]
      obtain ⟨t,ht,he⟩ := mem_public.mp hm
      have hp := (card_pos.mpr ⟨t,mem_bucket.mpr ⟨ht,he⟩⟩ : 0 < (bucket W i j).card)
      omega
    · rw [if_neg hm, card_eq_zero]
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨t,ht⟩
      exact hm (mem_public.mpr ⟨t,(mem_bucket.mp ht).1,(mem_bucket.mp ht).2⟩)
  have pub (i : Fin 3) (j : Nat) (hj : j < n) :
      ((∃ v : Fin n, (i,v) ∈ x ∧ v.val = j) ∨ (n ≤ j ∧ j < n+q)) =
        ((i, (⟨j,hj⟩ : Fin n)) ∈ x) := by
    rw [port_card_condition x hj]
    simp [Nat.not_le.mpr hj]
  have not_pub (i : Fin 3) (j : Nat) (hj : n ≤ j) :
      ¬ ∃ v : Fin n, (i,v) ∈ x ∧ v.val = j := by
    rintro ⟨v,_,he⟩
    have hv := v.isLt
    omega
  constructor
  · intro H
    refine ⟨?_,?_⟩
    · intro i j hj hq
      simpa [hj,hq] using H i j
    · ext ⟨i,v⟩
      have h := H i v.val
      simp only [pub i _ v.isLt, pub_card i _ v.isLt] at h
      by_cases h₁ : (i,v) ∈ portsOf W <;> by_cases h₂ : (i,v) ∈ x <;>
        simp_all
  · rintro ⟨H,rfl⟩ i j
    by_cases hj : j < n
    · simpa only [pub i j hj] using pub_card i j hj
    · have hlow := Nat.le_of_not_gt hj
      simp only [not_pub i j hlow, false_or, hlow, true_and]
      by_cases hq : j < n+q
      · exact (H i j hlow hq).trans (if_pos hq).symm
      · rw [if_neg hq, card_eq_zero]
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨t,ht⟩
        obtain ⟨ht,he⟩ := mem_bucket.mp ht
        exact hq (he ▸ hB.1 t (hW ht) i)

lemma exists_of_count_pos {n q : Nat} {B : Finset Triple} {x : Finset (Port n)}
    (h : 0 < count q B x) : ∃ W ⊆ B, covers q W x := by
  obtain ⟨W,hW⟩ := card_pos.mp h
  simpa only [count, mem_filter, mem_powerset] using
    (show ∃ W, W ∈ B.powerset.filter (fun W => covers q W x) from ⟨W,hW⟩)

lemma private_card {n q : Nat} {B W : Finset Triple} {x : Finset (Port n)}
    (hB : legal n q B) (hW : W ⊆ B) (hcov : covers q W x) (i : Fin 3) :
    W.card = (x.filter (fun p => p.1 = i)).card + q := by
  let U : Finset Nat := (x.filter (fun p => p.1 = i)).image (fun p => p.2.val)
  let L := (Finset.range q).image (fun j => n+j)
  have hU (j : Nat) : j ∈ U ↔ ∃ v : Fin n, (i,v) ∈ x ∧ v.val = j := by
    simp only [U,mem_image,mem_filter]
    constructor
    · rintro ⟨⟨a,v⟩,⟨hx,rfl⟩,he⟩
      exact ⟨v,hx,he⟩
    · rintro ⟨v,hx,he⟩
      exact ⟨(i,v),⟨hx,rfl⟩,he⟩
  have hL (j : Nat) : j ∈ L ↔ n ≤ j ∧ j < n+q := by
    simp only [L,mem_image,mem_range]
    constructor
    · rintro ⟨l,hl,rfl⟩
      omega
    · intro hj
      exact ⟨j-n,by omega,by omega⟩
  have hdis : Disjoint U L := by
    refine disjoint_left.mpr (fun j hu hl => ?_)
    obtain ⟨v,_,he⟩ := (hU j).mp hu
    have hlt := v.isLt
    have hle := ((hL j).mp hl).1
    omega
  have hUcard : U.card = (x.filter (fun p => p.1 = i)).card := by
    apply Finset.card_image_of_injOn
    rintro ⟨a,v⟩ ha ⟨b,w⟩ hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    cases ha'
    cases hb'
    rw [show v = w from Fin.ext he]
  have hLcard : L.card = q := by
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h),card_range]
  have sat (j : Nat) : (bucket W i j).card = if j ∈ U ∪ L then 1 else 0 := by
    simpa only [mem_union,hU,hL] using hcov i j
  have hmain : W.card = (U ∪ L).card := by
    refine Finset.card_bij (fun t _ => t i) ?_ ?_ ?_
    · intro t ht
      by_contra hn
      have h := sat (t i)
      rw [if_neg hn,card_eq_zero] at h
      have hh : t ∈ bucket W i (t i) := mem_bucket.mpr ⟨ht,rfl⟩
      simpa [h] using hh
    · intro a ha b hb he
      by_contra hn
      have hab : {a,b} ⊆ bucket W i (a i) := by
        intro t ht
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact mem_bucket.mpr ⟨ha,rfl⟩
        · exact mem_bucket.mpr ⟨hb,he.symm⟩
      have htwo := card_le_card hab
      have hs := sat (a i)
      have hc : ({a,b} : Finset Triple).card = 2 := by simp [hn]
      rw [hc] at htwo
      split at hs <;> omega
    · intro j hj
      have hf : (bucket W i j).Nonempty := by
        apply card_pos.mp
        rw [sat,if_pos hj]
        decide
      obtain ⟨t,ht⟩ := hf
      exact ⟨t,(mem_bucket.mp ht).1,(mem_bucket.mp ht).2⟩
  rw [hmain,card_union_of_disjoint hdis,hUcard,hLcard]

lemma balanced_of_covers {n q : Nat} {B W : Finset Triple} {x : Finset (Port n)}
    (hB : legal n q B) (hW : W ⊆ B) (h : covers q W x) : balanced x := by
  intro i
  have h₁ := private_card hB hW h i
  have h₀ := private_card hB hW h 0
  omega

end

end PEqualNP.Outside.L_meta_61149

namespace PEqualNP.Outside.L_meta_61149

open Finset
open Classical

noncomputable section

section Components

variable {n q : Nat} {B : Finset Triple}

def adjacent (n q : Nat) (B : Finset Triple) (a b : Triple) : Prop :=
  a ∈ B ∧ b ∈ B ∧ a ≠ b ∧ ∃ i : Fin 3, n ≤ a i ∧ a i < n+q ∧ a i = b i

def pinned (n q : Nat) (B : Finset Triple) (a : Triple) : Prop :=
  ∃ i : Fin 3, n ≤ a i ∧ a i < n+q ∧ bucket B i (a i) = {a}

abbrev connected (n q : Nat) (B : Finset Triple) :=
  Relation.EqvGen (adjacent n q B)

def component (n q : Nat) (B : Finset Triple) (a : Triple) : Finset Triple :=
  B.filter (connected n q B a)

def components (n q : Nat) (B : Finset Triple) : Finset (Finset Triple) :=
  B.image (component n q B)

def freeComponents (n q : Nat) (B : Finset Triple) : Finset (Finset Triple) :=
  (components n q B).filter (fun K => ∀ a ∈ K, ¬ pinned n q B a)

lemma component_subset (a : Triple) : component n q B a ⊆ B := filter_subset _ _

lemma self_component {a : Triple} (ha : a ∈ B) : a ∈ component n q B a :=
  mem_filter.mpr ⟨ha, .refl a⟩

lemma component_eq {a b : Triple} (hab : connected n q B a b) :
    component n q B a = component n q B b := by
  ext t
  simp only [component, mem_filter]
  exact and_congr_right fun _ => ⟨fun h => .trans b a t (.symm a b hab) h, fun h => .trans a b t hab h⟩

lemma component_mem {a : Triple} (ha : a ∈ B) :
    component n q B a ∈ components n q B := mem_image.mpr ⟨a,ha,rfl⟩

lemma component_rep {K : Finset Triple} (hK : K ∈ components n q B) :
    ∃ a ∈ B, component n q B a = K := mem_image.mp hK

lemma component_member {K : Finset Triple} {a : Triple}
    (hK : K ∈ components n q B) (ha : a ∈ K) :
    a ∈ B ∧ component n q B a = K := by
  obtain ⟨b,_,rfl⟩ := component_rep hK
  exact ⟨(mem_filter.mp ha).1, component_eq (mem_filter.mp ha).2.symm⟩

lemma components_disjoint {K L : Finset Triple} (hK : K ∈ components n q B)
    (hL : L ∈ components n q B) (hne : K ≠ L) : Disjoint K L := by
  rw [disjoint_left]
  intro a ha hb
  exact hne ((component_member hK ha).2.symm.trans (component_member hL hb).2)

lemma component_nonempty {K : Finset Triple} (hK : K ∈ components n q B) :
    K.Nonempty := by
  obtain ⟨a,ha,rfl⟩ := component_rep hK
  exact ⟨a,self_component ha⟩

lemma in_free {K : Finset Triple} :
    K ∈ freeComponents n q B ↔ K ∈ components n q B ∧ ∀ a ∈ K, ¬ pinned n q B a :=
  mem_filter

lemma bucket_pair {a b : Triple} {i : Fin 3} {j : Nat}
    (hB : legal n q B) (hn : n ≤ j) (ha : a ∈ bucket B i j) (hb : b ∈ bucket B i j)
    (hne : a ≠ b) : bucket B i j = {a,b} := by
  have hh : ({a,b} : Finset Triple) ⊆ bucket B i j := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hc := hB.2 i j
  rw [if_neg (Nat.not_lt.mpr hn)] at hc
  exact (eq_of_subset_of_card_le hh (by simpa [hne] using hc)).symm

lemma bucket_as_filter {Z : Finset Triple} (hZ : Z ⊆ B) (i : Fin 3) (j : Nat) :
    bucket Z i j = (bucket B i j).filter (· ∈ Z) := by
  ext a
  simp only [mem_bucket,mem_filter]
  constructor
  · rintro ⟨ha,he⟩
    exact ⟨⟨hZ ha,he⟩,ha⟩
  · rintro ⟨⟨_,he⟩,ha⟩
    exact ⟨ha,he⟩

lemma card_filter_pair {a b : Triple} (hne : a ≠ b) (Z : Finset Triple) :
    (({a,b} : Finset Triple).filter (· ∈ Z)).card = 1 ↔ (a ∈ Z ↔ b ∉ Z) := by
  by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z <;>
    simp [Finset.filter_insert, Finset.filter_singleton, ha,hb,hne]

lemma privateCover_factors {W Z : Finset Triple}
    (hB : legal n q B) (hW : W ⊆ B) (hcov : privateCover n q W) (hZ : Z ⊆ B) :
    privateCover n q Z ↔
      (∀ a ∈ B, pinned n q B a → a ∈ Z) ∧
      (∀ {a b}, adjacent n q B a b → (a ∈ Z ↔ b ∉ Z)) := by
  constructor
  · intro hz
    refine ⟨?_,?_⟩
    · rintro a ha ⟨i,hlo,hhi,hs⟩
      have h := hz i (a i) hlo hhi
      rw [bucket_as_filter hZ, hs] at h
      by_contra hno
      simp [Finset.filter_singleton,hno] at h
    · rintro a b ⟨ha,hb,hne,i,hlo,hhi,he⟩
      have hs := bucket_pair hB hlo (mem_bucket.mpr ⟨ha,rfl⟩)
        (mem_bucket.mpr ⟨hb,he.symm⟩) hne
      have h := hz i (a i) hlo hhi
      rw [bucket_as_filter hZ,hs] at h
      exact (card_filter_pair hne Z).mp h
  · rintro ⟨hpin,hadj⟩ i j hlo hhi
    have hw := (hcov i j hlo hhi)
    have hn := (card_le_card (bucket_subset hW i j))
    have hc := hB.2 i j
    rw [if_neg (Nat.not_lt.mpr hlo)] at hc
    have hs : (bucket B i j).card = 1 ∨ (bucket B i j).card = 2 := by omega
    rw [bucket_as_filter hZ]
    rcases hs with h | h
    · obtain ⟨a,ha⟩ := card_eq_one.mp h
      have hm : a ∈ bucket B i j := by simp [ha]
      obtain ⟨haB,he⟩ := mem_bucket.mp hm
      have hpa : pinned n q B a := ⟨i,he.symm ▸ hlo,he.symm ▸ hhi,he.symm ▸ ha⟩
      simp [ha,Finset.filter_singleton,hpin a haB hpa]
    · obtain ⟨a,b,hne,hab⟩ := card_eq_two.mp h
      have ha : a ∈ bucket B i j := by simp [hab]
      have hb : b ∈ bucket B i j := by simp [hab]
      obtain ⟨haB,hea⟩ := mem_bucket.mp ha
      obtain ⟨hbB,heb⟩ := mem_bucket.mp hb
      have hed : adjacent n q B a b :=
        ⟨haB,hbB,hne,i,hea.symm ▸ hlo,hea.symm ▸ hhi,hea.trans heb.symm⟩
      rw [hab]
      exact (card_filter_pair hne Z).mpr (hadj hed)

lemma mem_flip {α : Type*} [DecidableEq α] {W S : Finset α} {a : α} :
    a ∈ flip W S ↔ (a ∈ W ∧ a ∉ S) ∨ (a ∈ S ∧ a ∉ W) := by
  simp [flip]

lemma flip_involution {α : Type*} [DecidableEq α] (W S : Finset α) :
    flip W (flip W S) = S := by
  ext a
  simp only [mem_flip]
  tauto

lemma flip_commute {α : Type*} [DecidableEq α] (W S : Finset α) :
    flip W S = flip S W := by
  ext a
  simp only [mem_flip]
  tauto

lemma flip_subset {α : Type*} [DecidableEq α] {U V X : Finset α} (hU : U ⊆ X) (hV : V ⊆ X) :
    flip U V ⊆ X := by
  intro a ha
  obtain h | h := mem_flip.mp ha
  · exact hU h.1
  · exact hV h.1

lemma union_components_subset {J : Finset (Finset Triple)} (hJ : J ⊆ freeComponents n q B) :
    J.biUnion id ⊆ B := by
  intro a ha
  obtain ⟨K,hK,haK⟩ := mem_biUnion.mp ha
  exact (component_member (in_free.mp (hJ hK)).1 haK).1

lemma in_union_components {J : Finset (Finset Triple)} (hJ : J ⊆ freeComponents n q B)
    {a : Triple} (ha : a ∈ B) :
    a ∈ J.biUnion id ↔ component n q B a ∈ J := by
  constructor
  · intro hm
    obtain ⟨K,hK,haK⟩ := mem_biUnion.mp hm
    rwa [(component_member (in_free.mp (hJ hK)).1 haK).2]
  · intro hm
    exact mem_biUnion.mpr ⟨component n q B a,hm,self_component ha⟩

lemma toggled_covers {W : Finset Triple} {J : Finset (Finset Triple)}
    (hb : legal n q B) (hw : W ⊆ B) (hp : privateCover n q W)
    (hJ : J ⊆ freeComponents n q B) :
    privateCover n q (flip W (J.biUnion id)) := by
  have hsub := flip_subset hw (union_components_subset hJ)
  have hwf := (privateCover_factors hb hw hp hw).mp hp
  apply (privateCover_factors hb hw hp hsub).mpr
  refine ⟨?_,?_⟩
  · intro a ha hpin
    have hn : a ∉ J.biUnion id := by
      intro hm
      have hc := hJ ((in_union_components hJ ha).mp hm)
      exact (in_free.mp hc).2 a (self_component ha) hpin
    exact mem_flip.mpr (Or.inl ⟨hwf.1 a ha hpin,hn⟩)
  · intro a b he
    have hs : a ∈ J.biUnion id ↔ b ∈ J.biUnion id := by
      rw [in_union_components hJ he.1, in_union_components hJ he.2.1,component_eq (.rel _ _ he)]
    have hc := hwf.2 he
    simp only [mem_flip]
    tauto

lemma eqv_membership {S : Finset Triple}
    (h : ∀ {a b}, adjacent n q B a b → (a ∈ S ↔ b ∈ S)) {a b : Triple}
    (hab : connected n q B a b) : a ∈ S ↔ b ∈ S := by
  induction hab with
  | rel _ _ he => exact h he
  | refl a => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

lemma represented {W Z : Finset Triple}
    (hb : legal n q B) (hw : W ⊆ B) (hp : privateCover n q W)
    (hz : Z ⊆ B) (hpc : privateCover n q Z) :
    ∃ J ⊆ freeComponents n q B, Z = flip W (J.biUnion id) := by
  let S := flip W Z
  have hS : S ⊆ B := flip_subset hw hz
  have hwf := (privateCover_factors hb hw hp hw).mp hp
  have hzf := (privateCover_factors hb hw hp hz).mp hpc
  have hadj {a b} (he : adjacent n q B a b) : a ∈ S ↔ b ∈ S := by
    have hWa := hwf.2 he
    have hZa := hzf.2 he
    simp only [S,mem_flip]
    tauto
  let J := (freeComponents n q B).filter (fun C => ∃ a ∈ C, a ∈ S)
  refine ⟨J,filter_subset _ _,?_⟩
  suffices h : S = J.biUnion id by
    rw [← h]
    exact (flip_involution W Z).symm
  ext a
  constructor
  · intro ha
    have hab := hS ha
    have hcomp := component_mem (n:=n) (q:=q) hab
    have hn : ∀ b ∈ component n q B a, ¬ pinned n q B b := by
      intro b hb hpin
      have hbS := (eqv_membership (fun he => hadj he) (mem_filter.mp hb).2).mp ha
      have hbB := hS hbS
      have hWB := hwf.1 b hbB hpin
      have hZB := hzf.1 b hbB hpin
      simp [S,mem_flip,hWB,hZB] at hbS
    have hJ : component n q B a ∈ J :=
      mem_filter.mpr ⟨in_free.mpr ⟨hcomp,hn⟩,a,self_component hab,ha⟩
    exact mem_biUnion.mpr ⟨component n q B a,hJ,self_component hab⟩
  · intro ha
    obtain ⟨K,hK,ha⟩ := mem_biUnion.mp ha
    obtain ⟨hKf,b,hb,hbS⟩ := mem_filter.mp hK
    have hc := (in_free.mp hKf).1
    have haeq := (component_member hc ha).2
    rw [← haeq] at hb
    exact (eqv_membership (fun he => hadj he) (mem_filter.mp hb).2).mpr hbS

lemma toggles_injective {J K : Finset (Finset Triple)} (hJ : J ⊆ freeComponents n q B)
    (hK : K ⊆ freeComponents n q B) :
    J.biUnion id = K.biUnion id → J = K := by
  intro he
  ext S
  by_cases hS : S ∈ freeComponents n q B
  · obtain ⟨a,ha,hEq⟩ := component_rep (in_free.mp hS).1
    rw [← hEq, ← in_union_components hJ ha, ← in_union_components hK ha,he]
  · exact iff_of_false (fun h => hS (hJ h)) (fun h => hS (hK h))

end Components

end

end PEqualNP.Outside.L_meta_61149

namespace PEqualNP.Outside.L_meta_61149

open Finset
open scoped BigOperators
open Classical

noncomputable section

variable {n q : Nat} {B : Finset Triple}

def visible (n : Nat) (J : Finset (Finset Triple)) : Finset (Finset Triple) :=
  J.filter (fun K => (portsOf (n:=n) K).Nonempty)

def hidden (n : Nat) (J : Finset (Finset Triple)) : Finset (Finset Triple) :=
  J.filter (fun K => ¬ (portsOf (n:=n) K).Nonempty)

def menu (n : Nat) (J : Finset (Finset Triple)) : Finset (Finset (Port n)) :=
  (visible n J).image portsOf

lemma public_unique (hB : legal n q B) {p : Port n} {a b : Triple}
    (ha : a ∈ B) (hb : b ∈ B) (hea : a p.1 = p.2.val) (heb : b p.1 = p.2.val) :
    a = b := by
  by_contra hne
  have hsub : ({a,b} : Finset Triple) ⊆ bucket B p.1 p.2.val := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_bucket.mpr ⟨ha,hea⟩
    · exact mem_bucket.mpr ⟨hb,heb⟩
  have hpair := card_le_card hsub
  have hle := hB.2 p.1 p.2.val
  rw [if_pos p.2.isLt] at hle
  simp [hne] at hpair
  omega

lemma ports_disjoint (hB : legal n q B) {C D : Finset Triple} (hC : C ⊆ B) (hD : D ⊆ B)
    (hcd : Disjoint C D) : Disjoint (portsOf (n:=n) C) (portsOf (n:=n) D) := by
  rw [disjoint_left] at hcd ⊢
  intro p h₁ h₂
  obtain ⟨a,ha,hea⟩ := mem_public.mp h₁
  obtain ⟨b,hb,heb⟩ := mem_public.mp h₂
  have he := public_unique hB (hC ha) (hD hb) hea heb
  exact hcd ha (he ▸ hb)

lemma ports_flip {W S : Finset Triple} (hB : legal n q B) (hW : W ⊆ B)
    (hS : S ⊆ B) : portsOf (n:=n) (flip W S) = flip (portsOf W) (portsOf S) := by
  ext p
  constructor
  · intro hp
    obtain ⟨a,ha,he⟩ := mem_public.mp hp
    apply mem_flip.mpr
    rcases mem_flip.mp ha with h | h
    · refine Or.inl ⟨mem_public.mpr ⟨a,h.1,he⟩,?_⟩
      intro hn
      obtain ⟨b,hb,hbe⟩ := mem_public.mp hn
      exact h.2 ((public_unique hB (hW h.1) (hS hb) he hbe).symm ▸ hb)
    · refine Or.inr ⟨mem_public.mpr ⟨a,h.1,he⟩,?_⟩
      intro hn
      obtain ⟨b,hb,hbe⟩ := mem_public.mp hn
      exact h.2 ((public_unique hB (hS h.1) (hW hb) he hbe).symm ▸ hb)
  · intro hp
    rcases mem_flip.mp hp with h | h
    · obtain ⟨a,ha,he⟩ := mem_public.mp h.1
      exact mem_public.mpr ⟨a,mem_flip.mpr (Or.inl ⟨ha,fun hn => h.2 (mem_public.mpr ⟨a,hn,he⟩)⟩),he⟩
    · obtain ⟨a,ha,he⟩ := mem_public.mp h.1
      exact mem_public.mpr ⟨a,mem_flip.mpr (Or.inr ⟨ha,fun hn => h.2 (mem_public.mpr ⟨a,hn,he⟩)⟩),he⟩

lemma ports_union (J : Finset (Finset Triple)) :
    portsOf (n:=n) (J.biUnion id) = (menu n J).biUnion id := by
  ext p
  constructor
  · intro hp
    obtain ⟨a,ha,he⟩ := mem_public.mp hp
    obtain ⟨K,hK,haK⟩ := mem_biUnion.mp ha
    have hport : p ∈ portsOf K := mem_public.mpr ⟨a,haK,he⟩
    exact mem_biUnion.mpr ⟨portsOf K,mem_image.mpr ⟨K,mem_filter.mpr ⟨hK,⟨p,hport⟩⟩,rfl⟩,hport⟩
  · intro hp
    obtain ⟨D,hD,hpD⟩ := mem_biUnion.mp hp
    obtain ⟨K,hK,rfl⟩ := mem_image.mp hD
    obtain ⟨a,ha,he⟩ := mem_public.mp hpD
    exact mem_public.mpr ⟨a,mem_biUnion.mpr ⟨K,(mem_filter.mp hK).1,ha⟩,he⟩

lemma menu_mono {J L : Finset (Finset Triple)} (h : J ⊆ L) :
    menu n J ⊆ menu n L := by
  intro d hd
  obtain ⟨K,hK,rfl⟩ := mem_image.mp hd
  obtain ⟨hK,hne⟩ := mem_filter.mp hK
  exact mem_image.mpr ⟨K,mem_filter.mpr ⟨h hK,hne⟩,rfl⟩

lemma component_ports_disjoint (hB : legal n q B)
    {K L : Finset Triple} (hK : K ∈ freeComponents n q B) (hL : L ∈ freeComponents n q B)
    (hne : K ≠ L) : Disjoint (portsOf (n:=n) K) (portsOf (n:=n) L) := by
  have hk := (in_free.mp hK).1
  have hl := (in_free.mp hL).1
  exact ports_disjoint hB (fun _ ha => (component_member hk ha).1)
    (fun _ ha => (component_member hl ha).1) (components_disjoint hk hl hne)

lemma menu_shape (hB : legal n q B) : shape (menu n (freeComponents n q B)) := by
  constructor
  · intro d hd
    obtain ⟨K,hK,rfl⟩ := mem_image.mp hd
    exact (mem_filter.mp hK).2
  · intro d hd f hf hne
    obtain ⟨K,hK,rfl⟩ := mem_image.mp hd
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hf
    exact component_ports_disjoint hB (mem_filter.mp hK).1 (mem_filter.mp hL).1
      (fun he => hne (congrArg portsOf he))

lemma ports_inj_on_visible (hB : legal n q B) :
    Set.InjOn (portsOf (n:=n)) (visible n (freeComponents n q B)) := by
  intro K hK L hL he
  by_contra hn
  obtain ⟨hK,hne⟩ := mem_filter.mp hK
  have hd := component_ports_disjoint hB hK (mem_filter.mp hL).1 hn
  rw [← he] at hd
  obtain ⟨p,hp⟩ := hne
  exact (disjoint_left.mp hd) hp hp

lemma nonempty_subfamily_union_inj {F J L : Finset (Finset (Port n))} (hf : shape F)
    (hJ : J ⊆ F) (hL : L ⊆ F) (he : J.biUnion id = L.biUnion id) : J = L := by
  have sub {A C : Finset (Finset (Port n))} (hA : A ⊆ F) (hC : C ⊆ F)
      (hAC : A.biUnion id = C.biUnion id) : A ⊆ C := by
    intro d hd
    obtain ⟨p,hp⟩ := hf.1 d (hA hd)
    have hm : p ∈ A.biUnion id := mem_biUnion.mpr ⟨d,hd,hp⟩
    rw [hAC] at hm
    obtain ⟨e,he,hep⟩ := mem_biUnion.mp hm
    have heq : d = e := by
      by_contra hne
      exact (disjoint_left.mp (hf.2 d (hA hd) e (hC he) hne)) hp hep
    simpa [heq] using he
  exact Subset.antisymm (sub hJ hL he) (sub hL hJ he.symm)

lemma visible_lift (hB : legal n q B) {J : Finset (Finset (Port n))}
    (hJ : J ⊆ menu n (freeComponents n q B)) :
    ∃ V ⊆ visible n (freeComponents n q B), menu n V = J := by
  refine ⟨(visible n (freeComponents n q B)).filter (fun K => portsOf K ∈ J),filter_subset _ _,?_⟩
  ext d
  constructor
  · rintro hd
    obtain ⟨K,hK,rfl⟩ := mem_image.mp hd
    exact (mem_filter.mp (mem_filter.mp hK).1).2
  · intro hd
    obtain ⟨K,hK,rfl⟩ := mem_image.mp (hJ hd)
    exact mem_image.mpr ⟨K,mem_filter.mpr ⟨mem_filter.mpr ⟨hK,hd⟩,(mem_filter.mp hK).2⟩,rfl⟩

lemma visible_from_menu (hB : legal n q B)
    {J V : Finset (Finset Triple)} (hJ : J ⊆ freeComponents n q B)
    (hV : V ⊆ visible n (freeComponents n q B)) (hm : menu n J = menu n V) :
    visible n J = V := by
  ext K
  constructor
  · intro hK
    have hi : portsOf K ∈ menu n J := mem_image.mpr ⟨K,hK,rfl⟩
    rw [hm] at hi
    obtain ⟨L,hL,he⟩ := mem_image.mp hi
    have hx := ports_inj_on_visible hB (mem_filter.mpr ⟨hJ (mem_filter.mp hK).1,(mem_filter.mp hK).2⟩)
      (hV (mem_filter.mp hL).1) he.symm
    exact hx.symm ▸ (mem_filter.mp hL).1
  · intro hK
    have hi : portsOf K ∈ menu n V := mem_image.mpr ⟨K,mem_filter.mpr ⟨hK,(mem_filter.mp (hV hK)).2⟩,rfl⟩
    rw [← hm] at hi
    obtain ⟨L,hL,he⟩ := mem_image.mp hi
    have hx := ports_inj_on_visible hB (mem_filter.mpr ⟨hJ (mem_filter.mp hL).1,(mem_filter.mp hL).2⟩)
      (hV hK) he
    exact hx ▸ hL

lemma visible_hidden_union (J : Finset (Finset Triple)) :
    visible n J ∪ hidden n J = J := by
  ext K
  simp only [mem_union,visible,hidden,mem_filter]
  tauto

lemma visible_union_hidden {V H : Finset (Finset Triple)}
    (hV : V ⊆ visible n (freeComponents n q B)) (hH : H ⊆ hidden n (freeComponents n q B)) :
    visible n (V ∪ H) = V := by
  ext K
  simp only [visible,mem_filter,mem_union]
  constructor
  · rintro ⟨h | h,hne⟩
    · exact h
    · exact False.elim ((mem_filter.mp (hH h)).2 hne)
  · intro h
    exact ⟨Or.inl h,(mem_filter.mp (hV h)).2⟩

lemma hidden_union_visible {V H : Finset (Finset Triple)}
    (hV : V ⊆ visible n (freeComponents n q B)) (hH : H ⊆ hidden n (freeComponents n q B)) :
    hidden n (V ∪ H) = H := by
  ext K
  simp only [hidden,mem_filter,mem_union]
  constructor
  · rintro ⟨h | h,hne⟩
    · exact False.elim (hne (mem_filter.mp (hV h)).2)
    · exact h
  · intro h
    exact ⟨Or.inr h,(mem_filter.mp (hH h)).2⟩

lemma packed_sub {W : Finset Triple} {J : Finset (Finset Triple)} (hw : W ⊆ B)
    (hj : J ⊆ freeComponents n q B) : flip W (J.biUnion id) ⊆ B :=
  flip_subset hw (union_components_subset hj)

lemma packed_menu {W : Finset Triple} {c x : Finset (Port n)} {J : Finset (Finset Triple)}
    (hb : legal n q B) (hw : W ⊆ B) (hc : covers q W c)
    (hj : J ⊆ freeComponents n q B) :
    covers q (flip W (J.biUnion id)) x ↔ x = flip c ((menu n J).biUnion id) := by
  obtain ⟨hp,hc'⟩ := (covers_iff hb hw).mp hc
  rw [covers_iff hb (packed_sub hw hj),ports_flip hb hw (union_components_subset hj),hc',ports_union,
    and_iff_right (toggled_covers hb hw hp hj),eq_comm]

lemma menu_fiber_count {W : Finset Triple} {c x : Finset (Port n)}
    (hb : legal n q B) (hw : W ⊆ B) (hc : covers q W c) :
    count q B x =
      if ∃ J ∈ (menu n (freeComponents n q B)).powerset, x = flip c (J.biUnion id)
      then 2 ^ (hidden n (freeComponents n q B)).card else 0 := by
  let A := freeComponents n q B
  let R := hidden n A
  have hp := ((covers_iff hb hw).mp hc).1
  by_cases hx : ∃ J ∈ (menu n A).powerset, x = flip c (J.biUnion id)
  · obtain ⟨D,hD,hxD⟩ := hx
    rw [if_pos ⟨D,hD,hxD⟩,count,← card_powerset R]
    obtain ⟨V,hV,hVm⟩ := visible_lift hb (mem_powerset.mp hD)
    have subH {H : Finset (Finset Triple)} (hH : H ⊆ R) : V ∪ H ⊆ A := by
      intro K hK
      rcases mem_union.mp hK with h | h
      · exact (mem_filter.mp (hV h)).1
      · exact (mem_filter.mp (hH h)).1
    symm
    refine Finset.card_bij (fun H _ => flip W ((V ∪ H).biUnion id)) ?_ ?_ ?_
    · intro H hH
      have hs := mem_powerset.mp hH
      have hvv : visible n V = V := by
        exact filter_eq_self.mpr (fun K hK => (mem_filter.mp (hV hK)).2)
      have he : menu n (V ∪ H) = menu n V := by
        unfold menu
        rw [visible_union_hidden hV hs,hvv]
      exact mem_filter.mpr ⟨mem_powerset.mpr (packed_sub hw (subH hs)),
        (packed_menu hb hw hc (subH hs)).mpr (by simpa only [he,hVm] using hxD)⟩
    · intro H hH K hK he
      have h := congrArg (flip W) he
      rw [flip_involution,flip_involution] at h
      have hu := toggles_injective (subH (mem_powerset.mp hH)) (subH (mem_powerset.mp hK)) h
      simpa only [hidden_union_visible hV (mem_powerset.mp hH),
        hidden_union_visible hV (mem_powerset.mp hK)] using congrArg (hidden n) hu
    · intro Z hZ
      obtain ⟨hZ, hZc⟩ := mem_filter.mp hZ
      have hz := mem_powerset.mp hZ
      have hpz := ((covers_iff hb hz).mp hZc).1
      obtain ⟨J,hJ,rfl⟩ := represented hb hw hp hz hpz
      have hxJ := (packed_menu hb hw hc hJ).mp hZc
      have hu : (menu n J).biUnion id = D.biUnion id := by
        have h := congrArg (flip c) (hxJ.symm.trans hxD)
        simpa only [flip_involution] using h
      have hD' := nonempty_subfamily_union_inj (menu_shape hb) (menu_mono hJ) (mem_powerset.mp hD) hu
      have hVJ := visible_from_menu hb hJ hV (hD'.trans hVm.symm)
      refine ⟨hidden n J,mem_powerset.mpr ?_,?_⟩
      · intro K hK
        exact mem_filter.mpr ⟨hJ (mem_filter.mp hK).1,(mem_filter.mp hK).2⟩
      · rw [← hVJ,visible_hidden_union]
  · rw [if_neg hx,count,card_eq_zero]
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨Z,hZ⟩
    obtain ⟨hZ,hZc⟩ := mem_filter.mp hZ
    have hz := mem_powerset.mp hZ
    obtain ⟨J,hJ,rfl⟩ := represented hb hw hp hz ((covers_iff hb hz).mp hZc).1
    exact hx ⟨menu n J,mem_powerset.mpr (menu_mono hJ),(packed_menu hb hw hc hJ).mp hZc⟩

end

end PEqualNP.Outside.L_meta_61149

namespace PEqualNP.Outside.L_meta_61149

open Finset
open scoped BigOperators
open Classical

noncomputable section

variable {n q : Nat} {B : Finset Triple}

lemma neighbor_in_free {K : Finset Triple} (hK : K ∈ freeComponents n q B)
    {a : Triple} (ha : a ∈ K) (i : Fin 3) (hlow : n ≤ a i) (hupp : a i < n+q) :
    ∃ b ∈ K, adjacent n q B a b ∧ a i = b i := by
  obtain ⟨hK,hn⟩ := in_free.mp hK
  have haB := (component_member hK ha).1
  have haSelf : a ∈ bucket B i (a i) := mem_bucket.mpr ⟨haB,rfl⟩
  obtain ⟨b,hb,hab⟩ : ∃ b ∈ bucket B i (a i), b ≠ a := by
    by_contra hnex
    apply hn a ha
    refine ⟨i,hlow,hupp,?_⟩
    ext b
    simp only [mem_singleton]
    constructor
    · intro hb
      by_contra hne
      exact hnex ⟨b,hb,hne⟩
    · rintro rfl
      exact haSelf
  obtain ⟨hbB,hei⟩ := mem_bucket.mp hb
  have hed : adjacent n q B a b := ⟨haB,hbB,hab.symm,i,hlow,hupp,hei.symm⟩
  have hbK : b ∈ K := by
    rw [← (component_member hK ha).2]
    exact mem_filter.mpr ⟨hbB,.rel _ _ hed⟩
  exact ⟨b,hbK,hed,hei.symm⟩

lemma hidden_four {K W : Finset Triple} (hb : legal n q B) (hw : W ⊆ B)
    (hW : privateCover n q W) (hK : K ∈ hidden n (freeComponents n q B)) :
    4 ≤ K.card := by
  obtain ⟨hf,hn⟩ := mem_filter.mp hK
  obtain ⟨a,ha⟩ := component_nonempty (in_free.mp hf).1
  have mate {x : Triple} (hx : x ∈ K) (i : Fin 3) :
      ∃ y ∈ K, adjacent n q B x y ∧ x i = y i := by
    have hl : n ≤ x i := by
      by_contra nh
      have hv := Nat.lt_of_not_ge nh
      exact hn ⟨(i,⟨x i,hv⟩),mem_public.mpr ⟨x,hx,rfl⟩⟩
    have hu := hb.1 x (component_member (in_free.mp hf).1 hx).1 i
    exact neighbor_in_free hf hx i hl hu
  obtain ⟨b,hbK,hab,_⟩ := mate ha 0
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, a i ≠ b i := by
    by_contra hn
    apply hab.2.2.1
    funext i
    by_contra hne
    exact hn ⟨i,hne⟩
  obtain ⟨d,hd,had,edi⟩ := mate ha i
  obtain ⟨e,he,hbe,eei⟩ := mate hbK i
  have hfactors {u v : Triple} (h : adjacent n q B u v) : u ∈ W ↔ v ∉ W :=
    ((privateCover_factors hb hw hW hw).mp hW).2 h
  have ab := hfactors hab
  have ad := hfactors had
  have be := hfactors hbe
  have hbd : b ≠ d := by
    rintro rfl
    exact hi edi
  have hae : a ≠ e := by
    rintro rfl
    exact hi eei.symm
  have hde : d ≠ e := by
    intro hdEq
    rw [hdEq] at ad
    tauto
  have habNe := hab.2.2.1
  have hadNe := had.2.2.1
  have hbeNe := hbe.2.2.1
  have hsub : ({a,b,d,e} : Finset Triple) ⊆ K := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have h := card_le_card hsub
  simpa [habNe,hadNe,hae,hbd,hbeNe,hde] using h

lemma menu_budget {W : Finset Triple} (hb : legal n q B) (hw : W ⊆ B)
    (hW : privateCover n q W) :
    (menu n (freeComponents n q B)).card +
      4 * (hidden n (freeComponents n q B)).card ≤ B.card := by
  let A := freeComponents n q B
  let V := visible n A
  let H := hidden n A
  have hV (K : Finset Triple) (hK : K ∈ V) : 1 ≤ K.card :=
    card_pos.mpr (component_nonempty (in_free.mp (mem_filter.mp hK).1).1)
  have hH (K : Finset Triple) (hK : K ∈ H) : 4 ≤ K.card :=
    hidden_four hb hw hW hK
  have cardV : (menu n A).card = V.card :=
    card_image_of_injOn (ports_inj_on_visible hb)
  have cardBig : (∑ K ∈ A, K.card) ≤ B.card := by
    have hdis : (A : Set (Finset Triple)).PairwiseDisjoint id := by
      intro K hk L hl hne
      exact components_disjoint (in_free.mp hk).1 (in_free.mp hl).1 hne
    have he : (A.biUnion id).card = ∑ K ∈ A, K.card := by
      simpa only [id] using card_biUnion hdis
    rw [← he]
    exact card_le_card (union_components_subset (Subset.rfl : A ⊆ A))
  have hVH : Disjoint V H := by
    rw [disjoint_left]
    intro K hk hl
    exact (mem_filter.mp hl).2 (mem_filter.mp hk).2
  calc
    (menu n A).card + 4 * H.card = (∑ _ ∈ V, 1) + (∑ _ ∈ H, 4) := by
      rw [cardV]
      simp [Nat.mul_comm]
    _ ≤ (∑ K ∈ V, K.card) + (∑ K ∈ H, K.card) :=
      Nat.add_le_add (sum_le_sum hV) (sum_le_sum hH)
    _ = ∑ K ∈ A, K.card := by rw [← sum_union hVH,visible_hidden_union]
    _ ≤ B.card := cardBig

theorem forward (hb : legal n q B) (c : Finset (Port n)) (hc : 0 < count q B c) :
    ∃ (F : Finset (Finset (Port n))) (k : Nat), shape F ∧ F.card+4*k ≤ B.card ∧
      (∀ J ∈ F.powerset, balanced (flip c (J.biUnion id))) ∧
      ∀ x : Finset (Port n), count q B x =
        if ∃ J ∈ F.powerset, x = flip c (J.biUnion id) then 2^k else 0 := by
  obtain ⟨W,hw,hc⟩ := exists_of_count_pos hc
  have hp := ((covers_iff hb hw).mp hc).1
  let A := freeComponents n q B
  refine ⟨menu n A,(hidden n A).card,menu_shape hb,menu_budget hb hw hp,?_ ,?_⟩
  · intro J hJ
    obtain ⟨V,hV,he⟩ := visible_lift hb (mem_powerset.mp hJ)
    have hsub : V ⊆ A := fun K hK => (mem_filter.mp (hV hK)).1
    have hcov := (packed_menu hb hw hc hsub).mpr (by rw [he])
    exact balanced_of_covers hb (packed_sub hw hsub) hcov
  · intro x
    exact menu_fiber_count hb hw hc

end

end PEqualNP.Outside.L_meta_61149

namespace PEqualNP.Outside.L_meta_61149

open Finset
open Classical

noncomputable section

structure Board (n : Nat) (V : Type) where
  base : V → Bool
  port : Fin 3 → V → Option (Fin n)
  mate : Fin 3 → V → Option V
  involution : ∀ {i a b}, mate i a = some b → mate i b = some a
  private_end : ∀ {i a b}, mate i a = some b → port i a = none
  opposition : ∀ {i a b}, mate i a = some b → base a ≠ base b
  fixed : ∀ {i a}, port i a = none → mate i a = none → base a = true
  injection : ∀ {i a b v}, port i a = some v → port i b = some v → a = b
  distinct : ∀ a b, ¬ ∀ i, mate i a = some b

namespace Board

variable {n : Nat} {V U : Type}

def on (B : Board n V) (u : V → Bool) (a : V) : Bool := xor (B.base a) (u a)

def constraints (B : Board n V) (u : V → Bool) : Prop :=
  (∀ i a b, B.mate i a = some b → u a = u b) ∧
  (∀ i a, B.port i a = none → B.mate i a = none → u a = false)

def output [Fintype V] (B : Board n V) (u : V → Bool) : Finset (Port n) :=
  univ.filter (fun p => ∃ a, B.on u a = true ∧ B.port p.1 a = some p.2)

def boundary [Fintype V] (B : Board n V) : Finset (Port n) :=
  univ.filter (fun p => ∃ a, B.port p.1 a = some p.2)

@[simp] lemma mem_output [Fintype V] {B : Board n V} {u : V → Bool} {p : Port n} :
    p ∈ B.output u ↔ ∃ a, B.on u a = true ∧ B.port p.1 a = some p.2 := by
  simp [output]

@[simp] lemma mem_boundary [Fintype V] {B : Board n V} {p : Port n} :
    p ∈ B.boundary ↔ ∃ a, B.port p.1 a = some p.2 := by
  simp [boundary]

lemma on_switch (B : Board n V) (i : Fin 3) (a b : V) (h : B.mate i a = some b)
    (u : V → Bool) : B.on u a ≠ B.on u b ↔ u a = u b := by
  have H := B.opposition h
  simp only [on]
  cases ha : B.base a <;> cases hb : B.base b <;> cases hu : u a <;> cases hv : u b <;>
    simp_all

lemma on_fixed (B : Board n V) (i : Fin 3) (a : V) (h₁ : B.port i a = none) (h₂ : B.mate i a = none)
    (u : V → Bool) : B.on u a = true ↔ u a = false := by
  simp [on,B.fixed h₁ h₂]

lemma const_zero (B : Board n V) : B.constraints (fun _ => false) := by
  exact ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

lemma const_one (B : Board n V) (h : ∀ i a, B.port i a ≠ none ∨ B.mate i a ≠ none) :
    B.constraints (fun _ => true) := by
  refine ⟨fun _ _ _ _ => rfl,?_⟩
  intro i a hp hm
  exact ((h i a).elim (· hp) (· hm)).elim

lemma output_flip [Fintype V] (B : Board n V) :
    B.output (fun _ => true) = flip (B.output (fun _ => false)) B.boundary := by
  ext p
  simp only [mem_flip,mem_boundary,mem_output,on,Bool.xor_false,Bool.xor_true]
  constructor
  · rintro ⟨a,ha,he⟩
    right
    refine ⟨⟨a,he⟩,?_⟩
    rintro ⟨b,hb,hbe⟩
    have H := B.injection he hbe
    rw [H,hb] at ha
    contradiction
  · rintro (⟨⟨a,_,he⟩,hn⟩ | ⟨⟨a,he⟩,hn⟩)
    · exact (hn ⟨a,he⟩).elim
    · refine ⟨a,?_ ,he⟩
      cases hb : B.base a
      · rfl
      · exact (hn ⟨a,hb,he⟩).elim

def noPins (B : Board n V) : Prop :=
  ∀ i a, B.port i a ≠ none ∨ B.mate i a ≠ none

def connectedWithout (B : Board n V) (key : Fin 3 × V) : Prop :=
  ∀ u : V → Bool,
    (∀ i a b, B.base a = true → B.mate i a = some b → (i,a) ≠ key → u a = u b) →
    ∀ a b, u a = u b

structure Connector (B : Board n V) where
  color : Fin 3
  plus : V
  minus : V
  pos : B.base plus = true
  edge : B.mate color plus = some minus
  connected : B.connectedWithout (color,plus)

lemma Connector.neg {B : Board n V} (e : B.Connector) : B.base e.minus = false := by
  have h := B.opposition e.edge
  rw [e.pos] at h
  exact Bool.eq_false_iff.mpr (Ne.symm h)

lemma uniform {B : Board n V} (e : B.Connector) (u : V → Bool) (h : B.constraints u) :
    ∀ a b, u a = u b :=
  e.connected u (fun i a b _ he _ => h.1 i a b he)

structure Switch (n : Nat) (V : Type) extends Board n V where
  unpinned : toBoard.noPins
  first : toBoard.Connector
  second : toBoard.Connector
  two_colors : first.color ≠ second.color

def sum (A : Board n U) (B : Board n V) (hd : ∀ i a b v,
    A.port i a = some v → B.port i b = some v → False) : Board n (U ⊕ V) where
  base := Sum.elim A.base B.base
  port := fun i => Sum.elim (A.port i) (B.port i)
  mate := fun i => Sum.elim (fun a => (A.mate i a).map Sum.inl) (fun b => (B.mate i b).map Sum.inr)
  involution := by
    rintro i (a | b) (c | d) h <;> simp_all [Option.map_eq_some_iff]
    · exact A.involution h
    · exact B.involution h
  private_end := by
    rintro i (a | b) (c | d) h <;> simp_all [Option.map_eq_some_iff]
    · exact A.private_end h
    · exact B.private_end h
  opposition := by
    rintro i (a | b) (c | d) h <;> simp_all [Option.map_eq_some_iff]
    · exact A.opposition h
    · exact B.opposition h
  fixed := by
    rintro i (a | b) hp hm <;> simp_all
    · exact A.fixed hp hm
    · exact B.fixed hp hm
  injection := by
    rintro i (a | b) (c | d) v h₁ h₂ <;> simp_all
    · exact A.injection h₁ h₂
    · exact (hd i a d v h₁ h₂).elim
    · exact (hd i c b v h₂ h₁).elim
    · exact B.injection h₁ h₂
  distinct := by
    rintro (a | b) (c | d) h
    · exact A.distinct a c (fun i => by simpa [Option.map_eq_some_iff] using h i)
    · simpa [Option.map_eq_some_iff] using h 0
    · simpa [Option.map_eq_some_iff] using h 0
    · exact B.distinct b d (fun i => by simpa [Option.map_eq_some_iff] using h i)

lemma sum_noPins {A : Board n U} {B : Board n V}
    (hd : ∀ i a b v, A.port i a = some v → B.port i b = some v → False)
    (ha : A.noPins) (hb : B.noPins) : (A.sum B hd).noPins := by
  rintro i (a | b)
  · simpa [sum] using ha i a
  · simpa [sum] using hb i b

end Board

end

end PEqualNP.Outside.L_meta_61149

namespace PEqualNP.Outside.L_meta_61149.Board

open Finset
open Classical

noncomputable section

variable {n : Nat} {U V X : Type}

def movedMate (C : Board n X) (P : Fin 3 → X ≃ X) (i : Fin 3) (a : X) : Option X :=
  (C.mate i (P i a)).map (P i).symm

lemma moved_eq {C : Board n X} {P : Fin 3 → X ≃ X} {i : Fin 3} {a b : X} :
    movedMate C P i a = some b ↔ C.mate i (P i a) = some (P i b) := by
  cases h : C.mate i (P i a) with
  | none => simp [movedMate,h]
  | some c =>
    simp only [movedMate,h,Option.map_some,Option.some.injEq]
    exact (P i).symm_apply_eq

def move (C : Board n X) (P : Fin 3 → X ≃ X)
    (base_preserved : ∀ i a, C.base (P i a) = C.base a)
    (port_preserved : ∀ i a, C.port i (P i a) = C.port i a)
    (separated : ∀ a b, ¬ ∀ i, movedMate C P i a = some b) : Board n X where
  base := C.base
  port := C.port
  mate := movedMate C P
  involution := fun h => moved_eq.mpr (C.involution (moved_eq.mp h))
  private_end := by
    intro i a b h
    rw [← port_preserved i a]
    exact C.private_end (moved_eq.mp h)
  opposition := by
    intro i a b h
    simpa only [base_preserved] using (C.opposition (moved_eq.mp h))
  fixed := by
    intro i a hp hm
    have hn : C.mate i (P i a) = none := by simpa [movedMate] using hm
    have ht := C.fixed (port_preserved i a ▸ hp) hn
    simpa only [base_preserved] using ht
  injection := C.injection
  distinct := separated

section Join

variable {A : Board n U} {B : Board n V}
variable (e : A.Connector) (f : B.Connector)
variable (hd : ∀ i a b v, A.port i a = some v → B.port i b = some v → False)

def jump (i : Fin 3) : (U ⊕ V) ≃ (U ⊕ V) :=
  if i = e.color then Equiv.swap (Sum.inl e.minus) (Sum.inr f.minus) else Equiv.refl _

lemma jump_other {i : Fin 3} (hi : i ≠ e.color) (x : U ⊕ V) :
    jump e f i x = x := by simp [jump,hi]

lemma jump_left : jump e f e.color (Sum.inl e.minus) = Sum.inr f.minus := by
  simp [jump]

lemma jump_right : jump e f e.color (Sum.inr f.minus) = Sum.inl e.minus := by
  simp [jump]

lemma jump_left_fixed (i : Fin 3) {a : U} (ha : a ≠ e.minus) :
    jump e f i (Sum.inl a) = Sum.inl a := by
  by_cases hi : i = e.color
  · simp [jump,hi,Equiv.swap_apply_of_ne_of_ne,ha]
  · exact jump_other e f hi _

lemma jump_right_fixed (i : Fin 3) {b : V} (hb : b ≠ f.minus) :
    jump e f i (Sum.inr b) = Sum.inr b := by
  by_cases hi : i = e.color
  · simp [jump,hi,Equiv.swap_apply_of_ne_of_ne,hb]
  · exact jump_other e f hi _

lemma jump_base (i : Fin 3) (x : U ⊕ V) :
    (A.sum B hd).base (jump e f i x) = (A.sum B hd).base x := by
  by_cases hi : i = e.color
  · subst i
    rcases x with a | b
    · by_cases ha : a = e.minus
      · subst a
        rw [jump_left]
        exact f.neg.trans e.neg.symm
      · rw [jump_left_fixed e f _ ha]
    · by_cases hb : b = f.minus
      · subst b
        rw [jump_right]
        exact e.neg.trans f.neg.symm
      · rw [jump_right_fixed e f _ hb]
  · rw [jump_other e f hi]

variable (same : f.color = e.color)
include same

lemma jump_port (i : Fin 3) (x : U ⊕ V) :
    (A.sum B hd).port i (jump e f i x) = (A.sum B hd).port i x := by
  have ha : A.port e.color e.minus = none := A.private_end (A.involution e.edge)
  have hb : B.port e.color f.minus = none := by
    rw [← same]
    exact B.private_end (B.involution f.edge)
  by_cases hi : i = e.color
  · subst i
    rcases x with a | b
    · by_cases he : a = e.minus
      · subst a
        rw [jump_left]
        exact hb.trans ha.symm
      · rw [jump_left_fixed e f _ he]
    · by_cases hf : b = f.minus
      · subst b
        rw [jump_right]
        exact ha.trans hb.symm
      · rw [jump_right_fixed e f _ hf]
  · rw [jump_other e f hi]

omit same in
lemma moved_inl {i : Fin 3} {a b : U} :
    movedMate (A.sum B hd) (jump e f) i (Sum.inl a) = some (Sum.inl b) →
      A.mate i a = some b := by
  intro h
  have hs := moved_eq.mp h
  by_cases hi : i = e.color
  · subst i
    by_cases ha : a = e.minus <;> by_cases hb : b = e.minus
    · rw [ha,hb,jump_left e f] at hs
      exact ((A.sum B hd).opposition hs rfl).elim
    · rw [ha,jump_left e f,jump_left_fixed e f _ hb] at hs
      simpa [sum,Option.map_eq_some_iff] using hs
    · rw [hb,jump_left_fixed e f _ ha,jump_left e f] at hs
      simpa [sum,Option.map_eq_some_iff] using hs
    · rw [jump_left_fixed e f _ ha,jump_left_fixed e f _ hb] at hs
      simpa [sum,Option.map_eq_some_iff] using hs
  · rw [jump_other e f hi,jump_other e f hi] at hs
    simpa [sum,Option.map_eq_some_iff] using hs

omit same in
lemma moved_inr {i : Fin 3} {a b : V} :
    movedMate (A.sum B hd) (jump e f) i (Sum.inr a) = some (Sum.inr b) →
      B.mate i a = some b := by
  intro h
  have hs := moved_eq.mp h
  by_cases hi : i = e.color
  · subst i
    by_cases ha : a = f.minus <;> by_cases hb : b = f.minus
    · rw [ha,hb,jump_right e f] at hs
      exact ((A.sum B hd).opposition hs rfl).elim
    · rw [ha,jump_right e f,jump_right_fixed e f _ hb] at hs
      simpa [sum,Option.map_eq_some_iff] using hs
    · rw [hb,jump_right_fixed e f _ ha,jump_right e f] at hs
      simpa [sum,Option.map_eq_some_iff] using hs
    · rw [jump_right_fixed e f _ ha,jump_right_fixed e f _ hb] at hs
      simpa [sum,Option.map_eq_some_iff] using hs
  · rw [jump_other e f hi,jump_other e f hi] at hs
    simpa [sum,Option.map_eq_some_iff] using hs

omit same in
lemma moved_distinct (a b : U ⊕ V) :
    ¬ ∀ i, movedMate (A.sum B hd) (jump e f) i a = some b := by
  intro h
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, i ≠ e.color := by
    by_cases hc : e.color = 0
    · exact ⟨1, by rw [hc]; decide⟩
    · exact ⟨0, Ne.symm hc⟩
  rcases a with a | a <;> rcases b with b | b
  · exact A.distinct a b (fun j => moved_inl e f hd (h j))
  · have hs := moved_eq.mp (h i)
    rw [jump_other e f hi,jump_other e f hi] at hs
    simpa [sum,Option.map_eq_some_iff] using hs
  · have hs := moved_eq.mp (h i)
    rw [jump_other e f hi,jump_other e f hi] at hs
    simpa [sum,Option.map_eq_some_iff] using hs
  · exact B.distinct a b (fun j => moved_inr e f hd (h j))

def splice : Board n (U ⊕ V) :=
  move (A.sum B hd) (jump e f) (jump_base e f hd) (jump_port e f hd same)
    (moved_distinct e f hd)

lemma splice_noPins (ha : A.noPins) (hb : B.noPins) : (splice e f hd same).noPins := by
  intro i a
  have ho := sum_noPins hd ha hb i (jump e f i a)
  cases ho with
  | inl h =>
    exact Or.inl (by simpa only [jump_port e f hd same,splice,move] using h)
  | inr h =>
    exact Or.inr (fun hnew => h (by simpa [splice,move,movedMate] using hnew))

lemma splice_left_edge : (splice e f hd same).mate e.color (Sum.inl e.plus) =
    some (Sum.inr f.minus) := by
  have h : e.plus ≠ e.minus := by
    intro he
    exact A.opposition e.edge (congrArg A.base he)
  change movedMate (A.sum B hd) (jump e f) _ _ = _
  apply moved_eq.mpr
  rw [jump_left_fixed e f _ h,jump_right e f]
  simp [sum,e.edge]

lemma splice_right_edge : (splice e f hd same).mate e.color (Sum.inr f.plus) =
    some (Sum.inl e.minus) := by
  have h : f.plus ≠ f.minus := by
    intro he
    exact B.opposition f.edge (congrArg B.base he)
  change movedMate (A.sum B hd) (jump e f) _ _ = _
  apply moved_eq.mpr
  rw [jump_right_fixed e f _ h,jump_left e f]
  simp [sum,← same,f.edge]

lemma splice_keep_left {i : Fin 3} {a b : U} (ha : A.base a = true)
    (h : A.mate i a = some b) (hne : (i,a) ≠ (e.color,e.plus)) :
    (splice e f hd same).mate i (Sum.inl a) = some (Sum.inl b) := by
  change movedMate (A.sum B hd) (jump e f) _ _ = _
  apply moved_eq.mpr
  by_cases hi : i = e.color
  · subst i
    have ha' : a ≠ e.minus := by
      intro he
      rw [he,e.neg] at ha
      exact Bool.noConfusion ha
    have hb' : b ≠ e.minus := by
      intro he
      subst b
      have heq : a = e.plus := by
        have ht := A.involution h
        rw [A.involution e.edge] at ht
        exact (Option.some.inj ht).symm
      exact hne (by rw [heq])
    rw [jump_left_fixed e f _ ha',jump_left_fixed e f _ hb']
    simp [sum,h]
  · rw [jump_other e f hi,jump_other e f hi]
    simp [sum,h]

lemma splice_keep_right {i : Fin 3} {a b : V} (ha : B.base a = true)
    (h : B.mate i a = some b) (hne : (i,a) ≠ (f.color,f.plus)) :
    (splice e f hd same).mate i (Sum.inr a) = some (Sum.inr b) := by
  change movedMate (A.sum B hd) (jump e f) _ _ = _
  apply moved_eq.mpr
  by_cases hi : i = e.color
  · replace hi : i = f.color := hi.trans same.symm
    subst i
    have ha' : a ≠ f.minus := by
      intro he
      rw [he,f.neg] at ha
      exact Bool.noConfusion ha
    have hb' : b ≠ f.minus := by
      intro he
      subst b
      have heq : a = f.plus := by
        have ht := B.involution h
        rw [B.involution f.edge] at ht
        exact (Option.some.inj ht).symm
      exact hne (by rw [heq])
    rw [jump_right_fixed e f _ ha',jump_right_fixed e f _ hb']
    simp [sum,h]
  · rw [jump_other e f hi,jump_other e f hi]
    simp [sum,h]

omit same in
lemma joined_constant {u : U ⊕ V → Bool} {a : U} {b : V}
    (left_const : ∀ x y : U, u (Sum.inl x) = u (Sum.inl y))
    (right_const : ∀ x y : V, u (Sum.inr x) = u (Sum.inr y))
    (bridge : u (Sum.inl a) = u (Sum.inr b)) :
    ∀ x y, u x = u y := by
  rintro (x | x) (y | y)
  · exact left_const x y
  · exact (left_const x a).trans (bridge.trans (right_const b y))
  · exact (right_const x b).trans (bridge.symm.trans (left_const a y))
  · exact right_const x y

def splice_connector : (splice e f hd same).Connector where
  color := e.color
  plus := Sum.inl e.plus
  minus := Sum.inr f.minus
  pos := e.pos
  edge := splice_left_edge e f hd same
  connected := by
    intro u hc
    have hl : ∀ x y : U, u (Sum.inl x) = u (Sum.inl y) := by
      apply e.connected (fun a => u (Sum.inl a))
      intro i a b ha hm hn
      exact hc i _ _ ha (splice_keep_left e f hd same ha hm hn) (by
        intro he
        apply hn
        have hi := congrArg Prod.fst he
        have hs := congrArg Prod.snd he
        exact Prod.ext hi (Sum.inl.inj hs))
    have hr : ∀ x y : V, u (Sum.inr x) = u (Sum.inr y) := by
      apply f.connected (fun b => u (Sum.inr b))
      intro i a b ha hm hn
      exact hc i _ _ ha (splice_keep_right e f hd same ha hm hn) (by
        intro h
        have he := congrArg Prod.snd h
        cases he)
    have hh : u (Sum.inr f.plus) = u (Sum.inl e.minus) :=
      hc e.color _ _ f.pos (splice_right_edge e f hd same) (by
        intro h
        have he := congrArg Prod.snd h
        cases he)
    exact joined_constant hl hr hh.symm

def retained_connector (g : A.Connector) (hg : g.color ≠ e.color) :
    (splice e f hd same).Connector where
  color := g.color
  plus := Sum.inl g.plus
  minus := Sum.inl g.minus
  pos := g.pos
  edge := splice_keep_left e f hd same g.pos g.edge
    (fun h => hg (congrArg Prod.fst h))
  connected := by
    intro u hc
    have hr : ∀ x y : V, u (Sum.inr x) = u (Sum.inr y) := by
      apply f.connected (fun b => u (Sum.inr b))
      intro i a b ha hm hn
      exact hc i _ _ ha (splice_keep_right e f hd same ha hm hn) (by
        intro h
        have he := congrArg Prod.snd h
        cases he)
    have h₁ : u (Sum.inl e.plus) = u (Sum.inr f.minus) :=
      hc e.color _ _ e.pos (splice_left_edge e f hd same) (by
        intro h
        exact hg (congrArg Prod.fst h).symm)
    have h₂ : u (Sum.inr f.plus) = u (Sum.inl e.minus) :=
      hc e.color _ _ f.pos (splice_right_edge e f hd same) (by
        intro h
        exact hg (congrArg Prod.fst h).symm)
    have hl : ∀ x y : U, u (Sum.inl x) = u (Sum.inl y) := by
      apply g.connected (fun a => u (Sum.inl a))
      intro i a b ha hm hn
      by_cases he : (i,a) = (e.color,e.plus)
      · cases (congrArg Prod.fst he : i = e.color)
        cases (congrArg Prod.snd he : a = e.plus)
        have he' : b = e.minus := Option.some.inj (hm.symm.trans e.edge)
        rw [he']
        exact h₁.trans ((hr f.minus f.plus).trans h₂)
      · exact hc i _ _ ha (splice_keep_left e f hd same ha hm he) (by
          intro h
          apply hn
          have hi := congrArg Prod.fst h
          have hs := congrArg Prod.snd h
          exact Prod.ext hi (Sum.inl.inj hs))
    exact joined_constant hl hr h₁

end Join

end
end PEqualNP.Outside.L_meta_61149.Board

namespace PEqualNP.Outside.L_meta_61149.Board

open Finset
open Classical

noncomputable section

variable {n : Nat} {V : Type} [Fintype V]
variable (A : Board n V)

def key (i : Fin 3) (a : V) : Finset V :=
  match A.mate i a with
  | none => {a}
  | some b => {a,b}

lemma key_mem (i : Fin 3) (a b : V) :
    b ∈ A.key i a ↔ b = a ∨ A.mate i a = some b := by
  unfold key
  split <;> rename_i h
  · simp [h]
  · rename_i v
    simp [h,eq_comm]

lemma key_eq (i : Fin 3) (a b : V) :
    A.key i a = A.key i b ↔ a = b ∨ A.mate i a = some b := by
  constructor
  · intro h
    have hm : b ∈ A.key i b := (A.key_mem i b b).mpr (Or.inl rfl)
    rw [← h] at hm
    exact ((A.key_mem i a b).mp hm).imp_left Eq.symm
  · rintro (rfl | h)
    · rfl
    · simp only [key,h,A.involution h]
      ext x
      simp [or_comm]

def privateKeys (i : Fin 3) : Finset (Finset V) :=
  (univ.filter (fun a => A.port i a = none)).image (A.key i)

lemma mem_keys {i : Fin 3} {K : Finset V} :
    K ∈ A.privateKeys i ↔ ∃ a, A.port i a = none ∧ A.key i a = K := by
  simp [privateKeys]

def selected (u : V → Bool) : Finset V := univ.filter (fun a => A.on u a = true)

@[simp] lemma mem_selected (u : V → Bool) (a : V) :
    a ∈ A.selected u ↔ A.on u a = true := by simp [selected]

lemma exists_key_selected (u : V → Bool) (hu : A.constraints u)
    {i : Fin 3} {K : Finset V} (hK : K ∈ A.privateKeys i) :
    ∃ a ∈ A.selected u, A.port i a = none ∧ A.key i a = K := by
  obtain ⟨a,ha,rfl⟩ := (A.mem_keys).mp hK
  cases h : A.mate i a with
  | none =>
    exact ⟨a,(A.mem_selected u a).mpr ((A.on_fixed i a ha h u).mpr (hu.2 i a ha h)),ha,rfl⟩
  | some b =>
    have hn := (A.on_switch i a b h u).mpr (hu.1 i a b h)
    by_cases he : A.on u a = true
    · exact ⟨a,(A.mem_selected u a).mpr he,ha,rfl⟩
    · have hbe : A.on u b = true := by
        cases h₁ : A.on u a <;> cases h₂ : A.on u b <;> simp_all
      exact ⟨b,(A.mem_selected u b).mpr hbe,A.private_end (A.involution h),
        (A.key_eq i a b).mpr (Or.inr h) |>.symm⟩

lemma key_injective_on_selected (u : V → Bool) (hu : A.constraints u) (i : Fin 3) :
    Set.InjOn (A.key i) (A.selected u) := by
  intro a ha b hb he
  rcases (A.key_eq i a b).mp he with h | h
  · exact h
  · have hn := (A.on_switch i a b h u).mpr (hu.1 i a b h)
    exact (hn (((A.mem_selected u a).mp ha).trans (((A.mem_selected u b).mp hb).symm))).elim

lemma color_count (i : Fin 3) (u : V → Bool) (hu : A.constraints u) :
    (A.selected u).card =
      ((A.output u).filter (fun p => p.1 = i)).card + (A.privateKeys i).card := by
  let Z := (A.selected u).filter (fun a => A.port i a = none)
  let Y := (A.selected u).filter (fun a => A.port i a ≠ none)
  have hZ : Z.card = (A.privateKeys i).card := by
    refine Finset.card_bij (fun a _ => A.key i a) ?_ ?_ ?_
    · intro a ha
      exact (A.mem_keys).mpr ⟨a,(mem_filter.mp ha).2,rfl⟩
    · intro a ha b hb he
      exact A.key_injective_on_selected u hu i (mem_filter.mp ha).1 (mem_filter.mp hb).1 he
    · intro K hK
      obtain ⟨a,hs,hp,he⟩ := A.exists_key_selected u hu hK
      exact ⟨a,mem_filter.mpr ⟨hs,hp⟩,he⟩
  have hY : Y.card = ((A.output u).filter (fun p => p.1 = i)).card := by
    have hSome {a : V} (ha : a ∈ Y) : ∃ v, A.port i a = some v :=
      Option.ne_none_iff_exists'.mp (mem_filter.mp ha).2
    let f : ∀ a ∈ Y, Port n := fun a ha => (i,Classical.choose (hSome ha))
    have hF {a : V} (ha : a ∈ Y) : A.port i a = some (f a ha).2 := Classical.choose_spec (hSome ha)
    refine Finset.card_bij f ?_ ?_ ?_
    · intro a ha
      exact mem_filter.mpr ⟨mem_output.mpr ⟨a,(A.mem_selected u a).mp (mem_filter.mp ha).1,hF ha⟩,rfl⟩
    · intro a ha b hb he
      exact A.injection (hF ha) ((hF hb).trans (congrArg (fun p : Port n => some p.2) he.symm))
    · rintro ⟨j,v⟩ h
      obtain ⟨hmem,heq⟩ := mem_filter.mp h
      change j = i at heq
      subst j
      obtain ⟨a,hs,hp⟩ := mem_output.mp hmem
      have hy : a ∈ Y := mem_filter.mpr ⟨(A.mem_selected u a).mpr hs, by simp [hp]⟩
      refine ⟨a,hy,Prod.ext rfl ?_⟩
      exact Option.some.inj ((hF hy).symm.trans hp)
  have hdis : Disjoint Y Z :=
    disjoint_left.mpr (fun _ h₁ h₂ => (mem_filter.mp h₁).2 (mem_filter.mp h₂).2)
  have hunion : Y ∪ Z = A.selected u := by
    ext a
    simp only [Y,Z,mem_filter,mem_union]
    tauto
  rw [← hunion,card_union_of_disjoint hdis,hY,hZ]

lemma keys_balanced (c : Finset (Port n)) (hc : A.output (fun _ => false) = c)
    (hb : balanced c) (i : Fin 3) :
    (A.privateKeys i).card = (A.privateKeys 0).card := by
  have hi := A.color_count i (fun _ => false) A.const_zero
  have h0 := A.color_count 0 (fun _ => false) A.const_zero
  rw [hc] at hi h0
  have he := hb i
  omega

def numbered {q : Nat} (rank : ∀ i : Fin 3, (A.privateKeys i) ≃ Fin q)
    (i : Fin 3) (a : V) : Nat :=
  if h : A.port i a = none then
    n + ((rank i) ⟨A.key i a,(A.mem_keys).mpr ⟨a,h,rfl⟩⟩).val
  else ((A.port i a).map Fin.val).getD 0

lemma numbered_public {q : Nat} {rank : ∀ i : Fin 3, (A.privateKeys i) ≃ Fin q}
    {i : Fin 3} {a : V} {v : Fin n} (h : A.port i a = some v) :
    A.numbered rank i a = v.val := by simp [numbered,h]

lemma numbered_private {q : Nat} {rank : ∀ i : Fin 3, (A.privateKeys i) ≃ Fin q}
    {i : Fin 3} {a : V} (h : A.port i a = none) :
    A.numbered rank i a = n + ((rank i) ⟨A.key i a,(A.mem_keys).mpr ⟨a,h,rfl⟩⟩).val := by
  simp [numbered,h]

lemma numbered_range {q : Nat} (rank : ∀ i : Fin 3, (A.privateKeys i) ≃ Fin q)
    (i : Fin 3) (a : V) : A.numbered rank i a < n+q := by
  cases h : A.port i a with
  | none =>
    rw [A.numbered_private h]
    have h := (rank i ⟨A.key i a,(A.mem_keys).mpr ⟨a,h,rfl⟩⟩).isLt
    omega
  | some v =>
    rw [A.numbered_public h]
    exact v.isLt.trans_le (Nat.le_add_right n q)

lemma numbered_lt_iff {q : Nat} {rank : ∀ i : Fin 3, (A.privateKeys i) ≃ Fin q}
    (i : Fin 3) (a : V) : A.numbered rank i a < n ↔ A.port i a ≠ none := by
  cases h : A.port i a with
  | none => simp [A.numbered_private h,h]
  | some v => simp [A.numbered_public h,h,v.isLt]

lemma numbered_eq {q : Nat} {rank : ∀ i : Fin 3, (A.privateKeys i) ≃ Fin q}
    (i : Fin 3) (a b : V) :
    A.numbered rank i a = A.numbered rank i b ↔ a = b ∨ A.mate i a = some b := by
  constructor
  · intro he
    cases ha : A.port i a with
    | none =>
      cases hb : A.port i b with
      | none =>
        rw [A.numbered_private ha,A.numbered_private hb] at he
        apply (A.key_eq i a b).mp
        exact congrArg Subtype.val ((rank i).injective (Fin.ext (Nat.add_left_cancel he)))
      | some v =>
        rw [A.numbered_private ha,A.numbered_public hb] at he
        have h := v.isLt
        omega
    | some v =>
      cases hb : A.port i b with
      | none =>
        rw [A.numbered_public ha,A.numbered_private hb] at he
        have h := v.isLt
        omega
      | some w =>
        rw [A.numbered_public ha,A.numbered_public hb] at he
        exact Or.inl (A.injection ha (Fin.ext he ▸ hb))
  · rintro (rfl | h)
    · rfl
    · rw [A.numbered_private (A.private_end h),A.numbered_private (A.private_end (A.involution h))]
      have he :
          (⟨A.key i a,(A.mem_keys).mpr ⟨a,A.private_end h,rfl⟩⟩ : (A.privateKeys i)) =
            ⟨A.key i b,(A.mem_keys).mpr ⟨b,A.private_end (A.involution h),rfl⟩⟩ :=
        Subtype.ext ((A.key_eq i a b).mpr (Or.inr h))
      rw [he]

lemma numbered_private_surject {q : Nat} (rank : ∀ i : Fin 3, (A.privateKeys i) ≃ Fin q)
    {i : Fin 3} {j : Nat} (h₁ : n ≤ j) (h₂ : j < n+q) :
    ∃ a, A.port i a = none ∧ A.numbered rank i a = j := by
  let v : Fin q := ⟨j-n,by omega⟩
  obtain ⟨K,hK⟩ := (rank i).surjective v
  obtain ⟨a,ha,h⟩ := (A.mem_keys).mp K.property
  refine ⟨a,ha,?_⟩
  rw [A.numbered_private ha]
  have h' : (⟨A.key i a,(A.mem_keys).mpr ⟨a,ha,rfl⟩⟩ : (A.privateKeys i)) = K := Subtype.ext h
  rw [h',hK]
  change n + (j-n) = j
  omega

lemma row_injective {q : Nat} (rank : ∀ i : Fin 3, (A.privateKeys i) ≃ Fin q) :
    Function.Injective (fun a : V => (fun i => A.numbered rank i a) : V → Triple) := by
  intro a b h
  by_contra hn
  exact A.distinct a b (fun i => ((A.numbered_eq i a b).mp (congrFun h i)).resolve_left hn)

end
end PEqualNP.Outside.L_meta_61149.Board

namespace PEqualNP.Outside.L_meta_61149.Board

open Finset
open Classical

noncomputable section

variable {n q : Nat} {V : Type} [Fintype V]
variable (A : Board n V) (rank : ∀ i : Fin 3, (A.privateKeys i) ≃ Fin q)

def row (a : V) : Triple := fun i => A.numbered rank i a

def coded (Z : Finset V) : Finset Triple := Z.image (A.row rank)

lemma coded_subset {Y Z : Finset V} (h : Y ⊆ Z) : A.coded rank Y ⊆ A.coded rank Z :=
  image_subset_image h

lemma coded_bucket (Z : Finset V) (i : Fin 3) (a : V) :
    bucket (A.coded rank Z) i (A.numbered rank i a) = A.coded rank (Z ∩ A.key i a) := by
  ext t
  simp only [mem_bucket,coded,mem_image,mem_inter]
  constructor
  · rintro ⟨⟨v,hv,rfl⟩,he⟩
    have hm := (A.numbered_eq i a v).mp he.symm
    exact ⟨v,⟨hv,(A.key_mem i a v).mpr (hm.imp_left Eq.symm)⟩,rfl⟩
  · rintro ⟨v,⟨hv,hm⟩,rfl⟩
    have hm' := (A.key_mem i a v).mp hm
    exact ⟨⟨v,hv,rfl⟩,((A.numbered_eq i a v).mpr (hm'.imp_left Eq.symm)).symm⟩

lemma coded_card (Z : Finset V) : (A.coded rank Z).card = Z.card :=
  card_image_of_injective _ (A.row_injective rank)

lemma key_card (i : Fin 3) (a : V) : (A.key i a).card ≤ 2 := by
  unfold key
  split
  · simp
  · exact card_insert_le _ _ |>.trans (by simp)

lemma coded_legal : legal n q (A.coded rank univ) := by
  constructor
  · intro t ht i
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact A.numbered_range rank i a
  · intro i j
    by_cases hne : (bucket (A.coded rank univ) i j).Nonempty
    · obtain ⟨t,ht⟩ := hne
      obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_bucket.mp ht).1
      have he : A.numbered rank i a = j := (mem_bucket.mp ht).2
      rw [← he,A.coded_bucket,A.coded_card,univ_inter]
      by_cases h : A.numbered rank i a < n
      · rw [if_pos h]
        have hp := (A.numbered_lt_iff i a).mp h
        have hn : A.mate i a = none := by
          cases hM : A.mate i a with
          | none => rfl
          | some b => exact (hp (A.private_end hM)).elim
        simp [key,hn]
      · rw [if_neg h]
        exact A.key_card i a
    · rw [not_nonempty_iff_eq_empty.mp hne,card_empty]
      exact Nat.zero_le _

lemma coded_port (Z : Finset V) {i : Fin 3} {v : Fin n} :
    (i,v) ∈ portsOf (A.coded rank Z) ↔ ∃ a ∈ Z, A.port i a = some v := by
  constructor
  · rintro hp
    obtain ⟨t,ht,he⟩ := mem_public.mp hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    change A.numbered rank i a = v.val at he
    have hn := (A.numbered_lt_iff i a).mp (he.symm ▸ v.isLt)
    obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp hn
    exact ⟨a,ha,(Fin.ext ((A.numbered_public hw).symm.trans he)) ▸ hw⟩
  · rintro ⟨a,ha,he⟩
    exact mem_public.mpr ⟨A.row rank a,mem_image.mpr ⟨a,ha,rfl⟩,A.numbered_public he⟩

lemma coded_output (u : V → Bool) :
    portsOf (A.coded rank (A.selected u)) = A.output u := by
  ext ⟨i,v⟩
  rw [A.coded_port,mem_output]
  simp only [mem_selected]

lemma selected_none (u : V → Bool) {i : Fin 3} {a : V}
    (hp : A.port i a = none) (hm : A.mate i a = none) :
    ((A.selected u) ∩ A.key i a).card = 1 ↔ u a = false := by
  have he : (A.selected u) ∩ A.key i a = {a} ∩ A.selected u := by rw [inter_comm,key,hm]
  rw [he]
  have eq : u a = false ↔ a ∈ A.selected u := ((A.mem_selected u a).trans (A.on_fixed i a hp hm u)).symm
  rw [eq]
  by_cases ha : a ∈ A.selected u
  · have eq : {a} ∩ A.selected u = {a} := inter_eq_left.mpr (singleton_subset_iff.mpr ha)
    simp [eq,ha]
  · have eq : {a} ∩ A.selected u = ∅ := by
      ext x
      simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
      rintro ⟨rfl,h⟩
      exact ha h
    simp [eq,ha]

lemma selected_mates (u : V → Bool) {i : Fin 3} {a b : V}
    (hm : A.mate i a = some b) :
    ((A.selected u) ∩ A.key i a).card = 1 ↔ u a = u b := by
  rw [← A.on_switch i a b hm u]
  have hne : a ≠ b := fun h => A.opposition hm (congrArg A.base h)
  have h : (A.selected u) ∩ A.key i a = ({a,b} : Finset V).filter (fun v => v ∈ A.selected u) := by
    rw [key,hm]
    ext v
    simp [mem_inter, and_comm]
  rw [h]
  cases ha : A.on u a <;> cases hb : A.on u b <;>
    simp [Finset.filter_insert,Finset.filter_singleton,ha,hb,hne]

lemma coded_private (u : V → Bool) :
    privateCover n q (A.coded rank (A.selected u)) ↔ A.constraints u := by
  constructor
  · intro hh
    refine ⟨?_,?_⟩
    · intro i a b hm
      have hp := A.private_end hm
      have hn : n ≤ A.numbered rank i a := Nat.le_of_not_gt (fun h => (A.numbered_lt_iff i a).mp h hp)
      have h := hh i _ hn (A.numbered_range rank i a)
      rw [A.coded_bucket,A.coded_card] at h
      exact (A.selected_mates u hm).mp h
    · intro i a hp hm
      have hn : n ≤ A.numbered rank i a := Nat.le_of_not_gt (fun h => (A.numbered_lt_iff i a).mp h hp)
      have h := hh i _ hn (A.numbered_range rank i a)
      rw [A.coded_bucket,A.coded_card] at h
      exact (A.selected_none u hp hm).mp h
  · rintro ⟨hs,hf⟩ i j hlow hhigh
    obtain ⟨a,hp,rfl⟩ := A.numbered_private_surject rank (i:=i) hlow hhigh
    rw [A.coded_bucket,A.coded_card]
    cases hm : A.mate i a with
    | none => exact (A.selected_none u hp hm).mpr (hf i a hp hm)
    | some b => exact (A.selected_mates u hm).mpr (hs i a b hm)

lemma coded_covers (u : V → Bool) (x : Finset (Port n)) :
    covers q (A.coded rank (A.selected u)) x ↔ A.constraints u ∧ A.output u = x := by
  rw [covers_iff (A.coded_legal rank) (A.coded_subset rank (subset_univ _)),
      A.coded_private,A.coded_output]

lemma coded_selected_injective :
    Function.Injective (fun u : V → Bool => A.coded rank (A.selected u)) := by
  intro u v he
  funext a
  have hx (z : V → Bool) : A.row rank a ∈ A.coded rank (A.selected z) ↔ A.on z a = true := by
    rw [coded,mem_image]
    constructor
    · rintro ⟨b,hb,he⟩
      rwa [A.row_injective rank he,mem_selected] at hb
    · intro h
      exact ⟨a,(A.mem_selected z a).mpr h,rfl⟩
  change A.coded rank (A.selected u) = A.coded rank (A.selected v) at he
  have h₁ := hx u
  have h₂ := hx v
  rw [he] at h₁
  have hh := h₁.symm.trans h₂
  cases hb : A.base a <;> cases hu : u a <;> cases hv : v a <;>
    simp_all [on]

lemma coded_selected_surject {W : Finset Triple} (hW : W ⊆ A.coded rank univ) :
    ∃ u : V → Bool, A.coded rank (A.selected u) = W := by
  let u : V → Bool := fun a => xor (A.base a) (decide (A.row rank a ∈ W))
  have he (a : V) : A.on u a = true ↔ A.row rank a ∈ W := by
    cases hB : A.base a <;> simp [on,u,hB]
  refine ⟨u,?_⟩
  ext t
  constructor
  · rintro ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact (he a).mp ((A.mem_selected u a).mp ha)
  · intro ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp (hW ht)
    exact mem_image.mpr ⟨a,(A.mem_selected u a).mpr ((he a).mpr ht),rfl⟩

def satisfying (x : Finset (Port n)) : Finset (V → Bool) :=
  univ.filter (fun u => A.constraints u ∧ A.output u = x)

lemma mem_satisfying {x : Finset (Port n)} {u : V → Bool} :
    u ∈ A.satisfying x ↔ A.constraints u ∧ A.output u = x := by simp [satisfying]

lemma coded_count (x : Finset (Port n)) : count q (A.coded rank univ) x = (A.satisfying x).card := by
  symm
  refine card_bij (fun u _ => A.coded rank (A.selected u)) ?_ ?_ ?_
  · intro u hu
    exact mem_filter.mpr ⟨mem_powerset.mpr (A.coded_subset rank (subset_univ _)),
      (A.coded_covers rank u x).mpr (A.mem_satisfying.mp hu)⟩
  · intro u _ v _ h
    exact A.coded_selected_injective rank h
  · intro W hW
    obtain ⟨hsub,hcov⟩ := mem_filter.mp hW
    obtain ⟨u,rfl⟩ := A.coded_selected_surject rank (mem_powerset.mp hsub)
    exact ⟨u,A.mem_satisfying.mpr ((A.coded_covers rank u x).mp hcov),rfl⟩

theorem number_board (c : Finset (Port n)) (hc : A.output (fun _ => false) = c)
    (hb : balanced c) :
    ∃ (q : Nat) (B : Finset Triple), q ≤ B.card ∧ B.card = Fintype.card V ∧ legal n q B ∧
      ∀ x, count q B x = (A.satisfying x).card := by
  let q := (A.privateKeys 0).card
  let rank (i : Fin 3) : (A.privateKeys i) ≃ Fin q :=
    (Fintype.equivFin _).trans (finCongr (by simpa using A.keys_balanced c hc hb i))
  let B := A.coded rank univ
  have hcard : B.card = Fintype.card V := by
    rw [A.coded_card,card_univ]
  refine ⟨q,B,?_ ,hcard,A.coded_legal rank,A.coded_count rank⟩
  rw [hcard]
  exact Finset.card_image_le.trans (Finset.card_le_univ _)

end
end PEqualNP.Outside.L_meta_61149.Board

namespace PEqualNP.Outside.L_meta_61149.Board

open Finset
open Classical

noncomputable section

variable {n : Nat}

structure Template (V : Type) where
  base : V → Bool
  exposed : Fin 3 → V → Bool
  mate : Fin 3 → V → Option V
  involution : ∀ i a b, mate i a = some b → mate i b = some a
  internal : ∀ i a b, mate i a = some b → exposed i a = false
  opposition : ∀ i a b, mate i a = some b → base a ≠ base b
  fixed : ∀ i a, exposed i a = false → mate i a = none → base a = true
  distinct : ∀ a b, ¬ ∀ i, mate i a = some b

def Template.bind {V : Type} (G : Template V) (ports : Fin 3 → V → Option (Fin n))
    (hport : ∀ i a, (ports i a).isSome = G.exposed i a)
    (hinj : ∀ i a b v, ports i a = some v → ports i b = some v → a = b) : Board n V where
  base := G.base
  port := ports
  mate := G.mate
  involution := fun {_ _ _} h => G.involution _ _ _ h
  private_end := by
    intro i a b h
    have he := (hport i a).trans (G.internal i a b h)
    cases hp : ports i a <;> simp_all
  opposition := fun {_ _ _} h => G.opposition _ _ _ h
  fixed := by
    intro i a hp hm
    have he : G.exposed i a = false := by rw [← hport, hp]; rfl
    exact G.fixed i a he hm
  injection := fun {_ _ _ _} h k => hinj _ _ _ _ h k
  distinct := G.distinct

def Template.strong {V : Type} (G : Template V) (i : Fin 3) (a : V) : Prop :=
  ∀ u : V → Bool,
    (∀ j b c, G.base b = true → G.mate j b = some c → (j,b) ≠ (i,a) → u b = u c) →
    ∀ b c, u b = u c

def pairExposed (c : Fin 3) (i : Fin 3) (_ : Bool) : Bool := decide (i = c)

def pairMate (c : Fin 3) (i : Fin 3) (v : Bool) : Option Bool :=
  if i = c then none else some (!v)

def pairTemplate (c : Fin 3) : Template Bool where
  base := id
  exposed := pairExposed c
  mate := pairMate c
  involution := by fin_cases c <;> decide +kernel
  internal := by fin_cases c <;> decide +kernel
  opposition := by fin_cases c <;> decide +kernel
  fixed := by fin_cases c <;> decide +kernel
  distinct := by fin_cases c <;> decide +kernel

def pairPorts (c : Fin 3) (p m : Fin n) (i : Fin 3) (a : Bool) : Option (Fin n) :=
  if i = c then some (if a then p else m) else none

def pairBoard (c : Fin 3) (p m : Fin n) (hne : p ≠ m) : Board n Bool :=
  (pairTemplate c).bind (pairPorts c p m)
    (fun i a => by by_cases h : i = c <;> simp [pairPorts,pairExposed,pairTemplate,h])
    (by
      intro i a b v ha hb
      by_cases h : i = c
      · cases a <;> cases b <;> simp_all [pairPorts,eq_comm]
      · simp [pairPorts,h] at ha)

def pairSwitch (c : Fin 3) (p m : Fin n) (hne : p ≠ m) : Switch n Bool where
  toBoard := pairBoard c p m hne
  unpinned := by
    intro i a
    by_cases h : i = c
    · exact Or.inl (by simp [pairBoard,Template.bind,pairPorts,h])
    · exact Or.inr (by simp [pairBoard,Template.bind,pairTemplate,pairMate,h])
  first := {
    color := c+1
    plus := true
    minus := false
    pos := rfl
    edge := by change pairMate c (c+1) true = some false; fin_cases c <;> decide +kernel
    connected := by change (pairTemplate c).strong (c+1) true; fin_cases c <;> unfold Template.strong <;> decide +kernel }
  second := {
    color := c+2
    plus := true
    minus := false
    pos := rfl
    edge := by change pairMate c (c+2) true = some false; fin_cases c <;> decide +kernel
    connected := by change (pairTemplate c).strong (c+2) true; fin_cases c <;> unfold Template.strong <;> decide +kernel }
  two_colors := by change c+1 ≠ c+2; fin_cases c <;> decide +kernel

lemma pair_boundary (c : Fin 3) (p m : Fin n) (ne : p ≠ m) :
    (pairSwitch c p m ne).toBoard.boundary = {(c,p),(c,m)} := by
  ext ⟨i,v⟩
  simp only [mem_boundary,mem_insert,mem_singleton,Prod.mk.injEq]
  change (∃ a : Bool, pairPorts c p m i a = some v) ↔ _
  by_cases h : i = c
  · subst i
    constructor
    · rintro ⟨a,ha⟩
      cases a <;> simp_all [pairPorts,eq_comm]
    · rintro (⟨_,rfl⟩ | ⟨_,rfl⟩)
      · exact ⟨true,by simp [pairPorts]⟩
      · exact ⟨false,by simp [pairPorts]⟩
  · simp [pairPorts,h]

lemma pair_output (c : Fin 3) (p m : Fin n) (ne : p ≠ m) :
    (pairSwitch c p m ne).toBoard.output (fun _ => false) = {(c,p)} := by
  ext ⟨i,v⟩
  simp only [mem_output,mem_singleton,Prod.mk.injEq]
  change (∃ a : Bool, xor a false = true ∧ pairPorts c p m i a = some v) ↔ _
  by_cases h : i = c
  · subst i
    simp [pairPorts,eq_comm]
  · simp [pairPorts,h]

def triTag (i a : Fin 3) : Bool := if i = 0 then decide (a = 0) else decide (a = 2)

def triMate (i a : Fin 3) : Option (Fin 3) :=
  if i = 0 then
    if a = 1 then some 2 else if a = 2 then some 1 else none
  else
    if a = 0 then some 1 else if a = 1 then some 0 else none

def triBase (reverse : Bool) (a : Fin 3) : Bool := xor (decide (a ≠ 1)) reverse

def triTemplate (reverse : Bool) : Template (Fin 3) where
  base := triBase reverse
  exposed := triTag
  mate := triMate
  involution := by decide +kernel
  internal := by decide +kernel
  opposition := by cases reverse <;> decide +kernel
  fixed := by cases reverse <;> decide +kernel
  distinct := by decide +kernel

def triPorts (p : Fin 3 → Fin n) (i a : Fin 3) : Option (Fin n) :=
  if triTag i a then some (p i) else none

def triBoard (p : Fin 3 → Fin n) (reverse : Bool) : Board n (Fin 3) :=
  (triTemplate reverse).bind (triPorts p)
    (fun i a => by cases h : triTag i a <;> simp [triPorts,triTemplate,h])
    (by
      intro i a b v ha hb
      have ht : triTag i a = true := by cases h : triTag i a <;> simp_all [triPorts]
      have hs : triTag i b = true := by cases h : triTag i b <;> simp_all [triPorts]
      exact (show ∀ (i a b : Fin 3), triTag i a = true → triTag i b = true → a = b by decide +kernel)
        i a b ht hs)

def triSwitch (p : Fin 3 → Fin n) (r : Bool) : Switch n (Fin 3) where
  toBoard := triBoard p r
  unpinned := by
    intro i a
    have h := (show ∀ i a, triTag i a = true ∨ triMate i a ≠ none by decide +kernel) i a
    exact h.imp_left (fun ht => by simp [triBoard,Template.bind,triPorts,ht])
  first := {
    color := 1
    plus := if r then 1 else 0
    minus := if r then 0 else 1
    pos := by change triBase r _ = true; cases r <;> decide +kernel
    edge := by change triMate 1 _ = _; cases r <;> decide +kernel
    connected := by change (triTemplate r).strong 1 _; cases r <;> unfold Template.strong <;> decide +kernel }
  second := {
    color := 2
    plus := if r then 1 else 0
    minus := if r then 0 else 1
    pos := by change triBase r _ = true; cases r <;> decide +kernel
    edge := by change triMate 2 _ = _; cases r <;> decide +kernel
    connected := by change (triTemplate r).strong 2 _; cases r <;> unfold Template.strong <;> decide +kernel }
  two_colors := by change (1 : Fin 3) ≠ 2; decide

lemma tri_boundary (p : Fin 3 → Fin n) (r : Bool) :
    (triSwitch p r).toBoard.boundary = (univ : Finset (Fin 3)).image (fun i => (i,p i)) := by
  ext ⟨i,v⟩
  simp only [mem_boundary,mem_image,mem_univ,true_and,Prod.mk.injEq]
  change (∃ a, triPorts p i a = some v) ↔ _
  constructor
  · rintro ⟨a,ha⟩
    by_cases h : triTag i a = true
    · exact ⟨i,rfl,by simpa [triPorts,h] using ha⟩
    · simp [triPorts,h] at ha
  · rintro ⟨j,rfl,rfl⟩
    obtain ⟨a,ha⟩ := (show ∀ i, ∃ a, triTag i a = true by decide +kernel) j
    exact ⟨a,by simp [triPorts,ha]⟩

lemma tri_output (p : Fin 3 → Fin n) (r : Bool) :
    (triSwitch p r).toBoard.output (fun _ => false) =
      if r then ∅ else (univ : Finset (Fin 3)).image (fun i => (i,p i)) := by
  ext ⟨i,v⟩
  have ht := (show ∀ i a, triTag i a = true → triBase r a = !r by cases r <;> decide +kernel)
  cases h : r
  · rw [h] at ht
    simp only [h,Bool.false_eq_true,ite_false]
    rw [← tri_boundary p false]
    simp only [mem_output,mem_boundary]
    change (∃ a, xor (triBase false a) false = true ∧ triPorts p i a = some v) ↔
      (∃ a, triPorts p i a = some v)
    constructor
    · rintro ⟨a,_,ha⟩
      exact ⟨a,ha⟩
    · rintro ⟨a,ha⟩
      have he : triTag i a = true := by cases hS : triTag i a <;> simp_all [triPorts]
      exact ⟨a,by simpa using ht i a he,ha⟩
  · rw [h] at ht
    simp only [h,ite_true,notMem_empty,iff_false,mem_output]
    change ¬ ∃ a, xor (triBase true a) false = true ∧ triPorts p i a = some v
    rintro ⟨a,ha,hp⟩
    have he : triTag i a = true := by cases hS : triTag i a <;> simp_all [triPorts]
    simpa [ht i a he] using ha

def silentMate (i : Fin 3) (a : Fin 4) : Option (Fin 4) :=
  if i = 1 then some (3-a) else some (a+2)

def silentBase (a : Fin 4) : Bool := decide (a.val < 2)

def silentTemplate : Template (Fin 4) where
  base := silentBase
  exposed := fun _ _ => false
  mate := silentMate
  involution := by decide +kernel
  internal := by decide +kernel
  opposition := by decide +kernel
  fixed := by decide +kernel
  distinct := by decide +kernel

def silentBoard (n : Nat) : Board n (Fin 4) :=
  silentTemplate.bind (fun _ _ => none) (by intros; rfl) (by simp)

def silentSwitch (n : Nat) : Switch n (Fin 4) where
  toBoard := silentBoard n
  unpinned := by change ∀ (i : Fin 3) (a : Fin 4), none ≠ (none : Option (Fin n)) ∨ silentMate i a ≠ none
                 intro i a; exact Or.inr (by unfold silentMate; split <;> simp)
  first := {
    color := 0, plus := 0, minus := 2, pos := rfl, edge := rfl
    connected := by change silentTemplate.strong 0 0; unfold Template.strong; decide +kernel }
  second := {
    color := 2, plus := 0, minus := 2, pos := rfl, edge := rfl
    connected := by change silentTemplate.strong 2 0; unfold Template.strong; decide +kernel }
  two_colors := by change (0 : Fin 3) ≠ 2; decide

@[simp] lemma silent_output (n : Nat) (u : Fin 4 → Bool) :
    (silentBoard n).output u = ∅ := by
  ext p
  simp [silentBoard,Template.bind,output]

@[simp] lemma silent_boundary (n : Nat) : (silentBoard n).boundary = ∅ := by
  ext p
  simp [silentBoard,Template.bind,boundary]

def forcedBoard (S : Finset (Port n)) : Board n S where
  base := fun _ => true
  port := fun i a => if a.val.1 = i then some a.val.2 else none
  mate := fun _ _ => none
  involution := by simp
  private_end := by simp
  opposition := by simp
  fixed := by simp
  injection := by
    intro i a b v ha hb
    by_cases ha' : a.val.1 = i <;> by_cases hb' : b.val.1 = i
    · simp [ha'] at ha
      simp [hb'] at hb
      exact Subtype.ext (Prod.ext (ha'.trans hb'.symm) (ha.trans hb.symm))
    all_goals simp_all
  distinct := by intro a b h; have hh := h 0; simp at hh

lemma forced_unique (S : Finset (Port n)) (u : S → Bool) (hu : (forcedBoard S).constraints u) :
    u = fun _ => false := by
  funext a
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, a.val.1 ≠ i := by
    by_cases h : a.val.1 = 0
    · exact ⟨1,by rw [h]; decide⟩
    · exact ⟨0,h⟩
  exact hu.2 i a (by simp [forcedBoard,hi]) rfl

lemma forced_output (S : Finset (Port n)) :
    (forcedBoard S).output (fun _ => false) = S := by
  ext ⟨i,v⟩
  simp only [mem_output,forcedBoard,on,Bool.xor_false,true_and]
  constructor
  · rintro ⟨a,ha⟩
    by_cases he : a.val.1 = i
    · have hv : a.val.2 = v := by simpa [he] using ha
      have hae : a.val = (i,v) := Prod.ext he hv
      exact hae ▸ a.property
    · simp [he] at ha
  · intro h
    exact ⟨⟨(i,v),h⟩,by simp⟩

lemma forced_boundary (S : Finset (Port n)) : (forcedBoard S).boundary = S := by
  calc
    _ = (forcedBoard S).output (fun _ => false) := by
      ext p
      simp only [mem_boundary,mem_output]
      change (∃ a : S, (forcedBoard S).port p.1 a = some p.2) ↔
        (∃ a : S, xor true false = true ∧ (forcedBoard S).port p.1 a = some p.2)
      simp
    _ = S := forced_output S

end
end PEqualNP.Outside.L_meta_61149.Board

namespace PEqualNP.Outside.L_meta_61149.Board

open Finset
open Classical

noncomputable section

variable {n : Nat} {U V : Type}

def joinWith (A : Switch n U) (B : Switch n V)
    (e g : A.toBoard.Connector) (f : B.toBoard.Connector) (hg : g.color ≠ e.color)
    (hd : ∀ i a b v, A.toBoard.port i a = some v → B.toBoard.port i b = some v → False)
    (hf : f.color = e.color) : Switch n (U ⊕ V) where
  toBoard := splice e f hd hf
  unpinned := splice_noPins e f hd hf A.unpinned B.unpinned
  first := splice_connector e f hd hf
  second := retained_connector e f hd hf g hg
  two_colors := hg.symm

lemma sum_boundary [Fintype U] [Fintype V] (A : Board n U) (B : Board n V)
    (C : Board n (U ⊕ V))
    (h₁ : ∀ i a, C.port i (Sum.inl a) = A.port i a)
    (h₂ : ∀ i b, C.port i (Sum.inr b) = B.port i b) :
    C.boundary = A.boundary ∪ B.boundary := by
  ext p
  simp only [mem_boundary,mem_union]
  constructor
  · rintro ⟨a | b,h⟩
    · exact Or.inl ⟨a,(h₁ p.1 a).symm.trans h⟩
    · exact Or.inr ⟨b,(h₂ p.1 b).symm.trans h⟩
  · rintro (⟨a,h⟩ | ⟨b,h⟩)
    · exact ⟨Sum.inl a,(h₁ p.1 a).trans h⟩
    · exact ⟨Sum.inr b,(h₂ p.1 b).trans h⟩

lemma sum_output [Fintype U] [Fintype V] (A : Board n U) (B : Board n V)
    (C : Board n (U ⊕ V))
    (h₁ : ∀ i a, C.port i (Sum.inl a) = A.port i a)
    (h₂ : ∀ i b, C.port i (Sum.inr b) = B.port i b)
    (hb₁ : ∀ a, C.base (Sum.inl a) = A.base a)
    (hb₂ : ∀ b, C.base (Sum.inr b) = B.base b)
    (u : U ⊕ V → Bool) :
    C.output u = A.output (fun a => u (Sum.inl a)) ∪ B.output (fun b => u (Sum.inr b)) := by
  ext p
  simp only [mem_output,mem_union,on]
  constructor
  · rintro ⟨a | b,hs,h⟩
    · rw [h₁] at h
      rw [hb₁] at hs
      exact Or.inl ⟨a,hs,h⟩
    · rw [h₂] at h
      rw [hb₂] at hs
      exact Or.inr ⟨b,hs,h⟩
  · rintro (⟨a,hs,h⟩ | ⟨b,hs,h⟩)
    · exact ⟨Sum.inl a,by simpa only [hb₁] using hs,(h₁ p.1 a).trans h⟩
    · exact ⟨Sum.inr b,by simpa only [hb₂] using hs,(h₂ p.1 b).trans h⟩

lemma choose_common (a b c d : Fin 3) (h₁ : a ≠ b) (h₂ : c ≠ d) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  exact (show ∀ (a b c d : Fin 3), a ≠ b → c ≠ d → a = c ∨ a = d ∨ b = c ∨ b = d by
    decide +kernel) a b c d h₁ h₂

lemma join_switches [Fintype U] [Fintype V] (A : Switch n U) (B : Switch n V)
    (hd : Disjoint A.toBoard.boundary B.toBoard.boundary) :
    ∃ S : Switch n (U ⊕ V),
      S.toBoard.boundary = A.toBoard.boundary ∪ B.toBoard.boundary ∧
      S.toBoard.output (fun _ => false) =
        A.toBoard.output (fun _ => false) ∪ B.toBoard.output (fun _ => false) := by
  have hi (i : Fin 3) (a : U) (b : V) (v : Fin n)
      (ha : A.toBoard.port i a = some v) (hb : B.toBoard.port i b = some v) : False := by
    have ha' : (i,v) ∈ A.toBoard.boundary := mem_boundary.mpr ⟨a,ha⟩
    have hb' : (i,v) ∈ B.toBoard.boundary := mem_boundary.mpr ⟨b,hb⟩
    exact disjoint_left.mp hd ha' hb'
  have build (e g : A.toBoard.Connector) (f : B.toBoard.Connector)
      (hg : g.color ≠ e.color) (hf : f.color = e.color) :
      ∃ S : Switch n (U ⊕ V),
        S.toBoard.boundary = A.toBoard.boundary ∪ B.toBoard.boundary ∧
        S.toBoard.output (fun _ => false) =
          A.toBoard.output (fun _ => false) ∪ B.toBoard.output (fun _ => false) := by
    let R := joinWith A B e g f hg hi hf
    refine ⟨R,sum_boundary _ _ _ (fun _ _ => rfl) (fun _ _ => rfl),?_⟩
    exact sum_output _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _
  rcases choose_common A.first.color A.second.color B.first.color B.second.color
      A.two_colors B.two_colors with h | h | h | h
  · exact build A.first A.second B.first A.two_colors.symm h.symm
  · exact build A.first A.second B.second A.two_colors.symm h.symm
  · exact build A.second A.first B.first A.two_colors h.symm
  · exact build A.second A.first B.second A.two_colors h.symm

def colorCard (P : Finset (Port n)) (i : Fin 3) : Nat :=
  (P.filter (fun p => p.1 = i)).card

def difference (P M : Finset (Port n)) : Prop :=
  ∀ i : Fin 3, colorCard P i + colorCard M 0 = colorCard M i + colorCard P 0

lemma difference_symm {P M : Finset (Port n)} (h : difference P M) : difference M P := fun i => (h i).symm

def realized (P M : Finset (Port n)) : Prop :=
  ∃ (X : Type) (fin : Fintype X) (A : Switch n X),
    @Board.boundary n X fin A.toBoard = P ∪ M ∧
      @Board.output n X fin A.toBoard (fun _ => false) = P ∧
      @Fintype.card X fin = P.card + M.card

lemma combine_realized {P M Q N : Finset (Port n)} (hp : realized P M) (hq : realized Q N)
    (hd : Disjoint (P ∪ M) (Q ∪ N)) : realized (P ∪ Q) (M ∪ N) := by
  obtain ⟨U,fU,A,ha,hpa,hca⟩ := hp
  obtain ⟨V,fV,B,hb,hpb,hcb⟩ := hq
  letI : Fintype U := fU
  letI : Fintype V := fV
  have dis : Disjoint A.toBoard.boundary B.toBoard.boundary := by rw [ha,hb]; exact hd
  obtain ⟨C,hbnd,hout⟩ := join_switches A B dis
  refine ⟨U ⊕ V,inferInstance,C,?_ ,?_ ,?_⟩
  · rw [hbnd,ha,hb]
    ext p
    simp only [mem_union]
    tauto
  · rw [hout,hpa,hpb]
  · have hP : Disjoint P Q := hd.mono subset_union_left subset_union_left
    have hM : Disjoint M N := hd.mono subset_union_right subset_union_right
    rw [Fintype.card_sum,hca,hcb,card_union_of_disjoint hP,card_union_of_disjoint hM]
    omega

lemma color_subset_split {P Q : Finset (Port n)} (h : Q ⊆ P) (i : Fin 3) :
    colorCard P i = colorCard (P \ Q) i + colorCard Q i := by
  have he : (P.filter (fun p => p.1 = i)) =
       ((P \ Q).filter (fun p => p.1 = i)) ∪ (Q.filter (fun p => p.1 = i)) := by
    rw [← filter_union,sdiff_union_of_subset h]
  unfold colorCard
  rw [he,card_union_of_disjoint]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_left

lemma difference_rest {P M Q N : Finset (Port n)} (hp : Q ⊆ P) (hm : N ⊆ M)
    (wa : difference P M) (wb : difference Q N) : difference (P \ Q) (M \ N) := by
  intro i
  have h₁ := wa i
  have h₂ := wb i
  rw [color_subset_split hp i,color_subset_split hm i,
      color_subset_split hp 0,color_subset_split hm 0] at h₁
  omega

lemma difference_pair (i : Fin 3) (p m : Fin n) :
    difference {(i,p)} {(i,m)} := by
  intro j
  have h (k : Fin 3) : colorCard ({(i,p)} : Finset (Port n)) k = colorCard ({(i,m)} : Finset (Port n)) k := by
    by_cases hk : i = k <;> simp [colorCard,Finset.filter_singleton,hk]
  rw [h j,h 0]

def portTriple (p : Fin 3 → Fin n) : Finset (Port n) :=
  (univ : Finset (Fin 3)).image (fun i => (i,p i))

lemma in_portTriple (p : Fin 3 → Fin n) (i : Fin 3) : (i,p i) ∈ portTriple p :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma color_of_portTriple (p : Fin 3 → Fin n) (i : Fin 3) :
    colorCard (portTriple p) i = 1 := by
  have h : (portTriple p).filter (fun q => q.1 = i) = {(i,p i)} := by
    ext ⟨j,v⟩
    simp only [portTriple,mem_filter,mem_image,mem_univ,true_and,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a,rfl,rfl⟩,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨he,hv⟩
      subst j
      exact ⟨⟨i,rfl,hv.symm⟩,rfl⟩
  simp [colorCard,h]

lemma difference_triple (p : Fin 3 → Fin n) : difference (portTriple p) ∅ := by
  intro i
  rw [color_of_portTriple,color_of_portTriple]
  simp [colorCard]

lemma card_portTriple (p : Fin 3 → Fin n) : (portTriple p).card = 3 := by
  rw [portTriple,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ,Fintype.card_fin]

lemma realized_pair (i : Fin 3) (p m : Fin n) (h : p ≠ m) :
    realized {(i,p)} {(i,m)} := by
  refine ⟨Bool,inferInstance,pairSwitch i p m h,pair_boundary _ _ _ _,pair_output _ _ _ _,?_⟩
  simp

lemma realized_triple (p : Fin 3 → Fin n) : realized (portTriple p) ∅ := by
  refine ⟨Fin 3,inferInstance,triSwitch p false,?_ ,?_ ,?_⟩
  · simpa [portTriple] using tri_boundary p false
  · simpa [portTriple] using tri_output p false
  · simp [card_portTriple]

lemma realized_triple_neg (p : Fin 3 → Fin n) : realized ∅ (portTriple p) := by
  refine ⟨Fin 3,inferInstance,triSwitch p true,?_ ,?_ ,?_⟩
  · simpa [portTriple] using tri_boundary p true
  · simpa using tri_output p true
  · simp [card_portTriple]

lemma color_positive {P : Finset (Port n)} {i : Fin 3} :
    0 < colorCard P i ↔ ∃ v : Fin n, (i,v) ∈ P := by
  rw [colorCard,card_pos]
  constructor
  · rintro ⟨⟨j,v⟩,h⟩
    obtain ⟨hp,he⟩ := mem_filter.mp h
    change j = i at he
    exact ⟨v,he ▸ hp⟩
  · rintro ⟨v,h⟩
    exact ⟨(i,v),mem_filter.mpr ⟨h,rfl⟩⟩

lemma all_colors_if_unmixed {P M : Finset (Port n)} (hd : difference P M)
    (hno : ∀ i, colorCard P i = 0 ∨ colorCard M i = 0)
    (hp : P.Nonempty) : ∀ i, 0 < colorCard P i := by
  obtain ⟨⟨j,v⟩,hv⟩ := hp
  have hpj := color_positive.mpr ⟨v,hv⟩
  have hmj := (hno j).resolve_left (Nat.ne_of_gt hpj)
  intro i
  have hj := hd j
  have hi := hd i
  omega

theorem realize_nonempty {P M : Finset (Port n)} (hd : Disjoint P M)
    (hb : difference P M) (hne : (P ∪ M).Nonempty) : realized P M := by
  suffices h : ∀ k (P M : Finset (Port n)), P.card + M.card = k →
      Disjoint P M → difference P M → (P ∪ M).Nonempty → realized P M by
    exact h _ P M rfl hd hb hne
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P M hK hdis hbal hn
    have extend (Q N : Finset (Port n)) (hq : Q ⊆ P) (hN : N ⊆ M)
        (hdiff : difference Q N) (hpos : 0 < Q.card + N.card) (hr : realized Q N) :
        realized P M := by
      let P' := P \ Q
      let M' := M \ N
      have h₁ : Q ∪ P' = P := by rw [union_comm]; exact sdiff_union_of_subset hq
      have h₂ : N ∪ M' = M := by rw [union_comm]; exact sdiff_union_of_subset hN
      by_cases hrest : (P' ∪ M').Nonempty
      · have hleft := (card_sdiff_of_subset hq)
        have hright := (card_sdiff_of_subset hN)
        have hlt : P'.card + M'.card < k := by
          dsimp [P',M']
          have hle₁ := card_le_card hq
          have hle₂ := card_le_card hN
          omega
        have hdis' : Disjoint P' M' := hdis.mono sdiff_subset sdiff_subset
        have hd' := difference_rest hq hN hbal hdiff
        have hR := ih _ hlt P' M' rfl hdis' hd' hrest
        have hD : Disjoint (Q ∪ N) (P' ∪ M') := by
          rw [disjoint_left]
          intro p hp ht
          rcases mem_union.mp hp with h | h <;> rcases mem_union.mp ht with h' | h'
          · exact (mem_sdiff.mp h').2 h
          · exact disjoint_left.mp hdis (hq h) (mem_sdiff.mp h').1
          · exact disjoint_left.mp hdis (mem_sdiff.mp h').1 (hN h)
          · exact (mem_sdiff.mp h').2 h
        simpa only [h₁,h₂] using combine_realized hr hR hD
      · have hp' : P' = ∅ := by
          apply not_nonempty_iff_eq_empty.mp
          rintro ⟨p,hp⟩
          exact hrest ⟨p,mem_union_left _ hp⟩
        have hm' : M' = ∅ := by
          apply not_nonempty_iff_eq_empty.mp
          rintro ⟨p,hp⟩
          exact hrest ⟨p,mem_union_right _ hp⟩
        have hp : Q = P := by simpa only [hp',union_empty] using h₁
        have hm : N = M := by simpa only [hm',union_empty] using h₂
        simpa only [hp,hm] using hr
    by_cases hmixed : ∃ (i : Fin 3) (p m : Fin n), (i,p) ∈ P ∧ (i,m) ∈ M
    · obtain ⟨i,p,m,hp,hm⟩ := hmixed
      have hh : p ≠ m := fun he => disjoint_left.mp hdis hp (he ▸ hm)
      exact extend {(i,p)} {(i,m)} (singleton_subset_iff.mpr hp) (singleton_subset_iff.mpr hm)
        (difference_pair i p m) (by simp) (realized_pair i p m hh)
    · have hno (i : Fin 3) : colorCard P i = 0 ∨ colorCard M i = 0 := by
        by_contra ha
        push_neg at ha
        obtain ⟨p,hp⟩ := color_positive.mp (Nat.pos_of_ne_zero ha.1)
        obtain ⟨m,hm⟩ := color_positive.mp (Nat.pos_of_ne_zero ha.2)
        exact hmixed ⟨i,p,m,hp,hm⟩
      by_cases hp : P.Nonempty
      · have ha := all_colors_if_unmixed hbal hno hp
        let p (i : Fin 3) : Fin n := Classical.choose (color_positive.mp (ha i))
        have hsub : portTriple p ⊆ P := by
          intro t ht
          obtain ⟨i,_,rfl⟩ := mem_image.mp ht
          exact Classical.choose_spec (color_positive.mp (ha i))
        exact extend (portTriple p) ∅ hsub (empty_subset _) (difference_triple p)
          (by simp [card_portTriple]) (realized_triple p)
      · have hm : M.Nonempty := by
          obtain ⟨p,ht⟩ := hn
          exact ⟨p,(mem_union.mp ht).resolve_left (fun h => hp ⟨p,h⟩)⟩
        have ha := all_colors_if_unmixed (difference_symm hbal) (fun i => (hno i).symm) hm
        let p (i : Fin 3) : Fin n := Classical.choose (color_positive.mp (ha i))
        have hsub : portTriple p ⊆ M := by
          intro t ht
          obtain ⟨i,_,rfl⟩ := mem_image.mp ht
          exact Classical.choose_spec (color_positive.mp (ha i))
        exact extend ∅ (portTriple p) (empty_subset _) hsub (difference_symm (difference_triple p))
          (by simp [card_portTriple]) (realized_triple_neg p)

end
end PEqualNP.Outside.L_meta_61149.Board

namespace PEqualNP.Outside.L_meta_61149.Board

open Finset
open scoped BigOperators
open Classical

noncomputable section

variable {n : Nat} {V U : Type}

section Tagged

variable {I : Type} {S : I → Type} (A : ∀ i : I, Board n (S i))

def separatedPorts : Prop :=
  ∀ j k : I, j ≠ k → ∀ i a b v, (A j).port i a = some v → (A k).port i b = some v → False

def tagged (hd : separatedPorts A) : Board n (Sigma S) where
  base := fun a => (A a.1).base a.2
  port := fun i a => (A a.1).port i a.2
  mate := fun i a => ((A a.1).mate i a.2).map (Sigma.mk a.1)
  involution := by
    rintro i ⟨j,a⟩ b h
    obtain ⟨b',hb,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [(A j).involution hb]
  private_end := by
    rintro i ⟨j,a⟩ b h
    obtain ⟨_,hb,_⟩ := Option.map_eq_some_iff.mp h
    exact (A j).private_end hb
  opposition := by
    rintro i ⟨j,a⟩ b h
    obtain ⟨b',hb,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (A j).opposition hb
  fixed := by
    rintro i ⟨j,a⟩ hp hm
    exact (A j).fixed hp (by simpa using hm)
  injection := by
    rintro i ⟨j,a⟩ ⟨k,b⟩ v ha hb
    by_cases he : j = k
    · subst k
      exact congrArg (Sigma.mk j) ((A j).injection ha hb)
    · exact (hd j k he i a b v ha hb).elim
  distinct := by
    rintro ⟨j,a⟩ b h
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp (h 0)
    exact (A j).distinct a c (fun i => by
      have he := h i
      simpa [Option.map_eq_some_iff] using he)

lemma tagged_constraints (hd : separatedPorts A) (u : Sigma S → Bool) :
    (tagged A hd).constraints u ↔ ∀ j, (A j).constraints (fun a => u ⟨j,a⟩) := by
  constructor
  · intro hu j
    refine ⟨?_,?_⟩
    · intro i a b hm
      apply hu.1 i ⟨j,a⟩ ⟨j,b⟩
      simp [tagged,hm]
    · intro i a hp hm
      apply hu.2 i ⟨j,a⟩ hp
      simp [tagged,hm]
  · intro hc
    refine ⟨?_,?_⟩
    · rintro i ⟨j,a⟩ b hm
      obtain ⟨b',h,rfl⟩ := Option.map_eq_some_iff.mp hm
      exact (hc j).1 i a b' h
    · rintro i ⟨j,a⟩ hp hm
      exact (hc j).2 i a hp (by simpa [tagged] using hm)

lemma tagged_output [Fintype I] [∀ j, Fintype (S j)]
    (hd : separatedPorts A) (u : Sigma S → Bool) (p : Port n) :
    p ∈ (tagged A hd).output u ↔ ∃ j, p ∈ (A j).output (fun a => u ⟨j,a⟩) := by
  simp only [mem_output,tagged,on]
  constructor
  · rintro ⟨⟨j,a⟩,h,k⟩
    exact ⟨j,a,h,k⟩
  · rintro ⟨j,a,h,k⟩
    exact ⟨⟨j,a⟩,h,k⟩

lemma tagged_boundary [Fintype I] [∀ j, Fintype (S j)] (hd : separatedPorts A) (p : Port n) :
    p ∈ (tagged A hd).boundary ↔ ∃ j, p ∈ (A j).boundary := by
  simp only [mem_boundary,tagged]
  constructor
  · rintro ⟨⟨j,a⟩,h⟩
    exact ⟨j,a,h⟩
  · rintro ⟨j,a,h⟩
    exact ⟨⟨j,a⟩,h⟩

end Tagged

lemma sum_constraints {A : Board n U} {B : Board n V}
    (hd : ∀ i a b v, A.port i a = some v → B.port i b = some v → False)
    (u : U ⊕ V → Bool) :
    (A.sum B hd).constraints u ↔ A.constraints (fun a => u (Sum.inl a)) ∧
      B.constraints (fun b => u (Sum.inr b)) := by
  constructor
  · intro hu
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro i a b he
      exact hu.1 i (Sum.inl a) (Sum.inl b) (by simp [sum,he])
    · intro i a hp hm
      exact hu.2 i (Sum.inl a) hp (by simp [sum,hm])
    · intro i a b he
      exact hu.1 i (Sum.inr a) (Sum.inr b) (by simp [sum,he])
    · intro i a hp hm
      exact hu.2 i (Sum.inr a) hp (by simp [sum,hm])
  · rintro ⟨h₁,h₂⟩
    refine ⟨?_,?_⟩
    · rintro i (a | a) (b | b) he <;> simp [sum,Option.map_eq_some_iff] at he
      · exact h₁.1 i a b he
      · exact h₂.1 i a b he
    · rintro i (a | a) hp hm
      · exact h₁.2 i a hp (by simpa [sum] using hm)
      · exact h₂.2 i a hp (by simpa [sum] using hm)

lemma disjoint_ends {A : Board n U} {B : Board n V} [Fintype U] [Fintype V]
    (h : Disjoint A.boundary B.boundary) (i : Fin 3) (a : U) (b : V) (v : Fin n)
    (ha : A.port i a = some v) (hb : B.port i b = some v) : False := by
  have ha' : (i,v) ∈ A.boundary := mem_boundary.mpr ⟨a,ha⟩
  have hb' : (i,v) ∈ B.boundary := mem_boundary.mpr ⟨b,hb⟩
  exact disjoint_left.mp h ha' hb'

lemma delta_card (c d : Finset (Port n)) (i : Fin 3) :
    colorCard (flip c d) i + colorCard (d ∩ c) i =
      colorCard c i + colorCard (d \ c) i := by
  have hsubset : d ∩ c ⊆ c := inter_subset_right
  have hsplit := color_subset_split hsubset i
  have hs : c \ (d ∩ c) = c \ d := by
    ext p
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [hs] at hsplit
  have hw : (flip c d).filter (fun p => p.1 = i) =
      ((c \ d).filter (fun p => p.1 = i)) ∪ ((d \ c).filter (fun p => p.1 = i)) := by
    rw [← filter_union,flip]
  have hdis : Disjoint ((c \ d).filter (fun p => p.1 = i)) ((d \ c).filter (fun p => p.1 = i)) := by
    rw [disjoint_left]
    simp only [mem_filter,mem_sdiff]
    tauto
  have hcard : colorCard (flip c d) i = colorCard (c \ d) i + colorCard (d \ c) i := by
    unfold colorCard
    rw [hw,card_union_of_disjoint hdis]
  omega

lemma delta_difference {c d : Finset (Port n)} (hc : balanced c) (hd : balanced (flip c d)) :
    difference (d ∩ c) (d \ c) := by
  intro i
  have h₁ := delta_card c d i
  have h₀ := delta_card c d 0
  have h₂ : colorCard c i = colorCard c 0 := hc i
  have h₃ : colorCard (flip c d) i = colorCard (flip c d) 0 := hd i
  omega

lemma delta_split (c d : Finset (Port n)) : d ∩ c ∪ (d \ c) = d := by
  ext p
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

lemma delta_disjoint (c d : Finset (Port n)) : Disjoint (d ∩ c) (d \ c) := by
  rw [disjoint_left]
  simp only [mem_inter,mem_sdiff]
  tauto

lemma flip_delta (c d : Finset (Port n)) : flip (d ∩ c) d = d \ c := by
  ext p
  simp only [mem_flip,mem_inter,mem_sdiff]
  tauto

end
end PEqualNP.Outside.L_meta_61149.Board

namespace PEqualNP.Outside.L_meta_61149

open Finset
open scoped BigOperators
open Classical Board

noncomputable section

variable {n : Nat}

lemma support_disjoint {F : Finset (Finset (Port n))} (hF : shape F)
    {d e : ↥F} (h : d ≠ e) : Disjoint d.val e.val :=
  hF.2 d.val d.property e.val e.property (fun he => h (Subtype.ext he))

lemma port_pattern {c : Finset (Port n)} {F J : Finset (Finset (Port n))}
    (hF : shape F) (hJ : J ⊆ F) (p : Port n) :
    (p ∈ c \ F.biUnion id ∨
      ∃ d : ↥F, p ∈ (if d.val ∈ J then d.val \ c else d.val ∩ c)) ↔
      p ∈ flip c (J.biUnion id) := by
  by_cases h : p ∈ F.biUnion id
  · obtain ⟨d,hd,hpd⟩ := mem_biUnion.mp h
    have hpd' : p ∈ d := hpd
    have uniq (v : Finset (Port n)) (hv : v ∈ F) (hpv : p ∈ v) : v = d := by
      by_contra hne
      exact disjoint_left.mp (hF.2 v hv d hd hne) hpv hpd
    have hMem : p ∈ J.biUnion id ↔ d ∈ J := by
      constructor
      · intro hpm
        obtain ⟨v,hv,hpv⟩ := mem_biUnion.mp hpm
        rwa [← uniq v (hJ hv) hpv]
      · intro hdJ
        exact mem_biUnion.mpr ⟨d,hdJ,hpd⟩
    have hs : (∃ v : ↥F, p ∈ (if v.val ∈ J then v.val \ c else v.val ∩ c)) ↔
        p ∈ (if d ∈ J then d \ c else d ∩ c) := by
      constructor
      · rintro ⟨v,hv⟩
        have hmv : p ∈ v.val := by
          split at hv
          · exact (mem_sdiff.mp hv).1
          · exact (mem_inter.mp hv).1
        rwa [← uniq v.val v.property hmv]
      · exact fun hv => ⟨⟨d,hd⟩,hv⟩
    rw [hs,mem_flip,hMem]
    by_cases hj : d ∈ J <;> simp [h,hj,hpd']
  · have hn : ¬ (∃ v : ↥F, p ∈ (if v.val ∈ J then v.val \ c else v.val ∩ c)) := by
      rintro ⟨v,hv⟩
      apply h
      refine mem_biUnion.mpr ⟨v.val,v.property,?_⟩
      split at hv
      · exact (mem_sdiff.mp hv).1
      · exact (mem_inter.mp hv).1
    have hn' : p ∉ J.biUnion id := by
      intro h'
      obtain ⟨d,hd,hpd⟩ := mem_biUnion.mp h'
      exact h (mem_biUnion.mpr ⟨d,hJ hd,hpd⟩)
    simp [h,hn,hn',mem_flip]

theorem reverse (c : Finset (Port n)) (F : Finset (Finset (Port n))) (k : Nat)
    (hF : shape F) (hc : balanced c) (hFlip : ∀ d ∈ F, balanced (flip c d)) :
    ∃ (q : Nat) (B : Finset Triple), q ≤ B.card ∧ B.card ≤ 3*n+4*k ∧ legal n q B ∧
      ∀ x : Finset (Port n), count q B x =
        if ∃ J ∈ F.powerset, x = flip c (J.biUnion id) then 2^k else 0 := by
  let D := F.biUnion id
  let S := c \ D
  have has (d : ↥F) :
      ∃ (X : Type) (fin : Fintype X) (G : Board.Switch n X),
        @Board.boundary n X fin G.toBoard = d.val ∩ c ∪ (d.val \ c) ∧
          @Board.output n X fin G.toBoard (fun _ => false) = d.val ∩ c ∧
          @Fintype.card X fin = (d.val ∩ c).card + (d.val \ c).card := by
    apply Board.realize_nonempty (Board.delta_disjoint c d.val)
      (Board.delta_difference hc (hFlip d.val d.property))
    rw [Board.delta_split]
    exact hF.1 d.val d.property
  choose V fint G hBnd hOrig hnum using has
  letI : ∀ d : ↥F, Fintype (V d) := fint
  have hBnd' (d : ↥F) : (G d).toBoard.boundary = d.val :=
    (hBnd d).trans (Board.delta_split c d.val)
  have hSize (d : ↥F) : Fintype.card (V d) = d.val.card := by
    rw [hnum d,← card_union_of_disjoint (Board.delta_disjoint c d.val),Board.delta_split]
  let Y := Sigma V
  let Z := Σ _ : Fin k, Fin 4
  let X := ↥S ⊕ (Y ⊕ Z)
  let base : Board n ↥S := Board.forcedBoard S
  let blocks (d : ↥F) : Board n (V d) := (G d).toBoard
  have outside : Board.separatedPorts blocks := by
    intro d e hde i a b v ha hb
    have hd : (i,v) ∈ (G d).toBoard.boundary := Board.mem_boundary.mpr ⟨a,ha⟩
    have he : (i,v) ∈ (G e).toBoard.boundary := Board.mem_boundary.mpr ⟨b,hb⟩
    rw [hBnd'] at hd he
    exact disjoint_left.mp (support_disjoint hF hde) hd he
  let mid : Board n Y := Board.tagged blocks outside
  let emptyBlocks (_ : Fin k) : Board n (Fin 4) := Board.silentBoard n
  have noOverlap : Board.separatedPorts emptyBlocks := by
    intro j l _ i a b v he hf
    change (none : Option (Fin n)) = some v at he
    cases he
  let silent : Board n Z := Board.tagged emptyBlocks noOverlap
  have hSilent : silent.boundary = ∅ := by
    ext p
    rw [Board.tagged_boundary]
    simp only [notMem_empty,iff_false]
    rintro ⟨j,hj⟩
    change p ∈ (Board.silentBoard n).boundary at hj
    simp at hj
  have hMid : mid.boundary = D := by
    ext p
    rw [Board.tagged_boundary,mem_biUnion]
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨d.val,d.property,(hBnd' d) ▸ hd⟩
    · rintro ⟨d,hd,hp⟩
      refine ⟨⟨d,hd⟩,?_⟩
      change p ∈ (G ⟨d,hd⟩).toBoard.boundary
      rwa [hBnd']
  have hd₁ : Disjoint mid.boundary silent.boundary := by rw [hSilent]; simp
  let inner := Board.sum mid silent (Board.disjoint_ends hd₁)
  have hd₂ : Disjoint base.boundary inner.boundary := by
    rw [Board.sum_boundary mid silent inner (fun _ _ => rfl) (fun _ _ => rfl),hMid,hSilent,union_empty]
    change Disjoint (Board.forcedBoard S).boundary D
    rw [Board.forced_boundary]
    exact disjoint_sdiff_self_left
  let full : Board n X := Board.sum base inner (Board.disjoint_ends hd₂)
  let encode (J : Finset (Finset (Port n))) (u : Fin k → Bool) : X → Bool
    | Sum.inl _ => false
    | Sum.inr (Sum.inl ⟨d,_⟩) => decide (d.val ∈ J)
    | Sum.inr (Sum.inr ⟨j,_⟩) => u j
  have hAssign (J : Finset (Finset (Port n))) (u : Fin k → Bool) :
      full.constraints (encode J u) := by
    apply (Board.sum_constraints _ _).mpr
    refine ⟨base.const_zero,(Board.sum_constraints _ _).mpr ⟨?_,?_⟩⟩
    · apply (Board.tagged_constraints blocks outside _).mpr
      intro d
      change (G d).toBoard.constraints (fun _ => decide (d.val ∈ J))
      by_cases hd : d.val ∈ J
      · simpa [hd] using (G d).toBoard.const_one (G d).unpinned
      · simpa [hd] using (G d).toBoard.const_zero
    · apply (Board.tagged_constraints emptyBlocks noOverlap _).mpr
      intro j
      change (Board.silentBoard n).constraints (fun _ => u j)
      cases hu : u j
      · simpa only [hu] using (Board.silentBoard n).const_zero
      · simpa only [hu] using (Board.silentBoard n).const_one (Board.silentSwitch n).unpinned
  have hDecode (u : X → Bool) (hu : full.constraints u) :
      ∃ (J : Finset (Finset (Port n))) (v : Fin k → Bool), J ⊆ F ∧ u = encode J v := by
    let J := ((univ : Finset ↥F).filter (fun d =>
      u (Sum.inr (Sum.inl ⟨d,(G d).first.plus⟩)) = true)).image Subtype.val
    let v : Fin k → Bool := fun j => u (Sum.inr (Sum.inr ⟨j,0⟩))
    have hJ : J ⊆ F := by
      intro d hd
      obtain ⟨z,_,rfl⟩ := mem_image.mp hd
      exact z.property
    obtain ⟨hBase,hInner⟩ := (Board.sum_constraints _ _).mp hu
    obtain ⟨hVisible,hSilent⟩ := (Board.sum_constraints _ _).mp hInner
    refine ⟨J,v,hJ,?_⟩
    funext a
    rcases a with a | (⟨d,a⟩ | ⟨j,a⟩)
    · exact congrFun (Board.forced_unique S _ hBase) a
    · have hD := (Board.tagged_constraints blocks outside _).mp hVisible d
      have hU := Board.uniform (G d).first _ hD a (G d).first.plus
      change u (Sum.inr (Sum.inl ⟨d,a⟩)) = decide (d.val ∈ J)
      rw [hU]
      have he : d.val ∈ J ↔ u (Sum.inr (Sum.inl ⟨d,(G d).first.plus⟩)) = true := by
        simp only [J,mem_image,mem_filter,mem_univ,true_and]
        constructor
        · rintro ⟨e,he,hd⟩
          have hh : e = d := Subtype.ext hd
          cases hh
          exact he
        · exact fun h => ⟨d,h,rfl⟩
      cases hb : u (Sum.inr (Sum.inl ⟨d,(G d).first.plus⟩)) <;> simp [he,hb]
    · have hD := (Board.tagged_constraints emptyBlocks noOverlap _).mp hSilent j
      exact Board.uniform (Board.silentSwitch n).first _ hD a 0
  have hOut (J : Finset (Finset (Port n))) (v : Fin k → Bool) (hJ : J ⊆ F) :
      full.output (encode J v) = flip c (J.biUnion id) := by
    ext p
    have he₁ := Board.sum_output base inner full (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (encode J v)
    have he₂ := Board.sum_output mid silent inner (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun w => encode J v (Sum.inr w))
    rw [he₁,he₂]
    simp only [mem_union]
    have hz : ¬ p ∈ silent.output (fun b => encode J v (Sum.inr (Sum.inr b))) := by
      rw [Board.tagged_output]
      rintro ⟨j,h⟩
      change p ∈ (Board.silentBoard n).output _ at h
      simp at h
    have hp (d : ↥F) :
        (G d).toBoard.output (fun _ => decide (d.val ∈ J)) =
          if d.val ∈ J then d.val \ c else d.val ∩ c := by
      by_cases hd : d.val ∈ J
      · rw [if_pos hd]
        have hh : (fun _ : V d => decide (d.val ∈ J)) = fun _ => true := by simp [hd]
        rw [hh,Board.output_flip,hOrig,hBnd',Board.flip_delta]
      · rw [if_neg hd]
        simpa [hd] using hOrig d
    change (p ∈ (Board.forcedBoard S).output (fun _ => false) ∨
       (p ∈ mid.output (fun b => encode J v (Sum.inr (Sum.inl b))) ∨
        p ∈ silent.output (fun b => encode J v (Sum.inr (Sum.inr b))))) ↔ _
    rw [Board.forced_output,or_iff_left hz,Board.tagged_output]
    simp only [encode,blocks,hp]
    exact port_pattern hF hJ p
  have hEncodeInj (J : Finset (Finset (Port n))) :
      Function.Injective (encode J) := by
    intro a b h
    funext j
    exact congrFun h (Sum.inr (Sum.inr ⟨j,(0 : Fin 4)⟩))
  have hAll (x : Finset (Port n)) : (full.satisfying x).card =
        if ∃ J ∈ F.powerset, x = flip c (J.biUnion id) then 2^k else 0 := by
    by_cases h : ∃ J ∈ F.powerset, x = flip c (J.biUnion id)
    · obtain ⟨J,hJ,hx⟩ := h
      have hj := mem_powerset.mp hJ
      rw [if_pos ⟨J,hJ,hx⟩]
      have hk : (univ : Finset (Fin k → Bool)).card = 2^k := by simp
      rw [← hk]
      symm
      refine Finset.card_bij (fun v _ => encode J v) ?_ ?_ ?_
      · intro v hv
        exact full.mem_satisfying.mpr ⟨hAssign J v,(hOut J v hj).trans hx.symm⟩
      · intro a _ b _ hEq
        exact hEncodeInj J hEq
      · intro u hu
        obtain ⟨hu,hh⟩ := full.mem_satisfying.mp hu
        obtain ⟨I,v,hI,rfl⟩ := hDecode u hu
        have he := congrArg (flip c) (hx.symm.trans (hh.symm.trans (hOut I v hI)))
        simp only [flip_involution] at he
        have hJI := nonempty_subfamily_union_inj hF hj hI he
        exact ⟨v,mem_univ _,by rw [hJI]⟩
    · rw [if_neg h,card_eq_zero]
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨u,hu⟩
      obtain ⟨hu,hh⟩ := full.mem_satisfying.mp hu
      obtain ⟨I,v,hI,rfl⟩ := hDecode u hu
      exact h ⟨I,mem_powerset.mpr hI,hh.symm.trans (hOut I v hI)⟩
  have hBaseOut : full.output (fun _ => false) = c := by
    let v : Fin k → Bool := fun _ => false
    have he : encode ∅ v = fun _ => false := by
      funext a
      rcases a with a | (⟨d,a⟩ | ⟨j,a⟩) <;> simp [encode,v]
    simpa [he,flip] using hOut ∅ v (empty_subset _)
  have hDcard : Fintype.card Y = D.card := by
    change Fintype.card (Sigma V) = _
    rw [Fintype.card_sigma]
    simp_rw [hSize]
    have he : D.card = ∑ d ∈ F, d.card := by
      simpa only [D,id] using
        (Finset.card_biUnion (s:=F) (t:=id) (fun d hd e he hne => hF.2 d hd e he hne))
    rw [he]
    exact Finset.sum_attach F (fun d : Finset (Port n) => d.card)
  have hZcard : Fintype.card Z = 4*k := by
    change Fintype.card (Σ _ : Fin k, Fin 4) = _
    simp [Fintype.card_sigma,Nat.mul_comm]
  have hbudget : Fintype.card X ≤ 3*n+4*k := by
    change Fintype.card (↥S ⊕ (Y ⊕ Z)) ≤ _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_coe,hDcard,hZcard]
    have hd : Disjoint S D := disjoint_sdiff_self_left
    have h := card_le_card (subset_univ (S ∪ D))
    rw [card_union_of_disjoint hd,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
    omega
  obtain ⟨q,B,hq,hcard,hB,hC⟩ := Board.number_board full c hBaseOut hc
  exact ⟨q,B,hq,hcard ▸ hbudget,hB,fun x => (hC x).trans (hAll x)⟩

end
end PEqualNP.Outside.L_meta_61149

namespace PEqualNP.Outside.L_meta_61149

open Finset
open Classical

noncomputable section

lemma raw_filter {α : Type*} (s : Finset α) (p : α → Prop) (d₁ d₂ : DecidablePred p) :
    @Finset.filter α p d₁ s = @Finset.filter α p d₂ s := by
  ext a
  simp only [mem_filter]

lemma alignFlip {n : Nat} (x d : Finset (Port n)) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      (x \ d) ∪ (d \ x)) = flip x d := by
  ext p
  simp [flip]

lemma alignUnion {n : Nat} (J : Finset (Finset (Port n))) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      J.biUnion id) = J.biUnion id := by
  ext p
  simp only [mem_biUnion]

lemma alignBalanced {n : Nat} (x : Finset (Port n)) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      ∀ i : Fin 3, (x.filter (fun p => p.1 = i)).card = (x.filter (fun p => p.1 = 0)).card) ↔
        balanced x := by
  apply forall_congr'
  intro i
  have he (j : Fin 3) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      x.filter (fun p => p.1 = j)) = x.filter (fun p => p.1 = j) := raw_filter ..
  simp only [he]

lemma alignLegal {n q : Nat} (B : Finset Triple) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      (∀ t ∈ B, ∀ i, t i < n+q) ∧ ∀ (i : Fin 3) (j : Nat),
        (B.filter (fun t => t i = j)).card ≤ if j < n then 1 else 2) ↔ legal n q B := by
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  have he : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      B.filter (fun t => t i = j)) = bucket B i j := raw_filter ..
  by_cases h : j < n <;> simp only [he,h,ite_true,ite_false]

lemma alignCover {n q : Nat} (W : Finset Triple) (x : Finset (Port n)) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      ∀ (i : Fin 3) (j : Nat), (W.filter (fun t => t i = j)).card =
        if (∃ v : Fin n, (i,v) ∈ x ∧ v.val = j) ∨ (n ≤ j ∧ j < n+q) then 1 else 0) ↔
        covers q W x := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  have he : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      W.filter (fun t => t i = j)) = bucket W i j := raw_filter ..
  by_cases h : (∃ v : Fin n, (i,v) ∈ x ∧ v.val = j) ∨ (n ≤ j ∧ j < n+q) <;>
    simp only [he,h,ite_true,ite_false]

lemma alignCount {n q : Nat} (B : Finset Triple) (x : Finset (Port n)) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      (B.powerset.filter (fun W => ∀ (i : Fin 3) (j : Nat), (W.filter (fun t => t i = j)).card =
        if (∃ v : Fin n, (i,v) ∈ x ∧ v.val = j) ∨ (n ≤ j ∧ j < n+q) then 1 else 0)).card) =
        count q B x := by
  apply congrArg Finset.card
  ext W
  simp only [mem_filter,alignCover]

end
end PEqualNP.Outside.L_meta_61149

open PEqualNP.Outside.L_meta_61149

theorem PEqualNP.Outside.L_meta_61149 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let P := Fin 3 × Fin n
  let T := Fin 3 → Nat
  let flip := fun (x d : Finset P) => (x \ d) ∪ (d \ x)
  let bal := fun (x : Finset P) => ∀ i : Fin 3,
    (x.filter (fun p => p.1 = i)).card = (x.filter (fun p => p.1 = 0)).card
  let shape := fun (F : Finset (Finset P)) =>
    (∀ d ∈ F, d.Nonempty) ∧ ∀ d ∈ F, ∀ f ∈ F, d ≠ f → Disjoint d f
  let legal := fun (q : Nat) (B : Finset T) =>
    (∀ t ∈ B, ∀ i, t i < n+q) ∧ ∀ (i : Fin 3) (j : Nat),
      (B.filter (fun t => t i = j)).card ≤ if j < n then 1 else 2
  let count := fun (q : Nat) (B : Finset T) (x : Finset P) =>
    (B.powerset.filter (fun W => ∀ (i : Fin 3) (j : Nat),
      (W.filter (fun t => t i = j)).card =
        if (∃ v : Fin n, (i,v) ∈ x ∧ v.val = j) ∨ (n ≤ j ∧ j < n+q) then 1 else 0)).card
  (∀ (q : Nat) (B : Finset T), legal q B → ∀ c : Finset P, 0 < count q B c →
    ∃ (F : Finset (Finset P)) (k : Nat), shape F ∧ F.card+4*k ≤ B.card ∧
      (∀ J ∈ F.powerset, bal (flip c (J.biUnion id))) ∧
      ∀ x : Finset P, count q B x =
        if ∃ J ∈ F.powerset, x = flip c (J.biUnion id) then 2^k else 0) ∧
  (∀ (c : Finset P) (F : Finset (Finset P)) (k : Nat), shape F → bal c →
    (∀ d ∈ F, bal (flip c d)) →
    ∃ (q : Nat) (B : Finset T), q ≤ B.card ∧ B.card ≤ 3*n+4*k ∧ legal q B ∧
      ∀ x : Finset P, count q B x =
        if ∃ J ∈ F.powerset, x = flip c (J.biUnion id) then 2^k else 0)) := by
  intro n
  constructor
  · intro q B hb c h
    have hb' : legal n q B := (alignLegal B).mp hb
    have hc : 0 < count q B c := by simpa only [alignCount] using h
    obtain ⟨F,k,hs,hbound,hbal,hcount⟩ := forward hb' c hc
    refine ⟨F,k,hs,hbound,?_ ,?_⟩
    · intro J hJ
      exact (alignBalanced _).mpr (by simpa only [alignFlip,alignUnion] using hbal J hJ)
    · intro x
      have h := hcount x
      by_cases he : ∃ J ∈ F.powerset, x = flip c (J.biUnion id) <;>
        simpa only [alignCount,alignFlip,alignUnion,he,ite_true,ite_false] using h
  · intro c F k hs hc hd
    have hc' : balanced c := (alignBalanced _).mp hc
    have hd' (d) (h : d ∈ F) : balanced (flip c d) := by
      simpa only [alignFlip,alignUnion] using (alignBalanced _).mp (hd d h)
    obtain ⟨q,B,hq,hbound,hleg,hcount⟩ := reverse c F k hs hc' hd'
    refine ⟨q,B,hq,hbound,(alignLegal _).mpr hleg,?_⟩
    intro x
    have h := hcount x
    by_cases he : ∃ J ∈ F.powerset, x = flip c (J.biUnion id) <;>
      simpa only [alignCount,alignFlip,alignUnion,he,ite_true,ite_false] using h
