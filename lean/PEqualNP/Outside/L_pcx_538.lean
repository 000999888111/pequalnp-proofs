import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Logic.Equiv.Fin.Rotate

namespace PEqualNP.Outside.L_pcx_538_aux.Complete

def Latin (n : ℕ) (f : Fin n × Fin n → Fin n) : Prop :=
  (∀ i : Fin n, Function.Injective (fun j : Fin n => f (i,j))) ∧
  (∀ j : Fin n, Function.Injective (fun i : Fin n => f (i,j)))

def sq {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin n × Fin n) : Fin n := σ c.2 + c.1

theorem sq_latin {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) : Latin n (sq σ) := by
  constructor
  · intro i j1 j2 h
    simp only [sq] at h
    exact σ.injective (add_right_cancel h)
  · intro j i1 i2 h
    simp only [sq] at h
    exact add_left_cancel h

def PM (n : ℕ) (A : Finset (Fin n × Fin n)) : Prop := ∃ p : Equiv.Perm (Fin n), ∀ i, (i, p i) ∈ A

def cls {n : ℕ} (L : Fin n × Fin n → Fin n) (v : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun c => L c = v)

theorem pm_cls_sdiff {n : ℕ} (L : Fin n × Fin n → Fin n) (hL : Latin n L) (v : Fin n)
    (X : Finset (Fin n × Fin n)) : PM n (cls L v \ X) ↔ ∀ c ∈ X, L c ≠ v := by
  obtain ⟨hrow, hcol⟩ := hL
  have hsurj : ∀ i : Fin n, ∃ j, L (i, j) = v := fun i =>
    (Finite.injective_iff_surjective.mp (hrow i)) v
  choose p hp using hsurj
  have pinj : Function.Injective p := by
    intro i i' h
    apply hcol (p i)
    show L (i, p i) = L (i', p i)
    rw [hp i, h, hp i']
  constructor
  · rintro ⟨q, hq⟩ c hc hcv
    have h1 := hq c.1
    simp only [cls, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    obtain ⟨h1a, h1b⟩ := h1
    have hq1 : q c.1 = c.2 := hrow c.1 (by show L (c.1, q c.1) = L (c.1, c.2); rw [h1a, hcv])
    apply h1b
    rw [hq1]
    exact hc
  · intro h
    refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp pinj), fun i => ?_⟩
    simp only [cls, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.ofBijective_apply]
    exact ⟨hp i, fun hx => h _ hx (hp i)⟩

theorem complete_survives_erasure (k : Nat) (hk : 0 < k)
    (Z : Finset (Fin k × Fin k)) (hZ : Z.card < k) :
    ∃ p : Equiv.Perm (Fin k), ∀ i, (i,p i) ∈ Finset.univ \ Z := by
  classical
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let L : Fin k × Fin k → Fin k := sq (Equiv.refl (Fin k))
  have hL : Latin k L := sq_latin _
  have himage : (Z.image L).card < k := lt_of_le_of_lt Finset.card_image_le hZ
  have hnon : (Finset.univ \ Z.image L).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨v,hv⟩ := hnon
  have havoid : ∀ c ∈ Z, L c ≠ v := by
    intro c hc heq
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨c,hc,heq⟩)
  obtain ⟨p,hp⟩ := (pm_cls_sdiff L hL v Z).mpr havoid
  refine ⟨p,?_⟩
  intro i
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp (hp i)).2⟩

end PEqualNP.Outside.L_pcx_538_aux.Complete
namespace PEqualNP.Outside.L_pcx_538_aux.AndSuff

open Finset

def liftEdge (m : Nat) {k : Nat} (e : Fin k × Fin k) : Fin (m+k) × Fin (m+k) :=
  (Fin.natAdd m e.1, Fin.natAdd m e.2)

def mark (k : Nat) {m : Nat} (i : Fin m) : Fin (m+k) × Fin (m+k) :=
  (Fin.castAdd k i, Fin.castAdd k i)

def fixedBoard (m k : Nat) : Finset (Fin (m+k) × Fin (m+k)) :=
  Finset.univ.image (liftEdge m)

def dataBoard (m k : Nat) : Finset (Fin (m+k) × Fin (m+k)) :=
  Finset.univ.image (mark k)

theorem lift_injective (m k : Nat) : Function.Injective (@liftEdge m k) := by
  intro a b h
  apply Prod.ext
  · apply Fin.ext
    have hh := congrArg (fun e => e.1.val) h
    simp only [liftEdge, Fin.val_natAdd] at hh
    omega
  · apply Fin.ext
    have hh := congrArg (fun e => e.2.val) h
    simp only [liftEdge, Fin.val_natAdd] at hh
    omega

theorem data_card (m k : Nat) : (dataBoard m k).card = m := by
  rw [dataBoard,Finset.card_image_of_injective]
  · simp
  · intro i j h
    apply Fin.ext
    exact congrArg (fun e => e.1.val) h

theorem board_disjoint (m k : Nat) : Disjoint (fixedBoard m k) (dataBoard m k) := by
  apply Finset.disjoint_left.mpr
  intro e he hd
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp he
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hd
  have hv := congrArg (fun e => e.1.val) (ha.trans hi.symm)
  simp only [liftEdge,mark,Fin.val_natAdd,Fin.val_castAdd] at hv
  have := i.isLt
  omega

def joined (m k : Nat) (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (m+k)) :=
  (finSumFinEquiv.symm.trans ((Equiv.refl (Fin m)).sumCongr p)).trans finSumFinEquiv

@[simp] theorem joined_left (m k : Nat) (p : Equiv.Perm (Fin k)) (i : Fin m) :
    joined m k p (Fin.castAdd k i) = Fin.castAdd k i := by
  simp [joined]

@[simp] theorem joined_right (m k : Nat) (p : Equiv.Perm (Fin k)) (i : Fin k) :
    joined m k p (Fin.natAdd m i) = Fin.natAdd m (p i) := by
  simp [joined]

theorem marks_forced (m k : Nat) (X Z : Finset (Fin (m+k) × Fin (m+k)))
    (hX : X ⊆ dataBoard m k)
    (hp : ∃ p : Equiv.Perm (Fin (m+k)), ∀ i, (i,p i) ∈ (fixedBoard m k \ Z) ∪ X) :
    dataBoard m k ⊆ X := by
  obtain ⟨p,hp⟩ := hp
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  have h := hp (Fin.castAdd k i)
  rcases Finset.mem_union.mp h with hf | hx
  · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hf).1
    have hv := congrArg (fun e => e.1.val) ha
    simp only [liftEdge,Fin.val_natAdd,Fin.val_castAdd] at hv
    have := i.isLt
    omega
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hX hx)
    have hji : j = i := by
      apply Fin.ext
      exact congrArg (fun e => e.1.val) hj
    subst j
    have hpi : p (Fin.castAdd k i) = Fin.castAdd k i := (congrArg Prod.snd hj).symm
    simpa [mark,hpi] using hx

theorem all_marks_suffice (m k s : Nat) (hcap : k = 0 ∨ s < k)
    (Z : Finset (Fin (m+k) × Fin (m+k))) (hZ : Z.card ≤ s) :
    ∃ p : Equiv.Perm (Fin (m+k)), ∀ i,
      (i,p i) ∈ (fixedBoard m k \ Z) ∪ dataBoard m k := by
  classical
  let T : Finset (Fin k × Fin k) := Finset.univ.filter (fun e => liftEdge m e ∈ Z)
  have hT : T.card ≤ Z.card := by
    rw [← Finset.card_image_of_injective T (lift_injective m k)]
    apply Finset.card_le_card
    intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp ha).2
  have hperm : ∃ p : Equiv.Perm (Fin k), ∀ i, (i,p i) ∈ Finset.univ \ T := by
    by_cases hk : k = 0
    · subst k
      exact ⟨Equiv.refl _,fun i => Fin.elim0 i⟩
    · have hs : s < k := hcap.resolve_left hk
      exact PEqualNP.Outside.L_pcx_538_aux.Complete.complete_survives_erasure k (Nat.pos_of_ne_zero hk) T
        (lt_of_le_of_lt (hT.trans hZ) hs)
  obtain ⟨p,hp⟩ := hperm
  refine ⟨joined m k p,?_⟩
  intro i
  refine Fin.addCases (m := m) (n := k) ?_ ?_ i
  · intro j
    rw [joined_left]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  · intro j
    rw [joined_right]
    apply Finset.mem_union_left
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨(j,p j),Finset.mem_univ _,rfl⟩,?_⟩
    intro he
    apply (Finset.mem_sdiff.mp (hp j)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩

theorem block_AND (m k s : Nat) (hcap : k = 0 ∨ s < k) :
    ∃ F D : Finset (Fin (m+k) × Fin (m+k)), Disjoint F D ∧ D.card = m ∧
      ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
        ((∃ p : Equiv.Perm (Fin (m+k)), ∀ i, (i,p i) ∈ (F \ Z) ∪ X) ↔ m ≤ X.card) := by
  classical
  refine ⟨fixedBoard m k,dataBoard m k,board_disjoint m k,data_card m k,?_⟩
  intro X hX Z hZF hZ
  constructor
  · intro hp
    have hc := Finset.card_le_card (marks_forced m k X Z hX hp)
    simpa only [data_card] using hc
  · intro hc
    have heq : X = dataBoard m k := Finset.eq_of_subset_of_card_le hX (by simpa only [data_card] using hc)
    rw [heq]
    exact all_marks_suffice m k s hcap Z hZ

theorem AND_sufficiency (n m s : Nat) (hmn : m ≤ n)
    (hsize : n = m ∨ m+s+1 ≤ n) :
    ∃ F D : Finset (Fin n × Fin n), Disjoint F D ∧ D.card = m ∧
      ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
        ((∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ X) ↔ m ≤ X.card) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact block_AND m k s (by omega)

end PEqualNP.Outside.L_pcx_538_aux.AndSuff

namespace PEqualNP.Outside.L_pcx_538_aux.And

def PM {n : Nat} (A : Finset (Fin n × Fin n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A

def graph {n : Nat} (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i => (i,p i))

theorem mandatory {n : Nat} (F D : Finset (Fin n × Fin n))
    (h : ∀ X ⊆ D, PM (F ∪ X) ↔ D.card ≤ X.card)
    (p : Equiv.Perm (Fin n)) (hp : ∀ i, (i,p i) ∈ F ∪ D) :
    ∀ e ∈ D, p e.1 = e.2 := by
  intro e he
  by_contra hn
  have hne : ∀ i, (i,p i) ≠ e := by
    intro i hi
    have hf : i = e.1 := congrArg Prod.fst hi
    have hs : p i = e.2 := congrArg Prod.snd hi
    exact hn (hf ▸ hs)
  have hw : PM (F ∪ D.erase e) := by
    refine ⟨p,?_⟩
    intro i
    rcases Finset.mem_union.mp (hp i) with hi | hi
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne i,hi⟩)
  have hc := (h (D.erase e) (Finset.erase_subset e D)).mp hw
  have hl := Finset.card_erase_lt_of_mem he
  omega

theorem and_order_lower {n : Nat} (F D : Finset (Fin n × Fin n))
    (h : ∀ X ⊆ D, PM (F ∪ X) ↔ D.card ≤ X.card) : D.card ≤ n := by
  classical
  obtain ⟨p,hp⟩ := (h D (Finset.Subset.refl D)).mpr (Nat.le_refl _)
  have hsub : D ⊆ graph p := by
    intro e he
    have hh := mandatory F D h p hp e he
    have heq : (e.1,p e.1) = e := Prod.ext rfl hh
    exact Finset.mem_image.mpr ⟨e.1,Finset.mem_univ _,heq⟩
  have hc := Finset.card_le_card hsub
  have hg : (graph p).card = n := by
    rw [graph,Finset.card_image_of_injective _ (by intro a b hab; exact congrArg Prod.fst hab)]
    simp
  rwa [hg] at hc

theorem robust_and_order {n s : Nat} (F D : Finset (Fin n × Fin n))
    (hrob : ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
      (PM ((F \ Z) ∪ X) ↔ D.card ≤ X.card)) :
    n = D.card ∨ D.card+s+1 ≤ n := by
  classical
  have h : ∀ X ⊆ D, PM (F ∪ X) ↔ D.card ≤ X.card := by
    intro X hX
    simpa using hrob X hX ∅ (by simp) (by simp)
  have hmn := and_order_lower F D h
  by_cases heq : n = D.card
  · exact Or.inl heq
  · apply Or.inr
    by_contra hbad
    have hsmall : n-D.card ≤ s := by omega
    obtain ⟨p,hp⟩ := (h D (Finset.Subset.refl D)).mpr (Nat.le_refl _)
    have hm := mandatory F D h p hp
    let R := D.image Prod.fst
    let C := D.image Prod.snd
    have hR : R.card = D.card := by
      apply Finset.card_image_iff.mpr
      intro a ha b hb he
      exact Prod.ext he ((hm a ha).symm.trans ((congrArg p he).trans (hm b hb)))
    have hC : C.card = D.card := by
      apply Finset.card_image_iff.mpr
      intro a ha b hb he
      exact Prod.ext (p.injective ((hm a ha).trans (he.trans (hm b hb).symm))) he
    have hex : ∃ r : Fin n, r ∉ R := by
      by_contra! hall
      have hs : Finset.univ ⊆ R := fun x _ => hall x
      have hc := Finset.card_le_card hs
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      omega
    obtain ⟨r,hr⟩ := hex
    let Z := F ∩ ({r} ×ˢ (Finset.univ \ C))
    have hZF : Z ⊆ F := Finset.inter_subset_left
    have hZcard : Z.card ≤ n-D.card := by
      have hc := Finset.card_le_card (show Z ⊆ {r} ×ˢ (Finset.univ \ C) from Finset.inter_subset_right)
      simpa only [Finset.card_product,Finset.card_singleton,Nat.one_mul,
        Finset.card_sdiff_of_subset (Finset.subset_univ C),
        Finset.card_univ,Fintype.card_fin,hC] using hc
    obtain ⟨t,ht⟩ := (hrob D (Finset.Subset.refl D) Z hZF (hZcard.trans hsmall)).mpr (Nat.le_refl _)
    have htFull : ∀ i, (i,t i) ∈ F ∪ D := by
      intro i
      rcases Finset.mem_union.mp (ht i) with hi | hi
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hi).1
      · exact Finset.mem_union_right _ hi
    have hmt := mandatory F D h t htFull
    have htC : t r ∉ C := by
      intro hc
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hc
      have hre : r = e.1 := t.injective (heq.symm.trans (hmt e he).symm)
      apply hr
      exact Finset.mem_image.mpr ⟨e,he,hre.symm⟩
    have hrD : (r,t r) ∉ D := by
      intro hd
      exact hr (Finset.mem_image.mpr ⟨(r,t r),hd,rfl⟩)
    have hleft := (Finset.mem_union.mp (ht r)).resolve_right hrD
    have hinZ : (r,t r) ∈ Z := Finset.mem_inter.mpr
      ⟨(Finset.mem_sdiff.mp hleft).1,
        Finset.mem_product.mpr ⟨by simp,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,htC⟩⟩⟩
    exact (Finset.mem_sdiff.mp hleft).2 hinZ

end PEqualNP.Outside.L_pcx_538_aux.And

namespace PEqualNP.Outside.L_pcx_538_aux.AndComplete

theorem AND_iff (n m s : Nat) :
    (∃ F D : Finset (Fin n × Fin n), Disjoint F D ∧ D.card = m ∧
      ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
        ((∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ X) ↔ m ≤ X.card)) ↔
      n = m ∨ m+s+1 ≤ n := by
  constructor
  · rintro ⟨F,D,hdisj,hD,hrob⟩
    have h := PEqualNP.Outside.L_pcx_538_aux.And.robust_and_order (s := s) F D (by
      intro X hX Z hZF hZ
      simpa only [PEqualNP.Outside.L_pcx_538_aux.And.PM,hD] using hrob X hX Z hZF hZ)
    simpa only [hD] using h
  · intro h
    exact PEqualNP.Outside.L_pcx_538_aux.AndSuff.AND_sufficiency n m s (by omega) h

end PEqualNP.Outside.L_pcx_538_aux.AndComplete

namespace PEqualNP.Outside.L_pcx_538_aux.OR

theorem repair_crosses_gap {n : Nat}
    (A N : Finset (Fin n)) (F : Finset (Fin n × Fin n))
    (hgap : N.card < A.card)
    (hclosed : ∀ x ∈ A, ∀ y, (x,y) ∈ F → y ∈ N)
    (e : Fin n × Fin n)
    (hrepair : ∃ p : Equiv.Perm (Fin n), ∀ x, (x,p x) ∈ insert e F) :
    e.1 ∈ A ∧ e.2 ∉ N := by
  classical
  obtain ⟨p,hp⟩ := hrepair
  by_contra hn
  have hs : A.image p ⊆ N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_insert.mp (hp x) with he | hf
    · have hr : x = e.1 := congrArg Prod.fst he
      have hc : p x = e.2 := congrArg Prod.snd he
      have heN : e.2 ∈ N := by
        by_contra hneN
        exact hn ⟨hr ▸ hx,hneN⟩
      exact hc ▸ heN
    · exact hclosed x hx (p x) hf
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective A p.injective] at hc
  omega

theorem single_edge_repair_rectangle {n : Nat}
    (F D : Finset (Fin n × Fin n)) (hD : D.Nonempty)
    (hno : ¬ ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ F)
    (hrepair : ∀ e ∈ D,
      ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ insert e F) :
    ∃ A B : Finset (Fin n), A.card+B.card = n+1 ∧
      Disjoint F (A ×ˢ B) ∧ D ⊆ A ×ˢ B := by
  classical
  let t : Fin n → Finset (Fin n) :=
    fun i => Finset.univ.filter (fun j => (i,j) ∈ F)
  have hfail : ¬ ∀ A : Finset (Fin n), A.card ≤ (A.biUnion t).card := by
    intro hall
    obtain ⟨f,hinj,hf⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
    let p : Equiv.Perm (Fin n) :=
      Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩
    exact hno ⟨p,fun i => (Finset.mem_filter.mp (hf i)).2⟩
  push_neg at hfail
  obtain ⟨A,hgap⟩ := hfail
  let N := A.biUnion t
  let B := Finset.univ \ N
  have hgap' : N.card < A.card := hgap
  have hclosed : ∀ x ∈ A, ∀ y, (x,y) ∈ F → y ∈ N := by
    intro x hx y hxy
    exact Finset.mem_biUnion.mpr ⟨x,hx,by simpa [t] using hxy⟩
  have hrectangle : Disjoint F (A ×ˢ B) := by
    apply Finset.disjoint_left.mpr
    intro e heF heR
    obtain ⟨heA,heB⟩ := Finset.mem_product.mp heR
    exact (Finset.mem_sdiff.mp heB).2 (hclosed e.1 heA e.2 heF)
  have hDrect : D ⊆ A ×ˢ B := by
    intro e he
    obtain ⟨heA,heN⟩ := repair_crosses_gap A N F hgap' hclosed e (hrepair e he)
    exact Finset.mem_product.mpr
      ⟨heA,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,heN⟩⟩
  obtain ⟨e,he⟩ := hD
  obtain ⟨p,hp⟩ := hrepair e he
  have hs : A.image p ⊆ insert e.2 N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_insert.mp (hp x) with hh | hh
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Prod.snd hh))
    · exact Finset.mem_insert.mpr (Or.inr (hclosed x hx (p x) hh))
  have hsize := Finset.card_le_card hs
  rw [Finset.card_image_of_injective A p.injective] at hsize
  have hinsert : (insert e.2 N).card ≤ N.card+1 := Finset.card_insert_le _ _
  have hN : N.card ≤ n := by
    simpa using (Finset.card_le_univ N)
  have hB : B.card = n-N.card := by
    dsimp [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ N)]
    simp
  exact ⟨A,B,by omega,hrectangle,hDrect⟩

end PEqualNP.Outside.L_pcx_538_aux.OR

namespace PEqualNP.Outside.L_pcx_538_aux.ORLower

theorem robust_row_degree {n : Nat}
    (F : Finset (Fin n × Fin n)) (e : Fin n × Fin n) (s : Nat)
    (hrob : ∀ Z ⊆ F, Z.card ≤ s →
      ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ {e})
    (r : Fin n) (hre : r ≠ e.1) :
    s+1 ≤ (F.filter (fun x => x.1 = r)).card := by
  classical
  let Z := F.filter (fun x => x.1 = r)
  by_contra hh
  have hsmall : Z.card ≤ s := by dsimp [Z]; omega
  obtain ⟨p,hp⟩ := hrob Z (Finset.filter_subset _ _) hsmall
  rcases Finset.mem_union.mp (hp r) with hf | he
  · obtain ⟨hf,hnot⟩ := Finset.mem_sdiff.mp hf
    exact hnot (Finset.mem_filter.mpr ⟨hf,rfl⟩)
  · exact hre (congrArg Prod.fst (Finset.mem_singleton.mp he))

theorem robust_col_degree {n : Nat}
    (F : Finset (Fin n × Fin n)) (e : Fin n × Fin n) (s : Nat)
    (hrob : ∀ Z ⊆ F, Z.card ≤ s →
      ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ {e})
    (c : Fin n) (hce : c ≠ e.2) :
    s+1 ≤ (F.filter (fun x => x.2 = c)).card := by
  classical
  let Z := F.filter (fun x => x.2 = c)
  by_contra hh
  have hsmall : Z.card ≤ s := by dsimp [Z]; omega
  obtain ⟨p,hp⟩ := hrob Z (Finset.filter_subset _ _) hsmall
  have hm : (p.symm c,c) ∈ (F \ Z) ∪ {e} := by
    simpa using hp (p.symm c)
  rcases Finset.mem_union.mp hm with hf | he
  · obtain ⟨hf,hnot⟩ := Finset.mem_sdiff.mp hf
    exact hnot (Finset.mem_filter.mpr ⟨hf,rfl⟩)
  · exact hce (congrArg Prod.snd (Finset.mem_singleton.mp he))

theorem empty_rectangle_row_bound {n : Nat}
    (F : Finset (Fin n × Fin n)) (A B : Finset (Fin n))
    (hrect : Disjoint F (A ×ˢ B)) (r : Fin n) (hr : r ∈ A) :
    (F.filter (fun x => x.1 = r)).card ≤ n-B.card := by
  classical
  have hs : F.filter (fun x => x.1 = r) ⊆ {r} ×ˢ (Finset.univ \ B) := by
    intro e he
    obtain ⟨heF,her⟩ := Finset.mem_filter.mp he
    refine Finset.mem_product.mpr ⟨by simpa using her,?_⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro heB
    exact Finset.disjoint_left.mp hrect heF
      (Finset.mem_product.mpr ⟨her.symm ▸ hr,heB⟩)
  have hc := Finset.card_le_card hs
  simpa only [Finset.card_product,Finset.card_singleton,Nat.one_mul,
    Finset.card_sdiff_of_subset (Finset.subset_univ B),
    Finset.card_univ,Fintype.card_fin] using hc

theorem empty_rectangle_col_bound {n : Nat}
    (F : Finset (Fin n × Fin n)) (A B : Finset (Fin n))
    (hrect : Disjoint F (A ×ˢ B)) (c : Fin n) (hc : c ∈ B) :
    (F.filter (fun x => x.2 = c)).card ≤ n-A.card := by
  classical
  have hs : F.filter (fun x => x.2 = c) ⊆ (Finset.univ \ A) ×ˢ {c} := by
    intro e he
    obtain ⟨heF,hec⟩ := Finset.mem_filter.mp he
    refine Finset.mem_product.mpr ⟨?_,by simpa using hec⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro heA
    exact Finset.disjoint_left.mp hrect heF
      (Finset.mem_product.mpr ⟨heA,hec.symm ▸ hc⟩)
  have hcard := Finset.card_le_card hs
  simpa only [Finset.card_product,Finset.card_singleton,Nat.mul_one,
    Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ,Fintype.card_fin] using hcard

theorem robust_rectangle_side_bounds {n : Nat}
    (F D : Finset (Fin n × Fin n)) (A B : Finset (Fin n)) (s : Nat)
    (hD : D.Nonempty) (hsub : D ⊆ A ×ˢ B)
    (hsum : A.card+B.card = n+1) (hrect : Disjoint F (A ×ˢ B))
    (hrob : ∀ e ∈ D, ∀ Z ⊆ F, Z.card ≤ s →
      ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ {e}) :
    (A.card = 1 ∨ s+2 ≤ A.card) ∧ (B.card = 1 ∨ s+2 ≤ B.card) := by
  classical
  obtain ⟨e,he⟩ := hD
  obtain ⟨heA,heB⟩ := Finset.mem_product.mp (hsub he)
  have hApos := Finset.card_pos.mpr ⟨e.1,heA⟩
  have hBpos := Finset.card_pos.mpr ⟨e.2,heB⟩
  constructor
  · by_cases hA : A.card = 1
    · exact Or.inl hA
    · right
      have hne : (A.erase e.1).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem heA]
        omega
      obtain ⟨r,hr⟩ := hne
      obtain ⟨hre,hrA⟩ := Finset.mem_erase.mp hr
      have hlo := robust_row_degree F e s (hrob e he) r hre
      have hup := empty_rectangle_row_bound F A B hrect r hrA
      have hBcard : B.card ≤ n := by simpa using Finset.card_le_univ B
      omega
  · by_cases hB : B.card = 1
    · exact Or.inl hB
    · right
      have hne : (B.erase e.2).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem heB]
        omega
      obtain ⟨c,hc⟩ := hne
      obtain ⟨hce,hcB⟩ := Finset.mem_erase.mp hc
      have hlo := robust_col_degree F e s (hrob e he) c hce
      have hup := empty_rectangle_col_bound F A B hrect c hcB
      have hAcard : A.card ≤ n := by simpa using Finset.card_le_univ A
      omega

theorem natural_product_bound (m a : Nat) (ha : a ≤ m) :
    a*(m-a) ≤ m^2/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  have hm : a+(m-a) = m := by omega
  have hs : 0 ≤ ((a : Int)-(m-a))^2 := sq_nonneg _
  have hi : (a : Int)+(m-a) = m := by exact_mod_cast hm
  have hb : ((a : Int)*(m-a))*4 ≤ (m : Int)^2 := by nlinarith
  exact_mod_cast hb

theorem robust_or_numerical_bounds {n : Nat}
    (F D : Finset (Fin n × Fin n)) (A B : Finset (Fin n)) (s : Nat)
    (hD : 1 < D.card) (hsub : D ⊆ A ×ˢ B)
    (hsum : A.card+B.card = n+1) (hrect : Disjoint F (A ×ˢ B))
    (hrob : ∀ e ∈ D, ∀ Z ⊆ F, Z.card ≤ s →
      ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ {e}) :
    s+2 ≤ n ∧ (D.card ≤ n ∨
      (2*s+3 ≤ n ∧ D.card ≤ (n+1)^2/4)) := by
  classical
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : D.card ≤ A.card*B.card := by
    simpa only [Finset.card_product] using Finset.card_le_card hsub
  have hside := robust_rectangle_side_bounds F D A B s hDne hsub hsum hrect hrob
  rcases hside with ⟨hA | hA,hB | hB⟩
  · simp only [hA,hB,Nat.one_mul] at hcard
    omega
  · have hn : B.card = n := by omega
    have hb : s+2 ≤ n := by omega
    refine ⟨hb,Or.inl ?_⟩
    simpa only [hA,Nat.one_mul,hn] using hcard
  · have hn : A.card = n := by omega
    have hb : s+2 ≤ n := by omega
    refine ⟨hb,Or.inl ?_⟩
    simpa only [hB,Nat.mul_one,hn] using hcard
  · have hn : 2*s+3 ≤ n := by omega
    refine ⟨by omega,Or.inr ⟨hn,?_⟩⟩
    have hp := natural_product_bound (n+1) A.card (by omega)
    have heq : n+1-A.card = B.card := by omega
    rw [heq] at hp
    exact hcard.trans hp

end PEqualNP.Outside.L_pcx_538_aux.ORLower
namespace PEqualNP.Outside.L_pcx_538_aux.ORLower

theorem robust_or_necessary {n : Nat}
    (F D : Finset (Fin n × Fin n)) (s : Nat) (hD : 1 < D.card)
    (hmodel : ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
      ((∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ X) ↔
        1 ≤ X.card)) :
    s+2 ≤ n ∧ (D.card ≤ n ∨
      (2*s+3 ≤ n ∧ D.card ≤ (n+1)^2/4)) := by
  classical
  have hno : ¬ ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ F := by
    intro hp
    have hh := (hmodel ∅ (by simp) ∅ (by simp) (by simp)).mp
      (by simpa using hp)
    simpa using hh
  have hrob : ∀ e ∈ D, ∀ Z ⊆ F, Z.card ≤ s →
      ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ {e} := by
    intro e he Z hZF hZs
    apply (hmodel {e} (by simpa using he) Z hZF hZs).mpr
    simp
  have hrepair : ∀ e ∈ D,
      ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ insert e F := by
    intro e he
    obtain ⟨p,hp⟩ := hrob e he ∅ (by simp) (by simp)
    refine ⟨p,?_⟩
    intro i
    simpa [Finset.union_singleton] using hp i
  obtain ⟨A,B,hsum,hrect,hsub⟩ :=
    PEqualNP.Outside.L_pcx_538_aux.OR.single_edge_repair_rectangle F D
      (Finset.card_pos.mp (by omega)) hno hrepair
  exact robust_or_numerical_bounds F D A B s hD hsub hsum hrect hrob

end PEqualNP.Outside.L_pcx_538_aux.ORLower
namespace PEqualNP.Outside.L_pcx_538_aux.ORSuff

theorem block_matching_avoiding {n : Nat}
    (R C : Finset (Fin n)) (hcard : R.card = C.card)
    (Z : Finset (Fin n × Fin n)) (hcap : R.card = 0 ∨ Z.card < R.card) :
    ∃ p : {x // x ∈ R} ≃ {y // y ∈ C},
      ∀ x, (x.val,(p x).val) ∉ Z := by
  classical
  let f : Fin R.card ≃ {x // x ∈ R} := Fintype.equivOfCardEq (by simp)
  let g : Fin R.card ≃ {y // y ∈ C} := Fintype.equivOfCardEq (by simpa using hcard)
  rcases hcap with hzero | hsmall
  · refine ⟨f.symm.trans g,?_⟩
    intro x
    have hx : R = ∅ := Finset.card_eq_zero.mp hzero
    exact False.elim (by simpa [hx] using x.property)
  · let K : Finset (Fin R.card × Fin R.card) :=
      Finset.univ.filter (fun u => ((f u.1).val,(g u.2).val) ∈ Z)
    let embed : Fin R.card × Fin R.card → Fin n × Fin n :=
      fun u => ((f u.1).val,(g u.2).val)
    have hinj : Function.Injective embed := by
      intro a b h
      apply Prod.ext
      · exact f.injective (Subtype.ext (congrArg Prod.fst h))
      · exact g.injective (Subtype.ext (congrArg Prod.snd h))
    have hsub : K.image embed ⊆ Z := by
      intro e he
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hu).2
    have hKcard : K.card ≤ Z.card := by
      rw [← Finset.card_image_of_injective K hinj]
      exact Finset.card_le_card hsub
    obtain ⟨p,hp⟩ := PEqualNP.Outside.L_pcx_538_aux.Complete.complete_survives_erasure
      R.card (by omega) K (hKcard.trans_lt hsmall)
    refine ⟨f.symm.trans (p.trans g),?_⟩
    intro x hx
    have hnot := (Finset.mem_sdiff.mp (hp (f.symm x))).2
    apply hnot
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simpa using hx

end PEqualNP.Outside.L_pcx_538_aux.ORSuff

namespace PEqualNP.Outside.L_pcx_538_aux.ORSuff

theorem rectangle_activation {n : Nat}
    (A B : Finset (Fin n)) (s : Nat)
    (hsum : A.card+B.card = n+1)
    (hsideA : A.card = 1 ∨ s+2 ≤ A.card)
    (hsideB : B.card = 1 ∨ s+2 ≤ B.card)
    (e : Fin n × Fin n) (heA : e.1 ∈ A) (heB : e.2 ∈ B)
    (Z : Finset (Fin n × Fin n)) (hZ : Z.card ≤ s) :
    ∃ p : Equiv.Perm (Fin n), ∀ i,
      (i,p i) ∈ ((Finset.univ \ (A ×ˢ B)) \ Z) ∪ {e} := by
  classical
  let R1 := A.erase e.1
  let C1 := Finset.univ \ B
  let R2 := Finset.univ \ A
  let C2 := B.erase e.2
  have hR1 : R1.card = A.card-1 := Finset.card_erase_of_mem heA
  have hC2 : C2.card = B.card-1 := Finset.card_erase_of_mem heB
  have hC1 : C1.card = n-B.card := by
    dsimp [C1]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B)]
    simp
  have hR2 : R2.card = n-A.card := by
    dsimp [R2]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A)]
    simp
  have hAcard : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hBcard : B.card ≤ n := by simpa using Finset.card_le_univ B
  have hcard1 : R1.card = C1.card := by omega
  have hcard2 : R2.card = C2.card := by omega
  have hcap1 : R1.card = 0 ∨ Z.card < R1.card := by rcases hsideA with h | h <;> omega
  have hcap2 : R2.card = 0 ∨ Z.card < R2.card := by rcases hsideB with h | h <;> omega
  obtain ⟨p1,hp1⟩ := block_matching_avoiding R1 C1 hcard1 Z hcap1
  obtain ⟨p2,hp2⟩ := block_matching_avoiding R2 C2 hcard2 Z hcap2
  let f : Fin n → Fin n := fun x =>
    if h : x = e.1 then e.2 else
      if hx : x ∈ A then (p1 ⟨x,Finset.mem_erase.mpr ⟨h,hx⟩⟩).val else
        (p2 ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩⟩).val
  have hzero : f e.1 = e.2 := by simp [f]
  have hmap1 (x : {i // i ∈ R1}) : f x.val = (p1 x).val := by
    obtain ⟨hne,hxA⟩ := Finset.mem_erase.mp x.property
    simp [f,hne,hxA]
  have hmap2 (x : {i // i ∈ R2}) : f x.val = (p2 x).val := by
    have hxA : x.val ∉ A := (Finset.mem_sdiff.mp x.property).2
    have hne : x.val ≠ e.1 := by intro h; exact hxA (h ▸ heA)
    simp [f,hne,hxA]
  have hsurj : Function.Surjective f := by
    intro y
    by_cases hy : y = e.2
    · subst y
      exact ⟨e.1,hzero⟩
    by_cases hyB : y ∈ B
    · let z : {j // j ∈ C2} := ⟨y,Finset.mem_erase.mpr ⟨hy,hyB⟩⟩
      refine ⟨(p2.symm z).val,?_⟩
      simpa [z] using hmap2 (p2.symm z)
    · let z : {j // j ∈ C1} :=
        ⟨y,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hyB⟩⟩
      refine ⟨(p1.symm z).val,?_⟩
      simpa [z] using hmap1 (p1.symm z)
  let p : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj,hsurj⟩
  refine ⟨p,?_⟩
  intro x
  change (x,f x) ∈ _
  by_cases hxe : x = e.1
  · have hpair : (x,f x) = e := Prod.ext hxe (by rw [hxe,hzero])
    exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hpair)
  by_cases hxA : x ∈ A
  · let z : {i // i ∈ R1} := ⟨x,Finset.mem_erase.mpr ⟨hxe,hxA⟩⟩
    have hf : f x = (p1 z).val := hmap1 z
    have hnotZ : (x,f x) ∉ Z := by rw [hf]; exact hp1 z
    have hnotB : f x ∉ B := by
      rw [hf]
      exact (Finset.mem_sdiff.mp (p1 z).property).2
    refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_,hnotZ⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hm => hnotB (Finset.mem_product.mp hm).2⟩
  · let z : {i // i ∈ R2} :=
      ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hxA⟩⟩
    have hf : f x = (p2 z).val := hmap2 z
    have hnotZ : (x,f x) ∉ Z := by rw [hf]; exact hp2 z
    refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_,hnotZ⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hm => hxA (Finset.mem_product.mp hm).1⟩

end PEqualNP.Outside.L_pcx_538_aux.ORSuff

namespace PEqualNP.Outside.L_pcx_538_aux.ORSuff

theorem empty_rectangle_no_matching {n : Nat}
    (A B : Finset (Fin n)) (hsum : A.card+B.card = n+1) :
    ¬ ∃ p : Equiv.Perm (Fin n), ∀ i,
      (i,p i) ∈ Finset.univ \ (A ×ˢ B) := by
  classical
  rintro ⟨p,hp⟩
  have hs : A.image p ⊆ Finset.univ \ B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hpB
    exact (Finset.mem_sdiff.mp (hp x)).2 (Finset.mem_product.mpr ⟨hx,hpB⟩)
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective A p.injective,
    Finset.card_sdiff_of_subset (Finset.subset_univ B),
    Finset.card_univ,Fintype.card_fin] at hc
  have hBcard : B.card ≤ n := by simpa using Finset.card_le_univ B
  omega

theorem rectangle_OR_compiler {n : Nat}
    (A B : Finset (Fin n)) (s : Nat)
    (hsum : A.card+B.card = n+1)
    (hsideA : A.card = 1 ∨ s+2 ≤ A.card)
    (hsideB : B.card = 1 ∨ s+2 ≤ B.card)
    (D : Finset (Fin n × Fin n)) (hD : D ⊆ A ×ˢ B) :
    let F := Finset.univ \ (A ×ˢ B)
    Disjoint F D ∧ ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
      ((∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ X) ↔
        1 ≤ X.card) := by
  classical
  let F := Finset.univ \ (A ×ˢ B)
  change Disjoint F D ∧ _
  have hno : ¬ ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ F :=
    empty_rectangle_no_matching A B hsum
  constructor
  · apply Finset.disjoint_left.mpr
    intro e heF heD
    exact (Finset.mem_sdiff.mp heF).2 (hD heD)
  · intro X hXD Z hZF hZ
    constructor
    · rintro ⟨p,hp⟩
      by_contra hh
      have hX : X = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hno
      refine ⟨p,?_⟩
      intro i
      have hm := hp i
      rw [hX,Finset.union_empty] at hm
      exact (Finset.mem_sdiff.mp hm).1
    · intro hX
      obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      obtain ⟨heA,heB⟩ := Finset.mem_product.mp (hD (hXD he))
      obtain ⟨p,hp⟩ := rectangle_activation A B s hsum hsideA hsideB e heA heB Z hZ
      refine ⟨p,?_⟩
      intro i
      rcases Finset.mem_union.mp (hp i) with hf | heq
      · exact Finset.mem_union_left _ hf
      · exact Finset.mem_union_right _ ((Finset.mem_singleton.mp heq).symm ▸ he)

end PEqualNP.Outside.L_pcx_538_aux.ORSuff

namespace PEqualNP.Outside.L_pcx_538_aux.ORSuff

theorem balanced_product (m : Nat) :
    (m/2)*(m-m/2) = m^2/4 := by
  have hs : m/2+(m-m/2) = m := by omega
  have hm : m = 2*(m/2) ∨ m = 2*(m/2)+1 := by omega
  rcases hm with hm | hm
  · have he : m^2 = ((m/2)*(m-m/2))*4 := by nlinarith
    rw [he,Nat.mul_div_cancel _ (by decide)]
  · have he : m^2 = ((m/2)*(m-m/2))*4+1 := by nlinarith
    omega

theorem OR_from_sizes (n m s a b : Nat)
    (ha : a ≤ n) (hb : b ≤ n) (hab : a+b = n+1)
    (hsideA : a = 1 ∨ s+2 ≤ a) (hsideB : b = 1 ∨ s+2 ≤ b)
    (hm : m ≤ a*b) :
    ∃ F D : Finset (Fin n × Fin n), Disjoint F D ∧ D.card = m ∧
      ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
        ((∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ X) ↔
          1 ≤ X.card) := by
  classical
  obtain ⟨A,hAu,hA⟩ := Finset.exists_subset_card_eq
    (by simpa using ha : a ≤ (Finset.univ : Finset (Fin n)).card)
  obtain ⟨B,hBu,hB⟩ := Finset.exists_subset_card_eq
    (by simpa using hb : b ≤ (Finset.univ : Finset (Fin n)).card)
  have hrectcard : m ≤ (A ×ˢ B).card := by
    simpa only [Finset.card_product,hA,hB] using hm
  obtain ⟨D,hD,hDm⟩ := Finset.exists_subset_card_eq hrectcard
  have hc := rectangle_OR_compiler A B s
    (by simpa only [hA,hB] using hab)
    (by simpa only [hA] using hsideA)
    (by simpa only [hB] using hsideB) D hD
  exact ⟨Finset.univ \ (A ×ˢ B),D,hc.1,hDm,hc.2⟩

theorem OR_sufficiency (n m s : Nat) (hn : s+2 ≤ n)
    (hm : m ≤ n ∨ (2*s+3 ≤ n ∧ m ≤ (n+1)^2/4)) :
    ∃ F D : Finset (Fin n × Fin n), Disjoint F D ∧ D.card = m ∧
      ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
        ((∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ X) ↔
          1 ≤ X.card) := by
  rcases hm with hm | ⟨hnlarge,hm⟩
  · apply OR_from_sizes n m s 1 n (by omega) (by omega) (by omega)
      (Or.inl rfl) (Or.inr hn)
    simpa using hm
  · let a := (n+1)/2
    let b := n+1-a
    have ha : a ≤ n := by dsimp [a]; omega
    have hb : b ≤ n := by dsimp [b,a]; omega
    have hab : a+b = n+1 := by dsimp [b,a]; omega
    have hsa : s+2 ≤ a := by dsimp [a]; omega
    have hsb : s+2 ≤ b := by dsimp [b,a]; omega
    apply OR_from_sizes n m s a b ha hb hab (Or.inr hsa) (Or.inr hsb)
    change m ≤ ((n+1)/2)*(n+1-(n+1)/2)
    rw [balanced_product]
    exact hm

end PEqualNP.Outside.L_pcx_538_aux.ORSuff

namespace PEqualNP.Outside.L_pcx_538_aux.ORCase

theorem OR_iff (n m s : Nat) (hm : 1 < m) :
    (∃ F D : Finset (Fin n × Fin n), Disjoint F D ∧ D.card = m ∧
      ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
        ((∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ X) ↔
          1 ≤ X.card)) ↔
    s+2 ≤ n ∧ (m ≤ n ∨ (2*s+3 ≤ n ∧ m ≤ (n+1)^2/4)) := by
  constructor
  · rintro ⟨F,D,hFD,hDm,hmodel⟩
    have h := PEqualNP.Outside.L_pcx_538_aux.ORLower.robust_or_necessary F D s
      (by simpa only [hDm] using hm) hmodel
    simpa only [hDm] using h
  · rintro ⟨hn,hm⟩
    exact PEqualNP.Outside.L_pcx_538_aux.ORSuff.OR_sufficiency n m s hn hm

end PEqualNP.Outside.L_pcx_538_aux.ORCase

namespace PEqualNP.Outside.L_pcx_538_aux.ORSuff

theorem rectangle_partial_activation {n : Nat}
    (A B R C : Finset (Fin n)) (I Z : Finset (Fin n × Fin n))
    (hRA : R ⊆ A) (hCB : C ⊆ B)
    (p0 : {x // x ∈ R} ≃ {y // y ∈ C})
    (hI : ∀ x, (x.val,(p0 x).val) ∈ I)
    (hsum : A.card+B.card = n+R.card)
    (hcapA : A.card-R.card = 0 ∨ Z.card < A.card-R.card)
    (hcapB : B.card-C.card = 0 ∨ Z.card < B.card-C.card) :
    ∃ p : Equiv.Perm (Fin n), ∀ i,
      (i,p i) ∈ ((Finset.univ \ (A ×ˢ B)) \ Z) ∪ I := by
  classical
  let R1 := A \ R
  let C1 := Finset.univ \ B
  let R2 := Finset.univ \ A
  let C2 := B \ C
  have hRC : R.card = C.card := by simpa using Fintype.card_congr p0
  have hR1 : R1.card = A.card-R.card := Finset.card_sdiff_of_subset hRA
  have hC2 : C2.card = B.card-C.card := Finset.card_sdiff_of_subset hCB
  have hC1 : C1.card = n-B.card := by
    dsimp [C1]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B)]
    simp
  have hR2 : R2.card = n-A.card := by
    dsimp [R2]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A)]
    simp
  have hAcard : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hBcard : B.card ≤ n := by simpa using Finset.card_le_univ B
  have hRcard : R.card ≤ A.card := Finset.card_le_card hRA
  have hCcard : C.card ≤ B.card := Finset.card_le_card hCB
  have hcard1 : R1.card = C1.card := by omega
  have hcard2 : R2.card = C2.card := by omega
  have hcap1 : R1.card = 0 ∨ Z.card < R1.card := by simpa only [hR1] using hcapA
  have hcap2 : R2.card = 0 ∨ Z.card < R2.card := by simpa only [hcard2,hC2] using hcapB
  obtain ⟨p1,hp1⟩ := block_matching_avoiding R1 C1 hcard1 Z hcap1
  obtain ⟨p2,hp2⟩ := block_matching_avoiding R2 C2 hcard2 Z hcap2
  let f : Fin n → Fin n := fun x =>
    if hxR : x ∈ R then (p0 ⟨x,hxR⟩).val else
      if hxA : x ∈ A then (p1 ⟨x,Finset.mem_sdiff.mpr ⟨hxA,hxR⟩⟩).val else
        (p2 ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hxA⟩⟩).val
  have hmap0 (x : {i // i ∈ R}) : f x.val = (p0 x).val := by
    simp [f,x.property]
  have hmap1 (x : {i // i ∈ R1}) : f x.val = (p1 x).val := by
    obtain ⟨hxA,hxR⟩ := Finset.mem_sdiff.mp x.property
    simp [f,hxR,hxA]
  have hmap2 (x : {i // i ∈ R2}) : f x.val = (p2 x).val := by
    have hxA : x.val ∉ A := (Finset.mem_sdiff.mp x.property).2
    have hxR : x.val ∉ R := fun h => hxA (hRA h)
    simp [f,hxR,hxA]
  have hsurj : Function.Surjective f := by
    intro y
    by_cases hyC : y ∈ C
    · let z : {j // j ∈ C} := ⟨y,hyC⟩
      refine ⟨(p0.symm z).val,?_⟩
      simpa [z] using hmap0 (p0.symm z)
    by_cases hyB : y ∈ B
    · let z : {j // j ∈ C2} := ⟨y,Finset.mem_sdiff.mpr ⟨hyB,hyC⟩⟩
      refine ⟨(p2.symm z).val,?_⟩
      simpa [z] using hmap2 (p2.symm z)
    · let z : {j // j ∈ C1} :=
        ⟨y,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hyB⟩⟩
      refine ⟨(p1.symm z).val,?_⟩
      simpa [z] using hmap1 (p1.symm z)
  let p : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj,hsurj⟩
  refine ⟨p,?_⟩
  intro x
  change (x,f x) ∈ _
  by_cases hxR : x ∈ R
  · let z : {i // i ∈ R} := ⟨x,hxR⟩
    have hf : f x = (p0 z).val := hmap0 z
    apply Finset.mem_union_right
    rw [hf]
    exact hI z
  by_cases hxA : x ∈ A
  · let z : {i // i ∈ R1} := ⟨x,Finset.mem_sdiff.mpr ⟨hxA,hxR⟩⟩
    have hf : f x = (p1 z).val := hmap1 z
    have hnotZ : (x,f x) ∉ Z := by rw [hf]; exact hp1 z
    have hnotB : f x ∉ B := by
      rw [hf]
      exact (Finset.mem_sdiff.mp (p1 z).property).2
    refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_,hnotZ⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hm => hnotB (Finset.mem_product.mp hm).2⟩
  · let z : {i // i ∈ R2} :=
      ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hxA⟩⟩
    have hf : f x = (p2 z).val := hmap2 z
    have hnotZ : (x,f x) ∉ Z := by rw [hf]; exact hp2 z
    refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_,hnotZ⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hm => hxA (Finset.mem_product.mp hm).1⟩

end PEqualNP.Outside.L_pcx_538_aux.ORSuff

namespace PEqualNP.Outside.L_pcx_538_aux.ORSuff

theorem matching_partial_bijection {n : Nat}
    (I : Finset (Fin n × Fin n))
    (hfst : ∀ e ∈ I, ∀ f ∈ I, e.1 = f.1 → e = f)
    (hsnd : ∀ e ∈ I, ∀ f ∈ I, e.2 = f.2 → e = f) :
    ∃ p0 : {x // x ∈ I.image Prod.fst} ≃ {y // y ∈ I.image Prod.snd},
      ∀ x, (x.val,(p0 x).val) ∈ I := by
  classical
  let R := I.image Prod.fst
  let C := I.image Prod.snd
  have hrow : ∀ x : {x // x ∈ R}, ∃ y, (x.val,y) ∈ I := by
    intro x
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp x.property
    refine ⟨e.2,?_⟩
    have hh : (x.val,e.2) = e := Prod.ext heq.symm rfl
    exact hh.symm ▸ he
  choose g hg using hrow
  let f : {x // x ∈ R} → {y // y ∈ C} := fun x =>
    ⟨g x,Finset.mem_image.mpr ⟨(x.val,g x),hg x,rfl⟩⟩
  have hinj : Function.Injective f := by
    intro x y h
    have hc : g x = g y := congrArg Subtype.val h
    have heq := hsnd (x.val,g x) (hg x) (y.val,g y) (hg y) hc
    exact Subtype.ext (congrArg Prod.fst heq)
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp y.property
    let x : {i // i ∈ R} := ⟨e.1,Finset.mem_image.mpr ⟨e,he,rfl⟩⟩
    have hh : (x.val,g x) = e := hfst _ (hg x) e he rfl
    refine ⟨x,Subtype.ext ?_⟩
    exact (congrArg Prod.snd hh).trans heq
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,fun x => hg x⟩

theorem selected_matching_activation {n : Nat}
    (A B : Finset (Fin n)) (I Z : Finset (Fin n × Fin n))
    (hsub : I ⊆ A ×ˢ B)
    (hfst : ∀ e ∈ I, ∀ f ∈ I, e.1 = f.1 → e = f)
    (hsnd : ∀ e ∈ I, ∀ f ∈ I, e.2 = f.2 → e = f)
    (hsum : A.card+B.card = n+I.card)
    (hcapA : A.card-I.card = 0 ∨ Z.card < A.card-I.card)
    (hcapB : B.card-I.card = 0 ∨ Z.card < B.card-I.card) :
    ∃ p : Equiv.Perm (Fin n), ∀ i,
      (i,p i) ∈ ((Finset.univ \ (A ×ˢ B)) \ Z) ∪ I := by
  classical
  let R := I.image Prod.fst
  let C := I.image Prod.snd
  have hrowcard : R.card = I.card := by
    symm
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he
      exact Finset.mem_image.mpr ⟨e,he,rfl⟩
    · intro e he f hf h
      exact hfst e he f hf h
    · intro x hx
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨e,he,rfl⟩
  have hcolcard : C.card = I.card := by
    symm
    apply Finset.card_bij (fun e _ => e.2)
    · intro e he
      exact Finset.mem_image.mpr ⟨e,he,rfl⟩
    · intro e he f hf h
      exact hsnd e he f hf h
    · intro y hy
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨e,he,rfl⟩
  have hRA : R ⊆ A := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (hsub he)).1
  have hCB : C ⊆ B := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_product.mp (hsub he)).2
  obtain ⟨p0,hp0⟩ := matching_partial_bijection I hfst hsnd
  apply rectangle_partial_activation A B R C I Z hRA hCB p0 hp0
  · simpa only [hrowcard] using hsum
  · simpa only [hrowcard] using hcapA
  · simpa only [hcolcard] using hcapB

end PEqualNP.Outside.L_pcx_538_aux.ORSuff

namespace PEqualNP.Outside.L_pcx_538_aux.ORSuff

theorem rectangle_threshold_compiler {n : Nat}
    (A B : Finset (Fin n)) (q s : Nat)
    (hsum : A.card+B.card = n+q)
    (hcapA : A.card-q = 0 ∨ s < A.card-q)
    (hcapB : B.card-q = 0 ∨ s < B.card-q)
    (D : Finset (Fin n × Fin n)) (hD : D ⊆ A ×ˢ B)
    (hfst : ∀ e ∈ D, ∀ f ∈ D, e.1 = f.1 → e = f)
    (hsnd : ∀ e ∈ D, ∀ f ∈ D, e.2 = f.2 → e = f) :
    let F := Finset.univ \ (A ×ˢ B)
    Disjoint F D ∧ ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
      ((∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ X) ↔
        q ≤ X.card) := by
  classical
  let F := Finset.univ \ (A ×ˢ B)
  change Disjoint F D ∧ _
  constructor
  · apply Finset.disjoint_left.mpr
    intro e heF heD
    exact (Finset.mem_sdiff.mp heF).2 (hD heD)
  · intro X hXD Z hZF hZ
    constructor
    · rintro ⟨p,hp⟩
      have himage : A.image p ⊆ (Finset.univ \ B) ∪ X.image Prod.snd := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        rcases Finset.mem_union.mp (hp x) with hf | hX
        · apply Finset.mem_union_left
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
          intro hpB
          have hF := (Finset.mem_sdiff.mp hf).1
          exact (Finset.mem_sdiff.mp hF).2 (Finset.mem_product.mpr ⟨hx,hpB⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(x,p x),hX,rfl⟩)
      have hc := Finset.card_le_card himage
      rw [Finset.card_image_of_injective A p.injective] at hc
      have hu := Finset.card_union_le (Finset.univ \ B) (X.image Prod.snd)
      have hi : (X.image Prod.snd).card ≤ X.card := Finset.card_image_le
      have hb : (Finset.univ \ B).card = n-B.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ B)]
        simp
      have hBcard : B.card ≤ n := by simpa using Finset.card_le_univ B
      omega
    · intro hXcard
      obtain ⟨I,hIX,hIq⟩ := Finset.exists_subset_card_eq hXcard
      have hID : I ⊆ D := hIX.trans hXD
      have hIfst : ∀ e ∈ I, ∀ f ∈ I, e.1 = f.1 → e = f := by
        intro e he f hf hh
        exact hfst e (hID he) f (hID hf) hh
      have hIsnd : ∀ e ∈ I, ∀ f ∈ I, e.2 = f.2 → e = f := by
        intro e he f hf hh
        exact hsnd e (hID he) f (hID hf) hh
      have hsumI : A.card+B.card = n+I.card := by simpa only [hIq] using hsum
      have hIA : A.card-I.card = 0 ∨ Z.card < A.card-I.card := by
        rcases hcapA with h | h <;> rw [hIq] <;> omega
      have hIB : B.card-I.card = 0 ∨ Z.card < B.card-I.card := by
        rcases hcapB with h | h <;> rw [hIq] <;> omega
      obtain ⟨p,hp⟩ := selected_matching_activation A B I Z
        (hID.trans hD) hIfst hIsnd hsumI hIA hIB
      refine ⟨p,?_⟩
      intro i
      rcases Finset.mem_union.mp (hp i) with hf | hi
      · exact Finset.mem_union_left _ hf
      · exact Finset.mem_union_right _ (hIX hi)

end PEqualNP.Outside.L_pcx_538_aux.ORSuff

namespace PEqualNP.Outside.L_pcx_538_aux.ORSuff

theorem middle_from_sizes (n m q s a b : Nat)
    (ha : a ≤ n) (hb : b ≤ n) (hab : a+b = n+q)
    (hmA : m ≤ a) (hmB : m ≤ b)
    (hcapA : a-q = 0 ∨ s < a-q) (hcapB : b-q = 0 ∨ s < b-q) :
    ∃ F D : Finset (Fin n × Fin n), Disjoint F D ∧ D.card = m ∧
      ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
        ((∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ X) ↔
          q ≤ X.card) := by
  classical
  obtain ⟨A,hAu,hA⟩ := Finset.exists_subset_card_eq
    (by simpa using ha : a ≤ (Finset.univ : Finset (Fin n)).card)
  obtain ⟨B,hBu,hB⟩ := Finset.exists_subset_card_eq
    (by simpa using hb : b ≤ (Finset.univ : Finset (Fin n)).card)
  obtain ⟨R,hRA,hR⟩ := Finset.exists_subset_card_eq
    (by simpa only [hA] using hmA : m ≤ A.card)
  obtain ⟨C,hCB,hC⟩ := Finset.exists_subset_card_eq
    (by simpa only [hB] using hmB : m ≤ B.card)
  let p0 : {x // x ∈ R} ≃ {y // y ∈ C} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe,hR,hC])
  let D := (Finset.univ : Finset {x // x ∈ R}).image
    (fun x => (x.val,(p0 x).val))
  have hDcard : D.card = R.card := by
    dsimp [D]
    rw [Finset.card_image_of_injective _
      (by intro x y h; exact Subtype.ext (congrArg Prod.fst h))]
    simp
  have hDsub : D ⊆ A ×ˢ B := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_product.mpr ⟨hRA x.property,hCB (p0 x).property⟩
  have hfst : ∀ e ∈ D, ∀ f ∈ D, e.1 = f.1 → e = f := by
    intro e he f hf h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hf
    have hh : x = y := Subtype.ext h
    subst y
    rfl
  have hsnd : ∀ e ∈ D, ∀ f ∈ D, e.2 = f.2 → e = f := by
    intro e he f hf h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hf
    have hh : x = y := p0.injective (Subtype.ext h)
    subst y
    rfl
  have hc := rectangle_threshold_compiler A B q s
    (by simpa only [hA,hB] using hab)
    (by simpa only [hA] using hcapA)
    (by simpa only [hB] using hcapB) D hDsub hfst hsnd
  exact ⟨Finset.univ \ (A ×ˢ B),D,hc.1,hDcard.trans hR,hc.2⟩

theorem middle_sufficiency (n m q s : Nat) (hq : 1 < q) (hqm : q < m)
    (hbound : 2*max m (q+s+1) ≤ n+q) :
    ∃ F D : Finset (Fin n × Fin n), Disjoint F D ∧ D.card = m ∧
      ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
        ((∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ (F \ Z) ∪ X) ↔
          q ≤ X.card) := by
  let a := max m (q+s+1)
  let b := n+q-a
  have hma : m ≤ a := Nat.le_max_left _ _
  have hqa : q+s+1 ≤ a := Nat.le_max_right _ _
  have h2a : 2*a ≤ n+q := hbound
  have hba : a ≤ b := by dsimp [b]; omega
  have ha : a ≤ n := by omega
  have hb : b ≤ n := by dsimp [b]; omega
  have hab : a+b = n+q := by dsimp [b]; omega
  have hmb : m ≤ b := by omega
  have hcapA : s < a-q := by omega
  have hcapB : s < b-q := by omega
  exact middle_from_sizes n m q s a b ha hb hab hma hmb
    (Or.inr hcapA) (Or.inr hcapB)

end PEqualNP.Outside.L_pcx_538_aux.ORSuff

namespace PEqualNP.Outside.L_pcx_538_aux.Middle
open PEqualNP.Outside.L_pcx_538_aux.And

theorem selected_marks_mandatory {n q : Nat}
    (F D I : Finset (Fin n × Fin n))
    (h : ∀ X ⊆ D, PM (F ∪ X) ↔ q ≤ X.card)
    (hID : I ⊆ D) (hI : I.card = q)
    (p : Equiv.Perm (Fin n)) (hp : ∀ i, (i,p i) ∈ F ∪ I) :
    ∀ e ∈ I, p e.1 = e.2 := by
  apply mandatory F I (fun X hX => ?_) p hp
  simpa only [hI] using h X (hX.trans hID)

theorem pair_marks_in_permutation {n q : Nat} (hq : 2 ≤ q)
    (F D : Finset (Fin n × Fin n)) (hqm : q ≤ D.card)
    (h : ∀ X ⊆ D, PM (F ∪ X) ↔ q ≤ X.card)
    (e f : Fin n × Fin n) (he : e ∈ D) (hf : f ∈ D) :
    ∃ p : Equiv.Perm (Fin n), p e.1 = e.2 ∧ p f.1 = f.2 := by
  classical
  have hs : ({e,f} : Finset (Fin n × Fin n)) ⊆ D := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact he
    · exact (Finset.mem_singleton.mp ha) ▸ hf
  have hc : ({e,f} : Finset (Fin n × Fin n)).card ≤ q := by
    have hh := Finset.card_insert_le e ({f} : Finset (Fin n × Fin n))
    simp only [Finset.card_singleton] at hh
    omega
  obtain ⟨I,hsmall,hID,hI⟩ := Finset.exists_subsuperset_card_eq hs hc hqm
  obtain ⟨p,hp⟩ := (h I hID).mpr (by omega)
  have hm := selected_marks_mandatory F D I h hID hI p hp
  exact ⟨p,hm e (hsmall (by simp)),hm f (hsmall (by simp))⟩

theorem marks_are_matching {n q : Nat} (hq : 2 ≤ q)
    (F D : Finset (Fin n × Fin n)) (hqm : q ≤ D.card)
    (h : ∀ X ⊆ D, PM (F ∪ X) ↔ q ≤ X.card) :
    Set.InjOn Prod.fst (D : Set (Fin n × Fin n)) ∧
      Set.InjOn Prod.snd (D : Set (Fin n × Fin n)) := by
  constructor
  · intro e he f hf heq
    obtain ⟨p,hpe,hpf⟩ := pair_marks_in_permutation hq F D hqm h e f he hf
    exact Prod.ext heq (hpe.symm.trans ((congrArg p heq).trans hpf))
  · intro e he f hf heq
    obtain ⟨p,hpe,hpf⟩ := pair_marks_in_permutation hq F D hqm h e f he hf
    exact Prod.ext (p.injective (hpe.trans (heq.trans hpf.symm))) heq

theorem mark_card_le_order {n q : Nat} (hq : 2 ≤ q)
    (F D : Finset (Fin n × Fin n)) (hqm : q ≤ D.card)
    (h : ∀ X ⊆ D, PM (F ∪ X) ↔ q ≤ X.card) : D.card ≤ n := by
  classical
  have hi := (marks_are_matching hq F D hqm h).1
  have hc : (D.image Prod.fst).card = D.card := Finset.card_image_iff.mpr hi
  have hb := Finset.card_le_univ (D.image Prod.fst)
  simpa only [hc,Fintype.card_fin] using hb

end PEqualNP.Outside.L_pcx_538_aux.Middle

namespace PEqualNP.Outside.L_pcx_538_aux.Transport
open PEqualNP.Outside.L_pcx_538_aux.And

def pull {n} (f g : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => (f e.1,g e.2) ∈ A)

def point {n} (f g : Equiv.Perm (Fin n)) (e : Fin n × Fin n) : Fin n × Fin n :=
  (f.symm e.1,g.symm e.2)

@[simp] theorem mem_pull {n} (f g : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n))
    (e : Fin n × Fin n) : e ∈ pull f g A ↔ (f e.1,g e.2) ∈ A := by simp [pull]

theorem pull_card {n} (f g : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n)) :
    (pull f g A).card = A.card := by
  apply Finset.card_bij (fun e _ => (f e.1,g e.2))
  · intro e he; exact (mem_pull f g A e).mp he
  · intro a ha b hb hh
    apply Prod.ext
    · exact f.injective (congrArg Prod.fst hh)
    · exact g.injective (congrArg Prod.snd hh)
  · intro e he
    exact ⟨point f g e,by simpa [point] using he,by simp [point]⟩

theorem pm_pull_iff {n} (f g : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n)) :
    PM A ↔ PM (pull f g A) := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨(f.trans t).trans g.symm,?_⟩
    intro i
    apply (mem_pull f g A _).mpr
    simpa using ht (f i)
  · rintro ⟨t,ht⟩
    refine ⟨(f.symm.trans t).trans g,?_⟩
    intro i
    have hh := (mem_pull f g A _).mp (ht (f.symm i))
    simpa using hh

@[simp] theorem pull_union {n} (f g : Equiv.Perm (Fin n)) (A B : Finset (Fin n × Fin n)) :
    pull f g (A ∪ B) = pull f g A ∪ pull f g B := by
  ext e; simp
@[simp] theorem pull_inter {n} (f g : Equiv.Perm (Fin n)) (A B : Finset (Fin n × Fin n)) :
    pull f g (A ∩ B) = pull f g A ∩ pull f g B := by
  ext e; simp
@[simp] theorem pull_sdiff {n} (f g : Equiv.Perm (Fin n)) (A B : Finset (Fin n × Fin n)) :
    pull f g (A \ B) = pull f g A \ pull f g B := by
  ext e; simp
@[simp] theorem pull_univ {n} (f g : Equiv.Perm (Fin n)) :
    pull f g (Finset.univ : Finset (Fin n × Fin n)) = Finset.univ := by
  ext e; simp

@[simp] theorem pull_singleton {n} (f g : Equiv.Perm (Fin n)) (e : Fin n × Fin n) :
    pull f g {e} = {point f g e} := by
  ext ⟨a,b⟩
  simp [pull,point,Prod.ext_iff,Equiv.apply_eq_iff_eq_symm_apply]

@[simp] theorem pull_insert {n} (f g : Equiv.Perm (Fin n)) (e : Fin n × Fin n)
    (A : Finset (Fin n × Fin n)) : pull f g (insert e A) = insert (point f g e) (pull f g A) := by
  rw [← Finset.singleton_union,pull_union,pull_singleton,Finset.singleton_union]

@[simp] theorem pull_erase {n} (f g : Equiv.Perm (Fin n)) (e : Fin n × Fin n)
    (A : Finset (Fin n × Fin n)) : pull f g (A.erase e) = (pull f g A).erase (point f g e) := by
  rw [← Finset.sdiff_singleton_eq_erase,pull_sdiff,pull_singleton,Finset.sdiff_singleton_eq_erase]

@[simp] theorem pull_inverse {n} (f g : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n)) :
    pull f.symm g.symm (pull f g A) = A := by
  ext ⟨a,b⟩
  simp

end PEqualNP.Outside.L_pcx_538_aux.Transport

namespace PEqualNP.Outside.L_pcx_538_aux.Normalize
open PEqualNP.Outside.L_pcx_538_aux.And PEqualNP.Outside.L_pcx_538_aux.Transport

theorem pull_mono {n} (f g : Equiv.Perm (Fin n)) {A B : Finset (Fin n × Fin n)}
    (h : A ⊆ B) : pull f g A ⊆ pull f g B := by
  intro e he
  exact (mem_pull f g B e).mpr (h ((mem_pull f g A e).mp he))

theorem threshold_pull {n q} (f g : Equiv.Perm (Fin n)) (F D : Finset (Fin n × Fin n))
    (h : ∀ X ⊆ D, PM (F ∪ X) ↔ q ≤ X.card) :
    ∀ X ⊆ pull f g D, PM (pull f g F ∪ X) ↔ q ≤ X.card := by
  intro X hX
  let Y := pull f.symm g.symm X
  have hY : Y ⊆ D := by
    have hh := pull_mono f.symm g.symm hX
    simpa only [pull_inverse] using hh
  have hback : pull f g Y = X := by simpa [Y] using pull_inverse f.symm g.symm X
  have hh : PM (F ∪ Y) ↔ PM (pull f g F ∪ X) := by
    simpa only [pull_union,hback] using pm_pull_iff f g (F ∪ Y)
  have hcard : Y.card = X.card := pull_card f.symm g.symm X
  exact hh.symm.trans (by simpa only [hcard] using h Y hY)

def diag {n} (S : Finset (Fin n)) : Finset (Fin n × Fin n) := S.image (fun i => (i,i))

theorem robust_threshold_pull {n q s} (f g : Equiv.Perm (Fin n))
    (F D : Finset (Fin n × Fin n))
    (h : ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
      (PM ((F \ Z) ∪ X) ↔ q ≤ X.card)) :
    ∀ X ⊆ pull f g D, ∀ Z ⊆ pull f g F, Z.card ≤ s →
      (PM (((pull f g F) \ Z) ∪ X) ↔ q ≤ X.card) := by
  intro X hX Z hZ hZcard
  let Y := pull f.symm g.symm X
  let W := pull f.symm g.symm Z
  have hY : Y ⊆ D := by
    have hh := pull_mono f.symm g.symm hX
    simpa only [pull_inverse] using hh
  have hW : W ⊆ F := by
    have hh := pull_mono f.symm g.symm hZ
    simpa only [pull_inverse] using hh
  have hbackY : pull f g Y = X := by simpa [Y] using pull_inverse f.symm g.symm X
  have hbackW : pull f g W = Z := by simpa [W] using pull_inverse f.symm g.symm Z
  have hcardY : Y.card = X.card := pull_card f.symm g.symm X
  have hcardW : W.card = Z.card := pull_card f.symm g.symm Z
  have hh : PM ((F \ W) ∪ Y) ↔ PM (((pull f g F) \ Z) ∪ X) := by
    simpa only [pull_union,pull_sdiff,hbackY,hbackW] using pm_pull_iff f g ((F \ W) ∪ Y)
  exact hh.symm.trans (by simpa only [hcardY] using h Y hY W hW (by omega))

@[simp] theorem mem_diag {n} (S : Finset (Fin n)) (i j : Fin n) :
    (i,j) ∈ diag S ↔ i ∈ S ∧ j = i := by
  constructor
  · intro he
    obtain ⟨a,ha,heq⟩ := Finset.mem_image.mp he
    have hai : a = i := congrArg Prod.fst heq
    have haj : a = j := congrArg Prod.snd heq
    exact ⟨hai ▸ ha,haj.symm.trans hai⟩
  · rintro ⟨hi,hji⟩
    exact Finset.mem_image.mpr ⟨i,hi,Prod.ext rfl hji.symm⟩

theorem normalize_selected {n q} (F D I : Finset (Fin n × Fin n))
    (hFD : Disjoint F D) (hID : I ⊆ D) (hIq : I.card = q)
    (h : ∀ X ⊆ D, PM (F ∪ X) ↔ q ≤ X.card)
    (p : Equiv.Perm (Fin n)) (hp : ∀ i, (i,p i) ∈ F ∪ I) :
    let S := I.image Prod.fst
    let F0 := pull (Equiv.refl (Fin n)) p F
    let D0 := pull (Equiv.refl (Fin n)) p D
    S.card = q ∧ Disjoint F0 D0 ∧
      pull (Equiv.refl (Fin n)) p I = diag S ∧
      (∀ i, i ∉ S → (i,i) ∈ F0) ∧
      (∀ i ∈ S, (i,i) ∉ F0) := by
  classical
  let S := I.image Prod.fst
  have hm : ∀ e ∈ I, p e.1 = e.2 := by
    apply mandatory F I (fun X hX => ?_) p hp
    simpa only [hIq] using h X (hX.trans hID)
  have hi : Set.InjOn Prod.fst (I : Set (Fin n × Fin n)) := by
    intro a ha b hb he
    exact Prod.ext he ((hm a ha).symm.trans ((congrArg p he).trans (hm b hb)))
  have hcard : S.card = q := (Finset.card_image_iff.mpr hi).trans hIq
  have hdiag : pull (Equiv.refl (Fin n)) p I = diag S := by
    ext ⟨i,j⟩
    rw [mem_pull,mem_diag]
    change (i,p j) ∈ I ↔ i ∈ S ∧ j = i
    constructor
    · intro he
      have heq : i = j := p.injective (hm (i,p j) he)
      exact ⟨Finset.mem_image.mpr ⟨(i,p j),he,rfl⟩,heq.symm⟩
    · rintro ⟨hi,hji⟩
      subst j
      obtain ⟨e,he,hr⟩ := Finset.mem_image.mp hi
      have heq : (i,p i) = e := Prod.ext hr.symm (by rw [←hr]; exact hm e he)
      exact heq ▸ he
  refine ⟨hcard,?_,hdiag,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro e heF heD
    exact Finset.disjoint_left.mp hFD ((mem_pull _ _ F e).mp heF) ((mem_pull _ _ D e).mp heD)
  · intro i hi
    apply (mem_pull _ _ F (i,i)).mpr
    rcases Finset.mem_union.mp (hp i) with hf | hI
    · exact hf
    · exact False.elim (hi (Finset.mem_image.mpr ⟨(i,p i),hI,rfl⟩))
  · intro i hi hF
    have hI : (i,i) ∈ pull (Equiv.refl (Fin n)) p I := by rw [hdiag]; exact (mem_diag S i i).mpr ⟨hi,rfl⟩
    have heI := (mem_pull _ _ I (i,i)).mp hI
    have heF := (mem_pull _ _ F (i,i)).mp hF
    exact Finset.disjoint_left.mp hFD heF (hID heI)

end PEqualNP.Outside.L_pcx_538_aux.Normalize

namespace PEqualNP.Outside.L_pcx_538_aux.NormalizedSwaps
open PEqualNP.Outside.L_pcx_538_aux.And PEqualNP.Outside.L_pcx_538_aux.Middle PEqualNP.Outside.L_pcx_538_aux.Normalize

@[simp] theorem diag_card {n} (S : Finset (Fin n)) : (diag S).card = S.card := by
  classical
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

theorem diag_mono {n} {S T : Finset (Fin n)} (h : S ⊆ T) : diag S ⊆ diag T := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_image.mpr ⟨i,h hi,rfl⟩

theorem proper_marks_no_PM {n} (F D : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hSD : diag S ⊆ D)
    (h : ∀ X ⊆ D, PM (F ∪ X) ↔ S.card ≤ X.card) :
    ∀ T ⊆ S, T.card < S.card → ¬ PM (F ∪ diag T) := by
  intro T hT hc hp
  have hh := (h (diag T) ((diag_mono hT).trans hSD)).mp hp
  simp only [diag_card] at hh
  omega

theorem unused_mark_swaps {n} (F D : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hFD : Disjoint F D) (hSD : diag S ⊆ D)
    (hS : 2 ≤ S.card) (hmore : S.card < D.card)
    (hdiag : ∀ x, x ∉ S → (x,x) ∈ F)
    (h : ∀ X ⊆ D, PM (F ∪ X) ↔ S.card ≤ X.card) :
    ∃ f ∈ D, f.1 ∉ S ∧ f.2 ∉ S ∧ f.1 ≠ f.2 ∧
      ∀ i ∈ S, ∃ r : Equiv.Perm (Fin n),
        r f.1 = f.2 ∧
        (∀ j ∈ S, j ≠ i → r j = j) ∧
        (∀ x, (x,r x) ∈ (F ∪ diag (S.erase i)) ∪ {f}) := by
  classical
  have hi := marks_are_matching hS F D (by omega) h
  have hex : ∃ f ∈ D, f ∉ diag S := by
    by_contra! hf
    have hs : D ⊆ diag S := fun e he => hf e he
    have hc := Finset.card_le_card hs
    simp only [diag_card] at hc
    omega
  obtain ⟨f,hfD,hf⟩ := hex
  have hr : f.1 ∉ S := by
    intro hfS
    have hm : (f.1,f.1) ∈ diag S := (mem_diag S _ _).mpr ⟨hfS,rfl⟩
    have heq : f = (f.1,f.1) := hi.1 hfD (hSD hm) rfl
    exact hf (heq ▸ hm)
  have hc : f.2 ∉ S := by
    intro hfS
    have hm : (f.2,f.2) ∈ diag S := (mem_diag S _ _).mpr ⟨hfS,rfl⟩
    have heq : f = (f.2,f.2) := hi.2 hfD (hSD hm) rfl
    exact hf (heq ▸ hm)
  have hrc : f.1 ≠ f.2 := by
    intro heq
    have hfF : f ∈ F := by
      have hm := hdiag f.1 hr
      have he : (f.1,f.1) = f := Prod.ext rfl heq
      exact he ▸ hm
    exact Finset.disjoint_left.mp hFD hfF hfD
  refine ⟨f,hfD,hr,hc,hrc,?_⟩
  intro i hiS
  let T := insert f (diag (S.erase i))
  have hfT : f ∉ diag (S.erase i) := fun he => hf (diag_mono (Finset.erase_subset i S) he)
  have hTcard : T.card = S.card := by
    change (insert f (diag (S.erase i))).card = S.card
    rw [Finset.card_insert_of_notMem hfT,diag_card,Finset.card_erase_of_mem hiS]
    omega
  have hTD : T ⊆ D := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hfD
    · exact hSD (diag_mono (Finset.erase_subset i S) he)
  obtain ⟨r,hrp⟩ := (h T hTD).mpr (by omega)
  have hm := selected_marks_mandatory F D T h hTD hTcard r hrp
  refine ⟨r,hm f (Finset.mem_insert_self _ _),?_,?_⟩
  · intro j hj hji
    apply hm (j,j)
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,hj⟩,rfl⟩)
  · intro x
    rcases Finset.mem_union.mp (hrp x) with he | he
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
    · rcases Finset.mem_insert.mp he with he | he
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr he)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ he)

theorem any_unused_mark_swaps {n} (F D : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hFD : Disjoint F D) (hSD : diag S ⊆ D) (hS : 2 ≤ S.card)
    (hdiag : ∀ x, x ∉ S → (x,x) ∈ F)
    (h : ∀ X ⊆ D, PM (F ∪ X) ↔ S.card ≤ X.card)
    (f : Fin n × Fin n) (hfD : f ∈ D) (hf : f ∉ diag S) :
    f.1 ∉ S ∧ f.2 ∉ S ∧ f.1 ≠ f.2 ∧
      ∀ i ∈ S, ∃ r : Equiv.Perm (Fin n),
        r f.1 = f.2 ∧ (∀ j ∈ S, j ≠ i → r j = j) ∧
        (∀ x, (x,r x) ∈ (F ∪ diag (S.erase i)) ∪ {f}) := by
  classical
  let D' := insert f (diag S)
  have hDsub : D' ⊆ D := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hfD
    · exact hSD he
  have hFD' : Disjoint F D' := Finset.disjoint_left.mpr
    (fun _ heF heD => Finset.disjoint_left.mp hFD heF (hDsub heD))
  have hSD' : diag S ⊆ D' := Finset.subset_insert _ _
  have hMore : S.card < D'.card := by
    change S.card < (insert f (diag S)).card
    rw [Finset.card_insert_of_notMem hf,diag_card]
    omega
  obtain ⟨f',hf',hr',hc',hne',hswap⟩ := unused_mark_swaps F D' S hFD' hSD' hS hMore hdiag
    (fun X hX => h X (hX.trans hDsub))
  have heq : f' = f := by
    rcases Finset.mem_insert.mp hf' with he | he
    · exact he
    · obtain ⟨i,hi,hie⟩ := Finset.mem_image.mp he
      exact False.elim (hr' ((congrArg Prod.fst hie) ▸ hi))
  subst f'
  exact ⟨hr',hc',hne',hswap⟩

end PEqualNP.Outside.L_pcx_538_aux.NormalizedSwaps

namespace PEqualNP.Outside.L_pcx_538_aux.Swap

def loops {n : Nat} (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  S.image (fun x => (x,x))

def PM {n : Nat} (A : Finset (Fin n × Fin n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ x, (x,p x) ∈ A

theorem swap_cycle_contains_new_row {n : Nat}
    (F : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (i : Fin n) (f : Fin n × Fin n) (r : Equiv.Perm (Fin n))
    (hdiag : ∀ x, x ∉ S → (x,x) ∈ F)
    (hr : ∀ x, (x,r x) ∈ (F ∪ loops (S.erase i)) ∪ {f})
    (hno : ¬ PM (F ∪ loops (S.erase i))) :
    r.SameCycle i f.1 := by
  classical
  by_contra hu
  apply hno
  let p : Equiv.Perm (Fin n) := r.cycleOf i
  refine ⟨p,?_⟩
  intro x
  by_cases hx : r.SameCycle i x
  · have hp : p x = r x := by
      simp only [p,Equiv.Perm.cycleOf_apply,if_pos hx]
    rw [hp]
    rcases Finset.mem_union.mp (hr x) with h | h
    · exact h
    · have hxf : x = f.1 := congrArg Prod.fst (Finset.mem_singleton.mp h)
      exact False.elim (hu (hxf ▸ hx))
  · have hp : p x = x := by
      simp only [p,Equiv.Perm.cycleOf_apply,if_neg hx]
    rw [hp]
    by_cases hxS : x ∈ S
    · have hxi : x ≠ i := by
        intro h
        subst x
        exact hx (Equiv.Perm.SameCycle.refl r i)
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨hxi,hxS⟩,rfl⟩)
    · exact Finset.mem_union_left _ (hdiag x hxS)

end PEqualNP.Outside.L_pcx_538_aux.Swap

namespace PEqualNP.Outside.L_pcx_538_aux.Swap

 theorem swap_F_walk {n : Nat}
    (F : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (i : Fin n) (f : Fin n × Fin n) (r : Equiv.Perm (Fin n))
    (hiS : i ∈ S) (huS : f.1 ∉ S) (hvS : f.2 ∉ S)
    (hdiag : ∀ x, x ∉ S → (x,x) ∈ F)
    (hr : ∀ x, (x,r x) ∈ (F ∪ loops (S.erase i)) ∪ {f})
    (hrf : r f.1 = f.2)
    (hfix : ∀ x ∈ S.erase i, r x = x)
    (hno : ¬ PM (F ∪ loops (S.erase i))) :
    ∃ (w : Nat → Fin n) (L a : Nat),
      w 0 = f.2 ∧ w L = f.1 ∧ 0 < a ∧ a < L ∧ w a = i ∧
      ∀ t, t < L → (w t,w (t+1)) ∈ F := by
  classical
  let P := Function.minimalPeriod r f.1
  have hP : 0 < P := Function.minimalPeriod_pos_of_mem_periodicPts (r.injective.mem_periodicPts f.1)
  have hcycle := swap_cycle_contains_new_row F S i f r hdiag hr hno
  obtain ⟨j,hj⟩ := hcycle.symm.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hj
  let k := j % P
  have hk : k < P := Nat.mod_lt _ hP
  have hki : (r^[k]) f.1 = i := Function.iterate_mod_minimalPeriod_eq.trans hj
  have hiu : i ≠ f.1 := by intro h; exact huS (h ▸ hiS)
  have hiv : i ≠ f.2 := by intro h; exact hvS (h ▸ hiS)
  have hk2 : 2 ≤ k := by
    by_contra h
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with hh | hh
    · have he : f.1 = i := by simpa only [hh,Function.iterate_zero,id_eq] using hki
      exact hiu he.symm
    · have he : f.2 = i := by simpa only [hh,Function.iterate_one,hrf] using hki
      exact hiv he.symm
  let w : Nat → Fin n := fun t => (r^[t]) f.2
  have hw (t : Nat) : w t = (r^[t+1]) f.1 := by
    simp only [w,Function.iterate_succ_apply,hrf]
  have hcycN : ∀ b : Nat, r.SameCycle f.1 ((r^[b]) f.1) := by
    intro b
    induction b with
    | zero => exact Equiv.Perm.SameCycle.refl r f.1
    | succ b ih => simpa only [Function.iterate_succ_apply'] using ih.apply_right
  have hcyc (t : Nat) : r.SameCycle f.1 (w t) := by rw [hw];exact hcycN _
  have hnotfixed (t : Nat) : w t ∉ S.erase i := by
    intro ht
    have hfixed := hfix (w t) ht
    have heq := (hcyc t).eq_of_right hfixed
    apply huS
    rw [heq]
    exact (Finset.mem_erase.mp ht).2
  refine ⟨w,P-1,k-1,rfl,?_,by omega,by omega,?_,?_⟩
  · rw [hw]
    have hh : P-1+1 = P := by omega
    rw [hh]
    exact Function.iterate_minimalPeriod
  · rw [hw]
    have hh : k-1+1 = k := by omega
    rw [hh]
    exact hki
  · intro t ht
    have hnotu : w t ≠ f.1 := by
      intro he
      have heq : (r^[t+1]) f.1 = (r^[0]) f.1 := (hw t).symm.trans he
      have hperiod := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (by change t+1 < P;omega) (by change 0 < P;exact hP)).mp heq
      omega
    have hstep : w (t+1) = r (w t) := by simp only [w,Function.iterate_succ_apply']
    rw [hstep]
    rcases Finset.mem_union.mp (hr (w t)) with hb | hf
    · rcases Finset.mem_union.mp hb with hF | hm
      · exact hF
      · obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp hm
        have hxt : x = w t := congrArg Prod.fst heq
        exact False.elim (hnotfixed t (hxt ▸ hx))
    · have heq : w t = f.1 := congrArg Prod.fst (Finset.mem_singleton.mp hf)
      exact False.elim (hnotu heq)

end PEqualNP.Outside.L_pcx_538_aux.Swap

namespace PEqualNP.Outside.L_pcx_538_aux.Cycle

noncomputable def cycleEmbedding {n k : Nat} (_hk : 0 < k)
    (a : Fin k ↪ Fin n) : Equiv.Perm (Fin n) :=
  (finRotate k).viaEmbedding a

theorem cycleEmbedding_apply {n k : Nat} (hk : 0 < k)
    (a : Fin k ↪ Fin n) (i : Fin k) :
    cycleEmbedding hk a (a i) = a (finRotate k i) := by
  exact Equiv.Perm.viaEmbedding_apply _ _ _

theorem cycleEmbedding_fixed {n k : Nat} (hk : 0 < k)
    (a : Fin k ↪ Fin n) (x : Fin n) (hx : x ∉ Set.range a) :
    cycleEmbedding hk a x = x := by
  exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx

theorem cycleEmbedding_apply_mod {n k : Nat} (hk : 0 < k)
    (a : Fin k ↪ Fin n) (i : Fin k) :
    cycleEmbedding hk a (a i) = a ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩ := by
  rw [cycleEmbedding_apply]
  congr 1
  apply Fin.ext
  rw [finRotate_apply]
  change (i.val + 1 % k) % k = (i.val + 1) % k
  exact Nat.add_mod_mod _ _ _

theorem cycle_repair_erase {n k : Nat} (hk : 0 < k)
    (F : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : Fin k ↪ Fin n)
    (hcycle : ∀ i, (a i, a (finRotate k i)) ∈ F)
    (houtside : ∀ x, x ∉ S → (x,x) ∈ F)
    (i : Fin k) :
    ∃ τ : Equiv.Perm (Fin n), ∀ x,
      (x, τ x) ∈ F ∪ ((S.erase (a i)).image (fun x => (x,x))) := by
  classical
  refine ⟨cycleEmbedding hk a, ?_⟩
  intro x
  by_cases hx : x ∈ Set.range a
  · obtain ⟨j,rfl⟩ := hx
    exact Finset.mem_union_left _ (by simpa only [cycleEmbedding_apply] using hcycle j)
  · rw [cycleEmbedding_fixed hk a x hx]
    by_cases hs : x ∈ S
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨x, Finset.mem_erase.mpr ⟨?_,hs⟩,rfl⟩
      intro h
      exact hx ⟨i,h.symm⟩
    · exact Finset.mem_union_left _ (houtside x hs)

theorem cycle_no_marked {n k : Nat} (hk : 0 < k)
    (F : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : Fin k ↪ Fin n)
    (hcycle : ∀ i, (a i, a (finRotate k i)) ∈ F)
    (houtside : ∀ x, x ∉ S → (x,x) ∈ F)
    (hminimal : ∀ T : Finset (Fin n), T ⊆ S → T.card < S.card →
      ¬ ∃ τ : Equiv.Perm (Fin n), ∀ x,
        (x,τ x) ∈ F ∪ (T.image (fun x => (x,x)))) :
    ∀ i, a i ∉ S := by
  classical
  intro i hi
  exact hminimal (S.erase (a i)) (Finset.erase_subset _ _)
    (Finset.card_erase_lt_of_mem hi) (cycle_repair_erase hk F S a hcycle houtside i)

end PEqualNP.Outside.L_pcx_538_aux.Cycle

namespace PEqualNP.Outside.L_pcx_538_aux.Cycle

private theorem shorten_walk {n l : Nat} (F : Finset (Fin n × Fin n))
    (s : Fin n) (w : Nat → Fin n) (h0 : w 0 = s) (he : w l = s)
    (hw : ∀ t, t < l → (w t,w (t+1)) ∈ F)
    (a b : Nat) (hab : a < b) (hbl : b < l) (heq : w a = w b) :
    ∃ L : Nat, ∃ v : Nat → Fin n, 0 < L ∧ L < l ∧ v 0 = s ∧ v L = s ∧
      ∀ t, t < L → (v t,v (t+1)) ∈ F := by
  let d := b-a
  let L := l-d
  let v := fun t => if t < a then w t else w (t+d)
  have hd : 0 < d := by dsimp [d]; omega
  have hL : 0 < L := by dsimp [L,d]; omega
  have hsmall : L < l := by dsimp [L,d]; omega
  have haL : a < L := by dsimp [L,d]; omega
  have hend : L+d=l := by dsimp [L,d]; omega
  refine ⟨L,v,hL,hsmall,?_,?_,?_⟩
  · by_cases ha : 0 < a
    · simpa only [v,if_pos ha] using h0
    · change (if 0 < a then w 0 else w (0+d)) = s
      rw [if_neg ha,show 0+d=b by dsimp [d];omega,←heq,show a=0 by omega,h0]
  · change (if L < a then w L else w (L+d)) = s
    rw [if_neg (by omega),hend,he]
  · intro t ht
    by_cases hta : t < a
    · by_cases hnext : t+1<a
      · change ((if t<a then w t else w (t+d)),(if t+1<a then w (t+1) else w (t+1+d)))∈F
        rw [if_pos hta,if_pos hnext]
        exact hw t (by omega)
      · have htaeq : t+1=a := by omega
        change ((if t<a then w t else w (t+d)),(if t+1<a then w (t+1) else w (t+1+d)))∈F
        rw [if_pos hta,if_neg hnext,show t+1+d=b by dsimp [d];omega,←heq,←htaeq]
        exact hw t (by omega)
    · have hnext : ¬t+1<a := by omega
      change ((if t<a then w t else w (t+d)),(if t+1<a then w (t+1) else w (t+1+d)))∈F
      rw [if_neg hta,if_neg hnext,show t+1+d=(t+d)+1 by omega]
      apply hw
      dsimp [L] at ht
      omega

theorem closedWalk_simple_cycle {n : Nat} (F : Finset (Fin n × Fin n))
    (s : Fin n) (l : Nat) (hl : 0 < l) (w : Nat → Fin n)
    (h0 : w 0 = s) (he : w l = s)
    (hw : ∀ t, t < l → (w t,w (t+1)) ∈ F) :
    ∃ k : Nat, ∃ hk : 0 < k, ∃ a : Fin k ↪ Fin n,
      (∃ i, a i=s) ∧ ∀ i, (a i,a (finRotate k i))∈F := by
  classical
  induction l using Nat.strong_induction_on generalizing w with
  | ind l ih =>
    by_cases hinj : Function.Injective (fun i : Fin l => w i.val)
    · let a : Fin l ↪ Fin n := ⟨fun i => w i.val,hinj⟩
      refine ⟨l,hl,a,⟨⟨0,hl⟩,h0⟩,?_⟩
      intro i
      change (w i.val,w (finRotate l i).val)∈F
      have hrot : (finRotate l i).val=(i.val+1)%l := by
        rw [finRotate_apply]
        change (i.val+1%l)%l=(i.val+1)%l
        exact Nat.add_mod_mod _ _ _
      rw [hrot]
      by_cases hh : i.val+1<l
      · rw [Nat.mod_eq_of_lt hh]
        exact hw i.val i.isLt
      · have heq : i.val+1=l := by omega
        rw [heq,Nat.mod_self,h0]
        simpa only [heq,he] using hw i.val i.isLt
    · obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hinj
      have hv : a.val≠b.val := by intro h;exact hne (Fin.ext h)
      have ordered : ∃ A B : Nat, A<B ∧ B<l ∧ w A=w B := by
        by_cases hablt : a.val<b.val
        · exact ⟨a.val,b.val,hablt,b.isLt,hab⟩
        · exact ⟨b.val,a.val,by omega,a.isLt,hab.symm⟩
      obtain ⟨A,B,hAB,hBl,hEq⟩ := ordered
      obtain ⟨L,v,hL,hLl,hv0,hvL,hvedges⟩ := shorten_walk F s w h0 he hw A B hAB hBl hEq
      exact ih L hLl hL v hv0 hvL hvedges

theorem no_F_closedWalk_through_marked {n : Nat}
    (F : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (houtside : ∀ x, x∉S → (x,x)∈F)
    (hminimal : ∀ T : Finset (Fin n), T⊆S → T.card<S.card →
      ¬∃ τ : Equiv.Perm (Fin n), ∀ x, (x,τ x)∈F∪T.image (fun x=>(x,x)))
    (s : Fin n) (hs : s∈S) (l : Nat) (hl : 0<l) (w : Nat→Fin n)
    (h0 : w 0=s) (he : w l=s)
    (hw : ∀ t, t<l → (w t,w (t+1))∈F) : False := by
  obtain ⟨k,hk,a,⟨i,hi⟩,hcycle⟩ := closedWalk_simple_cycle F s l hl w h0 he hw
  exact cycle_no_marked hk F S a hcycle houtside hminimal i (hi.symm ▸ hs)

end PEqualNP.Outside.L_pcx_538_aux.Cycle

namespace PEqualNP.Outside.L_pcx_538_aux.Cycle

def NoMarkedClosedWalk {n : Nat} (F : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) : Prop :=
  ∀ s ∈ S, ∀ l : Nat, 0<l → ∀ w : Nat→Fin n,
    w 0=s → w l=s → (∀ t, t<l → (w t,w (t+1))∈F) → False

theorem repeated_segment_avoids_marks {n l : Nat}
    (F : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hno : NoMarkedClosedWalk F S) (w : Nat→Fin n)
    (hw : ∀ t, t<l → (w t,w (t+1))∈F)
    (A B : Nat) (hAB : A<B) (hBl : B≤l) (heq : w A=w B)
    (t : Nat) (hAt : A≤t) (htB : t≤B) : w t∉S := by
  intro hs
  let d := B-A
  let c := B-t
  let v := fun r => if r≤c then w (t+r) else w (A+(r-c))
  apply hno (w t) hs d (by dsimp [d];omega) v
  · simp only [v,Nat.zero_le,ite_eq_left,Nat.add_zero]
  · by_cases hd : d≤c
    · change (if d≤c then w (t+d) else w (A+(d-c)))=w t
      rw [if_pos hd,show t+d=B by dsimp [c,d]at hd ⊢;omega,←heq,show A=t by dsimp [c,d]at hd;omega]
    · change (if d≤c then w (t+d) else w (A+(d-c)))=w t
      rw [if_neg hd,show A+(d-c)=t by dsimp [c,d];omega]
  · intro r hr
    by_cases hrc : r<c
    · change ((if r≤c then w (t+r) else w (A+(r-c))),
        (if r+1≤c then w (t+(r+1)) else w (A+(r+1-c))))∈F
      rw [if_pos (by omega),if_pos (by omega),show t+(r+1)=(t+r)+1 by omega]
      apply hw
      dsimp [c] at hrc
      omega
    · by_cases he : r=c
      · change ((if r≤c then w (t+r) else w (A+(r-c))),
          (if r+1≤c then w (t+(r+1)) else w (A+(r+1-c))))∈F
        rw [if_pos (by omega),if_neg (by omega),show t+r=B by dsimp [c]at he;omega,
          show A+(r+1-c)=A+1 by omega,←heq]
        exact hw A (by omega)
      · change ((if r≤c then w (t+r) else w (A+(r-c))),
          (if r+1≤c then w (t+(r+1)) else w (A+(r+1-c))))∈F
        rw [if_neg (by omega),if_neg (by omega),
          show A+(r+1-c)=(A+(r-c))+1 by omega]
        apply hw
        dsimp [d,c] at hr ⊢
        omega

private theorem shorten_path_preserving_marks {n l : Nat}
    (F : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hno : NoMarkedClosedWalk F S) (w : Nat→Fin n)
    (hw : ∀ t, t<l → (w t,w (t+1))∈F)
    (A B : Nat) (hAB : A<B) (hBl : B≤l) (heq : w A=w B) :
    ∃ L : Nat, ∃ v : Nat→Fin n, L<l ∧ v 0=w 0 ∧ v L=w l ∧
      (∀ t, t<L → (v t,v (t+1))∈F) ∧
      ∀ s∈S, (∃ t, t≤l ∧ w t=s) → ∃ t, t≤L ∧ v t=s := by
  let d := B-A
  let L := l-d
  let v := fun t => if t<A then w t else w (t+d)
  have hd : 0<d := by dsimp [d];omega
  have hsmall : L<l := by dsimp [L,d];omega
  have haL : A≤L := by dsimp [L,d];omega
  have hend : L+d=l := by dsimp [L,d];omega
  refine ⟨L,v,hsmall,?_,?_,?_,?_⟩
  · by_cases hA : 0<A
    · simp only [v,if_pos hA]
    · change (if 0<A then w 0 else w (0+d))=w 0
      rw [if_neg hA,show 0+d=B by dsimp [d];omega,←heq,show A=0 by omega]
  · change (if L<A then w L else w (L+d))=w l
    rw [if_neg (by omega),hend]
  · intro t ht
    by_cases hta : t<A
    · by_cases hnext : t+1<A
      · change ((if t<A then w t else w (t+d)),(if t+1<A then w (t+1) else w (t+1+d)))∈F
        rw [if_pos hta,if_pos hnext]
        exact hw t (by omega)
      · have htaeq : t+1=A := by omega
        change ((if t<A then w t else w (t+d)),(if t+1<A then w (t+1) else w (t+1+d)))∈F
        rw [if_pos hta,if_neg hnext,show t+1+d=B by dsimp [d];omega,←heq,←htaeq]
        exact hw t (by omega)
    · have hnext : ¬t+1<A := by omega
      change ((if t<A then w t else w (t+d)),(if t+1<A then w (t+1) else w (t+1+d)))∈F
      rw [if_neg hta,if_neg hnext,show t+1+d=(t+d)+1 by omega]
      apply hw
      dsimp [L] at ht
      omega
  · intro s hs hvisit
    obtain ⟨t,ht,hts⟩ := hvisit
    have hnot : ¬(A≤t ∧ t≤B) := by
      rintro ⟨hAt,htB⟩
      exact repeated_segment_avoids_marks F S hno w hw A B hAB hBl heq t hAt htB (hts.symm ▸ hs)
    by_cases htA : t<A
    · refine ⟨t,by omega,?_⟩
      simpa only [v,if_pos htA] using hts
    · have hBt : B<t := by omega
      refine ⟨t-d,?_,?_⟩
      · dsimp [L,d];omega
      · change (if t-d<A then w (t-d) else w (t-d+d))=s
        rw [if_neg (by dsimp [d];omega),show t-d+d=t by dsimp [d];omega,hts]

theorem simple_path_preserve_marked {n : Nat}
    (F : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hno : NoMarkedClosedWalk F S) (l : Nat) (w : Nat→Fin n)
    (hw : ∀ t, t<l → (w t,w (t+1))∈F) :
    ∃ k : Nat, ∃ a : Fin (k+1) ↪ Fin n,
      a ⟨0,by omega⟩=w 0 ∧ a ⟨k,by omega⟩=w l ∧
      (∀ t : Fin k, (a t.castSucc,a t.succ)∈F) ∧
      ∀ s∈S, (∃ t, t≤l ∧ w t=s) → s∈Set.range a := by
  classical
  induction l using Nat.strong_induction_on generalizing w with
  | ind l ih =>
    by_cases hinj : Function.Injective (fun i : Fin (l+1) => w i.val)
    · let a : Fin (l+1) ↪ Fin n := ⟨fun i => w i.val,hinj⟩
      refine ⟨l,a,rfl,rfl,?_,?_⟩
      · intro t
        exact hw t.val t.isLt
      · intro s hs hvisit
        obtain ⟨t,ht,hts⟩ := hvisit
        exact ⟨⟨t,by omega⟩,hts⟩
    · obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hinj
      have hv : a.val≠b.val := by intro h;exact hne (Fin.ext h)
      have ordered : ∃ A B : Nat, A<B ∧ B≤l ∧ w A=w B := by
        by_cases hablt : a.val<b.val
        · exact ⟨a.val,b.val,hablt,by omega,hab⟩
        · exact ⟨b.val,a.val,by omega,by omega,hab.symm⟩
      obtain ⟨A,B,hAB,hBl,hEq⟩ := ordered
      obtain ⟨L,v,hLl,hv0,hvL,hvedges,hpreserve⟩ :=
        shorten_path_preserving_marks F S hno w hw A B hAB hBl hEq
      obtain ⟨k,a,ha0,haL,haedge,hamarks⟩ := ih L hLl v hvedges
      refine ⟨k,a,ha0.trans hv0,haL.trans hvL,haedge,?_⟩
      intro s hs hvisit
      exact hamarks s hs (hpreserve s hs hvisit)

end PEqualNP.Outside.L_pcx_538_aux.Cycle

namespace PEqualNP.Outside.L_pcx_538_aux.Cycle

theorem simple_path_close_repair {n k : Nat}
    (F : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (a : Fin (k+1) ↪ Fin n) (u v i j : Fin n)
    (hstart : a ⟨0,by omega⟩=v) (hend : a ⟨k,by omega⟩=u)
    (hedges : ∀ t : Fin k, (a t.castSucc,a t.succ)∈F)
    (hi : i∈Set.range a) (hj : j∈Set.range a)
    (houtside : ∀ x, x∉S → (x,x)∈F) :
    ∃ τ : Equiv.Perm (Fin n), ∀ x, (x,τ x) ∈
      F ∪ (((S.erase i).erase j).image (fun x=>(x,x)) ∪ {(u,v)}) := by
  classical
  refine ⟨cycleEmbedding (Nat.succ_pos k) a,?_⟩
  intro x
  by_cases hx : x∈Set.range a
  · obtain ⟨t,rfl⟩ := hx
    rw [cycleEmbedding_apply]
    by_cases ht : t.val<k
    · apply Finset.mem_union_left
      have hrot : finRotate (k+1) t = ⟨t.val+1,by omega⟩ := finRotate_of_lt ht
      rw [hrot]
      exact hedges ⟨t.val,ht⟩
    · have heq : t=Fin.last k := by apply Fin.ext;dsimp;omega
      subst t
      rw [finRotate_last]
      apply Finset.mem_union_right
      apply Finset.mem_union_right
      apply Finset.mem_singleton.mpr
      exact Prod.ext hend hstart
  · rw [cycleEmbedding_fixed (Nat.succ_pos k) a x hx]
    by_cases hs : x∈S
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨x,?_,rfl⟩
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_erase.mpr ⟨?_,hs⟩⟩
      · intro he;subst x;exact hx hj
      · intro he;subst x;exact hx hi
    · exact Finset.mem_union_left _ (houtside x hs)

theorem erase_two_add_one_card {n : Nat} (S : Finset (Fin n))
    (i j u v : Fin n) (hi : i∈S) (hj : j∈S) (hij : i≠j) :
    ((((S.erase i).erase j).image (fun x=>(x,x))) ∪ {(u,v)}).card ≤ S.card-1 := by
  classical
  have hj' : j∈S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩
  have h1 := Finset.card_erase_add_one hi
  have h2 := Finset.card_erase_add_one hj'
  have himage := Finset.card_image_le (s:=(S.erase i).erase j) (f:=fun x=>(x,x))
  have hunion := Finset.card_union_le (((S.erase i).erase j).image (fun x=>(x,x))) {(u,v)}
  have hsingle : ({(u,v)} : Finset (Fin n×Fin n)).card=1 := by simp
  omega

theorem walk_two_marks_close_repair {n : Nat}
    (F : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hno : NoMarkedClosedWalk F S) (l : Nat) (w : Nat→Fin n)
    (hw : ∀ t, t<l → (w t,w (t+1))∈F)
    (i j : Fin n) (hi : i∈S) (hj : j∈S) (hij : i≠j)
    (hvisit_i : ∃ t, t≤l ∧ w t=i) (hvisit_j : ∃ t, t≤l ∧ w t=j)
    (houtside : ∀ x, x∉S → (x,x)∈F) :
    let R := (((S.erase i).erase j).image (fun x=>(x,x))) ∪ {(w l,w 0)}
    R.card≤S.card-1 ∧ ∃ τ : Equiv.Perm (Fin n), ∀ x,(x,τ x)∈F∪R := by
  classical
  dsimp only
  refine ⟨erase_two_add_one_card S i j (w l) (w 0) hi hj hij,?_⟩
  obtain ⟨k,a,ha0,haL,hedges,hmarks⟩ := simple_path_preserve_marked F S hno l w hw
  exact simple_path_close_repair F S a (w l) (w 0) i j ha0 haL hedges
    (hmarks i hi hvisit_i) (hmarks j hj hvisit_j) houtside

end PEqualNP.Outside.L_pcx_538_aux.Cycle

namespace PEqualNP.Outside.L_pcx_538_aux.Cycle

def joinWalk {α : Type*} (l₁ : Nat) (w₁ w₂ : Nat→α) (t : Nat) : α :=
  if t≤l₁ then w₁ t else w₂ (t-l₁)

theorem joinWalk_prefix {α : Type*} (l₁ : Nat) (w₁ w₂ : Nat→α)
    (t : Nat) (ht : t≤l₁) : joinWalk l₁ w₁ w₂ t=w₁ t := by
  exact if_pos ht

theorem joinWalk_suffix {α : Type*} (l₁ : Nat) (w₁ w₂ : Nat→α)
    (hjoin : w₁ l₁=w₂ 0) (t : Nat) :
    joinWalk l₁ w₁ w₂ (l₁+t)=w₂ t := by
  by_cases ht : t=0
  · subst t
    simpa only [Nat.add_zero,joinWalk,if_pos (Nat.le_refl _)] using hjoin
  · unfold joinWalk
    rw [if_neg (by omega),Nat.add_sub_cancel_left]

theorem joinWalk_start {α : Type*} (l₁ : Nat) (w₁ w₂ : Nat→α) :
    joinWalk l₁ w₁ w₂ 0=w₁ 0 :=
  joinWalk_prefix l₁ w₁ w₂ 0 (Nat.zero_le _)

theorem joinWalk_end {α : Type*} (l₁ l₂ : Nat) (w₁ w₂ : Nat→α)
    (hjoin : w₁ l₁=w₂ 0) :
    joinWalk l₁ w₁ w₂ (l₁+l₂)=w₂ l₂ :=
  joinWalk_suffix l₁ w₁ w₂ hjoin l₂

theorem joinWalk_steps {α : Type*} (R : α→α→Prop) (l₁ l₂ : Nat)
    (w₁ w₂ : Nat→α) (hjoin : w₁ l₁=w₂ 0)
    (h₁ : ∀ t,t<l₁ → R (w₁ t) (w₁ (t+1)))
    (h₂ : ∀ t,t<l₂ → R (w₂ t) (w₂ (t+1))) :
    ∀ t,t<l₁+l₂ → R (joinWalk l₁ w₁ w₂ t) (joinWalk l₁ w₁ w₂ (t+1)) := by
  intro t ht
  by_cases htl : t<l₁
  · rw [joinWalk_prefix l₁ w₁ w₂ t (by omega),
      joinWalk_prefix l₁ w₁ w₂ (t+1) (by omega)]
    exact h₁ t htl
  · have heq : t=l₁+(t-l₁) := by omega
    have heq' : t+1=l₁+(t-l₁+1) := by omega
    rw [heq,joinWalk_suffix l₁ w₁ w₂ hjoin (t-l₁)]
    rw [show l₁+(t-l₁)+1=l₁+(t-l₁+1) by omega,
      joinWalk_suffix l₁ w₁ w₂ hjoin (t-l₁+1)]
    apply h₂
    omega

end PEqualNP.Outside.L_pcx_538_aux.Cycle

namespace PEqualNP.Outside.L_pcx_538_aux.NoPaths

open PEqualNP.Outside.L_pcx_538_aux.Cycle

theorem no_marked_paths_of_swap_walks {n : Nat}
    (F D : Finset (Fin n × Fin n)) (S : Finset (Fin n)) (f : Fin n × Fin n)
    (hSD : S.image (fun x => (x,x)) ⊆ D) (hfD : f ∈ D)
    (hth : ∀ X ⊆ D,
      (∃ p : Equiv.Perm (Fin n), ∀ x, (x,p x) ∈ F ∪ X) ↔ S.card ≤ X.card)
    (houtside : ∀ x, x ∉ S → (x,x) ∈ F)
    (hno : NoMarkedClosedWalk F S)
    (hpaths : ∀ i ∈ S, ∃ (w : Nat → Fin n) (L a : Nat),
      w 0 = f.2 ∧ w L = f.1 ∧ 0 < a ∧ a < L ∧ w a = i ∧
      ∀ t, t < L → (w t,w (t+1)) ∈ F) :
    ∀ i ∈ S, ∀ j ∈ S, ∀ l : Nat, 0 < l → ∀ w : Nat → Fin n,
      w 0 = i → w l = j → (∀ t, t < l → (w t,w (t+1)) ∈ F) → False := by
  classical
  intro i hi j hj l hl w h0 he hw
  by_cases hij : i = j
  · exact hno i hi l hl w h0 (he.trans hij.symm) hw
  obtain ⟨wi,Li,ai,hi0,hiEnd,haiPos,haiBound,hiVisit,hiSteps⟩ := hpaths i hi
  obtain ⟨wj,Lj,aj,hj0,hjEnd,hajPos,hajBound,hjVisit,hjSteps⟩ := hpaths j hj
  let L1 := ai+l
  let middle := joinWalk ai wi w
  have hjoin1 : wi ai = w 0 := hiVisit.trans h0.symm
  have hmiddleEnd : middle L1 = j := (joinWalk_end ai l wi w hjoin1).trans he
  have hmiddleSteps : ∀ t, t < L1 → (middle t,middle (t+1)) ∈ F :=
    joinWalk_steps (fun x y => (x,y) ∈ F) ai l wi w hjoin1
      (fun t ht => hiSteps t (lt_trans ht haiBound)) hw
  let tail : Nat → Fin n := fun t => wj (aj+t)
  let tailLen := Lj-aj
  have htail0 : tail 0 = j := by simpa only [tail,Nat.add_zero] using hjVisit
  have htailEnd : tail tailLen = f.1 := by
    dsimp only [tail,tailLen]
    rw [show aj+(Lj-aj)=Lj by omega]
    exact hjEnd
  have htailSteps : ∀ t, t < tailLen → (tail t,tail (t+1)) ∈ F := by
    intro t ht
    have hh := hjSteps (aj+t) (by dsimp only [tailLen] at ht;omega)
    simpa only [tail,Nat.add_assoc] using hh
  let L := L1+tailLen
  let full := joinWalk L1 middle tail
  have hjoin2 : middle L1 = tail 0 := hmiddleEnd.trans htail0.symm
  have hfullStart : full 0 = f.2 :=
    (joinWalk_start L1 middle tail).trans ((joinWalk_start ai wi w).trans hi0)
  have hfullEnd : full L = f.1 := (joinWalk_end L1 tailLen middle tail hjoin2).trans htailEnd
  have hfullSteps : ∀ t, t < L → (full t,full (t+1)) ∈ F :=
    joinWalk_steps (fun x y => (x,y) ∈ F) L1 tailLen middle tail hjoin2 hmiddleSteps htailSteps
  have hfullVisitI : ∃ t, t ≤ L ∧ full t = i := by
    refine ⟨ai,by dsimp only [L,L1];omega,?_⟩
    change joinWalk L1 middle tail ai = i
    rw [joinWalk_prefix L1 middle tail ai (by dsimp only [L1];omega)]
    change joinWalk ai wi w ai = i
    rw [joinWalk_prefix ai wi w ai (Nat.le_refl _)]
    exact hiVisit
  have hfullVisitJ : ∃ t, t ≤ L ∧ full t = j := by
    refine ⟨L1,by dsimp only [L];omega,?_⟩
    change joinWalk L1 middle tail L1 = j
    rw [joinWalk_prefix L1 middle tail L1 (Nat.le_refl _)]
    exact hmiddleEnd
  have hclose := walk_two_marks_close_repair F S hno L full hfullSteps i j hi hj hij
    hfullVisitI hfullVisitJ houtside
  have hf : (f.1,f.2) = f := by cases f;rfl
  rw [hfullEnd,hfullStart,hf] at hclose
  let R := ((S.erase i).erase j).image (fun x => (x,x)) ∪ {f}
  change R.card ≤ S.card-1 ∧ (∃ p : Equiv.Perm (Fin n), ∀ x, (x,p x) ∈ F ∪ R) at hclose
  have hRD : R ⊆ D := by
    intro e heR
    rcases Finset.mem_union.mp heR with hm | hf
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
      exact hSD (Finset.mem_image.mpr ⟨x,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx),rfl⟩)
    · exact Finset.mem_singleton.mp hf ▸ hfD
  have hlarge := (hth R hRD).mp hclose.2
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨i,hi⟩
  omega

end PEqualNP.Outside.L_pcx_538_aux.NoPaths

namespace PEqualNP.Outside.L_pcx_538_aux.NoPaths

open PEqualNP.Outside.L_pcx_538_aux.And PEqualNP.Outside.L_pcx_538_aux.Normalize
  PEqualNP.Outside.L_pcx_538_aux.NormalizedSwaps PEqualNP.Outside.L_pcx_538_aux.Cycle

theorem normalized_no_marked_paths {n : Nat}
    (F D : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hFD : Disjoint F D) (hSD : diag S ⊆ D)
    (hS : 2 ≤ S.card) (hmore : S.card < D.card)
    (houtside : ∀ x, x ∉ S → (x,x) ∈ F)
    (hth : ∀ X ⊆ D, PM (F ∪ X) ↔ S.card ≤ X.card) :
    ∀ i ∈ S, ∀ j ∈ S, ∀ l : Nat, 0 < l → ∀ w : Nat → Fin n,
      w 0 = i → w l = j → (∀ t, t < l → (w t,w (t+1)) ∈ F) → False := by
  classical
  have hminimal := proper_marks_no_PM F D S hSD hth
  have hclosed : NoMarkedClosedWalk F S := by
    intro i hi l hl w h0 he hw
    exact no_F_closedWalk_through_marked F S houtside hminimal i hi l hl w h0 he hw
  obtain ⟨f,hfD,hu,hv,hne,hswaps⟩ := unused_mark_swaps F D S hFD hSD hS hmore houtside hth
  apply no_marked_paths_of_swap_walks F D S f hSD hfD
    (fun X hX => hth X hX) houtside hclosed
  intro i hi
  obtain ⟨r,hrf,hrfix,hr⟩ := hswaps i hi
  have hsmall : (S.erase i).card < S.card := by
    have hh := Finset.card_erase_add_one hi
    omega
  have hno := hminimal (S.erase i) (Finset.erase_subset i S) hsmall
  exact PEqualNP.Outside.L_pcx_538_aux.Swap.swap_F_walk F S i f r hi hu hv houtside hr hrf
    (fun x hx => hrfix x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1) hno

end PEqualNP.Outside.L_pcx_538_aux.NoPaths

namespace PEqualNP.Outside.L_pcx_538_aux.NoPaths

open PEqualNP.Outside.L_pcx_538_aux.And PEqualNP.Outside.L_pcx_538_aux.Normalize
  PEqualNP.Outside.L_pcx_538_aux.NormalizedSwaps

theorem normalized_all_swap_F_walks {n : Nat}
    (F D : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hFD : Disjoint F D) (hSD : diag S ⊆ D) (hS : 2 ≤ S.card)
    (houtside : ∀ x, x ∉ S → (x,x) ∈ F)
    (hth : ∀ X ⊆ D, PM (F ∪ X) ↔ S.card ≤ X.card) :
    ∀ f ∈ D, f ∉ diag S → ∀ i ∈ S,
      ∃ (w : Nat → Fin n) (L a : Nat),
        w 0 = f.2 ∧ w L = f.1 ∧ 0 < a ∧ a < L ∧ w a = i ∧
        ∀ t, t < L → (w t,w (t+1)) ∈ F := by
  classical
  have hminimal := proper_marks_no_PM F D S hSD hth
  intro f hfD hf i hi
  obtain ⟨hu,hv,hne,hswaps⟩ := any_unused_mark_swaps F D S hFD hSD hS houtside hth f hfD hf
  obtain ⟨r,hrf,hrfix,hr⟩ := hswaps i hi
  have hsmall : (S.erase i).card < S.card := by
    have hh := Finset.card_erase_add_one hi
    omega
  have hno := hminimal (S.erase i) (Finset.erase_subset i S) hsmall
  exact PEqualNP.Outside.L_pcx_538_aux.Swap.swap_F_walk F S i f r hi hu hv houtside hr hrf
    (fun x hx => hrfix x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1) hno

theorem normalized_geometry_inputs {n : Nat}
    (F D : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hFD : Disjoint F D) (hSD : diag S ⊆ D)
    (hS : 2 ≤ S.card) (hmore : S.card < D.card)
    (houtside : ∀ x, x ∉ S → (x,x) ∈ F)
    (hth : ∀ X ⊆ D, PM (F ∪ X) ↔ S.card ≤ X.card) :
    (∀ i ∈ S, ∀ j ∈ S, ∀ l : Nat, 0 < l → ∀ w : Nat → Fin n,
      w 0 = i → w l = j → (∀ t, t < l → (w t,w (t+1)) ∈ F) → False) ∧
    (∀ f ∈ D, f ∉ diag S → ∀ i ∈ S,
      ∃ (w : Nat → Fin n) (L a : Nat),
        w 0 = f.2 ∧ w L = f.1 ∧ 0 < a ∧ a < L ∧ w a = i ∧
        ∀ t, t < L → (w t,w (t+1)) ∈ F) := by
  exact ⟨normalized_no_marked_paths F D S hFD hSD hS hmore houtside hth,
    normalized_all_swap_F_walks F D S hFD hSD hS houtside hth⟩

end PEqualNP.Outside.L_pcx_538_aux.NoPaths

namespace PEqualNP.Outside.L_pcx_538_aux.Forward
open PEqualNP.Outside.L_pcx_538_aux.Cycle PEqualNP.Outside.L_pcx_538_aux.Normalize

def Reach {n} (F : Finset (Fin n × Fin n)) (u v : Fin n) : Prop :=
  ∃ l : Nat, ∃ w : Nat → Fin n,
    w 0 = u ∧ w l = v ∧ ∀ t, t < l → (w t,w (t+1)) ∈ F

theorem reach_refl {n} (F : Finset (Fin n × Fin n)) (u : Fin n) : Reach F u u := by
  refine ⟨0,fun _ => u,rfl,rfl,?_⟩
  intro t ht
  omega

theorem reach_append_edge {n} (F : Finset (Fin n × Fin n)) (u x y : Fin n)
    (h : Reach F u x) (he : (x,y) ∈ F) :
    ∃ l : Nat, ∃ w : Nat → Fin n,
      0 < l ∧ w 0 = u ∧ w l = y ∧ ∀ t, t < l → (w t,w (t+1)) ∈ F := by
  obtain ⟨l,w,hw0,hwl,hw⟩ := h
  let z := fun t => if t ≤ l then w t else y
  refine ⟨l+1,z,by omega,?_,?_,?_⟩
  · simpa [z] using hw0
  · simp [z]
  · intro t ht
    by_cases htl : t < l
    · simpa only [z,if_pos (show t ≤ l by omega),if_pos (show t+1 ≤ l by omega)] using hw t htl
    · have heq : t = l := by omega
      subst t
      simpa only [z,if_pos (Nat.le_refl _),if_neg (show ¬l+1 ≤ l by omega),hwl] using he

theorem forward_rectangle {n} (F D : Finset (Fin n × Fin n)) (S : Finset (Fin n))
    (hSne : S.Nonempty) (hSD : diag S ⊆ D)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, ∀ l : Nat, 0 < l → ∀ w : Nat → Fin n,
      w 0 = i → w l = j → (∀ t, t < l → (w t,w (t+1)) ∈ F) → False)
    (hpaths : ∀ f ∈ D, f ∉ diag S → ∀ i ∈ S,
      ∃ w : Nat → Fin n, ∃ L a : Nat,
        w 0 = f.2 ∧ w L = f.1 ∧ 0 < a ∧ a < L ∧ w a = i ∧
          ∀ t, t < L → (w t,w (t+1)) ∈ F) :
    ∃ A B : Finset (Fin n), A.card+B.card = n+S.card ∧
      Disjoint F (A ×ˢ B) ∧ D ⊆ A ×ˢ B := by
  classical
  let A := Finset.univ.filter (fun x => ∃ s ∈ S, Reach F s x)
  let B := Finset.univ \ (A \ S)
  have hSA : S ⊆ A := by
    intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,hs,reach_refl F s⟩
  have hstep : ∀ x ∈ A, ∀ y, (x,y) ∈ F → y ∈ A \ S := by
    intro x hx y he
    obtain ⟨s,hs,hr⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨l,w,hl,hw0,hwl,hw⟩ := reach_append_edge F s x y hr he
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,hs,l,w,hw0,hwl,hw⟩
    · intro hy
      exact hsep s hs y hy l hl w hw0 hwl hw
  refine ⟨A,B,?_,?_,?_⟩
  · have hc : (A \ S).card = A.card-S.card := Finset.card_sdiff_of_subset hSA
    have hb : B.card = n-(A \ S).card := by
      change (Finset.univ \ (A \ S)).card = _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have ha := Finset.card_le_univ A
    have hs := Finset.card_le_card hSA
    simp only [Fintype.card_fin] at ha
    omega
  · apply Finset.disjoint_left.mpr
    intro e heF heR
    obtain ⟨heA,heB⟩ := Finset.mem_product.mp heR
    exact (Finset.mem_sdiff.mp heB).2 (hstep e.1 heA e.2 heF)
  · intro f hf
    by_cases hfd : f ∈ diag S
    · obtain ⟨s,hs,hfEq⟩ := Finset.mem_image.mp hfd
      rw [←hfEq]
      exact Finset.mem_product.mpr ⟨hSA hs,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [hs]⟩⟩
    · obtain ⟨i,hi⟩ := hSne
      obtain ⟨w,L,a,hw0,hwL,ha,haL,hwai,hw⟩ := hpaths f hf hfd i hi
      have hrow : f.1 ∈ A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,?_⟩
        refine ⟨L-a,fun t => w (a+t),?_,?_,?_⟩
        · simpa using hwai
        · have heq : a+(L-a) = L := by omega
          simpa only [heq] using hwL
        · intro t ht
          simpa only [Nat.add_assoc] using hw (a+t) (by omega)
      have hcol : f.2 ∉ A := by
        intro hc
        obtain ⟨j,hj,l,z,hz0,hzl,hz⟩ := (Finset.mem_filter.mp hc).2
        have hjoin : z l = w 0 := hzl.trans hw0.symm
        let t := joinWalk l z w
        have ht0 : t 0 = j := (joinWalk_start l z w).trans hz0
        have htend : t (l+a) = i := (joinWalk_end l a z w hjoin).trans hwai
        have htsteps := joinWalk_steps (fun x y => (x,y) ∈ F) l a z w hjoin hz
          (fun k hk => hw k (by omega))
        exact hsep j hj i hi (l+a) (by omega) t ht0 htend htsteps
      exact Finset.mem_product.mpr ⟨hrow,Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _,fun hh => hcol (Finset.mem_sdiff.mp hh).1⟩⟩

end PEqualNP.Outside.L_pcx_538_aux.Forward

namespace PEqualNP.Outside.L_pcx_538_aux.Numeric

theorem empty_rectangle_row_bound {n : Nat}
    (F : Finset (Fin n × Fin n)) (A B : Finset (Fin n))
    (hrect : Disjoint F (A ×ˢ B)) (r : Fin n) (hr : r ∈ A) :
    (F.filter (fun x => x.1 = r)).card ≤ n-B.card := by
  classical
  have hs : F.filter (fun x => x.1 = r) ⊆ {r} ×ˢ (Finset.univ \ B) := by
    intro e he
    obtain ⟨heF,her⟩ := Finset.mem_filter.mp he
    refine Finset.mem_product.mpr ⟨by simpa using her,?_⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro heB
    exact Finset.disjoint_left.mp hrect heF
      (Finset.mem_product.mpr ⟨her.symm ▸ hr,heB⟩)
  have hc := Finset.card_le_card hs
  simpa only [Finset.card_product,Finset.card_singleton,Nat.one_mul,
    Finset.card_sdiff_of_subset (Finset.subset_univ B),
    Finset.card_univ,Fintype.card_fin] using hc

theorem empty_rectangle_col_bound {n : Nat}
    (F : Finset (Fin n × Fin n)) (A B : Finset (Fin n))
    (hrect : Disjoint F (A ×ˢ B)) (c : Fin n) (hc : c ∈ B) :
    (F.filter (fun x => x.2 = c)).card ≤ n-A.card := by
  classical
  have hs : F.filter (fun x => x.2 = c) ⊆ (Finset.univ \ A) ×ˢ {c} := by
    intro e he
    obtain ⟨heF,hec⟩ := Finset.mem_filter.mp he
    refine Finset.mem_product.mpr ⟨?_,by simpa using hec⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro heA
    exact Finset.disjoint_left.mp hrect heF
      (Finset.mem_product.mpr ⟨heA,hec.symm ▸ hc⟩)
  have hcard := Finset.card_le_card hs
  simpa only [Finset.card_product,Finset.card_singleton,Nat.mul_one,
    Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ,Fintype.card_fin] using hcard

theorem robust_q_rectangle_row {n q s : Nat}
    (F I : Finset (Fin n × Fin n)) (A B : Finset (Fin n))
    (hI : I.card=q) (hrect : Disjoint F (A ×ˢ B))
    (hsum : A.card+B.card=n+q) (hA : q<A.card)
    (hrob : ∀ Z⊆F, Z.card≤s → ∃ p : Equiv.Perm (Fin n),
      ∀ x,(x,p x)∈(F\Z)∪I) : q+s+1≤A.card := by
  classical
  have hrange : (I.image Prod.fst).card≤q := by
    simpa only [hI] using (Finset.card_image_le (s:=I) (f:=Prod.fst))
  have hex : ∃ r∈A,r∉I.image Prod.fst := by
    by_contra! h
    have hsub : A⊆I.image Prod.fst := fun r hr=>h r hr
    have hc := Finset.card_le_card hsub
    omega
  obtain ⟨r,hrA,hrI⟩ := hex
  by_contra hbad
  let Z := F.filter (fun x=>x.1=r)
  have hZ : Z.card≤n-B.card := empty_rectangle_row_bound F A B hrect r hrA
  have hBn : B.card≤n := by simpa using Finset.card_le_univ B
  have hsmall : Z.card≤s := by omega
  obtain ⟨p,hp⟩ := hrob Z (Finset.filter_subset _ _) hsmall
  rcases Finset.mem_union.mp (hp r) with hf | hi
  · obtain ⟨hf,hnot⟩ := Finset.mem_sdiff.mp hf
    exact hnot (Finset.mem_filter.mpr ⟨hf,rfl⟩)
  · exact hrI (Finset.mem_image.mpr ⟨(r,p r),hi,rfl⟩)

theorem robust_q_rectangle_col {n q s : Nat}
    (F I : Finset (Fin n × Fin n)) (A B : Finset (Fin n))
    (hI : I.card=q) (hrect : Disjoint F (A ×ˢ B))
    (hsum : A.card+B.card=n+q) (hB : q<B.card)
    (hrob : ∀ Z⊆F, Z.card≤s → ∃ p : Equiv.Perm (Fin n),
      ∀ x,(x,p x)∈(F\Z)∪I) : q+s+1≤B.card := by
  classical
  have hrange : (I.image Prod.snd).card≤q := by
    simpa only [hI] using (Finset.card_image_le (s:=I) (f:=Prod.snd))
  have hex : ∃ c∈B,c∉I.image Prod.snd := by
    by_contra! h
    have hsub : B⊆I.image Prod.snd := fun c hc=>h c hc
    have hc := Finset.card_le_card hsub
    omega
  obtain ⟨c,hcB,hcI⟩ := hex
  by_contra hbad
  let Z := F.filter (fun x=>x.2=c)
  have hZ : Z.card≤n-A.card := empty_rectangle_col_bound F A B hrect c hcB
  have hAn : A.card≤n := by simpa using Finset.card_le_univ A
  have hsmall : Z.card≤s := by omega
  obtain ⟨p,hp⟩ := hrob Z (Finset.filter_subset _ _) hsmall
  have hedge : (p.symm c,c)∈(F\Z)∪I := by simpa using hp (p.symm c)
  rcases Finset.mem_union.mp hedge with hf | hi
  · obtain ⟨hf,hnot⟩ := Finset.mem_sdiff.mp hf
    exact hnot (Finset.mem_filter.mpr ⟨hf,rfl⟩)
  · exact hcI (Finset.mem_image.mpr ⟨(p.symm c,c),hi,rfl⟩)

theorem middle_rectangle_numeric {n m q s : Nat}
    (F D : Finset (Fin n × Fin n)) (A B : Finset (Fin n))
    (hrect : Disjoint F (A ×ˢ B)) (hD : D⊆A ×ˢ B)
    (hrow : Set.InjOn Prod.fst (D : Set (Fin n×Fin n)))
    (hcol : Set.InjOn Prod.snd (D : Set (Fin n×Fin n)))
    (hDm : D.card=m) (hqm : q<m) (hsum : A.card+B.card=n+q)
    (hrob : ∀ X⊆D, X.card=q → ∀ Z⊆F, Z.card≤s →
      ∃ p : Equiv.Perm (Fin n), ∀ x,(x,p x)∈(F\Z)∪X) :
    m≤A.card ∧ m≤B.card ∧ q+s+1≤A.card ∧ q+s+1≤B.card ∧
      2*max m (q+s+1)≤n+q := by
  classical
  have hrows : (D.image Prod.fst).card=m := by
    rw [Finset.card_image_iff.mpr hrow,hDm]
  have hcols : (D.image Prod.snd).card=m := by
    rw [Finset.card_image_iff.mpr hcol,hDm]
  have hrowSub : D.image Prod.fst⊆A := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_product.mp (hD he)).1
  have hcolSub : D.image Prod.snd⊆B := by
    intro c hc
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_product.mp (hD he)).2
  have hmA : m≤A.card := by simpa only [hrows] using Finset.card_le_card hrowSub
  have hmB : m≤B.card := by simpa only [hcols] using Finset.card_le_card hcolSub
  obtain ⟨I,hID,hI⟩ := Finset.exists_subset_card_eq (show q≤D.card by omega)
  have hAlo := robust_q_rectangle_row F I A B hI hrect hsum (by omega) (hrob I hID hI)
  have hBlo := robust_q_rectangle_col F I A B hI hrect hsum (by omega) (hrob I hID hI)
  have hmaxA : max m (q+s+1)≤A.card := max_le hmA hAlo
  have hmaxB : max m (q+s+1)≤B.card := max_le hmB hBlo
  exact ⟨hmA,hmB,hAlo,hBlo,by omega⟩

end PEqualNP.Outside.L_pcx_538_aux.Numeric

namespace PEqualNP.Outside.L_pcx_538_aux.MiddleNecessary
open PEqualNP.Outside.L_pcx_538_aux.And PEqualNP.Outside.L_pcx_538_aux.Middle
  PEqualNP.Outside.L_pcx_538_aux.Transport PEqualNP.Outside.L_pcx_538_aux.Normalize
  PEqualNP.Outside.L_pcx_538_aux.NoPaths PEqualNP.Outside.L_pcx_538_aux.Forward

theorem middle_necessary (n m q s : Nat) (hq : 1 < q) (hqm : q < m)
    (F D : Finset (Fin n × Fin n)) (hFD : Disjoint F D) (hDm : D.card = m)
    (hrob : ∀ X ⊆ D, ∀ Z ⊆ F, Z.card ≤ s →
      (PM ((F \ Z) ∪ X) ↔ q ≤ X.card)) :
    2 * max m (q+s+1) ≤ n+q := by
  classical
  have hth : ∀ X ⊆ D, PM (F ∪ X) ↔ q ≤ X.card := by
    intro X hX
    simpa using hrob X hX ∅ (by simp) (by simp)
  obtain ⟨I,hID,hIq⟩ := Finset.exists_subset_card_eq (show q ≤ D.card by omega)
  obtain ⟨p,hp⟩ := (hth I hID).mpr (by omega)
  let S := I.image Prod.fst
  let F0 := pull (Equiv.refl (Fin n)) p F
  let D0 := pull (Equiv.refl (Fin n)) p D
  have hdata := normalize_selected F D I hFD hID hIq hth p hp
  change S.card = q ∧ Disjoint F0 D0 ∧
    pull (Equiv.refl (Fin n)) p I = diag S ∧
    (∀ i, i ∉ S → (i,i) ∈ F0) ∧ (∀ i ∈ S, (i,i) ∉ F0) at hdata
  obtain ⟨hSq,hFD0,hIp,houtside,hinside⟩ := hdata
  have hSD : diag S ⊆ D0 := by
    have hh := pull_mono (Equiv.refl (Fin n)) p hID
    rwa [hIp] at hh
  have hD0m : D0.card = m := (pull_card (Equiv.refl (Fin n)) p D).trans hDm
  have hth0 := threshold_pull (Equiv.refl (Fin n)) p F D hth
  have hthS : ∀ X ⊆ D0, PM (F0 ∪ X) ↔ S.card ≤ X.card := by
    intro X hX
    simpa only [hSq] using hth0 X hX
  have hS2 : 2 ≤ S.card := by omega
  have hSmore : S.card < D0.card := by omega
  obtain ⟨hsep,hpaths⟩ := normalized_geometry_inputs F0 D0 S hFD0 hSD hS2 hSmore houtside hthS
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A,B,hsum,hrect,hDrect⟩ := forward_rectangle F0 D0 S hSne hSD hsep hpaths
  rw [hSq] at hsum
  have hinj := marks_are_matching (by omega : 2 ≤ q) F0 D0 (by omega) hth0
  have hrob0 := robust_threshold_pull (Equiv.refl (Fin n)) p F D hrob
  have hpositive : ∀ X ⊆ D0, X.card = q → ∀ Z ⊆ F0, Z.card ≤ s →
      ∃ r : Equiv.Perm (Fin n), ∀ x, (x,r x) ∈ (F0 \ Z) ∪ X := by
    intro X hX hc Z hZ hz
    exact (hrob0 X hX Z hZ hz).mpr (by omega)
  exact (PEqualNP.Outside.L_pcx_538_aux.Numeric.middle_rectangle_numeric F0 D0 A B hrect hDrect
    hinj.1 hinj.2 hD0m hqm hsum hpositive).2.2.2.2

end PEqualNP.Outside.L_pcx_538_aux.MiddleNecessary

theorem PEqualNP.Outside.L_pcx_538 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n m q s : Nat), 0 < q → q ≤ m →
  let pm := fun A : Finset (Fin n × Fin n) =>
    ∃ p : Equiv.Perm (Fin n), ∀ i, (i, p i) ∈ A
  (∃ F D : Finset (Fin n × Fin n), Disjoint F D ∧ D.card = m ∧
    ∀ X : Finset (Fin n × Fin n), X ⊆ D →
      ∀ Z : Finset (Fin n × Fin n), Z ⊆ F → Z.card ≤ s →
        (pm ((F \ Z) ∪ X) ↔ q ≤ X.card)) ↔
  (if q = m then n = m ∨ m + s + 1 ≤ n
   else if q = 1 then
     s + 2 ≤ n ∧ (m ≤ n ∨ (2 * s + 3 ≤ n ∧ m ≤ (n + 1)^2 / 4))
   else 2 * max m (q + s + 1) ≤ n + q)) := by
  classical
  dsimp only
  intro n m q s hq hqm
  by_cases hAnd : q = m
  · rw [if_pos hAnd]
    subst q
    simpa only [Finset.mem_union, Finset.mem_sdiff] using PEqualNP.Outside.L_pcx_538_aux.AndComplete.AND_iff n m s
  · rw [if_neg hAnd]
    by_cases hOr : q = 1
    · rw [if_pos hOr]
      subst q
      simpa only [Finset.mem_union, Finset.mem_sdiff] using PEqualNP.Outside.L_pcx_538_aux.ORCase.OR_iff n m s (by omega)
    · rw [if_neg hOr]
      constructor
      · rintro ⟨F,D,hFD,hDm,hrob⟩
        exact PEqualNP.Outside.L_pcx_538_aux.MiddleNecessary.middle_necessary n m q s
          (by omega) (by omega) F D hFD hDm (by
            simpa only [PEqualNP.Outside.L_pcx_538_aux.And.PM, Finset.mem_union, Finset.mem_sdiff] using hrob)
      · intro hb
        simpa only [Finset.mem_union, Finset.mem_sdiff] using PEqualNP.Outside.L_pcx_538_aux.ORSuff.middle_sufficiency n m q s
          (by omega) (by omega) hb
