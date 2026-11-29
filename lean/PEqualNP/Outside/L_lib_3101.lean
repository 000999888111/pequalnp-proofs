import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3101_aux

open Finset

def blockSet {n m : ℕ} (block : Fin n → Fin m) (i : Fin m) : Finset (Fin n) :=
  univ.filter (fun v => block v=i)

def palette {n m q : ℕ} (block : Fin n → Fin m) (c : Fin n → Fin q) (i : Fin m) :=
  (blockSet block i).image c

noncomputable def common {n m q : ℕ} (block : Fin n → Fin m) (c : Fin n → Fin q) : Finset (Fin q) := by
  classical
  exact univ.filter (fun a => ∀ i,a∈palette block c i)

def outsideBlock {n m q : ℕ} (block : Fin n → Fin m) (c : Fin n → Fin q) (i : Fin m) :=
  ((univ : Finset (Fin n)).filter (fun v => block v≠i)).image c

def proper {n m q : ℕ} (block : Fin n → Fin m) (d : Fin n → Fin q) :=
  ∀ v w,block v=block w → d v=d w → v=w

def extension {α : Type} {n m q : ℕ} (block : Fin n → Fin m)
    (H : Finset (α×α)) (X : Finset (Fin n×α)) (d : Fin n → Fin q) (a : α → Fin q) :=
  proper block d ∧ (∀ e∈H,a e.1≠a e.2) ∧ ∀ e∈X,d e.1≠a e.2

def orbit {n q : ℕ} (c d : Fin n → Fin q) :=
  ∃ s : Equiv.Perm (Fin q),∀ v,d v=s (c v)

def erasureStable {α : Type} [DecidableEq α] {n m q : ℕ} (D : ℕ) (block : Fin n → Fin m)
    (c : Fin n → Fin q) (H : Finset (α×α)) (X : Finset (Fin n×α)) :=
  ∀ R : Finset (Fin n×α), R⊆X → R.card<D →
    ∀ d : Fin n → Fin q, (∃ a : α → Fin q,extension block H (X\R) d a) ↔ orbit c d

theorem paletteMem {n m q : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q} {i : Fin m} {a : Fin q} :
    a∈palette block c i ↔ ∃ v, block v=i ∧ c v=a := by
  simp [palette,blockSet,mem_image]

theorem commonMem {n m q : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q} {a : Fin q} :
    a∈common block c ↔ ∀ i,a∈palette block c i := by
  classical
  simp [common]

theorem outsideMem {n m q : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q} {i : Fin m} {a : Fin q} :
    a∈outsideBlock block c i ↔ ∃ v, block v≠i ∧ c v=a := by
  simp [outsideBlock,mem_image]

def tweak {n m q : ℕ} (block : Fin n → Fin m) (c : Fin n → Fin q) (i : Fin m) (a b : Fin q) :
    Fin n → Fin q :=
  fun v => if block v=i then Equiv.swap a b (c v) else c v

theorem tweakProper {n m q : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q}
    (p : proper block c) (i : Fin m) (a b : Fin q) : proper block (tweak block c i a b) := by
  intro v w e eq
  apply p v w e
  by_cases vi : block v=i
  · have wi := e.symm.trans vi
    apply (Equiv.swap a b).injective
    simpa [tweak,vi,wi] using eq
  · have wi : block w≠i := fun h => vi (e.trans h)
    simpa [tweak,vi,wi] using eq

theorem hitOutside {q : ℕ} (A : Finset (Fin q)) (wide : q≤A.card+1)
    {a b : Fin q} (ab : a≠b) : a∈A ∨ b∈A := by
  classical
  by_contra no
  push Not at no
  let rest : Finset (Fin q) := (univ.erase a).erase b
  have ha : a∈(univ : Finset (Fin q)) := mem_univ _
  have hb : b∈((univ : Finset (Fin q)).erase a) := mem_erase.mpr ⟨ab.symm,mem_univ _⟩
  have sub : A⊆rest := by
    intro x h
    exact mem_erase.mpr ⟨fun e => no.2 (e ▸ h),mem_erase.mpr ⟨fun e => no.1 (e ▸ h),mem_univ _⟩⟩
  have cd := card_le_card sub
  have lb : 2≤q := by
    have t : ({a,b} : Finset (Fin q)).card≤q := by simpa using card_le_univ ({a,b} : Finset (Fin q))
    simpa [ab] using t
  change A.card≤((univ.erase a).erase b).card at cd
  rw [card_erase_of_mem hb,card_erase_of_mem ha,card_univ,Fintype.card_fin] at cd
  omega

theorem tweakNotOrbit {n m q : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q} {i : Fin m}
    (wide : q≤(outsideBlock block c i).card+1) {a b : Fin q} (ab : a≠b)
    (aPal : a∈palette block c i) : ¬orbit c (tweak block c i a b) := by
  rintro ⟨s,hs⟩
  obtain ⟨v,vb,vc⟩ := paletteMem.mp aPal
  have moved : b=s a := by simpa [tweak,vb,vc,Equiv.swap_apply_left] using hs v
  have fixed (k : Fin q) (hk : k∈outsideBlock block c i) : k=s k := by
    obtain ⟨w,wb,wc⟩ := outsideMem.mp hk
    simpa [tweak,wb,wc] using hs w
  rcases hitOutside _ wide ab with ak|bk
  · exact ab ((fixed a ak).trans moved.symm)
  · exact ab (s.injective (moved.symm.trans (fixed b bk)))

def loss {α : Type} {n q : ℕ} (X : Finset (Fin n×α)) (d : Fin n → Fin q) (a : α → Fin q) :=
  X.filter (fun e => d e.1=a e.2)

theorem lossRequired {α : Type} [DecidableEq α] {n m q D : ℕ} {block : Fin n → Fin m}
    {c d : Fin n → Fin q} {a : α → Fin q} {H : Finset (α×α)} {X : Finset (Fin n×α)}
    (stable : erasureStable D block c H X) (pr : proper block d) (internal : ∀ e∈H,a e.1≠a e.2)
    (no : ¬orbit c d) : D≤(loss X d a).card := by
  by_contra h
  have lt : (loss X d a).card<D := by omega
  have inc : loss X d a⊆X := filter_subset _ _
  have ext : extension block H (X\loss X d a) d a := by
    refine ⟨pr,internal,fun e hm eq => ?_⟩
    exact (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨(mem_sdiff.mp hm).1,eq⟩)
  exact no ((stable (loss X d a) inc lt d).mp ⟨a,ext⟩)

def linksOf {α : Type} {n m q : ℕ} (block : Fin n → Fin m) (c : Fin n → Fin q) (a : α → Fin q)
    (X : Finset (Fin n × α)) (i : Fin m) (u v : Fin q) :=
  X.filter (fun e => block e.1=i ∧ c e.1=u ∧ a e.2=v)

theorem linksContained {α : Type} {n m q : ℕ} (block : Fin n → Fin m) (c : Fin n → Fin q) (a : α → Fin q)
    (X : Finset (Fin n × α)) (i : Fin m) (u v : Fin q) : linksOf block c a X i u v⊆X :=
  filter_subset _ _

theorem linksEmpty {α : Type} {n m q : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q} {a : α → Fin q}
    {X : Finset (Fin n × α)} {i : Fin m} {u v : Fin q} (no : u∉palette block c i) :
    linksOf block c a X i u v=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e h
  obtain ⟨_,ei,eu,_⟩ := mem_filter.mp h
  exact no (paletteMem.mpr ⟨e.1,ei,eu⟩)

theorem linksSwap {α : Type} [DecidableEq α] {n m q : ℕ}
    {block : Fin n → Fin m} {c : Fin n → Fin q} {a : α → Fin q} {X : Finset (Fin n×α)}
    (unequal : ∀ e∈X,c e.1≠a e.2) (i : Fin m) {u v : Fin q} (uv : u≠v) :
    loss X (tweak block c i u v) a =
      linksOf block c a X i u v ∪ linksOf block c a X i v u := by
  ext e
  simp only [loss,linksOf,mem_filter,mem_union]
  by_cases hy : e∈X
  · by_cases bi : block e.1=i
    · by_cases cu : c e.1=u
      · simp [tweak,hy,bi,cu,uv,Equiv.swap_apply_left]
        exact eq_comm
      · by_cases cv : c e.1=v
        · simp [tweak,hy,bi,cv,uv.symm,Equiv.swap_apply_right]
          exact eq_comm
        · have e' : Equiv.swap u v (c e.1)=c e.1 := Equiv.swap_apply_of_ne_of_ne cu cv
          simp [tweak,hy,bi,cu,cv,e',unequal e hy]
    · simp [tweak,hy,bi,unequal e hy]
  · simp [hy]

theorem linksOppDisjoint {α : Type} [DecidableEq α] {n m q : ℕ}
    {block : Fin n → Fin m} {c : Fin n → Fin q} {a : α → Fin q} {X : Finset (Fin n×α)}
    (i : Fin m) {u v : Fin q} (uv : u≠v) :
    Disjoint (linksOf block c a X i u v) (linksOf block c a X i v u) := by
  apply Finset.disjoint_left.mpr
  intro e hu hv
  exact uv ((mem_filter.mp hu).2.2.1.symm.trans (mem_filter.mp hv).2.2.1)

theorem pairRequires {α : Type} [DecidableEq α] {n m q D : ℕ}
    {block : Fin n → Fin m} {c : Fin n → Fin q} {a : α → Fin q}
    {H : Finset (α×α)} {X : Finset (Fin n×α)}
    (ok : extension block H X c a) (stable : erasureStable D block c H X)
    {i : Fin m} (wide : q≤(outsideBlock block c i).card+1)
    {u v : Fin q} (uv : u≠v) (up : u∈palette block c i) :
    D≤(linksOf block c a X i u v).card+(linksOf block c a X i v u).card := by
  have l := lossRequired stable (tweakProper ok.1 i u v) ok.2.1 (tweakNotOrbit wide uv up)
  rwa [linksSwap ok.2.2 i uv,card_union_of_disjoint (linksOppDisjoint i uv)] at l

def freshSet {α : Type} [Fintype α] {q : ℕ} (a : α → Fin q) (v : Fin q) :=
  univ.filter (fun f => a f=v)

theorem linksFresh {α : Type} [DecidableEq α] [Fintype α] {n m q : ℕ}
    {block : Fin n → Fin m} {c : Fin n → Fin q} {a : α → Fin q} {X : Finset (Fin n×α)}
    (p : proper block c) (i : Fin m) (u v : Fin q) :
    (linksOf block c a X i u v).card≤(freshSet a v).card := by
  let L := linksOf block c a X i u v
  have inj : Set.InjOn Prod.snd (↑L : Set (Fin n×α)) := by
    intro e he f hf sq
    have e' := (mem_filter.mp he).2
    have f' := (mem_filter.mp hf).2
    exact Prod.ext (p _ _ (e'.1.trans f'.1.symm) (e'.2.1.trans f'.2.1.symm)) sq
  have sub : L.image Prod.snd⊆freshSet a v := by
    intro j h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.2.2⟩
  have bound := card_le_card sub
  rw [card_image_of_injOn inj] at bound
  exact bound

theorem freshNecessary {α : Type} [DecidableEq α] [Fintype α] {n m q D : ℕ}
    {block : Fin n → Fin m} {c : Fin n → Fin q} {a : α → Fin q}
    {H : Finset (α×α)} {X : Finset (Fin n×α)}
    (hm : 0<m) (ok : extension block H X c a) (stable : erasureStable D block c H X)
    (wide : ∀ i, q≤(outsideBlock block c i).card+1) (nonzero : ∀ i,(palette block c i).Nonempty) :
    (∀ v∉common block c,D≤(freshSet a v).card) ∧
      (∀ u∈common block c,∀ v∈common block c,u≠v → D≤(freshSet a u).card+(freshSet a v).card) := by
  classical
  constructor
  · intro v hv
    have h : ¬∀ i,v∈palette block c i := fun e => hv (commonMem.mpr e)
    push Not at h
    obtain ⟨i,iv⟩ := h
    obtain ⟨u,iu⟩ := nonzero i
    have ne : u≠v := fun e => iv (e ▸ iu)
    have r := pairRequires ok stable (wide i) ne iu
    rw [linksEmpty iv,card_empty,Nat.add_zero] at r
    exact r.trans (linksFresh ok.1 i u v)
  · intro u cu v cv ne
    let i : Fin m := ⟨0,hm⟩
    have r := pairRequires ok stable (wide i) ne (commonMem.mp cu i)
    have u' := linksFresh (a := a) (X := X) ok.1 i v u
    have v' := linksFresh (a := a) (X := X) ok.1 i u v
    omega

def innerPairs {q : ℕ} (P : Finset (Fin q)) := (P ×ˢ P).filter (fun a => a.1<a.2)

def pairSlots {q : ℕ} (P : Finset (Fin q)) := (P ×ˢ (univ\P)) ∪ innerPairs P

theorem memInner {q : ℕ} {P : Finset (Fin q)} {e : Fin q×Fin q} :
    e∈innerPairs P ↔ (e.1∈P ∧ e.2∈P) ∧ e.1<e.2 := by simp [innerPairs]

theorem memSlot {q : ℕ} {P : Finset (Fin q)} {e : Fin q×Fin q} :
    e∈pairSlots P ↔ e.1∈P ∧ (e.2∉P ∨ e.1<e.2) := by
  simp only [pairSlots,mem_union,mem_product,mem_sdiff,mem_univ,true_and,memInner]
  by_cases y : e.2∈P <;> simp [y]

theorem slotNe {q : ℕ} {P : Finset (Fin q)} {e : Fin q×Fin q} (h : e∈pairSlots P) :
    e.1≠e.2 := by
  have z := memSlot.mp h
  exact z.2.elim (fun h eq => h (eq ▸ z.1)) ne_of_lt

theorem swapNotSlot {q : ℕ} {P : Finset (Fin q)} {e : Fin q×Fin q} (h : e∈pairSlots P) :
    e.swap∉pairSlots P := by
  intro m
  have a := memSlot.mp h
  have b := memSlot.mp m
  exact lt_asymm (a.2.resolve_left (fun h => h b.1)) (b.2.resolve_left (fun h => h a.1))

theorem innerCount {q : ℕ} (P : Finset (Fin q)) :
    (innerPairs P).card=Nat.choose P.card 2 := card_product_filter_lt

theorem slotCount {q : ℕ} (P : Finset (Fin q)) :
    (pairSlots P).card=P.card*(q-P.card)+Nat.choose P.card 2 := by
  have d : Disjoint (P ×ˢ (univ\P)) (innerPairs P) := by
    apply Finset.disjoint_left.mpr
    intro e hp hi
    exact (mem_sdiff.mp (mem_product.mp hp).2).2 (memInner.mp hi).1.2
  unfold pairSlots
  rw [card_union_of_disjoint d,card_product,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,innerCount]

abbrev Tag (m q : ℕ) := Σ _ : Fin m, Fin q×Fin q

def tags {n m q : ℕ} (block : Fin n → Fin m) (c : Fin n → Fin q) : Finset (Tag m q) :=
  univ.sigma (fun i => pairSlots (palette block c i))

theorem tagsCard {n m q : ℕ} (block : Fin n → Fin m) (c : Fin n → Fin q) :
    (tags block c).card=∑ i : Fin m,
      ((palette block c i).card*(q-(palette block c i).card)+Nat.choose (palette block c i).card 2) := by
  rw [tags,card_sigma]
  apply sum_congr rfl
  intro i _
  exact slotCount _

def piece {α : Type} [DecidableEq α] {n m q : ℕ} (block : Fin n → Fin m) (c : Fin n → Fin q)
    (a : α → Fin q) (X : Finset (Fin n×α)) (r : Tag m q) :=
  linksOf block c a X r.1 r.2.1 r.2.2 ∪ linksOf block c a X r.1 r.2.2 r.2.1

theorem pieceMem {α : Type} [DecidableEq α] {n m q : ℕ}
    {block : Fin n → Fin m} {c : Fin n → Fin q} {a : α → Fin q} {X : Finset (Fin n×α)}
    {r : Tag m q} {e : Fin n×α} :
    e∈piece block c a X r ↔ e∈X ∧ block e.1=r.1 ∧
      ((c e.1,a e.2)=r.2 ∨ (c e.1,a e.2)=r.2.swap) := by
  rcases r with ⟨i,u,v⟩
  simp only [piece,linksOf,mem_union,mem_filter,Prod.mk.injEq,Prod.swap_prod_mk]
  tauto

theorem pieceDisjoint {α : Type} [DecidableEq α] {n m q : ℕ}
    (block : Fin n → Fin m) (c : Fin n → Fin q) (a : α → Fin q) (X : Finset (Fin n×α)) :
    (↑(tags block c) : Set (Tag m q)).PairwiseDisjoint (piece block c a X) := by
  intro r hr s hs ne
  apply Finset.disjoint_left.mpr
  intro e er es
  obtain ⟨_,ri,rp⟩ := pieceMem.mp er
  obtain ⟨_,si,sp⟩ := pieceMem.mp es
  obtain ⟨i,r⟩ := r
  obtain ⟨j,s⟩ := s
  have jk : j=i := si.symm.trans ri
  subst j
  have hR : r∈pairSlots (palette block c i) := (mem_sigma.mp hr).2
  have hS : s∈pairSlots (palette block c i) := (mem_sigma.mp hs).2
  apply ne
  congr 1
  rcases rp with l|l <;> rcases sp with k|k
  · exact l.symm.trans k
  · have eq : r=s.swap := l.symm.trans k
    exact ((swapNotSlot hS) (eq ▸ hR)).elim
  · have eq : s=r.swap := k.symm.trans l
    exact ((swapNotSlot hR) (eq ▸ hS)).elim
  · exact congrArg Prod.swap (l.symm.trans k)

theorem pieceSumBound {α : Type} [DecidableEq α] {n m q : ℕ}
    (block : Fin n → Fin m) (c : Fin n → Fin q) (a : α → Fin q) (X : Finset (Fin n×α)) :
    (∑ e∈tags block c,(piece block c a X e).card)≤X.card := by
  classical
  rw [←card_biUnion (pieceDisjoint block c a X)]
  apply card_le_card
  intro e h
  obtain ⟨j,jm,em⟩ := mem_biUnion.mp h
  exact (pieceMem.mp em).1

theorem linksNecessary {α : Type} [DecidableEq α] {n m q D : ℕ}
    {block : Fin n → Fin m} {c : Fin n → Fin q} {a : α → Fin q}
    {H : Finset (α×α)} {X : Finset (Fin n×α)}
    (ok : extension block H X c a) (stable : erasureStable D block c H X)
    (wide : ∀ i,q≤(outsideBlock block c i).card+1) :
    D*(tags block c).card≤X.card := by
  calc
    _ = ∑ _ ∈ tags block c,D := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ e ∈ tags block c,(piece block c a X e).card := by
      apply sum_le_sum
      rintro ⟨i,u,v⟩ h
      have sl := (mem_sigma.mp h).2
      have uv := slotNe sl
      have p := pairRequires ok stable (wide i) uv (memSlot.mp sl).1
      unfold piece
      rwa [card_union_of_disjoint (linksOppDisjoint i uv)]
    _ ≤ _ := pieceSumBound block c a X

def smallFee (D W M : ℕ) := min (D*(W-M)) ((D/2)*M+(D-D/2)*(W-M))

def fee {q : ℕ} (C : Finset (Fin q)) (D : ℕ) (price : Fin q → ℕ) :=
  D*((univ\C).sum price)+smallFee D (C.sum price) (C.sup price)

theorem affMin (D M W t : ℕ) (ts : t≤D/2) :
    smallFee D W M≤t*M+(D-t)*(W-M) := by
  let K := W-M
  by_cases k : K≤M
  · refine (min_le_left _ _).trans ?_
    have eq : D*K=t*K+(D-t)*K := by rw [←Nat.add_mul, Nat.add_sub_of_le (by omega : t≤D)]
    rw [eq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ k) _
  · refine (min_le_right _ _).trans ?_
    have fm : D/2*M=t*M+(D/2-t)*M := by rw [←Nat.add_mul,Nat.add_sub_of_le ts]
    have fk : (D-t)*K=(D/2-t)*K+(D-D/2)*K := by rw [←Nat.add_mul,show D/2-t+(D-D/2)=D-t by omega]
    change D/2*M+(D-D/2)*K≤t*M+(D-t)*K
    rw [fm,fk]
    have h := Nat.mul_le_mul_left (D/2-t) (Nat.le_of_not_ge k)
    omega

theorem maxPrice {q : ℕ} {C : Finset (Fin q)} (price : Fin q→ℕ) (ne : C.Nonempty) :
    ∃ a∈C,price a=C.sup price := by
  exact Finset.sup_mem_of_nonempty ne

theorem commonFeeLower {q : ℕ} (C : Finset (Fin q)) (D : ℕ) (price copies : Fin q→ℕ)
    (sumOfTwo : ∀ a∈C,∀ b∈C,a≠b→D≤copies a+copies b) :
    smallFee D (C.sum price) (C.sup price)≤∑ a∈C,copies a*price a := by
  classical
  by_cases empty : C=∅
  · simp [empty,smallFee]
  have cn := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨z,zC,zPrice⟩ := maxPrice price cn
  obtain ⟨a,aC,low⟩ : ∃ a∈C,∀ b∈C,copies a≤copies b := by
    let s := C.image copies
    have hs : s.Nonempty := cn.image _
    obtain ⟨a,ma,e⟩ := mem_image.mp (Finset.min'_mem s hs)
    exact ⟨a,ma,fun b hb => e.symm ▸ Finset.min'_le s _ (mem_image_of_mem copies hb)⟩
  let W := C.sum price
  let M := C.sup price
  let t := copies a
  have aM : price a≤M := Finset.le_sup aC
  have Mle : M≤W := by
    have e := Finset.sum_erase_add C price zC
    rw [zPrice] at e
    change _+M=W at e
    omega
  have decomp : (C.erase a).sum price=W-price a := by
    have eq := Finset.sum_erase_add C price aC
    change (C.erase a).sum price+price a=W at eq
    rw [←eq,Nat.add_sub_cancel]
  change smallFee D W M≤_
  by_cases ts : t≤D/2
  · have other : (D-t)*((C.erase a).sum price)≤∑ b∈C.erase a,copies b*price b := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro b hb
      have h := mem_erase.mp hb
      have L := sumOfTwo a aC b h.2 h.1.symm
      exact Nat.mul_le_mul_right _ (by dsimp [t]; omega)
    have shift : t*M+(D-t)*(W-M)≤t*price a+(D-t)*(W-price a) := by
      let u := M-price a
      have e₁ : t*M=t*price a+t*u := by
        rw [←mul_add,show price a+u=M by dsimp [u]; omega]
      have e₂ : (D-t)*(W-price a)=(D-t)*(W-M)+(D-t)*u := by
        rw [←mul_add,show W-M+u=W-price a by dsimp [u]; omega]
      have p := Nat.mul_le_mul_right u (show t≤D-t by omega)
      rw [e₁,e₂]
      omega
    calc
      _ ≤ t*M+(D-t)*(W-M) := affMin D M W t ts
      _ ≤ t*price a+(D-t)*(W-price a) := shift
      _ ≤ _ := by
        rw [←decomp,←Finset.sum_erase_add C (fun b => copies b*price b) aC]
        rw [Nat.add_comm (t*price a)]
        exact Nat.add_le_add_right other _
  · have lg : D-D/2≤t := by omega
    have many : (D-D/2)*W≤∑ a∈C,copies a*price a := by
      change (D-D/2)*(C.sum price)≤_
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro b bc
      exact Nat.mul_le_mul_right _ (lg.trans (low b bc))
    refine (min_le_right _ _).trans (le_trans ?_ many)
    have eq : (D-D/2)*W=(D-D/2)*M+(D-D/2)*(W-M) := by rw [←mul_add,show M+(W-M)=W by omega]
    rw [eq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

theorem feeLower {q : ℕ} (C : Finset (Fin q)) (D : ℕ) (price copies : Fin q→ℕ)
    (outside : ∀ a∉C,D≤copies a)
    (sums : ∀ a∈C,∀ b∈C,a≠b→D≤copies a+copies b) :
    fee C D price≤∑ a : Fin q,copies a*price a := by
  have o : D*((univ\C).sum price)≤∑ a∈univ\C,copies a*price a := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a ma
    exact Nat.mul_le_mul_right _ (outside a (mem_sdiff.mp ma).2)
  have p := commonFeeLower C D price copies sums
  unfold fee
  rw [←Finset.sum_sdiff (subset_univ C)]
  exact Nat.add_le_add o p

theorem freshCost {α : Type} [Fintype α] {q : ℕ} (a : α→Fin q) (price : Fin q→ℕ) :
    (∑ f : α,price (a f))=∑ v : Fin q,(freshSet a v).card*price v := by
  rw [←Finset.sum_fiberwise' univ a price]
  simp [freshSet]

def copies {q : ℕ} (C : Finset (Fin q)) (a : Fin q) (D t : ℕ) (v : Fin q) :=
  if v∈C then if v=a then t else D-t else D

theorem copiesCost {q : ℕ} (C : Finset (Fin q)) (price : Fin q→ℕ) {a : Fin q}
    (am : a∈C) (D t : ℕ) :
    (∑ v : Fin q,copies C a D t v*price v) =
      D*((univ\C).sum price)+t*price a+(D-t)*(C.sum price-price a) := by
  rw [←Finset.sum_sdiff (subset_univ C)]
  have out : (∑ v∈univ\C,copies C a D t v*price v)=D*((univ\C).sum price) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun v h => by simp [copies,(mem_sdiff.mp h).2]
  have ei : (∑ v∈C.erase a,copies C a D t v*price v)=(D-t)*((C.erase a).sum price) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun v h => by simp [copies,(mem_erase.mp h).1,(mem_erase.mp h).2]
  rw [out,←Finset.sum_erase_add C (fun v => copies C a D t v*price v) am,
    ei,show copies C a D t a=t by simp [copies,am]]
  have e := Finset.sum_erase_add C price am
  have s : (C.erase a).sum price=C.sum price-price a := by
    change (C.erase a).sum price+price a=C.sum price at e
    omega
  rw [s]
  omega

theorem optimalCopies {q : ℕ} (hq : 2≤q) (C : Finset (Fin q)) (D : ℕ) (price : Fin q→ℕ) :
    ∃ a : Fin q,∃ t≤D/2, (∑ v : Fin q,copies C a D t v*price v)=fee C D price := by
  by_cases empty : C=∅
  · refine ⟨⟨0,by omega⟩,0,by omega,?_⟩
    simp [empty,copies,fee,smallFee,Finset.mul_sum]
  · obtain ⟨a,am,ap⟩ := maxPrice price (Finset.nonempty_iff_ne_empty.mpr empty)
    by_cases h : D*(C.sum price-C.sup price)≤(D/2)*(C.sup price)+(D-D/2)*(C.sum price-C.sup price)
    · refine ⟨a,0,by omega,?_⟩
      rw [copiesCost C price am,ap,fee,smallFee,min_eq_left h]
      simp
    · refine ⟨a,D/2,le_rfl,?_⟩
      rw [copiesCost C price am,ap,fee,smallFee,min_eq_right (Nat.le_of_not_ge h)]
      exact Nat.add_assoc _ _ _

theorem paletteVertex {n m q : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q}
    (pr : proper block c) (i : Fin m) (u : Fin q) (h : u∈palette block c i) :
    ∃! v,block v=i ∧ c v=u := by
  obtain ⟨v,vb,vc⟩ := paletteMem.mp h
  exact ⟨v,⟨vb,vc⟩,fun w hw => pr w v (hw.1.trans vb.symm) (hw.2.trans vc.symm)⟩

noncomputable def pickVertex {n m q : ℕ} (block : Fin n → Fin m) (c : Fin n → Fin q)
    (i : Fin m) (u : Fin q) (h : u∈palette block c i) : Fin n :=
  Classical.choose (paletteMem.mp h)

theorem pickVertexSpec {n m q : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q}
    (i : Fin m) (u : Fin q) (h : u∈palette block c i) :
    block (pickVertex block c i u h)=i ∧ c (pickVertex block c i u h)=u :=
  Classical.choose_spec (paletteMem.mp h)

abbrev Fresh {q : ℕ} (W : Fin q → ℕ) := Σ a : Fin q,Fin (W a)

def freshLabel {q : ℕ} {W : Fin q → ℕ} (f : Fresh W) := f.1

def priority {q : ℕ} (fav u : Fin q) := if u=fav then 0 else u.val+1

theorem priorityInj {q : ℕ} (fav : Fin q) : Function.Injective (priority fav) := by
  intro u v e
  by_cases hu : u=fav <;> by_cases hv : v=fav
  · exact hu.trans hv.symm
  · simp [priority,hu,hv] at e
  · simp [priority,hu,hv] at e
  · exact Fin.ext (by simpa [priority,hu,hv] using e)

theorem priorityFav {q : ℕ} {a b : Fin q} (ab : a≠b) : priority a a<priority a b := by
  simp [priority,ab.symm]

def planCopies {q : ℕ} (W : Fin q → ℕ) (D : ℕ) (P : Finset (Fin q)) (fav u v : Fin q) :=
  if v∉P ∨ priority fav u<priority fav v then W v else D-W u

noncomputable def firstEdges {n m q : ℕ} (W : Fin q → ℕ) (D : ℕ) (fav : Fin q)
    (block : Fin n → Fin m) (c : Fin n → Fin q)
    (r : ↥(tags block c)) : Finset (Fin n×Fresh W) := by
  let e := r.val
  let left := (memSlot.mp (mem_sigma.mp r.property).2).1
  exact univ.image (fun i : Fin (min (planCopies W D (palette block c e.1) fav e.2.1 e.2.2) (W e.2.2)) =>
    (pickVertex block c e.1 e.2.1 left, ⟨e.2.2,⟨i.val,i.isLt.trans_le (min_le_right _ _)⟩⟩))

noncomputable def backEdges {n m q : ℕ} (W : Fin q → ℕ) (D : ℕ) (fav : Fin q)
    (block : Fin n → Fin m) (c : Fin n → Fin q)
    (r : ↥(tags block c)) : Finset (Fin n×Fresh W) := by
  classical
  let e := r.val
  exact if h : e.2.2∈palette block c e.1 then
    univ.image (fun i : Fin (min (planCopies W D (palette block c e.1) fav e.2.2 e.2.1) (W e.2.1)) =>
      (pickVertex block c e.1 e.2.2 h,⟨e.2.1,⟨i.val,i.isLt.trans_le (min_le_right _ _)⟩⟩))
    else ∅

def reach {q : ℕ} (W : Fin q→ℕ) (D : ℕ) (C : Finset (Fin q)) :=
  (∀ a∉C,D≤W a) ∧ (∀ a∈C,∀ b∈C,a≠b→D≤W a+W b)

theorem copiesReach {q : ℕ} (C : Finset (Fin q)) (a : Fin q) (D t : ℕ) (t₀ : t≤D/2) :
    reach (copies C a D t) D C := by
  refine ⟨fun z m => by simp [copies,m],?_⟩
  intro u up v vp uv
  simp only [copies,up,vp,ite_true]
  by_cases ua : u=a <;> by_cases va : v=a
  · exact (uv (ua.trans va.symm)).elim
  · rw [ite_eq_left ua,ite_eq_right va]; omega
  · rw [ite_eq_right ua,ite_eq_left va]; omega
  · rw [ite_eq_right ua,ite_eq_right va]; omega

theorem reachPair {q : ℕ} {C : Finset (Fin q)} {W : Fin q → ℕ} {D : ℕ}
    (h : reach W D C) {u v : Fin q} (ne : u≠v) : D≤W u+W v := by
  by_cases uC : u∈C <;> by_cases vC : v∈C
  · exact h.2 u uC v vC ne
  · exact (h.1 v vC).trans (Nat.le_add_left _ _)
  · exact (h.1 u uC).trans (Nat.le_add_right _ _)
  · exact (h.1 u uC).trans (Nat.le_add_right _ _)

theorem firstMem {n m q : ℕ} {W : Fin q → ℕ} {D : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q}
    {fav : Fin q} {r : ↥(tags block c)} {e : Fin n×Fresh W} (h : e∈firstEdges W D fav block c r) :
    block e.1=r.val.1 ∧ c e.1=r.val.2.1 ∧ freshLabel e.2=r.val.2.2 := by
  unfold firstEdges at h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  have h := pickVertexSpec r.val.1 r.val.2.1 (memSlot.mp (mem_sigma.mp r.property).2).1
  exact ⟨h.1,h.2,rfl⟩

theorem backMem {n m q : ℕ} {W : Fin q → ℕ} {D : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q}
    {fav : Fin q} {r : ↥(tags block c)} {e : Fin n×Fresh W} (h : e∈backEdges W D fav block c r) :
    block e.1=r.val.1 ∧ c e.1=r.val.2.2 ∧ freshLabel e.2=r.val.2.1 := by
  unfold backEdges at h
  dsimp only at h
  split at h
  · rename_i he
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    have h := pickVertexSpec r.val.1 r.val.2.2 he
    exact ⟨h.1,h.2,rfl⟩
  · exact (notMem_empty _ h).elim

theorem firstCard {n m q : ℕ} (W : Fin q → ℕ) (D : ℕ) (fav : Fin q)
    (block : Fin n → Fin m) (c : Fin n → Fin q)
    (r : ↥(tags block c)) :
    (firstEdges W D fav block c r).card=
      min (planCopies W D (palette block c r.val.1) fav r.val.2.1 r.val.2.2) (W r.val.2.2) := by
  unfold firstEdges
  rw [card_image_of_injective]
  · simp
  · intro j k e
    have he := congrArg (fun z : Fin n×Fresh W => z.2.2.val) e
    exact Fin.ext he

theorem backCard {n m q : ℕ} (W : Fin q → ℕ) (D : ℕ) (fav : Fin q)
    (block : Fin n → Fin m) (c : Fin n → Fin q)
    (r : ↥(tags block c)) (h : r.val.2.2∈palette block c r.val.1) :
    (backEdges W D fav block c r).card=
      min (planCopies W D (palette block c r.val.1) fav r.val.2.2 r.val.2.1) (W r.val.2.1) := by
  unfold backEdges
  rw [dite_eq_left h,card_image_of_injective]
  · simp
  · intro j k e
    have he := congrArg (fun z : Fin n×Fresh W => z.2.2.val) e
    exact Fin.ext he

noncomputable def patchEdges {n m q : ℕ} (W : Fin q → ℕ) (D : ℕ) (fav : Fin q)
    (block : Fin n → Fin m) (c : Fin n → Fin q)
    (r : ↥(tags block c)) :=
  firstEdges W D fav block c r∪backEdges W D fav block c r

theorem patchCard {n m q : ℕ} {W : Fin q → ℕ} {D : ℕ} {fav : Fin q}
    {block : Fin n → Fin m} {c : Fin n → Fin q}
    (counts : reach W D (common block c)) (cap : ∀ a,W a≤D) (r : ↥(tags block c)) :
    (patchEdges W D fav block c r).card=D := by
  have tag := (mem_sigma.mp r.property).2
  have uv := slotNe tag
  have left := (memSlot.mp tag).1
  have dis : Disjoint (firstEdges W D fav block c r) (backEdges W D fav block c r) := by
    apply Finset.disjoint_left.mpr
    intro z f b
    exact uv ((firstMem f).2.1.symm.trans (backMem b).2.1)
  rw [patchEdges,card_union_of_disjoint dis,firstCard]
  by_cases p : r.val.2.2∈palette block c r.val.1
  · rw [backCard W D fav block c r p]
    have rc := reachPair counts uv
    have a := cap r.val.2.1
    have b := cap r.val.2.2
    unfold planCopies
    rcases lt_or_gt_of_ne (fun e => uv (priorityInj fav e)) with h|h
    · simp [p,left,h,not_lt_of_ge h.le]
      omega
    · simp [p,left,h,not_lt_of_ge h.le]
      omega
  · have ne : r.val.2.2∉common block c := fun h => p (commonMem.mp h r.val.1)
    have d := counts.1 _ ne
    have e : backEdges W D fav block c r=∅ := by unfold backEdges; rw [dite_eq_right p]
    simp [e,planCopies,p,Nat.le_antisymm (cap _) d]

noncomputable def crossing {n m q : ℕ} (W : Fin q → ℕ) (D : ℕ) (fav : Fin q)
    (block : Fin n → Fin m) (c : Fin n → Fin q) :=
  (univ : Finset ↥(tags block c)).biUnion (patchEdges W D fav block c)

theorem patchSub {n m q : ℕ} {W : Fin q → ℕ} {D : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q}
    {fav : Fin q} (r : ↥(tags block c)) : patchEdges W D fav block c r⊆crossing W D fav block c :=
  fun _ h => mem_biUnion.mpr ⟨r,mem_univ _,h⟩

theorem crossingSound {n m q : ℕ} {W : Fin q → ℕ} {D : ℕ} {fav : Fin q} {block : Fin n → Fin m} {c : Fin n → Fin q} :
    ∀ e∈crossing W D fav block c,c e.1≠freshLabel e.2 := by
  intro e he
  obtain ⟨r,_,rM⟩ := mem_biUnion.mp he
  have uv := slotNe ((mem_sigma.mp r.property).2)
  rcases mem_union.mp rM with a|b
  · have h := firstMem a
    rw [h.2.1,h.2.2]
    exact uv
  · have h := backMem b
    rw [h.2.1,h.2.2]
    exact uv.symm

theorem crossingCard {n m q : ℕ} {W : Fin q → ℕ} {D : ℕ} {fav : Fin q} {block : Fin n → Fin m} {c : Fin n → Fin q}
    (counts : reach W D (common block c)) (cap : ∀ a,W a≤D) :
    (crossing W D fav block c).card≤D*(tags block c).card := by
  calc
    _ ≤ ∑ r : ↥(tags block c),(patchEdges W D fav block c r).card := card_biUnion_le
    _ = _ := by simp [patchCard counts cap,Nat.mul_comm]

noncomputable def innerGraph {α : Type} [Fintype α] [DecidableEq α] {q : ℕ}
    (a : α → Fin q) (e : α ≃ Fin (Fintype.card α)) :=
  (univ : Finset (α×α)).filter (fun z => e z.1<e z.2 ∧ a z.1≠a z.2)

theorem innerClean {α : Type} [Fintype α] [DecidableEq α] {q : ℕ} (a : α → Fin q)
    (e : α ≃ Fin (Fintype.card α)) : ∀ z∈innerGraph a e,a z.1≠a z.2 :=
  fun _ m => (mem_filter.mp m).2.2

theorem labInj {α : Type} [Fintype α] [DecidableEq α] {q : ℕ}
    {a b : α → Fin q} {e : α ≃ Fin (Fintype.card α)}
    (ok : ∀ z∈innerGraph a e,b z.1≠b z.2) : ∀ v w,b v=b w → a v=a w := by
  intro v w same
  by_contra h
  have ne : e v≠e w := fun f => h (congrArg a (e.injective f))
  rcases lt_or_gt_of_ne ne with x|x
  · exact ok (v,w) (mem_filter.mpr ⟨mem_univ _,x,h⟩) same
  · exact ok (w,v) (mem_filter.mpr ⟨mem_univ _,x,fun ne => h ne.symm⟩) same.symm

theorem missingCopyUnique {q : ℕ} {W : Fin q→ℕ} {D : ℕ} {C : Finset (Fin q)}
    (hd : 0<D) (h : reach W D C) :
    ∀ a b,W a=0 → W b=0 → a=b := by
  intro a b ha hb
  by_contra ne
  have r := reachPair h ne
  omega

theorem labelNormalize {q : ℕ} (W : Fin q→ℕ) (b : Fresh W→Fin q)
    (sep : ∀ x y,b x=b y → freshLabel x=freshLabel y) :
    ∃ s : Equiv.Perm (Fin q), ∀ f, s.symm (b f)=freshLabel f ∨ W (s.symm (b f))=0 := by
  classical
  let A := univ.filter (fun a : Fin q => 0<W a)
  let choose (a : Fin q) : Fin q := if h : 0<W a then b ⟨a,⟨0,h⟩⟩ else a
  have eq (a : Fin q) (h : 0<W a) : choose a=b ⟨a,⟨0,h⟩⟩ := dite_eq_left h
  have pos (a : Fin q) (h : a∈A) : 0<W a := (mem_filter.mp h).2
  have inj : Set.InjOn choose (↑A : Set (Fin q)) := by
    intro a aa c cc h
    have ap := pos a aa
    have cp := pos c cc
    rw [eq a ap,eq c cp] at h
    exact sep _ _ h
  obtain ⟨s,hs⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset (Fin q))) (by simp)
    (subset_univ (A.image choose)) inj
  let e : ↥(univ : Finset (Fin q)) ≃ Fin q :=
    ⟨Subtype.val,fun a => ⟨a,mem_univ _⟩,fun a => Subtype.ext rfl,fun _ => rfl⟩
  let p : Equiv.Perm (Fin q) := s.trans e
  have val (u : Fin q) (uA : 0<W u) : p u=b ⟨u,⟨0,uA⟩⟩ :=
    (hs u (mem_filter.mpr ⟨mem_univ _,uA⟩)).trans (eq u uA)
  refine ⟨p,fun f => ?_⟩
  let u := p.symm (b f)
  have e : p u=b f := p.apply_symm_apply _
  by_cases h : 0<W u
  · rw [val u h] at e
    exact .inl (sep _ _ e)
  · exact .inr (Nat.eq_zero_of_not_pos h)

theorem copiesCap {q : ℕ} (C : Finset (Fin q)) (fav : Fin q) (D t : ℕ) (ht : t≤D/2) :
    ∀ a,copies C fav D t a≤D := by
  intro a
  unfold copies
  split <;> (try split) <;> omega

theorem copiesOther {q : ℕ} {C : Finset (Fin q)} {fav u : Fin q} {D t : ℕ} (ne : u≠fav) :
    copies C fav D t u=if u∈C then D-t else D := by simp [copies,ne]

theorem copiesZero {q : ℕ} {C : Finset (Fin q)} {fav u : Fin q} {D t : ℕ}
    (hd : 0<D) (ht : t≤D/2) (z : copies C fav D t u=0) :
    u=fav ∧ fav∈C ∧ t=0 := by
  by_cases e : u=fav
  · subst u
    by_cases h : fav∈C
    · exact ⟨rfl,h,by simpa [copies,h] using z⟩
    · simp [copies,h] at z
      omega
  · rw [copiesOther e] at z
    split at z <;> omega

theorem absentQuota {n m q D : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q}
    {W : Fin q→ℕ} (counts : reach W D (common block c)) (cap : ∀ a,W a≤D)
    {i : Fin m} {a : Fin q} (no : a∉palette block c i) : W a=D :=
  (cap a).antisymm (counts.1 a (fun h => no (commonMem.mp h i)))

theorem ownPalette {n m q : ℕ} (block : Fin n → Fin m) (c : Fin n → Fin q) (v : Fin n) :
    c v∈palette block c (block v) := paletteMem.mpr ⟨v,rfl,rfl⟩

theorem directedBundle {n m q D : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q}
    {W : Fin q→ℕ} {fav : Fin q} (pr : proper block c) (counts : reach W D (common block c))
    (v : Fin n) (u : Fin q) (ne : c v≠u) :
    ∃ B : Finset (Fin n×Fresh W), B⊆crossing W D fav block c ∧
      B.card=planCopies W D (palette block c (block v)) fav (c v) u ∧
      ∀ e∈B,e.1=v ∧ freshLabel e.2=u := by
  let P := palette block c (block v)
  have vp : c v∈P := ownPalette block c v
  have check (a b : Fin q) (ne : a≠b) (am : a∈P) :
      planCopies W D P fav a b≤W b := by
    unfold planCopies
    have x := reachPair counts ne
    split <;> omega
  by_cases first : u∉P ∨ c v<u
  · let r : ↥(tags block c) := ⟨⟨block v,(c v,u)⟩,mem_sigma.mpr ⟨mem_univ _,memSlot.mpr ⟨vp,first⟩⟩⟩
    let B := firstEdges W D fav block c r
    refine ⟨B,fun _ e => patchSub r (mem_union_left _ e),?_,?_⟩
    · change (firstEdges W D fav block c r).card=_
      rw [firstCard]
      exact min_eq_left (check _ _ ne vp)
    · intro e em
      obtain ⟨z,k,h⟩ := firstMem em
      exact ⟨pr e.1 v z k,h⟩
  · have inP : u∈P := by by_contra n; exact first (.inl n)
    have lt : u<c v := (lt_or_gt_of_ne ne).resolve_left (fun h => first (.inr h))
    let r : ↥(tags block c) := ⟨⟨block v,(u,c v)⟩,mem_sigma.mpr ⟨mem_univ _,memSlot.mpr ⟨inP,.inr lt⟩⟩⟩
    let B := backEdges W D fav block c r
    refine ⟨B,fun _ e => patchSub r (mem_union_right _ e),?_,?_⟩
    · change (backEdges W D fav block c r).card=_
      rw [backCard W D fav block c r vp]
      exact min_eq_left (check _ _ ne vp)
    · intro e em
      obtain ⟨z,k,h⟩ := backMem em
      exact ⟨pr e.1 v z k,h⟩

def fan {n q : ℕ} {W : Fin q→ℕ} (v : Fin n) (u : Fin q) : Finset (Fin n×Fresh W) :=
  univ.image (fun i : Fin (W u) => (v,⟨u,i⟩))

theorem fanMem {n q : ℕ} {W : Fin q→ℕ} {v : Fin n} {u : Fin q} {e : Fin n×Fresh W} :
    e∈fan v u ↔ e.1=v ∧ freshLabel e.2=u := by
  constructor
  · intro hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact ⟨rfl,rfl⟩
  · obtain ⟨v',⟨w,i⟩⟩ := e
    rintro ⟨eq,h⟩
    change v'=v at eq
    change w=u at h
    subst v'
    subst w
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem fanCard {n q : ℕ} {W : Fin q→ℕ} (v : Fin n) (u : Fin q) :
    (fan (W := W) v u).card=W u := by
  unfold fan
  rw [card_image_of_injective]
  · simp
  · intro i j e
    exact Fin.ext (congrArg (fun z : Fin n×Fresh W => z.2.2.val) e)

theorem fullBundle {n m q D : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q}
    {W : Fin q→ℕ} {fav : Fin q} (pr : proper block c) (counts : reach W D (common block c))
    (v : Fin n) (u : Fin q) (ne : c v≠u)
    (full : u∉palette block c (block v) ∨ priority fav (c v)<priority fav u) :
    fan v u⊆crossing W D fav block c := by
  obtain ⟨B,sub,card,ok⟩ := directedBundle (fav := fav) pr counts v u ne
  have h : B⊆fan v u := fun _ h => fanMem.mpr (ok _ h)
  rw [planCopies,ite_eq_left full] at card
  have he := eq_of_subset_of_card_le h (by rw [fanCard,card])
  exact he ▸ sub

theorem bundleErased {α : Type} [DecidableEq α] {n m q : ℕ} {block : Fin n → Fin m}
    {H : Finset (α×α)} {X R : Finset (Fin n×α)} {d : Fin n → Fin q} {b : α → Fin q}
    (ok : extension block H (X\R) d b) {B : Finset (Fin n×α)}
    (sub : B⊆X) (eq : ∀ e∈B,d e.1=b e.2) : B⊆R := by
  intro e h
  by_contra n
  exact ok.2.2 e (mem_sdiff.mpr ⟨sub h,n⟩) (eq e h)

theorem movedUp {n m q : ℕ} {block : Fin n → Fin m} {c d : Fin n → Fin q}
    (pd : proper block d) (fav : Fin q)
    (pal : ∀ x,d x∈palette block c (block x)) (ne : ¬∀ x,d x=c x) :
    ∃ v w : Fin n, block v=block w ∧ d v=c w ∧ d w≠c w ∧ priority fav (c v)<priority fav (c w) := by
  classical
  push Not at ne
  let A := univ.filter (fun v => d v≠c v)
  have au : A.Nonempty := by
    obtain ⟨x,xe⟩ := ne
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,xe⟩⟩
  let ranks := A.image (fun v => priority fav (c v))
  have rr := au.image (fun v => priority fav (c v))
  obtain ⟨v,vA,eq⟩ := mem_image.mp (Finset.min'_mem ranks rr)
  have vm := (mem_filter.mp vA).2
  obtain ⟨w,wb,wc⟩ := paletteMem.mp (pal v)
  have wm : d w≠c w := by
    intro same
    have e := pd v w wb.symm (wc.symm.trans same.symm)
    exact vm (wc.symm.trans (congrArg c e.symm))
  have wp : w∈A := mem_filter.mpr ⟨mem_univ _,wm⟩
  have wg := Finset.min'_le ranks _ (mem_image_of_mem (fun v => priority fav (c v)) wp)
  have ne' : priority fav (c v)≠priority fav (c w) := fun h =>
    vm (wc.symm.trans (congrArg id (priorityInj fav h)).symm)
  exact ⟨v,w,wb.symm,wc.symm,wm,lt_of_le_of_ne (eq.trans_le wg) ne'⟩

theorem permuteExtension {α : Type} {n m q : ℕ} {block : Fin n → Fin m}
    {H : Finset (α×α)} {X : Finset (Fin n×α)} {d : Fin n → Fin q} {b : α → Fin q}
    (ok : extension block H X d b) (s : Equiv.Perm (Fin q)) :
    extension block H X (s ∘ d) (s ∘ b) := by
  exact ⟨fun v w e h => ok.1 _ _ e (s.injective h),fun _ h e => ok.2.1 _ h (s.injective e),
    fun _ h e => ok.2.2 _ h (s.injective e)⟩

theorem cannotFull {α : Type} [DecidableEq α] {n m q D : ℕ} {block : Fin n → Fin m}
    {H : Finset (α×α)} {X R : Finset (Fin n×α)} {d : Fin n → Fin q} {b : α → Fin q}
    (ok : extension block H (X\R) d b) (lt : R.card<D) {B : Finset (Fin n×α)}
    (sub : B⊆X) (eq : ∀ e∈B,d e.1=b e.2) (many : D≤B.card) : False :=
  (Nat.not_lt_of_ge (many.trans (card_le_card (bundleErased ok sub eq)))) lt

theorem normalFixed {n m q D t : ℕ} {block : Fin n → Fin m} {c d : Fin n → Fin q} {fav : Fin q}
    (pc : proper block c) (ht : t≤D/2)
    {H : Finset (Fresh (copies (common block c) fav D t)×Fresh (copies (common block c) fav D t))}
    {R : Finset (Fin n×Fresh (copies (common block c) fav D t))}
    (rl : R.card<D)
    (ok : extension block H (crossing (copies (common block c) fav D t) D fav block c\R) d freshLabel) :
    ∀ v,d v=c v := by
  classical
  let C := common block c
  let W := copies C fav D t
  let X := crossing W D fav block c
  have wr : reach W D C := copiesReach C fav D t ht
  have cap := copiesCap C fav D t ht
  have conflict (v : Fin n) (ne : c v≠d v) :
      ∃ B : Finset (Fin n×Fresh W), B⊆R ∧
        B.card=planCopies W D (palette block c (block v)) fav (c v) (d v) ∧ ∀ e∈B,e.1=v := by
    obtain ⟨B,hb,cd,loc⟩ := directedBundle (fav := fav) pc wr v (d v) ne
    have esc : B⊆R := bundleErased ok hb (fun e h => by rw [(loc e h).1,(loc e h).2])
    exact ⟨B,esc,cd,fun _ e => (loc _ e).1⟩
  have pal (v : Fin n) : d v∈palette block c (block v) := by
    by_contra no
    have ne : c v≠d v := fun eq => no (eq ▸ ownPalette block c v)
    obtain ⟨B,b,cd,_⟩ := conflict v ne
    rw [planCopies,ite_eq_left (.inl no),absentQuota wr cap no] at cd
    have ge := card_le_card b
    rw [cd] at ge
    exact (Nat.not_lt_of_ge ge) rl
  by_contra no
  obtain ⟨v,w,bw,vc,wm,rank⟩ := movedUp ok.1 fav pal no
  have vw : v≠w := fun h => (lt_irrefl (priority fav (c w))) (h ▸ rank)
  have vne : c v≠d v := fun e => (lt_irrefl (priority fav (c w))) (e.trans vc ▸ rank)
  obtain ⟨B,bR,bCard,bAt⟩ := conflict v vne
  have bwidth : B.card=W (c w) := by
    rw [bCard,planCopies,vc,ite_eq_left (.inr rank)]
  have cf : c w≠fav := by
    intro eq
    rw [eq] at rank
    simp [priority] at rank
  by_cases com : c w∈C
  · have wc : W (c w)=D-t := by rw [show W (c w)=copies C fav D t (c w) from rfl,copiesOther cf,ite_eq_left com]
    obtain ⟨A,aR,aCard,aAt⟩ := conflict w wm.symm
    have aWidth : t≤A.card := by
      rw [aCard,planCopies]
      split
      · rename_i h
        have he := h.resolve_left (fun f => f (pal w))
        have b : d w≠fav := by intro f; rw [f] at he; simp [priority] at he
        change t≤copies C fav D t (d w)
        rw [copiesOther b]
        split <;> omega
      · rw [wc]
        omega
    have dis : Disjoint B A := Finset.disjoint_left.mpr
      (fun e bb aa => vw ((bAt e bb).symm.trans (aAt e aa)))
    have cc : (B∪A).card≤R.card := card_le_card (union_subset bR aR)
    rw [card_union_of_disjoint dis,bwidth,wc] at cc
    omega
  · have wc := (cap (c w)).antisymm (wr.1 (c w) com)
    have l := card_le_card bR
    have e : W (c w)=D := wc
    rw [bwidth,e] at l
    exact (Nat.not_lt_of_ge l) rl

theorem wholeClassHits {n q : ℕ} {W : Fin q→ℕ} (u : Fin q) (R : Finset (Fin n×Fresh W))
    (dest : Fresh W→Fin n) (r : ∀ f : Fresh W,freshLabel f=u → (dest f,f)∈R) :
    W u≤R.card := by
  let key (i : Fin (W u)) : Fin n×Fresh W := (dest ⟨u,i⟩,⟨u,i⟩)
  have inj : Function.Injective key := fun _ _ e =>
    Fin.ext (congrArg (fun z : Fin n×Fresh W => z.2.2.val) e)
  have sub : (univ.image key)⊆R := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact r _ rfl
  have f := card_le_card sub
  rwa [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at f

theorem singleFanErased {n m q : ℕ} {block : Fin n → Fin m} {W : Fin q→ℕ}
    {H : Finset (Fresh W×Fresh W)} {X R : Finset (Fin n×Fresh W)}
    {d : Fin n → Fin q} {b : Fresh W → Fin q}
    (ok : extension block H (X\R) d b) {u : Fin q} {v : Fin n} (f : fan v u⊆X)
    (hv : ∀ s : Fresh W,freshLabel s=u → b s=d v) : W u≤R.card := by
  apply wholeClassHits u R (fun _ => v)
  intro a ha
  have edge := f (show (v,a)∈fan v u from fanMem.mpr ⟨rfl,ha⟩)
  by_contra no
  exact ok.2.2 (v,a) (mem_sdiff.mpr ⟨edge,no⟩) (hv a ha).symm

theorem twoFansErased {n m q : ℕ} {block : Fin n → Fin m} {W : Fin q→ℕ}
    {H : Finset (Fresh W×Fresh W)} {X R : Finset (Fin n×Fresh W)}
    {d : Fin n → Fin q} {b : Fresh W → Fin q}
    (ok : extension block H (X\R) d b) {u : Fin q} {v w : Fin n} (f : fan v u⊆X) (g : fan w u⊆X)
    (hv : ∀ s : Fresh W,freshLabel s=u → b s=d v ∨ b s=d w) : W u≤R.card := by
  let dst (s : Fresh W) := if b s=d v then v else w
  apply wholeClassHits u R dst
  intro a ha
  have hit (z : Fin n) (sub : fan z u⊆X) (eq : b a=d z) : (z,a)∈R := by
    by_contra no
    exact ok.2.2 (z,a) (mem_sdiff.mpr ⟨sub (fanMem.mpr ⟨rfl,ha⟩),no⟩) eq.symm
  by_cases h : b a=d v
  · simpa only [dst,ite_eq_left h] using hit v f h
  · simpa only [dst,ite_eq_right h] using hit w g ((hv a ha).resolve_left h)

theorem fanFromFav {n m q D : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q}
    {fav z : Fin q} {v : Fin n} (pc : proper block c) (vc : c v=fav) (notFav : z≠fav) :
    fan v z⊆crossing (copies (common block c) fav D 0) D fav block c := by
  refine fullBundle pc (copiesReach _ fav D 0 (Nat.zero_le _)) v z (fun e => notFav (e.symm.trans vc)) (.inr ?_)
  rw [vc]
  exact priorityFav notFav.symm

theorem splitFavValue {n m q D : ℕ} {block : Fin n → Fin m} {c d : Fin n → Fin q}
    {fav z : Fin q} (pc : proper block c)
    {H : Finset (Fresh (copies (common block c) fav D 0)×Fresh (copies (common block c) fav D 0))}
    {R : Finset (Fin n×Fresh (copies (common block c) fav D 0))}
    (rl : R.card<D) {b : Fresh (copies (common block c) fav D 0) → Fin q}
    (ok : extension block H (crossing (copies (common block c) fav D 0) D fav block c\R) d b)
    (shape : ∀ f,b f=freshLabel f ∨ (b f=fav ∧ freshLabel f=z)) :
    ∀ v,c v=fav→d v=fav ∨ d v=z := by
  intro v vc
  by_contra no
  push Not at no
  have fan := fanFromFav (D := D) pc vc no.1
  have assign f (h : freshLabel f=d v) : b f=d v := by
    rcases shape f with h'|h'
    · exact h'.trans h
    · exact (no.2 (h.symm.trans h'.2)).elim
  have count := singleFanErased ok fan assign
  have cap : copies (common block c) fav D 0 (d v)=D := by simp [copiesOther no.1]
  omega

theorem splitFixed {n m q D : ℕ} {block : Fin n → Fin m} {c d : Fin n → Fin q}
    {fav z : Fin q} (zF : z≠fav) (pc : proper block c) (favC : fav∈common block c)
    {H : Finset (Fresh (copies (common block c) fav D 0)×Fresh (copies (common block c) fav D 0))}
    {R : Finset (Fin n×Fresh (copies (common block c) fav D 0))}
    (rl : R.card<D) {b : Fresh (copies (common block c) fav D 0) → Fin q}
    (ok : extension block H (crossing (copies (common block c) fav D 0) D fav block c\R) d b)
    (shape : ∀ f,b f=freshLabel f ∨ (b f=fav ∧ freshLabel f=z))
    (fix : ∀ v,c v=fav → d v=fav) : ∀ v,d v=c v := by
  let W := copies (common block c) fav D 0
  have counts := copiesReach (common block c) fav D 0 (Nat.zero_le _)
  have forbid (v : Fin n) (ne : c v≠d v) (full : d v∉palette block c (block v) ∨
      priority fav (c v)<priority fav (d v)) : False := by
    obtain ⟨u,ub,uc⟩ := paletteMem.mp (commonMem.mp favC (block v))
    have uFix := fix u uc
    have vf : d v≠fav := by
      intro e
      have vu := ok.1 v u ub.symm (e.trans uFix.symm)
      exact ne (by rw [vu]; exact uc.trans uFix.symm)
    have Wd : W (d v)=D := by dsimp [W]; simp [copiesOther vf]
    have fanV := fullBundle pc counts v (d v) ne full
    by_cases split : d v=z
    · have fanU := fanFromFav (D := D) pc uc zF
      have c₀ : ∀ f : Fresh W,freshLabel f=d v → b f=d v ∨ b f=d u := by
        intro f h
        rcases shape f with h'|h'
        · exact .inl (h'.trans h)
        · exact .inr (h'.1.trans uFix.symm)
      have r := twoFansErased ok fanV (split.symm ▸ fanU) c₀
      change W (d v)≤R.card at r
      rw [Wd] at r
      exact (Nat.not_lt_of_ge r) rl
    · have ass f (h : freshLabel f=d v) : b f=d v := by
        rcases shape f with s|s
        · exact s.trans h
        · exact (split (h.symm.trans s.2)).elim
      have r := singleFanErased ok fanV ass
      change W (d v)≤R.card at r
      rw [Wd] at r
      exact (Nat.not_lt_of_ge r) rl
  have pal v : d v∈palette block c (block v) := by
    by_contra no
    exact forbid v (fun e => no (e ▸ ownPalette block c v)) (.inl no)
  by_contra no
  obtain ⟨v,w,bw,vc,wm,rank⟩ := movedUp ok.1 fav pal no
  have lt : priority fav (c v)<priority fav (d v) := vc.symm ▸ rank
  exact forbid v (fun eq => (lt_irrefl _) (eq ▸ lt)) (.inr lt)

theorem splitAlign {n m q D : ℕ} {block : Fin n → Fin m} {c d : Fin n → Fin q}
    {fav z : Fin q} (zF : z≠fav) (pc : proper block c) (favC : fav∈common block c) (hm : 0<m)
    {H : Finset (Fresh (copies (common block c) fav D 0)×Fresh (copies (common block c) fav D 0))}
    {R : Finset (Fin n×Fresh (copies (common block c) fav D 0))}
    (rl : R.card<D) {b : Fresh (copies (common block c) fav D 0) → Fin q}
    (ok : extension block H (crossing (copies (common block c) fav D 0) D fav block c\R) d b)
    (shape : ∀ f,b f=freshLabel f ∨ (b f=fav ∧ freshLabel f=z)) :
    orbit c d := by
  have val := splitFavValue pc rl ok shape
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨v,vb,vc⟩ := paletteMem.mp (commonMem.mp favC i)
  let j := d v
  have js : j=fav ∨ j=z := val v vc
  have ds : d v=fav ∨ d v=z := js
  have same (u : Fin n) (uc : c u=fav) : d u=j := by
    by_contra ne
    have us := val u uc
    have alt : ∀ f : Fresh (copies (common block c) fav D 0),freshLabel f=z → b f=d u ∨ b f=d v := by
      intro f l
      have h : b f=z ∨ b f=fav := (shape f).elim (fun e => .inl (e.trans l)) (fun e => .inr e.1)
      change d u≠d v at ne
      rcases us with a|a <;> rcases ds with c|c
      · exact (ne (a.trans c.symm)).elim
      · rw [a,c]; exact h.symm
      · rw [a,c]; exact h
      · exact (ne (a.trans c.symm)).elim
    have r := twoFansErased ok (fanFromFav pc uc zF) (fanFromFav pc vc zF) alt
    rw [copiesOther zF] at r
    simp at r
    exact (Nat.not_lt_of_ge r) rl
  rcases js with jf|jz
  · have eq := splitFixed zF pc favC rl ok shape (fun u uc => (same u uc).trans jf)
    exact ⟨Equiv.refl _,eq⟩
  · let swap := Equiv.swap fav z
    have fc : copies (common block c) fav D 0 fav=0 := by simp [copies,favC]
    have xb (f : Fresh (copies (common block c) fav D 0)) : freshLabel f≠fav := by
      intro e
      have lt := f.2.isLt
      change freshLabel f=fav at e
      change f.2.val<copies (common block c) fav D 0 (freshLabel f) at lt
      rw [e,fc] at lt
      omega
    have newShape f : (swap ∘ b) f=freshLabel f ∨
        ((swap ∘ b) f=fav ∧ freshLabel f=z) := by
      rcases shape f with h|h
      · by_cases s : freshLabel f=z
        · exact .inr ⟨by change swap (b f)=fav; rw [h,s]; exact Equiv.swap_apply_right _ _,s⟩
        · exact .inl (by change swap (b f)=freshLabel f; rw [h]; exact Equiv.swap_apply_of_ne_of_ne (xb f) s)
      · exact .inl (by change swap (b f)=freshLabel f; rw [h.1,h.2]; exact Equiv.swap_apply_left _ _)
    have newFix (u : Fin n) (uc : c u=fav) : (swap ∘ d) u=fav := by
      change swap (d u)=fav
      rw [same u uc,jz]
      exact Equiv.swap_apply_right _ _
    have new := splitFixed zF pc favC rl (permuteExtension ok swap) newShape newFix
    exact ⟨swap.symm,fun u => (swap.symm_apply_apply (d u)).symm.trans (congrArg swap.symm (new u))⟩

theorem constructedStable {n m q D t : ℕ} {block : Fin n → Fin m} {c : Fin n → Fin q} {fav : Fin q}
    (pc : proper block c) (ht : t≤D/2) (hm : 0<m) (hd : 0<D)
    (rank : Fresh (copies (common block c) fav D t) ≃ Fin (Fintype.card (Fresh (copies (common block c) fav D t)))) :
    erasureStable D block c (innerGraph freshLabel rank) (crossing (copies (common block c) fav D t) D fav block c) := by
  classical
  let W := copies (common block c) fav D t
  let H := innerGraph (freshLabel (W := W)) rank
  let X := crossing W D fav block c
  intro R rSub rlt d
  change (∃ b : Fresh W→Fin q,extension block H (X\R) d b) ↔ orbit c d
  constructor
  · rintro ⟨b,good⟩
    have sep : ∀ x y,b x=b y → freshLabel x=freshLabel y := labInj good.2.1
    obtain ⟨s,hs⟩ := labelNormalize W b sep
    let b' : Fresh W→Fin q := s.symm ∘ b
    let d' : Fin n→Fin q := s.symm ∘ d
    have bgood : extension block H (X\R) d' b' := permuteExtension good s.symm
    have back : orbit c d' → orbit c d := by
      rintro ⟨r,rr⟩
      refine ⟨r.trans s,fun v => ?_⟩
      have e : s.symm (d v)=r (c v) := rr v
      exact (s.apply_symm_apply _).symm.trans (congrArg s e)
    by_cases norm : ∀ f,b' f=freshLabel f
    · have eq : b'=freshLabel := funext norm
      rw [eq] at bgood
      exact back ⟨Equiv.refl _,normalFixed pc ht rlt bgood⟩
    · push Not at norm
      obtain ⟨f₀,diff⟩ := norm
      have zero : W (b' f₀)=0 := (hs f₀).resolve_left diff
      obtain ⟨ef,favC,t₀⟩ := copiesZero hd ht zero
      let z := freshLabel f₀
      have zF : z≠fav := fun e => diff (ef.trans e.symm)
      have shape (f : Fresh W) : b' f=freshLabel f ∨ (b' f=fav ∧ freshLabel f=z) := by
        rcases hs f with e|e
        · exact .inl e
        · have g := (copiesZero hd ht e).1
          exact .inr ⟨g,sep _ _ (s.symm.injective (g.trans ef.symm))⟩
      subst t
      exact back (splitAlign zF pc favC hm rlt bgood shape)
  · rintro ⟨s,hs⟩
    have base : extension block H (X\R) c freshLabel := by
      exact ⟨pc,innerClean _ _,fun f h => crossingSound f (mem_sdiff.mp h).1⟩
    refine ⟨s ∘ freshLabel,?_⟩
    have e : d=s ∘ c := funext hs
    rw [e]
    exact permuteExtension base s

structure BudgetWitness {α : Type} [Fintype α] [DecidableEq α] {n m q : ℕ}
    (block : Fin n→Fin m) (c : Fin n→Fin q) (D : ℕ) (price : Fin q→ℕ) (h b : ℕ) where
  H : Finset (α×α)
  X : Finset (Fin n×α)
  a : α→Fin q
  budget : X.card≤b
  base : extension block H X c a
  stable : erasureStable D block c H X
  cost : (∑ v : α,price (a v))≤h

theorem freshWeight {q : ℕ} (W : Fin q→ℕ) (price : Fin q→ℕ) :
    (∑ f : Fresh W, price (freshLabel f))=∑ a : Fin q,W a*price a := by
  rw [Fintype.sum_sigma]
  simp [freshLabel]

def graphMap {α β : Type} (e : α≃β) : α×α ↪ β×β := (e.prodCongr e).toEmbedding
def crossMap {α β : Type} {n : ℕ} (e : α≃β) : Fin n×α ↪ Fin n×β :=
  ((Equiv.refl (Fin n)).prodCongr e).toEmbedding

theorem crossMapUndo {α β : Type} {n : ℕ} (e : α≃β) (v : Fin n×α) :
    crossMap e.symm (crossMap e v)=v :=
  Prod.ext rfl (e.symm_apply_apply _)

theorem transportWitness {α : Type} [Fintype α] [DecidableEq α] {n m q D h b : ℕ}
    {block : Fin n→Fin m} {c : Fin n→Fin q} {price : Fin q→ℕ}
    (A : BudgetWitness (α := α) block c D price h b) (e : α ≃ Fin (Fintype.card α))
    (orient : ∀ z∈A.H,e z.1<e z.2) :
    ∃ B : BudgetWitness (α := Fin (Fintype.card α)) block c D price h b, ∀ z∈B.H,z.1<z.2 := by
  classical
  let H := A.H.map (graphMap e)
  let X := A.X.map (crossMap e)
  let a := A.a ∘ e.symm
  have ho : ∀ z∈H,z.1<z.2 := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    exact orient w hw
  have hbase : extension block H X c a := by
    refine ⟨A.base.1,?_,?_⟩
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
      simpa [a,graphMap] using A.base.2.1 w hw
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
      simpa [a,crossMap] using A.base.2.2 w hw
  refine ⟨⟨H,X,a,by simpa [X] using A.budget,hbase,?_,?_⟩,ho⟩
  · intro R rs rl d
    constructor
    · rintro ⟨f,fe⟩
      let R' := R.map (crossMap e.symm)
      have Rs : R'⊆A.X := by
        intro v hv
        obtain ⟨z,zr,rfl⟩ := mem_map.mp hv
        obtain ⟨k,km,eq⟩ := mem_map.mp (rs zr)
        have he : crossMap e.symm z=k := by rw [←eq,crossMapUndo]
        exact he.symm ▸ km
      have Rl : R'.card<D := by simpa [R'] using rl
      apply (A.stable R' Rs Rl d).mp
      refine ⟨f ∘ e,fe.1,?_,?_⟩
      · intro w hw
        exact fe.2.1 (graphMap e w) (mem_map_of_mem _ hw)
      · intro w hw
        have wx := mem_map_of_mem (crossMap e) (mem_sdiff.mp hw).1
        have wr : crossMap e w∉R := by
          intro wr
          apply (mem_sdiff.mp hw).2
          exact mem_map.mpr ⟨crossMap e w,wr,crossMapUndo e w⟩
        exact fe.2.2 (crossMap e w) (mem_sdiff.mpr ⟨wx,wr⟩)
    · rintro ⟨s,hs⟩
      have base : extension block H (X\R) c a :=
        ⟨hbase.1,hbase.2.1,fun v hv => hbase.2.2 v (mem_sdiff.mp hv).1⟩
      refine ⟨s ∘ a,?_⟩
      rw [show d=s ∘ c from funext hs]
      exact permuteExtension base s
  · have sum := Fintype.sum_equiv e (fun v => price (A.a v)) (fun v => price (a v)) (by simp [a])
    exact sum.symm ▸ A.cost

def condition {n m q : ℕ} (D : ℕ) (block : Fin n→Fin m) (c : Fin n→Fin q)
    (price : Fin q→ℕ) (h b : ℕ) :=
  ∃ (t : ℕ) (H : Finset (Fin t×Fin t)) (X : Finset (Fin n×Fin t)) (a : Fin t→Fin q),
    X.card≤b ∧ extension block H X c a ∧
      ((∀ z∈H,z.1<z.2) ∧ erasureStable D block c H X) ∧
      (∑ v : Fin t,price (a v))≤h

theorem complete {n m q D : ℕ} (hq : 2≤q) (hm : 0<m) (hd : 0<D)
    (block : Fin n→Fin m) (c : Fin n→Fin q) (pc : proper block c)
    (pl : ∀ i,(palette block c i).Nonempty) (wide : ∀ i,q≤(outsideBlock block c i).card+1)
    (price : Fin q→ℕ) (h b : ℕ) :
    condition D block c price h b ↔ fee (common block c) D price≤h ∧ D*(tags block c).card≤b := by
  classical
  constructor
  · rintro ⟨t,H,X,a,bgt,ok,⟨_,stable⟩,cost⟩
    obtain ⟨out,inn⟩ := freshNecessary hm ok stable wide pl
    have f := feeLower (common block c) D price (fun z => (freshSet a z).card) out inn
    rw [←freshCost a price] at f
    exact ⟨f.trans cost,(linksNecessary ok stable wide).trans bgt⟩
  · rintro ⟨hb,bb⟩
    obtain ⟨fav,t,ht,eq⟩ := optimalCopies hq (common block c) D price
    let W := copies (common block c) fav D t
    let e := Fintype.equivFin (Fresh W)
    let H := innerGraph (freshLabel (W := W)) e
    let X := crossing W D fav block c
    let A : BudgetWitness (α := Fresh W) block c D price h b :=
      ⟨H,X,freshLabel,(crossingCard (copiesReach _ fav D t ht) (copiesCap _ fav D t ht)).trans bb,
        ⟨pc,innerClean _ _,crossingSound⟩,constructedStable pc ht hm hd e,
        by rw [freshWeight,eq]; exact hb⟩
    have or : ∀ z∈A.H,e z.1<e z.2 := fun z hz => (mem_filter.mp hz).2.1
    obtain ⟨B,orient⟩ := transportWitness A e or
    exact ⟨_,B.H,B.X,B.a,B.budget,B.base,⟨orient,B.stable⟩,B.cost⟩

end PEqualNP.Outside.L_lib_3101_aux

open PEqualNP.Outside.L_lib_3101_aux

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem PEqualNP.Outside.L_lib_3101 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ q n m D : Nat, 2 ≤ q → 0 < m → 0 < D →
  let Q := Fin q
  let V := Fin n
  let J := Fin m
  ∀ (block : V → J) (c : V → Q),
    let U := (Finset.univ : Finset V)
    let K := (Finset.univ : Finset Q)
    let palette := fun (i : J) => (U.filter (fun v => block v = i)).image c
    let common := K.filter (fun a => ∀ i : J, a ∈ palette i)
    let proper := fun (d : V → Q) => ∀ v w : V, block v = block w → d v = d w → v = w
    let ext := fun (t : Nat) (H : Finset (Fin t × Fin t)) (X : Finset (V × Fin t))
      (d : V → Q) (a : Fin t → Q) =>
      proper d ∧ (∀ e ∈ H, a e.1 ≠ a e.2) ∧ ∀ e ∈ X, d e.1 ≠ a e.2
    let robust := fun (t : Nat) (H : Finset (Fin t × Fin t)) (X : Finset (V × Fin t)) =>
      (∀ e ∈ H, e.1 < e.2) ∧ ∀ R : Finset (V × Fin t), R ⊆ X → R.card < D →
        ∀ d : V → Q, ((∃ a : Fin t → Q, ext t H (X \ R) d a) ↔
          ∃ s : Equiv.Perm Q, ∀ v : V, d v = s (c v))
    let links := D * (Finset.univ : Finset J).sum (fun i =>
      (palette i).card * (q - (palette i).card) + Nat.choose (palette i).card 2)
    proper c → (∀ i : J, (palette i).Nonempty) →
    (∀ i : J, q ≤ ((U.filter (fun v => block v ≠ i)).image c).card + 1) →
    ∀ (price : Q → Nat) (h b : Nat),
      let W := common.sum price
      let M := common.sup price
      let outside := (K \ common).sum price
      let half := D / 2
      let fee := D * outside + min (D * (W - M)) (half * M + (D-half) * (W-M))
      ((∃ (t : Nat) (H : Finset (Fin t × Fin t)) (X : Finset (V × Fin t)) (a : Fin t → Q),
        X.card ≤ b ∧ ext t H X c a ∧ robust t H X ∧
        (Finset.univ : Finset (Fin t)).sum (fun v => price (a v)) ≤ h) ↔
        fee ≤ h ∧ links ≤ b) := by
  intro q n m D hq hm hd Q V J block c U K P C pr xext rbst links pc np enough price h b W M outside half bill
  dsimp only [Q,V,J] at *
  have eqP (i : J) : P i=palette block c i := by
    apply Finset.ext
    intro a
    dsimp only [P,U,palette,blockSet]
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have eqC : C=common block c := by
    apply Finset.ext
    intro a
    dsimp only [C,K]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,eqP]
    exact commonMem.symm
  have wider (i : J) : q≤(outsideBlock block c i).card+1 := by
    have eq : ((U.filter (fun v => block v≠i)).image c)=outsideBlock block c i := by
      apply Finset.ext
      intro a
      dsimp only [U,outsideBlock]
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    rw [←eq]
    convert enough i using 1 <;> congr! <;> apply Subsingleton.elim
  have eqBill : bill=fee (common block c) D price := by
    dsimp only [bill,W,M,outside,half,K,fee,smallFee]
    rw [eqC]
    congr! <;> apply Subsingleton.elim
  have eqLinks : links=D*(tags block c).card := by
    dsimp only [links]
    rw [tagsCard]
    simp only [eqP]
    congr! <;> apply Subsingleton.elim
  have done := complete hq hm hd block c pc (fun i => (eqP i) ▸ np i) wider price h b
  rw [←eqBill,←eqLinks] at done
  unfold condition erasureStable extension proper orbit at done
  dsimp only [xext,rbst,pr]
  convert done using 1 <;> congr! <;> apply Subsingleton.elim
