import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3163.Tile

abbrev Grid (m : ℕ) := Fin m × Fin m

def adjacentIndex {m : ℕ} (a b : Fin m) :=
  a.val+1 = b.val ∨ b.val+1 = a.val

def adj {m : ℕ} (v w : Grid m) :=
  (v.1 = w.1 ∧ adjacentIndex v.2 w.2) ∨ (v.2 = w.2 ∧ adjacentIndex v.1 w.1)

theorem adjSwap {m : ℕ} (v w : Grid m) : adj v.swap w.swap ↔ adj v w := by
  exact or_comm

def intervalIndex {m s : ℕ} (a : Fin (m/s)) (t : Fin s) : Fin m :=
  ⟨a.val*s+t.val, by
    calc
      a.val*s+t.val < (a.val+1)*s := by rw [Nat.add_mul,one_mul]; exact Nat.add_lt_add_left t.isLt _
      _ ≤ (m/s)*s := Nat.mul_le_mul_right _ a.isLt
      _ ≤ m := Nat.div_mul_le_self _ _⟩

def span {m s : ℕ} (a : Fin (m/s)) : Finset (Fin m) :=
  Finset.univ.image (intervalIndex a)

theorem intervalInject {m s : ℕ} (a : Fin (m/s)) : Function.Injective (intervalIndex a) := by
  intro i j eq
  apply Fin.ext
  have val := congrArg Fin.val eq
  change a.val*s+i.val = a.val*s+j.val at val
  omega

theorem spanCard {m s : ℕ} (a : Fin (m/s)) : (span a).card = s := by
  rw [span,Finset.card_image_of_injective _ (intervalInject a),Finset.card_univ,Fintype.card_fin]

theorem spanMem {m s : ℕ} {a : Fin (m/s)} {i : Fin m} :
    i ∈ span a ↔ a.val*s ≤ i.val ∧ i.val < (a.val+1)*s := by
  rw [show (a.val+1)*s = a.val*s+s by rw [Nat.add_mul,one_mul]]
  constructor
  · intro hi
    obtain ⟨t,_,e⟩ := Finset.mem_image.mp hi
    have v := congrArg Fin.val e
    change a.val*s+t.val = i.val at v
    have := t.isLt
    omega
  · rintro ⟨lo,hi⟩
    let t : Fin s := ⟨i.val-a.val*s,by omega⟩
    refine Finset.mem_image.mpr ⟨t,Finset.mem_univ _,Fin.ext ?_⟩
    change a.val*s+(i.val-a.val*s) = i.val
    omega

theorem convexSpan {m s : ℕ} (a : Fin (m/s)) {i j k : Fin m}
    (hi : i ∈ span a) (hj : j ∈ span a) (ij : i ≤ k) (jk : k ≤ j) :
    k ∈ span a := by
  change i.val ≤ k.val at ij
  change k.val ≤ j.val at jk
  exact spanMem.mpr ⟨(spanMem.mp hi).1.trans ij,jk.trans_lt (spanMem.mp hj).2⟩

theorem spanDisjoint {m s : ℕ} {a b : Fin (m/s)} (ne : a ≠ b) :
    Disjoint (span a) (span b) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨loA,hiA⟩ := spanMem.mp hi
  obtain ⟨loB,hiB⟩ := spanMem.mp hj
  rcases lt_or_gt_of_ne ne with ab | ba
  · exact (not_le_of_gt hiA) ((Nat.mul_le_mul_right s ab).trans loB)
  · exact (not_le_of_gt hiB) ((Nat.mul_le_mul_right s ba).trans loA)

def badInTile {m s : ℕ} (D : Finset (Grid m)) (a : Grid (m/s)) :=
  D ∩ ((span a.1) ×ˢ (span a.2))

theorem badDisjoint {m s : ℕ} (D : Finset (Grid m)) {a b : Grid (m/s)} (ne : a ≠ b) :
    Disjoint (badInTile D a) (badInTile D b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,q⟩ := Finset.mem_product.mp (Finset.mem_inter.mp hx).2
  obtain ⟨p',q'⟩ := Finset.mem_product.mp (Finset.mem_inter.mp hy).2
  have e1 : a.1 = b.1 := by
    by_contra h
    exact Finset.disjoint_left.mp (spanDisjoint h) p p'
  have e2 : a.2 = b.2 := by
    by_contra h
    exact Finset.disjoint_left.mp (spanDisjoint h) q q'
  exact ne (Prod.ext e1 e2)

theorem tileSparse {m s q : ℕ} (D : Finset (Grid m)) (small : D.card < (s-q+1)*(m/s)^2) :
    ∃ a : Grid (m/s), (badInTile D a).card < s-q+1 := by
  classical
  by_contra no
  let tiles : Finset (Grid (m/s)) := Finset.univ
  have pair : (tiles : Set (Grid (m/s))).PairwiseDisjoint (badInTile D) :=
    fun _ _ _ _ ne => badDisjoint D ne
  have coverage : tiles.biUnion (badInTile D) ⊆ D := by
    intro x hx
    obtain ⟨a,ma,mx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp mx).1
  have card : (tiles.biUnion (badInTile D)).card = ∑ a ∈ tiles, (badInTile D a).card :=
    Finset.card_biUnion pair
  have lower : (∑ _ ∈ tiles, (s-q+1)) ≤ ∑ a ∈ tiles, (badInTile D a).card :=
    Finset.sum_le_sum (fun a _ => le_of_not_gt (fun ha => no ⟨a,ha⟩))
  have size : tiles.card = (m/s)^2 := by simp [tiles,Fintype.card_prod,Fintype.card_fin,pow_two]
  rw [Finset.sum_const_nat (fun _ _ => rfl), size, Nat.mul_comm] at lower
  exact (not_le_of_gt small) (lower.trans (card.symm ▸ Finset.card_le_card coverage))

theorem chooseClean {α β : Type*} [DecidableEq α] (Q : Finset α) (B : Finset β)
    (f : β → α) (n s : ℕ) (qc : Q.card = s) (ns : n ≤ s)
    (few : B.card < s-n+1) (room : B.image f ⊆ Q) :
    ∃ R : Finset α, R.card = n ∧ R ⊆ Q ∧ Disjoint R (B.image f) := by
  classical
  have im := Finset.card_image_le (s:=B) (f:=f)
  have size : n ≤ (Q \ B.image f).card := by
    rw [Finset.card_sdiff_of_subset room,qc]
    omega
  obtain ⟨R,sub,sz⟩ := Finset.exists_subset_card_eq size
  refine ⟨R,sz,sub.trans Finset.sdiff_subset,Finset.disjoint_left.mpr ?_⟩
  intro i iR iB
  exact (Finset.mem_sdiff.mp (sub iR)).2 iB

theorem tileClean {m s q : ℕ} (D : Finset (Grid m)) (qs : q ≤ s) (small : D.card < (s-q+1)*(m/s)^2) :
    ∃ a : Grid (m/s), ∃ rows cols : Finset (Fin m), rows.card=q ∧ cols.card=q ∧
      rows ⊆ span a.1 ∧ cols ⊆ span a.2 ∧
      (∀ i ∈ rows, ∀ j ∈ span a.2, (i,j) ∉ D) ∧
      ∀ j ∈ cols, ∀ i ∈ span a.1, (i,j) ∉ D := by
  obtain ⟨a,few⟩ := tileSparse D small
  let B := badInTile D a
  have proj1 : B.image Prod.fst ⊆ span a.1 := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_product.mp (Finset.mem_inter.mp hp).2).1
  have proj2 : B.image Prod.snd ⊆ span a.2 := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_product.mp (Finset.mem_inter.mp hp).2).2
  obtain ⟨R,rc,rs,rd⟩ := chooseClean (span a.1) B Prod.fst q s (spanCard a.1) qs few proj1
  obtain ⟨C,cc,cs,cd⟩ := chooseClean (span a.2) B Prod.snd q s (spanCard a.2) qs few proj2
  refine ⟨a,R,C,rc,cc,rs,cs,?_,?_⟩
  · intro i ri j js ij
    have b : (i,j) ∈ B := Finset.mem_inter.mpr ⟨ij,Finset.mem_product.mpr ⟨rs ri,js⟩⟩
    exact Finset.disjoint_left.mp rd ri (Finset.mem_image_of_mem _ b)
  · intro j cj i is ij
    have b : (i,j) ∈ B := Finset.mem_inter.mpr ⟨ij,Finset.mem_product.mpr ⟨is,cs cj⟩⟩
    exact Finset.disjoint_left.mp cd cj (Finset.mem_image_of_mem _ b)

theorem lineEdge {m : ℕ} (L : Finset (Fin m)) (v : Fin m → Prop)
    (convex : ∀ a b c, a ∈ L → b ∈ L → a ≤ c → c ≤ b → c ∈ L)
    {i j : Fin m} (il : i ∈ L) (jl : j ∈ L) (yes : v i) (no : ¬v j) :
    ∃ a ∈ L, ∃ b ∈ L, v a ∧ ¬v b ∧ adjacentIndex a b := by
  classical
  by_contra absent
  have localEq (a b : Fin m) (ha : a ∈ L) (hb : b ∈ L) (step : a.val+1 = b.val) : v a ↔ v b := by
    constructor <;> intro on <;> by_contra off
    · exact absent ⟨a,ha,b,hb,on,off,Or.inl step⟩
    · exact absent ⟨b,hb,a,ha,on,off,Or.inr step⟩
  have globalEq (d : ℕ) (a b : Fin m) (ha : a ∈ L) (hb : b ∈ L) (step : b.val = a.val+d) : v a ↔ v b := by
    induction d generalizing a with
    | zero =>
      have e : b = a := Fin.ext (by omega)
      simp [e]
    | succ d ih =>
      let c : Fin m := ⟨a.val+1,by have := b.isLt; omega⟩
      have cl : c ∈ L := convex a b c ha hb (by change a.val ≤ a.val+1; omega)
        (by change a.val+1 ≤ b.val; omega)
      exact (localEq a c ha cl rfl).trans (ih c cl (by change b.val = (a.val+1)+d; omega))
  rcases le_total i.val j.val with le | le
  · exact no ((globalEq (j.val-i.val) i j il jl (by omega)).mp yes)
  · exact no ((globalEq (i.val-j.val) j i jl il (by omega)).mpr yes)

theorem largeParity {m : ℕ} (I : Finset (Fin m)) :
    ∃ J ⊆ I, I.card ≤ 2*J.card ∧ ∀ i ∈ J, ∀ j ∈ J, i.val % 2 = j.val % 2 := by
  let E := I.filter (fun i => i.val % 2 = 0)
  let O := I.filter (fun i => i.val % 2 ≠ 0)
  have split' : E.card + O.card = I.card := Finset.card_filter_add_card_filter_not
    (s:=I) (p:=fun i => i.val % 2 = 0)
  by_cases large : O.card ≤ E.card
  · refine ⟨E,Finset.filter_subset _ _,by omega,?_⟩
    intro i hi j hj
    exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  · refine ⟨O,Finset.filter_subset _ _,by omega,?_⟩
    intro i hi j hj
    have ni := (Finset.mem_filter.mp hi).2
    have nj := (Finset.mem_filter.mp hj).2
    omega

def hasMatching {m : ℕ} (D S : Finset (Grid m)) (q : ℕ) :=
  ∃ e : ℕ, q ≤ 6*e ∧ ∃ ends : Bool × Fin e → Grid m,
    Function.Injective ends ∧
    (∀ p, ends p ∉ D ∧ (ends p ∈ S ↔ p.1 = true)) ∧
    ∀ p t, adj (ends p) (ends t) ↔ p.2 = t.2 ∧ p.1 ≠ t.1

theorem rowMatching {m q : ℕ} (D S : Finset (Grid m)) (I : Finset (Fin m))
    (large : q ≤ 3*I.card)
    (each : ∀ i ∈ I, ∃ a b : Fin m,
      (i,a) ∉ D ∧ (i,b) ∉ D ∧ (i,a) ∈ S ∧ (i,b) ∉ S ∧ adjacentIndex a b) :
    hasMatching D S q := by
  classical
  obtain ⟨J,sub,sz,par⟩ := largeParity I
  let ix := J.equivFin.symm
  let R (j : Fin J.card) : Fin m := (ix j).val
  have inj : Function.Injective R := fun _ _ e => ix.injective (Subtype.ext e)
  have ri (j : Fin J.card) : R j ∈ I := sub (ix j).property
  choose A B aD bD aS bS ab using fun j => each (R j) (ri j)
  let pair (p : Bool × Fin J.card) : Grid m := (R p.2,if p.1 then A p.2 else B p.2)
  have signs (p : Bool × Fin J.card) : pair p ∉ D ∧ (pair p ∈ S ↔ p.1 = true) := by
    obtain ⟨b,j⟩ := p
    cases b
    · simp [pair,bD,bS]
    · simp [pair,aD,aS]
  refine ⟨J.card,by omega,pair,?_,signs,?_⟩
  · intro p t eq
    have one : p.2 = t.2 := inj (congrArg Prod.fst eq)
    have two : p.1 = t.1 := by
      have eq' : p.1 = true ↔ t.1 = true := (signs p).2.symm.trans (eq ▸ (signs t).2)
      exact Bool.eq_iff_iff.mpr eq'
    exact Prod.ext two one
  · intro p t
    constructor
    · intro near
      have same : p.2 = t.2 := by
        rcases near with h | h
        · exact inj h.1
        · obtain ⟨_,h⟩ := h
          have e := par (R p.2) (ix p.2).property (R t.2) (ix t.2).property
          change adjacentIndex (R p.2) (R t.2) at h
          unfold adjacentIndex at h
          omega
      refine ⟨same,?_⟩
      intro sameBool
      have eq := Prod.ext sameBool same
      subst t
      rcases near with ⟨_,h⟩ | ⟨_,h⟩ <;> unfold adjacentIndex at h <;> omega
    · rintro ⟨same,ne⟩
      obtain ⟨bp,i⟩ := p
      obtain ⟨bt,j⟩ := t
      change i = j at same
      subst j
      left
      refine ⟨rfl,?_⟩
      have ok := ab i
      cases bp <;> cases bt <;> simp [pair,adjacentIndex] at ok ne ⊢
      · exact ok.symm
      · exact ok

theorem transposeMatching {m q : ℕ} {D S : Finset (Grid m)}
    (hh : hasMatching (D.image Prod.swap) (S.image Prod.swap) q) :
    hasMatching D S q := by
  obtain ⟨e,he,b,inj,rs,adjacent⟩ := hh
  have inImage (W : Finset (Grid m)) (v : Grid m) : v ∈ W.image Prod.swap ↔ v.swap ∈ W := by
    constructor
    · intro hv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      simpa using ha
    · intro hv
      exact Finset.mem_image.mpr ⟨v.swap,hv,Prod.swap_swap v⟩
  refine ⟨e,he,fun p => (b p).swap,?_,?_,?_⟩
  · intro p t eq
    exact inj (by simpa using congrArg Prod.swap eq)
  · intro p
    have eq := rs p
    rwa [inImage D,inImage S] at eq
  · intro p t
    exact (adjSwap (b p) (b t)).trans (adjacent p t)

section Marks
variable {m : ℕ} (R C : Finset (Fin m)) (S : Finset (Grid m))

def onRow (i : Fin m) := C.filter (fun j => (i,j) ∈ S)

def mixed : Finset (Fin m) :=
  R.filter (fun i => (∃ j ∈ C, (i,j) ∈ S) ∧ (∃ j ∈ C, (i,j) ∉ S))

theorem rowCount :
    ((R ×ˢ C) ∩ S).card = ∑ i ∈ R, (onRow C S i).card := by
  let F (i : Fin m) := ({i} : Finset (Fin m)) ×ˢ onRow C S i
  have pair : (R : Set (Fin m)).PairwiseDisjoint F := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro x h h'
    exact ne ((Finset.mem_singleton.mp (Finset.mem_product.mp h).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp h').1))
  have dom : R.biUnion F = (R ×ˢ C) ∩ S := by
    apply Finset.ext
    rintro ⟨i,j⟩
    simp only [F,onRow,Finset.mem_biUnion,Finset.mem_product,
      Finset.mem_singleton,Finset.mem_filter,Finset.mem_inter]
    constructor
    · rintro ⟨p,hp,e,hj,hs⟩
      exact ⟨⟨e.symm ▸ hp,hj⟩,e.symm ▸ hs⟩
    · rintro ⟨⟨ir,jc⟩,ij⟩
      exact ⟨i,ir,rfl,jc,ij⟩
  rw [← dom,Finset.card_biUnion pair]
  simp [F]

theorem fullRow (q : ℕ) (qc : C.card=q) (few : 3*(mixed R C S).card < q)
    (many : q^2 ≤ 3*((R ×ˢ C) ∩ S).card) :
    ∃ i ∈ R, ∀ j ∈ C, (i,j) ∈ S := by
  classical
  by_contra no
  have onZero (i : Fin m) (ir : i ∈ R) (off : i ∉ mixed R C S) :
      (onRow C S i).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro ⟨j,jm⟩
    obtain ⟨jc,js⟩ := Finset.mem_filter.mp jm
    have ne : ∃ t ∈ C, (i,t) ∉ S := by
      by_contra no'
      exact no ⟨i,ir,fun t tc => by by_contra ts; exact no' ⟨t,tc,ts⟩⟩
    exact off (Finset.mem_filter.mpr ⟨ir,⟨j,jc,js⟩,ne⟩)
  have same : (∑ i ∈ mixed R C S, (onRow C S i).card) =
      ∑ i ∈ R, (onRow C S i).card := Finset.sum_subset (Finset.filter_subset _ _) onZero
  have ub : ((R ×ˢ C) ∩ S).card ≤ (mixed R C S).card * q := by
    rw [rowCount,← same]
    calc
      _ ≤ ∑ _ ∈ mixed R C S, q := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.card_filter_le _ _).trans_eq qc
      _ = _ := Finset.sum_const_nat (fun _ _ => rfl)
  have hlt : 3*(mixed R C S).card*q < q*q := Nat.mul_lt_mul_of_pos_right few (by omega)
  have hu : 3*((R ×ˢ C) ∩ S).card ≤ 3*(mixed R C S).card*q := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ub
  rw [pow_two] at many
  omega

theorem mixedCompl : mixed R C Sᶜ = mixed R C S := by
  apply Finset.ext
  intro i
  simp only [mixed,Finset.mem_filter,Finset.mem_compl,not_not, and_comm]

theorem markSplit (q : ℕ) (rc : R.card=q) (cc : C.card=q) :
    ((R ×ˢ C) ∩ S).card + ((R ×ˢ C) ∩ Sᶜ).card = q^2 := by
  have fi (P : Finset (Grid m)) : (R ×ˢ C).filter (fun a => a ∈ P) = (R ×ˢ C) ∩ P := by
    apply Finset.ext
    intro a
    exact Finset.mem_filter.trans Finset.mem_inter.symm
  have co : ((R ×ˢ C).filter (fun a => a ∉ S)) = (R ×ˢ C) ∩ Sᶜ := by
    apply Finset.ext
    intro a
    simp
  rw [← fi,← co,Finset.card_filter_add_card_filter_not,Finset.card_product,rc,cc,pow_two]

end Marks

theorem tileMatching {m s q : ℕ} (D S : Finset (Grid m)) (a : Grid (m/s))
    (R C : Finset (Fin m)) (rc : R.card=q) (cc : C.card=q)
    (rsub : R ⊆ span a.1) (csub : C ⊆ span a.2)
    (cleanR : ∀ i ∈ R, ∀ j ∈ span a.2, (i,j) ∉ D)
    (cleanC : ∀ j ∈ C, ∀ i ∈ span a.1, (i,j) ∉ D)
    (lower : q^2 ≤ 3*((R ×ˢ C) ∩ S).card)
    (upper : 3*((R ×ˢ C) ∩ S).card ≤ 2*q^2) :
    hasMatching D S q := by
  classical
  by_cases many : q ≤ 3*(mixed R C S).card
  · apply rowMatching D S (mixed R C S) many
    intro i im
    obtain ⟨ir,⟨j,jc,yes⟩,⟨k,kc,no⟩⟩ := Finset.mem_filter.mp im
    obtain ⟨b,hb,c,hc,bs,cs,edge⟩ := lineEdge (span a.2) (fun j => (i,j) ∈ S)
      (fun _ _ _ => convexSpan a.2) (csub jc) (csub kc) yes no
    exact ⟨b,c,cleanR i ir b hb,cleanR i ir c hc,bs,cs,edge⟩
  · have few : 3 * (mixed R C S).card < q := lt_of_not_ge many
    obtain ⟨i,ir,on⟩ := fullRow R C S q cc few lower
    have split' := markSplit R C S q rc cc
    have lower' : q^2 ≤ 3*((R ×ˢ C) ∩ Sᶜ).card := by omega
    have few' : 3 * (mixed R C Sᶜ).card < q := by rwa [mixedCompl]
    obtain ⟨k,kr,off⟩ := fullRow R C Sᶜ q cc few' lower'
    apply transposeMatching
    apply rowMatching (D.image Prod.swap) (S.image Prod.swap) C (by omega)
    intro j jc
    obtain ⟨b,hb,c,hc,bs,cs,edge⟩ := lineEdge (span a.1) (fun i => (i,j) ∈ S)
      (fun _ _ _ => convexSpan a.1) (rsub ir) (rsub kr) (on j jc) (Finset.mem_compl.mp (off j jc))
    have img (M : Finset (Grid m)) (t : Fin m) :
        (j,t) ∈ M.image Prod.swap ↔ (t,j) ∈ M := by
      constructor
      · intro w
        obtain ⟨p,hp,he⟩ := Finset.mem_image.mp w
        exact (show p = (t,j) from by simpa using congrArg Prod.swap he) ▸ hp
      · intro w
        exact Finset.mem_image.mpr ⟨(t,j),w,rfl⟩
    exact ⟨b,c,fun w => cleanC j jc b hb ((img D b).mp w),fun w => cleanC j jc c hc ((img D c).mp w),
      (img S b).mpr bs,fun w => cs ((img S c).mp w),edge⟩

theorem fixedSites {m s q : ℕ} (qs : q ≤ s) (D : Finset (Grid m))
    (small : D.card < (s-q+1)*(m/s)^2) :
    ∃ rows cols : Finset (Fin m), rows.card=q ∧ cols.card=q ∧ Disjoint (rows ×ˢ cols) D ∧
      ∀ S : Finset (Grid m), q^2 ≤ 3*((rows ×ˢ cols) ∩ S).card →
        3*((rows ×ˢ cols) ∩ S).card ≤ 2*q^2 → hasMatching D S q := by
  obtain ⟨a,R,C,rc,cc,rs,cs,cr,cl⟩ := tileClean D qs small
  refine ⟨R,C,rc,cc,Finset.disjoint_left.mpr ?_,fun S => tileMatching D S a R C rc cc rs cs cr cl⟩
  intro z hz hD
  obtain ⟨r,c⟩ := Finset.mem_product.mp hz
  exact cr z.1 r z.2 (cs c) hD

end PEqualNP.Outside.L_lib_3163.Tile



namespace PEqualNP.Outside.L_lib_3163
abbrev Grid (m : Nat) := Fin m × Fin m
def forward {m : Nat} (v t : Grid m) :=
  (v.1=t.1 ∧ v.2.val+1=t.2.val) ∨ (v.2=t.2 ∧ v.1.val+1=t.1.val)
def accepts {m : Nat} (x : Bool × Grid m → Bool) :=
  ∃ b : Bool, ∀ v t, forward v t → x (b,v)=true ∨ x (b,t)=true
def blocked {m e : Nat} (p : Bool × Fin e → Grid m) (A : Finset (Fin e)) (q : Fin e) (v : Grid m) :=
  (∃ i ∈ A, v=p (true,i)) ∨ v=p (false,q)
noncomputable def experiment {m e : Nat} (p : Bool × Fin e → Grid m)
    (A : Finset (Fin e)) (q : Fin e) (z : Bool × Grid m) : Bool := by
  classical
  exact z.1 && decide (¬ blocked p A q z.2)

theorem experimentAccepts {m e : Nat} (p : Bool × Fin e → Grid m)
    (induced : ∀ a b, (forward (p a) (p b) ∨ forward (p b) (p a)) ↔ a.2=b.2 ∧ a.1≠b.1)
    (A : Finset (Fin e)) (q : Fin e) : accepts (experiment p A q) ↔ q ∉ A := by
  classical
  constructor
  · rintro ⟨b,h⟩ member
    have hpair := (induced (true,q) (false,q)).mpr ⟨rfl,by simp⟩
    have left : blocked p A q (p (true,q)) := Or.inl ⟨q,member,rfl⟩
    have right : blocked p A q (p (false,q)) := Or.inr rfl
    rcases hpair with f|r
    · have yes := h _ _ f
      simp [experiment,left,right] at yes
    · have yes := h _ _ r
      simp [experiment,left,right] at yes
  · intro miss
    refine ⟨true,?_⟩
    intro v t edge
    by_contra! both
    have bv : blocked p A q v := by simpa [experiment] using both.1
    have bt : blocked p A q t := by simpa [experiment] using both.2
    rcases bv with ⟨a,ha,rfl⟩|rfl <;> rcases bt with ⟨b,hb,rfl⟩|rfl
    · exact ((induced (true,a) (true,b)).mp (Or.inl edge)).2 rfl
    · have eq : a=q := ((induced (true,a) (false,q)).mp (Or.inl edge)).1
      exact miss (eq ▸ ha)
    · have eq : b=q := ((induced (false,q) (true,b)).mp (Or.inl edge)).1.symm
      exact miss (eq ▸ hb)
    · exact ((induced (false,q) (false,q)).mp (Or.inl edge)).2 rfl

theorem messagesNeeded {m e w : Nat} (p : Bool × Fin e → Grid m)
    (induced : ∀ a b, (forward (p a) (p b) ∨ forward (p b) (p a)) ↔ a.2=b.2 ∧ a.1≠b.1)
    (msg : Finset (Fin e) → Fin (2^w))
    (readout : Fin (2^w) → Fin e → Bool)
    (factors : ∀ A q, readout (msg A) q=true ↔ accepts (experiment p A q)) : e ≤ w := by
  classical
  have inj : Function.Injective msg := by
    intro A B same
    ext q
    have neg : q ∉ A ↔ q ∉ B := by
      rw [←experimentAccepts p induced A q,←experimentAccepts p induced B q,
        ←factors A q,←factors B q,same]
    tauto
  have card := Fintype.card_le_of_injective msg inj
  simp only [Fintype.card_finset,Fintype.card_fin] at card
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp card


theorem tileSizes (m K w : Nat) (mpos : 2 ≤ m) (wpos : 1≤w)
    (undersized : 104*w < 1+m^2/(m+K)) :
    12*w+2 ≤ m ∧ K < (6*w+2)*(m/(12*w+2))^2 := by
  have div : 104*w ≤ m^2/(m+K) := by omega
  have prod := (Nat.le_div_iff_mul_le (show 0 < m+K by omega)).mp div
  have mm : 104*w*m ≤ m*m := by
    calc 104*w*m ≤ 104*w*(m+K) := by gcongr <;> omega
         _ ≤ m*m := by simpa [pow_two] using prod
  have wm : 104*w ≤ m := by exact Nat.le_of_mul_le_mul_right mm (by omega)
  have fits : 12*w+2 ≤ m := by omega
  refine ⟨fits,?_⟩
  let s := 12*w+2
  let t := m/s
  have sp : 0<s := by dsimp [s];omega
  have tp : 1≤t := (Nat.le_div_iff_mul_le sp).mpr (by simpa [s] using fits)
  have rem := Nat.mod_lt m sp
  have sum := Nat.mod_add_div m s
  have st : s ≤ s*t := by nlinarith
  change m % s + s*t = m at sum
  have twice : m < 2*s*t := by rw [Nat.mul_assoc]; omega
  have c : 4*s^2 ≤ 104*w*(6*w+2) := by dsimp [s];nlinarith [Nat.mul_self_le_mul_self wpos]
  have sq : m^2 < (2*s*t)^2 := by nlinarith
  have mult := Nat.mul_le_mul_right (t^2) c
  change K < (6*w+2)*t^2
  by_contra! bad
  have sup := Nat.mul_le_mul_left (104*w) bad
  nlinarith


abbrev Input (m : Nat) := Bool × Grid m
def fiber {N m : Nat} (op : Fin N → Input m ⊕ (Fin N × Fin N)) (v : Input m) :=
  Finset.univ.filter fun j => op j=Sum.inl v
def repeated {N m : Nat} (op : Fin N → Input m ⊕ (Fin N × Fin N)) : Finset (Grid m) :=
  Finset.univ.filter fun v => 2≤(fiber op (true,v)).card

theorem repeatBudget {N m K : Nat} (op : Fin N → Input m ⊕ (Fin N × Fin N))
    (limit : (Finset.univ.filter (fun j => ∃ v, op j=Sum.inl v)).card ≤ 2*m^2+K)
    (all : ∀ v, 1 ≤ (fiber op v).card) : (repeated op).card ≤ K := by
  classical
  let F := fiber op
  have disj : ((Finset.univ : Finset (Input m)) : Set (Input m)).PairwiseDisjoint F := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro j ha hb
    exact ne (Sum.inl.inj ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
  have eq : Finset.univ.biUnion F = Finset.univ.filter (fun j => ∃ v, op j=Sum.inl v) := by
    ext j
    simp [F,fiber]
  have cnt := Finset.card_biUnion disj
  rw [eq] at cnt
  have sums : (∑ v : Grid m, (1 + if v ∈ repeated op then 1 else 0)) ≤ ∑ v : Grid m, (F (true,v)).card := by
    apply Finset.sum_le_sum
    intro v _
    by_cases h : v ∈ repeated op
    · simp only [h,ite_true]
      exact (Finset.mem_filter.mp h).2
    · simpa [h] using all (true,v)
  have base : (∑ _ : Grid m, 1) ≤ ∑ v : Grid m, (F (false,v)).card :=
    Finset.sum_le_sum fun v _ => all (false,v)
  rw [Fintype.sum_prod_type] at cnt
  simp only [Fintype.sum_bool] at cnt
  simp [Finset.sum_add_distrib,Finset.sum_boole,Fintype.card_prod,pow_two] at sums base
  simp only [pow_two] at limit
  omega

theorem balancedNode {N q : Nat} (weight : Fin N → Nat) (large : 2≤q)
    (nodes : ∀ j, weight j≤1 ∨ ∃ a b, a.val<j.val ∧ b.val<j.val ∧ weight j=weight a+weight b)
    (root : Fin N) (mass : q^2 ≤ 3*weight root) :
    ∃ j, q^2 ≤ 3*weight j ∧ 3*weight j ≤ 2*q^2 := by
  classical
  let A := Finset.univ.filter fun j => q^2 ≤ 3*weight j
  have nz : A.Nonempty := ⟨root,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mass⟩⟩
  let j := A.min' nz
  have hj := (Finset.mem_filter.mp (A.min'_mem nz)).2
  refine ⟨j,hj,?_⟩
  have small (k : Fin N) (lt : k.val<j.val) : 3*weight k < q^2 := by
    by_contra! h
    have hk : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    exact (not_le_of_gt (show k<j from lt)) (A.min'_le k hk)
  rcases nodes j with tiny|⟨a,b,aj,bj,split⟩
  · nlinarith [Nat.mul_self_le_mul_self large]
  · have ha := small a aj
    have hb := small b bj
    omega

namespace Tree
open Relation
variable {N : Nat}
def edge {X : Type} (op : Fin N → X ⊕ (Fin N × Fin N)) (i j : Fin N) :=
  ∃ a b, op j=Sum.inr (a,b) ∧ (i=a ∨ i=b)

theorem uniqueParent {X : Type} (op : Fin N → X ⊕ (Fin N × Fin N))
    (bound : letI := Classical.propDecidable; ∀ i, (Finset.univ.filter (fun j => edge op i j)).card ≤ 1)
    {i j k : Fin N} (a : edge op i j) (b : edge op i k) : j=k := by
  classical
  exact Finset.card_le_one_iff.mp (bound i)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩)

theorem pathLe {R : Fin N → Fin N → Prop} (rise : ∀ {x y}, R x y → x.val<y.val)
    {a b : Fin N} (p : ReflTransGen R a b) : a.val ≤ b.val := by
  induction p with
  | refl => exact le_rfl
  | tail _ edge ih => exact le_trans ih (le_of_lt (rise edge))

theorem separate {R : Fin N → Fin N → Prop} (rise : ∀ {x y}, R x y → x.val<y.val)
    (det : ∀ {x y z}, R x y → R x z → y=z) {a b j k : Fin N}
    (aj : R a j) (bj : R b j) (ka : ReflTransGen R k a) (kb : ReflTransGen R k b) : a=b := by
  induction ka using ReflTransGen.head_induction_on with
  | refl =>
    rcases kb.cases_head with eq|⟨t,at',tb⟩
    · exact eq
    · obtain rfl := det at' aj
      have h := pathLe rise tb
      have h' := rise bj
      omega
  | head xu ua ih =>
    rcases kb.cases_head with rfl|⟨v,xv,vb⟩
    · obtain rfl := det xu bj
      have h := pathLe rise ua
      have h' := rise aj
      omega
    · obtain rfl := det xu xv
      exact ih vb

theorem toRoot {R : Fin N → Fin N → Prop} (rise : ∀ {x y}, R x y → x.val<y.val)
    (root : Fin N) (extend : ∀ i, i≠root → ∃ j, R i j) (i : Fin N) :
    ReflTransGen R i root := by
  by_cases h : i=root
  · subst i;exact .refl
  · obtain ⟨j,ij⟩ := extend i h
    exact (toRoot rise root extend j).head ij
termination_by N-i.val
decreasing_by have hh := rise ij;have bound := j.isLt;omega

noncomputable def below {X : Type} (op : Fin N → X ⊕ (Fin N × Fin N)) (marked : Finset (Fin N)) (j : Fin N) : Finset (Fin N) := by
  classical
  exact marked.filter fun i => ReflTransGen (edge op) i j

theorem childMass {X : Type} (op : Fin N → X ⊕ (Fin N × Fin N)) (M : Finset (Fin N))
    (rise : ∀ {x y}, edge op x y → x.val<y.val)
    (det : ∀ {x y z}, edge op x y → edge op x z → y=z)
    {j a b} (operation : op j=Sum.inr (a,b)) (distinct : a≠b) (internal : j∉M) :
    (below op M j).card = (below op M a).card+(below op M b).card := by
  classical
  have aj : edge op a j := ⟨a,b,operation,Or.inl rfl⟩
  have bj : edge op b j := ⟨a,b,operation,Or.inr rfl⟩
  have disjoint : Disjoint (below op M a) (below op M b) := by
    apply Finset.disjoint_left.mpr
    intro k h1 h2
    exact distinct (separate rise det aj bj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  have eq : below op M j = below op M a ∪ below op M b := by
    ext k
    simp only [below,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ⟨km,h⟩
      rcases h.cases_tail with rfl|⟨t,kt,u,v,e,side⟩
      · exact False.elim (internal km)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (e.symm.trans operation))
        rcases side with rfl|rfl
        · exact Or.inl ⟨km,kt⟩
        · exact Or.inr ⟨km,kt⟩
    · rintro (⟨km,ka⟩|⟨km,kb⟩)
      · exact ⟨km,ka.tail aj⟩
      · exact ⟨km,kb.tail bj⟩
  rw [eq,Finset.card_union_of_disjoint disjoint]

theorem findCut {X : Type} (op : Fin N → X ⊕ (Fin N × Fin N)) (M : Finset (Fin N))
    (ordered : ∀ j a b, op j=Sum.inr (a,b) → a.val<j.val ∧ b.val<j.val ∧ a≠b)
    (det : ∀ {x y z}, edge op x y → edge op x z → y=z)
    (marks : ∀ j ∈ M, ∃ x, op j=Sum.inl x) (root : Fin N)
    (reachable : ∀ i ∈ M, ReflTransGen (edge op) i root)
    (q : Nat) (qbig : 2 ≤ q) (total : M.card=q^2) :
    ∃ j, q^2 ≤ 3*(below op M j).card ∧ 3*(below op M j).card ≤ 2*q^2 := by
  classical
  have rise {i j} (ij : edge op i j) : i.val < j.val := by
    obtain ⟨a,b,ab,rfl|rfl⟩ := ij
    · exact (ordered j _ _ ab).1
    · exact (ordered j _ _ ab).2.1
  have atRoot : below op M root=M := by
    ext i
    simp only [below,Finset.mem_filter]
    exact ⟨And.left,fun hi => ⟨hi,reachable i hi⟩⟩
  apply balancedNode (fun j => (below op M j).card) qbig _ root
  · rw [atRoot,total];omega
  · intro j
    cases h : op j with
    | inl x =>
      left
      have sub : below op M j ⊆ {j} := by
        intro i hi
        obtain hx|⟨k,_,a,b,hh,_⟩ := (Finset.mem_filter.mp hi).2.cases_tail
        · exact Finset.mem_singleton.mpr hx.symm
        · rw [h] at hh;contradiction
      simpa using Finset.card_le_card sub
    | inr ab =>
      obtain ⟨a,b⟩ := ab
      have ord := ordered j a b h
      refine Or.inr ⟨a,b,ord.1,ord.2.1,childMass op M rise det h ord.2.2 ?_⟩
      intro mem
      obtain ⟨x,tx⟩ := marks j mem
      rw [h] at tx
      contradiction

noncomputable def siteSet {m : Nat} (op : Fin N → Input m ⊕ (Fin N × Fin N)) (rep : Grid m → Fin N) (j : Fin N) : Finset (Grid m) := by
  classical
  exact Finset.univ.filter (fun v => ReflTransGen (edge op) (rep v) j)

theorem siteCut {m q : Nat} (op : Fin N → Input m ⊕ (Fin N × Fin N))
    (ordered : ∀ j a b, op j=Sum.inr (a,b) → a.val<j.val ∧ b.val<j.val ∧ a≠b)
    (det : ∀ {x y z}, edge op x y → edge op x z → y=z)
    (root : Fin N) (reachable : ∀ i, ReflTransGen (edge op) i root)
    (rep : Grid m → Fin N) (label : ∀ v, op (rep v)=Sum.inl (true,v))
    (tile : Finset (Grid m)) (cnt : tile.card=q^2) (large : 2 ≤ q) :
    ∃ j : Fin N, let S := siteSet op rep j
      q^2≤3*(tile ∩ S).card ∧ 3*(tile ∩ S).card≤2*q^2 := by
  classical
  have inj : Function.Injective rep := by
    intro v w same
    have eq := label v
    rw [same,label w] at eq
    exact (Prod.mk.inj (Sum.inl.inj eq)).2.symm
  let M := tile.image rep
  have total : M.card=q^2 := by simpa [M,Finset.card_image_of_injective _ inj] using cnt
  have marks : ∀ j ∈ M, ∃ x, op j=Sum.inl x := by
    intro j hj
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨_,label v⟩
  obtain ⟨j,l,h⟩ := findCut op M ordered det marks root (fun i _ => reachable i) q large total
  refine ⟨j,?_⟩
  dsimp only
  let S := siteSet op rep j
  change q^2≤3*(tile ∩ S).card ∧ 3*(tile ∩ S).card≤2*q^2
  have eq : below op M j=(tile ∩ S).image rep := by
    ext i
    simp only [below,M,S,siteSet,Finset.mem_filter,Finset.mem_image,Finset.mem_inter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,reaches⟩
      exact ⟨v,⟨hv,reaches⟩,rfl⟩
    · rintro ⟨v,⟨hv,reaches⟩,rfl⟩
      exact ⟨⟨v,hv,rfl⟩,reaches⟩
  rw [eq,Finset.card_image_of_injective _ inj] at l h
  exact ⟨l,h⟩

end Tree

namespace Tree
open Relation
variable {N : Nat}
def step {X Z : Type} (leaf : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z)
    (x : X → Bool) (u : Fin N → Z) (j : Fin N) : X ⊕ (Fin N × Fin N) → Z
  | .inl t => leaf j (x t)
  | .inr (a,b) => merge j (u a) (u b)
theorem congrValue {X Z : Type} (op : Fin N → X ⊕ (Fin N × Fin N))
    (leaf : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z)
    (rise : ∀ j a b, op j=Sum.inr (a,b) → a.val<j.val ∧ b.val<j.val ∧ a≠b)
    (x y : X → Bool) (u v : Fin N → Z)
    (hx : ∀ j, u j=step leaf merge x u j (op j))
    (hy : ∀ j, v j=step leaf merge y v j (op j))
    (zone : Fin N → Prop) (pinned : Fin N → Prop)
    (pin : ∀ j, zone j → pinned j → u j=v j)
    (same : ∀ j t, zone j → ¬pinned j → op j=Sum.inl t → x t=y t)
    (down : ∀ j a b, zone j → ¬pinned j → op j=Sum.inr (a,b) → zone a ∧ zone b)
    (j : Fin N) (inside : zone j) : u j=v j := by
  classical
  by_cases h : pinned j
  · exact pin j inside h
  · cases eq : op j with
    | inl t => simpa only [hx j,hy j,eq,step,same j t inside h eq]
    | inr ab =>
      obtain ⟨a,b⟩ := ab
      obtain ⟨za,zb⟩ := down j a b inside h eq
      have ua := congrValue op leaf merge rise x y u v hx hy zone pinned pin same down a za
      have ub := congrValue op leaf merge rise x y u v hx hy zone pinned pin same down b zb
      rw [hx j,hy j,eq]
      exact congrArg₂ (merge j) ua ub
termination_by j.val
decreasing_by all_goals first | exact (rise _ _ _ eq).1 | exact (rise _ _ _ eq).2.1

theorem childSide {R : Fin N → Fin N → Prop} (det : ∀ {a b c}, R a b → R a c → b=c)
    {a b j : Fin N} (ab : R a b) (outside : ¬ReflTransGen R b j) :
    a=j ∨ ¬ReflTransGen R a j := by
  by_cases eq : a=j
  · exact Or.inl eq
  · right
    intro p
    rcases p.cases_head with same|⟨v,av,vj⟩
    · exact eq same
    · obtain rfl := det av ab
      exact outside vj

theorem experimentInside {m e : Nat} (p : Bool × Fin e → Grid m) (A : Finset (Fin e))
    (a b : Fin e) (z : Input m) (h : ∀ i, z ≠ (true,p (false,i))) :
    experiment p A a z=experiment p A b z := by
  classical
  rcases z with ⟨(_|_),v⟩
  · simp [experiment]
  · have ha : v≠p (false,a) := fun eq => h a (by rw [eq])
    have hb : v≠p (false,b) := fun eq => h b (by rw [eq])
    simp [experiment,blocked,ha,hb]

theorem experimentOutside {m e : Nat} (p : Bool × Fin e → Grid m) (A B : Finset (Fin e))
    (q : Fin e) (z : Input m) (h : ∀ i, z ≠ (true,p (true,i))) :
    experiment p A q z=experiment p B q z := by
  classical
  rcases z with ⟨(_|_),v⟩
  · simp [experiment]
  · have hv (i : Fin e) : v≠p (true,i) := fun eq => h i (by rw [eq])
    simp [experiment,blocked,hv]
end Tree
namespace Chain
abbrev Node (n : Nat) := Fin (2*n+1)
def prior {n : Nat} (j : Node n) : Node n :=
  ⟨if j.val=n+1 then 0 else j.val-1,by split <;> omega⟩
def fresh {n : Nat} (j : Node n) : Node n := ⟨j.val-n,by omega⟩
def op {X : Type} {n : Nat} (site : Fin (n+1) → X) (j : Node n) : X ⊕ (Node n × Node n) :=
  if h : j.val<n+1 then Sum.inl (site ⟨j.val,h⟩) else Sum.inr (prior j,fresh j)
theorem ordered {X : Type} {n : Nat} (site : Fin (n+1) → X) (j a b : Node n)
    (h : op site j=Sum.inr (a,b)) : a.val<j.val ∧ b.val<j.val ∧ a≠b := by
  unfold op at h
  split at h
  · contradiction
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
    have nj := j.isLt
    simp only [prior,fresh,ne_eq,Fin.mk.injEq]
    split <;> omega
def parent {n : Nat} (i : Node n) : Nat :=
  if i.val=0 then n+1 else if i.val ≤ n then n+i.val else i.val+1

theorem edgeParent {X : Type} {n : Nat} (site : Fin (n+1) → X) (i j : Node n) :
    Tree.edge (op site) i j ↔ j.val=parent i := by
  unfold Tree.edge op
  split
  · simp only [Sum.inl.injEq,reduceCtorEq,false_and,exists_const, false_iff]
    unfold parent
    split <;> (try split) <;> omega
  · simp only [Sum.inr.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨a,b,⟨rfl,rfl⟩,which⟩
      have hi := j.isLt
      rcases which with rfl|rfl
      · by_cases z : j.val=n+1
        · simp [parent,prior,z]
        · have nz : j.val-1≠0 := by omega
          have gt : ¬j.val-1 ≤ n := by omega
          simp [parent,prior,z,nz,gt]; omega
      · have nz : j.val-n≠0 := by omega
        have le : j.val-n ≤ n := by omega
        simp [parent,fresh,nz,le]; omega
    · intro eq
      refine ⟨prior j,fresh j,⟨rfl,rfl⟩,?_⟩
      simp only [parent] at eq
      simp only [Fin.ext_iff,prior,fresh]
      have hi := i.isLt
      have hj := j.isLt
      split at eq <;> (try split at eq) <;> split <;> omega

theorem parentCount {X : Type} {n : Nat} (site : Fin (n+1) → X) (i : Node n) :
    letI := Classical.propDecidable
    (Finset.univ.filter fun j => Tree.edge (op site) i j).card =
        (if i.val+1=2*n+1 then 0 else 1) := by
  classical
  by_cases last : i.val+1=2*n+1
  · rw [if_pos last,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have eq := (edgeParent site i j).mp (Finset.mem_filter.mp hj).2
    unfold parent at eq
    have h := j.isLt
    split at eq <;> (try split at eq) <;> omega
  · rw [if_neg last,Finset.card_eq_one]
    have hi := i.isLt
    have bound : parent i < 2*n+1 := by
      unfold parent
      split <;> (try split) <;> omega
    refine ⟨⟨parent i,bound⟩,?_⟩
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Fin.ext_iff]
    exact edgeParent site i j
def atLeaf {n : Nat} (i : Fin (n+1)) : Node n := ⟨i.val,by omega⟩
theorem filteredCount {n : Nat} {X : Type} (site : Fin (n+1) → X) (P : X → Prop) :
    letI := Classical.propDecidable
    (Finset.univ.filter fun j => ∃ v, op site j=Sum.inl v ∧ P v).card =
      (Finset.univ.filter fun k => P (site k)).card := by
  classical
  let L := Finset.univ.filter fun k => P (site k)
  have inj : Function.Injective (@atLeaf n) := fun a b eq => Fin.ext (congrArg (fun i : Node n => i.val) eq)
  have image : (Finset.univ.filter fun j => ∃ v, op site j=Sum.inl v ∧ P v)=L.image atLeaf := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨v,eq,pv⟩
      unfold op at eq
      split at eq
      next h =>
        obtain rfl := Sum.inl.inj eq
        exact ⟨⟨j.val,h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pv⟩,Fin.ext rfl⟩
      next => contradiction
    · rintro ⟨k,hk,rfl⟩
      exact ⟨site k,by simp [op,atLeaf,k.isLt],(Finset.mem_filter.mp hk).2⟩
  rw [image,Finset.card_image_of_injective _ inj]

def position {n : Nat} (j : Node n) : Fin (n+1) := ⟨j.val-n,by have h := j.isLt;omega⟩
def prev {n : Nat} (k : Fin (n+1)) : Fin (n+1) := ⟨k.val-1,by omega⟩
def inputAt {n : Nat} (j : Node n) : Fin (n+1) := ⟨min j.val n,by omega⟩

def wire {X Z : Type} {n : Nat} (site : Fin (n+1) → X) (tag : Bool → Z)
    (history : (X → Bool) → Fin (n+1) → Z) (x : X → Bool) (j : Node n) :=
  if j.val=0 then history x 0 else if j.val ≤ n then tag (x (site (inputAt j)))
    else history x (position j)

theorem evaluate {X Z : Type} {n : Nat} (site : Fin (n+1) → X) (tag : Bool → Z) (untag : Z → Bool)
    (inverse : ∀ b, untag (tag b)=b) (start : Bool → Z) (update : Fin (n+1) → Z → Bool → Z)
    (history : (X → Bool) → Fin (n+1) → Z)
    (initial : ∀ x, history x 0=start (x (site 0)))
    (next : ∀ x k, k.val≠0 → history x k=update k (history x (prev k)) (x (site k)))
    (x : X → Bool) (j : Node n) :
    wire site tag history x j = match op site j with
      | .inl t => (if j.val=0 then start else tag) (x t)
      | .inr (a,b) => update (position j) (wire site tag history x a) (untag (wire site tag history x b)) := by
  by_cases h : j.val<n+1
  · simp only [op,dif_pos h]
    by_cases z : j.val=0
    · have i : (⟨j.val,h⟩ : Fin (n+1))=0 := Fin.ext z
      simp [wire,z,initial,i]
    · have le : j.val ≤ n := by omega
      have eq : inputAt j=⟨j.val,h⟩ := Fin.ext (min_eq_left le)
      simp [wire,z,le,eq]
  · simp only [op,dif_neg h]
    have hj := j.isLt
    have nz : j.val≠0 := by omega
    have notle : ¬ j.val≤n := by omega
    have pos : (position j).val≠0 := by dsimp [position];omega
    have right : wire site tag history x (fresh j)=tag (x (site (position j))) := by
      have ne : (fresh j).val≠0 := pos
      have le : (fresh j).val ≤ n := by dsimp [fresh];omega
      have eq : inputAt (fresh j)=position j := Fin.ext (min_eq_left le)
      simp [wire,ne,le,eq]
    have left : wire site tag history x (prior j)=history x (prev (position j)) := by
      by_cases z : j.val=n+1
      · have eq : prev (position j)=0 := by apply Fin.ext;dsimp [prev,position];omega
        simp [prior,z,wire,eq]
      · have ne : (prior j).val≠0 := by simp [prior,z];omega
        have gt : ¬ (prior j).val≤n := by simp [prior,z];omega
        have eq : position (prior j)=prev (position j) := by apply Fin.ext;dsimp [position,prev,prior];rw [if_neg z];omega
        simp [wire,ne,gt,eq]
    simp only [wire,nz,ite_false,notle] at ⊢
    change history x (position j)=update (position j) (wire site tag history x (prior j)) (untag (wire site tag history x (fresh j)))
    rw [next x _ pos,left,right,inverse]

abbrev Works (m K w repeats : Nat) : Prop :=
  letI := Classical.propDecidable
    let Z := Fin (2^w)
    ∃ N : Nat, 0 < N ∧ ∃ op : Fin N → Input m ⊕ (Fin N × Fin N),
      (∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) ∧
      (∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
        (if i.val+1=N then 0 else 1)) ∧
      (Finset.univ.filter (fun j => ∃ v, op j = Sum.inl v)).card ≤ 2*m^2+K ∧
      (∀ v : Input m, let count := (Finset.univ.filter (fun j => op j = Sum.inl v)).card
                1 ≤ count ∧ count ≤ repeats) ∧
      ∃ (leaf : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z) (out : Z → Bool),
        ∀ x : Input m → Bool, ∃ val : Fin N → Z,
          (∀ j, val j = match op j with
            | Sum.inl v => leaf j (x v)
            | Sum.inr (a,b) => merge j (val a) (val b)) ∧
          ∀ j, j.val+1=N → (out (val j)=true ↔ accepts x)


theorem fromScan {m K w copies n : Nat} (site : Fin (n+1) → Input m)
    (lim : n+1 ≤ 2*m^2+K)
    (count : ∀ v, let c := (Finset.univ.filter fun k => site k=v).card; 1 ≤ c ∧ c≤copies)
    (tag : Bool → Fin (2^w)) (untag : Fin (2^w) → Bool) (inverse : ∀ b, untag (tag b)=b)
    (start : Bool → Fin (2^w)) (update : Fin (n+1) → Fin (2^w) → Bool → Fin (2^w))
    (history : (Input m → Bool) → Fin (n+1) → Fin (2^w))
    (initial : ∀ x, history x 0=start (x (site 0)))
    (next : ∀ x k, k.val≠0 → history x k=update k (history x (prev k)) (x (site k)))
    (out : Fin (2^w) → Bool) (valid : ∀ x, out (history x (Fin.last n))=true ↔ accepts x) :
    Works m K w copies := by
  classical
  refine ⟨2*n+1,by omega,op site,ordered site,?_,?_,?_,fun j => if j.val=0 then start else tag,
    fun j l r => update (position j) l (untag r),out,?_⟩
  · intro i
    convert parentCount site i using 2 <;> congr!
  · letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    have c := filteredCount site (fun _ => True)
    simp only [and_true,Finset.filter_true_of_mem,Fintype.card_fin,Finset.card_univ] at c
    have right : (Finset.univ.filter (fun _ : Fin (n+1) => True)).card=n+1 := by simp
    convert (le_trans (c.trans right).le lim) using 2 <;> congr!
  · intro v
    have c := filteredCount site (fun t => t=v)
    simp only [exists_eq_right] at c
    obtain ⟨lo,hi⟩ := count v
    dsimp only
    convert (show 1 ≤ (Finset.univ.filter (fun j => op site j=Sum.inl v)).card ∧
      (Finset.univ.filter (fun j => op site j=Sum.inl v)).card≤copies from by
        have eq : (Finset.univ.filter (fun j => op site j=Sum.inl v)).card =
            (Finset.univ.filter (fun k => site k=v)).card := by convert c using 2 <;> congr!
        rw [eq];exact ⟨lo,hi⟩) using 2 <;> congr!
  · intro x
    refine ⟨wire site tag history x,?_,?_⟩
    · intro j
      have v := evaluate site tag untag inverse start update history initial next x j
      cases h : op site j with
      | inl a => simpa only [h] using v
      | inr ab => obtain ⟨a,b⟩ := ab;simpa only [h] using v
    · intro j last
      have jval : j.val=2*n := by omega
      by_cases hn : n=0
      · subst n
        have hz : (Fin.last 0 : Fin 1)=0 := rfl
        simpa [wire,jval,hz] using valid x
      · have ne : j.val≠0 := by omega
        have gt : ¬j.val ≤ n := by omega
        have eq : position j=Fin.last n := by apply Fin.ext;dsimp [position];omega
        simpa [wire,ne,gt,eq] using valid x

def tag4 (b : Bool) : Fin 4 := if b then 1 else 0
def testAt {n m : Nat} (site : Fin (n+1) → Input m) (check : Fin (n+1) → Bool)
    (x : Input m → Bool) (k : Fin (n+1)) : Prop :=
  check k=true → x (site (prev k))=true ∨ x (site k)=true
def goodBank {n m : Nat} (site : Fin (n+1) → Input m) (check : Fin (n+1) → Bool)
    (x : Input m → Bool) (b : Bool) : Prop :=
  ∀ i, (site i).1=b → testAt site check x i
def through {n m : Nat} (site : Fin (n+1) → Input m) (check : Fin (n+1) → Bool)
    (x : Input m → Bool) (k : Fin (n+1)) : Prop :=
  ∀ i, i≤k → (site i).1=(site k).1 → testAt site check x i

theorem throughNext {n m : Nat} (site : Fin (n+1) → Input m) (check : Fin (n+1) → Bool)
    (mono : Monotone (fun i => (site i).1)) (x : Input m → Bool) (k : Fin (n+1))
    (nz : k.val≠0) :
    through site check x k ↔ ((site (prev k)).1=(site k).1 → through site check x (prev k)) ∧ testAt site check x k := by
  have pk : prev k≤k := by change k.val-1≤k.val;omega
  constructor
  · intro h
    refine ⟨?_,h k le_rfl rfl⟩
    intro same i hi eq
    exact h i (le_trans hi pk) (eq.trans same)
  · rintro ⟨before,atK⟩ i le eq
    by_cases e : i=k
    · subst i;exact atK
    · have early : i≤prev k := by
        have il := le_of_lt (lt_of_le_of_ne le e)
        have less : i.val<k.val := (show i<k from lt_of_le_of_ne le e)
        change i.val≤k.val-1
        omega
      have bm := mono pk
      have ib := mono early
      change (site i).1 ≤ (site (prev k)).1 at ib
      rw [eq] at ib
      have same := le_antisymm bm ib
      exact before same i early (eq.trans same.symm)

theorem switchComplete {n m : Nat} (site : Fin (n+1) → Input m) (check : Fin (n+1) → Bool)
    (mono : Monotone (fun i => (site i).1)) (x : Input m → Bool) (k : Fin (n+1))
    (a : (site (prev k)).1=false) (b : (site k).1=true) :
    through site check x (prev k) ↔ goodBank site check x false := by
  constructor
  · intro h i eq
    have early : i≤prev k := by
      by_contra! gt
      have less : (prev k).val < i.val := gt
      have ki : k ≤ i := by change k.val ≤ i.val;dsimp [prev] at less;omega
      have bad := mono ki
      change (site k).1 ≤ (site i).1 at bad
      rw [b,eq] at bad
      exact (by decide : ¬true ≤ false) bad
    exact h i early (eq.trans a.symm)
  · intro h i _ eq
    exact h i (eq.trans a)

noncomputable def memory {m n : Nat} (site : Fin (n+1) → Input m) (check : Fin (n+1) → Bool)
    (x : Input m → Bool) (k : Fin (n+1)) : Fin 4 := by
  classical
  exact if (site k).1=true ∧ goodBank site check x false then 3
    else if through site check x k then tag4 (x (site k)) else 2
def advance4 (sw check : Bool) (old : Fin 4) (b : Bool) : Fin 4 :=
  if sw then (if old=2 then tag4 b else 3)
  else if old=3 then 3 else if old=2 ∨ (check=true ∧ old=0 ∧ b=false) then 2 else tag4 b
theorem memoryStep {m n : Nat} (site : Fin (n+1) → Input m) (check : Fin (n+1) → Bool)
    (mono : Monotone (fun i => (site i).1))
    (linked : ∀ k, check k=true → (site (prev k)).1=(site k).1)
    (x : Input m → Bool) (k : Fin (n+1)) (nz : k.val≠0) :
    memory site check x k = advance4 (decide ((site (prev k)).1≠(site k).1)) (check k)
      (memory site check x (prev k)) (x (site k)) := by
  classical
  have pk : prev k≤k := by change k.val-1≤k.val;omega
  have order := mono pk
  change (site (prev k)).1 ≤ (site k).1 at order
  have link := linked k
  have transition := throughNext site check mono x k nz
  by_cases same : (site (prev k)).1=(site k).1
  · have tr : through site check x k ↔ through site check x (prev k) ∧ testAt site check x k := by simpa [same] using transition
    simp only [memory,tr,same,ne_eq,not_true_eq_false,decide_false,advance4,Bool.false_eq_true,ite_false]
    by_cases all : (site k).1=true ∧ goodBank site check x false <;>
      by_cases sofar : through site check x (prev k) <;>
      cases ch : check k <;> cases last : x (site (prev k)) <;> cases curr : x (site k) <;>
      simp [all,sofar,ch,last,curr,testAt,tag4]
  · have a : (site (prev k)).1=false := by cases h : (site (prev k)).1 <;> cases h' : (site k).1 <;> simp_all <;> exact (by decide : ¬true ≤ false) order
    have b : (site k).1=true := by cases h : (site k).1 <;> simp_all
    have both := switchComplete site check mono x k a b
    have ch : check k=false := by cases h : check k <;> simp_all
    have ok : through site check x k := transition.mpr ⟨fun e => False.elim (same e),by simp [testAt,ch]⟩
    by_cases all : goodBank site check x false <;> cases bit : x (site (prev k)) <;>
      simp [memory,advance4,ok,both,all,a,b,same,tag4,bit]


theorem fromTwoPaths {m n K : Nat} (site : Fin (n+1) → Input m) (check : Fin (n+1) → Bool)
    (lim : n+1 ≤ 2*m^2+K) (count : ∀ v, (Finset.univ.filter fun k => site k=v).card=2)
    (mono : Monotone fun k => (site k).1)
    (fst : (site 0).1=false) (lst : (site (Fin.last n)).1=true) (skip : check 0=false)
    (linked : ∀ k, check k=true → (site (prev k)).1=(site k).1)
    (recognizes : ∀ x, accepts x ↔ goodBank site check x false ∨ goodBank site check x true) :
    Works m K 2 2 := by
  classical
  refine fromScan site lim (fun v => by dsimp only;rw [count];decide) tag4
    (fun z => decide (z=1)) (by intro b;cases b <;> decide) tag4
    (fun k => advance4 (decide ((site (prev k)).1≠(site k).1)) (check k)) (memory site check) ?_ ?_ (fun z => decide (z≠2)) ?_
  · intro x
    have ok : through site check x 0 := by
      intro i hi _
      have eq : i=0 := Fin.ext (show i.val = 0 from Nat.eq_zero_of_le_zero hi)
      subst i; simp [testAt,skip]
    simp [memory,fst,ok]
  · exact memoryStep site check mono linked
  · intro x
    have endOK : through site check x (Fin.last n) ↔ goodBank site check x true := by
      constructor
      · intro h i eq
        exact h i (Fin.le_last i) (eq.trans lst.symm)
      · intro h i _ eq
        exact h i (eq.trans lst)
    rw [recognizes x]
    by_cases a : goodBank site check x false <;> by_cases b : goodBank site check x true <;>
      cases bit : x (site (Fin.last n)) <;> simp [memory,lst,endOK,a,b,tag4,bit]


namespace Layout
variable {m : Nat}
abbrev lengthIndex (m : Nat) := 4*(m*m)-1
abbrev Index (m : Nat) := Fin (lengthIndex m+1)
abbrev Event (m : Nat) := Fin 4 × Grid m
def index (hm : 0 < m) : Event m ≃ Index m :=
  ((Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv : Grid m ≃ Fin (m*m))).trans finProdFinEquiv).trans
    (finCongr (by dsimp [lengthIndex]; have h := Nat.mul_pos hm hm; omega))

theorem indexVal (hm : 0 < m) (d : Fin 4) (r c : Fin m) :
    (index hm (d,r,c)).val = c.val+m*r.val+(m*m)*d.val := rfl
theorem before (hm : 0 < m) (d : Fin 4) (r c : Fin m) (nz : c.val≠0) :
    prev (index hm (d,r,c)) = index hm (d,r,⟨c.val-1,by omega⟩) := by
  apply Fin.ext
  change (index hm (d,r,c)).val-1=_
  rw [indexVal,indexVal]
  dsimp only
  omega

def color (d : Fin 4) : Bool := decide (2 ≤ d.val)
def turn (d : Fin 4) : Bool := decide (d.val % 2 = 1)
def read (u : Event m) : Input m := (color u.1,if turn u.1 then u.2.swap else u.2)
def site (hm : 0 < m) (k : Index m) := read ((index hm).symm k)
def check (hm : 0 < m) (k : Index m) := decide (((index hm).symm k).2.2.val≠0)
theorem readAt (hm : 0 < m) (d : Fin 4) (r c : Fin m) :
    site hm (index hm (d,r,c)) = read (d,r,c) := by simp [site]
theorem checkAt (hm : 0 < m) (d : Fin 4) (r c : Fin m) :
    check hm (index hm (d,r,c))=decide (c.val≠0) := by simp [check]

theorem twice (hm : 0 < m) (v : Input m) : (Finset.univ.filter fun k => site hm k=v).card=2 := by
  classical
  rcases v with ⟨b,z⟩
  let h : Fin 4 := if b then 2 else 0
  let v : Fin 4 := if b then 3 else 1
  have eq : (Finset.univ.filter fun k => site hm k=(b,z)) =
      {index hm (h,z),index hm (v,z.swap)} := by
    ext k
    obtain ⟨⟨d,r,c⟩,rfl⟩ := (index hm).surjective k
    rcases z with ⟨a,b₁⟩
    cases b <;> fin_cases d <;> simp [readAt,read,turn,color,h,v,Prod.swap] <;> grind
  rw [eq,Finset.card_pair]
  intro same
  have dh := congrArg Prod.fst ((index hm).injective same)
  cases b <;> simp [h,v] at dh

theorem bankFormula (hm : 0 < m) (k : Index m) :
    (site hm k).1=decide (2*(m*m) ≤ k.val) := by
  obtain ⟨⟨d,r,c⟩,rfl⟩ := (index hm).surjective k
  have pos := Nat.mul_pos hm hm
  have inner := (finProdFinEquiv (r,c)).isLt
  change c.val+m*r.val < m*m at inner
  rw [readAt,indexVal]
  fin_cases d <;> simp [read,color] <;> omega

theorem orderedBanks (hm : 0 < m) : Monotone fun k => (site hm k).1 := by
  intro a b le
  change (site hm a).1 ≤ (site hm b).1
  rw [bankFormula,bankFormula]
  by_cases h : 2*(m*m) ≤ a.val
  · have hh := le_trans h le
    rw [decide_eq_true h,decide_eq_true hh]
  · simp only [decide_eq_false h];exact Bool.false_le _
theorem linked (hm : 0 < m) (k : Index m) (ch : check hm k=true) :
    (site hm (prev k)).1=(site hm k).1 := by
  obtain ⟨⟨d,r,c⟩,rfl⟩ := (index hm).surjective k
  rw [checkAt] at ch
  rw [before hm d r c (of_decide_eq_true ch),readAt,readAt]
  rfl
theorem testedForward (hm : 0 < m) (k : Index m) (on : check hm k=true) :
    forward (site hm (prev k)).2 (site hm k).2 := by
  obtain ⟨⟨d,r,c⟩,rfl⟩ := (index hm).surjective k
  rw [checkAt] at on
  have ne := of_decide_eq_true on
  rw [before hm d r c ne,readAt,readAt]
  by_cases dir : turn d=true <;> simp [read,dir,forward,Prod.swap] <;> omega

theorem occurs (hm : 0 < m) (b : Bool) (u v : Grid m) (edge : forward u v) :
    ∃ k : Index m, check hm k=true ∧ site hm (prev k)=(b,u) ∧ site hm k=(b,v) := by
  rcases u with ⟨r,c⟩
  rcases v with ⟨s,t⟩
  rcases edge with ⟨row,inc⟩|⟨col,inc⟩
  · change r=s at row
    change c.val+1=t.val at inc
    subst s
    let d : Fin 4 := if b then 2 else 0
    have nz : t.val≠0 := by omega
    refine ⟨index hm (d,r,t),by simp [checkAt,nz],?_,?_⟩
    · rw [before hm d r t nz,readAt]
      have eq : (⟨t.val-1,by omega⟩ : Fin m)=c := Fin.ext (show t.val-1=c.val by omega)
      cases b <;> simp [d,read,turn,color,eq]
    · cases b <;> simp [d,readAt,read,turn,color]
  · change c=t at col
    change r.val+1=s.val at inc
    subst t
    let d : Fin 4 := if b then 3 else 1
    have nz : s.val≠0 := by omega
    refine ⟨index hm (d,c,s),by simp [checkAt,nz],?_,?_⟩
    · rw [before hm d c s nz,readAt]
      have eq : (⟨s.val-1,by omega⟩ : Fin m)=r := Fin.ext (show s.val-1=r.val by omega)
      cases b <;> simp [d,read,turn,color,Prod.swap,eq]
    · cases b <;> simp [d,readAt,read,turn,color,Prod.swap]

theorem gridSound (hm : 0 < m) (x : Input m → Bool) :
    accepts x ↔ goodBank (site hm) (check hm) x false ∨ goodBank (site hm) (check hm) x true := by
  have one (b : Bool) : (∀ v t, forward v t → x (b,v)=true ∨ x (b,t)=true) ↔ goodBank (site hm) (check hm) x b := by
    constructor
    · intro cover k colorK on
      have eq := (linked hm k on).trans colorK
      have h := cover _ _ (testedForward hm k on)
      have prevPair : (b,(site hm (prev k)).2)=site hm (prev k) := Prod.ext eq.symm rfl
      have curPair : (b,(site hm k).2)=site hm k := Prod.ext colorK.symm rfl
      rwa [prevPair,curPair] at h
    · intro good u v edge
      obtain ⟨k,h,pr,cu⟩ := occurs hm b u v edge
      have g := good k (by rw [cu]) h
      rwa [pr,cu] at g
  constructor
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inl ((one _).mp h)
    · exact Or.inr ((one _).mp h)
  · rintro (h|h)
    · exact ⟨false,(one _).mpr h⟩
    · exact ⟨true,(one _).mpr h⟩

theorem wideBudget (m K : Nat) (hm : 2≤ m) (extra : 2*m^2 ≤ K) : Works m K 2 2 := by
  have pos : 0 < m := by omega
  have sq : 0 < m*m := Nat.mul_pos pos pos
  have lim : lengthIndex m+1=4*(m*m) := by dsimp [lengthIndex];omega
  have zero : (0 : Index m) = index pos (0,⟨0,pos⟩,⟨0,pos⟩) := by apply Fin.ext;simp [indexVal]
  apply fromTwoPaths (site pos) (check pos)
  · rw [lim];nlinarith
  · exact twice pos
  · exact orderedBanks pos
  · rw [bankFormula];simp;omega
  · rw [bankFormula];simp only [Fin.val_last,decide_eq_true_eq];dsimp [lengthIndex];omega
  · rw [zero,checkAt];rfl
  · exact linked pos
  · exact gridSound pos

end Layout

namespace Strip
def scale (m K : Nat) := 1+m^2/(m+K)
def span (m K : Nat) := 3*scale m K

theorem budget (m K : Nat) (hm : 2 ≤ m) :
    2*m*((m-2)/(span m K)) ≤ K := by
  let s := scale m K
  have denom : 0 < m+K := by omega
  have strict : m^2 < (m+K)*s := by
    dsimp [s,scale]
    have h := Nat.mod_lt (m^2) denom
    have eq := Nat.mod_add_div (m^2) (m+K)
    nlinarith
  have sp : 0<s := by dsimp [s,scale];positivity
  change 2*m*((m-2)/(3*s))≤K
  by_cases small : K < 2*m
  · have lt : m<3*s := by
      by_contra! h
      have a := Nat.mul_le_mul_right s (show m+K≤3*m by omega)
      have b := Nat.mul_le_mul_left m h
      nlinarith
    rw [Nat.div_eq_of_lt (show m-2<3*s by omega)]
    simp
  · have hK : 2*(m+K)≤3*K := by omega
    have big := Nat.mul_le_mul_right s hK
    have cap : 2*m*m ≤ (3*s)*K := by nlinarith
    have d := Nat.div_mul_le_self (m-2) (3*s)
    have mul := Nat.mul_le_mul_left (2*m) (le_trans d (Nat.sub_le m 2))
    have h : (3*s)*(2*m*((m-2)/(3*s))) ≤ (3*s)*K := by
      calc _ = 2*m*(((m-2)/(3*s))*(3*s)) := by ring
           _ ≤ _ := le_trans mul cap
    exact Nat.le_of_mul_le_mul_left h (by omega)
end Strip

theorem widen {m K w v r : Nat} (h : w≤v) (u : Works m K w r) : Works m K v r := by
  classical
  obtain ⟨N,pos,op,ord,par,bnd,copies,leaf,merge,out,run⟩ := u
  have cap : 2^w ≤ 2^v := Nat.pow_le_pow_right (by decide) h
  let up : Fin (2^w) → Fin (2^v) := Fin.castLE cap
  let down : Fin (2^v) → Fin (2^w) := fun a => if h : a.val<2^w then ⟨a.val,h⟩ else 0
  have inv (a : Fin (2^w)) : down (up a)=a := by apply Fin.ext;simp [up,down,a.isLt]
  refine ⟨N,pos,op,ord,par,bnd,copies,fun j b => up (leaf j b),
    fun j l t => up (merge j (down l) (down t)),fun z => out (down z),?_⟩
  intro x
  obtain ⟨val,hv,ho⟩ := run x
  refine ⟨fun j => up (val j),?_,?_⟩
  · intro j
    have hj := hv j
    cases e : op j with
    | inl a => simp only [e] at hj ⊢;exact congrArg up hj
    | inr ab => obtain ⟨a,b⟩ := ab;simp only [e,inv] at hj ⊢;exact congrArg up hj
  · intro j root
    simpa only [inv] using ho j root

namespace Strip
abbrev Idx (n : Nat) := Fin (n+1)
def memory {n s m : Nat} (site : Idx n → Input m) (slot : Idx n → Fin s)
    (x : Input m → Bool) (k : Idx n) (l : Fin s) : Prop :=
  ∃ i ≤ k, slot i=l ∧ x (site i)=true ∧ ∀ j, i<j → j≤k → slot j≠l

theorem idxPrev {n : Nat} (k : Idx n) (nz : k.val≠0) (i : Idx n) :
    i≤prev k ↔ i<k := by change i.val≤k.val-1 ↔ i.val<k.val;omega

theorem memFirst {n s m : Nat} (site : Idx n → Input m) (slot : Idx n → Fin s)
    (x : Input m → Bool) (l : Fin s) :
    memory site slot x 0 l ↔ slot 0=l ∧ x (site 0)=true := by
  constructor
  · rintro ⟨i,le,h,t,_⟩
    have eq : i=0 := Fin.ext (by change i.val=0;change i.val≤0 at le;omega)
    subst i
    exact ⟨h,t⟩
  · rintro ⟨h,t⟩
    exact ⟨0,le_rfl,h,t,fun j a b => False.elim ((not_lt_of_ge b) a)⟩

theorem memNext {n s m : Nat} (site : Idx n → Input m) (slot : Idx n → Fin s)
    (x : Input m → Bool) (k : Idx n) (nz : k.val≠0) (l : Fin s) :
    memory site slot x k l ↔ if slot k=l then x (site k)=true else memory site slot x (prev k) l := by
  split
  next same =>
    constructor
    · rintro ⟨i,le,h,t,nxt⟩
      rcases lt_or_eq_of_le le with lt|eq
      · exact False.elim (nxt k lt le_rfl same)
      · simpa only [←eq] using t
    · intro t
      exact ⟨k,le_rfl,same,t,fun j a b => False.elim ((not_lt_of_ge b) a)⟩
  next diff =>
    constructor
    · rintro ⟨i,le,h,t,nxt⟩
      have lt : i<k := lt_of_le_of_ne le (fun e => diff (e ▸ h))
      exact ⟨i,(idxPrev k nz i).mpr lt,h,t,fun j a b => nxt j a ((idxPrev k nz j).mp b).le⟩
    · rintro ⟨i,le,h,t,nxt⟩
      refine ⟨i,((idxPrev k nz i).mp le).le,h,t,?_⟩
      intro j a b
      rcases lt_or_eq_of_le b with lt|rfl
      · exact nxt j a ((idxPrev k nz j).mpr lt)
      · exact diff

theorem priorValue {n s m : Nat} (site : Idx n → Input m) (slot : Idx n → Fin s)
    (x : Input m → Bool) (p k : Idx n) (lt : p<k)
    (live : ∀ j, p<j → j<k → slot j≠slot p) :
    memory site slot x (prev k) (slot p) ↔ x (site p)=true := by
  have nz : k.val≠0 := by change p.val<k.val at lt;omega
  constructor
  · rintro ⟨i,le,eq,h,nxt⟩
    rcases lt_trichotomy i p with low|rfl|hi
    · exact False.elim (nxt p low ((idxPrev k nz p).mpr lt) rfl)
    · exact h
    · exact False.elim (live i hi ((idxPrev k nz i).mp le) eq)
  · intro h
    exact ⟨p,(idxPrev k nz p).mpr lt,rfl,h,fun j a b => live j a ((idxPrev k nz j).mp b)⟩
end Strip

namespace Strip
abbrev State (s : Nat) := (Fin s → Bool) × (Bool → Bool)
noncomputable def encode (s : Nat) : State s ≃ Fin (2^(s+2)) :=
  (Fintype.equivFin _).trans (finCongr (by simp [State,Fintype.card_fun,pow_add]))
def tested {n m : Nat} (site : Idx n → Input m) (pred : Idx n → Finset (Idx n))
    (x : Input m → Bool) (k : Idx n) : Prop :=
  ∀ p ∈ pred k, x (site p)=true ∨ x (site k)=true
def allowed {n m : Nat} (site : Idx n → Input m) (pred : Idx n → Finset (Idx n))
    (x : Input m → Bool) (k : Idx n) (b : Bool) : Prop :=
  ∀ i ≤ k, (site i).1=b → tested site pred x i
theorem allowedStep {n m : Nat} (site : Idx n → Input m) (pred : Idx n → Finset (Idx n))
    (x : Input m → Bool) (k : Idx n) (nz : k.val≠0) (b : Bool) :
    allowed site pred x k b ↔ allowed site pred x (prev k) b ∧ ((site k).1=b → tested site pred x k) := by
  constructor
  · intro h
    exact ⟨fun i hi => h i ((idxPrev k nz i).mp hi).le,h k le_rfl⟩
  · rintro ⟨old,now⟩ i le hb
    rcases lt_or_eq_of_le le with lt|rfl
    · exact old i ((idxPrev k nz i).mpr lt) hb
    · exact now hb

theorem formula {n m K s : Nat} (site : Idx n → Input m) (slot : Idx n → Fin s)
    (pred : Idx n → Finset (Idx n)) (lim : n+1≤2*m^2+K)
    (count : ∀ v, let c := (Finset.univ.filter fun k => site k=v).card; 1≤c ∧ c≤2)
    (live : ∀ k p, p ∈ pred k → p<k ∧ ∀ j, p<j → j<k → slot j≠slot p)
    (sound : ∀ x, accepts x ↔ ∃ b, ∀ k, (site k).1=b → tested site pred x k) :
    Works m K (s+2) 2 := by
  classical
  let E := encode s
  let seed (t : Bool) : State s := (fun l => decide (slot 0=l ∧ t=true),fun _ => true)
  let step (k : Idx n) (a : State s) (t : Bool) : State s :=
    (fun l => if slot k=l then t else a.1 l,
     fun b => decide (a.2 b=true ∧ ((site k).1=b → ∀ p ∈ pred k, a.1 (slot p)=true ∨ t=true)))
  let hist (x : Input m → Bool) (k : Idx n) : State s :=
    (fun l => decide (memory site slot x k l),fun b => decide (allowed site pred x k b))
  let tag (b : Bool) : State s := (fun _ => false,fun _ => b)
  refine fromScan site lim count (fun b => E (tag b)) (fun z => (E.symm z).2 true) (by simp [tag])
    (fun t => E (seed t)) (fun k z t => E (step k (E.symm z) t)) (fun x k => E (hist x k)) ?_ ?_ (fun z => decide (∃ b, (E.symm z).2 b=true)) ?_
  · intro x
    apply congrArg E
    apply Prod.ext
    · funext l
      simp [hist,seed,memFirst]
    · funext b
      simp only [hist,seed,decide_eq_true_eq]
      intro i hi col p hp
      have le := (live i p hp).1
      exact False.elim (by change i.val≤0 at hi;change p.val < i.val at le;omega)
  · intro x k nz
    rw [Equiv.symm_apply_apply]
    apply congrArg E
    apply Prod.ext
    · funext l
      by_cases h : slot k=l
      · cases t : x (site k) <;> simp [hist,step,memNext site slot x k nz l,h,t]
      · simp [hist,step,memNext site slot x k nz l,h]
    · funext b
      simp only [hist,step,decide_eq_true_eq]
      apply decide_eq_decide.mpr
      rw [allowedStep site pred x k nz b]
      congr! 2
      unfold tested
      apply forall_congr'
      intro p
      apply forall_congr'
      intro hp
      have hl := live k p hp
      rw [priorValue site slot x p k hl.1 hl.2]
  · intro x
    simp only [Equiv.symm_apply_apply,hist,decide_eq_true_eq]
    rw [sound]
    apply exists_congr
    intro b
    constructor
    · exact fun h k => h k (Fin.le_last k)
    · exact fun h k _ => h k
end Strip

namespace Strip
abbrev cuts (m b : Nat) := (m-2)/b
abbrev Col (m b : Nat) := Fin (m+cuts m b)
abbrev Event (m b : Nat) := Bool × Fin m × Col m b
def block {m b : Nat} (e : Col m b) := e.val/(b+1)
def reg {m b : Nat} (e : Col m b) : Fin (b+1) :=
  ⟨e.val % (b+1),Nat.mod_lt _ (by omega)⟩
def column {m b : Nat} (e : Col m b) := block e*b+(reg e).val

theorem expanded {m b : Nat} (e : Col m b) : e.val = column e + block e := by
  have h := Nat.mod_add_div e.val (b+1)
  unfold column block reg
  dsimp only
  nlinarith

theorem blockBounds {m b : Nat} (hm : 2 ≤ m) (hb : 0<b) :
    cuts m b*b ≤ m-2 ∧ m-2 < (cuts m b+1)*b := by
  exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)⟩

theorem blockLe {m b : Nat} (hm : 2 ≤ m) (hb : 0<b) (e : Col m b) : block e≤cuts m b := by
  have cap := (blockBounds hm hb).2
  have hi := e.isLt
  change e.val < m+cuts m b at hi
  unfold block
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<b+1)).mpr
  nlinarith [Nat.sub_add_cancel hm]

theorem columnLt {m b : Nat} (hm : 2 ≤ m) (hb : 0<b) (e : Col m b) : column e < m := by
  have h := blockLe hm hb e
  rcases lt_or_eq_of_le h with lt|eq
  · have bd := Nat.mul_le_mul_right b (Nat.succ_le_of_lt lt)
    have cap := (blockBounds hm hb).1
    have loc := (reg e).isLt
    unfold column
    nlinarith [Nat.sub_add_cancel hm]
  · have dec := expanded e
    have hi := e.isLt
    change e.val < m+cuts m b at hi
    omega

def mkCol {m b : Nat} (c : Fin m) (q : Nat) (hq : q≤cuts m b) : Col m b :=
  ⟨c.val+q,by have := c.isLt;omega⟩

theorem mkBlock {m b : Nat} (c : Fin m) (q : Nat) (hq : q≤cuts m b)
    (lo : q*b≤c.val) (hi : c.val≤q*b+b) : block (mkCol c q hq)=q := by
  change (c.val+q)/(b+1)=q
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<b+1)).mpr
    nlinarith
  · apply (Nat.le_div_iff_mul_le (by omega : 0<b+1)).mpr
    nlinarith
theorem mkColumn {m b : Nat} (c : Fin m) (q : Nat) (hq : q≤cuts m b)
    (lo : q*b≤c.val) (hi : c.val≤q*b+b) : column (mkCol c q hq)=c.val := by
  have h := expanded (mkCol c q hq)
  rw [mkBlock c q hq lo hi] at h
  change c.val+q=_ at h
  omega

theorem chooseBlock {m b : Nat} (hm : 2 ≤ m) (hb : 0<b) (c : Fin m) :
    ∃ q, q≤cuts m b ∧ q*b≤c.val ∧ c.val≤q*b+b := by
  let q := min (c.val/b) (cuts m b)
  refine ⟨q,min_le_right _ _,le_trans (Nat.mul_le_mul_right b (min_le_left _ _)) (Nat.div_mul_le_self _ _),?_⟩
  have cq := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (c.val/b))
  have cap := (blockBounds hm hb).2
  have hc := c.isLt
  dsimp [q]
  rcases le_total (c.val/b) (cuts m b) with le|le
  · rw [min_eq_left le];nlinarith
  · rw [min_eq_right le];nlinarith [Nat.sub_add_cancel hm]

def gridSite {m b : Nat} (hm : 2 ≤ m) (hb : 0<b) (a : Event m b) : Input m :=
  (a.1,a.2.1,⟨column a.2.2,columnLt hm hb _⟩)

abbrev Key := Bool ×ₗ (Nat ×ₗ (Nat ×ₗ Nat))
def key {m b : Nat} (a : Event m b) : Key :=
  toLex (a.1,toLex (block a.2.2,toLex (a.2.1.val,(reg a.2.2).val)))
theorem keyInj {m b : Nat} : Function.Injective (@key m b) := by
  rintro ⟨d,r,e⟩ ⟨f,t,g⟩ eq
  change (d,(block e,(r.val,(reg e).val)))=(f,(block g,(t.val,(reg g).val))) at eq
  obtain ⟨rfl,blk,row,sl⟩ := (by simpa only [Prod.mk.injEq] using eq :
      d=f ∧ block e=block g ∧ r.val=t.val ∧ (reg e).val=(reg g).val)
  have er : e=g := by
    apply Fin.ext
    rw [expanded e,expanded g]
    simp [column,blk,sl]
  rw [Fin.ext row,er]

theorem rankBy {A O : Type} [Fintype A] [LinearOrder O] {len : Nat}
    (f : A → O) (inj : Function.Injective f) (card : Fintype.card A=len) :
    ∃ rank : A ≃ Fin len, ∀ a b, rank a<rank b ↔ f a<f b := by
  letI : LinearOrder A := LinearOrder.lift' f inj
  let ord := Fintype.orderIsoFinOfCardEq A card
  exact ⟨ord.symm.toEquiv,fun a b => ord.symm.lt_iff_lt⟩
end Strip

namespace Strip
theorem rangeBlock {m b : Nat} (hb : 0<b) (e : Col m b) :
    block e≤column e/b ∧ column e/b≤block e+1 := by
  have sl := (reg e).isLt
  constructor
  · apply (Nat.le_div_iff_mul_le hb).mpr
    simp [column]
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    unfold column
    nlinarith

theorem counts {m b n : Nat} (hm : 2 ≤ m) (hb : 0<b) (rank : Event m b ≃ Idx n)
    (v : Input m) :
    let c := (Finset.univ.filter fun k => gridSite hm hb (rank.symm k)=v).card
    1≤c ∧ c≤2 := by
  classical
  rcases v with ⟨d,r,c⟩
  let f (k : Idx n) := block (rank.symm k).2.2
  let v : Input m := (d,r,c)
  let hits := Finset.univ.filter (fun k => gridSite hm hb (rank.symm k)=v)
  change 1≤hits.card ∧ hits.card≤2
  have details {k : Idx n} (h : k ∈ hits) :
      (rank.symm k).1=d ∧ (rank.symm k).2.1=r ∧ column (rank.symm k).2.2=c.val := by
    have hh := (Finset.mem_filter.mp h).2
    change (_,_,_)=(d,r,c) at hh
    exact ⟨congrArg Prod.fst hh,congrArg (fun z : Input m => z.2.1) hh,
      congrArg (fun z : Input m => z.2.2.val) hh⟩
  constructor
  · obtain ⟨q,hq,lo,hi⟩ := chooseBlock hm hb c
    let e := mkCol c q hq
    apply Finset.card_pos.mpr
    refine ⟨rank (d,r,e),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simp only [Equiv.symm_apply_apply]
    exact Prod.ext rfl (Prod.ext rfl (Fin.ext (mkColumn c q hq lo hi)))
  · apply le_trans _ (Finset.card_le_two (a:=c.val/b) (b:=c.val/b-1))
    apply Finset.card_le_card_of_injOn f
    · intro k hk
      obtain ⟨_,_,h⟩ := details hk
      have bounds := rangeBlock hb (rank.symm k).2.2
      rw [h] at bounds
      change f k ∈ ({c.val/b,c.val/b-1} : Finset Nat)
      simp only [Finset.mem_insert,Finset.mem_singleton]
      dsimp [f]
      omega
    · intro i hi j hj eq
      obtain ⟨di,ri,ci⟩ := details hi
      obtain ⟨dj,rj,cj⟩ := details hj
      apply rank.symm.injective
      apply Prod.ext (di.trans dj.symm)
      apply Prod.ext (ri.trans rj.symm)
      apply Fin.ext
      rw [expanded,expanded,ci,cj]
      exact congrArg (c.val+·) eq

def neighboring {m b : Nat} (p k : Event m b) : Prop :=
  p.1=k.1 ∧ block p.2.2=block k.2.2 ∧
    ((p.2.1=k.2.1 ∧ (reg p.2.2).val+1=(reg k.2.2).val) ∨
     (p.2.1.val+1=k.2.1.val ∧ (reg p.2.2).val=(reg k.2.2).val))
theorem keyLess {m b : Nat} (p k : Event m b) :
    key p<key k ↔ p.1<k.1 ∨ p.1=k.1 ∧
      (block p.2.2<block k.2.2 ∨ block p.2.2=block k.2.2 ∧
       (p.2.1.val < k.2.1.val ∨ p.2.1.val=k.2.1.val ∧ (reg p.2.2).val<(reg k.2.2).val)) := by
  simp [key,Prod.Lex.toLex_lt_toLex]

theorem lastWriter {m b : Nat} (p k : Event m b) (edge : neighboring p k) :
    key p<key k ∧ ∀ j : Event m b, key p<key j → key j<key k → reg j.2.2≠reg p.2.2 := by
  rcases edge with ⟨bank,q,horiz|vert⟩
  · obtain ⟨r,inc⟩ := horiz
    constructor
    · apply (keyLess p k).mpr
      exact Or.inr ⟨bank,Or.inr ⟨q,Or.inr ⟨congrArg Fin.val r,by omega⟩⟩⟩
    · intro j lo hi eq
      have lo' := (keyLess p j).mp lo
      have hi' := (keyLess j k).mp hi
      have r' := congrArg Fin.val r
      have s' := congrArg Fin.val eq
      grind
  · obtain ⟨inc,s⟩ := vert
    constructor
    · apply (keyLess p k).mpr
      exact Or.inr ⟨bank,Or.inr ⟨q,Or.inl (by omega)⟩⟩
    · intro j lo hi eq
      have lo' := (keyLess p j).mp lo
      have hi' := (keyLess j k).mp hi
      have s' := congrArg Fin.val eq
      grind

theorem edgeGrid {m b : Nat} (hm : 2 ≤ m) (hb : 0<b) (p k : Event m b) (edge : neighboring p k) :
    (gridSite hm hb p).1=(gridSite hm hb k).1 ∧ forward (gridSite hm hb p).2 (gridSite hm hb k).2 := by
  obtain ⟨bank,q,h|h⟩ := edge
  · refine ⟨bank,Or.inl ⟨h.1,?_⟩⟩
    change block p.2.2*b+(reg p.2.2).val+1=block k.2.2*b+(reg k.2.2).val
    rw [q, Nat.add_assoc,h.2]
  · refine ⟨bank,Or.inr ⟨?_,h.1⟩⟩
    apply Fin.ext
    change block p.2.2*b+(reg p.2.2).val=block k.2.2*b+(reg k.2.2).val
    rw [q,h.2]
end Strip

namespace Strip
theorem mkSite {m b : Nat} (hm : 2 ≤ m) (hb : 0<b) (d : Bool) (r c : Fin m)
    (q : Nat) (hq : q≤cuts m b) (lo : q*b≤c.val) (hi : c.val≤q*b+b) :
    gridSite hm hb (d,r,mkCol c q hq)=(d,r,c) :=
  Prod.ext rfl (Prod.ext rfl (Fin.ext (mkColumn c q hq lo hi)))

theorem edgeOccurs {m b : Nat} (hm : 2 ≤ m) (hb : 0<b) (d : Bool)
    (u v : Grid m) (edge : forward u v) :
    ∃ p k : Event m b, neighboring p k ∧ gridSite hm hb p=(d,u) ∧ gridSite hm hb k=(d,v) := by
  rcases u with ⟨r,c⟩
  rcases v with ⟨t,e⟩
  rcases edge with ⟨row,inc⟩|⟨col,inc⟩
  · change r=t at row
    change c.val+1=e.val at inc
    subst t
    let q := c.val/b
    have hq : q≤cuts m b := Nat.div_le_div_right (by have := e.isLt;omega : c.val ≤ m-2)
    have lc : q*b≤c.val := Nat.div_mul_le_self _ _
    have lt : c.val<(q+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self q)
    have hc : c.val≤q*b+b := by nlinarith
    have le : q*b≤e.val := by omega
    have he : e.val≤q*b+b := by nlinarith
    let a := mkCol c q hq
    let z := mkCol e q hq
    have qa : block a=q := mkBlock c q hq lc hc
    have qz : block z=q := mkBlock e q hq le he
    have ca := mkColumn c q hq lc hc
    have cz := mkColumn e q hq le he
    change block a*b+(reg a).val=c.val at ca
    change block z*b+(reg z).val=e.val at cz
    rw [qa] at ca
    rw [qz] at cz
    exact ⟨(d,r,a),(d,r,z),⟨rfl,qa.trans qz.symm,Or.inl ⟨rfl,by change (reg a).val+1=(reg z).val;omega⟩⟩,
      mkSite hm hb d r c q hq lc hc,mkSite hm hb d r e q hq le he⟩
  · change c=e at col
    change r.val+1=t.val at inc
    subst e
    obtain ⟨q,hq,lo,hi⟩ := chooseBlock hm hb c
    let a := mkCol c q hq
    exact ⟨(d,r,a),(d,t,a),⟨rfl,rfl,Or.inr ⟨inc,rfl⟩⟩,
      mkSite hm hb d r c q hq lo hi,mkSite hm hb d t c q hq lo hi⟩

theorem general (m K : Nat) (hm : 2 ≤ m) : Works m K (6*scale m K) 2 := by
  classical
  let b := span m K
  have hs : 0<scale m K := by unfold scale;positivity
  have hb : 0<b := by dsimp [b,span];positivity
  let num := 2*m*(m+cuts m b)
  have positive : 0<num := by dsimp [num];positivity
  let n := num-1
  have total : n+1=num := by dsimp [n];omega
  have card : Fintype.card (Event m b)=n+1 := by
    rw [total]
    simp [Event,Col,num,mul_assoc]
  obtain ⟨rank,order⟩ := rankBy (@key m b) keyInj card
  let site (k : Idx n) := gridSite hm hb (rank.symm k)
  let slot (k : Idx n) := reg (rank.symm k).2.2
  let pred (k : Idx n) := Finset.univ.filter (fun p : Idx n => neighboring (rank.symm p) (rank.symm k))
  have ord (p k : Idx n) : p<k ↔ key (rank.symm p)<key (rank.symm k) := by
    simpa only [Equiv.apply_symm_apply] using order (rank.symm p) (rank.symm k)
  apply widen (w:=b+1+2)
  · change 3*scale m K+1+2≤6*scale m K
    omega
  apply formula site slot pred
  · rw [total]
    have h := budget m K hm
    change 2*m*cuts m b≤K at h
    dsimp [num]
    nlinarith
  · exact counts hm hb rank
  · intro k p hp
    have h := lastWriter _ _ (Finset.mem_filter.mp hp).2
    exact ⟨(ord p k).mpr h.1,fun j lo hi => h.2 _ ((ord p j).mp lo) ((ord j k).mp hi)⟩
  · intro x
    constructor
    · rintro ⟨d,cover⟩
      refine ⟨d,?_⟩
      intro k hd p hp
      have link := edgeGrid hm hb _ _ (Finset.mem_filter.mp hp).2
      have cur : (d,(site k).2)=site k := Prod.ext hd.symm rfl
      have past : (d,(site p).2)=site p := Prod.ext (link.1.trans hd).symm rfl
      have ok := cover (site p).2 (site k).2 link.2
      rwa [past,cur] at ok
    · rintro ⟨d,h⟩
      refine ⟨d,?_⟩
      intro u v edge
      obtain ⟨p,k,adj,sp,sk⟩ := edgeOccurs hm hb d u v edge
      have pr : site (rank p)=(d,u) := by simpa [site] using sp
      have cu : site (rank k)=(d,v) := by simpa [site] using sk
      have mem : rank p ∈ pred (rank k) := by simpa [pred] using adj
      have ok := h (rank k) (by rw [cu]) (rank p) mem
      rwa [pr,cu] at ok
end Strip

end Chain
end PEqualNP.Outside.L_lib_3163

open PEqualNP.Outside.L_lib_3163 PEqualNP.Outside.L_lib_3163.Tree in
theorem PEqualNP.Outside.L_lib_3163 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m K : Nat, 2 ≤ m →
  let V := Fin m × Fin m
  let X := Bool × V
  let adj := fun (v t : V) =>
    (v.1=t.1 ∧ v.2.val+1=t.2.val) ∨ (v.2=t.2 ∧ v.1.val+1=t.1.val)
  let accept := fun (x : X → Bool) =>
    ∃ b : Bool, ∀ v t : V, adj v t → x (b,v)=true ∨ x (b,t)=true
  let works := fun (w repeats : Nat) =>
    let Z := Fin (2^w)
    ∃ N : Nat, 0 < N ∧ ∃ op : Fin N → X ⊕ (Fin N × Fin N),
      (∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) ∧
      (∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
        (if i.val+1=N then 0 else 1)) ∧
      (Finset.univ.filter (fun j => ∃ v, op j = Sum.inl v)).card ≤ 2*m^2+K ∧
      (∀ v : X, let count := (Finset.univ.filter (fun j => op j = Sum.inl v)).card
                1 ≤ count ∧ count ≤ repeats) ∧
      ∃ (leaf : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z) (out : Z → Bool),
        ∀ x : X → Bool, ∃ val : Fin N → Z,
          (∀ j, val j = Sum.elim (fun v => leaf j (x v))
            (fun ab => merge j (val ab.1) (val ab.2)) (op j)) ∧
          ∀ j, j.val+1=N → (out (val j)=true ↔ accept x)
  let scale := 1+m^2/(m+K)
  (∀ w, works w (2*m^2+K) → scale ≤ 104*w) ∧
    works (6*scale) 2 ∧ (2*m^2 ≤ K → works 2 2)) := by
  classical
  intro m K hm V X adj accept works scale
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have connected : adj (a,a) (a,b) := Or.inl ⟨rfl,rfl⟩
  have yes : accept (fun _ => true) := ⟨false,fun _ _ _ => Or.inl rfl⟩
  have no : ¬accept (fun _ => false) := by
    rintro ⟨color,h⟩
    rcases h (a,a) (a,b) connected with h|h <;> contradiction
  have positive : ∀ w r, works w r → 1≤w := by
    intro w r hw
    by_contra! zero
    have weq : w=0 := by omega
    subst w
    obtain ⟨N,Npos,op,ordered,parents,limit,copies,leaf,merge,out,eval⟩ := hw
    let root : Fin N := ⟨N-1,by omega⟩
    have atRoot : root.val+1=N := by dsimp [root];omega
    obtain ⟨v,_,vout⟩ := eval (fun _ => true)
    obtain ⟨u,_,uout⟩ := eval (fun _ => false)
    have eq : v root = u root := by apply Fin.ext; have hv := (v root).isLt; have hu := (u root).isLt; simp only [pow_zero] at hv hu; omega
    have accepted := (vout root atRoot).mpr yes
    rw [eq] at accepted
    exact no ((uout root atRoot).mp accepted)
  constructor
  · intro w h
    have nonzero := positive _ _ h
    by_cases small : scale ≤ 104
    · omega
    · by_contra! undersized
      change 104*w < 1+m^2/(m+K) at undersized
      have ⟨fits,room⟩ := PEqualNP.Outside.L_lib_3163.tileSizes m K w hm nonzero undersized
      obtain ⟨N,npos,op,ordered,parents,limit,copies,leaf,merge,out,sem⟩ := h
      let D := PEqualNP.Outside.L_lib_3163.repeated op
      have db : D.card ≤ K := PEqualNP.Outside.L_lib_3163.repeatBudget op (by convert limit using 2 <;> congr!) (fun v => by unfold PEqualNP.Outside.L_lib_3163.fiber; convert (copies v).1 using 2 <;> congr!)
      let q := 6*w+1
      let side := 12*w+2
      have enough : D.card < (side-q+1)*(m/side)^2 := by
        have eq : side-q+1=6*w+2 := by dsimp [side,q];omega
        rw [eq]
        exact lt_of_le_of_lt db room
      obtain ⟨rows,cols,nrows,ncols,clean,matching⟩ :=
        PEqualNP.Outside.L_lib_3163.Tile.fixedSites (show q ≤ side by dsimp [q,side];omega) D enough
      have noEncoding (S : Finset V) (low : q^2 ≤ 3*((rows ×ˢ cols) ∩ S).card)
          (high : 3*((rows ×ˢ cols) ∩ S).card ≤ 2*q^2) :
          ∃ e, ∃ p : Bool × Fin e → V, Function.Injective p ∧
            (∀ t, p t ∉ D ∧ (p t ∈ S ↔ t.1=true)) ∧
            ¬∃ (msg : Finset (Fin e) → Fin (2^w)) (readout : Fin (2^w) → Fin e → Bool),
              ∀ A t, readout (msg A) t=true ↔ PEqualNP.Outside.L_lib_3163.accepts (PEqualNP.Outside.L_lib_3163.experiment p A t) := by
        obtain ⟨e,big,p,inj,pos,induced⟩ := matching S low high
        refine ⟨e,p,inj,pos,?_⟩
        rintro ⟨msg,readout,factors⟩
        have sym (x y : V) :
            (PEqualNP.Outside.L_lib_3163.forward x y ∨ PEqualNP.Outside.L_lib_3163.forward y x) ↔
              PEqualNP.Outside.L_lib_3163.Tile.adj x y := by
          simp only [PEqualNP.Outside.L_lib_3163.forward,PEqualNP.Outside.L_lib_3163.Tile.adj,
            PEqualNP.Outside.L_lib_3163.Tile.adjacentIndex]
          grind
        have cap := PEqualNP.Outside.L_lib_3163.messagesNeeded p (fun a b => (sym _ _).trans (induced a b)) msg readout factors
        dsimp [q] at big
        omega
      let root : Fin N := ⟨N-1,by omega⟩
      let R := PEqualNP.Outside.L_lib_3163.Tree.edge op
      have rise {i j : Fin N} (ij : R i j) : i.val<j.val := by
        obtain ⟨a,b,ab,rfl|rfl⟩ := ij
        · exact (ordered j _ _ ab).1
        · exact (ordered j _ _ ab).2.1
      have parentCount (i : Fin N) :
          (Finset.univ.filter (fun j => R i j)).card=(if i.val+1=N then 0 else 1) := by
        convert parents i using 2 <;> congr!
      have det {i j k : Fin N} (ij : R i j) (ik : R i k) : j=k := by
        have count := parentCount i
        have small : (Finset.univ.filter (fun j => R i j)).card ≤ 1 := by split at count <;> omega
        exact Finset.card_le_one_iff.mp small (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ij⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ik⟩)
      have reach (i : Fin N) := PEqualNP.Outside.L_lib_3163.Tree.toRoot (R:=R) rise root (by
        intro k ne
        have nr : k.val+1≠N := by intro z;apply ne;apply Fin.ext;dsimp [root];omega
        have count := parentCount k
        rw [if_neg nr] at count
        obtain ⟨j,mj⟩ := Finset.card_pos.mp (show 0<(Finset.univ.filter (fun j => R k j)).card by omega)
        exact ⟨j,(Finset.mem_filter.mp mj).2⟩) i
      have hasLeaf (v : V) : ∃ j, op j=Sum.inl (true,v) := by
        have c : 1 ≤ (Finset.univ.filter (fun j => op j=Sum.inl (true,v))).card := by
          convert (copies (true,v)).1 using 2 <;> congr!
        obtain ⟨j,hj⟩ := Finset.card_pos.mp c
        exact ⟨j,(Finset.mem_filter.mp hj).2⟩
      choose rep label using hasLeaf
      obtain ⟨node,low,high⟩ := PEqualNP.Outside.L_lib_3163.Tree.siteCut op ordered det root reach rep label
        (rows ×ˢ cols) (by rw [Finset.card_product,nrows,ncols,pow_two]) (by dsimp [q];omega)
      obtain ⟨e,p,inj,sites,unencodable⟩ := noEncoding _ low high
      apply unencodable
      by_cases empty : IsEmpty (Fin e)
      · letI := empty
        exact ⟨fun _ => 0,fun _ t => isEmptyElim t,fun _ t => isEmptyElim t⟩
      have nonempty : Nonempty (Fin e) := not_isEmpty_iff.mp empty
      let origin := Classical.choice nonempty
      choose values eqs result using sem
      have norm (x : X → Bool) (j : Fin N) : values x j =
          Tree.step leaf merge x (values x) j (op j) := by
        have e := eqs x j
        cases h : op j with
        | inl t => simpa [h,Tree.step] using e
        | inr ab => obtain ⟨a,b⟩ := ab;simpa [h,Tree.step] using e
      let env := experiment p
      let val := fun A t => values (env A t)
      let belowNode (j : Fin N) := Relation.ReflTransGen R j node
      have occurrence (a : Bool × Fin e) (j : Fin N) (hj : op j=Sum.inl (true,p a)) : j=rep (p a) := by
        have notRep := (sites a).1
        have card : (fiber op (true,p a)).card ≤ 1 := by
          by_contra! big
          exact notRep (Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩)
        exact Finset.card_le_one_iff.mp card
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,label _⟩)
      have side (a : Bool × Fin e) : belowNode (rep (p a)) ↔ a.1=true := by
        simpa [siteSet,belowNode,R] using (sites a).2
      have inside (A : Finset (Fin e)) (t : Fin e) : val A origin node=val A t node := by
        apply congrValue op leaf merge ordered (env A origin) (env A t) (values (env A origin)) (values (env A t)) (norm (env A origin)) (norm (env A t))
          belowNode (fun _ => False) (by simp)
        · intro j z hj _ opj
          apply experimentInside
          intro i zi
          subst z
          have which := occurrence (false,i) j opj
          rw [which] at hj
          exact Bool.noConfusion ((side (false,i)).mp hj)
        · intro j a b hj _ eq
          exact ⟨hj.head (show R a j from ⟨a,b,eq,Or.inl rfl⟩),
            hj.head (show R b j from ⟨a,b,eq,Or.inr rfl⟩)⟩
        · exact .refl
      let msg := fun A => val A origin node
      have outside (A B : Finset (Fin e)) (t : Fin e) (same : msg A=msg B) :
          val A t root=val B t root := by
        let zone (j : Fin N) := j=node ∨ ¬ belowNode j
        apply congrValue op leaf merge ordered (env A t) (env B t) (values (env A t)) (values (env B t)) (norm (env A t)) (norm (env B t))
          zone (fun j => j=node)
        · intro j _ eq
          subst j
          exact (inside A t).symm.trans (same.trans (inside B t))
        · intro j z hj notNode opj
          apply experimentOutside
          intro i zi
          subst z
          have which := occurrence (true,i) j opj
          apply hj.resolve_left notNode
          rw [which]
          exact (side (true,i)).mpr rfl
        · intro j a b hj notNode eq
          have no := hj.resolve_left notNode
          exact ⟨childSide (R:=R) (j:=node) det (show R a j from ⟨a,b,eq,Or.inl rfl⟩) no,
            childSide (R:=R) (j:=node) det (show R b j from ⟨a,b,eq,Or.inr rfl⟩) no⟩
        · apply or_iff_not_imp_left.mpr
          intro ne reaches
          apply ne
          exact Fin.ext (Nat.le_antisymm (pathLe rise reaches) (pathLe rise (reach node)))
      have outOK (A : Finset (Fin e)) (t : Fin e) :
          out (val A t root)=true ↔ accepts (env A t) := by
        exact result _ root (by dsimp [root];omega)
      refine ⟨msg,fun z t => decide (∃ B, msg B=z ∧ accepts (env B t)),?_⟩
      intro A t
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨B,eq,hb⟩
        apply (outOK A t).mp
        rw [←outside B A t eq]
        exact (outOK B t).mpr hb
      · exact fun h => ⟨A,rfl,h⟩
  · have bridge (w : Nat) (u : Chain.Works m K w 2) : works w 2 := by
      obtain ⟨N,pos,op,order,parent,limit,copies,leaf,merge,out,compute⟩ := u
      refine ⟨N,pos,op,order,?_,?_,?_,leaf,merge,out,?_⟩
      · intro i;convert parent i using 2 <;> congr!
      · convert limit using 2 <;> congr!
      · intro v;convert copies v using 2 <;> congr!
      · intro x
        obtain ⟨val,eqs,ok⟩ := compute x
        refine ⟨val,?_,ok⟩
        intro j
        have eq := eqs j
        cases h : op j with
        | inl t => simpa [h] using eq
        | inr ab => obtain ⟨a,b⟩ := ab;simpa [h] using eq
    constructor
    · exact bridge _ (Chain.Strip.general m K hm)
    · exact fun high => bridge _ (Chain.Layout.wideBudget m K hm high)
