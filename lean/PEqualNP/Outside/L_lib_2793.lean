import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2793_aux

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

end PEqualNP.Outside.L_lib_2793_aux

open PEqualNP.Outside.L_lib_2793_aux in

theorem PEqualNP.Outside.L_lib_2793 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m s q : Nat, 2 ≤ q → q ≤ s → s ≤ m →
  let X := Fin m × Fin m
  let adj := fun (v w : X) =>
    (v.1 = w.1 ∧ (v.2.val+1=w.2.val ∨ w.2.val+1=v.2.val)) ∨
    (v.2 = w.2 ∧ (v.1.val+1=w.1.val ∨ w.1.val+1=v.1.val))
  ∀ D : Finset X, D.card < (s-q+1)*(m/s)^2 →
    ∃ rows cols : Finset (Fin m), rows.card=q ∧ cols.card=q ∧
      Disjoint (rows ×ˢ cols) D ∧
      ∀ S : Finset X,
        let a := ((rows ×ˢ cols) ∩ S).card
        q^2 ≤ 3*a → 3*a ≤ 2*q^2 →
        ∃ e : Nat, q ≤ 6*e ∧ ∃ ends : Bool × Fin e → X,
          Function.Injective ends ∧
          (∀ p, ends p ∉ D ∧ (ends p ∈ S ↔ p.1 = true)) ∧
          ∀ p t, adj (ends p) (ends t) ↔ p.2=t.2 ∧ p.1≠t.1 := by
  dsimp only
  intro m s q hq hqs hsm D sparse
  convert fixedSites hqs D sparse using 1 <;>
    simp only [hasMatching,adj,adjacentIndex] <;> congr!
