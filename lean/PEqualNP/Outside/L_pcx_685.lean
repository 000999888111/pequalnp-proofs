import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_pcx_685_aux

open Finset

abbrev Hue := ZMod 3
abbrev Face (V : Type) := V→Hue
abbrev Word (n : ℕ) := Face (Fin n)
abbrev Network (A B P : Type) := (A⊕B)⊕P
abbrev Typed {P : Type} (region : P→Fin 3) (z : Fin 3) := {p : P // region p=z}

def allThree (q : Fin 3) : q=0 ∨ q=1 ∨ q=2 := by fin_cases q <;> decide

def sideOf {A B P : Type} (region : P→Fin 3) : Network A B P→Fin 3
  | Sum.inl (Sum.inl _) => 1
  | Sum.inl (Sum.inr _) => 2
  | Sum.inr u => region u

def colorGlue {P : Type} (region : P→Fin 3)
    (z : Face (Typed region 0)) (l : Face (Typed region 1)) (r : Face (Typed region 2))
    (u : P) : Hue :=
  if h : region u=0 then z ⟨u,h⟩
  else if h' : region u=1 then l ⟨u,h'⟩
  else r ⟨u,by
    rcases allThree (region u) with a|a|a
    · exact (h a).elim
    · exact (h' a).elim
    · exact a⟩

theorem glue0 {P : Type} (region : P→Fin 3) (u : Typed region 0)
    (z : Face (Typed region 0)) (l : Face (Typed region 1)) (r : Face (Typed region 2)) :
    colorGlue region z l r u.val=z u := by simp [colorGlue,u.property]

theorem glue1 {P : Type} (region : P→Fin 3) (u : Typed region 1)
    (z : Face (Typed region 0)) (l : Face (Typed region 1)) (r : Face (Typed region 2)) :
    colorGlue region z l r u.val=l u := by simp [colorGlue,u.property]

theorem glue2 {P : Type} (region : P→Fin 3) (u : Typed region 2)
    (z : Face (Typed region 0)) (l : Face (Typed region 1)) (r : Face (Typed region 2)) :
    colorGlue region z l r u.val=r u := by simp [colorGlue,u.property]

def splitColors {P : Type} (region : P→Fin 3) :
    (Face (Typed region 0) × Face (Typed region 1) × Face (Typed region 2)) ≃ Face P where
  toFun := fun p => colorGlue region p.1 p.2.1 p.2.2
  invFun := fun f => (fun t => f t.val,fun t => f t.val,fun t => f t.val)
  left_inv := by
    rintro ⟨z,l,r⟩
    exact Prod.ext (funext fun u => glue0 region u z l r)
      (Prod.ext (funext fun u => glue1 region u z l r) (funext fun u => glue2 region u z l r))
  right_inv := by
    intro f
    funext u
    simp only [colorGlue]
    split_ifs <;> rfl

def networkColor {A B P : Type} (x : Face A) (y : Face B) (v : Face P) : Face (Network A B P) :=
  Sum.elim (Sum.elim x y) v

def legal {A : Type} (G : SimpleGraph A) (f : Face A) :=
  ∀ x y, G.Adj x y → f x≠f y

def legalHalf {A B P : Type} (G : SimpleGraph (Network A B P))
    (region : P→Fin 3) (s : Fin 3) (f : Face (Network A B P)) :=
  ∀ x y, G.Adj x y → sideOf region x≠s → sideOf region y≠s → f x≠f y

theorem sameLeft {A B P : Type} (region : P→Fin 3)
    (x : Face A) (y : Face B) (z : Face (Typed region 0))
    (l : Face (Typed region 1)) (r : Face (Typed region 2)) (v : Network A B P)
    (ne : sideOf region v≠2) :
    networkColor x y (colorGlue region z l r) v =
      networkColor x (0:Face B) (colorGlue region z l 0) v := by
  rcases v with ((a|b)|p)
  · rfl
  · exact (ne rfl).elim
  · change colorGlue region z l r p=colorGlue region z l 0 p
    rcases allThree (region p) with h|h|h
    · exact Eq.trans (glue0 region ⟨p,h⟩ _ _ _) (glue0 region ⟨p,h⟩ _ _ _).symm
    · exact Eq.trans (glue1 region ⟨p,h⟩ _ _ _) (glue1 region ⟨p,h⟩ _ _ _).symm
    · exact (ne h).elim

theorem sameRight {A B P : Type} (region : P→Fin 3)
    (x : Face A) (y : Face B) (z : Face (Typed region 0))
    (l : Face (Typed region 1)) (r : Face (Typed region 2)) (v : Network A B P)
    (ne : sideOf region v≠1) :
    networkColor x y (colorGlue region z l r) v =
      networkColor (0:Face A) y (colorGlue region z 0 r) v := by
  rcases v with ((a|b)|p)
  · exact (ne rfl).elim
  · rfl
  · change colorGlue region z l r p=colorGlue region z 0 r p
    rcases allThree (region p) with h|h|h
    · exact Eq.trans (glue0 region ⟨p,h⟩ _ _ _) (glue0 region ⟨p,h⟩ _ _ _).symm
    · exact (ne h).elim
    · exact Eq.trans (glue2 region ⟨p,h⟩ _ _ _) (glue2 region ⟨p,h⟩ _ _ _).symm

theorem legalSplit {A B P : Type} (G : SimpleGraph (Network A B P)) (region : P→Fin 3)
    (sep : ∀ u v, G.Adj u v → sideOf region u=1 → sideOf region v≠2)
    (x : Face A) (y : Face B) (z : Face (Typed region 0)) (l : Face (Typed region 1)) (r : Face (Typed region 2)) :
    legal G (networkColor x y (colorGlue region z l r)) ↔
      legalHalf G region 2 (networkColor x (0:Face B) (colorGlue region z l 0)) ∧
      legalHalf G region 1 (networkColor (0:Face A) y (colorGlue region z 0 r)) := by
  constructor
  · intro h
    constructor
    · intro u v e a b
      rw [← sameLeft _ _ _ _ _ _ _ a,← sameLeft _ _ _ _ _ _ _ b]
      exact h _ _ e
    · intro u v e a b
      rw [← sameRight _ _ _ _ _ _ _ a,← sameRight _ _ _ _ _ _ _ b]
      exact h _ _ e
  · rintro ⟨hl,hr⟩ u v e
    by_cases U : sideOf region u=1
    · have a : sideOf region u≠2 := by rw [U]; decide
      have b := sep u v e U
      rw [sameLeft _ _ _ _ _ _ _ a,sameLeft _ _ _ _ _ _ _ b]
      exact hl _ _ e a b
    by_cases V : sideOf region v=1
    · have a := sep v u (G.symm.symm _ _ e) V
      have b : sideOf region v≠2 := by rw [V]; decide
      rw [sameLeft _ _ _ _ _ _ _ a,sameLeft _ _ _ _ _ _ _ b]
      exact hl _ _ e a b
    · rw [sameRight _ _ _ _ _ _ _ U,sameRight _ _ _ _ _ _ _ V]
      exact hr _ _ e U V

noncomputable def admissibleColors {A : Type} [Fintype A] [DecidableEq A] (C : Face A→Prop) : Finset (Face A) :=
  @Finset.filter _ C (Classical.decPred C) univ

theorem memb {A : Type} [Fintype A] [DecidableEq A] {C : Face A→Prop} (v : Face A) :
    v∈admissibleColors C ↔ C v := by simp [admissibleColors]

theorem countSeparation {A B P : Type} [Fintype P] [DecidableEq P]
    (G : SimpleGraph (Network A B P)) (region : P→Fin 3)
    (sep : ∀ u v, G.Adj u v → sideOf region u=1 → sideOf region v≠2) :
    ∃ (L : Face A → Face (Typed region 0)→ℕ) (R : Face (Typed region 0) → Face B→ℕ),
      ∀ x y,(admissibleColors (fun v => legal G (networkColor x y v))).card =
        ∑ z : Face (Typed region 0),L x z*R z y := by
  classical
  let LE (x : Face A) (z : Face (Typed region 0)) := admissibleColors
    (fun l : Face (Typed region 1) => legalHalf G region 2 (networkColor x (0:Face B) (colorGlue region z l 0)))
  let RE (z : Face (Typed region 0)) (y : Face B) := admissibleColors
    (fun r : Face (Typed region 2) => legalHalf G region 1 (networkColor (0:Face A) y (colorGlue region z 0 r)))
  refine ⟨fun x z => (LE x z).card,fun z y => (RE z y).card,?_⟩
  intro x y
  have eq : ((univ : Finset (Face (Typed region 0))).sigma (fun z => LE x z ×ˢ RE z y)).image
      (fun p => splitColors region (p.1,p.2)) = admissibleColors (fun v => legal G (networkColor x y v)) := by
    ext f
    simp only [mem_image,mem_sigma,mem_univ,true_and,mem_product,memb]
    constructor
    · rintro ⟨⟨z,l,r⟩,⟨hl,hr⟩,rfl⟩
      have h := (memb l).mp hl
      have g := (memb r).mp hr
      exact (legalSplit _ _ sep x y z l r).mpr ⟨h,g⟩
    · intro h
      obtain ⟨⟨z,l,r⟩,rfl⟩ := (splitColors region).surjective f
      have ⟨hl,hr⟩ := (legalSplit _ _ sep x y z l r).mp h
      exact ⟨⟨z,l,r⟩,⟨(memb l).mpr hl,(memb r).mpr hr⟩,rfl⟩
  have inj : Function.Injective (fun p : Σ _ : Face (Typed region 0),
      (Face (Typed region 1) × Face (Typed region 2)) => splitColors region (p.1,p.2)) := by
    intro ⟨a,b⟩ ⟨c,d⟩ e
    have h := (splitColors region).injective e
    cases h
    rfl
  rw [← eq,card_image_of_injective _ inj,card_sigma]
  simp only [card_product]

def chart {k r a : ℕ} : Network (Fin k) (Fin r) (Fin a) ≃ (Fin (k+r)⊕Fin a) :=
  Equiv.sumCongr finSumFinEquiv (Equiv.refl _)

theorem leftChart {k r a : ℕ} (u : Fin k) :
    (chart (a:=a) (r:=r)) (Sum.inl (Sum.inl u))=Sum.inl (Fin.castAdd r u) := rfl

theorem rightChart {k r a : ℕ} (u : Fin r) :
    (chart (a:=a) (k:=k)) (Sum.inl (Sum.inr u))=Sum.inl (Fin.natAdd k u) := rfl

theorem auxChart {k r a : ℕ} (u : Fin a) :
    (chart (k:=k) (r:=r)) (Sum.inr u)=Sum.inr u := rfl

def coversLeft {V : Type} {b : ℕ} (bag : Fin b→Finset V) (pivot : Fin b) (v : V) :=
  ∃ j, j≤pivot ∧ v∈bag j

def coversRight {V : Type} {b : ℕ} (bag : Fin b→Finset V) (pivot : Fin b) (v : V) :=
  ∃ j, pivot<j ∧ v∈bag j

noncomputable def regions {k r a b : ℕ} (bag : Fin b→Finset (Fin (k+r)⊕Fin a)) (pivot : Fin b)
    (v : Fin a) : Fin 3 := by
  classical
  exact if coversLeft bag pivot (Sum.inr v) then
    (if coversRight bag pivot (Sum.inr v) then 0 else 1) else 2

theorem bothCovered {k r a b : ℕ} (bag : Fin b→Finset (Fin (k+r)⊕Fin a))
    (pivot : Fin b) (v : Fin a) :
    regions bag pivot v=0 ↔
      coversLeft bag pivot (Sum.inr v) ∧ coversRight bag pivot (Sum.inr v) := by
  classical
  unfold regions
  split_ifs <;> simp_all

theorem separatorSize {k r a b w : ℕ}
    (bag : Fin b→Finset (Fin (k+r)⊕Fin a)) (pivot : Fin b)
    (width : ∀ j,(bag j).card≤w)
    (convex : ∀ i j l, i≤j → j≤l → ∀ v, v∈bag i → v∈bag l → v∈bag j) :
    Fintype.card (Typed (regions bag pivot) 0)≤w := by
  let e (x : Typed (regions bag pivot) 0) : ↥(bag pivot) :=
    ⟨Sum.inr x.val,by
      obtain ⟨⟨i,hi,mi⟩,⟨j,hj,mj⟩⟩ := (bothCovered bag pivot x.val).mp x.property
      exact convex i pivot j hi hj.le _ mi mj⟩
  have inj : Function.Injective e := by
    intro x y he
    apply Subtype.ext
    exact Sum.inr_injective (congrArg Subtype.val he)
  have c := Fintype.card_le_of_injective e inj
  rw [Fintype.card_coe] at c
  exact c.trans (width pivot)

theorem separatorEdges {k r a b : ℕ} (hk : 0<k)
    (G : SimpleGraph (Fin (k+r)⊕Fin a)) (bag : Fin b→Finset (Fin (k+r)⊕Fin a))
    (mark : Fin (k+r)→Fin b) (surjBag : ∀ v, ∃ j,v∈bag j)
    (edges : ∀ v u,G.Adj v u → ∃ j,v∈bag j ∧ u∈bag j)
    (order : StrictMono mark) (only : ∀ i j, Sum.inl i∈bag j ↔ j=mark i) :
    let pivot := mark (Fin.castAdd r (⟨k-1,by omega⟩ : Fin k))
    let region := regions bag pivot
    ∀ u v,(G.comap chart).Adj u v → sideOf region u=1 → sideOf region v≠2 := by
  classical
  intro pivot region
  have L (v : Network (Fin k) (Fin r) (Fin a)) (h : sideOf region v=1) :
      ¬coversRight bag pivot (chart v) := by
    rcases v with ((u|u)|u)
    · rw [leftChart]
      rintro ⟨j,hj,m⟩
      rw [(only _ _).mp m] at hj
      have e : (Fin.castAdd r u).val≤(Fin.castAdd r (⟨k-1,by omega⟩ : Fin k)).val := by simp; omega
      exact (not_lt_of_ge (order.monotone e)) hj
    · exact (by decide : (2:Fin 3)≠1) h |> False.elim
    · rw [auxChart]
      change regions bag pivot u=1 at h
      unfold regions at h
      by_cases a : coversLeft bag pivot (Sum.inr u) <;>
        by_cases b : coversRight bag pivot (Sum.inr u) <;> simp_all
  have R (v : Network (Fin k) (Fin r) (Fin a)) (h : sideOf region v=2) :
      ¬coversLeft bag pivot (chart v) := by
    rcases v with ((u|u)|u)
    · exact (by decide : (1:Fin 3)≠2) h |> False.elim
    · rw [rightChart]
      rintro ⟨j,hj,m⟩
      rw [(only _ _).mp m] at hj
      have e : (Fin.castAdd r (⟨k-1,by omega⟩ : Fin k)).val<(Fin.natAdd k u).val := by simp; omega
      exact (not_le_of_gt (order e)) hj
    · rw [auxChart]
      change regions bag pivot u=2 at h
      unfold regions at h
      by_cases a : coversLeft bag pivot (Sum.inr u) <;>
        by_cases b : coversRight bag pivot (Sum.inr u) <;> simp_all
  intro u v e hu hv
  obtain ⟨j,m,n⟩ := edges (chart u) (chart v) e
  by_cases side : j≤pivot
  · exact R v hv ⟨j,side,n⟩
  · exact L u hu ⟨j,lt_of_not_ge side,m⟩

def faceJoin {k r : ℕ} (x : Word k) (y : Word r) : Word (k+r) :=
  Sum.elim x y ∘ (finSumFinEquiv (m:=k) (n:=r)).symm

theorem faceLeft {k r : ℕ} (x : Word k) (y : Word r) (i : Fin k) :
    faceJoin x y (Fin.castAdd r i)=x i := by
  change Sum.elim x y (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem faceRight {k r : ℕ} (x : Word k) (y : Word r) (i : Fin r) :
    faceJoin x y (Fin.natAdd k i)=y i := by
  change Sum.elim x y (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))=_
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def extensionCount {k a : ℕ} (G : SimpleGraph (Fin k⊕Fin a)) (x : Word k) :=
  (admissibleColors (fun y : Word a => legal G (Sum.elim x y))).card

theorem countReorder {k r a : ℕ} (G : SimpleGraph (Fin (k+r)⊕Fin a)) (x : Word k) (y : Word r) :
    extensionCount G (faceJoin x y) =
      (admissibleColors (fun z : Word a => legal (G.comap chart) (networkColor x y z))).card := by
  unfold extensionCount
  congr 1
  ext z
  simp only [memb]
  have eq (u : Network (Fin k) (Fin r) (Fin a)) :
      Sum.elim (faceJoin x y) z (chart u)=networkColor x y z u := by
    rcases u with ((u|u)|u)
    · exact faceLeft _ _ _
    · exact faceRight _ _ _
    · rfl
  constructor
  · intro l u v h
    rw [← eq,← eq]
    exact l _ _ h
  · intro l u v h
    obtain ⟨u,rfl⟩ := chart.surjective u
    obtain ⟨v,rfl⟩ := chart.surjective v
    rw [eq,eq]
    exact l _ _ h

theorem layoutFactor {k r a b w : ℕ} (hk : 0<k)
    (G : SimpleGraph (Fin (k+r)⊕Fin a)) (bag : Fin b→Finset (Fin (k+r)⊕Fin a))
    (mark : Fin (k+r)→Fin b)
    (width : ∀ j,(bag j).card≤w)
    (cover : ∀ v, ∃ j,v∈bag j)
    (edges : ∀ v u,G.Adj v u → ∃ j,v∈bag j ∧ u∈bag j)
    (convex : ∀ i j l, i≤j → j≤l → ∀ v,v∈bag i → v∈bag l → v∈bag j)
    (order : StrictMono mark) (only : ∀ i j, Sum.inl i∈bag j ↔ j=mark i) :
    ∃ (S : Type) (fs : Fintype S) (ds : DecidableEq S),
      letI := fs
      letI := ds
      Fintype.card S≤w ∧
      ∃ (L : Word k → Face S → ℕ) (R : Face S → Word r → ℕ),
        ∀ x y,extensionCount G (faceJoin x y)=∑ z : Face S,L x z*R z y := by
  let pivot := mark (Fin.castAdd r (⟨k-1,by omega⟩ : Fin k))
  let region := regions bag pivot
  have e := separatorEdges hk G bag mark cover edges order only
  obtain ⟨L,R,h⟩ := countSeparation (G.comap chart) region e
  refine ⟨Typed region 0,inferInstance,inferInstance,separatorSize bag pivot width convex,L,R,?_⟩
  intro x y
  rw [countReorder,h]

def productMatrix {I Q : Type} [Fintype Q] (L : I→Q→ℕ) (R : Q→I→ℕ) (i j : I) :=
  ∑ z : Q,L i z*R z j

def gapMatrix {I : Type} (D : ℕ) (M : I→I→ℕ) : Prop :=
  (∀ i, 7*D≤4*M i i ∧ 4*M i i≤9*D) ∧
  ∀ i j, i≠j → 3*D≤4*M i j ∧ 4*M i j≤5*D

theorem gapLe {I : Type} {D : ℕ} {M : I→I→ℕ} (h : gapMatrix D M) (i j : I) :
    4*M i j≤9*D := by
  by_cases e : i=j
  · subst j
    exact (h.1 i).2
  · have x := (h.2 i j e).2
    omega

theorem packRows {I Q : Type} [Fintype I] [Nonempty I] [Fintype Q] {D : ℕ} (d : 0<D)
    (L : I→Q→ℕ) (R : Q→I→ℕ) (gap : gapMatrix D (productMatrix L R)) :
    Fintype.card I ≤ (9*(Fintype.card Q)+1)^(Fintype.card Q) := by
  classical
  let q := Fintype.card Q
  let H (z : Q) := (univ : Finset I).sup (R z)
  have Rle (z : Q) (i : I) : R z i≤H z := le_sup (f:=R z) (mem_univ i)
  have Hsome (z : Q) : ∃ i : I,H z=R z i := by
    obtain ⟨i,_,h⟩ := exists_max_image (univ : Finset I) (R z) univ_nonempty
    exact ⟨i,le_antisymm (Finset.sup_le h) (Rle z i)⟩
  have point (i : I) (z : Q) : 4*(L i z*H z)≤9*D := by
    obtain ⟨j,h⟩ := Hsome z
    rw [h]
    have a : L i z*R z j≤productMatrix L R i j :=
      single_le_sum (f:=fun a => L i a*R a j) (fun _ _ => Nat.zero_le _) (mem_univ z)
    exact (Nat.mul_le_mul_left 4 a).trans (gapLe gap i j)
  let C (i : I) (z : Q) := 4*q*(L i z*H z)/D
  have bound (i : I) (z : Q) : C i z≤9*q := by
    exact (Nat.div_le_iff_le_mul_add_pred d).mpr (by
      have h := Nat.mul_le_mul_left q (point i z)
      nlinarith)
  let enc (i : I) : Q→Fin (9*q+1) := fun z => ⟨C i z,by have := bound i z; omega⟩
  have q0 : 0<q := by
    have h := gap.1 (Classical.choice ‹Nonempty I›)
    by_contra e
    have eq : q=0 := by omega
    have un : (univ : Finset Q)=∅ := by apply card_eq_zero.mp; simpa using eq
    simp [productMatrix,un] at h
    omega
  have inj : Function.Injective enc := by
    intro i j e
    by_contra ne
    have agree (z : Q) : C i z=C j z := by
      exact congrArg (fun x : Fin (9*q+1) => x.val) (congrFun e z)
    have close (z : Q) : 4*q*(L i z*R z i) ≤ 4*q*(L j z*R z i)+D := by
      by_cases le : L i z≤L j z
      · exact le_add_right ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)))
      have a := Nat.mod_add_div (4*q*(L i z*H z)) D
      have b := Nat.mod_add_div (4*q*(L j z*H z)) D
      have am := Nat.mod_lt (4*q*(L i z*H z)) d
      change (4*q*(L i z*H z)) % D+D*C i z=4*q*(L i z*H z) at a
      change (4*q*(L j z*H z)) % D+D*C j z=4*q*(L j z*H z) at b
      rw [agree z] at a
      have u : 4*q*(L i z*H z)≤4*q*(L j z*H z)+D := by omega
      have w : 4*q*((L i z-L j z)*H z)≤D := by
        rw [Nat.sub_mul,Nat.mul_sub]
        omega
      have v : 4*q*((L i z-L j z)*R z i)≤D :=
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Rle _ _))).trans w
      rw [Nat.sub_mul,Nat.mul_sub] at v
      omega
    have lo := (gap.1 i).1
    have hi := (gap.2 j i (Ne.symm ne)).2
    have sum := sum_le_sum (s:=univ) (fun z _ => close z)
    simp only [← mul_sum,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_univ] at sum
    change 4*q*(productMatrix L R i i)≤4*q*(productMatrix L R j i)+q*D at sum
    have x : q*(4*productMatrix L R i i)≤q*(4*productMatrix L R j i+D) := by
      convert sum using 1 <;> ring
    have y := Nat.le_of_mul_le_mul_left x q0
    omega
  simpa only [Fintype.card_fun,Fintype.card_fin,q] using (Fintype.card_le_of_injective enc inj)

theorem cardinalBiorthogonal {I Q : Type} [Fintype I] [Fintype Q]
    (L : I→Q→ℚ) (R : Q→I→ℚ)
    (d : ∀ i, ∑ z : Q,L i z*R z i ≠ 0)
    (off : ∀ i j, i≠j → ∑ z : Q,L i z*R z j=0) :
    Fintype.card I≤Fintype.card Q := by
  classical
  have linear : LinearIndependent ℚ L := by
    apply Fintype.linearIndependent_iff.mpr
    intro a eq i
    have p (z : Q) : ∑ j : I,a j*L j z=0 := by
      have t := congrFun eq z
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using t
    have e : (∑ j : I,a j*(∑ z : Q,L j z*R z i))=0 := by
      simp only [mul_sum,← mul_assoc]
      rw [sum_comm]
      simp only [← sum_mul,p,zero_mul,sum_const_zero]
    rw [sum_eq_single i (fun j _ h => by rw [off j i h,mul_zero]) (by simp)] at e
    exact (mul_eq_zero.mp e).resolve_right (d i)
  simpa only [Module.finrank_pi,Module.finrank_self,smul_eq_mul,mul_one] using linear.fintype_card_le_finrank

theorem powersRows {I Q : Type} [Fintype I] [Fintype Q] {D : ℕ} (d : 0<D)
    (L : I→Q→ℕ) (R : Q→I→ℕ) (gap : gapMatrix D (productMatrix L R)) :
    Fintype.card I ≤ (Fintype.card Q+1)^(D+1) := by
  classical
  let M := productMatrix L R
  let S := Finset.Icc ((3*D+3)/4) ((5*D)/4)
  have sz : S.card ≤ D+1 := by
    change (Finset.Icc ((3*D+3)/4) ((5*D)/4)).card≤D+1
    rw [Nat.card_Icc]
    omega
  let P := ↥S → Option Q
  let a (i : I) (z : Option Q) : ℚ := z.elim 1 (fun z => L i z)
  let b (h : S) (z : Option Q) (i : I) : ℚ := z.elim (-(h.val:ℚ)) (fun z => R z i)
  let α (i : I) (z : P) := ∏ t : S,a i (z t)
  let β (z : P) (i : I) := ∏ t : S,b t (z t) i
  have factor (t : S) (i j : I) :
      (∑ z : Option Q,a i z*b t z j)=(M i j:ℚ)-(t.val:ℚ) := by
    simp only [Fintype.sum_option,a,b,Option.elim_none,Option.elim_some,one_mul]
    unfold M productMatrix
    push_cast
    ring
  have pairing (i j : I) :
      (∑ z : P,α i z*β z j)=∏ t : S, ((M i j:ℚ)-(t.val:ℚ)) := by
    have T : Fintype.piFinset (fun _ : S => (univ : Finset (Option Q)))=(univ : Finset P) := by ext; simp
    have h := prod_univ_sum (fun _ : S => (univ : Finset (Option Q))) (fun t z => a i z*b t z j)
    rw [T] at h
    simp only [factor,prod_mul_distrib] at h
    exact h.symm
  have diag (i : I) : ∑ z : P,α i z*β z i≠0 := by
    rw [pairing]
    apply prod_ne_zero_iff.mpr
    intro t _
    have a : t.val≤(5*D)/4 := (mem_Icc.mp t.property).2
    have h := (gap.1 i).1
    have q : t.val<M i i := by change 7*D≤4*M i i at h; omega
    exact sub_ne_zero.mpr (by exact_mod_cast q.ne')
  have off (i j : I) (ne : i≠j) : ∑ z : P,α i z*β z j=0 := by
    rw [pairing]
    have h := gap.2 i j ne
    change 3*D≤4*M i j ∧ 4*M i j≤5*D at h
    have mem : M i j ∈ S := mem_Icc.mpr ⟨by omega,by omega⟩
    exact prod_eq_zero (f:=fun t : S => (M i j:ℚ)-(t.val:ℚ)) (mem_univ (⟨M i j,mem⟩ : S)) (sub_self _)
  have h := cardinalBiorthogonal α β diag off
  change Fintype.card I≤Fintype.card P at h
  simp only [P,Fintype.card_fun,Fintype.card_option,Fintype.card_coe] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) sz)

theorem smallBelowPow (w : ℕ) : w+4≤(3:ℕ)^(w+2) := by
  induction w with
  | zero => decide
  | succ w ih =>
    change w+1+4≤(3:ℕ)^(w+1+2)
    rw [show w+1+2=w+2+1 by omega,pow_succ]
    omega

theorem widthArithmetic {q r w D : ℕ} (d : 0<D) (h : q≤3^w)
    (p : 3^r≤(9*q+1)^q) (b : 3^r≤(q+1)^(D+1)) :
    1+Nat.log 3 (r+1)+r/D≤5*(w+1) := by
  have top : 1≤(3:ℕ)^w := Nat.one_le_pow _ _ (by decide)
  have small : q+1≤3^(w+1) := by rw [pow_succ]; omega
  have large : 9*q+1≤3^(w+3) := by rw [pow_add]; norm_num; omega
  have u : 3^r≤3^((w+1)*(D+1)) := by
    rw [pow_mul]
    exact b.trans (Nat.pow_le_pow_left small _)
  have ru : r≤(w+1)*(D+1) := (Nat.pow_le_pow_iff_right (by decide : 1<(3:ℕ))).mp u
  have ratio : r/D≤2*(w+1) := by
    apply (Nat.div_le_iff_le_mul_add_pred d).mpr
    have v := Nat.mul_le_mul_left (w+1) (show D+1≤2*D by omega)
    nlinarith
  have v : 3^r≤3^((w+3)*q) := by rw [pow_mul]; exact p.trans (Nat.pow_le_pow_left large _)
  have rr := (Nat.pow_le_pow_iff_right (by decide : 1<(3:ℕ))).mp v
  have vw := smallBelowPow w
  have rb : r+1≤3^(2*w+2) := by
    rw [show 2*w+2=w+2+w by omega,pow_add]
    have rr' := rr.trans (Nat.mul_le_mul_left (w+3) h)
    calc
      _ ≤ (w+4)*3^w := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ vw
  have log := (Nat.log_mono_right (b:=3) rb).trans_eq (Nat.log_pow (by decide) _)
  omega

theorem matrixWidth {S : Type} [Fintype S] [DecidableEq S] (r w D : ℕ) (d : 0<D)
    (sw : Fintype.card S≤w) (L : (Fin r→ZMod 3) → (S→ZMod 3) → ℕ)
    (R : (S→ZMod 3) → (Fin r→ZMod 3) → ℕ) (g : gapMatrix D (productMatrix L R)) :
    1+Nat.log 3 (r+1)+r/D≤5*(w+1) := by
  let Q := S→ZMod 3
  have a : Fintype.card (Fin r→ZMod 3)=3^r := by simp [Fintype.card_fun,ZMod.card]
  have b : Fintype.card Q≤3^w := by
    simp only [Q,Fintype.card_fun,ZMod.card]
    exact Nat.pow_le_pow_right (by decide) sw
  have p := packRows d L R g
  have v := powersRows d L R g
  rw [a] at p v
  exact widthArithmetic d b p v

abbrev Field := ZMod 3
abbrev VRow (k : ℕ) := Fin k→Field

def total {k : ℕ} (u : VRow k) := ∑ i,u i

def rowPlane (k : ℕ) : Finset (VRow k) := univ.filter (fun u => total u=1)

theorem rowPlaneMem {k : ℕ} (u : VRow k) : u∈rowPlane k ↔ total u=1 := by simp [rowPlane]

theorem planeCard (k : ℕ) : (rowPlane (k+1)).card=3^k := by
  let close (u : VRow k) : VRow (k+1) := Fin.snoc u (1-total u)
  have inj : Function.Injective close := by
    intro a b e
    funext j
    simpa [close,Fin.snoc_castSucc] using congrFun e j.castSucc
  have whole (f : VRow (k+1)) :
      total f=total (fun i : Fin k => f i.castSucc)+f (Fin.last k) := by
    unfold total
    rw [Fin.sum_univ_castSucc]
  have im : (univ : Finset (VRow k)).image close=rowPlane (k+1) := by
    ext f
    simp only [mem_image,mem_univ,true_and,rowPlaneMem]
    constructor
    · rintro ⟨u,rfl⟩
      rw [whole]
      simp [close,Fin.snoc_castSucc,Fin.snoc_last]
    · intro h
      refine ⟨fun i => f i.castSucc,?_⟩
      funext i
      refine Fin.lastCases ?_ (fun u => ?_) i
      · rw [whole] at h
        unfold close
        rw [Fin.snoc_last]
        exact (sub_eq_iff_eq_add).mpr (by rw [add_comm]; exact h.symm)
      · simp [close]
  rw [← im,card_image_of_injective _ inj,card_univ]
  simp [ZMod.card]

def goodRows {k j : ℕ} (A : Fin j→VRow k) : Prop :=
  (∀ i, total (A i)=1) ∧ LinearIndependent Field A

noncomputable def rowBatch (k j : ℕ) : Finset (Fin j→VRow k) :=
  @Finset.filter _ goodRows (Classical.decPred goodRows) univ

theorem rowBatchMem {k j : ℕ} (A : Fin j→VRow k) : A∈rowBatch k j ↔ goodRows A := by simp [rowBatch]

noncomputable def badNext {k j : ℕ} (a : Fin j→VRow k) : Finset (VRow k) := by
  classical
  exact (rowPlane k).filter (fun u => u∈Submodule.span Field (Set.range a))

theorem badNextMem {k j : ℕ} (a : Fin j→VRow k) (b : VRow k) :
    b∈badNext a ↔ b∈rowPlane k ∧ b∈Submodule.span Field (Set.range a) := by simp [badNext]

noncomputable def goodNext {k j : ℕ} (a : Fin j→VRow k) : Finset (VRow k) :=
  rowPlane k\badNext a

theorem massCombine {k j : ℕ} (a : Fin j→VRow k) (s : Fin j→Field)
    (h : ∀ i,total (a i)=1) : total (∑ i,s i • a i)=total s := by
  unfold total
  have app (l : Fin k) :
      (∑ i,s i • a i) l=(∑ i,s i*(a i) l) := by
    exact map_sum (LinearMap.proj l : VRow k →ₗ[Field] Field)
      (fun i => s i • a i) univ
  simp_rw [app]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  rw [show (∑ l,(a i) l)=1 from h i,mul_one]

theorem badNextCard {k j : ℕ} (a : Fin j→VRow k) (h : ∀ i,total (a i)=1) :
    (badNext a).card≤(rowPlane j).card := by
  classical
  have sub : badNext a ⊆ (rowPlane j).image (fun s => ∑ i,s i • a i) := by
    intro u hu
    obtain ⟨one,span⟩ := (badNextMem a u).mp hu
    obtain ⟨s,e⟩ := (Submodule.mem_span_range_iff_exists_fun Field).mp span
    refine mem_image.mpr ⟨s,(rowPlaneMem s).mpr ?_,e⟩
    rw [← massCombine a s h,e]
    exact (rowPlaneMem _).mp one
  exact (card_le_card sub).trans card_image_le

theorem planeEmpty : rowPlane 0=∅ := by
  ext c
  simp [rowPlaneMem,total]

theorem minNext {k j : ℕ} (k0 : 0<k) (jk : j<k) (a : Fin j→VRow k) (h : ∀ i,total (a i)=1) :
    2^(k-1)≤(goodNext a).card := by
  have sub : badNext a⊆rowPlane k := fun u h => ((badNextMem _ _).mp h).1
  have c := badNextCard a h
  have eq : (rowPlane k).card=3^(k-1) := by
    cases k with
    | zero => omega
    | succ k => simpa using planeCard k
  rw [goodNext,card_sdiff_of_subset sub,eq]
  cases j with
  | zero =>
    rw [planeEmpty,card_empty] at c
    rw [show (badNext a).card=0 by omega,Nat.sub_zero]
    exact Nat.pow_le_pow_left (by decide) _
  | succ j =>
    have h' : k-1=(k-2)+1 := by omega
    rw [planeCard] at c
    have z := c.trans (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show j≤k-2 by omega))
    have d : 2^(k-1)≤3^(k-2)*2 := by
      rw [h',pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    refine d.trans ?_
    rw [h',pow_succ]
    omega

theorem snocIndependent {k j : ℕ} (a : Fin j→VRow k) (b : VRow k)
    (h : LinearIndependent Field a) (missing : b∉Submodule.span Field (Set.range a)) :
    LinearIndependent Field (Fin.snoc a b) := by
  apply Fintype.linearIndependent_iff.mpr
  intro s zero
  rw [Fin.sum_univ_castSucc] at zero
  simp only [Fin.snoc_castSucc,Fin.snoc_last] at zero
  let n := s (Fin.last j)
  let u := ∑ i : Fin j,s i.castSucc • a i
  change u+n • b=0 at zero
  have v : n=0 := by
    by_contra g
    have u' : u∈Submodule.span Field (Set.range a) :=
      (Submodule.mem_span_range_iff_exists_fun Field).mpr ⟨_,rfl⟩
    apply missing
    have c := (Submodule.span Field (Set.range a)).smul_mem (-n⁻¹) u'
    have e : (-n⁻¹) • u=b := by
      rw [eq_neg_of_add_eq_zero_left zero,smul_neg,neg_smul,neg_neg,smul_smul,inv_mul_cancel₀ g,one_smul]
    rwa [e] at c
  have u0 : u=0 := by simpa [v] using zero
  have z := Fintype.linearIndependent_iff.mp h (fun i => s i.castSucc) u0
  intro i
  exact Fin.lastCases v z i

theorem extendBatch {k j : ℕ} (a : Fin j→VRow k) (ha : a∈rowBatch k j)
    (b : VRow k) (hb : b∈goodNext a) : Fin.snoc a b∈rowBatch k (j+1) := by
  obtain ⟨tot,ind⟩ := (rowBatchMem _).mp ha
  obtain ⟨s,not⟩ := mem_sdiff.mp hb
  have absent : b∉Submodule.span Field (Set.range a) := fun h => not ((badNextMem _ _).mpr ⟨s,h⟩)
  refine (rowBatchMem _).mpr ⟨?_,snocIndependent a b ind absent⟩
  intro i
  refine Fin.lastCases ?_ (fun u => ?_) i
  · simpa only [Fin.snoc_last] using (rowPlaneMem _).mp s
  · simpa only [Fin.snoc_castSucc] using tot u

theorem batchCount {k : ℕ} (k0 : 0<k) :
    ∀ j≤k, 2^(j*(k-1))≤(rowBatch k j).card := by
  intro j
  induction j with
  | zero =>
    intro _
    have h : Fin.elim0∈rowBatch k 0 :=
      (rowBatchMem _).mpr ⟨fun i => i.elim0,linearIndependent_empty_type⟩
    simpa using card_pos.mpr ⟨_,h⟩
  | succ j ih =>
    intro jh
    let F := (rowBatch k j).sigma goodNext
    let f (p : Σ _ : (Fin j→VRow k), VRow k) : Fin (j+1)→VRow k := Fin.snoc p.1 p.2
    have inj : Function.Injective f := by
      rintro ⟨a,b⟩ ⟨c,d⟩ eq
      have h : a=c := by
        funext i
        simpa [f,Fin.snoc_castSucc] using congrFun eq i.castSucc
      have v : b=d := by simpa [f,Fin.snoc_last] using congrFun eq (Fin.last j)
      subst c
      subst d
      rfl
    have sub : F.image f⊆rowBatch k (j+1) := by
      intro g h
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := mem_sigma.mp hp
      exact extendBatch a ha b hb
    have d := card_le_card sub
    rw [card_image_of_injective _ inj,card_sigma] at d
    have e : (rowBatch k j).card*2^(k-1)≤∑ a∈rowBatch k j,(goodNext a).card := by
      rw [← Nat.nsmul_eq_mul,← sum_const]
      exact sum_le_sum (fun a h => minNext k0 (by omega) a ((rowBatchMem _).mp h).1)
    rw [Nat.add_mul,pow_add,one_mul]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (e.trans d)

def makeMatrix {k r : ℕ} (A : Fin r→VRow k) : Matrix (Fin r) (Fin k) Field := A

def makeMap {k r : ℕ} (A : Fin r→VRow k) : VRow k →ₗ[Field] VRow r :=
  (makeMatrix A).mulVecLin

theorem mapAt {k r : ℕ} (A : Fin r→VRow k) (v : VRow k) (i : Fin r) :
    makeMap A v i=∑ j,A i j*v j := rfl

theorem mapOnto {k r : ℕ} (A : Fin r→VRow k) (h : A∈rowBatch k r) :
    Function.Surjective (makeMap A) := by
  have g : LinearIndependent Field (makeMatrix A).row := ((rowBatchMem _).mp h).2
  exact g.mulVec_surjective

theorem mapOnes {k r : ℕ} (A : Fin r→VRow k) (h : A∈rowBatch k r) :
    makeMap A (fun _ => 1)=fun _ => 1 := by
  funext i
  simp only [mapAt,mul_one]
  exact ((rowBatchMem _).mp h).1 i

theorem mapRowsInj {k r : ℕ} : Function.Injective (makeMap (k:=k) (r:=r)) := by
  intro A B e
  funext i j
  let u : VRow k := fun z => if z=j then 1 else 0
  have h := congrFun (LinearMap.congr_fun e u) i
  simp only [mapAt,u,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true] at h
  exact h

structure PathLayout {V : Type} (G : SimpleGraph V) (b w : ℕ) where
  bag : Fin b→Finset V
  covers : ∀ v, ∃ i,v∈bag i
  edges : ∀ v u,G.Adj v u → ∃ j,v∈bag j ∧ u∈bag j
  convex : ∀ i j l, i≤j → j≤l → ∀ v,v∈bag i → v∈bag l → v∈bag j
  width : ∀ j,(bag j).card≤w

noncomputable def life {V : Type} {G : SimpleGraph V} {b w : ℕ} (p : PathLayout G b w) (v : V) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun i => v∈p.bag i)

theorem lifeMem {V : Type} {G : SimpleGraph V} {b w : ℕ} (p : PathLayout G b w) (v : V) (i : Fin b) :
    i∈life p v ↔ v∈p.bag i := by simp [life]

theorem lifeNon {V : Type} {G : SimpleGraph V} {b w : ℕ} (p : PathLayout G b w) (v : V) :
    (life p v).Nonempty := by
  obtain ⟨i,h⟩ := p.covers v
  exact ⟨i,(lifeMem p v i).mpr h⟩

noncomputable def birth {V : Type} {G : SimpleGraph V} {b w : ℕ} (p : PathLayout G b w) (v : V) :=
  (life p v).min' (lifeNon p v)

noncomputable def death {V : Type} {G : SimpleGraph V} {b w : ℕ} (p : PathLayout G b w) (v : V) :=
  (life p v).max' (lifeNon p v)

theorem lifetime {V : Type} {G : SimpleGraph V} {b w : ℕ} (p : PathLayout G b w) (v : V) (i : Fin b) :
    v ∈ p.bag i ↔ birth p v ≤ i ∧ i ≤ death p v := by
  have f : v∈p.bag (birth p v) := (lifeMem _ _ _).mp (min'_mem _ _)
  have t : v∈p.bag (death p v) := (lifeMem _ _ _).mp (max'_mem _ _)
  constructor
  · intro j
    have a := (lifeMem _ _ _).mpr j
    exact ⟨min'_le _ _ a,le_max' _ _ a⟩
  · intro ⟨h,g⟩
    exact p.convex _ _ _ h g v f t

def intersects {V : Type} (left right : V→ℕ) (u v : V) :=
  left u<right v ∧ left v<right u

theorem colorIntervals {V : Type} [Fintype V] [DecidableEq V] {w : ℕ} (positive : 0<w)
    (left right : V→ℕ) (proper : ∀ i,left i<right i)
    (width : ∀ j, (univ.filter (fun i => left i≤j ∧ j<right i)).card≤w) :
    ∃ c : V→Fin w, ∀ x y, x≠y → intersects left right x y → c x≠c y := by
  have worker : ∀ S : Finset V, ∃ c : V→Fin w,
      ∀ x∈S, ∀ y∈S, x≠y → intersects left right x y → c x≠c y := by
    intro S
    refine Finset.strongInductionOn S (fun S ih => by
      by_cases empty : S=∅
      · subst S
        exact ⟨fun _ => ⟨0,positive⟩,by simp⟩
      obtain ⟨e,he,maximal⟩ := exists_max_image S left (nonempty_iff_ne_empty.mpr empty)
      obtain ⟨c,hc⟩ := ih (S.erase e) (erase_ssubset he)
      let clash := (S.erase e).filter (fun f => left f<right e ∧ left e<right f)
      let live := univ.filter (fun i => left i≤left e ∧ left e<right i)
      have incl : clash⊆live.erase e := by
        intro f hf
        obtain ⟨fS,hf⟩ := mem_filter.mp hf
        obtain ⟨ne,fs⟩ := mem_erase.mp fS
        exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,maximal f fs,hf.2⟩⟩
      have ee : e∈live := mem_filter.mpr ⟨mem_univ _,le_rfl,proper e⟩
      have lo : (clash.image c).card < (univ : Finset (Fin w)).card := by
        have a := (card_image_le : (clash.image c).card≤clash.card).trans (card_le_card incl)
        rw [card_erase_of_mem ee] at a
        have b : live.card≤w := width (left e)
        have ep := card_pos.mpr ⟨e,ee⟩
        simp only [card_univ,Fintype.card_fin]
        omega
      obtain ⟨v,_,free⟩ := exists_mem_notMem_of_card_lt_card lo
      let d := Function.update c e v
      have different (x : V) (xs : x∈S) (xe : x≠e) (hx : intersects left right e x) :
          d e≠d x := by
        have h : x∈clash := mem_filter.mpr ⟨mem_erase.mpr ⟨xe,xs⟩,hx.symm⟩
        have k : v≠c x := fun hit => free (hit.symm ▸ mem_image_of_mem c h)
        simpa [d,Function.update_of_ne xe] using k
      refine ⟨d,fun x xs y ys xy xy0 => ?_⟩
      by_cases xe : x=e
      · subst x
        exact different y ys xy.symm xy0
      by_cases ye : y=e
      · subst y
        exact (different x xs xe xy0.symm).symm
      simp only [d,Function.update_of_ne xe,Function.update_of_ne ye]
      exact hc x (mem_erase.mpr ⟨xe,xs⟩) y (mem_erase.mpr ⟨ye,ys⟩) xy xy0)
  obtain ⟨c,h⟩ := worker (univ : Finset V)
  exact ⟨c,fun x y e z => h x (mem_univ _) y (mem_univ _) e z⟩

theorem pathSlots {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {b w : ℕ}
    (p : PathLayout G b w) :
    ∃ c : V→Fin w, ∀ x y, x≠y → intersects (fun v => (birth p v).val) (fun v => (death p v).val+1) x y → c x≠c y := by
  obtain ⟨i,hi⟩ := p.covers (Classical.choice ‹Nonempty V›)
  have w0 : 0<w := (card_pos.mpr ⟨_,hi⟩).trans_le (p.width _)
  apply colorIntervals w0
  · intro v
    have h := (lifetime p v (birth p v)).mp ((lifeMem _ _ _).mp (min'_mem _ _))
    exact Nat.lt_succ_of_le h.2
  · intro n
    let F := (univ : Finset V).filter (fun i => (birth p i).val≤n ∧ n<(death p i).val+1)
    by_cases h : n<b
    · have eq : F=p.bag ⟨n,h⟩ := by
        ext u
        simp only [F,mem_filter,mem_univ,true_and,lifetime,Fin.le_def]
        omega
      rw [show (univ.filter fun i => (birth p i).val≤n ∧ n<(death p i).val+1)=F from rfl,eq]
      exact p.width _
    · have eq : F=∅ := by
        ext u
        simp only [F,mem_filter,mem_univ,true_and,Finset.notMem_empty,iff_false]
        have lt := (death p u).isLt
        omega
      rw [show (univ.filter fun i => (birth p i).val≤n ∧ n<(death p i).val+1)=F from rfl,eq]
      simp

structure OrderedSlots {V : Type} (G : SimpleGraph V) (n w : ℕ) where
  order : V ≃ Fin n
  slot : V→Fin w
  latest : ∀ u v, G.Adj u v → order u < order v →
    ∀ x, order u < order x → order x < order v → slot x≠slot u

theorem byBirth {V : Type} [Fintype V] (f : V→ℕ) (e : V ≃ Fin (Fintype.card V)) :
    ∃ order : V ≃ Fin (Fintype.card V), (∀ u v, f u<f v → order u<order v) ∧
      (∀ u v, order u<order v → f u≤f v) := by
  classical
  let N := Fintype.card V
  let coordinate (v : V) := f v*N+(e v).val
  have strict (u v : V) (h : f u<f v) : coordinate u<coordinate v := by
    have z := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
    have g := (e u).isLt
    change (f u+1)*N≤f v*N at z
    change (e u).val < N at g
    unfold coordinate
    rw [Nat.add_mul,one_mul] at z
    omega
  have inj : Function.Injective coordinate := by
    intro u v eq
    have same : f u=f v := by
      by_contra x
      rcases lt_or_gt_of_ne x with l|l
      · exact (strict u v l).ne eq
      · exact (strict v u l).ne eq.symm
    apply e.injective
    apply Fin.ext
    exact Nat.add_left_cancel (by simpa only [coordinate,same] using eq)
  let C := (univ : Finset V).image coordinate
  have card : C.card=Fintype.card V := by rw [card_image_of_injective _ inj,card_univ]
  let equiv : V ≃ ↥C := Equiv.ofBijective
    (fun v => ⟨coordinate v,mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun a b h => inj (congrArg Subtype.val h),fun ⟨x,h⟩ => by
      obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact ⟨v,rfl⟩⟩
  let iso := C.orderIsoOfFin card
  let o := equiv.trans iso.symm.toEquiv
  have prop (u v : V) : o u<o v ↔ coordinate u<coordinate v := iso.symm.lt_iff_lt
  exact ⟨o,fun u v h => (prop _ _).mpr (strict _ _ h),
    fun u v h => le_of_not_gt (fun z => (strict _ _ z).not_ge ((prop _ _).mp h).le)⟩

theorem layoutSlots {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {b w : ℕ}
    (p : PathLayout G b w) :
    ∃ o : OrderedSlots G (Fintype.card V) w,
      ∀ u v, birth p u<birth p v → o.order u<o.order v := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivOfCardEq (by simp)
  obtain ⟨order,forward,back⟩ := byBirth (fun v => (birth p v).val) e
  obtain ⟨slot,ok⟩ := pathSlots p
  refine ⟨⟨order,slot,?_⟩,forward⟩
  intro u v e uv x ux xv
  obtain ⟨i,hu,hv⟩ := p.edges u v e
  have a := (lifetime p u i).mp hu
  have c := (lifetime p v i).mp hv
  have h : (birth p x).val≤(death p u).val :=
    (back x v xv).trans (c.1.trans a.2)
  have l := back u x ux
  have r := (lifetime p x (birth p x)).mp ((lifeMem _ _ _).mp (min'_mem _ _))
  exact ok x u (fun eq => by rw [eq] at ux; exact lt_irrefl _ ux)
    ⟨Nat.lt_succ_of_le h,Nat.lt_succ_of_le (l.trans r.2)⟩

abbrev Tag (S : Type) := (Bool × S) ⊕ S
abbrev Block (S : Type) := (Bool × S) × List S

def writeBlocks {S : Type} : List (Block S) → List (Tag S)
  | [] => []
  | (v,e)::rest => Sum.inl v :: (e.map Sum.inr ++ writeBlocks rest)

def readBlocks {S : Type} : List (Tag S) → List S × List (Block S)
  | [] => ([],[])
  | Sum.inr e :: rest => (e :: (readBlocks rest).1,(readBlocks rest).2)
  | Sum.inl v :: rest => ([],(v,(readBlocks rest).1) :: (readBlocks rest).2)

theorem readEdges {S : Type} (e : List S) (l : List (Tag S)) :
    readBlocks (e.map Sum.inr ++ l)=(e ++ (readBlocks l).1,(readBlocks l).2) := by
  induction e with
  | nil => simp
  | cons a e ih => simp [readBlocks,ih]

theorem readWritten {S : Type} (l : List (Block S)) :
    readBlocks (writeBlocks l)=([],l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨v,e⟩
    simp [writeBlocks,readBlocks,readEdges,ih]

theorem writeLength {S : Type} (xs : List (Block S)) :
    (writeBlocks xs).length=xs.length+(xs.map fun p => p.2.length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨v,e⟩
    simp [writeBlocks,ih]
    omega

def listCode {T : Type} (n : ℕ) (l : List T) : Fin n → Option T :=
  fun i => l[i.val]?

theorem listCodeInj {T : Type} {n : ℕ} (a b : List T) (ha : a.length≤n) (hb : b.length≤n)
    (h : listCode n a=listCode n b) : a=b := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<n
  · exact congrFun h (⟨i,hi⟩ : Fin n)
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

abbrev SlotSize (w : ℕ) := 1+Nat.log 2 (w+1)

abbrev ShortCode (T : ℕ) :=
  Σ j : Fin T, Fin (T/(j.val+1)) → Option (Tag (Fin (2^(j.val+1))))

theorem shortCodeCard (T : ℕ) : Fintype.card (ShortCode T) ≤ 2^(4*T) := by
  rw [Fintype.card_sigma]
  have term (j : Fin T) :
      Fintype.card (Fin (T/(j.val+1)) → Option (Tag (Fin (2^(j.val+1))))) ≤ 2^(3*T) := by
    let m := j.val+1
    have m0 : 0 < m := by dsimp [m]; omega
    change Fintype.card (Fin (T/m) → Option (Tag (Fin (2^m)))) ≤ _
    have a : Fintype.card (Option (Tag (Fin (2^m)))) ≤ 2^(m+2) := by
      simp [Fintype.card_option,Fintype.card_sum,Fintype.card_prod,pow_add]
      have h : 0 < (2:ℕ)^m := pow_pos (by decide) _
      omega
    rw [Fintype.card_fun,Fintype.card_fin]
    refine (Nat.pow_le_pow_left a _).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ (3*m)*(T/m) := Nat.mul_le_mul_right _ (by omega)
      _ = 3*((T/m)*m) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self T m)
  calc
    _ ≤ ∑ _ : Fin T, 2^(3*T) := sum_le_sum (fun j _ => term j)
    _ = T*2^(3*T) := by simp
    _ ≤ 2^T*2^(3*T) := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = 2^(4*T) := by rw [← pow_add]; congr 1; omega

def isPin {k a : ℕ} : Fin k ⊕ Fin a → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

structure GraphOrder {k a : ℕ} (G : SimpleGraph (Fin k⊕Fin a)) (s : ℕ) where
  idx : (Fin k⊕Fin a) ≃ Fin (k+a)
  slot : Fin (k+a) → Fin s
  ordered : StrictMono (fun i : Fin k => idx (Sum.inl i))
  latest : ∀ i j, G.Adj (idx.symm i) (idx.symm j) → i<j →
    ∀ x, i<x → x<j → slot x≠slot i

noncomputable def earlier {k a s : ℕ} {G : SimpleGraph (Fin k⊕Fin a)}
    (o : GraphOrder G s) (j : Fin (k+a)) : Finset (Fin (k+a)) := by
  classical
  exact univ.filter (fun i => i<j ∧ G.Adj (o.idx.symm i) (o.idx.symm j))

theorem earlierMem {k a s : ℕ} {G : SimpleGraph (Fin k⊕Fin a)}
    (o : GraphOrder G s) (i j : Fin (k+a)) :
    i∈earlier o j ↔ i<j ∧ G.Adj (o.idx.symm i) (o.idx.symm j) := by simp [earlier]

noncomputable def blockAt {k a s : ℕ} {G : SimpleGraph (Fin k⊕Fin a)}
    (o : GraphOrder G s) (j : Fin (k+a)) : Block (Fin s) :=
  ((isPin (o.idx.symm j),o.slot j),(earlier o j).toList.map o.slot)

noncomputable def graphStream {k a s : ℕ} {G : SimpleGraph (Fin k⊕Fin a)} (o : GraphOrder G s) :=
  writeBlocks (List.ofFn (blockAt o))

theorem streamLength {k a s : ℕ} {G : SimpleGraph (Fin k⊕Fin a)} [DecidableRel G.Adj]
    (o : GraphOrder G s) : (graphStream o).length ≤ k+a+2*G.edgeFinset.card := by
  classical
  have each (j : Fin (k+a)) : (earlier o j).card≤G.degree (o.idx.symm j) := by
    have incl : (earlier o j).map o.idx.symm.toEmbedding⊆G.neighborFinset (o.idx.symm j) := by
      intro z h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact (G.mem_neighborFinset _ _).mpr ((earlierMem o i j).mp hi).2.symm
    simpa only [card_map,SimpleGraph.card_neighborFinset_eq_degree] using card_le_card incl
  have eq : ∑ j : Fin (k+a),G.degree (o.idx.symm j)=2*G.edgeFinset.card := by
    calc
      _ = ∑ v : Fin k⊕Fin a,G.degree v := o.idx.symm.sum_comp (fun v => G.degree v)
      _ = _ := G.sum_degrees_eq_twice_card_edges
  unfold graphStream
  rw [writeLength,List.length_ofFn,List.map_ofFn,List.sum_ofFn]
  apply Nat.add_le_add_left
  rw [← eq]
  exact sum_le_sum (fun j _ => by simpa [blockAt] using each j)

theorem edgeFromBlock {k a s : ℕ} {G : SimpleGraph (Fin k⊕Fin a)} (o : GraphOrder G s)
    {i j : Fin (k+a)} (ij : i<j) :
    G.Adj (o.idx.symm i) (o.idx.symm j) ↔
      o.slot i∈(blockAt o j).2 ∧ ∀ x, i<x → x<j → o.slot x≠o.slot i := by
  constructor
  · intro h
    refine ⟨?_,o.latest _ _ h ij⟩
    exact List.mem_map.mpr ⟨i,mem_toList.mpr ((earlierMem _ _ _).mpr ⟨ij,h⟩),rfl⟩
  · rintro ⟨h,latest⟩
    obtain ⟨n,hn,slot⟩ := List.mem_map.mp h
    obtain ⟨nj,e⟩ := (earlierMem _ _ _).mp (mem_toList.mp hn)
    have eq : n=i := by
      rcases lt_trichotomy n i with l|l|l
      · exact (o.latest n j e nj i l ij slot.symm).elim
      · exact l
      · exact (latest n l nj slot).elim
    rwa [eq] at e

theorem strictSameRange {k n : ℕ} (f g : Fin k→Fin n) (hf : StrictMono f) (hg : StrictMono g)
    (rangeEq : Set.range f=Set.range g) : f=g := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy (f i) (g i) with h|h|h
    · have h' : f i∈Set.range g := rangeEq ▸ Set.mem_range_self i
      obtain ⟨j,hj⟩ := h'
      have ji : j < i := (hg.lt_iff_lt).mp (by rwa [hj])
      exact False.elim ((hf ji).ne ((ih j ji).trans hj))
    · exact h
    · have h' : g i∈Set.range f := rangeEq.symm ▸ Set.mem_range_self i
      obtain ⟨j,hj⟩ := h'
      have ji : j < i := (hf.lt_iff_lt).mp (by rwa [hj])
      exact False.elim ((hg ji).ne ((ih j ji).symm.trans hj))

theorem pinRange {k a : ℕ} (e : (Fin k⊕Fin a) ≃ Fin (k+a)) (j : Fin (k+a)) :
    j∈Set.range (fun i : Fin k => e (Sum.inl i)) ↔ isPin (e.symm j)=true := by
  constructor
  · rintro ⟨i,rfl⟩
    simp [isPin]
  · intro h
    cases v : e.symm j with
    | inl i => exact ⟨i,by simpa using congrArg e v.symm⟩
    | inr i => simp [v,isPin] at h

theorem sameBlocks {k a s : ℕ} {G H : SimpleGraph (Fin k⊕Fin a)} (o : GraphOrder G s) (p : GraphOrder H s)
    (h : blockAt o=blockAt p) :
    ∃ e : (Fin k⊕Fin a) ≃ (Fin k⊕Fin a), (∀ i : Fin k, e (Sum.inl i)=Sum.inl i) ∧
      ∀ u v, H.Adj (e u) (e v) ↔ G.Adj u v := by
  let e := o.idx.trans p.idx.symm
  have slots (j : Fin (k+a)) : o.slot j=p.slot j := congrArg (fun b => b.1.2) (congrFun h j)
  have pin (j : Fin (k+a)) : isPin (o.idx.symm j)=isPin (p.idx.symm j) :=
    congrArg (fun b => b.1.1) (congrFun h j)
  have pi : (fun i : Fin k => o.idx (Sum.inl i))=(fun i => p.idx (Sum.inl i)) := by
    apply strictSameRange _ _ o.ordered p.ordered
    ext j
    rw [pinRange o.idx,pinRange p.idx,pin]
  have orderedEdge {i j : Fin (k+a)} (l : i<j) :
      H.Adj (p.idx.symm i) (p.idx.symm j) ↔ G.Adj (o.idx.symm i) (o.idx.symm j) := by
    rw [edgeFromBlock p l,edgeFromBlock o l,h]
    simp only [slots]
  refine ⟨e,fun i => ?_,fun u v => ?_⟩
  · change p.idx.symm (o.idx (Sum.inl i))=Sum.inl i
    rw [congrFun pi i,p.idx.symm_apply_apply]
  · obtain ⟨i,rfl⟩ := o.idx.symm.surjective u
    obtain ⟨j,rfl⟩ := o.idx.symm.surjective v
    simp only [e,Equiv.trans_apply,Equiv.apply_symm_apply]
    rcases lt_trichotomy i j with l|l|l
    · exact orderedEdge l
    · subst j
      simp
    · rw [H.adj_comm,G.adj_comm]
      exact orderedEdge l

theorem sameCode {T k a a' : ℕ} {j j' : Fin T}
    {G : SimpleGraph (Fin k⊕Fin a)} {H : SimpleGraph (Fin k⊕Fin a')}
    (o : GraphOrder G (2^(j.val+1))) (p : GraphOrder H (2^(j'.val+1)))
    (l : (graphStream o).length≤T/(j.val+1)) (l' : (graphStream p).length≤T/(j'.val+1))
    (h : (⟨j,listCode _ (graphStream o)⟩ : ShortCode T)=⟨j',listCode _ (graphStream p)⟩) :
    ∃ e : (Fin k⊕Fin a) ≃ (Fin k⊕Fin a'), (∀ i : Fin k,e (Sum.inl i)=Sum.inl i) ∧
      ∀ u v,H.Adj (e u) (e v) ↔ G.Adj u v := by
  have q : j=j' := congrArg Sigma.fst h
  subst j'
  have hit := listCodeInj _ _ l l' (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have blocks := congrArg (fun st => (readBlocks st).2) hit
  simp only [graphStream,readWritten] at blocks
  have size := congrArg List.length blocks
  simp only [List.length_ofFn] at size
  have aa : a=a' := by omega
  subst a'
  exact sameBlocks o p (List.ofFn_injective blocks)

abbrev CW (n : ℕ) := Fin n → ZMod 3

noncomputable def pinCount {k a : ℕ} (G : SimpleGraph (Fin k⊕Fin a)) (x : CW k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ.filter (fun y : CW a => ∀ u v,G.Adj u v → Sum.elim x y u≠Sum.elim x y v)).card

theorem countsCongr {k a a' : ℕ} {G : SimpleGraph (Fin k⊕Fin a)} {H : SimpleGraph (Fin k⊕Fin a')}
    (e : (Fin k⊕Fin a) ≃ (Fin k⊕Fin a')) (pin : ∀ i : Fin k,e (Sum.inl i)=Sum.inl i)
    (edges : ∀ u v,H.Adj (e u) (e v) ↔ G.Adj u v) (x : CW k) :
    pinCount G x=pinCount H x := by
  classical
  have img (i : Fin a) : ∃ j,e (Sum.inr i)=Sum.inr j := by
    cases h : e (Sum.inr i) with
    | inr j => exact ⟨j,rfl⟩
    | inl j => cases e.injective (h.trans (pin j).symm)
  let f (i : Fin a) : Fin a' := Classical.choose (img i)
  have fi (i : Fin a) : e (Sum.inr i)=Sum.inr (f i) := Classical.choose_spec (img i)
  have inj : Function.Injective f := by
    intro i j h
    exact Sum.inr.inj (e.injective (by rw [fi,fi,h]))
  have onto : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := e.surjective (Sum.inr j)
    cases i with
    | inl i => rw [pin] at hi; cases hi
    | inr i => exact ⟨i,Sum.inr.inj ((fi i).symm.trans hi)⟩
  let d := Equiv.ofBijective f ⟨inj,onto⟩
  let transform (y : CW a) : CW a' := y ∘ d.symm
  have tr (y : CW a) (u : Fin k⊕Fin a) :
      Sum.elim x (transform y) (e u)=Sum.elim x y u := by
    cases u with
    | inl i => rw [pin]; rfl
    | inr i =>
      rw [fi]
      change y (d.symm (d i))=y i
      rw [Equiv.symm_apply_apply]
  have c (y : CW a) :
      (∀ u v,G.Adj u v → Sum.elim x y u≠Sum.elim x y v) ↔
      (∀ u v,H.Adj u v → Sum.elim x (transform y) u≠Sum.elim x (transform y) v) := by
    constructor
    · intro h u v e'
      obtain ⟨u,rfl⟩ := e.surjective u
      obtain ⟨v,rfl⟩ := e.surjective v
      rw [tr,tr]
      exact h _ _ ((edges _ _).mp e')
    · intro h u v e'
      simpa only [tr] using h (e u) (e v) ((edges _ _).mpr e')
  unfold pinCount
  refine card_bij (fun y _ => transform y) ?_ ?_ ?_
  · intro y h
    simpa only [mem_filter,mem_univ,true_and,c y] using h
  · intro y _ z _ eq
    funext j
    simpa [transform] using congrFun eq (d j)
  · intro z hz
    let y : CW a := z ∘ d
    have eq : transform y=z := by funext j; simp [transform,y]
    refine ⟨y,?_,eq⟩
    simp only [mem_filter,mem_univ,true_and,c y,eq] at hz ⊢
    exact hz

abbrev CodeMap (k r : ℕ) := CW k →ₗ[ZMod 3] CW r

def compatible {k r : ℕ} (A : CodeMap k r) (x : CW (k+r)) : Prop :=
  A (fun i => x (Fin.castAdd r i))=(fun i => x (Fin.natAdd k i))

noncomputable def fittingTarget {k r : ℕ} (A : CodeMap k r) (D : ℕ) (x : CW (k+r)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if compatible A x then 2*D else D

def fitting {k r a : ℕ} (A : CodeMap k r) (D : ℕ) (G : SimpleGraph (Fin (k+r)⊕Fin a)) : Prop :=
  ∀ x, 4*pinCount G x≤4*fittingTarget A D x+D ∧ 4*fittingTarget A D x≤4*pinCount G x+D

theorem identifies {k r a : ℕ} {A : CodeMap k r} {D : ℕ} {G : SimpleGraph (Fin (k+r)⊕Fin a)}
    (positive : 0<D) (h : fitting A D G) (x : CW (k+r)) :
    compatible A x ↔ 3*pinCount G (fun _ => 0)<4*pinCount G x := by
  have good : compatible A (fun _ => 0) := A.map_zero
  have zero := h (fun _ => 0)
  rw [fittingTarget,ite_eq_left good] at zero
  have hx := h x
  by_cases a : compatible A x
  · rw [fittingTarget,ite_eq_left a] at hx
    exact iff_of_true a (by omega)
  · rw [fittingTarget,ite_eq_right a] at hx
    exact iff_of_false a (by omega)

theorem sameCompatible {k r : ℕ} (A B : CodeMap k r)
    (h : ∀ x,compatible A x ↔ compatible B x) : A=B := by
  apply LinearMap.ext
  intro v
  let x : CW (k+r) := Sum.elim v (A v) ∘ (finSumFinEquiv (m:=k) (n:=r)).symm
  have left (i : Fin k) : x (Fin.castAdd r i)=v i := by
    change Sum.elim v (A v) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))=_
    simp
  have right (i : Fin r) : x (Fin.natAdd k i)=A v i := by
    change Sum.elim v (A v) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))=_
    simp
  have e := (h x).mp (by simp [compatible,left,right])
  exact (by simpa [compatible,left,right] using e.symm)

theorem orderedGraph {k a b w s : ℕ} {G : SimpleGraph (Fin k⊕Fin a)} (hk : 0 < k)
    (p : PathLayout G b w) (mark : Fin k→Fin b) (mono : StrictMono mark)
    (once : ∀ i j, Sum.inl i ∈ p.bag j ↔ j = mark i) (hs : w ≤ s) : Nonempty (GraphOrder G s) := by
  letI : Nonempty (Fin k⊕Fin a) := ⟨Sum.inl ⟨0,hk⟩⟩
  obtain ⟨o,sort⟩ := layoutSlots p
  let size : Fintype.card (Fin k⊕Fin a)=k+a := by simp
  let idx := o.order.trans (finCongr size)
  let slot (j : Fin (k+a)) : Fin s := (o.slot (idx.symm j)).castLE hs
  have ltIdx (u v : Fin k⊕Fin a) : idx u < idx v ↔ o.order u < o.order v := Iff.rfl
  have born (i : Fin k) : birth p (Sum.inl i)=mark i :=
    (once i _).mp ((lifeMem _ _ _).mp (min'_mem _ _))
  refine ⟨⟨idx,slot,?_,?_⟩⟩
  · intro i j ij
    apply (ltIdx _ _).mpr
    apply sort
    rw [born,born]
    exact mono ij
  · intro i j e ij x ix xj same
    have cmp {i j : Fin (k+a)} (h : i < j) : o.order (idx.symm i) < o.order (idx.symm j) :=
      (ltIdx _ _).mp (by simpa using h)
    apply o.latest _ _ e (cmp ij) _ (cmp ix) (cmp xj)
    exact Fin.ext (congrArg (fun t : Fin s => t.val) same)

structure ShortWitness {k r : ℕ} (T : ℕ) (A : CodeMap k r) where
  a : ℕ
  G : SimpleGraph (Fin (k+r)⊕Fin a)
  j : Fin T
  o : GraphOrder G (2^(j.val+1))
  len : (graphStream o).length≤T/(j.val+1)
  D : ℕ
  positive : 0 < D
  fits : fitting A D G

noncomputable def shortKey {k r T : ℕ} {A : CodeMap k r} (u : ShortWitness T A) : ShortCode T :=
  ⟨u.j,listCode _ (graphStream u.o)⟩

theorem keyUnique {k r T : ℕ} {A B : CodeMap k r}
    (u : ShortWitness T A) (v : ShortWitness T B) (h : shortKey u=shortKey v) : A=B := by
  obtain ⟨e,ep,eg⟩ := sameCode u.o v.o u.len v.len h
  have counts := countsCongr e ep eg
  apply sameCompatible A B
  intro x
  rw [identifies u.positive u.fits,identifies v.positive v.fits,counts x,counts (fun _ => 0)]

theorem shortStrict (B : ℕ) : Fintype.card (ShortCode ((B-1)/4)) < 2^B := by
  cases B with
  | zero => simp
  | succ B =>
    apply (shortCodeCard _).trans_lt
    apply Nat.pow_lt_pow_right (by decide)
    omega

theorem hardRows {k r : ℕ} (hk : 0 < k) (rk : r≤k) :
    ∃ U∈rowBatch k r, ¬ Nonempty (ShortWitness ((r*(k-1)-1)/4) (makeMap U)) := by
  classical
  by_contra h
  push Not at h
  let f (u : ↥(rowBatch k r)) := shortKey (Classical.choice (h u.val u.property))
  have inj : Function.Injective f := by
    intro u v e
    apply Subtype.ext
    apply mapRowsInj
    exact keyUnique (Classical.choice (h u.val u.property)) (Classical.choice (h v.val v.property)) e
  have c := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at c
  exact (shortStrict (r*(k-1))).not_ge ((batchCount hk r rk).trans c)

theorem layoutCode {k r a b w D B : ℕ} {G : SimpleGraph (Fin (k+r)⊕Fin a)} [DecidableRel G.Adj]
    {A : CodeMap k r} (hk : 0 < k) (p : PathLayout G b w) (mark : Fin (k+r)→Fin b)
    (mono : StrictMono mark) (once : ∀ i j, Sum.inl i∈p.bag j ↔ j=mark i)
    (d : 0 < D) (fit : fitting A D G) (small : 8*(1+k+r+a+G.edgeFinset.card)*SlotSize w < B) :
    Nonempty (ShortWitness ((B-1)/4) A) := by
  let T := (B-1)/4
  let m := SlotSize w
  let n := 1+k+r+a+G.edgeFinset.card
  have m0 : 0 < m := by change 0 < 1+Nat.log 2 (w+1); omega
  have small' : 8*n*m < B := small
  have normalized : 8*(n*m) < B := by rwa [← Nat.mul_assoc]
  have mn : m≤n*m := by
    simpa using Nat.mul_le_mul_right m (show 1≤n by dsimp [n]; omega)
  have mt : m≤T := by change m≤(B-1)/4; omega
  let j : Fin T := ⟨m-1,by omega⟩
  have step : j.val+1=m := by change m-1+1=m; omega
  have slot : w≤2^(j.val+1) := by
    rw [step]
    change w≤2^(1+Nat.log 2 (w+1))
    rw [Nat.add_comm 1]
    exact (Nat.le_succ w).trans (Nat.lt_pow_succ_log_self (by decide) (w+1)).le
  obtain ⟨o⟩ := orderedGraph (k:=k+r) (by omega) p mark mono once slot
  have len := streamLength o
  have l2 : (graphStream o).length≤2*n := by dsimp [n]; omega
  have z := Nat.mul_le_mul_right m l2
  have divBound : (graphStream o).length≤T/m := by
    rw [Nat.le_div_iff_mul_le m0]
    have low : 4*((graphStream o).length*m) ≤ 8*n*m := by
      calc
        _ ≤ 4*((2*n)*m) := Nat.mul_le_mul_left _ z
        _ = _ := by ring
    dsimp [T]
    omega
  have valid := divBound.trans_eq (congrArg (fun n : ℕ => T/n) step.symm)
  exact ⟨⟨a,G,j,o,valid,D,d,fit⟩⟩

theorem countLink {k a : ℕ} (G : SimpleGraph (Fin k⊕Fin a)) (x : Word k) :
    pinCount G x=extensionCount G x := by
  unfold pinCount extensionCount
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and,memb,legal]

theorem fittingWidths {k r a b w D : ℕ} (hk : 0 < k)
    {G : SimpleGraph (Fin (k+r)⊕Fin a)} (p : PathLayout G b w)
    (mark : Fin (k+r)→Fin b) (mono : StrictMono mark)
    (once : ∀ i j, Sum.inl i∈p.bag j ↔ j=mark i) (d : 0 < D)
    {A : CodeMap k r} (surj : Function.Surjective A) (fit : fitting A D G) :
    1+Nat.log 3 (r+1)+r/D≤5*(w+1) := by
  obtain ⟨S,fs,ds,sw,L,R,balance⟩ := layoutFactor hk G p.bag mark p.width p.covers p.edges p.convex mono once
  letI := fs
  letI := ds
  let pick (i : Word r) : Word k := Classical.choose (surj i)
  have hit (i : Word r) : A (pick i)=i := Classical.choose_spec (surj i)
  let left (i : Word r) := L (pick i)
  have bounds (i j : Word r) :
      let M := productMatrix left R i j
      let t := if i=j then 2*D else D
      4*M≤4*t+D ∧ 4*t≤4*M+D := by
    have h := fit (faceJoin (pick i) j)
    have comp : compatible A (faceJoin (pick i) j) ↔ i=j := by
      simp only [compatible,faceLeft,faceRight,hit]
    rw [countLink,balance] at h
    by_cases ij : i=j
    · rw [fittingTarget,ite_eq_left (comp.mpr ij)] at h
      simpa only [ite_eq_left ij,productMatrix,left] using h
    · rw [fittingTarget,ite_eq_right (fun x => ij (comp.mp x))] at h
      simpa only [ite_eq_right ij,productMatrix,left] using h
  apply matrixWidth r w D d sw left R
  constructor
  · intro i
    have h : 4*productMatrix left R i i≤4*(2*D)+D ∧
        4*(2*D)≤4*productMatrix left R i i+D := by simpa using bounds i i
    omega
  · intro i j ne
    have h := bounds i j
    simp only [ite_eq_right ne] at h
    omega

end PEqualNP.Outside.L_pcx_685_aux

open PEqualNP.Outside.L_pcx_685_aux in
theorem PEqualNP.Outside.L_pcx_685 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let W := fun t : ℕ => Fin t → ZMod 3
  ∃ C : ℕ, 0 < C ∧ ∀ k r : ℕ, 0 < r → r ≤ k →
    ∃ A : W k →ₗ[ZMod 3] W r, Function.Surjective A ∧
      A (fun _ => 1) = (fun _ => 1) ∧
      ∀ (a b w D : ℕ) (G : SimpleGraph (Fin (k+r) ⊕ Fin a))
          (bag : Fin b → Finset (Fin (k+r) ⊕ Fin a)) (mark : Fin (k+r) → Fin b),
        0 < D → (∀ j, (bag j).card ≤ w) → (∀ v, ∃ j, v ∈ bag j) →
        (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) →
        (∀ i j l, i ≤ j → j ≤ l → ∀ v, v ∈ bag i → v ∈ bag l → v ∈ bag j) →
        StrictMono mark → (∀ i j, Sum.inl i ∈ bag j ↔ j = mark i) →
        let F := fun x : W (k+r) => (Finset.univ.filter (fun y : W a =>
          let c := Sum.elim x y
          ∀ v u, G.Adj v u → c v ≠ c u)).card
        let target := fun x : W (k+r) =>
          if A (fun i : Fin k => x (Fin.castAdd r i)) =
              (fun i : Fin r => x (Fin.natAdd k i)) then 2 * D else D
        (∀ x, 4 * F x ≤ 4 * target x + D ∧ 4 * target x ≤ 4 * F x + D) →
        r * (k-1) ≤ C * (1+k+r+a+G.edgeFinset.card) * (1+Nat.log 2 (w+1)) ∧
          1 + Nat.log 3 (r+1) + r / D ≤ C * (w+1) := by
  classical
  refine ⟨8, by decide, ?_⟩
  intro k r hr rk
  have hk : 0 < k := by omega
  obtain ⟨U,hu,hard⟩ := hardRows hk rk
  have onto := mapOnto U hu
  refine ⟨makeMap U,onto,mapOnes U hu,?_⟩
  intro a b w D G bag mark d width cover edges convex mono pin
  change fitting (makeMap U) D G → _
  intro fit
  let p : PathLayout G b w := ⟨bag,cover,edges,convex,width⟩
  refine ⟨le_of_not_gt (fun too => hard (layoutCode hk p mark mono pin d fit too)),?_⟩
  exact (fittingWidths hk p mark mono pin d onto fit).trans (by omega)
