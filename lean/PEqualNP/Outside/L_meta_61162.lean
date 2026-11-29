import PEqualNP.Defs
import Mathlib.GroupTheory.Perm.Fin

namespace PEqualNP.Outside.L_meta_61162.Base

def Rook {n : Nat} (D : Finset (Fin n × Fin n)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b

def rows {n : Nat} (D : Finset (Fin n × Fin n)) : Finset (Fin n) := D.image Prod.fst

def cols {n : Nat} (D : Finset (Fin n × Fin n)) : Finset (Fin n) := D.image Prod.snd

def Off {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Prop :=
  z.1 ∈ rows D ∧ z.2 ∈ cols D ∧ z ∉ D

def Blank {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Prop :=
  z.1 ∉ rows D ∧ z.2 ∉ cols D

def mask {n : Nat} (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Prop :=
  Off D z ∨ Blank D z

noncomputable def avoid (s k : Nat) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun π : Equiv.Perm (Fin s) =>
    ∀ i : Fin s, i.val < k → π i ≠ i)).card

end PEqualNP.Outside.L_meta_61162.Base
namespace PEqualNP.Outside.L_meta_61162.Grid

open Base

variable {n : Nat} {D E : Finset (Fin n × Fin n)}

theorem mem_rows {x : Fin n} : x ∈ rows D ↔ ∃ a ∈ D, a.1 = x := Finset.mem_image

theorem mem_cols {y : Fin n} : y ∈ cols D ↔ ∃ a ∈ D, a.2 = y := Finset.mem_image

theorem rows_card (hD : Rook D) : (rows D).card = D.card :=
  Finset.card_image_of_injOn (fun a ha b hb eq => hD a ha b hb (Or.inl eq))

theorem cols_card (hD : Rook D) : (cols D).card = D.card :=
  Finset.card_image_of_injOn (fun a ha b hb eq => hD a ha b hb (Or.inr eq))

theorem card_le (hD : Rook D) : D.card ≤ n := by
  simpa only [rows_card hD, Fintype.card_fin] using (rows D).card_le_univ

theorem row_of_mem {q : Fin n × Fin n} (hq : q ∈ D) : q.1 ∈ rows D :=
  mem_rows.2 ⟨q,hq,rfl⟩

theorem col_of_mem {q : Fin n × Fin n} (hq : q ∈ D) : q.2 ∈ cols D :=
  mem_cols.2 ⟨q,hq,rfl⟩

private theorem row_ne {q : Fin n × Fin n} {x : Fin n} (hD : Rook D)
    (hq : q ∈ D) (hx : q.1 = x) {p : Fin n × Fin n} (hp : p ∈ D) :
    p.1 ≠ x ↔ p ≠ q := by
  rw [ne_eq, ne_eq]
  exact not_congr ⟨fun h => hD p hp q hq (Or.inl (h.trans hx.symm)),
    fun h => (congrArg Prod.fst h).trans hx⟩

private theorem col_ne {q : Fin n × Fin n} {y : Fin n} (hD : Rook D)
    (hq : q ∈ D) (hy : q.2 = y) {p : Fin n × Fin n} (hp : p ∈ D) :
    p.2 ≠ y ↔ p ≠ q := by
  rw [ne_eq, ne_eq]
  exact not_congr ⟨fun h => hD p hp q hq (Or.inr (h.trans hy.symm)),
    fun h => (congrArg Prod.snd h).trans hy⟩

private theorem row_missing {x : Fin n} (h : x ∉ rows D) {p : Fin n × Fin n}
    (hp : p ∈ D) : p.1 ≠ x := fun he => h (mem_rows.2 ⟨p,hp,he⟩)

private theorem col_missing {y : Fin n} (h : y ∉ cols D) {p : Fin n × Fin n}
    (hp : p ∈ D) : p.2 ≠ y := fun he => h (mem_cols.2 ⟨p,hp,he⟩)

theorem off_card_ge (z : Fin n × Fin n) (h : Off D z) : 2 ≤ D.card := by
  obtain ⟨p,hp,pz⟩ := mem_rows.1 h.1
  obtain ⟨q,hq,qz⟩ := mem_cols.1 h.2.1
  have hpq : p ≠ q := by
    intro he
    have hz : p = z := Prod.ext pz ((congrArg Prod.snd he).trans qz)
    exact h.2.2 (hz ▸ hp)
  exact Finset.one_lt_card.mpr ⟨p,hp,q,hq,hpq⟩

theorem residual_card (hD : Rook D) (z : Fin n × Fin n) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (D.filter fun a => a.1 ≠ z.1 ∧ a.2 ≠ z.2).card =
      if Off D z then D.card-2 else if Blank D z then D.card else D.card-1 := by
  classical
  by_cases hit : z ∈ D
  · have nooff : ¬ Off D z := fun h => h.2.2 hit
    have noblank : ¬ Blank D z := fun h => h.1 (row_of_mem hit)
    rw [ite_eq_right nooff, ite_eq_right noblank, ← Finset.card_erase_of_mem hit]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases ha : a ∈ D
    · simp [ha,row_ne hD hit rfl ha,col_ne hD hit rfl ha]
    · simp [ha]
  · by_cases rx : z.1 ∈ rows D <;> by_cases cy : z.2 ∈ cols D
    · obtain ⟨p,hp,pz⟩ := mem_rows.1 rx
      obtain ⟨q,hq,qz⟩ := mem_cols.1 cy
      have hpq : q ≠ p := by
        intro he
        have hz : p = z := Prod.ext pz ((congrArg Prod.snd he.symm).trans qz)
        exact hit (hz ▸ hp)
      have hof : Off D z := ⟨rx,cy,hit⟩
      have erase2 : ((D.erase p).erase q).card = D.card-2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq,hq⟩),
          Finset.card_erase_of_mem hp]
        omega
      rw [ite_eq_left hof,← erase2]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases ha : a ∈ D
      · simp only [ha,true_and,and_true,row_ne hD hp pz ha,col_ne hD hq qz ha]
        exact and_comm
      · simp [ha]
    · obtain ⟨p,hp,pz⟩ := mem_rows.1 rx
      have nooff : ¬ Off D z := fun h => cy h.2.1
      have noblank : ¬ Blank D z := fun h => h.1 rx
      rw [ite_eq_right nooff,ite_eq_right noblank,← Finset.card_erase_of_mem hp]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases ha : a ∈ D
      · simp [ha,row_ne hD hp pz ha,col_missing cy ha]
      · simp [ha]
    · obtain ⟨q,hq,qz⟩ := mem_cols.1 cy
      have nooff : ¬ Off D z := fun h => rx h.1
      have noblank : ¬ Blank D z := fun h => h.2 cy
      rw [ite_eq_right nooff,ite_eq_right noblank,← Finset.card_erase_of_mem hq]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases ha : a ∈ D
      · simp [ha,col_ne hD hq qz ha,row_missing rx ha]
      · simp [ha]
    · have nooff : ¬ Off D z := fun h => rx h.1
      have hblank : Blank D z := ⟨rx,cy⟩
      rw [ite_eq_right nooff,ite_eq_left hblank]
      congr 1
      ext a
      simp only [Finset.mem_filter]
      by_cases ha : a ∈ D
      · simp [ha,row_missing rx ha,col_missing cy ha]
      · simp [ha]


theorem eq_singletons (hD : D.card = 1) (hE : E.card = 1) (he : rows D = rows E ∧ cols D = cols E) :
    D = E := by
  obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hD
  obtain ⟨q,rfl⟩ := Finset.card_eq_one.mp hE
  have e1 : p.1 = q.1 := by simpa [rows] using he.1
  have e2 : p.2 = q.2 := by simpa [cols] using he.2
  rw [(Prod.ext e1 e2 : p = q)]

end PEqualNP.Outside.L_meta_61162.Grid
-- Matching factorization and exterior probes adapted from Great-Leader-of-ISLAND, PR #66460.
namespace PEqualNP.Outside.L_meta_61162.Donor

namespace Co61155Model

open Finset

abbrev Shore (n : ℕ) := Finset (Fin n)
abbrev Board (n : ℕ) := Finset (Fin n × Fin n)

def complSet {n : ℕ} (A : Shore n) : Shore n := Finset.univ \ A

def Fits {n : ℕ} (X : Board n) (U V : Shore n) (e : ↥U ≃ ↥V) : Prop :=
  ∀ i : ↥U, (i.val, (e i).val) ∈ X

def graph {n : ℕ} (U V : Shore n) (e : ↥U ≃ ↥V) : Board n :=
  (Finset.univ : Finset ↥U).map
    ⟨fun i => (i.val,(e i).val), fun _ _ eq => Subtype.ext (congrArg Prod.fst eq)⟩

@[simp] theorem mem_graph {n : ℕ} {U V : Shore n} (e : ↥U ≃ ↥V) (z : Fin n × Fin n) :
    z ∈ graph U V e ↔ ∃ i : ↥U, (i.val, (e i).val) = z := by
  unfold graph
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Finset.mem_univ _,hi⟩

theorem graph_grid {n : ℕ} {U V : Shore n} (e : ↥U ≃ ↥V) : graph U V e ⊆ U ×ˢ V := by
  intro z hz
  obtain ⟨i,rfl⟩ := (mem_graph e z).mp hz
  exact Finset.mem_product.mpr ⟨i.property,(e i).property⟩

theorem graph_fits {n : ℕ} {X : Board n} {U V : Shore n} (e : ↥U ≃ ↥V) :
    graph U V e ⊆ X ↔ Fits X U V e := by
  constructor
  · intro h i
    exact h ((mem_graph e _).mpr ⟨i,rfl⟩)
  · intro h z hz
    obtain ⟨i,rfl⟩ := (mem_graph e z).mp hz
    exact h i

theorem graph_rows {n : ℕ} {U V : Shore n} (e : ↥U ≃ ↥V) (i : Fin n) (hi : i ∈ U) :
    ((graph U V e).filter (fun z => z.1 = i)).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨(i,(e ⟨i,hi⟩).val), ?_⟩
  ext z
  rw [Finset.mem_filter, Finset.mem_singleton, mem_graph]
  constructor
  · rintro ⟨⟨j,rfl⟩,hj⟩
    have eq : j = (⟨i,hi⟩ : ↥U) := Subtype.ext hj
    rw [eq]
  · rintro rfl
    exact ⟨⟨⟨i,hi⟩,rfl⟩,rfl⟩

theorem graph_cols {n : ℕ} {U V : Shore n} (e : ↥U ≃ ↥V) (j : Fin n) (hj : j ∈ V) :
    ((graph U V e).filter (fun z => z.2 = j)).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨((e.symm ⟨j,hj⟩).val,j), ?_⟩
  ext z
  rw [Finset.mem_filter, Finset.mem_singleton, mem_graph]
  constructor
  · rintro ⟨⟨i,rfl⟩,hi⟩
    have eq : e i = (⟨j,hj⟩ : ↥V) := Subtype.ext hi
    have ei : i = e.symm ⟨j,hj⟩ := e.injective (eq.trans (e.apply_symm_apply _).symm)
    exact Prod.ext (congrArg Subtype.val ei) hi
  · rintro rfl
    exact ⟨⟨e.symm ⟨j,hj⟩, by simp⟩,rfl⟩

noncomputable def pieces {n : ℕ} (X : Board n) (U V : Shore n) : Finset (Board n) :=
  let good : Board n → Prop := fun W => W ⊆ X ∧
    (∀ i ∈ U, (W.filter (fun e => e.1 = i)).card = 1) ∧
    (∀ j ∈ V, (W.filter (fun e => e.2 = j)).card = 1)
  @Finset.filter _ good (fun W => Classical.propDecidable (good W)) (U ×ˢ V).powerset

theorem mem_pieces {n : ℕ} (X : Board n) (U V : Shore n) (W : Board n) :
    W ∈ pieces X U V ↔ W ⊆ U ×ˢ V ∧ W ⊆ X ∧
      (∀ i ∈ U, (W.filter (fun e => e.1 = i)).card = 1) ∧
      (∀ j ∈ V, (W.filter (fun e => e.2 = j)).card = 1) := by
  simp only [pieces, Finset.mem_filter, Finset.mem_powerset]

private theorem row_data {n : ℕ} {U V : Shore n} {W : Board n} (grid : W ⊆ U ×ˢ V)
    (rows : ∀ i ∈ U, (W.filter (fun z => z.1 = i)).card = 1) (i : ↥U) :
    ∃ z : Fin n × Fin n, z ∈ W ∧ z.1 = i.val ∧ z.2 ∈ V ∧
      ∀ x ∈ W, x.1 = i.val → x = z := by
  obtain ⟨z,eq⟩ := Finset.card_eq_one.mp (rows i.val i.property)
  have hz : z ∈ W.filter (fun x => x.1 = i.val) := eq.symm ▸ Finset.mem_singleton_self z
  obtain ⟨inside,src⟩ := Finset.mem_filter.mp hz
  refine ⟨z,inside,src,(Finset.mem_product.mp (grid inside)).2,?_⟩
  intro x hx hrow
  exact Finset.mem_singleton.mp (eq ▸ Finset.mem_filter.mpr ⟨hx,hrow⟩)

theorem graph_realize {n : ℕ} {U V : Shore n} {W : Board n} (grid : W ⊆ U ×ˢ V)
    (rows : ∀ i ∈ U, (W.filter (fun z => z.1 = i)).card = 1)
    (cols : ∀ j ∈ V, (W.filter (fun z => z.2 = j)).card = 1) :
    ∃ e : ↥U ≃ ↥V, graph U V e = W := by
  classical
  choose z hz src dst unique using row_data grid rows
  let f (i : ↥U) : ↥V := ⟨(z i).2,dst i⟩
  have column (j : ↥V) : ∃ x, x ∈ W ∧ x.2 = j.val ∧ ∀ y ∈ W, y.2 = j.val → y = x := by
    obtain ⟨x,eq⟩ := Finset.card_eq_one.mp (cols j.val j.property)
    have hx : x ∈ W.filter (fun y => y.2 = j.val) := eq.symm ▸ Finset.mem_singleton_self x
    refine ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2,?_⟩
    intro y hy hc
    exact Finset.mem_singleton.mp (eq ▸ Finset.mem_filter.mpr ⟨hy,hc⟩)
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨x,_,_,one⟩ := column (f j)
    have h₁ : z i = x := one (z i) (hz i) (congrArg Subtype.val eq)
    have h₂ : z j = x := one (z j) (hz j) rfl
    exact Subtype.ext ((src i).symm.trans ((congrArg Prod.fst (h₁.trans h₂.symm)).trans (src j)))
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨x,hx,hy,_⟩ := column j
    let i : ↥U := ⟨x.1,(Finset.mem_product.mp (grid hx)).1⟩
    have eq : x = z i := unique i x hx rfl
    refine ⟨i,Subtype.ext ?_⟩
    exact (congrArg Prod.snd eq).symm.trans hy
  let e : ↥U ≃ ↥V := Equiv.ofBijective f ⟨inj,surj⟩
  refine ⟨e,?_⟩
  ext x
  rw [mem_graph]
  constructor
  · rintro ⟨i,rfl⟩
    have eq : (i.val,(e i).val) = z i := Prod.ext (src i).symm rfl
    exact eq.symm ▸ hz i
  · intro hx
    let i : ↥U := ⟨x.1,(Finset.mem_product.mp (grid hx)).1⟩
    have eq : (i.val,(e i).val) = z i := Prod.ext (src i).symm rfl
    exact ⟨i,eq.trans (unique i x hx rfl).symm⟩

theorem graph_injective {n : ℕ} (U V : Shore n) : Function.Injective (graph U V) := by
  intro e f eq
  apply Equiv.ext
  intro i
  have hi : (i.val,(e i).val) ∈ graph U V f := eq ▸ (mem_graph e _).mpr ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := (mem_graph f _).mp hi
  have ij : j = i := Subtype.ext (congrArg Prod.fst hj)
  subst j
  exact Subtype.ext (congrArg Prod.snd hj.symm)

noncomputable def graphEquiv {n : ℕ} (X : Board n) (U V : Shore n) :
    {e : ↥U ≃ ↥V // Fits X U V e} ≃ ↥(pieces X U V) := by
  classical
  let go (p : {e : ↥U ≃ ↥V // Fits X U V e}) : ↥(pieces X U V) :=
    ⟨graph U V p.val,(mem_pieces X U V _).mpr ⟨graph_grid p.val,(graph_fits p.val).mpr p.property,
      graph_rows p.val,graph_cols p.val⟩⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · intro a b eq
    exact Subtype.ext (graph_injective U V (congrArg Subtype.val eq))
  · intro W
    obtain ⟨grid,inX,rows,cols⟩ := (mem_pieces X U V W.val).mp W.property
    obtain ⟨e,eq⟩ := graph_realize grid rows cols
    exact ⟨⟨e,(graph_fits e).mp (eq.symm ▸ inX)⟩,Subtype.ext eq⟩

end Co61155Model

namespace Co61155Outside

variable {α : Type*} [DecidableEq α]

private def partitionEquiv (S P : Finset α) (sub : P ⊆ S) :
    ↥S ≃ (↥P ⊕ ↥(S \ P)) where
  toFun x := if h : x.val ∈ P then Sum.inl ⟨x.val, h⟩
    else Sum.inr ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
  invFun := Sum.elim (fun x => ⟨x.val, sub x.property⟩)
    (fun x => ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩)
  left_inv x := by
    by_cases h : x.val ∈ P <;> simp [h]
  right_inv x := by
    rcases x with x | x
    · simp [x.property]
    · have h : x.val ∉ P := (Finset.mem_sdiff.mp x.property).2
      simp [h]

/-- Restrictive remaining rows are paired with distinct columns outside B.
The remaining two sets have equal cardinality and can be paired arbitrarily. -/
theorem exists_outside {n : ℕ} (A B U V : Finset (Fin n)) (uA : U ⊆ A) (vB : V ⊆ B)
    (same : U.card = V.card) (room : A.card + B.card - n ≤ U.card) :
    ∃ e : ↥((Finset.univ : Finset (Fin n)) \ U) ≃
          ↥((Finset.univ : Finset (Fin n)) \ V),
      ∀ i, ¬ (i.val ∈ A ∧ (e i).val ∈ B) := by
  classical
  let S := (Finset.univ : Finset (Fin n)) \ U
  let T := (Finset.univ : Finset (Fin n)) \ V
  let P := A \ U
  have complement_card (X : Finset (Fin n)) :
      ((Finset.univ : Finset (Fin n)) \ X).card = n - X.card := by
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ X)]
  have available : P.card ≤ ((Finset.univ : Finset (Fin n)) \ B).card := by
    change (A \ U).card ≤ _
    rw [Finset.card_sdiff_of_subset uA, complement_card]
    have bBound : B.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ B)
    omega
  obtain ⟨Q, qSub, qCard⟩ := Finset.exists_subset_card_eq available
  have pS : P ⊆ S := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  have qT : Q ⊆ T := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp (qSub hx)).2 (vB h)⟩
  have total : S.card = T.card := by
    change (Finset.univ \ U).card = (Finset.univ \ V).card
    rw [complement_card, complement_card, same]
  have residual : (S \ P).card = (T \ Q).card := by
    rw [Finset.card_sdiff_of_subset pS, Finset.card_sdiff_of_subset qT, total, qCard]
  let first : ↥P ≃ ↥Q := Fintype.equivOfCardEq (by simpa using qCard.symm)
  let rest : ↥(S \ P) ≃ ↥(T \ Q) := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact residual)
  let e := (partitionEquiv S P pS).trans
    ((Equiv.sumCongr first rest).trans (partitionEquiv T Q qT).symm)
  refine ⟨e, ?_⟩
  intro i h
  have hr : i.val ∈ P := Finset.mem_sdiff.mpr ⟨h.1, (Finset.mem_sdiff.mp i.property).2⟩
  have fromLeft : partitionEquiv S P pS i = Sum.inl ⟨i.val, hr⟩ := by
    simp [partitionEquiv, hr]
  have intoQ : (e i).val ∈ Q := by
    change ((partitionEquiv T Q qT).symm
      (Equiv.sumCongr first rest (partitionEquiv S P pS i))).val ∈ Q
    rw [fromLeft]
    exact (first ⟨i.val, hr⟩).property
  exact (Finset.mem_sdiff.mp (qSub intoQ)).2 h.2

end Co61155Outside

namespace Co61155Cut

open Co61155Model Finset

theorem same_line {α β : Type*} [DecidableEq α] [DecidableEq β]
    (key : α → β) (W : Finset α) {b : β}
    (unit : (W.filter (fun x => key x = b)).card = 1)
    {x y : α} (hx : x ∈ W) (hy : y ∈ W) (kx : key x = b) (ky : key y = b) : x = y := by
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp unit
  have xz := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨hx,kx⟩)
  have yz := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨hy,ky⟩)
  exact xz.trans yz.symm

private theorem keep_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (key : α → β) (W R : Finset α) (sub : R ⊆ W)
    (unit : ∀ b, (W.filter (fun x => key x = b)).card = 1)
    (b : β) (seen : b ∈ R.image key) : (R.filter (fun x => key x = b)).card = 1 := by
  obtain ⟨z,hz,kz⟩ := Finset.mem_image.mp seen
  apply Finset.card_eq_one.mpr
  refine ⟨z,?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hx,kx⟩
    exact same_line key W (unit b) (sub hx) (sub hz) kx kz
  · rintro rfl
    exact ⟨hz,kz⟩

theorem side_partition {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
    (key : α → β) (W B : Finset α)
    (unit : ∀ b, (W.filter (fun x => key x = b)).card = 1) :
    (W \ B).image key = Finset.univ \ (W ∩ B).image key := by
  ext b
  constructor
  · intro hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hy
    obtain ⟨x,xx,kx⟩ := Finset.mem_image.mp hx
    obtain ⟨y,yy,ky⟩ := Finset.mem_image.mp hy
    have eq : x = y := same_line key W (unit b) (Finset.mem_sdiff.mp xx).1 (Finset.mem_inter.mp yy).1 kx ky
    exact (Finset.mem_sdiff.mp xx).2 (eq.symm ▸ (Finset.mem_inter.mp yy).2)
  · intro h
    obtain ⟨x,eq⟩ := Finset.card_eq_one.mp (unit b)
    have hx : x ∈ W.filter (fun y => key y = b) := eq.symm ▸ Finset.mem_singleton_self x
    obtain ⟨inW,kx⟩ := Finset.mem_filter.mp hx
    have noB : x ∉ B := fun inB => (Finset.mem_sdiff.mp h).2
      (Finset.mem_image.mpr ⟨x,Finset.mem_inter.mpr ⟨inW,inB⟩,kx⟩)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨inW,noB⟩,kx⟩

def keys {n : ℕ} (W : Board n) (A B : Shore n) : Shore n × Shore n :=
  let M := W ∩ (A ×ˢ B)
  (M.image Prod.fst, M.image Prod.snd)

def entries {n : ℕ} (X Y : Board n) (A B : Shore n) : Board n :=
  (X ∩ (A ×ˢ B)) ∪ (Y \ (A ×ˢ B))

def Admissible {n : ℕ} (A B U V : Shore n) : Prop :=
  U ⊆ A ∧ V ⊆ B ∧ U.card = V.card ∧ A.card + B.card - n ≤ U.card

theorem divide {n : ℕ} (X Y W : Board n) (A B : Shore n)
    (full : W ∈ pieces (entries X Y A B) Finset.univ Finset.univ) :
    let pair := keys W A B
    Admissible A B pair.1 pair.2 ∧
    W ∩ (A ×ˢ B) ∈ pieces X pair.1 pair.2 ∧
    W \ (A ×ˢ B) ∈ pieces (Y \ (A ×ˢ B)) (complSet pair.1) (complSet pair.2) := by
  classical
  let box := A ×ˢ B
  let M := W ∩ box
  let E := W \ box
  let U := M.image Prod.fst
  let V := M.image Prod.snd
  obtain ⟨_,allowed,rows,cols⟩ := (mem_pieces _ _ _ _).mp full
  have r (i : Fin n) := rows i (Finset.mem_univ i)
  have c (j : Fin n) := cols j (Finset.mem_univ j)
  have lin (z : Fin n × Fin n) (hz : z ∈ M) : z ∈ X := by
    obtain ⟨hw,hb⟩ := Finset.mem_inter.mp hz
    rcases Finset.mem_union.mp (allowed hw) with hx | hy
    · exact (Finset.mem_inter.mp hx).1
    · exact ((Finset.mem_sdiff.mp hy).2 hb).elim
  have ein (z : Fin n × Fin n) (hz : z ∈ E) : z ∈ Y \ box := by
    obtain ⟨hw,hb⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp (allowed hw) with hx | hy
    · exact (hb (Finset.mem_inter.mp hx).2).elim
    · exact hy
  have inner : M ∈ pieces X U V := by
    refine (mem_pieces _ _ _ _).mpr ⟨?_,lin,?_,?_⟩
    · intro z hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
    · exact keep_one Prod.fst W M Finset.inter_subset_left r
    · exact keep_one Prod.snd W M Finset.inter_subset_left c
  have imageR : E.image Prod.fst = complSet U := side_partition Prod.fst W box r
  have imageC : E.image Prod.snd = complSet V := side_partition Prod.snd W box c
  have outer : E ∈ pieces (Y \ box) (complSet U) (complSet V) := by
    rw [← imageR, ← imageC]
    refine (mem_pieces _ _ _ _).mpr ⟨?_,ein,?_,?_⟩
    · intro z hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
    · exact keep_one Prod.fst W E Finset.sdiff_subset r
    · exact keep_one Prod.snd W E Finset.sdiff_subset c
  have uA : U ⊆ A := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_product.mp (Finset.mem_inter.mp hz).2).1
  have vB : V ⊆ B := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_product.mp (Finset.mem_inter.mp hz).2).2
  have same : U.card = V.card := by
    obtain ⟨grid,_,rr,cc⟩ := (mem_pieces _ _ _ _).mp inner
    obtain ⟨e,_⟩ := graph_realize grid rr cc
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have room : A.card+B.card-n ≤ U.card := by
    obtain ⟨grid,_,rr,cc⟩ := (mem_pieces _ _ _ _).mp outer
    obtain ⟨e,eE⟩ := graph_realize grid rr cc
    let embedSource (x : ↥(A \ U)) : ↥(complSet U) :=
      ⟨x.val,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp x.property).2⟩⟩
    have target (x : ↥(A \ U)) : (e (embedSource x)).val ∈ complSet B := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro bad
      have inE : (x.val, (e (embedSource x)).val) ∈ E :=
        eE ▸ (mem_graph e _).mpr ⟨embedSource x,rfl⟩
      exact (Finset.mem_sdiff.mp inE).2
        (Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp x.property).1,bad⟩)
    let embedTarget (x : ↥(A \ U)) : ↥(complSet B) := ⟨(e (embedSource x)).val,target x⟩
    have inj : Function.Injective embedTarget := by
      intro i j eq
      have hv : (e (embedSource i)).val = (e (embedSource j)).val :=
        congrArg (fun v : ↥(complSet B) => v.val) eq
      have h : embedSource i = embedSource j := e.injective (Subtype.ext hv)
      have ht : i.val = j.val := congrArg (fun v : ↥(complSet U) => v.val) h
      exact Subtype.ext ht
    have capacity : (A \ U).card ≤ (complSet B).card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective embedTarget inj
    rw [Finset.card_sdiff_of_subset uA, complSet, Finset.card_sdiff_of_subset (Finset.subset_univ B)] at capacity
    have an : U.card ≤ A.card := Finset.card_le_card uA
    have bn : B.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ B)
    simp only [Finset.card_univ, Fintype.card_fin] at capacity
    omega
  exact ⟨⟨uA,vB,same,room⟩,inner,outer⟩

end Co61155Cut

namespace Co61155Join

open Co61155Model Co61155Cut Finset

theorem filled_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (key : α → β) (W : Finset α) (U : Finset β) (sub : ∀ z ∈ W, key z ∈ U)
    (unit : ∀ i ∈ U, (W.filter (fun z => key z = i)).card = 1) : W.image key = U := by
  ext i
  constructor
  · intro present
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp present
    exact sub z hz
  · intro hi
    obtain ⟨z,eq⟩ := Finset.card_eq_one.mp (unit i hi)
    have hz : z ∈ W.filter (fun x => key x = i) := eq.symm ▸ Finset.mem_singleton_self z
    exact Finset.mem_image.mpr ⟨z,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩

private theorem merge_lines {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
    (key : α → β) (I E : Finset α) (U : Finset β)
    (inI : ∀ z ∈ I, key z ∈ U) (inE : ∀ z ∈ E, key z ∉ U)
    (i1 : ∀ i ∈ U, (I.filter (fun z => key z = i)).card = 1)
    (e1 : ∀ i ∉ U, (E.filter (fun z => key z = i)).card = 1) (i : β) :
    ((I ∪ E).filter (fun z => key z = i)).card = 1 := by
  by_cases hi : i ∈ U
  · have eq : (I ∪ E).filter (fun z => key z = i) = I.filter (fun z => key z = i) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hz,eq⟩
        exact ⟨hz.resolve_right (fun he => inE z he (eq.symm ▸ hi)),eq⟩
      · exact fun ⟨hz,eq⟩ => ⟨Or.inl hz,eq⟩
    rw [eq, i1 i hi]
  · have eq : (I ∪ E).filter (fun z => key z = i) = E.filter (fun z => key z = i) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hz,eq⟩
        exact ⟨hz.resolve_left (fun hI => hi (eq ▸ inI z hI)),eq⟩
      · exact fun ⟨hz,eq⟩ => ⟨Or.inr hz,eq⟩
    rw [eq, e1 i hi]

theorem join {n : ℕ} (X Y I E : Board n) (A B U V : Shore n)
    (uA : U ⊆ A) (vB : V ⊆ B)
    (inner : I ∈ pieces X U V)
    (outer : E ∈ pieces (Y \ (A ×ˢ B)) (complSet U) (complSet V)) :
    I ∪ E ∈ pieces (entries X Y A B) Finset.univ Finset.univ ∧
    (I ∪ E) ∩ (A ×ˢ B) = I ∧ (I ∪ E) \ (A ×ˢ B) = E ∧
    keys (I ∪ E) A B = (U,V) := by
  classical
  obtain ⟨ig,ix,ir,ic⟩ := (mem_pieces _ _ _ _).mp inner
  obtain ⟨eg,ey,er,ec⟩ := (mem_pieces _ _ _ _).mp outer
  have ui (z : Fin n × Fin n) (hz : z ∈ I) : z.1 ∈ U := (Finset.mem_product.mp (ig hz)).1
  have vi (z : Fin n × Fin n) (hz : z ∈ I) : z.2 ∈ V := (Finset.mem_product.mp (ig hz)).2
  have ue (z : Fin n × Fin n) (hz : z ∈ E) : z.1 ∉ U :=
    (Finset.mem_sdiff.mp (Finset.mem_product.mp (eg hz)).1).2
  have ve (z : Fin n × Fin n) (hz : z ∈ E) : z.2 ∉ V :=
    (Finset.mem_sdiff.mp (Finset.mem_product.mp (eg hz)).2).2
  have boxI (z : Fin n × Fin n) (hz : z ∈ I) : z ∈ A ×ˢ B :=
    Finset.mem_product.mpr ⟨uA (ui z hz),vB (vi z hz)⟩
  have notE (z : Fin n × Fin n) (hz : z ∈ E) : z ∉ A ×ˢ B := (Finset.mem_sdiff.mp (ey hz)).2
  have whole : I ∪ E ∈ pieces (entries X Y A B) Finset.univ Finset.univ := by
    apply (mem_pieces _ _ _ _).mpr
    refine ⟨?_,?_,?_,?_⟩
    · intro z _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ix hz,boxI z hz⟩)
      · exact Finset.mem_union_right _ (ey hz)
    · intro i _
      exact merge_lines Prod.fst I E U ui ue ir
        (fun j h => er j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)) i
    · intro i _
      exact merge_lines Prod.snd I E V vi ve ic
        (fun j h => ec j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)) i
  have cutI : (I ∪ E) ∩ (A ×ˢ B) = I := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h,hbox⟩
      exact h.resolve_right (fun he => notE z he hbox)
    · exact fun hi => ⟨Or.inl hi,boxI z hi⟩
  have cutE : (I ∪ E) \ (A ×ˢ B) = E := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h,hbox⟩
      exact h.resolve_left (fun hi => hbox (boxI z hi))
    · exact fun he => ⟨Or.inr he,notE z he⟩
  refine ⟨whole,cutI,cutE,?_⟩
  change (((I ∪ E) ∩ (A ×ˢ B)).image Prod.fst,((I ∪ E) ∩ (A ×ˢ B)).image Prod.snd) = (U,V)
  rw [cutI, filled_image Prod.fst I U ui ir, filled_image Prod.snd I V vi ic]

end Co61155Join

namespace Co61155Factor

open Co61155Model Co61155Cut Co61155Join Finset

noncomputable def keySet {n : ℕ} (A B : Shore n) : Finset (Shore n × Shore n) := by
  classical
  exact (A.powerset ×ˢ B.powerset).filter (fun p => p.1.card = p.2.card ∧ A.card+B.card-n ≤ p.1.card)

theorem mem_keySet {n : ℕ} (A B : Shore n) (p : Shore n × Shore n) :
    p ∈ keySet A B ↔ Admissible A B p.1 p.2 := by
  classical
  simp only [keySet, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Admissible, and_assoc]

noncomputable def entire {n : ℕ} (X Y : Board n) (A B : Shore n) : Finset (Board n) :=
  pieces (entries X Y A B) Finset.univ Finset.univ

noncomputable def outerPieces {n : ℕ} (Y : Board n) (A B : Shore n) (p : Shore n × Shore n) : Finset (Board n) :=
  pieces (Y \ (A ×ˢ B)) (complSet p.1) (complSet p.2)

private noncomputable def group {n : ℕ} (X Y : Board n) (A B : Shore n) (p : Shore n × Shore n) :
    Finset (Board n) := by
  classical
  exact (entire X Y A B).filter (fun W => keys W A B = p)

private theorem group_card {n : ℕ} (X Y : Board n) (A B : Shore n) (p : Shore n × Shore n)
    (good : Admissible A B p.1 p.2) :
    (group X Y A B p).card = (pieces X p.1 p.2).card * (outerPieces Y A B p).card := by
  classical
  let I := pieces X p.1 p.2
  let E := outerPieces Y A B p
  let box := A ×ˢ B
  suffices (group X Y A B p).card = (I ×ˢ E).card by
    simpa only [Finset.card_product] using this
  apply Finset.card_bij' (fun W _ => (W ∩ box,W \ box)) (fun z _ => z.1 ∪ z.2)
  · intro W hW
    obtain ⟨wf,key⟩ := Finset.mem_filter.mp hW
    have parts := divide X Y W A B wf
    dsimp only at parts
    rw [key] at parts
    exact Finset.mem_product.mpr ⟨parts.2.1,parts.2.2⟩
  · intro z hz
    obtain ⟨hi,he⟩ := Finset.mem_product.mp hz
    obtain ⟨wf,_,_,key⟩ := join X Y z.1 z.2 A B p.1 p.2 good.1 good.2.1 hi he
    exact Finset.mem_filter.mpr ⟨wf,key⟩
  · intro W _
    ext z
    by_cases h : z ∈ box <;> simp [h]
  · intro z hz
    obtain ⟨hi,he⟩ := Finset.mem_product.mp hz
    obtain ⟨_,hI,hE,_⟩ := join X Y z.1 z.2 A B p.1 p.2 good.1 good.2.1 hi he
    exact Prod.ext hI hE

theorem factor {n : ℕ} (X Y : Board n) (A B : Shore n) :
    (entire X Y A B).card = ∑ p ∈ keySet A B, (pieces X p.1 p.2).card * (outerPieces Y A B p).card := by
  classical
  let W := entire X Y A B
  let Q := keySet A B
  have maps (z : Board n) (hz : z ∈ W) : keys z A B ∈ Q :=
    (mem_keySet _ _ _).mpr (divide X Y z A B hz).1
  calc
    _ = ∑ z ∈ W, (1 : ℕ) := by simp [W]
    _ = ∑ p ∈ Q, ∑ z ∈ W with keys z A B = p, (1 : ℕ) :=
      (Finset.sum_fiberwise_of_maps_to maps _).symm
    _ = ∑ p ∈ Q, (group X Y A B p).card := by
      apply Finset.sum_congr rfl
      intro p _
      have same : W.filter (fun z => keys z A B = p) = group X Y A B p := by
        ext z
        simp only [group,W,Finset.mem_filter]
      rw [same]
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      exact group_card X Y A B p ((mem_keySet _ _ _).mp hp)

end Co61155Factor

namespace Co61155Probe

open Co61155Model Co61155Cut Co61155Join Co61155Factor Finset

theorem compl_twice {n : ℕ} (U : Shore n) : complSet (complSet U) = U := by
  classical
  ext x
  simp [complSet]

private theorem forced {n : ℕ} (X Y W : Board n) (A B U V : Shore n)
    (hY : Y ∈ outerPieces Y A B (U,V))
    (full : W ∈ entire X Y A B) : W \ (A ×ˢ B) = Y := by
  classical
  let box := A ×ˢ B
  obtain ⟨grid,valid,Yrow,Ycol⟩ := (mem_pieces _ _ _ _).mp hY
  obtain ⟨_,allowed,Wrow,Wcol⟩ := (mem_pieces _ _ _ _).mp full
  have cutSub : W \ box ⊆ Y := by
    intro z hz
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp (allowed hw) with inner | outer
    · exact (hn (Finset.mem_inter.mp inner).2).elim
    · exact (Finset.mem_sdiff.mp outer).1
  apply Finset.Subset.antisymm cutSub
  intro z hz
  have rawSides := Finset.mem_product.mp (grid hz)
  have noBox : z ∉ box := (Finset.mem_sdiff.mp (valid hz)).2
  refine Finset.mem_sdiff.mpr ⟨?_,noBox⟩
  by_cases hA : z.1 ∈ A
  · have hB : z.2 ∉ B := fun yes => noBox (Finset.mem_product.mpr ⟨hA,yes⟩)
    obtain ⟨w,eq⟩ := Finset.card_eq_one.mp (Wcol z.2 (Finset.mem_univ z.2))
    have hw : w ∈ W.filter (fun p => p.2 = z.2) := eq.symm ▸ Finset.mem_singleton_self w
    obtain ⟨inside,coord⟩ := Finset.mem_filter.mp hw
    have out : w ∉ box := fun yes => hB (coord ▸ (Finset.mem_product.mp yes).2)
    have eqw : w = z := same_line Prod.snd Y (Ycol z.2 rawSides.2)
      (cutSub (Finset.mem_sdiff.mpr ⟨inside,out⟩)) hz coord rfl
    exact eqw ▸ inside
  · obtain ⟨w,eq⟩ := Finset.card_eq_one.mp (Wrow z.1 (Finset.mem_univ z.1))
    have hw : w ∈ W.filter (fun p => p.1 = z.1) := eq.symm ▸ Finset.mem_singleton_self w
    obtain ⟨inside,coord⟩ := Finset.mem_filter.mp hw
    have out : w ∉ box := fun yes => hA (coord ▸ (Finset.mem_product.mp yes).1)
    have eqw : w = z := same_line Prod.fst Y (Yrow z.1 rawSides.1)
      (cutSub (Finset.mem_sdiff.mpr ⟨inside,out⟩)) hz coord rfl
    exact eqw ▸ inside

theorem probes {n : ℕ} (A B U V : Shore n) (good : Admissible A B U V) :
    ∃ Y : Board n, Disjoint Y (A ×ˢ B) ∧ ∀ X, (entire X Y A B).card = (pieces X U V).card := by
  classical
  obtain ⟨e,avoids⟩ := Co61155Outside.exists_outside A B U V good.1 good.2.1 good.2.2.1 good.2.2.2
  let Y := graph (complSet U) (complSet V) e
  have safe (z : Fin n × Fin n) (hz : z ∈ Y) : z ∉ A ×ˢ B := by
    obtain ⟨i,rfl⟩ := (mem_graph e z).mp hz
    exact fun hb => avoids i (Finset.mem_product.mp hb)
  have hy : Y ∈ outerPieces Y A B (U,V) :=
    (mem_pieces _ _ _ _).mpr ⟨graph_grid e,fun _ hz => Finset.mem_sdiff.mpr ⟨hz,safe _ hz⟩,
      graph_rows e,graph_cols e⟩
  have syR : Y.image Prod.fst = complSet U := filled_image Prod.fst Y _
      (fun _ hz => (Finset.mem_product.mp (graph_grid e hz)).1) (graph_rows e)
  have syC : Y.image Prod.snd = complSet V := filled_image Prod.snd Y _
      (fun _ hz => (Finset.mem_product.mp (graph_grid e hz)).2) (graph_cols e)
  refine ⟨Y,Finset.disjoint_left.mpr safe,?_⟩
  intro X
  let block := A ×ˢ B
  apply Finset.card_bij' (fun W _ => W ∩ block) (fun I _ => I ∪ Y)
  · intro W hw
    have split := divide X Y W A B hw
    dsimp only at split
    have YW : W \ block = Y := forced X Y W A B U V hy hw
    obtain ⟨_,_,Wr,Wc⟩ := (mem_pieces _ _ _ _).mp hw
    have rowSplit : (W \ block).image Prod.fst = complSet ((W ∩ block).image Prod.fst) :=
      side_partition Prod.fst W block (fun j => Wr j (Finset.mem_univ _))
    have colSplit : (W \ block).image Prod.snd = complSet ((W ∩ block).image Prod.snd) :=
      side_partition Prod.snd W block (fun j => Wc j (Finset.mem_univ _))
    rw [YW,syR] at rowSplit
    rw [YW,syC] at colSplit
    have rowKey : (W ∩ block).image Prod.fst = U := by
      have eq := congrArg complSet rowSplit.symm
      simpa only [compl_twice] using eq
    have colKey : (W ∩ block).image Prod.snd = V := by
      have eq := congrArg complSet colSplit.symm
      simpa only [compl_twice] using eq
    have key : keys W A B = (U,V) := Prod.ext rowKey colKey
    rw [key] at split
    exact split.2.1
  · intro I hi
    exact (join X Y I Y A B U V good.1 good.2.1 hi hy).1
  · intro W hw
    have YW : W \ block = Y := forced X Y W A B U V hy hw
    rw [← YW]
    ext z
    by_cases hz : z ∈ block <;> simp [hz]
  · intro I hi
    exact (join X Y I Y A B U V good.1 good.2.1 hi hy).2.1

end Co61155Probe

namespace Co61155Exact

open Co61155Model Co61155Cut Co61155Factor Co61155Probe Finset

noncomputable def permSet {n : ℕ} (X : Board n) : Finset (Equiv.Perm (Fin n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun π => ∀ i, (i,π i) ∈ X)

@[simp] theorem mem_permSet {n : ℕ} (X : Board n) (p : Equiv.Perm (Fin n)) :
    p ∈ permSet X ↔ ∀ i, (i,p i) ∈ X := by
  simp only [permSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem perm_count {n : ℕ} (X : Board n) :
    (permSet X).card = (pieces X Finset.univ Finset.univ).card := by
  classical
  let S : Shore n := Finset.univ
  let all : ↥S ≃ Fin n :=
    ⟨Subtype.val,fun k => ⟨k,Finset.mem_univ k⟩,fun k => Subtype.ext rfl,fun _ => rfl⟩
  let f (p : Equiv.Perm (Fin n)) : Equiv.Perm ↥S := (all.trans p).trans all.symm
  let g (p : Equiv.Perm ↥S) : Equiv.Perm (Fin n) := (all.symm.trans p).trans all
  let chosen : ↥(permSet X) ≃ {e : ↥S ≃ ↥S // Fits X S S e} :=
    { toFun := fun p => ⟨f p.val,fun i => (mem_permSet X p.val).mp p.property i.val⟩
      invFun := fun p => ⟨g p.val,(mem_permSet X _).mpr (fun i => p.property (all.symm i))⟩
      left_inv := by intro p; apply Subtype.ext; apply Equiv.ext; intro i; rfl
      right_inv := by intro p; apply Subtype.ext; apply Equiv.ext; intro i; apply Subtype.ext; rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr (chosen.trans (graphEquiv X S S))

end Co61155Exact

end PEqualNP.Outside.L_meta_61162.Donor
namespace PEqualNP.Outside.L_meta_61162.Recurrence

private abbrev Perm (s : Nat) := Equiv.Perm (Fin s)

private def Avoids {s : Nat} (k : Nat) (π : Perm s) : Prop :=
  ∀ i : Fin s, i.val < k → π i ≠ i

private noncomputable def allowed (s k : Nat) : Finset (Perm s) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (Avoids k)

private theorem mem_allowed {s k : Nat} {π : Perm s} :
    π ∈ allowed s k ↔ Avoids k π := by
  unfold allowed
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def pivot (s k : Nat) (hk : k ≤ s) : Fin (s+1) := ⟨k, Nat.lt_succ_of_le hk⟩

private def relabel (s k : Nat) (hk : k ≤ s) : Equiv.Perm (Fin (s+1)) :=
  Equiv.swap 0 (pivot s k hk)

private theorem relabel_zero (s k : Nat) (hk : k ≤ s) :
    relabel s k hk 0 = pivot s k hk := Equiv.swap_apply_left _ _

private theorem relabel_lt {s k : Nat} (hk : k ≤ s) (j : Fin s) :
    (relabel s k hk j.succ).val < k ↔ j.val < k := by
  by_cases he : j.succ = pivot s k hk
  · have hv : j.val+1 = k := congrArg Fin.val he
    simp only [he, relabel, Equiv.swap_apply_right, Fin.val_zero]
    omega
  · have hval : j.val+1 ≠ k := fun h => he (Fin.ext h)
    rw [relabel, Equiv.swap_apply_of_ne_of_ne j.succ_ne_zero he, Fin.val_succ]
    omega

private def relabelPerm {s k : Nat} (hk : k ≤ s) :
    (Fin (s+1) × Perm s) ≃ Perm (s+1) :=
  Equiv.Perm.decomposeFin.symm.trans (relabel s k hk).permCongr

private def lift {s k : Nat} (hk : k ≤ s) (ρ : Perm s) : Perm (s+1) :=
  relabelPerm hk (0,ρ)

private theorem eval_pivot {s k : Nat} (hk : k ≤ s) (b : Fin (s+1)) (ρ : Perm s) :
    relabelPerm hk (b,ρ) (pivot s k hk) = relabel s k hk b := by
  rw [relabelPerm, Equiv.trans_apply, Equiv.permCongr_apply, ← relabel_zero s k hk,
    Equiv.symm_apply_apply, Equiv.Perm.decomposeFin_symm_apply_zero]

private theorem lift_fixes_pivot {s k : Nat} (hk : k ≤ s) (ρ : Perm s) :
    lift hk ρ (pivot s k hk) = pivot s k hk := by
  rw [lift, eval_pivot, relabel_zero]

private theorem lift_apply {s k : Nat} (hk : k ≤ s) (ρ : Perm s) (j : Fin s) :
    lift hk ρ (relabel s k hk j.succ) = relabel s k hk (ρ j).succ := by
  simp [lift, relabelPerm]

private theorem lift_avoids {s k : Nat} (hk : k ≤ s) (ρ : Perm s) :
    Avoids k (lift hk ρ) ↔ Avoids k ρ := by
  constructor
  · intro h j hj hfixed
    have no := h (relabel s k hk j.succ) ((relabel_lt hk j).mpr hj)
    exact no (by rw [lift_apply, hfixed])
  · intro h i hi hfixed
    have hn : (relabel s k hk).symm i ≠ 0 := by
      intro he
      have eq : i = pivot s k hk := by
        rw [← relabel_zero s k hk, ← he, Equiv.apply_symm_apply]
      have iv : i.val = k := congrArg Fin.val eq
      omega
    obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero hn
    have eq : relabel s k hk j.succ = i := by
      rw [hj, Equiv.apply_symm_apply]
    rw [← eq] at hi hfixed
    rw [lift_apply] at hfixed
    have same := (relabel s k hk).injective hfixed
    exact h j ((relabel_lt hk j).mp hi) (Fin.succ_injective _ same)

private theorem lift_surj_fixed {s k : Nat} (hk : k ≤ s) {π : Perm (s+1)}
    (h : π (pivot s k hk) = pivot s k hk) : ∃ ρ : Perm s, lift hk ρ = π := by
  obtain ⟨⟨b,ρ⟩,rfl⟩ := (relabelPerm hk).surjective π
  rw [eval_pivot, ← relabel_zero s k hk] at h
  have zero : b = 0 := (relabel s k hk).injective h
  subst b
  exact ⟨ρ,rfl⟩

private theorem one_more {s k : Nat} (hk : k ≤ s) (π : Perm (s+1)) :
    Avoids (k+1) π ↔ Avoids k π ∧ π (pivot s k hk) ≠ pivot s k hk := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h (pivot s k hk) (by simp [pivot])⟩
  · rintro ⟨h,fixed⟩ i hi
    by_cases before : i.val < k
    · exact h i before
    · have e : i = pivot s k hk := by
        apply Fin.ext
        change i.val = k
        omega
      simpa only [e] using fixed

theorem step (s k : Nat) (hk : k ≤ s) :
    Base.avoid (s+1) (k+1) + Base.avoid s k = Base.avoid (s+1) k := by
  classical
  let fixes (π : Perm (s+1)) : Prop := π (pivot s k hk) = pivot s k hk
  have addNew : ((allowed (s+1) k).filter fun π => ¬ fixes π) =
      allowed (s+1) (k+1) := by
    ext π
    simp only [Finset.mem_filter, mem_allowed, fixes]
    exact (one_more hk π).symm
  have fixedImage : (allowed s k).image (lift hk) = (allowed (s+1) k).filter fixes := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_image, mem_allowed]
    constructor
    · rintro ⟨ρ,hρ,rfl⟩
      exact ⟨(lift_avoids hk ρ).mpr hρ,lift_fixes_pivot hk ρ⟩
    · rintro ⟨hπ,hp⟩
      obtain ⟨ρ,rfl⟩ := lift_surj_fixed hk hp
      exact ⟨ρ,(lift_avoids hk ρ).mp hπ,rfl⟩
  have lift_inj : Function.Injective (lift hk) := fun a b h =>
    congrArg Prod.snd ((relabelPerm hk).injective h)
  have cards := Finset.card_filter_add_card_filter_not (s := allowed (s+1) k) fixes
  rw [addNew, ← fixedImage, Finset.card_image_of_injective _ lift_inj, Nat.add_comm] at cards
  exact cards

end PEqualNP.Outside.L_meta_61162.Recurrence
namespace PEqualNP.Outside.L_meta_61162.Modular

theorem avoid_zero (s : Nat) : Base.avoid s 0 = s.factorial := by
  let : ∀ P : Prop, Decidable P := Classical.propDecidable
  unfold Base.avoid
  rw [Finset.filter_true_of_mem (fun _ _ i hi => (Nat.not_lt_zero i.val hi).elim),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem vanish {M d s k : Nat} (hd : M ∣ d.factorial) (h : k + d ≤ s) :
    M ∣ Base.avoid s k := by
  induction k generalizing s with
  | zero =>
      rw [avoid_zero]
      exact hd.trans (Nat.factorial_dvd_factorial (by omega))
  | succ k ih =>
      cases s with
      | zero => omega
      | succ s =>
          have drop := ih (s := s) (by omega)
          apply (Nat.dvd_add_iff_left drop).mpr
          rw [Recurrence.step s k (by omega)]
          exact ih (s := s+1) (by omega)

theorem critical {M d s k : Nat} (hd : M ∣ d.factorial) (hpos : 0 < d)
    (hmin : ∀ j < d, ¬ M ∣ j.factorial) (h : k + d = s + 1) :
    ¬ M ∣ Base.avoid s k := by
  induction k generalizing s with
  | zero =>
      rw [avoid_zero]
      exact hmin s (by omega)
  | succ k ih =>
      cases s with
      | zero => omega
      | succ s =>
          intro hdiv
          have drop : M ∣ Base.avoid (s+1) k := vanish hd (by omega)
          rw [← Recurrence.step s k (by omega)] at drop
          exact ih (s := s) (by omega) ((Nat.dvd_add_iff_right hdiv).mpr drop)

theorem d_ge_two {M d : Nat} (hM : 2 ≤ M) (hd : M ∣ d.factorial) : 2 ≤ d := by
  by_contra hn
  have hd' : d = 0 ∨ d = 1 := by omega
  rcases hd' with rfl | rfl <;> simp [Nat.dvd_one] at hd <;> omega

end PEqualNP.Outside.L_meta_61162.Modular
namespace PEqualNP.Outside.L_meta_61162.Normalize

open Donor.Co61155Model

private theorem extendLabels {k s : Nat} (hk : k ≤ s) (u : Fin k → Fin s)
    (inj : Function.Injective u) :
    ∃ e : Equiv.Perm (Fin s), ∀ j, e (Fin.castLE hk j) = u j := by
  classical
  let f (i : Fin s) := if h : i.val < k then u ⟨i.val, h⟩ else i
  have maps : Set.MapsTo f {i : Fin s | i.val < k} (Finset.univ : Finset (Fin s)) :=
    fun _ _ => Finset.mem_univ _
  have injOn : Set.InjOn f {i : Fin s | i.val < k} := by
    intro i hi j hj eq
    change i.val < k at hi
    change j.val < k at hj
    have eq' : u ⟨i.val, hi⟩ = u ⟨j.val, hj⟩ := by simpa [f, hi, hj] using eq
    exact Fin.ext (congrArg (fun x : Fin k => x.val) (inj eq'))
  obtain ⟨g, hg⟩ := maps.exists_equiv_extend_of_card_eq (by rw [Finset.card_univ]) injOn
  let univEquiv : (Finset.univ : Finset (Fin s)) ≃ Fin s :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨g.trans univEquiv, fun j => ?_⟩
  change (g (Fin.castLE hk j)).val = u j
  rw [hg (Fin.castLE hk j) (show (Fin.castLE hk j).val < k from j.isLt)]
  simp [f, j.isLt]

theorem minor_avoid {n : Nat} {D : Finset (Fin n × Fin n)} (hD : Base.Rook D)
    (U V : Finset (Fin n)) (hUV : U.card = V.card) :
    (pieces (Finset.univ \ D) U V).card = Base.avoid U.card ((D ∩ (U ×ˢ V)).card) := by
  classical
  let H := D ∩ (U ×ˢ V)
  have memH (a : Fin n × Fin n) : a ∈ H ↔ a ∈ D ∧ a.1 ∈ U ∧ a.2 ∈ V := by
    simp [H]
  let row (a : H) : U := ⟨a.val.1, ((memH a.val).mp a.property).2.1⟩
  let col (a : H) : V := ⟨a.val.2, ((memH a.val).mp a.property).2.2⟩
  have row_inj : Function.Injective row := by
    intro a b eq
    apply Subtype.ext
    exact hD a.val ((memH a.val).mp a.property).1 b.val ((memH b.val).mp b.property).1
      (Or.inl (congrArg Subtype.val eq))
  have col_inj : Function.Injective col := by
    intro a b eq
    apply Subtype.ext
    exact hD a.val ((memH a.val).mp a.property).1 b.val ((memH b.val).mp b.property).1
      (Or.inr (congrArg Subtype.val eq))
  have hk : H.card ≤ U.card := by simpa using Fintype.card_le_of_injective row row_inj
  let label := H.equivFin
  let eU := U.equivFin
  let eV := V.equivFin.trans (finCongr hUV.symm)
  obtain ⟨er, hr⟩ := extendLabels hk (fun j => eU (row (label.symm j)))
    (eU.injective.comp (row_inj.comp label.symm.injective))
  obtain ⟨ec, hc⟩ := extendLabels hk (fun j => eV (col (label.symm j)))
    (eV.injective.comp (col_inj.comp label.symm.injective))
  let R := er.trans eU.symm
  let C := ec.trans eV.symm
  have rowLabel (j : Fin H.card) : R (Fin.castLE hk j) = row (label.symm j) := by
    change eU.symm (er (Fin.castLE hk j)) = _
    simp [hr j]
  have colLabel (j : Fin H.card) : C (Fin.castLE hk j) = col (label.symm j) := by
    change eV.symm (ec (Fin.castLE hk j)) = _
    simp [hc j]
  let relabel := R.equivCongr C
  have fixedAt (σ : Equiv.Perm (Fin U.card)) (j : Fin H.card) :
      (relabel σ (row (label.symm j))).val = (label.symm j).val.2 ↔
        σ (Fin.castLE hk j) = Fin.castLE hk j := by
    change (relabel σ (row (label.symm j))).val = (col (label.symm j)).val ↔ _
    rw [← rowLabel j, ← colLabel j]
    simp only [relabel, Equiv.equivCongr_apply_apply, Equiv.symm_apply_apply]
    exact (Subtype.coe_injective.comp C.injective).eq_iff
  let P (σ : Equiv.Perm (Fin U.card)) := ∀ i : Fin U.card, i.val < H.card → σ i ≠ i
  have valid (σ : Equiv.Perm (Fin U.card)) : P σ ↔ Fits (Finset.univ \ D) U V (relabel σ) := by
    constructor
    · intro avoid a
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro bad
      let hole : H := ⟨(a.val,(relabel σ a).val),
        (memH _).mpr ⟨bad,a.property,(relabel σ a).property⟩⟩
      let j := label hole
      apply avoid (Fin.castLE hk j) j.isLt
      apply (fixedAt σ j).mp
      have sameRow : row hole = a := Subtype.ext rfl
      simp [j, sameRow, hole]
    · intro fit i hi eq
      let j : Fin H.card := ⟨i.val,hi⟩
      have sameIndex : Fin.castLE hk j = i := Fin.ext rfl
      have sameCol := (fixedAt σ j).mpr (by simpa only [sameIndex] using eq)
      have allowed := (Finset.mem_sdiff.mp (fit (row (label.symm j)))).2
      apply allowed
      rw [sameCol]
      exact ((memH _).mp (label.symm j).property).1
  let countEquiv := (relabel.subtypeEquiv valid).trans (graphEquiv (Finset.univ \ D) U V)
  change (pieces (Finset.univ \ D) U V).card = Base.avoid U.card H.card
  unfold Base.avoid
  let : ∀ p : Prop, Decidable p := Classical.propDecidable
  rw [← Fintype.card_subtype]
  simpa only [Fintype.card_coe] using Fintype.card_congr countEquiv.symm

end PEqualNP.Outside.L_meta_61162.Normalize
namespace PEqualNP.Outside.L_meta_61162.Observe

open Donor.Co61155Model Donor.Co61155Cut Donor.Co61155Factor Donor.Co61155Probe Finset

noncomputable def count {N : ℕ} (A : Shore N) (M : ℕ) (D Y : Board N) : ℕ :=
  (entire (univ \ D) Y A A).card % M

noncomputable def minor {N : ℕ} (M : ℕ) (D : Board N) (U V : Shore N) : ℕ :=
  (pieces (univ \ D) U V).card % M

theorem observation_iff {N : ℕ} (A : Shore N) (M : ℕ) (D E : Board N) :
    (∀ Y, count A M D Y = count A M E Y) ↔
      ∀ U V, Admissible A A U V → minor M D U V = minor M E U V := by
  classical
  constructor
  · intro h U V good
    obtain ⟨Y,_,hy⟩ := probes A A U V good
    simpa only [count,minor,hy] using h Y
  · intro h Y
    let fd (p : Shore N × Shore N) := (pieces (univ \ D) p.1 p.2).card * (outerPieces Y A A p).card
    let fe (p : Shore N × Shore N) := (pieces (univ \ E) p.1 p.2).card * (outerPieces Y A A p).card
    have sumEq : ∑ p ∈ keySet A A, fd p % M = ∑ p ∈ keySet A A, fe p % M := by
      apply Finset.sum_congr rfl
      intro p hp
      exact Nat.ModEq.mul_right _ (h _ _ ((mem_keySet _ _ _).mp hp))
    calc
      count A M D Y = (∑ p ∈ keySet A A, fd p) % M :=
        congrArg (fun v => v % M) (factor (univ \ D) Y A A)
      _ = (∑ p ∈ keySet A A, fd p % M) % M := Finset.sum_nat_mod _ _ _
      _ = (∑ p ∈ keySet A A, fe p % M) % M := congrArg (fun v : ℕ => v % M) sumEq
      _ = (∑ p ∈ keySet A A, fe p) % M := (Finset.sum_nat_mod _ _ _).symm
      _ = count A M E Y := congrArg (fun v => v % M) (factor (univ \ E) Y A A).symm

theorem observation_zero {N : ℕ} {A : Shore N} {M : ℕ} {D : Board N}
    (h : ∀ U V, Admissible A A U V → minor M D U V = 0) (Y : Board N) :
    count A M D Y = 0 := by
  classical
  rw [count,factor]
  apply Nat.dvd_iff_mod_eq_zero.mp
  apply Finset.dvd_sum
  intro p hp
  exact dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.mpr (h _ _ ((mem_keySet _ _ _).mp hp))) _

end PEqualNP.Outside.L_meta_61162.Observe
namespace PEqualNP.Outside.L_meta_61162.Recovery

open Base

variable {n r d : Nat} {D E : Finset (Fin n × Fin n)}
variable {A U V : Finset (Fin n)}

def holes (D : Finset (Fin n × Fin n)) (U V : Finset (Fin n)) : Nat :=
  (D ∩ U.product V).card

private theorem inside_product :
    D ⊆ U.product V ↔ rows D ⊆ U ∧ cols D ⊆ V := by
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Grid.mem_rows.mp hx
      exact (Finset.mem_product.mp (h ha)).1
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Grid.mem_cols.mp hy
      exact (Finset.mem_product.mp (h ha)).2
  · rintro ⟨hr, hc⟩ a ha
    exact Finset.mem_product.mpr ⟨hr (Grid.row_of_mem ha), hc (Grid.col_of_mem ha)⟩

theorem holes_eq_total : holes D U V = D.card ↔ rows D ⊆ U ∧ cols D ⊆ V := by
  rw [← inside_product]
  constructor
  · intro h
    have he : D ∩ U.product V = D :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq h.symm)
    intro z hz
    exact (Finset.mem_inter.mp (he.symm ▸ hz)).2
  · intro h
    rw [holes, Finset.inter_eq_left.mpr h]

private theorem pad_avoiding {B : Finset (Fin n)} {x : Fin n} {k : Nat}
    (sub : B ⊆ A) (hx : x ∈ A) (miss : x ∉ B) (small : B.card ≤ k) (room : k < A.card) :
    ∃ U ⊆ A, U.card = k ∧ B ⊆ U ∧ x ∉ U := by
  have eraseSub : B ⊆ A.erase x := by
    intro a ha
    refine Finset.mem_erase.mpr ⟨?_, sub ha⟩
    rintro rfl
    exact miss ha
  have eraseRoom : k ≤ (A.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨U, hB, hA, hcard⟩ := Finset.exists_subsuperset_card_eq eraseSub small eraseRoom
  exact ⟨U, hA.trans (Finset.erase_subset _ _), hcard, hB,
    fun he => (Finset.mem_erase.mp (hA he)).1 rfl⟩

private theorem projection_sub (hD : Rook D) (subD : D ⊆ A.product A)
    (subE : E ⊆ A.product A) (cardD : D.card = r) (cardE : E.card = r)
    (hd : 2 ≤ d) (room : r + d ≤ A.card)
    (test : ∀ U V : Finset (Fin n), U ⊆ A → V ⊆ A →
      U.card = r+d-1 → V.card = r+d-1 → holes D U V = r → holes E U V = r) :
    rows E ⊆ rows D ∧ cols E ⊆ cols D := by
  classical
  have hDsub := inside_product.mp subD
  have hEsub := inside_product.mp subE
  have rc : (rows D).card ≤ r+d-1 := by rw [Grid.rows_card hD, cardD]; omega
  have cc : (cols D).card ≤ r+d-1 := by rw [Grid.cols_card hD, cardD]; omega
  have target : r+d-1 < A.card := by omega
  obtain ⟨U₀, hUr, hUA, hUc⟩ :=
    Finset.exists_subsuperset_card_eq hDsub.1 rc target.le
  obtain ⟨V₀, hVc, hVA, hVcard⟩ :=
    Finset.exists_subsuperset_card_eq hDsub.2 cc target.le
  constructor
  · intro x hx
    by_contra miss
    obtain ⟨U, hU, hcard, hfill, hxU⟩ :=
      pad_avoiding hDsub.1 (hEsub.1 hx) miss rc target
    have hh : holes D U V₀ = r := (holes_eq_total.mpr ⟨hfill, hVc⟩).trans cardD
    have he := test U V₀ hU hVA hcard hVcard hh
    exact hxU ((holes_eq_total.mp (he.trans cardE.symm)).1 hx)
  · intro y hy
    by_contra miss
    obtain ⟨V, hV, hcard, hfill, hyV⟩ :=
      pad_avoiding hDsub.2 (hEsub.2 hy) miss cc target
    have hh : holes D U₀ V = r := (holes_eq_total.mpr ⟨hUr, hfill⟩).trans cardD
    have he := test U₀ V hUA hV hUc hcard hh
    exact hyV ((holes_eq_total.mp (he.trans cardE.symm)).2 hy)

theorem projection_recovery (hD : Rook D) (hE : Rook E)
    (subD : D ⊆ A.product A) (subE : E ⊆ A.product A)
    (cardD : D.card = r) (cardE : E.card = r) (hd : 2 ≤ d) (room : r + d ≤ A.card)
    (test : ∀ U V : Finset (Fin n), U ⊆ A → V ⊆ A →
      U.card = r+d-1 → V.card = r+d-1 → (holes D U V = r ↔ holes E U V = r)) :
    rows D = rows E ∧ cols D = cols E := by
  have ed := projection_sub hD subD subE cardD cardE hd room
    (fun U V hu hv cu cv => (test U V hu hv cu cv).mp)
  have de := projection_sub hE subE subD cardE cardD hd room
    (fun U V hu hv cu cv => (test U V hu hv cu cv).mpr)
  exact ⟨Finset.Subset.antisymm de.1 ed.1, Finset.Subset.antisymm de.2 ed.2⟩

theorem omission_holes {x y : Fin n} (hD : Rook D) (hx : x ∈ rows D) (hy : y ∈ cols D)
    (keepRows : (rows D).erase x ⊆ U) (keepCols : (cols D).erase y ⊆ V)
    (missX : x ∉ U) (missY : y ∉ V) :
    holes D U V = if (x,y) ∈ D then D.card-1 else D.card-2 := by
  classical
  let rest :=
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    D.filter (fun a => a.1 ≠ x ∧ a.2 ≠ y)
  have calcRest : D ∩ U.product V = rest := by
    ext a
    simp only [rest, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨ha, huv⟩
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      exact ⟨ha, fun he => missX (he ▸ hu), fun he => missY (he ▸ hv)⟩
    · rintro ⟨ha, hu, hv⟩
      exact ⟨ha, Finset.mem_product.mpr
        ⟨keepRows (Finset.mem_erase.mpr ⟨hu, Grid.row_of_mem ha⟩),
         keepCols (Finset.mem_erase.mpr ⟨hv, Grid.col_of_mem ha⟩)⟩⟩
  have resid := Grid.residual_card hD (x,y)
  rw [holes, calcRest]
  change rest.card = _ at resid
  by_cases hit : (x,y) ∈ D
  · have noOff : ¬Off D (x,y) := fun h => h.2.2 hit
    have noBlank : ¬Blank D (x,y) := fun h => h.1 hx
    simpa only [ite_eq_left hit, ite_eq_right noOff, ite_eq_right noBlank] using resid
  · have off : Off D (x,y) := ⟨hx,hy,hit⟩
    simpa only [ite_eq_left off, ite_eq_right hit] using resid

theorem placement_recovery (hD : Rook D) (hE : Rook E) (subD : D ⊆ A.product A)
    (cardD : D.card = r) (cardE : E.card = r) (hd : 2 ≤ d) (room : r + d ≤ A.card)
    (projections : rows D = rows E ∧ cols D = cols E)
    (test : ∀ x ∈ rows D, ∀ y ∈ cols D, ∀ U V : Finset (Fin n), U ⊆ A → V ⊆ A →
      U.card = r+d-2 → V.card = r+d-2 → (rows D).erase x ⊆ U → (cols D).erase y ⊆ V →
      x ∉ U → y ∉ V → (holes D U V = r-1 ↔ holes E U V = r-1)) :
    D = E := by
  classical
  by_cases zero : r = 0
  · rw [Finset.card_eq_zero.mp (cardD.trans zero), Finset.card_eq_zero.mp (cardE.trans zero)]
  by_cases one : r = 1
  · exact Grid.eq_singletons (cardD.trans one) (cardE.trans one) projections
  have two : 2 ≤ r := by omega
  have room' : r+d-2 < A.card := by omega
  have subs := inside_product.mp subD
  ext z
  rcases z with ⟨x,y⟩
  by_cases occ : x ∈ rows D ∧ y ∈ cols D
  · obtain ⟨hx, hy⟩ := occ
    have rc : ((rows D).erase x).card ≤ r+d-2 := by
      rw [Finset.card_erase_of_mem hx, Grid.rows_card hD, cardD]
      omega
    have cc : ((cols D).erase y).card ≤ r+d-2 := by
      rw [Finset.card_erase_of_mem hy, Grid.cols_card hD, cardD]
      omega
    obtain ⟨U, uA, uc, keepR, missX⟩ := pad_avoiding
      ((Finset.erase_subset _ _).trans subs.1) (subs.1 hx) (Finset.notMem_erase _ _) rc room'
    obtain ⟨V, vA, vc, keepC, missY⟩ := pad_avoiding
      ((Finset.erase_subset _ _).trans subs.2) (subs.2 hy) (Finset.notMem_erase _ _) cc room'
    have hDE : holes D U V = r-1 ↔ holes E U V = r-1 :=
      test x hx y hy U V uA vA uc vc keepR keepC missX missY
    have hdholes := omission_holes hD hx hy keepR keepC missX missY
    have heholes := omission_holes hE (projections.1 ▸ hx) (projections.2 ▸ hy)
      (projections.1 ▸ keepR) (projections.2 ▸ keepC) missX missY
    have sep : r-2 ≠ r-1 := by omega
    have hdin : holes D U V = r-1 ↔ (x,y) ∈ D := by
      rw [hdholes, cardD]
      by_cases hit : (x,y) ∈ D <;> simp [hit, sep]
    have hein : holes E U V = r-1 ↔ (x,y) ∈ E := by
      rw [heholes, cardE]
      by_cases hit : (x,y) ∈ E <;> simp [hit, sep]
    exact hdin.symm.trans (hDE.trans hein)
  · constructor
    · intro he
      exact (occ ⟨Grid.row_of_mem he, Grid.col_of_mem he⟩).elim
    · intro he
      exact (occ ⟨projections.1.symm ▸ Grid.row_of_mem he,
        projections.2.symm ▸ Grid.col_of_mem he⟩).elim

end PEqualNP.Outside.L_meta_61162.Recovery
namespace PEqualNP.Outside.L_meta_61162.Classify

open Base Recovery Donor.Co61155Cut

variable {N : Nat} {D E : Finset (Fin N × Fin N)} {U V : Finset (Fin N)}

private theorem holes_le : holes D U V ≤ D.card :=
  Finset.card_le_card Finset.inter_subset_left

private theorem minor_eq_avoid (M : Nat) (hD : Rook D) (equal : U.card = V.card) :
    Observe.minor M D U V = Base.avoid U.card (holes D U V) % M :=
  congrArg (fun a => a % M) (Normalize.minor_avoid hD U V equal)

private theorem minor_zero {M d : Nat} (hD : Rook D) (equal : U.card = V.card)
    (hd : M ∣ d.factorial) (width : holes D U V + d ≤ U.card) : Observe.minor M D U V = 0 := by
  rw [minor_eq_avoid M hD equal]
  exact Nat.dvd_iff_mod_eq_zero.mp (Modular.vanish hd width)

private theorem critical_minor {M d k : Nat} (hD : Rook D) (equal : U.card = V.card)
    (hd : M ∣ d.factorial) (pos : 0 < d) (hmin : ∀ i < d, ¬ M ∣ i.factorial)
    (upper : holes D U V ≤ k) (width : k + d = U.card + 1) :
    Observe.minor M D U V ≠ 0 ↔ holes D U V = k := by
  classical
  constructor
  · intro nonzero
    by_contra unequal
    exact nonzero (minor_zero hD equal hd (by omega))
  · intro total
    rw [minor_eq_avoid M hD equal, total]
    exact fun zero => (Modular.critical hd pos hmin width) (Nat.dvd_iff_mod_eq_zero.mpr zero)

theorem classify (A : Finset (Fin N)) (hD : Rook D) (hE : Rook E)
    (subD : D ⊆ A ×ˢ A) (subE : E ⊆ A ×ˢ A) {r M d : Nat}
    (cardD : D.card = r) (cardE : E.card = r) (hM : 2 ≤ M) (hd : M ∣ d.factorial)
    (hmin : ∀ k < d, ¬ M ∣ k.factorial) (room : r + d ≤ A.card) :
    ((∀ Y, Observe.count A M D Y = Observe.count A M E Y) ↔
      if r + d ≤ A.card + A.card - N then True
      else if A.card + A.card - N = r+d-1 then rows D = rows E ∧ cols D = cols E
      else D = E) ∧
    (r + d ≤ A.card + A.card - N → ∀ Y, Observe.count A M D Y = 0) := by
  classical
  let q := A.card + A.card - N
  have dtwo := Modular.d_ge_two hM hd
  have dpos : 0 < d := by omega
  have upperD (U V : Finset (Fin N)) : holes D U V ≤ r := holes_le.trans cardD.le
  have upperE (U V : Finset (Fin N)) : holes E U V ≤ r := holes_le.trans cardE.le
  have zero (F : Finset (Fin N × Fin N)) (rook : Rook F) (cardF : F.card = r)
      (big : r+d ≤ q) : ∀ Y, Observe.count A M F Y = 0 := by
    apply Observe.observation_zero
    intro U V good
    have upper : holes F U V ≤ r := holes_le.trans cardF.le
    have sub : q ≤ U.card := good.2.2.2
    exact minor_zero rook good.2.2.1 hd (by omega)
  have projections (wide : q ≤ r+d-1)
      (h : ∀ U V, Admissible A A U V → Observe.minor M D U V = Observe.minor M E U V) :
      rows D = rows E ∧ cols D = cols E := by
    apply Recovery.projection_recovery hD hE subD subE cardD cardE dtwo room
    intro U V uA vA uc vc
    have equal := uc.trans vc.symm
    have same := h U V ⟨uA, vA, equal, by omega⟩
    have width : r+d = U.card+1 := by omega
    rw [← critical_minor hD equal hd dpos hmin (upperD U V) width,
      ← critical_minor hE equal hd dpos hmin (upperE U V) width, same]
  refine ⟨?_, zero D hD cardD⟩
  change (∀ Y, Observe.count A M D Y = Observe.count A M E Y) ↔
    if r+d ≤ q then True else if q = r+d-1 then rows D = rows E ∧ cols D = cols E else D = E
  by_cases big : r+d ≤ q
  · rw [ite_eq_left big]
    exact ⟨fun _ => trivial, fun _ Y => (zero D hD cardD big Y).trans (zero E hE cardE big Y).symm⟩
  · rw [ite_eq_right big, Observe.observation_iff A M D E]
    by_cases edge : q = r+d-1
    · rw [ite_eq_left edge]
      constructor
      · exact projections edge.le
      · intro proj U V good
        have equal := good.2.2.1
        have lo : q ≤ U.card := good.2.2.2
        by_cases size : U.card = r+d-1
        · have tests : holes D U V = r ↔ holes E U V = r := by
            calc
              holes D U V = r ↔ rows D ⊆ U ∧ cols D ⊆ V := by
                rw [← cardD, Recovery.holes_eq_total]
              _ ↔ rows E ⊆ U ∧ cols E ⊆ V := by rw [proj.1, proj.2]
              _ ↔ holes E U V = r := by rw [← cardE, Recovery.holes_eq_total]
          by_cases full : holes D U V = r
          · rw [minor_eq_avoid M hD equal, minor_eq_avoid M hE equal, full, tests.mp full]
          · have incomplete : holes E U V ≠ r := fun e => full (tests.mpr e)
            rw [minor_zero hD equal hd (by have := upperD U V; omega),
              minor_zero hE equal hd (by have := upperE U V; omega)]
        · rw [minor_zero hD equal hd (by have := upperD U V; omega),
            minor_zero hE equal hd (by have := upperE U V; omega)]
    · rw [ite_eq_right edge]
      constructor
      · intro equalAll
        have proj := projections (by omega) equalAll
        apply Recovery.placement_recovery hD hE subD cardD cardE dtwo room proj
        intro x hx y hy U V uA vA uc vc keepR keepC missX missY
        have rpos : 0 < r := by
          rw [← cardD, ← Grid.rows_card hD]
          exact Finset.card_pos.mpr ⟨x, hx⟩
        have upper1D : holes D U V ≤ r-1 := by
          rw [Recovery.omission_holes hD hx hy keepR keepC missX missY, cardD]
          split <;> omega
        have upper1E : holes E U V ≤ r-1 := by
          rw [Recovery.omission_holes hE (proj.1 ▸ hx) (proj.2 ▸ hy)
            (proj.1 ▸ keepR) (proj.2 ▸ keepC) missX missY, cardE]
          split <;> omega
        have equal := uc.trans vc.symm
        have same := equalAll U V ⟨uA, vA, equal, by omega⟩
        have width : (r-1)+d = U.card+1 := by omega
        rw [← critical_minor hD equal hd dpos hmin upper1D width,
          ← critical_minor hE equal hd dpos hmin upper1E width, same]
      · rintro rfl U V _
        rfl

end PEqualNP.Outside.L_meta_61162.Classify
namespace PEqualNP.Outside.L_meta_61162.Embedding

open Finset Donor.Co61155Model Donor.Co61155Cut Donor.Co61155Factor Donor.Co61155Exact

def inclusion (n t : ℕ) : Fin n ↪ Fin (n+t) where
  toFun := Fin.castLE (Nat.le_add_right n t)
  inj' := fun _ _ h => Fin.ext (congrArg (fun z : Fin (n+t) => z.val) h)

def block (n t : ℕ) : Shore (n+t) :=
  univ.map (inclusion n t)

def pairs (n t : ℕ) : Fin n × Fin n ↪ Fin (n+t) × Fin (n+t) :=
  (inclusion n t).prodMap (inclusion n t)

def lift {n : ℕ} (t : ℕ) (D : Board n) : Board (n+t) :=
  D.map (pairs n t)

def permitted {n : ℕ} (t : ℕ) (D : Board n) : Board (n+t) :=
  univ \ lift t D

theorem mem_block {n t : ℕ} {i : Fin (n+t)} : i ∈ block n t ↔ i.val < n := by
  constructor
  · intro h
    obtain ⟨a,_,eq⟩ := mem_map.mp h
    rw [← eq]
    exact a.isLt
  · intro h
    exact mem_map.mpr ⟨⟨i.val,h⟩,mem_univ _,Fin.ext rfl⟩

theorem card_block (n t : ℕ) : (block n t).card = n := by simp [block]

theorem card_lift {n : ℕ} (t : ℕ) (D : Board n) : (lift t D).card = D.card :=
  card_map _

theorem mem_lift {n t : ℕ} {D : Board n} {z : Fin (n+t) × Fin (n+t)} :
    z ∈ lift t D ↔ ∃ a ∈ D, z.1.val = a.1.val ∧ z.2.val = a.2.val := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := mem_map.mp h
    exact ⟨a,ha,congrArg (fun w => w.1.val) eq.symm,congrArg (fun w => w.2.val) eq.symm⟩
  · rintro ⟨a,ha,hx,hy⟩
    exact mem_map.mpr ⟨a,ha,Prod.ext (Fin.ext hx.symm) (Fin.ext hy.symm)⟩

theorem in_block {n : ℕ} (t : ℕ) (D : Board n) :
    lift t D ⊆ block n t ×ˢ block n t := by
  intro z h
  obtain ⟨a,ha,hx,hy⟩ := mem_lift.mp h
  exact mem_product.mpr ⟨mem_block.mpr (hx.symm ▸ a.1.isLt),mem_block.mpr (hy.symm ▸ a.2.isLt)⟩

theorem rook_lift {n : ℕ} (t : ℕ) {D : Board n} (hD : Base.Rook D) :
    Base.Rook (lift t D) := by
  intro x hx y hy hxy
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  have related : a.1 = b.1 ∨ a.2 = b.2 :=
    hxy.imp (fun h => (inclusion n t).injective h) (fun h => (inclusion n t).injective h)
  rw [hD _ ha _ hb related]

theorem lift_inj {n t : ℕ} : Function.Injective (lift (n := n) t) :=
  Finset.map_injective _

theorem rows_lift {n : ℕ} (t : ℕ) (D : Board n) :
    Base.rows (lift t D) = (Base.rows D).map (inclusion n t) := by
  ext x
  simp only [Base.rows,lift,mem_image,mem_map]
  constructor
  · rintro ⟨z,⟨a,ha,rfl⟩,hz⟩
    exact ⟨a.1,⟨a,ha,rfl⟩,hz⟩
  · rintro ⟨u,⟨a,ha,rfl⟩,hx⟩
    exact ⟨pairs n t a,⟨a,ha,rfl⟩,hx⟩

theorem cols_lift {n : ℕ} (t : ℕ) (D : Board n) :
    Base.cols (lift t D) = (Base.cols D).map (inclusion n t) := by
  ext x
  simp only [Base.cols,lift,mem_image,mem_map]
  constructor
  · rintro ⟨z,⟨a,ha,rfl⟩,hz⟩
    exact ⟨a.2,⟨a,ha,rfl⟩,hz⟩
  · rintro ⟨u,⟨a,ha,rfl⟩,hx⟩
    exact ⟨pairs n t a,⟨a,ha,rfl⟩,hx⟩

theorem projections_iff {n : ℕ} (t : ℕ) (D E : Board n) :
    (Base.rows (lift t D) = Base.rows (lift t E) ∧
      Base.cols (lift t D) = Base.cols (lift t E)) ↔
        (Base.rows D = Base.rows E ∧ Base.cols D = Base.cols E) := by
  rw [rows_lift,rows_lift,cols_lift,cols_lift]
  constructor
  · intro h
    exact ⟨Finset.map_injective _ h.1,Finset.map_injective _ h.2⟩
  · intro h
    rw [h.1,h.2]
    exact ⟨rfl,rfl⟩

theorem image_classical {α β : Type*} (f : α → β) (s : Finset α) (d : DecidableEq β) :
    @Finset.image α β d f s =
      @Finset.image α β (fun a b => Classical.propDecidable (a = b)) f s :=
  congrArg (fun dec => @Finset.image α β dec f s) (Subsingleton.elim _ _)

theorem entry_iff {n t : ℕ} (D : Board n) (Y : Board (n+t)) (i j : Fin (n+t)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (i,j) ∈ entries (permitted t D) Y (block n t) (block n t) ↔
      if i.val < n ∧ j.val < n then
        ∀ a ∈ D, i.val ≠ a.1.val ∨ j.val ≠ a.2.val
      else (i,j) ∈ Y := by
  classical
  have xy : (i,j) ∈ block n t ×ˢ block n t ↔ i.val < n ∧ j.val < n := by
    simp only [mem_product,mem_block]
  by_cases hin : i.val < n ∧ j.val < n
  · have hb := xy.mpr hin
    rw [ite_eq_left hin]
    have e : (i,j) ∈ entries (permitted t D) Y (block n t) (block n t) ↔ (i,j) ∉ lift t D := by
      simp [entries,permitted,hb]
    rw [e]
    constructor
    · intro no a ha
      by_cases eq : i.val = a.1.val
      · exact Or.inr (fun ej => no (mem_lift.mpr ⟨a,ha,eq,ej⟩))
      · exact Or.inl eq
    · intro h hz
      obtain ⟨a,ha,hi,hj⟩ := mem_lift.mp hz
      exact (h a ha).elim (fun no => no hi) (fun no => no hj)
  · have hb : (i,j) ∉ block n t ×ˢ block n t := fun h => hin (xy.mp h)
    rw [ite_eq_right hin]
    simp [entries,hb]

noncomputable def readCount {n : ℕ} (t M : ℕ) (D : Board n) (Y : Board (n+t)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ.filter (fun π : Equiv.Perm (Fin (n+t)) => ∀ i : Fin (n+t),
    if i.val < n ∧ (π i).val < n then
      ∀ a ∈ D, i.val ≠ a.1.val ∨ (π i).val ≠ a.2.val
    else (i,π i) ∈ Y)).card % M

theorem readCount_eq {n : ℕ} (t M : ℕ) (D : Board n) (Y : Board (n+t)) :
    readCount t M D Y = Observe.count (block n t) M (lift t D) Y := by
  let classicalDecider : ∀ P : Prop, Decidable P := Classical.propDecidable
  let X := entries (permitted t D) Y (block n t) (block n t)
  have same : (univ.filter (fun π : Equiv.Perm (Fin (n+t)) => ∀ i : Fin (n+t),
      if i.val < n ∧ (π i).val < n then
        ∀ a ∈ D, i.val ≠ a.1.val ∨ (π i).val ≠ a.2.val
      else (i,π i) ∈ Y)) = permSet X := by
    ext p
    rw [mem_filter,mem_permSet]
    simp only [mem_univ,true_and]
    constructor
    · intro h i
      exact (entry_iff D Y i (p i)).mpr (h i)
    · intro h i
      exact (entry_iff D Y i (p i)).mp (h i)
  unfold readCount
  rw [same,perm_count]
  rfl

end PEqualNP.Outside.L_meta_61162.Embedding
open PEqualNP.Outside.L_meta_61162 in
theorem PEqualNP.Outside.L_meta_61162 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n r M d t : Nat), 2 ≤ M → M ∣ d.factorial →
  (∀ k : Nat, k < d → ¬ M ∣ k.factorial) → r + d ≤ n →
  let I := Fin n
  let J := Fin (n+t)
  let B := Finset (I × I)
  let Y := Finset (J × J)
  let rook := fun (D : B) => ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b
  let count := fun (D : B) (y : Y) => (Finset.univ.filter
    (fun π : Equiv.Perm J => ∀ i : J,
      if i.val < n ∧ (π i).val < n then
        ∀ a ∈ D, i.val ≠ a.1.val ∨ (π i).val ≠ a.2.val
      else (i,π i) ∈ y)).card % M
  ∀ D E : B, rook D → rook E → D.card = r → E.card = r →
    ((∀ y, count D y = count E y) ↔
      if r+d ≤ n-t then True
      else if n-t = r+d-1 then
        D.image Prod.fst = E.image Prod.fst ∧ D.image Prod.snd = E.image Prod.snd
      else D = E) ∧
    (r+d ≤ n-t → ∀ y, count D y = 0) := by
  classical
  dsimp only
  intro n r M d t hM hd hmin room D E hD hE cardD cardE
  change ((∀ y, Embedding.readCount t M D y = Embedding.readCount t M E y) ↔ _) ∧
    (r + d ≤ n-t → ∀ y, Embedding.readCount t M D y = 0)
  simp_rw [Embedding.readCount_eq]
  have h := Classify.classify (Embedding.block n t)
    (Embedding.rook_lift t hD) (Embedding.rook_lift t hE)
    (Embedding.in_block t D) (Embedding.in_block t E)
    ((Embedding.card_lift t D).trans cardD) ((Embedding.card_lift t E).trans cardE)
    hM hd hmin (by simpa only [Embedding.card_block] using room)
  have cutoff : n + n - (n+t) = n-t := by omega
  rw [Embedding.card_block,cutoff] at h
  refine ⟨h.1.trans ?_,h.2⟩
  by_cases large : r + d ≤ n-t
  · simp only [ite_eq_left large]
  · simp only [ite_eq_right large]
    by_cases boundary : n-t = r+d-1
    · simpa only [ite_eq_left boundary,Base.rows,Base.cols,Embedding.image_classical] using
        Embedding.projections_iff t D E
    · simp only [ite_eq_right boundary]
      exact ⟨fun eq => Embedding.lift_inj eq,congrArg (Embedding.lift t)⟩
