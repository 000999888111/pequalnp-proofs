import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61155_aux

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

theorem positive {n : ℕ} (X Y : Board n) (A B : Shore n) :
    0 < (entire X Y A B).card ↔ ∃ p ∈ keySet A B,
      0 < (pieces X p.1 p.2).card ∧ 0 < (outerPieces Y A B p).card := by
  constructor
  · intro h
    obtain ⟨W,hw⟩ := Finset.card_pos.mp h
    have parts := divide X Y W A B hw
    exact ⟨keys W A B,(mem_keySet _ _ _).mpr parts.1,
      Finset.card_pos.mpr ⟨_,parts.2.1⟩,Finset.card_pos.mpr ⟨_,parts.2.2⟩⟩
  · rintro ⟨p,hp,hi,he⟩
    obtain ⟨I,iI⟩ := Finset.card_pos.mp hi
    obtain ⟨E,iE⟩ := Finset.card_pos.mp he
    have good := (mem_keySet _ _ _).mp hp
    exact Finset.card_pos.mpr ⟨I ∪ E,(join X Y I E A B p.1 p.2 good.1 good.2.1 iI iE).1⟩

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

namespace Co61155Compare

open Co61155Model Co61155Cut Co61155Factor Co61155Probe Finset

theorem compare {n : ℕ} (A B : Shore n) (X X' : Board n) :
    ((∀ Y, (entire X Y A B).card = (entire X' Y A B).card) ↔
      ∀ U V, Admissible A B U V → (pieces X U V).card = (pieces X' U V).card) ∧
    ((∀ Y, (0 < (entire X Y A B).card ↔ 0 < (entire X' Y A B).card)) ↔
      ∀ U V, Admissible A B U V → (0 < (pieces X U V).card ↔ 0 < (pieces X' U V).card)) := by
  constructor
  · constructor
    · intro agree U V good
      obtain ⟨Y,_,read⟩ := probes A B U V good
      exact (read X).symm.trans ((agree Y).trans (read X'))
    · intro agree Y
      rw [factor, factor]
      apply Finset.sum_congr rfl
      intro p hp
      rw [agree p.1 p.2 ((mem_keySet _ _ _).mp hp)]
  · constructor
    · intro agree U V good
      obtain ⟨Y,_,read⟩ := probes A B U V good
      simpa only [read] using agree Y
    · intro agree Y
      rw [positive, positive]
      constructor
      · rintro ⟨p,hp,hx,he⟩
        exact ⟨p,hp,(agree _ _ ((mem_keySet _ _ _).mp hp)).mp hx,he⟩
      · rintro ⟨p,hp,hx,he⟩
        exact ⟨p,hp,(agree _ _ ((mem_keySet _ _ _).mp hp)).mpr hx,he⟩

private theorem one_cell_filter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (key : α → β) (z : α) : (({z} : Finset α).filter (fun v => key v = key z)).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨z,?_⟩
  ext v
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨And.left,fun equal => ⟨equal,congrArg key equal⟩⟩

theorem singleton_piece {n : ℕ} (X : Board n) (i j : Fin n) :
    0 < (pieces X {i} {j}).card ↔ (i,j) ∈ X := by
  constructor
  · intro some
    obtain ⟨W,hw⟩ := Finset.card_pos.mp some
    obtain ⟨grid,valid,row,_⟩ := (mem_pieces _ _ _ _).mp hw
    have nonempty : 0 < (W.filter (fun z => z.1 = i)).card := by
      rw [row i (Finset.mem_singleton_self i)]
      decide
    obtain ⟨z,hz⟩ := Finset.card_pos.mp nonempty
    have zw := (Finset.mem_filter.mp hz).1
    have h := Finset.mem_product.mp (grid zw)
    have ident : z = (i,j) := Prod.ext (Finset.mem_singleton.mp h.1) (Finset.mem_singleton.mp h.2)
    exact ident ▸ valid zw
  · intro yes
    apply Finset.card_pos.mpr
    refine ⟨{(i,j)},(mem_pieces _ _ _ _).mpr ⟨?_,?_,?_,?_⟩⟩
    · intro z hz
      rw [Finset.mem_singleton.mp hz]
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_singleton_self _⟩
    · intro z hz
      simpa only [Finset.mem_singleton.mp hz] using yes
    · intro u hu
      have equal : u = i := Finset.mem_singleton.mp hu
      subst u
      exact one_cell_filter Prod.fst (i,j)
    · intro u hu
      have equal : u = j := Finset.mem_singleton.mp hu
      subst u
      exact one_cell_filter Prod.snd (i,j)

def Recovers {n : ℕ} (A B : Shore n) : Prop :=
  ∀ X X' : Board n, X ⊆ A ×ˢ B → X' ⊆ A ×ˢ B →
    (∀ Y, (0 < (entire X Y A B).card ↔ 0 < (entire X' Y A B).card)) → X = X'

theorem recovers_small {n : ℕ} (A B : Shore n) (small : A.card+B.card-n ≤ 1) : Recovers A B := by
  intro X X' sub sub' agree
  have portions := (compare A B X X').2.mp agree
  have at_cell (i j : Fin n) (iA : i ∈ A) (jB : j ∈ B) : (i,j) ∈ X ↔ (i,j) ∈ X' := by
    have good : Admissible A B {i} {j} := by
      exact ⟨Finset.singleton_subset_iff.mpr iA, Finset.singleton_subset_iff.mpr jB, by simp, by simpa using small⟩
    exact (singleton_piece X i j).symm.trans ((portions {i} {j} good).trans (singleton_piece X' i j))
  ext z
  constructor
  · intro h
    obtain ⟨iA,jB⟩ := Finset.mem_product.mp (sub h)
    exact (at_cell z.1 z.2 iA jB).mp h
  · intro h
    obtain ⟨iA,jB⟩ := Finset.mem_product.mp (sub' h)
    exact (at_cell z.1 z.2 iA jB).mpr h

end Co61155Compare

namespace Co61155Large

open Co61155Model Co61155Cut Co61155Factor Co61155Probe Co61155Compare Finset

private theorem complete_fits {n : ℕ} {A B U V : Shore n} (uA : U ⊆ A) (vB : V ⊆ B)
    (e : ↥U ≃ ↥V) : Fits (A ×ˢ B) U V e := by
  intro i
  exact Finset.mem_product.mpr ⟨uA i.property,vB (e i).property⟩

private theorem board_piece {n : ℕ} {U V : Shore n} {X : Board n} (e : ↥U ≃ ↥V)
    (fit : Fits X U V e) : graph U V e ∈ pieces X U V :=
  (mem_pieces _ _ _ _).mpr ⟨graph_grid e,(graph_fits e).mpr fit,graph_rows e,graph_cols e⟩

private theorem missing_fits {n : ℕ} (A B U V : Shore n) (a b : Fin n)
    (good : Admissible A B U V) (many : 1 < U.card) :
    ∃ e : ↥U ≃ ↥V, Fits ((A ×ˢ B).erase (a,b)) U V e := by
  classical
  let e : ↥U ≃ ↥V := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe]; exact good.2.2.1)
  by_cases ina : a ∈ U
  · let u : ↥U := ⟨a,ina⟩
    by_cases same : (e u).val = b
    · obtain ⟨c,hc,cne⟩ := Finset.exists_mem_ne many a
      let v : ↥U := ⟨c,hc⟩
      let swapped := (Equiv.swap u v).trans e
      refine ⟨swapped,?_⟩
      intro i
      refine Finset.mem_erase.mpr ⟨?_,complete_fits good.1 good.2.1 swapped i⟩
      intro key
      have eqi : i = u := Subtype.ext (congrArg Prod.fst key)
      subst i
      have bad : (e v).val = b := by
        simpa [swapped] using congrArg Prod.snd key
      have uv : v = u := e.injective (Subtype.ext (bad.trans same.symm))
      exact cne (congrArg Subtype.val uv)
    · refine ⟨e,?_⟩
      intro i
      refine Finset.mem_erase.mpr ⟨?_,complete_fits good.1 good.2.1 e i⟩
      intro key
      have eqi : i = u := Subtype.ext (congrArg Prod.fst key)
      subst i
      exact same (congrArg Prod.snd key)
  · refine ⟨e,?_⟩
    intro i
    refine Finset.mem_erase.mpr ⟨?_,complete_fits good.1 good.2.1 e i⟩
    intro key
    have eq : i.val = a := congrArg Prod.fst key
    exact ina (eq ▸ i.property)

theorem indistinguishable {n : ℕ} (A B : Shore n) (large : 1 < A.card+B.card-n) :
    ∃ X X' : Board n, X ⊆ A ×ˢ B ∧ X' ⊆ A ×ˢ B ∧
      (∀ Y, (0 < (entire X Y A B).card ↔ 0 < (entire X' Y A B).card)) ∧
      ∃ Y, (entire X Y A B).card ≠ (entire X' Y A B).card := by
  classical
  let q := A.card+B.card-n
  have an : A.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ A)
  have bn : B.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ B)
  have qa : q ≤ A.card := by dsimp [q]; omega
  have qb : q ≤ B.card := by dsimp [q]; omega
  obtain ⟨U,uA,usize⟩ := Finset.exists_subset_card_eq qa
  obtain ⟨V,vB,vsize⟩ := Finset.exists_subset_card_eq qb
  have sizes : U.card = V.card := usize.trans vsize.symm
  have good : Admissible A B U V := ⟨uA,vB,sizes,usize.ge⟩
  have lower : 1 < q := large
  have hu : 0 < U.card := by omega
  have hv : 0 < V.card := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hu
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hv
  let X := A ×ˢ B
  let X' := X.erase (a,b)
  refine ⟨X,X',Finset.Subset.refl _,Finset.erase_subset _ _,?_,?_⟩
  · apply (compare A B X X').2.mpr
    intro U' V' adm
    have many : 1 < U'.card := Nat.lt_of_lt_of_le lower adm.2.2.2
    obtain ⟨e,ef⟩ := missing_fits A B U' V' a b adm many
    have small : 0 < (pieces X' U' V').card :=
      Finset.card_pos.mpr ⟨graph U' V' e,board_piece e ef⟩
    have big : 0 < (pieces X U' V').card :=
      Finset.card_pos.mpr ⟨graph U' V' e,board_piece e (complete_fits adm.1 adm.2.1 e)⟩
    exact iff_of_true big small
  · obtain ⟨Y,_,probe⟩ := probes A B U V good
    let e : ↥U ≃ ↥V := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe]; exact sizes)
    let u : ↥U := ⟨a,ha⟩
    let v : ↥V := ⟨b,hb⟩
    let f := e.trans (Equiv.swap (e u) v)
    have edge : (a,b) ∈ graph U V f := (mem_graph f _).mpr ⟨u,by simp [f,u,v]⟩
    have largePiece : graph U V f ∈ pieces X U V := board_piece f (complete_fits uA vB f)
    have missing : graph U V f ∉ pieces X' U V := by
      intro yes
      exact (Finset.notMem_erase (a,b) X) (((mem_pieces _ _ _ _).mp yes).2.1 edge)
    have sub : pieces X' U V ⊆ pieces X U V := by
      intro W hW
      obtain ⟨grid,allowed,rows,cols⟩ := (mem_pieces _ _ _ _).mp hW
      exact (mem_pieces _ _ _ _).mpr ⟨grid,allowed.trans (Finset.erase_subset _ _),rows,cols⟩
    refine ⟨Y,?_⟩
    intro counts
    have equal : (pieces X U V).card = (pieces X' U V).card :=
      (probe X).symm.trans (counts.trans (probe X'))
    have sets : pieces X' U V = pieces X U V := Finset.eq_of_subset_of_card_le sub equal.le
    exact missing (sets.symm ▸ largePiece)

theorem threshold {n : ℕ} (A B : Shore n) : Recovers A B ↔ A.card+B.card-n ≤ 1 := by
  constructor
  · intro h
    by_contra big
    obtain ⟨X,X',sub,sub',same,Y,ne⟩ := indistinguishable A B (Nat.lt_of_not_ge big)
    have equal := h X X' sub sub' same
    exact ne (equal ▸ rfl)
  · exact recovers_small A B

end Co61155Large

namespace Co61155Exact

open Co61155Model Co61155Cut Co61155Factor Co61155Probe Co61155Compare Co61155Large Finset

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

noncomputable def deskEntries {n : ℕ} (X Y : Board n) (A B : Shore n) : Board n :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (X ∩ (A ×ˢ B)) ∪ (Y \ (A ×ˢ B))

noncomputable def deskPieces {n : ℕ} (X : Board n) (U V : Shore n) : Finset (Board n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((U ×ˢ V).powerset.filter (fun W => W ⊆ X ∧
    (∀ i ∈ U, (W.filter (fun e => e.1 = i)).card = 1) ∧
    (∀ j ∈ V, (W.filter (fun e => e.2 = j)).card = 1)))

noncomputable def deskCount {n : ℕ} (X Y : Board n) (A B : Shore n) : ℕ :=
  (permSet (deskEntries X Y A B)).card

private theorem entries_agree {n : ℕ} (X Y : Board n) (A B : Shore n) :
    deskEntries X Y A B = entries X Y A B := by
  ext z
  simp only [deskEntries, entries, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]

private theorem ordinary_filter {α : Type*} (W : Finset α) (good : α → Prop) [DecidablePred good] :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; W.filter good) = W.filter good := by
  ext z
  simp only [Finset.mem_filter]

theorem pieces_agree {n : ℕ} (X : Board n) (U V : Shore n) : deskPieces X U V = pieces X U V := by
  ext W
  simp only [deskPieces, Finset.mem_filter, Finset.mem_powerset, mem_pieces, ordinary_filter]

theorem count_agree {n : ℕ} (X Y : Board n) (A B : Shore n) :
    deskCount X Y A B = (entire X Y A B).card := by
  unfold deskCount entire
  rw [entries_agree]
  exact perm_count _

set_option maxHeartbeats 2000000 in
theorem certify {n : ℕ} (A B : Shore n) :
    (∀ U V, Admissible A B U V → ∃ Y : Board n, Disjoint Y (A ×ˢ B) ∧
      ∀ X, deskCount X Y A B = (deskPieces X U V).card) ∧
    (∀ X X' : Board n,
      ((∀ Y, deskCount X Y A B = deskCount X' Y A B) ↔
        ∀ U V, Admissible A B U V → (deskPieces X U V).card = (deskPieces X' U V).card) ∧
      ((∀ Y, (0 < deskCount X Y A B ↔ 0 < deskCount X' Y A B)) ↔
        ∀ U V, Admissible A B U V → (0 < (deskPieces X U V).card ↔ 0 < (deskPieces X' U V).card))) ∧
    ((∀ X X' : Board n, X ⊆ A ×ˢ B → X' ⊆ A ×ˢ B →
      (∀ Y, (0 < deskCount X Y A B ↔ 0 < deskCount X' Y A B)) → X = X') ↔ A.card+B.card-n ≤ 1) ∧
    (1 < A.card+B.card-n → ∃ X X' : Board n, X ⊆ A ×ˢ B ∧ X' ⊆ A ×ˢ B ∧
      (∀ Y, (0 < deskCount X Y A B ↔ 0 < deskCount X' Y A B)) ∧ ∃ Y, deskCount X Y A B ≠ deskCount X' Y A B) := by
  simp only [count_agree,pieces_agree]
  exact ⟨probes A B,compare A B,threshold A B,indistinguishable A B⟩

end Co61155Exact

end PEqualNP.Outside.L_meta_61155_aux

open PEqualNP.Outside.L_meta_61155_aux in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_61155 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n : Nat) (A B : Finset (Fin n)),
    let I := Fin n
    let M := Finset (I × I)
    let block := A ×ˢ B
    let q := A.card+B.card-n
    let P := fun (X Y : M) => (Finset.univ.filter (fun π : Equiv.Perm I =>
      ∀ i, (i,π i) ∈ (X ∩ block) ∪ (Y \ block))).card
    let K := fun (X : M) (U V : Finset I) =>
      ((U ×ˢ V).powerset.filter (fun W => W ⊆ X ∧
        (∀ i ∈ U, (W.filter (fun e => e.1 = i)).card = 1) ∧
        (∀ j ∈ V, (W.filter (fun e => e.2 = j)).card = 1))).card
    let admiss := fun (U V : Finset I) => U ⊆ A ∧ V ⊆ B ∧ U.card = V.card ∧ q ≤ U.card
    (∀ U V, admiss U V → ∃ Y : M, Disjoint Y block ∧ ∀ X, P X Y = K X U V) ∧
    (∀ X X' : M,
      ((∀ Y, P X Y = P X' Y) ↔ ∀ U V, admiss U V → K X U V = K X' U V) ∧
      ((∀ Y, (0 < P X Y ↔ 0 < P X' Y)) ↔
        ∀ U V, admiss U V → (0 < K X U V ↔ 0 < K X' U V))) ∧
    ((∀ X X' : M, X ⊆ block → X' ⊆ block →
      (∀ Y, (0 < P X Y ↔ 0 < P X' Y)) → X = X') ↔ q ≤ 1) ∧
    (1 < q → ∃ X X' : M, X ⊆ block ∧ X' ⊆ block ∧
      (∀ Y, (0 < P X Y ↔ 0 < P X' Y)) ∧ ∃ Y, P X Y ≠ P X' Y) := by
  dsimp only
  intro n A B
  exact Co61155Exact.certify A B
