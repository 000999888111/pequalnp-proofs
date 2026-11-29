import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61163_aux

-- The exterior probes and matching decomposition below reuse L-meta-61155.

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

namespace Co61155Exact

open Co61155Model Finset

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

namespace Co61163Modulo

open Co61155Model Co61155Cut Co61155Factor Co61155Probe

def cleanBoard {n : ℕ} (D : Board n) : Board n := Finset.univ \ D

private theorem sum_modEq {α : Type*} [DecidableEq α] (M : ℕ)
    (S : Finset α) (f g : α → ℕ) :
    (∀ a ∈ S, Nat.ModEq M (f a) (g a)) →
      Nat.ModEq M (∑ a ∈ S, f a) (∑ a ∈ S, g a) := by
  induction S using Finset.induction_on with
  | empty => intro _; simp only [Finset.sum_empty]; exact Nat.ModEq.refl _
  | @insert a S ha ih =>
    intro each
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (each a (Finset.mem_insert_self _ _)).add (ih (fun _ h => each _ (Finset.mem_insert_of_mem h)))

/-- Probe and fiber arguments apply to congruences at every modulus. -/
theorem compare_mod {n : ℕ} (A B : Shore n) (X X' : Board n) (M : ℕ) :
    (∀ Y, Nat.ModEq M (entire X Y A B).card (entire X' Y A B).card) ↔
      ∀ U V, Admissible A B U V → Nat.ModEq M (pieces X U V).card (pieces X' U V).card := by
  classical
  constructor
  · intro h U V good
    obtain ⟨Y,_,reads⟩ := probes A B U V good
    simpa only [reads] using h Y
  · intro h Y
    rw [factor X, factor X']
    apply sum_modEq
    intro p hp
    exact (h p.1 p.2 ((mem_keySet A B p).mp hp)).mul_right (outerPieces Y A B p).card

end Co61163Modulo

namespace Co61163Algebra

theorem weighted_iff {M k a b : ℕ} (hM : 0 < M) :
    Nat.ModEq M (k * a) (k * b) ↔ Nat.ModEq (M / Nat.gcd M k) a b := by
  constructor
  · exact Nat.ModEq.cancel_left_div_gcd hM
  · intro h
    have scaled := Nat.ModEq.mul_left' (Nat.gcd M k) h
    rw [Nat.mul_comm (Nat.gcd M k) (M / Nat.gcd M k),
      Nat.div_mul_cancel (Nat.gcd_dvd_left M k)] at scaled
    obtain ⟨d, hd⟩ := Nat.gcd_dvd_right M k
    have hfactor : d * Nat.gcd M k = k := (Nat.mul_comm _ _).trans hd.symm
    simpa only [← Nat.mul_assoc, hfactor] using
      Nat.ModEq.mul_left d scaled

theorem lift_multiple {M k a b l : ℕ} (hM : 0 < M) (hkl : k ∣ l)
    (h : Nat.ModEq (M / Nat.gcd M k) a b) : Nat.ModEq M (l * a) (l * b) := by
  have base : Nat.ModEq M (k * a) (k * b) := (weighted_iff hM).mpr h
  obtain ⟨d, hd⟩ := hkl
  have hfactor : d * k = l := (Nat.mul_comm _ _).trans hd.symm
  simpa only [← Nat.mul_assoc, hfactor] using
    Nat.ModEq.mul_left d base

theorem lift_signed {M k a b l : ℕ} (hM : 0 < M) (hkl : k ∣ l)
    (h : Nat.ModEq (M / Nat.gcd M k) a b) (z : ℤ) :
    Int.ModEq (M : ℤ) (z * ((l * a : ℕ) : ℤ)) (z * ((l * b : ℕ) : ℤ)) :=
  Int.ModEq.mul_left z (Int.natCast_modEq_iff.mpr (lift_multiple hM hkl h))

end Co61163Algebra

namespace Co61163IE

open scoped BigOperators Classical

private theorem count_filter {α : Type*} (W : Finset α) (p : α → Prop) [DecidablePred p] :
    ((W.filter p).card : ℤ) = ∑ x ∈ W, if p x then (1 : ℤ) else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem per_sample {β : Type*} [Fintype β] (B : Finset β) :
    (∑ S ∈ (Finset.univ : Finset β).powerset,
      if S ⊆ B then (-1 : ℤ) ^ S.card else 0) = (if B = ∅ then 1 else 0) := by
  have subsets : (Finset.univ : Finset β).powerset.filter (fun S => S ⊆ B) = B.powerset := by
    ext S
    simp
  rw [← Finset.sum_filter, subsets]
  by_cases empty : B = ∅
  · subst B
    simp
  · have nonzero : B.card ≠ 0 := by simpa using empty
    simpa [empty, zero_pow nonzero] using (Finset.sum_pow_mul_eq_add_pow (-1 : ℤ) 1 B)

theorem card_clean_eq_inclusion_exclusion {α β : Type*} [Fintype β]
    (W : Finset α) (bad : α → Finset β) :
    ((W.filter (fun x => bad x = ∅)).card : ℤ) =
      ∑ S ∈ (Finset.univ : Finset β).powerset,
        (-1 : ℤ) ^ S.card * ((W.filter (fun x => S ⊆ bad x)).card : ℤ) := by
  calc
    _ = ∑ x ∈ W, if bad x = ∅ then (1 : ℤ) else 0 := count_filter W _
    _ = ∑ x ∈ W, ∑ S ∈ (Finset.univ : Finset β).powerset,
            if S ⊆ bad x then (-1 : ℤ) ^ S.card else 0 := by
        exact Finset.sum_congr rfl fun x _ => (per_sample (bad x)).symm
    _ = ∑ S ∈ (Finset.univ : Finset β).powerset, ∑ x ∈ W,
            if S ⊆ bad x then (-1 : ℤ) ^ S.card else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [count_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : S ⊆ bad x <;> simp [h]

end Co61163IE

namespace Co61163Padding

theorem exists_padding {n t : ℕ} (U R : Finset (Fin n))
    (hUR : U ⊆ R) (hR : R.card ≤ t + 1) (hU : 1 ≤ U.card) :
    ∃ A : Finset (Fin n), U ⊆ A ∧ A ∩ R = U ∧ A.card = max U.card (n - t) := by
  classical
  by_cases h : n - t ≤ U.card
  · exact ⟨U, fun _ hx => hx, Finset.inter_eq_left.mpr hUR, (max_eq_left h).symm⟩
  · have room : n - t - U.card ≤ ((Finset.univ : Finset (Fin n)) \ R).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ R)]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨D, hD, hsize⟩ := Finset.exists_subset_card_eq room
    have outside {x : Fin n} (hx : x ∈ D) : x ∉ R := (Finset.mem_sdiff.mp (hD hx)).2
    have disj : Disjoint U D := Finset.disjoint_left.mpr
      (fun _ hu hd => outside hd (hUR hu))
    refine ⟨U ∪ D, (fun _ hu => Finset.mem_union.mpr (Or.inl hu)), ?_, ?_⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨hd, hr⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_union.mp hd).elim id (fun hxD => (outside hxD hr).elim)
      · intro hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hx), hUR hx⟩
    · have hle : U.card ≤ n - t := by omega
      rw [Finset.card_union_of_disjoint disj, hsize, max_eq_right hle]
      omega

end Co61163Padding

namespace Co61163Complete

open Finset Co61155Model

noncomputable def extensions {n : ℕ} (D S : Board n) (A B : Shore n) :
    Finset (↥A ≃ ↥B) := by
  classical
  exact univ.filter (fun e => S ⊆ graph A B e ∩ D)

@[simp] theorem mem_extensions {n : ℕ} {D S : Board n} {A B : Shore n}
    (e : ↥A ≃ ↥B) : e ∈ extensions D S A B ↔ S ⊆ graph A B e ∩ D := by
  classical
  simp [extensions]

-- The two permutation counts below adapt PEqualNP/Gct/Helpers/PermCount.lean.
private theorem card_perm_fix {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    (univ.filter (fun σ : Equiv.Perm α => ∀ x ∈ s, σ x = x)).card =
      (Fintype.card α - s.card).factorial := by
  classical
  let e := Equiv.Perm.subtypeEquivSubtypePerm (fun a : α => a ∉ s)
  have to_sub : (univ.filter (fun σ : Equiv.Perm α => ∀ x ∈ s, σ x = x)).card =
      Fintype.card {f : Equiv.Perm α // ∀ a, ¬ (a ∉ s) → f a = a} := by
    rw [Fintype.card_subtype]
    congr 1
    ext σ
    simp
  rw [to_sub, ← Fintype.card_congr e, Fintype.card_perm, Fintype.card_subtype_compl,
    Fintype.card_coe]

private theorem card_perm_agree {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → α) (hf : Set.InjOn f s) :
    (univ.filter (fun σ : Equiv.Perm α => ∀ x ∈ s, σ x = f x)).card =
      (Fintype.card α - s.card).factorial := by
  classical
  let e : {x // x ∈ s} ≃ {x // x ∈ s.image f} :=
    Equiv.ofBijective (fun x => ⟨f x, mem_image_of_mem f x.2⟩)
      ⟨fun x y h => Subtype.ext (hf x.2 y.2 (congrArg Subtype.val h)), fun y => by
        obtain ⟨x,hx,hxy⟩ := mem_image.mp y.2
        exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩⟩
  let τ : Equiv.Perm α := e.extendSubtype
  have hτ : ∀ x ∈ s, τ x = f x := fun x hx => by
    simp only [τ, Equiv.extendSubtype_apply_of_mem e x hx]
    rfl
  rw [← card_perm_fix s]
  refine card_bij' (fun σ _ => τ⁻¹ * σ) (fun ρ _ => τ * ρ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    intro x hx
    rw [Equiv.Perm.mul_apply, hσ x hx, ← hτ x hx]
    simp
  · intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ ⊢
    intro x hx
    rw [Equiv.Perm.mul_apply, hρ x hx, hτ x hx]
  · intro σ _
    simp
  · intro ρ _
    simp

private theorem contained_iff {n : ℕ} {A B U V : Shore n}
    (uA : U ⊆ A) (e : ↥U ≃ ↥V) (q : ↥A ≃ ↥B) :
    graph U V e ⊆ graph A B q ↔
      ∀ i : ↥U, (q ⟨i.val,uA i.property⟩).val = (e i).val := by
  constructor
  · intro h i
    have hm := h ((mem_graph e (i.val,(e i).val)).mpr ⟨i,rfl⟩)
    obtain ⟨j,eq⟩ := (mem_graph q _).mp hm
    have jEq : j = (⟨i.val,uA i.property⟩ : ↥A) := Subtype.ext (congrArg Prod.fst eq)
    rw [← jEq]
    exact congrArg Prod.snd eq
  · intro h z hz
    obtain ⟨i,rfl⟩ := (mem_graph e _).mp hz
    exact (mem_graph q _).mpr ⟨⟨i.val,uA i.property⟩,Prod.ext rfl (h i)⟩

theorem extensions_card {n : ℕ} {D S : Board n} {A B U V : Shore n}
    (same : A.card = B.card) (uA : U ⊆ A) (vB : V ⊆ B)
    (hS : S ∈ pieces D U V) : (extensions D S A B).card = (A.card-U.card).factorial := by
  classical
  obtain ⟨grid,inD,rows,cols⟩ := (mem_pieces D U V S).mp hS
  obtain ⟨e,rfl⟩ := graph_realize grid rows cols
  let bToA : ↥B ≃ ↥A := Fintype.equivOfCardEq (by simpa using same.symm)
  let rowsIn : Finset ↥A := univ.filter (fun x => x.val ∈ U)
  let f (x : ↥A) : ↥A := if h : x.val ∈ U then
      bToA ⟨(e ⟨x.val,h⟩).val,vB (e ⟨x.val,h⟩).property⟩ else x
  have hf : Set.InjOn f rowsIn := by
    intro x hx y hy eq
    have hx' : x.val ∈ U := (mem_filter.mp hx).2
    have hy' : y.val ∈ U := (mem_filter.mp hy).2
    simp only [f,dite_eq_left hx',dite_eq_left hy'] at eq
    have ep : e ⟨x.val,hx'⟩ = e ⟨y.val,hy'⟩ :=
      Subtype.ext (congrArg (fun j : ↥B => j.val) (bToA.injective eq))
    exact Subtype.ext (congrArg (fun j : ↥U => j.val) (e.injective ep))
  have rowcard : rowsIn.card = U.card := by
    let bij : ↥U ≃ ↥rowsIn :=
      { toFun := fun i => ⟨⟨i.val,uA i.property⟩,mem_filter.mpr ⟨mem_univ _,i.property⟩⟩
        invFun := fun i => ⟨i.val.val,(mem_filter.mp i.property).2⟩
        left_inv := fun i => Subtype.ext rfl
        right_inv := fun i => Subtype.ext (Subtype.ext rfl) }
    simpa using (Fintype.card_congr bij).symm
  have correspondence (q : ↥A ≃ ↥B) :
     q ∈ extensions D (graph U V e) A B ↔ ∀ x ∈ rowsIn, q.trans bToA x = f x := by
    rw [mem_extensions]
    have decompose : graph U V e ⊆ graph A B q ∩ D ↔ graph U V e ⊆ graph A B q := by
      constructor
      · intro h z hz
        exact (mem_inter.mp (h hz)).1
      · intro h z hz
        exact mem_inter.mpr ⟨h hz,inD hz⟩
    rw [decompose,contained_iff uA]
    constructor
    · intro h x hx
      have hx' : x.val ∈ U := (mem_filter.mp hx).2
      have hxValue : (q x).val = (e ⟨x.val,hx'⟩).val := h ⟨x.val,hx'⟩
      simp only [Equiv.trans_apply,f,dite_eq_left hx']
      exact congrArg bToA (Subtype.ext hxValue)
    · intro h i
      let x : ↥A := ⟨i.val,uA i.property⟩
      have hx : x ∈ rowsIn := mem_filter.mpr ⟨mem_univ _,i.property⟩
      have hxU : x.val ∈ U := i.property
      have eq := h x hx
      simp only [Equiv.trans_apply,f,dite_eq_left hxU] at eq
      exact congrArg (fun j : ↥B => j.val) (bToA.injective eq)
  have eqCard : (extensions D (graph U V e) A B).card =
       (univ.filter (fun σ : Equiv.Perm ↥A => ∀ x ∈ rowsIn, σ x = f x)).card := by
    refine card_bij' (fun q _ => q.trans bToA) (fun σ _ => σ.trans bToA.symm) ?_ ?_ ?_ ?_
    · intro q hq
      exact mem_filter.mpr ⟨mem_univ _,(correspondence q).mp hq⟩
    · intro σ hσ
      apply (correspondence (σ.trans bToA.symm)).mpr
      intro x hx
      simpa using (mem_filter.mp hσ).2 x hx
    · intro q _
      apply Equiv.ext
      intro x
      simp
    · intro σ _
      apply Equiv.ext
      intro x
      simp
  rw [eqCard,card_perm_agree rowsIn f hf,Fintype.card_coe,rowcard]

theorem exists_pieces_of_extensions {n : ℕ} {D S : Board n} {A B : Shore n}
    (e : ↥A ≃ ↥B) (he : e ∈ extensions D S A B) :
    ∃ U ⊆ A, ∃ V ⊆ B, U.card = V.card ∧ S ∈ pieces D U V := by
  classical
  let U : Shore n := S.image Prod.fst
  let V : Shore n := S.image Prod.snd
  have grid : S ⊆ U ×ˢ V := fun _ h => mem_product.mpr
    ⟨mem_image_of_mem Prod.fst h,mem_image_of_mem Prod.snd h⟩
  have he' := (mem_extensions e).mp he
  have inGraph : S ⊆ graph A B e := fun _ h => (mem_inter.mp (he' h)).1
  have inD : S ⊆ D := fun _ h => (mem_inter.mp (he' h)).2
  have uA : U ⊆ A := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (graph_grid e (inGraph hz))).1
  have vB : V ⊆ B := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact (mem_product.mp (graph_grid e (inGraph hz))).2
  have rows : ∀ i ∈ U, (S.filter (fun z => z.1 = i)).card = 1 := by
    intro i hi
    obtain ⟨z,hz,zi⟩ := mem_image.mp hi
    apply card_eq_one.mpr
    refine ⟨z,?_⟩
    ext w
    rw [mem_filter,mem_singleton]
    constructor
    · intro hw
      obtain ⟨a,ha⟩ := (mem_graph e w).mp (inGraph hw.1)
      obtain ⟨b,hb⟩ := (mem_graph e z).mp (inGraph hz)
      have eq : a = b := Subtype.ext ((congrArg Prod.fst ha).trans
        (hw.2.trans (zi.symm.trans (congrArg Prod.fst hb).symm)))
      exact ha.symm.trans (eq ▸ hb)
    · rintro rfl
      exact ⟨hz,zi⟩
  have cols : ∀ j ∈ V, (S.filter (fun z => z.2 = j)).card = 1 := by
    intro j hj
    obtain ⟨z,hz,zj⟩ := mem_image.mp hj
    apply card_eq_one.mpr
    refine ⟨z,?_⟩
    ext w
    rw [mem_filter,mem_singleton]
    constructor
    · intro hw
      obtain ⟨a,ha⟩ := (mem_graph e w).mp (inGraph hw.1)
      obtain ⟨b,hb⟩ := (mem_graph e z).mp (inGraph hz)
      have eq : a = b := e.injective (Subtype.ext ((congrArg Prod.snd ha).trans
        (hw.2.trans (zj.symm.trans (congrArg Prod.snd hb).symm))))
      exact ha.symm.trans (eq ▸ hb)
    · rintro rfl
      exact ⟨hz,zj⟩
  obtain ⟨q,_⟩ := graph_realize grid rows cols
  exact ⟨U,uA,V,vB,by simpa using Fintype.card_congr q,
    (mem_pieces D U V S).mpr ⟨grid,inD,rows,cols⟩⟩

end Co61163Complete

namespace Co61163Grouping

open Co61155Model
open scoped BigOperators

theorem piece_data {n : ℕ} {D S : Board n} {U V : Shore n}
    (h : S ∈ pieces D U V) :
    S.image Prod.fst = U ∧ S.image Prod.snd = V ∧ S.card = U.card ∧ U.card = V.card := by
  classical
  obtain ⟨grid, _, rows, cols⟩ := (mem_pieces D U V S).mp h
  obtain ⟨e, rfl⟩ := graph_realize grid rows cols
  have entry (i : ↥U) : (i.val, (e i).val) ∈ graph U V e := (mem_graph e _).mpr ⟨i,rfl⟩
  constructor
  · ext x
    constructor
    · rintro hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_product.mp (graph_grid e hz)).1
    · intro hx
      exact Finset.mem_image.mpr ⟨_,entry ⟨x,hx⟩,rfl⟩
  constructor
  · ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_product.mp (graph_grid e hz)).2
    · intro hy
      refine Finset.mem_image.mpr ⟨_,entry (e.symm ⟨y,hy⟩),?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
  exact ⟨by simp [graph], by simpa using Fintype.card_congr e⟩

theorem group_ie {n : ℕ} (A B : Shore n) (D : Board n) (coeff : Board n → ℕ)
    (inside : ∀ U ⊆ A, ∀ V ⊆ B, ∀ S ∈ pieces D U V,
      coeff S = (A.card - U.card).factorial)
    (outside : ∀ S, (∀ U ⊆ A, ∀ V ⊆ B, S ∉ pieces D U V) → coeff S = 0) :
    (∑ S ∈ (Finset.univ : Board n).powerset, (-1 : ℤ) ^ S.card * (coeff S : ℤ)) =
      ∑ U ∈ A.powerset, ∑ V ∈ B.powerset, if U.card = V.card then
        (-1 : ℤ) ^ U.card * ((A.card - U.card).factorial : ℤ) * ((pieces D U V).card : ℤ)
      else 0 := by
  classical
  let Q := A.powerset ×ˢ B.powerset
  let boards := (Finset.univ : Board n).powerset
  let mass (S : Board n) : ℤ := (-1) ^ S.card * (coeff S : ℤ)
  let pick (S : Board n) (p : Shore n × Shore n) : ℤ :=
    if S ∈ pieces D p.1 p.2 then mass S else 0
  let weight (U V : Shore n) : ℤ := if U.card = V.card then
    (-1) ^ U.card * ((A.card - U.card).factorial : ℤ) * ((pieces D U V).card : ℤ) else 0
  have uniqueGroup (S : Board n) : mass S = ∑ p ∈ Q, pick S p := by
    by_cases existsGroup : ∃ p ∈ Q, S ∈ pieces D p.1 p.2
    · obtain ⟨p, hp, member⟩ := existsGroup
      have dataP := piece_data member
      have other (q : Shore n × Shore n) (_hq : q ∈ Q) (different : q ≠ p) : pick S q = 0 := by
        apply if_neg
        intro h
        have dataQ := piece_data h
        exact different (Prod.ext (dataQ.1.symm.trans dataP.1) (dataQ.2.1.symm.trans dataP.2.1))
      rw [Finset.sum_eq_single p other (fun h => (h hp).elim)]
      simp only [pick, if_pos member]
    · have zero : coeff S = 0 := outside S (by
        intro U hU V hV member
        exact existsGroup ⟨(U,V), Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr hU, Finset.mem_powerset.mpr hV⟩, member⟩)
      simp [pick, mass, zero]
  have fiber (U V : Shore n) (hU : U ⊆ A) (hV : V ⊆ B) :
      (∑ S ∈ boards, pick S (U,V)) = weight U V := by
    have filtered : boards.filter (fun S => S ∈ pieces D U V) = pieces D U V := by
      ext S
      simp [boards]
    change (∑ S ∈ boards, if S ∈ pieces D U V then mass S else 0) = weight U V
    rw [← Finset.sum_filter, filtered]
    by_cases same : U.card = V.card
    · simp only [weight, if_pos same]
      calc
        (∑ S ∈ pieces D U V, mass S) = ∑ _S ∈ pieces D U V,
            ((-1 : ℤ) ^ U.card * ((A.card - U.card).factorial : ℤ)) := by
          refine Finset.sum_congr rfl fun S member => ?_
          simp only [mass, (piece_data member).2.2.1, inside U hU V hV S member]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · have empty : pieces D U V = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro S member
        exact same (piece_data member).2.2.2
      simp [empty, weight, same]
  calc
    _ = ∑ S ∈ boards, ∑ p ∈ Q, pick S p := Finset.sum_congr rfl fun S _ => uniqueGroup S
    _ = ∑ p ∈ Q, ∑ S ∈ boards, pick S p := Finset.sum_comm
    _ = ∑ p ∈ Q, weight p.1 p.2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
      exact fiber p.1 p.2 (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv)
    _ = _ := Finset.sum_product' A.powerset B.powerset weight

end Co61163Grouping

namespace Co61163Tagged

open Co61155Model Co61155Cut Co61155Factor Co61163Modulo

def lift (n t : ℕ) : Fin n ↪ Fin (n+t) :=
  ⟨Fin.castLE (Nat.le_add_right n t), fun i j h => Fin.ext (congrArg (fun x : Fin (n+t) => x.val) h)⟩

@[simp] theorem lift_val {n t : ℕ} (i : Fin n) : (lift n t i).val = i.val := rfl

def liftSet {n : ℕ} (t : ℕ) (S : Shore n) : Shore (n+t) := S.map (lift n t)

def head (n t : ℕ) : Shore (n+t) := liftSet t (Finset.univ : Shore n)

@[simp] theorem card_lift {n : ℕ} (t : ℕ) (S : Shore n) : (liftSet t S).card = S.card := by
  simp [liftSet]

@[simp] theorem card_head (n t : ℕ) : (head n t).card = n := by simp [head]

@[simp] theorem head_iff {n t : ℕ} (i : Fin (n+t)) : i ∈ head n t ↔ i.val < n := by
  unfold head liftSet
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j,_,eq⟩
    have hv : j.val = i.val := congrArg (fun x : Fin (n+t) => x.val) eq
    exact hv ▸ j.isLt
  · intro h
    exact ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩

theorem lift_inside {n : ℕ} (t : ℕ) (U : Shore n) : liftSet t U ⊆ head n t := by
  exact Finset.map_subset_map.mpr (Finset.subset_univ _)

theorem lifts_all {n t : ℕ} (U : Shore (n+t)) (inside : U ⊆ head n t) :
    ∃ S : Shore n, liftSet t S = U := by
  classical
  refine ⟨Finset.univ.filter (fun i => lift n t i ∈ U),?_⟩
  ext x
  rw [liftSet,Finset.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (Finset.mem_filter.mp hj).2
  · intro hx
    have hn := (head_iff x).mp (inside hx)
    let j : Fin n := ⟨x.val,hn⟩
    have eq : lift n t j = x := Fin.ext rfl
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ hx⟩,eq⟩

def liftPair (n t : ℕ) : Fin n × Fin n ↪ Fin (n+t) × Fin (n+t) :=
  ⟨fun z => (lift n t z.1,lift n t z.2), fun a b eq =>
    Prod.ext ((lift n t).injective (congrArg Prod.fst eq)) ((lift n t).injective (congrArg Prod.snd eq))⟩

def allowed {n : ℕ} (t : ℕ) (D : Board n) : Board (n+t) :=
  (head n t ×ˢ head n t) \ D.map (liftPair n t)

private theorem no_forbidden {n t : ℕ} (D : Board n) (i j : Fin (n+t)) :
    (i,j) ∉ D.map (liftPair n t) ↔ ∀ a ∈ D, i.val ≠ a.1.val ∨ j.val ≠ a.2.val := by
  classical
  constructor
  · intro outside a ha
    by_cases equal : i.val = a.1.val
    · right
      intro eq
      exact outside (Finset.mem_map.mpr ⟨a,ha,Prod.ext (Fin.ext equal.symm) (Fin.ext eq.symm)⟩)
    · exact Or.inl equal
  · intro h contrary
    obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp contrary
    have hL : a.1.val = i.val := congrArg (fun q : Fin (n+t) × Fin (n+t) => q.1.val) eq
    have hR : a.2.val = j.val := congrArg (fun q : Fin (n+t) × Fin (n+t) => q.2.val) eq
    exact (h a ha).elim (fun h => h hL.symm) (fun h => h hR.symm)

private theorem entry_fit {n t : ℕ} (D : Board n) (Y : Board (n+t)) (i j : Fin (n+t)) :
    (i,j) ∈ entries (allowed t D) Y (head n t) (head n t) ↔
     if i.val < n ∧ j.val < n then
       ∀ a ∈ D, i.val ≠ a.1.val ∨ j.val ≠ a.2.val
     else (i,j) ∈ Y := by
  classical
  by_cases h : i.val < n ∧ j.val < n
  · simpa only [entries,allowed,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff,
      Finset.mem_product,head_iff,h,if_pos,true_and,and_true,not_true_eq_false,
      and_false,or_false] using no_forbidden D i j
  · simp only [entries,allowed,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff,
      Finset.mem_product,head_iff,h,if_neg,false_and,and_false,not_false_eq_true,
      and_true,false_or]

noncomputable def deskPerms {n t : ℕ} (D : Board n) (Y : Board (n+t)) : Finset (Equiv.Perm (Fin (n+t))) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun π => ∀ i : Fin (n+t),
    if i.val < n ∧ (π i).val < n then
      ∀ a ∈ D, i.val ≠ a.1.val ∨ (π i).val ≠ a.2.val
    else (i,π i) ∈ Y)

theorem query_count {n t : ℕ} (D : Board n) (Y : Board (n+t)) :
    (deskPerms D Y).card = (entire (allowed t D) Y (head n t) (head n t)).card := by
  have perms : deskPerms D Y = Co61155Exact.permSet (entries (allowed t D) Y (head n t) (head n t)) := by
    ext π
    simp only [deskPerms, Finset.mem_filter, Finset.mem_univ, true_and, Co61155Exact.mem_permSet, entry_fit]
    constructor <;> intro h i <;> specialize h i <;>
      by_cases hi : i.val < n ∧ (π i).val < n
    all_goals first | simpa only [if_pos hi] using h | simpa only [if_neg hi] using h
  rw [perms]
  exact Co61155Exact.perm_count _

private theorem tagged_allowed {n t : ℕ} (D : Board n) (i j : Fin n) :
    (lift n t i,lift n t j) ∈ allowed t D ↔ (i,j) ∈ cleanBoard D := by
  have inL : lift n t i ∈ head n t := (head_iff _).mpr i.isLt
  have inR : lift n t j ∈ head n t := (head_iff _).mpr j.isLt
  have matchCell : (lift n t i,lift n t j) ∈ D.map (liftPair n t) ↔ (i,j) ∈ D := by
    change liftPair n t (i,j) ∈ D.map (liftPair n t) ↔ (i,j) ∈ D
    exact Finset.mem_map' (liftPair n t)
  simp only [allowed,cleanBoard,Finset.mem_sdiff,Finset.mem_product,inL,inR,Finset.mem_univ,
    matchCell,true_and]

noncomputable def tagEquiv {n : ℕ} (t : ℕ) (U : Shore n) : ↥U ≃ ↥(liftSet t U) := by
  let f (i : ↥U) : ↥(liftSet t U) := ⟨lift n t i.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b e
    have valEq : lift n t a.val = lift n t b.val := congrArg (fun i : ↥(liftSet t U) => i.val) e
    exact Subtype.ext ((lift n t).injective valEq)
  · intro j
    obtain ⟨i,hi,e⟩ := Finset.mem_map.mp j.property
    exact ⟨⟨i,hi⟩,Subtype.ext e⟩

@[simp] theorem tagEquiv_val {n : ℕ} (t : ℕ) (U : Shore n) (i : ↥U) :
    (tagEquiv t U i).val = lift n t i.val := rfl

theorem piece_count {n t : ℕ} (D : Board n) (U V : Shore n) :
    (pieces (allowed t D) (liftSet t U) (liftSet t V)).card = (pieces (cleanBoard D) U V).card := by
  classical
  let eU := tagEquiv t U
  let eV := tagEquiv t V
  let cast := Equiv.equivCongr eU eV
  have step (f : ↥U ≃ ↥V) (i : ↥U) : cast f (eU i) = eV (f i) := by
    simp [cast,Equiv.equivCongr]
  have fits (f : ↥U ≃ ↥V) : Fits (cleanBoard D) U V f ↔
      Fits (allowed t D) (liftSet t U) (liftSet t V) (cast f) := by
    constructor
    · intro h p
      obtain ⟨i,rfl⟩ := eU.surjective p
      rw [step]
      exact (tagged_allowed D i.val (f i).val).mpr (h i)
    · intro h i
      have hi := h (eU i)
      rw [step] at hi
      exact (tagged_allowed D i.val (f i).val).mp hi
  let equiv := ((graphEquiv (cleanBoard D) U V).symm.trans (cast.subtypeEquiv fits)).trans
      (graphEquiv (allowed t D) (liftSet t U) (liftSet t V))
  simpa only [Fintype.card_coe] using (Fintype.card_congr equiv).symm

theorem modular_bridge {n t : ℕ} (M : ℕ) (D E : Board n) :
    (∀ Y, Nat.ModEq M (deskPerms (t := t) D Y).card (deskPerms E Y).card) ↔
     ∀ U V : Shore n, U.card = V.card → n-t ≤ U.card →
       Nat.ModEq M (pieces (cleanBoard D) U V).card (pieces (cleanBoard E) U V).card := by
  classical
  simp only [query_count]
  rw [compare_mod (head n t) (head n t)]
  constructor
  · intro h U V same room
    have bound : (head n t).card + (head n t).card - (n+t) ≤ (liftSet t U).card := by
      simp only [card_head,card_lift]
      omega
    have high := h (liftSet t U) (liftSet t V)
      ⟨lift_inside t U,lift_inside t V,by simpa only [card_lift] using same,bound⟩
    simpa only [piece_count] using high
  · intro h U V good
    obtain ⟨U',rfl⟩ := lifts_all U good.1
    obtain ⟨V',rfl⟩ := lifts_all V good.2.1
    have same : U'.card = V'.card := by simpa only [card_lift] using good.2.2.1
    have room := good.2.2.2
    simp only [card_head,card_lift] at room
    simpa only [piece_count] using h U' V' same (by omega)

end Co61163Tagged

namespace Co61163Expansion

open Finset Co61155Model Co61163Complete Co61163Modulo
open scoped BigOperators Classical

abbrev Minor (n : ℕ) := Shore n × Shore n

def indices {n : ℕ} (A B : Shore n) : Finset (Minor n) := A.powerset ×ˢ B.powerset

noncomputable def term {n : ℕ} (D : Board n) (s : ℕ) (p : Minor n) : ℤ :=
  if p.1.card = p.2.card then
    (-1 : ℤ)^p.1.card * ((s-p.1.card).factorial : ℤ) * ((pieces D p.1 p.2).card : ℤ)
  else 0

theorem expansion {n : ℕ} (D : Board n) {A B : Shore n} (same : A.card = B.card) :
    ((pieces (cleanBoard D) A B).card : ℤ) =
      ∑ p ∈ indices A B, term D A.card p := by
  classical
  let W : Finset (↥A ≃ ↥B) := univ
  let bad (e : ↥A ≃ ↥B) := graph A B e ∩ D
  have criterion (e : ↥A ≃ ↥B) : bad e = ∅ ↔ Fits (cleanBoard D) A B e := by
    constructor
    · intro h i
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro contrary
      have both : (i.val,(e i).val) ∈ bad e :=
        mem_inter.mpr ⟨(mem_graph e _).mpr ⟨i,rfl⟩,contrary⟩
      exact notMem_empty _ (h ▸ both)
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hg,hd⟩ := mem_inter.mp hq
      obtain ⟨i,rfl⟩ := (mem_graph e q).mp hg
      exact (mem_sdiff.mp (h i)).2 hd
  have count : (W.filter (fun e => bad e = ∅)).card = (pieces (cleanBoard D) A B).card := by
    let equiv := (Equiv.subtypeEquiv (Equiv.refl (↥A ≃ ↥B)) (p := fun e =>
        e ∈ W.filter (fun f => bad f = ∅)) (q := Fits (cleanBoard D) A B)
        (fun e => by simpa only [W,mem_filter,mem_univ,true_and,Equiv.refl_apply] using criterion e)).trans
      (graphEquiv (cleanBoard D) A B)
    simpa only [Fintype.card_coe] using Fintype.card_congr equiv
  have zero (S : Board n)
      (h : ∀ U ⊆ A, ∀ V ⊆ B, S ∉ pieces D U V) :
      (extensions D S A B).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨U,uA,V,vB,_,hs⟩ := exists_pieces_of_extensions e he
    exact h U uA V vB hs
  rw [← count]
  calc
    _ = ∑ S ∈ (univ : Board n).powerset,
        (-1 : ℤ)^S.card * ((extensions D S A B).card : ℤ) := by
      have agree (S : Board n) (d : DecidablePred (fun e => S ⊆ bad e)) :
          (@Finset.filter _ (fun e => S ⊆ bad e) d W) = extensions D S A B := by
        ext e
        simp only [mem_filter,W,mem_univ,true_and,mem_extensions,bad]
      let clean := W.filter (fun e => bad e = ∅)
      have agreeClean (d : DecidablePred (fun e => bad e = ∅)) :
          (@Finset.filter _ (fun e => bad e = ∅) d W) = clean := by
        ext e
        simp only [clean,mem_filter]
      have basic := Co61163IE.card_clean_eq_inclusion_exclusion W bad
      rw [agreeClean] at basic ⊢
      simpa only [agree] using basic
    _ = _ := by
      rw [indices,Finset.sum_product]
      exact Co61163Grouping.group_ie A B D (fun S => (extensions D S A B).card)
        (fun U uA V vB _ hS => extensions_card same uA vB hS) zero

theorem pieces_empty_of_support {n : ℕ} {D : Board n} {R C U V : Shore n}
    (hD : D ⊆ R ×ˢ C) (outside : ¬ (U ⊆ R ∧ V ⊆ C)) :
    pieces D U V = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨_,hSD,rows,cols⟩ := (mem_pieces D U V S).mp hS
  apply outside
  constructor
  · intro i hi
    obtain ⟨q,hq⟩ := card_eq_one.mp (rows i hi)
    have mem := mem_filter.mp (hq.symm ▸ mem_singleton_self q)
    exact mem.2 ▸ (mem_product.mp (hD (hSD mem.1))).1
  · intro j hj
    obtain ⟨q,hq⟩ := card_eq_one.mp (cols j hj)
    have mem := mem_filter.mp (hq.symm ▸ mem_singleton_self q)
    exact mem.2 ▸ (mem_product.mp (hD (hSD mem.1))).2

@[simp] theorem empty_piece_card {n : ℕ} (D : Board n) :
    (pieces D ∅ ∅).card = 1 := by
  classical
  have eq : pieces D ∅ ∅ = {∅} := by
    ext S
    simp [mem_pieces]
    rintro rfl
    exact empty_subset _
  rw [eq,card_singleton]

end Co61163Expansion

namespace Co61163Recover

open Finset Co61155Model Co61163Expansion Co61163Algebra Co61163Modulo Co61163Padding
open scoped BigOperators Classical

def modulus (n t M k : ℕ) : ℕ := M / Nat.gcd M (n-t-k).factorial

private theorem sum_mod {α : Type*} {M : ℤ} (S : Finset α) (f g : α → ℤ)
    (h : ∀ a ∈ S, Int.ModEq M (f a) (g a)) :
    Int.ModEq M (∑ a ∈ S, f a) (∑ a ∈ S, g a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Int.ModEq.refl _
  | @insert a s fresh ih =>
    simp only [Finset.sum_insert fresh]
    exact (h a (mem_insert_self a s)).add (ih (fun b hb => h b (mem_insert_of_mem hb)))

private theorem term_mod {n t M s : ℕ} {D E : Board n} {p : Minor n}
    (hM : 0 < M) (hs : n-t ≤ s) (hp : p.1.card = p.2.card)
    (h : Nat.ModEq (modulus n t M p.1.card) (pieces D p.1 p.2).card (pieces E p.1 p.2).card) :
    Int.ModEq (M : ℤ) (term D s p) (term E s p) := by
  have dvd : (n-t-p.1.card).factorial ∣ (s-p.1.card).factorial :=
    Nat.factorial_dvd_factorial (Nat.sub_le_sub_right hs _)
  simpa only [term,if_pos hp,Nat.cast_mul,mul_assoc] using
    (lift_signed hM dvd h ((-1 : ℤ)^p.1.card))

private theorem term_eq_outside {n s : ℕ} {D E : Board n} {R C : Shore n} {p : Minor n}
    (hD : D ⊆ R ×ˢ C) (hE : E ⊆ R ×ˢ C) (outside : ¬ (p.1 ⊆ R ∧ p.2 ⊆ C)) :
    term D s p = term E s p := by
  simp [term,pieces_empty_of_support hD outside,pieces_empty_of_support hE outside]

private theorem weighted_of_term {n t M : ℕ} {D E : Board n} {U V : Shore n}
    (hM : 0 < M) (same : U.card = V.card)
    (h : Int.ModEq (M : ℤ) (term D (max U.card (n-t)) (U,V))
      (term E (max U.card (n-t)) (U,V))) :
    Nat.ModEq (modulus n t M U.card) (pieces D U V).card (pieces E U V).card := by
  let k := U.card
  let c := (n-t-k).factorial
  let z : ℤ := (-1 : ℤ)^k
  have sub : max U.card (n-t) - U.card = n-t-U.card := by omega
  have signed : Int.ModEq (M : ℤ)
    (z * ((c * (pieces D U V).card : ℕ) : ℤ))
    (z * ((c * (pieces E U V).card : ℕ) : ℤ)) := by
    simpa only [term,if_pos same,sub,Nat.cast_mul,mul_assoc,k,c,z] using h
  have square : z*z = 1 := by
    change (-1 : ℤ)^k * (-1 : ℤ)^k = 1
    rw [← mul_pow]
    norm_num
  apply (weighted_iff hM).mp
  apply Int.natCast_modEq_iff.mp
  simpa only [← mul_assoc,square,one_mul] using signed.mul_left z

theorem clean_iff {n t M : ℕ} (hM : 0 < M) {D E : Board n} {R C : Shore n}
    (rBound : R.card ≤ t+1) (cBound : C.card ≤ t+1)
    (hD : D ⊆ R ×ˢ C) (hE : E ⊆ R ×ˢ C) :
    (∀ A B : Shore n, A.card = B.card → n-t ≤ A.card →
      Nat.ModEq M (pieces (cleanBoard D) A B).card (pieces (cleanBoard E) A B).card) ↔
    ∀ U ⊆ R, ∀ V ⊆ C, U.card = V.card →
      Nat.ModEq (modulus n t M U.card) (pieces D U V).card (pieces E U V).card := by
  classical
  constructor
  · intro all
    have induct : ∀ k : ℕ, ∀ U ⊆ R, ∀ V ⊆ C, U.card = k → U.card = V.card →
        Nat.ModEq (modulus n t M k) (pieces D U V).card (pieces E U V).card := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro U uR V vC uK same
        subst k
        by_cases empty : U.card = 0
        · have uEmpty := card_eq_zero.mp empty
          have vEmpty := card_eq_zero.mp (same.symm.trans empty)
          simp [uEmpty,vEmpty,Nat.ModEq]
        · obtain ⟨A,uA,cutR,sizeA⟩ := exists_padding (t := t) U R uR rBound (by omega)
          obtain ⟨B,vB,cutC,sizeB⟩ := exists_padding (t := t) V C vC cBound (by omega)
          have sameAB : A.card = B.card := by rw [sizeA,sizeB,same]
          have room : n-t ≤ A.card := by rw [sizeA]; exact le_max_right _ _
          have clean := Int.natCast_modEq_iff.mpr (all A B sameAB room)
          rw [expansion D sameAB,expansion E sameAB] at clean
          let S := indices A B
          let p : Minor n := (U,V)
          have member : p ∈ S := mem_product.mpr ⟨mem_powerset.mpr uA,mem_powerset.mpr vB⟩
          have rem : Int.ModEq (M : ℤ)
              (∑ q ∈ S.erase p, term D A.card q) (∑ q ∈ S.erase p, term E A.card q) := by
            apply sum_mod
            intro q hq
            have ⟨qNe,qIn⟩ := mem_erase.mp hq
            have qs := mem_product.mp qIn
            by_cases support : q.1 ⊆ R ∧ q.2 ⊆ C
            · by_cases eq : q.1.card = q.2.card
              · have left : q.1 ⊆ U := by
                  rw [← cutR]
                  exact fun _ h => mem_inter.mpr ⟨mem_powerset.mp qs.1 h,support.1 h⟩
                have right : q.2 ⊆ V := by
                  rw [← cutC]
                  exact fun _ h => mem_inter.mpr ⟨mem_powerset.mp qs.2 h,support.2 h⟩
                have smaller : q.1.card < U.card := by
                  by_contra h
                  have equal : q.1.card = U.card := Nat.le_antisymm (card_le_card left) (by omega)
                  have eqL := eq_of_subset_of_card_le left equal.ge
                  have eqR := eq_of_subset_of_card_le right (by omega)
                  exact qNe (Prod.ext eqL eqR)
                exact term_mod hM room eq (ih q.1.card smaller q.1 support.1 q.2 support.2 rfl eq)
              · simp [term,eq,Int.ModEq]
            · rw [term_eq_outside hD hE support] <;> rfl
          have sumD := sum_erase_add S (fun q => term D A.card q) member
          have sumE := sum_erase_add S (fun q => term E A.card q) member
          change Int.ModEq (M : ℤ) (∑ q ∈ S, term D A.card q) (∑ q ∈ S, term E A.card q) at clean
          rw [← sumD,← sumE] at clean
          have target := rem.add_left_cancel clean
          rw [sizeA] at target
          exact weighted_of_term (t := t) hM same target
    intro U uR V vC eq
    exact induct U.card U uR V vC rfl eq
  · intro sub A B same room
    apply Int.natCast_modEq_iff.mp
    rw [expansion D same,expansion E same]
    apply sum_mod
    intro p _
    by_cases support : p.1 ⊆ R ∧ p.2 ⊆ C
    · by_cases eq : p.1.card = p.2.card
      · exact term_mod hM room eq (sub p.1 support.1 p.2 support.2 eq)
      · simp [term,eq,Int.ModEq]
    · rw [term_eq_outside hD hE support] <;> rfl

end Co61163Recover

namespace Co61163Registered

open Co61155Model Co61163Recover Co61163Tagged

noncomputable def deskPieces {n : ℕ} (D : Board n) (U V : Shore n) : Finset (Board n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((U ×ˢ V).powerset.filter (fun W => W ⊆ D ∧
    (∀ i ∈ U, (W.filter (fun a => a.1 = i)).card = 1) ∧
      ∀ j ∈ V, (W.filter (fun a => a.2 = j)).card = 1))

private theorem ordinary_filter {α : Type*} (W : Finset α) (good : α → Prop) [DecidablePred good] :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; W.filter good) = W.filter good := by
  ext z
  simp only [Finset.mem_filter]

theorem pieces_agree {n : ℕ} (D : Board n) (U V : Shore n) :
    deskPieces D U V = pieces D U V := by
  ext W
  simp only [deskPieces,Finset.mem_filter,Finset.mem_powerset,mem_pieces,ordinary_filter]

theorem certify {n t M : ℕ} (hM : 2 ≤ M) (R C : Shore n) (rBound : R.card ≤ t+1)
    (cBound : C.card ≤ t+1) (D E : Board n) (hD : D ⊆ R ×ˢ C) (hE : E ⊆ R ×ˢ C) :
    (∀ Y, (deskPerms (t := t) D Y).card % M = (deskPerms E Y).card % M) ↔
      ∀ U ⊆ R, ∀ V ⊆ C, U.card = V.card →
        (deskPieces D U V).card % (modulus n t M U.card) =
          (deskPieces E U V).card % (modulus n t M U.card) := by
  simp only [pieces_agree]
  exact (modular_bridge (t := t) M D E).trans (clean_iff (by omega) rBound cBound hD hE)

end Co61163Registered

end PEqualNP.Outside.L_meta_61163_aux

open PEqualNP.Outside.L_meta_61163_aux in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_61163 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n t M : Nat), 2 ≤ M →
    let I := Fin n
    let J := Fin (n+t)
    let B := Finset (I × I)
    let count := fun (D : B) (y : Finset (J × J)) => (Finset.univ.filter
      (fun π : Equiv.Perm J => ∀ i : J,
        if i.val < n ∧ (π i).val < n then
          ∀ a ∈ D, i.val ≠ a.1.val ∨ (π i).val ≠ a.2.val
        else (i,π i) ∈ y)).card % M
    let subperm := fun (D : B) (U V : Finset I) => ((U ×ˢ V).powerset.filter
      (fun W => W ⊆ D ∧ (∀ i ∈ U, (W.filter (fun a => a.1 = i)).card = 1) ∧
        ∀ j ∈ V, (W.filter (fun a => a.2 = j)).card = 1)).card
    ∀ R C : Finset I, R.card ≤ t+1 → C.card ≤ t+1 →
      ∀ D E : B, D ⊆ R ×ˢ C → E ⊆ R ×ˢ C →
        ((∀ y, count D y = count E y) ↔
          ∀ U ⊆ R, ∀ V ⊆ C, U.card = V.card →
            let d := M / Nat.gcd M (n-t-U.card).factorial
            subperm D U V % d = subperm E U V % d) := by
  dsimp only
  intro n t M hM R C rBound cBound D E hD hE
  exact Co61163Registered.certify (t := t) hM R C rBound cBound D E hD hE
