import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_688_aux.Descriptions

abbrev W (t : ℕ) := Fin t → ZMod 3

noncomputable def colCount {t a : ℕ} (G : SimpleGraph (Fin t ⊕ Fin a)) (x : W t) : ℕ :=
  (@Finset.filter (Fin a → ZMod 3)
    (fun y : Fin a → ZMod 3 => ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)
    (Classical.decPred _) Finset.univ).card

noncomputable def edgeCard {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (@SimpleGraph.edgeFinset V G (@Subtype.fintype (Sym2 V) (fun e => e ∈ G.edgeSet) (Classical.decPred _) inferInstance)).card

lemma edgeCard_eq {V : Type*} [Fintype V] (G : SimpleGraph V) {f : Fintype G.edgeSet} :
    edgeCard G = (@SimpleGraph.edgeFinset V G f).card := by
  dsimp [edgeCard]
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

def fitsP (t L : ℕ) (P : Finset (W t)) : Prop :=
  ∃ (a m w D : ℕ) (G : SimpleGraph (Fin t ⊕ Fin a))
      (parent : Fin (m + 1) → Fin (m + 1)) (bag : Fin (m + 1) → Finset (Fin t ⊕ Fin a)),
    (∀ j, j ≠ 0 → parent j < j) ∧ 0 < D ∧
    (1 + t + a + edgeCard G) * (1 + Nat.log 2 (w + 1)) ≤ L ∧
    (∀ j, (bag j).card ≤ w) ∧
    (∀ v, ∃! j, v ∈ bag j ∧ (j = 0 ∨ v ∉ bag (parent j))) ∧
    (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) ∧
    ∀ x : W t,
      let F := colCount G x
      let d := if x ∈ P then 2 * D else D
      4 * F ≤ 4 * d + D ∧ 4 * d ≤ 4 * F + D

lemma nonempty_P_determined {t a D : ℕ} {G : SimpleGraph (Fin t ⊕ Fin a)}
    {P : Finset (W t)} (hP : P.Nonempty) (hD : 0 < D)
    (happrox : ∀ x : W t,
      let d := if x ∈ P then 2 * D else D
      4 * colCount G x ≤ 4 * d + D ∧ 4 * d ≤ 4 * colCount G x + D) :
    P = Finset.univ.filter (fun x : W t => 3 * (Finset.univ.sup (colCount G)) < 4 * colCount G x) := by
  classical
  set M := Finset.univ.sup (colCount G)
  obtain ⟨x0, hx0⟩ := hP
  have hM_lo : 7 * D ≤ 4 * M := by
    have h0 := happrox x0
    simp only [hx0, ↓reduceIte] at h0
    have hle : colCount G x0 ≤ M := Finset.le_sup (f := colCount G) (Finset.mem_univ x0)
    omega
  have hM_hi : 4 * M ≤ 9 * D := by
    have hle : M ≤ (9 * D) / 4 := by
      apply Finset.sup_le
      intro x _
      have hx := happrox x
      split_ifs at hx <;> omega
    omega
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hx := happrox x
  by_cases hxp : x ∈ P
  · simp only [hxp, ↓reduceIte] at hx
    exact ⟨fun _ => by omega, fun _ => hxp⟩
  · simp only [hxp, ↓reduceIte] at hx
    exact ⟨fun h => False.elim (hxp h), fun h => by omega⟩

lemma colCount_congr_iso {t a : ℕ} (G1 G2 : SimpleGraph (Fin t ⊕ Fin a))
    (e : Fin a ≃ Fin a)
    (hiso : ∀ u v, G1.Adj u v ↔ G2.Adj (Equiv.sumCongr (Equiv.refl (Fin t)) e u) (Equiv.sumCongr (Equiv.refl (Fin t)) e v))
    (x : W t) :
    colCount G1 x = colCount G2 x := by
  classical
  dsimp [colCount]
  let eV := Equiv.sumCongr (Equiv.refl (Fin t)) e
  refine Finset.card_bij (fun y _ => y ∘ e.symm) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro u v huv
    have h1 := hy (eV.symm u) (eV.symm v) ((hiso _ _).mpr (by simpa [eV] using huv))
    have hEq : ∀ z : Fin t ⊕ Fin a, Sum.elim x y (eV.symm z) = Sum.elim x (y ∘ e.symm) z := by
      intro z; cases z <;> rfl
    rwa [hEq u, hEq v] at h1
  · intro y1 _ y2 _ heq
    funext i
    have h := congrFun heq (e i)
    simpa using h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y ∘ e, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v huv
      have h1 := hy (eV u) (eV v) ((hiso u v).mp huv)
      have hEq : ∀ z : Fin t ⊕ Fin a, Sum.elim x y (eV z) = Sum.elim x (y ∘ e) z := by
        intro z; cases z <;> rfl
      rwa [hEq u, hEq v] at h1
    · funext i; simp

inductive RTree (α : Type*) where
  | node : α → List (RTree α) → RTree α

noncomputable def treePreorder {α : Type*} (t : RTree α) : List α :=
  RTree.rec (motive_1 := fun _ : RTree α => List α) (motive_2 := fun _ => List α) (fun r _ res => r::res) ([]) (fun _ _ t r => t++r) t
noncomputable def forestPreorder {α : Type*} (F : List (RTree α)) : List α :=
  RTree.rec_1 (motive_1 := fun _ : RTree α => List α) (motive_2 := fun _ => List α) (fun r _ res => r::res) ([]) (fun _ _ t r => t++r) F
theorem treePreorderNode {α : Type*} (r : α) (kids : List (RTree α)) :
    treePreorder (.node r kids)=r::forestPreorder kids := rfl
theorem forestPreorderNil {α : Type*} : forestPreorder ([] : List (RTree α))=[] := rfl
theorem forestPreorderCons {α : Type*} (t : RTree α) (rest : List (RTree α)) :
    forestPreorder (t::rest)=treePreorder t ++ forestPreorder rest := rfl

noncomputable def treeShape {α : Type*} (t : RTree α) : List Bool :=
  RTree.rec (motive_1 := fun _ : RTree α => List Bool) (motive_2 := fun _ => List Bool) (fun _ _ res => true::res++[false]) ([]) (fun _ _ t r => t++r) t
noncomputable def forestShape {α : Type*} (F : List (RTree α)) : List Bool :=
  RTree.rec_1 (motive_1 := fun _ : RTree α => List Bool) (motive_2 := fun _ => List Bool) (fun _ _ res => true::res++[false]) ([]) (fun _ _ t r => t++r) F
theorem treeShapeNode {α : Type*} (r : α) (kids : List (RTree α)) :
    treeShape (.node r kids)=true::forestShape kids++[false] := rfl
theorem forestShapeNil {α : Type*} : forestShape ([] : List (RTree α))=[] := rfl
theorem forestShapeCons {α : Type*} (t : RTree α) (rest : List (RTree α)) :
    forestShape (t::rest)=treeShape t ++ forestShape rest := rfl

noncomputable def treeMapUnit {α : Type*} (t : RTree α) : RTree Unit :=
  RTree.rec (motive_1 := fun _ : RTree α => RTree Unit) (motive_2 := fun _ => List (RTree Unit)) (fun _ _ res => .node () res) ([]) (fun _ _ t r => t::r) t
noncomputable def forestMapUnit {α : Type*} (F : List (RTree α)) : List (RTree Unit) :=
  RTree.rec_1 (motive_1 := fun _ : RTree α => RTree Unit) (motive_2 := fun _ => List (RTree Unit)) (fun _ _ res => .node () res) ([]) (fun _ _ t r => t::r) F
theorem treeMapUnitNode {α : Type*} (r : α) (kids : List (RTree α)) :
    treeMapUnit (.node r kids)=.node () (forestMapUnit kids) := rfl
theorem forestMapUnitNil {α : Type*} : forestMapUnit ([] : List (RTree α))=[] := rfl
theorem forestMapUnitCons {α : Type*} (t : RTree α) (rest : List (RTree α)) :
    forestMapUnit (t::rest)=treeMapUnit t :: forestMapUnit rest := rfl

theorem bothInd {α : Type*} {T : RTree α → Prop} {F : List (RTree α) → Prop}
    (node : ∀ r kids,F kids → T (.node r kids)) (nil : F [])
    (cons : ∀ t rest,T t → F rest → F (t::rest)) : (∀ t,T t) ∧ (∀ f,F f) :=
  ⟨RTree.rec node nil cons,RTree.rec_1 node nil cons⟩
theorem lengths {α : Type*} :
    (∀ t : RTree α,(treeShape t).length=2*(treePreorder t).length) ∧
    (∀ f : List (RTree α),(forestShape f).length=2*(forestPreorder f).length) := by
  apply bothInd
  · intro r kids h;simp only [treeShapeNode,treePreorderNode,List.length_cons,List.length_append,List.length_nil];omega
  · rfl
  · intro t f ht hf;simp only [forestShapeNil, forestShapeCons,forestPreorderNil, forestPreorderCons,List.length_append];omega
theorem forestShape_length {α : Type*} (f : List (RTree α)) :
    (forestShape f).length=2*(forestPreorder f).length := lengths.2 f

def parseForest : ℕ → List Bool → List (RTree Unit) × List Bool
  | 0, s => ([], s)
  | _ + 1, [] => ([], [])
  | _ + 1, false :: s => ([], false :: s)
  | fuel + 1, true :: s =>
      let p1 := parseForest fuel s
      match p1.2 with
      | false :: rest2 =>
          let p2 := parseForest fuel rest2
          (RTree.node () p1.1 :: p2.1, p2.2)
      | _ => ([], [])

lemma parseForest_forest {α : Type*} : ∀ (F : List (RTree α)) (s : List Bool),
    (s = [] ∨ ∃ s', s = false :: s') →
    ∀ fuel : ℕ, (forestShape F).length ≤ fuel →
      parseForest fuel (forestShape F ++ s) = (forestMapUnit F, s)
  | [], s, hs, fuel, _ => by
      rcases hs with rfl | ⟨s', rfl⟩
      · cases fuel <;> rfl
      · cases fuel <;> rfl
  | RTree.node x kids :: rest, s, hs, fuel, hfuel => by
      cases fuel with
      | zero =>
        simp only [forestShapeNil, forestShapeCons, treeShapeNode, List.length_append, List.length_cons, List.length_nil] at hfuel
        omega
      | succ fuel' =>
        simp only [forestShapeNil, forestShapeCons, treeShapeNode, List.append_assoc, List.cons_append, List.nil_append,
          parseForest, forestMapUnitNil, forestMapUnitCons, treeMapUnitNode]
        have hlen1 : (forestShape kids).length ≤ fuel' := by
          simp only [forestShapeNil, forestShapeCons, treeShapeNode, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        have hlen2 : (forestShape rest).length ≤ fuel' := by
          simp only [forestShapeNil, forestShapeCons, treeShapeNode, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        rw [parseForest_forest kids (false :: (forestShape rest ++ s)) (Or.inr ⟨_, rfl⟩) fuel' hlen1]
        dsimp only
        rw [parseForest_forest rest s hs fuel' hlen2]

lemma forestMapUnit_eq_of_shape_eq {α β : Type*} {F1 : List (RTree α)} {F2 : List (RTree β)}
    (h : forestShape F1 = forestShape F2) : forestMapUnit F1 = forestMapUnit F2 := by
  have h1 := parseForest_forest F1 [] (Or.inl rfl) (forestShape F1).length (le_refl _)
  have h2 := parseForest_forest F2 [] (Or.inl rfl) (forestShape F1).length (by rw [h])
  rw [List.append_nil] at h1 h2
  rw [h] at h1 h2
  exact congrArg Prod.fst (h1.symm.trans h2)

def rootOf {α : Type*} : RTree α → α
  | RTree.node c _ => c

noncomputable def treeEdges {α : Type*} (t : RTree α) : List (α × α) :=
  RTree.rec (motive_1 := fun _ : RTree α => List (α × α)) (motive_2 := fun _ => List (α × α)) (fun r kids res => kids.map (fun t => (rootOf t,r)) ++ res) ([]) (fun _ _ t r => t++r) t
noncomputable def forestEdges {α : Type*} (F : List (RTree α)) : List (α × α) :=
  RTree.rec_1 (motive_1 := fun _ : RTree α => List (α × α)) (motive_2 := fun _ => List (α × α)) (fun r kids res => kids.map (fun t => (rootOf t,r)) ++ res) ([]) (fun _ _ t r => t++r) F
theorem treeEdgesNode {α : Type*} (r : α) (kids : List (RTree α)) :
    treeEdges (.node r kids)=kids.map (fun t => (rootOf t,r)) ++ forestEdges kids := rfl
theorem forestEdgesNil {α : Type*} : forestEdges ([] : List (RTree α))=[] := rfl
theorem forestEdgesCons {α : Type*} (t : RTree α) (rest : List (RTree α)) :
    forestEdges (t::rest)=treeEdges t ++ forestEdges rest := rfl

noncomputable def labelTree {α : Type*} (idx : ℕ) (t : RTree α) : RTree ℕ × ℕ :=
  RTree.rec (motive_1 := fun _ : RTree α => ℕ → RTree ℕ × ℕ) (motive_2 := fun _ => ℕ → List (RTree ℕ) × ℕ) (fun _ _ res i => (.node i (res (i+1)).1,(res (i+1)).2)) (fun i => ([],i)) (fun _ _ t r i => ((t i).1 :: (r (t i).2).1,(r (t i).2).2)) t idx
noncomputable def labelForest {α : Type*} (idx : ℕ) (F : List (RTree α)) : List (RTree ℕ) × ℕ :=
  RTree.rec_1 (motive_1 := fun _ : RTree α => ℕ → RTree ℕ × ℕ) (motive_2 := fun _ => ℕ → List (RTree ℕ) × ℕ) (fun _ _ res i => (.node i (res (i+1)).1,(res (i+1)).2)) (fun i => ([],i)) (fun _ _ t r i => ((t i).1 :: (r (t i).2).1,(r (t i).2).2)) F idx
theorem labelTreeNode {α : Type*} (idx : ℕ) (r : α) (kids : List (RTree α)) :
    labelTree idx (.node r kids)=(.node idx (labelForest (idx+1) kids).1,(labelForest (idx+1) kids).2) := rfl
theorem labelForestNil {α : Type*} (idx : ℕ) : labelForest idx ([] : List (RTree α))=([],idx) := rfl
theorem labelForestCons {α : Type*} (idx : ℕ) (t : RTree α) (rest : List (RTree α)) :
    labelForest idx (t::rest)=((labelTree idx t).1 :: (labelForest (labelTree idx t).2 rest).1,(labelForest (labelTree idx t).2 rest).2) := rfl

theorem paired_unit {α : Type*} :
    (∀ (t : RTree α) (idx : ℕ),labelTree idx t=labelTree idx (treeMapUnit t)) ∧
    (∀ (F : List (RTree α)) (idx : ℕ),labelForest idx F=labelForest idx (forestMapUnit F)) := by
  apply bothInd
  · intro r kids kid idx
    simp only [labelTreeNode, treeMapUnitNode]
    rw [kid (idx + 1)]
  · intro idx;simp [labelForestNil, labelForestCons,forestPreorderNil, forestPreorderCons,forestMapUnitNil, forestMapUnitCons]
  · intro t rest treeIH restIH idx
    simp only [labelForestNil, labelForestCons, forestMapUnitNil, forestMapUnitCons]
    rw [treeIH idx, restIH _]
theorem labelTree_unit {α : Type*} (idx : ℕ) (t : RTree α) : labelTree idx t=labelTree idx (treeMapUnit t) := paired_unit.1 t idx
theorem labelForest_unit {α : Type*} (idx : ℕ) (F : List (RTree α)) : labelForest idx F=labelForest idx (forestMapUnit F) := paired_unit.2 F idx

theorem paired_snd {α : Type*} :
    (∀ (t : RTree α) (idx : ℕ),(labelTree idx t).2=idx+(treePreorder t).length) ∧
    (∀ (F : List (RTree α)) (idx : ℕ),(labelForest idx F).2=idx+(forestPreorder F).length) := by
  apply bothInd
  · intro r kids kid idx
    simp only [labelTreeNode, treePreorderNode, List.length_cons]
    rw [kid (idx + 1)]; omega
  · intro idx;simp [labelForestNil, labelForestCons,forestPreorderNil, forestPreorderCons,forestMapUnitNil, forestMapUnitCons]
  · intro t rest treeIH restIH idx
    simp only [labelForestNil, labelForestCons, forestPreorderNil, forestPreorderCons, List.length_append]
    rw [restIH, treeIH]; omega
theorem labelTree_snd {α : Type*} (idx : ℕ) (t : RTree α) : (labelTree idx t).2=idx+(treePreorder t).length := paired_snd.1 t idx
theorem labelForest_snd {α : Type*} (idx : ℕ) (F : List (RTree α)) : (labelForest idx F).2=idx+(forestPreorder F).length := paired_snd.2 F idx

theorem paired_preorder_get {α : Type*} :
    (∀ (t : RTree α) (idx : ℕ),treePreorder (labelTree idx t).1=List.range' idx (treePreorder t).length) ∧
    (∀ (F : List (RTree α)) (idx : ℕ),forestPreorder (labelForest idx F).1=List.range' idx (forestPreorder F).length) := by
  apply bothInd
  · intro r kids kid idx
    simp only [labelTreeNode, treePreorderNode, List.length_cons, List.range'_succ]
    congr 1
    exact kid (idx + 1)
  · intro idx;simp [labelForestNil, labelForestCons,forestPreorderNil, forestPreorderCons,forestMapUnitNil, forestMapUnitCons]
  · intro t rest treeIH restIH idx
    simp only [labelForestNil, labelForestCons, forestPreorderNil, forestPreorderCons, List.length_append]
    rw [treeIH, restIH, labelTree_snd]
    simp
theorem labelTree_preorder_get {α : Type*} (idx : ℕ) (t : RTree α) : treePreorder (labelTree idx t).1=List.range' idx (treePreorder t).length := paired_preorder_get.1 t idx
theorem labelForest_preorder_get {α : Type*} (idx : ℕ) (F : List (RTree α)) : forestPreorder (labelForest idx F).1=List.range' idx (forestPreorder F).length := paired_preorder_get.2 F idx

theorem paired_edges_zip {α : Type*} :
    (∀ (t : RTree α) (idx : ℕ),∀ f : α → ℕ,(∀ i (hi : i < (treePreorder t).length),f ((treePreorder t)[i]'hi)=idx+i) →
      forestEdges [(labelTree idx t).1]=(forestEdges [t]).map (fun p => (f p.1,f p.2))) ∧
    (∀ (F : List (RTree α)) (idx : ℕ),∀ f : α → ℕ,(∀ i (hi : i < (forestPreorder F).length),f ((forestPreorder F)[i]'hi)=idx+i) →
      forestEdges (labelForest idx F).1=(forestEdges F).map (fun p => (f p.1,f p.2))) := by
  apply bothInd
  · intro r kids kid idx f hf
    simp only [forestEdgesNil, forestEdgesCons, List.append_nil, labelTreeNode, treeEdgesNode, List.map_append, List.map_map]
    congr 1
    · have hfr : f r = idx := by
        have h0 := hf 0 (by simp [treePreorderNode])
        simpa [treePreorderNode] using h0
      have hkids_root : ∀ (ks : List (RTree α)) (kidx : ℕ),
          (∀ i (hi : i < (forestPreorder ks).length), f ((forestPreorder ks)[i]'hi) = kidx + i) →
          (labelForest kidx ks).1.map (fun t => (rootOf t, idx)) =
          ks.map (fun t => (f (rootOf t), f r)) := by
        intro ks
        induction ks with
        | nil => intro _ _; rfl
        | cons k rest ih =>
          intro kidx hks
          simp only [labelForestNil, labelForestCons, List.map_cons]
          congr 1
          · cases k with
            | node c ckids =>
              have hc : f c = kidx := by
                have h0 := hks 0 (by simp [forestPreorderNil, forestPreorderCons, treePreorderNode])
                simpa [forestPreorderNil, forestPreorderCons, treePreorderNode] using h0
              simp [labelTreeNode, rootOf, hc, hfr]
          · apply ih (labelTree kidx k).2
            intro i hi
            rw [labelTree_snd]
            have hlen : (treePreorder k).length + i < (forestPreorder (k :: rest)).length := by
              simp [forestPreorderNil, forestPreorderCons]; omega
            have hget := hks ((treePreorder k).length + i) hlen
            have hge : (forestPreorder (k :: rest))[(treePreorder k).length + i]'hlen =
                (forestPreorder rest)[i]'hi := by
              simp only [forestPreorderNil, forestPreorderCons, List.getElem_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left]
            rw [hge] at hget
            omega
      have hfun : ((fun p : α × α => (f p.1, f p.2)) ∘ fun t : RTree α => (rootOf t, r)) =
          (fun t : RTree α => (f (rootOf t), f r)) := rfl
      rw [hfun]
      apply hkids_root kids (idx + 1)
      intro i hi
      have hlen : i + 1 < (treePreorder (RTree.node r kids)).length := by simp [treePreorderNode]; omega
      have hget := hf (i + 1) hlen
      have hge : (treePreorder (RTree.node r kids))[i + 1]'hlen = (forestPreorder kids)[i]'hi := rfl
      rw [hge] at hget
      omega
    · exact kid (idx + 1) f (fun i hi => by
        have hlen : i + 1 < (treePreorder (RTree.node r kids)).length := by simp [treePreorderNode]; omega
        have hget := hf (i + 1) hlen
        have hge : (treePreorder (RTree.node r kids))[i + 1]'hlen = (forestPreorder kids)[i]'hi := rfl
        rw [hge] at hget; omega)
  · intro idx f hf;rfl
  · intro t rest treeIH restIH idx f hf
    simp only [labelForestNil, labelForestCons, forestEdgesNil, forestEdgesCons, List.map_append]
    have h1 := treeIH idx f (fun i hi => by
      have hlen : i < (forestPreorder (t :: rest)).length := by simp [forestPreorderNil, forestPreorderCons]; omega
      have hget := hf i hlen
      have hge : (forestPreorder (t :: rest))[i]'hlen = (treePreorder t)[i]'hi := by
        simp only [forestPreorderNil, forestPreorderCons, List.getElem_append_left hi]
      rwa [hge] at hget)
    simp only [forestEdgesNil, forestEdgesCons, List.append_nil] at h1
    rw [h1]
    congr 1
    apply restIH (labelTree idx t).2 f
    intro i hi
    rw [labelTree_snd]
    have hlen : (treePreorder t).length + i < (forestPreorder (t :: rest)).length := by
      simp [forestPreorderNil, forestPreorderCons]; omega
    have hget := hf ((treePreorder t).length + i) hlen
    have hge : (forestPreorder (t :: rest))[(treePreorder t).length + i]'hlen =
        (forestPreorder rest)[i]'hi := by
      simp only [forestPreorderNil, forestPreorderCons, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    rw [hge] at hget
    omega
theorem labelTree_edges_zip {α : Type*} (idx : ℕ) (t : RTree α) : ∀ f : α → ℕ,(∀ i (hi : i < (treePreorder t).length),f ((treePreorder t)[i]'hi)=idx+i) →
      forestEdges [(labelTree idx t).1]=(forestEdges [t]).map (fun p => (f p.1,f p.2)) := paired_edges_zip.1 t idx
theorem labelForest_edges_zip {α : Type*} (idx : ℕ) (F : List (RTree α)) : ∀ f : α → ℕ,(∀ i (hi : i < (forestPreorder F).length),f ((forestPreorder F)[i]'hi)=idx+i) →
      forestEdges (labelForest idx F).1=(forestEdges F).map (fun p => (f p.1,f p.2)) := paired_edges_zip.2 F idx

def buildTree {N : ℕ} (par : Fin N → Option (Fin N)) (hpar : ∀ i j, par i = some j → i < j)
    (r : Fin N) : RTree (Fin N) :=
  let kids := ((List.finRange N).filter (fun c => decide (par c = some r))).attach.map
    (fun ⟨c, hc⟩ =>
      have hlt : c.val < r.val := by
        have h1 : par c = some r := of_decide_eq_true (List.mem_filter.mp hc).2
        exact hpar c r h1
      buildTree par hpar c)
  RTree.node r kids
termination_by r.val

def buildForest {N : ℕ} (par : Fin N → Option (Fin N)) (hpar : ∀ i j, par i = some j → i < j) :
    List (RTree (Fin N)) :=
  ((List.finRange N).filter (fun r => (par r).isNone)).map (buildTree par hpar)

lemma mem_buildTree_preorder {N : ℕ} (par : Fin N → Option (Fin N))
    (hpar : ∀ i j, par i = some j → i < j) :
    ∀ (r x : Fin N), x ∈ treePreorder (buildTree par hpar r) ↔
      Relation.ReflTransGen (fun a b => par a = some b) x r := by
  suffices ∀ (n : ℕ) (r : Fin N), r.val = n →
      ∀ (x : Fin N), x ∈ treePreorder (buildTree par hpar r) ↔
        Relation.ReflTransGen (fun a b => par a = some b) x r from
    fun r => this r.val r rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr x
    rw [buildTree]
    simp only [treePreorderNode, List.mem_cons]
    have hmem_fl : ∀ (L : List (RTree (Fin N))), x ∈ forestPreorder L ↔ ∃ t ∈ L, x ∈ treePreorder t := by
      intro L
      induction L with
      | nil => simp [forestPreorderNil, forestPreorderCons]
      | cons t rest ihL => simp [forestPreorderNil, forestPreorderCons, ihL]
    rw [hmem_fl]
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists, List.mem_filter,
      List.mem_finRange, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨_, ⟨c, hc, rfl⟩, hx⟩)
      · exact Relation.ReflTransGen.refl
      · have hlt : c.val < n := hr ▸ hpar c r hc
        exact Relation.ReflTransGen.tail ((ih c.val hlt c rfl x).mp hx) hc
    · intro hrt
      cases hrt with
      | refl => exact Or.inl rfl
      | @tail d _ hxd hdr =>
        right
        have hlt : d.val < n := hr ▸ hpar d r hdr
        exact ⟨buildTree par hpar d, ⟨d, hdr, rfl⟩, (ih d.val hlt d rfl x).mpr hxd⟩

lemma par_rt_le {N : ℕ} (par : Fin N → Option (Fin N))
    (hpar : ∀ i j, par i = some j → i < j) {a b : Fin N}
    (h : Relation.ReflTransGen (fun u v => par u = some v) a b) : a ≤ b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih => exact ih.trans (le_of_lt (hpar _ _ hstep))

lemma par_rt_comparable {N : ℕ} (par : Fin N → Option (Fin N)) {x a b : Fin N}
    (ha : Relation.ReflTransGen (fun u v => par u = some v) x a)
    (hb : Relation.ReflTransGen (fun u v => par u = some v) x b) :
    Relation.ReflTransGen (fun u v => par u = some v) a b ∨
    Relation.ReflTransGen (fun u v => par u = some v) b a := by
  induction ha using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl hb
  | head hstep hrest ih =>
    cases hb using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inr (Relation.ReflTransGen.head hstep hrest)
    | head hstep2 hrest2 =>
      rw [hstep] at hstep2; cases hstep2
      exact ih hrest2

lemma par_exists_root {N : ℕ} (par : Fin N → Option (Fin N))
    (hpar : ∀ i j, par i = some j → i < j) (x : Fin N) :
    ∃ r : Fin N, par r = none ∧ Relation.ReflTransGen (fun u v => par u = some v) x r := by
  suffices ∀ d (x : Fin N), N - 1 - x.val ≤ d →
      ∃ r : Fin N, par r = none ∧ Relation.ReflTransGen (fun u v => par u = some v) x r from
    this (N - 1 - x.val) x (le_refl _)
  intro d
  induction d with
  | zero =>
    intro x hx
    cases hp : par x with
    | none => exact ⟨x, hp, Relation.ReflTransGen.refl⟩
    | some y =>
      have hlt := hpar x y hp
      have hy := y.isLt
      omega
  | succ d ih =>
    intro x hx
    cases hp : par x with
    | none => exact ⟨x, hp, Relation.ReflTransGen.refl⟩
    | some y =>
      have hlt := hpar x y hp
      have hy := y.isLt
      obtain ⟨r, hr, hrt⟩ := ih y (by omega)
      exact ⟨r, hr, Relation.ReflTransGen.head hp hrt⟩

lemma forestPreorder_nodup_of_disj {α : Type*} : ∀ (L : List (RTree α)),
    (∀ t ∈ L, (treePreorder t).Nodup) →
    L.Pairwise (fun t1 t2 => ∀ x, x ∈ treePreorder t1 → x ∉ treePreorder t2) →
    (forestPreorder L).Nodup
  | [], _, _ => List.nodup_nil
  | t :: rest, hnd, hpw => by
      simp only [forestPreorderNil, forestPreorderCons]
      rw [List.pairwise_cons] at hpw
      rw [List.nodup_append]
      refine ⟨hnd t (List.mem_cons_self ..),
        forestPreorder_nodup_of_disj rest (fun s hs => hnd s (List.mem_cons_of_mem t hs)) hpw.2, ?_⟩
      intro x hxt y hyrest hxy
      subst hxy
      have hmem_fl : ∀ (M : List (RTree α)), x ∈ forestPreorder M → ∃ s ∈ M, x ∈ treePreorder s := by
        intro M; induction M with
        | nil => intro h; cases h
        | cons s ms ihM =>
          simp only [forestPreorderNil, forestPreorderCons, List.mem_append]
          rintro (h1 | h2)
          · exact ⟨s, List.mem_cons_self .., h1⟩
          · obtain ⟨s', hs', hxs'⟩ := ihM h2; exact ⟨s', List.mem_cons_of_mem s hs', hxs'⟩
      obtain ⟨s, hs, hxs⟩ := hmem_fl rest hyrest
      exact hpw.1 s hs x hxt hxs

lemma buildTree_nodup {N : ℕ} (par : Fin N → Option (Fin N))
    (hpar : ∀ i j, par i = some j → i < j) :
    ∀ r : Fin N, (treePreorder (buildTree par hpar r)).Nodup := by
  suffices ∀ (n : ℕ) (r : Fin N), r.val = n → (treePreorder (buildTree par hpar r)).Nodup from
    fun r => this r.val r rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr
    rw [buildTree]
    simp only [treePreorderNode, List.nodup_cons]
    have hmem_fl : ∀ (L : List (RTree (Fin N))) (x : Fin N),
        x ∈ forestPreorder L ↔ ∃ t ∈ L, x ∈ treePreorder t := by
      intro L x; induction L with | nil => simp [forestPreorderNil, forestPreorderCons] | cons t rest ihL => simp [forestPreorderNil, forestPreorderCons, ihL]
    have hnotr : r ∉ forestPreorder (((List.finRange N).filter (fun c => decide (par c = some r))).attach.map
        (fun ⟨c, hc⟩ => buildTree par hpar c)) := by
      rw [hmem_fl]
      rintro ⟨_, hmem, hr'⟩
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists, List.mem_filter,
        List.mem_finRange, decide_eq_true_eq] at hmem
      obtain ⟨c, hc, rfl⟩ := hmem
      have hlt : c < r := hpar c r hc
      have hle := par_rt_le par hpar ((mem_buildTree_preorder par hpar c r).mp hr')
      omega
    refine ⟨hnotr, forestPreorder_nodup_of_disj _ ?_ ?_⟩
    · intro t ht
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists, List.mem_filter,
        List.mem_finRange, decide_eq_true_eq] at ht
      obtain ⟨c, hc, rfl⟩ := ht
      exact ih c.val (hr ▸ hpar c r hc) c rfl
    · have hnd_f : ((List.finRange N).filter (fun c => decide (par c = some r))).Nodup :=
        (List.nodup_finRange N).filter _
      have hpw_att : ((List.finRange N).filter (fun c => decide (par c = some r))).attach.Pairwise
          (fun a b => a.1 ≠ b.1) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have h1 := (List.pairwise_iff_getElem.mp hnd_f) i j (by simpa using hi) (by simpa using hj) hij
        simpa using h1
      rw [List.pairwise_map]
      refine hpw_att.imp ?_
      rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ hne x hx1 hx2
      have hpc1 : par c1 = some r := of_decide_eq_true (List.mem_filter.mp hc1).2
      have hpc2 : par c2 = some r := of_decide_eq_true (List.mem_filter.mp hc2).2
      have hr1 := (mem_buildTree_preorder par hpar c1 x).mp hx1
      have hr2 := (mem_buildTree_preorder par hpar c2 x).mp hx2
      rcases par_rt_comparable par hr1 hr2 with h12 | h21
      · cases h12 using Relation.ReflTransGen.head_induction_on with
        | refl => exact hne rfl
        | head hstep hrest =>
          rw [hpc1] at hstep; cases hstep
          have hlt := hpar c2 r hpc2
          have hle := par_rt_le par hpar hrest
          omega
      · cases h21 using Relation.ReflTransGen.head_induction_on with
        | refl => exact hne rfl
        | head hstep hrest =>
          rw [hpc2] at hstep; cases hstep
          have hlt := hpar c1 r hpc1
          have hle := par_rt_le par hpar hrest
          omega

lemma buildForest_preorder_spec {N : ℕ} (par : Fin N → Option (Fin N))
    (hpar : ∀ i j, par i = some j → i < j) :
    (forestPreorder (buildForest par hpar)).Nodup ∧
    (∀ x : Fin N, x ∈ forestPreorder (buildForest par hpar)) ∧
    (forestPreorder (buildForest par hpar)).length = N := by
  have hmem_fl : ∀ (L : List (RTree (Fin N))) (x : Fin N),
      x ∈ forestPreorder L ↔ ∃ t ∈ L, x ∈ treePreorder t := by
    intro L x; induction L with | nil => simp [forestPreorderNil, forestPreorderCons] | cons t rest ihL => simp [forestPreorderNil, forestPreorderCons, ihL]
  have hnd : (forestPreorder (buildForest par hpar)).Nodup := by
    apply forestPreorder_nodup_of_disj
    · intro t ht
      simp only [buildForest, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at ht
      obtain ⟨r, _, rfl⟩ := ht
      exact buildTree_nodup par hpar r
    · have hnd_r : ((List.finRange N).filter (fun r => (par r).isNone)).Nodup :=
        (List.nodup_finRange N).filter _
      have hpw_r : ((List.finRange N).filter (fun r => (par r).isNone)).Pairwise
          (fun r1 r2 => r1 ≠ r2 ∧ par r1 = none ∧ par r2 = none) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        refine ⟨(List.pairwise_iff_getElem.mp hnd_r) i j hi hj hij, ?_, ?_⟩
        · have hm := List.getElem_mem hi
          exact Option.isNone_iff_eq_none.mp (List.mem_filter.mp hm).2
        · have hm := List.getElem_mem hj
          exact Option.isNone_iff_eq_none.mp (List.mem_filter.mp hm).2
      rw [buildForest, List.pairwise_map]
      refine hpw_r.imp ?_
      intro r1 r2 ⟨hne, hr1, hr2⟩ x hx1 hx2
      have h1 := (mem_buildTree_preorder par hpar r1 x).mp hx1
      have h2 := (mem_buildTree_preorder par hpar r2 x).mp hx2
      rcases par_rt_comparable par h1 h2 with h12 | h21
      · cases h12 using Relation.ReflTransGen.head_induction_on with
        | refl => exact hne rfl
        | head hstep _ => rw [hr1] at hstep; cases hstep
      · cases h21 using Relation.ReflTransGen.head_induction_on with
        | refl => exact hne rfl
        | head hstep _ => rw [hr2] at hstep; cases hstep
  have hmem : ∀ x : Fin N, x ∈ forestPreorder (buildForest par hpar) := by
    intro x
    obtain ⟨r, hr, hrt⟩ := par_exists_root par hpar x
    rw [hmem_fl]
    refine ⟨buildTree par hpar r, ?_, (mem_buildTree_preorder par hpar r x).mpr hrt⟩
    simp only [buildForest, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    exact ⟨r, Option.isNone_iff_eq_none.mpr hr, rfl⟩
  have hlen : (forestPreorder (buildForest par hpar)).length = N := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hts : (forestPreorder (buildForest par hpar)).toFinset = Finset.univ := by
      ext x; simp [hmem x]
    rw [hts, Finset.card_univ, Fintype.card_fin]
  exact ⟨hnd, hmem, hlen⟩

lemma mem_buildTree_edges {N : ℕ} (par : Fin N → Option (Fin N))
    (hpar : ∀ i j, par i = some j → i < j) :
    ∀ (r c p : Fin N), (c, p) ∈ treeEdges (buildTree par hpar r) ↔
      par c = some p ∧ Relation.ReflTransGen (fun a b => par a = some b) p r := by
  suffices ∀ (n : ℕ) (r : Fin N), r.val = n →
      ∀ (c p : Fin N), (c, p) ∈ treeEdges (buildTree par hpar r) ↔
        par c = some p ∧ Relation.ReflTransGen (fun a b => par a = some b) p r from
    fun r => this r.val r rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr c p
    rw [buildTree]
    simp only [treeEdgesNode, List.mem_append, List.mem_map, List.mem_attach, true_and, Subtype.exists,
      List.mem_filter, List.mem_finRange, decide_eq_true_eq]
    have hmem_fe : ∀ (L : List (RTree (Fin N))), (c, p) ∈ forestEdges L ↔ ∃ t ∈ L, (c, p) ∈ treeEdges t := by
      intro L; induction L with | nil => simp [forestEdgesNil, forestEdgesCons] | cons t rest ihL => simp [forestEdgesNil, forestEdgesCons, ihL]
    rw [hmem_fe]
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists, List.mem_filter,
      List.mem_finRange, decide_eq_true_eq]
    constructor
    · rintro (⟨_, ⟨c', hc', rfl⟩, heq⟩ | ⟨_, ⟨d, hd, rfl⟩, hce⟩)
      · rw [buildTree] at heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨hc', Relation.ReflTransGen.refl⟩
      · obtain ⟨hcp, hpd⟩ := (ih d.val (hr ▸ hpar d r hd) d rfl c p).mp hce
        exact ⟨hcp, Relation.ReflTransGen.tail hpd hd⟩
    · rintro ⟨hcp, hpr⟩
      cases hpr with
      | refl =>
        left
        refine ⟨buildTree par hpar c, ⟨c, hcp, rfl⟩, ?_⟩
        rw [buildTree]; rfl
      | @tail d _ hpd hde =>
        right
        exact ⟨buildTree par hpar d, ⟨d, hde, rfl⟩, (ih d.val (hr ▸ hpar d r hde) d rfl c p).mpr ⟨hcp, hpd⟩⟩

lemma mem_buildForest_edges {N : ℕ} (par : Fin N → Option (Fin N))
    (hpar : ∀ i j, par i = some j → i < j) (c p : Fin N) :
    (c, p) ∈ forestEdges (buildForest par hpar) ↔ par c = some p := by
  have hmem_fe : ∀ (L : List (RTree (Fin N))), (c, p) ∈ forestEdges L ↔ ∃ t ∈ L, (c, p) ∈ treeEdges t := by
    intro L; induction L with | nil => simp [forestEdgesNil, forestEdgesCons] | cons t rest ihL => simp [forestEdgesNil, forestEdgesCons, ihL]
  rw [hmem_fe]
  simp only [buildForest, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_, ⟨r, _, rfl⟩, h⟩
    exact ((mem_buildTree_edges par hpar r c p).mp h).1
  · intro hcp
    obtain ⟨r, hr, hrt⟩ := par_exists_root par hpar p
    exact ⟨buildTree par hpar r, ⟨r, Option.isNone_iff_eq_none.mpr hr, rfl⟩,
      (mem_buildTree_edges par hpar r c p).mpr ⟨hcp, hrt⟩⟩

def encodeDegs {α : Type*} : List (List α) → List Bool
  | [] => []
  | xs :: rest => List.replicate xs.length true ++ false :: encodeDegs rest

lemma encodeDegs_length {α : Type*} : ∀ L : List (List α),
    (encodeDegs L).length = L.length + L.flatten.length
  | [] => rfl
  | xs :: rest => by
      simp only [encodeDegs, List.length_append, List.length_replicate, List.length_cons, List.flatten_cons]
      have ih := encodeDegs_length rest
      omega

def takeBlock {α : Type*} : List Bool → List α → List α × List Bool × List α
  | false :: bs, xs => ([], bs, xs)
  | true :: bs, x :: xs =>
      let r := takeBlock bs xs
      (x :: r.1, r.2.1, r.2.2)
  | _, xs => ([], [], xs)

lemma takeBlock_spec {α : Type*} (xs ys : List α) (bs : List Bool) :
    takeBlock (List.replicate xs.length true ++ false :: bs) (xs ++ ys) = (xs, bs, ys) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append, takeBlock, ih]

def decodeDegs {α : Type*} : ℕ → List Bool → List α → List (List α)
  | 0, _, _ => []
  | n + 1, bs, flat =>
      let r := takeBlock bs flat
      r.1 :: decodeDegs n r.2.1 r.2.2

lemma decodeDegs_encodeDegs {α : Type*} : ∀ L : List (List α),
    decodeDegs L.length (encodeDegs L) L.flatten = L
  | [] => rfl
  | xs :: rest => by
      simp only [List.length_cons, encodeDegs, List.flatten_cons, decodeDegs, takeBlock_spec]
      congr 1
      exact decodeDegs_encodeDegs rest

def findAnc {N w' : ℕ} (par : Fin N → Option (Fin N)) (col : Fin N → Fin (w' + 1)) :
    ℕ → Fin N → Fin (w' + 1) → Option (Fin N)
  | 0, _, _ => none
  | fuel + 1, i, c =>
      match par i with
      | none => none
      | some j => if col j = c then some j else findAnc par col fuel j c

lemma findAnc_conj {N w' : ℕ} (par : Fin N → Option (Fin N)) (col : Fin N → Fin (w' + 1))
    (e : Fin N ≃ Fin N) (fuel : ℕ) (i : Fin N) (c : Fin (w' + 1)) :
    findAnc (fun u => (par (e.symm u)).map e) (fun u => col (e.symm u)) fuel (e i) c =
      (findAnc par col fuel i c).map e := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    dsimp [findAnc]
    rw [e.symm_apply_apply]
    cases hp : par i with
    | none => rfl
    | some j =>
      simp only [Option.map_some, e.symm_apply_apply]
      by_cases hcj : col j = c
      · simp only [hcj, ↓reduceIte, Option.map_some]
      · simp only [hcj, ↓reduceIte]; exact ih j

lemma pow_log_bound (k : ℕ) : k + 1 ≤ 2 ^ (1 + Nat.log 2 (k + 1)) := by
  have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (k + 1)
  rw [Nat.add_comm 1]
  exact le_of_lt h

lemma succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

lemma sq_le_two_pow_succ (k : ℕ) : k ^ 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k ≤ 2
    · interval_cases k <;> decide
    · have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      have h2 : 2 * k ^ 2 ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
      have h3 : 2 * 2 ^ (k + 1) = 2 ^ (k + 2) := by ring
      omega

lemma pow_L_t_bound (t L : ℕ) :
    (L + 1) ^ t ≤ 2 ^ (2 * L + 2 * t * (1 + Nat.log 2 (t + 1))) := by
  by_cases hle : L ≤ (t + 1) ^ 2
  · have h1 : t + 2 ≤ 2 ^ (1 + Nat.log 2 (t + 1)) := by
      have hlt : t + 1 < 2 ^ (1 + Nat.log 2 (t + 1)) := by
        rw [Nat.add_comm 1]; exact Nat.lt_pow_succ_log_self (by omega) (t + 1)
      omega
    set b := 2 ^ (1 + Nat.log 2 (t + 1))
    have hL1 : L + 1 ≤ b ^ 2 := by nlinarith
    have hpow : (L + 1) ^ t ≤ (b ^ 2) ^ t := Nat.pow_le_pow_left hL1 t
    have hpow2 : (b ^ 2) ^ t = 2 ^ (2 * t * (1 + Nat.log 2 (t + 1))) := by
      dsimp [b]; rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
    exact hpow.trans (hpow2 ▸ Nat.pow_le_pow_right (by omega) (by omega))
  · push Not at hle
    by_cases ht0 : t = 0
    · subst ht0; simpa using Nat.one_le_pow (2 * L) 2 (by omega)
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      have hL5 : 5 ≤ L := by nlinarith
      set k := Nat.log 2 (L + 1)
      have h2k : 2 ^ k ≤ L + 1 := Nat.pow_log_le_self 2 (by omega)
      have hksq : (k + 1) ^ 2 ≤ 2 ^ (k + 2) := sq_le_two_pow_succ (k + 1)
      have h4 : (k + 1) ^ 2 ≤ 4 * (L + 1) := by
        have : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add]; ring
        omega
      have htL : t ^ 2 * (L + 1) ≤ L ^ 2 := by
        have ht2 : t ^ 2 + 3 ≤ (t + 1) ^ 2 := by nlinarith
        have htl : t ^ 2 ≤ L - 3 := by omega
        have hmul : t ^ 2 * (L + 1) ≤ (L - 3) * (L + 1) := Nat.mul_le_mul_right (L + 1) htl
        have hq : (L - 3) * (L + 1) ≤ L ^ 2 := by
          have hLL' : L = (L - 3) + 3 := by omega
          nlinarith
        exact hmul.trans hq
      have htk_sq : (t * (k + 1)) ^ 2 ≤ (2 * L) ^ 2 := by
        calc (t * (k + 1)) ^ 2 = t ^ 2 * (k + 1) ^ 2 := by ring
          _ ≤ t ^ 2 * (4 * (L + 1)) := Nat.mul_le_mul_left _ h4
          _ = 4 * (t ^ 2 * (L + 1)) := by ring
          _ ≤ 4 * L ^ 2 := Nat.mul_le_mul_left 4 htL
          _ = (2 * L) ^ 2 := by ring
      have htk : t * (1 + k) ≤ 2 * L := by nlinarith
      have hpow : (L + 1) ^ t ≤ (2 ^ (1 + k)) ^ t := Nat.pow_le_pow_left (pow_log_bound L) t
      rw [← Nat.pow_mul, Nat.mul_comm (1 + k) t] at hpow
      exact hpow.trans (Nat.pow_le_pow_right (by omega) (by omega))

abbrev CodePayload (t L : ℕ) (N w' M : Fin (L + 1)) :=
  { _x : (Fin (2 * N.val) → Bool) ×
    (Fin N.val → Fin (w'.val + 1)) ×
    (Fin (N.val + M.val) → Bool) ×
    (Fin M.val → Fin (w'.val + 1)) ×
    (Fin t → Fin (N.val + 1)) //
    (1 + N.val + M.val) * (1 + Nat.log 2 (w'.val + 1)) ≤ L }

abbrev Code (t L : ℕ) :=
  Option ((N : Fin (L + 1)) × (w' : Fin (L + 1)) × (M : Fin (L + 1)) × CodePayload t L N w' M)

lemma card_Code_le (t L : ℕ) :
    Fintype.card (Code t L) ≤ 2 ^ (12 * (1 + L + t * (1 + Nat.log 2 (t + 1)))) := by
  classical
  set E := 1 + L + t * (1 + Nat.log 2 (t + 1))
  have hpayload : ∀ (N w' M : Fin (L + 1)),
      Fintype.card (CodePayload t L N w' M) ≤ 2 ^ (7 * L + 2 * t * (1 + Nat.log 2 (t + 1))) := by
    intro N w' M
    by_cases hle : (1 + N.val + M.val) * (1 + Nat.log 2 (w'.val + 1)) ≤ L
    · have hNL : N.val ≤ L := by have := N.isLt; omega
      have hML : M.val ≤ L := by have := M.isLt; omega
      set B := 1 + Nat.log 2 (w'.val + 1)
      have h1 : 2 ^ (2 * N.val) ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : (w'.val + 1) ^ N.val ≤ 2 ^ (N.val * B) := by
        calc (w'.val + 1) ^ N.val ≤ (2 ^ B) ^ N.val := Nat.pow_le_pow_left (pow_log_bound w'.val) N.val
          _ = 2 ^ (N.val * B) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have h3 : 2 ^ (N.val + M.val) ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : (w'.val + 1) ^ M.val ≤ 2 ^ (M.val * B) := by
        calc (w'.val + 1) ^ M.val ≤ (2 ^ B) ^ M.val := Nat.pow_le_pow_left (pow_log_bound w'.val) M.val
          _ = 2 ^ (M.val * B) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have h5 : (N.val + 1) ^ t ≤ 2 ^ (2 * L + 2 * t * (1 + Nat.log 2 (t + 1))) :=
        (Nat.pow_le_pow_left (by omega : N.val + 1 ≤ L + 1) t).trans (pow_L_t_bound t L)
      have hNM_B : N.val * B + M.val * B ≤ L := by
        have : (N.val + M.val) * B ≤ (1 + N.val + M.val) * B := Nat.mul_le_mul_right B (by omega)
        rw [Nat.add_mul] at this
        exact this.trans hle
      have hprod : 2 ^ (2 * N.val) * (w'.val + 1) ^ N.val * 2 ^ (N.val + M.val) *
          (w'.val + 1) ^ M.val * (N.val + 1) ^ t ≤
          2 ^ (2 * L) * 2 ^ (N.val * B) * 2 ^ (2 * L) * 2 ^ (M.val * B) *
          2 ^ (2 * L + 2 * t * (1 + Nat.log 2 (t + 1))) := by
        gcongr
      have hcomb : 2 ^ (2 * L) * 2 ^ (N.val * B) * 2 ^ (2 * L) * 2 ^ (M.val * B) *
          2 ^ (2 * L + 2 * t * (1 + Nat.log 2 (t + 1))) =
          2 ^ (6 * L + (N.val * B + M.val * B) + 2 * t * (1 + Nat.log 2 (t + 1))) := by
        repeat rw [← Nat.pow_add]
        congr 1; ring
      have hc : Fintype.card (CodePayload t L N w' M) =
          2 ^ (2 * N.val) * (w'.val + 1) ^ N.val * 2 ^ (N.val + M.val) *
            (w'.val + 1) ^ M.val * (N.val + 1) ^ t := by
        rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => hle))]
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        ring
      rw [hc]
      exact hprod.trans (hcomb ▸ Nat.pow_le_pow_right (by omega) (by omega))
    · have hempty : IsEmpty (CodePayload t L N w' M) := ⟨fun x => hle x.2⟩
      rw [Fintype.card_eq_zero]
      exact Nat.zero_le _
  rw [Fintype.card_option]
  simp only [Fintype.card_sigma]
  have hsum : (∑ N : Fin (L + 1), ∑ w' : Fin (L + 1), ∑ M : Fin (L + 1),
      Fintype.card (CodePayload t L N w' M)) ≤
      (L + 1) * ((L + 1) * ((L + 1) * 2 ^ (7 * L + 2 * t * (1 + Nat.log 2 (t + 1))))) := by
    calc ∑ N : Fin (L + 1), ∑ w' : Fin (L + 1), ∑ M : Fin (L + 1), Fintype.card (CodePayload t L N w' M)
        ≤ ∑ _N : Fin (L + 1), ∑ _w' : Fin (L + 1), ∑ _M : Fin (L + 1),
            2 ^ (7 * L + 2 * t * (1 + Nat.log 2 (t + 1))) := by
          apply Finset.sum_le_sum; intro N _
          apply Finset.sum_le_sum; intro w' _
          apply Finset.sum_le_sum; intro M _
          exact hpayload N w' M
      _ = _ := by simp [Finset.sum_const, smul_eq_mul]
  have hL3 : (L + 1) * ((L + 1) * (L + 1)) ≤ 2 ^ (3 * L) := by
    have h1 := succ_le_two_pow L
    calc (L + 1) * ((L + 1) * (L + 1)) ≤ 2 ^ L * (2 ^ L * 2 ^ L) := by gcongr
      _ = 2 ^ (3 * L) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
  have hbound : (L + 1) * ((L + 1) * ((L + 1) * 2 ^ (7 * L + 2 * t * (1 + Nat.log 2 (t + 1))))) ≤
      2 ^ (10 * L + 2 * t * (1 + Nat.log 2 (t + 1))) := by
    have hrew : (L + 1) * ((L + 1) * ((L + 1) * 2 ^ (7 * L + 2 * t * (1 + Nat.log 2 (t + 1))))) =
        ((L + 1) * ((L + 1) * (L + 1))) * 2 ^ (7 * L + 2 * t * (1 + Nat.log 2 (t + 1))) := by ring
    rw [hrew]
    calc ((L + 1) * ((L + 1) * (L + 1))) * 2 ^ (7 * L + 2 * t * (1 + Nat.log 2 (t + 1)))
        ≤ 2 ^ (3 * L) * 2 ^ (7 * L + 2 * t * (1 + Nat.log 2 (t + 1))) := Nat.mul_le_mul_right _ hL3
      _ = 2 ^ (10 * L + 2 * t * (1 + Nat.log 2 (t + 1))) := by rw [← Nat.pow_add]; congr 1; ring
  have hfinal : 2 ^ (10 * L + 2 * t * (1 + Nat.log 2 (t + 1))) + 1 ≤
      2 ^ (12 * E) := by
    have h1 : 1 ≤ 2 ^ (10 * L + 2 * t * (1 + Nat.log 2 (t + 1))) := Nat.one_le_pow _ 2 (by omega)
    have h2 : 2 ^ (10 * L + 2 * t * (1 + Nat.log 2 (t + 1))) + 1 ≤
        2 ^ (10 * L + 2 * t * (1 + Nat.log 2 (t + 1)) + 1) := by rw [Nat.pow_succ]; omega
    exact h2.trans (Nat.pow_le_pow_right (by omega) (by dsimp [E]; rw [Nat.mul_assoc 2 t]; omega))
  omega

noncomputable def decodeCode (t L : ℕ) : Code t L → Finset (W t)
  | none => ∅
  | some ⟨N, _w', _M, ⟨⟨shapeFn, colFn, degBits, flatCols, pinFn⟩, _⟩⟩ =>
      let Funit := (parseForest (2 * N.val) (List.ofFn shapeFn)).1
      let edges := forestEdges (labelForest 0 Funit).1
      let par' : Fin N.val → Option (Fin N.val) := fun u =>
        (List.finRange N.val).find? (fun v => decide ((u.val, v.val) ∈ edges))
      let cLists := decodeDegs N.val (List.ofFn degBits) (List.ofFn flatCols)
      let dirAdj : Fin N.val → Fin N.val → Prop := fun u v =>
        ∃ c ∈ cLists.getD u.val [], findAnc par' colFn N.val u c = some v
      let adj' : Fin N.val → Fin N.val → Prop := fun u v => u ≠ v ∧ (dirAdj u v ∨ dirAdj v u)
      let Fcode : W t → ℕ := fun x =>
        (@Finset.filter (Fin N.val → ZMod 3)
          (fun c : Fin N.val → ZMod 3 =>
            (∀ i : Fin t, ∀ (hi : (pinFn i).val < N.val), c ⟨(pinFn i).val, hi⟩ = x i) ∧
            (∀ u v : Fin N.val, adj' u v → c u ≠ c v))
          (Classical.decPred _) Finset.univ).card
      @Finset.filter (W t)
        (fun x : W t => 3 * (Finset.univ.sup Fcode) < 4 * Fcode x)
        (Classical.decPred _) Finset.univ

lemma greedy_col_exists {N w' : ℕ} (U : Fin N → Finset (Fin N))
    (hU_gt : ∀ i j, j ∈ U i → i < j)
    (hU_card : ∀ i, (U i).card ≤ w') :
    ∃ col : Fin N → Fin (w' + 1), ∀ i j, j ∈ U i → col i ≠ col j := by
  classical
  suffices ∀ d : ℕ, ∃ col : Fin N → Fin (w' + 1),
      ∀ i : Fin N, N - 1 - i.val < d → ∀ j ∈ U i, col i ≠ col j by
    obtain ⟨col, hcol⟩ := this N
    exact ⟨col, fun i j hj => hcol i (by have := i.isLt; omega) j hj⟩
  intro d
  induction d with
  | zero => exact ⟨fun _ => 0, fun _ h => by omega⟩
  | succ d ih =>
    obtain ⟨col0, hcol0⟩ := ih
    by_cases hvalid : d < N
    · let i0 : Fin N := ⟨N - 1 - d, by omega⟩
      have hsub : ((U i0).image col0).card < (Finset.univ : Finset (Fin (w' + 1))).card := by
        calc ((U i0).image col0).card ≤ (U i0).card := Finset.card_image_le
          _ ≤ w' := hU_card i0
          _ < w' + 1 := Nat.lt_succ_self w'
          _ = (Finset.univ : Finset (Fin (w' + 1))).card := by rw [Finset.card_univ, Fintype.card_fin]
      have hex : ∃ c : Fin (w' + 1), c ∉ (U i0).image col0 := by
        by_contra hall
        push Not at hall
        have heq : (U i0).image col0 = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [heq] at hsub
        exact lt_irrefl _ hsub
      obtain ⟨c0, hc0⟩ := hex
      refine ⟨Function.update col0 i0 c0, ?_⟩
      intro i hi j hj
      have hij : i < j := hU_gt i j hj
      have hjne : j ≠ i0 := by
        intro h
        rw [h] at hij
        have h1 : i.val < N - 1 - d := hij
        have := i.isLt
        omega
      by_cases hii0 : i = i0
      · subst hii0
        rw [Function.update_self, Function.update_of_ne hjne]
        intro heq
        exact hc0 (Finset.mem_image.mpr ⟨j, hj, heq.symm⟩)
      · have hilt : N - 1 - i.val < d := by
          have : i.val ≠ N - 1 - d := fun h => hii0 (Fin.ext h)
          have := i.isLt; omega
        rw [Function.update_of_ne hii0, Function.update_of_ne hjne]
        exact hcol0 i hilt j hj
    · exact ⟨col0, fun i hi => hcol0 i (by have := i.isLt; omega)⟩

lemma findAnc_spec {N w' : ℕ} (U : Fin N → Finset (Fin N))
    (hU_gt : ∀ i j, j ∈ U i → i < j)
    (hU_chord : ∀ i j k, j ∈ U i → k ∈ U i → j < k → k ∈ U j)
    (col : Fin N → Fin (w' + 1)) (hcol : ∀ i j, j ∈ U i → col i ≠ col j) :
    let par : Fin N → Option (Fin N) := fun i =>
      if h : (U i).Nonempty then some ((U i).min' h) else none
    ∀ fuel i k, k ∈ U i → k.val - i.val < fuel →
      findAnc par col fuel i (col k) = some k := by
  intro par fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ fuel ih =>
    intro i k hki hlt
    have hne : (U i).Nonempty := ⟨k, hki⟩
    set j := (U i).min' hne
    have hpar_i : par i = some j := by dsimp [par]; simp only [hne, ↓reduceDIte]; rfl
    have hjU : j ∈ U i := Finset.min'_mem (U i) hne
    have hjk : j ≤ k := Finset.min'_le (U i) k hki
    have hij : i < j := hU_gt i j hjU
    dsimp [findAnc]
    rw [hpar_i]
    by_cases heq : j = k
    · subst heq; simp
    · have hjlt : j < k := lt_of_le_of_ne hjk heq
      have hkj : k ∈ U j := hU_chord i j k hjU hki hjlt
      have hcne : col j ≠ col k := hcol j k hkj
      simp only [hcne, ↓reduceIte]
      exact ih j k hkj (by omega)

lemma decode_exists {t L : ℕ} (P : Finset (W t)) (hP : fitsP t L P) :
    ∃ c : Code t L, decodeCode t L c = P := by
  classical
  by_cases hPne : P.Nonempty
  · obtain ⟨a, m, w, D, G, parent, bag, hpar_lt, hD, hbudget, hbag_w, htop_uniq, hadj_bag, happrox⟩ := hP
    set N := t + a
    set M := edgeCard G
    have hB_pos : 1 ≤ 1 + Nat.log 2 (w + 1) := by omega
    have hNL : N ≤ L := by
      have : 1 + N + M ≤ (1 + N + M) * (1 + Nat.log 2 (w + 1)) := Nat.le_mul_of_pos_right _ hB_pos
      have : 1 + N + M ≤ L := this.trans (by simpa [N, M, add_assoc] using hbudget)
      omega
    have hML : M ≤ L := by
      have : 1 + N + M ≤ (1 + N + M) * (1 + Nat.log 2 (w + 1)) := Nat.le_mul_of_pos_right _ hB_pos
      have : 1 + N + M ≤ L := this.trans (by simpa [N, M, add_assoc] using hbudget)
      omega
    set w' := min w N
    have hw'L : w' ≤ L := le_trans (min_le_right w N) hNL
    have hbag_w' : ∀ j, (bag j).card ≤ w' := by
      intro j
      exact le_min (hbag_w j) (by
        have hle : (bag j).card ≤ Fintype.card (Fin t ⊕ Fin a) := Finset.card_le_univ _
        simpa [N, Fintype.card_sum, Fintype.card_fin] using hle)
    have hbud' : (1 + N + M) * (1 + Nat.log 2 (w' + 1)) ≤ L := by
      have hlog : Nat.log 2 (w' + 1) ≤ Nat.log 2 (w + 1) :=
        Nat.log_mono_right (Nat.add_le_add_right (min_le_left w N) 1)
      have hmul : (1 + N + M) * (1 + Nat.log 2 (w' + 1)) ≤ (1 + N + M) * (1 + Nat.log 2 (w + 1)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hlog 1)
      exact hmul.trans (by simpa [N, M, add_assoc] using hbudget)
    let top : (Fin t ⊕ Fin a) → Fin (m + 1) := fun v => Classical.choose (htop_uniq v)
    have htop_mem : ∀ v, v ∈ bag (top v) := fun v => (Classical.choose_spec (htop_uniq v)).1.1
    have htop_hi : ∀ v, top v = 0 ∨ v ∉ bag (parent (top v)) := fun v => (Classical.choose_spec (htop_uniq v)).1.2
    have htop_eq : ∀ v j, v ∈ bag j → (j = 0 ∨ v ∉ bag (parent j)) → j = top v :=
      fun v j h1 h2 => (Classical.choose_spec (htop_uniq v)).2 j ⟨h1, h2⟩
    let step : Fin (m + 1) → Fin (m + 1) → Prop := fun j k => j ≠ 0 ∧ parent j = k
    have hstep_lt : ∀ j k, step j k → k < j := fun j k ⟨hne, h⟩ => h ▸ hpar_lt j hne
    have hrt_le : ∀ j k, Relation.ReflTransGen step j k → k ≤ j := by
      intro j k h; induction h with | refl => exact le_refl _ | tail _ hs ih => exact (le_of_lt (hstep_lt _ _ hs)).trans ih
    have hrt_comp : ∀ j a1 a2, Relation.ReflTransGen step j a1 → Relation.ReflTransGen step j a2 →
        Relation.ReflTransGen step a1 a2 ∨ Relation.ReflTransGen step a2 a1 := by
      intro j a1 a2 h1 h2
      induction h1 using Relation.ReflTransGen.head_induction_on with
      | refl => exact Or.inl h2
      | head hs hr ih =>
        cases h2 using Relation.ReflTransGen.head_induction_on with
        | refl => exact Or.inr (Relation.ReflTransGen.head hs hr)
        | head hs2 hr2 =>
          have heq : _ = _ := hs.2.symm.trans hs2.2
          subst heq
          exact ih hr2
    have hbag_anc : ∀ v j, v ∈ bag j → Relation.ReflTransGen step j (top v) := by
      intro v
      suffices ∀ (n : ℕ) (j : Fin (m + 1)), j.val = n → v ∈ bag j → Relation.ReflTransGen step j (top v) from
        fun j => this j.val j rfl
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro j hjval hvj
        by_cases hj : j = 0 ∨ v ∉ bag (parent j)
        · rw [htop_eq v j hvj hj]
        · push Not at hj
          have hlt : (parent j).val < n := hjval ▸ hpar_lt j hj.1
          exact Relation.ReflTransGen.head ⟨hj.1, rfl⟩ (ih (parent j).val hlt (parent j) rfl hj.2)
    have hrun_int : ∀ v j k, v ∈ bag j → Relation.ReflTransGen step j k →
        Relation.ReflTransGen step k (top v) → v ∈ bag k := by
      intro v j k hvj hjk hkt
      induction hjk using Relation.ReflTransGen.head_induction_on with
      | refl => exact hvj
      | @head a1 b1 hab hbk ih =>
        apply ih
        by_contra hnb
        have heq : a1 = top v := htop_eq v a1 hvj (Or.inr (hab.2 ▸ hnb))
        have hle1 : k ≤ b1 := hrt_le _ _ hbk
        have hle2 : top v ≤ k := hrt_le _ _ hkt
        have hlt1 : b1 < a1 := hstep_lt _ _ hab
        rw [heq] at hlt1
        omega
    let eBase : (Fin t ⊕ Fin a) ≃ Fin N :=
      Fintype.equivFinOfCardEq (by simp [N, Fintype.card_sum, Fintype.card_fin])
    let key : (Fin t ⊕ Fin a) → ℕ := fun v => (m - (top v).val) * (N + 1) + (eBase v).val
    have hkey_inj : Function.Injective key := by
      intro v1 v2 heq
      dsimp [key] at heq
      have h1 := (eBase v1).isLt; have h2 := (eBase v2).isLt
      have hev : (eBase v1).val = (eBase v2).val := by
        have hq := congrArg (· % (N + 1)) heq
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
        exact hq
      exact eBase.injective (Fin.ext hev)
    let Kset : Finset ℕ := Finset.univ.image key
    have hKcard : Kset.card = N := by
      rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    let oIso : Fin N ≃o Kset := Kset.orderIsoOfFin hKcard
    let eOrd : (Fin t ⊕ Fin a) ≃ Fin N :=
      Equiv.ofBijective (fun v => oIso.symm ⟨key v, Finset.mem_image_of_mem key (Finset.mem_univ v)⟩) (by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨?_, by simp [N, Fintype.card_sum, Fintype.card_fin]⟩
        intro v1 v2 heq
        have h1 := oIso.symm.injective heq
        exact hkey_inj (congrArg Subtype.val h1))
    have heOrd_mono : ∀ i j : Fin N, i < j → (top (eOrd.symm j)).val ≤ (top (eOrd.symm i)).val := by
      intro i j hij
      have hki : key (eOrd.symm i) = (oIso i).val := by
        have h : oIso.symm ⟨key (eOrd.symm i), Finset.mem_image_of_mem key (Finset.mem_univ _)⟩ = i :=
          eOrd.apply_symm_apply i
        have h2 := congrArg (fun x => (oIso x).val) h
        simpa using h2
      have hkj : key (eOrd.symm j) = (oIso j).val := by
        have h : oIso.symm ⟨key (eOrd.symm j), Finset.mem_image_of_mem key (Finset.mem_univ _)⟩ = j :=
          eOrd.apply_symm_apply j
        have h2 := congrArg (fun x => (oIso x).val) h
        simpa using h2
      have hlt : key (eOrd.symm i) < key (eOrd.symm j) := by
        rw [hki, hkj]
        exact oIso.strictMono hij
      dsimp [key] at hlt
      have hi1 := (eBase (eOrd.symm i)).isLt
      have hj1 := (eBase (eOrd.symm j)).isLt
      have hti := (top (eOrd.symm i)).isLt
      have htj := (top (eOrd.symm j)).isLt
      by_contra hgt
      have hle1 : m - (top (eOrd.symm j)).val + 1 ≤ m - (top (eOrd.symm i)).val := by omega
      have hmul : (m - (top (eOrd.symm j)).val + 1) * (N + 1) ≤ (m - (top (eOrd.symm i)).val) * (N + 1) :=
        Nat.mul_le_mul_right (N + 1) hle1
      rw [Nat.add_mul, one_mul] at hmul
      omega
    let U : Fin N → Finset (Fin N) := fun i =>
      Finset.univ.filter (fun j : Fin N => i < j ∧ eOrd.symm j ∈ bag (top (eOrd.symm i)))
    have hU_gt : ∀ i j, j ∈ U i → i < j := fun i j h => (Finset.mem_filter.mp h).2.1
    have hU_card : ∀ i, (U i).card ≤ w' := by
      intro i
      have hsub : U i ⊆ (bag (top (eOrd.symm i))).image eOrd := by
        intro j hj
        have hmem := (Finset.mem_filter.mp hj).2.2
        exact Finset.mem_image.mpr ⟨eOrd.symm j, hmem, eOrd.apply_symm_apply j⟩
      have hnoti : i ∉ U i := by simp [U]
      have hi_img : i ∈ (bag (top (eOrd.symm i))).image eOrd :=
        Finset.mem_image.mpr ⟨eOrd.symm i, htop_mem _, eOrd.apply_symm_apply i⟩
      have hcard_lt : (U i).card < ((bag (top (eOrd.symm i))).image eOrd).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        exact ⟨hsub, fun h => hnoti (h ▸ hi_img)⟩
      have hle : ((bag (top (eOrd.symm i))).image eOrd).card ≤ w' :=
        Finset.card_image_le.trans (hbag_w' _)
      omega
    have hU_edge : ∀ i j : Fin N, i < j → G.Adj (eOrd.symm i) (eOrd.symm j) → j ∈ U i := by
      intro i j hij hadj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, ?_⟩
      obtain ⟨b, hbi, hbj⟩ := hadj_bag (eOrd.symm i) (eOrd.symm j) hadj
      have hri := hbag_anc (eOrd.symm i) b hbi
      have hrj := hbag_anc (eOrd.symm j) b hbj
      have hle := heOrd_mono i j hij
      rcases hrt_comp b (top (eOrd.symm i)) (top (eOrd.symm j)) hri hrj with h1 | h2
      · exact hrun_int (eOrd.symm j) b (top (eOrd.symm i)) hbj hri h1
      · have hle2 := hrt_le _ _ h2
        have heq : top (eOrd.symm i) = top (eOrd.symm j) := Fin.ext (by omega)
        rw [heq]; exact htop_mem _
    have hU_chord : ∀ i j k : Fin N, j ∈ U i → k ∈ U i → j < k → k ∈ U j := by
      intro i j k hjU hkU hjk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, ?_⟩
      have hbj := (Finset.mem_filter.mp hjU).2.2
      have hbk := (Finset.mem_filter.mp hkU).2.2
      have hrj := hbag_anc (eOrd.symm j) (top (eOrd.symm i)) hbj
      have hrk := hbag_anc (eOrd.symm k) (top (eOrd.symm i)) hbk
      have hle := heOrd_mono j k hjk
      rcases hrt_comp (top (eOrd.symm i)) (top (eOrd.symm j)) (top (eOrd.symm k)) hrj hrk with h1 | h2
      · exact hrun_int (eOrd.symm k) (top (eOrd.symm i)) (top (eOrd.symm j)) hbk hrj h1
      · have hle2 := hrt_le _ _ h2
        have heq : top (eOrd.symm j) = top (eOrd.symm k) := Fin.ext (by omega)
        rw [heq]; exact htop_mem _
    obtain ⟨col, hcol⟩ := greedy_col_exists U hU_gt hU_card
    let par : Fin N → Option (Fin N) := fun i =>
      if h : (U i).Nonempty then some ((U i).min' h) else none
    have hpar_gt : ∀ i j, par i = some j → i < j := by
      intro i j hp
      by_cases hne : (U i).Nonempty
      · simp only [par, hne, ↓reduceDIte, Option.some.injEq] at hp
        subst hp
        exact hU_gt i _ (Finset.min'_mem (U i) hne)
      · simp only [par, hne, ↓reduceDIte] at hp
        cases hp
    have hfind : ∀ i k, k ∈ U i → findAnc par col N i (col k) = some k := by
      intro i k hk
      exact findAnc_spec U hU_gt hU_chord col hcol N i k hk (by have := k.isLt; omega)
    let F := buildForest par hpar_gt
    have hFspec := buildForest_preorder_spec par hpar_gt
    let pre := forestPreorder F
    have hpre_len : pre.length = N := hFspec.2.2
    let eDFS : Fin N ≃ Fin N :=
      (Equiv.ofBijective (fun idx : Fin N => pre[idx.val]'(by omega)) (by
        rw [← Finite.injective_iff_bijective]
        intro a b heq
        have hnd := List.nodup_iff_injective_getElem.mp hFspec.1
        have hfin : (⟨a.val, by omega⟩ : Fin pre.length) = ⟨b.val, by omega⟩ := hnd heq
        exact Fin.ext (congrArg (fun x : Fin pre.length => x.val) hfin))).symm
    have heDFS_get : ∀ idx : Fin N, pre[idx.val]'(by omega) = eDFS.symm idx := fun _ => rfl
    have heDFS_idx : ∀ i (hi : i < pre.length), (eDFS (pre[i]'hi)).val = i := by
      intro i hi
      have h1 : pre[i]'hi = eDFS.symm ⟨i, by omega⟩ := rfl
      rw [h1, eDFS.apply_symm_apply]
    let shapeL := forestShape F
    have hshape_len : shapeL.length = 2 * N := by
      dsimp [shapeL]; rw [forestShape_length F]; change 2 * pre.length = 2 * N; omega
    let shapeFn : Fin (2 * N) → Bool := fun idx => shapeL[idx.val]'(by omega)
    have hshape_ofFn : List.ofFn shapeFn = shapeL := by
      apply List.ext_getElem
      · simp [hshape_len]
      · intro i h1 h2; simp [shapeFn]
    let col' : Fin N → Fin (w' + 1) := fun u => col (eDFS.symm u)
    let cListOf : Fin N → List (Fin (w' + 1)) := fun u =>
      ((Finset.univ.filter (fun k : Fin N =>
        eDFS.symm u < k ∧ G.Adj (eOrd.symm (eDFS.symm u)) (eOrd.symm k))).image col).toList
    let cListsL : List (List (Fin (w' + 1))) := (List.finRange N).map cListOf
    have hcLists_len : cListsL.length = N := by simp [cListsL]
    have hflat_len : cListsL.flatten.length = M := by
      have hlen_sum : cListsL.flatten.length = ∑ u : Fin N, (cListOf u).length := by
        dsimp [cListsL]
        rw [List.length_flatten, List.map_map]
        have h1 : ((List.finRange N).map (fun x => (cListOf x).length)).sum =
            ∑ u : Fin N, (cListOf u).length := by
          rw [← Fin.sum_univ_def]
        exact h1
      rw [hlen_sum]
      have hcol_inj_on : ∀ u : Fin N,
          Set.InjOn col (Finset.univ.filter (fun k : Fin N =>
            eDFS.symm u < k ∧ G.Adj (eOrd.symm (eDFS.symm u)) (eOrd.symm k)) : Set (Fin N)) := by
        intro u k1 hk1 k2 hk2 hceq
        rw [Finset.mem_coe, Finset.mem_filter] at hk1 hk2
        have h1U : k1 ∈ U (eDFS.symm u) := hU_edge _ _ hk1.2.1 hk1.2.2
        have h2U : k2 ∈ U (eDFS.symm u) := hU_edge _ _ hk2.2.1 hk2.2.2
        have hf1 := hfind (eDFS.symm u) k1 h1U
        have hf2 := hfind (eDFS.symm u) k2 h2U
        rw [hceq] at hf1
        exact Option.some.inj (hf1.symm.trans hf2)
      have hterm : ∀ u : Fin N, (cListOf u).length =
          (Finset.univ.filter (fun k : Fin N =>
            eDFS.symm u < k ∧ G.Adj (eOrd.symm (eDFS.symm u)) (eOrd.symm k))).card := by
        intro u
        dsimp [cListOf]
        rw [Finset.length_toList, Finset.card_image_of_injOn (hcol_inj_on u)]
      rw [Finset.sum_congr rfl (fun u _ => hterm u)]
      rw [Equiv.sum_comp eDFS.symm (fun i =>
        (Finset.univ.filter (fun k : Fin N => i < k ∧ G.Adj (eOrd.symm i) (eOrd.symm k))).card)]
      have hpair_card : (∑ i : Fin N, (Finset.univ.filter (fun k : Fin N =>
          i < k ∧ G.Adj (eOrd.symm i) (eOrd.symm k))).card) =
          (Finset.univ.filter (fun p : Fin N × Fin N =>
            p.1 < p.2 ∧ G.Adj (eOrd.symm p.1) (eOrd.symm p.2))).card := by
        have hbi : (Finset.univ.filter (fun p : Fin N × Fin N =>
            p.1 < p.2 ∧ G.Adj (eOrd.symm p.1) (eOrd.symm p.2))) =
            Finset.univ.biUnion (fun i : Fin N =>
              (Finset.univ.filter (fun k : Fin N => i < k ∧ G.Adj (eOrd.symm i) (eOrd.symm k))).image (fun k => (i, k))) := by
          ext ⟨i, k⟩; simp
        rw [hbi, Finset.card_biUnion]
        · apply Finset.sum_congr rfl; intro i _
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
        · intro i1 _ i2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
          exact hne (congrArg Prod.fst heq).symm
      rw [hpair_card]
      dsimp [M]
      rw [edgeCard_eq G]
      refine Finset.card_bij (fun p _ => s(eOrd.symm p.1, eOrd.symm p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact SimpleGraph.mem_edgeFinset.mpr hp.2
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext (eOrd.symm.injective h1) (eOrd.symm.injective h2)
        · have e1 := eOrd.symm.injective h1
          have e2 := eOrd.symm.injective h2
          omega
      · intro e he
        induction e using Sym2.ind with
        | _ v1 v2 =>
          have hadj : G.Adj v1 v2 := SimpleGraph.mem_edgeFinset.mp he
          have hne : eOrd v1 ≠ eOrd v2 := fun h => G.loopless.irrefl v1 (eOrd.injective h ▸ hadj)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine ⟨(eOrd v1, eOrd v2), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, eOrd.symm_apply_apply]
              exact ⟨hlt, hadj⟩
            · simp
          · refine ⟨(eOrd v2, eOrd v1), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, eOrd.symm_apply_apply]
              exact ⟨hgt, hadj.symm⟩
            · simp [Sym2.eq_swap]
    let degBitsL := encodeDegs cListsL
    have hdeg_len : degBitsL.length = N + M := by
      dsimp [degBitsL]; rw [encodeDegs_length, hcLists_len, hflat_len]
    let degBits : Fin (N + M) → Bool := fun idx => degBitsL[idx.val]'(by omega)
    let flatCols : Fin M → Fin (w' + 1) := fun idx => cListsL.flatten[idx.val]'(by omega)
    have hdeg_ofFn : List.ofFn degBits = degBitsL := by
      apply List.ext_getElem; simp [hdeg_len]; intro i _ _; simp [degBits]
    have hflat_ofFn : List.ofFn flatCols = cListsL.flatten := by
      apply List.ext_getElem; simp [hflat_len]; intro i _ _; simp [flatCols]
    let pinFn : Fin t → Fin (N + 1) := fun i => ⟨(eDFS (eOrd (Sum.inl i))).val, by have := (eDFS (eOrd (Sum.inl i))).isLt; omega⟩
    let code : Code t L :=
      some ⟨⟨N, by omega⟩, ⟨w', by omega⟩, ⟨M, by omega⟩,
        ⟨⟨shapeFn, col', degBits, flatCols, pinFn⟩, hbud'⟩⟩
    refine ⟨code, ?_⟩
    dsimp only [decodeCode, code]
    have hFunit : (parseForest (2 * N) (List.ofFn shapeFn)).1 = forestMapUnit F := by
      rw [hshape_ofFn]
      have hp := parseForest_forest F [] (Or.inl rfl) (2 * N) (by dsimp [shapeL] at hshape_len; omega)
      rw [List.append_nil] at hp
      exact congrArg Prod.fst hp
    have hedges_eq : ∀ u v : Fin N,
        (u.val, v.val) ∈ forestEdges (labelForest 0 (forestMapUnit F)).1 ↔
        par (eDFS.symm u) = some (eDFS.symm v) := by
      intro u v
      rw [← labelForest_unit 0 F]
      rw [labelForest_edges_zip 0 F (fun x => (eDFS x).val) (fun i hi => by
        rw [Nat.zero_add]; exact heDFS_idx i hi)]
      simp only [List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨c, p⟩, hcp, h1, h2⟩
        have hc : c = eDFS.symm u := by
          apply eDFS.injective; rw [eDFS.apply_symm_apply]; exact Fin.ext h1
        have hp : p = eDFS.symm v := by
          apply eDFS.injective; rw [eDFS.apply_symm_apply]; exact Fin.ext h2
        rw [← hc, ← hp]
        exact (mem_buildForest_edges par hpar_gt c p).mp hcp
      · intro hpar_eq
        refine ⟨(eDFS.symm u, eDFS.symm v), (mem_buildForest_edges par hpar_gt _ _).mpr hpar_eq, ?_, ?_⟩
        · simp
        · simp
    let par' : Fin N → Option (Fin N) := fun u =>
      (List.finRange N).find? (fun v => decide ((u.val, v.val) ∈ forestEdges (labelForest 0 (parseForest (2 * N) (List.ofFn shapeFn)).1).1))
    have hpar'_eq : par' = fun u => (par (eDFS.symm u)).map eDFS := by
      funext u
      dsimp [par']
      rw [hFunit]
      cases hp : par (eDFS.symm u) with
      | none =>
        rw [Option.map_none, List.find?_eq_none]
        intro v _
        simp only [decide_eq_true_eq]
        rw [hedges_eq u v, hp]
        intro h; cases h
      | some w0 =>
        rw [Option.map_some]
        have hmem : eDFS w0 ∈ List.finRange N := List.mem_finRange _
        have hpred : decide ((u.val, (eDFS w0).val) ∈ forestEdges (labelForest 0 (forestMapUnit F)).1) = true := by
          rw [decide_eq_true_eq, hedges_eq u (eDFS w0), eDFS.symm_apply_apply]; exact hp
        cases hf : (List.finRange N).find? (fun v => decide ((u.val, v.val) ∈ forestEdges (labelForest 0 (forestMapUnit F)).1)) with
        | none =>
          have hno := List.find?_eq_none.mp hf (eDFS w0) hmem
          rw [hpred] at hno
          exact False.elim (hno rfl)
        | some v0 =>
          have hv0_dec := List.find?_some hf
          have hv0 : (u.val, v0.val) ∈ forestEdges (labelForest 0 (forestMapUnit F)).1 :=
            of_decide_eq_true hv0_dec
          rw [hedges_eq u v0, hp] at hv0
          have heq : eDFS.symm v0 = w0 := (Option.some.inj hv0).symm
          congr 1
          rw [← heq, eDFS.apply_symm_apply]
    have hcLists_dec : decodeDegs N (List.ofFn degBits) (List.ofFn flatCols) = cListsL := by
      rw [hdeg_ofFn, hflat_ofFn]
      have h := decodeDegs_encodeDegs cListsL
      rwa [hcLists_len] at h
    let adj' : Fin N → Fin N → Prop := fun u v =>
      u ≠ v ∧
      ((∃ c ∈ (decodeDegs N (List.ofFn degBits) (List.ofFn flatCols)).getD u.val [],
          findAnc par' col' N u c = some v) ∨
       (∃ c ∈ (decodeDegs N (List.ofFn degBits) (List.ofFn flatCols)).getD v.val [],
          findAnc par' col' N v c = some u))
    have hadj'_iff : ∀ u v : Fin N, adj' u v ↔ G.Adj (eOrd.symm (eDFS.symm u)) (eOrd.symm (eDFS.symm v)) := by
      have hdir_iff : ∀ u v : Fin N,
          (∃ c ∈ (decodeDegs N (List.ofFn degBits) (List.ofFn flatCols)).getD u.val [],
            findAnc par' col' N u c = some v) ↔
          (eDFS.symm u < eDFS.symm v ∧ G.Adj (eOrd.symm (eDFS.symm u)) (eOrd.symm (eDFS.symm v))) := by
        intro u v
        rw [hcLists_dec, hpar'_eq]
        have hgetD : cListsL.getD u.val [] = cListOf u := by
          have hlt : u.val < cListsL.length := by rw [hcLists_len]; exact u.isLt
          rw [List.getD_eq_getElem _ _ hlt]
          simp [cListsL]
        rw [hgetD]
        have hfa : ∀ c, findAnc (fun x => (par (eDFS.symm x)).map eDFS) col' N u c =
            (findAnc par col N (eDFS.symm u) c).map eDFS := by
          intro c
          have h := findAnc_conj par col eDFS N (eDFS.symm u) c
          simpa only [eDFS.apply_symm_apply] using h
        constructor
        · rintro ⟨c, hc, hanc⟩
          dsimp [cListOf] at hc
          rw [Finset.mem_toList, Finset.mem_image] at hc
          obtain ⟨k, hk, rfl⟩ := hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [hfa, hfind (eDFS.symm u) k (hU_edge _ _ hk.1 hk.2), Option.map_some] at hanc
          have hv : eDFS k = v := Option.some.inj hanc
          rw [← hv, eDFS.symm_apply_apply]
          exact hk
        · rintro ⟨hlt, hadj⟩
          refine ⟨col (eDFS.symm v), ?_, ?_⟩
          · dsimp [cListOf]
            rw [Finset.mem_toList, Finset.mem_image]
            exact ⟨eDFS.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩
          · rw [hfa, hfind (eDFS.symm u) (eDFS.symm v) (hU_edge _ _ hlt hadj),
              Option.map_some, eDFS.apply_symm_apply]
      intro u v
      dsimp [adj']
      rw [hdir_iff u v, hdir_iff v u]
      constructor
      · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
        · exact h
        · exact h.symm
      · intro hadj
        have hne : u ≠ v := fun h => G.loopless.irrefl _ (h ▸ hadj)
        refine ⟨hne, ?_⟩
        have hne' : eDFS.symm u ≠ eDFS.symm v := fun h => hne (eDFS.symm.injective h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact Or.inl ⟨hlt, hadj⟩
        · exact Or.inr ⟨hgt, hadj.symm⟩
    let eAll : (Fin t ⊕ Fin a) ≃ Fin N := eOrd.trans eDFS
    have hFcode_eq : ∀ x : W t,
        (@Finset.filter (Fin N → ZMod 3)
          (fun c : Fin N → ZMod 3 =>
            (∀ i : Fin t, ∀ (hi : (pinFn i).val < N), c ⟨(pinFn i).val, hi⟩ = x i) ∧
            (∀ u v : Fin N, adj' u v → c u ≠ c v))
          (Classical.decPred _) Finset.univ).card = colCount G x := by
      intro x
      dsimp [colCount]
      refine Finset.card_bij (fun c _ => fun j => c (eAll (Sum.inr j))) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        intro v1 v2 hadj
        have hEq : ∀ v : Fin t ⊕ Fin a, Sum.elim x (fun j => c (eAll (Sum.inr j))) v = c (eAll v) := by
          intro v
          cases v with
          | inl i =>
            have hi : (pinFn i).val < N := (eDFS (eOrd (Sum.inl i))).isLt
            exact (hc.1 i hi).symm
          | inr j => rfl
        rw [hEq v1, hEq v2]
        apply hc.2 (eAll v1) (eAll v2)
        rw [hadj'_iff]
        simpa [eAll] using hadj
      · intro c1 hc1 c2 hc2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
        funext u
        have hu : u = eAll (eAll.symm u) := (eAll.apply_symm_apply u).symm
        rw [hu]
        cases h : eAll.symm u with
        | inl i =>
          have hi : (pinFn i).val < N := (eDFS (eOrd (Sum.inl i))).isLt
          have h1 := hc1.1 i hi
          have h2 := hc2.1 i hi
          exact h1.trans h2.symm
        | inr j => exact congrFun heq j
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨fun u => Sum.elim x y (eAll.symm u), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · intro i hi
            have heq : (⟨(pinFn i).val, hi⟩ : Fin N) = eAll (Sum.inl i) := Fin.ext rfl
            rw [heq, eAll.symm_apply_apply]; rfl
          · intro u v huv
            rw [hadj'_iff] at huv
            exact hy (eAll.symm u) (eAll.symm v) huv
        · funext j; simp
    have hPeq := nonempty_P_determined hPne hD happrox
    rw [hPeq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsup : Finset.univ.sup (fun x : W t =>
        (@Finset.filter (Fin N → ZMod 3)
          (fun c : Fin N → ZMod 3 =>
            (∀ i : Fin t, ∀ (hi : (pinFn i).val < N), c ⟨(pinFn i).val, hi⟩ = x i) ∧
            (∀ u v : Fin N, adj' u v → c u ≠ c v))
          (Classical.decPred _) Finset.univ).card) = Finset.univ.sup (colCount G) :=
      Finset.sup_congr rfl (fun y _ => hFcode_eq y)
    have hx_eq := hFcode_eq x
    show (3 * Finset.univ.sup (fun x : W t =>
        (@Finset.filter (Fin N → ZMod 3)
          (fun c : Fin N → ZMod 3 =>
            (∀ i : Fin t, ∀ (hi : (pinFn i).val < N), c ⟨(pinFn i).val, hi⟩ = x i) ∧
            (∀ u v : Fin N, adj' u v → c u ≠ c v))
          (Classical.decPred _) Finset.univ).card) <
      4 * (@Finset.filter (Fin N → ZMod 3)
          (fun c : Fin N → ZMod 3 =>
            (∀ i : Fin t, ∀ (hi : (pinFn i).val < N), c ⟨(pinFn i).val, hi⟩ = x i) ∧
            (∀ u v : Fin N, adj' u v → c u ≠ c v))
          (Classical.decPred _) Finset.univ).card) ↔
      3 * Finset.univ.sup (colCount G) < 4 * colCount G x
    rw [hsup, hx_eq]
  · exact ⟨none, (Finset.not_nonempty_iff_eq_empty.mp hPne).symm⟩

lemma main_bound (t L : ℕ) :
    (@Finset.filter (Finset (W t)) (fitsP t L) (Classical.decPred _) Finset.univ).card ≤
      2 ^ (12 * (1 + L + t * (1 + Nat.log 2 (t + 1)))) := by
  have hsub : (@Finset.filter (Finset (W t)) (fitsP t L) (Classical.decPred _) Finset.univ) ⊆
      Finset.univ.image (decodeCode t L) := by
    intro P hP
    obtain ⟨c, hc⟩ := decode_exists P ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP).2
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩
  calc (@Finset.filter (Finset (W t)) (fitsP t L) (Classical.decPred _) Finset.univ).card
      ≤ (Finset.univ.image (decodeCode t L)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Code t L)).card := Finset.card_image_le
    _ = Fintype.card (Code t L) := Finset.card_univ
    _ ≤ 2 ^ (12 * (1 + L + t * (1 + Nat.log 2 (t + 1)))) := card_Code_le t L

lemma card_filter_eq_of_iff {α : Type*} {f1 f2 : Fintype α}
    {p1 p2 : α → Prop} {d1 : DecidablePred p1} {d2 : DecidablePred p2}
    (h : ∀ x, p1 x ↔ p2 x) :
    (@Finset.filter α p1 d1 (@Finset.univ α f1)).card =
    (@Finset.filter α p2 d2 (@Finset.univ α f2)).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]

lemma colCount_eq {t a : ℕ} (G : SimpleGraph (Fin t ⊕ Fin a)) (x : W t)
    {f : Fintype (Fin a → ZMod 3)}
    {d : DecidablePred (fun y : Fin a → ZMod 3 => ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)} :
    (@Finset.filter (Fin a → ZMod 3)
      (fun y : Fin a → ZMod 3 => ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)
      d (@Finset.univ (Fin a → ZMod 3) f)).card = colCount G x :=
  card_filter_eq_of_iff (fun _ => Iff.rfl)

end PEqualNP.Outside.L_pcx_688_aux.Descriptions

namespace PEqualNP.Outside.L_pcx_688_aux.Tree

open Finset

abbrev Colour := ZMod 3
abbrev Word (t : ℕ) := Fin t → Colour
abbrev Vert (t a : ℕ) := Fin t ⊕ Fin a
abbrev Node (m : ℕ) := Fin (m+1)

inductive Anc {m : ℕ} (p : Node m → Node m) (i : Node m) : Node m → Prop
  | here : Anc p i i
  | down {j : Node m} : j≠0 → Anc p i (p j) → Anc p i j

theorem ancLe {m : ℕ} {p : Node m→Node m} (decr : ∀ j,j≠0 → p j<j)
    {i j : Node m} (h : Anc p i j) : i≤j := by
  induction h with
  | here => rfl
  | @down k nz _ ih => exact ih.trans (decr k nz).le

theorem ancTrans {m : ℕ} {p : Node m→Node m} {i j k : Node m} (h : Anc p i j) (g : Anc p j k) :
    Anc p i k := by
  induction g with
  | here => exact h
  | down nz _ ih => exact .down nz ih

theorem ancStep {m : ℕ} {p : Node m→Node m} {i k : Node m} (h : Anc p i k) (ne : k≠i) :
    k≠0 ∧ Anc p i (p k) := by
  cases h with
  | here => exact (ne rfl).elim
  | down nz ch => exact ⟨nz,ch⟩

theorem ancCompare {m : ℕ} {p : Node m→Node m} {i j k : Node m} (h : Anc p i k) (g : Anc p j k) :
    Anc p i j ∨ Anc p j i := by
  induction h with
  | here => exact .inr g
  | @down k nz h ih =>
    by_cases kj : k=j
    · subst k
      exact .inl (.down nz h)
    · exact ih (ancStep g kj).2

theorem rootAnc {m : ℕ} {p : Node m→Node m} (decr : ∀ j,j≠0 → p j<j) (j : Node m) :
    Anc p 0 j := by
  have go : ∀ k : ℕ,∀ j : Node m,j.val=k → Anc p 0 j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j eq
      by_cases h : j=0
      · subst j; exact .here
      · have lt : (p j).val<k := eq ▸ decr j h
        exact .down h (ih _ lt _ rfl)
  exact go _ j rfl

def childOf {m : ℕ} (p : Node m→Node m) (j k : Node m) :=
  k≠0 ∧ p k=j

theorem childAnc {m : ℕ} {p : Node m→Node m} {j k : Node m} (c : childOf p j k) : Anc p j k :=
  .down c.1 (c.2.symm ▸ Anc.here)

theorem ancChild {m : ℕ} {p : Node m→Node m} {j r : Node m} (h : Anc p j r) :
    r=j ∨ ∃ k,childOf p j k ∧ Anc p k r := by
  induction h with
  | here => exact .inl rfl
  | @down s nz _ ih =>
    rcases ih with q|⟨k,c,ak⟩
    · exact .inr ⟨s,⟨nz,q⟩,.here⟩
    · exact .inr ⟨k,c,.down nz ak⟩

theorem siblingsDisjoint {m : ℕ} {p : Node m→Node m} (decr : ∀ j,j≠0 → p j<j)
    {j k l r : Node m} (c : childOf p j k) (d : childOf p j l) (ne : k≠l)
    (h : Anc p k r) (g : Anc p l r) : False := by
  have lt : j<k := c.2 ▸ decr k c.1
  have lu : j<l := d.2 ▸ decr l d.1
  rcases ancCompare h g with a|a
  · have a' : Anc p k j := d.2 ▸ (ancStep a ne.symm).2
    exact (not_le_of_gt lt) (ancLe decr a')
  · have a' : Anc p l j := c.2 ▸ (ancStep a ne).2
    exact (not_le_of_gt lu) (ancLe decr a')

def introAt {t a m : ℕ} (p : Node m→Node m) (bags : Node m→Finset (Vert t a))
    (v : Vert t a) (j : Node m) :=
  v∈bags j ∧ (j=0 ∨ v∉bags (p j))

structure Owners {t a m : ℕ} (p : Node m→Node m) (bags : Node m→Finset (Vert t a)) where
  own : Vert t a→Node m
  top : ∀ v,introAt p bags v (own v)
  unique : ∀ v j,introAt p bags v j → j=own v

noncomputable def owners {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (h : ∀ v,∃! j,introAt p bags v j) : Owners p bags :=
  ⟨fun v => Classical.choose (h v),fun v => (Classical.choose_spec (h v)).1,
    fun v j jh => (Classical.choose_spec (h v)).2 j jh⟩

theorem ownerUp {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (o : Owners p bags) {v : Vert t a} {j : Node m}
    (h : v∈bags j) (own : j≠o.own v) : v∈bags (p j) := by
  by_contra he
  exact own (o.unique v j ⟨h,.inr he⟩)

theorem ownerAnc {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (decr : ∀ j,j≠0 → p j<j) (o : Owners p bags) (v : Vert t a) (j : Node m)
    (h : v∈bags j) : Anc p (o.own v) j := by
  have aux : ∀ k : ℕ,∀ j : Node m, j.val=k → v∈bags j → Anc p (o.own v) j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j eq mem
      by_cases same : j=o.own v
      · exact same.symm ▸ Anc.here
      have nz : j≠0 := fun h => same (o.unique v j ⟨mem,.inl h⟩)
      have smaller : (p j).val<k := eq ▸ decr j nz
      exact .down nz (ih _ smaller _ rfl (ownerUp o mem same))
  exact aux _ j rfl h

theorem followBag {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (o : Owners p bags) {v : Vert t a} {j r : Node m}
    (h : Anc p j r) (outside : ¬Anc p j (o.own v)) (rmem : v∈bags r) : v∈bags j := by
  induction h with
  | here => exact rmem
  | @down k nz ch ih =>
    have ne : k≠o.own v := fun eq => outside (eq ▸ Anc.down nz ch)
    exact ih (ownerUp o rmem ne)

def sep {t a : ℕ} (G : SimpleGraph (Vert t a)) (B : Finset (Vert t a)) (S : Finset (Fin t)) :=
  ∃ pick : Vert t a→Prop,
    (∀ i,pick (Sum.inl i) ↔ i∈S) ∧
      ∀ v u,G.Adj v u → pick v → ¬pick u → v∈B ∨ u∈B

theorem sepUnion {t a : ℕ} {G : SimpleGraph (Vert t a)} {B : Finset (Vert t a)} {S T : Finset (Fin t)}
    (aS : sep G B S) (aT : sep G B T) : sep G B (S∪T) := by
  obtain ⟨f,fp,fs⟩ := aS
  obtain ⟨g,gp,gs⟩ := aT
  refine ⟨fun v => f v ∨ g v,fun i => ?_,fun v u e y n => ?_⟩
  · change (f (Sum.inl i) ∨ g (Sum.inl i)) ↔ i∈S∪T
    rw [fp,gp,mem_union]
  · exact y.elim (fun h => fs v u e h (fun i => n (.inl i))) (fun h => gs v u e h (fun i => n (.inr i)))

theorem sepPin {t a : ℕ} {G : SimpleGraph (Vert t a)} {B : Finset (Vert t a)}
    (i : Fin t) (h : Sum.inl i∈B) : sep G B {i} := by
  exact ⟨(· = Sum.inl i),fun j => by simp,fun _ _ _ a _ => .inl (a.symm ▸ h)⟩

theorem sepEmpty {t a : ℕ} {G : SimpleGraph (Vert t a)} {B : Finset (Vert t a)} :
    sep G B ∅ :=
  ⟨fun _ => False,fun _ => by simp,fun _ _ _ h _ => h.elim⟩

noncomputable def pinsBelow {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (o : Owners p bags) (j : Node m) : Finset (Fin t) := by
  classical exact univ.filter fun i => Anc p j (o.own (Sum.inl i))

theorem pinsMem {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    {o : Owners p bags} {j : Node m} {i : Fin t} :
    i∈pinsBelow o j ↔ Anc p j (o.own (Sum.inl i)) := by
  classical simp [pinsBelow]

theorem childSep {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (decr : ∀ j,j≠0→p j<j) (o : Owners p bags) (G : SimpleGraph (Vert t a))
    (seen : ∀ v u,G.Adj v u → ∃ j,v∈bags j ∧ u∈bags j)
    {j k : Node m} (c : childOf p j k) : sep G (bags j) (pinsBelow o k) := by
  refine ⟨fun v => Anc p k (o.own v),fun _ => pinsMem.symm,?_⟩
  intro v u ed inK outK
  obtain ⟨r,vr,ur⟩ := seen v u ed
  have ar := ancTrans inK (ownerAnc decr o v r vr)
  have uk := followBag o ar outK ur
  have uh := ownerUp o uk (fun eq => outK (eq ▸ Anc.here))
  exact .inr (c.2 ▸ uh)

structure Plan {t : ℕ} (allowed : Finset (Fin t)→Finset (Fin t)→Finset (Fin t)→Prop)
    (U : Finset (Fin t)) where
  F : Finset (Finset (Fin t))
  root : U∈F
  sub : ∀ S∈F,S⊆U
  singles : ∀ i∈U,{i}∈F
  laminar : ∀ S∈F,∀ T∈F,S⊆T ∨ T⊆S ∨ Disjoint S T
  forks : ∀ S∈F,2≤S.card → ∃ A∈F,∃ B∈F,
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A∪B=S ∧ allowed S A B

def planEmpty {t : ℕ} (P : Finset (Fin t)→Finset (Fin t)→Finset (Fin t)→Prop) :
    Plan P ∅ := by
  refine ⟨{∅},mem_singleton_self _,?_,?_,?_,?_⟩
  · intro S m; rw [mem_singleton.mp m]
  · intro i h; exact (notMem_empty _ h).elim
  · intro S sm T tm; rw [mem_singleton.mp sm,mem_singleton.mp tm]; exact .inl le_rfl
  · intro S sm s; rw [mem_singleton.mp sm,card_empty] at s; omega

def planOne {t : ℕ} (P : Finset (Fin t)→Finset (Fin t)→Finset (Fin t)→Prop) (i : Fin t) :
    Plan P {i} := by
  refine ⟨{{i}},mem_singleton_self _,?_,?_,?_,?_⟩
  · intro S m; rw [mem_singleton.mp m]
  · intro j h; rw [mem_singleton.mp h]; exact mem_singleton_self _
  · intro S sm T tm; rw [mem_singleton.mp sm,mem_singleton.mp tm]; exact .inl le_rfl
  · intro S sm s; rw [mem_singleton.mp sm,card_singleton] at s; omega

def planMerge {t : ℕ} {P : Finset (Fin t)→Finset (Fin t)→Finset (Fin t)→Prop}
    {U V : Finset (Fin t)} (u : Plan P U) (v : Plan P V) (dis : Disjoint U V)
    (allowed : P (U∪V) U V) : Plan P (U∪V) := by
  classical
  by_cases ne : U.Nonempty ∧ V.Nonempty
  · let J := insert (U∪V) (u.F∪v.F)
    have parts (S : Finset (Fin t)) : S∈J ↔ S=U∪V ∨ S∈u.F ∨ S∈v.F := by simp only [J,mem_insert,mem_union]
    have sub (S : Finset (Fin t)) (m : S∈J) : S⊆U∪V := by
      rcases (parts S).mp m with rfl|a|b
      · rfl
      · exact (u.sub S a).trans subset_union_left
      · exact (v.sub S b).trans subset_union_right
    have l (S : Finset (Fin t)) (m : S∈u.F) : S∈J := (parts S).mpr (.inr (.inl m))
    have r (S : Finset (Fin t)) (m : S∈v.F) : S∈J := (parts S).mpr (.inr (.inr m))
    refine ⟨J,(parts _).mpr (.inl rfl),sub,?_,?_,?_⟩
    · intro i m
      rcases mem_union.mp m with a|b
      · exact l _ (u.singles i a)
      · exact r _ (v.singles i b)
    · intro S sm T tm
      rcases (parts S).mp sm with rfl|a|b
      · exact .inr (.inl (sub T tm))
      · rcases (parts T).mp tm with rfl|c|c
        · exact .inl (sub S sm)
        · exact u.laminar S a T c
        · exact .inr (.inr (dis.mono (u.sub S a) (v.sub T c)))
      · rcases (parts T).mp tm with rfl|c|c
        · exact .inl (sub S sm)
        · exact .inr (.inr (dis.symm.mono (v.sub S b) (u.sub T c)))
        · exact v.laminar S b T c
    · intro S hm sc
      rcases (parts S).mp hm with rfl|a|b
      · exact ⟨U,l _ u.root,V,r _ v.root,ne.1,ne.2,dis,rfl,allowed⟩
      · obtain ⟨A,aa,B,bb,an,bn,d,e,c⟩ := u.forks S a sc
        exact ⟨A,l _ aa,B,l _ bb,an,bn,d,e,c⟩
      · obtain ⟨A,aa,B,bb,an,bn,d,e,c⟩ := v.forks S b sc
        exact ⟨A,r _ aa,B,r _ bb,an,bn,d,e,c⟩
  · by_cases emp : U=∅
    · simpa [emp] using v
    · have h : V=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h => ne ⟨Finset.nonempty_iff_ne_empty.mpr emp,h⟩)
      simpa [h] using u

theorem assembly {t a : ℕ} {ι : Type} [DecidableEq ι]
    {P : Finset (Fin t)→Finset (Fin t)→Finset (Fin t)→Prop}
    {G : SimpleGraph (Vert t a)} {B : Finset (Vert t a)} (groups : Finset ι) (pin : ι→Finset (Fin t))
    (disj : (↑groups : Set ι).PairwiseDisjoint pin)
    (allowed : ∀ A C,Disjoint A C → sep G B A → sep G B C → P (A∪C) A C)
    (each : ∀ i∈groups, Nonempty (Plan P (pin i)) ∧ sep G B (pin i)) :
    Nonempty (Plan P (groups.biUnion pin)) ∧ sep G B (groups.biUnion pin) := by
  induction groups using Finset.induction_on with
  | empty => simpa using (show Nonempty (Plan P ∅) ∧ sep G B ∅ from ⟨⟨planEmpty P⟩,sepEmpty⟩)
  | @insert j grp out ih =>
    have gd : (↑grp : Set ι).PairwiseDisjoint pin := by
      intro i hi k hk h
      exact disj (mem_insert_of_mem hi) (mem_insert_of_mem hk) h
    obtain ⟨⟨a⟩,aS⟩ := ih gd (fun i hi => each i (mem_insert_of_mem hi))
    obtain ⟨⟨b⟩,bS⟩ := each j (mem_insert_self _ _)
    have h : Disjoint (pin j) (grp.biUnion pin) := by
      apply Finset.disjoint_left.mpr
      intro i hi hm
      obtain ⟨k,km,hk⟩ := mem_biUnion.mp hm
      have dk := disj (mem_insert_self j grp) (mem_insert_of_mem km) (fun e => out (e.symm ▸ km))
      exact (Finset.disjoint_left.mp dk) hi hk
    rw [biUnion_insert]
    exact ⟨⟨planMerge b a h (allowed _ _ h bS aS)⟩,sepUnion bS aS⟩

noncomputable def children {m : ℕ} (p : Node m→Node m) (j : Node m) : Finset (Node m) := by
  classical exact univ.filter (childOf p j)

theorem childrenMem {m : ℕ} {p : Node m→Node m} {j k : Node m} :
    k∈children p j ↔ childOf p j k := by classical simp [children]

def localPins {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (o : Owners p bags) (j : Node m) : Finset (Fin t) := univ.filter (fun i => o.own (Sum.inl i)=j)

theorem localMem {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    {o : Owners p bags} {j : Node m} {i : Fin t} :
    i∈localPins o j ↔ o.own (Sum.inl i)=j := by simp [localPins]

theorem splitPins {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (o : Owners p bags) (j : Node m) :
    pinsBelow o j=localPins o j∪(children p j).biUnion (pinsBelow o) := by
  ext i
  rw [pinsMem,mem_union,localMem,mem_biUnion]
  simp only [childrenMem,pinsMem]
  constructor
  · exact ancChild
  · rintro (e|⟨k,ck,a⟩)
    · exact e.symm ▸ Anc.here
    · exact ancTrans (childAnc ck) a

theorem makePlan {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (decr : ∀ j,j≠0→p j<j) (o : Owners p bags) (G : SimpleGraph (Vert t a))
    (edgeBag : ∀ v u,G.Adj v u → ∃ j,v∈bags j ∧ u∈bags j)
    {P : Finset (Fin t)→Finset (Fin t)→Finset (Fin t)→Prop}
    (allowed : ∀ j A B,Disjoint A B → sep G (bags j) A → sep G (bags j) B → P (A∪B) A B) :
    Nonempty (Plan P (univ : Finset (Fin t))) := by
  classical
  have go : ∀ r : ℕ,∀ j : Node m,m-j.val=r → Nonempty (Plan P (pinsBelow o j)) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro j eq
      let S := localPins o j
      let K := children p j
      have loc : Nonempty (Plan P S) ∧ sep G (bags j) S := by
        have a := assembly S (fun i => ({i} : Finset (Fin t))) (by
          intro i _ k _ e
          exact disjoint_singleton.mpr e) (allowed j) (by
          intro i hi
          have e := localMem.mp hi
          exact ⟨⟨planOne P i⟩,sepPin i (e ▸ (o.top (Sum.inl i)).1)⟩)
        have ee : S.biUnion (fun i => {i})=S := by ext i; simp
        rwa [ee] at a
      have part : Nonempty (Plan P (K.biUnion (pinsBelow o))) ∧ sep G (bags j) (K.biUnion (pinsBelow o)) := by
        refine assembly K (pinsBelow o) ?_ (allowed j) ?_
        · intro k kk l ll kn
          apply Finset.disjoint_left.mpr
          intro i ki li
          exact siblingsDisjoint decr (childrenMem.mp kk) (childrenMem.mp ll) kn (pinsMem.mp ki) (pinsMem.mp li)
        · intro k km
          have child := childrenMem.mp km
          have lt : j.val<k.val := child.2 ▸ decr k child.1
          have kLt := k.isLt
          have smaller : m-k.val<r := by omega
          exact ⟨ih _ smaller k rfl,childSep decr o G edgeBag child⟩
      have dis : Disjoint S (K.biUnion (pinsBelow o)) := by
        apply Finset.disjoint_left.mpr
        intro i hi h
        have ij := localMem.mp hi
        obtain ⟨k,km,ki⟩ := mem_biUnion.mp h
        have q : Anc p k j := ij ▸ pinsMem.mp ki
        have c := childrenMem.mp km
        have lt : j<k := c.2 ▸ decr k c.1
        exact (not_le_of_gt lt) (ancLe decr q)
      obtain ⟨⟨L⟩,ls⟩ := loc
      obtain ⟨⟨R⟩,rs⟩ := part
      rw [splitPins]
      exact ⟨planMerge L R dis (allowed j _ _ dis ls rs)⟩
  have k := go m 0 (by simp)
  have e : pinsBelow o 0=univ := by ext i; simp only [mem_univ,pinsMem,iff_true]; exact rootAnc decr _
  rwa [e] at k

end PEqualNP.Outside.L_pcx_688_aux.Tree

namespace PEqualNP.Outside.L_pcx_688_aux.Tree
open Finset
open scoped Classical
theorem balanced_cut {n a m : ℕ} (np : 0 < n) (G : SimpleGraph (Vert (3*n) a))
    {p : Node m → Node m} {bags : Node m → Finset (Vert (3*n) a)}
    (decr : ∀ j,j≠0 → p j<j) (o : Owners p bags)
    (edgeBag : ∀ v u,G.Adj v u → ∃ j,v∈bags j ∧ u∈bags j) :
    ∃ j,∃ S : Finset (Fin (3*n)),n ≤ S.card ∧ S.card ≤ 2*n ∧ sep G (bags j) S := by
  classical
  let allowed (_ A B : Finset (Fin (3*n))) := ∃ j,sep G (bags j) A ∧ sep G (bags j) B
  let tr := (makePlan decr o G edgeBag (P := allowed) (fun j _ _ _ hA hB => ⟨j,hA,hB⟩)).some
  let property (k : ℕ) := ∃ S∈tr.F,2*n < S.card ∧ S.card=k
  have ex : ∃ k,property k := ⟨3*n,univ,tr.root,by simp;omega,by simp⟩
  obtain ⟨S,hs,big,eq⟩ := Nat.find_spec ex
  obtain ⟨A,ha,B,hb,an,bn,dis,ab,j,sa,sb⟩ := tr.forks S hs (by omega)
  have total : A.card+B.card=S.card := by rw [←ab,card_union_of_disjoint dis]
  have small (T : Finset (Fin (3*n))) (ht : T∈tr.F) (lt : T.card<S.card) : T.card ≤ 2*n := by
    by_contra! large
    exact (Nat.find_min ex (eq ▸ lt)) ⟨T,ht,large,rfl⟩
  have apos := card_pos.mpr an
  have bpos := card_pos.mpr bn
  have al := small A ha (by omega)
  have bl := small B hb (by omega)
  by_cases ok : n ≤ A.card
  · exact ⟨j,A,ok,al,sa⟩
  · exact ⟨j,B,by omega,bl,sb⟩
end PEqualNP.Outside.L_pcx_688_aux.Tree

namespace PEqualNP.Outside.L_pcx_688_aux.Random
open Finset
open scoped Classical
abbrev K := ZMod 3
abbrev Vec (n : ℕ) := Fin n → K
abbrev Matrix (n m : ℕ) := Fin m → Vec n
variable {n m : ℕ}
noncomputable def space (H : Matrix n m) (S : Finset (Fin m)) := Submodule.span K (Set.range fun i : ↥S => H i)
noncomputable def rank (H : Matrix n m) (S : Finset (Fin m)) := Module.finrank K (space H S)
theorem space_mono (H : Matrix n m) {S T : Finset (Fin m)} (st : S⊆T) : space H S ≤ space H T :=
  Submodule.span_mono (by rintro _ ⟨i,rfl⟩;exact ⟨⟨i.val,st i.property⟩,rfl⟩)
theorem generator (H : Matrix n m) {S : Finset (Fin m)} {i : Fin m} (hi : i∈S) : H i∈space H S :=
  Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
theorem basis_subset (H : Matrix n m) (S : Finset (Fin m)) (k : ℕ) (low : rank H S ≤ k) (ks : k ≤ S.card) :
    ∃ P ⊆ S,P.card=k ∧ ∀ i∈S,H i∈space H P := by
  classical
  obtain ⟨B,bs,_,cover,ind⟩ := exists_linearIndepOn_extension
    (show LinearIndepOn K H (∅ : Set (Fin m)) by simp) (Set.empty_subset (S:Set (Fin m)))
  let T := B.toFinset
  have ts : T⊆S := fun i hi => bs (Set.mem_toFinset.mp hi)
  have gen (i : Fin m) (hi : i∈S) : H i∈space H T := by
    have incl : H '' B ⊆ Set.range (fun i : ↥T => H i) := by rintro _ ⟨x,hx,rfl⟩;exact ⟨⟨x,Set.mem_toFinset.mpr hx⟩,rfl⟩
    exact Submodule.span_mono incl (cover ⟨i,hi,rfl⟩)
  have li : LinearIndependent K (fun i : ↥T => H i) := by
    have e : (T:Set (Fin m))=B := Set.coe_toFinset _
    change LinearIndepOn K H (T:Set (Fin m))
    exact e.symm ▸ ind
  have size : T.card=rank H T := by
    rw [←Fintype.card_coe T]
    exact (finrank_span_eq_card (b := fun i : ↥T => H i) li).symm
  have tk := size.le.trans ((Submodule.finrank_mono (space_mono H ts)).trans low)
  obtain ⟨P,tp,ps,sz⟩ := exists_subsuperset_card_eq ts tk ks
  exact ⟨P,ps,sz,fun i hi => space_mono H tp (gen i hi)⟩
noncomputable def spanned (n : ℕ) (S P : Finset (Fin m)) := univ.filter (fun H : Matrix n m => ∀ j∈S,H j∈space H P)
theorem fixed_count (S P : Finset (Fin m)) (ps : P⊆S) :
    (spanned n S P).card ≤ 3^(n*(m-(S.card-P.card))+P.card*(S.card-P.card)) := by
  classical
  let E := S \ P
  let O := univ \ E
  let F := ↥(spanned n S P)
  have outsideP (j : ↥P) : j.val∈O := mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp h).2 j.property⟩
  have get (H : F) (i : ↥E) : ∃ c : ↥P → K,∑ j,c j • H.val j=H.val i :=
    (Submodule.mem_span_range_iff_exists_fun K).mp ((mem_filter.mp H.property).2 i.val (mem_sdiff.mp i.property).1)
  let terms (H : F) (i : ↥E) := (get H i).choose
  let enc (H : F) : (↥O → Vec n) × (↥E → ↥P → K) := (fun j => H.val j,terms H)
  have inj : Function.Injective enc := by
    intro H J eq
    have os : ∀ i∈O,H.val i=J.val i := fun i hi => congrFun (congrArg Prod.fst eq) (⟨i,hi⟩ : ↥O)
    have es : terms H=terms J := congrArg Prod.snd eq
    apply Subtype.ext;funext i
    by_cases inside : i∈E
    · let j : ↥E := ⟨i,inside⟩
      have one := (get H j).choose_spec
      have two := (get J j).choose_spec
      change (∑ p,terms H j p • H.val p)=H.val i at one
      change (∑ p,terms J j p • J.val p)=J.val i at two
      rw [←one,←two,es]
      exact sum_congr rfl (fun p _ => congrArg (fun v : Vec n => terms J j p • v) (os p.val (outsideP p)))
    · exact os _ (mem_sdiff.mpr ⟨mem_univ _,inside⟩)
  have es : E.card=S.card-P.card := card_sdiff_of_subset ps
  have os : O.card=m-(S.card-P.card) := by rw [show O.card=univ.card-E.card from card_sdiff_of_subset (subset_univ E),es,card_univ,Fintype.card_fin]
  have car := Fintype.card_le_of_injective enc inj
  simpa only [F,Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Vec,K,ZMod.card,os,es,pow_add,pow_mul] using car
noncomputable def lowSet (n : ℕ) (S : Finset (Fin m)) (k : ℕ) := univ.filter (fun H : Matrix n m => rank H S ≤ k)
theorem low_count (S : Finset (Fin m)) {k : ℕ} (ks : k ≤ S.card) :
    (lowSet n S k).card ≤ 2^m * 3^(n*(m-(S.card-k))+k*(S.card-k)) := by
  classical
  let pivots := S.powersetCard k
  have sub : lowSet n S k ⊆ pivots.biUnion (fun P => spanned n S P) := by
    intro H h
    obtain ⟨P,ps,sz,gen⟩ := basis_subset H S k (mem_filter.mp h).2 ks
    exact mem_biUnion.mpr ⟨P,mem_powersetCard.mpr ⟨ps,sz⟩,mem_filter.mpr ⟨mem_univ _,gen⟩⟩
  have cardP : pivots.card ≤ 2^m := by simpa using pivots.card_le_univ
  let N := 3^(n*(m-(S.card-k))+k*(S.card-k))
  have sum : (∑ P∈pivots,(spanned n S P).card) ≤ ∑ _P∈pivots,N := by
    apply sum_le_sum;intro P hp
    obtain ⟨ps,sz⟩ := mem_powersetCard.mp hp
    simpa only [N,sz] using fixed_count (n := n) S P ps
  exact (card_le_card sub).trans ((card_biUnion_le).trans (sum.trans (by simpa [N] using Nat.mul_le_mul_right N cardP)))
end PEqualNP.Outside.L_pcx_688_aux.Random

namespace PEqualNP.Outside.L_pcx_688_aux.Random
open Finset
open scoped Classical
def free (n : ℕ) := 3*n-1
def limit (n : ℕ) := n-1-n/4
def expn (n m s k : ℕ) := n*(m-(s-k))+k*(s-k)
def loss (n s k : ℕ) := (n-k)*(s-k)
theorem power_split {n m s k : ℕ} (kn : k ≤ n) (sm : s ≤ m) :
    expn n m s k+loss n s k=n*m := by
  have a : m-(s-k)+(s-k)=m := Nat.sub_add_cancel (by omega)
  have b := Nat.sub_add_cancel kn
  calc
    _ = n*(m-(s-k))+(n-k+k)*(s-k) := by unfold expn loss;ring
    _ = _ := by rw [b,←Nat.mul_add,a]
theorem full_rate (n : ℕ) (big : 100000 ≤ n) : 4*2^(free n) ≤ 3^loss n (free n) (n-1) := by
  have rd : loss n (free n) (n-1)=2*n := by unfold loss free;rw [show n-(n-1)=1 by omega,one_mul];omega
  rw [rd,pow_mul]
  have rate (v : ℕ) (hv : 12 ≤ v) : 4*8^v ≤ (9:ℕ)^v := by
    induction v,hv using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ,pow_succ,←Nat.mul_assoc];exact Nat.mul_le_mul ih (by decide)
  have up : (2:ℕ)^free n ≤ 8^n := by rw [show (8:ℕ)=2^3 by decide,←pow_mul];apply Nat.pow_le_pow_right (by decide);unfold free;omega
  exact (Nat.mul_le_mul_left 4 up).trans (rate n (by omega))
theorem cut_rate (n : ℕ) (big : 100000 ≤ n) :
    4*2^free n*2^free n ≤ 3^loss n (n-1) (limit n) := by
  have k : n/4 ≤ n-1 := by omega
  have eq : loss n (n-1) (limit n)=(n/4+1)*(n/4) := by
    unfold limit loss
    rw [show n-(n-1-n/4)=n/4+1 by omega,show n-1-(n-1-n/4)=n/4 by omega]
  have hi : 30 ≤ n/4 := by omega
  have a := Nat.mul_le_mul_right (n/4) hi
  have exp : 2+free n+free n ≤ loss n (n-1) (limit n) := by rw [eq,Nat.add_mul,Nat.one_mul];unfold free;omega
  calc
    _ = 2^(2+free n+free n) := by rw [pow_add,pow_add];rfl
    _ ≤ 3^(2+free n+free n) := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) exp
noncomputable def badFull (n : ℕ) := lowSet n (univ : Finset (Fin (free n))) (n-1)
noncomputable def badCut (n : ℕ) :=
  ((univ : Finset (Fin (free n))).powersetCard (n-1)).biUnion (fun S => lowSet n S (limit n))
noncomputable def good (n : ℕ) : Finset (Matrix n (free n)) := univ \ (badFull n∪badCut n)
theorem density (n : ℕ) (big : 100000 ≤ n) : 3^(n*free n) ≤ 2*(good n).card := by
  let m := free n
  let s := n-1
  let k := limit n
  have sm : s ≤ m := by dsimp [s,m,free];omega
  have ks : k ≤ s := Nat.sub_le ..
  have kn : k ≤ n := ks.trans (Nat.sub_le ..)
  have full : 4*(badFull n).card ≤ 3^(n*m) := by
    have cnt := low_count (n := n) (univ : Finset (Fin m)) (k := n-1) (by simpa only [card_univ,Fintype.card_fin] using sm)
    simp only [card_univ,Fintype.card_fin] at cnt
    have split := power_split (n := n) (m := m) (s := m) (k := s) (Nat.sub_le ..) le_rfl
    calc
      _ ≤ (4*2^m)*3^expn n m m s := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 4 cnt
      _ ≤ 3^loss n m s*3^expn n m m s := Nat.mul_le_mul_right _ (full_rate n big)
      _ = _ := by rw [←pow_add,Nat.add_comm,split]
  have cut : 4*(badCut n).card ≤ 3^(n*m) := by
    let sets := (univ : Finset (Fin m)).powersetCard s
    have setsCap : sets.card ≤ 2^m := by simpa using sets.card_le_univ
    have sums : (∑ S∈sets,(lowSet n S k).card) ≤ ∑ _S∈sets,2^m*3^expn n m s k := by
      apply sum_le_sum;intro S hs
      have sz := (mem_powersetCard.mp hs).2
      simpa only [sz,expn] using low_count (n := n) S (k := k) (sz ▸ ks)
    have cnt : (badCut n).card ≤ 2^m*(2^m*3^expn n m s k) :=
      card_biUnion_le.trans (sums.trans (by simpa using Nat.mul_le_mul_right (2^m*3^expn n m s k) setsCap))
    calc
      _ ≤ (4*2^m*2^m)*3^expn n m s k := by rw [Nat.mul_assoc,Nat.mul_assoc];exact Nat.mul_le_mul_left 4 cnt
      _ ≤ 3^loss n s k*3^expn n m s k := Nat.mul_le_mul_right _ (cut_rate n big)
      _ = _ := by rw [←pow_add,Nat.add_comm,power_split kn sm]
  have union := card_union_le (badFull n) (badCut n)
  have partition := card_sdiff_add_card_eq_card (subset_univ (badFull n ∪ badCut n))
  change (good n).card+(badFull n ∪ badCut n).card=univ.card at partition
  have total : (univ : Finset (Matrix n m)).card=3^(n*m) := by simp [Matrix,Vec,K,ZMod.card,pow_mul]
  rw [total] at partition
  change 3^(n*m) ≤ 2*(good n).card
  omega
theorem ranks {n : ℕ} {H : Matrix n (free n)} (ok : H∈good n) :
    n ≤ rank H univ ∧ ∀ S : Finset (Fin (free n)),S.card=n-1 → limit n < rank H S := by
  have avoid := (mem_sdiff.mp ok).2
  constructor
  · by_contra! lo;exact avoid (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  · intro S sz;by_contra! lo
    exact avoid (mem_union_right _ (mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,mem_filter.mpr ⟨mem_univ _,lo⟩⟩))
end PEqualNP.Outside.L_pcx_688_aux.Random

namespace PEqualNP.Outside.L_pcx_688_aux.Lin
open Random Finset
open scoped Classical
variable {I : Type} [Fintype I] {n : ℕ}
noncomputable def eval (A : I → Vec n) : (I → K) →ₗ[K] Vec n where
  toFun x := ∑ i,x i • A i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,smul_smul]
theorem atom [DecidableEq I] (A : I → Vec n) (i : I) : eval A (Pi.single i 1)=A i := by
  classical
  change (∑ j,(Pi.single i (1:K) : I → K) j • A j)=_
  rw [sum_eq_single i]
  · simp
  · intro j _ h;simp [Pi.single_eq_of_ne h]
  · simp
theorem expand {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → K) :
    (∑ i,x i • Pi.single i (1:K))=x := by
  funext j;simp [sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
noncomputable def image (A : I → Vec n) (S : Finset I) :=
  Submodule.span K (Set.range fun i : ↥S => A i)
theorem range_eval (A : I → Vec n) : LinearMap.range (eval A)=Submodule.span K (Set.range A) := by
  classical
  ext x
  exact (Submodule.mem_span_range_iff_exists_fun K).symm
theorem realize_part (A : I → Vec n) (S : Finset I) (v : image A S) :
    ∃ x : I → K,(∀ j,j∉S → x j=0) ∧ eval A x=v.val := by
  classical
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp v.property
  let x (i : I) := if h : i∈S then c ⟨i,h⟩ else 0
  refine ⟨x,fun j hj => dif_neg hj,?_⟩
  change (∑ i,x i • A i)=v.val
  rw [←hc]
  calc
    _ = ∑ i∈S,x i • A i := (sum_subset (subset_univ _) (fun i _ h => by simp [x,h])).symm
    _ = ∑ i : ↥S,c i • A i := by
      rw [←sum_attach S (fun i => x i • A i)]
      exact sum_congr rfl (fun i _ => by simp [x,i.property])
noncomputable def points (A : I → Vec n) := univ.filter (fun x : I → K => eval A x=0)
theorem point_mem (A : I → Vec n) (x : I → K) : x∈points A ↔ eval A x=0 := by simp [points]
theorem kernel_count (A : I → Vec n) (onto : Function.Surjective (eval A)) :
    (points A).card=3^(Fintype.card I-n) := by
  classical
  let E : ↥(points A) ≃ LinearMap.ker (eval A) := Equiv.subtypeEquivRight (fun x => (point_mem A x).trans LinearMap.mem_ker.symm)
  have rn : LinearMap.range (eval A)=⊤ := LinearMap.range_eq_top.mpr onto
  have dim := (eval A).finrank_range_add_finrank_ker
  rw [rn] at dim
  simp only [finrank_top,Module.finrank_pi,Fintype.card_fin] at dim
  have exp : Module.finrank K (LinearMap.ker (eval A))=Fintype.card I-n := by omega
  rw [←Fintype.card_coe,Fintype.card_congr E,Module.card_eq_pow_finrank (K := K),exp]
  simp [K]
theorem fiber_inj (A B J : I → Vec n) (rep : Fin n → I → K)
    (reps : ∀ i,eval J (rep i)=Pi.single i 1) (a : points A=points J) (b : points B=points J)
    (h : ∀ i,eval A (rep i)=eval B (rep i)) : A=B := by
  classical
  have all (x : I → K) : eval A x=eval B x := by
    let c := eval J x
    let y := ∑ i,c i • rep i
    have kill : eval J (x-y)=0 := by
      rw [map_sub,sub_eq_zero];dsimp only [y];rw [map_sum]
      simp only [map_smul,reps,expand];rfl
    have z (H : I → Vec n) (eq : points H=points J) : eval H x=eval H y := by
      apply sub_eq_zero.mp
      rw [←map_sub,←point_mem,eq,point_mem];exact kill
    rw [z A a,z B b]
    simp only [y,map_sum,map_smul,h]
  exact funext fun i => (atom A i).symm.trans ((all _).trans (atom B i))
end PEqualNP.Outside.L_pcx_688_aux.Lin

namespace PEqualNP.Outside.L_pcx_688_aux.Code
open Random Finset
open scoped Classical
variable {n : ℕ}
noncomputable def label (n : ℕ) (np : 0 < n) : Option (Fin (free n)) ≃ Fin (3*n) :=
  Fintype.equivFinOfCardEq (by simp only [Fintype.card_option,Fintype.card_fin];unfold free;omega)
noncomputable def col (np : 0 < n) (H : Matrix n (free n)) (j : Fin (3*n)) : Vec n :=
  ((label n np).symm j).elim (-∑ i,H i) H
theorem at_some (np : 0 < n) (H : Matrix n (free n)) (i : Fin (free n)) :
    col np H (label n np (some i))=H i := by simp [col]
theorem sums (np : 0 < n) (H : Matrix n (free n)) :
    Lin.eval (col np H) (fun _ => (1:K))=0 := by
  change (∑ i,(1:K) • col np H i)=0
  simp only [one_smul]
  rw [←(label n np).sum_comp,Fintype.sum_option]
  simp [col]
noncomputable def subsetCols (np : 0 < n) (S : Finset (Fin (3*n))) :=
  univ.filter (fun i : Fin (free n) => label n np (some i)∈S)
theorem subset_size (np : 0 < n) (S : Finset (Fin (3*n))) : S.card ≤ (subsetCols np S).card+1 := by
  let f (i : Fin (free n)) := label n np (some i)
  have cover : S ⊆ insert (label n np none) ((subsetCols np S).image f) := by
    intro j hj
    obtain ⟨u,rfl⟩ := (label n np).surjective j
    cases u with
    | none => exact mem_insert_self ..
    | some i => exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩)
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ ((subsetCols np S).image f).card+1 := card_insert_le ..
    _ ≤ _ := Nat.add_le_add_right card_image_le _
theorem lift_space (np : 0 < n) (H : Matrix n (free n)) (S : Finset (Fin (3*n))) :
    space H (subsetCols np S) ≤ Lin.image (col np H) S := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨label n np (some i.val),(mem_filter.mp i.property).2⟩,at_some np H _⟩
theorem ample (np : 0 < n) (H : Matrix n (free n)) (good : H∈Random.good n) (S : Finset (Fin (3*n))) (sz : n ≤ S.card) :
    limit n < Module.finrank K (Lin.image (col np H) S) := by
  have ct := subset_size np S
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (s := subsetCols np S) (n := n-1) (by omega)
  have low := (ranks good).2 T card
  exact low.trans_le (Submodule.finrank_mono ((space_mono H sub).trans (lift_space np H S)))
theorem onto (np : 0 < n) (H : Matrix n (free n)) (good : H∈Random.good n) : Function.Surjective (Lin.eval (col np H)) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have sub : space H univ ≤ LinearMap.range (Lin.eval (col np H)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨Pi.single (label n np (some i.val)) 1,(Lin.atom ..).trans (at_some np H i.val)⟩
  have a := (ranks good).1.trans (Submodule.finrank_mono sub)
  have b := Submodule.finrank_le (LinearMap.range (Lin.eval (col np H)))
  simpa [Vec] using b.antisymm (by simpa only [Module.finrank_pi,Fintype.card_fin] using a)
theorem cardinal (np : 0 < n) (H : Matrix n (free n)) (h : H∈good n) :
    (Lin.points (col np H)).card=3^(2*n) := by
  rw [Lin.kernel_count _ (onto np H h),Fintype.card_fin,show 3*n-n=2*n by omega]
noncomputable def fiber (np : 0 < n) (P : Finset (Vec (3*n))) :=
  (good n).filter (fun H => Lin.points (col np H)=P)
theorem fiber_size (np : 0 < n) (P : Finset (Vec (3*n))) : (fiber np P).card ≤ 3^(n*n) := by
  classical
  by_cases none : (fiber np P).Nonempty
  · obtain ⟨J,hJ⟩ := none
    obtain ⟨jgood,pointsJ⟩ := mem_filter.mp hJ
    choose rep hreps using fun i : Fin n => onto np J jgood (Pi.single i 1)
    let key (H : ↥(fiber np P)) (i : Fin n) := Lin.eval (col np H.val) (rep i)
    have inj : Function.Injective key := by
      intro H B eq
      have cols := Lin.fiber_inj (col np H.val) (col np B.val) (col np J) rep hreps
        ((mem_filter.mp H.property).2.trans pointsJ.symm) ((mem_filter.mp B.property).2.trans pointsJ.symm) (congrFun eq)
      apply Subtype.ext;funext i
      simpa only [at_some] using congrFun cols (label n np (some i))
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Vec,K,ZMod.card,pow_mul] using Fintype.card_le_of_injective key inj
  · simp [not_nonempty_iff_eq_empty.mp none]
end PEqualNP.Outside.L_pcx_688_aux.Code

namespace PEqualNP.Outside.L_pcx_688_aux.Price
open Finset Random
open scoped Classical
def ticket (n : ℕ) := n^2/100
theorem log_bound (n : ℕ) (big : 100000 ≤ n) : Nat.log 2 (3*n+1) ≤ n/1000 := by
  have lin (k : ℕ) (hk : 100 ≤ k) : 3000*(k+1)+1 ≤ 2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ];omega
  have a := lin (n/1000) (by omega)
  have b : 3*n+1 ≤ 2^(n/1000) := by omega
  exact (Nat.log_mono_right b).trans_eq (Nat.log_pow (by decide) _)
set_option maxHeartbeats 2000000 in
theorem enough (n : ℕ) (big : 100000 ≤ n) :
    2*(2^(12*(1+ticket n+(3*n)*(1+Nat.log 2 (3*n+1))))*3^(n*n)) < 3^(n*free n) := by
  let L := 12*(1+ticket n+(3*n)*(1+Nat.log 2 (3*n+1)))
  have log := log_bound n big
  have p1 := Nat.mul_le_mul_left n log
  have p2 := Nat.mul_le_mul_left n (Nat.div_mul_le_self n 1000)
  have t : ticket n*100 ≤ n*n := by rw [←pow_two];exact Nat.div_mul_le_self (n^2) 100
  have nn := Nat.mul_le_mul_left n big
  have cap : 1+L+n*n < n*free n := by
    have base : free n+1=3*n := by unfold free;omega
    have mul := congrArg (fun x => n*x) base
    dsimp only [L];nlinarith only [p1,p2,t,nn,mul,big]
  calc
    _ ≤ 3^1*(3^L*3^(n*n)) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) L))
    _ = 3^(1+L+n*n) := by rw [pow_add,pow_add,Nat.mul_assoc]
    _ < _ := Nat.pow_lt_pow_right (by decide) cap
theorem expensive (n : ℕ) (big : 100000 ≤ n) (np : 0 < n) :
    ∃ H∈good n,¬Descriptions.fitsP (3*n) (ticket n) (Lin.points (Code.col np H)) := by
  classical
  by_contra! all
  let fit := @Finset.filter (Finset (Descriptions.W (3*n))) (Descriptions.fitsP (3*n) (ticket n)) (Classical.decPred _) univ
  have sub : good n ⊆ fit.biUnion (Code.fiber np) := by
    intro H h
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,all H h⟩,mem_filter.mpr ⟨h,rfl⟩⟩
  have sum := sum_le_sum (s := fit) (fun P _ => Code.fiber_size np P)
  simp only [sum_const,nsmul_eq_mul] at sum
  have size := (card_le_card sub).trans (card_biUnion_le.trans (sum.trans (Nat.mul_le_mul_right _ (Descriptions.main_bound (3*n) (ticket n)))))
  exact (enough n big).not_ge ((density n big).trans (Nat.mul_le_mul_left 2 size))
end PEqualNP.Outside.L_pcx_688_aux.Price

namespace PEqualNP.Outside.L_pcx_688_aux.Measure

open BigOperators

abbrev C := ZMod 3

noncomputable def solutions {A : Type} [Fintype A] (p : A → Prop) : Finset A := by
  classical
  exact Finset.univ.filter p

noncomputable def count {A : Type} [Fintype A] (p : A → Prop) : Nat := (solutions p).card

theorem mem_solutions {A : Type} [Fintype A] (p : A → Prop) (a : A) :
    a ∈ solutions p ↔ p a := by
  classical
  simp [solutions]

theorem count_congr {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    {p : A → Prop} {q : B → Prop} (h : ∀ a, p a ↔ q (e a)) : count p = count q := by
  let f : (solutions p : Type) ≃ (solutions q : Type) :=
    { toFun := fun a => ⟨e a.val, (mem_solutions _ _).mpr ((h a.val).mp ((mem_solutions _ _).mp a.property))⟩
      invFun := fun b => ⟨e.symm b.val, (mem_solutions _ _).mpr ((h _).mpr (by
        simpa only [Equiv.apply_symm_apply] using (mem_solutions _ _).mp b.property))⟩
      left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
  simpa only [count, Fintype.card_coe] using Fintype.card_congr f

theorem count_prod {A B : Type} [Fintype A] [Fintype B] (p : A → Prop) (q : B → Prop) :
    count (fun x : A × B => p x.1 ∧ q x.2) = count p * count q := by
  let S := solutions p
  let T := solutions q
  let U := solutions (fun x : A × B => p x.1 ∧ q x.2)
  let e : (U : Type) ≃ Prod (↥S) (↥T) :=
    { toFun := fun a => ⟨⟨a.val.1,(mem_solutions _ _).mpr ((mem_solutions _ _).mp a.property).1⟩,
                         ⟨a.val.2,(mem_solutions _ _).mpr ((mem_solutions _ _).mp a.property).2⟩⟩
      invFun := fun a => ⟨(a.1.val,a.2.val),(mem_solutions _ _).mpr
        ⟨(mem_solutions _ _).mp a.1.property,(mem_solutions _ _).mp a.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [U, S, T, count, Fintype.card_coe, Fintype.card_prod] using Fintype.card_congr e

theorem count_split {A B : Type} [Fintype A] [Fintype B] (p : A → B → Prop) :
    count (fun x : A × B => p x.1 x.2) = ∑ a : A, count (p a) := by
  classical
  let e : (solutions (fun x : A × B => p x.1 x.2) : Type) ≃
      Σ a : A, (solutions (p a) : Type) :=
    { toFun := fun x =>
        have h := (mem_solutions (fun x : A × B => p x.1 x.2) x.val).mp x.property
        ⟨x.val.1, x.val.2, (mem_solutions (p x.val.1) x.val.2).mpr h⟩
      invFun := fun x =>
        ⟨(x.1,x.2.val),(mem_solutions (fun x : A × B => p x.1 x.2) (x.1,x.2.val)).mpr
          ((mem_solutions (p x.1) x.2.val).mp x.2.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [count, Fintype.card_coe, Fintype.card_sigma] using Fintype.card_congr e

theorem count_zero {A : Type} [Fintype A] {p : A → Prop} (h : ∀ a, ¬p a) : count p = 0 := by
  have eq : solutions p = ∅ := by
    ext a
    simp [mem_solutions, h a]
  simp [count, eq]

theorem count_filter {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    count p = (Finset.univ.filter p).card := by
  have eq : solutions p = Finset.univ.filter p := by
    ext a
    simp [mem_solutions]
  rw [count, eq]

end PEqualNP.Outside.L_pcx_688_aux.Measure

namespace PEqualNP.Outside.L_pcx_688_aux.Measure
open Finset
open scoped Classical
variable {V : Type} [Fintype V] (B : Finset V) (f : V → Prop)
abbrev Left := {v : V // v∉B ∧ f v}
abbrev Right := {v : V // v∉B ∧ ¬ f v}
noncomputable def join (z : ↥B → C) (l : Left B f → C) (r : Right B f → C) (v : V) :=
  if h : v∈B then z ⟨v,h⟩ else if g : f v then l ⟨v,h,g⟩ else r ⟨v,h,g⟩
noncomputable def parts : (V → C) ≃ (↥B → C) × ((Left B f → C) × (Right B f → C)) where
  toFun p := (fun i => p i.val,fun i => p i.val,fun i => p i.val)
  invFun u := join B f u.1 u.2.1 u.2.2
  left_inv p := by funext v;by_cases a : v∈B <;> by_cases b : f v <;> simp [join,a,b]
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · simp [join,i.property]
    · simp [join,i.property.1,i.property.2]
    · simp [join,i.property.1,i.property.2]
def Proper (G : SimpleGraph V) (p : V → C) := ∀ v u,G.Adj v u → p v≠p u
def localOK (G : SimpleGraph V) (use : V → Prop) (p : V → C) :=
  ∀ v u,use v → use u → G.Adj v u → p v≠p u
variable {t a : ℕ}
abbrev Vert (t a : ℕ) := Fin t ⊕ Fin a
abbrev W (t : ℕ) := Fin t → C
noncomputable def mix (S : Finset (Fin t)) (x y : W t) (i : Fin t) := if i∈S then x i else y i
noncomputable def extensions (G : SimpleGraph (Vert t a)) (x : W t) := count (fun h : Fin a → C => Proper G (Sum.elim x h))
theorem all_count (G : SimpleGraph (Vert t a)) (x : W t) : extensions G x=count (fun p : Vert t a → C => (∀ i,p (.inl i)=x i) ∧ Proper G p) := by
  classical
  let A := solutions (fun h : Fin a → C => Proper G (Sum.elim x h))
  let B := solutions (fun p : Vert t a → C => (∀ i,p (.inl i)=x i) ∧ Proper G p)
  let e : ↥A ≃ ↥B := {
    toFun h := ⟨Sum.elim x h.val,(mem_solutions ..).mpr ⟨fun _ => rfl,(mem_solutions (fun h : Fin a → C => Proper G (Sum.elim x h)) _).mp h.property⟩⟩
    invFun p := ⟨fun i => p.val (.inr i),(mem_solutions ..).mpr (by
      have ⟨pins,ok⟩ := (mem_solutions (fun p : Vert t a → C => (∀ i,p (.inl i)=x i) ∧ Proper G p) _).mp p.property
      have eq : Sum.elim x (fun i => p.val (.inr i))=p.val := by funext v;cases v with | inl i => exact (pins i).symm | inr i => rfl
      exact eq.symm ▸ ok)⟩
    left_inv h := rfl
    right_inv p := by
      apply Subtype.ext;funext v;cases v with
      | inl i => exact ((mem_solutions (fun p : Vert t a → C => (∀ i,p (.inl i)=x i) ∧ Proper G p) _).mp p.property).1 i |>.symm
      | inr => rfl }
  simpa only [extensions,count,A,B,Fintype.card_coe] using Fintype.card_congr e
theorem factor (G : SimpleGraph (Vert t a)) (B : Finset (Vert t a)) (S : Finset (Fin t)) (sep : Tree.sep G B S) :
    ∃ (A : W t → W B.card → ℕ) (E : W B.card → W t → ℕ),∀ x y,extensions G (mix S x y)=∑ z,A x z*E z y := by
  classical
  obtain ⟨f,pins,separate⟩ := sep
  let lv (v : Vert t a) := v∈B ∨ f v
  let rv (v : Vert t a) := v∈B ∨ ¬ f v
  let left (x : W t) (z : ↥B → C) (l : Left B f → C) :=
    (∀ i∈S,join B f z l 0 (.inl i)=x i) ∧ localOK G lv (join B f z l 0)
  let right (y : W t) (z : ↥B → C) (r : Right B f → C) :=
    (∀ i∉S,join B f z 0 r (.inl i)=y i) ∧ localOK G rv (join B f z 0 r)
  let iso : (↥B → C) ≃ W B.card := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).arrowCongr (Equiv.refl _)
  refine ⟨fun x z => count (left x (iso.symm z)),fun z y => count (right y (iso.symm z)),?_⟩
  intro x y
  have both (z : ↥B → C) (l : Left B f → C) (r : Right B f → C) :
      ((∀ i,join B f z l r (.inl i)=mix S x y i) ∧ Proper G (join B f z l r)) ↔ left x z l ∧ right y z r := by
    have le (v : Vert t a) (h : lv v) : join B f z l r v=join B f z l 0 v := by
      by_cases b : v∈B
      · simp [join,b]
      · simp [join,b,h.resolve_left b]
    have ri (v : Vert t a) (h : rv v) : join B f z l r v=join B f z 0 r v := by
      by_cases b : v∈B
      · simp [join,b]
      · simp [join,b,h.resolve_left b]
    constructor
    · rintro ⟨pin,ok⟩
      constructor
      · refine ⟨fun i h => ?_,fun v u hv hu edge => ?_⟩
        · rw [←le _ (.inr ((pins i).mpr h)),pin,mix,if_pos h]
        · rw [←le v hv,←le u hu];exact ok _ _ edge
      · refine ⟨fun i h => ?_,fun v u hv hu edge => ?_⟩
        · rw [←ri _ (.inr (fun f => h ((pins i).mp f))),pin,mix,if_neg h]
        · rw [←ri v hv,←ri u hu];exact ok _ _ edge
    · rintro ⟨⟨xl,lg⟩,⟨yr,rg⟩⟩
      constructor
      · intro i;by_cases hi : i∈S
        · rw [le _ (.inr ((pins i).mpr hi)),xl i hi,mix,if_pos hi]
        · rw [ri _ (.inr (fun fi => hi ((pins i).mp fi))),yr i hi,mix,if_neg hi]
      · intro v u edge
        have cases : (lv v ∧ lv u) ∨ (rv v ∧ rv u) := by
          have ab := separate v u edge
          have ba := separate u v edge.symm
          unfold lv rv;tauto
        rcases cases with ⟨a,b⟩|⟨a,b⟩
        · rw [le _ a,le _ b];exact lg v u a b edge
        · rw [ri _ a,ri _ b];exact rg v u a b edge
  let pred (u : (↥B → C) × ((Left B f → C) × (Right B f → C))) := left x u.1 u.2.1 ∧ right y u.1 u.2.2
  rw [all_count]
  calc
    _ = count pred := by
      apply count_congr (parts B f);intro c
      let u := parts B f c
      have eq : join B f u.1 u.2.1 u.2.2=c := (parts B f).symm_apply_apply _
      rw [←eq]
      change _ ↔ pred ((parts B f) ((parts B f).symm u))
      rw [Equiv.apply_symm_apply];exact both u.1 u.2.1 u.2.2
    _ = ∑ z : ↥B → C,count (left x z)*count (right y z) := by
      rw [show count pred=∑ z,count (fun lr : (Left B f → C) × (Right B f → C) => left x z lr.1 ∧ right y z lr.2) from count_split (fun z (lr : (Left B f → C) × (Right B f → C)) => left x z lr.1 ∧ right y z lr.2)]
      simp_rw [count_prod]
    _ = _ := by simpa using iso.sum_comp (fun z => count (left x (iso.symm z))*count (right y (iso.symm z)))
end PEqualNP.Outside.L_pcx_688_aux.Measure

namespace PEqualNP.Outside.L_pcx_688_aux.Communication
abbrev C := ZMod 3
abbrev W (d : ℕ) := Fin d → C
end PEqualNP.Outside.L_pcx_688_aux.Communication
namespace PEqualNP.Outside.L_pcx_688_aux.Communication
open Finset
open scoped Classical
theorem diagonal_rank {X Z : Type} [Fintype X] [Fintype Z] (A : X → Z → ℚ) (B : Z → X → ℚ)
    (nz : ∀ x,(∑ z,A x z*B z x)≠0) (off : ∀ x y,x≠y → (∑ z,A x z*B z y)=0) :
    Fintype.card X ≤ Fintype.card Z := by
  classical
  have li : LinearIndependent ℚ A := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have col (z : Z) : ∑ x,c x*A x z=0 := by
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc z
    have all : ∑ x,c x*(∑ z,A x z*B z j)=0 := by
      simp_rw [Finset.mul_sum]
      rw [sum_comm];simp_rw [←mul_assoc,←sum_mul,col];simp
    rw [sum_eq_single j] at all
    · exact (mul_eq_zero.mp all).resolve_right (nz j)
    · intro b _ ne;rw [off b j ne,mul_zero]
    · simp
  simpa [Module.finrank_pi] using li.fintype_card_le_finrank
theorem polynomial_bound {X Z : Type} [Fintype X] [Fintype Z] (A : X → Z → ℕ) (B : Z → X → ℕ)
    (f : X → X → ℕ) (factor : ∀ x y,f x y=∑ z,A x z*B z y) (k : ℕ)
    (diag : ∀ x,k ≤ f x x) (off : ∀ x y,x≠y → f x y < k) :
    Fintype.card X ≤ (Fintype.card Z+1)^k := by
  classical
  let a (i : Fin k) (x : X) (z : Option Z) : ℚ := z.elim (-(i.val:ℚ)) (fun j => A x j)
  let b (y : X) (z : Option Z) : ℚ := z.elim 1 (fun j => B j y)
  let P (x y : X) := ∏ i : Fin k,((f x y:ℚ)-i.val)
  let U (x : X) (g : Fin k → Option Z) := ∏ i,a i x (g i)
  let V (g : Fin k → Option Z) (y : X) := ∏ i,b y (g i)
  have term (i : Fin k) (x y : X) : (f x y:ℚ)-i.val=∑ z,a i x z*b y z := by
    rw [Fintype.sum_option]
    simp only [a,b,Option.elim_none,Option.elim_some,mul_one]
    rw [factor];push_cast;ring
  have fac (x y : X) : P x y=∑ g,U x g*V g y := by
    dsimp only [P]
    simp_rw [term]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro g _
    exact prod_mul_distrib
  have rank := diagonal_rank U V (fun x => by
    rw [←fac]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact sub_ne_zero.mpr (by exact_mod_cast (i.isLt.trans_le (diag x)).ne'))
    (fun x y ne => by
      rw [←fac];let i : Fin k := ⟨_,off x y ne⟩
      exact Finset.prod_eq_zero (i := i) (mem_univ _) (sub_self _))
  simpa using rank
theorem ratio_lower {n h D B : ℕ} (dp : 0 < D) (db : D ≤ B) (f : (Fin n → ZMod 3) → (Fin n → ZMod 3) → ℕ)
    (A : (Fin n → ZMod 3) → (Fin h → ZMod 3) → ℕ) (E : (Fin h → ZMod 3) → (Fin n → ZMod 3) → ℕ)
    (eq : ∀ x y,f x y=∑ z,A x z*E z y) (diag : ∀ x,8*D ≤ 4*f x x+D)
    (off : ∀ x y,x≠y → 4*f x y ≤ 5*D) : n/B ≤ 3*(h+1) := by
  let k := 5*D/4+1
  have rank := polynomial_bound A E f eq k (fun x => by have := diag x;dsimp [k];omega)
    (fun x y ne => by have := off x y ne;dsimp [k];omega)
  simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin] at rank
  have base : 3^h+1 ≤ (3:ℕ)^(h+1) := by rw [pow_succ];have : 0 < (3:ℕ)^h := pow_pos (by decide) _;omega
  have bound := rank.trans (Nat.pow_le_pow_left base k)
  rw [←pow_mul] at bound
  have lim := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 3)).mp bound
  have scale : k ≤ 3*B := by dsimp [k];omega
  have q := Nat.mul_le_mul_left (h+1) scale
  apply Nat.div_le_of_le_mul
  nlinarith
end PEqualNP.Outside.L_pcx_688_aux.Communication
namespace PEqualNP.Outside.L_pcx_688_aux.Communication
open Finset
open scoped Classical
variable {n h : ℕ}
theorem pack_lower (A : W n → W h → ℝ) (B : W h → W n → ℝ) (R : W n → W n → ℝ)
    (factor : ∀ x y,R x y=∑ z,A x z*B z y)
    (global : ∀ x y,3/2 ≤ R x y ∧ R x y ≤ 9/2)
    (diag : ∀ x,7/2 ≤ R x x) (off : ∀ x y,x≠y → R x y ≤ 5/2) :
    Nat.log 3 (n+1) ≤ h+2 := by
  classical
  let generators : Option (W h) → (W n → ℝ) := fun k => k.elim (fun _ => 1) B
  let V := Submodule.span ℝ (Set.range generators)
  have memB (z : W h) : B z∈V := Submodule.subset_span ⟨some z,rfl⟩
  have mem1 : (fun _ : W n => (1:ℝ))∈V := Submodule.subset_span ⟨none,rfl⟩
  let center (x : W n) : W n → ℝ := fun y => R x y-3
  have centered (x : W n) : center x∈V := by
    have eq : center x = (∑ z,A x z • B z) - (3:ℝ) • (fun _ => (1:ℝ)) := by
      funext y
      simp [center,factor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [eq]
    exact V.sub_mem (V.sum_mem fun z _ => V.smul_mem _ (memB z)) (V.smul_mem _ mem1)
  let c (x : W n) : V := ⟨center x,centered x⟩
  have radius (x : W n) : ‖c x‖ ≤ 2 := by
    change ‖center x‖ ≤ 2
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro y
    obtain ⟨lo,hi⟩ := global x y
    change |R x y-3| ≤ 2
    rw [abs_le];constructor <;> linarith
  have sep (x y : W n) (ne : x≠y) : 1 ≤ ‖c x-c y‖ := by
    have lo := diag x
    have hi := off y x ne.symm
    have q : 1 ≤ ‖(center x-center y) x‖ := by
      change 1 ≤ |(R x x-3)-(R y x-3)|
      exact (show (1:ℝ) ≤ (R x x-3)-(R y x-3) by linarith).trans (le_abs_self _)
    exact q.trans (norm_le_pi_norm _ x)
  have inj : Function.Injective c := by
    intro x y eq
    by_contra ne
    have z := sep x y ne
    rw [eq,sub_self,norm_zero] at z
    norm_num at z
  have pack := Besicovitch.card_le_of_separated (univ.image c)
    (by intro v hv;obtain ⟨x,_,rfl⟩ := mem_image.mp hv;exact radius x)
    (by intro v hv w hw ne;obtain ⟨x,_,rfl⟩ := mem_image.mp hv;obtain ⟨y,_,rfl⟩ := mem_image.mp hw;exact sep x y (fun e => ne (congrArg c e)))
  have dim : Module.finrank ℝ V ≤ 3^h+1 := by simpa [W,V,Set.finrank,C,ZMod.card] using (finrank_range_le_card (R := ℝ) generators)
  have num : 3^n ≤ (5:ℕ)^(3^h+1) := by
    have aux := pack.trans (Nat.pow_le_pow_right (by decide) dim)
    simpa [Finset.card_image_of_injective _ inj,W,C,ZMod.card] using aux
  have bound := num.trans (Nat.pow_le_pow_left (by decide : 5 ≤ (3:ℕ)^2) (3^h+1))
  rw [←pow_mul] at bound
  have lo := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 3)).mp bound
  have p : 0 < (3:ℕ)^h := pow_pos (by decide) _
  apply (Nat.log_le_clog _ _).trans
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  norm_num
  omega
end PEqualNP.Outside.L_pcx_688_aux.Communication

namespace PEqualNP.Outside.L_pcx_688_aux.Communication
open Finset
open scoped Classical
noncomputable def target {n : ℕ} (x y : W n) : ℕ := if x=y then 2 else 1
theorem log_factor {n h D : ℕ} (pos : 0 < D) (f : W n → W n → ℕ)
    (A₀ : W n → W h → ℕ) (B₀ : W h → W n → ℕ) (factor : ∀ x y,f x y=∑ z,A₀ x z*B₀ z y)
    (approx : ∀ x y,4*f x y ≤ 4*(D*target x y)+D ∧ 4*(D*target x y) ≤ 4*f x y+D) :
    Nat.log 3 (n+1) ≤ h+2 := by
  let A (x : W n) (z : W h) : ℝ := A₀ x z
  let B (z : W h) (y : W n) : ℝ := B₀ z y
  have dpos : (0:ℝ) < D := by exact_mod_cast pos
  have realEq (x y : W n) : (f x y:ℝ)=∑ z,A x z*B z y := by dsimp only [A,B];exact_mod_cast factor x y
  let R (x y : W n) := 2*(f x y:ℝ)/(D:ℝ)
  have l (x y : W n) : 2*(target x y:ℝ)-1/2 ≤ R x y := by
    apply (le_div_iff₀ dpos).mpr
    have b : 4*((D:ℝ)*(target x y:ℝ)) ≤ 4*(f x y:ℝ)+D := by exact_mod_cast (approx x y).2
    linarith
  have u (x y : W n) : R x y ≤ 2*(target x y:ℝ)+1/2 := by
    apply (div_le_iff₀ dpos).mpr
    have b : 4*(f x y:ℝ) ≤ 4*((D:ℝ)*(target x y:ℝ))+D := by exact_mod_cast (approx x y).1
    linarith
  apply pack_lower (fun x z => (2/(D:ℝ))*A x z) B R
  · intro x y;unfold R;rw [realEq]
    simp only [mul_assoc,←Finset.mul_sum]
    ring
  · intro x y
    have lo := l x y
    have hi := u x y
    by_cases eq : x=y
    · subst y;norm_num [target] at lo hi ⊢;exact ⟨by linarith,by linarith⟩
    · norm_num [target,eq] at lo hi ⊢;exact ⟨by linarith,by linarith⟩
  · intro x;have lo := l x x;norm_num [target] at lo ⊢;linarith
  · intro x y ne;have hi := u x y;norm_num [target,ne] at hi ⊢;linarith

end PEqualNP.Outside.L_pcx_688_aux.Communication

namespace PEqualNP.Outside.L_pcx_688_aux.Width
open Finset Random Measure
open scoped Classical
variable {n a : ℕ}
theorem footprint {d D w : ℕ} (dp : 0 < D) (nd : n ≤ 2*d) (log : Nat.log 3 (d+1) ≤ w+2)
    (ratio : d/D ≤ 3*(w+1)) : 1+Nat.log 3 (n+1)+n/D ≤ 12*(w+1) := by
  have l := Nat.log_mono_right (b := 3) (show n+1 ≤ (d+1)*3 by omega)
  rw [Nat.log_mul_base (by decide) (by omega)] at l
  have gap : d < (d/D+1)*D := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
  have g : n/D < (d/D+1)*2 := by
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    nlinarith only [nd,gap]
  omega
theorem cross (np : 0 < n) (H : Matrix n (free n)) (ok : H∈good n) (G : SimpleGraph (Vert (3*n) a))
    (S : Finset (Fin (3*n))) (left : n ≤ S.card) (right : S.card ≤ 2*n) (B : Finset (Vert (3*n) a))
    (sep : Tree.sep G B S) {D : ℕ} (dp : 0 < D)
    (approx : ∀ x,let F := extensions G x;let t := if Lin.eval (Code.col np H) x=0 then 2*D else D
                   4*F ≤ 4*t+D ∧ 4*t ≤ 4*F+D) :
    1+Nat.log 3 (n+1)+n/D ≤ 12*(B.card+1) := by
  classical
  let col := Code.col np H
  let A := Lin.image col S
  let T := univ \ S
  let E := Lin.image col T
  let V := A ⊓ E
  let d := Module.finrank K V
  have szT : T.card=3*n-S.card := by rw [show T.card=univ.card-S.card from card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]
  have ldim : limit n < Module.finrank K A := Code.ample np H ok S left
  have rdim : limit n < Module.finrank K E := Code.ample np H ok T (by omega)
  have ndim : n ≤ 2*d := by
    have sup : Module.finrank K (A ⊔ E : Submodule K (Vec n)) ≤ n := by simpa only [Module.finrank_pi,Fintype.card_fin] using Submodule.finrank_le (A ⊔ E)
    have eq : Module.finrank K (A ⊔ E : Submodule K (Vec n))+d=Module.finrank K A+Module.finrank K E := Submodule.finrank_sup_add_finrank_inf_eq _ _
    unfold limit at ldim rdim;omega
  let iso : Vec d ≃ₗ[K] V := (Module.finBasis K V).equivFun.symm
  let val (u : Vec d) : Vec n := (iso u).val
  choose l ls lEq using fun u : Vec d => Lin.realize_part col S (⟨val u,(iso u).property.1⟩ : A)
  choose r rs rEq using fun u : Vec d => Lin.realize_part col T (⟨val u,(iso u).property.2⟩ : E)
  have mixed (u v : Vec d) : mix S (l u) (-r v)=l u-r v := by
    funext i
    by_cases hi : i∈S
    · have no : i∉T := fun e => (mem_sdiff.mp e).2 hi
      simp [mix,hi,rs v i no]
    · simp [mix,hi,ls u i hi]
  have member (u v : Vec d) : Lin.eval col (mix S (l u) (-r v))=0 ↔ u=v := by
    rw [mixed,map_sub,sub_eq_zero,lEq,rEq]
    exact ⟨fun h => iso.injective (Subtype.ext h),fun h => h ▸ rfl⟩
  let f (u v : Vec d) := extensions G (mix S (l u) (-r v))
  obtain ⟨K₁,K₂,factor⟩ := Measure.factor G B S sep
  have fact (u v : Vec d) : f u v=∑ z,K₁ (l u) z*K₂ z (-r v) := factor _ _
  have good (u v : Vec d) : 4*f u v ≤ 4*(D*Communication.target u v)+D ∧ 4*(D*Communication.target u v) ≤ 4*f u v+D := by
    have h := approx (mix S (l u) (-r v))
    change 4*f u v ≤ 4*(if Lin.eval col _=0 then 2*D else D)+D ∧ 4*(if Lin.eval col _=0 then 2*D else D) ≤ 4*f u v+D at h
    by_cases same : u=v
    · simpa only [if_pos ((member u v).mpr same),Communication.target,if_pos same,Nat.mul_comm D 2] using h
    · simpa only [if_neg (fun hv => same ((member u v).mp hv)),Communication.target,if_neg same,mul_one] using h
  have log := Communication.log_factor dp f (fun u => K₁ (l u)) (fun z v => K₂ z (-r v)) fact good
  have ratio := Communication.ratio_lower dp le_rfl f (fun u => K₁ (l u)) (fun z v => K₂ z (-r v)) fact
    (fun u => by have h := (good u u).2;simp [Communication.target] at h;omega)
    (fun u v ne => by have h := (good u v).1;simp [Communication.target,ne] at h;omega)
  exact footprint dp ndim log ratio
end PEqualNP.Outside.L_pcx_688_aux.Width

namespace PEqualNP.Outside.L_pcx_688_aux.Code
open Random Finset
open scoped Classical
noncomputable def simple (n : ℕ) : Matrix n (free n) := fun i => if h : i.val < n then Pi.single (⟨i.val,h⟩ : Fin n) 1 else 0
theorem simple_onto {n : ℕ} (np : 0 < n) : Function.Surjective (Lin.eval (col np (simple n))) := by
  classical
  let A := col np (simple n)
  have axes (i : Fin n) : Pi.single i (1:K)∈LinearMap.range (Lin.eval A) := by
    have f : n ≤ free n := by unfold free;omega
    let j : Fin (free n) := Fin.castLE f i
    refine ⟨Pi.single (label n np (some j)) 1,?_⟩
    rw [Lin.atom]
    change col np (simple n) (label n np (some j))=_
    rw [at_some];simp [simple,j,i.isLt]
  apply LinearMap.range_eq_top.mp
  apply top_unique
  intro v _
  rw [←Lin.expand v]
  exact (LinearMap.range (Lin.eval A)).sum_mem (fun i _ => (LinearMap.range (Lin.eval A)).smul_mem _ (axes i))
theorem simple_card {n : ℕ} (np : 0 < n) : (Lin.points (col np (simple n))).card=3^(2*n) := by
  rw [Lin.kernel_count _ (simple_onto np),Fintype.card_fin,show 3*n-n=2*n by omega]
end PEqualNP.Outside.L_pcx_688_aux.Code

open PEqualNP.Outside.L_pcx_688_aux
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_pcx_688 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
  let W := Fin (3*n) → ZMod 3
  ∃ U : Submodule (ZMod 3) W, (fun _ => (1 : ZMod 3)) ∈ U ∧
    (Finset.univ.filter (fun x : W => x ∈ U)).card = 3 ^ (2*n) ∧
    ∀ (a m w D : ℕ) (G : SimpleGraph (Fin (3*n) ⊕ Fin a))
        (parent : Fin (m+1) → Fin (m+1)) (bag : Fin (m+1) → Finset (Fin (3*n) ⊕ Fin a)),
      (∀ j, j ≠ 0 → parent j < j) → 0 < D → (∀ j, (bag j).card ≤ w) →
      (∀ v, ∃! j, v ∈ bag j ∧ (j = 0 ∨ v ∉ bag (parent j))) →
      (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) →
      (∀ x : W,
        let F := (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
          let c := Sum.elim x y
          ∀ v u, G.Adj v u → c v ≠ c u)).card
        let d := if x ∈ U then 2*D else D
        4*F ≤ 4*d+D ∧ 4*d ≤ 4*F+D) →
      n^2 ≤ C*(1+3*n+a+G.edgeFinset.card)*(1+Nat.log 2 (w+1)) ∧
      1+Nat.log 3 (n+1)+n/D ≤ C*(w+1)) := by
  classical
  refine ⟨1000000,by decide,?_⟩
  intro n np W
  have pick : ∃ H : Random.Matrix n (Random.free n),(Lin.points (Code.col np H)).card=3^(2*n) ∧
      (n<100000 ∨ H∈Random.good n ∧ ¬Descriptions.fitsP (3*n) (Price.ticket n) (Lin.points (Code.col np H))) := by
    by_cases big : 100000 ≤ n
    · obtain ⟨H,h,price⟩ := Price.expensive n big np
      exact ⟨H,Code.cardinal np H h,Or.inr ⟨h,price⟩⟩
    · exact ⟨Code.simple n,Code.simple_card np,Or.inl (by omega)⟩
  obtain ⟨H,card,either⟩ := pick
  let col := Code.col np H
  let U := LinearMap.ker (Lin.eval col)
  refine ⟨U,Code.sums np H,?_,?_⟩
  · refine Eq.trans ?_ card
    apply congrArg Finset.card
    ext x
    simp only [Lin.points,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  · intro a m w D G par bags dec dp cap owner edge app
    let V := 1+3*n+a+G.edgeFinset.card
    let q := 1+Nat.log 2 (w+1)
    have qpos : 1 ≤ q := by dsimp [q];omega
    have smallPrice (h : n<100000) : n^2 ≤ 1000000*V*q := by
      have high : n ≤ V := by dsimp [V];omega
      have basic := Nat.mul_le_mul (show n ≤ 1000000 by omega) high
      exact (by simpa only [pow_two] using basic : n^2 ≤ 1000000*V).trans (by simpa using Nat.mul_le_mul_left (1000000*V) qpos)
    rcases either with sm|⟨ok,price⟩
    · refine ⟨smallPrice sm,?_⟩
      have log := Nat.log_le_self 3 (n+1)
      have div := Nat.div_le_self n D
      omega
    · have approx (x : W) :
          let F := Measure.extensions G x;let d := if Lin.eval col x=0 then 2*D else D
          4*F ≤ 4*d+D ∧ 4*d ≤ 4*F+D := by
        have f := app x
        have countEq : Measure.extensions G x=(Finset.univ.filter (fun y : Fin a → ZMod 3 => ∀ v u,G.Adj v u → Sum.elim x y v≠Sum.elim x y u)).card := by
          unfold Measure.extensions Measure.count Measure.solutions Measure.Proper
          apply congrArg Finset.card;ext y;simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        rw [countEq]
        change _ ∧ _ at f
        convert f using 5 <;> first | rfl | (ext y;simp only [Finset.mem_univ,Finset.mem_filter,true_and])
      have notSmall : Price.ticket n < V*q := by
        by_contra! cheap
        apply price
        refine ⟨a,m,w,D,G,par,bags,dec,dp,?_,cap,owner,edge,?_⟩
        · rw [Descriptions.edgeCard_eq G];exact cheap
        · intro x
          have cnt : Descriptions.colCount G x=Measure.extensions G x := by
            unfold Descriptions.colCount Measure.extensions Measure.count Measure.solutions Measure.Proper
            apply congrArg Finset.card;ext y;simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          have e : x∈Lin.points (Code.col np H) ↔ Lin.eval col x=0 := Lin.point_mem _ _
          simpa only [cnt,e] using approx x
      have sizeBound : n^2 ≤ 1000000*V*q := by
        have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < 100)).mp (show n^2/100 < V*q from notSmall)
        have le := Nat.mul_le_mul_left (V*q) (by decide : 100 ≤ 1000000)
        nlinarith
      obtain ⟨j,S,ls,rs,sep⟩ := Tree.balanced_cut np G dec (Tree.owners owner) edge
      refine ⟨sizeBound,?_⟩
      have b := Width.cross np H ok G S ls rs (bags j) sep dp approx
      exact b.trans (by have := cap j;omega)

