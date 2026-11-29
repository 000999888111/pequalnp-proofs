import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_687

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

mutual
def treePreorder {α : Type*} : RTree α → List α
  | RTree.node x kids => x :: forestPreorder kids

def forestPreorder {α : Type*} : List (RTree α) → List α
  | [] => []
  | t :: rest => treePreorder t ++ forestPreorder rest
end

mutual
def treeShape {α : Type*} : RTree α → List Bool
  | RTree.node _ kids => true :: forestShape kids ++ [false]

def forestShape {α : Type*} : List (RTree α) → List Bool
  | [] => []
  | t :: rest => treeShape t ++ forestShape rest
end

mutual
def treeMapUnit {α : Type*} : RTree α → RTree Unit
  | RTree.node _ kids => RTree.node () (forestMapUnit kids)

def forestMapUnit {α : Type*} : List (RTree α) → List (RTree Unit)
  | [] => []
  | t :: rest => treeMapUnit t :: forestMapUnit rest
end

mutual
lemma treeShape_length {α : Type*} : ∀ t : RTree α, (treeShape t).length = 2 * (treePreorder t).length
  | RTree.node _ kids => by
      simp only [treeShape, treePreorder, List.length_cons, List.length_append, List.length_nil]
      have ih := forestShape_length kids
      omega

lemma forestShape_length {α : Type*} : ∀ F : List (RTree α), (forestShape F).length = 2 * (forestPreorder F).length
  | [] => rfl
  | t :: rest => by
      simp only [forestShape, forestPreorder, List.length_append]
      have h1 := treeShape_length t
      have h2 := forestShape_length rest
      omega
end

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

mutual
lemma parseForest_tree {α : Type*} : ∀ (t : RTree α) (s : List Bool) (fuel : ℕ),
    (treeShape t).length ≤ fuel →
    parseForest fuel (treeShape t ++ s) =
      let p2 := parseForest (fuel - 1) s
      (RTree.node () (forestMapUnit (match t with | RTree.node _ kids => kids)) :: p2.1, p2.2)
  | RTree.node _ kids, s, fuel, hfuel => by
      cases fuel with
      | zero =>
        simp only [treeShape, List.length_cons, List.length_append, List.length_nil] at hfuel
        omega
      | succ fuel' =>
        simp only [treeShape, List.cons_append, List.append_assoc, List.nil_append,
          parseForest, Nat.add_sub_cancel]
        have hlen : (forestShape kids).length ≤ fuel' := by
          simp only [treeShape, List.length_cons, List.length_append, List.length_nil] at hfuel
          omega
        have hk := parseForest_forest kids (false :: s) (Or.inr ⟨s, rfl⟩) fuel' hlen
        rw [hk]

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
        simp only [forestShape, treeShape, List.length_append, List.length_cons, List.length_nil] at hfuel
        omega
      | succ fuel' =>
        simp only [forestShape, treeShape, List.append_assoc, List.cons_append, List.nil_append,
          parseForest, forestMapUnit, treeMapUnit]
        have hlen1 : (forestShape kids).length ≤ fuel' := by
          simp only [forestShape, treeShape, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        have hlen2 : (forestShape rest).length ≤ fuel' := by
          simp only [forestShape, treeShape, List.length_append, List.length_cons, List.length_nil] at hfuel
          omega
        rw [parseForest_forest kids (false :: (forestShape rest ++ s)) (Or.inr ⟨_, rfl⟩) fuel' hlen1]
        dsimp only
        rw [parseForest_forest rest s hs fuel' hlen2]
end

lemma forestMapUnit_eq_of_shape_eq {α β : Type*} {F1 : List (RTree α)} {F2 : List (RTree β)}
    (h : forestShape F1 = forestShape F2) : forestMapUnit F1 = forestMapUnit F2 := by
  have h1 := parseForest_forest F1 [] (Or.inl rfl) (forestShape F1).length (le_refl _)
  have h2 := parseForest_forest F2 [] (Or.inl rfl) (forestShape F1).length (by rw [h])
  rw [List.append_nil] at h1 h2
  rw [h] at h1 h2
  exact congrArg Prod.fst (h1.symm.trans h2)

def rootOf {α : Type*} : RTree α → α
  | RTree.node c _ => c

mutual
def treeEdges {α : Type*} : RTree α → List (α × α)
  | RTree.node r kids =>
      kids.map (fun t => (rootOf t, r)) ++ forestEdges kids

def forestEdges {α : Type*} : List (RTree α) → List (α × α)
  | [] => []
  | t :: rest => treeEdges t ++ forestEdges rest
end

mutual
def labelTree {α : Type*} : ℕ → RTree α → RTree ℕ × ℕ
  | idx, RTree.node _ kids =>
      let p := labelForest (idx + 1) kids
      (RTree.node idx p.1, p.2)

def labelForest {α : Type*} : ℕ → List (RTree α) → List (RTree ℕ) × ℕ
  | idx, [] => ([], idx)
  | idx, t :: rest =>
      let p1 := labelTree idx t
      let p2 := labelForest p1.2 rest
      (p1.1 :: p2.1, p2.2)
end

mutual
lemma labelTree_unit {α : Type*} : ∀ (idx : ℕ) (t : RTree α),
    labelTree idx t = labelTree idx (treeMapUnit t)
  | idx, RTree.node _ kids => by
      simp only [labelTree, treeMapUnit]
      rw [labelForest_unit (idx + 1) kids]

lemma labelForest_unit {α : Type*} : ∀ (idx : ℕ) (F : List (RTree α)),
    labelForest idx F = labelForest idx (forestMapUnit F)
  | _, [] => rfl
  | idx, t :: rest => by
      simp only [labelForest, forestMapUnit]
      rw [labelTree_unit idx t, labelForest_unit _ rest]
end

mutual
lemma labelTree_snd {α : Type*} : ∀ (idx : ℕ) (t : RTree α),
    (labelTree idx t).2 = idx + (treePreorder t).length
  | idx, RTree.node _ kids => by
      simp only [labelTree, treePreorder, List.length_cons]
      rw [labelForest_snd (idx + 1) kids]; omega

lemma labelForest_snd {α : Type*} : ∀ (idx : ℕ) (F : List (RTree α)),
    (labelForest idx F).2 = idx + (forestPreorder F).length
  | _, [] => by simp [labelForest, forestPreorder]
  | idx, t :: rest => by
      simp only [labelForest, forestPreorder, List.length_append]
      rw [labelForest_snd, labelTree_snd]; omega
end

mutual
lemma labelTree_preorder_get {α : Type*} : ∀ (idx : ℕ) (t : RTree α),
    treePreorder (labelTree idx t).1 = List.range' idx (treePreorder t).length
  | idx, RTree.node _ kids => by
      simp only [labelTree, treePreorder, List.length_cons, List.range'_succ]
      congr 1
      exact labelForest_preorder_get (idx + 1) kids

lemma labelForest_preorder_get {α : Type*} : ∀ (idx : ℕ) (F : List (RTree α)),
    forestPreorder (labelForest idx F).1 = List.range' idx (forestPreorder F).length
  | _, [] => by simp [labelForest, forestPreorder]
  | idx, t :: rest => by
      simp only [labelForest, forestPreorder, List.length_append]
      rw [labelTree_preorder_get, labelForest_preorder_get, labelTree_snd]
      simp
end

mutual
lemma labelTree_root {α : Type*} : ∀ (idx : ℕ) (t : RTree α),
    rootOf (labelTree idx t).1 = idx
  | _, RTree.node _ _ => rfl

lemma labelTree_edges_zip {α : Type*} : ∀ (idx : ℕ) (t : RTree α) (f : α → ℕ),
    (∀ i (hi : i < (treePreorder t).length), f ((treePreorder t)[i]'hi) = idx + i) →
    forestEdges [(labelTree idx t).1] = (forestEdges [t]).map (fun p => (f p.1, f p.2))
  | idx, RTree.node r kids, f, hf => by
      simp only [forestEdges, List.append_nil, labelTree, treeEdges, List.map_append, List.map_map]
      congr 1
      · have hfr : f r = idx := by
          have h0 := hf 0 (by simp [treePreorder])
          simpa [treePreorder] using h0
        have hkids_root : ∀ (ks : List (RTree α)) (kidx : ℕ),
            (∀ i (hi : i < (forestPreorder ks).length), f ((forestPreorder ks)[i]'hi) = kidx + i) →
            (labelForest kidx ks).1.map (fun t => (rootOf t, idx)) =
            ks.map (fun t => (f (rootOf t), f r)) := by
          intro ks
          induction ks with
          | nil => intro _ _; rfl
          | cons k rest ih =>
            intro kidx hks
            simp only [labelForest, List.map_cons]
            congr 1
            · cases k with
              | node c ckids =>
                have hc : f c = kidx := by
                  have h0 := hks 0 (by simp [forestPreorder, treePreorder])
                  simpa [forestPreorder, treePreorder] using h0
                simp [labelTree, rootOf, hc, hfr]
            · apply ih (labelTree kidx k).2
              intro i hi
              rw [labelTree_snd]
              have hlen : (treePreorder k).length + i < (forestPreorder (k :: rest)).length := by
                simp [forestPreorder]; omega
              have hget := hks ((treePreorder k).length + i) hlen
              have hge : (forestPreorder (k :: rest))[(treePreorder k).length + i]'hlen =
                  (forestPreorder rest)[i]'hi := by
                simp only [forestPreorder, List.getElem_append_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left]
              rw [hge] at hget
              omega
        have hfun : ((fun p : α × α => (f p.1, f p.2)) ∘ fun t : RTree α => (rootOf t, r)) =
            (fun t : RTree α => (f (rootOf t), f r)) := rfl
        rw [hfun]
        apply hkids_root kids (idx + 1)
        intro i hi
        have hlen : i + 1 < (treePreorder (RTree.node r kids)).length := by simp [treePreorder]; omega
        have hget := hf (i + 1) hlen
        have hge : (treePreorder (RTree.node r kids))[i + 1]'hlen = (forestPreorder kids)[i]'hi := rfl
        rw [hge] at hget
        omega
      · exact labelForest_edges_zip (idx + 1) kids f (fun i hi => by
          have hlen : i + 1 < (treePreorder (RTree.node r kids)).length := by simp [treePreorder]; omega
          have hget := hf (i + 1) hlen
          have hge : (treePreorder (RTree.node r kids))[i + 1]'hlen = (forestPreorder kids)[i]'hi := rfl
          rw [hge] at hget; omega)

lemma labelForest_edges_zip {α : Type*} : ∀ (idx : ℕ) (F : List (RTree α)) (f : α → ℕ),
    (∀ i (hi : i < (forestPreorder F).length), f ((forestPreorder F)[i]'hi) = idx + i) →
    forestEdges (labelForest idx F).1 = (forestEdges F).map (fun p => (f p.1, f p.2))
  | _, [], _, _ => rfl
  | idx, t :: rest, f, hf => by
      simp only [labelForest, forestEdges, List.map_append]
      have h1 := labelTree_edges_zip idx t f (fun i hi => by
        have hlen : i < (forestPreorder (t :: rest)).length := by simp [forestPreorder]; omega
        have hget := hf i hlen
        have hge : (forestPreorder (t :: rest))[i]'hlen = (treePreorder t)[i]'hi := by
          simp only [forestPreorder, List.getElem_append_left hi]
        rwa [hge] at hget)
      simp only [forestEdges, List.append_nil] at h1
      rw [h1]
      congr 1
      apply labelForest_edges_zip (labelTree idx t).2 rest f
      intro i hi
      rw [labelTree_snd]
      have hlen : (treePreorder t).length + i < (forestPreorder (t :: rest)).length := by
        simp [forestPreorder]; omega
      have hget := hf ((treePreorder t).length + i) hlen
      have hge : (forestPreorder (t :: rest))[(treePreorder t).length + i]'hlen =
          (forestPreorder rest)[i]'hi := by
        simp only [forestPreorder, List.getElem_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
      rw [hge] at hget
      omega
end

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
    simp only [treePreorder, List.mem_cons]
    have hmem_fl : ∀ (L : List (RTree (Fin N))), x ∈ forestPreorder L ↔ ∃ t ∈ L, x ∈ treePreorder t := by
      intro L
      induction L with
      | nil => simp [forestPreorder]
      | cons t rest ihL => simp [forestPreorder, ihL]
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
      simp only [forestPreorder]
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
          simp only [forestPreorder, List.mem_append]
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
    simp only [treePreorder, List.nodup_cons]
    have hmem_fl : ∀ (L : List (RTree (Fin N))) (x : Fin N),
        x ∈ forestPreorder L ↔ ∃ t ∈ L, x ∈ treePreorder t := by
      intro L x; induction L with | nil => simp [forestPreorder] | cons t rest ihL => simp [forestPreorder, ihL]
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
    intro L x; induction L with | nil => simp [forestPreorder] | cons t rest ihL => simp [forestPreorder, ihL]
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
    simp only [treeEdges, List.mem_append, List.mem_map, List.mem_attach, true_and, Subtype.exists,
      List.mem_filter, List.mem_finRange, decide_eq_true_eq]
    have hmem_fe : ∀ (L : List (RTree (Fin N))), (c, p) ∈ forestEdges L ↔ ∃ t ∈ L, (c, p) ∈ treeEdges t := by
      intro L; induction L with | nil => simp [forestEdges] | cons t rest ihL => simp [forestEdges, ihL]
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
    intro L; induction L with | nil => simp [forestEdges] | cons t rest ihL => simp [forestEdges, ihL]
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

end PEqualNP.Outside.L_pcx_687

theorem PEqualNP.Outside.L_pcx_687 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ t L : ℕ,
  let W := Fin t → ZMod 3
  let fits := fun P : Finset W =>
    ∃ (a m w D : ℕ) (G : SimpleGraph (Fin t ⊕ Fin a))
        (parent : Fin (m+1) → Fin (m+1)) (bag : Fin (m+1) → Finset (Fin t ⊕ Fin a)),
      (∀ j, j ≠ 0 → parent j < j) ∧ 0 < D ∧
      (1+t+a+G.edgeFinset.card) * (1+Nat.log 2 (w+1)) ≤ L ∧
      (∀ j, (bag j).card ≤ w) ∧
      (∀ v, ∃! j, v ∈ bag j ∧ (j = 0 ∨ v ∉ bag (parent j))) ∧
      (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) ∧
      ∀ x : W,
        let F := (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
          let c := Sum.elim x y
          ∀ v u, G.Adj v u → c v ≠ c u)).card
        let d := if x ∈ P then 2*D else D
        4*F ≤ 4*d+D ∧ 4*d ≤ 4*F+D
  (Finset.univ.filter fits).card ≤ 2 ^ (C * (1+L+t*(1+Nat.log 2 (t+1))))) := by
  dsimp only
  refine ⟨12, Nat.zero_lt_succ 11, fun t L => ?_⟩
  refine le_trans (le_of_eq ?_) (PEqualNP.Outside.L_pcx_687.main_bound t L)
  apply PEqualNP.Outside.L_pcx_687.card_filter_eq_of_iff
  intro P
  constructor <;> rintro ⟨a, m, w, D, G, parent, bag, h1, h2, h3, h4, h5, h6, h7⟩ <;>
    refine ⟨a, m, w, D, G, parent, bag, h1, h2, ?_, h4, h5, h6, fun x => ?_⟩
  · rwa [PEqualNP.Outside.L_pcx_687.edgeCard_eq G]
  · have hx := h7 x
    dsimp only at hx ⊢
    rw [PEqualNP.Outside.L_pcx_687.colCount_eq G x] at hx
    by_cases hxp : x ∈ P <;> simpa [hxp] using hx
  · rwa [← PEqualNP.Outside.L_pcx_687.edgeCard_eq G]
  · have hx := h7 x
    dsimp only at hx ⊢
    rw [PEqualNP.Outside.L_pcx_687.colCount_eq G x]
    by_cases hxp : x ∈ P <;> simpa [hxp] using hx


