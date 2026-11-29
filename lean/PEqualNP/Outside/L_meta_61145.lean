import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Ball

private theorem predecessor {V : Type*} (G : SimpleGraph V) {u x : V} (d : Nat)
    (atDist : G.edist x u = ((d + 1 : Nat) : ℕ∞)) :
    ∃ y, G.Adj x y ∧ G.edist y u = (d : ℕ∞) := by
  have hne : x ≠ u := by
    intro eq
    subst x
    rw [SimpleGraph.edist_self] at atDist
    have lengthZero : 0 = d+1 := ENat.natCast_inj.mp atDist
    omega
  obtain ⟨walk, length⟩ := SimpleGraph.exists_walk_of_edist_eq_coe atDist
  obtain ⟨y, adj, tail, rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne walk
  have tailLength : tail.length = d := by
    rw [SimpleGraph.Walk.length_cons] at length
    omega
  have upper := G.edist_le tail
  rw [tailLength] at upper
  have tri := SimpleGraph.edist_triangle (G := G) (u := x) (v := y) (w := u)
  rw [atDist, SimpleGraph.edist_eq_one_iff_adj.mpr adj] at tri
  have addBound : 1 + (d : ℕ∞) ≤ 1 + G.edist y u := by
    simpa [Nat.cast_add, add_comm] using tri
  exact ⟨y, adj, le_antisymm upper ((ENat.add_le_add_iff_left ENat.one_ne_top).mp addBound)⟩

private noncomputable def layer {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u : V) (d : Nat) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => G.edist x u = (d : ℕ∞))

private theorem mem_layer {V : Type*} [Fintype V] {G : SimpleGraph V} {u x : V} {d : Nat} :
    x ∈ layer G u d ↔ G.edist x u = (d : ℕ∞) := by
  classical
  simp [layer]

private theorem card_union_parts_le {V : Type*} (S : Finset V) (parts : V → Finset V)
    [DecidableEq V] (size : ∀ x ∈ S, (parts x).card ≤ 2) :
    (S.biUnion parts).card ≤ 2 * S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S fresh ih =>
      have left := size a (Finset.mem_insert_self a S)
      have rest := ih (fun x hx => size x (Finset.mem_insert_of_mem hx))
      have bound := Finset.card_union_le (parts a) (S.biUnion parts)
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem fresh]
      omega

private theorem layer_step {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ 3) (u : V) (d : Nat) :
    (layer G u (d+2)).card ≤ 2 * (layer G u (d+1)).card := by
  classical
  let children (x : V) := (layer G u (d+2)).filter (fun y => G.Adj x y)
  have covers : layer G u (d+2) ⊆ (layer G u (d+1)).biUnion children := by
    intro y hy
    obtain ⟨x, adj, prev⟩ := predecessor G (d+1) (mem_layer.mp hy)
    exact Finset.mem_biUnion.mpr
      ⟨x, mem_layer.mpr prev, Finset.mem_filter.mpr ⟨hy, adj.symm⟩⟩
  have child_bound (x : V) (hx : x ∈ layer G u (d+1)) : (children x).card ≤ 2 := by
    obtain ⟨p, adj, prev⟩ := predecessor G d (mem_layer.mp hx)
    have outside : p ∉ (children x : Set V) := by
      intro member
      have edge : p ∈ layer G u (d+2) := (Finset.mem_filter.mp member).1
      have clash := ENat.natCast_inj.mp (prev.symm.trans (mem_layer.mp edge))
      omega
    have sub : (children x : Set V) ⊆ G.neighborSet x := by
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    have count := (Set.ncard_le_ncard (Set.insert_subset adj sub)).trans (cap x)
    rw [Set.ncard_insert_of_notMem outside, Set.ncard_coe_finset] at count
    omega
  exact (Finset.card_le_card covers).trans (card_union_parts_le _ _ child_bound)

private theorem layer_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ 3) (u : V) (d : Nat) :
    (layer G u (d+1)).card ≤ 3 * 2^d := by
  induction d with
  | zero =>
      have eq : (layer G u 1 : Set V) = G.neighborSet u := by
        ext x
        change x ∈ layer G u 1 ↔ G.Adj u x
        rw [mem_layer, Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj]
        exact ⟨fun adj => adj.symm, fun adj => adj.symm⟩
      change (layer G u 1).card ≤ 3
      rw [← Set.ncard_coe_finset, eq]
      exact cap u
  | succ d ih =>
      calc
        _ ≤ 2 * (layer G u (d+1)).card := layer_step G cap u d
        _ ≤ 2 * (3 * 2^d) := Nat.mul_le_mul_left 2 ih
        _ = 3 * 2^(d+1) := by rw [pow_succ]; ac_rfl

private theorem ball_step {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) (d : Nat) :
    (G.ball u (((d+1 : Nat) : ℕ∞) + 1)).ncard ≤
      (G.ball u ((d : ℕ∞) + 1)).ncard + (layer G u (d+1)).card := by
  have sub : G.ball u (((d+1 : Nat) : ℕ∞) + 1) ⊆
      G.ball u ((d : ℕ∞) + 1) ∪ (layer G u (d+1) : Set V) := by
    intro x hx
    have atMost := ENat.lt_natCast_add_one_iff.mp (SimpleGraph.mem_ball.mp hx)
    by_cases earlier : x ∈ G.ball u ((d : ℕ∞) + 1)
    · exact Or.inl earlier
    · right
      have atLeast : ((d+1 : Nat) : ℕ∞) ≤ G.edist x u := by
        rw [Nat.cast_add, Nat.cast_one]
        exact le_of_not_gt earlier
      exact mem_layer.mpr (le_antisymm atMost atLeast)
  exact (Set.ncard_le_ncard sub).trans (by
    simpa only [Set.ncard_coe_finset] using
      Set.ncard_union_le (G.ball u ((d : ℕ∞) + 1)) (layer G u (d+1) : Set V))

private theorem sharp_ball_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ 3) (u : V) (g : Nat) :
    (G.ball u ((g : ℕ∞) + 1)).ncard + 2 ≤ 3 * 2^g := by
  induction g with
  | zero => simp
  | succ g ih =>
      have step := ball_step G u g
      have shell := layer_bound G cap u g
      rw [pow_succ]
      omega

theorem ncard_ball_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ 3) (u : V) (g : Nat) :
    (G.ball u (g+1 : ℕ∞)).ncard ≤ 3 * 2^g := by
  have bound := sharp_ball_bound G cap u g
  exact (Nat.le_add_right _ 2).trans bound

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Ball

open scoped ENat
open SimpleGraph

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Rewire

variable {V : Type*}

def addEdge (G : SimpleGraph V) (a b : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet ({s(a,b)} : Set (Sym2 V))

def swap (G : SimpleGraph V) (x y a b : V) : SimpleGraph V :=
  addEdge (addEdge (G.deleteEdges ({s(x,y)} : Set (Sym2 V))) a y) x b

variable {G : SimpleGraph V} {a b x y : V} {g : ℕ}

private theorem shortWalk (h : G.edist x y < (g : ℕ∞)) :
    ∃ w : G.Walk x y, w.length < g := by
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt h)
  exact ⟨w, ENat.natCast_lt_natCast.mp (hw ▸ h)⟩

private theorem addEdge_adj {u v : V} :
    (addEdge G a b).Adj u v ↔ G.Adj u v ∨ (s(u,v) = s(a,b) ∧ u ≠ v) := by
  simp only [addEdge, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]

private theorem oldEdges {u v : V} {w : (addEdge G a b).Walk u v}
    (h : s(a,b) ∉ w.edges) : ∀ e ∈ w.edges, e ∈ G.edgeSet := by
  intro e he
  have hm := w.edges_subset_edgeSet he
  rw [addEdge, edgeSet_sup, edgeSet_fromEdgeSet] at hm
  rcases hm with hm | hm
  · exact hm
  · exact (h (Set.mem_singleton_iff.mp hm.1 ▸ he)).elim

private theorem splitEdge {u v : V} (w : G.Walk u v) (hw : s(a,b) ∈ w.edges) :
    (∃ p : G.Walk u a, ∃ h : G.Adj a b, ∃ q : G.Walk b v,
      w = p.append (.cons h q)) ∨
    (∃ p : G.Walk u b, ∃ h : G.Adj b a, ∃ q : G.Walk a v,
      w = p.append (.cons h q)) := by
  induction w with
  | nil => simp at hw
  | @cons u t v h w ih =>
    rw [Walk.edges_cons, List.mem_cons] at hw
    rcases hw with hab | hw
    · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨.nil, h, w, rfl⟩
      · exact Or.inr ⟨.nil, h, w, rfl⟩
    · rcases ih hw with ⟨p, e, q, rfl⟩ | ⟨p, e, q, rfl⟩
      · exact Or.inl ⟨.cons h p, e, q, rfl⟩
      · exact Or.inr ⟨.cons h p, e, q, rfl⟩

private theorem cycleLengthAfterAdd {z u v : V}
    (p : (addEdge G a b).Walk z u) (e : (addEdge G a b).Adj u v)
    (q : (addEdge G a b).Walk v z) (he : s(u,v) = s(a,b))
    (hc : (p.append (.cons e q)).IsCycle) (hd : (g : ℕ∞) ≤ G.edist v u) :
    g < (p.append (.cons e q)).length := by
  have hn : (p.edges ++ (s(a,b) :: q.edges)).Nodup := by
    simpa only [Walk.edges_append, Walk.edges_cons, he] using hc.isTrail.edges_nodup
  obtain ⟨_, hq, hpq⟩ := List.nodup_append.mp hn
  have hq' : s(a,b) ∉ q.edges := (List.nodup_cons.mp hq).1
  have hp' : s(a,b) ∉ p.edges := fun hi =>
    hpq _ hi _ (List.mem_cons_self ..) rfl
  have hr : s(a,b) ∉ (q.append p).edges := by
    simp only [Walk.edges_append, List.mem_append, not_or]
    exact ⟨hq', hp'⟩
  let r := (q.append p).transfer G (oldEdges hr)
  have hlen : g ≤ r.length := ENat.natCast_le_natCast.mp (hd.trans r.edist_le)
  simp only [r, Walk.length_transfer, Walk.length_append] at hlen
  simp only [Walk.length_append, Walk.length_cons]
  omega

theorem addEdge_egirth (hg : (g : ℕ∞) < G.egirth) (_hne : a ≠ b)
    (hd : (g : ℕ∞) ≤ G.edist a b) : (g : ℕ∞) < (addEdge G a b).egirth := by
  classical
  refine (ENat.add_one_le_iff (ENat.natCast_ne_top g)).mp (le_egirth.mpr ?_)
  intro z w hc
  refine (ENat.add_one_le_iff (ENat.natCast_ne_top g)).mpr ?_
  by_cases he : s(a,b) ∈ w.edges
  · rcases splitEdge w he with ⟨p, e, q, rfl⟩ | ⟨p, e, q, rfl⟩
    · have hd' : (g : ℕ∞) ≤ G.edist b a := by rwa [edist_comm]
      exact ENat.natCast_lt_natCast.mpr (cycleLengthAfterAdd p e q rfl hc hd')
    · have he' : s(b,a) = s(a,b) := Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
      exact ENat.natCast_lt_natCast.mpr (cycleLengthAfterAdd p e q he' hc hd)
  · have hc' := hc.transfer (oldEdges he)
    simpa only [Walk.length_transfer] using hg.trans_le hc'.egirth_le_length

theorem deleteEdge_edist (hg : (g : ℕ∞) < G.egirth) (hxy : G.Adj x y) :
    (g : ℕ∞) ≤ (G.deleteEdges ({s(x,y)} : Set (Sym2 V))).edist x y := by
  classical
  let H := G.deleteEdges ({s(x,y)} : Set (Sym2 V))
  have hHG : H ≤ G := G.deleteEdges_le _
  change (g : ℕ∞) ≤ H.edist x y
  by_contra! hf
  have hf' : H.edist y x < (g : ℕ∞) := by rwa [edist_comm]
  obtain ⟨w, hw⟩ := shortWalk hf'
  let p := w.bypass.mapLe hHG
  have hp : s(x,y) ∉ p.edges := by
    simp only [p, Walk.edges_mapLe_eq_edges]
    intro he
    have hm := w.bypass.edges_subset_edgeSet he
    change s(x,y) ∈ (G.deleteEdges _).edgeSet at hm
    rw [edgeSet_deleteEdges] at hm
    exact hm.2 (Set.mem_singleton _)
  have hc : (Walk.cons hxy p).IsCycle :=
    (Walk.cons_isCycle_iff p hxy).mpr ⟨w.bypass_isPath.mapLe _, hp⟩
  have hlen : g < (Walk.cons hxy p).length :=
    ENat.natCast_lt_natCast.mp (hg.trans_le hc.egirth_le_length)
  simp only [Walk.length_cons, p, Walk.length_mapLe] at hlen
  have hshort := w.length_bypass_le_length
  omega

private theorem shortWalkOfAdd (w : (addEdge G a b).Walk x y)
    (ha : (g : ℕ∞) ≤ G.edist x a) (hb : (g : ℕ∞) ≤ G.edist x b)
    (hw : w.length < g) : ∃ p : G.Walk x y, p.length = w.length := by
  refine (Walk.concatRec
    (motive := fun u v p =>
      (g : ℕ∞) ≤ G.edist u a → (g : ℕ∞) ≤ G.edist u b → p.length < g →
      ∃ q : G.Walk u v, q.length = p.length)
    ?_ ?_ w) ha hb hw
  · intro u _ _ _
    exact ⟨.nil, rfl⟩
  · intro u v z p e ih ha hb hp
    have hlen : p.length < g := by
      rw [Walk.length_concat] at hp
      omega
    obtain ⟨q, hq⟩ := ih ha hb hlen
    rcases addEdge_adj.mp e with he | ⟨he, _⟩
    · exact ⟨q.concat he, by simp only [Walk.length_concat, hq]⟩
    · have hdist : G.edist u v < (g : ℕ∞) :=
        q.edist_le.trans_lt (ENat.natCast_lt_natCast.mpr (hq ▸ hlen))
      rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (not_lt_of_ge ha hdist).elim
      · exact (not_lt_of_ge hb hdist).elim

theorem swap_egirth (hg : (g : ℕ∞) < G.egirth) (hxy : G.Adj x y) (hay : a ≠ y)
    (hxb : x ≠ b) (hxa : (g : ℕ∞) < G.edist x a)
    (hxbFar : (g : ℕ∞) < G.edist x b) : (g : ℕ∞) < (swap G x y a b).egirth := by
  let H := G.deleteEdges ({s(x,y)} : Set (Sym2 V))
  have hHG : H ≤ G := G.deleteEdges_le _
  have hH : (g : ℕ∞) < H.egirth := hg.trans_le (egirth_anti hHG)
  have ha : (g : ℕ∞) ≤ H.edist a y := by
    by_contra! hf
    obtain ⟨p, hp⟩ := shortWalk hf
    let q := (p.mapLe hHG).concat hxy.symm
    have hlen : q.length ≤ g := by
      simp only [q, Walk.length_concat, Walk.length_mapLe]
      omega
    have hdist : G.edist a x ≤ (g : ℕ∞) := q.edist_le.trans (ENat.natCast_le_natCast.mpr hlen)
    rw [edist_comm] at hdist
    exact (not_le_of_gt hxa) hdist
  let K := addEdge H a y
  have hK : (g : ℕ∞) < K.egirth := addEdge_egirth hH hay ha
  have hb : (g : ℕ∞) ≤ K.edist x b := by
    by_contra! hf
    obtain ⟨p, hp⟩ := shortWalk hf
    have hxa' : (g : ℕ∞) ≤ H.edist x a := hxa.le.trans (edist_anti hHG)
    have hxy' : (g : ℕ∞) ≤ H.edist x y := deleteEdge_edist hg hxy
    obtain ⟨q, hq⟩ := shortWalkOfAdd p hxa' hxy' hp
    have hlen : q.length < g := hq ▸ hp
    have hdist : G.edist x b ≤ (q.length : ℕ∞) := (edist_anti hHG).trans q.edist_le
    exact (not_lt_of_ge hxbFar.le) (hdist.trans_lt (ENat.natCast_lt_natCast.mpr hlen))
  exact addEdge_egirth hK hxb hb

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Rewire

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Existence

open scoped BigOperators ENat

abbrev V (n : Nat) := Fin n ⊕ Fin n

def Bip {n : Nat} (G : SimpleGraph (V n)) : Prop :=
  ∀ {u v}, G.Adj u v →
    (∃ a b, u = Sum.inl a ∧ v = Sum.inr b) ∨ (∃ a b, u = Sum.inr b ∧ v = Sum.inl a)

def Cap {n : Nat} (G : SimpleGraph (V n)) : Prop :=
  ∀ x, (G.neighborSet x).ncard ≤ 3

private def leftEmbedding (n : Nat) : Fin n ↪ V n := ⟨Sum.inl, Sum.inl_injective⟩

private def rightEmbedding (n : Nat) : Fin n ↪ V n := ⟨Sum.inr, Sum.inr_injective⟩

private theorem bipartite {n : Nat} {G : SimpleGraph (V n)} (h : Bip G) :
    G.IsBipartiteWith ↑(Finset.univ.map (leftEmbedding n))
      ↑(Finset.univ.map (rightEmbedding n)) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro u hl hr
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hl
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hr
    change Sum.inl a = u at ha
    change Sum.inr b = u at hb
    cases ha.trans hb.symm
  · intro u w huw
    rcases h huw with ⟨a,b,rfl,rfl⟩ | ⟨a,b,rfl,rfl⟩
    · exact Or.inl ⟨Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩,
        Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩
    · exact Or.inr ⟨Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩,
        Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩

private noncomputable def edgeCount {n : Nat} (G : SimpleGraph (V n)) : Nat := G.edgeSet.ncard

private theorem sum_left {n : Nat} {G : SimpleGraph (V n)} (h : Bip G) :
    (∑ a : Fin n, (G.neighborSet (Sum.inl a)).ncard) = edgeCount G := by
  classical
  simpa only [Finset.sum_map, leftEmbedding, Function.Embedding.coeFn_mk,
    SimpleGraph.ncard_neighborSet, edgeCount, SimpleGraph.edgeFinset, Set.toFinset_card,
    Set.fintypeCard_eq_ncard]
    using G.isBipartiteWith_sum_degrees_eq_card_edges (bipartite h)

private theorem sum_right {n : Nat} {G : SimpleGraph (V n)} (h : Bip G) :
    (∑ b : Fin n, (G.neighborSet (Sum.inr b)).ncard) = edgeCount G := by
  classical
  simpa only [Finset.sum_map, rightEmbedding, Function.Embedding.coeFn_mk,
    SimpleGraph.ncard_neighborSet, edgeCount, SimpleGraph.edgeFinset, Set.toFinset_card,
    Set.fintypeCard_eq_ncard]
    using G.isBipartiteWith_sum_degrees_eq_card_edges' (bipartite h)

private theorem deficient {n : Nat} {G : SimpleGraph (V n)} (hbip : Bip G) (hcap : Cap G)
    (hdef : ∃ u, (G.neighborSet u).ncard < 3) :
    ∃ a b : Fin n, (G.neighborSet (Sum.inl a)).ncard < 3 ∧
      (G.neighborSet (Sum.inr b)).ncard < 3 := by
  have fewer : edgeCount G < n * 3 := by
    obtain ⟨u, hu⟩ := hdef
    cases u with
    | inl a =>
        rw [← sum_left hbip]
        simpa using (Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun a => (G.neighborSet (Sum.inl a)).ncard)
          (g := fun _ => 3) (fun a _ => hcap (Sum.inl a))
          ⟨a,Finset.mem_univ _,hu⟩)
    | inr b =>
        rw [← sum_right hbip]
        simpa using (Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun b => (G.neighborSet (Sum.inr b)).ncard)
          (g := fun _ => 3) (fun b _ => hcap (Sum.inr b))
          ⟨b,Finset.mem_univ _,hu⟩)
  have leftExists : ∃ a : Fin n, (G.neighborSet (Sum.inl a)).ncard < 3 := by
    by_contra! none
    have equal (a : Fin n) : (G.neighborSet (Sum.inl a)).ncard = 3 :=
      Nat.le_antisymm (hcap _) (none a)
    rw [← sum_left hbip] at fewer
    simp [equal] at fewer
  have rightExists : ∃ b : Fin n, (G.neighborSet (Sum.inr b)).ncard < 3 := by
    by_contra! none
    have equal (b : Fin n) : (G.neighborSet (Sum.inr b)).ncard = 3 :=
      Nat.le_antisymm (hcap _) (none b)
    rw [← sum_right hbip] at fewer
    simp [equal] at fewer
  obtain ⟨a,ha⟩ := leftExists
  obtain ⟨b,hb⟩ := rightExists
  exact ⟨a,b,ha,hb⟩

private theorem exists_maximal (n g : Nat) :
    ∃ G : SimpleGraph (V n), Bip G ∧ Cap G ∧ (g : ℕ∞) < G.egirth ∧
      ∀ H : SimpleGraph (V n), Bip H → Cap H → (g : ℕ∞) < H.egirth →
        edgeCount H ≤ edgeCount G := by
  classical
  let admissible (G : SimpleGraph (V n)) : Prop := Bip G ∧ Cap G ∧ (g : ℕ∞) < G.egirth
  let graphs := (Finset.univ : Finset (SimpleGraph (V n))).filter admissible
  have botok : admissible ⊥ := by
    refine ⟨?_, ?_, by simp⟩
    · intro a b ha
      simp at ha
    · intro a
      simp
  obtain ⟨G,hG,maximal⟩ := Finset.exists_max_image graphs edgeCount
    ⟨⊥,Finset.mem_filter.mpr ⟨Finset.mem_univ _,botok⟩⟩
  obtain ⟨hb,hc,hg⟩ := (Finset.mem_filter.mp hG).2
  exact ⟨G,hb,hc,hg,fun H b c d =>
    maximal H (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,c,d⟩)⟩

private theorem add_adj {n : Nat} {G : SimpleGraph (V n)} {a b u w : V n}
    (hab : a ≠ b) : (Rewire.addEdge G a b).Adj u w ↔
      G.Adj u w ∨ (u = a ∧ w = b) ∨ (u = b ∧ w = a) := by
  simp only [Rewire.addEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨h,_⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl,rfl⟩,hab⟩
    · exact Or.inr ⟨Or.inr ⟨rfl,rfl⟩,hab.symm⟩

private theorem left_ne_right {n : Nat} (a b : Fin n) :
    (Sum.inl a : V n) ≠ Sum.inr b := Sum.inl_ne_inr

private theorem add_bip {n : Nat} {G : SimpleGraph (V n)} (hbip : Bip G) (a b : Fin n) :
    Bip (Rewire.addEdge G (Sum.inl a) (Sum.inr b)) := by
  intro u w h
  rcases (add_adj (left_ne_right a b)).mp h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hbip h
  · exact Or.inl ⟨a,b,rfl,rfl⟩
  · exact Or.inr ⟨a,b,rfl,rfl⟩

private theorem add_neighbor_left {n : Nat} (G : SimpleGraph (V n)) {a b : V n}
    (hne : a ≠ b) : (Rewire.addEdge G a b).neighborSet a = insert b (G.neighborSet a) := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, add_adj hne,
    eq_self, true_and, hne, false_and, or_false]
  exact or_comm

private theorem add_neighbor_right {n : Nat} (G : SimpleGraph (V n)) {a b : V n}
    (hne : a ≠ b) : (Rewire.addEdge G a b).neighborSet b = insert a (G.neighborSet b) := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, add_adj hne,
    eq_self, true_and, hne.symm, false_and, false_or]
  exact or_comm

private theorem add_neighbor_other {n : Nat} (G : SimpleGraph (V n)) {a b u : V n}
    (hne : a ≠ b) (hua : u ≠ a) (hub : u ≠ b) :
    (Rewire.addEdge G a b).neighborSet u = G.neighborSet u := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, add_adj hne, hua, hub, false_and, or_false]

private theorem add_cap {n : Nat} {G : SimpleGraph (V n)} (hcap : Cap G) {a b : V n}
    (hne : a ≠ b) (ha : (G.neighborSet a).ncard < 3) (hb : (G.neighborSet b).ncard < 3) :
    Cap (Rewire.addEdge G a b) := by
  intro u
  by_cases hua : u = a
  · subst u
    rw [add_neighbor_left G hne]
    exact (Set.ncard_insert_le _ _).trans (by omega)
  by_cases hub : u = b
  · subst u
    rw [add_neighbor_right G hne]
    exact (Set.ncard_insert_le _ _).trans (by omega)
  rw [add_neighbor_other G hne hua hub]
  exact hcap u

private theorem add_count {n : Nat} {G : SimpleGraph (V n)} {a b : V n}
    (hne : a ≠ b) (hn : ¬ G.Adj a b) :
    edgeCount (Rewire.addEdge G a b) = edgeCount G + 1 := by
  have hd : s(a,b) ∉ Sym2.diagSet := by
    simpa only [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] using hne
  have singleton : ({s(a,b)} : Set (Sym2 (V n))) \ Sym2.diagSet = {s(a,b)} := by
    ext e
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨And.left, fun he => ⟨he, he.symm ▸ hd⟩⟩
  unfold edgeCount Rewire.addEdge
  rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet, singleton, Set.union_singleton]
  exact Set.ncard_insert_of_notMem (by simpa only [SimpleGraph.mem_edgeSet] using hn)

private theorem del_neighbor_left {n : Nat} (G : SimpleGraph (V n)) {x y : V n}
    (hne : x ≠ y) :
    (G.deleteEdges ({s(x,y)} : Set (Sym2 (V n)))).neighborSet x = G.neighborSet x \ {y} := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_sdiff,
    Set.mem_singleton_iff, Sym2.eq_iff, eq_self, true_and, hne, false_and, or_false]

private theorem del_neighbor_right {n : Nat} (G : SimpleGraph (V n)) {x y : V n}
    (hne : x ≠ y) :
    (G.deleteEdges ({s(x,y)} : Set (Sym2 (V n)))).neighborSet y = G.neighborSet y \ {x} := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_sdiff,
    Set.mem_singleton_iff, Sym2.eq_iff, eq_self, true_and, hne.symm, false_and, false_or]

private theorem swap_bip {n : Nat} {G : SimpleGraph (V n)} (hbip : Bip G)
    (x y a b : Fin n) : Bip (Rewire.swap G (Sum.inl x) (Sum.inr y) (Sum.inl a) (Sum.inr b)) := by
  have deleted : Bip (G.deleteEdges ({s((Sum.inl x : V n),Sum.inr y)} : Set (Sym2 (V n)))) := by
    intro u w h
    exact hbip (SimpleGraph.deleteEdges_adj.mp h).1
  intro u w h
  exact add_bip (fun {_ _} hadj => add_bip deleted a y hadj) x b h

private theorem swap_cap {n : Nat} {G : SimpleGraph (V n)} (hcap : Cap G)
    {x y a b : Fin n} (hxa : x ≠ a) (hby : b ≠ y)
    (hxy : G.Adj (Sum.inl x) (Sum.inr y))
    (ha : (G.neighborSet (Sum.inl a)).ncard < 3)
    (hb : (G.neighborSet (Sum.inr b)).ncard < 3) :
    Cap (Rewire.swap G (Sum.inl x) (Sum.inr y) (Sum.inl a) (Sum.inr b)) := by
  let H := G.deleteEdges ({s((Sum.inl x : V n),Sum.inr y)} : Set (Sym2 (V n)))
  have hle : H ≤ G := G.deleteEdges_le _
  have hdeg (u : V n) : (H.neighborSet u).ncard ≤ (G.neighborSet u).ncard :=
    Set.ncard_le_ncard fun _ h => hle h
  have hH : Cap H := fun u => (hdeg u).trans (hcap u)
  have hne := left_ne_right x y
  have htightX : (H.neighborSet (Sum.inl x)).ncard < 3 := by
    change ((G.deleteEdges _).neighborSet (Sum.inl x)).ncard < 3
    rw [del_neighbor_left G hne]
    have hd := Set.ncard_sdiff_singleton_add_one (show Sum.inr y ∈ G.neighborSet (Sum.inl x) from hxy)
    have hOld := hcap (Sum.inl x)
    exact (by omega : (G.neighborSet (Sum.inl x) \ {Sum.inr y}).ncard < 3)
  have htightY : (H.neighborSet (Sum.inr y)).ncard < 3 := by
    change ((G.deleteEdges _).neighborSet (Sum.inr y)).ncard < 3
    rw [del_neighbor_right G hne]
    have hd := Set.ncard_sdiff_singleton_add_one (show Sum.inl x ∈ G.neighborSet (Sum.inr y) from hxy.symm)
    have hOld := hcap (Sum.inr y)
    exact (by omega : (G.neighborSet (Sum.inr y) \ {Sum.inl x}).ncard < 3)
  let K := Rewire.addEdge H (Sum.inl a) (Sum.inr y)
  have hK : Cap K := add_cap hH (left_ne_right a y) ((hdeg _).trans_lt ha) htightY
  have hxK : (K.neighborSet (Sum.inl x)).ncard < 3 := by
    change ((Rewire.addEdge H _ _).neighborSet (Sum.inl x)).ncard < 3
    rw [add_neighbor_other H (left_ne_right a y)
      (fun eq => hxa (Sum.inl.inj eq)) (left_ne_right x y)]
    exact htightX
  have hbK : (K.neighborSet (Sum.inr b)).ncard < 3 := by
    change ((Rewire.addEdge H _ _).neighborSet (Sum.inr b)).ncard < 3
    rw [add_neighbor_other H (left_ne_right a y) (left_ne_right a b).symm
      (fun eq => hby (Sum.inr.inj eq))]
    exact (hdeg _).trans_lt hb
  exact add_cap hK (left_ne_right x b) hxK hbK

private theorem swap_count {n : Nat} {G : SimpleGraph (V n)} {x y a b : Fin n}
    (hxa : x ≠ a) (hxy : G.Adj (Sum.inl x) (Sum.inr y))
    (hay : ¬ G.Adj (Sum.inl a) (Sum.inr y)) (hxb : ¬ G.Adj (Sum.inl x) (Sum.inr b)) :
    edgeCount (Rewire.swap G (Sum.inl x) (Sum.inr y) (Sum.inl a) (Sum.inr b)) = edgeCount G + 1 := by
  let H := G.deleteEdges ({s((Sum.inl x : V n),Sum.inr y)} : Set (Sym2 (V n)))
  let K := Rewire.addEdge H (Sum.inl a) (Sum.inr y)
  have hle : H ≤ G := G.deleteEdges_le _
  have hdel : edgeCount H + 1 = edgeCount G := by
    change (G.deleteEdges _).edgeSet.ncard + 1 = G.edgeSet.ncard
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_add_one (show s((Sum.inl x : V n),Sum.inr y) ∈ G.edgeSet from hxy)
  have hfirst : edgeCount K = edgeCount H + 1 := add_count (left_ne_right a y) (fun h => hay (hle h))
  have hnon : ¬ K.Adj (Sum.inl x) (Sum.inr b) := by
    intro h
    rcases (add_adj (left_ne_right a y)).mp h with h | ⟨he,_⟩ | ⟨he,_⟩
    · exact hxb (hle h)
    · exact hxa (Sum.inl.inj he)
    · exact left_ne_right x y he
  change edgeCount (Rewire.addEdge K (Sum.inl x) (Sum.inr b)) = edgeCount G + 1
  rw [add_count (left_ne_right x b) hnon, hfirst, hdel]

private theorem far_left (g : Nat) {G : SimpleGraph (V (8*2^g))} (hcap : Cap G)
    (a b : V (8*2^g)) : ∃ x : Fin (8*2^g),
      (g : ℕ∞) < G.edist (Sum.inl x) a ∧ (g : ℕ∞) < G.edist (Sum.inl x) b := by
  have far {u c : V (8*2^g)} (h : u ∉ G.ball c (g+1 : ℕ∞)) :
      (g : ℕ∞) < G.edist u c := by
    apply (ENat.add_one_le_iff (ENat.natCast_ne_top g)).mp
    exact le_of_not_gt (fun ht => h (SimpleGraph.mem_ball.mpr ht))
  by_contra hn
  have included : Set.range (Sum.inl : Fin (8*2^g) → V (8*2^g)) ⊆
      G.ball a (g+1 : ℕ∞) ∪ G.ball b (g+1 : ℕ∞) := by
    rintro _ ⟨x,rfl⟩
    by_cases ha : (Sum.inl x : V (8*2^g)) ∈ G.ball a (g+1 : ℕ∞)
    · exact Or.inl ha
    by_cases hb : (Sum.inl x : V (8*2^g)) ∈ G.ball b (g+1 : ℕ∞)
    · exact Or.inr hb
    exact (hn ⟨x, far ha, far hb⟩).elim
  have cards := (Set.ncard_le_ncard included).trans (Set.ncard_union_le _ _)
  have leftCard : (Set.range (Sum.inl : Fin (8*2^g) → V (8*2^g))).ncard = 8*2^g := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  rw [leftCard] at cards
  have nearA := Ball.ncard_ball_le G hcap a g
  have nearB := Ball.ncard_ball_le G hcap b g
  have powPos : 0 < 2^g := by positivity
  omega

private theorem nonadj_of_far {n g : Nat} (hg : 2 ≤ g) {G : SimpleGraph (V n)}
    {a b : V n} (far : (g : ℕ∞) ≤ G.edist a b) : ¬ G.Adj a b := by
  intro h
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr h] at far
  have short : g ≤ 1 := ENat.natCast_le_natCast.mp far
  omega

theorem cubic (g : Nat) (hg : 2 ≤ g) : ∃ G : SimpleGraph (V (8*2^g)), Bip G ∧
    (∀ x, (G.neighborSet x).ncard = 3) ∧ (g : ℕ∞) < G.egirth := by
  obtain ⟨G,hbip,hcap,hgirth,maximal⟩ := exists_maximal (8*2^g) g
  refine ⟨G,hbip,?_,hgirth⟩
  have noFarDeficiency {a b : Fin (8*2^g)}
      (ha : (G.neighborSet (Sum.inl a)).ncard < 3)
      (hb : (G.neighborSet (Sum.inr b)).ncard < 3)
      (far : (g : ℕ∞) ≤ G.edist (Sum.inl a) (Sum.inr b)) : False := by
    have hne := left_ne_right a b
    have hcount := maximal _ (add_bip hbip a b) (add_cap hcap hne ha hb)
      (Rewire.addEdge_egirth hgirth hne far)
    rw [add_count hne (nonadj_of_far hg far)] at hcount
    omega
  intro u
  by_contra hbad
  have small : (G.neighborSet u).ncard < 3 := lt_of_le_of_ne (hcap u) hbad
  obtain ⟨a,b,ha,hb⟩ := deficient hbip hcap ⟨u,small⟩
  obtain ⟨x,hxa,hxb⟩ := far_left g hcap (Sum.inl a) (Sum.inr b)
  have degX : (G.neighborSet (Sum.inl x)).ncard = 3 := by
    apply Nat.le_antisymm (hcap _)
    by_contra! hsmall
    exact noFarDeficiency hsmall hb hxb.le
  have existsNeighbor : ∃ y : Fin (8*2^g), G.Adj (Sum.inl x) (Sum.inr y) := by
    have positive : 0 < (G.neighborSet (Sum.inl x)).ncard := by
      rw [degX]
      decide
    obtain ⟨w, hw⟩ := (Set.ncard_pos (s := G.neighborSet (Sum.inl x))).mp positive
    have hw' : G.Adj (Sum.inl x) w := hw
    rcases hbip hw' with ⟨_,y,_,rfl⟩ | ⟨_,_,he,_⟩
    · exact ⟨y,hw'⟩
    · cases he
  obtain ⟨y,hxy⟩ := existsNeighbor
  have hxne : x ≠ a := by
    intro he
    subst x
    simp at hxa
  have hxbNot := nonadj_of_far hg hxb.le
  have hyne : b ≠ y := by
    intro he
    subst b
    exact hxbNot hxy
  have hayNot : ¬ G.Adj (Sum.inl a) (Sum.inr y) := by
    intro hay
    have triangle := SimpleGraph.edist_triangle (G := G)
      (u := Sum.inl x) (v := Sum.inr y) (w := Sum.inl a)
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxy, SimpleGraph.edist_eq_one_iff_adj.mpr hay.symm]
      at triangle
    have htwo : (2 : ℕ∞) ≤ (g : ℕ∞) := ENat.natCast_le_natCast.mpr hg
    exact (not_le_of_gt hxa) (triangle.trans htwo)
  have hcount := maximal _ (swap_bip hbip x y a b) (swap_cap hcap hxne hyne hxy ha hb)
    (Rewire.swap_egirth hgirth hxy (left_ne_right a y) (left_ne_right x b) hxa hxb)
  rw [swap_count hxne hxy hayNot hxbNot] at hcount
  omega

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Existence

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Colors

open Finset
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def nb (r : A → B → Prop) (a : A) : Finset B := by
  classical
  exact Finset.univ.filter (r a)

omit [Fintype A] in
theorem mem_nb (r : A → B → Prop) (a : A) (b : B) : b ∈ nb r a ↔ r a b := by
  classical
  simp [nb]

private theorem matching {r : A → B → Prop} {k : Nat} (hk : 0 < k)
    (rows : ∀ a, (nb r a).card = k)
    (cols : ∀ b, (nb (fun b a => r a b) b).card ≤ k) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, r a (f a) := by
  classical
  have hall (S : Finset A) : S.card ≤ (S.biUnion (nb r)).card := by
    let T := S.biUnion (nb r)
    have hrow (a : A) (ha : a ∈ S) : (T.filter (r a)).card = k := by
      have eq : T.filter (r a) = nb r a := by
        ext b
        rw [Finset.mem_filter, mem_nb]
        refine ⟨And.right, fun h => ⟨?_,h⟩⟩
        exact Finset.mem_biUnion.mpr ⟨a,ha,(mem_nb r a b).mpr h⟩
      rw [eq,rows a]
    have hcol (b : B) : (S.filter (fun a => r a b)).card ≤ k := by
      apply (Finset.card_le_card (t := nb (fun b a => r a b) b) ?_).trans (cols b)
      intro a ha
      exact (mem_nb (fun b a => r a b) b a).2 (Finset.mem_filter.mp ha).2
    have count : (∑ a ∈ S, (T.filter (r a)).card) =
        ∑ b ∈ T, (S.filter (fun a => r a b)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have bound : S.card*k ≤ T.card*k := by
      calc
        S.card*k = ∑ a ∈ S, (T.filter (r a)).card := (Finset.sum_const_nat hrow).symm
        _ = ∑ b ∈ T, (S.filter (fun a => r a b)).card := count
        _ ≤ ∑ _b ∈ T, k := Finset.sum_le_sum (fun b _ => hcol b)
        _ = T.card*k := by simp
    exact Nat.le_of_mul_le_mul_right bound hk
  obtain ⟨f,finj,good⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (nb r)).1 hall
  exact ⟨f,finj,fun a => (mem_nb r a (f a)).mp (good a)⟩

theorem regularMatch {r : A → B → Prop} {k : Nat} (hk : 0 < k)
    (rows : ∀ a, (nb r a).card = k) (cols : ∀ b, (nb (fun b a => r a b) b).card = k) :
    ∃ e : A ≃ B, ∀ a, r a (e a) := by
  obtain ⟨f,fi,hf⟩ := matching hk rows (fun b => (cols b).le)
  obtain ⟨g,gi,hg⟩ := matching (r := fun b a => r a b) hk cols (fun a => (rows a).le)
  obtain ⟨h,hbij,hh⟩ := Function.Embedding.schroeder_bernstein_of_rel
    (f:=f) (g:=g) fi gi r hf hg
  exact ⟨Equiv.ofBijective h hbij,hh⟩

def drop (r : A → B → Prop) (e : A ≃ B) (a : A) (b : B) : Prop :=
  r a b ∧ e a ≠ b

theorem drop_rows (r : A → B → Prop) (e : A ≃ B) (he : ∀ a, r a (e a))
    (a : A) : (nb (drop r e) a).card = (nb r a).card - 1 := by
  classical
  have eq : nb (drop r e) a = (nb r a).erase (e a) := by
    ext b
    simp only [mem_nb, Finset.mem_erase, drop]
    exact ⟨fun h => ⟨Ne.symm h.2,h.1⟩, fun h => ⟨h.2,Ne.symm h.1⟩⟩
  rw [eq,Finset.card_erase_of_mem ((mem_nb r a (e a)).mpr (he a))]

theorem drop_cols (r : A → B → Prop) (e : A ≃ B) (he : ∀ a, r a (e a))
    (b : B) : (nb (fun b a => drop r e a b) b).card = (nb (fun b a => r a b) b).card - 1 := by
  classical
  have eq : nb (fun b a => drop r e a b) b = (nb (fun b a => r a b) b).erase (e.symm b) := by
    ext a
    simp only [mem_nb, Finset.mem_erase, drop]
    have eq' : e a = b ↔ a = e.symm b := (e.eq_symm_apply).symm
    exact ⟨fun h => ⟨fun k => h.2 (eq'.mpr k),h.1⟩, fun h => ⟨h.2,fun k => h.1 (eq'.mp k)⟩⟩
  rw [eq,Finset.card_erase_of_mem]
  exact (mem_nb (fun b a => r a b) b (e.symm b)).mpr (by simpa using he (e.symm b))

theorem coloring {r : A → B → Prop}
    (rows : ∀ a, (nb r a).card = 3) (cols : ∀ b, (nb (fun b a => r a b) b).card = 3) :
    ∃ e : Fin 3 → A ≃ B, (∀ i a, r a (e i a)) ∧
      (∀ a, Function.Injective (fun i => e i a)) ∧
      ∀ a b, r a b → ∃ i, e i a = b := by
  classical
  obtain ⟨e0,h0⟩ := regularMatch (by decide : 0 < 3) rows cols
  let r1 := drop r e0
  have row1 (a : A) : (nb r1 a).card = 2 := by rw [drop_rows r e0 h0,rows a]
  have col1 (b : B) : (nb (fun b a => r1 a b) b).card = 2 := by rw [drop_cols r e0 h0,cols b]
  obtain ⟨e1,h1⟩ := regularMatch (by decide : 0 < 2) row1 col1
  let r2 := drop r1 e1
  have row2 (a : A) : (nb r2 a).card = 1 := by rw [drop_rows r1 e1 h1,row1 a]
  have col2 (b : B) : (nb (fun b a => r2 a b) b).card = 1 := by rw [drop_cols r1 e1 h1,col1 b]
  obtain ⟨e2,h2⟩ := regularMatch (by decide : 0 < 1) row2 col2
  let e : Fin 3 → (A ≃ B) := ![e0,e1,e2]
  have good (i : Fin 3) (a : A) : r a (e i a) := by
    fin_cases i
    · exact h0 a
    · exact (h1 a).1
    · exact (h2 a).1.1
  have distinct (a : A) : Function.Injective (fun i => e i a) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact False.elim ((h1 a).2 hij)
      | exact False.elim ((h1 a).2 hij.symm)
      | exact False.elim ((h2 a).1.2 hij)
      | exact False.elim ((h2 a).1.2 hij.symm)
      | exact False.elim ((h2 a).2 hij)
      | exact False.elim ((h2 a).2 hij.symm)
  refine ⟨e,good,distinct,?_⟩
  intro a b hb
  have eq : Finset.univ.image (fun i => e i a) = nb r a := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
      exact (mem_nb r a _).mpr (good i a)
    · rw [Finset.card_image_of_injective _ (distinct a), rows a, Finset.card_univ, Fintype.card_fin]
  have bm : b ∈ Finset.univ.image (fun i => e i a) := eq ▸ (mem_nb r a b).mpr hb
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp bm
  exact ⟨i,hi⟩

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Colors

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Component

open SimpleGraph Existence

variable {n : Nat} {G : SimpleGraph (V n)}

private abbrev Left (C : G.ConnectedComponent) := {i : Fin n // Sum.inl i ∈ C.supp}
private abbrev Right (C : G.ConnectedComponent) := {i : Fin n // Sum.inr i ∈ C.supp}

private def sides (C : G.ConnectedComponent) : Left C ⊕ Right C ≃ C where
  toFun := Sum.elim (fun a => ⟨Sum.inl a.val,a.property⟩) (fun b => ⟨Sum.inr b.val,b.property⟩)
  invFun := fun x => match x with
    | ⟨Sum.inl a,ha⟩ => Sum.inl ⟨a,ha⟩
    | ⟨Sum.inr b,hb⟩ => Sum.inr ⟨b,hb⟩
  left_inv := by rintro (⟨a,ha⟩ | ⟨b,hb⟩) <;> rfl
  right_inv := by rintro ⟨(a | b),h⟩ <;> rfl

private def relat (C : G.ConnectedComponent) (a : Left C) (b : Right C) :=
  G.Adj (Sum.inl a.val) (Sum.inr b.val)

private theorem row_ncard (C : G.ConnectedComponent) (hb : Bip G) (a : Left C) :
    {b : Right C | relat C a b}.ncard = (G.neighborSet (Sum.inl a.val)).ncard := by
  apply Set.BijOn.ncard_eq (f := fun b : Right C => Sum.inr b.val)
  refine ⟨fun _ hb => hb, ?_, ?_⟩
  · intro b _ c _ h
    exact Subtype.ext (Sum.inr.inj h)
  · intro x hx
    rcases hb hx with ⟨_,b,_,rfl⟩ | ⟨_,_,hf,_⟩
    · let b' : Right C := ⟨b,C.mem_supp_of_adj_mem_supp a.property hx⟩
      exact ⟨b',hx,rfl⟩
    · cases hf

private theorem col_ncard (C : G.ConnectedComponent) (hb : Bip G) (b : Right C) :
    {a : Left C | relat C a b}.ncard = (G.neighborSet (Sum.inr b.val)).ncard := by
  apply Set.BijOn.ncard_eq (f := fun a : Left C => Sum.inl a.val)
  refine ⟨fun _ h => SimpleGraph.Adj.symm h, ?_, ?_⟩
  · intro a _ c _ h
    exact Subtype.ext (Sum.inl.inj h)
  · intro x hx
    rcases hb hx with ⟨_,_,hf,_⟩ | ⟨a,_,_,rfl⟩
    · cases hf
    · let a' : Left C := ⟨a,C.mem_supp_of_adj_mem_supp b.property hx⟩
      exact ⟨a',SimpleGraph.Adj.symm hx,rfl⟩

def Colored {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) (u v : V s) : Prop :=
  ∃ x : Fin s, ∃ i : Fin 3,
    (u = Sum.inl x ∧ v = Sum.inr (e i x)) ∨ (v = Sum.inl x ∧ u = Sum.inr (e i x))

theorem model (hb : Bip G) (degree : ∀ x, (G.neighborSet x).ncard = 3) (root : Fin n) :
    ∃ s : Nat, 0 < s ∧ s ≤ n ∧
      ∃ (emb : V s ↪ V n) (e : Fin 3 → Equiv.Perm (Fin s)),
        (G.comap emb).Preconnected ∧ (∀ u v, (G.comap emb).Adj u v ↔ Colored e u v) ∧
        (∀ x, Function.Injective (fun i => e i x)) := by
  classical
  let C := G.connectedComponentMk (Sum.inl root)
  letI : Fintype (Left C) := Fintype.ofFinite _
  letI : Fintype (Right C) := Fintype.ofFinite _
  have rows (a : Left C) : (Colors.nb (relat C) a).card = 3 := by
    have eq : (Colors.nb (relat C) a : Set (Right C)) = {b | relat C a b} := by
      ext b
      exact Colors.mem_nb _ _ _
    rw [← Set.ncard_coe_finset, eq,row_ncard C hb a,degree]
  have cols (b : Right C) : (Colors.nb (fun b a => relat C a b) b).card = 3 := by
    have eq : (Colors.nb (fun b a => relat C a b) b : Set (Left C)) = {a | relat C a b} := by
      ext a
      exact Colors.mem_nb _ _ _
    rw [← Set.ncard_coe_finset,eq,col_ncard C hb b,degree]
  obtain ⟨f,good,distinct,allEdges⟩ := Colors.coloring rows cols
  let s := Fintype.card (Left C)
  let lo : Left C ≃ Fin s := Fintype.equivFin _
  let ro : Right C ≃ Fin s := (f 0).symm.trans lo
  let turn : V s ≃ C := (Equiv.sumCongr lo.symm ro.symm).trans (sides C)
  let emb : V s ↪ V n := turn.toEmbedding.trans (Function.Embedding.subtype (· ∈ C.supp))
  let e (i : Fin 3) : Equiv.Perm (Fin s) := lo.symm.trans ((f i).trans ro)
  have hs : 0 < s := by
    let lroot : Left C := ⟨root,rfl⟩
    exact (lo lroot).isLt |> Nat.zero_lt_of_lt
  have hsize : s ≤ n := by
    change Fintype.card (Left C) ≤ n
    exact (Fintype.card_le_of_injective (Subtype.val : Left C → Fin n)
      Subtype.val_injective).trans_eq (Fintype.card_fin n)
  have hconn : (G.comap emb).Preconnected :=
    (SimpleGraph.Iso.comap turn C.toSimpleGraph).preconnected_iff.mpr C.connected_toSimpleGraph.preconnected
  refine ⟨s,hs,hsize,emb,e,hconn,?_,?_⟩
  · intro u v
    have lr (a b : Fin s) : (G.comap emb).Adj (Sum.inl a) (Sum.inr b) ↔ ∃ i, e i a = b := by
      change relat C (lo.symm a) (ro.symm b) ↔ _
      constructor
      · intro h
        obtain ⟨i,hi⟩ := allEdges _ _ h
        exact ⟨i, (congrArg ro hi).trans (ro.apply_symm_apply b)⟩
      · rintro ⟨i,hi⟩
        have hr : f i (lo.symm a) = ro.symm b := (ro.eq_symm_apply).mpr hi
        exact hr ▸ good i (lo.symm a)
    cases u with
    | inl a =>
        cases v with
        | inl b =>
            have no : ¬ (G.comap emb).Adj (Sum.inl a) (Sum.inl b) := by
              intro h
              rcases hb h with ⟨_,_,_,hc⟩ | ⟨_,_,hc,_⟩ <;> cases hc
            simpa [Colored] using no
        | inr b =>
            simpa [Colored,eq_comm] using lr a b
    | inr a =>
        cases v with
        | inl b =>
            rw [SimpleGraph.adj_comm]
            simpa [Colored,eq_comm] using lr b a
        | inr b =>
            have no : ¬ (G.comap emb).Adj (Sum.inr a) (Sum.inr b) := by
              intro h
              rcases hb h with ⟨_,_,hc,_⟩ | ⟨_,_,_,hc⟩ <;> cases hc
            simpa [Colored] using no
  · intro x i j he
    exact distinct (lo.symm x) (ro.injective he)

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Component

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Labels

def port (i : Fin 3) (j : Nat) : Prop := i = 0 ∧ j < 2
def inside (s : Nat) (i : Fin 3) (j : Nat) : Prop :=
  if i = 0 then j < s+1 else j < s

def label (right : Bool) (i : Fin 3) (k : Nat) : Nat :=
  if i = 0 then if k = 0 then right.toNat else k+1 else k

theorem label_injective (right : Bool) (i : Fin 3) :
    Function.Injective (label right i) := by
  intro k l h
  by_cases hi : i = 0
  · have hb : right.toNat ≤ 1 := by cases right <;> decide
    by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [label,hi,hk,hl] at h ⊢ <;> omega
  · simpa [label,hi] using h

theorem label_inside {s : Nat} (right : Bool) (i : Fin 3) (k : Fin s) :
    inside s i (label right i k.val) := by
  by_cases hi : i = 0
  · have hb : right.toNat ≤ 1 := by cases right <;> decide
    have hk := k.isLt
    by_cases hz : k.val = 0 <;> simp [label, inside, hi,hz] <;> omega
  · simpa [label, inside, hi] using k.isLt

theorem cross {s : Nat} (i : Fin 3) (a b : Fin s) :
    label false i a.val = label true i b.val ↔ a = b ∧ (i ≠ 0 ∨ a.val ≠ 0) := by
  by_cases hi : i = 0
  · by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    all_goals simp [label,hi,ha,hb,Fin.ext_iff] <;> omega
  · simp [label,hi,Fin.ext_iff]

theorem label_exists {s : Nat} (hs : 0 < s) (right : Bool) (i : Fin 3) (j : Nat)
    (hj : inside s i j) :
    (∃ k : Fin s, label right i k.val = j) ↔ ¬port i j ∨ j = right.toNat := by
  by_cases hi : i = 0
  · simp [inside,hi] at hj
    constructor
    · rintro ⟨k,rfl⟩
      by_cases hz : k.val = 0
      · exact Or.inr (by simp [label,hi,hz])
      · exact Or.inl (by
          simp [label,port,hi,hz])
    · rintro (h | rfl)
      · have h₂ : 2 ≤ j := by
          simp [port,hi] at h
          omega
        refine ⟨⟨j-1,by omega⟩,?_⟩
        simp [label,hi,show j-1 ≠ 0 by omega]
        omega
      · exact ⟨⟨0,hs⟩,by simp [label,hi]⟩
  · have hj' : j < s := by simpa [inside,hi] using hj
    simp [port,hi]
    exact ⟨⟨j,hj'⟩,by simp [label,hi]⟩

abbrev Triple := Fin 3 → Nat

def left {s : Nat} (x : Fin s) : Triple := fun i => label false i x.val

def right {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) (y : Fin s) : Triple :=
  fun i => label true i ((e i).symm y).val

def encode {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) : Fin s ⊕ Fin s → Triple :=
  Sum.elim left (right e)

theorem encode_injective {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) :
    Function.Injective (encode e) := by
  intro x y he
  cases x with
  | inl x =>
      cases y with
      | inl y =>
          have h : label false 1 x.val = label false 1 y.val := congrFun he 1
          exact congrArg Sum.inl (Fin.ext (label_injective false 1 h))
      | inr y =>
          have at1 : e 1 x = y := by
            have h : label false 1 x.val = label true 1 ((e 1).symm y).val := congrFun he 1
            have hh := (cross 1 x ((e 1).symm y)).mp h
            exact (congrArg (e 1) hh.1).trans ((e 1).apply_symm_apply y)
          have at2 : e 2 x = y := by
            have h : label false 2 x.val = label true 2 ((e 2).symm y).val := congrFun he 2
            have hh := (cross 2 x ((e 2).symm y)).mp h
            exact (congrArg (e 2) hh.1).trans ((e 2).apply_symm_apply y)
          have ec : (1 : Fin 3) = 2 := ed x (at1.trans at2.symm)
          exact False.elim ((by decide : (1 : Fin 3) ≠ 2) ec)
  | inr x =>
      cases y with
      | inl y =>
          have flip : encode e (Sum.inl y) = encode e (Sum.inr x) := he.symm
          have h1 := (cross 1 y ((e 1).symm x)).mp (congrFun flip 1)
          have h2 := (cross 2 y ((e 2).symm x)).mp (congrFun flip 2)
          have p1 := (congrArg (e 1) h1.1).trans ((e 1).apply_symm_apply x)
          have p2 := (congrArg (e 2) h2.1).trans ((e 2).apply_symm_apply x)
          have ec : (1 : Fin 3) = 2 := ed y (p1.trans p2.symm)
          exact False.elim ((by decide : (1 : Fin 3) ≠ 2) ec)
      | inr y =>
          have h : label true 1 ((e 1).symm x).val = label true 1 ((e 1).symm y).val :=
            congrFun he 1
          exact congrArg Sum.inr ((e 1).symm.injective (Fin.ext (label_injective true 1 h)))

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Labels

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Board

open Labels
open Classical

noncomputable section

def P {s : Nat} : Finset Triple :=
  Finset.univ.image (left (s := s))

def Q {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) : Finset Triple :=
  Finset.univ.image (right e)

def B {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) : Finset Triple :=
  P (s := s) ∪ Q e

theorem overall {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) :
    (B e).card = 2 * s ∧ (P (s := s)).card = s ∧ (Q e).card = s ∧
      Disjoint (P (s := s)) (Q e) ∧ P (s := s) ∪ Q e = B e := by
  have hinj := encode_injective e ed
  have hp : (P (s := s)).card = s := by
    have hinjP : Function.Injective (left (s := s)) := by
      intro x y h
      exact Sum.inl.inj (hinj (show encode e (.inl x) = encode e (.inl y) from h))
    simp only [P, Finset.card_image_of_injective _ hinjP, Finset.card_univ, Fintype.card_fin]
  have hq : (Q e).card = s := by
    have hinjQ : Function.Injective (right e) := by
      intro x y h
      exact Sum.inr.inj (hinj (show encode e (.inr x) = encode e (.inr y) from h))
    simp only [Q, Finset.card_image_of_injective _ hinjQ, Finset.card_univ, Fintype.card_fin]
  have hd : Disjoint (P (s := s)) (Q e) := by
    rw [Finset.disjoint_left]
    intro t hP hQ
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hQ
    have he : encode e (.inl x) = encode e (.inr y) := hy.symm
    cases hinj he
  refine ⟨?_, hp, hq, hd, rfl⟩
  rw [B, Finset.card_union_of_disjoint hd, hp, hq]
  omega

theorem range {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s))
    (t : Triple) (ht : t ∈ B e) (i : Fin 3) : inside s i (t i) := by
  rcases Finset.mem_union.mp ht with hP | hQ
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
    exact label_inside false i x
  · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hQ
    exact label_inside true i ((e i).symm y)

private theorem countImage {s : Nat} (f : Fin s → Triple) (i : Fin 3) (j : Nat)
    (hi : Function.Injective (fun x => f x i)) :
    ((Finset.univ.image f).filter (fun t => t i = j)).card =
      (if ∃ x : Fin s, f x i = j then 1 else 0) := by
  by_cases h : ∃ x : Fin s, f x i = j
  · obtain ⟨x, hx⟩ := h
    have he : ((Finset.univ.image f).filter (fun t => t i = j)) = {f x} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨y, rfl⟩, hy⟩
        exact congrArg f (hi (hy.trans hx.symm))
      · rintro rfl
        exact ⟨⟨x, rfl⟩, hx⟩
    rw [he, Finset.card_singleton, ite_eq_left ⟨x, hx⟩]
  · have he : ((Finset.univ.image f).filter (fun t => t i = j)) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨x, rfl⟩, hx⟩
      exact h ⟨x, hx⟩
    rw [he, Finset.card_empty, ite_eq_right h]

theorem left_degree {s : Nat} (hs : 0 < s) (i : Fin 3) (j : Nat) (hj : inside s i j) :
    ((P (s := s)).filter (fun t => t i = j)).card = (if ¬port i j ∨ j = 0 then 1 else 0) := by
  have hinj : Function.Injective (fun x : Fin s => left x i) := by
    intro x y h
    exact Fin.ext (label_injective false i h)
  simpa only [P, left, label_exists hs false i j hj, Bool.toNat_false]
    using countImage (left (s := s)) i j hinj

theorem right_degree {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (i : Fin 3) (j : Nat) (hj : inside s i j) :
    ((Q e).filter (fun t => t i = j)).card = (if ¬port i j ∨ j = 1 then 1 else 0) := by
  have hinj : Function.Injective (fun y : Fin s => right e y i) := by
    intro y z h
    exact (e i).symm.injective (Fin.ext (label_injective true i h))
  have hpre : (∃ y : Fin s, right e y i = j) ↔ ∃ x : Fin s, label true i x.val = j := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(e i).symm y, hy⟩
    · rintro ⟨x, hx⟩
      exact ⟨e i x, by simpa only [right, Equiv.symm_apply_apply] using hx⟩
  simpa only [Q, hpre, label_exists hs true i j hj, Bool.toNat_true]
    using countImage (right e) i j hinj

theorem degree {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x))
    (i : Fin 3) (j : Nat) (hj : inside s i j) :
    ((B e).filter (fun t => t i = j)).card = (if port i j then 1 else 2) := by
  have hd := (overall e ed).2.2.2.1.mono
    (Finset.filter_subset (fun (t : Triple) => t i = j) (P (s := s)))
    (Finset.filter_subset (fun (t : Triple) => t i = j) (Q e))
  rw [B, Finset.filter_union, Finset.card_union_of_disjoint hd,
    left_degree hs i j hj, right_degree hs e i j hj]
  by_cases h : port i j
  · have hsmall : j < 2 := h.2
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl <;> simp [h]
  · simp [h]

theorem port_counts {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (j : Fin 2) :
    ((P (s := s)).filter (fun t => t 0 = j.val)).card = (if j.val = 0 then 1 else 0) ∧
      ((Q e).filter (fun t => t 0 = j.val)).card = (if j.val = 1 then 1 else 0) := by
  have hp : port 0 j.val := ⟨rfl, j.isLt⟩
  have hj : inside s 0 j.val := by
    have hsmall := j.isLt
    change j.val < s + 1
    omega
  constructor
  · simpa [hp] using left_degree hs 0 j.val hj
  · simpa [hp] using right_degree hs e 0 j.val hj

theorem exact_counts {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let port := fun (i : Fin 3) (j : Nat) => i = 0 ∧ j < 2
    let inside := fun (i : Fin 3) (j : Nat) => if i = 0 then j < s+1 else j < s
    (B e).card = 2 * s ∧ (P (s := s)).card = s ∧ (Q e).card = s ∧
    Disjoint (P (s := s)) (Q e) ∧ P (s := s) ∪ Q e = B e ∧
    (∀ t ∈ B e, ∀ i, inside i (t i)) ∧
    (∀ i j, inside i j → ((B e).filter (fun t => t i = j)).card = if port i j then 1 else 2) ∧
    (∀ j : Fin 2, ((P (s:=s)).filter (fun t => t 0 = j.val)).card = (if j.val = 0 then 1 else 0) ∧
      ((Q e).filter (fun t => t 0 = j.val)).card = (if j.val = 1 then 1 else 0)) := by
  dsimp only
  obtain ⟨hb, hP, hQ, hd, _⟩ := overall e ed
  refine ⟨hb, hP, hQ, hd, ?_, ?_, ?_, ?_⟩
  · ext t
    simp [B]
  · intro t ht i
    have h := range e t ht i
    by_cases hi : i = 0 <;> simpa [Labels.inside, hi] using h
  · intro i j hj
    have hj' : Labels.inside s i j := by
      by_cases hi : i = 0 <;> simpa [Labels.inside, hi] using hj
    convert degree hs e ed i j hj' using 1 <;> (try simp only [Labels.port]) <;> congr
  · intro j
    obtain ⟨hp, hq⟩ := port_counts hs e j
    constructor
    · convert hp using 1 <;> congr
    · convert hq using 1 <;> congr

end

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Board

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Tape

theorem cycle_of_fin {V : Type*} {G : SimpleGraph V} {k : Nat} [NeZero k]
    (hk : 3 ≤ k) (e : Fin k → V) (inj : Function.Injective e)
    (adj : ∀ i, G.Adj (e i) (e (i+1))) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = k := by
  cases k with
  | zero => omega
  | succ n =>
      let vertices := List.ofFn e
      have nonempty : vertices ≠ [] := by
        simp [vertices]
      have chain : vertices.IsChain G.Adj := by
        simp only [vertices, List.isChain_iff_getElem, List.getElem_ofFn, List.length_ofFn]
        intro i hi
        let j : Fin (n+1) := ⟨i, by omega⟩
        have notLast : j ≠ Fin.last n := by
          intro same
          have value : i = n := congrArg Fin.val same
          omega
        have next : j+1 = (⟨i+1, hi⟩ : Fin (n+1)) := by
          apply Fin.ext
          rw [Fin.val_add_one, ite_eq_right notLast]
        change G.Adj (e j) (e ⟨i+1, hi⟩)
        rw [← next]
        exact adj j
      have first : vertices.head nonempty = e 0 := List.head_ofFn nonempty
      have last : vertices.getLast nonempty = e (Fin.last n) := List.getLast_ofFn_succ e
      have closing : G.Adj (vertices.getLast nonempty) (vertices.head nonempty) := by
        rw [last, first]
        simpa only [Fin.last_add_one] using adj (Fin.last n)
      let walk := SimpleGraph.Walk.ofSupport vertices nonempty chain
      let closed := walk.concat closing
      have length : closed.length = n+1 := by
        simp [closed, walk, vertices, SimpleGraph.Walk.length_concat]
      refine ⟨vertices.head nonempty, closed, ?_, length⟩
      apply SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
      refine ⟨?_, by rwa [length]⟩
      change (walk.concat closing).dropLast.IsPath
      rw [SimpleGraph.Walk.dropLast_concat, SimpleGraph.Walk.isPath_copy,
        SimpleGraph.Walk.isPath_def]
      change (SimpleGraph.Walk.ofSupport vertices nonempty chain).support.Nodup
      rw [SimpleGraph.Walk.support_ofSupport]
      exact List.nodup_ofFn.mpr inj

theorem dist_of_fin {V : Type*} {G : SimpleGraph V} {l : Nat} (e : Fin (l+1) → V)
    (h : ∀ j : Fin l, e j.castSucc = e j.succ ∨ G.Adj (e j.castSucc) (e j.succ)) :
    G.edist (e 0) (e (Fin.last l)) ≤ (l : ℕ∞) := by
  have partial_bound : ∀ (i : Nat) (hi : i < l+1), G.edist (e 0) (e ⟨i, hi⟩) ≤ (i : ℕ∞) := by
    intro i
    induction i with
    | zero =>
        intro hi
        change G.edist (e 0) (e 0) ≤ 0
        rw [SimpleGraph.edist_self]
    | succ i ih =>
        intro hi
        let j : Fin l := ⟨i, by omega⟩
        have first : G.edist (e 0) (e j.castSucc) ≤ (i : ℕ∞) := ih (by omega)
        have step : G.edist (e j.castSucc) (e j.succ) ≤ 1 := by
          rcases h j with same | adj
          · simp [same]
          · exact (SimpleGraph.edist_eq_one_iff_adj.mpr adj).le
        change G.edist (e 0) (e j.succ) ≤ ((i+1 : Nat) : ℕ∞)
        rw [Nat.cast_add, Nat.cast_one]
        exact SimpleGraph.edist_triangle.trans (add_le_add first step)
  exact partial_bound l (Nat.lt_succ_self _)

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Tape

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Spectrum

open Labels Board

def Exact {s : Nat} (W : Finset Triple) : Prop :=
  ∀ i j, inside s i j → ¬ port i j → (W.filter (fun t => t i = j)).card = 1

private theorem nonport {s : Nat} (i : Fin 3) (x : Fin s)
    (good : i ≠ 0 ∨ x.val ≠ 0) : ¬ port i (left x i) := by
  rintro ⟨hi, small⟩
  have hx := good.resolve_left (fun different => different hi)
  simp [left, label, hi, hx] at small

private theorem different {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) (x y : Fin s) : left x ≠ right e y := by
  intro he
  have eq : encode e (Sum.inl x) = encode e (Sum.inr y) := he
  cases encode_injective e ed eq

private theorem fiber {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) (i : Fin 3) (x : Fin s)
    (good : i ≠ 0 ∨ x.val ≠ 0) :
    ((B e).filter (fun t => t i = left x i)) = {left x, right e (e i x)} := by
  have right_eq : right e (e i x) i = left x i := by
    have same := (cross i x x).mpr ⟨rfl, good⟩
    simpa only [left, right, Equiv.symm_apply_apply] using same.symm
  have left_mem : left x ∈ B e := Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have right_mem : right e (e i x) ∈ B e := Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ (e i x)))
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hr
    · exact Finset.mem_filter.mpr ⟨left_mem, rfl⟩
    · rw [Finset.mem_singleton.mp hr]
      exact Finset.mem_filter.mpr ⟨right_mem, right_eq⟩
  · rw [degree hs e ed i (left x i) (label_inside false i x), ite_eq_right (nonport i x good)]
    simp [different e ed x (e i x)]

private theorem rule_of_exact {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) {W : Finset Triple} (sub : W ⊆ B e)
    (exactW : Exact (s := s) W) (i : Fin 3) (x : Fin s) (good : i ≠ 0 ∨ x.val ≠ 0) :
    left x ∈ W ↔ right e (e i x) ∉ W := by
  have right_eq : right e (e i x) i = left x i := by
    have same := (cross i x x).mpr ⟨rfl, good⟩
    simpa only [left, right, Equiv.symm_apply_apply] using same.symm
  have one := exactW i (left x i) (label_inside false i x) (nonport i x good)
  obtain ⟨w0, only⟩ := Finset.card_eq_one.mp one
  constructor
  · intro left_in right_in
    have hleft : left x ∈ W.filter (fun t => t i = left x i) :=
      Finset.mem_filter.mpr ⟨left_in, rfl⟩
    have hright : right e (e i x) ∈ W.filter (fun t => t i = left x i) :=
      Finset.mem_filter.mpr ⟨right_in, right_eq⟩
    rw [only] at hleft hright
    exact different e ed x (e i x)
      ((Finset.mem_singleton.mp hleft).trans (Finset.mem_singleton.mp hright).symm)
  · intro right_out
    have mem : w0 ∈ W.filter (fun t => t i = left x i) := by simp [only]
    have w_in := (Finset.mem_filter.mp mem).1
    have b_in : w0 ∈ (B e).filter (fun t => t i = left x i) :=
      Finset.mem_filter.mpr ⟨sub w_in, (Finset.mem_filter.mp mem).2⟩
    rw [fiber hs e ed i x good] at b_in
    rcases Finset.mem_insert.mp b_in with hleft | hright
    · simpa only [hleft] using w_in
    · have same : w0 = right e (e i x) := Finset.mem_singleton.mp hright
      exact (right_out (same ▸ w_in)).elim

private theorem eq_of_card_and_off_point {A : Type*} [DecidableEq A] (S T : Finset A)
    (x : A) (card : S.card = T.card) (off : ∀ y ≠ x, y ∈ S ↔ y ∈ T) : S = T := by
  by_cases hx : x ∈ S
  · symm
    refine Finset.eq_of_subset_of_card_le ?_ card.le
    intro y hy
    by_cases same : y = x
    · simpa only [same] using hx
    · exact (off y same).mpr hy
  · refine Finset.eq_of_subset_of_card_le ?_ card.symm.le
    intro y hy
    have different : y ≠ x := fun same => hx (same ▸ hy)
    exact (off y different).mp hy

private theorem all_rules {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) {W : Finset Triple} (sub : W ⊆ B e)
    (exactW : Exact (s := s) W) : ∀ (i : Fin 3) (x : Fin s),
    left x ∈ W ↔ right e (e i x) ∉ W := by
  classical
  let L : Finset (Fin s) := Finset.univ.filter (fun x => left x ∈ W)
  let R : Finset (Fin s) := Finset.univ.filter (fun y => right e y ∉ W)
  let moved (i : Fin 3) : Finset (Fin s) := Finset.univ.filter (fun x => right e (e i x) ∉ W)
  have count (i : Fin 3) : (moved i).card = R.card := by
    have map_eq : (moved i).map (e i).toEmbedding = R := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        simpa [moved, R] using hx
      · intro hy
        refine Finset.mem_map.mpr ⟨(e i).symm y, ?_, (e i).apply_symm_apply y⟩
        simpa [moved, R] using hy
    rw [← map_eq, Finset.card_map]
  have eq_one : L = moved 1 := by
    ext x
    simpa [L, moved] using rule_of_exact hs e ed sub exactW 1 x (Or.inl (by decide))
  let z : Fin s := ⟨0, hs⟩
  have eq_zero : L = moved 0 := by
    apply eq_of_card_and_off_point _ _ z
    · rw [eq_one, count, count]
    · intro x hx
      have nz : x.val ≠ 0 := fun hh => hx (Fin.ext hh)
      simpa [L, moved] using rule_of_exact hs e ed sub exactW 0 x (Or.inr nz)
  intro i x
  by_cases i0 : i = 0
  · subst i
    have membership : x ∈ L ↔ x ∈ moved 0 := by rw [eq_zero]
    simpa [L, moved] using membership
  · exact rule_of_exact hs e ed sub exactW i x (Or.inl i0)

theorem exact_iff {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) {G : SimpleGraph (Fin s ⊕ Fin s)}
    (conn : G.Preconnected) (adj : ∀ u v, G.Adj u v ↔ Component.Colored e u v)
    (W : Finset Triple) (sub : W ⊆ B e) :
    Exact (s := s) W ↔ W = P (s := s) ∨ W = Q e := by
  constructor
  · intro exactW
    have rules := all_rules hs e ed sub exactW
    let on (u : Fin s ⊕ Fin s) : Prop :=
      Sum.elim (fun x => left x ∈ W) (fun y => right e y ∉ W) u
    have agree_edge (u v : Fin s ⊕ Fin s) (h : G.Adj u v) : on u ↔ on v := by
      rcases (adj u v).mp h with ⟨x, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact rules i x
      · exact (rules i x).symm
    have agree (u v : Fin s ⊕ Fin s) : on u ↔ on v := by
      obtain ⟨path⟩ := conn u v
      induction path with
      | nil => exact Iff.rfl
      | cons h _ ih => exact (agree_edge _ _ h).trans ih
    let z : Fin s := ⟨0, hs⟩
    by_cases take_left : left z ∈ W
    · have left_all (x : Fin s) : left x ∈ W := (agree (.inl z) (.inl x)).mp take_left
      have right_none (y : Fin s) : right e y ∉ W := (agree (.inl z) (.inr y)).mp take_left
      refine Or.inl (Finset.Subset.antisymm ?_ ?_)
      · intro t ht
        rcases Finset.mem_union.mp (sub ht) with hp | hq
        · exact hp
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
          exact (right_none y ht).elim
      · intro t ht
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
        exact left_all x
    · have left_none (x : Fin s) : left x ∉ W := fun hx =>
        take_left ((agree (.inl z) (.inl x)).mpr hx)
      have right_all (y : Fin s) : right e y ∈ W := by
        by_contra none
        exact take_left ((agree (.inl z) (.inr y)).mpr none)
      refine Or.inr (Finset.Subset.antisymm ?_ ?_)
      · intro t ht
        rcases Finset.mem_union.mp (sub ht) with hp | hq
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
          exact (left_none x ht).elim
        · exact hq
      · intro t ht
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
        exact right_all y
  · rintro (rfl | rfl) i j inside_j nonport_j
    · simpa [nonport_j] using left_degree hs i j inside_j
    · simpa [nonport_j] using right_degree hs e i j inside_j

theorem exact_iff_raw {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) {G : SimpleGraph (Fin s ⊕ Fin s)}
    (conn : G.Preconnected) (adj : ∀ u v, G.Adj u v ↔ Component.Colored e u v)
    (W : Finset Triple) (sub : W ⊆ B e) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (∀ (i : Fin 3) (j : Nat), (if i = 0 then j < s+1 else j < s) → ¬ (i = 0 ∧ j < 2) →
      (W.filter (fun t => t i = j)).card = 1) ↔ W = P (s := s) ∨ W = Q e := by
  rw [← exact_iff hs e ed conn adj W sub]
  constructor
  · intro raw i j inside_j nonport_j
    have hInside : @ite Prop (i = 0) (Classical.propDecidable _) (j < s+1) (j < s) := by
      by_cases hi : i = 0 <;> simpa [Labels.inside, hi] using inside_j
    convert raw i j hInside nonport_j using 1 <;> congr
  · intro wrapped i j inside_j nonport_j
    have hInside : Labels.inside s i j := by
      by_cases hi : i = 0 <;> simpa [Labels.inside, hi] using inside_j
    convert wrapped i j hInside nonport_j using 1 <;> congr

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Spectrum

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Geometry

open scoped ENat

variable {s g : Nat} {G : SimpleGraph (Fin s ⊕ Fin s)}
variable {e : Fin 3 → Equiv.Perm (Fin s)}

private def zero (hs : 0 < s) : Fin s := ⟨0,hs⟩

private def deleted (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (G : SimpleGraph (Fin s ⊕ Fin s)) : SimpleGraph (Fin s ⊕ Fin s) :=
  G.deleteEdges ({s(Sum.inl (zero hs),Sum.inr (e 0 (zero hs)))} : Set (Sym2 (Fin s ⊕ Fin s)))

private theorem represented (e : Fin 3 → Equiv.Perm (Fin s)) {t : Labels.Triple}
    (ht : t ∈ Board.B e) : ∃ u, Labels.encode e u = t := by
  rcases Finset.mem_union.mp ht with hx | hy
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨Sum.inl x,rfl⟩
  · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨Sum.inr y,rfl⟩

private theorem match_shared {u w : Fin s ⊕ Fin s} (hne : u ≠ w) (i : Fin 3)
    (same : Labels.encode e u i = Labels.encode e w i) :
    ∃ a : Fin s, ((u = Sum.inl a ∧ w = Sum.inr (e i a)) ∨
      (w = Sum.inl a ∧ u = Sum.inr (e i a))) ∧ (i ≠ 0 ∨ a.val ≠ 0) := by
  cases u with
  | inl a =>
      cases w with
      | inl b =>
          have h : Labels.label false i a.val = Labels.label false i b.val := same
          exact (hne (congrArg Sum.inl (Fin.ext (Labels.label_injective false i h)))).elim
      | inr b =>
          have h : Labels.label false i a.val = Labels.label true i ((e i).symm b).val := same
          obtain ⟨he,hport⟩ := (Labels.cross i a ((e i).symm b)).mp h
          have perm : e i a = b := (congrArg (e i) he).trans ((e i).apply_symm_apply b)
          exact ⟨a,Or.inl ⟨rfl,congrArg Sum.inr perm.symm⟩,hport⟩
  | inr a =>
      cases w with
      | inl b =>
          have h : Labels.label false i b.val = Labels.label true i ((e i).symm a).val := same.symm
          obtain ⟨he,hport⟩ := (Labels.cross i b ((e i).symm a)).mp h
          have perm : e i b = a := (congrArg (e i) he).trans ((e i).apply_symm_apply a)
          exact ⟨b,Or.inr ⟨rfl,congrArg Sum.inr perm.symm⟩,hport⟩
      | inr b =>
          have h : Labels.label true i ((e i).symm a).val =
              Labels.label true i ((e i).symm b).val := same
          have ab := (e i).symm.injective (Fin.ext (Labels.label_injective true i h))
          exact (hne (congrArg Sum.inr ab)).elim

private theorem unique_color (ed : ∀ x, Function.Injective (fun i => e i x))
    {u w : Fin s ⊕ Fin s} (hne : u ≠ w) {i j : Fin 3}
    (hi : Labels.encode e u i = Labels.encode e w i)
    (hj : Labels.encode e u j = Labels.encode e w j) : i = j := by
  obtain ⟨a,hma,_⟩ := match_shared hne i hi
  obtain ⟨b,hmb,_⟩ := match_shared hne j hj
  rcases hma with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hmb with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
    · have same : a = b := Sum.inl.inj h₁
      subst b
      exact ed a (Sum.inr.inj h₂)
    · cases h₁
  · rcases hmb with ⟨h₁,_⟩ | ⟨h₁,h₂⟩
    · cases h₁
    · have same : a = b := Sum.inl.inj h₁
      subst b
      exact ed a (Sum.inr.inj h₂)

private theorem adj_of_shared (hs : 0 < s)
    (ed : ∀ x, Function.Injective (fun i => e i x))
    (adj : ∀ u w, G.Adj u w ↔ Component.Colored e u w)
    {u w : Fin s ⊕ Fin s} (hne : u ≠ w) (i : Fin 3)
    (same : Labels.encode e u i = Labels.encode e w i) :
    (deleted hs e G).Adj u w := by
  obtain ⟨a,matchHW,hport⟩ := match_shared hne i same
  have forwards : (deleted hs e G).Adj (Sum.inl a) (Sum.inr (e i a)) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(adj _ _).mpr ⟨a,i,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    intro removed
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp removed) with ⟨he₁,he₂⟩ | ⟨he₁,_⟩
    · have az : a = zero hs := Sum.inl.inj he₁
      subst a
      have hi : i = 0 := ed _ (Sum.inr.inj he₂)
      exact hport.elim (fun hp => hp hi) (fun hp => hp rfl)
    · cases he₁
  rcases matchHW with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact forwards
  · exact forwards.symm

private theorem at_port_zero (hs : 0 < s) {u : Fin s ⊕ Fin s}
    (h : Labels.encode e u 0 = 0) : u = Sum.inl (zero hs) := by
  cases u with
  | inl a =>
      have hzero : Labels.label false (0 : Fin 3) (zero hs).val = 0 := by
        simp [Labels.label,zero]
      have he : Labels.label false 0 a.val = 0 := h
      exact congrArg Sum.inl (Fin.ext (Labels.label_injective false 0 (he.trans hzero.symm)))
  | inr b =>
      change Labels.label true 0 ((e 0).symm b).val = 0 at h
      by_cases hz : ((e 0).symm b).val = 0 <;> simp [Labels.label,hz] at h

private theorem at_port_one (hs : 0 < s) {u : Fin s ⊕ Fin s}
    (h : Labels.encode e u 0 = 1) : u = Sum.inr (e 0 (zero hs)) := by
  cases u with
  | inl a =>
      change Labels.label false 0 a.val = 1 at h
      by_cases hz : a.val = 0 <;> simp [Labels.label,hz] at h
  | inr b =>
      have hzero : Labels.label true (0 : Fin 3) (zero hs).val = 1 := by
        simp [Labels.label,zero]
      have he : Labels.label true 0 ((e 0).symm b).val = 1 := h
      have hz : (e 0).symm b = zero hs :=
        Fin.ext (Labels.label_injective true 0 (he.trans hzero.symm))
      exact congrArg Sum.inr (((e 0).apply_symm_apply b).symm.trans (congrArg (e 0) hz))

theorem long (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x))
    (adj : ∀ u w, G.Adj u w ↔ Component.Colored e u w)
    (hg : (g : ℕ∞) < G.egirth) : ∀ l : Nat, l+2 ≤ g →
      ¬∃ (t : Fin (l+2) → Labels.Triple) (a : Fin (l+2) → Fin 3 × Nat),
        Function.Injective t ∧ Function.Injective a ∧
        ∀ j, t j ∈ Board.B e ∧ t j (a j).1 = (a j).2 ∧ t (j+1) (a j).1 = (a j).2 := by
  classical
  intro l hlen
  rintro ⟨t,a,injT,injA,labels⟩
  let v (i : Fin (l+2)) := Classical.choose (represented e (labels i).1)
  have ev (i : Fin (l+2)) : Labels.encode e (v i) = t i :=
    Classical.choose_spec (represented e (labels i).1)
  have injV : Function.Injective v := by
    intro i j h
    exact injT ((ev i).symm.trans (h ▸ ev j))
  have link (i : Fin (l+2)) :
      Labels.encode e (v i) (a i).1 = Labels.encode e (v (i+1)) (a i).1 := by
    rw [ev,ev]
    exact (labels i).2.1.trans (labels i).2.2.symm
  cases l with
  | zero =>
      have diff : v 0 ≠ v 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (injV h)
      have ci : Labels.encode e (v 0) (a 0).1 = Labels.encode e (v 1) (a 0).1 := link 0
      have cj : Labels.encode e (v 0) (a 1).1 = Labels.encode e (v 1) (a 1).1 := (link 1).symm
      have cf := unique_color ed diff ci cj
      have val0 : t 0 (a 0).1 = (a 0).2 := (labels 0).2.1
      have val1 : t 0 (a 1).1 = (a 1).2 := (labels 1).2.2
      have vf : (a 0).2 = (a 1).2 := val0.symm.trans (cf.symm ▸ val1)
      exact (by decide : (0 : Fin 2) ≠ 1) (injA (Prod.ext cf vf))
  | succ l =>
      have consecutive (i : Fin (l+1+2)) : i ≠ i+1 := by
        intro he
        have eq : (0 : Fin (l+1+2)) = 1 := add_left_cancel ((add_zero i).trans he)
        have hval : 0 = 1 % (l+1+2) := congrArg Fin.val eq
        simp [Nat.mod_eq_of_lt (by omega : 1 < l+1+2)] at hval
      have edges (i : Fin (l+1+2)) : G.Adj (v i) (v (i+1)) :=
        G.deleteEdges_le _ (adj_of_shared hs ed adj (fun h => consecutive i (injV h)) _ (link i))
      obtain ⟨u,p,hp,hpl⟩ := Tape.cycle_of_fin (by omega) v injV edges
      have lengthLe : p.length ≤ g := hpl.symm ▸ hlen
      exact (not_lt_of_ge (hp.egirth_le_length.trans
        (ENat.natCast_le_natCast.mpr lengthLe))) hg

theorem far (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x))
    (adj : ∀ u w, G.Adj u w ↔ Component.Colored e u w)
    (hg : (g : ℕ∞) < G.egirth) : ∀ l : Nat, l+1 ≤ g →
      ¬∃ t : Fin (l+1) → Labels.Triple, (∀ j, t j ∈ Board.B e) ∧
        t 0 0 = 0 ∧ t (Fin.last l) 0 = 1 ∧
        ∀ j : Fin l, ∃ i, t j.castSucc i = t j.succ i := by
  classical
  intro l hlen
  rintro ⟨t,mem,start,finish,links⟩
  let v (j : Fin (l+1)) := Classical.choose (represented e (mem j))
  have ev (j : Fin (l+1)) : Labels.encode e (v j) = t j :=
    Classical.choose_spec (represented e (mem j))
  have vStart : v 0 = Sum.inl (zero hs) :=
    at_port_zero hs ((congrFun (ev 0) 0).trans start)
  have vFinish : v (Fin.last l) = Sum.inr (e 0 (zero hs)) :=
    at_port_one hs ((congrFun (ev (Fin.last l)) 0).trans finish)
  have step (j : Fin l) :
      v j.castSucc = v j.succ ∨ (deleted hs e G).Adj (v j.castSucc) (v j.succ) := by
    by_cases same : v j.castSucc = v j.succ
    · exact Or.inl same
    · obtain ⟨i,hi⟩ := links j
      exact Or.inr (adj_of_shared hs ed adj same i (by simpa only [ev] using hi))
  have distance := Tape.dist_of_fin v step
  rw [vStart,vFinish] at distance
  have removedAdj : G.Adj (Sum.inl (zero hs)) (Sum.inr (e 0 (zero hs))) :=
    (adj _ _).mpr ⟨_,0,Or.inl ⟨rfl,rfl⟩⟩
  have separation := Rewire.deleteEdge_edist hg removedAdj
  have le : g ≤ l := ENat.natCast_le_natCast.mp (separation.trans distance)
  omega

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Geometry

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Transfer

theorem comap_egirth {A B : Type*} (G : SimpleGraph B) (emb : A ↪ B) :
    G.egirth ≤ (G.comap emb).egirth := by
  refine SimpleGraph.le_egirth.mpr ?_
  intro a p hp
  let f := (SimpleGraph.Embedding.comap emb G).toHom
  have mapped : (p.map f).IsCycle := hp.map emb.injective
  simpa only [SimpleGraph.Walk.length_map] using mapped.egirth_le_length

theorem model (g : Nat) (hg : 2 ≤ g) :
    ∃ s : Nat, 0 < s ∧ s ≤ 8*2^g ∧ ∃
      (G : SimpleGraph (Fin s ⊕ Fin s)) (e : Fin 3 → Equiv.Perm (Fin s)),
        (g : ℕ∞) < G.egirth ∧ G.Preconnected ∧
        (∀ u v, G.Adj u v ↔ Component.Colored e u v) ∧
        (∀ x, Function.Injective (fun i => e i x)) := by
  obtain ⟨G,bip,regular,girth⟩ := Existence.cubic g hg
  let root : Fin (8*2^g) := ⟨0,by positivity⟩
  obtain ⟨s,hs,hsize,emb,e,conn,adj,ed⟩ := Component.model bip regular root
  exact ⟨s,hs,hsize,G.comap emb,e,girth.trans_le (comap_egirth G emb),conn,adj,ed⟩

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Transfer

namespace PEqualNP.Outside.L_meta_61145

theorem SwitchConstruction :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ g : Nat, 2 ≤ g →
    let T := Fin 3 → Nat
    let long := fun (B : Finset T) => ∀ l : Nat, l+2 ≤ g →
      ¬∃ (e : Fin (l+2) → T) (a : Fin (l+2) → Fin 3 × Nat),
        Function.Injective e ∧ Function.Injective a ∧
        ∀ j, e j ∈ B ∧ e j (a j).1 = (a j).2 ∧ e (j+1) (a j).1 = (a j).2
    ∃ s : Nat, 0 < s ∧ s ≤ 8*2^g ∧ ∃ B P Q : Finset T,
      let port := fun (i : Fin 3) (j : Nat) => i = 0 ∧ j < 2
      let inside := fun (i : Fin 3) (j : Nat) => if i = 0 then j < s+1 else j < s
      let exactPriv := fun (W : Finset T) => ∀ i j, inside i j → ¬port i j →
        (W.filter (fun t => t i = j)).card = 1
      B.card = 2*s ∧ P.card = s ∧ Q.card = s ∧ Disjoint P Q ∧ P ∪ Q = B ∧
      (∀ t ∈ B, ∀ i, inside i (t i)) ∧
      (∀ i j, inside i j → (B.filter (fun t => t i = j)).card = if port i j then 1 else 2) ∧
      (∀ W, W ⊆ B → (exactPriv W ↔ W = P ∨ W = Q)) ∧
      (∀ j : Fin 2, (P.filter (fun t => t 0 = j.val)).card = (if j.val = 0 then 1 else 0) ∧
        (Q.filter (fun t => t 0 = j.val)).card = (if j.val = 1 then 1 else 0)) ∧
      long B ∧ ∀ l : Nat, l+1 ≤ g →
        ¬∃ e : Fin (l+1) → T, (∀ j, e j ∈ B) ∧ e 0 0 = 0 ∧ e (Fin.last l) 0 = 1 ∧
          ∀ j : Fin l, ∃ i, e j.castSucc i = e j.succ i := by
  intro g hg
  dsimp only
  obtain ⟨s,hs,hsize,G,e,girth,conn,adj,ed⟩ :=
    PEqualNP.Outside.L_meta_61145.SwitchConstruction.Transfer.model g hg
  refine ⟨s,hs,hsize,PEqualNP.Outside.L_meta_61145.SwitchConstruction.Board.B e,
    PEqualNP.Outside.L_meta_61145.SwitchConstruction.Board.P (s:=s),
    PEqualNP.Outside.L_meta_61145.SwitchConstruction.Board.Q e,?_⟩
  try dsimp only
  obtain ⟨hB,hP,hQ,hdis,hUnion,hRange,hDegree,hPorts⟩ :=
    PEqualNP.Outside.L_meta_61145.SwitchConstruction.Board.exact_counts hs e ed
  refine ⟨hB,hP,hQ,hdis,hUnion,hRange,hDegree,?_,hPorts,?_,?_⟩
  · exact PEqualNP.Outside.L_meta_61145.SwitchConstruction.Spectrum.exact_iff_raw hs e ed conn adj
  · exact PEqualNP.Outside.L_meta_61145.SwitchConstruction.Geometry.long hs e ed adj girth
  · exact PEqualNP.Outside.L_meta_61145.SwitchConstruction.Geometry.far hs e ed adj girth
end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145.Chain

open Finset
open scoped BigOperators

def bit (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem bit_false : bit false = 0 := rfl

@[simp] theorem bit_true : bit true = 1 := rfl

theorem bit_injective : Function.Injective bit := by
  intro b c h
  cases b <;> cases c <;> simp_all

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> simp

theorem bit_decide {v : ℕ} (hv : v ≤ 1) : bit (decide (v=1)) = v := by
  have e : v=0 ∨ v=1 := by omega
  rcases e with rfl | rfl <;> rfl

def Tail {d : ℕ} (mark : Fin d → Bool) (a : Fin (d+1)) : ℕ :=
  ∑ r ∈ (univ : Finset (Fin d)).filter (fun r => a.val≤r.val), bit (mark r)

@[simp] theorem tail_zero {d : ℕ} (mark : Fin d → Bool) :
    Tail mark 0 = ∑ r, bit (mark r) := by simp [Tail]

@[simp] theorem tail_last {d : ℕ} (mark : Fin d → Bool) :
    Tail mark (Fin.last d) = 0 := by
  apply sum_eq_zero
  intro r hr
  have le : d ≤ r.val := (mem_filter.mp hr).2
  exact (Nat.not_le_of_lt r.isLt le).elim

theorem tail_step {d : ℕ} (mark : Fin d → Bool) (a : Fin d) :
    Tail mark a.castSucc = bit (mark a) + Tail mark a.succ := by
  unfold Tail
  have sets : ((univ : Finset (Fin d)).filter (fun r => a.castSucc.val≤r.val)) =
      insert a (univ.filter (fun r => a.succ.val≤r.val)) := by
    ext r
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.val_castSucc,Fin.val_succ,Fin.ext_iff]
    omega
  rw [sets,sum_insert]
  simp

theorem tail_le {d : ℕ} (mark : Fin d → Bool) (a : Fin (d+1)) :
    Tail mark a ≤ ∑ r, bit (mark r) :=
  sum_le_sum_of_subset (filter_subset _ _)

def Balance {d : ℕ} (mark : Fin d → Bool) (wanted : Bool) (flow : Fin (d+1) → Bool) : Prop :=
  flow 0 = wanted ∧ flow (Fin.last d) = false ∧
    ∀ a : Fin d, bit (flow a.castSucc) = bit (mark a) + bit (flow a.succ)

theorem flow_tail {d : ℕ} {mark : Fin d → Bool} {wanted : Bool} {flow : Fin (d+1) → Bool}
    (h : Balance mark wanted flow) (a : Fin (d+1)) :
    bit (flow a) = Tail mark a := by
  refine Fin.reverseInduction ?_ (fun r ih => ?_) a
  · simp [h.2.1]
  · rw [h.2.2 r,tail_step,ih]

theorem balance_iff_total {d : ℕ} (mark : Fin d → Bool) (wanted : Bool) :
    (∃! flow, Balance mark wanted flow) ↔ (∑ r, bit (mark r)) = bit wanted := by
  constructor
  · rintro ⟨flow,h,_⟩
    exact (tail_zero mark).symm.trans ((flow_tail h 0).symm.trans (congrArg bit h.1))
  · intro total
    have small (a : Fin (d+1)) : Tail mark a ≤ 1 := by
      have h := tail_le mark a
      rw [total] at h
      exact h.trans (bit_le_one wanted)
    let flow (a : Fin (d+1)) := decide (Tail mark a = 1)
    have pick (a : Fin (d+1)) : bit (flow a) = Tail mark a := bit_decide (small a)
    refine ⟨flow,⟨bit_injective ?_,bit_injective ?_,?_⟩,?_⟩
    · rw [pick,tail_zero,total]
    · rw [pick,tail_last,bit_false]
    · intro a
      rw [pick,pick,tail_step]
    · intro flow' h
      funext a
      exact bit_injective ((flow_tail h a).trans (pick a).symm)

theorem bit_balance_iff_node {b chosen child : Bool} :
    bit b = bit chosen + bit child ↔
      bit chosen + bit (!b) + bit child = 1 := by
  cases b <;> cases chosen <;> cases child <;> decide

end PEqualNP.Outside.L_meta_61145.Chain

namespace PEqualNP.Outside.L_meta_61145

open Finset
open scoped BigOperators

variable {n m : ℕ} (E : Fin m → Fin 3 → Fin n)

def occurs (i : Fin 3) (j : Fin n) : Finset (Fin m) :=
  univ.filter (fun r => E r i = j)

abbrev degree (i : Fin 3) (j : Fin n) := (occurs E i j).card

abbrev Position (i : Fin 3) := Σ j : Fin n, Fin (degree E i j)

noncomputable def rowEnum (i : Fin 3) (j : Fin n) : Fin (degree E i j) ≃ ↥(occurs E i j) :=
  (finCongr (by simp)).trans (Fintype.equivFin ↥(occurs E i j)).symm

noncomputable def rowAt (i : Fin 3) (p : Position E i) : Fin m :=
  (rowEnum E i p.1 p.2).val

theorem rowAt_label (i : Fin 3) (p : Position E i) : E (rowAt E i p) i = p.1 :=
  (mem_filter.mp (rowEnum E i p.1 p.2).property).2

theorem pos_ext (i : Fin 3) {p q : Position E i}
    (a : p.1=q.1) (b : p.2.val=q.2.val) : p=q := by
  rcases p with ⟨j,r⟩
  rcases q with ⟨k,s⟩
  dsimp at a b
  subst k
  exact congrArg (fun t => (⟨j,t⟩ : Position E i)) (Fin.ext b)

theorem rowAt_inj (i : Fin 3) : Function.Injective (rowAt E i) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ he
  have e : j=k := (rowAt_label E i ⟨j,a⟩).symm.trans
    ((congrArg (fun r => E r i) he).trans (rowAt_label E i ⟨k,b⟩))
  subst k
  exact congrArg (fun t => (⟨j,t⟩ : Position E i))
    ((rowEnum E i j).injective (Subtype.ext he))

theorem rowAt_surj (i : Fin 3) : Function.Surjective (rowAt E i) := by
  intro r
  let j := E r i
  have hr : r ∈ occurs E i j := by simp [occurs,j]
  let q := (rowEnum E i j).symm ⟨r,hr⟩
  exact ⟨⟨j,q⟩,congrArg Subtype.val ((rowEnum E i j).apply_symm_apply _)⟩

noncomputable def positions (i : Fin 3) : Position E i ≃ Fin m :=
  Equiv.ofBijective (rowAt E i) ⟨rowAt_inj E i,rowAt_surj E i⟩

def previous (i : Fin 3) (p : Position E i) : Position E i :=
  ⟨p.1,⟨p.2.val-1,by have := p.2.isLt; omega⟩⟩

noncomputable def ownPort (i : Fin 3) (p : Position E i) : ℕ :=
  n+(rowAt E i p).val

noncomputable def targetPort (i : Fin 3) (p : Position E i) : ℕ :=
  if p.2.val=0 then p.1.val else ownPort E i (previous E i p)

theorem ownPort_injective (i : Fin 3) : Function.Injective (ownPort E i) := by
  intro p q eq
  apply rowAt_inj E i
  apply Fin.ext
  unfold ownPort at eq
  omega

theorem targetPort_old (i : Fin 3) (p : Position E i) (j : Fin n) :
    targetPort E i p = j.val ↔ p.1=j ∧ p.2.val=0 := by
  unfold targetPort
  by_cases h : p.2.val=0
  · rw [ite_eq_left h]
    exact ⟨fun e => ⟨Fin.ext e,h⟩,fun e => congrArg Fin.val e.1⟩
  · rw [ite_eq_right h]
    have jlt := j.isLt
    unfold ownPort
    constructor
    · omega
    · exact fun e => (h e.2).elim

theorem targetPort_new (i : Fin 3) (p q : Position E i) :
    targetPort E i p = ownPort E i q ↔ p.1=q.1 ∧ p.2.val=q.2.val+1 := by
  unfold targetPort
  by_cases h : p.2.val=0
  · rw [ite_eq_left h]
    have hlt := p.1.isLt
    unfold ownPort
    constructor
    · omega
    · rintro ⟨_,e⟩
      omega
  · rw [ite_eq_right h]
    constructor
    · intro e
      have eq := ownPort_injective E i e
      have l := congrArg Sigma.fst eq
      have r := congrArg (fun z : Position E i => z.2.val) eq
      change p.2.val-1=q.2.val at r
      exact ⟨l,by omega⟩
    · rintro ⟨e,v⟩
      apply congrArg (ownPort E i)
      apply pos_ext E i (p := previous E i p) (q := q) e
      change p.2.val-1=q.2.val
      omega

theorem targetPort_injective (i : Fin 3) : Function.Injective (targetPort E i) := by
  intro p q eq
  by_cases h : q.2.val=0
  · have atOld : targetPort E i q=q.1.val := (targetPort_old E i q q.1).mpr ⟨rfl,h⟩
    have e := (targetPort_old E i p q.1).mp (eq.trans atOld)
    exact pos_ext E i e.1 (e.2.trans h.symm)
  · have atNew : targetPort E i q=ownPort E i (previous E i q) := by simp [targetPort,h]
    have e := (targetPort_new E i p (previous E i q)).mp (eq.trans atNew)
    have e₁ := e.1
    have e₂ := e.2
    change p.1=q.1 at e₁
    change p.2.val=(q.2.val-1)+1 at e₂
    exact pos_ext E i e₁ (by omega)

theorem target_ne_own (i : Fin 3) (p : Position E i) :
    targetPort E i p ≠ ownPort E i p := by
  intro e
  have h := ((targetPort_new E i p p).mp e).2
  omega

theorem ownPort_range (i : Fin 3) (p : Position E i) :
    n ≤ ownPort E i p ∧ ownPort E i p < n+m := by
  unfold ownPort
  have := (rowAt E i p).isLt
  omega

theorem targetPort_bound (i : Fin 3) (p : Position E i) : targetPort E i p < n+m := by
  unfold targetPort
  split
  · have := p.1.isLt
    omega
  · exact (ownPort_range E i (previous E i p)).2

noncomputable def mark (i : Fin 3) (j : Fin n) (S : Finset (Fin m))
    (a : Fin (degree E i j)) : Bool := decide (rowAt E i ⟨j,a⟩ ∈ S)

theorem mark_count (i : Fin 3) (j : Fin n) (S : Finset (Fin m)) :
    (∑ a, Chain.bit (mark E i j S a)) = (S.filter (fun r => E r i=j)).card := by
  classical
  let emb : Fin (degree E i j) ↪ Fin m :=
    ⟨fun a => rowAt E i ⟨j,a⟩,fun a b h => Fin.ext
      (congrArg (fun p : Position E i => p.2.val) (rowAt_inj E i h))⟩
  have matchSet : (univ.filter (fun a => emb a ∈ S)).map emb = S.filter (fun r => E r i=j) := by
    ext r
    constructor
    · rintro hr
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hr
      exact mem_filter.mpr ⟨(mem_filter.mp ha).2,rowAt_label E i ⟨j,a⟩⟩
    · intro hr
      obtain ⟨hr,hj⟩ := mem_filter.mp hr
      have hr' : r ∈ occurs E i j := mem_filter.mpr ⟨mem_univ _,hj⟩
      let a := (rowEnum E i j).symm ⟨r,hr'⟩
      have e : emb a = r := congrArg Subtype.val ((rowEnum E i j).apply_symm_apply _)
      exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,e.symm ▸ hr⟩,e⟩
  rw [← matchSet,card_map,card_filter]
  apply sum_congr rfl
  intro a _
  change Chain.bit (decide (emb a ∈ S)) = _
  by_cases ha : emb a ∈ S <;> simp [ha]

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

open Finset
open scoped BigOperators

variable {n m : ℕ} (E : Fin m → Fin 3 → Fin n)

abbrev Mode := (Σ i : Fin 3, Position E i) → Bool
abbrev Menu (n : ℕ) := Fin 3 → Finset (Fin n)

def Old (x : Menu n) (S : Finset (Fin m)) : Prop :=
  ∀ i j, (S.filter (fun r => E r i=j)).card = if j∈x i then 1 else 0

def flowOf (mode : Mode E) (i : Fin 3) (j : Fin n) : Fin (degree E i j+1) → Bool :=
  Fin.lastCases false (fun a => mode ⟨i,⟨j,a⟩⟩)

@[simp] theorem flow_last (mode : Mode E) (i : Fin 3) (j : Fin n) :
    flowOf E mode i j (Fin.last (degree E i j)) = false := by simp [flowOf]

@[simp] theorem flow_cast (mode : Mode E) (i : Fin 3) (j : Fin n)
    (a : Fin (degree E i j)) :
    flowOf E mode i j a.castSucc = mode ⟨i,⟨j,a⟩⟩ := by simp [flowOf]

theorem flow_at (mode : Mode E) (i : Fin 3) (j : Fin n) (a : Fin (degree E i j+1))
    (inside : a.val<degree E i j) :
    flowOf E mode i j a = mode ⟨i,⟨j,⟨a.val,inside⟩⟩⟩ := by
  have eq : a=(⟨a.val,inside⟩ : Fin (degree E i j)).castSucc := Fin.ext rfl
  exact Eq.trans (congrArg (flowOf E mode i j) eq) (flow_cast E mode i j _)

def RouteValid (x : Menu n) (S : Finset (Fin m)) (mode : Mode E) : Prop :=
  ∀ i j, Chain.Balance (mark E i j S) (decide (j∈x i)) (flowOf E mode i j)

theorem old_of_route {x : Menu n} {S : Finset (Fin m)} {mode : Mode E}
    (route : RouteValid E x S mode) : Old E x S := by
  intro i j
  have h := Chain.flow_tail (route i j) 0
  rw [Chain.tail_zero,mark_count,(route i j).1] at h
  simpa [Chain.bit] using h.symm

theorem route_existsUnique {x : Menu n} {S : Finset (Fin m)}
    (old : Old E x S) : ∃! mode, RouteValid E x S mode := by
  classical
  have every (i : Fin 3) (j : Fin n) :
      ∃! f, Chain.Balance (mark E i j S) (decide (j∈x i)) f := by
    apply (Chain.balance_iff_total _ _).mpr
    rw [mark_count,old i j]
    simp [Chain.bit]
  have ex (i : Fin 3) (j : Fin n) := (every i j).exists
  choose flow fits using ex
  let mode : Mode E := fun p => flow p.1 p.2.1 p.2.2.castSucc
  have matchingFlow (i : Fin 3) (j : Fin n) : flowOf E mode i j = flow i j := by
    funext a
    refine Fin.lastCases ?_ (fun u => ?_) a
    · rw [flow_last,(fits i j).2.1]
    · exact flow_cast E mode i j _
  refine ⟨mode,fun i j => by rw [matchingFlow]; exact fits i j,?_⟩
  intro alt hAlt
  funext p
  obtain ⟨i,⟨j,a⟩⟩ := p
  have eq : flowOf E alt i j = flow i j := (every i j).unique (hAlt i j) (fits i j)
  simpa only [flow_cast,mode] using congrFun eq a.castSucc

theorem root_ports (mode : Mode E) (i : Fin 3) (j : Fin n) :
    (∑ p : Position E i, if targetPort E i p=j.val then Chain.bit (mode ⟨i,p⟩) else 0) =
      Chain.bit (flowOf E mode i j 0) := by
  classical
  by_cases hd : 0<degree E i j
  · let a : Fin (degree E i j) := ⟨0,hd⟩
    let p₀ : Position E i := ⟨j,a⟩
    rw [Finset.sum_eq_single p₀]
    · have hhit := (targetPort_old E i p₀ j).mpr ⟨rfl,rfl⟩
      rw [ite_eq_left hhit,flow_at E mode i j 0 hd]
      rfl
    · intro p _ ne
      have miss : targetPort E i p≠j.val := by
        intro h
        apply ne
        exact pos_ext E i ((targetPort_old E i p j).mp h).1 ((targetPort_old E i p j).mp h).2
      simp [miss]
    · simp
  · have last : (0 : Fin (degree E i j+1)) = Fin.last (degree E i j) := Fin.ext (by simp; omega)
    rw [last,flow_last,Chain.bit_false]
    apply sum_eq_zero
    intro p _
    have miss : targetPort E i p≠j.val := by
      intro h
      have e := ((targetPort_old E i p j).mp h).1
      have lt := p.2.isLt.trans_le (le_of_eq (congrArg (degree E i) e))
      omega
    simp [miss]

theorem next_ports (mode : Mode E) (i : Fin 3) (q : Position E i) :
    (∑ p : Position E i, if targetPort E i p=ownPort E i q then Chain.bit (mode ⟨i,p⟩) else 0) =
      Chain.bit (flowOf E mode i q.1 q.2.succ) := by
  classical
  by_cases hd : q.2.val+1<degree E i q.1
  · let p₀ : Position E i := ⟨q.1,⟨q.2.val+1,hd⟩⟩
    rw [Finset.sum_eq_single p₀]
    · have hit := (targetPort_new E i p₀ q).mpr ⟨rfl,rfl⟩
      rw [ite_eq_left hit,flow_at E mode i q.1 q.2.succ hd]
      rfl
    · intro p _ ne
      have miss : targetPort E i p≠ownPort E i q := by
        intro h
        apply ne
        exact pos_ext E i ((targetPort_new E i p q).mp h).1 ((targetPort_new E i p q).mp h).2
      simp [miss]
    · simp
  · have last : q.2.succ = Fin.last (degree E i q.1) := Fin.ext (by
      have := q.2.isLt
      simp
      omega)
    rw [last,flow_last,Chain.bit_false]
    apply sum_eq_zero
    intro p _
    have miss : targetPort E i p≠ownPort E i q := by
      intro h
      obtain ⟨label,position⟩ := (targetPort_new E i p q).mp h
      have lt := p.2.isLt.trans_le (le_of_eq (congrArg (degree E i) label))
      omega
    simp [miss]

theorem own_ports (mode : Mode E) (i : Fin 3) (q : Position E i) :
    (∑ p : Position E i, if ownPort E i p=ownPort E i q then Chain.bit (!(mode ⟨i,p⟩)) else 0) =
      Chain.bit (!(mode ⟨i,q⟩)) := by
  classical
  simp [Function.Injective.eq_iff (ownPort_injective E i)]

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

abbrev Triple := Fin 3 → ℕ

def NoShort (g : ℕ) (B : Finset Triple) : Prop :=
  ∀ l : ℕ, l+2 ≤ g →
    ¬∃ (e : Fin (l+2) → Triple) (a : Fin (l+2) → Fin 3 × ℕ),
      Function.Injective e ∧ Function.Injective a ∧
      ∀ j, e j ∈ B ∧ e j (a j).1 = (a j).2 ∧ e (j+1) (a j).1 = (a j).2

def IsPort (i : Fin 3) (j : ℕ) : Prop := i=0 ∧ j<2

noncomputable def SlotIn (s : ℕ) (i : Fin 3) (j : ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if i=0 then j<s+1 else j<s

noncomputable def PrivateExact (s : ℕ) (W : Finset Triple) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ i j, SlotIn s i j → ¬IsPort i j → (W.filter (fun t => t i=j)).card=1

def PortsFar (g : ℕ) (B : Finset Triple) : Prop :=
  ∀ l : ℕ, l+1 ≤ g →
    ¬∃ e : Fin (l+1) → Triple, (∀ j, e j ∈ B) ∧ e 0 0 = 0 ∧ e (Fin.last l) 0 = 1 ∧
      ∀ j : Fin l, ∃ i, e j.castSucc i = e j.succ i

structure Switch (g s : ℕ) where
  board : Finset Triple
  passive : Finset Triple
  active : Finset Triple
  card_board : board.card=2*s
  card_passive : passive.card=s
  card_active : active.card=s
  partition : passive ∪ active=board
  disjoint : Disjoint passive active
  in_range : ∀ t∈board, ∀ i, SlotIn s i (t i)
  degrees : ∀ i j, SlotIn s i j →
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     (board.filter (fun t => t i=j)).card = if IsPort i j then 1 else 2)
  exact_modes : ∀ W, W ⊆ board → (PrivateExact s W ↔ W=passive ∨ W=active)
  port_counts : ∀ j : Fin 2,
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     (passive.filter (fun t => t 0=j.val)).card = (if j.val=0 then 1 else 0) ∧
       (active.filter (fun t => t 0=j.val)).card = (if j.val=1 then 1 else 0))
  long : NoShort g board
  far : PortsFar g board

theorem switch_exists (g : ℕ) (hg : 2≤g) :
    ∃ s, 0<s ∧ s≤8*2^g ∧ Nonempty (Switch g s) := by
  obtain ⟨s,hs,cap,B,P,Q,b,p,q,dis,par,range,deg,exactCov,ports,long,far⟩ :=
    PEqualNP.Outside.L_meta_61145.SwitchConstruction g hg
  have par' : P ∪ Q = B := by
    ext t
    rw [← par]
    simp
  exact ⟨s,hs,cap,⟨⟨B,P,Q,b,p,q,par',dis,range,deg,exactCov,ports,long,far⟩⟩⟩

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

variable {n m g s : ℕ} (E : Fin m → Fin 3 → Fin n)

abbrev Gadget := Σ i : Fin 3, Position E i

def relativeBank (own bank : Fin 3) : Fin 3 := bank-own

@[simp] theorem relative_own (i : Fin 3) : relativeBank i i=0 := by simp [relativeBank]

@[simp] theorem relative_zero {i a : Fin 3} : relativeBank i a=0 ↔ a=i := by
  revert i a
  decide

@[simp] theorem relative_at (i j : Fin 3) : relativeBank i (i+j)=j := by
  simp [relativeBank]

@[simp] theorem relative_inverse (a j : Fin 3) : relativeBank (a-j) a=j := by
  simp [relativeBank]

theorem relative_inj (a : Fin 3) : Function.Injective (fun i => relativeBank i a) := by
  intro i j eq
  simpa [relativeBank] using congrArg (fun b : Fin 3 => a-b) eq

def privateWidth (s : ℕ) (i : Fin 3) : ℕ := if i=0 then s-1 else s

def codeSlot {s : ℕ} (i : Fin 3) (j : ℕ) (inside : SlotIn s i j) (no : ¬ IsPort i j) :
    Fin (privateWidth s i) := by
  by_cases h : i=0
  · have lb : 2≤j := by
      have b : ¬ j < 2 := by simpa only [IsPort,h,true_and] using no
      omega
    have ub : j<s+1 := by simpa [SlotIn,h] using inside
    exact ⟨j-2,by rw [privateWidth,ite_eq_left h]; omega⟩
  · exact ⟨j,by simpa [privateWidth,SlotIn,h] using inside⟩

def slotLabel {s : ℕ} (i : Fin 3) (a : Fin (privateWidth s i)) : ℕ :=
  if i=0 then a.val+2 else a.val

theorem codeSlot_roundtrip {s : ℕ} (i : Fin 3) (j : ℕ)
    (inside : SlotIn s i j) (no : ¬ IsPort i j) :
    slotLabel i (codeSlot i j inside no) = j := by
  by_cases h : i=0
  · have lb : 2≤j := by
      have b : ¬ j < 2 := by simpa only [IsPort,h,true_and] using no
      omega
    simp [slotLabel,codeSlot,h]
    omega
  · simp [slotLabel,codeSlot,h]

theorem slotLabel_in {s : ℕ} (i : Fin 3) (a : Fin (privateWidth s i)) :
    SlotIn s i (slotLabel i a) ∧ ¬ IsPort i (slotLabel i a) := by
  have bound := a.isLt
  by_cases h : i=0
  · simp [privateWidth,h] at bound
    simp [slotLabel,SlotIn,IsPort,h]
    omega
  · simpa [slotLabel,SlotIn,IsPort,privateWidth,h] using bound

theorem slotLabel_roundtrip {s : ℕ} (i : Fin 3) (a : Fin (privateWidth s i)) :
    codeSlot i (slotLabel i a) (slotLabel_in i a).1 (slotLabel_in i a).2 = a := by
  apply Fin.ext
  by_cases h : i=0 <;> simp [codeSlot,slotLabel,h]

abbrev PrivateKey (s m : ℕ) := Σ b : Fin 3, Fin m × Fin (privateWidth s b)

private theorem card_key (s m : ℕ) (hs : 0<s) :
    Fintype.card (PrivateKey s m) = m*(3*s-1) := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod,Fintype.card_fin]
  rw [Fin.sum_univ_three]
  simp only [privateWidth,ite_true]
  have h1 : (1:Fin 3)≠0 := by decide
  have h2 : (2:Fin 3)≠0 := by decide
  rw [ite_eq_right h1,ite_eq_right h2]
  calc
    _ = m*((s-1)+s+s) := by ring
    _ = _ := by congr 1; omega

noncomputable def privateRank (s m : ℕ) (hs : 0<s) : PrivateKey s m ≃ Fin (m*(3*s-1)) :=
  (Fintype.equivFin _).trans (finCongr (card_key s m hs))

noncomputable def privateLabel (n s m : ℕ) (hs : 0<s) (key : PrivateKey s m) : ℕ :=
  n+m+(privateRank s m hs key).val

theorem private_limit (n s m : ℕ) (hs : 0<s) :
    n+m+m*(3*s-1)=n+3*s*m := by
  rw [Nat.mul_sub,Nat.mul_one]
  have hm : m ≤ m*(3*s) := by
    have one : 1≤3*s := by omega
    simpa using Nat.mul_le_mul_left m one
  rw [Nat.mul_comm (3*s) m]
  omega

theorem private_range (n s m : ℕ) (hs : 0<s) (key : PrivateKey s m) :
    n+m ≤ privateLabel n s m hs key ∧ privateLabel n s m hs key < n+3*s*m := by
  have hlt := (privateRank s m hs key).isLt
  have lim := private_limit n s m hs
  unfold privateLabel
  omega

theorem private_label_inj (n s m : ℕ) (hs : 0<s) :
    Function.Injective (privateLabel n s m hs) := by
  intro x y he
  apply (privateRank s m hs).injective
  apply Fin.ext
  unfold privateLabel at he
  omega

theorem private_label_surj (n s m : ℕ) (hs : 0<s) (j : ℕ)
    (lo : n+m≤j) (hi : j<n+3*s*m) : ∃ key, privateLabel n s m hs key=j := by
  let z : Fin (m*(3*s-1)) := ⟨j-(n+m),by have := private_limit n s m hs; omega⟩
  let key := (privateRank s m hs).symm z
  refine ⟨key,?_⟩
  unfold privateLabel
  rw [(privateRank s m hs).apply_symm_apply]
  dsimp [z]
  omega

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

open Finset
open scoped BigOperators

variable {n m g s : ℕ} {E : Fin m → Fin 3 → Fin n}

abbrev CoverTag (E : Fin m → Fin 3 → Fin n) (S : Switch g s) :=
  (Gadget E × ↥S.board) ⊕ Fin m

def chosen (S : Switch g s) (b : Bool) : Finset Triple := if b then S.active else S.passive

theorem chosen_subset (S : Switch g s) (b : Bool) : chosen S b ⊆ S.board := by
  rw [← S.partition]
  cases b
  · exact subset_union_left
  · exact subset_union_right

theorem chosen_exact (S : Switch g s) (b : Bool) : PrivateExact s (chosen S b) := by
  apply (S.exact_modes _ (chosen_subset S b)).mpr
  cases b <;> simp [chosen]

noncomputable def part (S : Switch g s) (A : Finset (CoverTag E S))
    (K : Gadget E) : Finset Triple :=
  by classical exact S.board.filter (fun t => ∃ h : t∈S.board, Sum.inl (K,⟨t,h⟩)∈A)

theorem part_subset (S : Switch g s) (A : Finset (CoverTag E S)) (K : Gadget E) :
    part S A K ⊆ S.board := by
  classical
  exact filter_subset _ _

theorem mem_part (S : Switch g s) (A : Finset (CoverTag E S)) (K : Gadget E) (t : ↥S.board) :
    t.val∈part S A K ↔ Sum.inl (K,t)∈A := by
  classical
  constructor
  · intro ht
    obtain ⟨_,h,tIn⟩ := mem_filter.mp ht
    exact tIn
  · intro ht
    exact mem_filter.mpr ⟨t.property,t.property,ht⟩

noncomputable def taggedRead (S : Switch g s) (A : Finset (CoverTag E S)) : Finset (Fin m) :=
  by classical exact univ.filter (fun r => Sum.inr r∈A)

@[simp] theorem mem_taggedRead (S : Switch g s) (A : Finset (CoverTag E S)) (r : Fin m) :
    r∈taggedRead S A ↔ Sum.inr r∈A := by simp [taggedRead]

noncomputable def taggedMix (S : Switch g s) (z : Finset (Fin m)) (mode : Mode E) :
    Finset (CoverTag E S) := by
  classical
  exact univ.filter (fun t => match t with
    | Sum.inl (K,u) => u.val∈chosen S (mode K)
    | Sum.inr r => r∈z)

@[simp] theorem mix_read (S : Switch g s) (z : Finset (Fin m)) (mode : Mode E) :
    taggedRead S (taggedMix S z mode)=z := by
  classical
  ext r
  simp [taggedMix]

@[simp] theorem mix_part (S : Switch g s) (z : Finset (Fin m)) (mode : Mode E) (K : Gadget E) :
    part S (taggedMix S z mode) K = chosen S (mode K) := by
  classical
  ext t
  constructor
  · intro ht
    have hb := part_subset S _ K ht
    have hm := (mem_part S _ K ⟨t,hb⟩).mp ht
    simpa [taggedMix] using hm
  · intro ht
    have hb := chosen_subset S (mode K) ht
    apply (mem_part S _ K ⟨t,hb⟩).mpr
    simpa [taggedMix] using ht

theorem cover_tags_ext (S : Switch g s) {A D : Finset (CoverTag E S)}
    (sameRead : taggedRead S A=taggedRead S D)
    (samePart : ∀ K, part S A K=part S D K) : A=D := by
  ext tag
  rcases tag with ⟨K,t⟩ | r
  · rw [← mem_part,← mem_part,samePart]
  · rw [← mem_taggedRead,← mem_taggedRead,sameRead]

def IsActive (q : ℕ) (x : Menu n) (i : Fin 3) (j : ℕ) : Prop :=
  (∃ a∈x i, a.val=j) ∨ (n≤j ∧ j<n+q)

noncomputable def tagCount {S : Switch g s} (emb : CoverTag E S ↪ Triple) (A : Finset (CoverTag E S))
    (i : Fin 3) (j : ℕ) : ℕ := by
  classical
  exact (A.filter (fun t => emb t i=j)).card

noncomputable def partCount (S : Switch g s) (A : Finset (CoverTag E S)) (K : Gadget E)
    (i : Fin 3) (j : ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((part S A K).filter (fun t => t i=j)).card

noncomputable def TagValid {S : Switch g s} (emb : CoverTag E S ↪ Triple) (x : Menu n)
    (A : Finset (CoverTag E S)) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ i j, tagCount emb A i j = if IsActive (3*s*m) x i j then 1 else 0

structure CoverModel (E : Fin m → Fin 3 → Fin n) (S : Switch g s) (emb : CoverTag E S ↪ Triple) where
  bounded : ∀ t i, emb t i<n+3*s*m
  old_count : ∀ A i (j : Fin n), tagCount emb A i j.val =
    ∑ p : Position E i, if targetPort E i p=j.val then partCount S A ⟨i,p⟩ 0 1 else 0
  own_count : ∀ A i (q : Position E i), tagCount emb A i (ownPort E i q) =
    Chain.bit (decide (rowAt E i q∈taggedRead S A)) +
      (∑ p : Position E i, if ownPort E i p=ownPort E i q then partCount S A ⟨i,p⟩ 0 0 else 0) +
      ∑ p : Position E i, if targetPort E i p=ownPort E i q then partCount S A ⟨i,p⟩ 0 1 else 0
  private_at : ∀ K b v, SlotIn s b v → ¬IsPort b v →
    ∃ i j, n+m≤j ∧ j<n+3*s*m ∧ ∀ A, tagCount emb A i j = partCount S A K b v
  private_every : ∀ i j, n+m≤j → j<n+3*s*m →
    ∃ K b v, SlotIn s b v ∧ ¬ IsPort b v ∧
      ∀ A, tagCount emb A i j = partCount S A K b v

variable {S : Switch g s} {emb : CoverTag E S ↪ Triple}

private theorem ports_of_parts (A : Finset (CoverTag E S)) (mode : Mode E)
    (parts : ∀ K, part S A K=chosen S (mode K)) (K : Gadget E) :
    partCount S A K 0 0 = Chain.bit (!(mode K)) ∧ partCount S A K 0 1 = Chain.bit (mode K) := by
  unfold partCount
  rw [parts K]
  cases b : mode K
  · refine ⟨?_,?_⟩
    · have h := (S.port_counts 0).1
      rw [ite_eq_left (show (0 : Fin 2).val=0 from rfl)] at h
      exact h
    · have h := (S.port_counts 1).1
      rw [ite_eq_right (show (1 : Fin 2).val≠0 by decide)] at h
      exact h
  · refine ⟨?_,?_⟩
    · have h := (S.port_counts 0).2
      rw [ite_eq_right (show (0 : Fin 2).val≠1 by decide)] at h
      exact h
    · have h := (S.port_counts 1).2
      rw [ite_eq_left (show (1 : Fin 2).val=1 from rfl)] at h
      exact h

theorem active_old (q : ℕ) (x : Menu n) (i : Fin 3) (j : Fin n) :
    IsActive q x i j.val ↔ j∈x i := by
  constructor
  · rintro (⟨a,ha,he⟩ | ⟨lo,_⟩)
    · exact (Fin.ext he) ▸ ha
    · exact (Nat.not_le_of_lt j.isLt lo).elim
  · exact fun h => Or.inl ⟨j,h,rfl⟩

private theorem old_indicator (q : ℕ) (x : Menu n) (i : Fin 3) (j : Fin n) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     (if IsActive q x i j.val then 1 else 0 : ℕ)) = Chain.bit (decide (j∈x i)) := by
  by_cases h : j∈x i <;> simp [active_old,h]

private theorem own_bound (hs : 0<s) (i : Fin 3) (q : Position E i) :
    ownPort E i q<n+3*s*m := by
  apply (ownPort_range E i q).2.trans_le
  rw [← private_limit n s m hs]
  omega

private theorem parts_of_valid (M : CoverModel E S emb) {x : Menu n}
    {A : Finset (CoverTag E S)} (valid : TagValid emb x A) :
    ∃ mode : Mode E, ∀ K, part S A K=chosen S (mode K) := by
  classical
  have privateOk (K : Gadget E) : PrivateExact s (part S A K) := by
    intro b v inside no
    obtain ⟨i,j,lo,hi,e⟩ := M.private_at K b v inside no
    have h := valid i j
    have act : IsActive (3*s*m) x i j := Or.inr ⟨by omega,hi⟩
    rw [e A,ite_eq_left act] at h
    exact h
  have existsMode (K : Gadget E) : ∃ b : Bool, part S A K = chosen S b := by
    rcases (S.exact_modes _ (part_subset S A K)).mp (privateOk K) with hp | hq
    · exact ⟨false,hp⟩
    · exact ⟨true,hq⟩
  choose mode good using existsMode
  exact ⟨mode,good⟩

private theorem route_of_valid (M : CoverModel E S emb) (hs : 0<s) {x : Menu n}
    {A : Finset (CoverTag E S)} {mode : Mode E} (valid : TagValid emb x A)
    (parts : ∀ K, part S A K=chosen S (mode K)) :
    RouteValid E x (taggedRead S A) mode := by
  intro i j
  have ports := ports_of_parts A mode parts
  have port0 (K : Gadget E) := (ports K).1
  have port1 (K : Gadget E) := (ports K).2
  refine ⟨Chain.bit_injective ?_,flow_last E mode i j,?_⟩
  · have h := valid i j.val
    rw [M.old_count,old_indicator] at h
    simp only [port1,root_ports] at h
    exact h
  · intro a
    let q : Position E i := ⟨j,a⟩
    have h := valid i (ownPort E i q)
    have act : IsActive (3*s*m) x i (ownPort E i q) :=
      Or.inr ⟨(ownPort_range E i q).1,own_bound hs i q⟩
    rw [M.own_count,ite_eq_left act] at h
    simp only [port0,port1,own_ports,next_ports] at h
    rw [flow_cast]
    exact Chain.bit_balance_iff_node.mpr h

private theorem valid_of_route (M : CoverModel E S emb) (hs : 0<s) {x : Menu n}
    {A : Finset (CoverTag E S)} {mode : Mode E}
    (route : RouteValid E x (taggedRead S A) mode)
    (parts : ∀ K, part S A K=chosen S (mode K)) :
    TagValid emb x A := by
  classical
  have ports := ports_of_parts A mode parts
  have port0 (K : Gadget E) := (ports K).1
  have port1 (K : Gadget E) := (ports K).2
  intro i j
  by_cases before : j<n
  · let a : Fin n := ⟨j,before⟩
    change tagCount emb A i a.val = _
    rw [M.old_count,old_indicator (3*s*m) x i a]
    simp only [port1,root_ports,(route i a).1]
  by_cases publicSlot : j<n+m
  · let r : Fin m := ⟨j-n,by omega⟩
    let q : Position E i := (positions E i).symm r
    have eqRow : rowAt E i q=r := (positions E i).apply_symm_apply r
    have ej : ownPort E i q=j := by rw [ownPort,eqRow]; dsimp [r]; omega
    have act : IsActive (3*s*m) x i j :=
      Or.inr ⟨by omega, ej ▸ own_bound hs i q⟩
    rw [ite_eq_left act,←ej,M.own_count]
    simp only [port0,port1,own_ports,next_ports]
    have hb := (route i q.1).2.2 q.2
    rw [flow_cast] at hb
    exact Chain.bit_balance_iff_node.mp hb
  by_cases after : j<n+3*s*m
  · obtain ⟨K,b,v,inside,no,e⟩ := M.private_every i j (by omega) after
    have act : IsActive (3*s*m) x i j := Or.inr ⟨by omega,after⟩
    rw [e A,ite_eq_left act]
    unfold partCount
    rw [parts K]
    exact chosen_exact S _ b v inside no
  · have inactive : ¬ IsActive (3*s*m) x i j := by
      rintro (⟨a,_,eq⟩ | ⟨_,bad⟩)
      · exact before (eq ▸ a.isLt)
      · exact after bad
    rw [ite_eq_right inactive,tagCount]
    have empty : A.filter (fun t => emb t i=j) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro t _
      exact fun eq => after (eq ▸ M.bounded t i)
    rw [empty,card_empty]

theorem abstract_read_of_valid (M : CoverModel E S emb) (hs : 0<s) {x : Menu n}
    {A : Finset (CoverTag E S)} (valid : TagValid emb x A) :
    Old E x (taggedRead S A) := by
  obtain ⟨mode,parts⟩ := parts_of_valid M valid
  exact old_of_route E (route_of_valid M hs valid parts)

theorem abstract_unique_cover (M : CoverModel E S emb) (hs : 0<s) {x : Menu n}
    {R : Finset (Fin m)} (old : Old E x R) :
    ∃! A, TagValid emb x A ∧ taggedRead S A=R := by
  obtain ⟨mode,route,hinj⟩ := route_existsUnique E old
  let A := taggedMix S R mode
  have sameRead : taggedRead S A=R := mix_read S R mode
  have samePart (K : Gadget E) : part S A K=chosen S (mode K) := mix_part S R mode K
  refine ⟨A,⟨valid_of_route M hs (sameRead.symm ▸ route) samePart,sameRead⟩,?_⟩
  intro B hB
  obtain ⟨alt,hAlt⟩ := parts_of_valid M hB.1
  have altRoute := route_of_valid M hs hB.1 hAlt
  have eq : alt=mode := hinj alt (hB.2 ▸ altRoute)
  apply cover_tags_ext S (hB.2.trans sameRead.symm)
  intro K
  rw [hAlt K,samePart K,eq]

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

open Finset
open scoped BigOperators

variable {n m g s : ℕ} {E : Fin m → Fin 3 → Fin n}
variable {S : Switch g s} {emb : CoverTag E S ↪ Triple}

noncomputable def BoardValid (q : ℕ) (x : Menu n) (W : Finset Triple) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ i j, (W.filter (fun t => t i=j)).card = if IsActive q x i j then 1 else 0

noncomputable def readBoard (n m : ℕ) (W : Finset Triple) : Finset (Fin m) :=
  by classical exact univ.filter (fun r => (fun _ : Fin 3 => n+r.val)∈W)

noncomputable def boardOf (emb : CoverTag E S ↪ Triple) : Finset Triple := univ.map emb

theorem map_tagCount (emb : CoverTag E S ↪ Triple) (A : Finset (CoverTag E S))
    (i : Fin 3) (j : ℕ) :
    (@Finset.filter Triple (fun t => t i=j) (fun _ => Classical.propDecidable _) (A.map emb)).card =
      tagCount emb A i j := by
  classical
  unfold tagCount
  rw [← card_map (f := emb)]
  apply congrArg Finset.card
  ext t
  simp only [mem_filter,mem_map]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,hv⟩
    exact ⟨a,⟨ha,hv⟩,rfl⟩
  · rintro ⟨a,⟨ha,hv⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,hv⟩

theorem tagValid_map (emb : CoverTag E S ↪ Triple) (x : Menu n) (A : Finset (CoverTag E S)) :
    BoardValid (3*s*m) x (A.map emb) ↔ TagValid emb x A := by
  unfold BoardValid TagValid
  simp only [map_tagCount]

theorem read_map (emb : CoverTag E S ↪ Triple)
    (diag : ∀ r : Fin m, emb (.inr r)=(fun _ : Fin 3 => n+r.val))
    (A : Finset (CoverTag E S)) : readBoard n m (A.map emb)=taggedRead S A := by
  classical
  ext r
  simp only [readBoard,mem_filter,mem_univ,true_and,mem_taggedRead,← diag]
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := mem_map.mp h
    exact (emb.injective he) ▸ ha
  · exact fun h => mem_map.mpr ⟨_,h,rfl⟩

theorem board_preimage {W : Finset Triple} (sub : W ⊆ boardOf emb) :
    ∃ A : Finset (CoverTag E S), W=A.map emb := by
  classical
  refine ⟨univ.filter (fun tag => emb tag∈W),?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨a,_,rfl⟩ := mem_map.mp (sub ht)
    exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
  · rintro ht
    obtain ⟨a,ha,rfl⟩ := mem_map.mp ht
    exact (mem_filter.mp ha).2

theorem board_card (emb : CoverTag E S ↪ Triple) :
    (boardOf emb).card=(6*s+1)*m := by
  classical
  have gcard : Fintype.card (Gadget E)=3*m := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_congr (positions E _),Fintype.card_fin]
    simp
  unfold boardOf CoverTag
  rw [card_map,card_univ,Fintype.card_sum,Fintype.card_prod,gcard,Fintype.card_coe,
    Fintype.card_fin,S.card_board]
  ring

private theorem part_univ (S : Switch g s) (K : Gadget E) :
    part S (univ : Finset (CoverTag E S)) K = S.board := by
  classical
  apply subset_antisymm (part_subset S _ K)
  intro t ht
  exact (mem_part S _ K ⟨t,ht⟩).mpr (mem_univ _)

private theorem port_degree (hs : 0<s) (K : Gadget E) (j : Fin 2) :
    partCount S univ K 0 j.val = 1 := by
  unfold partCount
  rw [part_univ]
  have jlt := j.isLt
  have inside : SlotIn s 0 j.val := by simp [SlotIn]; omega
  have h := S.degrees 0 j.val inside
  rwa [ite_eq_left (show IsPort 0 j.val from ⟨rfl,jlt⟩)] at h

private theorem fiber_one {A : Type*} [Fintype A] (f : A → ℕ) (inj : Function.Injective f)
    (j : ℕ) : (∑ a, if f a=j then 1 else 0)≤1 := by
  classical
  rw [← card_filter]
  exact card_le_one.mpr (fun a ha b hb => inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))

theorem abstract_degrees (M : CoverModel E S emb) (hs : 0<s) (i : Fin 3) (j : ℕ) :
    tagCount emb univ i j ≤ (if j<n then 1 else 3) := by
  classical
  have port0 (K : Gadget E) : partCount S univ K 0 0=1 := port_degree hs K 0
  have port1 (K : Gadget E) : partCount S univ K 0 1=1 := port_degree hs K 1
  by_cases old : j<n
  · let a : Fin n := ⟨j,old⟩
    change tagCount emb univ i a.val ≤ _
    rw [M.old_count,ite_eq_left old]
    simp only [port1]
    exact fiber_one _ (targetPort_injective E i) j
  rw [ite_eq_right old]
  by_cases shared : j<n+m
  · let r : Fin m := ⟨j-n,by omega⟩
    let q : Position E i := (positions E i).symm r
    have en : rowAt E i q=r := (positions E i).apply_symm_apply r
    have ej : ownPort E i q=j := by rw [ownPort,en]; dsimp [r]; omega
    rw [←ej,M.own_count]
    simp only [port0,port1]
    have a := fiber_one _ (ownPort_injective E i) (ownPort E i q)
    have b := fiber_one _ (targetPort_injective E i) (ownPort E i q)
    have c := Chain.bit_le_one (decide (rowAt E i q∈taggedRead (E := E) S univ))
    omega
  by_cases bound : j<n+3*s*m
  · obtain ⟨K,b,v,inside,no,e⟩ := M.private_every i j (by omega) bound
    rw [e univ,partCount,part_univ]
    have h := S.degrees b v inside
    rw [ite_eq_right no] at h
    rw [h]
    omega
  · unfold tagCount
    have empty : (univ : Finset (CoverTag E S)).filter (fun t => emb t i=j)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro a _
      exact fun e => bound (e ▸ M.bounded a i)
    rw [empty,card_empty]
    omega

private theorem valid_card {q : ℕ} {x : Menu n} {W : Finset Triple}
    (inRange : ∀ t∈W, t 0<n+q) (valid : BoardValid q x W) :
    W.card=(x 0).card+q := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have divide := card_eq_sum_card_fiberwise (s := W) (t := range (n+q))
    (f := fun t : Triple => t 0) (fun t ht => mem_range.mpr (inRange t ht))
  rw [divide]
  simp_rw [valid 0]
  rw [← card_filter]
  let old : Finset ℕ := (x 0).map ⟨Fin.val,Fin.val_injective⟩
  let fresh := Ico n (n+q)
  have setEq : (range (n+q)).filter (IsActive q x 0) = old ∪ fresh := by
    ext j
    simp only [mem_filter,mem_range,mem_union,old,mem_map,
      fresh,mem_Ico,IsActive]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      rcases h with ⟨a,_,rfl⟩ | ⟨_,hi⟩
      · exact a.isLt.trans_le (Nat.le_add_right n q)
      · exact hi
  have separate : Disjoint old fresh := by
    apply Finset.disjoint_left.mpr
    intro j h₁ h₂
    obtain ⟨a,_,rfl⟩ := mem_map.mp h₁
    exact (not_le_of_gt a.isLt) (mem_Ico.mp h₂).1
  rw [setEq,card_union_of_disjoint separate]
  simp [old,fresh,Nat.card_Ico]

private theorem old_card (E : Fin m → Fin 3 → Fin n) {x : Menu n} {R : Finset (Fin m)}
    (old : Old E x R) : R.card=(x 0).card := by
  classical
  rw [card_eq_sum_card_fiberwise (s := R) (t := (univ : Finset (Fin n)))
    (f := fun t => E t 0) (fun _ _ => mem_univ _)]
  simp_rw [old 0]
  rw [← card_filter,filter_mem_eq_inter,univ_inter]

theorem all_covers (M : CoverModel E S emb) (hs : 0<s)
    (diag : ∀ r : Fin m, emb (.inr r)=(fun _ : Fin 3 => n+r.val)) (x : Menu n) :
    (∀ R, Old E x R → ∃! W, W⊆boardOf emb ∧
      BoardValid (3*s*m) x W ∧ readBoard n m W=R) ∧
    ∀ W, W⊆boardOf emb → BoardValid (3*s*m) x W →
      Old E x (readBoard n m W) ∧ W.card=3*s*m+(readBoard n m W).card := by
  constructor
  · intro R old
    obtain ⟨A,⟨ok,e⟩,one⟩ := abstract_unique_cover M hs old
    refine ⟨A.map emb,⟨map_subset_map.mpr (subset_univ A),
      (tagValid_map emb x A).mpr ok,(read_map emb diag A).trans e⟩,?_⟩
    intro W hW
    obtain ⟨D,rfl⟩ := board_preimage hW.1
    have valid : TagValid emb x D := (tagValid_map emb x D).mp hW.2.1
    have read : taggedRead S D=R := (read_map emb diag D).symm.trans hW.2.2
    exact congrArg (fun a => a.map emb) (one D ⟨valid,read⟩)
  · intro W sub ok
    have inRange (t : Triple) (ht : t∈W) : t 0<n+3*s*m := by
      obtain ⟨tag,_,rfl⟩ := mem_map.mp (sub ht)
      exact M.bounded tag 0
    obtain ⟨A,rfl⟩ := board_preimage sub
    have hv : TagValid emb x A := (tagValid_map emb x A).mp ok
    have old : Old E x (readBoard n m (A.map emb)) := by
      rw [read_map emb diag]
      exact abstract_read_of_valid M hs hv
    have count := valid_card inRange ok
    exact ⟨old,by rw [count,old_card E old,add_comm]⟩

theorem assembled_board (M : CoverModel E S emb) (hs : 0<s)
    (diag : ∀ r : Fin m, emb (.inr r)=(fun _ : Fin 3 => n+r.val))
    (long : NoShort g (boardOf emb)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ B : Finset Triple, B.card=(6*s+1)*m ∧ NoShort g B ∧
      (∀ r : Fin m, (fun _ : Fin 3 => n+r.val)∈B) ∧
      (∀ t∈B, ∀ i, t i<n+3*s*m) ∧
      (∀ i j, (B.filter (fun t => t i=j)).card ≤ if j<n then 1 else 3) ∧
      ∀ x : Menu n, (∀ R, Old E x R → ∃! W,
        W⊆B ∧ BoardValid (3*s*m) x W ∧ readBoard n m W=R) ∧
        ∀ W, W⊆B → BoardValid (3*s*m) x W →
          Old E x (readBoard n m W) ∧ W.card=3*s*m+(readBoard n m W).card := by
  refine ⟨boardOf emb,board_card emb,long,?_,?_,?_,all_covers M hs diag⟩
  · intro r
    rw [← diag]
    exact mem_map_of_mem _ (mem_univ _)
  · intro t ht i
    obtain ⟨a,_,rfl⟩ := mem_map.mp ht
    exact M.bounded a i
  · intro i j
    unfold boardOf
    rw [map_tagCount]
    have h := abstract_degrees M hs i j
    by_cases old : j<n <;> simpa [old] using h

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

variable {n m g s : ℕ} {E : Fin m → Fin 3 → Fin n}

noncomputable def localValue (hs : 0<s) (K : Gadget E) (b : Fin 3) (v : ℕ)
    (h : SlotIn s b v) : ℕ := by
  classical
  exact if hp : IsPort b v then
    if v=0 then ownPort E K.1 K.2 else targetPort E K.1 K.2
  else privateLabel n s m hs ⟨b,rowAt E K.1 K.2,codeSlot b v h hp⟩

theorem local_private (hs : 0<s) (K : Gadget E) (b : Fin 3) (v : ℕ)
    (h : SlotIn s b v) (notp : ¬ IsPort b v) :
    localValue hs K b v h =
      privateLabel n s m hs ⟨b,rowAt E K.1 K.2,codeSlot b v h notp⟩ := by
  simp [localValue,notp]

theorem local_port (hs : 0<s) (K : Gadget E) {b : Fin 3} {v : ℕ}
    (h : SlotIn s b v) (hp : IsPort b v) :
    localValue hs K b v h = if v=0 then ownPort E K.1 K.2 else targetPort E K.1 K.2 := by
  simp [localValue,hp]

theorem local_lt_of_port (hs : 0<s) (K : Gadget E) {b : Fin 3} {v : ℕ}
    (h : SlotIn s b v) (hp : IsPort b v) : localValue hs K b v h < n+m := by
  rw [local_port hs K h hp]
  split
  · exact (ownPort_range E K.1 K.2).2
  · exact targetPort_bound E K.1 K.2

theorem local_ge_of_private (hs : 0<s) (K : Gadget E) {b : Fin 3} {v : ℕ}
    (h : SlotIn s b v) (no : ¬ IsPort b v) : n+m ≤ localValue hs K b v h := by
  rw [local_private hs K b v h no]
  exact (private_range n s m hs _).1

theorem local_lt (hs : 0<s) (K : Gadget E) (b : Fin 3) (v : ℕ)
    (h : SlotIn s b v) : localValue hs K b v h < n+3*s*m := by
  by_cases hp : IsPort b v
  · have t := local_lt_of_port hs K h hp
    have upper : n+m ≤ n+3*s*m := by rw [← private_limit n s m hs]; omega
    exact t.trans_le upper
  · rw [local_private hs K b v h hp]
    exact (private_range n s m hs _).2

theorem local_inj (hs : 0<s) (K : Gadget E) (b : Fin 3) {x y : ℕ}
    (hx : SlotIn s b x) (hy : SlotIn s b y)
    (e : localValue hs K b x hx = localValue hs K b y hy) : x = y := by
  by_cases p : IsPort b x <;> by_cases q : IsPort b y
  · have xb := p.2
    have yb := q.2
    rw [local_port hs K hx p,local_port hs K hy q] at e
    by_cases xz : x=0 <;> by_cases yz : y=0
    · omega
    · exact False.elim ((target_ne_own E K.1 K.2) (by simpa [xz,yz] using e.symm))
    · exact False.elim ((target_ne_own E K.1 K.2) (by simpa [xz,yz] using e))
    · omega
  · have l := local_lt_of_port hs K hx p
    have r := local_ge_of_private hs K hy q
    omega
  · have l := local_ge_of_private hs K hx p
    have r := local_lt_of_port hs K hy q
    omega
  · rw [local_private hs K b x hx p,local_private hs K b y hy q] at e
    have z := eq_of_heq (Sigma.mk.inj ((private_label_inj n s m hs) e)).2
    have v := congrArg (fun t : Fin m × Fin (privateWidth s b) => slotLabel b t.2) z
    simpa only [codeSlot_roundtrip] using v

abbrev LocalTriple (S : Switch g s) := ↥S.board
abbrev EncTag (E : Fin m → Fin 3 → Fin n) (S : Switch g s) :=
  (Gadget E × LocalTriple S) ⊕ Fin m

noncomputable def piece (hs : 0<s) (S : Switch g s)
    (K : Gadget E) (t : LocalTriple S) : Triple :=
  fun a => localValue hs K (relativeBank K.1 a) (t.val (relativeBank K.1 a))
    (S.in_range t.val t.property (relativeBank K.1 a))

theorem piece_bound (hs : 0<s) (S : Switch g s) (K : Gadget E)
    (t : LocalTriple S) (a : Fin 3) : piece hs S K t a < n+3*s*m :=
  local_lt hs K _ _ _

theorem piece_off (hs : 0<s) (S : Switch g s) (K : Gadget E)
    (t : LocalTriple S) {a : Fin 3} (off : a≠K.1) : n+m ≤ piece hs S K t a :=
  local_ge_of_private hs K _ (fun h => off (relative_zero.mp h.1))

theorem same_piece (hs : 0<s) (S : Switch g s) (K : Gadget E)
    (t w : LocalTriple S) (a : Fin 3) :
    piece hs S K t a = piece hs S K w a ↔
      t.val (relativeBank K.1 a) = w.val (relativeBank K.1 a) := by
  constructor
  · exact local_inj hs K _ _ _
  · intro e
    unfold piece
    congr

theorem piece_owner (hs : 0<s) (S : Switch g s) (K L : Gadget E)
    (t w : LocalTriple S) (a : Fin 3) (large : n+m ≤ piece hs S K t a)
    (same : piece hs S K t a = piece hs S L w a) : K=L := by
  have pk : ¬ IsPort (relativeBank K.1 a) (t.val (relativeBank K.1 a)) := by
    intro h
    exact (Nat.not_le_of_gt (local_lt_of_port hs K _ h)) large
  have pl : ¬ IsPort (relativeBank L.1 a) (w.val (relativeBank L.1 a)) := by
    intro h
    have k := local_lt_of_port hs L (S.in_range w.val w.property _) h
    change piece hs S L w a < n+m at k
    omega
  unfold piece at same
  rw [local_private hs K _ _ _ pk,local_private hs L _ _ _ pl] at same
  have h := (private_label_inj n s m hs) same
  have bankEq := relative_inj a (congrArg Sigma.fst h)
  rcases K with ⟨i,p⟩
  rcases L with ⟨j,q⟩
  change i=j at bankEq
  subst j
  have ns := eq_of_heq (Sigma.mk.inj h).2
  have samePos : p=q := rowAt_inj E i (congrArg Prod.fst ns)
  subst q
  rfl

theorem common_ports (hs : 0<s) (S : Switch g s) {K L : Gadget E} (ne : K≠L)
    (t w : LocalTriple S) (a : Fin 3) (same : piece hs S K t a = piece hs S L w a) :
    IsPort (relativeBank K.1 a) (t.val (relativeBank K.1 a)) ∧
    IsPort (relativeBank L.1 a) (w.val (relativeBank L.1 a)) := by
  classical
  constructor
  · by_contra h
    exact ne (piece_owner hs S K L t w a (local_ge_of_private hs K _ h) same)
  · by_contra h
    exact ne ((piece_owner hs S L K w t a (local_ge_of_private hs L _ h) same.symm).symm)

def diagonal (n : ℕ) (r : Fin m) : Triple := fun _ => n+r.val

theorem diag_value (r : Fin m) (a : Fin 3) : diagonal n r a < n+m :=
  Nat.add_lt_add_left r.isLt n

private theorem differs_two : ∀ i j : Fin 3, ∃ a : Fin 3, a≠i ∧ a≠j := by decide

noncomputable def encodeTag (hs : 0<s) (S : Switch g s) : EncTag E S → Triple
  | .inl (K,t) => piece hs S K t
  | .inr r => diagonal n r

theorem tag_injective (hs : 0<s) (S : Switch g s) :
    Function.Injective (encodeTag (E := E) hs S) := by
  rintro (⟨K,t⟩ | r) (⟨L,w⟩ | j) eq
  · obtain ⟨a,away,_⟩ := differs_two K.1 L.1
    have who := piece_owner hs S K L t w a (piece_off hs S K t away) (congrFun eq a)
    subst L
    have words : t=w := by
      apply Subtype.ext
      funext b
      have h := (same_piece hs S K t w (K.1+b)).mp (congrFun eq _)
      simpa using h
    subst w
    rfl
  · obtain ⟨a,away,_⟩ := differs_two K.1 K.1
    have lo := piece_off hs S K t away
    have hi := diag_value (n := n) j a
    have e : piece hs S K t a = diagonal n j a := congrFun eq a
    omega
  · obtain ⟨a,away,_⟩ := differs_two L.1 L.1
    have lo := piece_off hs S L w away
    have hi := diag_value (n := n) r a
    have e : diagonal n r a = piece hs S L w a := congrFun eq a
    omega
  · have e : n+r.val=n+j.val := congrFun eq 0
    exact congrArg Sum.inr (Fin.ext (by omega))

noncomputable def encodeEmb (hs : 0<s) (S : Switch g s) : EncTag E S ↪ Triple :=
  ⟨encodeTag hs S,tag_injective hs S⟩

theorem piece_zero (hs : 0<s) (S : Switch g s) (K : Gadget E) (t : LocalTriple S)
    (h : t.val 0 = 0) : piece hs S K t K.1 = ownPort E K.1 K.2 := by
  have hp : IsPort (relativeBank K.1 K.1) (t.val (relativeBank K.1 K.1)) := by
    simp [IsPort,h]
  have value := local_port hs K (S.in_range t.val t.property _) hp
  simpa [piece,h] using value

theorem piece_one (hs : 0<s) (S : Switch g s) (K : Gadget E) (t : LocalTriple S)
    (h : t.val 0 = 1) : piece hs S K t K.1 = targetPort E K.1 K.2 := by
  have hp : IsPort (relativeBank K.1 K.1) (t.val (relativeBank K.1 K.1)) := by
    simp [IsPort,h]
  have value := local_port hs K (S.in_range t.val t.property _) hp
  simpa [piece,h] using value

theorem piece_low (hs : 0<s) (S : Switch g s) (K : Gadget E) (t : LocalTriple S)
    (a : Fin 3) (h : piece hs S K t a < n+m) :
    a=K.1 ∧ ((t.val 0=0 ∧ piece hs S K t a=ownPort E K.1 K.2) ∨
                (t.val 0=1 ∧ piece hs S K t a=targetPort E K.1 K.2)) := by
  have e : a=K.1 := by
    by_contra ne
    exact (Nat.not_le_of_gt h) (piece_off hs S K t ne)
  subst a
  refine ⟨rfl,?_⟩
  have valid : t.val 0 < 2 := by
    by_contra! big
    have no : ¬ IsPort (relativeBank K.1 K.1) (t.val (relativeBank K.1 K.1)) := by
      simpa only [IsPort,relative_own,true_and] using (Nat.not_lt_of_ge big)
    exact (Nat.not_le_of_gt h) (local_ge_of_private hs K _ no)
  have p : t.val 0=0 ∨ t.val 0=1 := by omega
  rcases p with f | f
  · exact Or.inl ⟨f,piece_zero hs S K t f⟩
  · exact Or.inr ⟨f,piece_one hs S K t f⟩

theorem piece_at_passive (hs : 0<s) (S : Switch g s) (K : Gadget E) (t : LocalTriple S) :
    piece hs S K t K.1 = ownPort E K.1 K.2 ↔ t.val 0=0 := by
  refine ⟨fun e => ?_,piece_zero hs S K t⟩
  have h := piece_low hs S K t K.1 (e.symm ▸ (ownPort_range E K.1 K.2).2)
  rcases h.2 with ⟨f,_⟩ | ⟨_,z⟩
  · exact f
  · exact False.elim (target_ne_own E K.1 K.2 (z.symm.trans e))

theorem piece_at_active (hs : 0<s) (S : Switch g s) (K : Gadget E) (t : LocalTriple S) :
    piece hs S K t K.1 = targetPort E K.1 K.2 ↔ t.val 0=1 := by
  refine ⟨fun e => ?_,piece_one hs S K t⟩
  have h := piece_low hs S K t K.1 (e.symm ▸ targetPort_bound E K.1 K.2)
  rcases h.2 with ⟨_,z⟩ | ⟨f,_⟩
  · exact False.elim (target_ne_own E K.1 K.2 (e.symm.trans z))
  · exact f

theorem diag_inj (n : ℕ) : Function.Injective (diagonal n : Fin m → Triple) := by
  intro a b e
  have e' : n+a.val=n+b.val := congrFun e 0
  exact Fin.ext (by omega)

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145.CycleRun

variable {L : ℕ} [NeZero L]

def rotate (start : Fin L) (d : ℕ) : Fin L := start + Fin.ofNat L d

theorem rotate_val (start : Fin L) (d : ℕ) : (rotate start d).val = (start.val+d)%L := by
  simp [rotate,Fin.val_add,Nat.add_mod_mod]

private theorem rotate_succ (start : Fin L) (d : ℕ) :
    rotate start (d+1) = rotate start d+1 := by
  unfold rotate
  rw [add_assoc]
  congr 1
  apply Fin.ext
  change (d+1)%L = (d%L+1%L)%L
  exact Nat.add_mod d 1 L

private theorem rotate_inj (start : Fin L) {a b : ℕ} (ha : a < L) (hb : b < L)
    (eq : rotate start a = rotate start b) : a=b := by
  have hh := congrArg Fin.val (add_left_cancel (show start+Fin.ofNat L a =
    start+Fin.ofNat L b from eq))
  simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using hh

theorem extract (f : Fin L → Prop) (has : ∃ i, f i) (miss : ∃ i, ¬ f i) :
    ∃ (l : ℕ) (run : Fin (l+1) → Fin L) (left right : Fin L),
      l+1 < L ∧ Function.Injective run ∧ left+1=run 0 ∧ run (Fin.last l)+1=right ∧
      (∀ j : Fin l, run j.castSucc+1=run j.succ) ∧
      (∀ j, f (run j)) ∧ ¬ f left ∧ ¬ f right ∧ left ≠ run (Fin.last l) := by
  classical
  obtain ⟨origin,hoff⟩ := miss
  obtain ⟨target,hon⟩ := has
  let k := (target-origin).val
  have hit : f (rotate origin k) := by
    have e : rotate origin k = target := by
      simp [rotate,k]
    rw [e]
    exact hon
  have first : ∃ j, f (rotate origin j) := ⟨k,hit⟩
  let start := Nat.find first
  have found : f (rotate origin start) := Nat.find_spec first
  have pos : 0 < start := by
    by_contra h
    have h' : start=0 := by omega
    exact hoff (by simpa [h',rotate] using found)
  have startLt : start < L := Nat.lt_of_le_of_lt (Nat.find_min' first hit) (target-origin).isLt
  have wrap : rotate origin (start+(L-start)) = origin := by
    rw [Nat.add_sub_of_le (Nat.le_of_lt startLt)]
    simp [rotate]
  have stops : ∃ j, ¬ f (rotate origin (start+j)) := ⟨L-start,by rw [wrap]; exact hoff⟩
  let span := Nat.find stops
  have spanPos : 0 < span := by
    by_contra h
    have e : span=0 := by omega
    have no : ¬ f (rotate origin (start+span)) := Nat.find_spec stops
    rw [e,Nat.add_zero] at no
    exact no found
  have spanBound : span ≤ L-start := Nat.find_min' stops (by rw [wrap]; exact hoff)
  let l := span-1
  have spanEq : l+1=span := by dsimp [l]; omega
  let run (j : Fin (l+1)) := rotate origin (start+j.val)
  let left := rotate origin (start-1)
  let right := rotate origin (start+span)
  have before : ¬ f left := Nat.find_min first (show start-1 < start by omega)
  have after : ¬ f right := Nat.find_spec stops
  have during (j : Fin (l+1)) : f (run j) := by
    by_contra no
    have hj := j.isLt
    exact Nat.find_min stops (show j.val < span by omega) no
  refine ⟨l,run,left,right,by omega,?_,?_,?_,?_,during,before,after,?_⟩
  · intro i j he
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have e := rotate_inj origin (show start+i.val < L by omega)
      (show start+j.val < L by omega) he
    omega
  · change rotate origin (start-1)+1=rotate origin (start+0)
    rw [← rotate_succ]
    congr 1
    omega
  · change rotate origin (start+l)+1=rotate origin (start+span)
    rw [← rotate_succ]
    congr 1
    omega
  · intro j
    change rotate origin (start+j.val)+1=rotate origin (start+(j.val+1))
    rw [← rotate_succ,Nat.add_assoc]
  · exact fun h => before (h.symm ▸ during (Fin.last l))

end PEqualNP.Outside.L_meta_61145.CycleRun

namespace PEqualNP.Outside.L_meta_61145

variable {n m g s : ℕ} {E : Fin m → Fin 3 → Fin n}

private def InPiece {S : Switch g s} (K : Gadget E) (z : EncTag E S) : Prop :=
  ∃ t : LocalTriple S, z = .inl (K,t)

private theorem common_gadget (hs : 0<s) (S : Switch g s) {x y : EncTag E S}
    (ne : x ≠ y) (b : Fin 3) (eq : encodeTag hs S x b = encodeTag hs S y b) :
    (∃ K, InPiece K x) ∨ ∃ K, InPiece K y := by
  rcases x with ⟨K,t⟩ | r
  · exact Or.inl ⟨K,t,rfl⟩
  · rcases y with ⟨K,t⟩ | j
    · exact Or.inr ⟨K,t,rfl⟩
    · change n+r.val = n+j.val at eq
      exact (ne (congrArg Sum.inr (Fin.ext (by omega)))).elim

private theorem crosses_port (hs : 0<s) (S : Switch g s) (K : Gadget E)
    (t : LocalTriple S) (outside : EncTag E S) (away : ¬ InPiece K outside)
    (a : Fin 3) (shared : piece hs S K t a = encodeTag hs S outside a) :
    a=K.1 ∧ t.val 0 < 2 := by
  have hp : IsPort (relativeBank K.1 a) (t.val (relativeBank K.1 a)) := by
    rcases outside with ⟨J,w⟩ | j
    · have ne : K≠J := by
        rintro rfl
        exact away ⟨w,rfl⟩
      exact (common_ports hs S ne t w a shared).1
    · by_contra h
      have lo : n+m ≤ piece hs S K t a := local_ge_of_private hs K _ h
      have hi := diag_value (n := n) j a
      change piece hs S K t a = diagonal n j a at shared
      omega
  have bank : a=K.1 := relative_zero.mp hp.1
  exact ⟨bank,by simpa only [bank,relative_own] using hp.2⟩

private def Incidence {L : ℕ} [NeZero L] (hs : 0<s) (S : Switch g s)
    (tag : Fin L → EncTag E S) (a : Fin L → Fin 3 × ℕ) : Prop :=
  ∀ j, encodeTag hs S (tag j) (a j).1 = (a j).2 ∧
    encodeTag hs S (tag (j+1)) (a j).1 = (a j).2

private theorem inside_cycle (hs : 0<s) (S : Switch g s) {l : ℕ} (size : l+2≤g)
    (tag : Fin (l+2) → EncTag E S) (a : Fin (l+2) → Fin 3 × ℕ)
    (tags : Function.Injective tag) (slots : Function.Injective a)
    (atSlot : Incidence hs S tag a) (K : Gadget E) (all : ∀ j, InPiece K (tag j)) : False := by
  let w (j : Fin (l+2)) : LocalTriple S := Classical.choose (all j)
  have word (j : Fin (l+2)) : tag j = .inl (K,w j) := Classical.choose_spec (all j)
  let label (j : Fin (l+2)) : Fin 3 × ℕ :=
    (relativeBank K.1 (a j).1,(w j).val (relativeBank K.1 (a j).1))
  apply S.long l size
  refine ⟨fun j => (w j).val,label,?_,?_,?_⟩
  · intro i j he
    apply tags
    rw [word i,word j]
    exact congrArg (fun t : LocalTriple S => Sum.inl (K,t)) (Subtype.ext he)
  · intro i j he
    apply slots
    have hb : relativeBank K.1 (a i).1 = relativeBank K.1 (a j).1 := congrArg Prod.fst he
    have banks : (a i).1 = (a j).1 := by
      simpa [relativeBank] using congrArg (fun z : Fin 3 => z+K.1) hb
    have hl : (w i).val (relativeBank K.1 (a i).1) =
        (w j).val (relativeBank K.1 (a j).1) := congrArg Prod.snd he
    rw [← banks] at hl
    have same := (same_piece hs S K (w i) (w j) (a i).1).2 hl
    apply Prod.ext banks
    have hi := (atSlot i).1
    have hj := (atSlot j).1
    rw [word i] at hi
    rw [word j,← banks] at hj
    exact hi.symm.trans (same.trans hj)
  · intro j
    have eq := (atSlot j).1.trans (atSlot j).2.symm
    rw [word j,word (j+1)] at eq
    exact ⟨(w j).property,rfl,((same_piece hs S K (w j) (w (j+1)) (a j).1).1 eq).symm⟩

private theorem ports_no_trace (S : Switch g s) {l : ℕ} (size : l+1≤g)
    (w : Fin (l+1) → LocalTriple S)
    (start : (w 0).val 0 < 2) (finish : (w (Fin.last l)).val 0 < 2)
    (diff : (w 0).val 0 ≠ (w (Fin.last l)).val 0)
    (chain : ∀ j : Fin l, ∃ i, (w j.castSucc).val i = (w j.succ).val i) : False := by
  have order : ((w 0).val 0 = 0 ∧ (w (Fin.last l)).val 0 = 1) ∨
      ((w 0).val 0 = 1 ∧ (w (Fin.last l)).val 0 = 0) := by omega
  rcases order with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩
  · exact S.far l size ⟨fun j => (w j).val,fun j => (w j).property,h₀,h₁,chain⟩
  · apply S.far l size
    refine ⟨fun j => (w j.rev).val,fun j => (w j.rev).property,by simpa using h₀,
      by simpa using h₁,?_⟩
    intro j
    obtain ⟨i,h⟩ := chain j.rev
    exact ⟨i,by simpa only [Fin.rev_castSucc,Fin.rev_succ] using h.symm⟩

private theorem crossing_cycle (hs : 0<s) (S : Switch g s) {l : ℕ} (size : l+2≤g)
    (tag : Fin (l+2) → EncTag E S) (a : Fin (l+2) → Fin 3 × ℕ)
    (slots : Function.Injective a) (atSlot : Incidence hs S tag a) (K : Gadget E)
    (has : ∃ j, InPiece K (tag j)) (miss : ∃ j, ¬ InPiece K (tag j)) : False := by
  obtain ⟨p,run,left,right,short,_,start,finish,step,all,offL,offR,separate⟩ :=
    CycleRun.extract (fun j => InPiece K (tag j)) has miss
  let w (j : Fin (p+1)) : LocalTriple S := Classical.choose (all j)
  have word (j : Fin (p+1)) : tag (run j) = .inl (K,w j) := Classical.choose_spec (all j)
  have entry : piece hs S K (w 0) (a left).1 = (a left).2 := by
    have e := (atSlot left).2
    rw [start,word 0] at e
    exact e
  have exit : piece hs S K (w (Fin.last p)) (a (run (Fin.last p))).1 =
      (a (run (Fin.last p))).2 := by
    have e := (atSlot (run (Fin.last p))).1
    rw [word (Fin.last p)] at e
    exact e
  have portL := crosses_port hs S K (w 0) (tag left) offL (a left).1
    (entry.trans (atSlot left).1.symm)
  have outsideRight := (atSlot (run (Fin.last p))).2
  rw [finish] at outsideRight
  have portR := crosses_port hs S K (w (Fin.last p)) (tag right) offR (a (run (Fin.last p))).1
    (exit.trans outsideRight.symm)
  have different : (w 0).val 0 ≠ (w (Fin.last p)).val 0 := by
    intro e
    apply separate
    apply slots
    apply Prod.ext (portL.1.trans portR.1.symm)
    rw [portL.1] at entry
    rw [portR.1] at exit
    have same := (same_piece hs S K (w 0) (w (Fin.last p)) K.1).2 (by simpa using e)
    exact entry.symm.trans (same.trans exit)
  apply ports_no_trace S (by omega) w portL.2 portR.2 different
  intro j
  let t := run j.castSucc
  have insideL := (atSlot t).1
  have insideR := (atSlot t).2
  have next : t+1=run j.succ := step j
  rw [show t = run j.castSucc from rfl,word j.castSucc] at insideL
  rw [next,word j.succ] at insideR
  exact ⟨relativeBank K.1 (a t).1,
    (same_piece hs S K (w j.castSucc) (w j.succ) (a t).1).1 (insideL.trans insideR.symm)⟩

theorem encoded_noShort (hs : 0<s) (S : Switch g s) :
    NoShort g ((Finset.univ : Finset (EncTag E S)).map (encodeEmb hs S)) := by
  classical
  intro l size
  rintro ⟨e,a,he,slots,cycle⟩
  have present (j : Fin (l+2)) : ∃ z : EncTag E S, encodeTag hs S z = e j := by
    obtain ⟨z,_,eq⟩ := Finset.mem_map.mp (cycle j).1
    exact ⟨z,eq⟩
  let tag (j : Fin (l+2)) : EncTag E S := Classical.choose (present j)
  have chosen (j : Fin (l+2)) : encodeTag hs S (tag j) = e j := Classical.choose_spec (present j)
  have tags : Function.Injective tag := by
    intro i j eq
    apply he
    rw [← chosen i,← chosen j,eq]
  have atSlot : Incidence hs S tag a := by
    intro j
    rw [chosen j,chosen (j+1)]
    exact (cycle j).2
  have ne : tag 0 ≠ tag 1 := fun h => (zero_ne_one : (0:Fin (l+2)) ≠ 1) (tags h)
  have near := (atSlot 0).1.trans (atSlot 0).2.symm
  rw [zero_add] at near
  have start : ∃ K j, InPiece K (tag j) := by
    rcases common_gadget hs S ne (a 0).1 near with ⟨K,h⟩ | ⟨K,h⟩
    · exact ⟨K,0,h⟩
    · exact ⟨K,1,h⟩
  obtain ⟨K,j,hj⟩ := start
  by_cases all : ∀ j, InPiece K (tag j)
  · exact inside_cycle hs S size tag a tags slots atSlot K all
  · apply crossing_cycle hs S size tag a slots atSlot K ⟨j,hj⟩
    exact not_forall.mp all

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

open Finset

variable {n m g s : ℕ} {E : Fin m → Fin 3 → Fin n}
variable (hs : 0<s) (S : Switch g s)

private noncomputable def localHits (A : Finset (EncTag E S)) (K : Gadget E)
    (p : LocalTriple S → Prop) : Finset (LocalTriple S) :=
  by classical exact univ.filter fun t => Sum.inl (K,t) ∈ A ∧ p t

private theorem mem_localHits (A : Finset (EncTag E S)) (K : Gadget E)
    (p : LocalTriple S → Prop) (t : LocalTriple S) :
    t ∈ localHits S A K p ↔ Sum.inl (K,t) ∈ A ∧ p t := by
  classical
  simp [localHits]

private theorem hit_local_eq (A : Finset (EncTag E S)) (K : Gadget E)
    (b : Fin 3) (j : ℕ) :
    (localHits S A K (fun t => t.val b=j)).card = partCount S A K b j := by
  classical
  let emb : LocalTriple S ↪ Triple := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (localHits S A K (fun t => t.val b=j)).map emb =
      (part S A K).filter (fun t => t b=j) := by
    ext t
    simp only [mem_map,mem_filter,mem_localHits]
    constructor
    · rintro ⟨u,⟨inA,atj⟩,rfl⟩
      exact ⟨(mem_part S A K u).2 inA,atj⟩
    · rintro ⟨hp,hj⟩
      let u : LocalTriple S := ⟨t,part_subset S A K hp⟩
      exact ⟨u,⟨(mem_part S A K u).1 hp,hj⟩,rfl⟩
  have c := congrArg Finset.card eq
  rw [card_map] at c
  unfold partCount
  convert c using 1
  congr!

private def ownTag : EncTag E S → Option (Gadget E)
  | Sum.inl (K,_) => some K
  | Sum.inr _ => none

private noncomputable def partHit (A : Finset (EncTag E S)) (K : Gadget E)
    (i : Fin 3) (j : ℕ) : ℕ :=
  (localHits S A K (fun t => piece hs S K t i=j)).card

private def tagDiag {S : Switch g s} : Fin m ↪ EncTag E S :=
  ⟨Sum.inr,Sum.inr_injective⟩

private def tagLocal (K : Gadget E) : LocalTriple S ↪ EncTag E S :=
  ⟨fun t => Sum.inl (K,t),fun _ _ e => congrArg Prod.snd (Sum.inl.inj e)⟩

private theorem count_parts (A : Finset (EncTag E S)) (i : Fin 3) (j : ℕ) :
    tagCount (encodeEmb hs S) A i j =
      ((taggedRead S A).filter (fun r => n+r.val=j)).card + ∑ K,partHit hs S A K i j := by
  classical
  let drawn := A.filter (fun t => encodeTag hs S t i=j)
  change drawn.card = _
  have slices := card_eq_sum_card_fiberwise (f := ownTag S) (s := drawn) (t := univ)
    (fun _ _ => mem_univ _)
  rw [Fintype.sum_option] at slices
  have e0 : (drawn.filter (fun t => ownTag S t=none)).card =
      ((taggedRead S A).filter (fun r => n+r.val=j)).card := by
    have eq : drawn.filter (fun t => ownTag S t=none) =
        ((taggedRead S A).filter (fun r => n+r.val=j)).map tagDiag := by
      ext t
      constructor
      · intro h
        obtain ⟨hd,ho⟩ := mem_filter.mp h
        obtain ⟨ha,hj⟩ := mem_filter.mp hd
        rcases t with ⟨K,u⟩ | r
        · change some K = none at ho
          cases ho
        · exact mem_map.mpr ⟨r,mem_filter.mpr ⟨(mem_taggedRead S A r).mpr ha,hj⟩,rfl⟩
      · intro h
        obtain ⟨r,hr,rfl⟩ := mem_map.mp h
        obtain ⟨ha,hj⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_taggedRead S A r).mp ha,hj⟩,rfl⟩
    rw [eq,card_map]
  have eK (K : Gadget E) : (drawn.filter (fun t => ownTag S t=some K)).card =
      partHit hs S A K i j := by
    have eq : drawn.filter (fun t => ownTag S t=some K) =
        (localHits S A K (fun t => piece hs S K t i=j)).map (tagLocal S K) := by
      ext t
      constructor
      · intro h
        obtain ⟨hd,ho⟩ := mem_filter.mp h
        obtain ⟨ha,hj⟩ := mem_filter.mp hd
        rcases t with ⟨H,u⟩ | r
        · have e : H=K := Option.some.inj ho
          subst H
          exact mem_map.mpr ⟨u,(mem_localHits _ _ _ _ _).mpr ⟨ha,hj⟩,rfl⟩
        · change none = some K at ho
          cases ho
      · intro h
        obtain ⟨u,hu,rfl⟩ := mem_map.mp h
        obtain ⟨ha,hj⟩ := (mem_localHits _ _ _ _ _).mp hu
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hj⟩,rfl⟩
    rw [eq,card_map]
    rfl
  rw [e0] at slices
  simp only [eK] at slices
  exact slices

private theorem below_part (A : Finset (EncTag E S)) (i : Fin 3) (p : Position E i) (j : ℕ)
    (bound : j<n+m) :
    partHit hs S A ⟨i,p⟩ i j =
      (if ownPort E i p=j then partCount S A ⟨i,p⟩ 0 0 else 0) +
      (if targetPort E i p=j then partCount S A ⟨i,p⟩ 0 1 else 0) := by
  classical
  let K : Gadget E := ⟨i,p⟩
  have split (u : LocalTriple S) : piece hs S K u i=j ↔
      (u.val 0=0 ∧ ownPort E i p=j) ∨ (u.val 0=1 ∧ targetPort E i p=j) := by
    constructor
    · intro e
      rcases (piece_low hs S K u i (e.symm ▸ bound)).2 with ⟨h,eq⟩ | ⟨h,eq⟩
      · exact Or.inl ⟨h,eq.symm.trans e⟩
      · exact Or.inr ⟨h,eq.symm.trans e⟩
    · rintro (⟨a,b⟩ | ⟨a,b⟩)
      · exact (piece_zero hs S K u a).trans b
      · exact (piece_one hs S K u a).trans b
  have conditional (v : ℕ) (c : Prop) [Decidable c] :
      (localHits S A K (fun t => t.val 0=v ∧ c)).card =
        if c then partCount S A K 0 v else 0 := by
    by_cases h : c
    · have same : localHits S A K (fun t => t.val 0=v ∧ c) =
          localHits S A K (fun t => t.val 0=v) := by
        ext t
        simp [mem_localHits,h]
      rw [same,hit_local_eq,ite_eq_left h]
    · have same : localHits S A K (fun t => t.val 0=v ∧ c)=∅ := by
        ext t
        simp [mem_localHits,h]
      rw [same,card_empty,ite_eq_right h]
  let P := localHits S A K (fun t => t.val 0=0 ∧ ownPort E i p=j)
  let Q := localHits S A K (fun t => t.val 0=1 ∧ targetPort E i p=j)
  have union : localHits S A K (fun t => piece hs S K t i=j) = P ∪ Q := by
    ext t
    simp only [mem_localHits,mem_union,P,Q,split]
    tauto
  have separate : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun t hp hq => ?_
    have z := ((mem_localHits _ _ _ _ _).mp hp).2.1
    have o := ((mem_localHits _ _ _ _ _).mp hq).2.1
    omega
  rw [partHit,show (⟨i,p⟩ : Gadget E)=K from rfl,union,card_union_of_disjoint separate]
  exact congrArg₂ (·+·) (conditional 0 _) (conditional 1 _)

private theorem below_count (A : Finset (EncTag E S)) (i : Fin 3) (j : ℕ) (bound : j<n+m) :
    tagCount (encodeEmb hs S) A i j =
      ((taggedRead S A).filter (fun r => n+r.val=j)).card +
        (∑ p : Position E i, if ownPort E i p=j then partCount S A ⟨i,p⟩ 0 0 else 0) +
        ∑ p : Position E i, if targetPort E i p=j then partCount S A ⟨i,p⟩ 0 1 else 0 := by
  classical
  rw [count_parts,Fintype.sum_sigma]
  have oneBank :
      (∑ k : Fin 3, ∑ p : Position E k, partHit hs S A ⟨k,p⟩ i j) =
      ∑ p : Position E i, partHit hs S A ⟨i,p⟩ i j := by
    apply sum_eq_single i
    · intro k _ ne
      apply sum_eq_zero
      intro p _
      have empty : localHits S A ⟨k,p⟩ (fun t => piece hs S ⟨k,p⟩ t i=j)=∅ := by
        ext t
        simp only [mem_localHits,notMem_empty,iff_false]
        intro w
        have h := piece_off hs S ⟨k,p⟩ t ne.symm
        omega
      simp [partHit,empty]
    · simp
  rw [oneBank]
  simp_rw [below_part hs S A i _ j bound]
  rw [sum_add_distrib,Nat.add_assoc]

private theorem large_count (A : Finset (EncTag E S)) (K : Gadget E) (b : Fin 3) (v : ℕ)
    (inside : SlotIn s b v) (no : ¬ IsPort b v) :
    tagCount (encodeEmb hs S) A (K.1+b) (localValue hs K b v inside) = partCount S A K b v := by
  classical
  let i := K.1+b
  let j := localValue hs K b v inside
  change tagCount (encodeEmb hs S) A i j = _
  have lo : n+m ≤ j := local_ge_of_private hs K inside no
  have cnt : (S.board.filter (fun t => t b=v)).card = 2 := by
    have c := S.degrees b v inside
    rw [ite_eq_right no] at c
    convert c using 1
    congr!
  obtain ⟨x,xm⟩ := card_pos.mp (by rw [cnt]; decide :
    0 < (S.board.filter (fun t => t b=v)).card)
  obtain ⟨xin,eq⟩ := mem_filter.mp xm
  let z : LocalTriple S := ⟨x,xin⟩
  have zAt : piece hs S K z i=j := by
    simp [piece,i,j,z,eq]
  rw [count_parts]
  have noDiag : (taggedRead S A).filter (fun r => n+r.val=j) = ∅ := by
    ext r
    simp only [mem_filter,notMem_empty,iff_false]
    intro e
    have q := r.isLt
    omega
  rw [noDiag,card_empty,zero_add,sum_eq_single K]
  · unfold partHit
    rw [← hit_local_eq S A K b v]
    congr 1
    ext u
    simp only [mem_localHits]
    have slot : piece hs S K u i=j ↔ u.val b=v := by
      rw [← zAt,same_piece]
      simp [i,z,eq]
    simp [slot]
  · intro Y _ unequal
    have empty : localHits S A Y (fun t => piece hs S Y t i=j) = ∅ := by
      ext u
      simp only [mem_localHits,notMem_empty,iff_false]
      intro h
      exact unequal ((piece_owner hs S K Y z u i (zAt.symm ▸ lo) (zAt.trans h.2.symm)).symm)
    simp [partHit,empty]
  · simp

theorem concreteCover : CoverModel E S (encodeEmb hs S) where
  bounded := fun t i => by
    cases t with
    | inl z => exact piece_bound hs S z.1 z.2 i
    | inr r =>
      have h := private_limit n s m hs
      have p := diag_value (n:=n) r i
      change diagonal n r i < n+3*s*m
      omega
  old_count := fun A i j => by
    classical
    have tiny : j.val < n+m := by have := j.isLt; omega
    rw [below_count hs S A i _ tiny]
    have zero : (taggedRead S A).filter (fun r => n+r.val=j.val) = ∅ := by
      ext r
      simp only [mem_filter,notMem_empty,iff_false]
      intro e
      have q := j.isLt
      omega
    rw [zero,card_empty,zero_add]
    have ownZero : (∑ p : Position E i,
        if ownPort E i p = j.val then partCount S A ⟨i,p⟩ 0 0 else 0) = 0 := by
      apply sum_eq_zero
      intro p _
      have h := (ownPort_range E i p).1
      have ne : ownPort E i p ≠ j.val := by have := j.isLt; omega
      simp [ne]
    rw [ownZero,zero_add]
  own_count := fun A i p => by
    classical
    rw [below_count hs S A i _ (ownPort_range E i p).2]
    let r := rowAt E i p
    have one : (taggedRead S A).filter (fun t => n+t.val=ownPort E i p) =
        if r ∈ taggedRead S A then {r} else ∅ := by
      ext t
      have e : n+t.val=ownPort E i p ↔ t=r := by
        unfold ownPort
        constructor
        · intro e
          exact Fin.ext (by omega)
        · rintro rfl
          rfl
      by_cases hr : r∈taggedRead S A
      · rw [ite_eq_left hr]
        simp only [mem_filter,e,mem_singleton]
        exact ⟨And.right,fun h => ⟨h.symm ▸ hr,h⟩⟩
      · rw [ite_eq_right hr]
        simp only [mem_filter,e,notMem_empty,iff_false]
        exact fun h => hr (h.2 ▸ h.1)
    rw [one]
    by_cases hr : r∈taggedRead S A <;> simp [r,hr,Chain.bit]
  private_at := fun K b j inside no => by
    have bounds := private_range n s m hs ⟨b,rowAt E K.1 K.2,codeSlot b j inside no⟩
    rw [← local_private hs K b j inside no] at bounds
    exact ⟨K.1+b,localValue hs K b j inside,bounds.1,bounds.2,
      fun A => large_count hs S A K b j inside no⟩
  private_every := fun i j lo hi => by
    obtain ⟨⟨b,r,rank⟩,eq⟩ := private_label_surj n s m hs j lo hi
    let owner := i-b
    let p := (positions E owner).symm r
    let K : Gadget E := ⟨owner,p⟩
    let v := slotLabel b rank
    have inside : SlotIn s b v := (slotLabel_in b rank).1
    have no : ¬ IsPort b v := (slotLabel_in b rank).2
    have row : rowAt E owner p = r := (positions E owner).apply_symm_apply r
    have code : codeSlot b v inside no = rank := slotLabel_roundtrip b rank
    have good : localValue hs K b v inside=j := by
      rw [local_private hs K b v inside no]
      change privateLabel n s m hs ⟨b,rowAt E owner p,codeSlot b v inside no⟩=j
      rw [row,code]
      exact eq
    have bank : K.1+b=i := by simp [K,owner]
    refine ⟨K,b,v,inside,no,fun A => ?_⟩
    simpa only [bank,good] using large_count hs S A K b v inside no

end PEqualNP.Outside.L_meta_61145

open PEqualNP.Outside.L_meta_61145 in
set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_meta_61145 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ g : Nat, 2 ≤ g →
  let T := Fin 3 → Nat
  let long := fun (B : Finset T) => ∀ l : Nat, l+2 ≤ g →
    ¬∃ (e : Fin (l+2) → T) (a : Fin (l+2) → Fin 3 × Nat),
      Function.Injective e ∧ Function.Injective a ∧
      ∀ j, e j ∈ B ∧ e j (a j).1 = (a j).2 ∧ e (j+1) (a j).1 = (a j).2
  ∃ s : Nat, 0 < s ∧ s ≤ 8*2^g ∧
    ∀ (n m : Nat) (E : Fin m → Fin 3 → Fin n), Function.Injective E →
      let ext := fun (r : Fin m) (_ : Fin 3) => n+r.val
      let M := Fin 3 → Finset (Fin n)
      let old := fun (x : M) (S : Finset (Fin m)) => ∀ i j,
        (S.filter (fun r => E r i = j)).card = if j ∈ x i then 1 else 0
      let active := fun (x : M) (i : Fin 3) (j : Nat) =>
        (∃ a ∈ x i, a.val = j) ∨ (n ≤ j ∧ j < n+3*s*m)
      let valid := fun (x : M) (W : Finset T) => ∀ i j,
        (W.filter (fun t => t i = j)).card = if active x i j then 1 else 0
      let readOld := fun (W : Finset T) => Finset.univ.filter (fun r => ext r ∈ W)
      ∃ B : Finset T, B.card = (6*s+1)*m ∧ long B ∧
        (∀ r, ext r ∈ B) ∧ (∀ t ∈ B, ∀ i, t i < n+3*s*m) ∧
        (∀ i j, (B.filter (fun t => t i = j)).card ≤ if j < n then 1 else 3) ∧
        ∀ x, (∀ S, old x S → ∃! W, W ⊆ B ∧ valid x W ∧ readOld W = S) ∧
          ∀ W, W ⊆ B → valid x W → old x (readOld W) ∧ W.card = 3*s*m+(readOld W).card) := by
  classical
  dsimp only
  intro g hg
  obtain ⟨s,hs,cap,⟨K⟩⟩ := switch_exists g hg
  refine ⟨s,hs,cap,?_⟩
  intro n m E _inj
  have model := concreteCover (E := E) hs K
  have hi := assembled_board model hs (fun _ => rfl) (encoded_noShort (E := E) hs K)
  unfold NoShort Old BoardValid IsActive readBoard at hi
  convert hi using 1
  congr! 18
