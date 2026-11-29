import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Combinatorics.SimpleGraph.Metric
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61144.Ball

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

end PEqualNP.Outside.L_meta_61144.Ball

open scoped ENat
open SimpleGraph

namespace PEqualNP.Outside.L_meta_61144.Rewire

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

end PEqualNP.Outside.L_meta_61144.Rewire

namespace PEqualNP.Outside.L_meta_61144.Existence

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

end PEqualNP.Outside.L_meta_61144.Existence

namespace PEqualNP.Outside.L_meta_61144.Colors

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

end PEqualNP.Outside.L_meta_61144.Colors

namespace PEqualNP.Outside.L_meta_61144.Component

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

end PEqualNP.Outside.L_meta_61144.Component

namespace PEqualNP.Outside.L_meta_61144.Labels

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

end PEqualNP.Outside.L_meta_61144.Labels

namespace PEqualNP.Outside.L_meta_61144.Board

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

end PEqualNP.Outside.L_meta_61144.Board

namespace PEqualNP.Outside.L_meta_61144.Tape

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

end PEqualNP.Outside.L_meta_61144.Tape

namespace PEqualNP.Outside.L_meta_61144.Spectrum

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

end PEqualNP.Outside.L_meta_61144.Spectrum

namespace PEqualNP.Outside.L_meta_61144.Geometry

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

end PEqualNP.Outside.L_meta_61144.Geometry

namespace PEqualNP.Outside.L_meta_61144.Transfer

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

end PEqualNP.Outside.L_meta_61144.Transfer

theorem PEqualNP.Outside.L_meta_61144 :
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
    PEqualNP.Outside.L_meta_61144.Transfer.model g hg
  refine ⟨s,hs,hsize,PEqualNP.Outside.L_meta_61144.Board.B e,
    PEqualNP.Outside.L_meta_61144.Board.P (s:=s),
    PEqualNP.Outside.L_meta_61144.Board.Q e,?_⟩
  try dsimp only
  obtain ⟨hB,hP,hQ,hdis,hUnion,hRange,hDegree,hPorts⟩ :=
    PEqualNP.Outside.L_meta_61144.Board.exact_counts hs e ed
  refine ⟨hB,hP,hQ,hdis,hUnion,hRange,hDegree,?_,hPorts,?_,?_⟩
  · exact PEqualNP.Outside.L_meta_61144.Spectrum.exact_iff_raw hs e ed conn adj
  · exact PEqualNP.Outside.L_meta_61144.Geometry.long hs e ed adj girth
  · exact PEqualNP.Outside.L_meta_61144.Geometry.far hs e ed adj girth
