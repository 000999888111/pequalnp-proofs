import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_481

open Classical SimpleGraph

section TreeHelpers

variable {n : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def tpath (hT : G.IsTree) (u v : Fin n) : G.Walk u v :=
  (hT.existsUnique_path u v).choose

lemma tpath_isPath (hT : G.IsTree) (u v : Fin n) : (tpath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

lemma tpath_unique (hT : G.IsTree) {u v : Fin n} {p : G.Walk u v} (hp : p.IsPath) :
    p = tpath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

lemma tpath_self (hT : G.IsTree) (u : Fin n) : tpath hT u u = Walk.nil :=
  (tpath_unique hT Walk.IsPath.nil).symm

lemma dist_eq_tpath_length (hT : G.IsTree) (u v : Fin n) :
    G.dist u v = (tpath hT u v).length := by
  apply le_antisymm (G.dist_le (tpath hT u v))
  obtain ⟨q, hq⟩ := (hT.connected u v).exists_walk_length_eq_dist
  have hqp : q.bypass = tpath hT u v := tpath_unique hT q.bypass_isPath
  have hlen : q.bypass.length ≤ q.length := q.length_bypass_le_length
  rw [hqp] at hlen
  omega

lemma tpath_length_lt (hT : G.IsTree) (u v : Fin n) : (tpath hT u v).length < n := by
  have hlen : (tpath hT u v).support.length ≤ Fintype.card (Fin n) :=
    (tpath_isPath hT u v).support_nodup.length_le_card
  rw [Walk.length_support, Fintype.card_fin] at hlen
  omega

lemma dist_lt (hT : G.IsTree) (u v : Fin n) : G.dist u v < n := by
  rw [dist_eq_tpath_length hT u v]
  exact tpath_length_lt hT u v

lemma tpath_adj_case (hT : G.IsTree) (r : Fin n) {v w : Fin n} (hadj : G.Adj v w) :
    (w ∈ (tpath hT r v).support ∧ tpath hT r v = (tpath hT r w).concat hadj.symm ∧
      G.dist r v = G.dist r w + 1) ∨
    (w ∉ (tpath hT r v).support ∧ tpath hT r w = (tpath hT r v).concat hadj ∧
      G.dist r w = G.dist r v + 1) := by
  by_cases hw : w ∈ (tpath hT r v).support
  · left
    have hconcat := hT.isAcyclic.path_concat (tpath_isPath hT r w) (tpath_isPath hT r v) hadj.symm hw
    refine ⟨hw, hconcat, ?_⟩
    rw [dist_eq_tpath_length hT r v, dist_eq_tpath_length hT r w, hconcat, Walk.length_concat]
  · right
    have hp : ((tpath hT r v).concat hadj).IsPath := (tpath_isPath hT r v).concat hw hadj
    have heq := (tpath_unique hT hp).symm
    refine ⟨hw, heq, ?_⟩
    rw [dist_eq_tpath_length hT r w, dist_eq_tpath_length hT r v, heq, Walk.length_concat]

lemma tpath_adj_eq (hT : G.IsTree) {u v : Fin n} (hadj : G.Adj u v) :
    tpath hT u v = Walk.cons hadj Walk.nil := by
  rcases tpath_adj_case hT u hadj with h | h
  · exfalso; rw [tpath_self hT u] at h; simp [hadj.ne] at h
  · rw [tpath_self hT u] at h; simpa [Walk.concat_nil] using h.2.1

lemma dist_adj_cases (hT : G.IsTree) (r : Fin n) {v w : Fin n} (hadj : G.Adj v w) :
    G.dist r v = G.dist r w + 1 ∨ G.dist r w = G.dist r v + 1 := by
  rcases tpath_adj_case hT r hadj with h | h
  · exact Or.inl h.2.2
  · exact Or.inr h.2.2

noncomputable def children (G : SimpleGraph (Fin n)) (r v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w => G.Adj v w ∧ G.dist r w = G.dist r v + 1

noncomputable def Subtree (hT : G.IsTree) (r v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w => v ∈ (tpath hT r w).support

lemma mem_subtree_self (hT : G.IsTree) (r v : Fin n) : v ∈ Subtree hT r v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tpath hT r v).end_mem_support⟩

lemma mem_subtree_root (hT : G.IsTree) (r w : Fin n) : w ∈ Subtree hT r r :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tpath hT r w).start_mem_support⟩

lemma child_dist (G : SimpleGraph (Fin n)) {r v w : Fin n} (hw : w ∈ children G r v) :
    G.dist r w = G.dist r v + 1 :=
  (Finset.mem_filter.mp hw).2.2

lemma child_adj (G : SimpleGraph (Fin n)) {r v w : Fin n} (hw : w ∈ children G r v) :
    G.Adj v w :=
  (Finset.mem_filter.mp hw).2.1

lemma child_measure_lt (hT : G.IsTree) {r v w : Fin n} (hw : w ∈ children G r v) :
    n - G.dist r w < n - G.dist r v := by
  have hd := child_dist G hw
  have hlt := dist_lt hT r w
  omega

lemma child_path (hT : G.IsTree) {r v w : Fin n} (hw : w ∈ children G r v) :
    tpath hT r w = (tpath hT r v).concat (child_adj G hw) := by
  rcases tpath_adj_case hT r (child_adj G hw) with h | h
  · have := child_dist G hw
    omega
  · exact h.2.1

lemma mem_subtree_of_child (hT : G.IsTree) {r v u w : Fin n}
    (hv : u ∈ Subtree hT r v) (hw : w ∈ children G r u) : w ∈ Subtree hT r v := by
  rw [Subtree, Finset.mem_filter] at hv ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [child_path hT hw]
  exact Walk.support_subset_support_concat _ _ hv.2

lemma tpath_takeUntil_eq (hT : G.IsTree) {r v w : Fin n} (hw : v ∈ (tpath hT r w).support) :
    (tpath hT r w).takeUntil v hw = tpath hT r v :=
  tpath_unique hT ((tpath_isPath hT r w).takeUntil hw)

lemma dist_le_of_mem_subtree (hT : G.IsTree) {r v w : Fin n} (hw : w ∈ Subtree hT r v) :
    G.dist r v ≤ G.dist r w := by
  have hsupp := (Finset.mem_filter.mp hw).2
  have hspec := (tpath hT r w).take_spec hsupp
  have hlen := congrArg Walk.length hspec
  rw [Walk.length_append, tpath_takeUntil_eq hT hsupp] at hlen
  rw [dist_eq_tpath_length hT r v, dist_eq_tpath_length hT r w]
  omega

lemma not_mem_subtree_of_lt_dist (hT : G.IsTree) {r v w : Fin n}
    (hlt : G.dist r w < G.dist r v) : w ∉ Subtree hT r v := fun hw => by
  have := dist_le_of_mem_subtree hT hw
  omega

lemma self_not_mem_subtree_child (hT : G.IsTree) {r v w : Fin n} (hw : w ∈ children G r v) :
    v ∉ Subtree hT r w := by
  apply not_mem_subtree_of_lt_dist hT
  rw [child_dist G hw]
  omega

lemma dist_add_dropUntil_of_mem_subtree (hT : G.IsTree) {r v w : Fin n} (hw : w ∈ Subtree hT r v) :
    G.dist r v + G.dist v w = G.dist r w ∧
      tpath hT v w = (tpath hT r w).dropUntil v (Finset.mem_filter.mp hw).2 := by
  have hsupp := (Finset.mem_filter.mp hw).2
  have hdp : ((tpath hT r w).dropUntil v hsupp).IsPath := (tpath_isPath hT r w).dropUntil hsupp
  have hdpeq : (tpath hT r w).dropUntil v hsupp = tpath hT v w := tpath_unique hT hdp
  have hspec := (tpath hT r w).take_spec hsupp
  have hlen := congrArg Walk.length hspec
  rw [Walk.length_append, tpath_takeUntil_eq hT hsupp, hdpeq] at hlen
  rw [dist_eq_tpath_length hT r v, dist_eq_tpath_length hT v w, dist_eq_tpath_length hT r w]
  exact ⟨hlen, hdpeq.symm⟩

lemma exists_child_of_mem_subtree_ne (hT : G.IsTree) {r v w : Fin n}
    (hw : w ∈ Subtree hT r v) (hne : w ≠ v) :
    ∃ c ∈ children G r v, w ∈ Subtree hT r c := by
  have hsupp := (Finset.mem_filter.mp hw).2
  let p := (tpath hT r w).dropUntil v hsupp
  have hnotnil : ¬p.Nil := Walk.not_nil_of_ne hne.symm
  let c := p.snd
  have hadj : G.Adj v c := p.adj_snd hnotnil
  have hcsupp_tail : c ∈ p.support.tail := p.snd_mem_tail_support hnotnil
  have htake := (tpath hT r w).take_spec hsupp
  have hcsupp : c ∈ (tpath hT r w).support := by
    rw [← htake, Walk.support_append]
    exact List.mem_append_right _ hcsupp_tail
  have hnodup : (tpath hT r w).support.Nodup := (tpath_isPath hT r w).support_nodup
  have hc_not_rv : c ∉ (tpath hT r v).support := by
    rw [← htake, Walk.support_append, List.nodup_append] at hnodup
    rw [← tpath_takeUntil_eq hT hsupp]
    exact fun hc_rv => hnodup.2.2 c hc_rv c hcsupp_tail rfl
  have hc_dist : G.dist r c = G.dist r v + 1 := by
    rcases tpath_adj_case hT r hadj with hcase | hcase
    · exact absurd hcase.1 hc_not_rv
    · exact hcase.2.2
  refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hc_dist⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcsupp⟩

lemma child_unique_of_mem_subtree (hT : G.IsTree) {r v w c1 c2 : Fin n}
    (hc1 : c1 ∈ children G r v) (hc2 : c2 ∈ children G r v)
    (hw1 : w ∈ Subtree hT r c1) (hw2 : w ∈ Subtree hT r c2) : c1 = c2 := by
  have hs1 := (Finset.mem_filter.mp hw1).2
  have hs2 := (Finset.mem_filter.mp hw2).2
  have h1 := tpath_takeUntil_eq hT hs1
  have h2 := tpath_takeUntil_eq hT hs2
  have hg1 := (tpath hT r w).getVert_length_takeUntil hs1
  have hg2 := (tpath hT r w).getVert_length_takeUntil hs2
  rw [h1, ← dist_eq_tpath_length hT r c1, child_dist G hc1] at hg1
  rw [h2, ← dist_eq_tpath_length hT r c2, child_dist G hc2] at hg2
  exact hg1.symm.trans hg2

lemma unique_parent_of_ne (hT : G.IsTree) {r v : Fin n} (hne : v ≠ r) :
    ∃! p : Fin n, G.Adj v p ∧ G.dist r p + 1 = G.dist r v := by
  have hnotnil : ¬(tpath hT r v).Nil := Walk.not_nil_of_ne hne.symm
  let p := (tpath hT r v).penultimate
  have hadj : G.Adj v p := ((tpath hT r v).adj_penultimate hnotnil).symm
  have hsupp : p ∈ (tpath hT r v).support :=
    List.dropLast_subset _ ((tpath hT r v).penultimate_mem_dropLast_support hnotnil)
  have hdist : G.dist r p + 1 = G.dist r v := by
    rcases tpath_adj_case hT r hadj with h | h
    · exact h.2.2.symm
    · exact absurd hsupp h.1
  refine ⟨p, ⟨hadj, hdist⟩, fun p' ⟨hadj', hdist'⟩ => ?_⟩
  have hsupp' : p' ∈ (tpath hT r v).support := by
    rcases tpath_adj_case hT r hadj' with h | h
    · exact h.1
    · omega
  exact hT.isAcyclic.eq_penultimate_of_adj_end (tpath_isPath hT r v) hadj' hsupp'

lemma filter_adj_card_eq_children_card_add_one (hT : G.IsTree) {r v : Fin n} (hne : v ≠ r) :
    (Finset.univ.filter (fun w => G.Adj v w)).card = (children G r v).card + 1 := by
  obtain ⟨p, hp, huniq⟩ := unique_parent_of_ne hT hne
  have hpart : Finset.univ.filter (fun w => G.Adj v w) = insert p (children G r v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, children]
    constructor
    · intro hadj
      rcases dist_adj_cases hT r hadj with h1 | h2
      · left; exact huniq w ⟨hadj, h1.symm⟩
      · right; exact ⟨hadj, h2⟩
    · rintro (rfl | ⟨hadj, _⟩)
      · exact hp.1
      · exact hadj
  have hp_not : p ∉ children G r v := by
    intro hmem
    have := child_dist G hmem
    omega
  rw [hpart, Finset.card_insert_of_notMem hp_not]

lemma children_top_eq_filter_adj (hT : G.IsTree) (r : Fin n) :
    children G r r = Finset.univ.filter (fun w => G.Adj r w) := by
  ext w
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, dist_self, Nat.zero_add]
  constructor
  · intro h; exact h.1
  · intro hadj
    refine ⟨hadj, ?_⟩
    rw [dist_eq_tpath_length hT r w, tpath_adj_eq hT hadj]; simp

lemma mem_subtree_of_mem_subtree_child (hT : G.IsTree) {r v c w : Fin n}
    (hc : c ∈ children G r v) (hw : w ∈ Subtree hT r c) : w ∈ Subtree hT r v := by
  have hsupp := (Finset.mem_filter.mp hw).2
  have hv_rc : v ∈ (tpath hT r c).support := by
    have := mem_subtree_of_child hT (mem_subtree_self hT r v) hc
    exact (Finset.mem_filter.mp this).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have htake := (tpath hT r w).take_spec hsupp
  rw [← htake, Walk.support_append, tpath_takeUntil_eq hT hsupp]
  exact List.mem_append_left _ hv_rc

lemma subtree_eq_insert_biUnion (hT : G.IsTree) (r v : Fin n) :
    Subtree hT r v = insert v ((children G r v).biUnion (Subtree hT r)) := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro hw
    by_cases hweq : w = v
    · exact Or.inl hweq
    · exact Or.inr (exists_child_of_mem_subtree_ne hT hw hweq)
  · rintro (rfl | ⟨c, hc, hwc⟩)
    · exact mem_subtree_self hT r w
    · exact mem_subtree_of_mem_subtree_child hT hc hwc

lemma subtree_disjoint_children (hT : G.IsTree) {r v c1 c2 : Fin n}
    (hc1 : c1 ∈ children G r v) (hc2 : c2 ∈ children G r v) (hne : c1 ≠ c2) :
    Disjoint (Subtree hT r c1) (Subtree hT r c2) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  exact hne (child_unique_of_mem_subtree hT hc1 hc2 hw1 hw2)

lemma adj_child_of_mem_subtree (hT : G.IsTree) {r v w b : Fin n}
    (hw : w ∈ children G r v) (hb : b ∈ Subtree hT r w) (hadj : G.Adj v b) : b = w := by
  rcases dist_adj_cases hT r hadj with h | h
  · have hd1 := dist_le_of_mem_subtree hT hb
    have hd2 := child_dist G hw
    omega
  · exact child_unique_of_mem_subtree hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, h⟩) hw
      (mem_subtree_self hT r b) hb

lemma same_child_of_adj (hT : G.IsTree) {r v w1 w2 a b : Fin n}
    (hw1 : w1 ∈ children G r v) (hw2 : w2 ∈ children G r v)
    (ha : a ∈ Subtree hT r w1) (hb : b ∈ Subtree hT r w2) (hadj : G.Adj a b) : w1 = w2 := by
  rcases dist_adj_cases hT r hadj with h | h
  · have ha_c : a ∈ children G r b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, h⟩
    exact child_unique_of_mem_subtree hT hw1 hw2 ha (mem_subtree_of_child hT hb ha_c)
  · have hb_c : b ∈ children G r a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, h⟩
    exact child_unique_of_mem_subtree hT hw1 hw2 (mem_subtree_of_child hT ha hb_c) hb

end TreeHelpers

section TrivalentTree

variable {n k : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def intVerts (leaf : Fin k ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∀ i, leaf i ≠ v

lemma card_intVerts (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (hk : 3 ≤ k)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3) :
    (intVerts leaf).card = k - 2 ∧ n = 2 * k - 2 := by
  let LeafV : Finset (Fin n) := Finset.univ.image leaf
  have hLeaf_card : LeafV.card = k := by
    rw [Finset.card_image_of_injective _ leaf.injective, Finset.card_fin]
  have hdisj : Disjoint LeafV (intVerts leaf) := by
    rw [Finset.disjoint_left]
    intro v hvL hvI
    rcases Finset.mem_image.mp hvL with ⟨i, _, rfl⟩
    exact (Finset.mem_filter.mp hvI).2 i rfl
  have hunion : LeafV ∪ intVerts leaf = Finset.univ := by
    ext v
    simp only [Finset.mem_union, LeafV, intVerts, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_filter, iff_true]
    tauto
  have hpart_card : LeafV.card + (intVerts leaf).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  rw [hLeaf_card] at hpart_card
  have hdeg_eq : ∀ v : Fin n, G.degree v = (Finset.univ.filter (fun w => G.Adj v w)).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp
  have hsum : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have htreesize : G.edgeFinset.card + 1 = n := by
    simpa [Fintype.card_fin] using SimpleGraph.IsTree.card_edgeFinset hT
  have hsum_split : ∑ v : Fin n, G.degree v =
      (∑ v ∈ LeafV, G.degree v) + (∑ v ∈ intVerts leaf, G.degree v) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hsum_leaf : ∑ v ∈ LeafV, G.degree v = k := by
    rw [Finset.sum_image (fun a _ b _ h => leaf.injective h)]
    trans ∑ _i : Fin k, 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdeg_eq, hleaf i]
    · simp
  have hsum_int : ∑ v ∈ intVerts leaf, G.degree v = 3 * (intVerts leaf).card := by
    trans ∑ _v ∈ intVerts leaf, 3
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [hdeg_eq, hint v (Finset.mem_filter.mp hv).2]
    · simp [Nat.mul_comm]
  rw [hsum_split, hsum_leaf, hsum_int] at hsum
  omega

lemma root_child_unique (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (hk : 3 ≤ k)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (i0 : Fin k) :
    ∃ u0 : Fin n, children G (leaf i0) (leaf i0) = {u0} ∧
      u0 ∈ intVerts leaf ∧ Subtree hT (leaf i0) u0 = Finset.univ.erase (leaf i0) := by
  have hcard : (children G (leaf i0) (leaf i0)).card = 1 := by
    rw [children_top_eq_filter_adj hT (leaf i0), hleaf i0]
  obtain ⟨u0, hu0_eq⟩ := Finset.card_eq_one.mp hcard
  have hu0_mem : u0 ∈ children G (leaf i0) (leaf i0) := by rw [hu0_eq]; exact Finset.mem_singleton_self u0
  have hu0_int : u0 ∈ intVerts leaf := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
    have hj_ne_i0 : j ≠ i0 := by
      rintro rfl
      have hadj := child_adj G hu0_mem
      rw [hj] at hadj
      exact hadj.ne rfl
    have hrem : (Finset.univ \ {i0, j} : Finset (Fin k)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff]
      simp only [Finset.inter_univ, Finset.card_fin]
      have hpair : ({i0, j} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨m, hm⟩ := hrem
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hm
    have hm_ne_r : leaf m ≠ leaf i0 := fun h => hm.1 (leaf.injective h)
    have hm_ne_u0 : leaf m ≠ u0 := fun h => hm.2 (leaf.injective (h.trans hj.symm))
    obtain ⟨c1, hc1, hm_c1⟩ := exists_child_of_mem_subtree_ne hT (mem_subtree_root hT (leaf i0) (leaf m)) hm_ne_r
    have hc1_eq : c1 = u0 := by rw [hu0_eq, Finset.mem_singleton] at hc1; exact hc1
    rw [hc1_eq] at hm_c1
    obtain ⟨c2, hc2, _⟩ := exists_child_of_mem_subtree_ne hT hm_c1 hm_ne_u0
    have hc2_ne_r : c2 ≠ leaf i0 := by
      intro h
      have hd := child_dist G hc2
      have hd0 := child_dist G hu0_mem
      rw [h, SimpleGraph.dist_self] at hd
      omega
    have hsub_nbr : {leaf i0, c2} ⊆ Finset.univ.filter (fun w => G.Adj u0 w) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl
      · exact (child_adj G hu0_mem).symm
      · exact child_adj G hc2
    have hcard_ge := Finset.card_le_card hsub_nbr
    rw [Finset.card_pair hc2_ne_r.symm, ← hj, hleaf j] at hcard_ge
    omega
  have hsub_u0 : Subtree hT (leaf i0) u0 = Finset.univ.erase (leaf i0) := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hw heq
      subst heq
      exact self_not_mem_subtree_child hT hu0_mem hw
    · intro hne
      obtain ⟨c, hc, hwc⟩ := exists_child_of_mem_subtree_ne hT (mem_subtree_root hT (leaf i0) w) hne
      rw [hu0_eq, Finset.mem_singleton] at hc
      rwa [← hc]
  exact ⟨u0, hu0_eq, hu0_int, hsub_u0⟩

lemma subtree_leaf_eq_singleton (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    {r : Fin n} {i : Fin k} (hne : leaf i ≠ r) :
    children G r (leaf i) = ∅ ∧ Subtree hT r (leaf i) = {leaf i} := by
  have hc_card : (children G r (leaf i)).card = 0 := by
    have h := filter_adj_card_eq_children_card_add_one hT hne
    rw [hleaf i] at h
    omega
  have hce : children G r (leaf i) = ∅ := Finset.card_eq_zero.mp hc_card
  refine ⟨hce, ?_⟩
  rw [subtree_eq_insert_biUnion, hce, Finset.biUnion_empty]
  simp

lemma card_children_intVert (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    {r v : Fin n} (hv : v ∈ intVerts leaf) (hne : v ≠ r) :
    (children G r v).card = 2 := by
  have h := filter_adj_card_eq_children_card_add_one hT hne
  rw [hint v (Finset.mem_filter.mp hv).2] at h
  omega

noncomputable def avail (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (r : Fin n)
    (x : Fin k → Fin 3) (v : Fin n) : Finset (Fin 3) :=
  if hv : ∃ i, leaf i = v then {x hv.choose}
  else Finset.univ.filter fun α => ∀ w : {w // w ∈ children G r v},
    avail hT leaf r x w.1 ≠ {α}
termination_by n - G.dist r v
decreasing_by
  all_goals exact child_measure_lt hT ‹{w // w ∈ children G r v}›.2

lemma avail_leaf (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (r : Fin n) (x : Fin k → Fin 3) (i : Fin k) :
    avail hT leaf r x (leaf i) = {x i} := by
  rw [avail]
  split_ifs with hv
  · congr 1
    exact congrArg x (leaf.injective hv.choose_spec)
  · exact absurd ⟨i, rfl⟩ hv

lemma avail_int (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (r : Fin n) (x : Fin k → Fin 3) {v : Fin n}
    (hv : v ∈ intVerts leaf) :
    avail hT leaf r x v =
      Finset.univ.filter fun α => ∀ w ∈ children G r v, avail hT leaf r x w ≠ {α} := by
  rw [avail]
  split_ifs with hex
  · exact absurd hex.choose_spec ((Finset.mem_filter.mp hv).2 hex.choose)
  · ext α; simp

lemma avail_congr_aux (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (r : Fin n) (x y : Fin k → Fin 3) :
    ∀ (m : ℕ) (v : Fin n), n - G.dist r v ≤ m →
      (∀ j, leaf j ∈ Subtree hT r v → x j = y j) →
      avail hT leaf r x v = avail hT leaf r y v := by
  intro m
  induction m with
  | zero =>
    intro v hv _
    have hlt := dist_lt hT r v
    omega
  | succ m ih =>
    intro v hm hxy
    by_cases hv : ∃ i, leaf i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [avail_leaf hT leaf r x i, avail_leaf hT leaf r y i, hxy i (mem_subtree_self hT r (leaf i))]
    · have hv_int : v ∈ intVerts leaf :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => hv ⟨i, hi⟩⟩
      rw [avail_int hT leaf r x hv_int, avail_int hT leaf r y hv_int]
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : ∀ w ∈ children G r v, avail hT leaf r x w = avail hT leaf r y w := by
        intro w hw
        have hlt := child_measure_lt hT hw
        exact ih w (by omega) fun j hj => hxy j (mem_subtree_of_mem_subtree_child hT hw hj)
      constructor <;> intro h w hw
      · rw [← hsub w hw]; exact h w hw
      · rw [hsub w hw]; exact h w hw

lemma avail_congr (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (r : Fin n) (x y : Fin k → Fin 3) (v : Fin n)
    (hxy : ∀ j, leaf j ∈ Subtree hT r v → x j = y j) :
    avail hT leaf r x v = avail hT leaf r y v :=
  avail_congr_aux hT leaf r x y (n - G.dist r v) v le_rfl hxy

lemma avail_nonempty (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (r : Fin n) (x : Fin k → Fin 3) (v : Fin n) (hne : v ≠ r) :
    (avail hT leaf r x v).Nonempty := by
  by_cases hv : ∃ i, leaf i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [avail_leaf]
    exact Finset.singleton_nonempty _
  · have hv_int : v ∈ intVerts leaf :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => hv ⟨i, hi⟩⟩
    rw [avail_int hT leaf r x hv_int]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have hall : ∀ α : Fin 3, ∃ w ∈ children G r v, avail hT leaf r x w = {α} := by
      intro α
      have h := hemp (Finset.mem_univ α)
      push_neg at h
      exact h
    choose w hw_mem hw_eq using hall
    have hinj : Function.Injective w := by
      intro α β hab
      have hsing : ({α} : Finset (Fin 3)) = {β} := by rw [← hw_eq α, ← hw_eq β, hab]
      simpa using hsing
    have hcard_le : ((Finset.univ : Finset (Fin 3)).image w).card ≤ (children G r v).card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr fun α _ => hw_mem α)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin,
      card_children_intVert hT leaf hint hv_int hne] at hcard_le
    omega

def ValidOn (G : SimpleGraph (Fin n)) (leaf : Fin k ↪ Fin n)
    (S : Finset (Fin n)) (x : Fin k → Fin 3) (c : Fin n → Fin 3) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) ∧ ∀ i, leaf i ∈ S → c (leaf i) = x i

lemma mem_avail_iff_aux (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (r : Fin n) (x : Fin k → Fin 3) :
    ∀ (m : ℕ) (v : Fin n), n - G.dist r v ≤ m → v ≠ r → ∀ (α : Fin 3),
      α ∈ avail hT leaf r x v ↔
        ∃ c : Fin n → Fin 3, c v = α ∧ ValidOn G leaf (Subtree hT r v) x c := by
  intro m
  induction m with
  | zero =>
    intro v hv _
    have hlt := dist_lt hT r v
    omega
  | succ m ih =>
    intro v hm hne α
    by_cases hv : ∃ i, leaf i = v
    · obtain ⟨i, rfl⟩ := hv
      have hsub := (subtree_leaf_eq_singleton hT leaf hleaf hne).2
      rw [avail_leaf, Finset.mem_singleton, hsub]
      constructor
      · rintro rfl
        refine ⟨fun _ => x i, rfl, ?_, ?_⟩
        · intro u hu w hw hadj
          simp only [Finset.mem_singleton] at hu hw
          subst hu hw
          exact absurd rfl hadj.ne
        · intro j hj
          simp only [Finset.mem_singleton] at hj
          rw [leaf.injective hj]
      · rintro ⟨c, hcv, _, hcl⟩
        rw [← hcv, hcl i (Finset.mem_singleton_self _)]
    · have hv_int : v ∈ intVerts leaf :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => hv ⟨i, hi⟩⟩
      rw [avail_int hT leaf r x hv_int, Finset.mem_filter]
      have hne_child : ∀ {w : Fin n}, w ∈ children G r v → w ≠ r := by
        intro w hw h
        have hd := child_dist G hw
        rw [h, SimpleGraph.dist_self] at hd
        omega
      constructor
      · rintro ⟨_, hα⟩
        have hcw : ∀ w ∈ children G r v, ∃ β : Fin 3, β ≠ α ∧ β ∈ avail hT leaf r x w := by
          intro w hw
          obtain ⟨β0, hβ0⟩ := avail_nonempty hT leaf hint r x w (hne_child hw)
          by_cases hβ0_eq : β0 = α
          · subst hβ0_eq
            by_contra hnone
            push_neg at hnone
            apply hα w hw
            ext γ
            simp only [Finset.mem_singleton]
            exact ⟨fun hγ => by_contra fun hneγ => hnone γ hneγ hγ, fun hγ => hγ ▸ hβ0⟩
          · exact ⟨β0, hβ0_eq, hβ0⟩
        have hex_c : ∀ w (hw : w ∈ children G r v),
            ∃ c : Fin n → Fin 3, c w ≠ α ∧ ValidOn G leaf (Subtree hT r w) x c := by
          intro w hw
          obtain ⟨β, hβα, hβmem⟩ := hcw w hw
          have hlt := child_measure_lt hT hw
          obtain ⟨c, hcw_eq, hval⟩ := (ih w (by omega) (hne_child hw) β).mp hβmem
          exact ⟨c, hcw_eq ▸ hβα, hval⟩
        choose cw hcw_ne hcw_val using fun w : {w // w ∈ children G r v} => hex_c w.1 w.2
        let c : Fin n → Fin 3 := fun u =>
          if hu : ∃ w ∈ children G r v, u ∈ Subtree hT r w then
            cw ⟨hu.choose, hu.choose_spec.1⟩ u
          else α
        have hc_v : c v = α := by
          dsimp only [c]
          split_ifs with hvw
          · exfalso
            obtain ⟨w, hw, hmem⟩ := hvw
            exact self_not_mem_subtree_child hT hw hmem
          · rfl
        have hc_child_sub : ∀ (w : Fin n) (hw : w ∈ children G r v) {u : Fin n},
            u ∈ Subtree hT r w → c u = cw ⟨w, hw⟩ u := by
          intro w hw u hu
          dsimp only [c]
          split_ifs with hex
          · have heq : (⟨hex.choose, hex.choose_spec.1⟩ : {w // w ∈ children G r v}) = ⟨w, hw⟩ :=
              Subtype.ext (child_unique_of_mem_subtree hT hex.choose_spec.1 hw hex.choose_spec.2 hu)
            rw [heq]
          · exact absurd ⟨w, hw, hu⟩ hex
        refine ⟨c, hc_v, ?_, ?_⟩
        · intro a ha b hb hadj
          rw [subtree_eq_insert_biUnion, Finset.mem_insert, Finset.mem_biUnion] at ha hb
          rcases ha with rfl | ⟨w1, hw1, ha1⟩
          · rcases hb with rfl | ⟨w2, hw2, hb2⟩
            · exact absurd rfl hadj.ne
            · have hbw := adj_child_of_mem_subtree hT hw2 hb2 hadj
              rw [hc_v, hc_child_sub w2 hw2 hb2, hbw]
              exact (hcw_ne ⟨w2, hw2⟩).symm
          · rcases hb with rfl | ⟨w2, hw2, hb2⟩
            · have haw := adj_child_of_mem_subtree hT hw1 ha1 hadj.symm
              rw [hc_v, hc_child_sub w1 hw1 ha1, haw]
              exact hcw_ne ⟨w1, hw1⟩
            · have hw_eq := same_child_of_adj hT hw1 hw2 ha1 hb2 hadj
              subst hw_eq
              rw [hc_child_sub w1 hw1 ha1, hc_child_sub w1 hw1 hb2]
              exact (hcw_val ⟨w1, hw1⟩).1 a ha1 b hb2 hadj
        · intro i hi
          rw [subtree_eq_insert_biUnion, Finset.mem_insert, Finset.mem_biUnion] at hi
          rcases hi with heq | ⟨w, hw, hiw⟩
          · exact absurd heq ((Finset.mem_filter.mp hv_int).2 i)
          · rw [hc_child_sub w hw hiw]
            exact (hcw_val ⟨w, hw⟩).2 i hiw
      · rintro ⟨c, hcv, hval⟩
        refine ⟨Finset.mem_univ _, fun w hw => ?_⟩
        have hlt := child_measure_lt hT hw
        have hcw_in : c w ∈ avail hT leaf r x w := by
          refine (ih w (by omega) (hne_child hw) (c w)).mpr ⟨c, rfl, ?_, ?_⟩
          · intro a ha b hb hadj
            exact hval.1 a (mem_subtree_of_mem_subtree_child hT hw ha)
              b (mem_subtree_of_mem_subtree_child hT hw hb) hadj
          · intro i hi
            exact hval.2 i (mem_subtree_of_mem_subtree_child hT hw hi)
        have hc_ne : c w ≠ α := by
          rw [← hcv]
          exact hval.1 w (mem_subtree_of_child hT (mem_subtree_self hT r v) hw)
            v (mem_subtree_self hT r v) (child_adj G hw).symm
        intro hsing
        rw [hsing, Finset.mem_singleton] at hcw_in
        exact hc_ne hcw_in

lemma mem_avail_iff (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (r : Fin n) (x : Fin k → Fin 3) (v : Fin n) (hne : v ≠ r) (α : Fin 3) :
    α ∈ avail hT leaf r x v ↔
      ∃ c : Fin n → Fin 3, c v = α ∧ ValidOn G leaf (Subtree hT r v) x c :=
  mem_avail_iff_aux hT leaf hleaf hint r x (n - G.dist r v) v le_rfl hne α

lemma extendsLeaf_iff_avail_ne (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (hk : 3 ≤ k)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (i0 : Fin k) (u0 : Fin n)
    (hu0_ch : children G (leaf i0) (leaf i0) = {u0})
    (hu0_sub : Subtree hT (leaf i0) u0 = Finset.univ.erase (leaf i0))
    (x : Fin k → Fin 3) :
    (∃ c : Fin n → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i, c (leaf i) = x i) ↔
      avail hT leaf (leaf i0) x u0 ≠ {x i0} := by
  have hu0_mem : u0 ∈ children G (leaf i0) (leaf i0) := by
    rw [hu0_ch]; exact Finset.mem_singleton_self u0
  have hu0_ne : u0 ≠ leaf i0 := by
    intro h
    have hd := child_dist G hu0_mem
    rw [h, SimpleGraph.dist_self] at hd
    omega
  constructor
  · rintro ⟨c, hcol, hcl⟩
    have hc_mem : c u0 ∈ avail hT leaf (leaf i0) x u0 := by
      refine (mem_avail_iff hT leaf hleaf hint (leaf i0) x u0 hu0_ne (c u0)).mpr ⟨c, rfl, ?_, ?_⟩
      · intro u _ v _ hadj; exact hcol u v hadj
      · intro i _; exact hcl i
    have hc_ne : c u0 ≠ x i0 := by
      rw [← hcl i0]
      exact hcol u0 (leaf i0) (child_adj G hu0_mem).symm
    intro hsing
    rw [hsing, Finset.mem_singleton] at hc_mem
    exact hc_ne hc_mem
  · intro hne
    obtain ⟨α0, hα0⟩ := avail_nonempty hT leaf hint (leaf i0) x u0 hu0_ne
    have hex_α : ∃ α ∈ avail hT leaf (leaf i0) x u0, α ≠ x i0 := by
      by_cases hα0_eq : α0 = x i0
      · subst hα0_eq
        by_contra hnone
        push_neg at hnone
        apply hne
        ext γ
        simp only [Finset.mem_singleton]
        exact ⟨fun hγ => hnone γ hγ, fun hγ => hγ ▸ hα0⟩
      · exact ⟨α0, hα0, hα0_eq⟩
    obtain ⟨α, hα_mem, hα_ne⟩ := hex_α
    obtain ⟨c0, hc0_u0, hc0_val⟩ :=
      (mem_avail_iff hT leaf hleaf hint (leaf i0) x u0 hu0_ne α).mp hα_mem
    let c : Fin n → Fin 3 := fun v => if v = leaf i0 then x i0 else c0 v
    refine ⟨c, ?_, ?_⟩
    · intro u v hadj
      by_cases hu : u = leaf i0
      · subst hu
        have hv_mem : v ∈ children G (leaf i0) (leaf i0) := by
          rw [children_top_eq_filter_adj hT]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        rw [hu0_ch, Finset.mem_singleton] at hv_mem
        subst hv_mem
        simp only [c, if_pos rfl, if_neg hu0_ne, hc0_u0]
        exact hα_ne.symm
      · by_cases hv : v = leaf i0
        · subst hv
          have hu_mem : u ∈ children G (leaf i0) (leaf i0) := by
            rw [children_top_eq_filter_adj hT]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩
          rw [hu0_ch, Finset.mem_singleton] at hu_mem
          subst hu_mem
          simp only [c, if_pos rfl, if_neg hu0_ne, hc0_u0]
          exact hα_ne
        · simp only [c, if_neg hu, if_neg hv]
          have hus : u ∈ Subtree hT (leaf i0) u0 := by rw [hu0_sub]; exact Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩
          have hvs : v ∈ Subtree hT (leaf i0) u0 := by rw [hu0_sub]; exact Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩
          exact hc0_val.1 u hus v hvs hadj
    · intro i
      by_cases hi : i = i0
      · subst hi; simp [c]
      · have hne_l : leaf i ≠ leaf i0 := fun h => hi (leaf.injective h)
        simp only [c, if_neg hne_l]
        apply hc0_val.2 i
        rw [hu0_sub]
        exact Finset.mem_erase.mpr ⟨hne_l, Finset.mem_univ _⟩

lemma part1_proper_projection (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (hk : 3 ≤ k)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (i : Fin k) (x : Fin k → Fin 3) :
    ∃ y : Fin k → Fin 3,
      (∃ c : Fin n → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ j, c (leaf j) = y j) ∧
        ∀ j, j ≠ i → y j = x j := by
  obtain ⟨u0, hu0_ch, _, hu0_sub⟩ := root_child_unique hT leaf hk hleaf i
  have hex_γ : ∃ γ : Fin 3, avail hT leaf (leaf i) x u0 ≠ {γ} := by
    by_contra hnone
    push_neg at hnone
    have h01 : ({(0 : Fin 3)} : Finset (Fin 3)) = {1} := (hnone 0).symm.trans (hnone 1)
    simp at h01
  obtain ⟨γ, hγ⟩ := hex_γ
  let y : Fin k → Fin 3 := Function.update x i γ
  refine ⟨y, ?_, fun j hj => Function.update_of_ne hj γ x⟩
  rw [extendsLeaf_iff_avail_ne hT leaf hk hleaf hint i u0 hu0_ch hu0_sub y]
  have hcongr : avail hT leaf (leaf i) y u0 = avail hT leaf (leaf i) x u0 := by
    refine avail_congr hT leaf (leaf i) y x u0 fun j hj => ?_
    rw [hu0_sub, Finset.mem_erase] at hj
    have hj_ne : j ≠ i := fun h => hj.1 (h ▸ rfl)
    exact Function.update_of_ne hj_ne γ x
  rw [hcongr]
  simpa [y] using hγ

def IntVertexOK (G : SimpleGraph (Fin n)) (r v : Fin n) (f : Fin n → Fin 3) : Prop :=
  (∀ w ∈ children G r v, f w ≠ f v) ∧
    (∀ w1 ∈ children G r v, ∀ w2 ∈ children G r v, w1 ≠ w2 → f w1 ≠ f w2)

def GoodMap (G : SimpleGraph (Fin n)) (leaf : Fin k ↪ Fin n) (r u0 : Fin n)
    (f : Fin n → Fin 3) : Prop :=
  f r = f u0 ∧ ∀ v ∈ intVerts leaf, IntVertexOK G r v f

lemma fin3_unique_compl (a b c d : Fin 3)
    (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : a = b := by
  revert a b c d hcd hac had hbc hbd
  decide

lemma fin3_third (α β : Fin 3) (h : β ≠ α) :
    -(α + β) ≠ α ∧ -(α + β) ≠ β ∧ ∀ γ : Fin 3, γ ≠ α → γ ≠ β → γ = -(α + β) := by
  revert α β h
  decide

lemma fin3_filter_eq_singleton (α β γ : Fin 3) (hba : β ≠ α) (hga : γ ≠ α) (hbg : β ≠ γ) :
    (Finset.univ.filter fun δ : Fin 3 => β ≠ δ ∧ γ ≠ δ) = {α} := by
  ext δ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  revert α β γ hba hga hbg δ
  decide

lemma goodMap_inj (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (r u0 : Fin n) (hu0_ne : u0 ≠ r) (f1 f2 : Fin n → Fin 3)
    (hf1 : GoodMap G leaf r u0 f1) (hf2 : GoodMap G leaf r u0 f2)
    (hleaf_eq : ∀ i, f1 (leaf i) = f2 (leaf i)) : f1 = f2 := by
  have hne_r : ∀ (m : ℕ) (v : Fin n), n - G.dist r v ≤ m → v ≠ r → f1 v = f2 v := by
    intro m
    induction m with
    | zero =>
      intro v hv _
      have hlt := dist_lt hT r v
      omega
    | succ m ih =>
      intro v hm hne
      by_cases hv : ∃ i, leaf i = v
      · obtain ⟨i, rfl⟩ := hv
        exact hleaf_eq i
      · have hv_int : v ∈ intVerts leaf :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => hv ⟨i, hi⟩⟩
        have hc_card := card_children_intVert hT leaf hint hv_int hne
        obtain ⟨w1, w2, hw12, hch_eq⟩ := Finset.card_eq_two.mp hc_card
        have hw1_mem : w1 ∈ children G r v := by rw [hch_eq]; simp
        have hw2_mem : w2 ∈ children G r v := by rw [hch_eq]; simp
        have hw_ne : ∀ {w : Fin n}, w ∈ children G r v → w ≠ r := by
          intro w hw h
          have hd := child_dist G hw
          rw [h, SimpleGraph.dist_self] at hd
          omega
        have ih1 : f1 w1 = f2 w1 :=
          ih w1 (by have := child_measure_lt hT hw1_mem; omega) (hw_ne hw1_mem)
        have ih2 : f1 w2 = f2 w2 :=
          ih w2 (by have := child_measure_lt hT hw2_mem; omega) (hw_ne hw2_mem)
        have ok1 := hf1.2 v hv_int
        have ok2 := hf2.2 v hv_int
        exact fin3_unique_compl (f1 v) (f2 v) (f1 w1) (f1 w2)
          (ok1.2 w1 hw1_mem w2 hw2_mem hw12)
          (ok1.1 w1 hw1_mem).symm (ok1.1 w2 hw2_mem).symm
          (ih1 ▸ (ok2.1 w1 hw1_mem).symm) (ih2 ▸ (ok2.1 w2 hw2_mem).symm)
  funext v
  by_cases hv : v = r
  · rw [hv, hf1.1, hf2.1]
    exact hne_r (n - G.dist r u0) u0 le_rfl hu0_ne
  · exact hne_r (n - G.dist r v) v le_rfl hv

lemma avail_eq_of_goodMap_aux (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (r u0 : Fin n) (f : Fin n → Fin 3) (hf : GoodMap G leaf r u0 f) :
    ∀ (m : ℕ) (v : Fin n), n - G.dist r v ≤ m → v ≠ r →
      avail hT leaf r (fun i => f (leaf i)) v = {f v} := by
  intro m
  induction m with
  | zero =>
    intro v hv _
    have hlt := dist_lt hT r v
    omega
  | succ m ih =>
    intro v hm hne
    by_cases hv : ∃ i, leaf i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [avail_leaf]
    · have hv_int : v ∈ intVerts leaf :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => hv ⟨i, hi⟩⟩
      rw [avail_int hT leaf r _ hv_int]
      have hc_card := card_children_intVert hT leaf hint hv_int hne
      obtain ⟨w1, w2, hw12, hch_eq⟩ := Finset.card_eq_two.mp hc_card
      have hw1_mem : w1 ∈ children G r v := by rw [hch_eq]; simp
      have hw2_mem : w2 ∈ children G r v := by rw [hch_eq]; simp
      have hw_ne : ∀ {w : Fin n}, w ∈ children G r v → w ≠ r := by
        intro w hw h
        have hd := child_dist G hw
        rw [h, SimpleGraph.dist_self] at hd
        omega
      have ih1 := ih w1 (by have := child_measure_lt hT hw1_mem; omega) (hw_ne hw1_mem)
      have ih2 := ih w2 (by have := child_measure_lt hT hw2_mem; omega) (hw_ne hw2_mem)
      have ok := hf.2 v hv_int
      have heq_f : (Finset.univ.filter fun α : Fin 3 =>
          ∀ w ∈ children G r v, avail hT leaf r (fun i => f (leaf i)) w ≠ {α}) =
          Finset.univ.filter fun α : Fin 3 => f w1 ≠ α ∧ f w2 ≠ α := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hch_eq, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · intro heq; apply h w1 (Or.inl rfl); rw [ih1, heq]
          · intro heq; apply h w2 (Or.inr rfl); rw [ih2, heq]
        · rintro ⟨h1, h2⟩ w (rfl | rfl)
          · rw [ih1]; intro hs; apply h1; simpa using hs
          · rw [ih2]; intro hs; apply h2; simpa using hs
      rw [heq_f]
      exact fin3_filter_eq_singleton (f v) (f w1) (f w2)
        (ok.1 w1 hw1_mem) (ok.1 w2 hw2_mem) (ok.2 w1 hw1_mem w2 hw2_mem hw12)

lemma bad_of_goodMap (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (hk : 3 ≤ k)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (i0 : Fin k) (u0 : Fin n)
    (hu0_ch : children G (leaf i0) (leaf i0) = {u0})
    (hu0_sub : Subtree hT (leaf i0) u0 = Finset.univ.erase (leaf i0))
    (f : Fin n → Fin 3) (hf : GoodMap G leaf (leaf i0) u0 f) :
    ¬ (∃ c : Fin n → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i, c (leaf i) = f (leaf i)) := by
  have hu0_mem : u0 ∈ children G (leaf i0) (leaf i0) := by
    rw [hu0_ch]; exact Finset.mem_singleton_self u0
  have hu0_ne : u0 ≠ leaf i0 := by
    intro h
    have hd := child_dist G hu0_mem
    rw [h, SimpleGraph.dist_self] at hd
    omega
  rw [extendsLeaf_iff_avail_ne hT leaf hk hleaf hint i0 u0 hu0_ch hu0_sub]
  push Not
  rw [avail_eq_of_goodMap_aux hT leaf hint (leaf i0) u0 f hf (n - G.dist (leaf i0) u0) u0 le_rfl hu0_ne]
  rw [hf.1]

lemma avail_card_children_of_card_one (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (r : Fin n) (x : Fin k → Fin 3) (v : Fin n) (hne : v ≠ r) (hv : v ∈ intVerts leaf)
    (hcard : (avail hT leaf r x v).card = 1) :
    ∀ w ∈ children G r v, (avail hT leaf r x w).card = 1 := by
  obtain ⟨γ, hγ⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨w1, w2, hw12, hch_eq⟩ := Finset.card_eq_two.mp (card_children_intVert hT leaf hint hv hne)
  have h12 : ∀ β : Fin 3, β ≠ γ → avail hT leaf r x w1 = {β} ∨ avail hT leaf r x w2 = {β} := by
    intro β hβ
    have hnot : β ∉ avail hT leaf r x v := by
      rw [hγ, Finset.mem_singleton]
      exact hβ
    rw [avail_int hT leaf r x hv, Finset.mem_filter] at hnot
    push Not at hnot
    obtain ⟨w, hw, hweq⟩ := hnot (Finset.mem_univ β)
    rw [hch_eq, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hweq
    · exact Or.inr hweq
  let α1 : Fin 3 := if γ = 0 then 1 else 0
  let α2 : Fin 3 := -(γ + α1)
  have hα1 : α1 ≠ γ := by fin_cases γ <;> decide
  have h3 := fin3_third γ α1 hα1
  have hw_both : (avail hT leaf r x w1).card = 1 ∧ (avail hT leaf r x w2).card = 1 := by
    rcases h12 α1 hα1 with h1 | h1 <;> rcases h12 α2 h3.1 with h2 | h2
    · exfalso
      have heq : ({α1} : Finset (Fin 3)) = {α2} := h1.symm.trans h2
      have : α1 = α2 := by simpa using heq
      exact h3.2.1 this.symm
    · rw [h1, h2]; simp
    · rw [h1, h2]; simp
    · exfalso
      have heq : ({α1} : Finset (Fin 3)) = {α2} := h1.symm.trans h2
      have : α1 = α2 := by simpa using heq
      exact h3.2.1 this.symm
  intro w hw
  rw [hch_eq, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact hw_both.1
  · exact hw_both.2

lemma goodMap_of_bad (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (hk : 3 ≤ k)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (i0 : Fin k) (u0 : Fin n)
    (hu0_ch : children G (leaf i0) (leaf i0) = {u0})
    (hu0_sub : Subtree hT (leaf i0) u0 = Finset.univ.erase (leaf i0))
    (x : Fin k → Fin 3)
    (hbad : ¬ (∃ c : Fin n → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i, c (leaf i) = x i)) :
    ∃ f : Fin n → Fin 3, GoodMap G leaf (leaf i0) u0 f ∧ ∀ i, f (leaf i) = x i := by
  let r := leaf i0
  have hu0_avail : avail hT leaf r x u0 = {x i0} := by
    by_contra hne
    exact hbad ((extendsLeaf_iff_avail_ne hT leaf hk hleaf hint i0 u0 hu0_ch hu0_sub x).mpr hne)
  have hcard_dist : ∀ (d : ℕ) (v : Fin n), G.dist r v = d → v ≠ r →
      (avail hT leaf r x v).card = 1 := by
    intro d
    induction d with
    | zero =>
      intro v hd hne
      rw [dist_eq_tpath_length hT r v] at hd
      exfalso
      apply hne
      cases hp : tpath hT r v with
      | nil => rfl
      | cons _ q => rw [hp] at hd; simp at hd
    | succ d ih =>
      intro v hd hne
      rcases eq_or_ne d 0 with rfl | hd0
      · have hadj : G.Adj r v := by
          have hp_len : (tpath hT r v).length = 1 := by rw [← dist_eq_tpath_length]; exact hd
          cases hp : tpath hT r v with
          | nil => rw [hp] at hp_len; simp at hp_len
          | cons h q =>
            cases q with
            | nil => exact h
            | cons _ _ => rw [hp] at hp_len; simp at hp_len
        have hv_mem : v ∈ children G r r := by
          rw [children_top_eq_filter_adj hT r]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        rw [hu0_ch, Finset.mem_singleton] at hv_mem
        subst hv_mem
        rw [hu0_avail]
        simp
      · obtain ⟨p, hp, _⟩ := unique_parent_of_ne hT hne
        have hp_dist : G.dist r p = d := by omega
        have hp_ne : p ≠ r := by
          intro h
          rw [h, SimpleGraph.dist_self] at hp_dist
          exact hd0 hp_dist.symm
        have hv_ch : v ∈ children G r p :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.symm, hp.2.symm⟩
        have hp_int : p ∈ intVerts leaf := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
          have hch_empty := (subtree_leaf_eq_singleton hT leaf hleaf (hi ▸ hp_ne)).1
          rw [← hi] at hv_ch
          rw [hch_empty] at hv_ch
          exact Finset.notMem_empty v hv_ch
        have hp_card := ih p hp_dist hp_ne
        exact avail_card_children_of_card_one hT leaf hint r x p hp_ne hp_int hp_card v hv_ch
  have hcard_ne : ∀ v : Fin n, v ≠ r → (avail hT leaf r x v).card = 1 :=
    fun v hv => hcard_dist (G.dist r v) v rfl hv
  let f : Fin n → Fin 3 := fun v =>
    if hv : v = r then x i0
    else (Finset.card_eq_one.mp (hcard_ne v hv)).choose
  have hfv_avail : ∀ v : Fin n, v ≠ r → avail hT leaf r x v = {f v} := by
    intro v hv
    have hf_eq : f v = (Finset.card_eq_one.mp (hcard_ne v hv)).choose := by
      simp only [f]
      exact dif_neg hv
    rw [hf_eq]
    exact (Finset.card_eq_one.mp (hcard_ne v hv)).choose_spec
  have hu0_mem : u0 ∈ children G r r := by rw [hu0_ch]; exact Finset.mem_singleton_self u0
  have hu0_ne : u0 ≠ r := by
    intro h
    have hd := child_dist G hu0_mem
    rw [h, SimpleGraph.dist_self] at hd
    omega
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · have h1 := (hfv_avail u0 hu0_ne).symm.trans hu0_avail
    have h2 : f u0 = x i0 := by simpa using h1
    have hfr : f r = x i0 := by
      dsimp only [f]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    rw [hfr, h2]
  · intro v hv_int
    have hv_ne : v ≠ r := fun h => (Finset.mem_filter.mp hv_int).2 i0 h.symm
    obtain ⟨w1, w2, hw12, hch_eq⟩ := Finset.card_eq_two.mp (card_children_intVert hT leaf hint hv_int hv_ne)
    have hw_ne : ∀ {w : Fin n}, w ∈ children G r v → w ≠ r := by
      intro w hw h
      have hd := child_dist G hw
      rw [h, SimpleGraph.dist_self] at hd
      omega
    have hw1_mem : w1 ∈ children G r v := by rw [hch_eq]; simp
    have hw2_mem : w2 ∈ children G r v := by rw [hch_eq]; simp
    have hfv_mem : f v ∈ avail hT leaf r x v := by
      rw [hfv_avail v hv_ne]; exact Finset.mem_singleton_self _
    rw [avail_int hT leaf r x hv_int, Finset.mem_filter] at hfv_mem
    have hf1_ne : f w1 ≠ f v := by
      intro heq
      apply hfv_mem.2 w1 hw1_mem
      rw [hfv_avail w1 (hw_ne hw1_mem), heq]
    have hf2_ne : f w2 ≠ f v := by
      intro heq
      apply hfv_mem.2 w2 hw2_mem
      rw [hfv_avail w2 (hw_ne hw2_mem), heq]
    have hf12 : f w1 ≠ f w2 := by
      intro heq
      let β := -(f v + f w1)
      have h3 := fin3_third (f v) (f w1) hf1_ne
      have hβ_in : β ∈ avail hT leaf r x v := by
        rw [avail_int hT leaf r x hv_int, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun w hw => ?_⟩
        rw [hch_eq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rw [hfv_avail w (hw_ne hw1_mem)]
          intro hs
          have hmem : β ∈ ({f w} : Finset (Fin 3)) := hs ▸ Finset.mem_singleton_self β
          rw [Finset.mem_singleton] at hmem
          exact h3.2.1 hmem
        · rw [hfv_avail w (hw_ne hw2_mem), ← heq]
          intro hs
          have hmem : β ∈ ({f w1} : Finset (Fin 3)) := hs ▸ Finset.mem_singleton_self β
          rw [Finset.mem_singleton] at hmem
          exact h3.2.1 hmem
      rw [hfv_avail v hv_ne, Finset.mem_singleton] at hβ_in
      exact h3.1 hβ_in
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [hch_eq, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hf1_ne
      · exact hf2_ne
    · intro a ha b hb hab
      rw [hch_eq, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hf12
      · exact hf12.symm
      · exact absurd rfl hab
  · intro i
    by_cases hi : i = i0
    · rw [hi]
      dsimp only [f]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    · have hne : leaf i ≠ r := fun h => hi (leaf.injective h)
      have hsing := (hfv_avail (leaf i) hne).symm.trans (avail_leaf hT leaf r x i)
      simpa using hsing

lemma bad_card_eq_goodMap (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (hk : 3 ≤ k)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (i0 : Fin k) (u0 : Fin n)
    (hu0_ch : children G (leaf i0) (leaf i0) = {u0})
    (hu0_sub : Subtree hT (leaf i0) u0 = Finset.univ.erase (leaf i0)) :
    let extendsLeaf := fun (x : Fin k → Fin 3) =>
      ∃ c : Fin n → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i, c (leaf i) = x i
    let bad := Finset.univ.filter (fun x : Fin k → Fin 3 => ¬ extendsLeaf x)
    bad.card = Fintype.card {f : Fin n → Fin 3 // GoodMap G leaf (leaf i0) u0 f} ∧
      ∀ j : Fin k, (bad.filter (fun x => x i0 = x j)).card =
        Fintype.card {f : Fin n → Fin 3 // GoodMap G leaf (leaf i0) u0 f ∧ f (leaf i0) = f (leaf j)} := by
  have hu0_mem : u0 ∈ children G (leaf i0) (leaf i0) := by
    rw [hu0_ch]; exact Finset.mem_singleton_self u0
  have hu0_ne : u0 ≠ leaf i0 := by
    intro h
    have hd := child_dist G hu0_mem
    rw [h, SimpleGraph.dist_self] at hd
    omega
  intro extendsLeaf bad
  have hbij1 : Function.Bijective (fun f : {f : Fin n → Fin 3 // GoodMap G leaf (leaf i0) u0 f} =>
      (⟨fun i => f.1 (leaf i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        bad_of_goodMap hT leaf hk hleaf hint i0 u0 hu0_ch hu0_sub f.1 f.2⟩⟩ : bad)) := by
    constructor
    · rintro ⟨f1, hf1⟩ ⟨f2, hf2⟩ heq
      have hleaf_eq : ∀ i, f1 (leaf i) = f2 (leaf i) := fun i =>
        congrFun (congrArg Subtype.val heq) i
      exact Subtype.ext (goodMap_inj hT leaf hint (leaf i0) u0 hu0_ne f1 f2 hf1 hf2 hleaf_eq)
    · rintro ⟨x, hx⟩
      rw [Finset.mem_filter] at hx
      obtain ⟨f, hf_good, hf_leaf⟩ :=
        goodMap_of_bad hT leaf hk hleaf hint i0 u0 hu0_ch hu0_sub x hx.2
      exact ⟨⟨f, hf_good⟩, Subtype.ext (funext hf_leaf)⟩
  refine ⟨?_, ?_⟩
  · rw [← Fintype.card_coe bad]
    exact (Fintype.card_of_bijective hbij1).symm
  · intro j
    have hbij2 : Function.Bijective (fun f : {f : Fin n → Fin 3 //
        GoodMap G leaf (leaf i0) u0 f ∧ f (leaf i0) = f (leaf j)} =>
        (⟨fun i => f.1 (leaf i), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            bad_of_goodMap hT leaf hk hleaf hint i0 u0 hu0_ch hu0_sub f.1 f.2.1⟩,
           f.2.2⟩⟩ : bad.filter (fun x => x i0 = x j))) := by
      constructor
      · rintro ⟨f1, hf1⟩ ⟨f2, hf2⟩ heq
        have hleaf_eq : ∀ i, f1 (leaf i) = f2 (leaf i) := fun i =>
          congrFun (congrArg Subtype.val heq) i
        exact Subtype.ext (goodMap_inj hT leaf hint (leaf i0) u0 hu0_ne f1 f2 hf1.1 hf2.1 hleaf_eq)
      · rintro ⟨x, hx⟩
        rw [Finset.mem_filter, Finset.mem_filter] at hx
        obtain ⟨f, hf_good, hf_leaf⟩ :=
          goodMap_of_bad hT leaf hk hleaf hint i0 u0 hu0_ch hu0_sub x hx.1.2
        have hfeq : f (leaf i0) = f (leaf j) := by rw [hf_leaf i0, hf_leaf j, hx.2]
        exact ⟨⟨f, hf_good, hfeq⟩, Subtype.ext (funext hf_leaf)⟩
    rw [← Fintype.card_coe (bad.filter (fun x => x i0 = x j))]
    exact (Fintype.card_of_bijective hbij2).symm

noncomputable def IntCount (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (r v : Fin n) : ℕ :=
  (Subtree hT r v ∩ intVerts leaf).card

lemma intCount_leaf (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    {r : Fin n} {i : Fin k} (hne : leaf i ≠ r) :
    IntCount hT leaf r (leaf i) = 0 := by
  rw [IntCount, (subtree_leaf_eq_singleton hT leaf hleaf hne).2]
  have hdisj : ({leaf i} : Finset (Fin n)) ∩ intVerts leaf = ∅ := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl hv
    exact (Finset.mem_filter.mp hv).2 i rfl
  rw [hdisj, Finset.card_empty]

lemma intCount_intVert (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    {r v w1 w2 : Fin n} (hv : v ∈ intVerts leaf) (hne : v ≠ r)
    (hw12 : w1 ≠ w2) (hch : children G r v = {w1, w2}) :
    IntCount hT leaf r v = 1 + IntCount hT leaf r w1 + IntCount hT leaf r w2 := by
  have hw1_mem : w1 ∈ children G r v := by rw [hch]; simp
  have hw2_mem : w2 ∈ children G r v := by rw [hch]; simp
  have hsub : Subtree hT r v = insert v (Subtree hT r w1 ∪ Subtree hT r w2) := by
    rw [subtree_eq_insert_biUnion, hch]
    ext u
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_union]
    constructor
    · rintro (rfl | ⟨c, rfl | rfl, hc⟩) <;> tauto
    · rintro (rfl | h | h)
      · exact Or.inl rfl
      · exact Or.inr ⟨w1, Or.inl rfl, h⟩
      · exact Or.inr ⟨w2, Or.inr rfl, h⟩
  have hdisj12 : Disjoint (Subtree hT r w1 ∩ intVerts leaf) (Subtree hT r w2 ∩ intVerts leaf) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hw12 (child_unique_of_mem_subtree hT hw1_mem hw2_mem
      (Finset.mem_inter.mp hu1).1 (Finset.mem_inter.mp hu2).1)
  have hv_not : v ∉ (Subtree hT r w1 ∩ intVerts leaf) ∪ (Subtree hT r w2 ∩ intVerts leaf) := by
    simp only [Finset.mem_union, Finset.mem_inter, not_or]
    exact ⟨fun h => self_not_mem_subtree_child hT hw1_mem h.1,
           fun h => self_not_mem_subtree_child hT hw2_mem h.1⟩
  have hinter : Subtree hT r v ∩ intVerts leaf =
      insert v ((Subtree hT r w1 ∩ intVerts leaf) ∪ (Subtree hT r w2 ∩ intVerts leaf)) := by
    rw [hsub]
    ext u
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | h1 | h2, huI⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h1, huI⟩)
      · exact Or.inr (Or.inr ⟨h2, huI⟩)
    · rintro (rfl | ⟨h1, huI⟩ | ⟨h2, huI⟩)
      · exact ⟨Or.inl rfl, hv⟩
      · exact ⟨Or.inr (Or.inl h1), huI⟩
      · exact ⟨Or.inr (Or.inr h2), huI⟩
  rw [IntCount, hinter, Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj12]
  rw [IntCount, IntCount]
  omega

def SubGood (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (r v : Fin n)
    (f : Subtree hT r v → Fin 3) : Prop :=
  ∀ w (hw : w ∈ Subtree hT r v ∩ intVerts leaf),
    (∀ c (hc : c ∈ children G r w),
      f ⟨c, mem_subtree_of_child hT (Finset.mem_inter.mp hw).1 hc⟩ ≠
        f ⟨w, (Finset.mem_inter.mp hw).1⟩) ∧
    (∀ c1 (hc1 : c1 ∈ children G r w), ∀ c2 (hc2 : c2 ∈ children G r w), c1 ≠ c2 →
      f ⟨c1, mem_subtree_of_child hT (Finset.mem_inter.mp hw).1 hc1⟩ ≠
        f ⟨c2, mem_subtree_of_child hT (Finset.mem_inter.mp hw).1 hc2⟩)

lemma subGood_child (hT : G.IsTree) (leaf : Fin k ↪ Fin n) {r v c : Fin n}
    (hc : c ∈ children G r v) {f : Subtree hT r v → Fin 3} (hf : SubGood hT leaf r v f) :
    SubGood hT leaf r c (fun u => f ⟨u.1, mem_subtree_of_mem_subtree_child hT hc u.2⟩) := by
  intro w hw
  have hw_sub : w ∈ Subtree hT r v ∩ intVerts leaf :=
    Finset.mem_inter.mpr ⟨mem_subtree_of_mem_subtree_child hT hc (Finset.mem_inter.mp hw).1,
      (Finset.mem_inter.mp hw).2⟩
  exact hf w hw_sub

noncomputable def subGoodDecompEquiv (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    {r v w1 w2 : Fin n} (hv : v ∈ intVerts leaf) (hw12 : w1 ≠ w2)
    (hch : children G r v = {w1, w2}) (α : Fin 3) :
    {f : Subtree hT r v → Fin 3 // SubGood hT leaf r v f ∧ f ⟨v, mem_subtree_self hT r v⟩ = α} ≃
      {q : {g1 : Subtree hT r w1 → Fin 3 // SubGood hT leaf r w1 g1} ×
           {g2 : Subtree hT r w2 → Fin 3 // SubGood hT leaf r w2 g2} //
        q.1.1 ⟨w1, mem_subtree_self hT r w1⟩ ≠ α ∧
          q.2.1 ⟨w2, mem_subtree_self hT r w2⟩ ≠ α ∧
          q.1.1 ⟨w1, mem_subtree_self hT r w1⟩ ≠ q.2.1 ⟨w2, mem_subtree_self hT r w2⟩} := by
  have hw1_mem : w1 ∈ children G r v := by rw [hch]; simp
  have hw2_mem : w2 ∈ children G r v := by rw [hch]; simp
  have hw1_sub : w1 ∈ Subtree hT r v := mem_subtree_of_child hT (mem_subtree_self hT r v) hw1_mem
  have hw2_sub : w2 ∈ Subtree hT r v := mem_subtree_of_child hT (mem_subtree_self hT r v) hw2_mem
  have hsub_u : ∀ u, u ∈ Subtree hT r v → u = v ∨ u ∈ Subtree hT r w1 ∨ u ∈ Subtree hT r w2 := by
    intro u hu
    rw [subtree_eq_insert_biUnion, hch, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, huc⟩
    · exact Or.inl rfl
    · rw [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl huc)
      · exact Or.inr (Or.inr huc)
  have hdisj : Disjoint (Subtree hT r w1) (Subtree hT r w2) :=
    subtree_disjoint_children hT hw1_mem hw2_mem hw12
  let mkFun : (Subtree hT r w1 → Fin 3) → (Subtree hT r w2 → Fin 3) →
      (Subtree hT r v → Fin 3) := fun g1 g2 u =>
    if hu : u.1 = v then α
    else if hu1 : u.1 ∈ Subtree hT r w1 then g1 ⟨u.1, hu1⟩
    else g2 ⟨u.1, by
      rcases hsub_u u.1 u.2 with h | h | h
      · exact absurd h hu
      · exact absurd h hu1
      · exact h⟩
  have hmk_v : ∀ g1 g2, mkFun g1 g2 ⟨v, mem_subtree_self hT r v⟩ = α := by
    intro g1 g2; simp [mkFun]
  have hmk_1 : ∀ g1 g2 {u : Fin n} (hu : u ∈ Subtree hT r w1) (hus : u ∈ Subtree hT r v),
      mkFun g1 g2 ⟨u, hus⟩ = g1 ⟨u, hu⟩ := by
    intro g1 g2 u hu hus
    have hne : u ≠ v := fun h => self_not_mem_subtree_child hT hw1_mem (h ▸ hu)
    simp only [mkFun, dif_neg hne, dif_pos hu]
  have hmk_2 : ∀ g1 g2 {u : Fin n} (hu : u ∈ Subtree hT r w2) (hus : u ∈ Subtree hT r v),
      mkFun g1 g2 ⟨u, hus⟩ = g2 ⟨u, hu⟩ := by
    intro g1 g2 u hu hus
    have hne : u ≠ v := fun h => self_not_mem_subtree_child hT hw2_mem (h ▸ hu)
    have hnot1 : u ∉ Subtree hT r w1 := fun h1 => Finset.disjoint_left.mp hdisj h1 hu
    simp only [mkFun, dif_neg hne, dif_neg hnot1]
  refine
    { toFun := fun ⟨f, hf, hfv⟩ => ?_
      invFun := fun ⟨⟨⟨g1, hg1⟩, ⟨g2, hg2⟩⟩, h1, h2, h12⟩ => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have hv_mem : v ∈ Subtree hT r v ∩ intVerts leaf :=
      Finset.mem_inter.mpr ⟨mem_subtree_self hT r v, hv⟩
    have hok := hf v hv_mem
    refine ⟨(⟨fun u => f ⟨u.1, mem_subtree_of_mem_subtree_child hT hw1_mem u.2⟩,
        subGood_child hT leaf hw1_mem hf⟩,
      ⟨fun u => f ⟨u.1, mem_subtree_of_mem_subtree_child hT hw2_mem u.2⟩,
        subGood_child hT leaf hw2_mem hf⟩), ?_, ?_, ?_⟩
    · rw [← hfv]; exact hok.1 w1 hw1_mem
    · rw [← hfv]; exact hok.1 w2 hw2_mem
    · exact hok.2 w1 hw1_mem w2 hw2_mem hw12
  · refine ⟨mkFun g1 g2, ?_, hmk_v g1 g2⟩
    intro w hw
    have hw_sub := (Finset.mem_inter.mp hw).1
    rcases hsub_u w hw_sub with rfl | hw1 | hw2
    · refine ⟨fun c hc => ?_, fun c1 hc1 c2 hc2 hc12 => ?_⟩
      · rw [hch, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · rw [hmk_1 g1 g2 (mem_subtree_self hT r c) _, hmk_v]; exact h1
        · rw [hmk_2 g1 g2 (mem_subtree_self hT r c) _, hmk_v]; exact h2
      · rw [hch, Finset.mem_insert, Finset.mem_singleton] at hc1 hc2
        rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
        · exact absurd rfl hc12
        · rw [hmk_1 g1 g2 (mem_subtree_self hT r c1) _, hmk_2 g1 g2 (mem_subtree_self hT r c2) _]
          exact h12
        · rw [hmk_2 g1 g2 (mem_subtree_self hT r c1) _, hmk_1 g1 g2 (mem_subtree_self hT r c2) _]
          exact h12.symm
        · exact absurd rfl hc12
    · have hwg := hg1 w (Finset.mem_inter.mpr ⟨hw1, (Finset.mem_inter.mp hw).2⟩)
      refine ⟨fun c hc => ?_, fun c1 hc1 c2 hc2 hc12 => ?_⟩
      · have hc1_sub := mem_subtree_of_child hT hw1 hc
        rw [hmk_1 g1 g2 hc1_sub _, hmk_1 g1 g2 hw1 _]
        exact hwg.1 c hc
      · have hc1_sub := mem_subtree_of_child hT hw1 hc1
        have hc2_sub := mem_subtree_of_child hT hw1 hc2
        rw [hmk_1 g1 g2 hc1_sub _, hmk_1 g1 g2 hc2_sub _]
        exact hwg.2 c1 hc1 c2 hc2 hc12
    · have hwg := hg2 w (Finset.mem_inter.mpr ⟨hw2, (Finset.mem_inter.mp hw).2⟩)
      refine ⟨fun c hc => ?_, fun c1 hc1 c2 hc2 hc12 => ?_⟩
      · have hc2_sub := mem_subtree_of_child hT hw2 hc
        rw [hmk_2 g1 g2 hc2_sub _, hmk_2 g1 g2 hw2 _]
        exact hwg.1 c hc
      · have hc1_sub := mem_subtree_of_child hT hw2 hc1
        have hc2_sub := mem_subtree_of_child hT hw2 hc2
        rw [hmk_2 g1 g2 hc1_sub _, hmk_2 g1 g2 hc2_sub _]
        exact hwg.2 c1 hc1 c2 hc2 hc12
  · rintro ⟨f, hf, hfv⟩
    apply Subtype.ext
    funext ⟨u, hu⟩
    dsimp only [mkFun]
    rcases hsub_u u hu with rfl | hu1 | hu2
    · simp [hfv]
    · have hne : u ≠ v := fun h => self_not_mem_subtree_child hT hw1_mem (h ▸ hu1)
      simp [hne, hu1]
    · have hne : u ≠ v := fun h => self_not_mem_subtree_child hT hw2_mem (h ▸ hu2)
      have hnot1 : u ∉ Subtree hT r w1 := fun h1 => Finset.disjoint_left.mp hdisj h1 hu2
      simp [hne, hnot1]
  · rintro ⟨⟨⟨g1, hg1⟩, ⟨g2, hg2⟩⟩, h1, h2, h12⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext ⟨u, hu⟩
      exact hmk_1 g1 g2 hu (mem_subtree_of_mem_subtree_child hT hw1_mem hu)
    · apply Subtype.ext
      funext ⟨u, hu⟩
      exact hmk_2 g1 g2 hu (mem_subtree_of_mem_subtree_child hT hw2_mem hu)

def pairSet (α : Fin 3) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter fun p => p.1 ≠ α ∧ p.2 ≠ α ∧ p.1 ≠ p.2

lemma card_pairSet (α : Fin 3) : (pairSet α).card = 2 := by
  fin_cases α <;> decide

lemma card_subGood_aux (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (r : Fin n) :
    ∀ (m : ℕ) (v : Fin n), n - G.dist r v ≤ m → v ≠ r → ∀ (α : Fin 3),
      Fintype.card {f : Subtree hT r v → Fin 3 //
        SubGood hT leaf r v f ∧ f ⟨v, mem_subtree_self hT r v⟩ = α} =
        2 ^ IntCount hT leaf r v := by
  intro m
  induction m with
  | zero =>
    intro v hv _
    have hlt := dist_lt hT r v
    omega
  | succ m ih =>
    intro v hm hne α
    by_cases hv : ∃ i, leaf i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [intCount_leaf hT leaf hleaf hne, pow_zero, Fintype.card_eq_one_iff]
      have hsub := (subtree_leaf_eq_singleton hT leaf hleaf hne).2
      refine ⟨⟨fun _ => α, ?_, rfl⟩, ?_⟩
      · intro w hw
        exfalso
        rw [hsub] at hw
        simp only [Finset.mem_inter, Finset.mem_singleton] at hw
        exact (Finset.mem_filter.mp hw.2).2 i hw.1.symm
      · rintro ⟨f, _, hfv⟩
        apply Subtype.ext
        funext ⟨u, hu⟩
        have hu_eq : u = leaf i := by rw [hsub, Finset.mem_singleton] at hu; exact hu
        subst hu_eq
        exact hfv
    · have hv_int : v ∈ intVerts leaf :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => hv ⟨i, hi⟩⟩
      obtain ⟨w1, w2, hw12, hch⟩ :=
        Finset.card_eq_two.mp (card_children_intVert hT leaf hint hv_int hne)
      have hw1_mem : w1 ∈ children G r v := by rw [hch]; simp
      have hw2_mem : w2 ∈ children G r v := by rw [hch]; simp
      have hw_ne : ∀ {w : Fin n}, w ∈ children G r v → w ≠ r := by
        intro w hw h
        have hd := child_dist G hw
        rw [h, SimpleGraph.dist_self] at hd
        omega
      let e := subGoodDecompEquiv hT leaf hv_int hw12 hch α
      rw [Fintype.card_congr e]
      let T := {g1 : Subtree hT r w1 → Fin 3 // SubGood hT leaf r w1 g1}
      let U := {g2 : Subtree hT r w2 → Fin 3 // SubGood hT leaf r w2 g2}
      let S_all : Finset (T × U) := Finset.univ.filter fun q =>
        q.1.1 ⟨w1, mem_subtree_self hT r w1⟩ ≠ α ∧
          q.2.1 ⟨w2, mem_subtree_self hT r w2⟩ ≠ α ∧
          q.1.1 ⟨w1, mem_subtree_self hT r w1⟩ ≠ q.2.1 ⟨w2, mem_subtree_self hT r w2⟩
      have hcard_eq : Fintype.card {q : T × U //
          q.1.1 ⟨w1, mem_subtree_self hT r w1⟩ ≠ α ∧
            q.2.1 ⟨w2, mem_subtree_self hT r w2⟩ ≠ α ∧
            q.1.1 ⟨w1, mem_subtree_self hT r w1⟩ ≠ q.2.1 ⟨w2, mem_subtree_self hT r w2⟩} = S_all.card := by
        rw [Fintype.card_subtype]
      rw [hcard_eq]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun q : T × U => (q.1.1 ⟨w1, mem_subtree_self hT r w1⟩, q.2.1 ⟨w2, mem_subtree_self hT r w2⟩))
        (s := S_all) (t := pairSet α) (fun q hq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          rw [Finset.mem_coe, pairSet, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hq.2⟩)
      rw [hfib]
      have hterm : ∀ p ∈ pairSet α,
          (S_all.filter fun q : T × U =>
            (q.1.1 ⟨w1, mem_subtree_self hT r w1⟩, q.2.1 ⟨w2, mem_subtree_self hT r w2⟩) = p).card =
            2 ^ IntCount hT leaf r w1 * 2 ^ IntCount hT leaf r w2 := by
        intro p hp
        rw [pairSet, Finset.mem_filter] at hp
        let F1 : Finset T := Finset.univ.filter fun g1 => g1.1 ⟨w1, mem_subtree_self hT r w1⟩ = p.1
        let F2 : Finset U := Finset.univ.filter fun g2 => g2.1 ⟨w2, mem_subtree_self hT r w2⟩ = p.2
        have hprod_eq : (S_all.filter fun q : T × U =>
            (q.1.1 ⟨w1, mem_subtree_self hT r w1⟩, q.2.1 ⟨w2, mem_subtree_self hT r w2⟩) = p) =
            F1 ×ˢ F2 := by
          ext ⟨g1, g2⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_all, F1, F2, Finset.mem_product,
            Prod.ext_iff]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hp.2.1, h2 ▸ hp.2.2.1, h1 ▸ h2 ▸ hp.2.2.2⟩, h1, h2⟩
        rw [hprod_eq, Finset.card_product]
        have hF1 : F1.card = 2 ^ IntCount hT leaf r w1 := by
          have hc1 : F1.card = Fintype.card {g1 : Subtree hT r w1 → Fin 3 //
              SubGood hT leaf r w1 g1 ∧ g1 ⟨w1, mem_subtree_self hT r w1⟩ = p.1} := by
            rw [← Fintype.card_coe F1]
            refine Fintype.card_congr
              { toFun := fun ⟨⟨g1, hg1⟩, hmem⟩ =>
                  ⟨g1, hg1, (Finset.mem_filter.mp hmem).2⟩
                invFun := fun ⟨g1, hg1, heq⟩ =>
                  ⟨⟨g1, hg1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
                left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                right_inv := fun ⟨_, _, _⟩ => rfl }
          rw [hc1]
          exact ih w1 (by have := child_measure_lt hT hw1_mem; omega) (hw_ne hw1_mem) p.1
        have hF2 : F2.card = 2 ^ IntCount hT leaf r w2 := by
          have hc2 : F2.card = Fintype.card {g2 : Subtree hT r w2 → Fin 3 //
              SubGood hT leaf r w2 g2 ∧ g2 ⟨w2, mem_subtree_self hT r w2⟩ = p.2} := by
            rw [← Fintype.card_coe F2]
            refine Fintype.card_congr
              { toFun := fun ⟨⟨g2, hg2⟩, hmem⟩ =>
                  ⟨g2, hg2, (Finset.mem_filter.mp hmem).2⟩
                invFun := fun ⟨g2, hg2, heq⟩ =>
                  ⟨⟨g2, hg2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
                left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                right_inv := fun ⟨_, _, _⟩ => rfl }
          rw [hc2]
          exact ih w2 (by have := child_measure_lt hT hw2_mem; omega) (hw_ne hw2_mem) p.2
        rw [hF1, hF2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_pairSet, smul_eq_mul]
      rw [intCount_intVert hT leaf hint hv_int hne hw12 hch]
      ring

lemma card_subGood (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (r v : Fin n) (hne : v ≠ r) (α : Fin 3) :
    Fintype.card {f : Subtree hT r v → Fin 3 //
      SubGood hT leaf r v f ∧ f ⟨v, mem_subtree_self hT r v⟩ = α} =
      2 ^ IntCount hT leaf r v :=
  card_subGood_aux hT leaf hleaf hint r (n - G.dist r v) v le_rfl hne α

noncomputable def goodMapEquivSubGood (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (r u0 : Fin n) (hu0_ne : u0 ≠ r) (hu0_sub : Subtree hT r u0 = Finset.univ.erase r)
    (hr_not_int : r ∉ intVerts leaf) :
    {f : Fin n → Fin 3 // GoodMap G leaf r u0 f} ≃
      {g : Subtree hT r u0 → Fin 3 // SubGood hT leaf r u0 g} := by
  have hu0_mem : u0 ∈ Subtree hT r u0 := mem_subtree_self hT r u0
  refine
    { toFun := fun ⟨f, hf⟩ =>
        ⟨fun u => f u.1, fun w hw => by
          have ok := hf.2 w (Finset.mem_inter.mp hw).2
          exact ⟨fun c hc => ok.1 c hc, fun c1 hc1 c2 hc2 hc12 => ok.2 c1 hc1 c2 hc2 hc12⟩⟩
      invFun := fun ⟨g, hg⟩ =>
        ⟨fun v => if hv : v = r then g ⟨u0, hu0_mem⟩
          else g ⟨v, by rw [hu0_sub]; exact Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩⟩,
         ⟨by simp [hu0_ne], fun v hv_int => by
            have hv_ne : v ≠ r := fun h => hr_not_int (h ▸ hv_int)
            have hv_sub : v ∈ Subtree hT r u0 := by
              rw [hu0_sub]; exact Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_univ _⟩
            have hok := hg v (Finset.mem_inter.mpr ⟨hv_sub, hv_int⟩)
            have hc_ne : ∀ {c : Fin n}, c ∈ children G r v → c ≠ r := by
              intro c hc heq
              have hd := dist_le_of_mem_subtree hT (mem_subtree_of_child hT hv_sub hc)
              have hd0 := dist_le_of_mem_subtree hT hu0_mem
              rw [heq, SimpleGraph.dist_self] at hd
              rw [hu0_sub] at hv_sub
              have hlt : 0 < G.dist r u0 := by
                by_contra h0
                have h0' : G.dist r u0 = 0 := by omega
                rw [dist_eq_tpath_length hT r u0] at h0'
                apply hu0_ne
                cases hp : tpath hT r u0 with
                | nil => rfl
                | cons _ _ => rw [hp] at h0'; simp at h0'
              omega
            refine ⟨fun c hc => ?_, fun c1 hc1 c2 hc2 hc12 => ?_⟩
            · simp [hc_ne hc, hv_ne]
              exact hok.1 c hc
            · simp [hc_ne hc1, hc_ne hc2]
              exact hok.2 c1 hc1 c2 hc2 hc12⟩⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        funext v
        dsimp only
        split_ifs with hv
        · rw [hv, hf.1]
        · rfl
      right_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext
        funext ⟨v, hv⟩
        have hv_ne : v ≠ r := by
          intro heq
          rw [hu0_sub, Finset.mem_erase] at hv
          exact hv.1 heq
        dsimp only
        split_ifs with hv'
        · exact absurd hv' hv_ne
        · rfl }

lemma part2_bad_card (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (hk : 3 ≤ k)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3) :
    let extendsLeaf := fun (x : Fin k → Fin 3) =>
      ∃ c : Fin n → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i, c (leaf i) = x i
    (Finset.univ.filter (fun x : Fin k → Fin 3 => ¬ extendsLeaf x)).card = 3 * 2 ^ (k - 2) := by
  let i0 : Fin k := ⟨0, by omega⟩
  obtain ⟨u0, hu0_ch, hu0_int, hu0_sub⟩ := root_child_unique hT leaf hk hleaf i0
  have hu0_mem_ch : u0 ∈ children G (leaf i0) (leaf i0) := by
    rw [hu0_ch]; exact Finset.mem_singleton_self u0
  have hu0_ne : u0 ≠ leaf i0 := by
    intro h
    have hd := child_dist G hu0_mem_ch
    rw [h, SimpleGraph.dist_self] at hd
    omega
  have hr_not_int : leaf i0 ∉ intVerts leaf := fun h => (Finset.mem_filter.mp h).2 i0 rfl
  have hinter_eq : Subtree hT (leaf i0) u0 ∩ intVerts leaf = intVerts leaf := by
    rw [hu0_sub]
    ext v
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.2, fun h => ⟨fun heq => hr_not_int (heq ▸ h), h⟩⟩
  have hint_count : IntCount hT leaf (leaf i0) u0 = k - 2 := by
    rw [IntCount, hinter_eq]
    exact (card_intVerts hT leaf hk hleaf hint).1
  intro extendsLeaf
  rw [(bad_card_eq_goodMap hT leaf hk hleaf hint i0 u0 hu0_ch hu0_sub).1]
  rw [Fintype.card_congr (goodMapEquivSubGood hT leaf hint (leaf i0) u0 hu0_ne hu0_sub hr_not_int)]
  have hfib : Fintype.card {g : Subtree hT (leaf i0) u0 → Fin 3 // SubGood hT leaf (leaf i0) u0 g} =
      ∑ α : Fin 3, Fintype.card {g : Subtree hT (leaf i0) u0 → Fin 3 //
        SubGood hT leaf (leaf i0) u0 g ∧ g ⟨u0, mem_subtree_self hT (leaf i0) u0⟩ = α} := by
    let T := {g : Subtree hT (leaf i0) u0 → Fin 3 // SubGood hT leaf (leaf i0) u0 g}
    have h1 : Fintype.card T = (Finset.univ : Finset T).card := (Finset.card_univ).symm
    have h2 := Finset.card_eq_sum_card_fiberwise
      (f := fun g : T => g.1 ⟨u0, mem_subtree_self hT (leaf i0) u0⟩)
      (s := (Finset.univ : Finset T)) (t := (Finset.univ : Finset (Fin 3)))
      (fun _ _ => Finset.mem_univ _)
    rw [h1, h2]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨⟨g, hg⟩, hmem⟩ => ⟨g, hg, (Finset.mem_filter.mp hmem).2⟩
        invFun := fun ⟨g, hg, heq⟩ => ⟨⟨g, hg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [hfib]
  trans ∑ _α : Fin 3, 2 ^ IntCount hT leaf (leaf i0) u0
  · refine Finset.sum_congr rfl fun α _ => ?_
    exact card_subGood hT leaf hleaf hint (leaf i0) u0 hu0_ne α
  · rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, hint_count]

def walkCount : ℕ → Fin 3 → Fin 3 → ℕ
  | 0, α, δ => if α = δ then 1 else 0
  | t + 1, α, δ => ∑ β ∈ Finset.univ.erase α, walkCount t β δ

lemma walkCount_sum_fst (t : ℕ) (δ : Fin 3) :
    ∑ α : Fin 3, walkCount t α δ = 2 ^ t := by
  induction t with
  | zero =>
    rw [Fin.sum_univ_three]
    fin_cases δ <;> decide
  | succ t ih =>
    rw [Fin.sum_univ_three]
    simp only [walkCount]
    have h0 := Finset.add_sum_erase Finset.univ (fun β => walkCount t β δ) (Finset.mem_univ (0 : Fin 3))
    have h1 := Finset.add_sum_erase Finset.univ (fun β => walkCount t β δ) (Finset.mem_univ (1 : Fin 3))
    have h2 := Finset.add_sum_erase Finset.univ (fun β => walkCount t β δ) (Finset.mem_univ (2 : Fin 3))
    have hsum : ∑ β : Fin 3, walkCount t β δ = walkCount t 0 δ + walkCount t 1 δ + walkCount t 2 δ :=
      Fin.sum_univ_three _
    rw [ih] at h0 h1 h2
    rw [hsum] at ih
    rw [pow_succ']
    omega

lemma walkCount_diag_sum (t : ℕ) :
    (∑ α : Fin 3, (walkCount t α α : Int)) = (2 : Int) ^ t + 2 * (-1 : Int) ^ t := by
  induction t with
  | zero =>
    rw [Fin.sum_univ_three]
    decide
  | succ t ih =>
    have hstep : ∀ α : Fin 3, walkCount (t + 1) α α + walkCount t α α = 2 ^ t := by
      intro α
      rw [walkCount, add_comm]
      exact (Finset.add_sum_erase Finset.univ (fun β => walkCount t β α) (Finset.mem_univ α)).trans
        (walkCount_sum_fst t α)
    have hsum : ∑ α : Fin 3, ((walkCount (t + 1) α α : Int) + (walkCount t α α : Int)) =
        3 * (2 : Int) ^ t := by
      trans ∑ _α : Fin 3, (2 : Int) ^ t
      · refine Finset.sum_congr rfl fun α _ => ?_
        exact_mod_cast hstep α
      · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
    rw [Finset.sum_add_distrib, ih] at hsum
    have hpow : (2 : Int) ^ (t + 1) = 2 * (2 : Int) ^ t := by ring
    have hneg : (-1 : Int) ^ (t + 1) = -(-1 : Int) ^ t := by ring
    omega

lemma dist_le_intCount (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (r : Fin n) (j : Fin k) :
    ∀ (m : ℕ) (v : Fin n), n - G.dist r v ≤ m → v ≠ r → leaf j ∈ Subtree hT r v →
      G.dist v (leaf j) ≤ IntCount hT leaf r v := by
  intro m
  induction m with
  | zero =>
    intro v hv _ _
    have hlt := dist_lt hT r v
    omega
  | succ m ih =>
    intro v hm hne hj_sub
    by_cases hveq : v = leaf j
    · subst hveq
      rw [SimpleGraph.dist_self]
      omega
    · have hv_int : v ∈ intVerts leaf := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
        rw [← hi] at hj_sub
        rw [(subtree_leaf_eq_singleton hT leaf hleaf (hi ▸ hne)).2, Finset.mem_singleton] at hj_sub
        exact hveq (hi.symm.trans hj_sub.symm)
      obtain ⟨w1, w2, hw12, hch⟩ :=
        Finset.card_eq_two.mp (card_children_intVert hT leaf hint hv_int hne)
      have hw1_mem : w1 ∈ children G r v := by rw [hch]; simp
      have hw2_mem : w2 ∈ children G r v := by rw [hch]; simp
      have hne_r : ∀ {w : Fin n}, w ∈ children G r v → w ≠ r := by
        intro w hw h
        have hd := child_dist G hw
        rw [h, SimpleGraph.dist_self] at hd
        omega
      obtain ⟨c, hc, hj_c⟩ := exists_child_of_mem_subtree_ne hT hj_sub (fun h => hveq h.symm)
      have hdist_rel : G.dist v (leaf j) = G.dist c (leaf j) + 1 := by
        have h1 := (dist_add_dropUntil_of_mem_subtree hT hj_sub).1
        have h2 := (dist_add_dropUntil_of_mem_subtree hT hj_c).1
        have hcd := child_dist G hc
        omega
      have ih_c := ih c (by have := child_measure_lt hT hc; omega) (hne_r hc) hj_c
      have hint_v := intCount_intVert hT leaf hint hv_int hne hw12 hch
      rw [hch, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> omega

lemma card_subGood_leaf_aux (hT : G.IsTree) (leaf : Fin k ↪ Fin n)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (r : Fin n) (j : Fin k) :
    ∀ (m : ℕ) (v : Fin n), n - G.dist r v ≤ m → v ≠ r →
      ∀ (hj : leaf j ∈ Subtree hT r v) (α δ : Fin 3),
        Fintype.card {f : Subtree hT r v → Fin 3 //
          SubGood hT leaf r v f ∧ f ⟨v, mem_subtree_self hT r v⟩ = α ∧ f ⟨leaf j, hj⟩ = δ} =
          walkCount (G.dist v (leaf j)) α δ * 2 ^ (IntCount hT leaf r v - G.dist v (leaf j)) := by
  intro m
  induction m with
  | zero =>
    intro v hv _ _ _ _
    have hlt := dist_lt hT r v
    omega
  | succ m ih =>
    intro v hm hne hj α δ
    by_cases hveq : v = leaf j
    · subst hveq
      rw [SimpleGraph.dist_self, intCount_leaf hT leaf hleaf hne, Nat.sub_zero, pow_zero, mul_one,
        walkCount]
      have hsub := (subtree_leaf_eq_singleton hT leaf hleaf hne).2
      by_cases hαδ : α = δ
      · subst hαδ
        rw [if_pos rfl, Fintype.card_eq_one_iff]
        refine ⟨⟨fun _ => α, ?_, rfl, rfl⟩, ?_⟩
        · intro w hw
          exfalso
          rw [hsub] at hw
          simp only [Finset.mem_inter, Finset.mem_singleton] at hw
          exact (Finset.mem_filter.mp hw.2).2 j hw.1.symm
        · rintro ⟨f, _, hfv, _⟩
          apply Subtype.ext
          funext ⟨u, hu⟩
          have hu_eq : u = leaf j := by rw [hsub, Finset.mem_singleton] at hu; exact hu
          subst hu_eq
          exact hfv
      · rw [if_neg hαδ, Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨f, _, hfv, hfj⟩ => hαδ (hfv.symm.trans hfj)⟩
    · have hv_int : v ∈ intVerts leaf := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
        rw [← hi] at hj
        rw [(subtree_leaf_eq_singleton hT leaf hleaf (hi ▸ hne)).2, Finset.mem_singleton] at hj
        exact hveq (hi.symm.trans hj.symm)
      obtain ⟨w1, w2, hw12, hch⟩ :=
        Finset.card_eq_two.mp (card_children_intVert hT leaf hint hv_int hne)
      have hw1_mem : w1 ∈ children G r v := by rw [hch]; simp
      have hw2_mem : w2 ∈ children G r v := by rw [hch]; simp
      have hne_r : ∀ {w : Fin n}, w ∈ children G r v → w ≠ r := by
        intro w hw h
        have hd := child_dist G hw
        rw [h, SimpleGraph.dist_self] at hd
        omega
      obtain ⟨c, hc, hj_c⟩ := exists_child_of_mem_subtree_ne hT hj (fun h => hveq h.symm)
      rw [hch, Finset.mem_insert, Finset.mem_singleton] at hc
      obtain ⟨w_on, w_off, hw_ne, hch_on, hj_on⟩ :
          ∃ w_on w_off, w_on ≠ w_off ∧ children G r v = {w_on, w_off} ∧
            leaf j ∈ Subtree hT r w_on := by
        rcases hc with rfl | rfl
        · exact ⟨c, w2, hw12, hch, hj_c⟩
        · refine ⟨c, w1, hw12.symm, ?_, hj_c⟩
          rw [hch]; ext z; simp [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hw1_mem : w_on ∈ children G r v := by rw [hch_on]; simp
      have hw2_mem : w_off ∈ children G r v := by rw [hch_on]; simp
      have hj_not2 : leaf j ∉ Subtree hT r w_off := fun h2 =>
        hw_ne (child_unique_of_mem_subtree hT hw1_mem hw2_mem hj_on h2)
      have hdist_rel : G.dist v (leaf j) = G.dist w_on (leaf j) + 1 := by
        have h1 := (dist_add_dropUntil_of_mem_subtree hT hj).1
        have h2 := (dist_add_dropUntil_of_mem_subtree hT hj_on).1
        have hcd := child_dist G hw1_mem
        omega
      have hdist_le1 : G.dist w_on (leaf j) ≤ IntCount hT leaf r w_on :=
        dist_le_intCount hT leaf hleaf hint r j (n - G.dist r w_on) w_on le_rfl (hne_r hw1_mem) hj_on
      have hint_v := intCount_intVert hT leaf hint hv_int hne hw_ne hch_on
      let e := subGoodDecompEquiv hT leaf hv_int hw_ne hch_on α
      let T := {g1 : Subtree hT r w_on → Fin 3 // SubGood hT leaf r w_on g1}
      let U := {g2 : Subtree hT r w_off → Fin 3 // SubGood hT leaf r w_off g2}
      have he_leaf : ∀ f : {f : Subtree hT r v → Fin 3 //
          SubGood hT leaf r v f ∧ f ⟨v, mem_subtree_self hT r v⟩ = α},
          f.1 ⟨leaf j, hj⟩ = (e f).1.1.1 ⟨leaf j, hj_on⟩ := by
        intro ⟨f, hf, hfv⟩
        rfl
      let S_all : Finset (T × U) := Finset.univ.filter fun q =>
        q.1.1 ⟨w_on, mem_subtree_self hT r w_on⟩ ≠ α ∧
          q.2.1 ⟨w_off, mem_subtree_self hT r w_off⟩ ≠ α ∧
          q.1.1 ⟨w_on, mem_subtree_self hT r w_on⟩ ≠ q.2.1 ⟨w_off, mem_subtree_self hT r w_off⟩ ∧
          q.1.1 ⟨leaf j, hj_on⟩ = δ
      have hcard_eq : Fintype.card {f : Subtree hT r v → Fin 3 //
          SubGood hT leaf r v f ∧ f ⟨v, mem_subtree_self hT r v⟩ = α ∧ f ⟨leaf j, hj⟩ = δ} =
          S_all.card := by
        rw [← Fintype.card_coe S_all]
        refine Fintype.card_congr
          { toFun := fun ⟨f, hf, hfv, hfj⟩ =>
              let q := e ⟨f, hf, hfv⟩
              ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2.1, q.2.2.1, q.2.2.2,
                by rw [← he_leaf ⟨f, hf, hfv⟩]; exact hfj⟩⟩
            invFun := fun ⟨q, hq⟩ =>
              let hmem := (Finset.mem_filter.mp hq).2
              let f := e.symm ⟨q, hmem.1, hmem.2.1, hmem.2.2.1⟩
              ⟨f.1, f.2.1, f.2.2, by
                have heq := he_leaf f
                rw [Equiv.apply_symm_apply] at heq
                rw [heq]; exact hmem.2.2.2⟩
            left_inv := fun ⟨f, hf, hfv, hfj⟩ => by
              apply Subtype.ext
              dsimp only
              exact congrArg Subtype.val (e.symm_apply_apply ⟨f, ⟨hf, hfv⟩⟩)
            right_inv := fun ⟨q, hq⟩ => by
              apply Subtype.ext
              dsimp only
              exact congrArg Subtype.val (e.apply_symm_apply ⟨q, (Finset.mem_filter.mp hq).2.1,
                (Finset.mem_filter.mp hq).2.2.1, (Finset.mem_filter.mp hq).2.2.2.1⟩) }
      rw [hcard_eq]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun q : T × U => q.1.1 ⟨w_on, mem_subtree_self hT r w_on⟩)
        (s := S_all) (t := Finset.univ.erase α) (fun q hq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          rw [Finset.mem_coe]
          exact Finset.mem_erase.mpr ⟨hq.2.1, Finset.mem_univ _⟩)
      rw [hfib]
      have hterm : ∀ β ∈ Finset.univ.erase α,
          (S_all.filter fun q : T × U => q.1.1 ⟨w_on, mem_subtree_self hT r w_on⟩ = β).card =
            (walkCount (G.dist w_on (leaf j)) β δ * 2 ^ (IntCount hT leaf r w_on - G.dist w_on (leaf j))) *
              2 ^ IntCount hT leaf r w_off := by
        intro β hβ
        have hβα : β ≠ α := (Finset.mem_erase.mp hβ).1
        have h3 := fin3_third α β hβα
        let F1 : Finset T := Finset.univ.filter fun g1 =>
          g1.1 ⟨w_on, mem_subtree_self hT r w_on⟩ = β ∧ g1.1 ⟨leaf j, hj_on⟩ = δ
        let F2 : Finset U := Finset.univ.filter fun g2 =>
          g2.1 ⟨w_off, mem_subtree_self hT r w_off⟩ = -(α + β)
        have hprod_eq : (S_all.filter fun q : T × U =>
            q.1.1 ⟨w_on, mem_subtree_self hT r w_on⟩ = β) = F1 ×ˢ F2 := by
          ext ⟨g1, g2⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_all, F1, F2, Finset.mem_product]
          constructor
          · rintro ⟨⟨h1, h2, h12, hj1⟩, hg1β⟩
            refine ⟨⟨hg1β, hj1⟩, ?_⟩
            rw [hg1β] at h12
            exact h3.2.2 _ h2 h12.symm
          · rintro ⟨⟨hg1β, hj1⟩, hg2_eq⟩
            refine ⟨⟨hg1β ▸ hβα, hg2_eq ▸ h3.1, ?_, hj1⟩, hg1β⟩
            rw [hg1β, hg2_eq]
            exact h3.2.1.symm
        rw [hprod_eq, Finset.card_product]
        have hF1 : F1.card = walkCount (G.dist w_on (leaf j)) β δ *
            2 ^ (IntCount hT leaf r w_on - G.dist w_on (leaf j)) := by
          have hc1 : F1.card = Fintype.card {g1 : Subtree hT r w_on → Fin 3 //
              SubGood hT leaf r w_on g1 ∧ g1 ⟨w_on, mem_subtree_self hT r w_on⟩ = β ∧
                g1 ⟨leaf j, hj_on⟩ = δ} := by
            rw [← Fintype.card_coe F1]
            exact Fintype.card_congr
              { toFun := fun ⟨⟨g1, hg1⟩, hmem⟩ =>
                  ⟨g1, hg1, (Finset.mem_filter.mp hmem).2.1, (Finset.mem_filter.mp hmem).2.2⟩
                invFun := fun ⟨g1, hg1, heq1, heq2⟩ =>
                  ⟨⟨g1, hg1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq1, heq2⟩⟩
                left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                right_inv := fun ⟨_, _, _, _⟩ => rfl }
          rw [hc1]
          exact ih w_on (by have := child_measure_lt hT hw1_mem; omega) (hne_r hw1_mem) hj_on β δ
        have hF2 : F2.card = 2 ^ IntCount hT leaf r w_off := by
          have hc2 : F2.card = Fintype.card {g2 : Subtree hT r w_off → Fin 3 //
              SubGood hT leaf r w_off g2 ∧ g2 ⟨w_off, mem_subtree_self hT r w_off⟩ = -(α + β)} := by
            rw [← Fintype.card_coe F2]
            exact Fintype.card_congr
              { toFun := fun ⟨⟨g2, hg2⟩, hmem⟩ =>
                  ⟨g2, hg2, (Finset.mem_filter.mp hmem).2⟩
                invFun := fun ⟨g2, hg2, heq⟩ =>
                  ⟨⟨g2, hg2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
                left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                right_inv := fun ⟨_, _, _⟩ => rfl }
          rw [hc2]
          exact card_subGood hT leaf hleaf hint r w_off (hne_r hw2_mem) (-(α + β))
        rw [hF1, hF2]
      rw [Finset.sum_congr rfl hterm]
      have hfactor : ∀ β : Fin 3,
          (walkCount (G.dist w_on (leaf j)) β δ * 2 ^ (IntCount hT leaf r w_on - G.dist w_on (leaf j))) *
            2 ^ IntCount hT leaf r w_off =
          walkCount (G.dist w_on (leaf j)) β δ * 2 ^ (IntCount hT leaf r v - G.dist v (leaf j)) := by
        intro β
        have hexp : (IntCount hT leaf r w_on - G.dist w_on (leaf j)) + IntCount hT leaf r w_off =
            IntCount hT leaf r v - G.dist v (leaf j) := by omega
        rw [mul_assoc, ← pow_add, hexp]
      rw [Finset.sum_congr rfl (fun β _ => hfactor β), ← Finset.sum_mul]
      rw [hdist_rel, walkCount]

lemma part3_bad_filter_card (hT : G.IsTree) (leaf : Fin k ↪ Fin n) (hk : 3 ≤ k)
    (hleaf : ∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1)
    (hint : ∀ v, (∀ i, leaf i ≠ v) → (Finset.univ.filter (fun w => G.Adj v w)).card = 3)
    (i j : Fin k) (hij : i ≠ j) :
    let extendsLeaf := fun (x : Fin k → Fin 3) =>
      ∃ c : Fin n → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i, c (leaf i) = x i
    let bad := Finset.univ.filter (fun x : Fin k → Fin 3 => ¬ extendsLeaf x)
    let d := G.dist (leaf i) (leaf j)
    ((bad.filter (fun x => x i = x j)).card : Int) =
      (2 : Int) ^ (k - 2) + (-1 : Int) ^ (d - 1) * (2 : Int) ^ (k - d) := by
  obtain ⟨u0, hu0_ch, hu0_int, hu0_sub⟩ := root_child_unique hT leaf hk hleaf i
  have hu0_mem_ch : u0 ∈ children G (leaf i) (leaf i) := by
    rw [hu0_ch]; exact Finset.mem_singleton_self u0
  have hu0_ne : u0 ≠ leaf i := by
    intro h
    have hd := child_dist G hu0_mem_ch
    rw [h, SimpleGraph.dist_self] at hd
    omega
  have hr_not_int : leaf i ∉ intVerts leaf := fun h => (Finset.mem_filter.mp h).2 i rfl
  have hinter_eq : Subtree hT (leaf i) u0 ∩ intVerts leaf = intVerts leaf := by
    rw [hu0_sub]
    ext v
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.2, fun h => ⟨fun heq => hr_not_int (heq ▸ h), h⟩⟩
  have hint_count : IntCount hT leaf (leaf i) u0 = k - 2 := by
    rw [IntCount, hinter_eq]
    exact (card_intVerts hT leaf hk hleaf hint).1
  have hj_ne_r : leaf j ≠ leaf i := fun h => hij.symm (leaf.injective h)
  have hj_sub : leaf j ∈ Subtree hT (leaf i) u0 := by
    rw [hu0_sub]; exact Finset.mem_erase.mpr ⟨hj_ne_r, Finset.mem_univ _⟩
  have hu0_ne_j : u0 ≠ leaf j := fun h => (Finset.mem_filter.mp hu0_int).2 j h.symm
  have hd_eq : G.dist (leaf i) (leaf j) = G.dist u0 (leaf j) + 1 := by
    have h1 := (dist_add_dropUntil_of_mem_subtree hT hj_sub).1
    have hcd := child_dist G hu0_mem_ch
    rw [SimpleGraph.dist_self] at hcd
    omega
  have hd_u0_pos : 1 ≤ G.dist u0 (leaf j) := by
    by_contra h0
    have h0' : G.dist u0 (leaf j) = 0 := by omega
    rw [dist_eq_tpath_length hT u0 (leaf j)] at h0'
    apply hu0_ne_j
    cases hp : tpath hT u0 (leaf j) with
    | nil => rfl
    | cons _ _ => rw [hp] at h0'; simp at h0'
  have hd_le : G.dist u0 (leaf j) ≤ k - 2 := by
    rw [← hint_count]
    exact dist_le_intCount hT leaf hleaf hint (leaf i) j (n - G.dist (leaf i) u0) u0 le_rfl hu0_ne hj_sub
  intro extendsLeaf bad d
  rw [(bad_card_eq_goodMap hT leaf hk hleaf hint i u0 hu0_ch hu0_sub).2 j]
  let e := goodMapEquivSubGood hT leaf hint (leaf i) u0 hu0_ne hu0_sub hr_not_int
  have heqv : {f : Fin n → Fin 3 // GoodMap G leaf (leaf i) u0 f ∧ f (leaf i) = f (leaf j)} ≃
      {g : Subtree hT (leaf i) u0 → Fin 3 //
        SubGood hT leaf (leaf i) u0 g ∧ g ⟨u0, mem_subtree_self hT (leaf i) u0⟩ = g ⟨leaf j, hj_sub⟩} :=
    { toFun := fun ⟨f, hf, hfeq⟩ =>
        let g := e ⟨f, hf⟩
        ⟨g.1, g.2, by
          change f u0 = f (leaf j)
          rw [← hf.1, hfeq]⟩
      invFun := fun ⟨g, hg, hgeq⟩ =>
        let f := e.symm ⟨g, hg⟩
        ⟨f.1, f.2, by
          have h1 : f.1 (leaf i) = g ⟨u0, mem_subtree_self hT (leaf i) u0⟩ := by
            change (if hv : leaf i = leaf i then g ⟨u0, mem_subtree_self hT (leaf i) u0⟩ else _) = _
            split_ifs with h
            · rfl
            · exact absurd rfl h
          have h2 : f.1 (leaf j) = g ⟨leaf j, hj_sub⟩ := by
            change (if hv : leaf j = leaf i then _ else g ⟨leaf j, _⟩) = _
            split_ifs with h
            · exact absurd h hj_ne_r
            · rfl
          rw [h1, h2, hgeq]⟩
      left_inv := fun ⟨f, hf, _⟩ => by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (e.symm_apply_apply ⟨f, hf⟩)
      right_inv := fun ⟨g, hg, _⟩ => by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩) }
  rw [Fintype.card_congr heqv]
  let T := {g : Subtree hT (leaf i) u0 → Fin 3 //
    SubGood hT leaf (leaf i) u0 g ∧ g ⟨u0, mem_subtree_self hT (leaf i) u0⟩ = g ⟨leaf j, hj_sub⟩}
  have hfib : Fintype.card T = ∑ α : Fin 3,
      Fintype.card {g : Subtree hT (leaf i) u0 → Fin 3 //
        SubGood hT leaf (leaf i) u0 g ∧ g ⟨u0, mem_subtree_self hT (leaf i) u0⟩ = α ∧
          g ⟨leaf j, hj_sub⟩ = α} := by
    have h1 : Fintype.card T = (Finset.univ : Finset T).card := (Finset.card_univ).symm
    have h2 := Finset.card_eq_sum_card_fiberwise
      (f := fun g : T => g.1 ⟨u0, mem_subtree_self hT (leaf i) u0⟩)
      (s := (Finset.univ : Finset T)) (t := (Finset.univ : Finset (Fin 3)))
      (fun _ _ => Finset.mem_univ _)
    rw [h1, h2]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨⟨g, hg, hgeq⟩, hmem⟩ =>
          let hα : g ⟨u0, mem_subtree_self hT (leaf i) u0⟩ = α := (Finset.mem_filter.mp hmem).2
          ⟨g, hg, hα, hgeq.symm.trans hα⟩
        invFun := fun ⟨g, hg, h1, h2⟩ =>
          ⟨⟨g, hg, h1.trans h2.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [hfib]
  have hsum_nat : (∑ α : Fin 3,
      Fintype.card {g : Subtree hT (leaf i) u0 → Fin 3 //
        SubGood hT leaf (leaf i) u0 g ∧ g ⟨u0, mem_subtree_self hT (leaf i) u0⟩ = α ∧
          g ⟨leaf j, hj_sub⟩ = α}) =
      (∑ α : Fin 3, walkCount (G.dist u0 (leaf j)) α α * 2 ^ (k - 2 - G.dist u0 (leaf j))) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [card_subGood_leaf_aux hT leaf hleaf hint (leaf i) j (n - G.dist (leaf i) u0) u0
      le_rfl hu0_ne hj_sub α α, hint_count]
  rw [hsum_nat, ← Finset.sum_mul]
  push_cast
  have hd_sub : d - 1 = G.dist u0 (leaf j) := by dsimp [d]; omega
  rw [hd_sub, walkCount_diag_sum]
  have hexp1 : G.dist u0 (leaf j) + (k - 2 - G.dist u0 (leaf j)) = k - 2 := by omega
  have hexp2 : 1 + (k - 2 - G.dist u0 (leaf j)) = k - d := by dsimp [d]; omega
  calc
    ((2 : Int) ^ G.dist u0 (leaf j) + 2 * (-1 : Int) ^ G.dist u0 (leaf j)) *
        (2 : Int) ^ (k - 2 - G.dist u0 (leaf j))
      = (2 : Int) ^ G.dist u0 (leaf j) * (2 : Int) ^ (k - 2 - G.dist u0 (leaf j)) +
          (-1 : Int) ^ G.dist u0 (leaf j) * ((2 : Int) ^ 1 * (2 : Int) ^ (k - 2 - G.dist u0 (leaf j))) := by
        ring
    _ = (2 : Int) ^ (G.dist u0 (leaf j) + (k - 2 - G.dist u0 (leaf j))) +
          (-1 : Int) ^ G.dist u0 (leaf j) * (2 : Int) ^ (1 + (k - 2 - G.dist u0 (leaf j))) := by
        rw [← pow_add, ← pow_add]
    _ = (2 : Int) ^ (k - 2) + (-1 : Int) ^ G.dist u0 (leaf j) * (2 : Int) ^ (k - d) := by
        rw [hexp1, hexp2]

end TrivalentTree

end PEqualNP.Outside.L_pcx_481

theorem PEqualNP.Outside.L_pcx_481 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k : Nat) (G : SimpleGraph (Fin n)) (leaf : Fin k ↪ Fin n),
  3 ≤ k → G.IsTree →
  (∀ i, (Finset.univ.filter (fun w => G.Adj (leaf i) w)).card = 1) →
  (∀ v, (∀ i, leaf i ≠ v) →
    (Finset.univ.filter (fun w => G.Adj v w)).card = 3) →
  let extendsLeaf := fun (x : Fin k → Fin 3) =>
    ∃ c : Fin n → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧
      ∀ i, c (leaf i) = x i
  let bad := Finset.univ.filter (fun x : Fin k → Fin 3 => ¬ extendsLeaf x)
  (∀ (i : Fin k) (x : Fin k → Fin 3),
    ∃ y : Fin k → Fin 3, extendsLeaf y ∧ ∀ j, j ≠ i → y j = x j) ∧
  bad.card = 3 * 2 ^ (k - 2) ∧
  ∀ i j : Fin k, i ≠ j →
    let d := G.dist (leaf i) (leaf j)
    ((bad.filter (fun x => x i = x j)).card : Int) =
      (2 : Int) ^ (k - 2) + (-1 : Int) ^ (d - 1) * (2 : Int) ^ (k - d)) := by
  intro n k G leaf hk hT hleaf hint extendsLeaf bad
  refine ⟨?_, ?_, ?_⟩
  · exact PEqualNP.Outside.L_pcx_481.part1_proper_projection hT leaf hk hleaf hint
  · convert PEqualNP.Outside.L_pcx_481.part2_bad_card hT leaf hk hleaf hint
  · intro i j hij d
    convert PEqualNP.Outside.L_pcx_481.part3_bad_filter_card hT leaf hk hleaf hint i j hij
