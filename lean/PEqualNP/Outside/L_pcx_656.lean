import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert

namespace PEqualNP.Outside.L_pcx_656_aux

theorem allocate {X : Type*} [DecidableEq X] (E : Finset (Finset X)) (capacity : X → ℕ)
    (bound : ∀ U : Finset X, (E.filter (fun e => e ⊆ U)).card ≤ ∑ i ∈ U, capacity i) :
    ∃ f : ↥E → (Σ _ : X, ℕ), Function.Injective f ∧
      ∀ e, (f e).1 ∈ e.val ∧ (f e).2 < capacity (f e).1 := by
  classical
  let slots (U : Finset X) : Finset (Σ _ : X, ℕ) := U.sigma fun i => Finset.range (capacity i)
  have hall (T : Finset ↥E) : T.card ≤ (T.biUnion (fun e => slots e.val)).card := by
    let U := T.biUnion fun e => e.val
    have sub : T.image Subtype.val ⊆ E.filter (fun e => e ⊆ U) := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨v.property, fun p hp => Finset.mem_biUnion.mpr ⟨v, hv, hp⟩⟩
    have count := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at count
    have available : slots U = T.biUnion (fun e => slots e.val) := by
      ext z
      simp only [slots, Finset.mem_sigma, U, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨e, he, hz⟩, hk⟩
        exact ⟨e, he, hz, hk⟩
      · rintro ⟨e, he, hz, hk⟩
        exact ⟨⟨e, he, hz⟩, hk⟩
    rw [← available]
    simpa [slots, Finset.card_sigma] using count.trans (bound U)
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun e : ↥E => slots e.val)).mp hall
  exact ⟨f, hf, fun e => by simpa [slots] using hmem e⟩

def offset {n : ℕ} (u : List (Fin n × Bool)) (t : ℕ) (v : Fin n) : ℤ :=
  ((u.take t).map (fun a => if a.1 = v then (if a.2 then (1 : ℤ) else -1) else 0)).sum

def legal {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (u : List (Fin n × Bool)) : Prop :=
  ∀ t ≤ u.length, ∀ x y, G.Adj x y →
    (H x + 2 * offset u t x) % 3 ≠ (H y + 2 * offset u t y) % 3

def word {n : ℕ} (o : Fin n) (u : List (Fin n × Bool)) : List Bool :=
  (u.filter (fun a => a.1 == o)).map Prod.snd

def positive {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o : Fin n) (b : ℕ) : Prop :=
  ∃ u, u.length ≤ b ∧ legal G H u ∧ word o u = [true]

def descends {V : Type*} (G : SimpleGraph V) (H : V → ℤ) : V → V → Prop :=
  Relation.ReflTransGen (fun x y => G.Adj x y ∧ H y < H x)

noncomputable def active {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (descends G H o)

theorem mem_active {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o v : Fin n) :
    v ∈ active G H o ↔ descends G H o v := by classical simp [active]

theorem offset_succ {n : ℕ} (u : List (Fin n × Bool)) {t : ℕ} (ht : t < u.length) (x : Fin n) :
    offset u (t+1) x = offset u t x + if u[t].1 = x then (if u[t].2 then (1 : ℤ) else -1) else 0 := by
  unfold offset
  rw [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append]
  simp

theorem legal_diff {n : ℕ} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ}
    (proper : ∀ x y, G.Adj x y → |H x-H y|=1) {u : List (Fin n × Bool)}
    (leg : legal G H u) {t} (ht : t ≤ u.length) :
    ∀ x y, G.Adj x y → |(H x + 2*offset u t x) - (H y + 2*offset u t y)| = 1 := by
  induction t with
  | zero => simpa [offset] using proper
  | succ t ih =>
    intro x y adj
    have prev := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (ih (by omega) x y adj)
    have nextColor := leg (t+1) ht x y adj
    have stepX := offset_succ u (by omega : t < u.length) x
    have stepY := offset_succ u (by omega : t < u.length) y
    have xy := G.ne_of_adj adj
    apply (abs_eq (by decide : (0:ℤ) ≤ 1)).mpr
    by_cases hx : u[t].1 = x
    · have hy : u[t].1 ≠ y := fun e => xy (hx.symm.trans e)
      simp only [hx, hy, ite_true, ite_false] at stepX stepY
      cases hs : u[t].2 <;> simp_all only [hs, Bool.false_eq_true, ite_false, ite_true] <;> omega
    · by_cases hy : u[t].1 = y
      · simp only [hx, hy, ite_true, ite_false] at stepX stepY
        cases hs : u[t].2 <;> simp_all only [hs, Bool.false_eq_true, ite_false, ite_true] <;> omega
      · simp only [hx, hy, ite_false, add_zero] at stepX stepY
        omega

theorem word_sum {n : ℕ} (o : Fin n) (u : List (Fin n × Bool)) :
    ((word o u).map (fun b => if b then (1:ℤ) else -1)).sum = offset u u.length o := by
  unfold offset
  simp only [List.take_length]
  induction u with
  | nil => rfl
  | cons a u ih =>
    by_cases h : a.1=o <;> simpa [word,h] using ih

theorem offset_of_absent {n : ℕ} {x : Fin n} (u : List (Fin n × Bool))
    (hx : x ∉ u.map Prod.fst) : offset u u.length x = 0 := by
  unfold offset
  simp only [List.take_length]
  induction u with
  | nil => rfl
  | cons a u ih =>
    have ha : a.1 ≠ x := by intro e; apply hx; simp [e]
    have hu : x ∉ u.map Prod.fst := fun h => hx (by simp [h])
    simp [ha, ih hu]

theorem necessary_price {n : ℕ} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ} {o : Fin n}
    (proper : ∀ x y, G.Adj x y → |H x-H y|=1) {b : ℕ} (ok : positive G H o b) :
    (active G H o).card ≤ b := by
  classical
  obtain ⟨u, ub, leg, observed⟩ := ok
  have root := word_sum o u
  rw [observed] at root
  have prop {v : Fin n} (h : descends G H o v) : 1 ≤ offset u u.length v := by
    induction h with
    | refl => simpa using le_of_eq root
    | tail h edge ih =>
      obtain ⟨adj, lt⟩ := edge
      have hbefore := (abs_eq (by decide : (0:ℤ)≤1)).mp (proper _ _ adj)
      have hafter := (abs_eq (by decide : (0:ℤ)≤1)).mp (legal_diff proper leg le_rfl _ _ adj)
      omega
  have incl : active G H o ⊆ (u.map Prod.fst).toFinset := by
    intro v hv
    rw [List.mem_toFinset]
    by_contra h
    have low := prop ((mem_active G H o v).mp hv)
    rw [offset_of_absent u h] at low
    omega
  simpa using ((Finset.card_le_card incl).trans (u.map Prod.fst).toFinset_card_le).trans
    (by simpa using ub : (u.map Prod.fst).length ≤ b)

theorem indicator {n : ℕ} (l : List (Fin n)) (v : Fin n) (hn : l.Nodup) :
    (l.map fun x => if x=v then (1:ℤ) else 0).sum = if v∈l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp hn
    by_cases eq : a=v
    · subst a; simp [fresh, ih rest]
    · simp [eq, Ne.symm eq, ih rest]

theorem positive_word {n : ℕ} (l : List (Fin n)) (v : Fin n) (hn : l.Nodup) :
    word v (l.map fun x => (x,true)) = if v∈l then [true] else [] := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp hn
    by_cases eq : a=v
    · subst a; simpa [word, fresh] using ih rest
    · simpa [word, eq, Ne.symm eq] using ih rest

theorem sufficient_price {n : ℕ} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ} {o : Fin n}
    (proper : ∀ x y, G.Adj x y → |H x-H y|=1) :
    positive G H o (active G H o).card := by
  classical
  let D := active G H o
  let cmp := fun x y : Fin n => decide (H x ≤ H y)
  let l := D.toList.mergeSort cmp
  have mem (v) : v ∈ l ↔ descends G H o v := by simp [l, D, mem_active]
  have nd : l.Nodup := (List.mergeSort_perm D.toList cmp).nodup_iff.mpr D.nodup_toList
  have ord : l.Pairwise (fun x y => H x ≤ H y) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by intro x y z hxy hyz; simp only [cmp,decide_eq_true_eq] at *; omega)
      (by intro x y; simp [cmp, le_total]) D.toList
    simpa [l, cmp] using h
  let u := l.map fun x => (x,true)
  have offAt (t : ℕ) (x : Fin n) : offset u t x = if x ∈ l.take t then 1 else 0 := by
    simpa [offset, u, ← List.map_take, List.map_map, Function.comp_def] using
      indicator (l.take t) x ((List.take_sublist t l).nodup nd)
  refine ⟨u, by simp [u, l, D], ?_, ?_⟩
  · intro t _ x y adj
    have down {a b : Fin n} (ab : G.Adj a b) (lt : H b < H a) (ha : a ∈ l.take t) :
        b ∈ l.take t := by
      have hb := (mem b).mpr (((mem a).mp (List.mem_of_mem_take ha)).tail ⟨ab,lt⟩)
      by_contra missing
      have hd : b ∈ l.drop t := (List.mem_append.mp (by simpa using hb : b ∈ l.take t ++ l.drop t)).resolve_left missing
      have sorted : (l.take t ++ l.drop t).Pairwise (fun a b => H a ≤ H b) := by simpa using ord
      have le := (List.pairwise_append.mp sorted).2.2 a ha b hd
      omega
    have diff := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (proper x y adj)
    rw [offAt,offAt]
    by_cases hx : x ∈ l.take t
    · by_cases hy : y ∈ l.take t
      · simp only [hx,hy,ite_true]; omega
      · have hle : H x ≤ H y := le_of_not_gt (fun h => hy (down adj h hx))
        simp only [hx,hy,ite_true,ite_false]; omega
    · by_cases hy : y ∈ l.take t
      · have hle : H y ≤ H x := le_of_not_gt (fun h => hx (down adj.symm h hy))
        simp only [hx,hy,ite_true,ite_false]; omega
      · simp only [hx,hy,ite_false]; omega
  · rw [positive_word l o nd, if_pos ((mem o).mpr .refl)]

theorem price_iff {n : ℕ} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ} {o : Fin n}
    (proper : ∀ x y, G.Adj x y → |H x-H y|=1) (b : ℕ) :
    positive G H o b ↔ (active G H o).card ≤ b := by
  refine ⟨necessary_price proper, fun enough => ?_⟩
  obtain ⟨u, len, legalMoves, rootMove⟩ := sufficient_price (o:=o) proper
  exact ⟨u, len.trans enough, legalMoves, rootMove⟩

theorem allowed_fiber {X : Type*} [DecidableEq X] {E : Finset (Finset X)} {c : X → ℕ}
    (f : ↥E → (Σ _ : X, ℕ)) (inj : Function.Injective f)
    (bound : ∀ e, (f e).2 < c (f e).1) (i : X) :
    (Finset.univ.filter (fun e : ↥E => (f e).1 = i)).card ≤ c i := by
  classical
  let B := Finset.univ.filter (fun e : ↥E => (f e).1 = i)
  have sub : B.image (fun e => (f e).2) ⊆ Finset.range (c i) := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (by simpa [(Finset.mem_filter.mp he).2] using bound e)
  have hi : Set.InjOn (fun e => (f e).2) B := by
    intro a ha b hb hab
    apply inj
    have fst : (f a).1 = (f b).1 := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    exact Sigma.ext fst (heq_of_eq hab)
  change B.card ≤ c i
  rw [← Finset.card_image_of_injOn hi]
  simpa only [Finset.card_range] using (Finset.card_le_card sub)

def switches {m N : ℕ} (G : SimpleGraph (Fin N)) (bundle : Fin m → Finset (Sym2 (Fin N)))
    (A : Finset (Fin m)) : SimpleGraph (Fin N) :=
  G.deleteEdges {a | ∃ i : Fin m, i ∉ A ∧ a ∈ bundle i}

def model {m : ℕ} (E : Finset (Finset (Fin m))) (cap : Fin m → ℕ) (N r : ℕ) : Prop := by
  classical exact ∃ (G : SimpleGraph (Fin N)) (H : Fin N → ℤ) (o : Fin N)
    (bundle : Fin m → Finset (Sym2 (Fin N))),
    G.IsTree ∧ H o = 0 ∧ (∀ v, G.dist o v ≤ r) ∧
    (∀ x y, G.Adj x y → |H x-H y|=1) ∧
    (∀ i, (∀ a ∈ bundle i, a ∈ G.edgeSet) ∧ (bundle i).card ≤ cap i) ∧
    (∀ i j, i ≠ j → Disjoint (bundle i) (bundle j)) ∧
    ∀ A, (active (switches G bundle A) H o).card = 1 + A.card + (E.filter (fun e => e ⊆ A)).card

theorem filter_sum {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then (1:ℕ) else 0 := by simp

theorem construct {m : ℕ} (E : Finset (Finset (Fin m))) (cap : Fin m → ℕ)
    (two : ∀ e ∈ E, e.card=2) (minCap : ∀ i, 1 ≤ cap i)
    (budget : ∀ A : Finset (Fin m), (E.filter (fun e => e ⊆ A)).card ≤ ∑ i ∈ A, (cap i - 1)) :
    model E cap (1+m+E.card) 2 := by
  classical
  obtain ⟨assign, inj, slots⟩ := allocate E (fun i => cap i - 1) budget
  let charge (e : ↥E) := (assign e).1
  have partner (e : ↥E) : ∃ k : Fin m, k ≠ charge e ∧ e.val = {charge e,k} := by
    obtain ⟨a,b,ne,pair⟩ := Finset.card_eq_two.mp (two e e.property)
    have hc : charge e = a ∨ charge e = b := by simpa [pair] using (slots e).1
    rcases hc with ha | hb
    · exact ⟨b, ha ▸ ne.symm, by rw [ha,pair]⟩
    · exact ⟨a, hb ▸ ne, by rw [hb,pair,Finset.pair_comm]⟩
  choose other distinct endpoints using partner
  let Y := Fin m ⊕ ↥E
  let T := Unit ⊕ Y
  let N := 1+m+E.card
  let enum : T ≃ Fin N := Fintype.equivFinOfCardEq (by simp [T,Y,N,Nat.add_assoc])
  let o := enum (.inl ())
  let child (y : Y) := enum (.inr y)
  let parent : Y → Fin N := Sum.elim (fun _ => o) (fun e => child (.inl (other e)))
  let lab : Y → Fin m := Sum.elim id charge
  let H (v : Fin N) : ℤ := Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => -1) (fun _ => -2)) (enum.symm v)
  have hroot : H o = 0 := by simp [H,o]
  have rise (y : Y) : H (parent y) = H (child y)+1 := by
    cases y <;> simp [H,parent,child,o]
  have different (y : Y) : child y ≠ parent y := by
    intro eq
    have h := rise y
    rw [eq] at h
    omega
  let edgeOf (y : Y) := Sym2.mk (child y) (parent y)
  have cinj : Function.Injective child := fun _ _ h => Sum.inr.inj (enum.injective h)
  have einj : Function.Injective edgeOf := by
    intro a b he
    rcases Sym2.eq_iff.mp he with ⟨same,_⟩ | ⟨swap,swapped⟩
    · exact cinj same
    · have ra := rise a
      have rb := rise b
      rw [swap,swapped] at ra
      omega
  let G := SimpleGraph.fromEdgeSet (Set.range edgeOf)
  have link (y : Y) : G.Adj (child y) (parent y) :=
    (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨y,rfl⟩,different y⟩
  have adjacent {a b : Fin N} (adj : G.Adj a b) :
      ∃ y, (child y=a ∧ parent y=b) ∨ (child y=b ∧ parent y=a) := by
    obtain ⟨y,eq⟩ := ((SimpleGraph.fromEdgeSet_adj _).mp adj).1
    exact ⟨y,Sym2.eq_iff.mp eq⟩
  have proper (a b : Fin N) (adj : G.Adj a b) : |H a-H b| = 1 := by
    obtain ⟨y,p | p⟩ := adjacent adj
    · rw [←p.1,←p.2,rise]; simp
    · rw [←p.1,←p.2,rise]; simp
  have near (v : Fin N) : ∃ w : G.Walk o v, w.length ≤ 2 := by
    obtain ⟨x,rfl⟩ := enum.surjective v
    rcases x with _ | i | e
    · exact ⟨.nil,by simp⟩
    · exact ⟨.cons (link (.inl i)).symm .nil,by change 1 ≤ 2; decide⟩
    · exact ⟨.cons (link (.inl (other e))).symm (.cons (link (.inr e)).symm .nil),by change 2 ≤ 2; decide⟩
  have connected : G.Connected := by
    letI : Nonempty (Fin N) := ⟨o⟩
    exact ⟨fun x y => (near x).choose.reachable.symm.trans (near y).choose.reachable⟩
  have edgeSet : G.edgeFinset = Finset.univ.image edgeOf := by
    ext s
    obtain ⟨x,y⟩ := s
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨z, eq⟩ := ((SimpleGraph.fromEdgeSet_adj _).mp h).1
      exact ⟨z,Finset.mem_univ z,eq⟩
    · rintro ⟨z,_,hz⟩
      rcases Sym2.eq_iff.mp hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact link z
      · exact (link z).symm
  have isTree : G.IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨connected,?_⟩
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, edgeSet,
      Finset.card_image_of_injective _ einj]
    simp [Y, N, Nat.card_eq_fintype_card, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]
  let bundle (i : Fin m) := (Finset.univ.filter (fun y : Y => lab y = i)).image edgeOf
  have belongs (i : Fin m) (y : Y) : edgeOf y ∈ bundle i ↔ lab y = i := by
    simp [bundle,einj.eq_iff]
  have bounded (i : Fin m) : bundle i ⊆ G.edgeFinset ∧ (bundle i).card ≤ cap i := by
    refine ⟨?_,?_⟩
    · rw [edgeSet]
      exact Finset.image_mono edgeOf (Finset.filter_subset _ _)
    · rw [show (bundle i).card = (Finset.univ.filter (fun y : Y => lab y = i)).card from
          Finset.card_image_of_injective _ einj]
      have fi := allowed_fiber (c:=fun j => cap j-1) assign inj (fun e => (slots e).2) i
      have one := minCap i
      have fibers : (Finset.univ.filter (fun y : Y => lab y=i)).card =
          1 + (Finset.univ.filter (fun e : ↥E => charge e=i)).card := by
        have oneSlot : (∑ a : Fin m, if a=i then (1:ℕ) else 0) = 1 := by
          rw [← filter_sum Finset.univ (fun a => a=i)]
          have single : (Finset.univ.filter (fun a : Fin m => a=i)) = {i} := by ext; simp
          simp [single]
        rw [filter_sum Finset.univ (fun y : Y => lab y=i),
          filter_sum Finset.univ (fun e : ↥E => charge e=i)]
        rw [Fintype.sum_sum_type]
        change (∑ a : Fin m, if a=i then (1:ℕ) else 0) + _ = 1 + _
        rw [oneSlot]
        rfl
      rw [fibers]
      change (Finset.univ.filter (fun e : ↥E => charge e=i)).card ≤ cap i-1 at fi
      omega
  have separate (i j : Fin m) (ne : i ≠ j) : Disjoint (bundle i) (bundle j) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
    exact ne (((Finset.mem_filter.mp hy).2).symm.trans ((belongs j y).mp ht))
  refine ⟨G,H,o,bundle,isTree,hroot,fun v => (G.dist_le (near v).choose).trans (near v).choose_spec,
    proper,fun i => ⟨fun _ ha => SimpleGraph.mem_edgeFinset.mp ((bounded i).1 ha),(bounded i).2⟩,separate,?_⟩
  intro A
  let J := switches G bundle A
  have keep (y : Y) : J.Adj (child y) (parent y) ↔ lab y ∈ A := by
    change (G.deleteEdges _).Adj _ _ ↔ _
    rw [SimpleGraph.deleteEdges_adj, and_iff_right (link y)]
    constructor
    · intro clean
      by_contra outside
      exact clean ⟨lab y, outside, (belongs (lab y) y).2 rfl⟩
    · intro inside
      rintro ⟨i,missed,hi⟩
      exact missed (((belongs i y).1 hi) ▸ inside)
  let S (v : Fin N) : Finset (Fin m) := Sum.elim (fun _ => ∅)
    (Sum.elim (fun i => {i}) (fun e : ↥E => e.val)) (enum.symm v)
  have rootS : S o = ∅ := by simp [S,o]
  have extendS (y : Y) : S (child y) = insert (lab y) (S (parent y)) := by
    cases y with
    | inl i => simp [S,child,parent,lab,o]
    | inr e => simpa [S,child,parent,lab] using endpoints e
  have step (y : Y) (h : descends J H o (parent y)) (inA : lab y ∈ A) :
      descends J H o (child y) :=
    h.tail ⟨((keep y).mpr inA).symm,by have := rise y; omega⟩
  have charac (v : Fin N) : descends J H o v ↔ S v ⊆ A := by
    constructor
    · intro hv
      induction hv with
      | refl => simp [rootS]
      | @tail u v _ edge ih =>
        obtain ⟨adj,lt⟩ := edge
        obtain ⟨y,⟨c,p⟩ | ⟨c,p⟩⟩ := adjacent (SimpleGraph.deleteEdges_adj.mp adj).1
        · have h := rise y
          rw [c,p] at h
          omega
        · rw [←c, extendS, Finset.insert_subset_iff]
          refine ⟨(keep y).mp ?_, by simpa [p] using ih⟩
          simpa [c,p] using adj.symm
    · intro h
      obtain ⟨x,rfl⟩ := enum.surjective v
      rcases x with _ | i | e
      · exact .refl
      · exact step (.inl i) .refl (by simpa [lab,S] using h)
      · have both : charge e ∈ A ∧ other e ∈ A := by simpa [S,endpoints e,Finset.insert_subset_iff] using h
        exact step (.inr e) (step (.inl (other e)) .refl both.2) both.1
  have count : active J H o = Finset.univ.filter (fun v => S v ⊆ A) := by
    ext v
    simp [mem_active,charac]
  change (active J H o).card = _
  rw [count, filter_sum Finset.univ (fun v => S v ⊆ A), ← Equiv.sum_comp enum]
  change (∑ v : Unit ⊕ (Fin m ⊕ ↥E), if S (enum v) ⊆ A then (1:ℕ) else 0) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [S,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Finset.empty_subset,if_true,
    Finset.singleton_subset_iff]
  have sing : (∑ i : Fin m, if i∈A then (1:ℕ) else 0) = A.card := by
    rw [← filter_sum Finset.univ (fun i => i∈A)]
    simp
  have edges : (∑ e : ↥E, if e.val ⊆ A then (1:ℕ) else 0) = (E.filter (fun e => e⊆A)).card := by
    change (∑ e ∈ E.attach, if e.val ⊆ A then (1:ℕ) else 0) = _
    rw [Finset.sum_attach E (fun e => if e ⊆ A then (1:ℕ) else 0)]
    exact (filter_sum E (fun e => e⊆A)).symm
  rw [sing,edges]
  simp [Nat.add_assoc]

theorem raw_iff {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o : Fin n) (b : ℕ) :
    (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
     let off := fun (u : List (Fin n × Bool)) (t : ℕ) (v : Fin n) =>
       ((u.take t).map (fun a => if a.1=v then (if a.2 then (1:ℤ) else -1) else 0)).sum
     ∃ u : List (Fin n × Bool), u.length ≤ b ∧
       (∀ t ≤ u.length, ∀ v z, G.Adj v z →
         (H v+2*off u t v)%3 ≠ (H z+2*off u t z)%3) ∧
       (u.filter (fun a => a.1 == o)).map Prod.snd = [true]) ↔ positive G H o b := by
  constructor <;> rintro ⟨u,len,ok,obs⟩ <;> refine ⟨u,len,?_,obs⟩ <;>
    intro t ht x y adj <;> have eq := ok t ht x y adj
  · unfold offset
    convert! eq using 12 <;> first | apply Subsingleton.elim | rfl
  · unfold offset at eq
    convert! eq using 12 <;> first | apply Subsingleton.elim | rfl

theorem power_sums {X : Type*} [DecidableEq X] (f g : Finset X → ℕ)
    (eqn : ∀ A : Finset X, ∑ U ∈ A.powerset, f U = ∑ U ∈ A.powerset, g U) :
    ∀ A, f A = g A := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hmem : A ∈ A.powerset := Finset.mem_powerset.mpr (by rfl)
    have full := eqn A
    rw [← Finset.sum_erase_add A.powerset f hmem, ← Finset.sum_erase_add A.powerset g hmem] at full
    have rest : ∑ U ∈ A.powerset.erase A, f U = ∑ U ∈ A.powerset.erase A, g U := by
      apply Finset.sum_congr rfl
      intro U hU
      have h := Finset.mem_erase.mp hU
      exact ih U (ssubset_of_subset_of_ne (Finset.mem_powerset.mp h.2) h.1)
    omega

theorem distinct_signatures {m : ℕ} {V : Type*} [DecidableEq V] (D : Finset V)
    (sig : V → Finset (Fin m)) (E : Finset (Finset (Fin m))) (two : ∀ e ∈ E, e.card = 2)
    (count : ∀ A : Finset (Fin m), (D.filter (fun v => sig v ⊆ A)).card =
      1 + A.card + (E.filter (fun e => e ⊆ A)).card) : Set.InjOn sig D := by
  classical
  let T := Unit ⊕ (Fin m ⊕ ↥E)
  let tag : T → Finset (Fin m) := Sum.elim (fun _ => ∅)
    (Sum.elim (fun i => {i}) (fun e : ↥E => e.val))
  have sizeEdge (e : ↥E) : e.val.card = 2 := two e e.property
  have injective : Function.Injective tag := by
    intro a b h
    have sizes := congrArg Finset.card h
    rcases a with a | a | a <;> rcases b with b | b | b <;>
      simp [tag,sizeEdge] at h sizes ⊢
    all_goals first | subst b; rfl | simp_all | exact Subtype.ext h
  have expected (A : Finset (Fin m)) : (Finset.univ.filter (fun x : T => tag x ⊆ A)).card =
      1 + A.card + (E.filter (fun e => e ⊆ A)).card := by
    rw [filter_sum Finset.univ (fun x : T => tag x ⊆ A), Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [tag,Sum.elim_inl,Sum.elim_inr,Finset.empty_subset,ite_true,Finset.singleton_subset_iff]
    have sing : (∑ i : Fin m, if i∈A then (1:ℕ) else 0) = A.card := by
      rw [← filter_sum Finset.univ (fun i => i∈A)]
      simp
    have edges : (∑ e : ↥E, if e.val ⊆ A then (1:ℕ) else 0) = (E.filter (fun e => e⊆A)).card := by
      change (∑ e ∈ E.attach, if e.val ⊆ A then (1:ℕ) else 0) = _
      rw [Finset.sum_attach E (fun e => if e ⊆ A then (1:ℕ) else 0)]
      exact (filter_sum E (fun e => e⊆A)).symm
    rw [sing]
    change ((∑ _ : Unit, (1:ℕ)) + (A.card + ∑ e : ↥E, if e.val ⊆ A then (1:ℕ) else 0)) = _
    rw [edges]
    simp [Nat.add_assoc]
  let f (U : Finset (Fin m)) := (D.filter (fun v => sig v = U)).card
  let g (U : Finset (Fin m)) := (Finset.univ.filter (fun v : T => tag v = U)).card
  have same := power_sums f g (fun A => by
    unfold f g
    rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_card_fiberwise_eq_card_filter]
    simpa only [Finset.mem_powerset] using (count A).trans (expected A).symm)
  have atMost (U) : f U ≤ 1 := by
    rw [same]
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    exact injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  intro x hx y hy eq
  exact Finset.card_le_one_iff.mp (atMost (sig x)) (Finset.mem_filter.mpr ⟨hx,rfl⟩)
    (Finset.mem_filter.mpr ⟨hy,eq.symm⟩)

noncomputable def route {V : Type*} {G : SimpleGraph V} (t : G.IsTree) (o v : V) : G.Walk o v :=
  (t.existsUnique_path o v).choose

theorem route_path {V : Type*} {G : SimpleGraph V} (t : G.IsTree) (o v : V) :
    (route t o v).IsPath := (t.existsUnique_path o v).choose_spec.1

theorem is_route {V : Type*} {G : SimpleGraph V} (t : G.IsTree) {o v : V} (p : G.Walk o v)
    (hp : p.IsPath) : p = route t o v := (t.existsUnique_path o v).choose_spec.2 p hp

theorem lowest {V : Type*} {G : SimpleGraph V} (t : G.IsTree) {H : V → ℤ} {o v : V}
    (h : descends G H o v) : ∀ z ∈ (route t o v).support, H v ≤ H z := by
  induction h with
  | refl =>
    rw [← is_route t (.nil : G.Walk o o) (by simp)]
    simp
  | @tail u v _ step ih =>
    obtain ⟨adj,lt⟩ := step
    have outside : v ∉ (route t o u).support := fun member => (not_le_of_gt lt) (ih v member)
    rw [← is_route t ((route t o u).concat adj) ((route_path t o u).concat outside adj),
      SimpleGraph.Walk.support_concat]
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact lt.le.trans (ih z hz)
    · simpa using le_of_eq (congrArg H (List.mem_singleton.mp hz).symm)

noncomputable def marks {m : ℕ} {V : Type*} {G : SimpleGraph V} (t : G.IsTree)
    (B : Fin m → Finset (Sym2 V)) (o v : V) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i => ∃ e ∈ (route t o v).edges, e ∈ B i

noncomputable def onEdge {m : ℕ} {V : Type*} (B : Fin m → Finset (Sym2 V)) (e : Sym2 V) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i => e ∈ B i

theorem marks_root {m : ℕ} {V : Type*} {G : SimpleGraph V} (t : G.IsTree)
    (B : Fin m → Finset (Sym2 V)) (o : V) : marks t B o o = ∅ := by
  classical
  simp [marks, ← is_route t (.nil : G.Walk o o) (by simp)]

theorem marks_step {m : ℕ} {V : Type*} {G : SimpleGraph V} (t : G.IsTree)
    (B : Fin m → Finset (Sym2 V)) {H : V → ℤ} {o u v : V}
    (h : descends G H o u) (adj : G.Adj u v) (lt : H v < H u) :
    marks t B o v = marks t B o u ∪ onEdge B (Sym2.mk u v) := by
  classical
  have outside : v ∉ (route t o u).support := fun member => (not_le_of_gt lt) (lowest t h v member)
  have walk := is_route t ((route t o u).concat adj) ((route_path t o u).concat outside adj)
  ext i
  simp only [marks,onEdge,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,← walk,
    SimpleGraph.Walk.edges_concat,List.concat_eq_append,List.mem_append,List.mem_singleton]
  aesop

theorem surviving {m n : ℕ} {G : SimpleGraph (Fin n)} (t : G.IsTree)
    (B : Fin m → Finset (Sym2 (Fin n))) (A : Finset (Fin m)) (H : Fin n → ℤ) (o v : Fin n) :
    descends (switches G B A) H o v ↔ descends G H o v ∧ marks t B o v ⊆ A := by
  classical
  constructor
  · intro h
    induction h with
    | refl => exact ⟨.refl,by simp [marks_root]⟩
    | @tail u v _ step ih =>
      obtain ⟨adj,lt⟩ := step
      obtain ⟨original,retained⟩ := SimpleGraph.deleteEdges_adj.mp adj
      refine ⟨ih.1.tail ⟨original,lt⟩,?_⟩
      rw [marks_step t B ih.1 original lt, Finset.union_subset_iff]
      refine ⟨ih.2,?_⟩
      intro i hi
      by_contra off
      exact retained ⟨i,off,by simpa [onEdge] using hi⟩
  · rintro ⟨h,allow⟩
    induction h with
    | refl => exact .refl
    | @tail u v h step ih =>
      obtain ⟨adj,lt⟩ := step
      rw [marks_step t B h adj lt,Finset.union_subset_iff] at allow
      refine (ih allow.1).tail ⟨SimpleGraph.deleteEdges_adj.mpr ⟨adj,?_⟩, lt⟩
      rintro ⟨i,off,hit⟩
      exact off (allow.2 (by simpa [onEdge] using hit))

theorem capacities {m N r : ℕ} {E : Finset (Finset (Fin m))} {cap : Fin m → ℕ}
    (two : ∀ e ∈ E, e.card = 2) (fit : model E cap N r) :
    (∀ i, 1 ≤ cap i) ∧ ∀ U : Finset (Fin m),
      (E.filter (fun e => e ⊆ U)).card ≤ ∑ i ∈ U, (cap i - 1) := by
  classical
  obtain ⟨G,H,o,B,tree,_,_,_,lim,_,counts⟩ := fit
  let D := active G H o
  let sig := marks tree B o
  have observed (U : Finset (Fin m)) :
      active (switches G B U) H o = D.filter (fun v => sig v ⊆ U) := by
    ext v
    simp only [D,sig,Finset.mem_filter,mem_active,surviving tree B U]
  have balance (U : Finset (Fin m)) : (D.filter (fun v => sig v ⊆ U)).card =
      1 + U.card + (E.filter (fun e => e ⊆ U)).card := by
    rw [← observed U]
    exact counts U
  have unique := distinct_signatures D sig E two balance
  have total (U : Finset (Fin m)) :
      U.card + (E.filter (fun e => e ⊆ U)).card ≤ ∑ i ∈ U, cap i := by
    let C := active (switches G B U) H o
    have paid {v : Fin N} (hv : v ∈ C.erase o) :
        ∃ z : Fin N, H v < H z ∧ Sym2.mk z v ∈ U.biUnion B := by
      obtain ⟨notRoot,inC⟩ := Finset.mem_erase.mp hv
      obtain ⟨d,allowed⟩ := (surviving tree B U H o v).mp ((mem_active _ _ _ _).mp inC)
      cases d with
      | refl => exact False.elim (notRoot rfl)
      | @tail z v prev last =>
        obtain ⟨adj,lt⟩ := last
        have eqStep := marks_step tree B prev adj lt
        have full : descends G H o v := prev.tail ⟨adj,lt⟩
        have marked : (onEdge B (Sym2.mk z v)).Nonempty := by
          apply Finset.nonempty_iff_ne_empty.mpr
          intro empty
          have same : marks tree B o z = marks tree B o v := by rw [eqStep,empty,Finset.union_empty]
          have zv := unique ((mem_active _ _ _ _).mpr prev) ((mem_active _ _ _ _).mpr full) same
          exact (ne_of_lt lt) (congrArg H zv.symm)
        obtain ⟨i,hi⟩ := marked
        have inU : i ∈ U := allowed (eqStep ▸ Finset.mem_union_right _ hi)
        exact ⟨z,lt,Finset.mem_biUnion.mpr ⟨i,inU,by simpa [onEdge] using hi⟩⟩
    choose parent lower marked using fun v : ↥(C.erase o) => paid v.property
    let f (v : ↥(C.erase o)) : ↥(U.biUnion B) := ⟨Sym2.mk (parent v) v.val,marked v⟩
    have injective : Function.Injective f := by
      intro a b eq
      have pair : Sym2.mk (parent a) a.val = Sym2.mk (parent b) b.val := congrArg Subtype.val eq
      rcases Sym2.eq_iff.mp pair with ⟨_,same⟩ | ⟨ab,ba⟩
      · exact Subtype.ext same
      · have la := lower a
        have lb := lower b
        rw [ab] at la
        rw [←ba] at lb
        omega
    have small : (C.erase o).card ≤ (U.biUnion B).card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f injective
    have capBound : (U.biUnion B).card ≤ ∑ i ∈ U, cap i :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => (lim i).2))
    have rootIn : o ∈ C := (mem_active _ _ _ _).mpr .refl
    have erased := Finset.card_erase_add_one rootIn
    have cardC : C.card = 1 + U.card + (E.filter (fun e => e ⊆ U)).card := counts U
    omega
  have minimum (i : Fin m) : 1 ≤ cap i := by
    have h := total {i}
    simp only [Finset.card_singleton,Finset.sum_singleton] at h
    omega
  refine ⟨minimum,?_⟩
  intro U
  have decomposition : ∑ i ∈ U, cap i = U.card + ∑ i ∈ U, (cap i-1) := by
    calc
      ∑ i ∈ U, cap i = ∑ i ∈ U, (1+(cap i-1)) :=
        Finset.sum_congr rfl (fun i _ => by have := minimum i; omega)
      _ = _ := by simp [Finset.sum_add_distrib]
  have h := total U
  rw [decomposition] at h
  omega

end PEqualNP.Outside.L_pcx_656_aux

open PEqualNP.Outside.L_pcx_656_aux in
theorem PEqualNP.Outside.L_pcx_656 : (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ m : ℕ, let X := Fin m
  ∀ (E : Finset (Finset X)) (cap : X → ℕ), (∀ e ∈ E, e.card = 2) →
    let inside := fun A : Finset X => (E.filter (fun e => e ⊆ A)).card
    let K := 1 + m + E.card
    let fits := fun (N r : ℕ) =>
      let V := Fin N
      ∃ (G : SimpleGraph V) (H : V → ℤ) (o : V) (bundle : X → Finset (Sym2 V)),
        G.IsTree ∧ H o = 0 ∧ (∀ v, G.dist o v ≤ r) ∧
        (∀ v z, G.Adj v z → |H v - H z| = 1) ∧
        (∀ i, bundle i ⊆ G.edgeFinset ∧ (bundle i).card ≤ cap i) ∧
        (∀ i j, i ≠ j → Disjoint (bundle i) (bundle j)) ∧
        let off := fun (u : List (V × Bool)) (t : ℕ) (v : V) =>
          ((u.take t).map (fun a => if a.1 = v then (if a.2 then (1 : ℤ) else -1) else 0)).sum
        ∀ (A : Finset X) (b : ℕ),
          let J := G.deleteEdges {a | ∃ i : X, i ∉ A ∧ a ∈ bundle i}
          (∃ u : List (V × Bool), u.length ≤ b ∧
            (∀ t ≤ u.length, ∀ v z, J.Adj v z →
              (H v + 2 * off u t v) % 3 ≠ (H z + 2 * off u t z) % 3) ∧
            (u.filter (fun a => a.1 == o)).map Prod.snd = [true]) ↔
          1 + A.card + inside A ≤ b
    let feasible := (∀ i, 1 ≤ cap i) ∧ ∀ U : Finset X,
      inside U ≤ U.sum (fun i => cap i - 1)
    ((∃ N r, fits N r) ↔ feasible) ∧ (feasible → fits K 2) ∧
      ∀ N r, fits N r → K ≤ N) := by
  classical
  intro m X E cap edgeCard inside K fits feasible
  have tally (A : Finset X) : inside A = (E.filter (fun e => e ⊆ A)).card := by
    apply congrArg Finset.card
    ext e
    simp
  have bridge (N r : ℕ) : fits N r ↔ model E cap N r := by
    constructor
    · rintro ⟨G,H,o,B,t,h0,rad,proper,lim,disj,tests⟩
      refine ⟨G,H,o,B,t,h0,rad,proper,fun i => ⟨fun e he => SimpleGraph.mem_edgeFinset.mp ((lim i).1 he),
          (lim i).2⟩,disj,?_⟩
      intro A
      let F := switches G B A
      have good (x y) (adj : F.Adj x y) := proper x y (SimpleGraph.deleteEdges_adj.mp adj).1
      have values (b : ℕ) : (active F H o).card ≤ b ↔ 1 + A.card + inside A ≤ b :=
        (price_iff good b).symm.trans ((raw_iff F H o b).symm.trans (tests A b))
      have equal := le_antisymm ((values _).mpr le_rfl) ((values _).mp le_rfl)
      rw [tally] at equal
      exact equal
    · rintro ⟨G,H,o,B,t,h0,rad,proper,lim,disj,counts⟩
      refine ⟨G,H,o,B,t,h0,rad,proper,fun i => ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr ((lim i).1 e he),
          (lim i).2⟩,disj,?_⟩
      intro off A b
      let F := switches G B A
      have good (x y) (adj : F.Adj x y) := proper x y (SimpleGraph.deleteEdges_adj.mp adj).1
      have bound := (raw_iff F H o b).trans (price_iff good b)
      have count : (active F H o).card = 1 + A.card + inside A := by rw [tally]; exact counts A
      rw [count] at bound
      exact bound
  have builds (h : feasible) : fits K 2 := (bridge K 2).mpr (construct E cap edgeCard h.1
    (fun A => by rw [← tally]; exact h.2 A))
  refine ⟨⟨?_,fun h => ⟨K,2,builds h⟩⟩, builds, ?_⟩
  · rintro ⟨N,r,h⟩
    obtain ⟨minimum,budgets⟩ := capacities edgeCard ((bridge N r).mp h)
    exact ⟨minimum, fun U => by rw [tally]; exact budgets U⟩
  · intro N r fit
    obtain ⟨G,H,o,B,_,_,_,_,_,_,counts⟩ := (bridge N r).mp fit
    have bound := (active (switches G B Finset.univ) H o).card_le_univ
    rw [counts Finset.univ] at bound
    simpa [K] using bound
