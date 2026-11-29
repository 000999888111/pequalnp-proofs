import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3110_aux

open Classical

def Essential {V : Type} (q : Nat) (H : SimpleGraph V) : Prop :=
  (∃ f : V → Fin q, ∀ x y, H.Adj x y → f x ≠ f y) ∧
  ∀ x y, H.Adj x y → ∃ f : V → Fin q, f x = f y ∧ ∀ u v, H.Adj u v →
    ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) → f u ≠ f v

def Shatter {V : Type} (q : Nat) (H : SimpleGraph V) : Prop :=
  ∀ S : SimpleGraph V, S ≤ H → ∃ G : SimpleGraph V,
    (∃ f : V → Fin q, ∀ x y, G.Adj x y → f x ≠ f y) ∧ ∀ x y, H.Adj x y →
      ((∃ f : V → Fin q, (∀ x y, G.Adj x y → f x ≠ f y) ∧ f x = f y) ↔ ¬ S.Adj x y)

lemma essential_of_shatter {V : Type} {q : Nat} {H : SimpleGraph V} (h : Shatter q H) :
    Essential q H := by
  constructor
  · obtain ⟨G, ⟨f, hf⟩, hG⟩ := h H le_rfl
    refine ⟨f, fun x y hxy hfe => ?_⟩
    exact ((hG x y hxy).mp ⟨f, hf, hfe⟩) hxy
  · intro x y hxy
    obtain ⟨G, _, hG⟩ := h (H.deleteEdges {s(x, y)}) (SimpleGraph.deleteEdges_le _)
    have hns : ¬ (H.deleteEdges {s(x, y)}).Adj x y := by simp
    obtain ⟨f, hf, hfe⟩ := (hG x y hxy).mpr hns
    refine ⟨f, hfe, fun u v huv hne hfuv => ?_⟩
    have hS : (H.deleteEdges {s(x, y)}).Adj u v := by
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      exact ⟨huv, hne⟩
    exact ((hG u v huv).mp ⟨f, hf, hfuv⟩) hS

lemma card_ne_fin (q : Nat) (c : Fin q) : Fintype.card {d : Fin q // d ≠ c} = q - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

lemma essential_induce {V : Type} {q : Nat} {H : SimpleGraph V} (h : Essential q H) (x : V) :
    Essential (q - 1) (H.induce (H.neighborSet x)) := by
  have key : ∀ (f : V → Fin q), (∀ u ∈ H.neighborSet x, f u ≠ f x) →
      ∃ g : H.neighborSet x → Fin (q - 1), ∀ a b, g a = g b ↔ f a = f b := by
    intro f hf
    let φ := Fintype.equivFinOfCardEq (card_ne_fin q (f x))
    refine ⟨fun a => φ ⟨f a, hf a a.2⟩, fun a b => ⟨fun hab => ?_, fun hab => ?_⟩⟩
    · have := φ.injective hab
      exact congrArg Subtype.val this
    · exact congrArg φ (Subtype.ext hab)
  constructor
  · obtain ⟨f, hf⟩ := h.1
    obtain ⟨g, hg⟩ := key f (fun u hu => (hf x u hu).symm)
    exact ⟨g, fun a b hab heq => hf a b (by simpa using hab) ((hg a b).mp heq)⟩
  · intro a b hab
    have hab' : H.Adj a b := by simpa using hab
    obtain ⟨f, hfe, hf⟩ := h.2 a b hab'
    have hx : ∀ u ∈ H.neighborSet x, f u ≠ f x := by
      intro u hu
      have hxa : x ≠ a := H.ne_of_adj a.2
      have hxb : x ≠ b := H.ne_of_adj b.2
      exact (hf x u hu (by tauto)).symm
    obtain ⟨g, hg⟩ := key f hx
    refine ⟨g, (hg a b).mpr hfe, fun u v huv hne heq => ?_⟩
    have huv' : H.Adj u v := by simpa using huv
    refine hf u v huv' ?_ ((hg u v).mp heq)
    intro hc
    apply hne
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
    · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩

lemma walk_parity {V : Type} {G : SimpleGraph V} (f : V → Fin 2)
    (hf : ∀ a b, G.Adj a b → f a ≠ f b) {u v : V} (p : G.Walk u v) :
    (f u = f v ↔ Even p.length) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    have key : ∀ a b c : Fin 2, a ≠ b → (a = c ↔ ¬ b = c) := by decide
    exact key _ _ _ (hf _ _ h)

lemma acyclic_of_essential_two {V : Type} {H : SimpleGraph V} (h : Essential 2 H) :
    H.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro x y hxy
  rw [SimpleGraph.isBridge_iff]
  intro hr
  obtain ⟨p⟩ := hr
  obtain ⟨g, hg⟩ := h.1
  obtain ⟨f, hfe, hf⟩ := h.2 x y hxy
  have hf' : ∀ a b, (H.deleteEdges {s(x, y)}).Adj a b → f a ≠ f b := by
    intro a b hab
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
    exact hf a b hab.1 hab.2
  have hg' : ∀ a b, (H.deleteEdges {s(x, y)}).Adj a b → g a ≠ g b := by
    intro a b hab
    rw [SimpleGraph.deleteEdges_adj] at hab
    exact hg a b hab.1
  have h1 := (walk_parity f hf' p).mp hfe
  exact (fun he => hg x y hxy ((walk_parity g hg' p).mpr he)) h1

lemma ncard_eq_card {V : Type} [Fintype V] (H : SimpleGraph V) :
    H.edgeSet.ncard = H.edgeFinset.card := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

lemma base_bound {V : Type} [Fintype V] (H : SimpleGraph V) (h : Essential 2 H) :
    H.edgeSet.ncard ≤ Fintype.card V := by
  have hac := acyclic_of_essential_two h
  rcases isEmpty_or_nonempty V with hV | hV
  · have : H.edgeSet = ∅ := by
      ext e; induction e using Sym2.ind with
      | h a b => exact (hV.false a).elim
    rw [this, Set.ncard_empty]; exact Nat.zero_le _
  · have := hac.ncard_edgeSet_add_one_le_card
    rw [Nat.card_eq_fintype_card] at this
    omega

lemma sum_nbr_swap {V : Type} [Fintype V] (H : SimpleGraph V) (g : V → Nat) :
    ∑ x, ∑ y ∈ H.neighborFinset x, g y = ∑ y, H.degree y * g y := by
  have h1 : ∀ x, ∑ y ∈ H.neighborFinset x, g y = ∑ y, if H.Adj x y then g y else 0 := by
    intro x
    rw [← Finset.sum_filter]
    congr 1
    ext y; simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 2
  ext x; simp [H.adj_comm]

lemma induce_degree_sum {V : Type} [Fintype V] (H : SimpleGraph V) (x : V) :
    ∑ y ∈ H.neighborFinset x, (H.neighborFinset x ∩ H.neighborFinset y).card =
      2 * (H.induce (H.neighborSet x)).edgeSet.ncard := by
  rw [ncard_eq_card, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [Finset.sum_subtype (H.neighborFinset x) (p := fun y => y ∈ H.neighborSet x)
    (fun y => by simp)]
  apply Finset.sum_congr rfl
  intro w _
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext y
  constructor
  · intro hy
    rcases Finset.mem_inter.mp hy with ⟨h1, h2⟩
    rw [SimpleGraph.mem_neighborFinset] at h1 h2
    refine Finset.mem_map.mpr ⟨⟨y, h1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, rfl⟩
    simpa using h2
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨w', hw', rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hw'
    refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr w'.2,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_⟩
    simpa using hw'

lemma edge_bound (q : Nat) (hq : 2 ≤ q) : ∀ (V : Type) [Fintype V] (H : SimpleGraph V),
    Essential q H →
    2 * (q - 1) * H.edgeSet.ncard ≤ (q - 2) * (Fintype.card V) ^ 2 + 2 * Fintype.card V := by
  induction q, hq using Nat.le_induction with
  | base =>
    intro V _ H h
    have := base_bound H h
    simp; omega
  | succ q hq ih =>
    intro V _ H h
    set n := Fintype.card V
    set E := H.edgeSet.ncard
    let d : V → Nat := fun v => H.degree v
    let ex : V → Nat := fun x => (H.induce (H.neighborSet x)).edgeSet.ncard
    have hsum_d : ∑ v, d v = 2 * E := by
      simp only [d, E, ncard_eq_card]
      exact SimpleGraph.sum_degrees_eq_twice_card_edges H
    have hih : ∀ x, 2 * (q - 1) * ex x ≤ (q - 2) * (d x) ^ 2 + 2 * d x := by
      intro x
      have hx := ih (H.neighborSet x) (H.induce (H.neighborSet x))
        (by simpa using essential_induce h x)
      have hc : Fintype.card (H.neighborSet x) = d x := SimpleGraph.card_neighborSet_eq_degree H x
      simpa [ex, hc] using hx
    have hpair : ∀ x, ∑ y ∈ H.neighborFinset x, (d x + d y) ≤
        ∑ y ∈ H.neighborFinset x, (n + (H.neighborFinset x ∩ H.neighborFinset y).card) := by
      intro x
      apply Finset.sum_le_sum
      intro y _
      have h1 := Finset.card_union_add_card_inter (H.neighborFinset x) (H.neighborFinset y)
      have h2 : (H.neighborFinset x ∪ H.neighborFinset y).card ≤ n := Finset.card_le_univ _
      simp only [d, ← SimpleGraph.card_neighborFinset_eq_degree]
      omega
    have hL : ∑ x, ∑ y ∈ H.neighborFinset x, (d x + d y) = 2 * ∑ x, d x ^ 2 := by
      have e1 : ∀ x, ∑ y ∈ H.neighborFinset x, (d x + d y) =
          d x * d x + ∑ y ∈ H.neighborFinset x, d y := by
        intro x
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          SimpleGraph.card_neighborFinset_eq_degree]
      simp_rw [e1]
      rw [Finset.sum_add_distrib, sum_nbr_swap H d, two_mul]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;> simp [d, sq]
    have hR : ∑ x, ∑ y ∈ H.neighborFinset x, (n + (H.neighborFinset x ∩ H.neighborFinset y).card)
        = n * (2 * E) + 2 * ∑ x, ex x := by
      simp_rw [Finset.sum_add_distrib, induce_degree_sum]
      simp only [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have : ∑ i, H.degree i = 2 * E := hsum_d
      rw [this]; ring
    have hD : ∑ x, d x ^ 2 ≤ n * E + ∑ x, ex x := by
      have := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpair x)
      rw [hL, hR] at this
      linarith
    have hEx : 2 * (q - 1) * ∑ x, ex x ≤ (q - 2) * ∑ x, d x ^ 2 + 2 * (2 * E) := by
      rw [← hsum_d, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun x _ => hih x)
    have hCS : (∑ v, d v) ^ 2 ≤ n * ∑ v, d v ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d)
      simpa [n] using this
    rw [hsum_d] at hCS
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
    simp only [show k + 2 + 1 - 1 = k + 2 by omega, show k + 2 + 1 - 2 = k + 1 by omega]
    simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at hEx
    set D := ∑ x, d x ^ 2
    set X := ∑ x, ex x
    have hqD : (k + 2) * D ≤ 2 * (k + 1) * n * E + 4 * E := by nlinarith
    rcases Nat.eq_zero_or_pos E with hE | hE
    · rw [hE]; simp
    · have h4 : 2 * E * (2 * (k + 2) * E) ≤ 2 * E * ((k + 1) * n ^ 2 + 2 * n) := by
        have : (2 * E) ^ 2 * (k + 2) ≤ n * ((k + 2) * D) := by nlinarith
        nlinarith
      exact Nat.le_of_mul_le_mul_left h4 (by omega)

lemma count_same (r v : Nat) (hr : 0 < r) :
    ((Finset.range v).filter (fun u => u % r = v % r)).card = v / r := by
  have h : (Finset.range v).filter (fun u => u % r = v % r) =
      (Finset.range (v / r)).image (fun k => v % r + r * k) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hu, he⟩
      refine ⟨u / r, ?_, ?_⟩
      · have h1 := Nat.div_add_mod u r
        have h2 := Nat.div_add_mod v r
        have : r * (u / r) < r * (v / r) := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      · have h1 := Nat.div_add_mod u r
        omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, ?_⟩
      · have h2 := Nat.div_add_mod v r
        have : r * k < r * (v / r) := Nat.mul_lt_mul_of_pos_left hk hr
        omega
      · rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  rw [h, Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  have : r * a = r * b := by simpa using hab
  exact Nat.eq_of_mul_eq_mul_left hr this

lemma sumF (r n : Nat) (hr : 0 < r) :
    ∑ v ∈ Finset.range n, v / r =
      (r - n % r) * (n / r).choose 2 + (n % r) * (n / r + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hc : ∀ t : Nat, (t + 1).choose 2 = t.choose 2 + t := by
      intro t
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    have h1 := Nat.div_add_mod n r
    have h2 := Nat.mod_lt n hr
    set t := n / r
    set a := n % r
    by_cases ha : a + 1 < r
    · have e1 : (n + 1) % r = a + 1 := by
        rw [← h1, show r * t + a + 1 = (a + 1) + r * t by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt ha]
      have e2 : (n + 1) / r = t := by
        rw [← h1, show r * t + a + 1 = (a + 1) + r * t by ring, Nat.add_mul_div_left _ _ hr,
          Nat.div_eq_of_lt ha, zero_add]
      rw [e1, e2, hc t]
      obtain ⟨k, hk⟩ : ∃ k, r = a + 2 + k := ⟨r - (a + 2), by omega⟩
      rw [show r - a = k + 2 by omega, show r - (a + 1) = k + 1 by omega]
      ring
    · have hr' : r = a + 1 := by omega
      have e1 : (n + 1) % r = 0 := by
        rw [← h1, show r * t + a + 1 = r * (t + 1) by rw [hr']; ring, Nat.mul_mod_right]
      have e2 : (n + 1) / r = t + 1 := by
        rw [← h1, show r * t + a + 1 = r * (t + 1) by rw [hr']; ring,
          Nat.mul_div_cancel_left _ hr]
      rw [e1, e2, hc (t + 1), hc t, show r - a = 1 by omega, hr', Nat.sub_zero]
      ring

lemma Qcard (r n : Nat) (hr : 0 < r) :
    ((Finset.range n ×ˢ Finset.range n).filter
        (fun p : Nat × Nat => p.1 < p.2 ∧ p.1 % r ≠ p.2 % r)).card +
      ((r - n % r) * (n / r).choose 2 + (n % r) * (n / r + 1).choose 2) = n.choose 2 := by
  rw [← sumF r n hr]
  have hQ : ((Finset.range n ×ˢ Finset.range n).filter
        (fun p : Nat × Nat => p.1 < p.2 ∧ p.1 % r ≠ p.2 % r)).card =
      ∑ v ∈ Finset.range n, ((Finset.range v).filter (fun u => u % r ≠ v % r)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [Finset.card_filter, ← Finset.sum_filter, ← Finset.sum_filter]
    rw [Finset.mem_range] at hv
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h2, h3⟩
      exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨by omega, h2, h3⟩
  have hv : ∀ v, ((Finset.range v).filter (fun u => u % r ≠ v % r)).card + v / r = v := by
    intro v
    rw [← count_same r v hr, add_comm]
    have := Finset.card_filter_add_card_filter_not (s := Finset.range v)
      (fun u => u % r = v % r)
    simpa using this
  rw [hQ, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun v _ => hv v),
    Finset.sum_range_id, Nat.choose_two_right]

lemma edge_ncard (n r : Nat) (H : SimpleGraph (Fin n))
    (hH : ∀ u v, H.Adj u v ↔ u.val % r ≠ v.val % r) :
    H.edgeSet.ncard = ((Finset.range n ×ˢ Finset.range n).filter
        (fun p : Nat × Nat => p.1 < p.2 ∧ p.1 % r ≠ p.2 % r)).card := by
  let g : Sym2 (Fin n) → Nat × Nat := Sym2.lift ⟨fun a b => (min a.val b.val, max a.val b.val),
    fun a b => by simp [min_comm, max_comm]⟩
  have hinj : Function.Injective g := by
    intro e1 e2
    induction e1 using Sym2.ind with
    | h x y =>
      induction e2 using Sym2.ind with
      | h z w =>
        intro h
        simp only [g, Sym2.lift_mk, Prod.ext_iff] at h
        rw [Sym2.eq_iff]
        simp only [Fin.ext_iff]
        omega
  rw [← Set.ncard_image_of_injective _ hinj, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_range,
    Set.mem_image]
  constructor
  · rintro ⟨e, he, hg⟩
    induction e using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeSet, hH] at he
      simp only [g, Sym2.lift_mk, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      have hx := x.isLt
      have hy := y.isLt
      have hne : x.val ≠ y.val := fun h => he (by rw [h])
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]
        exact ⟨⟨hx, hy⟩, h, he⟩
      · rw [min_eq_right h.le, max_eq_left h.le]
        exact ⟨⟨hy, hx⟩, h, Ne.symm he⟩
  · rintro ⟨⟨ha, hb⟩, hab, hm⟩
    refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet, hH]
      exact hm
    · simp only [g, Sym2.lift_mk]
      rw [min_eq_left hab.le, max_eq_right hab.le]

lemma part2 (n q : Nat) (hq : 2 ≤ q) :
    ∃ H : SimpleGraph (Fin n),
      (∀ S : SimpleGraph (Fin n), S ≤ H → ∃ G : SimpleGraph (Fin n),
        (∃ f : Fin n → Fin q, ∀ x y, G.Adj x y → f x ≠ f y) ∧ ∀ x y, H.Adj x y →
          ((∃ f : Fin n → Fin q, (∀ a b, G.Adj a b → f a ≠ f b) ∧ f x = f y) ↔ ¬ S.Adj x y)) ∧
      (∀ u v : Fin n, H.Adj u v ↔ u.val % (q-1) ≠ v.val % (q-1)) ∧
      H.edgeSet.ncard + ((q-1) - n % (q-1)) * (n/(q-1)).choose 2 +
        (n % (q-1)) * (n/(q-1)+1).choose 2 = n.choose 2 := by
  have hr : 0 < q - 1 := by omega
  have hrq : q - 1 < q := by omega
  let H : SimpleGraph (Fin n) :=
    { Adj := fun u v => u.val % (q-1) ≠ v.val % (q-1)
      symm := ⟨fun u v h => Ne.symm h⟩
      loopless := ⟨fun u h => h rfl⟩ }
  refine ⟨H, ?_, fun u v => Iff.rfl, ?_⟩
  · intro S hS
    refine ⟨S, ⟨fun v => ⟨v.val % (q-1), lt_trans (Nat.mod_lt _ hr) hrq⟩, ?_⟩, ?_⟩
    · intro x y h he
      exact (hS h) (congrArg Fin.val he)
    · intro x y _
      constructor
      · rintro ⟨f, hf, hfe⟩ hSxy
        exact hf x y hSxy hfe
      · intro hn
        refine ⟨fun v => if v = x ∨ v = y then ⟨q-1, hrq⟩
          else ⟨v.val % (q-1), lt_trans (Nat.mod_lt _ hr) hrq⟩, ?_, by simp⟩
        intro a b hab
        have hab' := hS hab
        have h1 := Nat.mod_lt a.val hr
        have h2 := Nat.mod_lt b.val hr
        by_cases ha : a = x ∨ a = y <;> by_cases hb : b = x ∨ b = y
        · exfalso
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact S.ne_of_adj hab rfl
          · exact hn hab
          · exact hn hab.symm
          · exact S.ne_of_adj hab rfl
        · dsimp only
          rw [if_pos ha, if_neg hb]
          simp only [Ne, Fin.ext_iff]
          omega
        · dsimp only
          rw [if_neg ha, if_pos hb]
          simp only [Ne, Fin.ext_iff]
          omega
        · dsimp only
          rw [if_neg ha, if_neg hb]
          simp only [Ne, Fin.ext_iff]
          exact hab'
  · rw [edge_ncard n (q-1) H (fun u v => Iff.rfl)]
    have := Qcard (q-1) n hr
    omega

end PEqualNP.Outside.L_lib_3110_aux

open PEqualNP.Outside.L_lib_3110_aux in
theorem PEqualNP.Outside.L_lib_3110 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let proper := fun {V : Type} (G : SimpleGraph V) {q : Nat} (f : V → Fin q) =>
      ∀ x y, G.Adj x y → f x ≠ f y
    let shatter := fun (V : Type) (q : Nat) (H : SimpleGraph V) =>
      ∀ S : SimpleGraph V, S ≤ H → ∃ G : SimpleGraph V,
        (∃ f : V → Fin q, proper G f) ∧ ∀ x y, H.Adj x y →
          ((∃ f : V → Fin q, proper G f ∧ f x = f y) ↔ ¬ S.Adj x y)
    ∀ n q : Nat, 2 ≤ q →
      let r := q-1
      let t := n/r
      let a := n % r
      (∀ H : SimpleGraph (Fin n), shatter (Fin n) q H →
        2*r*H.edgeFinset.card ≤ (q-2)*n^2 + 2*n) ∧
      (∃ H : SimpleGraph (Fin n), shatter (Fin n) q H ∧
        (∀ u v : Fin n, H.Adj u v ↔ u.val % r ≠ v.val % r) ∧
        H.edgeFinset.card + (r-a)*t.choose 2 + a*(t+1).choose 2 = n.choose 2) := by
  intro proper shatter n q hq r t a
  refine ⟨fun H hsh => ?_, ?_⟩
  · have hE : Essential q H := essential_of_shatter hsh
    have hb := edge_bound q hq (Fin n) H hE
    rw [Fintype.card_fin] at hb
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    exact hb
  · obtain ⟨H, h1, h2, h3⟩ := part2 n q hq
    refine ⟨H, h1, h2, ?_⟩
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    exact h3
