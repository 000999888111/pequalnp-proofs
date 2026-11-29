import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3290

theorem greedy {V : Type} [Fintype V] (G : SimpleGraph V) (L : V → Finset (Fin 3)) (d : V → ℕ)
    (T : Finset V)
    (hT : ∀ v ∈ T, ∃ N : Finset V, (∀ w, G.Adj v w → w ∈ N) ∧ (N.card < (L v).card ∨
      (N.card ≤ (L v).card ∧ ∃ w, w ∈ N ∧ d w < d v))) :
    ∃ c : V → Fin 3, ∀ v ∈ T, c v ∈ L v ∧ ∀ u ∈ T, G.Adj v u → c v ≠ c u := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image T d hne
    obtain ⟨c, hc⟩ := ih (T.erase v) (Finset.erase_ssubset hv)
      (fun w hw => hT w (Finset.mem_of_mem_erase hw))
    obtain ⟨N, hN, hcase⟩ := hT v hv
    have hlt : ((N.filter (fun w => w ∈ T)).image c).card < (L v).card := by
      refine lt_of_le_of_lt Finset.card_image_le ?_
      rcases hcase with h | ⟨h, w, hw, hd⟩
      · exact lt_of_le_of_lt (Finset.card_filter_le _ _) h
      · refine lt_of_lt_of_le (Finset.card_lt_card ?_) h
        refine Finset.filter_ssubset.2 ⟨w, hw, fun hwT => ?_⟩
        have := hmin w hwT
        omega
    obtain ⟨a, haL, haN⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Function.update c v a, ?_⟩
    intro w hw
    by_cases hwv : w = v
    · subst hwv
      refine ⟨by simpa using haL, ?_⟩
      intro u hu huw
      have hne : u ≠ w := huw.ne'
      rw [Function.update_self, Function.update_of_ne hne]
      rintro rfl
      exact haN (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hN u huw, hu⟩, rfl⟩)
    · have h1 := hc w (Finset.mem_erase.2 ⟨hwv, hw⟩)
      rw [Function.update_of_ne hwv]
      refine ⟨h1.1, ?_⟩
      intro u hu huw
      by_cases huv : u = v
      · subst huv
        rw [Function.update_self]
        rintro rfl
        exact haN (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hN w huw.symm, hw⟩, rfl⟩)
      · rw [Function.update_of_ne huv]
        exact h1.2 u (Finset.mem_erase.2 ⟨huv, hu⟩) huw

def Good {V : Type} (G : SimpleGraph V) (K : Finset V) (Q : V → Prop) : Prop :=
  ∃ c : V → Fin 3, (∀ v ∈ K, ∀ u ∈ K, G.Adj v u → c v ≠ c u) ∧ ∀ v ∈ K, Q v → c v ≠ 0

structure Comp {V : Type} (G : SimpleGraph V) (nb : V → Finset V) (K : Finset V) : Prop where
  nbs : ∀ v w, w ∈ nb v ↔ G.Adj v w
  clo : ∀ v ∈ K, ∀ w, G.Adj v w → w ∈ K
  con : ∀ r ∈ K, ∃ d : V → ℕ, ∀ v ∈ K, v ≠ r → ∃ w, G.Adj v w ∧ d w < d v

theorem good_slack {V : Type} [Fintype V] {G : SimpleGraph V} {nb : V → Finset V} {K : Finset V}
    (hK : Comp G nb K) (Q : V → Prop) (h2 : ∀ v ∈ K, Q v → (nb v).card ≤ 2)
    (h3 : ∀ v ∈ K, (nb v).card ≤ 3) (r : V) (hr : r ∈ K)
    (hs : (Q r ∧ (nb r).card < 2) ∨ (¬ Q r ∧ (nb r).card < 3)) : Good G K Q := by
  classical
  obtain ⟨d, hd⟩ := hK.con r hr
  have hL1 : ∀ v, Q v → ((if Q v then {1,2} else Finset.univ : Finset (Fin 3))).card = 2 := by
    intro v hv; rw [if_pos hv]; decide
  have hL2 : ∀ v, ¬ Q v → ((if Q v then {1,2} else Finset.univ : Finset (Fin 3))).card = 3 := by
    intro v hv; rw [if_neg hv]; decide
  obtain ⟨c, hc⟩ := greedy G (fun v => if Q v then {1,2} else Finset.univ) d K (by
    intro v hv
    refine ⟨nb v, fun w hw => (hK.nbs v w).2 hw, ?_⟩
    by_cases hvr : v = r
    · subst hvr
      left
      rcases hs with ⟨a, b⟩ | ⟨a, b⟩
      · rw [hL1 v a]; exact b
      · rw [hL2 v a]; exact b
    · right
      obtain ⟨w, hw, hwd⟩ := hd v hv hvr
      refine ⟨?_, w, (hK.nbs v w).2 hw, hwd⟩
      by_cases hQ : Q v
      · rw [hL1 v hQ]; exact h2 v hv hQ
      · rw [hL2 v hQ]; exact h3 v hv)
  refine ⟨c, fun v hv u hu h => (hc v hv).2 u hu h, fun v hv hQ h0 => ?_⟩
  have := (hc v hv).1
  rw [if_pos hQ, h0] at this
  revert this; decide

theorem good_few {V : Type} [Fintype V] {G : SimpleGraph V} {K : Finset V}
    (Q : V → Prop) (hg : Good G K (fun _ => False)) (P : Finset V)
    (hP : ∀ v ∈ K, Q v → v ∈ P) (hc : P.card ≤ 2) : Good G K Q := by
  classical
  obtain ⟨c, h1, -⟩ := hg
  have : (P.image c).card < (Finset.univ : Finset (Fin 3)).card := by
    have := Finset.card_image_le (s := P) (f := c)
    simp; omega
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  refine ⟨fun v => Equiv.swap a 0 (c v), fun v hv u hu h e => h1 v hv u hu h
    ((Equiv.swap a 0).injective e), ?_⟩
  intro v hv hQ h0
  have : c v = a := by
    have h := congrArg (Equiv.swap a 0) h0
    simpa using h
  exact ha (Finset.mem_image.2 ⟨v, hP v hv hQ, this⟩)

theorem odd_cycle {V : Type} [Fintype V] {G : SimpleGraph V} {nb : V → Finset V} {K : Finset V}
    (hK : Comp G nb K) (x : V) (hx : x ∈ K) (h2 : ∀ v ∈ K, (nb v).card = 2)
    (hb : ¬ Good G K (fun _ => True)) : Odd K.card := by
  classical
  obtain ⟨d, hd⟩ := hK.con x hx
  obtain ⟨c, hc⟩ := greedy G (fun _ => {1,2}) d (K.erase x) (by
    intro v hv
    obtain ⟨hvx, hv⟩ := Finset.mem_erase.1 hv
    obtain ⟨w, hw, hwd⟩ := hd v hv hvx
    exact ⟨nb v, fun w hw => (hK.nbs v w).2 hw, Or.inr ⟨by rw [h2 v hv]; decide, w,
      (hK.nbs v w).2 hw, hwd⟩⟩)
  have c12 : ∀ v ∈ K, v ≠ x → c v = 1 ∨ c v = 2 := by
    intro v hv hvx
    have := (hc v (Finset.mem_erase.2 ⟨hvx, hv⟩)).1
    simpa using this
  obtain ⟨y, z, hyz, hnx⟩ := Finset.card_eq_two.1 (h2 x hx)
  have ay : G.Adj x y := (hK.nbs x y).1 (by rw [hnx]; simp)
  have az : G.Adj x z := (hK.nbs x z).1 (by rw [hnx]; simp)
  have ky := hK.clo x hx y ay
  have kz := hK.clo x hx z az
  have nx : ∀ w, G.Adj x w → w = y ∨ w = z := by
    intro w hw
    have := (hK.nbs x w).2 hw
    rw [hnx] at this
    simpa using this
  have hcyz : c y ≠ c z := by
    intro he
    apply hb
    have : ∃ a : Fin 3, a ≠ 0 ∧ a ≠ c y := by
      rcases c12 y ky ay.ne' with h | h <;> rw [h] <;> decide
    obtain ⟨a, ha0, hay⟩ := this
    have hax : ∀ w, G.Adj x w → a ≠ c w := by
      intro w hw
      rcases nx w hw with rfl | rfl
      · exact hay
      · rw [← he]; exact hay
    refine ⟨Function.update c x a, ?_, ?_⟩
    · intro v hv u hu h
      by_cases hvx : v = x
      · subst hvx
        rw [Function.update_self, Function.update_of_ne h.ne']
        exact hax u h
      · by_cases hux : u = x
        · subst hux
          rw [Function.update_self, Function.update_of_ne hvx]
          exact (hax v h.symm).symm
        · rw [Function.update_of_ne hvx, Function.update_of_ne hux]
          exact (hc v (Finset.mem_erase.2 ⟨hvx, hv⟩)).2 u (Finset.mem_erase.2 ⟨hux, hu⟩) h
    · intro v hv _
      by_cases hvx : v = x
      · subst hvx; rwa [Function.update_self]
      · rw [Function.update_of_ne hvx]
        rcases c12 v hv hvx with h | h <;> rw [h] <;> decide
  let P : Fin 3 → Finset V := fun a => (K.erase x).filter (fun v => c v = a)
  have mP : ∀ a v, v ∈ P a ↔ v ≠ x ∧ v ∈ K ∧ c v = a := by
    intro a v; simp only [P, Finset.mem_filter, Finset.mem_erase, and_assoc]
  have one : ∀ a : Fin 3, a = 1 ∨ a = 2 → ((P a).filter (fun v => G.Adj v x)).card = 1 := by
    intro a ha
    rw [Finset.card_eq_one]
    have key : ∀ p q : V, (∀ w, G.Adj x w → w = p ∨ w = q) → G.Adj x p → p ∈ K → c p = a →
        c q ≠ a → (P a).filter (fun v => G.Adj v x) = {p} := by
      intro p q hpq hp hpK hcp hcq
      ext w
      rw [Finset.mem_filter, mP, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, _, h⟩, hw⟩
        rcases hpq w hw.symm with rfl | rfl
        · rfl
        · exact absurd h hcq
      · rintro rfl
        exact ⟨⟨hp.ne', hpK, hcp⟩, hp.symm⟩
    by_cases hya : c y = a
    · exact ⟨y, key y z nx ay ky hya (fun h => hcyz (hya.trans h.symm))⟩
    · refine ⟨z, key z y (fun w hw => (nx w hw).symm) az kz ?_ hya⟩
      rcases c12 y ky ay.ne' with h | h <;> rcases c12 z kz az.ne' with h' | h' <;>
        rcases ha with rfl | rfl <;> simp_all
  have cnt : ∀ a b : Fin 3, (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) →
      ∑ v ∈ P a, ((P b).filter (fun w => G.Adj v w)).card + 1 = 2 * (P a).card := by
    intro a b hab
    have ha : a = 1 ∨ a = 2 := by tauto
    rw [← one a ha, Finset.card_filter (fun v => G.Adj v x), ← Finset.sum_add_distrib, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨hvx, hvK, hcv⟩ := (mP a v).1 hv
    rw [← h2 v hvK]
    have e1 : (P b).filter (fun w => G.Adj v w) = (nb v).erase x := by
      ext w
      rw [Finset.mem_filter, mP, Finset.mem_erase, hK.nbs]
      constructor
      · rintro ⟨⟨h, _, _⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩
        have hwK := hK.clo v hvK w h'
        refine ⟨⟨h, hwK, ?_⟩, h'⟩
        have hne := (hc v (Finset.mem_erase.2 ⟨hvx, hvK⟩)).2 w (Finset.mem_erase.2 ⟨h, hwK⟩) h'
        rw [hcv] at hne
        rcases c12 w hwK h with h'' | h'' <;> rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | exact h'' | exact absurd h''.symm hne
    rw [e1]
    by_cases hvx' : G.Adj v x
    · rw [if_pos hvx', Finset.card_erase_add_one ((hK.nbs v x).2 hvx')]
    · rw [if_neg hvx', Finset.erase_eq_of_notMem (fun h => hvx' ((hK.nbs v x).1 h)), add_zero]
  have hsw : ∑ v ∈ P 1, ((P 2).filter (fun w => G.Adj v w)).card =
      ∑ v ∈ P 2, ((P 1).filter (fun w => G.Adj v w)).card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P 1) (t := P 2)
      (fun v w => G.Adj v w)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    rw [this]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    ext w; simp [G.adj_comm]
  have c1 := cnt 1 2 (Or.inl ⟨rfl, rfl⟩)
  have c2 := cnt 2 1 (Or.inr ⟨rfl, rfl⟩)
  have hsum : (K.erase x).card = (P 1).card + (P 2).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      rw [Finset.mem_union, mP, mP, Finset.mem_erase]
      constructor
      · rintro ⟨h, h'⟩
        rcases c12 v h' h with e | e
        · exact Or.inl ⟨h, h', e⟩
        · exact Or.inr ⟨h, h', e⟩
      · rintro (⟨h, h', _⟩ | ⟨h, h', _⟩) <;> exact ⟨h, h'⟩
    · rw [Finset.disjoint_left]
      intro v h h'
      have a := ((mP _ _).1 h).2.2
      have b := ((mP _ _).1 h').2.2
      rw [a] at b
      revert b; decide
  have := Finset.card_erase_add_one hx
  exact ⟨(P 1).card, by omega⟩

theorem deg_even {V : Type} [Fintype V] {G : SimpleGraph V} {nb : V → Finset V} {K : Finset V}
    (hK : Comp G nb K) : Even (∑ v ∈ K, (nb v).card) := by
  classical
  let G' : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ u ∈ K
      symm := ⟨fun u v h => ⟨h.1.symm, hK.clo u h.2 v h.1⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  have h := G'.sum_degrees_eq_twice_card_edges
  have : ∑ v, G'.degree v = ∑ v ∈ K, (nb v).card := by
    rw [← Finset.sum_subset (Finset.subset_univ K)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext w
      rw [SimpleGraph.mem_neighborFinset, hK.nbs]
      exact ⟨fun h => h.1, fun h => ⟨h, hv⟩⟩
    · intro v _ hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.notMem_empty, iff_false]
      exact fun h => hv h.2
  rw [← this, h]
  exact even_two_mul _

theorem bad_even {V : Type} [Fintype V] {G : SimpleGraph V} {nb : V → Finset V} {K : Finset V}
    (hK : Comp G nb K) (Q : V → Prop) (h2 : ∀ v ∈ K, Q v → (nb v).card ≤ 2)
    (h3 : ∀ v ∈ K, (nb v).card ≤ 3) (hb : ¬ Good G K Q) (hne : K.Nonempty)
    (P H : Finset V) (hP : ∀ v, v ∈ P ↔ v ∈ K ∧ Q v) (hH : ∀ v, v ∈ H ↔ v ∈ K ∧ ¬ Q v)
    (he : Even P.card) : 2 ≤ H.card := by
  classical
  have d2 : ∀ v ∈ K, Q v → (nb v).card = 2 := by
    intro v hv hQ
    by_contra h
    exact hb (good_slack hK Q h2 h3 v hv (Or.inl ⟨hQ, lt_of_le_of_ne (h2 v hv hQ) h⟩))
  have d3 : ∀ v ∈ K, ¬ Q v → (nb v).card = 3 := by
    intro v hv hQ
    by_contra h
    exact hb (good_slack hK Q h2 h3 v hv (Or.inr ⟨hQ, lt_of_le_of_ne (h3 v hv) h⟩))
  have hu : K = P ∪ H := by
    ext v; rw [Finset.mem_union, hP, hH]; tauto
  have hdis : Disjoint P H := by
    rw [Finset.disjoint_left]; intro v; rw [hP, hH]; tauto
  have hs := deg_even hK
  rw [hu, Finset.sum_union hdis, Finset.sum_congr rfl (fun v hv => d2 v ((hP v).1 hv).1 ((hP v).1 hv).2),
    Finset.sum_congr rfl (fun v hv => d3 v ((hH v).1 hv).1 ((hH v).1 hv).2)] at hs
  simp only [Finset.sum_const, smul_eq_mul] at hs
  have hHe : Even H.card := by
    rcases Nat.even_or_odd H.card with h | h
    · exact h
    · obtain ⟨a, ha⟩ := hs; obtain ⟨b, hb⟩ := h; omega
  by_contra hlt
  have h0 : H.card = 0 := by obtain ⟨b, hb⟩ := hHe; omega
  have hall : ∀ v ∈ K, Q v := by
    intro v hv
    by_contra hQ
    have : v ∈ H := (hH v).2 ⟨hv, hQ⟩
    rw [Finset.card_eq_zero.1 h0] at this
    simp at this
  have hKP : K.card = P.card := by
    rw [hu, Finset.card_union_of_disjoint hdis, h0, add_zero]
  obtain ⟨x, hx⟩ := hne
  have := odd_cycle hK x hx (fun v hv => d2 v hv (hall v hv)) (by
    rintro ⟨c, h1, h2⟩
    exact hb ⟨c, h1, fun v hv _ => h2 v hv trivial⟩)
  rw [hKP] at this
  exact (Nat.not_even_iff_odd.2 this) he

theorem mfg {α : Type} (p : α → Prop) (i : DecidablePred p) (A : Finset α) (a : α) :
    a ∈ @Finset.filter α p i A ↔ a ∈ A ∧ p a := Finset.mem_filter

theorem fits_lower {n h : ℕ} (f : Finset (Fin n) → Prop) (hf0 : f ∅)
    (G : SimpleGraph (Fin n ⊕ Fin h)) (nb : Fin n ⊕ Fin h → Finset (Fin n ⊕ Fin h))
    (hnb : ∀ v w, w ∈ nb v ↔ G.Adj v w) (hd2 : ∀ i, (nb (Sum.inl i)).card ≤ 2)
    (hd3 : ∀ v, (nb v).card ≤ 3)
    (hf : ∀ S, f S ↔ ∃ (c : Fin n ⊕ Fin h → Fin 3) (a : Fin 3),
        (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i ∈ S, c (Sum.inl i) ≠ a) :
    ∃ blocks : Finset (Finset (Fin n)), (∀ A ∈ blocks, 3 ≤ A.card) ∧
      (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ S, f S ↔ ∀ A ∈ blocks, ¬ A ⊆ S) ∧
      ∃ ev : Finset (Finset (Fin n)), (∀ A, A ∈ ev ↔ A ∈ blocks ∧ Even A.card) ∧
        2 * ev.card ≤ h := by
  classical
  haveI : Finite G.ConnectedComponent := Quot.finite _
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let mk := G.connectedComponentMk
  let K : G.ConnectedComponent → Finset (Fin n ⊕ Fin h) := fun C =>
    Finset.univ.filter (fun v => mk v = C)
  have mK : ∀ C v, v ∈ K C ↔ mk v = C := fun C v => by simp [K]
  let Q : Finset (Fin n) → (Fin n ⊕ Fin h) → Prop := fun S v => ∃ i ∈ S, v = Sum.inl i
  let P : G.ConnectedComponent → Finset (Fin n) := fun C =>
    Finset.univ.filter (fun i => mk (Sum.inl i) = C)
  have mP : ∀ C i, i ∈ P C ↔ mk (Sum.inl i) = C := fun C v => by simp [P]
  have adjmk : ∀ u v, G.Adj u v → mk u = mk v := fun u v h =>
    SimpleGraph.ConnectedComponent.eq.2 h.reachable
  have hK : ∀ C, Comp G nb (K C) := by
    intro C
    refine ⟨hnb, ?_, ?_⟩
    · intro v hv w hw
      rw [mK] at hv ⊢
      rw [← adjmk v w hw, hv]
    · intro r hr
      refine ⟨fun v => G.dist v r, ?_⟩
      intro v hv hvr
      rw [mK] at hr hv
      have hre : G.Reachable v r := SimpleGraph.ConnectedComponent.eq.1 (hv.trans hr.symm)
      obtain ⟨p, hp⟩ := hre.exists_walk_length_eq_dist
      cases p with
      | nil => exact absurd rfl hvr
      | @cons _ w _ hadj q =>
        refine ⟨w, hadj, ?_⟩
        have := SimpleGraph.dist_le q
        rw [SimpleGraph.Walk.length_cons] at hp
        show G.dist w r < G.dist v r
        omega
  have hS : ∀ S, f S ↔ ∀ C, Good G (K C) (Q S) := by
    intro S
    rw [hf]
    constructor
    · rintro ⟨c, a, h1, h2⟩ C
      refine ⟨fun v => Equiv.swap a 0 (c v), fun v _ u _ h e => h1 v u h
        ((Equiv.swap a 0).injective e), ?_⟩
      rintro v _ ⟨i, hi, rfl⟩ h0
      refine h2 i hi ?_
      have h := congrArg (Equiv.swap a 0) h0
      simpa using h
    · intro H
      choose c h1 h2 using H
      refine ⟨fun v => c (mk v) v, 0, ?_, ?_⟩
      · intro u v huv
        have e := adjmk u v huv
        show c (mk u) u ≠ c (mk v) v
        rw [← e]
        exact h1 (mk u) u ((mK _ _).2 rfl) v ((mK _ _).2 e.symm) huv
      · intro i hi
        exact h2 _ _ ((mK _ _).2 rfl) ⟨i, hi, rfl⟩
  have hQ2 : ∀ S v, Q S v → (nb v).card ≤ 2 := by
    rintro S v ⟨i, _, rfl⟩; exact hd2 i
  have F1 : ∀ S C i, i ∈ P C → i ∉ S → Good G (K C) (Q S) := by
    intro S C i hi hiS
    refine good_slack (hK C) (Q S) (fun v _ h => hQ2 S v h) (fun v _ => hd3 v) (Sum.inl i)
      ((mK _ _).2 ((mP _ _).1 hi)) (Or.inr ⟨?_, lt_of_le_of_lt (hd2 i) (by norm_num)⟩)
    rintro ⟨j, hj, e⟩
    cases e
    exact hiS hj
  have F2 : ∀ S C, P C ⊆ S → Good G (K C) (Q S) → Good G (K C) (Q Finset.univ) := by
    rintro S C hPS ⟨c, h1, h2⟩
    refine ⟨c, h1, ?_⟩
    rintro v hv ⟨i, _, rfl⟩
    exact h2 _ hv ⟨i, hPS ((mP _ _).2 ((mK _ _).1 hv)), rfl⟩
  have F2' : ∀ S C, Good G (K C) (Q Finset.univ) → Good G (K C) (Q S) := by
    rintro S C ⟨c, h1, h2⟩
    refine ⟨c, h1, ?_⟩
    rintro v hv ⟨i, _, rfl⟩
    exact h2 _ hv ⟨i, Finset.mem_univ _, rfl⟩
  let bad : Finset G.ConnectedComponent :=
    Finset.univ.filter (fun C => ¬ Good G (K C) (Q Finset.univ))
  have mb : ∀ C, C ∈ bad ↔ ¬ Good G (K C) (Q Finset.univ) := fun C => by simp [bad]
  have F3 : ∀ C ∈ bad, 3 ≤ (P C).card := by
    intro C hC
    by_contra hlt
    refine (mb C).1 hC (good_few _ ?_ ((P C).image Sum.inl) ?_ ?_)
    · obtain ⟨c, h1, _⟩ := (hS ∅).1 hf0 C
      exact ⟨c, h1, fun _ _ h => h.elim⟩
    · rintro v hv ⟨i, _, rfl⟩
      exact Finset.mem_image.2 ⟨i, (mP _ _).2 ((mK _ _).1 hv), rfl⟩
    · exact Finset.card_image_le.trans (by omega)
  let Hp : G.ConnectedComponent → Finset (Fin h) := fun C =>
    Finset.univ.filter (fun t => mk (Sum.inr t) = C)
  have F4 : ∀ C ∈ bad, Even (P C).card → 2 ≤ (Hp C).card := by
    intro C hC he
    have hPne : (P C).Nonempty := Finset.card_pos.1 (by have := F3 C hC; omega)
    obtain ⟨i, hi⟩ := hPne
    have := bad_even (hK C) (Q Finset.univ) (fun v _ h => hQ2 _ v h) (fun v _ => hd3 v)
      ((mb C).1 hC) ⟨Sum.inl i, (mK _ _).2 ((mP _ _).1 hi)⟩
      ((P C).image Sum.inl) ((Hp C).image Sum.inr) ?_ ?_ ?_
    · rwa [Finset.card_image_of_injective _ Sum.inr_injective] at this
    · intro v
      rw [mK]
      rcases v with j | t
      · simp [Q, P]
      · simp [Q, P]
    · intro v
      rw [mK]
      rcases v with j | t
      · simp [Q, Hp]
      · simp [Q, Hp]
    · rwa [Finset.card_image_of_injective _ Sum.inl_injective]
  refine ⟨bad.image P, ?_, ?_, ?_, (bad.image P).filter (fun A => Even A.card), ?_, ?_⟩
  · intro A hA
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hA
    exact F3 C hC
  · intro A hA B hB hAB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hB
    rw [Finset.disjoint_left]
    intro i hi hi'
    apply hAB
    rw [← (mP _ _).1 hi, ← (mP _ _).1 hi']
  · intro S
    constructor
    · intro hfS A hA hAS
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hA
      exact (mb C).1 hC (F2 S C hAS ((hS S).1 hfS C))
    · intro H
      rw [hS]
      intro C
      by_cases hC : C ∈ bad
      · have := H (P C) (Finset.mem_image_of_mem _ hC)
        obtain ⟨i, hi, hiS⟩ := Finset.not_subset.1 this
        exact F1 S C i hi hiS
      · have : Good G (K C) (Q Finset.univ) := by
          by_contra h; exact hC ((mb C).2 h)
        exact F2' S C this
  · intro A; exact Finset.mem_filter
  · let E := bad.filter (fun C => Even (P C).card)
    have h1 : ((bad.image P).filter (fun A => Even A.card)).card ≤ E.card := by
      refine (Finset.card_le_card (t := E.image P) ?_).trans Finset.card_image_le
      intro A hA
      obtain ⟨hA, he⟩ := Finset.mem_filter.1 hA
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hA
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hC, he⟩)
    have h2 : (E.biUnion Hp).card ≤ h := by
      have := Finset.card_le_univ (E.biUnion Hp)
      simpa using this
    rw [Finset.card_biUnion] at h2
    · have h3 : E.card • 2 ≤ ∑ C ∈ E, (Hp C).card := by
        apply Finset.card_nsmul_le_sum
        intro C hC
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hC
        exact F4 C a b
      rw [smul_eq_mul] at h3
      omega
    · intro C _ D _ hCD
      show Disjoint (Hp C) (Hp D)
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Hp, Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
      exact hCD (ht.symm.trans ht')

def nx (l i j : ℕ) : Prop :=
  (l % 2 = 1 ∧ ((i + 1 = j ∧ j < l) ∨ (i + 1 = l ∧ j = 0))) ∨
  (l % 2 = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = l) ∨ (i = 1 ∧ j = l) ∨ (2 ≤ i ∧ i + 1 = j ∧ j < l) ∨
    (i + 1 = l ∧ j = l + 1) ∨ (i = 2 ∧ j = l + 1) ∨ (i = l ∧ j = l + 1)))

def gad (l i j : ℕ) : Prop := nx l i j ∨ nx l j i

theorem gad_symm {l i j : ℕ} (h : gad l i j) : gad l j i := Or.symm h

theorem gad_irr {l i : ℕ} (hl : 3 ≤ l) : ¬ gad l i i := by
  unfold gad nx; omega

theorem gad_bd {l i j : ℕ} (hl : 3 ≤ l) (h : gad l i j) : i < l ∨ (l % 2 = 0 ∧ i < l + 2) := by
  unfold gad nx at h; omega

theorem gad_deg (l i : ℕ) (hl : 3 ≤ l) : ∃ N : Finset ℕ, N.card ≤ 3 ∧ (i < l → N.card ≤ 2) ∧
    ∀ j, gad l i j → j ∈ N := by
  classical
  by_cases ho : l % 2 = 1
  · refine ⟨{if i + 1 = l then 0 else i + 1, if i = 0 then l - 1 else i - 1},
      Finset.card_le_two.trans (by norm_num), fun _ => Finset.card_le_two, ?_⟩
    intro j h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    unfold gad nx at h
    split_ifs <;> omega
  by_cases hi : i < l
  · refine ⟨{if i = 0 then 1 else if i = 1 then 0 else if i + 1 = l then l + 1 else i + 1,
      if i < 2 then l else if i = 2 then l + 1 else i - 1},
      Finset.card_le_two.trans (by norm_num), fun _ => Finset.card_le_two, ?_⟩
    intro j h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    unfold gad nx at h
    split_ifs <;> omega
  · refine ⟨if i = l then {0, 1, l + 1} else {2, l - 1, l}, ?_, fun h => absurd h hi, ?_⟩
    · split_ifs <;> exact Finset.card_le_three
    · intro j h
      unfold gad nx at h
      split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega

theorem fin3_step (a x y z : Fin 3) (h1 : x ≠ a) (h2 : y ≠ a) (h3 : z ≠ a) (h4 : x ≠ y)
    (h5 : y ≠ z) : x = z := by
  simp only [ne_eq, Fin.ext_iff] at *; omega

theorem fin3_apex (a x y z : Fin 3) (h1 : x ≠ a) (h2 : y ≠ a) (h4 : x ≠ y)
    (h5 : x ≠ z) (h6 : y ≠ z) : z = a := by
  revert a x y z; decide

theorem chain (l lo : ℕ) (c : ℕ → Fin 3) (a : Fin 3) (ha : ∀ i < l, c i ≠ a)
    (hc : ∀ i, lo ≤ i → i + 1 < l → c i ≠ c (i + 1)) (k : ℕ) (hk : lo + 2 * k < l) :
    c (lo + 2 * k) = c lo := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih (by omega)]
    have := fin3_step a _ _ _ (ha (lo + 2*k) (by omega)) (ha (lo + 2*k + 1) (by omega))
      (ha (lo + 2*k + 1 + 1) (by omega)) (hc _ (by omega) (by omega)) (hc _ (by omega) (by omega))
    rw [this]
    rfl

theorem go_s {l i : ℕ} (ho : l % 2 = 1) (h : i + 1 < l) : gad l i (i+1) :=
  Or.inl (Or.inl ⟨ho, Or.inl ⟨rfl, h⟩⟩)
theorem go_w {l : ℕ} (ho : l % 2 = 1) : gad l (0 + 2 * (l / 2)) 0 :=
  Or.inl (Or.inl ⟨ho, Or.inr ⟨by omega, rfl⟩⟩)
theorem ge_s {l i : ℕ} (ho : ¬ l % 2 = 1) (h2 : 2 ≤ i) (h : i + 1 < l) : gad l i (i+1) := by
  unfold gad nx; omega
theorem ge_1 {l : ℕ} (ho : ¬ l % 2 = 1) : gad l 0 1 := by unfold gad nx; omega
theorem ge_2 {l : ℕ} (ho : ¬ l % 2 = 1) : gad l 0 l := by unfold gad nx; omega
theorem ge_3 {l : ℕ} (ho : ¬ l % 2 = 1) : gad l 1 l := by unfold gad nx; omega
theorem ge_4 {l : ℕ} (hl : 3 ≤ l) (ho : ¬ l % 2 = 1) : gad l (2 + 2 * (l / 2 - 2)) (l - 1) :=
  Or.inl (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))⟩)
theorem ge_5 {l : ℕ} (hl : 3 ≤ l) (ho : ¬ l % 2 = 1) : gad l (l - 1) (l + 1) := by
  unfold gad nx; omega
theorem ge_6 {l : ℕ} (ho : ¬ l % 2 = 1) : gad l 2 (l + 1) := by unfold gad nx; omega
theorem ge_7 {l : ℕ} (ho : ¬ l % 2 = 1) : gad l l (l + 1) := by unfold gad nx; omega

theorem gad_no (l : ℕ) (hl : 3 ≤ l) (c : ℕ → Fin 3) (a : Fin 3)
    (hc : ∀ i j, gad l i j → c i ≠ c j) (ha : ∀ i < l, c i ≠ a) : False := by
  by_cases ho : l % 2 = 1
  · have h := chain l 0 c a ha (fun i _ hi => hc _ _ (go_s ho hi)) (l / 2) (by omega)
    exact hc _ _ (go_w ho) h
  · have h := chain l 2 c a ha (fun i h2 hi => hc _ _ (ge_s ho h2 hi)) (l / 2 - 2) (by omega)
    have e1 : c l = a := fin3_apex a (c 0) (c 1) (c l) (ha _ (by omega)) (ha _ (by omega))
      (hc _ _ (ge_1 ho)) (hc _ _ (ge_2 ho)) (hc _ _ (ge_3 ho))
    have h4 := hc _ _ (ge_4 hl ho)
    rw [h] at h4
    have e2 : c (l + 1) = a :=
      fin3_apex a (c 2) (c (l - 1)) _ (ha _ (by omega)) (ha _ (by omega)) h4
        (hc _ _ (ge_6 ho)) (hc _ _ (ge_5 hl ho))
    exact hc _ _ (ge_7 ho) (e1.trans e2.symm)

def pc (m : ℕ) : Fin 3 := if m % 2 = 1 then 1 else 2

theorem pc_ne0 (m : ℕ) : pc m ≠ 0 := by unfold pc; split_ifs <;> decide

theorem pc_ne {m k : ℕ} (h : m % 2 ≠ k % 2) : pc m ≠ pc k := by
  unfold pc; split_ifs <;> first | decide | (exfalso; omega)

theorem col_of (l i0 : ℕ) (z : ℕ → Prop) (w : ℕ → ℕ) (hz : ∀ i < l, z i → i = i0)
    (h1 : ∀ i j, nx l i j → ¬ (z i ∧ z j)) (h2 : ∀ i j, nx l i j → ¬ z i → ¬ z j → w i % 2 ≠ w j % 2) :
    ∃ c : ℕ → Fin 3, (∀ i j, gad l i j → c i ≠ c j) ∧ ∀ i < l, i ≠ i0 → c i ≠ 0 := by
  classical
  have key : ∀ i j, nx l i j → (if z i then (0 : Fin 3) else pc (w i)) ≠ (if z j then 0 else pc (w j)) := by
    intro i j h
    by_cases hi : z i <;> by_cases hj : z j
    · exact absurd ⟨hi, hj⟩ (h1 i j h)
    · simp only [hi, hj, if_true, if_false]; exact (pc_ne0 _).symm
    · simp only [hi, hj, if_true, if_false]; exact pc_ne0 _
    · simp only [hi, hj, if_false]; exact pc_ne (h2 i j h hi hj)
  refine ⟨fun i => if z i then 0 else pc (w i), ?_, ?_⟩
  · rintro i j (h | h)
    · exact key i j h
    · exact (key j i h).symm
  · intro i hi hne
    have : ¬ z i := fun h => hne (hz i hi h)
    simp only [this, if_false]; exact pc_ne0 _

theorem gad_yes (l i0 : ℕ) (hl : 3 ≤ l) (hi : i0 < l) :
    ∃ c : ℕ → Fin 3, (∀ i j, gad l i j → c i ≠ c j) ∧ ∀ i < l, i ≠ i0 → c i ≠ 0 := by
  by_cases ho : l % 2 = 1
  · refine col_of l i0 (fun i => i = i0) (fun i => if i < i0 then i + l - i0 else i - i0) (fun i _ h => h) ?_ ?_
    · intro i j h; unfold nx at h; omega
    · intro i j h hi hj; unfold nx at h
      show (if i < i0 then i + l - i0 else i - i0) % 2 ≠ (if j < i0 then j + l - i0 else j - i0) % 2
      split_ifs <;> omega
  by_cases h2 : i0 < 2
  · refine col_of l i0 (fun i => i = i0 ∨ i = l + 1) (fun i => if i = l then 0 else if i < 2 then 1 else i)
      (fun i _ h => by omega) ?_ ?_
    · intro i j h; unfold nx at h; omega
    · intro i j h hi hj; unfold nx at h
      show (if i = l then 0 else if i < 2 then 1 else i) % 2 ≠ (if j = l then 0 else if j < 2 then 1 else j) % 2
      split_ifs <;> omega
  · refine col_of l i0 (fun i => i = i0 ∨ i = l) (fun i => if i < 2 then i else if i = l + 1 then l - i0 else
      if i < i0 then i + (l - 1) - i0 else i - i0)
      (fun i _ h => by omega) ?_ ?_
    · intro i j h; unfold nx at h; omega
    · intro i j h hi hj; unfold nx at h
      show (if i < 2 then i else if i = l + 1 then l - i0 else
        if i < i0 then i + (l - 1) - i0 else i - i0) % 2 ≠ (if j < 2 then j else if j = l + 1 then l - i0 else
        if j < i0 then j + (l - 1) - i0 else j - i0) % 2
      split_ifs <;> omega

open Classical in
noncomputable def ix {α : Type} (A : Finset α) (a : α) : ℕ :=
  if h : a ∈ A then (A.equivFin ⟨a, h⟩).val else 0

theorem ix_lt {α : Type} {A : Finset α} {a : α} (h : a ∈ A) : ix A a < A.card := by
  unfold ix; rw [dif_pos h]; exact (A.equivFin ⟨a, h⟩).isLt

theorem ix_inj {α : Type} {A : Finset α} {a b : α} (h : a ∈ A) (h' : b ∈ A)
    (e : ix A a = ix A b) : a = b := by
  unfold ix at e; rw [dif_pos h, dif_pos h'] at e
  exact congrArg Subtype.val (A.equivFin.injective (Fin.ext e))

theorem ix_surj {α : Type} {A : Finset α} {p : ℕ} (h : p < A.card) : ∃ a ∈ A, ix A a = p := by
  refine ⟨(A.equivFin.symm ⟨p, h⟩).val, (A.equivFin.symm ⟨p, h⟩).property, ?_⟩
  unfold ix
  rw [dif_pos (A.equivFin.symm ⟨p, h⟩).property]
  simp

def At {n h : ℕ} (blocks ev : Finset (Finset (Fin n))) (v : Fin n ⊕ Fin h)
    (A : Finset (Fin n)) (p : ℕ) : Prop :=
  match v with
  | Sum.inl i => A ∈ blocks ∧ i ∈ A ∧ p = ix A i
  | Sum.inr t => A ∈ ev ∧ ∃ q < 2, p = A.card + q ∧ t.val = 2 * ix ev A + q

theorem fits_upper {n h : ℕ} (blocks ev : Finset (Finset (Fin n)))
    (h3 : ∀ A ∈ blocks, 3 ≤ A.card)
    (hdis : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B)
    (hev : ∀ A, A ∈ ev ↔ A ∈ blocks ∧ Even A.card) (hh : 2 * ev.card ≤ h) :
    ∃ G : SimpleGraph (Fin n ⊕ Fin h),
      (∀ v, ∃ N : Finset (Fin n ⊕ Fin h), (∀ w, G.Adj v w → w ∈ N) ∧ N.card ≤ 3 ∧
        ((∃ i, v = Sum.inl i) → N.card ≤ 2)) ∧
      ∀ S : Finset (Fin n), (∀ A ∈ blocks, ¬ A ⊆ S) ↔ ∃ (c : Fin n ⊕ Fin h → Fin 3) (a : Fin 3),
        (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i ∈ S, c (Sum.inl i) ≠ a := by
  classical
  let at' : (Fin n ⊕ Fin h) → Finset (Fin n) → ℕ → Prop := At blocks ev
  have atb : ∀ v A p, at' v A p → A ∈ blocks := by
    rintro (i | t) A p hv
    · exact hv.1
    · exact ((hev A).1 hv.1).1
  have atf : ∀ v A p B q, at' v A p → at' v B q → A = B ∧ p = q := by
    rintro (i | t) A p B q h1 h2
    · have : A = B := by
        by_contra hne
        exact (Finset.disjoint_left.1 (hdis A h1.1 B h2.1 hne)) h1.2.1 h2.2.1
      subst this
      exact ⟨rfl, h1.2.2.trans h2.2.2.symm⟩
    · obtain ⟨a1, q1, b1, c1, d1⟩ := h1
      obtain ⟨a2, q2, b2, c2, d2⟩ := h2
      have : A = B := ix_inj a1 a2 (by omega)
      subst this
      exact ⟨rfl, by omega⟩
  have ati : ∀ v w A p, at' v A p → at' w A p → v = w := by
    rintro (i | t) (j | s) A p h1 h2
    · rw [ix_inj h1.2.1 h2.2.1 (h1.2.2.symm.trans h2.2.2)]
    · obtain ⟨a2, q2, b2, c2, d2⟩ := h2
      have := ix_lt h1.2.1
      have := h1.2.2
      omega
    · obtain ⟨a2, q2, b2, c2, d2⟩ := h1
      have := ix_lt h2.2.1
      have := h2.2.2
      omega
    · obtain ⟨a1, q1, b1, c1, d1⟩ := h1
      obtain ⟨a2, q2, b2, c2, d2⟩ := h2
      congr 1
      exact Fin.ext (by omega)
  have atx : ∀ A ∈ blocks, ∀ p q, gad A.card p q → ∃ v, at' v A p := by
    intro A hA p q hg
    rcases gad_bd (h3 A hA) hg with hp | ⟨he, hp⟩
    · obtain ⟨a, ha, e⟩ := ix_surj hp
      exact ⟨Sum.inl a, hA, ha, e.symm⟩
    · by_cases hp' : p < A.card
      · obtain ⟨a, ha, e⟩ := ix_surj hp'
        exact ⟨Sum.inl a, hA, ha, e.symm⟩
      · have hE : A ∈ ev := (hev A).2 ⟨hA, Nat.even_iff.2 he⟩
        have := ix_lt hE
        exact ⟨Sum.inr ⟨2 * ix ev A + (p - A.card), by omega⟩, hE, p - A.card, by omega, by omega, rfl⟩
  let G : SimpleGraph (Fin n ⊕ Fin h) :=
    { Adj := fun u v => ∃ A p q, at' u A p ∧ at' v A q ∧ gad A.card p q
      symm := ⟨fun u v ⟨A, p, q, a, b, c⟩ => ⟨A, q, p, b, a, gad_symm c⟩⟩
      loopless := ⟨fun u ⟨A, p, q, a, b, c⟩ => by
        have := (atf _ _ _ _ _ a b).2
        subst this
        exact gad_irr (h3 A (atb _ _ _ a)) c⟩ }
  have Gadj : ∀ u v, G.Adj u v ↔ ∃ A p q, at' u A p ∧ at' v A q ∧ gad A.card p q :=
    fun u v => Iff.rfl
  refine ⟨G, ?_, ?_⟩
  · intro v
    by_cases hv : ∃ A p, at' v A p
    · obtain ⟨A, p, hAp⟩ := hv
      obtain ⟨N, n3, n2, nj⟩ := gad_deg A.card p (h3 A (atb _ _ _ hAp))
      have sub : ((Finset.univ.filter (fun w => G.Adj v w)).card ≤ N.card) := by
        have hq : ∀ w, G.Adj v w → ∃ q, at' w A q ∧ gad A.card p q := by
          rintro w ⟨B, p', q, a, b, c⟩
          obtain ⟨rfl, rfl⟩ := atf _ _ _ _ _ hAp a
          exact ⟨q, b, c⟩
        refine Finset.card_le_card_of_injOn (fun w => if hw : G.Adj v w then (hq w hw).choose else 0) ?_ ?_
        · intro w hw
          have hw : G.Adj v w := by simpa using hw
          simp only [dif_pos hw]
          exact nj _ (hq w hw).choose_spec.2
        · intro w hw u hu e
          have hw : G.Adj v w := by simpa using hw
          have hu : G.Adj v u := by simpa using hu
          simp only [dif_pos hw, dif_pos hu] at e
          refine ati _ _ A _ (hq w hw).choose_spec.1 ?_
          rw [e]
          exact (hq u hu).choose_spec.1
      refine ⟨Finset.univ.filter (fun w => G.Adj v w), fun w hw => by simpa using hw, sub.trans n3, ?_⟩
      rintro ⟨i, rfl⟩
      refine sub.trans (n2 ?_)
      rw [hAp.2.2]
      exact ix_lt hAp.2.1
    · refine ⟨∅, ?_, by simp, by simp⟩
      rintro w ⟨A, p, q, a, b, c⟩
      exact absurd ⟨A, p, a⟩ hv
  · intro S
    constructor
    · intro H
      have : ∀ A : Finset (Fin n), ∃ c : ℕ → Fin 3, A ∈ blocks →
          (∀ i j, gad A.card i j → c i ≠ c j) ∧ ∀ i ∈ A, i ∈ S → c (ix A i) ≠ 0 := by
        intro A
        by_cases hA : A ∈ blocks
        · obtain ⟨i0, hi0, hi0S⟩ := Finset.not_subset.1 (H A hA)
          obtain ⟨c, c1, c2⟩ := gad_yes A.card (ix A i0) (h3 A hA) (ix_lt hi0)
          refine ⟨c, fun _ => ⟨c1, fun i hi hiS => c2 _ (ix_lt hi) fun e => hi0S ?_⟩⟩
          rw [← ix_inj hi hi0 e]; exact hiS
        · exact ⟨fun _ => 0, fun h => absurd h hA⟩
      choose c hc using this
      let cc : (Fin n ⊕ Fin h) → Fin 3 := fun v =>
        if hv : ∃ A p, at' v A p then c hv.choose hv.choose_spec.choose else 1
      have hcc : ∀ v A p, at' v A p → cc v = c A p := by
        intro v A p hv
        have hv' : ∃ A p, at' v A p := ⟨A, p, hv⟩
        obtain ⟨e1, e2⟩ := atf _ _ _ _ _ hv hv'.choose_spec.choose_spec
        simp only [cc, dif_pos hv']
        rw [← e2, ← e1]
      refine ⟨cc, 0, ?_, ?_⟩
      · rintro u v ⟨A, p, q, a, b, g⟩
        rw [hcc _ _ _ a, hcc _ _ _ b]
        exact (hc A (atb _ _ _ a)).1 _ _ g
      · intro i hi
        by_cases hv : ∃ A p, at' (Sum.inl i) A p
        · obtain ⟨A, p, hAp⟩ := hv
          rw [hcc _ _ _ hAp, hAp.2.2]
          exact (hc A hAp.1).2 i hAp.2.1 hi
        · simp only [cc, dif_neg hv]; decide
    · rintro ⟨c, a, h1, h2⟩ A hA hAS
      let cc : ℕ → Fin 3 := fun p => if hv : ∃ v, at' v A p then c hv.choose else 0
      have hcc : ∀ v p, at' v A p → cc p = c v := by
        intro v p hv
        have hv' : ∃ v, at' v A p := ⟨v, hv⟩
        simp only [cc, dif_pos hv']
        rw [ati _ _ _ _ hv hv'.choose_spec]
      refine gad_no A.card (h3 A hA) cc a ?_ ?_
      · intro p q hg
        obtain ⟨u, hu⟩ := atx A hA p q hg
        obtain ⟨v, hv⟩ := atx A hA q p (gad_symm hg)
        rw [hcc _ _ hu, hcc _ _ hv]
        exact h1 u v ((Gadj u v).2 ⟨A, p, q, hu, hv, hg⟩)
      · intro p hp
        obtain ⟨i, hi, e⟩ := ix_surj hp
        rw [hcc (Sum.inl i) p ⟨hA, hi, e.symm⟩]
        exact h2 i (hAS hi)

open PEqualNP.CircuitLowerBounds
open Classical in
private noncomputable def cl_kids (g : Gate) := if g.op = .not then g.inputs.take 1 else g.inputs
private def cl_step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
open Classical in
private noncomputable def cl_cost (gs : List Gate) := (gs.filter fun g => decide (g.op ≠ .not)).length

private theorem cl_back (gs : List Gate) (m o : Nat)
    (R : Bool → Bool → Prop) (hr : R false false)
    (hok : ∀ g ∈ gs, ∀ a b : Nat → Bool, (∀ i ∈ cl_kids g, R (a i) (b i)) →
      R (g.op.eval (g.inputs.map a)) (g.op.eval (g.inputs.map b)))
    (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∃ S : Finset Nat, S.card ≤ 1 + cl_cost gs ∧
      ∀ a b : List Bool, a.length = m → b.length = m →
      (∀ i ∈ S, R (a.getD i false) (b.getD i false)) →
      R ((gs.foldl cl_step a).getD o false) ((gs.foldl cl_step b).getD o false) := by
  classical
  induction gs generalizing m with
  | nil => exact ⟨{o}, by simp [cl_cost], by intro a b _ _ h; exact h o (by simp)⟩
  | cons g gs ih =>
    obtain ⟨T, ht, hT⟩ := ih (m+1) (fun q h => hok q (by simp [h]))
      (fun q h => hlen q (by simp [h]))
    let K := (cl_kids g).toFinset
    let S := if m ∈ T then T.erase m ∪ K else T
    refine ⟨S, ?_, ?_⟩
    · by_cases hm : m ∈ T
      · have he := Finset.card_erase_add_one hm
        have hu := Finset.card_union_le (T.erase m) K
        have hk : K.card ≤ (cl_kids g).length := List.toFinset_card_le _
        have hg := hlen g (by simp)
        by_cases hn : g.op = .not
        · simp [cl_kids, hn] at hk
          simp [S, hm, cl_cost, hn] at *; omega
        · simp [cl_kids, hn] at hk
          simp [S, hm, cl_cost, hn] at *; omega
      · by_cases hn : g.op = .not <;> simp [S, hm, cl_cost, hn] at ht ⊢ <;> omega
    · intro a b ha hb h
      apply hT (cl_step a g) (cl_step b g) (by simp [cl_step, ha]) (by simp [cl_step, hb])
      intro i hi
      by_cases he : i = m
      · subst i
        have hv := hok g (by simp) (fun j => a.getD j false) (fun j => b.getD j false)
          (fun j hj => h j (by simp [S, hi, K, hj]))
        have hl (w : List Bool) (hw : w.length = m) : (cl_step w g).getD m false = g.op.eval (g.inputs.map fun j => w.getD j false) := by
          rw [← hw]; simp [cl_step, List.getD_eq_getElem?_getD]
        simpa only [hl a ha, hl b hb] using hv
      · have hv := h i (by by_cases hm : m ∈ T <;> simp [S, hm, hi, he])
        by_cases hil : i < m
        · simpa [cl_step, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (show i < a.length by omega),
            List.getElem?_append_left (show i < b.length by omega)] using hv
        · simp [cl_step, List.getD_eq_getElem?_getD, List.getElem?_eq_none
            (show (a ++ [_]).length ≤ i by simp [ha]; omega), List.getElem?_eq_none
            (show (b ++ [_]).length ≤ i by simp [hb]; omega), hr]

private theorem cl_eq (g : Gate) (a b : Nat → Bool) (h : ∀ i ∈ cl_kids g, a i = b i) :
    g.op.eval (g.inputs.map a) = g.op.eval (g.inputs.map b) := by
  by_cases hn : g.op = .not
  · cases he : g.inputs with
    | nil => simp
    | cons i l => simp [hn, GateOp.eval, h i (by simp [cl_kids, hn, he])]
  · rw [List.map_congr_left (l := g.inputs) (fun i hi => h i (by simpa [cl_kids, hn] using hi))]

theorem circuit_lower (n : ℕ) (F : (Fin n → Bool) → Bool) (U : Finset (Fin n))
    (hess : ∀ i ∈ U, ∃ x : Fin n → Bool, F (Function.update x i true) ≠ F (Function.update x i false))
    (hnm : ∃ x y : Fin n → Bool, (∀ i, x i = true → y i = true) ∧ F x = true ∧ F y = false)
    (k : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize n F k) : U.card ≤ k := by
  classical
  obtain ⟨C, hf, hsize, hC⟩ := h
  have hl := fun g hg => (hf g hg).2
  have hnot : ∃ g ∈ C.gates, g.op = .not := by
    by_contra! hall
    let R := fun a b : Bool => a = true → b = true
    have hm (g : Gate) (hg : g ∈ C.gates) (a b : Nat → Bool)
        (hab : ∀ i ∈ cl_kids g, R (a i) (b i)) :
        R (g.op.eval (g.inputs.map a)) (g.op.eval (g.inputs.map b)) := by
      have hop := (hf g hg).1
      have hn := hall g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      simp [cl_kids, hn, R] at hab
      rcases hop with hand | hor | hnot
      · simpa [R, hand, GateOp.eval] using
          (show (∀ i ∈ g.inputs, a i = true) → ∀ i ∈ g.inputs, b i = true from
            fun h i hi => hab i hi (h i hi))
      · simpa [R, hor, GateOp.eval] using
          (show (∃ i ∈ g.inputs, a i = true) → ∃ i ∈ g.inputs, b i = true from
            fun ⟨i, hi, hai⟩ => ⟨i, hi, hab i hi hai⟩)
      · contradiction
    obtain ⟨S, _, hs⟩ := cl_back C.gates n C.output R (by simp [R]) hm hl
    obtain ⟨x,y,hxy,hx,hy⟩ := hnm
    have hv := hs (List.ofFn x) (List.ofFn y) (by simp) (by simp) (by
      intro i _
      by_cases hi : i < n
      · simpa [R, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi] using hxy ⟨i,hi⟩
      · simp [R, List.getD_eq_getElem?_getD, hi])
    change C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true at hv
    simp [hC, hx, hy] at hv
  obtain ⟨S, hc, hs⟩ := cl_back C.gates n C.output Eq rfl (fun g _ => cl_eq g) hl
  have hsub : U.image Fin.val ⊆ S := by
    rintro _ hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    by_contra hn
    obtain ⟨x, hx⟩ := hess i hi
    apply hx
    rw [← hC, ← hC]
    apply hs _ _ (by simp) (by simp)
    intro j hj
    by_cases hlt : j < n
    · have hne : (⟨j,hlt⟩ : Fin n) ≠ i := by intro he; exact hn (he ▸ (show (⟨j,hlt⟩ : Fin n).val ∈ S from hj))
      simp [List.getD_eq_getElem?_getD, hlt, Function.update_of_ne hne]
    · simp [List.getD_eq_getElem?_getD, hlt]
  have hu := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hu
  obtain ⟨g, hg, hn⟩ := hnot
  have hlt : cl_cost C.gates < C.gates.length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨g, hg, by simp [hn]⟩
  change C.gates.length ≤ k at hsize
  omega

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private theorem cu_foldl_wires_length (gs : List Gate) (acc : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc).length =
    acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp only [List.length_append, List.length_singleton]
    omega

private theorem cu_foldl_wires_getD_lt (gs : List Gate) (acc : List Bool) (i : ℕ)
    (hi : i < acc.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) acc).getD i false =
    acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hi' : i < (acc ++ [g.op.eval (g.inputs.map fun j => acc.getD j false)]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [ih _ hi']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private def cu_run (gs : List Gate) (v : List Bool) :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) v

private def cu_rep {n : ℕ} (P : (Fin n → Bool) → Prop) (k : ℕ) :=
  ∀ m ≥ n, ∃ (gs : List Gate) (i : ℕ), FanInTwo ⟨gs,i⟩ ∧ gs.length + 1 = k ∧
    i < m + gs.length ∧ ∀ (x : Fin n → Bool) (v : List Bool), v.length = m →
    (∀ a : Fin n, v.getD a.val false = x a) → ((cu_run gs v).getD i false = false ↔ P x)

private theorem cu_input {n} (a : Fin n) : cu_rep (fun x => x a = false) 1 := by
  intro m hm
  refine ⟨[], a.val, by simp [FanInTwo], rfl, by have := a.isLt; simp; omega, ?_⟩
  intro x v hv hx
  change v.getD a.val false = false ↔ x a = false
  rw [hx]

private theorem cu_join {n} {P Q : (Fin n → Bool) → Prop} {k l}
    (hp : cu_rep P k) (hq : cu_rep Q l) (b : Bool) :
    cu_rep (fun x => if b then P x ∧ Q x else P x ∨ Q x) (k+l) := by
  intro m hm
  obtain ⟨s,i,hs,sk,hi,si⟩ := hp m hm
  obtain ⟨t,j,ht,tl,hj,tj⟩ := hq (m+s.length) (by omega)
  let g : Gate := ⟨if b then .or else .and, [i,j]⟩
  refine ⟨s ++ t ++ [g], m+s.length+t.length, ?_, by simp; omega, by simp; omega, ?_⟩
  · intro z hz
    simp at hz
    rcases hz with hz|hz|rfl
    · exact hs z hz
    · exact ht z hz
    · cases b <;> simp [g]
  · intro x v hv hx
    let u := cu_run s v
    let w := cu_run t u
    have hu : u.length = m+s.length := by rw [← hv]; exact cu_foldl_wires_length _ _
    have hw : w.length = m+s.length+t.length := by rw [← hu]; exact cu_foldl_wires_length _ _
    have ux (a : Fin n) : u.getD a.val false = x a :=
      (cu_foldl_wires_getD_lt s v _ (by have := a.isLt; omega)).trans (hx a)
    have wi : w.getD i false = u.getD i false := cu_foldl_wires_getD_lt t u _ (by omega)
    have h1 := si x v hv hx
    have h2 := tj x u hu ux
    change (u.getD i false = false ↔ P x) at h1
    change (w.getD j false = false ↔ Q x) at h2
    simp only [cu_run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (w ++ [g.op.eval (g.inputs.map fun a => w.getD a false)]).getD _ false = false ↔ _
    rw [← hw]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [← h1, ← h2]
    cases b <;> cases e : u.getD i false <;> cases f : w.getD j false <;>
      simp [g, GateOp.eval, ← List.getD_eq_getElem?_getD, wi, e, f]

private theorem cu_block {n} {A : Finset (Fin n)} (ha : A.Nonempty) :
    cu_rep (fun x => ∃ i ∈ A, x i = false) A.card := by
  induction ha using Finset.Nonempty.cons_induction with
  | singleton a => simpa using cu_input a
  | cons a s h hs ih =>
    simpa [Finset.cons_eq_insert, h, Nat.add_comm] using cu_join (cu_input a) ih false

private theorem cu_blocks {n} {S : Finset (Finset (Fin n))} (hne : S.Nonempty)
    (hc : ∀ A ∈ S, A.Nonempty) :
    cu_rep (fun x => ∀ A ∈ S, ∃ i ∈ A, x i = false) (∑ A ∈ S, A.card) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => simpa using cu_block (hc a (by simp))
  | cons a s h hs ih =>
    simp only [Finset.cons_eq_insert, Finset.forall_mem_insert] at hc
    simpa [Finset.cons_eq_insert, h] using cu_join (cu_block hc.1) (ih hc.2) true

theorem circuit_upper (n : ℕ) (blocks : Finset (Finset (Fin n)))
    (hc : ∀ A ∈ blocks, A.Nonempty) (hne : blocks.Nonempty)
    (F : (Fin n → Bool) → Bool) (hF : ∀ x, F x = true ↔ ∀ A ∈ blocks, ∃ i ∈ A, x i = false) :
    PEqualNP.MetaComplexity.HasCircuitSize n F (∑ A ∈ blocks, A.card) := by
  obtain ⟨s,i,hs,hk,hi,he⟩ := cu_blocks hne hc n le_rfl
  let g : Gate := ⟨.not,[i]⟩
  refine ⟨⟨s ++ [g], n+s.length⟩, ?_, by simp [Circuit.size, hk], ?_⟩
  · intro z hz
    change z ∈ s ++ [g] at hz
    simp at hz
    rcases hz with hz|rfl
    · exact hs z hz
    · simp [g]
  · intro x
    let w := cu_run s (List.ofFn x)
    have hw : w.length = n+s.length := by
      change (cu_run s (List.ofFn x)).length = _
      unfold cu_run
      rw [cu_foldl_wires_length, List.length_ofFn]
    have h := he x (List.ofFn x) (by simp) (by intro a; simp [List.getD_eq_getElem?_getD, a.isLt])
    change (w.getD i false = false ↔ _) at h
    simp only [Circuit.eval, Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (w ++ [g.op.eval (g.inputs.map fun a => w.getD a false)]).getD _ false = _
    rw [← hw]
    simp [List.getD_eq_getElem?_getD, g, GateOp.eval]
    apply Bool.eq_iff_iff.mpr
    simpa [← List.getD_eq_getElem?_getD] using h.trans (hF x).symm

theorem circuit_iff {n : ℕ} (blocks : Finset (Finset (Fin n)))
    (h3 : ∀ A ∈ blocks, 3 ≤ A.card)
    (hdis : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) (hne : blocks.Nonempty)
    (F : (Fin n → Bool) → Bool) (hF : ∀ x, F x = true ↔ ∀ A ∈ blocks, ∃ i ∈ A, x i = false)
    (U : Finset (Fin n)) (hU : ∀ i, i ∈ U ↔ ∃ A ∈ blocks, i ∈ A) (k : ℕ) :
    PEqualNP.MetaComplexity.HasCircuitSize n F k ↔ U.card ≤ k := by
  classical
  have hn : ∀ A ∈ blocks, A.Nonempty := fun A hA => Finset.card_pos.1 (by have := h3 A hA; omega)
  have hF' : ∀ x, F x = false ↔ ∃ A ∈ blocks, ∀ i ∈ A, x i = true := by
    intro x
    rw [← Bool.not_eq_true, hF]
    push Not
    simp
  constructor
  · refine circuit_lower n F U ?_ ?_ k
    · intro i hi
      obtain ⟨A, hA, hiA⟩ := (hU i).1 hi
      refine ⟨fun j => decide (j ∈ A), ?_⟩
      have e1 : F (Function.update (fun j => decide (j ∈ A)) i true) = false := by
        rw [hF']
        refine ⟨A, hA, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]; simpa using hj
      have e2 : F (Function.update (fun j => decide (j ∈ A)) i false) = true := by
        rw [hF]
        intro B hB
        by_cases hBA : A = B
        · subst hBA
          exact ⟨i, hiA, by simp⟩
        · obtain ⟨j, hj⟩ := hn B hB
          have hjA : j ∉ A := fun h => Finset.disjoint_left.1 (hdis A hA B hB hBA) h hj
          refine ⟨j, hj, ?_⟩
          rw [Function.update_of_ne (by rintro rfl; exact hjA hiA)]
          simpa using hjA
      rw [e1, e2]; decide
    · refine ⟨fun _ => false, fun _ => true, by simp, ?_, ?_⟩
      · rw [hF]
        intro A hA
        obtain ⟨j, hj⟩ := hn A hA
        exact ⟨j, hj, rfl⟩
      · rw [hF']
        obtain ⟨A, hA⟩ := hne
        exact ⟨A, hA, fun _ _ => rfl⟩
  · intro hk
    obtain ⟨C, c1, c2, c3⟩ := circuit_upper n blocks hn hne F hF
    refine ⟨C, c1, c2.trans (le_trans (le_of_eq ?_) hk), c3⟩
    have : U = blocks.biUnion (fun A => A) := by
      ext i; rw [hU]; simp
    rw [this, Finset.card_biUnion (fun A hA B hB h => hdis A hA B hB h)]

end PEqualNP.Outside.L_lib_3290

theorem PEqualNP.Outside.L_lib_3290 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (f : Finset (Fin n) → Prop), f ∅ →
  let describes := fun (blocks : Finset (Finset (Fin n))) =>
    (∀ A ∈ blocks, 3 ≤ A.card) ∧
    (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
    ∀ S, f S ↔ ∀ A ∈ blocks, ¬ A ⊆ S
  let fits := fun (h : Nat) =>
    let V := Fin n ⊕ Fin h
    ∃ G : SimpleGraph V,
      (∀ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card +
        (if ∃ i : Fin n, v = Sum.inl i then 1 else 0) ≤ 3) ∧
      ∀ S, f S ↔ ∃ (c : V → Fin 3) (a : Fin 3),
        (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i ∈ S, c (Sum.inl i) ≠ a
  (∀ h, fits h ↔ ∃ blocks, describes blocks ∧
    2*(blocks.filter (fun A => Even A.card)).card ≤ h) ∧
  ∀ blocks, describes blocks → blocks.Nonempty → ∀ k : Nat,
    PEqualNP.MetaComplexity.HasCircuitSize n
      (fun x => decide (f (Finset.univ.filter (fun i => x i = true)))) k ↔
    (blocks.biUnion (fun A => A)).card ≤ k) := by
  intro n f hf0 describes fits
  constructor
  · intro h
    constructor
    · rintro ⟨G, hdeg, hf⟩
      have hd2 : ∀ i : Fin n, (@Finset.filter _ (fun w => G.Adj (Sum.inl i) w)
          (fun _ => Classical.propDecidable _) Finset.univ).card ≤ 2 := by
        intro i
        have := hdeg (Sum.inl i)
        rw [if_pos ⟨i, rfl⟩] at this
        exact Nat.le_of_succ_le_succ this
      obtain ⟨blocks, b1, b2, b3, ev, b4, b5⟩ := L_lib_3290.fits_lower f hf0 G
        (fun v => @Finset.filter _ (fun w => G.Adj v w) (fun _ => Classical.propDecidable _) Finset.univ)
        (fun v w => by rw [L_lib_3290.mfg]; exact ⟨fun h => h.2, fun h => ⟨@Finset.mem_univ _ _ _, h⟩⟩)
        hd2 (fun v => (Nat.le_add_right _ _).trans (hdeg v)) hf
      refine ⟨blocks, ⟨b1, b2, b3⟩, ?_⟩
      refine le_trans (le_of_eq ?_) b5
      congr 2
      ext A
      rw [L_lib_3290.mfg, b4]
    · rintro ⟨blocks, ⟨b1, b2, b3⟩, b4⟩
      obtain ⟨G, g1, g2⟩ := L_lib_3290.fits_upper (h := h) blocks _ b1 b2
        (fun A => L_lib_3290.mfg _ _ _ A) b4
      refine ⟨G, ?_, fun S => (b3 S).trans (g2 S)⟩
      intro v
      obtain ⟨N, n1, n2, n3⟩ := g1 v
      have hle : (@Finset.filter _ (fun w => G.Adj v w)
          (fun _ => Classical.propDecidable _) Finset.univ).card ≤ N.card :=
        Finset.card_le_card (fun w hw => n1 w ((L_lib_3290.mfg _ _ _ _).1 hw).2)
      by_cases hv : ∃ i : Fin n, v = Sum.inl i
      · rw [if_pos hv]
        exact Nat.succ_le_succ (hle.trans (n3 hv))
      · rw [if_neg hv]
        exact hle.trans n2
  · rintro blocks ⟨b1, b2, b3⟩ hne k
    refine L_lib_3290.circuit_iff blocks b1 b2 hne _ ?_ _ ?_ k
    · intro x
      rw [@decide_eq_true_iff _ (Classical.propDecidable _), b3]
      refine forall_congr' fun A => forall_congr' fun hA => ?_
      rw [Finset.not_subset]
      refine exists_congr fun i => and_congr_right fun hi => ?_
      rw [L_lib_3290.mfg]
      constructor
      · intro h
        by_contra h'
        exact h ⟨@Finset.mem_univ _ _ _, by simpa using h'⟩
      · rintro h ⟨_, h'⟩
        rw [h] at h'
        exact Bool.noConfusion h'
    · intro i
      rw [@Finset.mem_biUnion]
