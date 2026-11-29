import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_485

open SimpleGraph

def Sol {d k m : ℕ} (J : SimpleGraph (Fin m)) (π : Fin k → Fin d ⊕ Fin m) (z : Fin d → Fin 3)
    (U : Fin m → Fin 3 → Prop) (B : Fin m → Fin m → Fin 3 → Fin 3 → Prop)
    (x : Fin k → Fin 3) : Prop :=
  ∃ y : Fin m → Fin 3, (∀ i, Sum.elim z y (π i) = x i) ∧ (∀ u, U u (y u)) ∧
    ∀ u w, J.Adj u w → B u w (y u) (y w)

def Rep {d k m m' : ℕ} (J : SimpleGraph (Fin m)) (π : Fin k → Fin d ⊕ Fin m)
    (J' : SimpleGraph (Fin m')) (π' : Fin k → Fin d ⊕ Fin m') : Prop :=
  ∀ (z : Fin d → Fin 3) (U : Fin m → Fin 3 → Prop) (B : Fin m → Fin m → Fin 3 → Fin 3 → Prop),
    ∃ (ok : Prop) (U' : Fin m' → Fin 3 → Prop) (B' : Fin m' → Fin m' → Fin 3 → Fin 3 → Prop),
      ∀ x, Sol J π z U B x ↔ ok ∧ Sol J' π' z U' B' x

theorem rep_refl {d k m : ℕ} (J : SimpleGraph (Fin m)) (π : Fin k → Fin d ⊕ Fin m) :
    Rep J π J π :=
  fun _ U B => ⟨True, U, B, fun _ => by simp⟩

theorem rep_trans {d k m1 m2 m3 : ℕ} {J1 : SimpleGraph (Fin m1)} {π1 : Fin k → Fin d ⊕ Fin m1}
    {J2 : SimpleGraph (Fin m2)} {π2 : Fin k → Fin d ⊕ Fin m2}
    {J3 : SimpleGraph (Fin m3)} {π3 : Fin k → Fin d ⊕ Fin m3}
    (h12 : Rep J1 π1 J2 π2) (h23 : Rep J2 π2 J3 π3) : Rep J1 π1 J3 π3 := by
  intro z U B
  obtain ⟨ok1, U2, B2, h1⟩ := h12 z U B
  obtain ⟨ok2, U3, B3, h2⟩ := h23 z U2 B2
  exact ⟨ok1 ∧ ok2, U3, B3, fun x => by rw [h1, h2]; tauto⟩

noncomputable def outs {d k m : ℕ} (π : Fin k → Fin d ⊕ Fin m) : ℕ :=
  Nat.card {i : Fin k // ∃ v, π i = Sum.inr v}

theorem key_inr {d m : ℕ} (p : Fin d ⊕ Fin m) : (∃ v, p = Sum.inr v) ↔ ∀ a, p ≠ Sum.inl a := by
  cases p with
  | inl a' => exact ⟨fun ⟨v, hv⟩ => absurd hv (by simp), fun h => absurd rfl (h a')⟩
  | inr w => exact ⟨fun _ a => by simp, fun _ => ⟨w, rfl⟩⟩

theorem outs_eq {d k m m' : ℕ} (π : Fin k → Fin d ⊕ Fin m) (π' : Fin k → Fin d ⊕ Fin m')
    (h : ∀ i a, π i = Sum.inl a ↔ π' i = Sum.inl a) : outs π = outs π' := by
  unfold outs
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro i
  rw [key_inr, key_inr]
  exact forall_congr' fun a => not_congr (h i a)

theorem site_map {d k m' : ℕ} (v : Fin (m' + 1)) (π : Fin k → Fin d ⊕ Fin (m' + 1))
    (π' : Fin k → Fin d ⊕ Fin m') (hπ' : ∀ i, Sum.map id v.succAbove (π' i) = π i)
    (z : Fin d → Fin 3) (y : Fin (m' + 1) → Fin 3) (i : Fin k) :
    Sum.elim z y (π i) = Sum.elim z (fun w => y (v.succAbove w)) (π' i) := by
  rw [← hπ' i]; cases π' i <;> rfl

theorem site_ins {d k m' : ℕ} (v : Fin (m' + 1)) (π : Fin k → Fin d ⊕ Fin (m' + 1))
    (π' : Fin k → Fin d ⊕ Fin m') (hπ' : ∀ i, Sum.map id v.succAbove (π' i) = π i)
    (z : Fin d → Fin 3) (c : Fin 3) (y' : Fin m' → Fin 3) (i : Fin k) :
    Sum.elim z (Fin.insertNth (α := fun _ => Fin 3) v c y') (π i) = Sum.elim z y' (π' i) := by
  rw [site_map v π π' hπ']; simp

theorem cases_v {m' : ℕ} (v u : Fin (m' + 1)) : u = v ∨ ∃ w, u = v.succAbove w := by
  rcases eq_or_ne u v with h | h
  · exact Or.inl h
  · obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq h
    exact Or.inr ⟨w, hw.symm⟩

theorem move0 {d k m' : ℕ} (J : SimpleGraph (Fin (m' + 1))) (π : Fin k → Fin d ⊕ Fin (m' + 1))
    (v : Fin (m' + 1)) (π' : Fin k → Fin d ⊕ Fin m')
    (hπ' : ∀ i, Sum.map id v.succAbove (π' i) = π i) (hiso : ∀ q, ¬ J.Adj v q) :
    Rep J π (J.comap v.succAbove) π' := by
  intro z U B
  refine ⟨∃ c, U v c, fun u => U (v.succAbove u), fun u w => B (v.succAbove u) (v.succAbove w),
    fun x => ?_⟩
  constructor
  · rintro ⟨y, hs, hu, hb⟩
    refine ⟨⟨y v, hu v⟩, fun w => y (v.succAbove w), fun i => ?_, fun u => hu _,
      fun u w h => hb _ _ h⟩
    rw [← hs i, site_map v π π' hπ']
  · rintro ⟨⟨c, hc⟩, y', hs, hu, hb⟩
    refine ⟨Fin.insertNth (α := fun _ => Fin 3) v c y', fun i => ?_, fun u => ?_,
      fun p q hpq => ?_⟩
    · rw [site_ins v π π' hπ', hs i]
    · rcases cases_v v u with rfl | ⟨w, rfl⟩
      · simpa using hc
      · simpa using hu w
    · rcases cases_v v p with rfl | ⟨a, rfl⟩
      · exact absurd hpq (hiso _)
      rcases cases_v v q with rfl | ⟨b, rfl⟩
      · exact absurd hpq.symm (hiso _)
      simpa using hb a b hpq

theorem move1 {d k m' : ℕ} (J : SimpleGraph (Fin (m' + 1))) (π : Fin k → Fin d ⊕ Fin (m' + 1))
    (v : Fin (m' + 1)) (π' : Fin k → Fin d ⊕ Fin m')
    (hπ' : ∀ i, Sum.map id v.succAbove (π' i) = π i) (w1 : Fin m')
    (hadj : J.Adj v (v.succAbove w1)) (honly : ∀ q, J.Adj v q → q = v.succAbove w1) :
    Rep J π (J.comap v.succAbove) π' := by
  intro z U B
  refine ⟨True, fun u a => U (v.succAbove u) a ∧
      (u = w1 → ∃ c, U v c ∧ B (v.succAbove u) v a c ∧ B v (v.succAbove u) c a),
    fun u w => B (v.succAbove u) (v.succAbove w), fun x => ?_⟩
  constructor
  · rintro ⟨y, hs, hu, hb⟩
    refine ⟨trivial, fun w => y (v.succAbove w), fun i => ?_, fun u => ⟨hu _, ?_⟩,
      fun u w h => hb _ _ h⟩
    · rw [← hs i, site_map v π π' hπ']
    · rintro rfl
      exact ⟨y v, hu v, hb _ _ hadj.symm, hb _ _ hadj⟩
  · rintro ⟨-, y', hs, hu, hb⟩
    obtain ⟨c, hc, hc1, hc2⟩ := (hu w1).2 rfl
    refine ⟨Fin.insertNth (α := fun _ => Fin 3) v c y', fun i => ?_, fun u => ?_,
      fun p q hpq => ?_⟩
    · rw [site_ins v π π' hπ', hs i]
    · rcases cases_v v u with rfl | ⟨w, rfl⟩
      · simpa using hc
      · simpa using (hu w).1
    · rcases cases_v v p with rfl | ⟨a, rfl⟩
      · obtain rfl := honly _ hpq
        simpa using hc2
      rcases cases_v v q with rfl | ⟨b, rfl⟩
      · have hab : a = w1 := Fin.succAbove_right_injective (honly _ hpq.symm)
        subst hab
        simpa using hc1
      simpa using hb a b hpq

theorem move2 {d k m' : ℕ} (J : SimpleGraph (Fin (m' + 1))) (π : Fin k → Fin d ⊕ Fin (m' + 1))
    (v : Fin (m' + 1)) (π' : Fin k → Fin d ⊕ Fin m')
    (hπ' : ∀ i, Sum.map id v.succAbove (π' i) = π i) (w1 w2 : Fin m') (hne : w1 ≠ w2)
    (h1 : J.Adj v (v.succAbove w1)) (h2 : J.Adj v (v.succAbove w2))
    (honly : ∀ q, J.Adj v q → q = v.succAbove w1 ∨ q = v.succAbove w2) :
    Rep J π (J.comap v.succAbove ⊔ edge w1 w2) π' := by
  intro z U B
  let F : Fin 3 → Fin 3 → Prop := fun a b => ∃ c, U v c ∧ B (v.succAbove w1) v a c ∧
    B v (v.succAbove w1) c a ∧ B (v.succAbove w2) v b c ∧ B v (v.succAbove w2) c b
  refine ⟨True, fun u => U (v.succAbove u), fun u w a b =>
    (J.Adj (v.succAbove u) (v.succAbove w) → B (v.succAbove u) (v.succAbove w) a b) ∧
    (u = w1 → w = w2 → F a b) ∧ (u = w2 → w = w1 → F b a), fun x => ?_⟩
  constructor
  · rintro ⟨y, hs, hu, hb⟩
    have hF : F (y (v.succAbove w1)) (y (v.succAbove w2)) :=
      ⟨y v, hu v, hb _ _ h1.symm, hb _ _ h1, hb _ _ h2.symm, hb _ _ h2⟩
    refine ⟨trivial, fun w => y (v.succAbove w), fun i => ?_, fun u => hu _,
      fun u w _ => ⟨fun h => hb _ _ h, ?_, ?_⟩⟩
    · rw [← hs i, site_map v π π' hπ']
    · rintro rfl rfl; exact hF
    · rintro rfl rfl; exact hF
  · rintro ⟨-, y', hs, hu, hb⟩
    have hj : (J.comap v.succAbove ⊔ edge w1 w2).Adj w1 w2 := by
      rw [sup_adj, edge_adj]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
    obtain ⟨c, hc, hc1, hc2, hc3, hc4⟩ := (hb w1 w2 hj).2.1 rfl rfl
    refine ⟨Fin.insertNth (α := fun _ => Fin 3) v c y', fun i => ?_, fun u => ?_,
      fun p q hpq => ?_⟩
    · rw [site_ins v π π' hπ', hs i]
    · rcases cases_v v u with rfl | ⟨w, rfl⟩
      · simpa using hc
      · simpa using hu w
    · rcases cases_v v p with rfl | ⟨a, rfl⟩
      · rcases honly _ hpq with rfl | rfl
        · simpa using hc2
        · simpa using hc4
      rcases cases_v v q with rfl | ⟨b, rfl⟩
      · rcases honly _ hpq.symm with h | h
        · obtain rfl := Fin.succAbove_right_injective h
          simpa using hc1
        · obtain rfl := Fin.succAbove_right_injective h
          simpa using hc3
      have hj2 : (J.comap v.succAbove ⊔ edge w1 w2).Adj a b := by
        rw [sup_adj]; exact Or.inl hpq
      simpa using (hb a b hj2).1 hpq

theorem acyc2 {m' : ℕ} (J : SimpleGraph (Fin (m' + 1))) (hJ : J.IsAcyclic) (v : Fin (m' + 1))
    (w1 w2 : Fin m') (hne : w1 ≠ w2)
    (h1 : J.Adj v (v.succAbove w1)) (h2 : J.Adj v (v.succAbove w2)) :
    (J.comap v.succAbove ⊔ edge w1 w2).IsAcyclic := by
  refine IsAcyclic.sup_edge_of_not_reachable ?_ (hJ.of_comap v.succAboveEmb)
  rintro ⟨p⟩
  let f : J.comap v.succAbove →g J := ⟨v.succAbove, fun h => h⟩
  let q : J.Walk (v.succAbove w1) (v.succAbove w2) := p.toPath.1.map f
  have hq : q.IsPath := p.toPath.2.map Fin.succAbove_right_injective
  have hv : v ∉ q.support := by
    simp only [q, Walk.support_map, List.mem_map, not_exists, not_and]
    intro x _ hx
    exact Fin.succAbove_ne v x hx
  let p1 : J.Walk (v.succAbove w1) v := Walk.cons h1.symm Walk.nil
  have hp1 : p1.IsPath := by
    simp only [p1, Walk.cons_isPath_iff, Walk.support_nil, List.mem_singleton]
    exact ⟨Walk.IsPath.nil, h1.ne.symm⟩
  have hmem := hJ.mem_support_of_ne_mem_support_of_adj_of_isPath hp1 hq h2 hv
  simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h
  · exact hne (Fin.succAbove_right_injective h).symm
  · exact h2.ne h.symm

theorem count {m : ℕ} (J : SimpleGraph (Fin m)) [DecidableRel J.Adj] (hJ : J.IsAcyclic)
    (P : Fin m → Prop) (h3 : ∀ v, ¬ P v → 3 ≤ J.degree v) : m ≤ 2 * Nat.card {v // P v} := by
  classical
  set S := Finset.univ.filter P with hSdef
  set N := Finset.univ.filter (fun v => ¬ P v) with hNdef
  set S0 := S.filter (fun v => J.degree v = 0) with hS0def
  have hcardS : Nat.card {v // P v} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hNS : S.card + N.card = m := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) P
    simpa using this
  have hsum := J.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v, J.degree v = ∑ v ∈ S, J.degree v + ∑ v ∈ N, J.degree v :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hN : 3 * N.card ≤ ∑ v ∈ N, J.degree v := by
    have : ∑ v ∈ N, 3 ≤ ∑ v ∈ N, J.degree v :=
      Finset.sum_le_sum fun v hv => h3 v (Finset.mem_filter.1 hv).2
    simpa [mul_comm] using this
  have hS : S.card ≤ ∑ v ∈ S, J.degree v + S0.card := by
    rw [show S0.card = ∑ v ∈ S, if J.degree v = 0 then 1 else 0 from Finset.card_filter _ _,
      ← Finset.sum_add_distrib, Finset.card_eq_sum_ones S]
    apply Finset.sum_le_sum
    intro v _
    split_ifs <;> omega
  have hE : J.edgeSet.ncard + Nat.card J.ConnectedComponent = m := by
    have := hJ.ncard_edgeSet_add_card_connectedComponent
    simpa using this
  have hEF : J.edgeFinset.card = J.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have hC : S0.card ≤ Nat.card J.ConnectedComponent := by
    have := Nat.card_le_card_of_injective (fun v : S0 => J.connectedComponentMk v.1) ?_
    · simpa using this
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hr : J.Reachable a b := ConnectedComponent.exact hab
      have ha0 : J.degree a = 0 := (Finset.mem_filter.1 ha).2
      obtain ⟨p⟩ := hr
      cases p with
      | nil => rfl
      | cons h _ =>
        exfalso
        have hmem : _ ∈ J.neighborFinset a := (J.mem_neighborFinset _ _).2 h
        rw [← J.card_neighborFinset_eq_degree, Finset.card_eq_zero] at ha0
        simp [ha0] at hmem
  rw [hcardS]
  omega

theorem forms {m : ℕ} (J : SimpleGraph (Fin m)) [DecidableRel J.Adj] (v : Fin m)
    (h : J.degree v ≤ 2) :
    (∀ q, ¬ J.Adj v q) ∨ (∃ w, J.Adj v w ∧ ∀ q, J.Adj v q → q = w) ∨
      (∃ w1 w2, w1 ≠ w2 ∧ J.Adj v w1 ∧ J.Adj v w2 ∧ ∀ q, J.Adj v q → q = w1 ∨ q = w2) := by
  rw [← J.card_neighborFinset_eq_degree] at h
  have hm : ∀ q, q ∈ J.neighborFinset v ↔ J.Adj v q := fun q => J.mem_neighborFinset v q
  obtain hc | hc | hc : (J.neighborFinset v).card = 0 ∨ (J.neighborFinset v).card = 1 ∨
      (J.neighborFinset v).card = 2 := by omega
  · rw [Finset.card_eq_zero] at hc
    left
    intro q hq
    rw [← hm, hc] at hq
    simp at hq
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
    right; left
    refine ⟨a, (hm a).1 (by simp [ha]), fun q hq => ?_⟩
    rw [← hm, ha] at hq
    simpa using hq
  · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hc
    right; right
    refine ⟨a, b, hab, (hm a).1 (by simp [he]), (hm b).1 (by simp [he]), fun q hq => ?_⟩
    rw [← hm, he] at hq
    simpa using hq

theorem core {d k : ℕ} : ∀ (m : ℕ) (J : SimpleGraph (Fin m)) (π : Fin k → Fin d ⊕ Fin m),
    J.IsAcyclic → Function.Injective π → ∃ h : ℕ, h ≤ 2 * outs π ∧
      ∃ (J' : SimpleGraph (Fin h)) (π' : Fin k → Fin d ⊕ Fin h), J'.IsAcyclic ∧
        Function.Injective π' ∧ (∀ i a, π i = Sum.inl a ↔ π' i = Sum.inl a) ∧
        Rep J π J' π' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro J π hJ hπ
  classical
  by_cases hm : m ≤ 2 * outs π
  · exact ⟨m, hm, J, π, hJ, hπ, fun _ _ => Iff.rfl, rep_refl J π⟩
  have hsite : Nat.card {v : Fin m // ∃ i, π i = Sum.inr v} ≤ outs π := by
    unfold outs
    refine Nat.card_le_card_of_injective (fun v => ⟨v.2.choose, v.1, v.2.choose_spec⟩) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [Subtype.mk.injEq] at hab
    have e1 := ha.choose_spec
    have e2 := hb.choose_spec
    rw [hab, e2] at e1
    exact Subtype.ext (Sum.inr.inj e1).symm
  obtain ⟨v, hv, hdeg⟩ : ∃ v, (∀ i, π i ≠ Sum.inr v) ∧ J.degree v ≤ 2 := by
    by_contra hcon
    have := count J hJ (fun v => ∃ i, π i = Sum.inr v) (fun v hv' => ?_)
    · omega
    · by_contra hlt
      exact hcon ⟨v, fun i hi => hv' ⟨i, hi⟩, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := v.pos; omega⟩
  have hex : ∀ i, ∃ q : Fin d ⊕ Fin m', Sum.map id v.succAbove q = π i := by
    intro i
    rcases hq : π i with a | w
    · exact ⟨Sum.inl a, rfl⟩
    · have hw : w ≠ v := fun h => hv i (h ▸ hq)
      obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hw
      exact ⟨Sum.inr u, by simp [hu]⟩
  choose π' hπ' using hex
  have hπ'inj : Function.Injective π' := fun a b hab => hπ (by rw [← hπ' a, ← hπ' b, hab])
  have hinl : ∀ i a, π i = Sum.inl a ↔ π' i = Sum.inl a := by
    intro i a
    rw [← hπ' i]
    cases π' i <;> simp
  have hout : outs π = outs π' := outs_eq π π' hinl
  have step : ∃ J' : SimpleGraph (Fin m'), J'.IsAcyclic ∧ Rep J π J' π' := by
    rcases forms J v hdeg with h0 | ⟨w, hw, honly⟩ | ⟨w1, w2, hne, h1, h2, honly⟩
    · exact ⟨_, hJ.of_comap v.succAboveEmb, move0 J π v π' hπ' h0⟩
    · obtain ⟨w', rfl⟩ := Fin.exists_succAbove_eq hw.ne.symm
      exact ⟨_, hJ.of_comap v.succAboveEmb, move1 J π v π' hπ' w' hw honly⟩
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq h1.ne.symm
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq h2.ne.symm
      have hab : a ≠ b := fun h => hne (h ▸ rfl)
      exact ⟨_, acyc2 J hJ v a b hab h1 h2, move2 J π v π' hπ' a b hab h1 h2 honly⟩
  obtain ⟨J', hJ', hrep⟩ := step
  obtain ⟨h, hh, J'', π'', hJ'', hπ'', hinl', hrep'⟩ := ih m' (by omega) J' π' hJ' hπ'inj
  exact ⟨h, by rw [hout]; exact hh, J'', π'', hJ'', hπ'', fun i a => (hinl i a).trans (hinl' i a),
    rep_trans hrep hrep'⟩

def U0 {d n : ℕ} (G : SimpleGraph (Fin d ⊕ Fin n)) (z : Fin d → Fin 3) : Fin n → Fin 3 → Prop :=
  fun w c => ∀ a, G.Adj (Sum.inl a) (Sum.inr w) → z a ≠ c

def ok0 {d n : ℕ} (G : SimpleGraph (Fin d ⊕ Fin n)) (z : Fin d → Fin 3) : Prop :=
  ∀ a b, G.Adj (Sum.inl a) (Sum.inl b) → z a ≠ z b

theorem init {d n k : ℕ} (G : SimpleGraph (Fin d ⊕ Fin n)) (port : Fin k → Fin d ⊕ Fin n)
    (z : Fin d → Fin 3) (x : Fin k → Fin 3) :
    (∃ c : Fin d ⊕ Fin n → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧
      (∀ a, c (Sum.inl a) = z a) ∧ ∀ i, c (port i) = x i) ↔
    ok0 G z ∧ Sol (G.comap Sum.inr) port z (U0 G z) (fun _ _ a b => a ≠ b) x := by
  constructor
  · rintro ⟨c, hc, hz, hx⟩
    refine ⟨fun a b hab => ?_, fun w => c (Sum.inr w), fun i => ?_, fun w a ha => ?_,
      fun u w huw => hc _ _ huw⟩
    · rw [← hz a, ← hz b]; exact hc _ _ hab
    · rw [← hx i]; cases port i <;> simp [hz]
    · rw [← hz a]; exact hc _ _ ha
  · rintro ⟨hok, y, hs, hu, hb⟩
    refine ⟨Sum.elim z y, fun u v huv => ?_, fun a => rfl, hs⟩
    rcases u with a | u <;> rcases v with b | v
    · exact hok a b huv
    · exact hu v a huv
    · exact (hu u b huv.symm).symm
    · exact hb u v huv

theorem edge_iff {h : ℕ} (J : SimpleGraph (Fin h)) (R : Fin h → Fin h → Prop) :
    (∀ u w, J.Adj u w → R u w) ↔
      ∀ e : {p : Fin h × Fin h // p.1 < p.2 ∧ J.Adj p.1 p.2}, R e.1.1 e.1.2 ∧ R e.1.2 e.1.1 := by
  constructor
  · intro H e
    exact ⟨H _ _ e.2.2, H _ _ e.2.2.symm⟩
  · intro H u w huw
    rcases lt_trichotomy u w with hlt | heq | hgt
    · exact (H ⟨(u, w), hlt, huw⟩).1
    · subst heq; exact absurd huw J.irrefl
    · exact (H ⟨(w, u), hgt, huw.symm⟩).2

theorem outs_card {d k m : ℕ} (π : Fin k → Fin d ⊕ Fin m)
    [DecidablePred (fun i => ∃ v, π i = Sum.inr v)] :
    outs π = (Finset.univ.filter (fun i => ∃ v, π i = Sum.inr v)).card := by
  unfold outs
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end PEqualNP.Outside.L_pcx_485

theorem PEqualNP.Outside.L_pcx_485 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d n k : Nat) (G : SimpleGraph (Fin d ⊕ Fin n))
    (port : Fin k ↪ (Fin d ⊕ Fin n)),
  (G.comap (Sum.inr : Fin n → Fin d ⊕ Fin n)).IsAcyclic →
  let outside := Finset.univ.filter (fun i : Fin k => ∃ v : Fin n, port i = Sum.inr v)
  ∃ h : Nat, h ≤ 2 * outside.card ∧
    ∃ (J : SimpleGraph (Fin h)) (site : Fin k ↪ (Fin d ⊕ Fin h)),
      J.IsAcyclic ∧
      (∀ (i : Fin k) (a : Fin d), port i = Sum.inl a ↔ site i = Sum.inl a) ∧
      let Edge := {p : Fin h × Fin h // p.1 < p.2 ∧ J.Adj p.1 p.2}
      ∃ (ok : (Fin d → Fin 3) → Bool)
        (unary : (Fin d → Fin 3) → Fin h → Fin 3 → Bool)
        (binary : (Fin d → Fin 3) → Edge → Fin 3 → Fin 3 → Bool),
        ∀ (z : Fin d → Fin 3) (x : Fin k → Fin 3),
          (∃ c : (Fin d ⊕ Fin n) → Fin 3,
            (∀ u v, G.Adj u v → c u ≠ c v) ∧
            (∀ a, c (Sum.inl a) = z a) ∧ ∀ i, c (port i) = x i) ↔
          ok z = true ∧ ∃ y : Fin h → Fin 3,
            (∀ i, Sum.elim z y (site i) = x i) ∧
            (∀ u, unary z u (y u) = true) ∧
            ∀ e : Edge, binary z e (y e.val.1) (y e.val.2) = true := by
  intro d n k G port hG outside
  classical
  obtain ⟨h, hh, J, π, hJ, hπ, hinl, hrep⟩ :=
    PEqualNP.Outside.L_pcx_485.core n (G.comap Sum.inr) (port : Fin k → Fin d ⊕ Fin n) hG
      port.injective
  refine ⟨h, ?_, J, ⟨π, hπ⟩, hJ, hinl, ?_⟩
  · rw [PEqualNP.Outside.L_pcx_485.outs_card] at hh
    simp only [outside]
    convert hh using 3
    ext i
    simp
  · intro Edge
    have key : ∀ z : Fin d → Fin 3, ∃ (ok : Prop) (U' : Fin h → Fin 3 → Prop)
        (B' : Fin h → Fin h → Fin 3 → Fin 3 → Prop), ∀ x : Fin k → Fin 3,
        (∃ c : Fin d ⊕ Fin n → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧
          (∀ a, c (Sum.inl a) = z a) ∧ ∀ i, c (port i) = x i) ↔
        ok ∧ PEqualNP.Outside.L_pcx_485.Sol J π z U' B' x := by
      intro z
      obtain ⟨ok, U', B', hr⟩ := hrep z (PEqualNP.Outside.L_pcx_485.U0 G z)
        (fun _ _ a b => a ≠ b)
      exact ⟨PEqualNP.Outside.L_pcx_485.ok0 G z ∧ ok, U', B', fun x => by
        rw [PEqualNP.Outside.L_pcx_485.init G port z x, hr]; tauto⟩
    choose ok U' B' hkey using key
    refine ⟨fun z => decide (ok z), fun z u a => decide (U' z u a),
      fun z e a b => decide (B' z e.1.1 e.1.2 a b ∧ B' z e.1.2 e.1.1 b a), fun z x => ?_⟩
    rw [hkey z x]
    simp only [decide_eq_true_eq]
    apply and_congr_right
    intro _
    unfold PEqualNP.Outside.L_pcx_485.Sol
    apply exists_congr
    intro y
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    exact PEqualNP.Outside.L_pcx_485.edge_iff J (fun u w => B' z u w (y u) (y w))
