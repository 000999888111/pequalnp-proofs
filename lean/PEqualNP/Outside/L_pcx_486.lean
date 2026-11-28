import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_486_aux

def IsCactus {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (u v : V), G.Adj u v → ∀ p q : G.Walk u v,
    p.IsPath → q.IsPath → 2 ≤ p.length → 2 ≤ q.length → p = q

lemma walk_map_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {u v : V} :
    Function.Injective (SimpleGraph.Walk.map f : G.Walk u v → H.Walk (f u) (f v)) := by
  intro p q h
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at h
  | @cons a b c hab p' ih =>
    cases q with
    | nil => simp at h
    | @cons _ b' _ hab' q' =>
      simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.cons.injEq] at h
      have hbb : b = b' := hf h.1
      subst hbb
      congr 1
      exact ih (eq_of_heq h.2)

lemma isPath_map_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (p.map f).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [SimpleGraph.Walk.support_map]
  exact hp.support_nodup.map hf

lemma isCycle_map_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    (c.map f).IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.edges_map]
    exact hc.edges_nodup.map (Sym2.map.injective hf)
  · intro h
    exact hc.ne_nil (by cases c with | nil => rfl | cons _ _ => simp at h)
  · cases c with
    | nil => exact absurd rfl hc.ne_nil
    | cons _ _ =>
      simp only [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_cons, List.map_cons, List.tail_cons]
      exact hc.support_nodup.map hf

lemma isCactus_mono {V : Type*} {G H : SimpleGraph V} (hsub : H ≤ G) (hcac : IsCactus G) :
    IsCactus H := by
  intro u v huv p q hp hq hp2 hq2
  let f : H →g G := ⟨id, fun h => hsub h⟩
  have hmap := hcac u v (hsub huv) (p.map f) (q.map f)
    (isPath_map_of_injective f Function.injective_id hp)
    (isPath_map_of_injective f Function.injective_id hq)
    (by rw [SimpleGraph.Walk.length_map]; exact hp2)
    (by rw [SimpleGraph.Walk.length_map]; exact hq2)
  exact walk_map_injective f Function.injective_id hmap

lemma isCactus_induce {V : Type*} {G : SimpleGraph V} (S : Set V) (hcac : IsCactus G) :
    IsCactus (G.induce S) := by
  intro u v huv p q hp hq hp2 hq2
  let f : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  have hmap := hcac u.1 v.1 huv (p.map f.toHom) (q.map f.toHom)
    (isPath_map_of_injective f.toHom f.injective hp)
    (isPath_map_of_injective f.toHom f.injective hq)
    ((SimpleGraph.Walk.length_map f.toHom p).symm ▸ hp2)
    ((SimpleGraph.Walk.length_map f.toHom q).symm ▸ hq2)
  exact walk_map_injective f.toHom f.injective hmap

lemma walk_mem_edges_of_mem_support {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hpos : 1 ≤ p.length) {z : V} (hz : z ∈ p.support) :
    ∃ e ∈ p.edges, z ∈ e := by
  induction p with
  | nil => simp at hpos
  | @cons a b d hab p' ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨s(z, b), by simp, by simp⟩
    · cases p' with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz'
        subst hz'
        exact ⟨s(a, z), by simp, by simp⟩
      | @cons _ b2 _ hbb2 p'' =>
        obtain ⟨e, he, hze⟩ := ih (by simp) hz'
        exact ⟨e, List.mem_cons_of_mem _ he, hze⟩

lemma sum_sub_two_le {ι : Type*} (s : Finset ι) (f : ι → Nat) :
    ∑ i ∈ s, (f i - 2) ≤ (∑ i ∈ s, f i) - 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    omega

lemma forest_card_bound {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) (P : Finset (Fin n))
    (hdeg : ∀ v : Fin n, v ∉ P → 3 ≤ (Finset.univ.filter (fun w => G.Adj v w)).card) :
    n ≤ P.card + 3 * (P.card - 2) := by
  classical
  have hbound : ∀ (U : Finset (Fin n)),
      (∀ u ∈ U, ∀ w : Fin n, G.Adj u w → w ∈ U) →
      (∀ u ∈ U, u ∉ P → 3 ≤ (U.filter (fun w => G.Adj u w)).card) →
      (U \ P).card ≤ 3 * ((U ∩ P).card - 2) := by
    intro U hclosed hdegU
    have hcomp : ∀ (C : Finset (Fin n)), C ⊆ U → C.Nonempty →
        (∀ u ∈ C, ∀ w ∈ C, G.Reachable u w) →
        (∀ u ∈ C, ∀ w : Fin n, G.Adj u w → w ∈ C) →
        (C \ P).card ≤ (C ∩ P).card - 2 := by
      intro C hCU hCne hCreach hCcl
      by_cases h1 : C.card ≤ 1
      · obtain ⟨v, hv⟩ := hCne
        have hCeq : C = {v} := by
          ext x
          simp only [Finset.mem_singleton]
          exact ⟨fun hx => Finset.card_le_one.mp h1 x hx v hv, fun hx => hx ▸ hv⟩
        subst hCeq
        have hvP : v ∈ P := by
          by_contra hvnotP
          have h3 := hdegU v (hCU (Finset.mem_singleton_self v)) hvnotP
          have h0 : (U.filter (fun w => G.Adj v w)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro w _ hvw
            have hwC := hCcl v (Finset.mem_singleton_self v) w hvw
            rw [Finset.mem_singleton] at hwC
            subst hwC
            exact G.loopless.irrefl w hvw
          omega
        simp [hvP]
      · have hgt1 : 2 ≤ C.card := by omega
        obtain ⟨v0, hv0⟩ := hCne
        haveI : Nonempty C := ⟨⟨v0, hv0⟩⟩
        let H : SimpleGraph C := G.induce (C : Set (Fin n))
        have hHconn : H.Connected := SimpleGraph.Connected.mk (fun a b => by
          obtain ⟨p⟩ := hCreach a.1 a.2 b.1 b.2
          have hpC_aux : ∀ {x y : Fin n} (q : G.Walk x y), x ∈ C → ∀ z ∈ q.support, z ∈ C := by
            intro x y q
            induction q with
            | nil => intro hx z hz; simp at hz; exact hz ▸ hx
            | @cons u v w huv q' ih =>
              intro hu z hz
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact hu
              · exact ih (hCcl u hu v huv) z hz'
          exact ⟨p.induce (C : Set (Fin n)) (hpC_aux p a.2)⟩)
        have hHacyc : H.IsAcyclic := by
          intro a c hc
          let f : H ↪g G := SimpleGraph.Embedding.induce (C : Set (Fin n))
          exact hacyc (c.map f.toHom) (isCycle_map_of_injective f.toHom f.injective hc)
        have hHtree : H.IsTree := ⟨hHconn, hHacyc⟩
        have hedge : H.edgeFinset.card + 1 = Fintype.card C := hHtree.card_edgeFinset
        have hsum_deg : ∑ a : C, (Finset.univ.filter (fun b : C => H.Adj a b)).card = 2 * (C.card - 1) := by
          have hhs := H.sum_degrees_eq_twice_card_edges
          have hdeg_eq : ∀ a : C, H.degree a = (Finset.univ.filter (fun b : C => H.Adj a b)).card := by
            intro a
            rw [SimpleGraph.degree]
            congr 1; ext b; simp [SimpleGraph.mem_neighborFinset]
          have hcard_c : Fintype.card C = C.card := Fintype.card_coe C
          simp only [hdeg_eq] at hhs
          omega
        have hdeg_ge1 : ∀ a : C, 1 ≤ (Finset.univ.filter (fun b : C => H.Adj a b)).card := by
          intro a
          obtain ⟨b, hbC, hba⟩ : ∃ b ∈ C, b ≠ a.1 := by
            by_contra hall; push Not at hall
            have : C.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy => (hall x hx).trans (hall y hy).symm)
            omega
          obtain ⟨p⟩ := hHconn a ⟨b, hbC⟩
          cases p with
          | nil => exact absurd rfl hba
          | @cons _ w _ haw _ =>
            exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, haw⟩⟩
        have hdeg_ge3 : ∀ a : C, a.1 ∉ P → 3 ≤ (Finset.univ.filter (fun b : C => H.Adj a b)).card := by
          intro a haP
          have h3 := hdegU a.1 (hCU a.2) haP
          have heq : (Finset.univ.filter (fun b : C => H.Adj a b)).card = (U.filter (fun w => G.Adj a.1 w)).card := by
            apply Finset.card_bij (fun b _ => b.1)
            · intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
              exact Finset.mem_filter.mpr ⟨hCU b.2, hb⟩
            · intro b1 _ b2 _ h; exact Subtype.ext h
            · intro w hw
              simp only [Finset.mem_filter] at hw
              exact ⟨⟨w, hCcl a.1 a.2 w hw.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩, rfl⟩
          omega
        have hlow : 3 * (C \ P).card + (C ∩ P).card ≤ ∑ a : C, (Finset.univ.filter (fun b : C => H.Adj a b)).card := by
          have hsplit : ∑ a : C, (if a.1 ∈ P then 1 else 3) ≤ ∑ a : C, (Finset.univ.filter (fun b : C => H.Adj a b)).card := by
            apply Finset.sum_le_sum; intro a _
            by_cases ha : a.1 ∈ P
            · simp only [ha, ↓reduceIte]; exact hdeg_ge1 a
            · simp only [ha, ↓reduceIte]; exact hdeg_ge3 a ha
          have hlhs : ∑ a : C, (if a.1 ∈ P then 1 else 3) = 3 * (C \ P).card + (C ∩ P).card := by
            have h1 : (∑ a : C, if a.1 ∈ P then 1 else 3) = ∑ x ∈ C, if x ∈ P then 1 else 3 :=
              Finset.sum_coe_sort C (fun x => if x ∈ P then 1 else 3)
            rw [h1, Finset.sum_ite]
            simp only [Finset.sum_const, smul_eq_mul, mul_one]
            have ha1 : (C.filter (fun x => x ∈ P)).card = (C ∩ P).card := by
              congr 1
            have ha2 : (C.filter (fun x => x ∉ P)).card = (C \ P).card := by
              congr 1; ext x; simp
            rw [ha1, ha2]; omega
          omega
        have hpart : (C \ P).card + (C ∩ P).card = C.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext x; by_cases hx : x ∈ P <;> simp [hx]
          · rw [Finset.disjoint_left]; intro x hx1 hx2
            exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
        omega
    let comps : Finset (Finset (Fin n)) :=
      U.image (fun u => U.filter (fun w => G.Reachable u w))
    have hcomp_mem : ∀ C ∈ comps, C ⊆ U ∧ C.Nonempty ∧
        (∀ u ∈ C, ∀ w ∈ C, G.Reachable u w) ∧
        (∀ u ∈ C, ∀ w : Fin n, G.Adj u w → w ∈ C) := by
      intro C hC
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hC
      refine ⟨Finset.filter_subset _ U, ⟨u0, Finset.mem_filter.mpr ⟨hu0, SimpleGraph.Reachable.refl u0⟩⟩, ?_, ?_⟩
      · intro u hu w hw
        exact ((Finset.mem_filter.mp hu).2.symm).trans (Finset.mem_filter.mp hw).2
      · intro u hu w huw
        have huU := (Finset.mem_filter.mp hu).1
        have hur := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨hclosed u huU w huw, hur.trans huw.reachable⟩
    have hdisj : Set.PairwiseDisjoint (comps : Set (Finset (Fin n))) id := by
      intro C1 hC1 C2 hC2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      apply hne
      obtain ⟨_, _, hr1, _⟩ := hcomp_mem C1 hC1
      obtain ⟨_, _, hr2, _⟩ := hcomp_mem C2 hC2
      obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hC1
      obtain ⟨u2, hu2, rfl⟩ := Finset.mem_image.mp hC2
      ext w
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hwU, h1w⟩
        exact ⟨hwU, (Finset.mem_filter.mp hx2).2.trans ((Finset.mem_filter.mp hx1).2.symm.trans h1w)⟩
      · rintro ⟨hwU, h2w⟩
        exact ⟨hwU, (Finset.mem_filter.mp hx1).2.trans ((Finset.mem_filter.mp hx2).2.symm.trans h2w)⟩
    have hbiu : comps.biUnion id = U := by
      ext x
      simp only [Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨C, hC, hxC⟩; exact (hcomp_mem C hC).1 hxC
      · intro hxU
        exact ⟨U.filter (fun w => G.Reachable x w), Finset.mem_image.mpr ⟨x, hxU, rfl⟩,
          Finset.mem_filter.mpr ⟨hxU, SimpleGraph.Reachable.refl x⟩⟩
    have hsdiff : (U \ P).card = ∑ C ∈ comps, (C \ P).card := by
      have heq : U \ P = comps.biUnion (fun C => C \ P) := by
        rw [← hbiu]; ext x; simp only [Finset.mem_sdiff, Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨⟨C, hC, hx⟩, hP⟩ => ⟨C, hC, hx, hP⟩, fun ⟨C, hC, hx, hP⟩ => ⟨⟨C, hC, hx⟩, hP⟩⟩
      rw [heq, Finset.card_biUnion]
      intro C1 hC1 C2 hC2 hne
      exact (hdisj hC1 hC2 hne).mono Finset.sdiff_subset Finset.sdiff_subset
    have hinter : (U ∩ P).card = ∑ C ∈ comps, (C ∩ P).card := by
      have heq : U ∩ P = comps.biUnion (fun C => C ∩ P) := by
        rw [← hbiu]; ext x; simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨⟨C, hC, hx⟩, hP⟩ => ⟨C, hC, hx, hP⟩, fun ⟨C, hC, hx, hP⟩ => ⟨⟨C, hC, hx⟩, hP⟩⟩
      rw [heq, Finset.card_biUnion]
      intro C1 hC1 C2 hC2 hne
      exact (hdisj hC1 hC2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [hsdiff, hinter]
    calc ∑ C ∈ comps, (C \ P).card
        ≤ ∑ C ∈ comps, ((C ∩ P).card - 2) := Finset.sum_le_sum fun C hC => by
          obtain ⟨h1, h2, h3, h4⟩ := hcomp_mem C hC
          exact hcomp C h1 h2 h3 h4
      _ ≤ (∑ C ∈ comps, (C ∩ P).card) - 2 := sum_sub_two_le comps (fun C => (C ∩ P).card)
      _ ≤ 3 * ((∑ C ∈ comps, (C ∩ P).card) - 2) := by omega
  have h1 := hbound Finset.univ (fun _ _ _ _ => Finset.mem_univ _) (fun u _ hu => hdeg u hu)
  have hpart : (Finset.univ \ P).card + P.card = n := by
    have : (Finset.univ \ P).card + (Finset.univ ∩ P).card = (Finset.univ : Finset (Fin n)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; by_cases hx : x ∈ P <;> simp [hx]
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    simpa using this
  have hint : Finset.univ ∩ P = P := by ext x; simp
  rw [hint] at h1
  omega

lemma walk_cycle_two_paths {V : Type*} {G : SimpleGraph V} {v : V}
    (c : G.Walk v v) (hc : c.IsCycle) {a b : V} (ha : a ∈ c.support) (hb : b ∈ c.support) (hab : a ≠ b) :
    ∃ (p1 p2 : G.Walk a b), p1.IsPath ∧ p2.IsPath ∧
      (∀ e ∈ p1.edges, e ∈ c.edges) ∧ (∀ e ∈ p2.edges, e ∈ c.edges) ∧
      (∀ z ∈ p1.support, z ∈ p2.support → z = a ∨ z = b) ∧
      p1.length + p2.length = c.length := by
  classical
  let c' := c.rotate a ha
  have hc' : c'.IsCycle := hc.rotate ha
  have hb' : b ∈ c'.support := (SimpleGraph.Walk.mem_support_rotate_iff c a ha).mpr hb
  let p1 := c'.takeUntil b hb'
  let p2rev := c'.dropUntil b hb'
  let p2 := p2rev.reverse
  have hcat : p1.append p2rev = c' := SimpleGraph.Walk.take_spec c' hb'
  have hsup_cat : p1.support ++ p2rev.support.tail = c'.support := by
    rw [← SimpleGraph.Walk.support_append, hcat]
  have htail_cat : p1.support.tail ++ p2rev.support.tail = c'.support.tail := by
    have := congrArg List.tail hsup_cat
    cases hp : p1.support with
    | nil => exact absurd hp (SimpleGraph.Walk.support_ne_nil p1)
    | cons h t => rw [hp] at this; simpa using this
  have hnd := hc'.support_nodup
  have hnd_split := List.nodup_append.mp (htail_cat.symm ▸ hnd)
  have hp1_path : p1.IsPath := by
    cases hp : p1.support with
    | nil => exact absurd hp (SimpleGraph.Walk.support_ne_nil p1)
    | cons h t =>
      have hh : h = a := by have := SimpleGraph.Walk.head_support p1; simp [hp] at this; exact this
      rw [hh] at hp
      have ht_eq : p1.support.tail = t := by simp [hp]
      have ha_p2 : a ∈ p2rev.support.tail := by
        have hp2_ne : ¬ p2rev.Nil := fun hnil => hab (SimpleGraph.Walk.Nil.eq hnil).symm
        have hlast : p2rev.support.getLast (SimpleGraph.Walk.support_ne_nil p2rev) = a :=
          SimpleGraph.Walk.getLast_support p2rev
        cases hps : p2rev.support with
        | nil => exact absurd hps (SimpleGraph.Walk.support_ne_nil p2rev)
        | cons h2 t2 =>
          have ht2_ne : t2 ≠ [] := by
            intro ht2
            have hls := SimpleGraph.Walk.length_support p2rev
            rw [hps, ht2] at hls; simp at hls
            exact hp2_ne hls
          have hmem_last : a ∈ t2 := by
            have hm1 := List.getLast_mem ht2_ne
            have hm2 : (h2 :: t2).getLast (by simp) = t2.getLast ht2_ne := List.getLast_cons ht2_ne
            have hm3 : (h2 :: t2).getLast (by simp) = a := by simp [← hps, hlast]
            exact (hm2.symm.trans hm3) ▸ hm1
          simpa [hps] using hmem_last
      have ha_not_t : a ∉ t := fun hat => hnd_split.2.2 a (ht_eq ▸ hat) a ha_p2 rfl
      exact SimpleGraph.Walk.IsPath.mk' (by rw [hp]; exact List.nodup_cons.mpr ⟨ha_not_t, ht_eq ▸ hnd_split.1⟩)
  have hp2_path : p2.IsPath := by
    cases hps : p2rev.support with
    | nil => exact absurd hps (SimpleGraph.Walk.support_ne_nil p2rev)
    | cons h2 t2 =>
      have hh2 : h2 = b := by have := SimpleGraph.Walk.head_support p2rev; simp [hps] at this; exact this
      rw [hh2] at hps
      have hb_p1t : b ∈ p1.support.tail := by
        have hp1_ne : ¬ p1.Nil := fun hnil => hab (SimpleGraph.Walk.Nil.eq hnil)
        have hlast : p1.support.getLast (SimpleGraph.Walk.support_ne_nil p1) = b :=
          SimpleGraph.Walk.getLast_support p1
        cases hp1s : p1.support with
        | nil => exact absurd hp1s (SimpleGraph.Walk.support_ne_nil p1)
        | cons h1 t1 =>
          have ht1_ne : t1 ≠ [] := by
            intro ht1
            have hls := SimpleGraph.Walk.length_support p1
            rw [hp1s, ht1] at hls; simp at hls
            exact hp1_ne hls
          have hmem_last : b ∈ t1 := by
            have hm1 := List.getLast_mem ht1_ne
            have hm2 : (h1 :: t1).getLast (by simp) = t1.getLast ht1_ne := List.getLast_cons ht1_ne
            have hm3 : (h1 :: t1).getLast (by simp) = b := by simp [← hp1s, hlast]
            exact (hm2.symm.trans hm3) ▸ hm1
          simpa [hp1s] using hmem_last
      have hb_not_t2 : b ∉ t2 := fun hbt2 => hnd_split.2.2 b hb_p1t b (by simpa [hps] using hbt2) rfl
      exact (SimpleGraph.Walk.IsPath.mk' (by rw [hps]; exact List.nodup_cons.mpr ⟨hb_not_t2, by simpa [hps] using hnd_split.2.1⟩)).reverse
  have hedges_cat : p1.edges ++ p2rev.edges = c'.edges := by rw [← SimpleGraph.Walk.edges_append, hcat]
  have hrot_edges : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e => (c.rotate_edges a ha).mem_iff
  refine ⟨p1, p2, hp1_path, hp2_path, ?_, ?_, ?_, ?_⟩
  · intro e he; exact (hrot_edges e).mp (hedges_cat ▸ List.mem_append_left _ he)
  · intro e he
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    exact (hrot_edges e).mp (hedges_cat ▸ List.mem_append_right _ he)
  · intro z hz1 hz2
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz2
    cases hp1s : p1.support with
    | nil => exact absurd hp1s (SimpleGraph.Walk.support_ne_nil p1)
    | cons h1 t1 =>
      have hh1 : h1 = a := by have := SimpleGraph.Walk.head_support p1; simp [hp1s] at this; exact this
      rw [hh1] at hp1s
      rw [hp1s, List.mem_cons] at hz1
      rcases hz1 with rfl | hzt1
      · exact Or.inl rfl
      · cases hp2s : p2rev.support with
        | nil => exact absurd hp2s (SimpleGraph.Walk.support_ne_nil p2rev)
        | cons h2 t2 =>
          have hh2 : h2 = b := by have := SimpleGraph.Walk.head_support p2rev; simp [hp2s] at this; exact this
          rw [hh2] at hp2s
          rw [hp2s, List.mem_cons] at hz2
          rcases hz2 with rfl | hzt2
          · exact Or.inr rfl
          · exfalso; exact hnd_split.2.2 z (by simpa [hp1s] using hzt1) z (by simpa [hp2s] using hzt2) rfl
  · have hlen := congrArg SimpleGraph.Walk.length hcat
    have hrot_len : c'.length = c.length := by
      have h1 := (c.rotate_edges a ha).perm.length_eq
      simpa only [SimpleGraph.Walk.length_edges] using h1
    simp only [SimpleGraph.Walk.length_append, hrot_len] at hlen
    simpa [p2, SimpleGraph.Walk.length_reverse] using hlen

lemma cactus_cycle_disconnects {n : Nat} (G : SimpleGraph (Fin n)) (hcac : IsCactus G)
    {v : Fin n} (c : G.Walk v v) (hc : c.IsCycle) :
    let H := G.deleteEdges c.edges.toFinset
    ∀ a ∈ c.support, ∀ b ∈ c.support, a ≠ b → ¬ H.Reachable a b := by
  classical
  intro H a ha b hb hab hreach
  obtain ⟨q0⟩ := hreach
  let q := q0.toPath.1
  have hq_path : q.IsPath := q0.toPath.2
  have hchord : ∃ (x y : Fin n) (r : H.Walk x y),
      x ∈ c.support ∧ y ∈ c.support ∧ x ≠ y ∧ r.IsPath ∧
      ∀ z ∈ r.support, z ∈ c.support → z = x ∨ z = y := by
    have haux : ∀ (len : Nat) (x y : Fin n) (r : H.Walk x y),
        r.length ≤ len → x ∈ c.support → y ∈ c.support → x ≠ y → r.IsPath →
        ∃ (x' y' : Fin n) (r' : H.Walk x' y'),
          x' ∈ c.support ∧ y' ∈ c.support ∧ x' ≠ y' ∧ r'.IsPath ∧
          ∀ z ∈ r'.support, z ∈ c.support → z = x' ∨ z = y' := by
      intro len
      induction len with
      | zero =>
        intro x y r hlen _ _ hxy _
        have hlen0 : r.length = 0 := Nat.eq_zero_of_le_zero hlen
        exact absurd (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.nil_iff_length_eq.mpr hlen0)) hxy
      | succ l ih =>
        intro x y r hlen hx hy hxy hrp
        by_cases hgood : ∀ z ∈ r.support, z ∈ c.support → z = x ∨ z = y
        · exact ⟨x, y, r, hx, hy, hxy, hrp, hgood⟩
        · push Not at hgood
          obtain ⟨z, hz_sup, hz_c, hzx, hzy⟩ := hgood
          let r1 := r.takeUntil z hz_sup
          let r2 := r.dropUntil z hz_sup
          have hcat : r1.append r2 = r := SimpleGraph.Walk.take_spec r hz_sup
          have hcat_len : r1.length + r2.length = r.length := by rw [← SimpleGraph.Walk.length_append, hcat]
          have hr2_pos : 0 < r2.length := by
            by_contra h0
            have hlen0 : r2.length = 0 := by omega
            exact hzy (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.nil_iff_length_eq.mpr hlen0))
          exact ih x z r1 (by omega) hx hz_c (Ne.symm hzx) (hrp.takeUntil hz_sup)
    exact haux q.length a b q le_rfl ha hb hab hq_path
  obtain ⟨x, y, r, hx, hy, hxy, hrp, hrint⟩ := hchord
  obtain ⟨p1, p2, hp1, hp2, hp1e, hp2e, hdisj_sup, hlen12⟩ := walk_cycle_two_paths c hc hx hy hxy
  have hc3 : 3 ≤ c.length := hc.three_le_length
  have hr_ge1 : 1 ≤ r.length := by
    by_contra h0
    have hlen0 : r.length = 0 := by omega
    exact hxy (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.nil_iff_length_eq.mpr hlen0))
  have hsub : H ≤ G := SimpleGraph.deleteEdges_le _
  let rG : G.Walk x y := r.mapLe hsub
  have hrG_path : rG.IsPath := hrp.mapLe hsub
  have hrG_edges : ∀ e ∈ rG.edges, e ∉ c.edges := by
    have haux_e : ∀ {a b : Fin n} (w : H.Walk a b), ∀ e ∈ w.edges, e ∉ c.edges := by
      intro a b w
      induction w with
      | nil => intro e he; simp at he
      | @cons u w1 z huw w' ih =>
        intro e he
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · have hnot : s(u, w1) ∉ (c.edges.toFinset : Set (Sym2 (Fin n))) := (SimpleGraph.deleteEdges_adj.mp huw).2
          simpa using hnot
        · exact ih e he'
    intro e he
    have heH : e ∈ r.edges := by simpa [rG] using he
    exact haux_e r e heH
  have hp1_pos : 1 ≤ p1.length := by
    by_contra h0
    have hlen0 : p1.length = 0 := by omega
    exact hxy (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.nil_iff_length_eq.mpr hlen0))
  have hp2_pos : 1 ≤ p2.length := by
    by_contra h0
    have hlen0 : p2.length = 0 := by omega
    exact hxy (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.nil_iff_length_eq.mpr hlen0))
  have hchoose : ∃ (pA pB : G.Walk x y), pA.IsPath ∧ pB.IsPath ∧
      (∀ e ∈ pA.edges, e ∈ c.edges) ∧ (∀ e ∈ pB.edges, e ∈ c.edges) ∧
      (∀ z ∈ pA.support, z ∈ pB.support → z = x ∨ z = y) ∧
      1 ≤ pA.length ∧ 2 ≤ pB.length := by
    by_cases h2 : 2 ≤ p2.length
    · exact ⟨p1, p2, hp1, hp2, hp1e, hp2e, hdisj_sup, hp1_pos, h2⟩
    · exact ⟨p2, p1, hp2, hp1, hp2e, hp1e, fun z h1 h2 => hdisj_sup z h2 h1, hp2_pos, by omega⟩
  obtain ⟨pA, pB, hpA, hpB, hpAe, hpBe, hdisjAB, hpA1, hpB2⟩ := hchoose
  cases hpAc : pA with
  | nil => simp [hpAc] at hpA1
  | @cons _ u _ hxu pA' =>
    have hpA'_path : pA'.IsPath := by rw [hpAc] at hpA; exact SimpleGraph.Walk.IsPath.of_cons hpA
    have hpA'rev_nd : pA'.reverse.support.Nodup := hpA'_path.reverse.support_nodup
    have hdisj_r_pA' : ∀ z ∈ rG.support, z ∈ pA'.support → z = y := by
      intro z hzr hzp
      have hzc : z ∈ c.support := by
        have h1 : z ∈ pA.support := by rw [hpAc]; exact List.mem_cons_of_mem x hzp
        cases pA' with
        | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hzp; subst hzp; exact hy
        | @cons _ w _ huw pA'' =>
          have hmem_e : ∃ e ∈ pA.edges, z ∈ e := walk_mem_edges_of_mem_support pA hpA1 h1
          obtain ⟨e, he, hze⟩ := hmem_e
          exact SimpleGraph.Walk.mem_support_of_mem_edges (hpAe e he) hze
      rcases hrint z (by simpa [rG] using hzr) hzc with rfl | rfl
      · exfalso
        have hnd : pA.support.Nodup := hpA.support_nodup
        rw [hpAc, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hzp
      · rfl
    let q1 : G.Walk x u := rG.append pA'.reverse
    have hq1_path : q1.IsPath := by
      apply SimpleGraph.Walk.IsPath.mk'
      rw [SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨hrG_path.support_nodup, hpA'rev_nd.tail, ?_⟩
      intro z hzr w hwp hzw; subst hzw
      have hzp : z ∈ pA'.support := by
        have h1 := List.mem_of_mem_tail hwp; rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      have hzy : z = y := hdisj_r_pA' z hzr hzp
      subst hzy
      have hhead : pA'.reverse.support.head (SimpleGraph.Walk.support_ne_nil _) = z := SimpleGraph.Walk.head_support _
      cases hsup : pA'.reverse.support with
      | nil => exact absurd hsup (SimpleGraph.Walk.support_ne_nil _)
      | cons h t =>
        simp [hsup] at hhead; subst hhead
        rw [hsup] at hwp hpA'rev_nd
        exact (List.nodup_cons.mp hpA'rev_nd).1 hwp
    let q2 : G.Walk x u := pB.append pA'.reverse
    have hq2_path : q2.IsPath := by
      apply SimpleGraph.Walk.IsPath.mk'
      rw [SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨hpB.support_nodup, hpA'rev_nd.tail, ?_⟩
      intro z hzb w hwp hzw; subst hzw
      have hzp : z ∈ pA'.support := by
        have h1 := List.mem_of_mem_tail hwp; rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      have hzpA : z ∈ pA.support := by rw [hpAc]; exact List.mem_cons_of_mem x hzp
      rcases hdisjAB z hzpA hzb with rfl | rfl
      · have hnd : pA.support.Nodup := hpA.support_nodup
        rw [hpAc, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hzp
      · have hhead : pA'.reverse.support.head (SimpleGraph.Walk.support_ne_nil _) = z := SimpleGraph.Walk.head_support _
        cases hsup : pA'.reverse.support with
        | nil => exact absurd hsup (SimpleGraph.Walk.support_ne_nil _)
        | cons h t =>
          simp [hsup] at hhead; subst hhead
          rw [hsup] at hwp hpA'rev_nd
          exact (List.nodup_cons.mp hpA'rev_nd).1 hwp
    have hrG_ge1 : 1 ≤ rG.length := by simpa [rG] using hr_ge1
    have hq1_len : 2 ≤ q1.length ∨ rG.length = 1 ∧ pA'.length = 0 := by
      simp only [q1, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega
    have hq2_len : 2 ≤ q2.length := by
      simp only [q2, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega
    have hq1_ne_q2 : q1 ≠ q2 := by
      intro heq
      have hre : ∃ e ∈ rG.edges, True := by
        cases hr : rG with
        | nil => simp [hr] at hrG_ge1
        | @cons _ w _ hxw _ => exact ⟨s(x, w), by simp, trivial⟩
      obtain ⟨e, he, _⟩ := hre
      have he1 : e ∈ q1.edges := by simp [q1, SimpleGraph.Walk.edges_append, he]
      rw [heq] at he1
      simp only [q2, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse, List.mem_append, List.mem_reverse] at he1
      rcases he1 with heb | hea
      · exact hrG_edges e he (hpBe e heb)
      · exact hrG_edges e he (hpAe e (by rw [hpAc]; exact List.mem_cons_of_mem _ hea))
    rcases hq1_len with hq1_2 | ⟨hr1, hpA0⟩
    · exact hq1_ne_q2 (hcac x u hxu q1 q2 hq1_path hq2_path hq1_2 hq2_len)
    · have huy : u = y := SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.nil_iff_length_eq.mpr hpA0)
      subst huy
      have hr_e : s(x, u) ∈ rG.edges := by
        cases hr : rG with
        | nil => simp [hr] at hr1
        | @cons _ w _ hxw r'' =>
          have hnil : r''.Nil := by rw [hr] at hr1; simp at hr1; exact hr1
          have hwu : w = u := SimpleGraph.Walk.Nil.eq hnil
          subst hwu; simp
      exact hrG_edges s(x, u) hr_e (hpAe s(x, u) (by rw [hpAc]; simp))

lemma cactus_card_bound : ∀ (E : Nat) (n : Nat) (G : SimpleGraph (Fin n)),
    [DecidableRel G.Adj] →
    G.edgeFinset.card ≤ E →
    IsCactus G →
    ∀ P : Finset (Fin n),
      (∀ v : Fin n, v ∉ P → 3 ≤ (Finset.univ.filter (fun w => G.Adj v w)).card) →
      (Finset.univ \ P).card ≤ 3 * (P.card - 2) := by
  intro E
  induction E with
  | zero =>
    intro n G _ hE _ P hdeg
    have hacyc : G.IsAcyclic := by
      intro v c hc
      have h3 := hc.three_le_length
      cases c with
      | nil => simp at h3
      | @cons _ w _ hvw _ =>
        have hmem : s(v, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvw
        have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(v, w), hmem⟩
        omega
    have hfb := forest_card_bound G hacyc P hdeg
    have hpart : (Finset.univ \ P).card + P.card = n := by
      have : (Finset.univ \ P).card + (Finset.univ ∩ P).card = (Finset.univ : Finset (Fin n)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; by_cases hx : x ∈ P <;> simp [hx]
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      simpa using this
    omega
  | succ E' ih =>
    intro n G _ hE hcac P hdeg
    classical
    by_cases hacyc : G.IsAcyclic
    · have hfb := forest_card_bound G hacyc P hdeg
      have hpart : (Finset.univ \ P).card + P.card = n := by
        have : (Finset.univ \ P).card + (Finset.univ ∩ P).card = (Finset.univ : Finset (Fin n)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext x; by_cases hx : x ∈ P <;> simp [hx]
          · rw [Finset.disjoint_left]; intro x hx1 hx2
            exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
        simpa using this
      omega
    · unfold SimpleGraph.IsAcyclic at hacyc
      push Not at hacyc
      obtain ⟨v0, c, hc⟩ := hacyc
      let H : SimpleGraph (Fin n) := G.deleteEdges c.edges.toFinset
      have hHle : H ≤ G := SimpleGraph.deleteEdges_le _
      have hHcac : IsCactus H := isCactus_mono hHle hcac
      have hc3 : 3 ≤ c.length := hc.three_le_length
      have hHcard : H.edgeFinset.card ≤ E' := by
        have hsub : H.edgeFinset ⊂ G.edgeFinset := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hHle (SimpleGraph.mem_edgeFinset.mp he)), ?_⟩
          intro heq
          cases hc0 : c with
          | nil => simp [hc0] at hc3
          | @cons _ w _ hvw _ =>
            have h1 : s(v0, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvw
            rw [← heq, SimpleGraph.mem_edgeFinset] at h1
            have h2 := (SimpleGraph.deleteEdges_adj.mp h1).2
            apply h2; simp [hc0]
        have := Finset.card_lt_card hsub
        omega
      let Cset : Finset (Fin n) := c.support.toFinset
      have hCset_card : Cset.card = c.length := by
        have hnd : c.support.tail.Nodup := hc.support_nodup
        have heq_t : c.support.toFinset = c.support.tail.toFinset := by
          ext x
          simp only [List.mem_toFinset]
          cases hs : c.support with
          | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil c)
          | cons h t =>
            have hh : h = v0 := by have := SimpleGraph.Walk.head_support c; simp [hs] at this; exact this
            rw [hh] at hs
            have hlast : c.support.getLast (SimpleGraph.Walk.support_ne_nil c) = v0 := SimpleGraph.Walk.getLast_support c
            have ht_ne : t ≠ [] := by
              intro ht; have hls := SimpleGraph.Walk.length_support c; rw [hs, ht] at hls; simp only [List.length_cons, List.length_nil] at hls; omega
            have hv0t : v0 ∈ t := by
              have hmem := List.getLast_mem ht_ne
              have hgl : t.getLast ht_ne = v0 := by
                have h1 : (v0 :: t).getLast (by simp) = t.getLast ht_ne := List.getLast_cons ht_ne
                have h2 : (v0 :: t).getLast (by simp) = v0 := by simp [← hs, hlast]
                exact h1.symm.trans h2
              exact hgl ▸ hmem
            simp only [List.mem_cons, List.tail_cons]
            constructor
            · rintro (hx | h)
              · rw [hx, hh]; exact hv0t
              · exact h
            · intro h; exact Or.inr h
        rw [show Cset = c.support.toFinset from rfl, heq_t, List.toFinset_card_of_nodup hnd]
        have := SimpleGraph.Walk.length_support c
        cases hs : c.support with
        | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil c)
        | cons h t => rw [hs] at this; simp at this ⊢; omega
      let P' : Finset (Fin n) := P ∪ Cset
      have hdegH : ∀ v : Fin n, v ∉ P' → 3 ≤ (Finset.univ.filter (fun w => H.Adj v w)).card := by
        intro v hvP'
        have hvP : v ∉ P := fun h => hvP' (Finset.mem_union_left _ h)
        have hvC : v ∉ Cset := fun h => hvP' (Finset.mem_union_right _ h)
        have heq : Finset.univ.filter (fun w => H.Adj v w) = Finset.univ.filter (fun w => G.Adj v w) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, SimpleGraph.deleteEdges_adj,
            Finset.mem_coe, List.mem_toFinset]
          constructor
          · exact And.left
          · intro hvw
            refine ⟨hvw, fun hmem => hvC (List.mem_toFinset.mpr (SimpleGraph.Walk.mem_support_of_mem_edges hmem (by simp)))⟩
        rw [heq]; exact hdeg v hvP
      have hdisc := cactus_cycle_disconnects G hcac c hc
      let Comp : Fin n → Finset (Fin n) := fun u => Finset.univ.filter (fun w => H.Reachable u w)
      have hComp_disj : ∀ u ∈ Cset, ∀ w ∈ Cset, u ≠ w → Disjoint (Comp u) (Comp w) := by
        intro u hu w hw huw
        rw [Finset.disjoint_left]
        intro x hxu hxw
        simp only [Comp, Finset.mem_filter, Finset.mem_univ, true_and] at hxu hxw
        exact hdisc u (List.mem_toFinset.mp hu) w (List.mem_toFinset.mp hw) huw (hxu.trans hxw.symm)
      have hComp_bound : ∀ u ∈ Cset,
          ((Comp u) \ P').card ≤ 3 * (((Comp u) ∩ P').card - 2) := by
        intro u hu
        let K := Comp u
        let HK : SimpleGraph K := H.induce (K : Set (Fin n))
        have hHKcac : IsCactus HK := isCactus_induce _ hHcac
        let eEquiv : Fin K.card ≃ K := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
        let G' : SimpleGraph (Fin K.card) := HK.comap eEquiv
        have hG'cac : IsCactus G' := by
          intro a b hab p q hp hq hp2 hq2
          let emb : G' ↪g HK := ⟨eEquiv.toEmbedding, by intro x y; rfl⟩
          have hmap := hHKcac (eEquiv a) (eEquiv b) hab (p.map emb.toHom) (q.map emb.toHom)
            (isPath_map_of_injective emb.toHom emb.injective hp)
            (isPath_map_of_injective emb.toHom emb.injective hq)
            (by simpa using hp2) (by simpa using hq2)
          exact walk_map_injective emb.toHom emb.injective hmap
        have hG'card : G'.edgeFinset.card ≤ E' := by
          have hle : G'.edgeFinset.card ≤ H.edgeFinset.card := by
            let f : Sym2 (Fin K.card) → Sym2 (Fin n) := Sym2.map (fun i => (eEquiv i).1)
            have hinj : Function.Injective f := Sym2.map.injective (Subtype.val_injective.comp eEquiv.injective)
            rw [← Finset.card_image_of_injective _ hinj]
            apply Finset.card_le_card
            intro e he
            obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
            induction e0 using Sym2.ind with
            | _ a b =>
              simp only [SimpleGraph.mem_edgeFinset] at he0 ⊢
              exact he0
          omega
        let PK : Finset (Fin K.card) := Finset.univ.filter (fun i => (eEquiv i).1 ∈ P')
        have hdegG' : ∀ i : Fin K.card, i ∉ PK → 3 ≤ (Finset.univ.filter (fun j => G'.Adj i j)).card := by
          intro i hiPK
          have hiP' : (eEquiv i).1 ∉ P' := by simpa [PK] using hiPK
          have h3 := hdegH (eEquiv i).1 hiP'
          have heq : (Finset.univ.filter (fun j : Fin K.card => G'.Adj i j)).card =
              (Finset.univ.filter (fun w => H.Adj (eEquiv i).1 w)).card := by
            apply Finset.card_bij (fun j _ => (eEquiv j).1)
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
            · intro j1 _ j2 _ h; exact eEquiv.injective (Subtype.ext h)
            · intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
              have hwK : w ∈ K := by
                have h1 := (Finset.mem_filter.mp (eEquiv i).2).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1.trans hw.reachable⟩
              exact ⟨eEquiv.symm ⟨w, hwK⟩, by simp [G', HK, hw], by simp⟩
          omega
        have hih := ih K.card G' hG'card hG'cac PK hdegG'
        have hs1 : (Finset.univ \ PK).card = (K \ P').card := by
          apply Finset.card_bij (fun i _ => (eEquiv i).1)
          · intro i hi; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, PK, Finset.mem_filter] at hi
            exact Finset.mem_sdiff.mpr ⟨(eEquiv i).2, hi⟩
          · intro i1 _ i2 _ h; exact eEquiv.injective (Subtype.ext h)
          · intro w hw
            obtain ⟨hwK, hwP'⟩ := Finset.mem_sdiff.mp hw
            exact ⟨eEquiv.symm ⟨w, hwK⟩, by simp [PK, hwP'], by simp⟩
        have hs2 : PK.card = (K ∩ P').card := by
          apply Finset.card_bij (fun i _ => (eEquiv i).1)
          · intro i hi; simp only [PK, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_inter.mpr ⟨(eEquiv i).2, hi⟩
          · intro i1 _ i2 _ h; exact eEquiv.injective (Subtype.ext h)
          · intro w hw
            obtain ⟨hwK, hwP'⟩ := Finset.mem_inter.mp hw
            exact ⟨eEquiv.symm ⟨w, hwK⟩, by simp [PK, hwP'], by simp⟩
        rw [← hs1, ← hs2]; exact hih
      let Rest : Finset (Fin n) := Finset.univ \ Cset.biUnion Comp
      have hRest_bound : (Rest \ P).card ≤ 3 * ((Rest ∩ P).card - 2) := by
        let HR : SimpleGraph Rest := H.induce (Rest : Set (Fin n))
        have hHRcac : IsCactus HR := isCactus_induce _ hHcac
        let eEquiv : Fin Rest.card ≃ Rest := (Fintype.equivFinOfCardEq (Fintype.card_coe Rest)).symm
        let G' : SimpleGraph (Fin Rest.card) := HR.comap eEquiv
        have hG'cac : IsCactus G' := by
          intro a b hab p q hp hq hp2 hq2
          let emb : G' ↪g HR := ⟨eEquiv.toEmbedding, by intro x y; rfl⟩
          have hmap := hHRcac (eEquiv a) (eEquiv b) hab (p.map emb.toHom) (q.map emb.toHom)
            (isPath_map_of_injective emb.toHom emb.injective hp)
            (isPath_map_of_injective emb.toHom emb.injective hq)
            (by simpa using hp2) (by simpa using hq2)
          exact walk_map_injective emb.toHom emb.injective hmap
        have hG'card : G'.edgeFinset.card ≤ E' := by
          have hle : G'.edgeFinset.card ≤ H.edgeFinset.card := by
            let f : Sym2 (Fin Rest.card) → Sym2 (Fin n) := Sym2.map (fun i => (eEquiv i).1)
            have hinj : Function.Injective f := Sym2.map.injective (Subtype.val_injective.comp eEquiv.injective)
            rw [← Finset.card_image_of_injective _ hinj]
            apply Finset.card_le_card
            intro e he
            obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
            induction e0 using Sym2.ind with
            | _ a b => simp only [SimpleGraph.mem_edgeFinset] at he0 ⊢; exact he0
          omega
        let PR : Finset (Fin Rest.card) := Finset.univ.filter (fun i => (eEquiv i).1 ∈ P)
        have hdegG' : ∀ i : Fin Rest.card, i ∉ PR → 3 ≤ (Finset.univ.filter (fun j => G'.Adj i j)).card := by
          intro i hiPR
          have hiP : (eEquiv i).1 ∉ P := by simpa [PR] using hiPR
          have hiNotC : (eEquiv i).1 ∉ Cset := by
            intro hC
            have hR := (Finset.mem_sdiff.mp (eEquiv i).2).2
            exact hR (Finset.mem_biUnion.mpr ⟨(eEquiv i).1, hC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩⟩)
          have h3 := hdegH (eEquiv i).1 (by simp [P', hiP, hiNotC])
          have heq : (Finset.univ.filter (fun j : Fin Rest.card => G'.Adj i j)).card =
              (Finset.univ.filter (fun w => H.Adj (eEquiv i).1 w)).card := by
            apply Finset.card_bij (fun j _ => (eEquiv j).1)
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
            · intro j1 _ j2 _ h; exact eEquiv.injective (Subtype.ext h)
            · intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
              have hwR : w ∈ Rest := by
                apply Finset.mem_sdiff.mpr
                refine ⟨Finset.mem_univ w, fun hmem => ?_⟩
                obtain ⟨u, huC, hwu⟩ := Finset.mem_biUnion.mp hmem
                have hreach : H.Reachable u (eEquiv i).1 := (Finset.mem_filter.mp hwu).2.trans hw.symm.reachable
                exact (Finset.mem_sdiff.mp (eEquiv i).2).2 (Finset.mem_biUnion.mpr ⟨u, huC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩⟩)
              exact ⟨eEquiv.symm ⟨w, hwR⟩, by simp [G', HR, hw], by simp⟩
          omega
        have hih := ih Rest.card G' hG'card hG'cac PR hdegG'
        have hs1 : (Finset.univ \ PR).card = (Rest \ P).card := by
          apply Finset.card_bij (fun i _ => (eEquiv i).1)
          · intro i hi; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, PR, Finset.mem_filter] at hi
            exact Finset.mem_sdiff.mpr ⟨(eEquiv i).2, hi⟩
          · intro i1 _ i2 _ h; exact eEquiv.injective (Subtype.ext h)
          · intro w hw; obtain ⟨hwR, hwP⟩ := Finset.mem_sdiff.mp hw
            exact ⟨eEquiv.symm ⟨w, hwR⟩, by simp [PR, hwP], by simp⟩
        have hs2 : PR.card = (Rest ∩ P).card := by
          apply Finset.card_bij (fun i _ => (eEquiv i).1)
          · intro i hi; simp only [PR, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_inter.mpr ⟨(eEquiv i).2, hi⟩
          · intro i1 _ i2 _ h; exact eEquiv.injective (Subtype.ext h)
          · intro w hw; obtain ⟨hwR, hwP⟩ := Finset.mem_inter.mp hw
            exact ⟨eEquiv.symm ⟨w, hwR⟩, by simp [PR, hwP], by simp⟩
        omega
      have hComp_inter_P' : ∀ u ∈ Cset, Comp u ∩ P' = insert u (Comp u ∩ P) := by
        intro u hu
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, P', Finset.mem_union]
        constructor
        · rintro ⟨hxK, hxP | hxC⟩
          · exact Or.inr ⟨hxK, hxP⟩
          · by_cases hxu : x = u
            · exact Or.inl hxu
            · exfalso
              exact hdisc u (List.mem_toFinset.mp hu) x (List.mem_toFinset.mp hxC) (Ne.symm hxu) (Finset.mem_filter.mp hxK).2
        · rintro (hxu | ⟨hxK, hxP⟩)
          · subst hxu
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, SimpleGraph.Reachable.refl x⟩, Or.inr hu⟩
          · exact ⟨hxK, Or.inl hxP⟩
      have hComp_nonempty_P : ∀ u ∈ Cset, u ∉ P → 1 ≤ (Comp u ∩ P).card := by
        intro u hu huP
        by_contra h0
        have hemp : Comp u ∩ P = ∅ := Finset.card_eq_zero.mp (by omega)
        have hP'1 : (Comp u ∩ P').card = 1 := by rw [hComp_inter_P' u hu, hemp]; simp
        have hbd := hComp_bound u hu
        rw [hP'1] at hbd
        have hsub : Comp u ⊆ {u} := by
          intro x hx
          by_cases hxu : x = u
          · exact Finset.mem_singleton.mpr hxu
          · exfalso
            have hxnotP' : x ∉ P' := by
              intro hxP'
              have := (hComp_inter_P' u hu) ▸ Finset.mem_inter.mpr ⟨hx, hxP'⟩
              rw [hemp] at this; simp [hxu] at this
            have hpos : 0 < (Comp u \ P').card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxnotP'⟩⟩
            omega
        have hdegH0 : ∀ w, ¬ H.Adj u w := by
          intro w huw
          have hwK : w ∈ Comp u := Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw.reachable⟩
          have hwu : w = u := Finset.mem_singleton.mp (hsub hwK)
          subst hwu; exact H.loopless.irrefl w huw
        have hdegG_le2 : (Finset.univ.filter (fun w => G.Adj u w)).card ≤ 2 := by
          have hinc : ∀ w, G.Adj u w → s(u, w) ∈ c.edges := by
            intro w huw
            by_contra hnot
            exact hdegH0 w (SimpleGraph.deleteEdges_adj.mpr ⟨huw, by simpa using hnot⟩)
          let c' := c.rotate u (List.mem_toFinset.mp hu)
          have hc' : c'.IsCycle := hc.rotate (List.mem_toFinset.mp hu)
          have hrot_e : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e => (c.rotate_edges u (List.mem_toFinset.mp hu)).mem_iff
          have hcard_e : (c'.edges.filter (fun e => u ∈ e)).length ≤ 2 := by
            cases hc'0 : c' with
            | nil => have := hc'.three_le_length; rw [hc'0] at this; simp at this
            | @cons _ w1 _ huw1 c1 =>
              have hu_not_c1_int : ∀ e ∈ c1.edges, u ∈ e → e = c1.edges.getLast (by
                  intro hnil
                  have hlen0 : c1.length = 0 := by rw [← SimpleGraph.Walk.length_edges]; simp [hnil]
                  have := hc'.three_le_length; rw [hc'0] at this; simp at this; omega) := by
                have hnd : c'.support.tail.Nodup := hc'.support_nodup
                rw [hc'0, SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
                have haux : ∀ {x y : Fin n} (q : G.Walk x y), q.support.Nodup →
                    ∀ e ∈ q.edges, y ∈ e → ∀ (hne : q.edges ≠ []), e = q.edges.getLast hne := by
                  intro x y q
                  induction q with
                  | nil => intro _ _ he; simp at he
                  | @cons a b d hab q' ih =>
                    intro hndq e he hde hne
                    cases q' with
                    | nil => simp at he; simp [he]
                    | @cons _ d2 _ hbd2 q'' =>
                      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
                      rcases he with rfl | he'
                      · exfalso
                        simp only [Sym2.mem_iff] at hde
                        have hlast : (SimpleGraph.Walk.cons hbd2 q'').support.getLast (SimpleGraph.Walk.support_ne_nil (SimpleGraph.Walk.cons hbd2 q'')) = d :=
                          SimpleGraph.Walk.getLast_support (SimpleGraph.Walk.cons hbd2 q'')
                        have hd_in : d ∈ (SimpleGraph.Walk.cons hbd2 q'').support := by
                          have hmem := List.getLast_mem (SimpleGraph.Walk.support_ne_nil (SimpleGraph.Walk.cons hbd2 q''))
                          rwa [hlast] at hmem
                        rcases hde with rfl | rfl
                        · rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hndq
                          exact hndq.1 hd_in
                        · rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hndq
                          have hnd2 := hndq.2
                          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
                          have hd_in2 : d ∈ q''.support := by
                            have hl2 : q''.support.getLast (SimpleGraph.Walk.support_ne_nil q'') = d := SimpleGraph.Walk.getLast_support q''
                            have hmem := List.getLast_mem (SimpleGraph.Walk.support_ne_nil q'')
                            rwa [hl2] at hmem
                          exact hnd2.1 hd_in2
                      · have hne' : (SimpleGraph.Walk.cons hbd2 q'').edges ≠ [] := by simp
                        have hgl : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbd2 q'')).edges.getLast hne =
                            (SimpleGraph.Walk.cons hbd2 q'').edges.getLast hne' := by
                          simpa only [SimpleGraph.Walk.edges_cons] using List.getLast_cons hne'
                        rw [hgl]
                        exact ih (List.nodup_cons.mp hndq).2 e (by simpa using he') hde hne'
                exact fun e he hue => haux c1 hnd e he hue _
              have hc1_ne : c1.edges ≠ [] := by
                intro hnil
                have hlen0 : c1.length = 0 := by rw [← SimpleGraph.Walk.length_edges]; simp [hnil]
                have := hc'.three_le_length; rw [hc'0] at this; simp at this; omega
              have hsub2 : ((SimpleGraph.Walk.cons huw1 c1).edges.filter (fun e => u ∈ e)).toFinset ⊆ {s(u, w1), c1.edges.getLast hc1_ne} := by
                intro e he
                simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
                rcases he.1 with rfl | he1
                · simp
                · simp [hu_not_c1_int e he1 he.2]
              have hnd_e : ((SimpleGraph.Walk.cons huw1 c1).edges.filter (fun e => u ∈ e)).Nodup := by
                rw [← hc'0]; exact hc'.edges_nodup.filter _
              rw [← List.toFinset_card_of_nodup hnd_e]
              exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
          have hsub_w : (Finset.univ.filter (fun w => G.Adj u w)).image (fun w => s(u, w)) ⊆
              (c'.edges.filter (fun e => u ∈ e)).toFinset := by
            intro e he
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
            exact ⟨(hrot_e _).mpr (hinc w hw), by simp⟩
          have hinj_w : Function.Injective (fun w : Fin n => s(u, w)) := by
            intro w1 w2 h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          rw [← Finset.card_image_of_injective _ hinj_w]
          calc ((Finset.univ.filter (fun w => G.Adj u w)).image (fun w => s(u, w))).card
              ≤ (c'.edges.filter (fun e => u ∈ e)).toFinset.card := Finset.card_le_card hsub_w
            _ ≤ (c'.edges.filter (fun e => u ∈ e)).length := List.toFinset_card_le _
            _ ≤ 2 := hcard_e
        have h3 := hdeg u huP
        omega
      have hterm_le : ∀ u ∈ Cset, (Comp u \ P').card ≤ 3 * ((Comp u ∩ P).card - 1) := by
        intro u hu
        have hbd := hComp_bound u hu
        rw [hComp_inter_P' u hu] at hbd
        by_cases huP : u ∈ P
        · have hins : insert u (Comp u ∩ P) = Comp u ∩ P := by
            apply Finset.insert_eq_of_mem
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩, huP⟩
          rw [hins] at hbd; omega
        · have hnot : u ∉ Comp u ∩ P := fun h => huP (Finset.mem_inter.mp h).2
          rw [Finset.card_insert_of_notMem hnot] at hbd
          have hge1 := hComp_nonempty_P u hu huP
          omega
      have hsum_P : (Cset.biUnion Comp ∩ P).card = ∑ u ∈ Cset, (Comp u ∩ P).card := by
        have heq : Cset.biUnion Comp ∩ P = Cset.biUnion (fun u => Comp u ∩ P) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_biUnion]
          exact ⟨fun ⟨⟨u, hu, hx⟩, hP⟩ => ⟨u, hu, hx, hP⟩, fun ⟨u, hu, hx, hP⟩ => ⟨⟨u, hu, hx⟩, hP⟩⟩
        rw [heq, Finset.card_biUnion]
        intro u hu w hw huw
        exact (hComp_disj u hu w hw huw).mono Finset.inter_subset_left Finset.inter_subset_left
      have hsum_sdiff : (Cset.biUnion Comp \ P).card = (Cset \ P).card + ∑ u ∈ Cset, (Comp u \ P').card := by
        have hsplit : Cset.biUnion Comp \ P = (Cset \ P) ∪ Cset.biUnion (fun u => Comp u \ P') := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union, P', Finset.mem_union, not_or]
          constructor
          · rintro ⟨⟨u, huC, hxK⟩, hxP⟩
            by_cases hxC : x ∈ Cset
            · exact Or.inl ⟨hxC, hxP⟩
            · exact Or.inr ⟨u, huC, hxK, hxP, hxC⟩
          · rintro (⟨hxC, hxP⟩ | ⟨u, huC, hxK, hxP, _⟩)
            · exact ⟨⟨x, hxC, Finset.mem_filter.mpr ⟨Finset.mem_univ x, SimpleGraph.Reachable.refl x⟩⟩, hxP⟩
            · exact ⟨⟨u, huC, hxK⟩, hxP⟩
        rw [hsplit, Finset.card_union_of_disjoint, Finset.card_biUnion]
        · intro u hu w hw huw
          exact (hComp_disj u hu w hw huw).mono Finset.sdiff_subset Finset.sdiff_subset
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨u, _, hxK⟩ := Finset.mem_biUnion.mp hx2
          have hxnotC := (Finset.mem_sdiff.mp hxK).2
          exact hxnotC (Finset.mem_union_right _ (Finset.mem_sdiff.mp hx1).1)
      have hC_ge1 : ∀ u ∈ Cset, 1 ≤ (Comp u ∩ P).card := by
        intro u hu
        by_cases huP : u ∈ P
        · exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩, huP⟩⟩
        · exact hComp_nonempty_P u hu huP
      have hbiu_bd : (Cset.biUnion Comp \ P).card ≤ 3 * ((Cset.biUnion Comp ∩ P).card - 2) := by
        rw [hsum_sdiff, hsum_P]
        have h1 : ∑ u ∈ Cset, (Comp u \ P').card ≤ ∑ u ∈ Cset, 3 * ((Comp u ∩ P).card - 1) :=
          Finset.sum_le_sum fun u hu => hterm_le u hu
        have h2 : ∑ u ∈ Cset, 3 * ((Comp u ∩ P).card - 1) = 3 * ((∑ u ∈ Cset, (Comp u ∩ P).card) - Cset.card) := by
          rw [← Finset.mul_sum]
          congr 1
          have hsub_sum : ∑ u ∈ Cset, ((Comp u ∩ P).card - 1) + Cset.card = ∑ u ∈ Cset, (Comp u ∩ P).card := by
            have : ∑ u ∈ Cset, ((Comp u ∩ P).card - 1) + ∑ _u ∈ Cset, 1 = ∑ u ∈ Cset, ((Comp u ∩ P).card - 1 + 1) :=
              (Finset.sum_add_distrib).symm
            rw [Finset.sum_const, smul_eq_mul, mul_one] at this
            rw [this]
            apply Finset.sum_congr rfl; intro u hu; have := hC_ge1 u hu; omega
          omega
        have h3 : (Cset \ P).card ≤ Cset.card := Finset.card_le_card Finset.sdiff_subset
        have hsum_ge : Cset.card ≤ ∑ u ∈ Cset, (Comp u ∩ P).card := by
          calc Cset.card = ∑ _u ∈ Cset, 1 := by simp
            _ ≤ ∑ u ∈ Cset, (Comp u ∩ P).card := Finset.sum_le_sum fun u hu => hC_ge1 u hu
        omega
      have hpart_sdiff : (Finset.univ \ P).card = (Cset.biUnion Comp \ P).card + (Rest \ P).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [Rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]; tauto
        · rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
      have hpart_inter : P.card = (Cset.biUnion Comp ∩ P).card + (Rest ∩ P).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [Rest, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]; tauto
        · rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      omega

lemma cactus_upper_bound {k n : Nat} (G : SimpleGraph (Fin n)) (port : Fin k ↪ Fin n)
    (hcac : IsCactus G) :
    ∃ S : Finset (Fin n), (∀ i, port i ∈ S) ∧ S.card ≤ k + 3 * (k - 2) ∧
      ∀ x : Fin k → Fin 3,
        (∃ c : Fin n → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i, c (port i) = x i) ↔
        ∃ c : Fin n → Fin 3, (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) ∧ ∀ i, c (port i) = x i := by
  classical
  let Good : Finset (Fin n) → Prop := fun S =>
    (∀ i, port i ∈ S) ∧
    ∀ x : Fin k → Fin 3,
      (∃ c : Fin n → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i, c (port i) = x i) ↔
      ∃ c : Fin n → Fin 3, (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) ∧ ∀ i, c (port i) = x i
  have hex : ∃ m : Nat, ∃ S : Finset (Fin n), Good S ∧ S.card = m :=
    ⟨n, Finset.univ, ⟨fun _ => Finset.mem_univ _, fun x => by simp⟩, Finset.card_univ.trans (Fintype.card_fin n)⟩
  let m0 := Nat.find hex
  obtain ⟨S, hSgood, hScard⟩ := Nat.find_spec hex
  let P : Finset (Fin n) := Finset.univ.image port
  have hPS : P ⊆ S := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hSgood.1 i
  have hPcard : P.card = k := by
    rw [Finset.card_image_of_injective _ port.injective, Finset.card_univ, Fintype.card_fin]
  have hdeg3 : ∀ v ∈ S, v ∉ P → 3 ≤ (S.filter (fun w => G.Adj v w)).card := by
    intro v hvS hvP
    by_contra hlt
    have hle2 : (S.filter (fun w => G.Adj v w)).card ≤ 2 := by omega
    let S' := S.erase v
    have hS'good : Good S' := by
      refine ⟨fun i => Finset.mem_erase.mpr ⟨fun h => hvP (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩), hSgood.1 i⟩, ?_⟩
      intro x
      rw [hSgood.2 x]
      constructor
      · rintro ⟨c, hc, hcx⟩
        exact ⟨c, fun u hu w hw => hc u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw), hcx⟩
      · rintro ⟨c, hc, hcx⟩
        let used : Finset (Fin 3) := (S.filter (fun w => G.Adj v w)).image c
        have hused : used.card ≤ 2 := le_trans Finset.card_image_le hle2
        have hfree : ∃ col : Fin 3, col ∉ used := by
          by_contra hall; push Not at hall
          have h3 : (Finset.univ : Finset (Fin 3)).card ≤ used.card :=
            Finset.card_le_card (fun col _ => hall col)
          simp at h3; omega
        obtain ⟨col, hcol⟩ := hfree
        refine ⟨Function.update c v col, ?_, ?_⟩
        · intro u hu w hw huw
          by_cases huv : u = v
          · subst huv
            have hwv : w ≠ u := fun h => G.loopless.irrefl u (h ▸ huw)
            simp only [Function.update_self, Function.update_of_ne hwv]
            intro heq
            apply hcol
            exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, huw⟩, heq.symm⟩
          · by_cases hwv : w = v
            · subst hwv
              simp only [Function.update_self, Function.update_of_ne huv]
              intro heq
              apply hcol
              exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huw.symm⟩, heq⟩
            · simp only [Function.update_of_ne huv, Function.update_of_ne hwv]
              exact hc u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) huw
        · intro i
          have hne : port i ≠ v := fun h => hvP (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
          rw [Function.update_of_ne hne]; exact hcx i
    have hlt_m0 : S'.card < m0 := by dsimp only [m0]; rw [← hScard]; exact Finset.card_erase_lt_of_mem hvS
    exact Nat.find_min hex hlt_m0 ⟨S', hS'good, rfl⟩
  let HS : SimpleGraph S := G.induce (S : Set (Fin n))
  have hHScac : IsCactus HS := isCactus_induce _ hcac
  let eEquiv : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let G' : SimpleGraph (Fin S.card) := HS.comap eEquiv
  have hG'cac : IsCactus G' := by
    intro a b hab p q hp hq hp2 hq2
    let emb : G' ↪g HS := ⟨eEquiv.toEmbedding, by intro x y; rfl⟩
    have hmap := hHScac (eEquiv a) (eEquiv b) hab (p.map emb.toHom) (q.map emb.toHom)
      (isPath_map_of_injective emb.toHom emb.injective hp)
      (isPath_map_of_injective emb.toHom emb.injective hq)
      (by simpa using hp2) (by simpa using hq2)
    exact walk_map_injective emb.toHom emb.injective hmap
  let P' : Finset (Fin S.card) := Finset.univ.filter (fun i => (eEquiv i).1 ∈ P)
  have hP'card : P'.card = k := by
    rw [← hPcard]
    apply Finset.card_bij (fun i _ => (eEquiv i).1)
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i1 _ i2 _ h; exact eEquiv.injective (Subtype.ext h)
    · intro v hv; exact ⟨eEquiv.symm ⟨v, hPS hv⟩, by simp [P', hv], by simp⟩
  have hdegG' : ∀ i : Fin S.card, i ∉ P' → 3 ≤ (Finset.univ.filter (fun j => G'.Adj i j)).card := by
    intro i hiP'
    have hvP : (eEquiv i).1 ∉ P := by simpa [P'] using hiP'
    have h3 := hdeg3 (eEquiv i).1 (eEquiv i).2 hvP
    have heq : (Finset.univ.filter (fun j : Fin S.card => G'.Adj i j)).card =
        (S.filter (fun w => G.Adj (eEquiv i).1 w)).card := by
      apply Finset.card_bij (fun j _ => (eEquiv j).1)
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_filter.mpr ⟨(eEquiv j).2, hj⟩
      · intro j1 _ j2 _ h; exact eEquiv.injective (Subtype.ext h)
      · intro w hw; obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
        exact ⟨eEquiv.symm ⟨w, hwS⟩, by simp [G', HS, hadj], by simp⟩
    omega
  have hbd := cactus_card_bound G'.edgeFinset.card S.card G' le_rfl hG'cac P' hdegG'
  have hpart : (Finset.univ \ P').card + P'.card = S.card := by
    have : (Finset.univ \ P').card + (Finset.univ ∩ P').card = (Finset.univ : Finset (Fin S.card)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; by_cases hx : x ∈ P' <;> simp [hx]
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    simpa using this
  exact ⟨S, hSgood.1, by omega, hSgood.2⟩

def chainAdj (m : Nat) (u v : Fin (4 * m + 2)) : Prop :=
  (u.val < 3 * m ∧ v.val < 3 * m ∧ u.val / 3 = v.val / 3 ∧ u.val ≠ v.val) ∨
  (∃ t : Nat, t + 1 < m ∧ ((u.val = 3 * t + 2 ∧ v.val = 3 * (t + 1)) ∨ (v.val = 3 * t + 2 ∧ u.val = 3 * (t + 1)))) ∨
  (0 < m ∧ ((u.val = 3 * m ∧ v.val = 0) ∨ (v.val = 3 * m ∧ u.val = 0))) ∨
  (∃ t : Nat, t < m ∧ ((u.val = 3 * m + 1 + t ∧ v.val = 3 * t + 1) ∨ (v.val = 3 * m + 1 + t ∧ u.val = 3 * t + 1))) ∨
  (0 < m ∧ ((u.val = 4 * m + 1 ∧ v.val = 3 * m - 1) ∨ (v.val = 4 * m + 1 ∧ u.val = 3 * m - 1)))

def chainGraph (m : Nat) : SimpleGraph (Fin (4 * m + 2)) where
  Adj := chainAdj m
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨t, ht, h | h⟩ | ⟨hm, h | h⟩ | ⟨t, ht, h | h⟩ | ⟨hm, h | h⟩
    · exact Or.inl ⟨h2, h1, h3.symm, h4.symm⟩
    · exact Or.inr (Or.inl ⟨t, ht, Or.inr h⟩)
    · exact Or.inr (Or.inl ⟨t, ht, Or.inl h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hm, Or.inr h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hm, Or.inl h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inr h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, Or.inr h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, Or.inl h⟩)))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, _, _, h4⟩ | ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hm, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hm, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega⟩

lemma bridge_no_long_path {V : Type*} {G : SimpleGraph V} {u v : V} (L : V → Prop)
    (huL : L u) (hvL : ¬ L v)
    (hcut : ∀ a b, G.Adj a b → L a → ¬ L b → a = u ∧ b = v)
    (p : G.Walk u v) (hp : p.IsPath) (hp2 : 2 ≤ p.length) : False := by
  have hstep : ∀ {x y : V} (q : G.Walk x y), L x → ¬ L y →
      ∃ a b, s(a, b) ∈ q.edges ∧ L a ∧ ¬ L b := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hx hy
    | @cons a b d hab q' ih =>
      intro ha hd
      by_cases hb : L b
      · obtain ⟨x0, y0, he, hx0, hy0⟩ := ih hb hd
        exact ⟨x0, y0, List.mem_cons_of_mem _ he, hx0, hy0⟩
      · exact ⟨a, b, List.mem_cons_self, ha, hb⟩
  cases hp0 : p with
  | nil => simp [hp0] at hp2
  | @cons _ w _ huw p' =>
    have hwL : L w := by
      by_contra hnw
      have h1 := hcut u w huw huL hnw
      have hwv : w = v := h1.2
      subst hwv
      have hp'0 : p'.length = 0 := by
        have hnd : p.support.Nodup := hp.support_nodup
        rw [hp0, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        cases hp'c : p' with
        | nil => rfl
        | @cons _ z _ hwz p'' =>
          exfalso
          rw [hp'c, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          have hl2 : p''.support.getLast (SimpleGraph.Walk.support_ne_nil p'') = w := SimpleGraph.Walk.getLast_support p''
          have hmem := List.getLast_mem (SimpleGraph.Walk.support_ne_nil p'')
          rw [hl2] at hmem
          exact hnd.2.1 hmem
      simp [hp0, hp'0] at hp2
    obtain ⟨a, b, he, haL, hnbL⟩ := hstep p' hwL hvL
    have hab : G.Adj a b := SimpleGraph.Walk.adj_of_mem_edges p' he
    have ⟨hau, hbv⟩ := hcut a b hab haL hnbL
    have hu_in : u ∈ p'.support := by
      have ha_in : a ∈ p'.support := SimpleGraph.Walk.mem_support_of_mem_edges he (by simp)
      exact hau ▸ ha_in
    have hnd : p.support.Nodup := hp.support_nodup
    rw [hp0, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 hu_in

lemma chainGraph_cactus (m : Nat) (hm : 1 ≤ m) : IsCactus (chainGraph m) := by
  intro u v huv p q hp hq hp2 hq2
  have hno_bridge : ∀ (L : Fin (4 * m + 2) → Prop), L u → ¬ L v →
      (∀ a b, (chainGraph m).Adj a b → L a → ¬ L b → a = u ∧ b = v) → p = q :=
    fun L h1 h2 hc => False.elim (bridge_no_long_path L h1 h2 hc p hp hp2)
  have hno_bridge_sym : ∀ (L : Fin (4 * m + 2) → Prop), L v → ¬ L u →
      (∀ a b, (chainGraph m).Adj a b → L a → ¬ L b → a = v ∧ b = u) → p = q :=
    fun L h1 h2 hc => False.elim (bridge_no_long_path L h1 h2 hc p.reverse hp.reverse (by simpa using hp2))
  rcases huv with ⟨hu, hv, hdiv, hne⟩ | ⟨t, ht, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ | ⟨t, ht, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
  · let t := u.val / 3
    have ht : t < m := by omega
    have hstay : ∀ (r : (chainGraph m).Walk u v), r.IsPath → 2 ≤ r.length →
        ∀ x ∈ r.support, x.val < 3 * m ∧ x.val / 3 = t := by
      intro r hr hr2 x hx
      by_contra hnot
      have hcut_left : ∀ a b : Fin (4 * m + 2), (chainGraph m).Adj a b →
          (a.val < 3 * t ∨ a.val = 3 * m ∨ (3 * m + 1 ≤ a.val ∧ a.val < 3 * m + 1 + t)) →
          ¬ (b.val < 3 * t ∨ b.val = 3 * m ∨ (3 * m + 1 ≤ b.val ∧ b.val < 3 * m + 1 + t)) →
          b.val = 3 * t := by
        intro a b hab ha hb
        rcases hab with ⟨h1, h2, h3, _⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
      have hcut_right : ∀ a b : Fin (4 * m + 2), (chainGraph m).Adj a b →
          ((3 * (t + 1) ≤ a.val ∧ a.val < 3 * m) ∨ a.val = 4 * m + 1 ∨ (3 * m + 1 + t < a.val ∧ a.val ≤ 4 * m)) →
          ¬ ((3 * (t + 1) ≤ b.val ∧ b.val < 3 * m) ∨ b.val = 4 * m + 1 ∨ (3 * m + 1 + t < b.val ∧ b.val ≤ 4 * m)) →
          b.val = 3 * t + 2 := by
        intro a b hab ha hb
        rcases hab with ⟨h1, h2, h3, _⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
      have hcut_top : ∀ a b : Fin (4 * m + 2), (chainGraph m).Adj a b →
          a.val = 3 * m + 1 + t → b.val ≠ 3 * m + 1 + t → b.val = 3 * t + 1 := by
        intro a b hab ha hb
        rcases hab with ⟨h1, h2, h3, _⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
      have hdetour : ∀ (P : Fin (4 * m + 2) → Prop) (gate : Fin (4 * m + 2)),
          P x → ¬ P u → ¬ P v →
          (∀ a b, (chainGraph m).Adj a b → P a → ¬ P b → b = gate) → False := by
        intro P gate hPx hnu hnv hbg
        let r1 := r.takeUntil x hx
        let r2 := r.dropUntil x hx
        have hcat : r1.append r2 = r := SimpleGraph.Walk.take_spec r hx
        have hstep_rev : ∀ {a b : Fin (4 * m + 2)} (w : (chainGraph m).Walk a b), ¬ P a → P b →
            ∃ c d, s(c, d) ∈ w.edges ∧ P d ∧ ¬ P c := by
          intro a b w
          induction w with
          | nil => intro ha hb; exact absurd hb ha
          | @cons a1 b1 d1 hab1 w' ih =>
            intro ha1 hd1
            by_cases hb1 : P b1
            · exact ⟨a1, b1, List.mem_cons_self, hb1, ha1⟩
            · obtain ⟨c, d, he, hd, hc⟩ := ih hb1 hd1
              exact ⟨c, d, List.mem_cons_of_mem _ he, hd, hc⟩
        have hstep_fwd : ∀ {a b : Fin (4 * m + 2)} (w : (chainGraph m).Walk a b), P a → ¬ P b →
            ∃ c d, s(c, d) ∈ w.edges ∧ P c ∧ ¬ P d := by
          intro a b w
          induction w with
          | nil => intro ha hb; exact absurd ha hb
          | @cons a1 b1 d1 hab1 w' ih =>
            intro ha1 hd1
            by_cases hb1 : P b1
            · obtain ⟨c, d, he, hc, hd⟩ := ih hb1 hd1
              exact ⟨c, d, List.mem_cons_of_mem _ he, hc, hd⟩
            · exact ⟨a1, b1, List.mem_cons_self, ha1, hb1⟩
        obtain ⟨c1, d1, he1, hd1, hc1⟩ := hstep_rev r1 hnu hPx
        obtain ⟨c2, d2, he2, hc2, hd2⟩ := hstep_fwd r2 hPx hnv
        have h1 : c1 = gate := hbg d1 c1 (SimpleGraph.Walk.adj_of_mem_edges r1 he1).symm hd1 hc1
        have h2 : d2 = gate := hbg c2 d2 (SimpleGraph.Walk.adj_of_mem_edges r2 he2) hc2 hd2
        rw [h1] at he1 hc1
        rw [h2] at he2 hd2
        have hg1 : gate ∈ r1.support := SimpleGraph.Walk.mem_support_of_mem_edges he1 (by simp)
        have hg2 : gate ∈ r2.support := SimpleGraph.Walk.mem_support_of_mem_edges he2 (by simp)
        have hgx : gate ≠ x := fun h => hc1 (h ▸ hPx)
        have hnd : r.support.Nodup := hr.support_nodup
        have hsup : r1.support ++ r2.support.tail = r.support := by rw [← SimpleGraph.Walk.support_append, hcat]
        have hg2t : gate ∈ r2.support.tail := by
          cases hs : r2.support with
          | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil r2)
          | cons h tl =>
            have hh : h = x := by have := SimpleGraph.Walk.head_support r2; simp [hs] at this; exact this
            subst hh; rw [hs, List.mem_cons] at hg2; exact hg2.resolve_left hgx
        exact (List.nodup_append.mp (hsup ▸ hnd)).2.2 gate hg1 gate hg2t rfl
      by_cases hL : x.val < 3 * t ∨ x.val = 3 * m ∨ (3 * m + 1 ≤ x.val ∧ x.val < 3 * m + 1 + t)
      · exact hdetour (fun a => a.val < 3 * t ∨ a.val = 3 * m ∨ (3 * m + 1 ≤ a.val ∧ a.val < 3 * m + 1 + t))
          ⟨3 * t, by omega⟩ hL (by omega) (by omega) (fun a b hab ha hb => Fin.ext (hcut_left a b hab ha hb))
      · by_cases hR : (3 * (t + 1) ≤ x.val ∧ x.val < 3 * m) ∨ x.val = 4 * m + 1 ∨ (3 * m + 1 + t < x.val ∧ x.val ≤ 4 * m)
        · exact hdetour (fun a => (3 * (t + 1) ≤ a.val ∧ a.val < 3 * m) ∨ a.val = 4 * m + 1 ∨ (3 * m + 1 + t < a.val ∧ a.val ≤ 4 * m))
            ⟨3 * t + 2, by omega⟩ hR (by omega) (by omega) (fun a b hab ha hb => Fin.ext (hcut_right a b hab ha hb))
        · have hT : x.val = 3 * m + 1 + t := by omega
          exact hdetour (fun a => a.val = 3 * m + 1 + t) ⟨3 * t + 1, by omega⟩ hT (by omega) (by omega)
            (fun a b hab ha hb => Fin.ext (hcut_top a b hab ha (fun h => hb (by simpa using h))))
    have huniq : ∀ (r : (chainGraph m).Walk u v), r.IsPath → 2 ≤ r.length →
        ∃ (w : Fin (4 * m + 2)) (huw : (chainGraph m).Adj u w) (hwv : (chainGraph m).Adj w v),
          w.val = 3 * t + (3 - (u.val % 3 + v.val % 3)) ∧ r = SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hwv SimpleGraph.Walk.nil) := by
      intro r hr hr2
      cases hr0 : r with
      | nil => simp [hr0] at hr2
      | @cons _ w _ huw r1 =>
        cases hr1 : r1 with
        | nil => simp [hr0, hr1] at hr2
        | @cons _ z _ hwz r2 =>
          have hnd : r.support.Nodup := hr.support_nodup
          rw [hr0, hr1] at hnd
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          have hw_tri := hstay r hr hr2 w (by rw [hr0]; simp)
          have hz_tri := hstay r hr hr2 z (by rw [hr0, hr1]; simp)
          have hwu : w ≠ u := fun h => hnd.1 (by simp [h])
          have hzu : z ≠ u := fun h => hnd.1 (List.mem_cons_of_mem w (Eq.mp (congrArg (· ∈ r2.support) h) (SimpleGraph.Walk.start_mem_support r2)))
          have hzw : z ≠ w := fun h => hnd.2.1 (Eq.mp (congrArg (· ∈ r2.support) h) (SimpleGraph.Walk.start_mem_support r2))
          have hwv : w ≠ v := by
            intro h
            have hv_in : v ∈ r2.support := SimpleGraph.Walk.end_mem_support r2
            exact hnd.2.1 (h ▸ hv_in)
          have hzv : z = v := by
            apply Fin.ext
            have h1 : u.val = 3 * t + u.val % 3 := (Nat.div_add_mod u.val 3).symm
            have h2 : v.val = 3 * t + v.val % 3 := by have := Nat.div_add_mod v.val 3; omega
            have h3 : w.val = 3 * t + w.val % 3 := by have := Nat.div_add_mod w.val 3; omega
            have h4 : z.val = 3 * t + z.val % 3 := by have := Nat.div_add_mod z.val 3; omega
            have hne1 : u.val ≠ w.val := fun h => hwu (Fin.ext h.symm)
            have hne2 : u.val ≠ z.val := fun h => hzu (Fin.ext h.symm)
            have hne3 : w.val ≠ z.val := fun h => hzw (Fin.ext h.symm)
            have hne4 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
            omega
          subst hzv
          have hr2_nil : r2 = SimpleGraph.Walk.nil := by
            cases r2 with
            | nil => rfl
            | @cons _ z2 _ hzz2 r3 =>
              exfalso
              have hz_in : z ∈ r3.support := SimpleGraph.Walk.end_mem_support r3
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.2.2.1 hz_in
          subst hr2_nil
          refine ⟨w, huw, hwz, ?_, rfl⟩
          have h1 : u.val = 3 * t + u.val % 3 := (Nat.div_add_mod u.val 3).symm
          have h2 : z.val = 3 * t + z.val % 3 := by have := Nat.div_add_mod z.val 3; omega
          have h3 : w.val = 3 * t + w.val % 3 := by have := Nat.div_add_mod w.val 3; omega
          have hne1 : u.val ≠ w.val := fun h => hwu (Fin.ext h.symm)
          have hne2 : z.val ≠ w.val := fun h => hzw (Fin.ext h)
          omega
    obtain ⟨w1, huw1, hw1v, hw1eq, hp_eq⟩ := huniq p hp hp2
    obtain ⟨w2, huw2, hw2v, hw2eq, hq_eq⟩ := huniq q hq hq2
    have hw12 : w1 = w2 := Fin.ext (hw1eq.trans hw2eq.symm)
    subst hw12
    rw [hp_eq, hq_eq]
  · exact hno_bridge (fun a => a.val < 3 * (t + 1) ∨ a.val = 3 * m ∨ (3 * m + 1 ≤ a.val ∧ a.val ≤ 3 * m + 1 + t))
      (by omega) (by omega) (fun a b hab ha hb => by
        rcases hab with ⟨h1, h2, h3, _⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        all_goals first | omega | (exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩))
  · exact hno_bridge_sym (fun a => a.val < 3 * (t + 1) ∨ a.val = 3 * m ∨ (3 * m + 1 ≤ a.val ∧ a.val ≤ 3 * m + 1 + t))
      (by omega) (by omega) (fun a b hab ha hb => by
        rcases hab with ⟨h1, h2, h3, _⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        all_goals first | omega | (exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩))
  · exact hno_bridge (fun a => a.val = 3 * m) (by omega) (by omega) (fun a b hab ha hb => by
      rcases hab with ⟨h1, h2, h3, _⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      all_goals first | omega | (exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩))
  · exact hno_bridge_sym (fun a => a.val = 3 * m) (by omega) (by omega) (fun a b hab ha hb => by
      rcases hab with ⟨h1, h2, h3, _⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      all_goals first | omega | (exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩))
  · exact hno_bridge (fun a => a.val = 3 * m + 1 + t) (by omega) (by omega) (fun a b hab ha hb => by
      rcases hab with ⟨h1, h2, h3, _⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      all_goals first | omega | (exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩))
  · exact hno_bridge_sym (fun a => a.val = 3 * m + 1 + t) (by omega) (by omega) (fun a b hab ha hb => by
      rcases hab with ⟨h1, h2, h3, _⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      all_goals first | omega | (exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩))
  · exact hno_bridge (fun a => a.val = 4 * m + 1) (by omega) (by omega) (fun a b hab ha hb => by
      rcases hab with ⟨h1, h2, h3, _⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      all_goals first | omega | (exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩))
  · exact hno_bridge_sym (fun a => a.val = 4 * m + 1) (by omega) (by omega) (fun a b hab ha hb => by
      rcases hab with ⟨h1, h2, h3, _⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      all_goals first | omega | (exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩))

lemma chainGraph_no_zero_col (m : Nat) (hm : 1 ≤ m) (c : Fin (4 * m + 2) → Fin 3)
    (hcol : ∀ u v, (chainGraph m).Adj u v → c u ≠ c v)
    (hport : ∀ i : Fin (m + 2), c ⟨3 * m + i.val, by omega⟩ = 0) : False := by
  have hB : ∀ t : Nat, (ht : t < m) → c ⟨3 * t + 1, by omega⟩ ≠ 0 := by
    intro t ht
    have hadj : (chainGraph m).Adj ⟨3 * m + 1 + t, by omega⟩ ⟨3 * t + 1, by omega⟩ :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩)))
    have hp := hport ⟨1 + t, by omega⟩
    have hne := hcol _ _ hadj
    have heq : (⟨3 * m + 1 + t, by omega⟩ : Fin (4 * m + 2)) = ⟨3 * m + (1 + t), by omega⟩ := by ext; dsimp; omega
    rw [heq, hp] at hne
    exact hne.symm
  have hA0 : c ⟨0, by omega⟩ ≠ 0 := by
    have hadj : (chainGraph m).Adj ⟨3 * m, by omega⟩ ⟨0, by omega⟩ :=
      Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩))
    have hp := hport ⟨0, by omega⟩
    have hne := hcol _ _ hadj
    have heq : (⟨3 * m, by omega⟩ : Fin (4 * m + 2)) = ⟨3 * m + 0, by omega⟩ := by ext; rfl
    rw [heq, hp] at hne
    exact hne.symm
  have hCm : c ⟨3 * m - 1, by omega⟩ ≠ 0 := by
    have hadj : (chainGraph m).Adj ⟨4 * m + 1, by omega⟩ ⟨3 * m - 1, by omega⟩ :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩)))
    have hp := hport ⟨m + 1, by omega⟩
    have hne := hcol _ _ hadj
    have heq : (⟨4 * m + 1, by omega⟩ : Fin (4 * m + 2)) = ⟨3 * m + (m + 1), by omega⟩ := by ext; dsimp; omega
    rw [heq, hp] at hne
    exact hne.symm
  have hind : ∀ t : Nat, (ht : t < m) → c ⟨3 * t, by omega⟩ ≠ 0 ∧ c ⟨3 * t + 2, by omega⟩ = 0 := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hB0 := hB 0 ht
      have hAB : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ := hcol _ _ (Or.inl ⟨by simp; omega, by simp; omega, by simp, by simp⟩)
      have hAC : c ⟨0, by omega⟩ ≠ c ⟨2, by omega⟩ := hcol _ _ (Or.inl ⟨by simp; omega, by simp; omega, by simp, by simp⟩)
      have hBC : c ⟨1, by omega⟩ ≠ c ⟨2, by omega⟩ := hcol _ _ (Or.inl ⟨by simp; omega, by simp; omega, by simp, by simp⟩)
      refine ⟨hA0, ?_⟩
      have hfin3 : ∀ a b d : Fin 3, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ d → b ≠ d → d = 0 := by decide
      exact hfin3 _ _ _ hA0 hB0 hAB hAC hBC
    | succ t' ih =>
      intro ht
      have hprev := ih (by omega)
      have hbridge : (chainGraph m).Adj ⟨3 * t' + 2, by omega⟩ ⟨3 * (t' + 1), by omega⟩ :=
        Or.inr (Or.inl ⟨t', ht, Or.inl ⟨rfl, rfl⟩⟩)
      have hAt : c ⟨3 * (t' + 1), by omega⟩ ≠ 0 := by
        have hne := hcol _ _ hbridge
        rw [hprev.2] at hne
        exact hne.symm
      have hBt := hB (t' + 1) ht
      have hAB : c ⟨3 * (t' + 1), by omega⟩ ≠ c ⟨3 * (t' + 1) + 1, by omega⟩ :=
        hcol _ _ (Or.inl ⟨by simp; omega, by simp; omega, by simp; omega, by simp⟩)
      have hAC : c ⟨3 * (t' + 1), by omega⟩ ≠ c ⟨3 * (t' + 1) + 2, by omega⟩ :=
        hcol _ _ (Or.inl ⟨by simp; omega, by simp; omega, by simp; omega, by simp⟩)
      have hBC : c ⟨3 * (t' + 1) + 1, by omega⟩ ≠ c ⟨3 * (t' + 1) + 2, by omega⟩ :=
        hcol _ _ (Or.inl ⟨by simp; omega, by simp; omega, by simp; omega, by simp⟩)
      have hfin3 : ∀ a b d : Fin 3, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ d → b ≠ d → d = 0 := by decide
      exact ⟨hAt, hfin3 _ _ _ hAt hBt hAB hAC hBC⟩
  have hlast := (hind (m - 1) (by omega)).2
  have heq : (⟨3 * (m - 1) + 2, by omega⟩ : Fin (4 * m + 2)) = ⟨3 * m - 1, by omega⟩ := by ext; dsimp; omega
  rw [heq] at hlast
  exact hCm hlast

lemma chainGraph_del_col (m : Nat) (hm : 1 ≤ m) (w : Fin (4 * m + 2)) (hw : w.val < 3 * m) :
    ∃ c : Fin (4 * m + 2) → Fin 3,
      (∀ u v, u ≠ w → v ≠ w → (chainGraph m).Adj u v → c u ≠ c v) ∧
      ∀ i : Fin (m + 2), c ⟨3 * m + i.val, by omega⟩ = 0 := by
  let t0 := w.val / 3
  let r0 := w.val % 3
  let c : Fin (4 * m + 2) → Fin 3 := fun u =>
    if u.val ≥ 3 * m then 0
    else if u.val / 3 < t0 then
      if u.val % 3 = 0 then 1 else if u.val % 3 = 1 then 2 else 0
    else if u.val / 3 > t0 then
      if u.val % 3 = 0 then 0 else if u.val % 3 = 1 then 2 else 1
    else
      if r0 = 0 then (if u.val % 3 = 1 then 1 else 2)
      else if r0 = 1 then (if u.val % 3 = 0 then 1 else 2)
      else (if u.val % 3 = 0 then 1 else 2)
  have hc_port : ∀ x : Fin (4 * m + 2), 3 * m ≤ x.val → c x = 0 := by
    intro x hx; dsimp only [c]; rw [ite_eq_left_iff]; intro h; exact absurd hx h
  have hc_lt : ∀ x : Fin (4 * m + 2), x.val < 3 * m → x.val / 3 < t0 →
      c x = (if x.val % 3 = 0 then 1 else if x.val % 3 = 1 then 2 else 0) := by
    intro x hx hlt; dsimp only [c]
    have h1 : ¬ (x.val ≥ 3 * m) := by omega
    simp only [h1, hlt, ↓reduceIte]
  have hc_gt : ∀ x : Fin (4 * m + 2), x.val < 3 * m → t0 < x.val / 3 →
      c x = (if x.val % 3 = 0 then 0 else if x.val % 3 = 1 then 2 else 1) := by
    intro x hx hgt; dsimp only [c]
    have h1 : ¬ (x.val ≥ 3 * m) := by omega
    have h2 : ¬ (x.val / 3 < t0) := by omega
    simp only [h1, h2, hgt, ↓reduceIte]
  have hc_eq : ∀ x : Fin (4 * m + 2), x.val < 3 * m → x.val / 3 = t0 →
      c x = (if r0 = 0 then (if x.val % 3 = 1 then 1 else 2)
             else if r0 = 1 then (if x.val % 3 = 0 then 1 else 2)
             else (if x.val % 3 = 0 then 1 else 2)) := by
    intro x hx heq; dsimp only [c]
    have h1 : ¬ (x.val ≥ 3 * m) := by omega
    have h2 : ¬ (x.val / 3 < t0) := by omega
    have h3 : ¬ (x.val / 3 > t0) := by omega
    simp only [h1, h2, h3, ↓reduceIte]
  have hcol_neq0 : ∀ x : Fin (4 * m + 2), x.val < 3 * m → x.val % 3 = 1 → c x ≠ 0 := by
    intro x hx hmd
    by_cases hlt : x.val / 3 < t0
    · rw [hc_lt x hx hlt, hmd]; decide
    · by_cases hgt : t0 < x.val / 3
      · rw [hc_gt x hx hgt, hmd]; decide
      · rw [hc_eq x hx (by omega), hmd]; split_ifs <;> decide
  have hcol_tri_eq : ∀ x : Fin (4 * m + 2), x.val < 3 * m → x.val / 3 = t0 → c x ≠ 0 := by
    intro x hx heq
    rw [hc_eq x hx heq]; split_ifs <;> decide
  refine ⟨c, ?_, ?_⟩
  · intro u v huw hvw hadj
    have hune : u.val ≠ w.val := fun h => huw (Fin.ext h)
    have hvne : v.val ≠ w.val := fun h => hvw (Fin.ext h)
    rcases hadj with ⟨h1, h2, h3, h4⟩ | ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · by_cases hlt : u.val / 3 < t0
      · rw [hc_lt u h1 hlt, hc_lt v h2 (by omega)]
        have : u.val % 3 ≠ v.val % 3 := by omega
        have : u.val % 3 < 3 := Nat.mod_lt _ (by omega)
        have : v.val % 3 < 3 := Nat.mod_lt _ (by omega)
        split_ifs <;> first | omega | decide
      · by_cases hgt : t0 < u.val / 3
        · rw [hc_gt u h1 hgt, hc_gt v h2 (by omega)]
          have : u.val % 3 ≠ v.val % 3 := by omega
          have : u.val % 3 < 3 := Nat.mod_lt _ (by omega)
          have : v.val % 3 < 3 := Nat.mod_lt _ (by omega)
          split_ifs <;> first | omega | decide
        · rw [hc_eq u h1 (by omega), hc_eq v h2 (by omega)]
          have : u.val % 3 ≠ r0 := by dsimp only [r0, t0] at *; omega
          have : v.val % 3 ≠ r0 := by dsimp only [r0, t0] at *; omega
          have : u.val % 3 ≠ v.val % 3 := by omega
          have : u.val % 3 < 3 := Nat.mod_lt _ (by omega)
          have : v.val % 3 < 3 := Nat.mod_lt _ (by omega)
          have : r0 < 3 := Nat.mod_lt _ (by omega)
          split_ifs <;> first | omega | decide
    · have hu_lt : u.val < 3 * m := by omega
      have hv_lt : v.val < 3 * m := by omega
      have hd1 : u.val / 3 = t := by omega
      have hd2 : v.val / 3 = t + 1 := by omega
      have hm1 : u.val % 3 = 2 := by omega
      have hm2 : v.val % 3 = 0 := by omega
      by_cases hlt : t + 1 < t0
      · rw [hc_lt u hu_lt (by omega), hc_lt v hv_lt (by omega), hm1, hm2]; decide
      · by_cases heq : t + 1 = t0
        · rw [hc_lt u hu_lt (by omega), hm1]; exact (hcol_tri_eq v hv_lt (by omega)).symm
        · by_cases heq2 : t = t0
          · rw [hc_gt v hv_lt (by omega), hm2]; exact hcol_tri_eq u hu_lt (by omega)
          · rw [hc_gt u hu_lt (by omega), hc_gt v hv_lt (by omega), hm1, hm2]; decide
    · have hu_lt : u.val < 3 * m := by omega
      have hv_lt : v.val < 3 * m := by omega
      have hd1 : v.val / 3 = t := by omega
      have hd2 : u.val / 3 = t + 1 := by omega
      have hm1 : v.val % 3 = 2 := by omega
      have hm2 : u.val % 3 = 0 := by omega
      by_cases hlt : t + 1 < t0
      · rw [hc_lt u hu_lt (by omega), hc_lt v hv_lt (by omega), hm1, hm2]; decide
      · by_cases heq : t + 1 = t0
        · rw [hc_lt v hv_lt (by omega), hm1]; exact hcol_tri_eq u hu_lt (by omega)
        · by_cases heq2 : t = t0
          · rw [hc_gt u hu_lt (by omega), hm2]; exact (hcol_tri_eq v hv_lt (by omega)).symm
          · rw [hc_gt u hu_lt (by omega), hc_gt v hv_lt (by omega), hm1, hm2]; decide
    · rw [hc_port u (by omega)]
      by_cases h0 : 0 < t0
      · rw [hc_lt v (by omega) (by omega), show v.val % 3 = 0 by omega]; decide
      · exact (hcol_tri_eq v (by omega) (by omega)).symm
    · rw [hc_port v (by omega)]
      by_cases h0 : 0 < t0
      · rw [hc_lt u (by omega) (by omega), show u.val % 3 = 0 by omega]; decide
      · exact hcol_tri_eq u (by omega) (by omega)
    · rw [hc_port u (by omega)]
      exact (hcol_neq0 v (by omega) (by omega)).symm
    · rw [hc_port v (by omega)]
      exact hcol_neq0 u (by omega) (by omega)
    · rw [hc_port u (by omega)]
      by_cases hgt : t0 < m - 1
      · rw [hc_gt v (by omega) (by omega), show v.val % 3 = 2 by omega]; decide
      · exact (hcol_tri_eq v (by omega) (by omega)).symm
    · rw [hc_port v (by omega)]
      by_cases hgt : t0 < m - 1
      · rw [hc_gt u (by omega) (by omega), show u.val % 3 = 2 by omega]; decide
      · exact hcol_tri_eq u (by omega) (by omega)
  · intro i; exact hc_port _ (by dsimp; omega)

end PEqualNP.Outside.L_pcx_486_aux

theorem PEqualNP.Outside.L_pcx_486 : (∀ k b : Nat,
  (∀ (n : Nat) (G : SimpleGraph (Fin n)) (port : Fin k ↪ Fin n),
    (∀ (u v : Fin n), G.Adj u v → ∀ p q : G.Walk u v,
      p.IsPath → q.IsPath → 2 ≤ p.length → 2 ≤ q.length → p = q) →
    ∃ S : Finset (Fin n), (∀ i, port i ∈ S) ∧ S.card ≤ b ∧
      ∀ x : Fin k → Fin 3,
        (∃ c : Fin n → Fin 3,
          (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i, c (port i) = x i) ↔
        ∃ c : Fin n → Fin 3,
          (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) ∧
          ∀ i, c (port i) = x i) ↔
  k + 3 * (k - 2) ≤ b) := by
  open PEqualNP.Outside.L_pcx_486_aux in
  intro k b
  constructor
  · intro h
    by_cases hk : k ≤ 2
    · obtain ⟨S, hSp, hSb, _⟩ := h k ⊥ (Function.Embedding.refl (Fin k)) (fun _ _ hadj => False.elim hadj)
      have hsub : (Finset.univ : Finset (Fin k)) ⊆ S := fun i _ => hSp i
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    · let m := k - 2
      have hm : 1 ≤ m := by omega
      have hk_eq : k = m + 2 := by omega
      let port : Fin k ↪ Fin (4 * m + 2) :=
        ⟨fun i => ⟨3 * m + i.val, by omega⟩, fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)⟩
      obtain ⟨S, hSp, hSb, hcol_iff⟩ := h (4 * m + 2) (chainGraph m) port (chainGraph_cactus m hm)
      have hS_univ : S = Finset.univ := by
        by_contra hne
        have hex : ∃ w : Fin (4 * m + 2), w ∉ S := by
          by_contra hall; push Not at hall
          exact hne (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨w, hwS⟩ := hex
        have hw_lt : w.val < 3 * m := by
          by_contra hge
          have hi : w.val - 3 * m < k := by omega
          have hmem := hSp ⟨w.val - 3 * m, hi⟩
          have heq : port ⟨w.val - 3 * m, hi⟩ = w := by
            apply Fin.ext
            change 3 * m + (w.val - 3 * m) = w.val
            omega
          exact hwS (heq ▸ hmem)
        obtain ⟨c, hc, hcport⟩ := chainGraph_del_col m hm w hw_lt
        have hS_col : ∃ c : Fin (4 * m + 2) → Fin 3,
            (∀ u ∈ S, ∀ v ∈ S, (chainGraph m).Adj u v → c u ≠ c v) ∧ ∀ i, c (port i) = 0 := by
          refine ⟨c, fun u hu v hv hadj => hc u v (fun h => by rw [h] at hu; exact hwS hu) (fun h => by rw [h] at hv; exact hwS hv) hadj, fun i => ?_⟩
          have h1 := hcport ⟨i.val, by omega⟩
          dsimp [port]; exact h1
        obtain ⟨cG, hcG, hcGport⟩ := (hcol_iff (fun _ => 0)).mpr hS_col
        exact chainGraph_no_zero_col m hm cG hcG (fun i => by have h1 := hcGport ⟨i.val, by omega⟩; dsimp [port] at h1; exact h1)
      rw [hS_univ, Finset.card_univ, Fintype.card_fin] at hSb
      omega
  · intro hb n G port hcac
    obtain ⟨S, hSp, hSbd, hiff⟩ := cactus_upper_bound G port hcac
    exact ⟨S, hSp, le_trans hSbd hb, hiff⟩
