import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_493_aux

open Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def deg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun w => G.Adj v w)).card

def Reach {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  Nonempty (G.Walk u v)

lemma reach_refl {V : Type*} (G : SimpleGraph V) (u : V) : Reach G u u :=
  ⟨SimpleGraph.Walk.nil⟩

lemma reach_symm {V : Type*} {G : SimpleGraph V} {u v : V} (h : Reach G u v) : Reach G v u :=
  ⟨h.some.reverse⟩

lemma reach_trans {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h1 : Reach G u v) (h2 : Reach G v w) : Reach G u w :=
  ⟨h1.some.append h2.some⟩

def Conn {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v, Reach G u v

def IsAcyc {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v (c : G.Walk v v), ¬ c.IsCycle

def IsCactus {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, G.Adj u v → ∀ p q : G.Walk u v,
    p.IsPath → q.IsPath → 2 ≤ p.length → 2 ≤ q.length → p = q

def ProperColor {V : Type*} (G : SimpleGraph V) (c : V → Fin 3) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

def ListColor {V : Type*} (G : SimpleGraph V) (L : V → Finset (Fin 3)) (c : V → Fin 3) : Prop :=
  (∀ v, c v ∈ L v) ∧ ProperColor G c

lemma cycle_three_le_length {V : Type*} {G : SimpleGraph V} {v : V}
    (c : G.Walk v v) (hc : c.IsCycle) : 3 ≤ c.length := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ u _ hvu c1 =>
    cases c1 with
    | nil => exact absurd hvu (G.loopless.irrefl v)
    | @cons _ w _ huw c2 =>
      cases c2 with
      | nil =>
        have hnd := hc.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false] at hnd
        exact absurd Sym2.eq_swap hnd.1
      | @cons _ z _ hwz c3 =>
        simp only [SimpleGraph.Walk.length_cons]
        omega

lemma sum_deg_eq_twice_edges {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, deg G v = 2 * G.edgeFinset.card := by
  let E2 : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
  have h1 : E2.card = ∑ v : V, deg G v := by
    have hfib : E2.card = ∑ v : V, (E2.filter (fun p => p.1 = v)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun hp => ⟨p.1, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hab ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hfib]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      simp only [Finset.mem_filter, E2, Finset.mem_univ, true_and] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2 ▸ hp.1⟩
    · intro p1 hp1 p2 hp2 h
      have h1' := (Finset.mem_filter.mp hp1).2
      have h2' := (Finset.mem_filter.mp hp2).2
      exact Prod.ext (h1'.trans h2'.symm) h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩, rfl⟩
  have h2 : E2.card = 2 * G.edgeFinset.card := by
    have hfib : E2.card = ∑ e ∈ G.edgeFinset, (E2.filter (fun p => s(p.1, p.2) = e)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, E2, Finset.mem_univ, true_and]
        constructor
        · intro hp
          exact ⟨s(p.1, p.2), SimpleGraph.mem_edgeFinset.mpr hp, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩
          exact hp
      · intro e1 _ e2 _ he
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact he ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hfib]
    have hconst : ∀ e ∈ G.edgeFinset, (E2.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have hab : a ≠ b := fun h => G.loopless.irrefl a (h ▸ he)
        have heq : E2.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext p
          simp only [Finset.mem_filter, E2, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
          constructor
          · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨he.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [heq, Finset.card_pair (fun h => hab (congrArg Prod.fst h))]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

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
      simp only [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_cons,
        List.map_cons, List.tail_cons]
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

lemma edge_back_not_mem_path {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hp2 : 2 ≤ p.length) : s(v, u) ∉ p.edges := by
  cases p with
  | nil => simp at hp2
  | @cons _ w _ huw p' =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro (heq | he)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hwu⟩ | ⟨hvw, _⟩
      · subst hwu; exact G.loopless.irrefl u huw
      · subst hvw
        cases p' with
        | nil => simp at hp2
        | @cons _ z _ hwz p'' =>
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          have hv_in : v ∈ p''.support := by
            have hgl := SimpleGraph.Walk.getLast_support p''
            have hmem := List.getLast_mem (SimpleGraph.Walk.support_ne_nil p'')
            rw [hgl] at hmem
            exact hmem
          exact hnd.2.1 hv_in
    · have hu_in : u ∈ p'.support := SimpleGraph.Walk.mem_support_of_mem_edges he (by simp)
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 hu_in

lemma path_to_cycle {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hp2 : 2 ≤ p.length) (hvu : G.Adj v u) :
    (SimpleGraph.Walk.cons hvu p).IsCycle := by
  refine ⟨⟨⟨?_⟩, by simp⟩, ?_⟩
  · simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons]
    exact ⟨edge_back_not_mem_path p hp hp2, hp.edges_nodup⟩
  · simpa using hp.support_nodup

lemma acyclic_leaf_of_two_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : Conn G) (hacyc : IsAcyc G) (h2 : 2 ≤ Fintype.card V) :
    ∃ u : V, deg G u = 1 := by
  let S := (Finset.range (Fintype.card V)).filter (fun k =>
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.length = k)
  have hne : S.Nonempty := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), v, v, .nil, .nil, rfl⟩⟩
  let kmax := S.max' hne
  have hkmax_mem := Finset.max'_mem S hne
  rw [Finset.mem_filter, Finset.mem_range] at hkmax_mem
  obtain ⟨_, a, b, p, hp, hplen⟩ := hkmax_mem
  have h1_le : 1 ≤ kmax := by
    have hxy : ∃ x y : V, x ≠ y := by
      by_contra hall
      push Not at hall
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr hall
      omega
    obtain ⟨x, y, hxy⟩ := hxy
    obtain ⟨w⟩ := hconn x y
    cases w with
    | nil => exact absurd rfl hxy
    | @cons _ z _ hxz _ =>
      have hp1 : (SimpleGraph.Walk.cons hxz .nil).IsPath := by
        apply SimpleGraph.Walk.IsPath.mk'
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
        exact ⟨fun h => G.loopless.irrefl x (h ▸ hxz), not_false⟩
      have hmem1 : 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), x, z, SimpleGraph.Walk.cons hxz .nil, hp1, rfl⟩
      exact Finset.le_max' S 1 hmem1
  cases hrev : p.reverse with
  | nil =>
    have : p.length = 0 := by
      have := congrArg SimpleGraph.Walk.length hrev
      simpa using this
    omega
  | @cons _ b' _ hbb' q =>
    refine ⟨b, ?_⟩
    have hdeg1 : ∀ z, G.Adj b z → z = b' := by
      intro z hbz
      by_contra hzb'
      by_cases hz_sup : z ∈ p.reverse.support
      · let r := p.reverse.takeUntil z hz_sup
        have hr_path : r.IsPath := hp.reverse.takeUntil hz_sup
        have hr_ge2 : 2 ≤ r.length := by
          by_contra hlt2
          have hcat : r.append (p.reverse.dropUntil z hz_sup) = p.reverse :=
            SimpleGraph.Walk.take_spec p.reverse hz_sup
          have hsup := congrArg SimpleGraph.Walk.support hcat
          rw [SimpleGraph.Walk.support_append] at hsup
          have hget1 : ∀ l1 l2 : List V, 2 ≤ l1.length → (l1 ++ l2).getD 1 b = l1.getD 1 b := by
            intro l1 l2 hl1
            rcases l1 with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
            · simp at hl1
            · simp at hl1
            · rfl
          have hr_len_ne0 : r.length ≠ 0 := by
            intro h0
            have hbz_eq : b = z := SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp h0)
            exact G.loopless.irrefl b (hbz_eq ▸ hbz)
          have hr_len1 : r.length = 1 := by omega
          have hr_sup : r.support = [b, z] := by
            have hls := SimpleGraph.Walk.length_support r
            rw [hr_len1] at hls
            have hhd : r.support.head (SimpleGraph.Walk.support_ne_nil r) = b := SimpleGraph.Walk.head_support r
            have hlt : r.support.getLast (SimpleGraph.Walk.support_ne_nil r) = z := SimpleGraph.Walk.getLast_support r
            rcases hsp : r.support with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
            · simp [hsp] at hls
            · simp [hsp] at hls
            · have : xs = [] := by
                simp [hsp] at hls; exact hls
              subst this
              simp [hsp] at hhd hlt
              rw [hhd, hlt]
          have h1 : (r.support ++ (p.reverse.dropUntil z hz_sup).support.tail).getD 1 b = z := by
            rw [hr_sup]; rfl
          have h2' : p.reverse.support.getD 1 b = b' := by
            rw [hrev, SimpleGraph.Walk.support_cons]
            cases hq : q.support with
            | nil => exact absurd hq (SimpleGraph.Walk.support_ne_nil q)
            | cons y ys =>
              have hy : y = b' := by have := SimpleGraph.Walk.head_support q; simp [hq] at this; exact this
              simp [hy]
          rw [hsup] at h1
          exact hzb' (h1.symm.trans h2')
        have hcyc := path_to_cycle r.reverse hr_path.reverse (by simpa using hr_ge2) hbz
        exact hacyc b _ hcyc
      · let p2 := SimpleGraph.Walk.cons hbz.symm p.reverse
        have hp2_path : p2.IsPath := by
          apply SimpleGraph.Walk.IsPath.mk'
          simp only [p2, SimpleGraph.Walk.support_cons, List.nodup_cons]
          exact ⟨hz_sup, hp.reverse.support_nodup⟩
        have hp2_len : p2.length = kmax + 1 := by
          simp only [p2, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse, hplen, kmax]
        have hp2_lt : p2.length < Fintype.card V := by
          have hcard : p2.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
          rw [List.toFinset_card_of_nodup hp2_path.support_nodup, SimpleGraph.Walk.length_support] at hcard
          omega
        have hmem2 : kmax + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), z, a, p2, hp2_path, hp2_len⟩
        have hle := Finset.le_max' S (kmax + 1) hmem2
        omega
    have heq : Finset.univ.filter (fun z => G.Adj b z) = {b'} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hdeg1 z, fun h => h ▸ hbb'⟩
    rw [deg, heq, Finset.card_singleton]

lemma tree_edge_card : ∀ (m : ℕ) (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = m + 1 → Conn G → IsAcyc G → G.edgeFinset.card + 1 = Fintype.card V := by
  intro m
  induction m with
  | zero =>
    intro V _ G _ hcard _ _
    have hemp : G.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have hab : a ≠ b := fun h => G.loopless.irrefl a (h ▸ he)
        have h1 : Fintype.card V ≤ 1 := by omega
        exact hab (Fintype.card_le_one_iff.mp h1 a b)
    rw [hemp, Finset.card_empty, hcard]
  | succ m' ih =>
    intro V _ G _ hcard hconn hacyc
    obtain ⟨u, hu1⟩ := acyclic_leaf_of_two_le G hconn hacyc (by omega)
    have hne1 : (Finset.univ.filter (fun w => G.Adj u w)).card = 1 := hu1
    obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp hne1
    have huu' : G.Adj u u' := by
      have hm : u' ∈ Finset.univ.filter (fun w => G.Adj u w) := by rw [hu']; exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp hm).2
    have huniq : ∀ w, G.Adj u w → w = u' := by
      intro w hw
      have hm : w ∈ Finset.univ.filter (fun z => G.Adj u z) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      rw [hu', Finset.mem_singleton] at hm
      exact hm
    let V' := { v : V // v ≠ u }
    let G' : SimpleGraph V' := G.induce { v : V | v ≠ u }
    have hcard' : Fintype.card V' = m' + 1 := by
      have := Fintype.card_subtype_compl (fun v : V => v = u)
      simp only [Fintype.card_unique] at this
      have hsub : Fintype.card { v : V // ¬ v = u } = Fintype.card V' := rfl
      omega
    have hconn' : Conn G' := by
      intro a b
      obtain ⟨w0⟩ := hconn a.1 b.1
      let p := w0.toPath.1
      have hp : p.IsPath := w0.toPath.2
      have hno_u : ∀ z ∈ p.support, z ≠ u := by
        intro z hz rfl
        have haux : ∀ {x y : V} (q : G.Walk x y), q.IsPath → z ∈ q.support → x ≠ z → y ≠ z →
            ∃ z1 z2, z1 ≠ z2 ∧ G.Adj z z1 ∧ G.Adj z z2 := by
          intro x y q
          induction q with
          | nil => intro _ hu hx _; simp at hu; exact absurd hu.symm hx
          | @cons x0 x1 y0 hx01 q' ihq =>
            intro hqp hu hxu hyu
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
            rcases hu with rfl | hu'
            · exact absurd rfl hxu
            · cases q' with
              | nil => simp at hu'; exact absurd hu'.symm hyu
              | @cons _ x2 _ hx12 q'' =>
                by_cases hx1u : x1 = z
                · subst hx1u
                  refine ⟨x0, x2, ?_, hx01.symm, hx12⟩
                  intro h02
                  subst h02
                  have hndq := hqp.support_nodup
                  simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hndq
                  exact hndq.1 (Or.inr (SimpleGraph.Walk.start_mem_support q''))
                · exact ihq (SimpleGraph.Walk.IsPath.of_cons hqp) hu' hx1u hyu
        obtain ⟨z1, z2, h12, hz1, hz2⟩ := haux p hp hz a.2 b.2
        exact h12 ((huniq z1 hz1).trans (huniq z2 hz2).symm)
      exact ⟨p.induce { v : V | v ≠ u } hno_u⟩
    have hacyc' : IsAcyc G' := by
      intro a c hc
      let f : G' ↪g G := SimpleGraph.Embedding.induce { v : V | v ≠ u }
      exact hacyc a.1 (c.map f.toHom) (isCycle_map_of_injective f.toHom f.injective hc)
    have hih := ih V' G' hcard' hconn' hacyc'
    have hedges : G.edgeFinset = insert s(u, u') (G'.edgeFinset.image (Sym2.map Subtype.val)) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_image, Sym2.exists]
        constructor
        · intro hxy
          by_cases hxu : x = u
          · subst hxu
            left; rw [huniq y hxy]
          · by_cases hyu : y = u
            · subst hyu
              left; rw [huniq x hxy.symm, Sym2.eq_swap]
            · right
              refine ⟨⟨x, hxu⟩, ⟨y, hyu⟩, ?_, rfl⟩
              exact hxy
        · rintro (heq | ⟨a, b, hab, heq⟩)
          · rw [heq]; exact huu'
          · have : s(x, y) = s(a.1, b.1) := heq.symm
            rw [this]; exact hab
    have hnot_mem : s(u, u') ∉ G'.edgeFinset.image (Sym2.map Subtype.val) := by
      intro hmem
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp hmem
      induction e using Sym2.ind with
      | _ a b =>
        change s(a.1, b.1) = s(u, u') at he
        rw [Sym2.eq_iff] at he
        rcases he with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact a.2 ha
        · exact b.2 hb
    have hinj : Function.Injective (Sym2.map (Subtype.val : V' → V)) :=
      Sym2.map.injective Subtype.val_injective
    rw [hedges, Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective _ hinj]
    omega

lemma delete_first_edge_of_cycle_conn {V : Type*} {G : SimpleGraph V} {v0 w0 : V}
    (hvw0 : G.Adj v0 w0) (c1 : G.Walk w0 v0)
    (hc : (SimpleGraph.Walk.cons hvw0 c1).IsCycle) (hconn : Conn G) :
    Conn (G.deleteEdges {s(v0, w0)}) := by
  let H := G.deleteEdges ({s(v0, w0)} : Set (Sym2 V))
  have hnd := hc.edges_nodup
  simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
  have hwalk_avoid : ∀ {a b : V} (p : G.Walk a b), s(v0, w0) ∉ p.edges → H.Walk a b := by
    intro a b p
    induction p with
    | nil => intro _; exact .nil
    | @cons x y z hxy p' ih =>
      intro hnot
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
      exact SimpleGraph.Walk.cons
        (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, fun hm => hnot.1 (by simpa using hm.symm)⟩)
        (ih hnot.2)
  have hq : H.Walk w0 v0 := hwalk_avoid c1 hnd.1
  have hstep : ∀ x y, G.Adj x y → Reach H x y := by
    intro x y hxy
    by_cases he : s(x, y) = s(v0, w0)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hq.reverse⟩
      · exact ⟨hq⟩
    · exact ⟨SimpleGraph.Walk.cons (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩) .nil⟩
  intro a b
  obtain ⟨p⟩ := hconn a b
  induction p with
  | nil => exact reach_refl H _
  | @cons x y z hxy _ ih => exact reach_trans (hstep x y hxy) ih

lemma sum_sub_two_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i - 2) ≤ (∑ i ∈ s, f i) - 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    omega

lemma forest_card_bound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hacyc : IsAcyc G) (P : Finset V) (hdeg : ∀ v : V, v ∉ P → 3 ≤ deg G v) :
    (Finset.univ \ P).card ≤ 3 * (P.card - 2) := by
  let comps : Finset (Finset V) := Finset.univ.image (fun u => Finset.univ.filter (fun w => Reach G u w))
  have hcomp_mem : ∀ C ∈ comps, C.Nonempty ∧
      (∀ u ∈ C, ∀ w ∈ C, Reach G u w) ∧ (∀ u ∈ C, ∀ w : V, G.Adj u w → w ∈ C) := by
    intro C hC
    obtain ⟨u0, _, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach_refl G u0⟩⟩, ?_, ?_⟩
    · intro u hu w hw
      exact reach_trans (reach_symm (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hw).2
    · intro u hu w huw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach_trans (Finset.mem_filter.mp hu).2 ⟨SimpleGraph.Walk.cons huw .nil⟩⟩
  have hdisj : Set.PairwiseDisjoint (comps : Set (Finset V)) id := by
    intro C1 hC1 C2 hC2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    apply hne
    obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hC1
    obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp hC2
    ext w
    simp only [id_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2 ⊢
    exact ⟨fun h => reach_trans (reach_trans hx2 (reach_symm hx1)) h,
      fun h => reach_trans (reach_trans hx1 (reach_symm hx2)) h⟩
  have hbiu : comps.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach_refl G x⟩⟩
  have hcomp_bd : ∀ C ∈ comps, (C \ P).card ≤ (C ∩ P).card - 2 := by
    intro C hC
    obtain ⟨hCne, hCreach, hCcl⟩ := hcomp_mem C hC
    by_cases h1 : C.card ≤ 1
    · obtain ⟨v, hv⟩ := hCne
      have hCeq : C = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun x hx => Finset.card_le_one.mp h1 x hx v hv⟩
      subst hCeq
      have hvP : v ∈ P := by
        by_contra hvnotP
        have h3 := hdeg v hvnotP
        have h0 : deg G v = 0 := by
          rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ hvw
          have hwC := hCcl v (Finset.mem_singleton_self v) w hvw
          rw [Finset.mem_singleton] at hwC
          exact G.loopless.irrefl v (hwC ▸ hvw)
        omega
      simp [hvP]
    · obtain ⟨v0, hv0⟩ := hCne
      letI : Nonempty C := ⟨⟨v0, hv0⟩⟩
      let H : SimpleGraph C := G.induce (C : Set V)
      have hHconn : Conn H := fun a b => by
        obtain ⟨p⟩ := hCreach a.1 a.2 b.1 b.2
        have hpC : ∀ z ∈ p.support, z ∈ C := by
          have haux : ∀ {x y : V} (q : G.Walk x y), x ∈ C → ∀ z ∈ q.support, z ∈ C := by
            intro x y q
            induction q with
            | nil => intro hx z hz; simp at hz; exact hz ▸ hx
            | @cons u v w huv q' ih =>
              intro hu z hz
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact hu
              · exact ih (hCcl u hu v huv) z hz'
          exact haux p a.2
        exact ⟨p.induce (C : Set V) hpC⟩
      have hHacyc : IsAcyc H := fun a c hc => by
        let f : H ↪g G := SimpleGraph.Embedding.induce (C : Set V)
        exact hacyc a.1 (c.map f.toHom) (isCycle_map_of_injective f.toHom f.injective hc)
      have hcard_pos : 1 ≤ Fintype.card C := Fintype.card_pos
      obtain ⟨m0, hm0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card C ≠ 0)
      have hedge := tree_edge_card m0 C H hm0 hHconn hHacyc
      have hsum := sum_deg_eq_twice_edges H
      have hdeg1 : ∀ a : C, 1 ≤ deg H a := fun a => by
        obtain ⟨b, hbC, hba⟩ : ∃ b ∈ C, b ≠ a.1 := by
          by_contra hall; push Not at hall
          have : C.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => (hall x hx).trans (hall y hy).symm
          omega
        obtain ⟨p⟩ := hHconn a ⟨b, hbC⟩
        cases p with
        | nil => exact absurd rfl hba
        | @cons _ w _ haw _ => exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw⟩⟩
      have hdeg3 : ∀ a : C, a.1 ∉ P → 3 ≤ deg H a := fun a haP => by
        have h3 := hdeg a.1 haP
        have heq : deg H a = deg G a.1 := by
          apply Finset.card_bij (fun b _ => b.1)
          · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
          · intro b1 _ b2 _ h; exact Subtype.ext h
          · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            exact ⟨⟨w, hCcl a.1 a.2 w hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
        omega
      have hlow : 3 * (C \ P).card + (C ∩ P).card ≤ ∑ a : C, deg H a := by
        have hsplit : ∑ a : C, (if a.1 ∈ P then 1 else 3) ≤ ∑ a : C, deg H a := by
          apply Finset.sum_le_sum; intro a _
          split_ifs with ha
          · exact hdeg1 a
          · exact hdeg3 a ha
        have hlhs : ∑ a : C, (if a.1 ∈ P then 1 else 3) = 3 * (C \ P).card + (C ∩ P).card := by
          rw [Finset.sum_coe_sort C (fun x => if x ∈ P then 1 else 3), Finset.sum_ite]
          simp only [Finset.sum_const, smul_eq_mul, mul_one]
          have ha1 : (C.filter (fun x => x ∈ P)).card = (C ∩ P).card := by congr 1
          have ha2 : (C.filter (fun x => x ∉ P)).card = (C \ P).card := by congr 1; ext x; simp
          rw [ha1, ha2]; omega
        omega
      have hpart : (C \ P).card + (C ∩ P).card = C.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; by_cases hx : x ∈ P <;> simp [hx]
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      have hcc : Fintype.card C = C.card := Fintype.card_coe C
      omega
  have hsdiff : (Finset.univ \ P).card = ∑ C ∈ comps, (C \ P).card := by
    have heq : Finset.univ \ P = comps.biUnion (fun C => C \ P) := by
      rw [← hbiu]; ext x; simp only [Finset.mem_sdiff, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨C, hC, hx⟩, hP⟩ => ⟨C, hC, hx, hP⟩, fun ⟨C, hC, hx, hP⟩ => ⟨⟨C, hC, hx⟩, hP⟩⟩
    rw [heq, Finset.card_biUnion]
    intro C1 hC1 C2 hC2 hne
    exact (hdisj hC1 hC2 hne).mono Finset.sdiff_subset Finset.sdiff_subset
  have hinter : P.card = ∑ C ∈ comps, (C ∩ P).card := by
    have heq : P = comps.biUnion (fun C => C ∩ P) := by
      have hup : P = Finset.univ ∩ P := by ext x; simp
      conv_lhs => rw [hup, ← hbiu]
      ext x; simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨C, hC, hx⟩, hP⟩ => ⟨C, hC, hx, hP⟩, fun ⟨C, hC, hx, hP⟩ => ⟨⟨C, hC, hx⟩, hP⟩⟩
    have hc_eq : P.card = (comps.biUnion (fun C => C ∩ P)).card := congrArg Finset.card heq
    rw [hc_eq, Finset.card_biUnion]
    intro C1 hC1 C2 hC2 hne
    exact (hdisj hC1 hC2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [hsdiff, hinter]
  calc ∑ C ∈ comps, (C \ P).card
      ≤ ∑ C ∈ comps, ((C ∩ P).card - 2) := Finset.sum_le_sum hcomp_bd
    _ ≤ (∑ C ∈ comps, (C ∩ P).card) - 2 := sum_sub_two_le comps (fun C => (C ∩ P).card)
    _ ≤ 3 * ((∑ C ∈ comps, (C ∩ P).card) - 2) := by omega

lemma walk_cycle_two_paths {V : Type*} {G : SimpleGraph V} {v : V}
    (c : G.Walk v v) (hc : c.IsCycle) {a b : V} (ha : a ∈ c.support) (hb : b ∈ c.support) (hab : a ≠ b) :
    ∃ (p1 p2 : G.Walk a b), p1.IsPath ∧ p2.IsPath ∧
      (∀ e ∈ p1.edges, e ∈ c.edges) ∧ (∀ e ∈ p2.edges, e ∈ c.edges) ∧
      (∀ z ∈ p1.support, z ∈ p2.support → z = a ∨ z = b) ∧
      p1.length + p2.length = c.length := by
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
            exact hp2_ne (SimpleGraph.Walk.length_eq_zero_iff.mp (by simpa using hls))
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
            exact hp1_ne (SimpleGraph.Walk.length_eq_zero_iff.mp (by simpa using hls))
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

lemma cactus_cycle_disconnects {V : Type} (G : SimpleGraph V) (hcac : IsCactus G)
    {v : V} (c : G.Walk v v) (hc : c.IsCycle) :
    let H := G.deleteEdges c.edges.toFinset
    ∀ a ∈ c.support, ∀ b ∈ c.support, a ≠ b → ¬ Reach H a b := by
  intro H a ha b hb hab hreach
  obtain ⟨q0⟩ := hreach
  let q := q0.toPath.1
  have hq_path : q.IsPath := q0.toPath.2
  have hchord : ∃ (x y : V) (r : H.Walk x y),
      x ∈ c.support ∧ y ∈ c.support ∧ x ≠ y ∧ r.IsPath ∧
      ∀ z ∈ r.support, z ∈ c.support → z = x ∨ z = y := by
    have haux : ∀ (len : ℕ) (x y : V) (r : H.Walk x y),
        r.length ≤ len → x ∈ c.support → y ∈ c.support → x ≠ y → r.IsPath →
        ∃ (x' y' : V) (r' : H.Walk x' y'),
          x' ∈ c.support ∧ y' ∈ c.support ∧ x' ≠ y' ∧ r'.IsPath ∧
          ∀ z ∈ r'.support, z ∈ c.support → z = x' ∨ z = y' := by
      intro len
      induction len with
      | zero =>
        intro x y r hlen _ _ hxy _
        have hlen0 : r.length = 0 := Nat.eq_zero_of_le_zero hlen
        exact absurd (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0)) hxy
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
            exact hzy (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0))
          exact ih x z r1 (by omega) hx hz_c (Ne.symm hzx) (hrp.takeUntil hz_sup)
    exact haux q.length a b q le_rfl ha hb hab hq_path
  obtain ⟨x, y, r, hx, hy, hxy, hrp, hrint⟩ := hchord
  obtain ⟨p1, p2, hp1, hp2, hp1e, hp2e, hdisj_sup, hlen12⟩ := walk_cycle_two_paths c hc hx hy hxy
  have hr_ge1 : 1 ≤ r.length := by
    by_contra h0
    have hlen0 : r.length = 0 := by omega
    exact hxy (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0))
  have hsub : H ≤ G := SimpleGraph.deleteEdges_le _
  let rG : G.Walk x y := r.mapLe hsub
  have hrG_path : rG.IsPath := hrp.mapLe hsub
  have hrG_edges : ∀ e ∈ rG.edges, e ∉ c.edges := by
    have haux_e : ∀ {a b : V} (w : H.Walk a b), ∀ e ∈ w.edges, e ∉ c.edges := by
      intro a b w
      induction w with
      | nil => intro e he; simp at he
      | @cons u w1 z huw w' ih =>
        intro e he
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · have hnot : s(u, w1) ∉ (c.edges.toFinset : Set (Sym2 V)) := (SimpleGraph.deleteEdges_adj.mp huw).2
          simpa using hnot
        · exact ih e he'
    intro e he
    exact haux_e r e (by simpa [rG] using he)
  have hp1_pos : 1 ≤ p1.length := by
    by_contra h0
    have hlen0 : p1.length = 0 := by omega
    exact hxy (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0))
  have hp2_pos : 1 ≤ p2.length := by
    by_contra h0
    have hlen0 : p2.length = 0 := by omega
    exact hxy (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0))
  have hchoose : ∃ (pA pB : G.Walk x y), pA.IsPath ∧ pB.IsPath ∧
      (∀ e ∈ pA.edges, e ∈ c.edges) ∧ (∀ e ∈ pB.edges, e ∈ c.edges) ∧
      (∀ z ∈ pA.support, z ∈ pB.support → z = x ∨ z = y) ∧
      1 ≤ pA.length ∧ 2 ≤ pB.length := by
    by_cases h2 : 2 ≤ p2.length
    · exact ⟨p1, p2, hp1, hp2, hp1e, hp2e, hdisj_sup, hp1_pos, h2⟩
    · exact ⟨p2, p1, hp2, hp1, hp2e, hp1e, fun z h1 h2 => hdisj_sup z h2 h1, hp2_pos, by
        have hc3 := cycle_three_le_length c hc; omega⟩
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
          obtain ⟨e, he, hze⟩ := walk_mem_edges_of_mem_support pA hpA1 h1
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
    · have huy : u = y := SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp hpA0)
      subst huy
      have hr_e : s(x, u) ∈ rG.edges := by
        cases hr : rG with
        | nil => simp [hr] at hr1
        | @cons _ w _ hxw r'' =>
          have hnil : r''.Nil := by rw [hr] at hr1; simp at hr1; exact hr1
          have hwu : w = u := SimpleGraph.Walk.Nil.eq hnil
          subst hwu; simp
      exact hrG_edges s(x, u) hr_e (hpAe s(x, u) (by rw [hpAc]; simp))

lemma cactus_card_bound : ∀ (E : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.edgeFinset.card ≤ E → IsCactus G → ∀ P : Finset V,
    (∀ v : V, v ∉ P → 3 ≤ deg G v) → (Finset.univ \ P).card ≤ 3 * (P.card - 2) := by
  intro E
  induction E with
  | zero =>
    intro V _ G _ hE _ P hdeg
    have hacyc : IsAcyc G := by
      intro v c hc
      have h3 := cycle_three_le_length c hc
      cases c with
      | nil => simp at h3
      | @cons _ w _ hvw _ =>
        have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr hvw⟩
        omega
    exact forest_card_bound G hacyc P hdeg
  | succ E' ih =>
    intro V _ G _ hE hcac P hdeg
    by_cases hacyc : IsAcyc G
    · exact forest_card_bound G hacyc P hdeg
    · unfold IsAcyc at hacyc
      push Not at hacyc
      obtain ⟨v0, c, hc⟩ := hacyc
      let H : SimpleGraph V := G.deleteEdges c.edges.toFinset
      have hHle : H ≤ G := SimpleGraph.deleteEdges_le _
      have hHcac : IsCactus H := isCactus_mono hHle hcac
      have hc3 := cycle_three_le_length c hc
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
            exact (SimpleGraph.deleteEdges_adj.mp h1).2 (by simp [hc0])
        have := Finset.card_lt_card hsub
        omega
      let Cset : Finset V := c.support.toFinset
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
            exact ⟨fun hx => by rcases hx with hx | hm; rw [hx, hh]; exact hv0t; exact hm, fun hm => Or.inr hm⟩
        rw [show Cset = c.support.toFinset from rfl, heq_t, List.toFinset_card_of_nodup hnd]
        have := SimpleGraph.Walk.length_support c
        cases hs : c.support with
        | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil c)
        | cons h t => rw [hs] at this; simp at this ⊢; omega
      let P' : Finset V := P ∪ Cset
      have hdegH : ∀ v : V, v ∉ P' → 3 ≤ deg H v := by
        intro v hvP'
        have hvP : v ∉ P := fun h => hvP' (Finset.mem_union_left _ h)
        have hvC : v ∉ Cset := fun h => hvP' (Finset.mem_union_right _ h)
        have heq : Finset.univ.filter (fun w => H.Adj v w) = Finset.univ.filter (fun w => G.Adj v w) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, SimpleGraph.deleteEdges_adj,
            Finset.mem_coe, List.mem_toFinset]
          exact ⟨And.left, fun hvw => ⟨hvw, fun hmem => hvC (List.mem_toFinset.mpr
            (SimpleGraph.Walk.mem_support_of_mem_edges hmem (by simp)))⟩⟩
        rw [deg, heq]; exact hdeg v hvP
      have hsub_bd : ∀ (K Q : Finset V), (∀ x ∈ K, ∀ w, H.Adj x w → w ∈ K) →
          (∀ x ∈ K, x ∉ Q → 3 ≤ deg H x) → (K \ Q).card ≤ 3 * ((K ∩ Q).card - 2) := by
        intro K Q hKcl hKdeg
        let HK : SimpleGraph K := H.induce (K : Set V)
        have hHKcac : IsCactus HK := isCactus_induce _ hHcac
        have hHKcard : HK.edgeFinset.card ≤ E' := by
          have hle : HK.edgeFinset.card ≤ H.edgeFinset.card := by
            let f : Sym2 K → Sym2 V := Sym2.map Subtype.val
            have hinj : Function.Injective f := Sym2.map.injective Subtype.val_injective
            rw [← Finset.card_image_of_injective _ hinj]
            apply Finset.card_le_card
            intro e he
            obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
            induction e0 using Sym2.ind with
            | _ a b => simp only [SimpleGraph.mem_edgeFinset] at he0 ⊢; exact he0
          omega
        let QK : Finset K := Finset.univ.filter (fun i => i.1 ∈ Q)
        have hdegHK : ∀ i : K, i ∉ QK → 3 ≤ deg HK i := by
          intro i hiQK
          have hiQ : i.1 ∉ Q := by simpa [QK] using hiQK
          have h3 := hKdeg i.1 i.2 hiQ
          have heq : deg HK i = deg H i.1 := by
            apply Finset.card_bij (fun j _ => j.1)
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
            · intro j1 _ j2 _ h; exact Subtype.ext h
            · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
              exact ⟨⟨w, hKcl i.1 i.2 w hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
          omega
        have hih := ih K HK hHKcard hHKcac QK hdegHK
        have hs1 : (Finset.univ \ QK).card = (K \ Q).card := by
          apply Finset.card_bij (fun i _ => i.1)
          · intro i hi; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, QK, Finset.mem_filter] at hi
            exact Finset.mem_sdiff.mpr ⟨i.2, hi⟩
          · intro i1 _ i2 _ h; exact Subtype.ext h
          · intro w hw; obtain ⟨hwK, hwQ⟩ := Finset.mem_sdiff.mp hw
            exact ⟨⟨w, hwK⟩, by simp [QK, hwQ], rfl⟩
        have hs2 : QK.card = (K ∩ Q).card := by
          apply Finset.card_bij (fun i _ => i.1)
          · intro i hi; simp only [QK, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_inter.mpr ⟨i.2, hi⟩
          · intro i1 _ i2 _ h; exact Subtype.ext h
          · intro w hw; obtain ⟨hwK, hwQ⟩ := Finset.mem_inter.mp hw
            exact ⟨⟨w, hwK⟩, by simp [QK, hwQ], rfl⟩
        rw [← hs1, ← hs2]; convert hih
      have hdisc := cactus_cycle_disconnects G hcac c hc
      let Comp : V → Finset V := fun u => Finset.univ.filter (fun w => Reach H u w)
      have hComp_cl : ∀ u, ∀ x ∈ Comp u, ∀ w, H.Adj x w → w ∈ Comp u := fun u x hx w hxw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach_trans (Finset.mem_filter.mp hx).2 ⟨SimpleGraph.Walk.cons hxw .nil⟩⟩
      have hComp_disj : ∀ u ∈ Cset, ∀ w ∈ Cset, u ≠ w → Disjoint (Comp u) (Comp w) := by
        intro u hu w hw huw
        rw [Finset.disjoint_left]
        intro x hxu hxw
        simp only [Comp, Finset.mem_filter, Finset.mem_univ, true_and] at hxu hxw
        exact hdisc u (List.mem_toFinset.mp hu) w (List.mem_toFinset.mp hw) huw (reach_trans hxu (reach_symm hxw))
      have hComp_bound : ∀ u ∈ Cset, (Comp u \ P').card ≤ 3 * ((Comp u ∩ P').card - 2) :=
        fun u _ => hsub_bd (Comp u) P' (hComp_cl u) (fun x _ hx => hdegH x hx)
      let Rest : Finset V := Finset.univ \ Cset.biUnion Comp
      have hRest_cl : ∀ x ∈ Rest, ∀ w, H.Adj x w → w ∈ Rest := by
        intro x hx w hxw
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_univ w, fun hmem => ?_⟩
        obtain ⟨u, huC, hwu⟩ := Finset.mem_biUnion.mp hmem
        have hxK : x ∈ Comp u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          reach_trans (Finset.mem_filter.mp hwu).2 ⟨SimpleGraph.Walk.cons hxw.symm .nil⟩⟩
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨u, huC, hxK⟩)
      have hRest_bound : (Rest \ P).card ≤ 3 * ((Rest ∩ P).card - 2) :=
        hsub_bd Rest P hRest_cl (fun x hxR hxP => by
          have hxC : x ∉ Cset := fun hC => (Finset.mem_sdiff.mp hxR).2
            (Finset.mem_biUnion.mpr ⟨x, hC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach_refl H x⟩⟩)
          exact hdegH x (by simp [P', hxP, hxC]))
      have hComp_inter_P' : ∀ u ∈ Cset, Comp u ∩ P' = insert u (Comp u ∩ P) := by
        intro u hu
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, P', Finset.mem_union]
        constructor
        · rintro ⟨hxK, hxP | hxC⟩
          · exact Or.inr ⟨hxK, hxP⟩
          · by_cases hxu : x = u
            · exact Or.inl hxu
            · exfalso; exact hdisc u (List.mem_toFinset.mp hu) x (List.mem_toFinset.mp hxC) (Ne.symm hxu)
                (Finset.mem_filter.mp hxK).2
        · rintro (rfl | ⟨hxK, hxP⟩)
          · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach_refl H _⟩, Or.inr hu⟩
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
            have hxnotP' : x ∉ P' := fun hxP' => by
              have := (hComp_inter_P' u hu) ▸ Finset.mem_inter.mpr ⟨hx, hxP'⟩
              rw [hemp] at this; simp [hxu] at this
            have hpos : 0 < (Comp u \ P').card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxnotP'⟩⟩
            omega
        have hdegH0 : ∀ w, ¬ H.Adj u w := fun w huw =>
          H.loopless.irrefl w (Finset.mem_singleton.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨SimpleGraph.Walk.cons huw .nil⟩⟩)) ▸ huw)
        have hdegG_le2 : deg G u ≤ 2 := by
          have hinc : ∀ w, G.Adj u w → s(u, w) ∈ c.edges := fun w huw => by
            by_contra hnot
            exact hdegH0 w (SimpleGraph.deleteEdges_adj.mpr ⟨huw, by simpa using hnot⟩)
          let c' := c.rotate u (List.mem_toFinset.mp hu)
          have hc' : c'.IsCycle := hc.rotate (List.mem_toFinset.mp hu)
          have hrot_e : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e => (c.rotate_edges u (List.mem_toFinset.mp hu)).mem_iff
          have hcard_e : (c'.edges.filter (fun e => u ∈ e)).length ≤ 2 := by
            cases hc'0 : c' with
            | nil => have := cycle_three_le_length c' hc'; rw [hc'0] at this; simp at this
            | @cons _ w1 _ huw1 c1 =>
              have hu_not_c1_int : ∀ e ∈ c1.edges, u ∈ e → e = c1.edges.getLast (by
                  intro hnil
                  have hlen0 : c1.length = 0 := by rw [← SimpleGraph.Walk.length_edges]; simp [hnil]
                  have := cycle_three_le_length c' hc'; rw [hc'0] at this; simp at this; omega) := by
                have hnd : c'.support.tail.Nodup := hc'.support_nodup
                rw [hc'0, SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
                have haux : ∀ {x y : V} (q : G.Walk x y), q.support.Nodup →
                    ∀ e ∈ q.edges, y ∈ e → ∀ (hne : q.edges ≠ []), e = q.edges.getLast hne := by
                  intro x y q
                  induction q with
                  | nil => intro _ _ he; simp at he
                  | @cons a b d hab q' ihq =>
                    intro hndq e he hde hne
                    cases q' with
                    | nil => simp at he; simp [he]
                    | @cons _ d2 _ hbd2 q'' =>
                      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
                      rcases he with rfl | he'
                      · exfalso
                        simp only [Sym2.mem_iff] at hde
                        have hd_in : d ∈ (SimpleGraph.Walk.cons hbd2 q'').support := by
                          have hmem := List.getLast_mem (SimpleGraph.Walk.support_ne_nil (SimpleGraph.Walk.cons hbd2 q''))
                          rw [SimpleGraph.Walk.getLast_support (SimpleGraph.Walk.cons hbd2 q'')] at hmem
                          exact hmem
                        rcases hde with rfl | rfl
                        · rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hndq
                          exact hndq.1 hd_in
                        · rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hndq
                          have hnd2 := hndq.2
                          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
                          have hd_in2 : d ∈ q''.support := by
                            have hmem := List.getLast_mem (SimpleGraph.Walk.support_ne_nil q'')
                            rw [SimpleGraph.Walk.getLast_support q''] at hmem
                            exact hmem
                          exact hnd2.1 hd_in2
                      · have hne' : (SimpleGraph.Walk.cons hbd2 q'').edges ≠ [] := by simp
                        have hgl : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbd2 q'')).edges.getLast hne =
                            (SimpleGraph.Walk.cons hbd2 q'').edges.getLast hne' := by
                          simpa only [SimpleGraph.Walk.edges_cons] using List.getLast_cons hne'
                        rw [hgl]
                        exact ihq (List.nodup_cons.mp hndq).2 e (by simpa using he') hde hne'
                exact fun e he hue => haux c1 hnd e he hue _
              have hc1_ne : c1.edges ≠ [] := by
                intro hnil
                have hlen0 : c1.length = 0 := by rw [← SimpleGraph.Walk.length_edges]; simp [hnil]
                have := cycle_three_le_length c' hc'; rw [hc'0] at this; simp at this; omega
              have hsub2 : ((SimpleGraph.Walk.cons huw1 c1).edges.filter (fun e => u ∈ e)).toFinset ⊆
                  {s(u, w1), c1.edges.getLast hc1_ne} := by
                intro e he
                simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
                  SimpleGraph.Walk.edges_cons, List.mem_cons] at he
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
          have hinj_w : Function.Injective (fun w : V => s(u, w)) := by
            intro w1 w2 h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          rw [deg, ← Finset.card_image_of_injective _ hinj_w]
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
        · have hins : insert u (Comp u ∩ P) = Comp u ∩ P := Finset.insert_eq_of_mem
            (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach_refl H _⟩, huP⟩)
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
            · exact ⟨⟨x, hxC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach_refl H _⟩⟩, hxP⟩
            · exact ⟨⟨u, huC, hxK⟩, hxP⟩
        rw [hsplit, Finset.card_union_of_disjoint, Finset.card_biUnion]
        · intro u hu w hw huw
          exact (hComp_disj u hu w hw huw).mono Finset.sdiff_subset Finset.sdiff_subset
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨u, _, hxK⟩ := Finset.mem_biUnion.mp hx2
          exact (Finset.mem_sdiff.mp hxK).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hx1).1)
      have hC_ge1 : ∀ u ∈ Cset, 1 ≤ (Comp u ∩ P).card := fun u hu => by
        by_cases huP : u ∈ P
        · exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, reach_refl H _⟩, huP⟩⟩
        · exact hComp_nonempty_P u hu huP
      have hbiu_bd : (Cset.biUnion Comp \ P).card ≤ 3 * ((Cset.biUnion Comp ∩ P).card - 2) := by
        rw [hsum_sdiff, hsum_P]
        have h1 : ∑ u ∈ Cset, (Comp u \ P').card ≤ ∑ u ∈ Cset, 3 * ((Comp u ∩ P).card - 1) :=
          Finset.sum_le_sum fun u hu => hterm_le u hu
        have h2 : ∑ u ∈ Cset, 3 * ((Comp u ∩ P).card - 1) = 3 * ((∑ u ∈ Cset, (Comp u ∩ P).card) - Cset.card) := by
          rw [← Finset.mul_sum]; congr 1
          have hsub_sum : ∑ u ∈ Cset, ((Comp u ∩ P).card - 1) + Cset.card = ∑ u ∈ Cset, (Comp u ∩ P).card := by
            have : ∑ u ∈ Cset, ((Comp u ∩ P).card - 1) + ∑ _u ∈ Cset, 1 = ∑ u ∈ Cset, ((Comp u ∩ P).card - 1 + 1) :=
              (Finset.sum_add_distrib).symm
            rw [Finset.sum_const, smul_eq_mul, mul_one] at this
            rw [this]; apply Finset.sum_congr rfl; intro u hu; have := hC_ge1 u hu; omega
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

lemma deg_split_sdiff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    (Finset.univ.filter (fun w => w ∉ S ∧ G.Adj v w)).card +
      (S.filter (fun w => G.Adj v w)).card = deg G v := by
  rw [deg, ← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hw : w ∈ S <;> simp [hw]
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact (Finset.mem_filter.mp hw1).2.1 (Finset.mem_filter.mp hw2).1

lemma bfs_greedy_color {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin 3)) (r : V) (hconn : Conn G)
    (hdeg : ∀ v, deg G v ≤ (L v).card) (hr : deg G r < (L r).card) :
    ∃ c : V → Fin 3, ListColor G L c := by
  have haux : ∀ (m : ℕ) (S : Finset V) (c : V → Fin 3), S.card = m → r ∈ S →
      (∀ v ∈ S, ∃ k : ℕ, ∃ p : G.Walk r v, p.length = k ∧ ∀ z ∈ p.support, z ∈ S) →
      (∀ u ∉ S, ∀ v ∉ S, G.Adj u v → c u ≠ c v) →
      (∀ v ∉ S, c v ∈ L v) →
      ∃ c' : V → Fin 3, ListColor G L c' := by
    intro m
    induction m with
    | zero => intro S _ hm hrS; exfalso; rw [Finset.card_eq_zero.mp hm] at hrS; exact Finset.notMem_empty r hrS
    | succ m' ih =>
      intro S c hm hrS hreach hprop hL
      by_cases hS1 : S.card ≤ 1
      · have hSeq : S = {r} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hrS, fun x hx => Finset.card_le_one.mp hS1 x hx r hrS⟩
        have hSfilt : (S.filter (fun w => G.Adj r w)) = ∅ := by
          rw [hSeq, Finset.filter_eq_empty_iff]
          intro w hw hrw
          rw [Finset.mem_singleton] at hw
          exact G.loopless.irrefl r (hw ▸ hrw)
        have hsp := deg_split_sdiff G S r
        rw [hSfilt, Finset.card_empty] at hsp
        let used := (Finset.univ.filter (fun w => w ∉ S ∧ G.Adj r w)).image c
        have hused_le : used.card ≤ (Finset.univ.filter (fun w => w ∉ S ∧ G.Adj r w)).card :=
          Finset.card_image_le
        have hused : used.card < (L r).card := by omega
        have hex : ∃ col ∈ L r, col ∉ used := by
          by_contra hall
          push Not at hall
          have : (L r).card ≤ used.card := Finset.card_le_card (fun col hcol => hall col hcol)
          omega
        obtain ⟨col, hcolL, hcolU⟩ := hex
        refine ⟨Function.update c r col, ?_, ?_⟩
        · intro v
          by_cases hv : v = r
          · subst hv; simpa using hcolL
          · have hvS : v ∉ S := by rw [hSeq, Finset.mem_singleton]; exact hv
            rw [Function.update_of_ne hv]; exact hL v hvS
        · intro u v huv
          by_cases hu : u = r
          · subst hu
            have hvr : v ≠ u := fun h => G.loopless.irrefl u (h ▸ huv)
            have hvS : v ∉ S := by rw [hSeq, Finset.mem_singleton]; exact hvr
            rw [Function.update_self, Function.update_of_ne hvr]
            intro heq; apply hcolU
            exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, huv⟩, heq.symm⟩
          · by_cases hv : v = r
            · subst hv
              have huS : u ∉ S := by rw [hSeq, Finset.mem_singleton]; exact hu
              rw [Function.update_self, Function.update_of_ne hu]
              intro heq; apply hcolU
              exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, huv.symm⟩, heq⟩
            · have huS : u ∉ S := by rw [hSeq, Finset.mem_singleton]; exact hu
              have hvS : v ∉ S := by rw [hSeq, Finset.mem_singleton]; exact hv
              rw [Function.update_of_ne hu, Function.update_of_ne hv]
              exact hprop u huS v hvS huv
      · have hS2 : 2 ≤ S.card := by omega
        let dist : V → ℕ := fun v =>
          if h : v ∈ S then Nat.find (hreach v h) else 0
        obtain ⟨u, huS, humax⟩ := Finset.exists_max_image S dist ⟨r, hrS⟩
        have hdist_r : dist r = 0 := by
          simp only [dist, hrS, ↓reduceDIte]
          exact Nat.eq_zero_of_le_zero (Nat.find_min' (hreach r hrS) ⟨.nil, rfl, fun z hz => by simp at hz; exact hz ▸ hrS⟩)
        have hex_ne : ∃ v ∈ S, v ≠ r := by
          by_contra hall; push Not at hall
          have : S.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => (hall x hx).trans (hall y hy).symm
          omega
        obtain ⟨v0, hv0S, hv0r⟩ := hex_ne
        have hv0_pos : 1 ≤ dist v0 := by
          simp only [dist, hv0S, ↓reduceDIte]
          by_contra h0
          have hz : Nat.find (hreach v0 hv0S) = 0 := by omega
          obtain ⟨p0, hp0len, _⟩ := Nat.find_spec (hreach v0 hv0S)
          rw [hz] at hp0len
          exact hv0r (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp hp0len)).symm
        have hu_pos : 1 ≤ dist u := le_trans hv0_pos (humax v0 hv0S)
        have hur : u ≠ r := fun h => by rw [h, hdist_r] at hu_pos; omega
        obtain ⟨pu, hpu_len, hpuS⟩ := Nat.find_spec (hreach u huS)
        have hpu_len' : pu.length = dist u := by simp only [dist, huS, ↓reduceDIte]; exact hpu_len
        have hu_nbr : 1 ≤ (S.filter (fun w => G.Adj u w)).card := by
          cases hpu : pu.reverse with
          | nil =>
            have h0 : pu.length = 0 := by
              have := congrArg SimpleGraph.Walk.length hpu
              simpa using this
            omega
          | @cons _ w _ huw _ =>
            apply Finset.card_pos.mpr
            refine ⟨w, Finset.mem_filter.mpr ⟨hpuS w ?_, huw⟩⟩
            have hmem_rev : w ∈ pu.reverse.support := by
              rw [hpu, SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem_rev
        have hsp_u := deg_split_sdiff G S u
        have hdu := hdeg u
        let used := (Finset.univ.filter (fun w => w ∉ S ∧ G.Adj u w)).image c
        have hused_le : used.card ≤ (Finset.univ.filter (fun w => w ∉ S ∧ G.Adj u w)).card :=
          Finset.card_image_le
        have hused : used.card < (L u).card := by omega
        have hex : ∃ col ∈ L u, col ∉ used := by
          by_contra hall; push Not at hall
          have : (L u).card ≤ used.card := Finset.card_le_card (fun col hcol => hall col hcol)
          omega
        obtain ⟨col, hcolL, hcolU⟩ := hex
        let S' := S.erase u
        let c' := Function.update c u col
        have hm' : S'.card = m' := by rw [Finset.card_erase_of_mem huS, hm]; omega
        have hrS' : r ∈ S' := Finset.mem_erase.mpr ⟨hur.symm, hrS⟩
        have hreach' : ∀ v ∈ S', ∃ k : ℕ, ∃ p : G.Walk r v, p.length = k ∧ ∀ z ∈ p.support, z ∈ S' := by
          intro v hvS'
          have hvS : v ∈ S := Finset.mem_of_mem_erase hvS'
          have hvu : v ≠ u := (Finset.mem_erase.mp hvS').1
          obtain ⟨pv, hpv_len, hpvS⟩ := Nat.find_spec (hreach v hvS)
          have hpv_len' : pv.length = dist v := by simp only [dist, hvS, ↓reduceDIte]; exact hpv_len
          have hu_not_pv : u ∉ pv.support := by
            intro hu_in
            let pt := pv.takeUntil u hu_in
            let pd := pv.dropUntil u hu_in
            have hcat : pt.append pd = pv := SimpleGraph.Walk.take_spec pv hu_in
            have hlen : pt.length + pd.length = pv.length := by rw [← SimpleGraph.Walk.length_append, hcat]
            have hpd_pos : 1 ≤ pd.length := by
              by_contra h0
              have hlen0 : pd.length = 0 := by omega
              exact hvu (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0)).symm
            have hpt_sup : ∀ z ∈ pt.support, z ∈ S := fun z hz => by
              apply hpvS z
              have hsup := congrArg SimpleGraph.Walk.support hcat
              rw [SimpleGraph.Walk.support_append] at hsup
              rw [← hsup]
              exact List.mem_append_left _ hz
            have hle : dist u ≤ pt.length := by
              simp only [dist, huS, ↓reduceDIte]
              exact Nat.find_min' (hreach u huS) ⟨pt, rfl, hpt_sup⟩
            have := humax v hvS
            omega
          exact ⟨pv.length, pv, rfl, fun z hz => Finset.mem_erase.mpr ⟨fun hzu => hu_not_pv (hzu ▸ hz), hpvS z hz⟩⟩
        have hprop' : ∀ x ∉ S', ∀ y ∉ S', G.Adj x y → c' x ≠ c' y := by
          intro x hx y hy hxy
          simp only [S', Finset.mem_erase, not_and] at hx hy
          by_cases hxu : x = u
          · subst hxu
            have hyu : y ≠ x := fun h => G.loopless.irrefl x (h ▸ hxy)
            have hyS : y ∉ S := fun h => hy hyu h
            simp only [c', Function.update_self, Function.update_of_ne hyu]
            intro heq; apply hcolU
            exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS, hxy⟩, heq.symm⟩
          · by_cases hyu : y = u
            · subst hyu
              have hxS : x ∉ S := fun h => hx hxu h
              simp only [c', Function.update_self, Function.update_of_ne hxu]
              intro heq; apply hcolU
              exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, hxy.symm⟩, heq⟩
            · have hxS : x ∉ S := fun h => hx hxu h
              have hyS : y ∉ S := fun h => hy hyu h
              simp only [c', Function.update_of_ne hxu, Function.update_of_ne hyu]
              exact hprop x hxS y hyS hxy
        have hL' : ∀ v ∉ S', c' v ∈ L v := by
          intro v hv
          simp only [S', Finset.mem_erase, not_and] at hv
          by_cases hvu : v = u
          · subst hvu; simp [c', hcolL]
          · simp only [c', Function.update_of_ne hvu]; exact hL v (fun h => hv hvu h)
        exact ih S' c' hm' hrS' hreach' hprop' hL'
  exact haux (Fintype.card V) Finset.univ (fun _ => 0) Finset.card_univ (Finset.mem_univ r)
    (fun v _ => by obtain ⟨p⟩ := hconn r v; exact ⟨p.length, p, rfl, fun _ _ => Finset.mem_univ _⟩)
    (fun u hu => absurd (Finset.mem_univ u) hu)
    (fun v hv => absurd (Finset.mem_univ v) hv)

lemma deg2_adj_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w a b c : V} (hw : deg G w ≤ 2) (ha : G.Adj w a) (hb : G.Adj w b) (hc : G.Adj w c)
    (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  by_contra hbc
  have hsub : ({a, b, c} : Finset V) ⊆ Finset.univ.filter (fun y => G.Adj w y) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  have h3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have := Finset.card_le_card hsub
  rw [← deg] at this
  omega

lemma same_first_edge_path_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg2 : ∀ v : V, deg G v ≤ 2) :
    ∀ {u v : V} (p q : G.Walk u v), p.IsPath → q.IsPath →
      1 ≤ p.length → 1 ≤ q.length → p.support.getD 1 u = q.support.getD 1 u → p = q := by
  intro u v p
  induction p with
  | nil => intro _ _ _ h; simp at h
  | @cons a b d hab p' ih =>
    intro q hp hq _ hq1 hfirst
    cases q with
    | nil => simp at hq1
    | @cons _ b' _ hab' q' =>
      have hg1 : (SimpleGraph.Walk.cons hab p').support.getD 1 a = b := by
        rw [SimpleGraph.Walk.support_cons]
        cases hs : p'.support with
        | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil p')
        | cons h _ =>
          have hh : h = b := by have := SimpleGraph.Walk.head_support p'; simp [hs] at this; exact this
          simp [hh]
      have hg2 : (SimpleGraph.Walk.cons hab' q').support.getD 1 a = b' := by
        rw [SimpleGraph.Walk.support_cons]
        cases hs : q'.support with
        | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil q')
        | cons h _ =>
          have hh : h = b' := by have := SimpleGraph.Walk.head_support q'; simp [hs] at this; exact this
          simp [hh]
      rw [hg1, hg2] at hfirst
      subst hfirst
      congr 1
      cases p' with
      | nil =>
        cases q' with
        | nil => rfl
        | @cons _ z _ hbz q'' =>
          exfalso
          have hnd := (SimpleGraph.Walk.IsPath.of_cons hq).support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          have hmem : b ∈ q''.support := by
            have := SimpleGraph.Walk.getLast_support q''
            have hm := List.getLast_mem (SimpleGraph.Walk.support_ne_nil q'')
            rw [this] at hm; exact hm
          exact hnd.1 hmem
      | @cons _ z1 _ hbz1 p'' =>
        cases q' with
        | nil =>
          exfalso
          have hnd := (SimpleGraph.Walk.IsPath.of_cons hp).support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          have hmem : b ∈ p''.support := by
            have := SimpleGraph.Walk.getLast_support p''
            have hm := List.getLast_mem (SimpleGraph.Walk.support_ne_nil p'')
            rw [this] at hm; exact hm
          exact hnd.1 hmem
        | @cons _ z2 _ hbz2 q'' =>
          have hndp := hp.support_nodup
          have hndq := hq.support_nodup
          have hz1a : z1 ≠ a := fun h => (List.nodup_cons.mp hndp).1
            (h ▸ List.mem_cons_of_mem b (SimpleGraph.Walk.start_mem_support p''))
          have hz2a : z2 ≠ a := fun h => (List.nodup_cons.mp hndq).1
            (h ▸ List.mem_cons_of_mem b (SimpleGraph.Walk.start_mem_support q''))
          have hz12 : z1 = z2 := deg2_adj_eq G (hdeg2 b) hab.symm hbz1 hbz2 hz1a.symm hz2a.symm
          apply ih _ (SimpleGraph.Walk.IsPath.of_cons hp) (SimpleGraph.Walk.IsPath.of_cons hq)
            (by simp) (by simp)
          have g1 : (SimpleGraph.Walk.cons hbz1 p'').support.getD 1 b = z1 := by
            rw [SimpleGraph.Walk.support_cons]
            cases hs : p''.support with
            | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil p'')
            | cons h _ =>
              have hh : h = z1 := by have := SimpleGraph.Walk.head_support p''; simp [hs] at this; exact this
              simp [hh]
          have g2 : (SimpleGraph.Walk.cons hbz2 q'').support.getD 1 b = z2 := by
            rw [SimpleGraph.Walk.support_cons]
            cases hs : q''.support with
            | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil q'')
            | cons h _ =>
              have hh : h = z2 := by have := SimpleGraph.Walk.head_support q''; simp [hs] at this; exact this
              simp [hh]
          rw [g1, g2, hz12]

lemma subcubic_le2_isCactus {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg2 : ∀ v : V, deg G v ≤ 2) : IsCactus G := by
  intro u v huv p q hp hq hp2 hq2
  cases p with
  | nil => simp at hp2
  | @cons _ w1 _ huw1 p' =>
    cases q with
    | nil => simp at hq2
    | @cons _ w2 _ huw2 q' =>
      have hw1v : v ≠ w1 := by
        intro h; subst h
        have hnd := (SimpleGraph.Walk.IsPath.of_cons hp).support_nodup
        cases p' with
        | nil => simp at hp2
        | @cons _ z _ hvz p'' =>
          have hmem : v ∈ p''.support := by
            have := SimpleGraph.Walk.getLast_support p''
            have hm := List.getLast_mem (SimpleGraph.Walk.support_ne_nil p'')
            rw [this] at hm; exact hm
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hmem
      have hw2v : v ≠ w2 := by
        intro h; subst h
        have hnd := (SimpleGraph.Walk.IsPath.of_cons hq).support_nodup
        cases q' with
        | nil => simp at hq2
        | @cons _ z _ hvz q'' =>
          have hmem : v ∈ q''.support := by
            have := SimpleGraph.Walk.getLast_support q''
            have hm := List.getLast_mem (SimpleGraph.Walk.support_ne_nil q'')
            rw [this] at hm; exact hm
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hmem
      have hw12 : w1 = w2 := deg2_adj_eq G (hdeg2 u) huv huw1 huw2 hw1v hw2v
      apply same_first_edge_path_eq G hdeg2 _ _ hp hq (by simp) (by simp)
      have g1 : (SimpleGraph.Walk.cons huw1 p').support.getD 1 u = w1 := by
        rw [SimpleGraph.Walk.support_cons]
        cases hs : p'.support with
        | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil p')
        | cons h _ =>
          have hh : h = w1 := by have := SimpleGraph.Walk.head_support p'; simp [hs] at this; exact this
          simp [hh]
      have g2 : (SimpleGraph.Walk.cons huw2 q').support.getD 1 u = w2 := by
        rw [SimpleGraph.Walk.support_cons]
        cases hs : q'.support with
        | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil q')
        | cons h _ =>
          have hh : h = w2 := by have := SimpleGraph.Walk.head_support q'; simp [hs] at this; exact this
          simp [hh]
      rw [g1, g2, hw12]

lemma walk_stay_in_bridge_side {V : Type*} {G : SimpleGraph V} {C1 : Finset V} {c w0 : V}
    (hc : c ∉ C1) (hw0 : w0 ∈ C1)
    (hbr : ∀ u ∈ C1, ∀ z ∉ C1, G.Adj u z → u = w0 ∧ z = c)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) (hp2 : 2 ≤ p.length)
    (ha : a ∈ C1) (hb : b ∈ C1) (hdisj : ¬ (a = w0 ∧ b = c)) :
    ∀ z ∈ p.support, z ∈ C1 := by
  have haux : ∀ {x y : V} (q : G.Walk x y), q.IsPath → x ∈ C1 → y ∈ C1 →
      (∀ z ∈ q.support, z ∈ C1) ∨ (w0 ∈ q.support ∧ c ∈ q.support) := by
    intro x y q
    induction q with
    | nil => intro _ hx _; left; intro z hz; simp at hz; exact hz ▸ hx
    | @cons x0 x1 y0 hx01 q' ih =>
      intro hqp hx0 hy0
      by_cases hx1 : x1 ∈ C1
      · rcases ih (SimpleGraph.Walk.IsPath.of_cons hqp) hx1 hy0 with hleft | ⟨hw, hc'⟩
        · left; intro z hz; simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'; exact hx0; exact hleft z hz'
        · right; exact ⟨List.mem_cons_of_mem _ hw, List.mem_cons_of_mem _ hc'⟩
      · obtain ⟨rfl, rfl⟩ := hbr x0 hx0 x1 hx1 hx01
        right; exact ⟨SimpleGraph.Walk.start_mem_support _, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)⟩
  rcases haux p hp ha hb with hgood | ⟨hw, hc_in⟩
  · exact hgood
  · exfalso
    have hc_not : c ∉ [a, b] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl) <;> exact hc ‹_›
    let p1 := p.takeUntil c hc_in
    let p2 := p.dropUntil c hc_in
    have hcat : p1.append p2 = p := SimpleGraph.Walk.take_spec p hc_in
    have hnd := hp.support_nodup
    have hc_not_a : c ≠ a := fun h => hc (h ▸ ha)
    have hc_not_b : c ≠ b := fun h => hc (h ▸ hb)
    have hp1_pos : 1 ≤ p1.length := by
      by_contra h0
      have hlen0 : p1.length = 0 := by omega
      exact hc_not_a (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0)).symm
    have hp2_pos : 1 ≤ p2.length := by
      by_contra h0
      have hlen0 : p2.length = 0 := by omega
      exact hc_not_b (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0))
    have hlast_p1 : ∃ u ∈ C1, G.Adj u c ∧ u ∈ p1.support := by
      cases hp1r : p1.reverse with
      | nil =>
        have : p1.length = 0 := by have := congrArg SimpleGraph.Walk.length hp1r; simpa using this
        omega
      | @cons _ u _ hcu q1 =>
        have hu_mem : u ∈ p1.support := by
          have : u ∈ p1.reverse.support := by rw [hp1r, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        have hu_in_C1 : u ∈ C1 := by
          by_contra huC
          have hstep_c : ∀ {x y : V} (r : G.Walk x y), x ∈ C1 → y ∉ C1 → ∃ x' ∈ C1, ∃ y' ∉ C1, G.Adj x' y' ∧ x' ∈ r.support ∧ y' ∈ r.support := by
            intro x y r
            induction r with
            | nil => intro hx hy; exact absurd hx hy
            | @cons r0 r1 r2 hr01 r' ihr =>
              intro hr0 hy2
              by_cases hr1 : r1 ∈ C1
              · obtain ⟨x', hx', y', hy', hadj, hx's, hy's⟩ := ihr hr1 hy2
                exact ⟨x', hx', y', hy', hadj, List.mem_cons_of_mem _ hx's, List.mem_cons_of_mem _ hy's⟩
              · exact ⟨r0, hr0, r1, hr1, hr01, SimpleGraph.Walk.start_mem_support _, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)⟩
          obtain ⟨x', hx', y', hy', hadj, _, hy's⟩ := hstep_c (p1.takeUntil u hu_mem) ha huC
          obtain ⟨_, hy'c⟩ := hbr x' hx' y' hy' hadj
          rw [hy'c] at hy's
          have hcat1 := SimpleGraph.Walk.take_spec p1 hu_mem
          have hsup := congrArg SimpleGraph.Walk.support hcat1
          rw [SimpleGraph.Walk.support_append] at hsup
          have hlen_p1 : (p1.takeUntil u hu_mem).length + (p1.dropUntil u hu_mem).length = p1.length := by
            rw [← SimpleGraph.Walk.length_append, hcat1]
          have hdrop_pos : 1 ≤ (p1.dropUntil u hu_mem).length := by
            by_contra h0
            have hlen0 : (p1.dropUntil u hu_mem).length = 0 := by omega
            have huc : u = c := SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0)
            exact G.loopless.irrefl c (huc ▸ hcu)
          have hc_in_drop : c ∈ (p1.dropUntil u hu_mem).support.tail := by
            cases hds : (p1.dropUntil u hu_mem).support with
            | nil => exact absurd hds (SimpleGraph.Walk.support_ne_nil _)
            | cons hd tl =>
              have htl_ne : tl ≠ [] := by
                intro hnil
                have hls := SimpleGraph.Walk.length_support (p1.dropUntil u hu_mem)
                rw [hds, hnil] at hls
                simp only [List.length_cons, List.length_nil] at hls
                omega
              have hlast_d : (p1.dropUntil u hu_mem).support.getLast (SimpleGraph.Walk.support_ne_nil _) = c :=
                SimpleGraph.Walk.getLast_support _
              have hm := List.getLast_mem htl_ne
              have hgl : tl.getLast htl_ne = c := by
                have h1' : (hd :: tl).getLast (by simp) = tl.getLast htl_ne := List.getLast_cons htl_ne
                have h2' : (hd :: tl).getLast (by simp) = c := by simp [← hds, hlast_d]
                exact h1'.symm.trans h2'
              simpa [hds] using hgl ▸ hm
          have hc_nd := (hp.takeUntil hc_in).support_nodup
          rw [← hsup, List.nodup_append] at hc_nd
          exact hc_nd.2.2 c hy's c hc_in_drop rfl
        exact ⟨u, hu_in_C1, hcu.symm, hu_mem⟩
    have hfirst_p2 : ∃ v ∈ C1, G.Adj c v ∧ v ∈ p2.support := by
      cases hp2c : p2 with
      | nil =>
        have h0 : p2.length = 0 := by rw [hp2c]; simp
        omega
      | @cons _ v _ hcv q2 =>
        have hv_mem : v ∈ p2.support := by rw [hp2c, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
        have hv_C1 : v ∈ C1 := by
          by_contra hvC
          have hstep_c : ∀ {x y : V} (r : G.Walk x y), x ∉ C1 → y ∈ C1 → ∃ x' ∉ C1, ∃ y' ∈ C1, G.Adj x' y' ∧ x' ∈ r.support ∧ y' ∈ r.support := by
            intro x y r
            induction r with
            | nil => intro hx hy; exact absurd hy hx
            | @cons r0 r1 r2 hr01 r' ihr =>
              intro hr0 hy2
              by_cases hr1 : r1 ∈ C1
              · exact ⟨r0, hr0, r1, hr1, hr01, SimpleGraph.Walk.start_mem_support _, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)⟩
              · obtain ⟨x', hx', y', hy', hadj, hx's, hy's⟩ := ihr hr1 hy2
                exact ⟨x', hx', y', hy', hadj, List.mem_cons_of_mem _ hx's, List.mem_cons_of_mem _ hy's⟩
          obtain ⟨x', hx', y', hy', hadj, hx's, _⟩ := hstep_c q2 hvC hb
          obtain ⟨_, hx'c⟩ := hbr y' hy' x' hx' hadj.symm
          rw [hx'c] at hx's
          have hp2_nd : p2.support.Nodup := (hp.dropUntil hc_in).support_nodup
          rw [hp2c, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp2_nd
          exact hp2_nd.1 hx's
        exact ⟨v, hv_C1, hcv, by rw [← hp2c]; exact hv_mem⟩
    obtain ⟨u, huC1, huc, hup1⟩ := hlast_p1
    obtain ⟨v, hvC1, hcv, hvp2⟩ := hfirst_p2
    obtain ⟨huw, _⟩ := hbr u huC1 c hc huc
    obtain ⟨hvw, _⟩ := hbr v hvC1 c hc hcv.symm
    rw [huw] at hup1
    have hsup := congrArg SimpleGraph.Walk.support hcat
    rw [SimpleGraph.Walk.support_append] at hsup
    rw [← hsup] at hnd
    have hw_tail : w0 ∈ p2.support.tail := by
      cases hp2c : p2 with
      | nil => simp [hp2c] at hp2_pos
      | @cons _ v' _ hcv' q2 =>
        rw [SimpleGraph.Walk.support_cons, List.tail_cons]
        rw [hp2c, SimpleGraph.Walk.support_cons, List.mem_cons] at hvp2
        rcases hvp2 with hcw | hq2
        · exact absurd (hcw ▸ hvC1) hc
        · exact hvw ▸ hq2
    exact (List.nodup_append.mp hnd).2.2 w0 hup1 w0 hw_tail rfl

lemma walk_bridge_not_length2 {V : Type*} {G : SimpleGraph V} {C1 : Finset V} {c w0 : V}
    (hc : c ∉ C1) (hw0 : w0 ∈ C1)
    (hbr : ∀ u ∈ C1, ∀ z ∉ C1, G.Adj u z → u = w0 ∧ z = c)
    (p : G.Walk w0 c) (hp : p.IsPath) (hp2 : 2 ≤ p.length) : False := by
  have hstep : ∀ {x y : V} (q : G.Walk x y), x ∈ C1 → y ∉ C1 →
      ∃ u ∈ C1, ∃ z ∉ C1, G.Adj u z ∧ s(u, z) ∈ q.edges := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hx hy
    | @cons a b d hab q' ih =>
      intro ha hd
      by_cases hb : b ∈ C1
      · obtain ⟨u, hu, z, hz, hadj, he⟩ := ih hb hd
        exact ⟨u, hu, z, hz, hadj, List.mem_cons_of_mem _ he⟩
      · exact ⟨a, ha, b, hb, hab, List.mem_cons_self⟩
  obtain ⟨u, hu, z, hz, hadj, he⟩ := hstep p hw0 hc
  obtain ⟨rfl, rfl⟩ := hbr u hu z hz hadj
  exact edge_back_not_mem_path p hp hp2 (by simpa [Sym2.eq_swap] using he)

lemma walk_map_induce {V : Type*} {G : SimpleGraph V} (S : Set V) {a b : V}
    (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ S) :
    (p.induce S hp).map (SimpleGraph.Embedding.induce S).toHom = p := by
  induction p with
  | nil => rfl
  | @cons x y z hxy p' ih =>
    simp only [SimpleGraph.Walk.induce_cons, SimpleGraph.Walk.map_cons]
    congr 1
    exact ih _

lemma bridge_split_not_cactus {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C1 : Finset V} {c w0 : V}
    (hc : c ∉ C1) (hw0 : w0 ∈ C1)
    (hbr : ∀ u ∈ C1, ∀ z ∉ C1, G.Adj u z → u = w0 ∧ z = c)
    (hcac1 : IsCactus (G.induce (C1 : Set V))) (hnot : ¬ IsCactus G) :
    ¬ IsCactus (G.induce ((Finset.univ \ C1 : Finset V) : Set V)) := by
  intro hcac2
  apply hnot
  intro u v huv p q hp hq hp2 hq2
  let K2 : Finset V := Finset.univ \ C1
  have hbrK : ∀ a ∈ K2, ∀ b ∉ K2, G.Adj a b → a = c ∧ b = w0 := by
    intro a ha b hb hab
    have ha' : a ∉ C1 := (Finset.mem_sdiff.mp ha).2
    have hb' : b ∈ C1 := by
      by_contra hbn
      exact hb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbn⟩)
    obtain ⟨rfl, rfl⟩ := hbr b hb' a ha' hab.symm
    exact ⟨rfl, rfl⟩
  by_cases hu : u ∈ C1
  · by_cases hv : v ∈ C1
    · have hpC := walk_stay_in_bridge_side hc hw0 hbr p hp hp2 hu hv (fun ⟨_, hvc⟩ => hc (hvc ▸ hv))
      have hqC := walk_stay_in_bridge_side hc hw0 hbr q hq hq2 hu hv (fun ⟨_, hvc⟩ => hc (hvc ▸ hv))
      let f : G.induce (C1 : Set V) ↪g G := SimpleGraph.Embedding.induce _
      have heq := hcac1 ⟨u, hu⟩ ⟨v, hv⟩ huv (p.induce _ hpC) (q.induce _ hqC)
        (by
          apply SimpleGraph.Walk.IsPath.mk'
          have hmp : ((p.induce _ hpC).map f.toHom).support = p.support := congrArg SimpleGraph.Walk.support (walk_map_induce _ p hpC)
          have hnd := hp.support_nodup
          rw [← hmp, SimpleGraph.Walk.support_map] at hnd
          exact List.Nodup.of_map f hnd)
        (by
          apply SimpleGraph.Walk.IsPath.mk'
          have hmp : ((q.induce _ hqC).map f.toHom).support = q.support := congrArg SimpleGraph.Walk.support (walk_map_induce _ q hqC)
          have hnd := hq.support_nodup
          rw [← hmp, SimpleGraph.Walk.support_map] at hnd
          exact List.Nodup.of_map f hnd)
        (by have hlen := congrArg SimpleGraph.Walk.length (walk_map_induce _ p hpC); rw [SimpleGraph.Walk.length_map] at hlen; rw [hlen]; exact hp2)
        (by have hlen := congrArg SimpleGraph.Walk.length (walk_map_induce _ q hqC); rw [SimpleGraph.Walk.length_map] at hlen; rw [hlen]; exact hq2)
      have := congrArg (SimpleGraph.Walk.map f.toHom) heq
      rwa [walk_map_induce, walk_map_induce] at this
    · obtain ⟨rfl, rfl⟩ := hbr u hu v hv huv
      exact absurd (walk_bridge_not_length2 hc hw0 hbr p hp hp2) not_false
  · by_cases hv : v ∈ C1
    · obtain ⟨rfl, rfl⟩ := hbr v hv u hu huv.symm
      exact absurd (walk_bridge_not_length2 hc hw0 hbr p.reverse hp.reverse (by simpa using hp2)) not_false
    · have huK : u ∈ K2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
      have hvK : v ∈ K2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
      have hcK : c ∈ K2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩
      have hw0K : w0 ∉ K2 := fun h => (Finset.mem_sdiff.mp h).2 hw0
      have hpK := walk_stay_in_bridge_side hw0K hcK hbrK p hp hp2 huK hvK (fun ⟨_, hvw⟩ => hv (hvw ▸ hw0))
      have hqK := walk_stay_in_bridge_side hw0K hcK hbrK q hq hq2 huK hvK (fun ⟨_, hvw⟩ => hv (hvw ▸ hw0))
      let f : G.induce (K2 : Set V) ↪g G := SimpleGraph.Embedding.induce _
      have heq := hcac2 ⟨u, huK⟩ ⟨v, hvK⟩ huv (p.induce _ hpK) (q.induce _ hqK)
        (by
          apply SimpleGraph.Walk.IsPath.mk'
          have hmp : ((p.induce _ hpK).map f.toHom).support = p.support := congrArg SimpleGraph.Walk.support (walk_map_induce _ p hpK)
          have hnd := hp.support_nodup
          rw [← hmp, SimpleGraph.Walk.support_map] at hnd
          exact List.Nodup.of_map f hnd)
        (by
          apply SimpleGraph.Walk.IsPath.mk'
          have hmp : ((q.induce _ hqK).map f.toHom).support = q.support := congrArg SimpleGraph.Walk.support (walk_map_induce _ q hqK)
          have hnd := hq.support_nodup
          rw [← hmp, SimpleGraph.Walk.support_map] at hnd
          exact List.Nodup.of_map f hnd)
        (by have hlen := congrArg SimpleGraph.Walk.length (walk_map_induce _ p hpK); rw [SimpleGraph.Walk.length_map] at hlen; rw [hlen]; exact hp2)
        (by have hlen := congrArg SimpleGraph.Walk.length (walk_map_induce _ q hqK); rw [SimpleGraph.Walk.length_map] at hlen; rw [hlen]; exact hq2)
      have := congrArg (SimpleGraph.Walk.map f.toHom) heq
      rwa [walk_map_induce, walk_map_induce] at this

def ReachAv {V : Type*} (G : SimpleGraph V) (c a b : V) : Prop :=
  ∃ p : G.Walk a b, c ∉ p.support

lemma reachAv_refl {V : Type*} (G : SimpleGraph V) (c a : V) (ha : a ≠ c) : ReachAv G c a a :=
  ⟨.nil, by simp [ha.symm]⟩

lemma reachAv_symm {V : Type*} {G : SimpleGraph V} {c a b : V} (h : ReachAv G c a b) : ReachAv G c b a :=
  ⟨h.choose.reverse, fun hm => h.choose_spec (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm)⟩

lemma reachAv_trans {V : Type*} {G : SimpleGraph V} {c a b d : V}
    (h1 : ReachAv G c a b) (h2 : ReachAv G c b d) : ReachAv G c a d :=
  ⟨h1.choose.append h2.choose, fun hm => by
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hm
    rcases hm with hm | hm
    · exact h1.choose_spec hm
    · exact h2.choose_spec (List.mem_of_mem_tail hm)⟩

lemma cut_vertex_split {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : Conn G) (c : V) (hcdeg : deg G c ≤ 3)
    (hnot : ¬ Conn (G.induce {v : V | v ≠ c})) :
    ∃ (C1 : Finset V) (w0 : V), C1.Nonempty ∧ c ∉ C1 ∧ w0 ∈ C1 ∧ G.Adj c w0 ∧
      (∀ u ∈ C1, ∀ z ∉ C1, G.Adj u z → u = w0 ∧ z = c) ∧
      Conn (G.induce (C1 : Set V)) ∧
      Conn (G.induce ((Finset.univ \ C1 : Finset V) : Set V)) := by
  let U : Finset V := Finset.univ.erase c
  let comps : Finset (Finset V) := U.image (fun u => U.filter (fun w => ReachAv G c u w))
  have hcomp_props : ∀ C ∈ comps, C.Nonempty ∧ C ⊆ U ∧
      (∀ u ∈ C, ∀ z ∉ C, G.Adj u z → z = c) ∧
      Conn (G.induce (C : Set V)) := by
    intro C hC
    obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hC
    have hu0_ne : u0 ≠ c := (Finset.mem_erase.mp hu0).1
    refine ⟨⟨u0, Finset.mem_filter.mpr ⟨hu0, reachAv_refl G c u0 hu0_ne⟩⟩, Finset.filter_subset _ U, ?_, ?_⟩
    · intro u hu z hz huz
      by_contra hzc
      apply hz
      have huR := (Finset.mem_filter.mp hu).2
      have hstep : ReachAv G c u z := ⟨SimpleGraph.Walk.cons huz .nil, by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1 h.symm, fun h => hzc h.symm⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzc, Finset.mem_univ _⟩, reachAv_trans huR hstep⟩
    · intro a b
      have haR := (Finset.mem_filter.mp a.2).2
      have hbR := (Finset.mem_filter.mp b.2).2
      obtain ⟨p, hp⟩ := reachAv_trans (reachAv_symm haR) hbR
      have hpC : ∀ z ∈ p.support, z ∈ U.filter (fun w => ReachAv G c u0 w) := fun z hz => by
        have hzc : z ≠ c := fun h => hp (h ▸ hz)
        let pt := p.takeUntil z hz
        have hpt_not : c ∉ pt.support := fun hm => by
          have hcat := SimpleGraph.Walk.take_spec p hz
          have hsup := congrArg SimpleGraph.Walk.support hcat
          rw [SimpleGraph.Walk.support_append] at hsup
          exact hp (hsup ▸ List.mem_append_left _ hm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzc, Finset.mem_univ _⟩,
          reachAv_trans haR ⟨pt, hpt_not⟩⟩
      exact ⟨p.induce _ hpC⟩
  have hdisj : Set.PairwiseDisjoint (comps : Set (Finset V)) id := by
    intro C1 hC1 C2 hC2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    apply hne
    obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hC1
    obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp hC2
    ext w
    simp only [id_eq, Finset.mem_filter] at hx1 hx2 ⊢
    exact ⟨fun ⟨hwU, h1⟩ => ⟨hwU, reachAv_trans (reachAv_trans hx2.2 (reachAv_symm hx1.2)) h1⟩,
      fun ⟨hwU, h2⟩ => ⟨hwU, reachAv_trans (reachAv_trans hx1.2 (reachAv_symm hx2.2)) h2⟩⟩
  have hbiu : comps.biUnion id = U := by
    ext x
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨C, hC, hxC⟩; exact (hcomp_props C hC).2.1 hxC
    · intro hxU
      exact ⟨U.filter (fun w => ReachAv G c x w), Finset.mem_image.mpr ⟨x, hxU, rfl⟩,
        Finset.mem_filter.mpr ⟨hxU, reachAv_refl G c x (Finset.mem_erase.mp hxU).1⟩⟩
  have h2comps : 2 ≤ comps.card := by
    unfold Conn at hnot; push Not at hnot
    obtain ⟨a, b, hab⟩ := hnot
    have haU : a.1 ∈ U := Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩
    have hbU : b.1 ∈ U := Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩
    let Ca := U.filter (fun w => ReachAv G c a.1 w)
    let Cb := U.filter (fun w => ReachAv G c b.1 w)
    have hCa_mem : Ca ∈ comps := Finset.mem_image.mpr ⟨a.1, haU, rfl⟩
    have hCb_mem : Cb ∈ comps := Finset.mem_image.mpr ⟨b.1, hbU, rfl⟩
    have hne : Ca ≠ Cb := by
      intro heq
      have hb_in : b.1 ∈ Ca := by rw [heq]; exact Finset.mem_filter.mpr ⟨hbU, reachAv_refl G c b.1 b.2⟩
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hb_in).2
      exact hab ⟨p.induce {v : V | v ≠ c} (fun z hz hzc => hp (hzc ▸ hz))⟩
    exact Finset.one_lt_card.mpr ⟨Ca, hCa_mem, Cb, hCb_mem, hne⟩
  have hnbr_pos : ∀ C ∈ comps, 1 ≤ (C.filter (fun w => G.Adj c w)).card := by
    intro C hC
    obtain ⟨⟨u0, hu0⟩, _, hCcl, _⟩ := hcomp_props C hC
    obtain ⟨p⟩ := hconn c u0
    have hstep : ∀ {x y : V} (q : G.Walk x y), x ∉ C → y ∈ C → ∃ w ∈ C, G.Adj c w := by
      intro x y q
      induction q with
      | nil => intro hx hy; exact absurd hy hx
      | @cons q0 q1 q2 hq01 q' ihq =>
        intro hq0 hq2
        by_cases hq1 : q1 ∈ C
        · have hq0c : q0 = c := hCcl q1 hq1 q0 hq0 hq01.symm
          exact ⟨q1, hq1, hq0c ▸ hq01⟩
        · exact ihq hq1 hq2
    obtain ⟨w, hwC, hcw⟩ := hstep p (fun hcC => (Finset.mem_erase.mp ((hcomp_props C hC).2.1 hcC)).1 rfl) hu0
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwC, hcw⟩⟩
  have hsum_deg : ∑ C ∈ comps, (C.filter (fun w => G.Adj c w)).card = deg G c := by
    rw [deg, ← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨C, _, _, hcw⟩; exact hcw
      · intro hcw
        have hwc : w ≠ c := fun h => G.loopless.irrefl c (h ▸ hcw)
        have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hwc, Finset.mem_univ _⟩
        rw [← hbiu] at hwU
        obtain ⟨C, hC, hwC⟩ := Finset.mem_biUnion.mp hwU
        exact ⟨C, hC, hwC, hcw⟩
    · intro C1 hC1 C2 hC2 hne
      exact (hdisj hC1 hC2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hex1 : ∃ C1 ∈ comps, (C1.filter (fun w => G.Adj c w)).card = 1 := by
    by_contra hall; push Not at hall
    have hge2 : ∀ C ∈ comps, 2 ≤ (C.filter (fun w => G.Adj c w)).card := fun C hC => by
      have h1 := hnbr_pos C hC
      have hne := hall C hC
      omega
    have hsum_ge : 2 * comps.card ≤ ∑ C ∈ comps, (C.filter (fun w => G.Adj c w)).card := by
      calc 2 * comps.card = ∑ _C ∈ comps, 2 := by simp [mul_comm]
        _ ≤ ∑ C ∈ comps, (C.filter (fun w => G.Adj c w)).card := Finset.sum_le_sum hge2
    omega
  obtain ⟨C1, hC1, hcard1⟩ := hex1
  obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp hcard1
  have hw0_mem : w0 ∈ C1.filter (fun w => G.Adj c w) := by rw [hw0_eq]; exact Finset.mem_singleton_self _
  obtain ⟨hw0C, hcw0⟩ := Finset.mem_filter.mp hw0_mem
  obtain ⟨hC1ne, hC1U, hC1cl, hC1conn⟩ := hcomp_props C1 hC1
  have hcnot : c ∉ C1 := fun hcC => (Finset.mem_erase.mp (hC1U hcC)).1 rfl
  refine ⟨C1, w0, hC1ne, hcnot, hw0C, hcw0, ?_, hC1conn, ?_⟩
  · intro u hu z hz huz
    have hzc : z = c := hC1cl u hu z hz huz
    subst hzc
    have hum : u ∈ C1.filter (fun w => G.Adj z w) := Finset.mem_filter.mpr ⟨hu, huz.symm⟩
    rw [hw0_eq, Finset.mem_singleton] at hum
    exact ⟨hum, rfl⟩
  · intro a b
    let K2 : Finset V := Finset.univ \ C1
    have hbr_c : ∀ u ∈ C1, ∀ z ∉ C1, G.Adj u z → z = c := hC1cl
    have has_c_exit : ∀ {x y : V} (p : G.Walk x y), c ∉ p.support → x ∈ K2 → y ∈ K2 →
        ∀ z ∈ p.support, z ∈ K2 := by
      intro x y p hnc hxK hyK z hz
      by_contra hzK
      have hzC : z ∈ C1 := by by_contra hzC'; exact hzK (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzC'⟩)
      have hstep : ∀ {u v : V} (q : G.Walk u v), u ∈ K2 → v ∈ C1 → ∃ a' ∈ K2, ∃ b' ∈ C1, G.Adj a' b' ∧ a' ∈ q.support := by
        intro u v q
        induction q with
        | nil => intro hu hv; exact absurd hv (Finset.mem_sdiff.mp hu).2
        | @cons q0 q1 q2 hq01 q' ihq =>
          intro hq0 hv
          by_cases hq1 : q1 ∈ C1
          · exact ⟨q0, hq0, q1, hq1, hq01, SimpleGraph.Walk.start_mem_support _⟩
          · obtain ⟨a', ha', b', hb', hadj, has⟩ := ihq (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq1⟩) hv
            exact ⟨a', ha', b', hb', hadj, List.mem_cons_of_mem _ has⟩
      obtain ⟨a', ha', b', hb', hadj, has⟩ := hstep (p.takeUntil z hz) hxK hzC
      have ha'c : a' = c := hC1cl b' hb' a' (Finset.mem_sdiff.mp ha').2 hadj.symm
      have hcat := SimpleGraph.Walk.take_spec p hz
      have hsup := congrArg SimpleGraph.Walk.support hcat
      rw [SimpleGraph.Walk.support_append] at hsup
      exact hnc (hsup ▸ List.mem_append_left _ (ha'c ▸ has))
    obtain ⟨p⟩ := hconn a.1 b.1
    by_cases hcp : c ∈ p.support
    · have hq1_fin : ∃ q1' : G.Walk a.1 c, ∀ z ∈ q1'.support, z ∈ K2 := by
        have hstep1 : ∀ {x y : V} (q : G.Walk x y), x ∈ K2 → c ∈ q.support →
            ∃ q' : G.Walk x c, ∀ z ∈ q'.support, z ∈ K2 := by
          intro x y q
          induction q with
          | nil => intro hx hc_in; simp at hc_in; subst hc_in; exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ hx⟩
          | @cons q0 q1' q2 hq01 q' ihq =>
            intro hq0 hc_in
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hc_in
            rcases hc_in with rfl | hc'
            · exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ hq0⟩
            · by_cases hq1C : q1' ∈ C1
              · have hq0c : q0 = c := hC1cl q1' hq1C q0 (Finset.mem_sdiff.mp hq0).2 hq01.symm
                subst hq0c; exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ hq0⟩
              · obtain ⟨q'', hq''⟩ := ihq (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq1C⟩) hc'
                exact ⟨SimpleGraph.Walk.cons hq01 q'', fun z hz => by
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                  rcases hz with rfl | hz'; exact hq0; exact hq'' z hz'⟩
        exact hstep1 p a.2 hcp
      obtain ⟨q1', hq1'⟩ := hq1_fin
      obtain ⟨q2', hq2'⟩ : ∃ q2' : G.Walk b.1 c, ∀ z ∈ q2'.support, z ∈ K2 := by
        have hcrev : c ∈ p.reverse.support := by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
        have hstep2 : ∀ {x y : V} (q : G.Walk x y), x ∈ K2 → c ∈ q.support →
            ∃ q' : G.Walk x c, ∀ z ∈ q'.support, z ∈ K2 := by
          intro x y q
          induction q with
          | nil => intro hx hc_in; simp at hc_in; subst hc_in; exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ hx⟩
          | @cons q0 q1' q2 hq01 q' ihq =>
            intro hq0 hc_in
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hc_in
            rcases hc_in with rfl | hc'
            · exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ hq0⟩
            · by_cases hq1C : q1' ∈ C1
              · have hq0c : q0 = c := hC1cl q1' hq1C q0 (Finset.mem_sdiff.mp hq0).2 hq01.symm
                subst hq0c; exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ hq0⟩
              · obtain ⟨q'', hq''⟩ := ihq (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq1C⟩) hc'
                exact ⟨SimpleGraph.Walk.cons hq01 q'', fun z hz => by
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                  rcases hz with rfl | hz'; exact hq0; exact hq'' z hz'⟩
        exact hstep2 p.reverse b.2 hcrev
      exact reach_trans ⟨q1'.induce _ hq1'⟩ (reach_symm ⟨q2'.induce _ hq2'⟩)
    · exact ⟨p.induce _ (has_c_exit p hcp a.2 b.2)⟩

lemma card_le3_isCactus {V : Type*} [Fintype V] (G : SimpleGraph V) (h3 : Fintype.card V ≤ 3) :
    IsCactus G := by
  intro u v huv p q hp hq hp2 hq2
  have hlen3 : ∀ {a b : V} (r : G.Walk a b), r.IsPath → 2 ≤ r.length →
      ∃ z : V, z ≠ a ∧ z ≠ b ∧ r.support = [a, z, b] := by
    intro a b r hr hr2
    have hcard : r.support.length ≤ 3 := by
      have := List.toFinset_card_of_nodup hr.support_nodup
      have hle : r.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    have hls := SimpleGraph.Walk.length_support r
    have hrlen : r.length = 2 := by omega
    cases r with
    | nil => simp at hrlen
    | @cons _ z _ haz r' =>
      cases r' with
      | nil => simp at hrlen
      | @cons _ b' _ hzb' r'' =>
        have hr''0 : r''.Nil := by simp at hrlen; exact hrlen
        have hb' : b' = b := SimpleGraph.Walk.Nil.eq hr''0
        subst hb'
        cases r'' with
        | cons _ _ => cases hr''0
        | nil =>
          have hnd := hr.support_nodup
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
            List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
          exact ⟨z, fun h => hnd.1.1 h.symm, hnd.2.1, by simp⟩
  obtain ⟨z1, hz1u, hz1v, hp_sup⟩ := hlen3 p hp hp2
  obtain ⟨z2, hz2u, hz2v, hq_sup⟩ := hlen3 q hq hq2
  have huv_ne : u ≠ v := fun h => G.loopless.irrefl u (h ▸ huv)
  have hz12 : z1 = z2 := by
    by_contra hne
    have h4 : ({u, v, z1, z2} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hne]
      · simp [hz1v.symm, hz2v.symm]
      · simp [huv_ne, hz1u.symm, hz2u.symm]
    have := Finset.card_le_univ ({u, v, z1, z2} : Finset V)
    omega
  subst hz12
  cases p with
  | nil => simp at hp2
  | @cons _ w1 _ huw1 p' =>
    cases p' with
    | nil => simp at hp2
    | @cons _ v1 _ hw1v1 p'' =>
      cases p'' with
      | cons _ _ => simp at hp_sup
      | nil =>
        cases q with
        | nil => simp at hq2
        | @cons _ w2 _ huw2 q' =>
          cases q' with
          | nil => simp at hq2
          | @cons _ v2 _ hw2v2 q'' =>
            cases q'' with
            | cons _ _ => simp at hq_sup
            | nil =>
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.cons.injEq] at hp_sup hq_sup
              obtain ⟨_, rfl, _⟩ := hp_sup
              obtain ⟨_, rfl, _⟩ := hq_sup
              rfl

lemma cherry_2conn_find {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : Conn G) (h2conn : ∀ v : V, Conn (G.induce {w : V | w ≠ v}))
    (hdeg3 : ∀ v, deg G v ≤ 3) (hhas2 : ∃ v, deg G v ≤ 2) (hnot : ¬ IsCactus G) :
    ∃ (u x z2 : V), G.Adj u x ∧ G.Adj x z2 ∧ ¬ G.Adj u z2 ∧ u ≠ z2 ∧
      deg G u = 2 ∧ deg G x = 3 ∧ 2 ≤ deg G z2 ∧
      Conn (G.induce {v : V | v ≠ u ∧ v ≠ z2}) := by
  have hcard4 : 4 ≤ Fintype.card V := by
    by_contra hlt
    exact hnot (card_le3_isCactus G (by omega))
  have hdeg2 : ∀ v : V, 2 ≤ deg G v := by
    intro v
    by_contra hlt
    by_cases h0 : deg G v = 0
    · obtain ⟨y, hy⟩ : ∃ y : V, y ≠ v := by
        by_contra hall; push Not at hall
        have := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
        omega
      obtain ⟨p⟩ := hconn v y
      cases p with
      | nil => exact absurd rfl hy
      | @cons _ w _ hvw _ =>
        have hpos : 0 < deg G v := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
        omega
    · have h1 : deg G v = 1 := by omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      have hvw : G.Adj v w := (Finset.mem_filter.mp (hw ▸ Finset.mem_singleton_self w)).2
      have huniq : ∀ z, G.Adj v z → z = w := fun z hz => by
        have := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
        rw [hw, Finset.mem_singleton] at this; exact this
      obtain ⟨y, hy⟩ : ∃ y : V, y ≠ v ∧ y ≠ w := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ : Finset V) ⊆ {v, w} := fun z _ => by
          by_cases hzv : z = v; simp [hzv]; simp [hall z hzv]
        have := Finset.card_le_card hsub
        have := Finset.card_le_two (a := v) (b := w)
        simp only [Finset.card_univ] at *; omega
      obtain ⟨p⟩ := h2conn w ⟨v, fun h => G.loopless.irrefl v (h ▸ hvw)⟩ ⟨y, hy.2⟩
      cases p with
      | nil => exact hy.1 rfl
      | @cons _ z _ hvz _ => exact z.2 (huniq z.1 hvz)
  have hex_edge : ∃ u x : V, G.Adj u x ∧ deg G u = 2 ∧ deg G x = 3 := by
    obtain ⟨u0, hu0⟩ := hhas2
    have hnot2 : ¬ ∀ v, deg G v ≤ 2 := fun h => hnot (subcubic_le2_isCactus G h)
    push Not at hnot2
    obtain ⟨v0, hv0⟩ := hnot2
    obtain ⟨p⟩ := hconn u0 v0
    have hwalk : ∀ {a b : V} (q : G.Walk a b), deg G a = 2 → deg G b = 3 →
        ∃ u x : V, G.Adj u x ∧ deg G u = 2 ∧ deg G x = 3 := by
      intro a b q
      induction q with
      | nil => intro ha hb; omega
      | @cons r s t hrs q' ih =>
        intro hr ht
        by_cases hs : deg G s = 3
        · exact ⟨r, s, hrs, hr, hs⟩
        · have hs2 : deg G s = 2 := by have := hdeg2 s; have := hdeg3 s; omega
          exact ih hs2 ht
    exact hwalk p (by have := hdeg2 u0; omega) (by have := hdeg3 v0; omega)
  obtain ⟨u, x, hux, hdu, hdx⟩ := hex_edge
  have hex_w : ∃ w : V, G.Adj u w ∧ w ≠ x := by
    have hfilt : ((Finset.univ.filter (fun z => G.Adj u z)).erase x).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩), ← deg, hdu]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hfilt
    have hm : w ∈ (Finset.univ.filter (fun z => G.Adj u z)).erase x := by rw [hw]; exact Finset.mem_singleton_self _
    obtain ⟨hwx, hwf⟩ := Finset.mem_erase.mp hm
    exact ⟨w, (Finset.mem_filter.mp hwf).2, hwx⟩
  obtain ⟨w, huw, hwx⟩ := hex_w
  have hu_nbrs : ∀ z, G.Adj u z → z = x ∨ z = w := fun z hz => by
    by_contra hnotz; push Not at hnotz
    have hsub : ({x, w, z} : Finset V) ⊆ Finset.univ.filter (fun y => G.Adj u y) := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    have h3 : ({x, w, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hwx.symm, hnotz.1.symm]), Finset.card_pair hnotz.2.symm]
    have := Finset.card_le_card hsub; rw [← deg] at this; omega
  let A0 : Finset V := Finset.univ.filter (fun z => z ≠ x ∧ z ≠ u ∧ z ≠ w)
  have hA0_ne : A0.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : (Finset.univ : Finset V) ⊆ {x, u, w} := fun z _ => by
      by_contra hz
      have : z ∈ A0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp_all⟩
      rw [hemp] at this; exact Finset.notMem_empty z this
    have := Finset.card_le_card hsub
    have := Finset.card_le_three (a := x) (b := u) (c := w)
    simp only [Finset.card_univ] at *; omega
  let Good : Finset V → V → Prop := fun A c =>
    A.Nonempty ∧ A ⊆ A0 ∧ c ≠ x ∧ c ≠ u ∧ c ∉ A ∧
    (∀ a ∈ A, ∀ b, b ≠ x → G.Adj a b → b ∈ A ∨ b = c) ∧
    ∀ a ∈ A, ∀ b ∈ A, ∃ p : G.Walk a b, ∀ z ∈ p.support, z ∈ A
  have hex_good : ∃ m : ℕ, ∃ A : Finset V, ∃ c : V, Good A c ∧ A.card = m := by
    obtain ⟨z0, hz0⟩ := hA0_ne
    let Ainit := A0.filter (fun z => ∃ p : G.Walk z0 z, ∀ y ∈ p.support, y ∈ A0)
    have hz0A : z0 ∈ Ainit := Finset.mem_filter.mpr ⟨hz0, .nil, fun y hy => by simp at hy; exact hy ▸ hz0⟩
    have hwu : w ≠ u := fun h => G.loopless.irrefl u (h ▸ huw)
    refine ⟨Ainit.card, Ainit, w, ⟨⟨z0, hz0A⟩, Finset.filter_subset _ _, hwx, hwu,
      fun hm => (Finset.mem_filter.mp ((Finset.mem_filter.mp hm).1)).2.2.2 rfl, ?_, ?_⟩, rfl⟩
    · intro a ha b hbx hab
      have haA0 := (Finset.mem_filter.mp ha).1
      have ha_prop := (Finset.mem_filter.mp haA0).2
      by_cases hbA0 : b ∈ A0
      · left
        obtain ⟨pa, hpa⟩ := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨hbA0, pa.append (SimpleGraph.Walk.cons hab .nil), fun y hy => by
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hy
          rcases hy with hy | hy
          · exact hpa y hy
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
              List.mem_singleton] at hy
            exact hy ▸ hbA0⟩
      · right
        simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hbA0
        by_cases hbu : b = u
        · subst hbu
          rcases hu_nbrs a hab.symm with rfl | rfl
          · exact absurd rfl ha_prop.1
          · exact absurd rfl ha_prop.2.2
        · exact hbA0 hbx hbu
    · intro a ha b hb
      obtain ⟨pa, hpa⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨pb, hpb⟩ := (Finset.mem_filter.mp hb).2
      refine ⟨pa.reverse.append pb, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
      have hzA0 : z ∈ A0 := by
        rcases hz with hz | hz
        · exact hpa z (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz)
        · exact hpb z (List.mem_of_mem_tail hz)
      have hz_reach : ∃ q : G.Walk z0 z, ∀ y ∈ q.support, y ∈ A0 := by
        rcases hz with hz | hz
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
          exact ⟨pa.takeUntil z hz, fun y hy => hpa y (by
            have hsup := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec pa hz)
            rw [SimpleGraph.Walk.support_append] at hsup
            rw [← hsup]; exact List.mem_append_left _ hy)⟩
        · exact ⟨pb.takeUntil z (List.mem_of_mem_tail hz), fun y hy => hpb y (by
            have hsup := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec pb (List.mem_of_mem_tail hz))
            rw [SimpleGraph.Walk.support_append] at hsup
            rw [← hsup]; exact List.mem_append_left _ hy)⟩
      exact Finset.mem_filter.mpr ⟨hzA0, hz_reach⟩
  obtain ⟨A, c, hGood, hAcard⟩ := Nat.find_spec hex_good
  obtain ⟨hAne, hAA0, hcx, hcu, hcA, hAadj, hAconn⟩ := hGood
  have hex_z2 : ∃ z2 ∈ A, G.Adj x z2 := by
    obtain ⟨a0, ha0⟩ := hAne
    have ha0c : a0 ≠ c := fun h => hcA (h ▸ ha0)
    have huc : u ≠ c := hcu.symm
    obtain ⟨p⟩ := h2conn c ⟨a0, ha0c⟩ ⟨u, huc⟩
    have hstep : ∀ {r t : {v : V | v ≠ c}} (q : (G.induce {v : V | v ≠ c}).Walk r t),
        r.1 ∈ A → t.1 ∉ A → ∃ z2 ∈ A, G.Adj x z2 := by
      intro r t q
      induction q with
      | nil => intro hr ht; exact absurd hr ht
      | @cons q0 q1 q2 hq01 q' ihq =>
        intro hq0 ht
        by_cases hq1A : q1.1 ∈ A
        · exact ihq hq1A ht
        · by_cases hq1x : q1.1 = x
          · exact ⟨q0.1, hq0, hq1x ▸ hq01.symm⟩
          · rcases hAadj q0.1 hq0 q1.1 hq1x hq01 with hmem | hceq
            · exact absurd hmem hq1A
            · exact absurd hceq q1.2
    exact hstep p ha0 (fun huA => (Finset.mem_filter.mp (hAA0 huA)).2.2.1 rfl)
  obtain ⟨z2, hz2A, hxz2⟩ := hex_z2
  have hz2_prop := (Finset.mem_filter.mp (hAA0 hz2A)).2
  have hnadj : ¬ G.Adj u z2 := fun hadj => by
    rcases hu_nbrs z2 hadj with h1 | h2
    · exact hz2_prop.1 h1
    · exact hz2_prop.2.2 h2
  refine ⟨u, x, z2, hux, hxz2, hnadj, hz2_prop.2.1.symm, hdu, hdx, hdeg2 z2, ?_⟩
  let H := G.induce {v : V | v ≠ u ∧ v ≠ z2}
  have hcH : c ≠ u ∧ c ≠ z2 := ⟨hcu, fun h => hcA (h ▸ hz2A)⟩
  have hA_reach_c : ∀ y : V, (hy : y ∈ A) → (hyz : y ≠ z2) →
      Reach H ⟨y, (Finset.mem_filter.mp (hAA0 hy)).2.2.1, hyz⟩ ⟨c, hcH⟩ := by
    intro y hy hyz
    let A' := (A.erase z2).filter (fun z => ∃ p : G.Walk y z, ∀ r ∈ p.support, r ∈ A.erase z2)
    have hyA' : y ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyz, hy⟩, .nil, fun r hr => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hr
      exact hr ▸ Finset.mem_erase.mpr ⟨hyz, hy⟩⟩
    by_cases hadj_c : ∃ a' ∈ A', G.Adj a' c
    · obtain ⟨a', ha', ha'c⟩ := hadj_c
      obtain ⟨ha'er, pa', hpa'⟩ := Finset.mem_filter.mp ha'
      have hpa'_H : ∀ r ∈ pa'.support, r ≠ u ∧ r ≠ z2 := fun r hr => by
        have hrer := hpa' r hr
        have hrA : r ∈ A := Finset.mem_of_mem_erase hrer
        exact ⟨(Finset.mem_filter.mp (hAA0 hrA)).2.2.1, (Finset.mem_erase.mp hrer).1⟩
      have ha'H : a' ≠ u ∧ a' ≠ z2 := hpa'_H a' (by
        have hmem := List.getLast_mem (SimpleGraph.Walk.support_ne_nil pa')
        rw [SimpleGraph.Walk.getLast_support pa'] at hmem; exact hmem)
      exact reach_trans ⟨pa'.induce _ hpa'_H⟩ ⟨SimpleGraph.Walk.cons (show H.Adj ⟨a', ha'H⟩ ⟨c, hcH⟩ from ha'c) .nil⟩
    · push Not at hadj_c
      exfalso
      have hGood' : Good A' z2 := by
        refine ⟨⟨y, hyA'⟩, fun z hz => hAA0 (Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1),
          hz2_prop.1, hz2_prop.2.1, fun hz => (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).1 rfl, ?_, ?_⟩
        · intro a' ha' b hbx ha'b
          have ha'er := (Finset.mem_filter.mp ha').1
          have ha'A : a' ∈ A := Finset.mem_of_mem_erase ha'er
          rcases hAadj a' ha'A b hbx ha'b with hbA | rfl
          · by_cases hbz : b = z2
            · exact Or.inr hbz
            · left
              obtain ⟨pa', hpa'⟩ := (Finset.mem_filter.mp ha').2
              have hber : b ∈ A.erase z2 := Finset.mem_erase.mpr ⟨hbz, hbA⟩
              exact Finset.mem_filter.mpr ⟨hber, pa'.append (SimpleGraph.Walk.cons ha'b .nil), fun r hr => by
                rw [SimpleGraph.Walk.support_append, List.mem_append] at hr
                rcases hr with hr | hr
                · exact hpa' r hr
                · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
                    List.mem_singleton] at hr
                  exact hr ▸ hber⟩
          · exact absurd ha'b (hadj_c a' ha')
        · intro a' ha' b' hb'
          obtain ⟨pa', hpa'⟩ := (Finset.mem_filter.mp ha').2
          obtain ⟨pb', hpb'⟩ := (Finset.mem_filter.mp hb').2
          refine ⟨pa'.reverse.append pb', fun r hr => ?_⟩
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hr
          have hrer : r ∈ A.erase z2 := by
            rcases hr with hr | hr
            · exact hpa' r (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hr)
            · exact hpb' r (List.mem_of_mem_tail hr)
          have hr_reach : ∃ q : G.Walk y r, ∀ s ∈ q.support, s ∈ A.erase z2 := by
            rcases hr with hr | hr
            · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hr
              exact ⟨pa'.takeUntil r hr, fun s hs => hpa' s (by
                have hsup := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec pa' hr)
                rw [SimpleGraph.Walk.support_append] at hsup
                rw [← hsup]; exact List.mem_append_left _ hs)⟩
            · exact ⟨pb'.takeUntil r (List.mem_of_mem_tail hr), fun s hs => hpb' s (by
                have hsup := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec pb' (List.mem_of_mem_tail hr))
                rw [SimpleGraph.Walk.support_append] at hsup
                rw [← hsup]; exact List.mem_append_left _ hs)⟩
          exact Finset.mem_filter.mpr ⟨hrer, hr_reach⟩
      have hlt : A'.card < A.card := by
        have hsub : A' ⊆ A.erase z2 := Finset.filter_subset _ _
        have hlt1 := Finset.card_le_card hsub
        have hlt2 := Finset.card_erase_lt_of_mem hz2A
        omega
      have hmin := Nat.find_min hex_good (by omega : A'.card < Nat.find hex_good)
      exact hmin ⟨A', z2, hGood', rfl⟩
  have hOut_reach_c : ∀ y : V, (hyA : y ∉ A) → (hyx : y ≠ x) → (hyu : y ≠ u) → (hyz : y ≠ z2) →
      Reach H ⟨y, hyu, hyz⟩ ⟨c, hcH⟩ := by
    intro y hyA hyx hyu hyz
    obtain ⟨p0⟩ := h2conn x ⟨y, hyx⟩ ⟨c, hcx⟩
    have hstep : ∀ {r t : {v : V | v ≠ x}} (q : (G.induce {v : V | v ≠ x}).Walk r t),
        r.1 ∉ A → t.1 = c → ∃ q' : G.Walk r.1 c, ∀ z ∈ q'.support, z ≠ x ∧ z ∉ A := by
      intro r t q
      induction q with
      | nil =>
        intro hr ht; subst ht
        exact ⟨.nil, fun z hz => by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          rw [hz]; exact ⟨hcx, hr⟩⟩
      | @cons q0 q1 q2 hq01 q' ihq =>
        intro hq0 hq2
        by_cases hq1A : q1.1 ∈ A
        · have hq0c : q0.1 = c := by
            rcases hAadj q1.1 hq1A q0.1 q0.2 hq01.symm with hmem | hceq
            · exact absurd hmem hq0
            · exact hceq
          subst hq0c
          exact ⟨.nil, fun z hz => by
            rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            rw [hz]; exact ⟨q0.2, hq0⟩⟩
        · obtain ⟨q'', hq''⟩ := ihq hq1A hq2
          exact ⟨SimpleGraph.Walk.cons (show G.Adj q0.1 q1.1 from hq01) q'', fun z hz => by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact ⟨q0.2, hq0⟩
            · exact hq'' z hz'⟩
    obtain ⟨q0, hq0⟩ := hstep p0 hyA rfl
    let q := q0.toPath.1
    have hq_path : q.IsPath := q0.toPath.2
    have hq_sub : ∀ z ∈ q.support, z ∈ q0.support := fun z hz => q0.support_toPath_subset_support hz
    have hq_no_u : u ∉ q.support := by
      intro huq
      have haux : ∀ {a b : V} (r : G.Walk a b), r.IsPath → u ∈ r.support → a ≠ u → b ≠ u →
          ∃ z1 z2, z1 ≠ z2 ∧ G.Adj u z1 ∧ G.Adj u z2 ∧ z1 ∈ r.support ∧ z2 ∈ r.support := by
        intro a b r
        induction r with
        | nil => intro _ hu ha _; simp at hu; exact absurd hu.symm ha
        | @cons r0 r1 r2 hr01 r' ihr =>
          intro hrp hu hra hrb
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact absurd rfl hra
          · cases r' with
            | nil => simp at hu'; exact absurd hu'.symm hrb
            | @cons _ r3 _ hr13 r'' =>
              by_cases hr1u : r1 = u
              · subst hr1u
                refine ⟨r0, r3, ?_, hr01.symm, hr13, SimpleGraph.Walk.start_mem_support _,
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))⟩
                intro heq; subst heq
                have hnd := hrp.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support _))
              · obtain ⟨z1, z2, h12, hz1, hz2, hz1s, hz2s⟩ := ihr (SimpleGraph.Walk.IsPath.of_cons hrp) hu' hr1u hrb
                exact ⟨z1, z2, h12, hz1, hz2, List.mem_cons_of_mem _ hz1s, List.mem_cons_of_mem _ hz2s⟩
      obtain ⟨n1, n2, h12, hn1, hn2, hn1s, hn2s⟩ := haux q hq_path huq hyu hcu
      have hn1_nx : n1 ≠ x := (hq0 n1 (hq_sub n1 hn1s)).1
      have hn2_nx : n2 ≠ x := (hq0 n2 (hq_sub n2 hn2s)).1
      rcases hu_nbrs n1 hn1 with h1 | h1
      · exact hn1_nx h1
      · rcases hu_nbrs n2 hn2 with h2 | h2
        · exact hn2_nx h2
        · exact h12 (h1.trans h2.symm)
    have hq_H : ∀ z ∈ q.support, z ≠ u ∧ z ≠ z2 := fun z hz =>
      ⟨fun h => hq_no_u (h ▸ hz), fun h => (hq0 z (hq_sub z hz)).2 (h ▸ hz2A)⟩
    exact ⟨q.induce _ hq_H⟩
  have hreach_c : ∀ v : {v : V | v ≠ u ∧ v ≠ z2}, Reach H v ⟨c, hcH⟩ := by
    intro v
    by_cases hvA : v.1 ∈ A
    · exact hA_reach_c v.1 hvA v.2.2
    · by_cases hvx : v.1 = x
      · have hfilt : ((Finset.univ.filter (fun z => G.Adj x z)) \ {u, z2}).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsub : Finset.univ.filter (fun z => G.Adj x z) ⊆ {u, z2} := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have hle := Finset.card_le_card hsub
          have hle2 := Finset.card_le_two (a := u) (b := z2)
          rw [← deg] at hle; omega
        obtain ⟨z3, hz3⟩ := hfilt
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hz3
        have hz3H : z3 ≠ u ∧ z3 ≠ z2 := hz3.2
        have hstep : Reach H v ⟨z3, hz3H⟩ :=
          ⟨SimpleGraph.Walk.cons (show H.Adj v ⟨z3, hz3H⟩ from (by change G.Adj v.1 z3; rw [hvx]; exact hz3.1)) .nil⟩
        by_cases hz3A : z3 ∈ A
        · exact reach_trans hstep (hA_reach_c z3 hz3A hz3H.2)
        · have hz3x : z3 ≠ x := fun h => G.loopless.irrefl x (h ▸ hz3.1)
          exact reach_trans hstep (hOut_reach_c z3 hz3A hz3x hz3H.1 hz3H.2)
      · exact hOut_reach_c v.1 hvA hvx v.2.1 v.2.2
  intro a b
  exact reach_trans (hreach_c a) (reach_symm (hreach_c b))

lemma noncactus_list_colorable : ∀ (m : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin 3)),
    Fintype.card V = m → Conn G → (∀ v, deg G v ≤ 3) → (∃ v, deg G v ≤ 2) →
    ¬ IsCactus G → (∀ v, deg G v ≤ (L v).card) → ∃ c : V → Fin 3, ListColor G L c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ G _ L hcard hconn hdeg3 hhas2 hnot hL
    by_cases hslack : ∃ r : V, deg G r < (L r).card
    · obtain ⟨r, hr⟩ := hslack
      exact bfs_greedy_color G L r hconn hL hr
    · push Not at hslack
      have hdeq : ∀ v, deg G v = (L v).card := fun v => le_antisymm (hL v) (hslack v)
      by_cases hcut : ∃ c : V, ¬ Conn (G.induce {v : V | v ≠ c})
      · obtain ⟨c, hnotc⟩ := hcut
        obtain ⟨C1, w0, hC1ne, hcnot, hw0C, hcw0, hbr, hC1conn, hK2conn⟩ :=
          cut_vertex_split G hconn c (hdeg3 c) hnotc
        let K2 : Finset V := Finset.univ \ C1
        have hcK2 : c ∈ K2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnot⟩
        have hC1_lt : Fintype.card C1 < m := by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C1, fun h => by
            have : c ∈ Finset.univ := Finset.mem_univ c
            rw [← h] at this; exact hcnot this⟩)
          simpa [Fintype.card_coe, hcard] using this
        have hK2_lt : Fintype.card K2 < m := by
          obtain ⟨u0, hu0⟩ := hC1ne
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ K2, fun h => by
            have : u0 ∈ Finset.univ := Finset.mem_univ u0
            rw [← h] at this; exact (Finset.mem_sdiff.mp this).2 hu0⟩)
          simpa [Fintype.card_coe, hcard] using this
        let G1 := G.induce (C1 : Set V)
        let G2 := G.induce (K2 : Set V)
        have hdeg_C1_w0 : deg G1 ⟨w0, hw0C⟩ + 1 = deg G w0 := by
          have heq : Finset.univ.filter (fun z => G.Adj w0 z) =
              insert c ((Finset.univ.filter (fun z : C1 => G1.Adj ⟨w0, hw0C⟩ z)).image Subtype.val) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image, Subtype.exists]
            constructor
            · intro hw0z
              by_cases hz : z ∈ C1
              · right; exact ⟨z, hz, hw0z, rfl⟩
              · left; exact (hbr w0 hw0C z hz hw0z).2
            · rintro (rfl | ⟨a, _, ha, rfl⟩); exact hcw0.symm; exact ha
          have hcnot' : c ∉ (Finset.univ.filter (fun z : C1 => G1.Adj ⟨w0, hw0C⟩ z)).image Subtype.val := by
            intro hm; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm; exact hcnot a.2
          conv_rhs => rw [deg, heq, Finset.card_insert_of_notMem hcnot', Finset.card_image_of_injective _ Subtype.val_injective, ← deg]
        have hdeg_C1_other : ∀ v : C1, v.1 ≠ w0 → deg G1 v = deg G v.1 := fun v hvw => by
          apply Finset.card_bij (fun z _ => z.1)
          · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz
          · intro z1 _ z2 _ h; exact Subtype.ext h
          · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            have hzC : z ∈ C1 := by
              by_contra hzn
              exact hvw (hbr v.1 v.2 z hzn hz).1
            exact ⟨⟨z, hzC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
        have hdeg_K2_c : deg G2 ⟨c, hcK2⟩ + 1 = deg G c := by
          have heq : Finset.univ.filter (fun z => G.Adj c z) =
              insert w0 ((Finset.univ.filter (fun z : K2 => G2.Adj ⟨c, hcK2⟩ z)).image Subtype.val) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image, Subtype.exists]
            constructor
            · intro hcz
              by_cases hz : z ∈ K2
              · right; exact ⟨z, hz, hcz, rfl⟩
              · have hzC : z ∈ C1 := by by_contra hzn; exact hz (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzn⟩)
                left; exact (hbr z hzC c hcnot hcz.symm).1
            · rintro (rfl | ⟨a, _, ha, rfl⟩); exact hcw0; exact ha
          have hw0not : w0 ∉ (Finset.univ.filter (fun z : K2 => G2.Adj ⟨c, hcK2⟩ z)).image Subtype.val := by
            intro hm; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm; exact (Finset.mem_sdiff.mp a.2).2 hw0C
          conv_rhs => rw [deg, heq, Finset.card_insert_of_notMem hw0not, Finset.card_image_of_injective _ Subtype.val_injective, ← deg]
        have hdeg_K2_other : ∀ v : K2, v.1 ≠ c → deg G2 v = deg G v.1 := fun v hvc => by
          apply Finset.card_bij (fun z _ => z.1)
          · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz
          · intro z1 _ z2 _ h; exact Subtype.ext h
          · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            have hzK : z ∈ K2 := by
              apply Finset.mem_sdiff.mpr
              refine ⟨Finset.mem_univ _, fun hzC => ?_⟩
              exact hvc (hbr z hzC v.1 (Finset.mem_sdiff.mp v.2).2 hz.symm).2
            exact ⟨⟨z, hzK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
        have hcombine : ∀ (col1 : C1 → Fin 3) (col2 : K2 → Fin 3),
            ListColor G1 (fun v => L v.1) col1 → ListColor G2 (fun v => L v.1) col2 →
            col1 ⟨w0, hw0C⟩ ≠ col2 ⟨c, hcK2⟩ →
            ∃ col : V → Fin 3, ListColor G L col := by
          intro col1 col2 hc1 hc2 hdiff
          refine ⟨fun v => if hv : v ∈ C1 then col1 ⟨v, hv⟩ else col2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩, ?_, ?_⟩
          · intro v; by_cases hv : v ∈ C1
            · simp only [hv, ↓reduceDIte]; exact hc1.1 ⟨v, hv⟩
            · simp only [hv, ↓reduceDIte]; exact hc2.1 ⟨v, _⟩
          · intro a b hab
            by_cases ha : a ∈ C1 <;> by_cases hb : b ∈ C1
            · simp only [ha, hb, ↓reduceDIte]; exact hc1.2 ⟨a, ha⟩ ⟨b, hb⟩ hab
            · obtain ⟨rfl, rfl⟩ := hbr a ha b hb hab
              simp only [hw0C, hcnot, ↓reduceDIte]; exact hdiff
            · obtain ⟨rfl, rfl⟩ := hbr b hb a ha hab.symm
              simp only [hw0C, hcnot, ↓reduceDIte]; exact hdiff.symm
            · simp only [ha, hb, ↓reduceDIte]
              exact hc2.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩
                ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩ hab
        by_cases hcac1 : IsCactus G1
        · have hnot2 : ¬ IsCactus G2 := bridge_split_not_cactus hcnot hw0C hbr hcac1 hnot
          have hC1_has : ∃ col1 : C1 → Fin 3, ListColor G1 (fun v => L v.1) col1 := by
            apply bfs_greedy_color G1 (fun v => L v.1) ⟨w0, hw0C⟩ hC1conn
            · intro v
              by_cases hvw : v.1 = w0
              · have hveq : v = ⟨w0, hw0C⟩ := Subtype.ext hvw
                subst hveq; have := hdeq w0; change deg G1 ⟨w0, hw0C⟩ ≤ (L w0).card; omega
              · rw [hdeg_C1_other v hvw]; exact hL v.1
            · have := hdeq w0; change deg G1 ⟨w0, hw0C⟩ < (L w0).card; omega
          let bad : Finset (Fin 3) := (L c).filter (fun a =>
            ¬ ∃ col1 : C1 → Fin 3, ListColor G1 (fun v => L v.1) col1 ∧ col1 ⟨w0, hw0C⟩ ≠ a)
          have hbad1 : bad.card ≤ 1 := by
            obtain ⟨col1, hcol1⟩ := hC1_has
            have hsub : bad ⊆ {col1 ⟨w0, hw0C⟩} := by
              intro a ha
              rw [Finset.mem_filter] at ha
              rw [Finset.mem_singleton]
              by_contra hne
              exact ha.2 ⟨col1, hcol1, Ne.symm hne⟩
            exact le_trans (Finset.card_le_card hsub) (le_of_eq (Finset.card_singleton _))
          let L2 : K2 → Finset (Fin 3) := fun v => if v.1 = c then (L c) \ bad else L v.1
          have hL2_deg : ∀ v : K2, deg G2 v ≤ (L2 v).card := by
            intro v
            by_cases hvc : v.1 = c
            · have hveq : v = ⟨c, hcK2⟩ := Subtype.ext hvc
              subst hveq
              simp only [L2, ↓reduceIte]
              have hsub2 : L c ⊆ ((L c) \ bad) ∪ bad := fun x hx => by
                by_cases xb : x ∈ bad <;> simp [hx, xb]
              have hle1 : (L c).card ≤ ((L c) \ bad).card + bad.card :=
                le_trans (Finset.card_le_card hsub2) (Finset.card_union_le _ _)
              have := hdeq c
              omega
            · simp only [L2, hvc, ↓reduceIte]; rw [hdeg_K2_other v hvc]; exact hL v.1
          obtain ⟨col2, hcol2⟩ := ih (Fintype.card K2) hK2_lt K2 G2 L2 rfl hK2conn
            (fun v => by
              by_cases hvc : v.1 = c
              · have hveq : v = ⟨c, hcK2⟩ := Subtype.ext hvc; subst hveq; have := hdeg3 c; omega
              · rw [hdeg_K2_other v hvc]; exact hdeg3 v.1)
            ⟨⟨c, hcK2⟩, by have := hdeg3 c; omega⟩ hnot2 hL2_deg
          have hc2_mem : col2 ⟨c, hcK2⟩ ∈ L c \ bad := by
            have h := hcol2.1 ⟨c, hcK2⟩
            simpa [L2] using h
          have hc2_not_bad : col2 ⟨c, hcK2⟩ ∉ bad := (Finset.mem_sdiff.mp hc2_mem).2
          have hc2_in_Lc : col2 ⟨c, hcK2⟩ ∈ L c := (Finset.mem_sdiff.mp hc2_mem).1
          simp only [bad, Finset.mem_filter, hc2_in_Lc, true_and, not_not] at hc2_not_bad
          obtain ⟨col1, hcol1, hdiff⟩ := hc2_not_bad
          have hcol2' : ListColor G2 (fun v => L v.1) col2 := ⟨fun v => by
            have h := hcol2.1 v
            dsimp only [L2] at h
            split_ifs at h with hvc
            · exact (Finset.mem_sdiff.mp (hvc ▸ h)).1
            · exact h, hcol2.2⟩
          exact hcombine col1 col2 hcol1 hcol2' hdiff
        · obtain ⟨col2, hcol2⟩ := bfs_greedy_color G2 (fun v => L v.1) ⟨c, hcK2⟩ hK2conn
            (fun v => by
              by_cases hvc : v.1 = c
              · have hveq : v = ⟨c, hcK2⟩ := Subtype.ext hvc; subst hveq; have := hdeq c
                change deg G2 ⟨c, hcK2⟩ ≤ (L c).card; omega
              · rw [hdeg_K2_other v hvc]; exact hL v.1)
            (by have := hdeq c; change deg G2 ⟨c, hcK2⟩ < (L c).card; omega)
          let L1 : C1 → Finset (Fin 3) := fun v => if v.1 = w0 then (L w0).erase (col2 ⟨c, hcK2⟩) else L v.1
          have hL1_deg : ∀ v : C1, deg G1 v ≤ (L1 v).card := fun v => by
            by_cases hvw : v.1 = w0
            · have hveq : v = ⟨w0, hw0C⟩ := Subtype.ext hvw; subst hveq
              simp only [L1, ↓reduceIte]
              have hle1 : (L w0).card - 1 ≤ ((L w0).erase (col2 ⟨c, hcK2⟩)).card := Finset.pred_card_le_card_erase
              have := hdeq w0; omega
            · simp only [L1, hvw, ↓reduceIte]; rw [hdeg_C1_other v hvw]; exact hL v.1
          obtain ⟨col1, hcol1⟩ := ih (Fintype.card C1) hC1_lt C1 G1 L1 rfl hC1conn
            (fun v => by
              by_cases hvw : v.1 = w0
              · have hveq : v = ⟨w0, hw0C⟩ := Subtype.ext hvw; subst hveq; have := hdeg3 w0; omega
              · rw [hdeg_C1_other v hvw]; exact hdeg3 v.1)
            ⟨⟨w0, hw0C⟩, by have := hdeg3 w0; omega⟩ hcac1 hL1_deg
          have hdiff : col1 ⟨w0, hw0C⟩ ≠ col2 ⟨c, hcK2⟩ := by
            have h := hcol1.1 ⟨w0, hw0C⟩
            simp only [L1, ↓reduceIte, Finset.mem_erase] at h
            exact h.1
          have hcol1' : ListColor G1 (fun v => L v.1) col1 := ⟨fun v => by
            have h := hcol1.1 v
            dsimp only [L1] at h
            split_ifs at h with hvw
            · exact Finset.mem_of_mem_erase (hvw ▸ h)
            · exact h, hcol1.2⟩
          exact hcombine col1 col2 hcol1' hcol2 hdiff
      · push Not at hcut
        obtain ⟨u, x, z2, hux, hxz2, hnadj, huz2, hdu, hdx, hdz2, hHconn⟩ :=
          cherry_2conn_find G hconn hcut hdeg3 hhas2 hnot
        have hex_col : ∃ col : Fin 3, col ∈ L u ∧ col ∈ L z2 := by
          by_contra hemp; push Not at hemp
          have hdisj : Disjoint (L u) (L z2) := Finset.disjoint_left.mpr hemp
          have hsum := Finset.card_union_of_disjoint hdisj
          have hle3 : (L u ∪ L z2).card ≤ 3 := by
            simpa using Finset.card_le_univ (L u ∪ L z2)
          have h1 := hdeq u
          have h2 := hdeq z2
          omega
        obtain ⟨col, hcol_u, hcol_z2⟩ := hex_col
        let HV := {v : V | v ≠ u ∧ v ≠ z2}
        let H := G.induce HV
        let LH : HV → Finset (Fin 3) := fun v =>
          if G.Adj v.1 u ∨ G.Adj v.1 z2 then (L v.1).erase col else L v.1
        have hux_ne : u ≠ x := fun h => G.loopless.irrefl u (h ▸ hux)
        have hxz2_ne : z2 ≠ x := fun h => G.loopless.irrefl x (h ▸ hxz2)
        have hxH : x ≠ u ∧ x ≠ z2 := ⟨hux_ne.symm, hxz2_ne.symm⟩
        have hdeg_H : ∀ v : HV, deg H v + (if G.Adj v.1 u then 1 else 0) + (if G.Adj v.1 z2 then 1 else 0) = deg G v.1 := by
          intro v
          have h1 : (Finset.univ.filter (fun w => G.Adj v.1 w)).card =
              (Finset.univ.filter (fun w : HV => H.Adj v w)).card +
              (Finset.univ.filter (fun w => (w = u ∨ w = z2) ∧ G.Adj v.1 w)).card := by
            rw [← Finset.card_image_of_injective _ Subtype.val_injective, ← Finset.card_union_of_disjoint]
            · congr 1; ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_image, Subtype.exists]
              constructor
              · intro hw
                by_cases hwu : w = u
                · right; exact ⟨Or.inl hwu, hw⟩
                · by_cases hwz : w = z2
                  · right; exact ⟨Or.inr hwz, hw⟩
                  · left; exact ⟨w, ⟨hwu, hwz⟩, hw, rfl⟩
              · rintro (⟨a, _, ha, rfl⟩ | ⟨_, hw⟩); exact ha; exact hw
            · rw [Finset.disjoint_left]
              intro w hw1 hw2
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw1
              rcases (Finset.mem_filter.mp hw2).2.1 with h | h
              · exact a.2.1 h
              · exact a.2.2 h
          have h2 : (Finset.univ.filter (fun w => (w = u ∨ w = z2) ∧ G.Adj v.1 w)).card =
              (if G.Adj v.1 u then 1 else 0) + (if G.Adj v.1 z2 then 1 else 0) := by
            by_cases hvu : G.Adj v.1 u <;> by_cases hvz : G.Adj v.1 z2
            · have heq : Finset.univ.filter (fun w => (w = u ∨ w = z2) ∧ G.Adj v.1 w) = {u, z2} := by
                ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton]
                exact ⟨fun ⟨h, _⟩ => h, by rintro (rfl | rfl); exact ⟨Or.inl rfl, hvu⟩; exact ⟨Or.inr rfl, hvz⟩⟩
              rw [heq, Finset.card_pair huz2]; simp [hvu, hvz]
            · have heq : Finset.univ.filter (fun w => (w = u ∨ w = z2) ∧ G.Adj v.1 w) = {u} := by
                ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                exact ⟨by rintro ⟨rfl | rfl, hw⟩; rfl; exact absurd hw hvz, by rintro rfl; exact ⟨Or.inl rfl, hvu⟩⟩
              rw [heq, Finset.card_singleton]; simp [hvu, hvz]
            · have heq : Finset.univ.filter (fun w => (w = u ∨ w = z2) ∧ G.Adj v.1 w) = {z2} := by
                ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                exact ⟨by rintro ⟨rfl | rfl, hw⟩; exact absurd hw hvu; rfl, by rintro rfl; exact ⟨Or.inr rfl, hvz⟩⟩
              rw [heq, Finset.card_singleton]; simp [hvu, hvz]
            · have heq : Finset.univ.filter (fun w => (w = u ∨ w = z2) ∧ G.Adj v.1 w) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                rintro w _ ⟨rfl | rfl, hw⟩
                · exact hvu hw
                · exact hvz hw
              rw [heq, Finset.card_empty]; simp [hvu, hvz]
          rw [← deg, ← deg] at h1
          omega
        have hLH_deg : ∀ v : HV, deg H v ≤ (LH v).card := fun v => by
          have hd := hdeg_H v
          have hl := hdeq v.1
          dsimp only [LH]
          by_cases h1 : G.Adj v.1 u <;> by_cases h2 : G.Adj v.1 z2 <;> simp [h1, h2] at hd ⊢
          · have : (L v.1).card - 1 ≤ ((L v.1).erase col).card := Finset.pred_card_le_card_erase; omega
          · have : (L v.1).card - 1 ≤ ((L v.1).erase col).card := Finset.pred_card_le_card_erase; omega
          · have : (L v.1).card - 1 ≤ ((L v.1).erase col).card := Finset.pred_card_le_card_erase; omega
          · omega
        have hLH_x : deg H ⟨x, hxH⟩ < (LH ⟨x, hxH⟩).card := by
          have hd := hdeg_H ⟨x, hxH⟩
          have hl := hdeq x
          simp only [LH, hux.symm, hxz2, or_self, ↓reduceIte] at hd ⊢
          have h1 : (L x).card - 1 ≤ ((L x).erase col).card := Finset.pred_card_le_card_erase
          omega
        obtain ⟨colH, hcolH⟩ := bfs_greedy_color H LH ⟨x, hxH⟩ hHconn hLH_deg hLH_x
        refine ⟨fun v => if hv : v ≠ u ∧ v ≠ z2 then colH ⟨v, hv⟩ else col, ?_, ?_⟩
        · intro v; by_cases hv : v ≠ u ∧ v ≠ z2
          · dsimp only; rw [dite_eq_left hv]
            have h := hcolH.1 ⟨v, hv⟩
            dsimp only [LH] at h
            split_ifs at h
            · exact Finset.mem_of_mem_erase h
            · exact h
          · dsimp only; rw [dite_eq_right hv]
            by_cases hvu : v = u
            · subst hvu; exact hcol_u
            · have hvz : v = z2 := by by_contra h; exact hv ⟨hvu, h⟩
              subst hvz; exact hcol_z2
        · intro a b hab
          by_cases ha : a ≠ u ∧ a ≠ z2 <;> by_cases hb : b ≠ u ∧ b ≠ z2
          · dsimp only; rw [dite_eq_left ha, dite_eq_left hb]; exact hcolH.2 ⟨a, ha⟩ ⟨b, hb⟩ hab
          · dsimp only; rw [dite_eq_left ha, dite_eq_right hb]
            have hmem := hcolH.1 ⟨a, ha⟩
            have hadj : G.Adj a u ∨ G.Adj a z2 := by
              by_cases hbu : b = u
              · left; exact hbu ▸ hab
              · right; have hbz : b = z2 := by by_contra h; exact hb ⟨hbu, h⟩
                exact hbz ▸ hab
            dsimp only [LH] at hmem; rw [ite_eq_left hadj, Finset.mem_erase] at hmem
            exact hmem.1
          · dsimp only; rw [dite_eq_right ha, dite_eq_left hb]
            have hmem := hcolH.1 ⟨b, hb⟩
            have hadj : G.Adj b u ∨ G.Adj b z2 := by
              by_cases hau : a = u
              · left; exact hau ▸ hab.symm
              · right; have haz : a = z2 := by by_contra h; exact ha ⟨hau, h⟩
                exact haz ▸ hab.symm
            dsimp only [LH] at hmem; rw [ite_eq_left hadj, Finset.mem_erase] at hmem
            exact hmem.1.symm
          · exfalso
            by_cases hau : a = u <;> by_cases hbu : b = u
            · rw [hau, hbu] at hab; exact G.loopless.irrefl u hab
            · have hbz : b = z2 := by by_contra h; exact hb ⟨hbu, h⟩
              rw [hau, hbz] at hab; exact hnadj hab
            · have haz : a = z2 := by by_contra h; exact ha ⟨hau, h⟩
              rw [haz, hbu] at hab; exact hnadj hab.symm
            · have haz : a = z2 := by by_contra h; exact ha ⟨hau, h⟩
              have hbz : b = z2 := by by_contra h; exact hb ⟨hbu, h⟩
              rw [haz, hbz] at hab; exact G.loopless.irrefl z2 hab

lemma spanning_tree_of_graph : ∀ (E : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.edgeFinset.card ≤ E → Conn G →
    ∃ T : SimpleGraph V, T ≤ G ∧ Conn T ∧ IsAcyc T := by
  intro E
  induction E with
  | zero =>
    intro V _ G _ hE hconn
    refine ⟨G, le_rfl, hconn, fun v c hc => ?_⟩
    have h3 := cycle_three_le_length c hc
    cases c with
    | nil => simp at h3
    | @cons _ w _ hvw _ =>
      have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr hvw⟩
      omega
  | succ E' ih =>
    intro V _ G _ hE hconn
    by_cases hacyc : IsAcyc G
    · exact ⟨G, le_rfl, hconn, hacyc⟩
    · unfold IsAcyc at hacyc
      push Not at hacyc
      obtain ⟨v0, c, hc⟩ := hacyc
      cases hc0 : c with
      | nil => exact absurd hc0 hc.ne_nil
      | @cons _ w0 _ hvw0 c1 =>
        let H := G.deleteEdges ({s(v0, w0)} : Set (Sym2 V))
        have hHle : H ≤ G := SimpleGraph.deleteEdges_le _
        have hHconn : Conn H := delete_first_edge_of_cycle_conn hvw0 c1 (hc0 ▸ hc) hconn
        have hHcard : H.edgeFinset.card ≤ E' := by
          have hsub : H.edgeFinset ⊂ G.edgeFinset := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hHle (SimpleGraph.mem_edgeFinset.mp he)), ?_⟩
            intro heq
            have h1 : s(v0, w0) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvw0
            rw [← heq, SimpleGraph.mem_edgeFinset] at h1
            exact (SimpleGraph.deleteEdges_adj.mp h1).2 (Set.mem_singleton _)
          have := Finset.card_lt_card hsub
          omega
        obtain ⟨T, hTle, hTconn, hTacyc⟩ := ih V H hHcard hHconn
        exact ⟨T, le_trans hTle hHle, hTconn, hTacyc⟩

noncomputable def edgeA {V : Type*} (e : Sym2 V) : V := (Quot.out e).1
noncomputable def edgeB {V : Type*} (e : Sym2 V) : V := (Quot.out e).2

lemma edge_mk_AB {V : Type*} (e : Sym2 V) : s(edgeA e, edgeB e) = e := by
  change Quot.mk _ (Quot.out e) = e
  exact Quot.out_eq e

noncomputable def fundPath {V : Type*} {T : SimpleGraph V} (hT : Conn T) (e : Sym2 V) :
    T.Walk (edgeA e) (edgeB e) :=
  (hT (edgeA e) (edgeB e)).some.toPath.1

lemma fundPath_isPath {V : Type*} {T : SimpleGraph V} (hT : Conn T) (e : Sym2 V) :
    (fundPath hT e).IsPath :=
  (hT (edgeA e) (edgeB e)).some.toPath.2

lemma walk_len0_eq {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (h : p.length = 0) : u = v := by
  cases p with
  | nil => rfl
  | cons _ _ => simp at h

lemma walk_len1_adj {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (h : p.length = 1) : G.Adj u v := by
  cases p with
  | nil => simp at h
  | cons hadj p' =>
    simp at h
    cases h
    exact hadj

lemma fundPath_len_ge2 {V : Type*} [Fintype V] {K T : SimpleGraph V} [DecidableRel K.Adj] [DecidableRel T.Adj]
    (hT : Conn T) {e : Sym2 V} (heK : e ∈ K.edgeFinset) (heT : e ∉ T.edgeFinset) :
    2 ≤ (fundPath hT e).length := by
  have hadjK : K.Adj (edgeA e) (edgeB e) := by
    rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, edge_mk_AB]; exact heK
  have hne : edgeA e ≠ edgeB e := fun h => K.loopless.irrefl _ (h ▸ hadjK)
  have hnadjT : ¬ T.Adj (edgeA e) (edgeB e) := fun h => heT (by
    rw [SimpleGraph.mem_edgeFinset]
    nth_rw 1 [← edge_mk_AB e]
    exact h)
  by_contra hlt
  have h1 : (fundPath hT e).length = 1 := by
    by_contra hne1
    have h0 : (fundPath hT e).length = 0 := by omega
    exact hne (walk_len0_eq (fundPath hT e) h0)
  exact hnadjT (walk_len1_adj (fundPath hT e) h1)

lemma fund_paths_disjoint {V : Type*} [Fintype V] {K T : SimpleGraph V}
    [DecidableRel K.Adj] [DecidableRel T.Adj]
    (hTle : T ≤ K) (hTconn : Conn T) (hcac : IsCactus K) (hdeg3 : ∀ v, deg K v ≤ 3)
    {e1 e2 : Sym2 V} (h1K : e1 ∈ K.edgeFinset) (h1T : e1 ∉ T.edgeFinset)
    (h2K : e2 ∈ K.edgeFinset) (h2T : e2 ∉ T.edgeFinset) (hne : e1 ≠ e2) :
    ∀ z : V, z ∈ (fundPath hTconn e1).support → z ∈ (fundPath hTconn e2).support → False := by
  intro z hz1 hz2
  have hK1 : K.Adj (edgeB e1) (edgeA e1) := by
    rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, Sym2.eq_swap, edge_mk_AB]; exact h1K
  have hK2 : K.Adj (edgeB e2) (edgeA e2) := by
    rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, Sym2.eq_swap, edge_mk_AB]; exact h2K
  let c1 : K.Walk (edgeB e1) (edgeB e1) :=
    SimpleGraph.Walk.cons hK1 ((fundPath hTconn e1).mapLe hTle)
  let c2 : K.Walk (edgeB e2) (edgeB e2) :=
    SimpleGraph.Walk.cons hK2 ((fundPath hTconn e2).mapLe hTle)
  have hc1 : c1.IsCycle := path_to_cycle ((fundPath hTconn e1).mapLe hTle)
    ((fundPath_isPath hTconn e1).mapLe hTle)
    (by simpa using fundPath_len_ge2 hTconn h1K h1T) hK1
  have hc2 : c2.IsCycle := path_to_cycle ((fundPath hTconn e2).mapLe hTle)
    ((fundPath_isPath hTconn e2).mapLe hTle)
    (by simpa using fundPath_len_ge2 hTconn h2K h2T) hK2
  have hz_c1 : z ∈ c1.support := by
    simp only [c1, SimpleGraph.Walk.support_cons, List.mem_cons]
    right; simpa using hz1
  have hz_c2 : z ∈ c2.support := by
    simp only [c2, SimpleGraph.Walk.support_cons, List.mem_cons]
    right; simpa using hz2
  have cyc_nbrs : ∀ {v0 : V} (c : K.Walk v0 v0), c.IsCycle → z ∈ c.support →
      ∃ w1 w2 : V, w1 ≠ w2 ∧ K.Adj z w1 ∧ K.Adj z w2 ∧
        s(z, w1) ∈ c.edges ∧ s(z, w2) ∈ c.edges := by
    intro v0 c hc hz
    let cr := c.rotate z hz
    have hcr : cr.IsCycle := hc.rotate hz
    have h3 := cycle_three_le_length cr hcr
    cases hcr0 : cr with
    | nil => rw [hcr0] at h3; simp at h3
    | @cons _ w1 _ hzw1 cr1 =>
      have hcr1_pos : 2 ≤ cr1.length := by rw [hcr0] at h3; simp at h3; omega
      cases hcr1_rev : cr1.reverse with
      | nil =>
        have : cr1.length = 0 := by have := congrArg SimpleGraph.Walk.length hcr1_rev; simpa using this
        omega
      | @cons _ w2 _ hzw2 cr2 =>
        have hw12 : w1 ≠ w2 := by
          intro heq; subst heq
          have hnd := hcr.edges_nodup
          rw [hcr0, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          apply hnd.1
          have hmem_rev : s(z, w1) ∈ cr1.reverse.edges := by
            rw [hcr1_rev, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self
          rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem_rev
        have hrot_e : ∀ e, e ∈ cr.edges ↔ e ∈ c.edges := fun e => (c.rotate_edges z hz).mem_iff
        refine ⟨w1, w2, hw12, hzw1, hzw2, (hrot_e _).mp (by rw [hcr0]; exact List.mem_cons_self),
          (hrot_e _).mp (by
            rw [hcr0, SimpleGraph.Walk.edges_cons]
            right
            have hmem_rev : s(z, w2) ∈ cr1.reverse.edges := by
              rw [hcr1_rev, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self
            rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem_rev)⟩
  obtain ⟨u1, v1, huv1, hzu1, hzv1, hue1, hve1⟩ := cyc_nbrs c1 hc1 hz_c1
  obtain ⟨u2, v2, huv2, hzu2, hzv2, hue2, hve2⟩ := cyc_nbrs c2 hc2 hz_c2
  have hcommon : ∃ w : V, K.Adj z w ∧ s(z, w) ∈ c1.edges ∧ s(z, w) ∈ c2.edges := by
    by_cases hu12 : u1 = u2
    · exact ⟨u1, hzu1, hue1, hu12 ▸ hue2⟩
    · by_cases hu1v2 : u1 = v2
      · exact ⟨u1, hzu1, hue1, hu1v2 ▸ hve2⟩
      · by_cases hv1u2 : v1 = u2
        · exact ⟨v1, hzv1, hve1, hv1u2 ▸ hue2⟩
        · by_cases hv1v2 : v1 = v2
          · exact ⟨v1, hzv1, hve1, hv1v2 ▸ hve2⟩
          · exfalso
            have hsub : ({u1, v1, u2, v2} : Finset V) ⊆ Finset.univ.filter (fun w => K.Adj z w) := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
            have h4 : ({u1, v1, u2, v2} : Finset V).card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair huv2]
              · simp [hv1u2, hv1v2]
              · simp [huv1, hu12, hu1v2]
            have := Finset.card_le_card hsub
            rw [← deg] at this
            have := hdeg3 z
            omega
  obtain ⟨w, hzw, hwc1, hwc2⟩ := hcommon
  have cyc_edge_path : ∀ {v0 : V} (c : K.Walk v0 v0), c.IsCycle → s(z, w) ∈ c.edges →
      ∃ p : K.Walk z w, p.IsPath ∧ 2 ≤ p.length ∧ (∀ e ∈ p.edges, e ∈ c.edges) ∧
        (∀ e ∈ c.edges, e = s(z, w) ∨ e ∈ p.edges) := by
    intro v0 c hc hmem
    have hz_in : z ∈ c.support := SimpleGraph.Walk.mem_support_of_mem_edges hmem (by simp)
    let cr := c.rotate z hz_in
    have hcr : cr.IsCycle := hc.rotate hz_in
    have hcr_e : s(z, w) ∈ cr.edges := (c.rotate_edges z hz_in).mem_iff.mpr hmem
    have h3 := cycle_three_le_length cr hcr
    cases hcr0 : cr with
    | nil => rw [hcr0] at h3; simp at h3
    | @cons _ a _ hza cr1 =>
      have hrot_e : ∀ e, e ∈ cr.edges ↔ e ∈ c.edges := fun e => (c.rotate_edges z hz_in).mem_iff
      by_cases haw : a = w
      · subst haw
        have hcr1_path : cr1.IsPath := by
          apply SimpleGraph.Walk.IsPath.mk'
          have := hcr.support_nodup
          rw [hcr0, SimpleGraph.Walk.support_cons, List.tail_cons] at this
          exact this
        refine ⟨cr1.reverse, hcr1_path.reverse, ?_, fun e he => ?_, fun e he => ?_⟩
        · rw [SimpleGraph.Walk.length_reverse]; rw [hcr0] at h3; simp at h3; omega
        · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
          exact (hrot_e e).mp (by rw [hcr0]; exact List.mem_cons_of_mem _ he)
        · have he' := (hrot_e e).mpr he
          rw [hcr0, SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
          rcases he' with rfl | he1
          · exact Or.inl rfl
          · right; rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
      · have hmem_cr1 : s(z, w) ∈ cr1.edges := by
          rw [hcr0, SimpleGraph.Walk.edges_cons, List.mem_cons] at hcr_e
          rcases hcr_e with heq | hm
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, hwa⟩ | ⟨_, hwz⟩
            · exact absurd hwa.symm haw
            · exact absurd hwz (fun h => K.loopless.irrefl z (h ▸ hzw))
          · exact hm
        have hlast_e : cr1.edges.getLast (by intro h; rw [h] at hmem_cr1; simp at hmem_cr1) = s(z, w) := by
          have hnd : cr1.support.Nodup := by
            have := hcr.support_nodup; rw [hcr0, SimpleGraph.Walk.support_cons, List.tail_cons] at this; exact this
          have haux : ∀ {x y : V} (q : K.Walk x y), q.support.Nodup →
              ∀ e ∈ q.edges, y ∈ e → ∀ (hne : q.edges ≠ []), e = q.edges.getLast hne := by
            intro x y q
            induction q with
            | nil => intro _ _ he; simp at he
            | @cons r s t hrs q' ihq =>
              intro hndq e he hte hne
              cases q' with
              | nil => simp at he; simp [he]
              | @cons _ t2 _ hst2 q'' =>
                simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
                rcases he with rfl | he'
                · exfalso
                  simp only [Sym2.mem_iff] at hte
                  have ht_in : t ∈ (SimpleGraph.Walk.cons hst2 q'').support := by
                    have hgl := SimpleGraph.Walk.getLast_support (SimpleGraph.Walk.cons hst2 q'')
                    have hm := List.getLast_mem (SimpleGraph.Walk.support_ne_nil (SimpleGraph.Walk.cons hst2 q''))
                    rw [hgl] at hm; exact hm
                  rcases hte with rfl | rfl
                  · rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hndq; exact hndq.1 ht_in
                  · rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hndq
                    have hnd2 := hndq.2
                    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
                    have ht_in2 : t ∈ q''.support := by
                      have hgl := SimpleGraph.Walk.getLast_support q''
                      have hm := List.getLast_mem (SimpleGraph.Walk.support_ne_nil q'')
                      rw [hgl] at hm; exact hm
                    exact hnd2.1 ht_in2
                · have hne' : (SimpleGraph.Walk.cons hst2 q'').edges ≠ [] := by simp
                  have hgl : (SimpleGraph.Walk.cons hrs (SimpleGraph.Walk.cons hst2 q'')).edges.getLast hne =
                      (SimpleGraph.Walk.cons hst2 q'').edges.getLast hne' := by
                    simpa only [SimpleGraph.Walk.edges_cons] using List.getLast_cons hne'
                  rw [hgl]; exact ihq (List.nodup_cons.mp hndq).2 e (by simpa using he') hte hne'
          exact (haux cr1 hnd s(z, w) hmem_cr1 (by simp) _).symm
        have hcr1_rev_edges : cr1.reverse.edges = s(z, w) :: cr1.edges.dropLast.reverse := by
          rw [SimpleGraph.Walk.edges_reverse]
          have hne_e : cr1.edges ≠ [] := fun h => by rw [h] at hmem_cr1; simp at hmem_cr1
          have hsplit := List.dropLast_append_getLast hne_e
          conv_lhs => rw [← hsplit, hlast_e]
          simp [List.reverse_append]
        cases hrev : cr1.reverse with
        | nil =>
          have : cr1.edges = [] := by
            have := congrArg SimpleGraph.Walk.edges hrev
            rw [hcr1_rev_edges] at this; simp at this
          rw [this] at hmem_cr1; simp at hmem_cr1
        | @cons _ b _ hzb q =>
          have hbw : b = w := by
            have h1 := congrArg SimpleGraph.Walk.edges hrev
            rw [hcr1_rev_edges, SimpleGraph.Walk.edges_cons, List.cons.injEq] at h1
            have heq := h1.1
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨h2, _⟩
            · rfl
            · exact absurd h2 (fun h => K.loopless.irrefl z (h ▸ hzb))
          subst hbw
          have hnd_rev : cr1.reverse.support.Nodup := by
            rw [SimpleGraph.Walk.support_reverse, List.nodup_reverse]
            have := hcr.support_nodup; rw [hcr0, SimpleGraph.Walk.support_cons, List.tail_cons] at this; exact this
          rw [hrev, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_rev
          have hp_path : (SimpleGraph.Walk.cons hza q.reverse).IsPath := by
            apply SimpleGraph.Walk.IsPath.mk'
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons, SimpleGraph.Walk.support_reverse,
              List.mem_reverse, List.nodup_reverse]
            exact hnd_rev
          refine ⟨SimpleGraph.Walk.cons hza q.reverse, hp_path, ?_, fun e he => ?_, fun e he => ?_⟩
          · have hlen_rev : cr1.reverse.length = cr1.length := SimpleGraph.Walk.length_reverse _
            rw [hrev, SimpleGraph.Walk.length_cons] at hlen_rev
            rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
            rw [hcr0] at h3; simp at h3; omega
          · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
            rcases he with rfl | heq
            · exact (hrot_e _).mp (by rw [hcr0]; exact List.mem_cons_self)
            · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at heq
              have hmem_rev : e ∈ cr1.reverse.edges := by rw [hrev]; exact List.mem_cons_of_mem _ heq
              rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem_rev
              exact (hrot_e e).mp (by rw [hcr0]; exact List.mem_cons_of_mem _ hmem_rev)
          · have he' := (hrot_e e).mpr he
            rw [hcr0, SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
            rcases he' with rfl | he1
            · right; rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self
            · have hne_e : cr1.edges ≠ [] := fun h => by rw [h] at hmem_cr1; simp at hmem_cr1
              have hsplit := List.dropLast_append_getLast hne_e
              rw [← hsplit, hlast_e, List.mem_append, List.mem_singleton] at he1
              rcases he1 with he_dl | rfl
              · right
                rw [SimpleGraph.Walk.edges_cons]
                apply List.mem_cons_of_mem
                have h1 := congrArg SimpleGraph.Walk.edges hrev
                rw [hcr1_rev_edges, SimpleGraph.Walk.edges_cons, List.cons.injEq] at h1
                rw [SimpleGraph.Walk.edges_reverse, ← h1.2, List.reverse_reverse]
                exact he_dl
              · left; rfl
  obtain ⟨p1, hp1, hp1_2, hp1e, hp1all⟩ := cyc_edge_path c1 hc1 hwc1
  obtain ⟨p2, hp2, hp2_2, hp2e, hp2all⟩ := cyc_edge_path c2 hc2 hwc2
  have hp_eq := hcac z w hzw p1 p2 hp1 hp2 hp1_2 hp2_2
  have he1_in_c1 : e1 ∈ c1.edges := by
    simp only [c1, SimpleGraph.Walk.edges_cons, List.mem_cons]
    left; rw [Sym2.eq_swap, edge_mk_AB]
  have he1_in_c2 : e1 ∈ c2.edges := by
    rcases hp1all e1 he1_in_c1 with rfl | he1p1
    · exact hwc2
    · exact hp2e e1 (hp_eq ▸ he1p1)
  simp only [c2, SimpleGraph.Walk.edges_cons, List.mem_cons] at he1_in_c2
  rcases he1_in_c2 with heq | he1_T
  · apply hne
    rw [heq, Sym2.eq_swap, edge_mk_AB]
  · exfalso; apply h1T
    have haux_T : ∀ {a b : V} (p : T.Walk a b), ∀ e ∈ (p.mapLe hTle).edges, e ∈ T.edgeFinset := by
      intro a b p e he
      induction p with
      | nil => simp at he
      | @cons x y z hxy p' ih =>
        change e ∈ (SimpleGraph.Walk.cons (hTle hxy) (p'.mapLe hTle)).edges at he
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · exact SimpleGraph.mem_edgeFinset.mpr hxy
        · exact ih he'
    exact haux_T (fundPath hTconn e2) e1 he1_T

lemma cactus_cross_card_bound {V : Type} [Fintype V] [Nonempty V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (hconn : Conn K) (hcac : IsCactus K) (hdeg3 : ∀ v, deg K v ≤ 3) :
    Fintype.card V + 6 ≤ 3 * Finset.univ.sum (fun v : V => 3 - deg K v) := by
  obtain ⟨T, hTle, hTconn, hTacyc⟩ := spanning_tree_of_graph K.edgeFinset.card V K le_rfl hconn
  let E_cut := K.edgeFinset \ T.edgeFinset
  have hT_sub : T.edgeFinset ⊆ K.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTle he
  have hK_edges : K.edgeFinset.card = T.edgeFinset.card + E_cut.card := by
    have hs := Finset.card_sdiff_add_card_eq_card hT_sub
    dsimp only [E_cut]
    omega
  have hT_edges := tree_edge_card (Fintype.card V - 1) V T (by have := Fintype.card_pos (α := V); omega) hTconn hTacyc
  have hsum_deg := sum_deg_eq_twice_edges K
  have hsum_bal : Finset.univ.sum (fun v : V => deg K v) + Finset.univ.sum (fun v : V => 3 - deg K v) =
      3 * Fintype.card V := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ v : V, deg K v + (3 - deg K v) = 3 := fun v => by have := hdeg3 v; omega
    simp [hpt, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  let f : Sym2 V → Finset V := fun e => (fundPath hTconn e).support.toFinset
  have hdisj : ∀ e1 ∈ E_cut, ∀ e2 ∈ E_cut, e1 ≠ e2 → Disjoint (f e1) (f e2) := by
    intro e1 h1 e2 h2 hne
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_sdiff] at h1 h2
    simp only [f, List.mem_toFinset] at hz1 hz2
    exact fund_paths_disjoint hTle hTconn hcac hdeg3 h1.1 h1.2 h2.1 h2.2 hne z hz1 hz2
  have hcard3 : ∀ e ∈ E_cut, 3 ≤ (f e).card := by
    intro e he
    rw [Finset.mem_sdiff] at he
    have hp := fundPath_isPath hTconn e
    have hlen := fundPath_len_ge2 hTconn he.1 he.2
    simp only [f]
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
    omega
  have hbu : 3 * E_cut.card ≤ (E_cut.biUnion f).card := by
    rw [Finset.card_biUnion (fun e1 h1 e2 h2 hne => hdisj e1 h1 e2 h2 hne)]
    calc 3 * E_cut.card = E_cut.sum (fun _ => 3) := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ E_cut.sum (fun e => (f e).card) := Finset.sum_le_sum (fun e he => hcard3 e he)
  have hleV : 3 * E_cut.card ≤ Fintype.card V :=
    le_trans hbu (Finset.card_le_univ _)
  omega

def okV_cactus {V : Type} [Fintype V] (K T : SimpleGraph V) (hTle : T ≤ K) (hTconn : Conn T)
    [DecidableRel K.Adj] [DecidableRel T.Adj]
    (L : V → Fin 3 → Prop) (v : V) (lv : Fin 3 × Fin 3) : Prop :=
  L v lv.1 ∧
  (∀ e ∈ K.edgeFinset \ T.edgeFinset, edgeB e = v → lv.2 = lv.1) ∧
  (∀ e ∈ K.edgeFinset \ T.edgeFinset, edgeA e = v → lv.1 ≠ lv.2)

def okE_cactus {V : Type} [Fintype V] (K T : SimpleGraph V) (hTconn : Conn T)
    [DecidableRel K.Adj] [DecidableRel T.Adj]
    (u w : V) (lu lw : Fin 3 × Fin 3) : Prop :=
  lu.1 ≠ lw.1 ∧
  (∀ e ∈ K.edgeFinset \ T.edgeFinset,
    u ∈ (fundPath hTconn e).support → w ∈ (fundPath hTconn e).support → lu.2 = lw.2)

lemma okE_cactus_symm {V : Type} [Fintype V] {K T : SimpleGraph V} {hTconn : Conn T}
    [DecidableRel K.Adj] [DecidableRel T.Adj] {u w : V} {lu lw : Fin 3 × Fin 3} :
    okE_cactus K T hTconn u w lu lw → okE_cactus K T hTconn w u lw lu := by
  rintro ⟨h1, h2⟩
  refine ⟨h1.symm, fun e he hw hu => (h2 e he hu hw).symm⟩

noncomputable def pathEndColor {V : Type} [Fintype V] (K T : SimpleGraph V) (hTconn : Conn T)
    [DecidableRel K.Adj] [DecidableRel T.Adj] (c : V → Fin 3) (v : V) : Fin 3 :=
  if h : ∃ e ∈ K.edgeFinset \ T.edgeFinset, v ∈ (fundPath hTconn e).support
  then c (edgeB h.choose) else 0

lemma pathEndColor_eq {V : Type} [Fintype V] (K T : SimpleGraph V)
    [DecidableRel K.Adj] [DecidableRel T.Adj]
    (hTle : T ≤ K) (hTconn : Conn T) (hcac : IsCactus K) (hdeg3 : ∀ v, deg K v ≤ 3)
    (c : V → Fin 3) {v : V} {e : Sym2 V}
    (he : e ∈ K.edgeFinset \ T.edgeFinset) (hv : v ∈ (fundPath hTconn e).support) :
    pathEndColor K T hTconn c v = c (edgeB e) := by
  have hex : ∃ e' ∈ K.edgeFinset \ T.edgeFinset, v ∈ (fundPath hTconn e').support := ⟨e, he, hv⟩
  unfold pathEndColor
  rw [dif_pos hex]
  have hch := hex.choose_spec
  by_cases heq : hex.choose = e
  · rw [heq]
  · exfalso
    rw [Finset.mem_sdiff] at he hch
    exact fund_paths_disjoint hTle hTconn hcac hdeg3 hch.1.1 hch.1.2 he.1 he.2 heq v hch.2 hv

lemma walk_second_const {V : Type} {T : SimpleGraph V} {φ : V → Fin 3 × Fin 3}
    {S : List V} (hstep : ∀ u w, T.Adj u w → u ∈ S → w ∈ S → (φ u).2 = (φ w).2)
    {a b : V} (p : T.Walk a b) (hp : ∀ z ∈ p.support, z ∈ S) : (φ a).2 = (φ b).2 := by
  induction p with
  | nil => rfl
  | @cons x y z hxy p' ih =>
    have hx : x ∈ S := hp x (by simp)
    have hy : y ∈ S := hp y (by simp)
    have h1 := hstep x y hxy hx hy
    have h2 := ih (fun v hv => hp v (by simp [hv]))
    exact h1.trans h2

lemma cactus_iff_tree_labels {V : Type} [Fintype V] (K T : SimpleGraph V)
    [DecidableRel K.Adj] [DecidableRel T.Adj]
    (hTle : T ≤ K) (hTconn : Conn T) (hcac : IsCactus K) (hdeg3 : ∀ v, deg K v ≤ 3)
    (L : V → Fin 3 → Prop) :
    (∃ c : V → Fin 3, ProperColor K c ∧ ∀ v, L v (c v)) ↔
    (∃ φ : V → Fin 3 × Fin 3,
      (∀ v, okV_cactus K T hTle hTconn L v (φ v)) ∧
      (∀ u w, T.Adj u w → okE_cactus K T hTconn u w (φ u) (φ w))) := by
  constructor
  · rintro ⟨c, hpc, hL⟩
    refine ⟨fun v => (c v, pathEndColor K T hTconn c v), ?_, ?_⟩
    · intro v
      refine ⟨hL v, ?_, ?_⟩
      · intro e he hBv
        dsimp only
        rw [pathEndColor_eq K T hTle hTconn hcac hdeg3 c he (hBv ▸ SimpleGraph.Walk.end_mem_support _), hBv]
      · intro e he hAv
        dsimp only
        rw [pathEndColor_eq K T hTle hTconn hcac hdeg3 c he (hAv ▸ SimpleGraph.Walk.start_mem_support _)]
        have hadj : K.Adj (edgeA e) (edgeB e) := by
          rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, edge_mk_AB]
          exact (Finset.mem_sdiff.mp he).1
        rw [← hAv]
        exact hpc (edgeA e) (edgeB e) hadj
    · intro u w hadj
      refine ⟨hpc u w (hTle hadj), ?_⟩
      intro e he hu hw
      dsimp only
      rw [pathEndColor_eq K T hTle hTconn hcac hdeg3 c he hu,
        pathEndColor_eq K T hTle hTconn hcac hdeg3 c he hw]
  · rintro ⟨φ, hV, hE⟩
    refine ⟨fun v => (φ v).1, ?_, fun v => (hV v).1⟩
    intro u w hadjK
    by_cases hadjT : T.Adj u w
    · exact (hE u w hadjT).1
    · let e := s(u, w)
      have he_cut : e ∈ K.edgeFinset \ T.edgeFinset := by
        rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact ⟨hadjK, hadjT⟩
      have he_const : (φ (edgeA e)).2 = (φ (edgeB e)).2 :=
        walk_second_const (fun x y hxy hx hy => (hE x y hxy).2 e he_cut hx hy)
          (fundPath hTconn e) (fun z hz => hz)
      have hB := (hV (edgeB e)).2.1 e he_cut rfl
      have hA := (hV (edgeA e)).2.2 e he_cut rfl
      have hne_AB : (φ (edgeA e)).1 ≠ (φ (edgeB e)).1 := by
        rw [← hB, ← he_const]; exact hA
      have he_eq : s(edgeA e, edgeB e) = s(u, w) := edge_mk_AB e
      rw [Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hne_AB
      · rw [← h1, ← h2]; exact hne_AB.symm

lemma acyc_unique_path {V : Type*} {T : SimpleGraph V} (hacyc : IsAcyc T) :
    ∀ {u v : V} (p q : T.Walk u v), p.IsPath → q.IsPath → p = q := by
  intro u v p
  induction p with
  | nil =>
    intro q _ hq
    cases q with
    | nil => rfl
    | @cons a b _ hab q' =>
      exfalso
      have hnd := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (SimpleGraph.Walk.end_mem_support q')
  | @cons a b d hab p' ih =>
    intro q hp hq
    cases q with
    | nil =>
      exfalso
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (SimpleGraph.Walk.end_mem_support p')
    | @cons _ b' _ hab' q' =>
      by_cases hbb' : b = b'
      · subst hbb'
        congr 1
        exact ih q' (SimpleGraph.Walk.IsPath.of_cons hp) (SimpleGraph.Walk.IsPath.of_cons hq)
      · exfalso
        let w0 : T.Walk b b' := p'.append q'.reverse
        let r : T.Walk b b' := w0.toPath.1
        have hr_path : r.IsPath := w0.toPath.2
        have ha_not_r : a ∉ r.support := by
          intro har
          have hw0 := w0.support_toPath_subset_support har
          simp only [w0, SimpleGraph.Walk.support_append] at hw0
          rcases List.mem_append.mp hw0 with ha1 | ha2
          · have hnd := hp.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 ha1
          · have ha2' := List.mem_of_mem_tail ha2
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ha2'
            have hnd := hq.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 ha2'
        have h1r : 1 ≤ r.length := by
          by_contra h0
          have hz : r.length = 0 := by omega
          exact hbb' (walk_len0_eq r hz)
        let pf : T.Walk a b' := SimpleGraph.Walk.cons hab r
        have hpf_path : pf.IsPath := by
          apply SimpleGraph.Walk.IsPath.mk'
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
          exact ⟨ha_not_r, hr_path.support_nodup⟩
        have hpf2 : 2 ≤ pf.length := by simp [pf]; omega
        exact hacyc b' _ (path_to_cycle pf hpf_path hpf2 hab'.symm)

def SubConn {V : Type*} (T : SimpleGraph V) (C : Finset V) : Prop :=
  C.Nonempty ∧ ∀ u ∈ C, ∀ w ∈ C, ∃ p : T.Walk u w, p.IsPath ∧ ∀ z ∈ p.support, z ∈ C

noncomputable def CompIn {V : Type*} [Fintype V] (T : SimpleGraph V) (C : Finset V) (u : V) : Finset V :=
  C.filter (fun w => ∃ p : T.Walk u w, ∀ z ∈ p.support, z ∈ C)

noncomputable def Comps {V : Type*} [Fintype V] (T : SimpleGraph V) (D : Finset V) : Finset (Finset V) :=
  D.image (CompIn T D)

lemma mem_compIn_self {V : Type*} [Fintype V] {T : SimpleGraph V} {C : Finset V} {u : V}
    (hu : u ∈ C) : u ∈ CompIn T C u := by
  rw [CompIn, Finset.mem_filter]
  exact ⟨hu, ⟨.nil, fun z hz => by simp at hz; rw [hz]; exact hu⟩⟩

lemma compIn_subset {V : Type*} [Fintype V] {T : SimpleGraph V} {C : Finset V} {u : V} :
    CompIn T C u ⊆ C :=
  Finset.filter_subset _ _

lemma compIn_eq_of_mem {V : Type*} [Fintype V] {T : SimpleGraph V} {C : Finset V} {u w : V}
    (hu : u ∈ C) (hw : w ∈ CompIn T C u) : CompIn T C w = CompIn T C u := by
  rw [CompIn, Finset.mem_filter] at hw
  obtain ⟨hwC, p, hp⟩ := hw
  ext y
  simp only [CompIn, Finset.mem_filter]
  constructor
  · rintro ⟨hy, q, hq⟩
    refine ⟨hy, p.append q, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_append] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · exact hp z h1
    · exact hq z (List.tail_subset _ h2)
  · rintro ⟨hy, q, hq⟩
    refine ⟨hy, p.reverse.append q, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_append] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      exact hp z h1
    · exact hq z (List.tail_subset _ h2)

lemma compIn_subConn {V : Type*} [Fintype V] {T : SimpleGraph V} {C : Finset V} {u : V}
    (hu : u ∈ C) : SubConn T (CompIn T C u) := by
  refine ⟨⟨u, mem_compIn_self hu⟩, fun a ha b hb => ?_⟩
  have ha0 := ha
  rw [← compIn_eq_of_mem hu ha0] at hb
  rw [CompIn, Finset.mem_filter] at ha hb
  obtain ⟨_, q, hq⟩ := hb
  let r := q.toPath.1
  refine ⟨r, q.toPath.2, fun z hz => ?_⟩
  have hzC := hq z (q.support_toPath_subset_support hz)
  rw [← compIn_eq_of_mem hu ha0]
  rw [CompIn, Finset.mem_filter]
  refine ⟨hzC, ?_⟩
  obtain ⟨pa, hpa⟩ := ha.2
  let qt := r.takeUntil z hz
  refine ⟨qt, fun y hy => ?_⟩
  have hsup := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec r hz)
  rw [SimpleGraph.Walk.support_append] at hsup
  exact hq y (q.support_toPath_subset_support (by
    rw [← hsup]; exact List.mem_append_left _ hy))

lemma comps_mem_subConn {V : Type*} [Fintype V] {T : SimpleGraph V} {D X : Finset V}
    (hX : X ∈ Comps T D) : SubConn T X ∧ X ⊆ D := by
  rw [Comps, Finset.mem_image] at hX
  obtain ⟨u, hu, rfl⟩ := hX
  exact ⟨compIn_subConn hu, compIn_subset⟩

lemma comps_pairwiseDisjoint {V : Type*} [Fintype V] {T : SimpleGraph V} {D : Finset V} :
    ∀ X1 ∈ Comps T D, ∀ X2 ∈ Comps T D, X1 ≠ X2 → Disjoint X1 X2 := by
  intro X1 h1 X2 h2 hne
  rw [Comps, Finset.mem_image] at h1 h2
  obtain ⟨u1, hu1, rfl⟩ := h1
  obtain ⟨u2, hu2, rfl⟩ := h2
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  have e1 := compIn_eq_of_mem hu1 hz1
  have e2 := compIn_eq_of_mem hu2 hz2
  exact hne (e1.symm.trans e2)

lemma comps_biUnion_eq {V : Type*} [Fintype V] {T : SimpleGraph V} {D : Finset V} :
    (Comps T D).biUnion id = D := by
  ext w
  simp only [Finset.mem_biUnion, id_eq, Comps, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨u, _, rfl⟩, hw⟩
    exact compIn_subset hw
  · intro hw
    exact ⟨CompIn T D w, ⟨w, hw, rfl⟩, mem_compIn_self hw⟩

lemma walk_last_adj {V : Type*} {T : SimpleGraph V} {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) (hne : u ≠ v) :
    ∃ x, T.Adj v x ∧ ∃ q : T.Walk u x, ∀ z ∈ q.support, z ≠ v ∧ z ∈ p.support := by
  have hrev := hp.reverse
  cases hpr : p.reverse with
  | nil => exact absurd (walk_len0_eq p.reverse (by simp [hpr])).symm hne
  | cons hvx q =>
    have hnd := hrev.support_nodup
    rw [hpr, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    refine ⟨_, hvx, q.reverse, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    refine ⟨fun heq => hnd.1 (heq ▸ hz), ?_⟩
    have hz_rev : z ∈ p.reverse.support := by rw [hpr]; exact List.mem_cons_of_mem _ hz
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz_rev

lemma comp_erase_adj_mem {V : Type*} [Fintype V] {T : SimpleGraph V} {C D : Finset V} {v : V}
    (hC : SubConn T C) (hv : v ∈ C) (hD : D ∈ Comps T (C.erase v)) :
    ∃ x ∈ D, T.Adj v x := by
  obtain ⟨hDsub, hDsubD⟩ := comps_mem_subConn hD
  obtain ⟨u, huD⟩ := hDsub.1
  have huE : u ∈ C.erase v := hDsubD huD
  have hne : u ≠ v := (Finset.mem_erase.mp huE).1
  obtain ⟨p, hp_path, hp_C⟩ := hC.2 u (Finset.erase_subset v C huE) v hv
  obtain ⟨x, hvx, q, hq⟩ := walk_last_adj p hp_path hne
  refine ⟨x, ?_, hvx⟩
  have hxD : x ∈ CompIn T (C.erase v) u := by
    rw [CompIn, Finset.mem_filter]
    refine ⟨Finset.mem_erase.mpr ⟨(hq x (SimpleGraph.Walk.end_mem_support q)).1,
      hp_C x (hq x (SimpleGraph.Walk.end_mem_support q)).2⟩,
      q, fun z hz => Finset.mem_erase.mpr ⟨(hq z hz).1, hp_C z (hq z hz).2⟩⟩
  rw [Comps, Finset.mem_image] at hD
  obtain ⟨w, hw, rfl⟩ := hD
  rwa [← compIn_eq_of_mem hw huD]

lemma comps_erase_card_le_deg {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {C : Finset V} {v : V} (hC : SubConn T C) (hv : v ∈ C) :
    (Comps T (C.erase v)).card ≤ deg T v := by
  let f : Finset V → V := fun D =>
    if h : ∃ x ∈ D, T.Adj v x then h.choose else v
  have hinj : ∀ D1 ∈ Comps T (C.erase v), ∀ D2 ∈ Comps T (C.erase v), f D1 = f D2 → D1 = D2 := by
    intro D1 h1 D2 h2 heq
    by_contra hne
    have hdisj := comps_pairwiseDisjoint D1 h1 D2 h2 hne
    have hex1 := comp_erase_adj_mem hC hv h1
    have hex2 := comp_erase_adj_mem hC hv h2
    have hm1 : f D1 ∈ D1 := by simp only [f, dif_pos hex1]; exact hex1.choose_spec.1
    have hm2 : f D2 ∈ D2 := by simp only [f, dif_pos hex2]; exact hex2.choose_spec.1
    rw [heq] at hm1
    exact (Finset.disjoint_left.mp hdisj) hm1 hm2
  have himg : (Comps T (C.erase v)).image f ⊆ Finset.univ.filter (fun w => T.Adj v w) := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨D, hD, rfl⟩ := hw
    have hex := comp_erase_adj_mem hC hv hD
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [f, dif_pos hex]
    exact hex.choose_spec.2
  rw [← Finset.card_image_of_injOn (fun D1 h1 D2 h2 => hinj D1 h1 D2 h2)]
  exact Finset.card_le_card himg

noncomputable def Bnd {V : Type*} [Fintype V] (T : SimpleGraph V) (C : Finset V) : Finset V :=
  Finset.univ.filter (fun b => b ∉ C ∧ ∃ c ∈ C, T.Adj c b)

lemma bnd_adj_unique {V : Type*} [Fintype V] {T : SimpleGraph V} (hacyc : IsAcyc T)
    {C : Finset V} (hC : SubConn T C) {b c1 c2 : V}
    (hb : b ∉ C) (h1 : c1 ∈ C) (h2 : c2 ∈ C) (ha1 : T.Adj c1 b) (ha2 : T.Adj c2 b) :
    c1 = c2 := by
  by_contra hne
  obtain ⟨p, hp, hpC⟩ := hC.2 c1 h1 c2 h2
  have hb_not : b ∉ p.support := fun h => hb (hpC b h)
  have h1p : 1 ≤ p.length := by
    by_contra h0
    have hz : p.length = 0 := by omega
    exact hne (walk_len0_eq p hz)
  let pf : T.Walk b c2 := SimpleGraph.Walk.cons ha1.symm p
  have hpf : pf.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
    exact ⟨hb_not, hp.support_nodup⟩
  exact hacyc c2 _ (path_to_cycle pf hpf (by simp [pf]; omega) ha2)

lemma bnd_erase_subset {V : Type*} [Fintype V] {T : SimpleGraph V} {C D : Finset V} {v : V}
    (hv : v ∈ C) (hD : D ∈ Comps T (C.erase v)) :
    Bnd T D ⊆ insert v (Bnd T C) := by
  intro b hb
  rw [Bnd, Finset.mem_filter] at hb
  obtain ⟨_, hbD, c, hcD, hcb⟩ := hb
  have hDc := (comps_mem_subConn hD).2
  have hcE : c ∈ C.erase v := hDc hcD
  have hcC : c ∈ C := Finset.erase_subset v C hcE
  by_cases hbv : b = v
  · rw [hbv]; exact Finset.mem_insert_self _ _
  · by_cases hbC : b ∈ C
    · exfalso
      apply hbD
      have hbE : b ∈ C.erase v := Finset.mem_erase.mpr ⟨hbv, hbC⟩
      rw [Comps, Finset.mem_image] at hD
      obtain ⟨w, hw, rfl⟩ := hD
      rw [← compIn_eq_of_mem hw hcD]
      rw [CompIn, Finset.mem_filter]
      refine ⟨hbE, SimpleGraph.Walk.cons hcb .nil, fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> assumption
    · apply Finset.mem_insert_of_mem
      rw [Bnd, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hbC, c, hcC, hcb⟩

lemma exists_centroid {V : Type*} [Fintype V] {T : SimpleGraph V} (hacyc : IsAcyc T)
    {C : Finset V} (hC : SubConn T C) :
    ∃ u ∈ C, ∀ D ∈ Comps T (C.erase u), 2 * D.card ≤ C.card := by
  let cost : V → ℕ := fun w => (Comps T (C.erase w)).sup Finset.card
  obtain ⟨u, huC, hmin⟩ := Finset.exists_min_image C cost hC.1
  refine ⟨u, huC, fun D hD => ?_⟩
  by_contra hlt
  have hbig : C.card < 2 * D.card := by omega
  obtain ⟨hDsub, hDE⟩ := comps_mem_subConn hD
  have hDC : D ⊆ C := hDE.trans (Finset.erase_subset u C)
  obtain ⟨u', hu'D, huu'⟩ := comp_erase_adj_mem hC huC hD
  have hu'C : u' ∈ C := hDC hu'D
  have hsmall : ∀ D' ∈ Comps T (C.erase u'), D'.card < D.card := by
    intro D' hD'
    obtain ⟨hD'sub, hD'E⟩ := comps_mem_subConn hD'
    have hD'C : D' ⊆ C := hD'E.trans (Finset.erase_subset u' C)
    by_cases hu_in : u ∈ D'
    · have hdisj : Disjoint D' D := by
        rw [Finset.disjoint_left]
        intro z hzD' hzD
        obtain ⟨r, hr, hrD'⟩ := hD'sub.2 u hu_in z hzD'
        obtain ⟨q, hq, hqD⟩ := hDsub.2 u' hu'D z hzD
        have hu'not : u' ∉ r.support := fun h => (Finset.mem_erase.mp (hD'E (hrD' u' h))).1 rfl
        have hunot : u ∉ q.support := fun h => (Finset.mem_erase.mp (hDE (hqD u h))).1 rfl
        let qf : T.Walk u z := SimpleGraph.Walk.cons huu' q
        have hqf : qf.IsPath := by
          apply SimpleGraph.Walk.IsPath.mk'
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
          exact ⟨hunot, hq.support_nodup⟩
        have heq := acyc_unique_path hacyc r qf hr hqf
        apply hu'not
        rw [heq]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)
      have hsub : D' ⊆ C \ D := Finset.subset_sdiff.mpr ⟨hD'C, hdisj⟩
      have hcs := Finset.card_sdiff_add_card_eq_card hDC
      have := Finset.card_le_card hsub
      omega
    · have hD'Eu : D' ⊆ C.erase u := fun y hy => Finset.mem_erase.mpr ⟨fun heq => hu_in (heq ▸ hy), hD'C hy⟩
      by_cases hinter : (D' ∩ D).Nonempty
      · obtain ⟨z, hz⟩ := hinter
        rw [Finset.mem_inter] at hz
        have hsub : D' ⊆ D.erase u' := by
          intro y hy
          rw [Finset.mem_erase]
          refine ⟨fun heq => (Finset.mem_erase.mp (hD'E (heq ▸ hy))).1 rfl, ?_⟩
          rw [Comps, Finset.mem_image] at hD
          obtain ⟨w, hw, rfl⟩ := hD
          rw [← compIn_eq_of_mem hw hz.2]
          obtain ⟨p, _, hp⟩ := hD'sub.2 z hz.1 y hy
          rw [CompIn, Finset.mem_filter]
          exact ⟨hD'Eu hy, p, fun t ht => hD'Eu (hp t ht)⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hu'D] at hle
        have hpos := Finset.card_pos.mpr ⟨u', hu'D⟩
        omega
      · have hdisj : Disjoint D' D := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
        have hsub : D' ⊆ C \ D := Finset.subset_sdiff.mpr ⟨hD'C, hdisj⟩
        have hcs := Finset.card_sdiff_add_card_eq_card hDC
        have := Finset.card_le_card hsub
        omega
  have hDpos : 0 < D.card := Finset.card_pos.mpr hDsub.1
  have hsup_lt : cost u' < D.card := by
    dsimp only [cost]
    rw [Finset.sup_lt_iff hDpos]
    exact hsmall
  have hle_u : D.card ≤ cost u := Finset.le_sup (f := Finset.card) hD
  have hmin_u := hmin u' hu'C
  omega

lemma walk_append_isPath_of_inter {V : Type*} {T : SimpleGraph V} {u w c : V}
    (p1 : T.Walk u w) (p2 : T.Walk w c) (hp1 : p1.IsPath) (hp2 : p2.IsPath)
    (hinter : ∀ z ∈ p1.support, z ∈ p2.support → z = w) :
    (p1.append p2).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [SimpleGraph.Walk.support_append]
  have hnd1 := hp1.support_nodup
  have hnd2 := hp2.support_nodup
  have h2t : p2.support = w :: p2.support.tail := by
    cases hs : p2.support with
    | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil p2)
    | cons h tl =>
      have : h = w := by have := SimpleGraph.Walk.head_support p2; simp [hs] at this; exact this
      subst this; rfl
  rw [h2t, List.nodup_cons] at hnd2
  rw [List.nodup_append]
  refine ⟨hnd1, hnd2.2, fun z hz1 z2 hz2 heq => ?_⟩
  subst heq
  have hzw := hinter z hz1 (by rw [h2t]; exact List.mem_cons_of_mem _ hz2)
  subst hzw
  exact hnd2.1 hz2

lemma first_in_list {V : Type*} {T : SimpleGraph V} :
    ∀ {u c : V} (q : T.Walk u c), q.IsPath → ∀ (S : List V), c ∈ S →
      ∃ w ∈ S, ∃ p1 : T.Walk u w, p1.IsPath ∧ (∀ z ∈ p1.support, z ∈ q.support) ∧
        ∀ z ∈ p1.support, z ∈ S → z = w := by
  intro u c q hq S hc
  revert hc
  induction q with
  | nil =>
    intro hc
    refine ⟨_, hc, .nil, SimpleGraph.Walk.IsPath.nil, fun z hz => hz, fun z hz _ => by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz⟩
  | @cons x y c0 hxy q' ih =>
    intro hc
    by_cases hx : x ∈ S
    · refine ⟨x, hx, .nil, SimpleGraph.Walk.IsPath.nil, fun z hz => ?_, fun z hz _ => by
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz; simp
    · obtain ⟨w, hwS, p1, hp1_path, hp1_sub, huniq⟩ := ih (SimpleGraph.Walk.IsPath.of_cons hq) hc
      refine ⟨w, hwS, SimpleGraph.Walk.cons hxy p1, ?_, fun z hz => ?_, fun z hz hzS => ?_⟩
      · apply SimpleGraph.Walk.IsPath.mk'
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
        have hnd := hq.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact ⟨fun h => hnd.1 (hp1_sub x h), hp1_path.support_nodup⟩
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (hp1_sub z hz')
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact absurd hzS hx
        · exact huniq z hz' hzS

lemma exists_sep {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hacyc : IsAcyc T) {C : Finset V} (hC : SubConn T C) (hB2 : (Bnd T C).card ≤ 2) :
    ∃ sep ∈ C,
      (∀ D ∈ Comps T (C.erase sep), (Bnd T D).card ≤ 2) ∧
      ((∀ D ∈ Comps T (C.erase sep), 2 * D.card ≤ C.card) ∨
       ((Bnd T C).card = 2 ∧
         ∀ D ∈ Comps T (C.erase sep), 2 * D.card ≤ C.card ∨ (Bnd T D).card ≤ 1)) := by
  obtain ⟨u, huC, hu_cent⟩ := exists_centroid hacyc hC
  by_cases hgood : ∀ D ∈ Comps T (C.erase u), (Bnd T D).card ≤ 2
  · exact ⟨u, huC, hgood, Or.inl hu_cent⟩
  · push Not at hgood
    obtain ⟨D0, hD0, hB3⟩ := hgood
    have hD0_sub_bnd : Bnd T D0 ⊆ insert u (Bnd T C) := bnd_erase_subset huC hD0
    have hcard_ins := Finset.card_insert_le u (Bnd T C)
    have hB_eq2 : (Bnd T C).card = 2 := by
      have := Finset.card_le_card hD0_sub_bnd
      omega
    obtain ⟨b1, b2, hb12, hB_pair⟩ := Finset.card_eq_two.mp hB_eq2
    have hb1_D0 : b1 ∈ Bnd T D0 := by
      by_contra hnb1
      have hsub : Bnd T D0 ⊆ {u, b2} := by
        intro x hx
        have hx' := hD0_sub_bnd hx
        rw [hB_pair] at hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        rcases hx' with rfl | rfl | rfl
        · left; rfl
        · exact absurd hx hnb1
        · right; rfl
      have := Finset.card_le_card hsub
      have := Finset.card_le_two (a := u) (b := b2)
      omega
    have hb2_D0 : b2 ∈ Bnd T D0 := by
      by_contra hnb2
      have hsub : Bnd T D0 ⊆ {u, b1} := by
        intro x hx
        have hx' := hD0_sub_bnd hx
        rw [hB_pair] at hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        rcases hx' with rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · exact absurd hx hnb2
      have := Finset.card_le_card hsub
      have := Finset.card_le_two (a := u) (b := b1)
      omega
    have hb1_C : b1 ∈ Bnd T C := by rw [hB_pair]; simp
    have hb2_C : b2 ∈ Bnd T C := by rw [hB_pair]; simp
    rw [Bnd, Finset.mem_filter] at hb1_D0 hb2_D0 hb1_C hb2_C
    obtain ⟨_, _, c1, hc1_D0, hc1b1⟩ := hb1_D0
    obtain ⟨_, _, c2, hc2_D0, hc2b2⟩ := hb2_D0
    obtain ⟨hD0_subConn, hD0_E⟩ := comps_mem_subConn hD0
    have hD0_C : D0 ⊆ C := hD0_E.trans (Finset.erase_subset u C)
    obtain ⟨pC, hpC_path, hpC_D0⟩ := hD0_subConn.2 c1 hc1_D0 c2 hc2_D0
    obtain ⟨q, hq_path, hq_C⟩ := hC.2 u huC c1 (hD0_C hc1_D0)
    obtain ⟨w, hw_pC, q1, hq1_path, hq1_sub, hq1_uniq⟩ :=
      first_in_list q hq_path pC.support (SimpleGraph.Walk.start_mem_support pC)
    have hw_D0 : w ∈ D0 := hpC_D0 w hw_pC
    have hwC : w ∈ C := hD0_C hw_D0
    have hwu : w ≠ u := (Finset.mem_erase.mp (hD0_E hw_D0)).1
    refine ⟨w, hwC, ?_, Or.inr ⟨hB_eq2, ?_⟩⟩
    · intro D hD
      have hD_bnd : Bnd T D ⊆ insert w (Bnd T C) := bnd_erase_subset hwC hD
      obtain ⟨hD_subConn, hD_E⟩ := comps_mem_subConn hD
      have hD_C : D ⊆ C := hD_E.trans (Finset.erase_subset w C)
      have hnot_both : ¬ (b1 ∈ Bnd T D ∧ b2 ∈ Bnd T D) := by
        rintro ⟨hd1, hd2⟩
        rw [Bnd, Finset.mem_filter] at hd1 hd2
        obtain ⟨_, _, c1', hc1'D, hc1'b1⟩ := hd1
        obtain ⟨_, _, c2', hc2'D, hc2'b2⟩ := hd2
        have eq1 : c1' = c1 := bnd_adj_unique hacyc hC hb1_C.2.1 (hD_C hc1'D) (hD0_C hc1_D0) hc1'b1 hc1b1
        have eq2 : c2' = c2 := bnd_adj_unique hacyc hC hb2_C.2.1 (hD_C hc2'D) (hD0_C hc2_D0) hc2'b2 hc2b2
        rw [eq1] at hc1'D
        rw [eq2] at hc2'D
        obtain ⟨r, hr_path, hr_D⟩ := hD_subConn.2 c1 hc1'D c2 hc2'D
        have heq := acyc_unique_path hacyc r pC hr_path hpC_path
        have hwnot : w ∉ r.support := fun h => (Finset.mem_erase.mp (hD_E (hr_D w h))).1 rfl
        exact hwnot (heq ▸ hw_pC)
      by_cases hb1_in : b1 ∈ Bnd T D
      · have hb2_out : b2 ∉ Bnd T D := fun h => hnot_both ⟨hb1_in, h⟩
        have hsub : Bnd T D ⊆ {w, b1} := by
          intro x hx
          have hx' := hD_bnd hx
          rw [hB_pair] at hx'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl | rfl
          · left; rfl
          · right; rfl
          · exact absurd hx hb2_out
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      · have hsub : Bnd T D ⊆ {w, b2} := by
          intro x hx
          have hx' := hD_bnd hx
          rw [hB_pair] at hx'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl | rfl
          · left; rfl
          · exact absurd hx hb1_in
          · right; rfl
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    · intro D hD
      obtain ⟨hD_subConn, hD_E⟩ := comps_mem_subConn hD
      have hD_C : D ⊆ C := hD_E.trans (Finset.erase_subset w C)
      by_cases huD : u ∈ D
      · right
        have hnb1 : b1 ∉ Bnd T D := by
          intro hd1
          rw [Bnd, Finset.mem_filter] at hd1
          obtain ⟨_, _, c1', hc1'D, hc1'b1⟩ := hd1
          have eq1 : c1' = c1 := bnd_adj_unique hacyc hC hb1_C.2.1 (hD_C hc1'D) (hD0_C hc1_D0) hc1'b1 hc1b1
          rw [eq1] at hc1'D
          obtain ⟨r, hr_path, hr_D⟩ := hD_subConn.2 u huD c1 hc1'D
          let p1 := (pC.takeUntil w hw_pC).reverse
          have hp1_path : p1.IsPath := (hpC_path.takeUntil hw_pC).reverse
          have hp1_sub : ∀ z ∈ p1.support, z ∈ pC.support := by
            intro z hz
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
            have hsup := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec pC hw_pC)
            rw [SimpleGraph.Walk.support_append] at hsup
            rw [← hsup]; exact List.mem_append_left _ hz
          have hf_path : (q1.append p1).IsPath :=
            walk_append_isPath_of_inter q1 p1 hq1_path hp1_path (fun z hz1 hz2 => hq1_uniq z hz1 (hp1_sub z hz2))
          have heq := acyc_unique_path hacyc r (q1.append p1) hr_path hf_path
          have hwnot : w ∉ r.support := fun h => (Finset.mem_erase.mp (hD_E (hr_D w h))).1 rfl
          apply hwnot
          rw [heq, SimpleGraph.Walk.support_append]
          exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support q1)
        have hnb2 : b2 ∉ Bnd T D := by
          intro hd2
          rw [Bnd, Finset.mem_filter] at hd2
          obtain ⟨_, _, c2', hc2'D, hc2'b2⟩ := hd2
          have eq2 : c2' = c2 := bnd_adj_unique hacyc hC hb2_C.2.1 (hD_C hc2'D) (hD0_C hc2_D0) hc2'b2 hc2b2
          rw [eq2] at hc2'D
          obtain ⟨r, hr_path, hr_D⟩ := hD_subConn.2 u huD c2 hc2'D
          let p2 := pC.dropUntil w hw_pC
          have hp2_path : p2.IsPath := hpC_path.dropUntil hw_pC
          have hp2_sub : ∀ z ∈ p2.support, z ∈ pC.support := by
            intro z hz
            by_cases hzw : z = w
            · exact hzw ▸ hw_pC
            · have h2t : p2.support = w :: p2.support.tail := by
                cases hs : p2.support with
                | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil p2)
                | cons h tl =>
                  have : h = w := by have := SimpleGraph.Walk.head_support p2; simp [hs] at this; exact this
                  subst this; rfl
              rw [h2t, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact absurd rfl hzw
              · have hsup := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec pC hw_pC)
                rw [SimpleGraph.Walk.support_append] at hsup
                rw [← hsup]; exact List.mem_append_right _ hz'
          have hf_path : (q1.append p2).IsPath :=
            walk_append_isPath_of_inter q1 p2 hq1_path hp2_path (fun z hz1 hz2 => hq1_uniq z hz1 (hp2_sub z hz2))
          have heq := acyc_unique_path hacyc r (q1.append p2) hr_path hf_path
          have hwnot : w ∉ r.support := fun h => (Finset.mem_erase.mp (hD_E (hr_D w h))).1 rfl
          apply hwnot
          rw [heq, SimpleGraph.Walk.support_append]
          exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support q1)
        have hsub : Bnd T D ⊆ {w} := by
          intro x hx
          have hx' := bnd_erase_subset hwC hD hx
          rw [hB_pair] at hx'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl | rfl
          · rfl
          · exact absurd hx hnb1
          · exact absurd hx hnb2
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · left
        have hDEu : D ⊆ C.erase u := fun y hy => Finset.mem_erase.mpr ⟨fun h => huD (h ▸ hy), hD_C hy⟩
        obtain ⟨d, hdD⟩ := hD_subConn.1
        have hdEu : d ∈ C.erase u := hDEu hdD
        let Du := CompIn T (C.erase u) d
        have hDu : Du ∈ Comps T (C.erase u) := by
          rw [Comps, Finset.mem_image]; exact ⟨d, hdEu, rfl⟩
        have hsub_Du : D ⊆ Du := by
          intro y hy
          obtain ⟨p, _, hp⟩ := hD_subConn.2 d hdD y hy
          dsimp only [Du]
          rw [CompIn, Finset.mem_filter]
          exact ⟨hDEu hy, p, fun z hz => hDEu (hp z hz)⟩
        have := hu_cent Du hDu
        have := Finset.card_le_card hsub_Du
        omega

lemma nat_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases ha : a < 2
    · have : Nat.log2 a = 0 := by rw [Nat.log2_def]; simp [show ¬ 2 ≤ a by omega]
      rw [this]; exact Nat.zero_le _
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      rw [Nat.log2_def, if_pos ha2]
      conv_rhs => rw [Nat.log2_def, if_pos hb2]
      have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right h
      have hlt : b / 2 < b := Nat.div_lt_self (by omega) (by omega)
      exact Nat.succ_le_succ (ih (b / 2) hlt hdiv)

lemma nat_log2_half {a b : ℕ} (ha : 1 ≤ a) (h : 2 * a ≤ b) : Nat.log2 a + 1 ≤ Nat.log2 b := by
  have hb2 : 2 ≤ b := by omega
  conv_rhs => rw [Nat.log2_def, if_pos hb2]
  exact Nat.succ_le_succ (nat_log2_mono (by omega))

lemma foldr_max_le (l : List ℕ) (k : ℕ) (h : ∀ x ∈ l, x ≤ k) : l.foldr max 0 ≤ k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

inductive SepTree (V : Type) where
  | node (sep : V) (b0 b1 : Option V) (dom : Finset V) (children : List (SepTree V)) : SepTree V

def SepTree.sep {V : Type} : SepTree V → V
  | .node s _ _ _ _ => s

def SepTree.b0 {V : Type} : SepTree V → Option V
  | .node _ b0 _ _ _ => b0

def SepTree.b1 {V : Type} : SepTree V → Option V
  | .node _ _ b1 _ _ => b1

def SepTree.dom {V : Type} : SepTree V → Finset V
  | .node _ _ _ d _ => d

def SepTree.children {V : Type} : SepTree V → List (SepTree V)
  | .node _ _ _ _ cs => cs

def sepHeight {V : Type} : SepTree V → ℕ
  | .node _ _ _ _ cs => 1 + (cs.map sepHeight).foldr max 0

def SepWF {V : Type} [Fintype V] (T : SimpleGraph V) : SepTree V → Prop
  | .node sep b0 b1 dom children =>
    SubConn T dom ∧
    sep ∈ dom ∧
    (Bnd T dom).card ≤ 2 ∧
    (∀ x, x ∈ Bnd T dom ↔ some x = b0 ∨ some x = b1) ∧
    (∀ x y, b0 = some x → b1 = some y → x ≠ y) ∧
    (children.map SepTree.dom).Nodup ∧
    (∀ c ∈ children, c.dom ∈ Comps T (dom.erase sep) ∧ SepWF T c) ∧
    (∀ D ∈ Comps T (dom.erase sep), ∃ c ∈ children, c.dom = D)

noncomputable def bndPair {V : Type} (S : Finset V) (hS : S.card ≤ 2) :
    { p : Option V × Option V //
      (∀ x, x ∈ S ↔ some x = p.1 ∨ some x = p.2) ∧
      (∀ x y, p.1 = some x → p.2 = some y → x ≠ y) } := by
  by_cases h0 : S.card = 0
  · refine ⟨(none, none), ?_, fun _ _ h _ => by simp at h⟩
    intro x
    have := Finset.card_eq_zero.mp h0
    simp [this]
  · by_cases h1 : S.card = 1
    · have hex := Finset.card_eq_one.mp h1
      let a := hex.choose
      have ha : S = {a} := hex.choose_spec
      refine ⟨(some a, none), ?_, fun _ _ _ h => by simp at h⟩
      intro x
      simp [ha, eq_comm]
    · have h2 : S.card = 2 := by omega
      have hex := Finset.card_eq_two.mp h2
      let a := hex.choose
      have hrest := hex.choose_spec
      let b := hrest.choose
      have hne : a ≠ b := hrest.choose_spec.1
      have hS_eq : S = {a, b} := hrest.choose_spec.2
      refine ⟨(some a, some b), ?_, fun x y hx hy => ?_⟩
      · intro x
        simp [hS_eq, eq_comm]
      · simp only [Option.some.injEq] at hx hy
        rw [← hx, ← hy]
        exact hne

noncomputable def buildSepAux (m : ℕ) :
    ∀ {V : Type} [Fintype V] (T : SimpleGraph V) (hacyc : IsAcyc T)
      (C : Finset V) (hC : SubConn T C) (hB2 : (Bnd T C).card ≤ 2),
      2 * C.card + (if (Bnd T C).card = 2 then 1 else 0) ≤ m →
      { t : SepTree V //
        SepWF T t ∧ t.dom = C ∧
        sepHeight t ≤ 2 * Nat.log2 C.card + (if (Bnd T C).card = 2 then 2 else 1) } := by
  induction m with
  | zero =>
    intro V _ T _ C hC _ hle
    have hpos := Finset.card_pos.mpr hC.1
    omega
  | succ m' ih =>
    intro V _ T hacyc C hC hB2 hle
    have hex_sep := exists_sep hacyc hC hB2
    let sep := hex_sep.choose
    have hsep_spec := hex_sep.choose_spec
    have hsep_in : sep ∈ C := hsep_spec.1
    have hchildB2 : ∀ D ∈ Comps T (C.erase sep), (Bnd T D).card ≤ 2 := hsep_spec.2.1
    have hdrop := hsep_spec.2.2
    let bp := bndPair (Bnd T C) hB2
    let l : List (Finset V) := (Comps T (C.erase sep)).toList
    have hl_nd : l.Nodup := Finset.nodup_toList _
    have hchild_meas : ∀ D ∈ Comps T (C.erase sep),
        2 * D.card + (if (Bnd T D).card = 2 then 1 else 0) ≤ m' := by
      intro D hD
      obtain ⟨hDsub, hDE⟩ := comps_mem_subConn hD
      have hDpos := Finset.card_pos.mpr hDsub.1
      have hDC : D.card ≤ C.card - 1 := by
        have := Finset.card_le_card hDE
        rw [Finset.card_erase_of_mem hsep_in] at this
        exact this
      rcases hdrop with hhalf | ⟨hB_eq2, hcase⟩
      · have := hhalf D hD
        split_ifs <;> omega
      · rcases hcase D hD with hhalf | hB1
        · have := hhalf
          split_ifs <;> omega
        · have hne2 : (Bnd T D).card ≠ 2 := by omega
          rw [if_neg hne2, if_pos hB_eq2] at *
          omega
    let mkChild : ∀ p : { D : Finset V // D ∈ l },
        { t : SepTree V // SepWF T t ∧ t.dom = p.1 ∧
          sepHeight t ≤ 2 * Nat.log2 p.1.card + (if (Bnd T p.1).card = 2 then 2 else 1) } :=
      fun ⟨D, hDl⟩ =>
        have hD : D ∈ Comps T (C.erase sep) := Finset.mem_toList.mp hDl
        ih T hacyc D (comps_mem_subConn hD).1 (hchildB2 D hD) (hchild_meas D hD)
    let children : List (SepTree V) := l.attach.map (fun p => (mkChild p).1)
    refine ⟨.node sep bp.1.1 bp.1.2 C children, ?_, rfl, ?_⟩
    · unfold SepWF
      refine ⟨hC, hsep_in, hB2, bp.2.1, bp.2.2, ?_, ?_, ?_⟩
      · have hmap : children.map SepTree.dom = l := by
          simp only [children, List.map_map]
          have h1 : (List.attach l).map (fun p => (mkChild p).1.dom) = (List.attach l).map Subtype.val := by
            apply List.map_congr_left
            intro p _
            exact (mkChild p).2.2.1
          exact h1.trans (by simp)
        rw [hmap]
        exact hl_nd
      · intro c hc
        rw [List.mem_map] at hc
        obtain ⟨⟨D, hDl⟩, _, rfl⟩ := hc
        have hD : D ∈ Comps T (C.erase sep) := Finset.mem_toList.mp hDl
        have hspec := (mkChild ⟨D, hDl⟩).2
        rw [hspec.2.1]
        exact ⟨hD, hspec.1⟩
      · intro D hD
        have hDl : D ∈ l := Finset.mem_toList.mpr hD
        exact ⟨(mkChild ⟨D, hDl⟩).1, List.mem_map.mpr ⟨⟨D, hDl⟩, List.mem_attach _ _, rfl⟩,
          (mkChild ⟨D, hDl⟩).2.2.1⟩
    · simp only [sepHeight]
      have hch_h : ∀ h ∈ children.map sepHeight,
          h ≤ 2 * Nat.log2 C.card + (if (Bnd T C).card = 2 then 1 else 0) := by
        intro h hh
        rw [List.mem_map] at hh
        obtain ⟨c, hc, rfl⟩ := hh
        rw [List.mem_map] at hc
        obtain ⟨⟨D, hDl⟩, _, rfl⟩ := hc
        have hD : D ∈ Comps T (C.erase sep) := Finset.mem_toList.mp hDl
        have hspec := (mkChild ⟨D, hDl⟩).2
        have hDsub := (comps_mem_subConn hD).1
        have hDE := (comps_mem_subConn hD).2
        have hDC : D.card ≤ C.card := Finset.card_le_card (hDE.trans (Finset.erase_subset _ _))
        have hDpos : 1 ≤ D.card := Finset.card_pos.mpr hDsub.1
        rcases hdrop with hhalf | ⟨hB_eq2, hcase⟩
        · have hlog := nat_log2_half hDpos (hhalf D hD)
          have hsh := hspec.2.2
          dsimp only at hsh
          have h1 : (if (Bnd T D).card = 2 then 2 else 1) ≤ 2 := by split_ifs <;> omega
          omega
        · rcases hcase D hD with hhalf | hB1
          · have hlog := nat_log2_half hDpos hhalf
            have hsh := hspec.2.2
            dsimp only at hsh
            have h1 : (if (Bnd T D).card = 2 then 2 else 1) ≤ 2 := by split_ifs <;> omega
            omega
          · have hlog := nat_log2_mono hDC
            have hsh : sepHeight (mkChild ⟨D, hDl⟩).1 ≤
                2 * D.card.log2 + if (Bnd T D).card = 2 then 2 else 1 := hspec.2.2
            have hne2 : (Bnd T D).card ≠ 2 := by omega
            have hiteD : (if (Bnd T D).card = 2 then 2 else 1) = 1 := if_neg hne2
            have hiteC : (if (Bnd T C).card = 2 then 1 else 0) = 1 := if_pos hB_eq2
            omega
      have hfm := foldr_max_le (children.map sepHeight) _ hch_h
      split_ifs at hfm ⊢ <;> omega

def sepSize {V : Type} : SepTree V → ℕ
  | .node _ _ _ _ cs => 1 + (cs.map sepSize).sum

lemma sum_le_card_of_disj {V : Type} (l : List (Finset V)) (S : Finset V)
    (hnd : l.Nodup) (hsub : ∀ A ∈ l, A ⊆ S) (hdisj : ∀ A ∈ l, ∀ B ∈ l, A ≠ B → Disjoint A B) :
    (l.map Finset.card).sum ≤ S.card := by
  induction l generalizing S with
  | nil => simp
  | cons A tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hnd
    have hA : A ⊆ S := hsub A (by simp)
    have hdisj_tl : ∀ B ∈ tl, B ⊆ S \ A := by
      intro B hB
      exact Finset.subset_sdiff.mpr ⟨hsub B (by simp [hB]),
        hdisj B (by simp [hB]) A (by simp) (fun heq => hnd.1 (heq ▸ hB))⟩
    have htl := ih (S \ A) hnd.2 hdisj_tl (fun X hX Y hY hne => hdisj X (by simp [hX]) Y (by simp [hY]) hne)
    have hcs := Finset.card_sdiff_add_card_eq_card hA
    omega

lemma list_sum_map_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

lemma sepSize_le_card {V : Type} [Fintype V] {T : SimpleGraph V} :
    ∀ t : SepTree V, SepWF T t → sepSize t ≤ t.dom.card
  | .node sep b0 b1 dom cs, hwf => by
    unfold SepWF at hwf
    rcases hwf with ⟨_, hsep, _, _, _, hnd, hmem, _⟩
    simp only [sepSize, SepTree.dom]
    have hcs : (cs.map sepSize).sum ≤ (cs.map (fun c => c.dom.card)).sum := by
      refine list_sum_map_le cs sepSize (fun c => c.dom.card) (fun c hc => ?_)
      have hlt : sizeOf c < sizeOf (SepTree.node sep b0 b1 dom cs) := by
        have := List.sizeOf_lt_of_mem hc
        simp
        omega
      exact sepSize_le_card c (hmem c hc).2
    have hsum : (cs.map (fun c => c.dom.card)).sum ≤ (dom.erase sep).card := by
      rw [show cs.map (fun c => c.dom.card) = (cs.map SepTree.dom).map Finset.card by simp [List.map_map, Function.comp_def]]
      apply sum_le_card_of_disj (cs.map SepTree.dom) (dom.erase sep) hnd
      · intro D hD
        rw [List.mem_map] at hD
        obtain ⟨c, hc, rfl⟩ := hD
        exact (comps_mem_subConn (hmem c hc).1).2
      · intro D1 h1 D2 h2 hne
        rw [List.mem_map] at h1 h2
        obtain ⟨c1, hc1, rfl⟩ := h1
        obtain ⟨c2, hc2, rfl⟩ := h2
        exact comps_pairwiseDisjoint _ (hmem c1 hc1).1 _ (hmem c2 hc2).1 hne
    rw [Finset.card_erase_of_mem hsep] at hsum
    have hpos := Finset.card_pos.mpr ⟨sep, hsep⟩
    omega

def ValidDom {V : Type} (T : SimpleGraph V) (okV : V → Fin 9 → Prop)
    (okE : V → V → Fin 9 → Fin 9 → Prop)
    (C : Finset V) (b0 b1 : Option V) (a0 a1 : Fin 9) : Prop :=
  ∃ φ : V → Fin 9,
    (∀ v ∈ C, okV v (φ v)) ∧
    (∀ u ∈ C, ∀ w ∈ C, T.Adj u w → okE u w (φ u) (φ w)) ∧
    (∀ u ∈ C, ∀ b, some b = b0 → T.Adj u b → okE u b (φ u) a0) ∧
    (∀ u ∈ C, ∀ b, some b = b1 → T.Adj u b → okE u b (φ u) a1)

noncomputable def bndVal {V : Type} (b0 b1 : Option V) (sep : V) (a0 a1 lv : Fin 9) (w : Option V) : Fin 9 :=
  match w with
  | none => 0
  | some x => if x = sep then lv else if b0 = some x then a0 else a1

lemma sepWF_bnd_iff {V : Type} [Fintype V] {T : SimpleGraph V} :
    ∀ c : SepTree V, SepWF T c → ∀ x, x ∈ Bnd T c.dom ↔ some x = c.b0 ∨ some x = c.b1
  | .node _ _ _ _ _, h => by unfold SepWF at h; exact h.2.2.2.1

lemma inj_of_map_nodup {α β : Type*} (f : α → β) (l : List α) (h : (l.map f).Nodup) :
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  induction l with
  | nil => intro _ ha; simp at ha
  | cons x tl ih =>
    rw [List.map_cons, List.nodup_cons, List.mem_map] at h
    intro a ha b hb heq
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · rfl
    · exact absurd ⟨b, hb', heq.symm⟩ h.1
    · exact absurd ⟨a, ha', heq⟩ h.1
    · exact ih h.2 a ha' b hb' heq

lemma validDom_iff {V : Type} [Fintype V] {T : SimpleGraph V}
    (okV : V → Fin 9 → Prop) (okE : V → V → Fin 9 → Fin 9 → Prop)
    (okE_symm : ∀ u w l1 l2, okE u w l1 l2 → okE w u l2 l1)
    {t : SepTree V} (hwf : SepWF T t) (a0 a1 : Fin 9) :
    ValidDom T okV okE t.dom t.b0 t.b1 a0 a1 ↔
    ∃ lv : Fin 9,
      okV t.sep lv ∧
      (∀ b, some b = t.b0 → T.Adj t.sep b → okE t.sep b lv a0) ∧
      (∀ b, some b = t.b1 → T.Adj t.sep b → okE t.sep b lv a1) ∧
      ∀ c ∈ t.children,
        ValidDom T okV okE c.dom c.b0 c.b1
          (bndVal t.b0 t.b1 t.sep a0 a1 lv c.b0)
          (bndVal t.b0 t.b1 t.sep a0 a1 lv c.b1) := by
  cases t with
  | node sep b0 b1 dom children =>
    unfold SepWF at hwf
    rcases hwf with ⟨hC, hsep, _, hB_iff, hB_ne, hnd, hmem, hcov⟩
    simp only [SepTree.dom, SepTree.sep, SepTree.b0, SepTree.b1, SepTree.children]
    constructor
    · rintro ⟨φ, hV, hE, hb0, hb1⟩
      refine ⟨φ sep, hV sep hsep, hb0 sep hsep, hb1 sep hsep, fun c hc => ?_⟩
      have hc_spec := hmem c hc
      have hDc := (comps_mem_subConn hc_spec.1).2
      have hsub : c.dom ⊆ dom := hDc.trans (Finset.erase_subset sep dom)
      have hc_wf := hc_spec.2
      have hc_B_iff := sepWF_bnd_iff c hc_wf
      have hval : ∀ opt x, some x = opt → (some x = c.b0 ∨ some x = c.b1) →
          (∀ u ∈ c.dom, T.Adj u x →
            okE u x (φ u) (bndVal b0 b1 sep a0 a1 (φ sep) opt)) := by
        intro opt x hopt hx_c u hu hux
        have hx_bnd : x ∈ Bnd T c.dom := (hc_B_iff x).mpr hx_c
        have hx_ins : x ∈ insert sep (Bnd T dom) := bnd_erase_subset hsep hc_spec.1 hx_bnd
        rw [Finset.mem_insert] at hx_ins
        rcases hx_ins with rfl | hx_B
        · simp only [bndVal, ← hopt]
          exact hE u (hsub hu) x hsep hux
        · have hx_ne : x ≠ sep := fun heq => by
            rw [heq, Bnd, Finset.mem_filter] at hx_B
            exact hx_B.2.1 hsep
          have hx_opt : some x = b0 ∨ some x = b1 := (hB_iff x).mp hx_B
          rcases hx_opt with hxb0 | hxb1
          · simp only [bndVal, ← hopt, if_neg hx_ne, if_pos hxb0.symm]
            exact hb0 u (hsub hu) x hxb0 hux
          · have hne0 : b0 ≠ some x := fun h0 =>
              hB_ne x x h0 hxb1.symm rfl
            simp only [bndVal, ← hopt, if_neg hx_ne, if_neg hne0]
            exact hb1 u (hsub hu) x hxb1 hux
      refine ⟨φ, fun v hv => hV v (hsub hv), fun u hu w hw hadj => hE u (hsub hu) w (hsub hw) hadj,
        fun u hu b hb hadj => hval c.b0 b hb (Or.inl hb) u hu hadj,
        fun u hu b hb hadj => hval c.b1 b hb (Or.inr hb) u hu hadj⟩
    · rintro ⟨lv, hVsep, hb0_sep, hb1_sep, hch⟩
      choose φc hφc using fun c (hc : c ∈ children) => hch c hc
      let φ : V → Fin 9 := fun v =>
        if v = sep then lv
        else if h : ∃ c ∈ children, v ∈ c.dom then φc h.choose h.choose_spec.1 v else 0
      have hdisj_ch : ∀ c1 ∈ children, ∀ c2 ∈ children, c1 ≠ c2 → Disjoint c1.dom c2.dom := by
        intro c1 h1 c2 h2 hne
        apply comps_pairwiseDisjoint _ (hmem c1 h1).1 _ (hmem c2 h2).1
        intro heq
        exact hne (inj_of_map_nodup SepTree.dom children hnd c1 h1 c2 h2 heq)
      have hφ_sep : φ sep = lv := by simp [φ]
      have hφ_ch : ∀ c (hc : c ∈ children), ∀ v ∈ c.dom, φ v = φc c hc v := by
        intro c hc v hv
        have hDc := (comps_mem_subConn (hmem c hc).1).2
        have hv_ne : v ≠ sep := (Finset.mem_erase.mp (hDc hv)).1
        have hex : ∃ c' ∈ children, v ∈ c'.dom := ⟨c, hc, hv⟩
        simp only [φ, if_neg hv_ne, dif_pos hex]
        have hc_eq : hex.choose = c := by
          by_contra hne
          exact (Finset.disjoint_left.mp (hdisj_ch _ hex.choose_spec.1 c hc hne)) hex.choose_spec.2 hv
        subst hc_eq; rfl
      have hmem_dom : ∀ v ∈ dom, v = sep ∨ ∃ c ∈ children, v ∈ c.dom := by
        intro v hv
        by_cases hvs : v = sep
        · exact Or.inl hvs
        · right
          have hvE : v ∈ dom.erase sep := Finset.mem_erase.mpr ⟨hvs, hv⟩
          have hvU : v ∈ (Comps T (dom.erase sep)).biUnion id := by rw [comps_biUnion_eq]; exact hvE
          rw [Finset.mem_biUnion] at hvU
          obtain ⟨D, hD, hvD⟩ := hvU
          obtain ⟨c, hc, rfl⟩ := hcov D hD
          exact ⟨c, hc, hvD⟩
      refine ⟨φ, ?_, ?_, ?_, ?_⟩
      · intro v hv
        rcases hmem_dom v hv with rfl | ⟨c, hc, hvc⟩
        · rw [hφ_sep]; exact hVsep
        · rw [hφ_ch c hc v hvc]; exact (hφc c hc).1 v hvc
      · intro u hu w hw hadj
        rcases hmem_dom u hu with rfl | ⟨c1, hc1, hu1⟩ <;>
          rcases hmem_dom w hw with rfl | ⟨c2, hc2, hw2⟩
        · exact absurd hadj (T.loopless.irrefl _)
        · have hc_B := sepWF_bnd_iff c2 (hmem c2 hc2).2
          have hsep_B : u ∈ Bnd T c2.dom := by
            rw [Bnd, Finset.mem_filter]
            have hDc := (comps_mem_subConn (hmem c2 hc2).1).2
            exact ⟨Finset.mem_univ _, fun h => (Finset.mem_erase.mp (hDc h)).1 rfl, w, hw2, hadj.symm⟩
          rw [hφ_sep, hφ_ch c2 hc2 w hw2]
          rcases (hc_B u).mp hsep_B with hu0 | hu1
          · have hbv : bndVal b0 b1 u a0 a1 lv c2.b0 = lv := by simp [bndVal, ← hu0]
            exact okE_symm _ _ _ _ (hbv ▸ (hφc c2 hc2).2.2.1 w hw2 u hu0 hadj.symm)
          · have hbv : bndVal b0 b1 u a0 a1 lv c2.b1 = lv := by simp [bndVal, ← hu1]
            exact okE_symm _ _ _ _ (hbv ▸ (hφc c2 hc2).2.2.2 w hw2 u hu1 hadj.symm)
        · have hc_B := sepWF_bnd_iff c1 (hmem c1 hc1).2
          have hsep_B : w ∈ Bnd T c1.dom := by
            rw [Bnd, Finset.mem_filter]
            have hDc := (comps_mem_subConn (hmem c1 hc1).1).2
            exact ⟨Finset.mem_univ _, fun h => (Finset.mem_erase.mp (hDc h)).1 rfl, u, hu1, hadj⟩
          rw [hφ_ch c1 hc1 u hu1, hφ_sep]
          rcases (hc_B w).mp hsep_B with hw0 | hw1
          · have hbv : bndVal b0 b1 w a0 a1 lv c1.b0 = lv := by simp [bndVal, ← hw0]
            exact hbv ▸ (hφc c1 hc1).2.2.1 u hu1 w hw0 hadj
          · have hbv : bndVal b0 b1 w a0 a1 lv c1.b1 = lv := by simp [bndVal, ← hw1]
            exact hbv ▸ (hφc c1 hc1).2.2.2 u hu1 w hw1 hadj
        · have hc_eq : c1 = c2 := by
            by_contra hne
            have hD1 := (hmem c1 hc1).1
            have hDc2 := (comps_mem_subConn (hmem c2 hc2).1).2
            rw [Comps, Finset.mem_image] at hD1
            obtain ⟨r, hr, hr_eq⟩ := hD1
            have hw1 : w ∈ c1.dom := by
              rw [← hr_eq] at hu1 ⊢
              rw [← compIn_eq_of_mem hr hu1, CompIn, Finset.mem_filter]
              exact ⟨hDc2 hw2, SimpleGraph.Walk.cons hadj .nil, fun z hz => by
                simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl
                · exact (comps_mem_subConn (hmem c1 hc1).1).2 (hr_eq ▸ hu1)
                · exact hDc2 hw2⟩
            exact (Finset.disjoint_left.mp (hdisj_ch c1 hc1 c2 hc2 hne)) hw1 hw2
          subst hc_eq
          rw [hφ_ch c1 hc1 u hu1, hφ_ch c1 hc1 w hw2]
          exact (hφc c1 hc1).2.1 u hu1 w hw2 hadj
      · intro u hu b hb hadj
        rcases hmem_dom u hu with rfl | ⟨c, hc, huc⟩
        · rw [hφ_sep]; exact hb0_sep b hb hadj
        · have hc_B := sepWF_bnd_iff c (hmem c hc).2
          have hb_B : b ∈ Bnd T dom := (hB_iff b).mpr (Or.inl hb)
          have hb_ne_sep : b ≠ sep := fun h => (Finset.mem_filter.mp hb_B).2.1 (h ▸ hsep)
          have hDc := (comps_mem_subConn (hmem c hc).1).2
          have hb_not_c : b ∉ c.dom := fun h => (Finset.mem_filter.mp hb_B).2.1 (Finset.erase_subset _ _ (hDc h))
          have hb_cB : b ∈ Bnd T c.dom := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_not_c, u, huc, hadj⟩
          rw [hφ_ch c hc u huc]
          have hbv : bndVal b0 b1 sep a0 a1 lv (some b) = a0 := by simp [bndVal, hb_ne_sep, hb.symm]
          rcases (hc_B b).mp hb_cB with hb0' | hb1'
          · rw [hb0'] at hbv
            exact hbv ▸ (hφc c hc).2.2.1 u huc b hb0' hadj
          · rw [hb1'] at hbv
            exact hbv ▸ (hφc c hc).2.2.2 u huc b hb1' hadj
      · intro u hu b hb hadj
        rcases hmem_dom u hu with rfl | ⟨c, hc, huc⟩
        · rw [hφ_sep]; exact hb1_sep b hb hadj
        · have hc_B := sepWF_bnd_iff c (hmem c hc).2
          have hb_B : b ∈ Bnd T dom := (hB_iff b).mpr (Or.inr hb)
          have hb_ne_sep : b ≠ sep := fun h => (Finset.mem_filter.mp hb_B).2.1 (h ▸ hsep)
          have hb_ne_b0 : b0 ≠ some b := fun h0 => hB_ne b b h0 hb.symm rfl
          have hDc := (comps_mem_subConn (hmem c hc).1).2
          have hb_not_c : b ∉ c.dom := fun h => (Finset.mem_filter.mp hb_B).2.1 (Finset.erase_subset _ _ (hDc h))
          have hb_cB : b ∈ Bnd T c.dom := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_not_c, u, huc, hadj⟩
          rw [hφ_ch c hc u huc]
          have hbv : bndVal b0 b1 sep a0 a1 lv (some b) = a1 := by simp [bndVal, hb_ne_sep, hb_ne_b0]
          rcases (hc_B b).mp hb_cB with hb0' | hb1'
          · rw [hb0'] at hbv
            exact hbv ▸ (hφc c hc).2.2.1 u huc b hb0' hadj
          · rw [hb1'] at hbv
            exact hbv ▸ (hφc c hc).2.2.2 u huc b hb1' hadj

def CStep (g : PEqualNP.CircuitLowerBounds.Gate) (w : List Bool) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma foldl_cstep_length (gs : List PEqualNP.CircuitLowerBounds.Gate) (x : List Bool) :
    (gs.foldl (fun w g => CStep g w) x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (CStep g x), CStep, List.length_append, List.length_singleton]
    omega

lemma foldl_cstep_prefix (gs : List PEqualNP.CircuitLowerBounds.Gate) (x : List Bool) :
    ∃ suf, gs.foldl (fun w g => CStep g w) x = x ++ suf := by
  induction gs generalizing x with
  | nil => exact ⟨[], by simp⟩
  | cons g tl ih =>
    obtain ⟨suf, hsuf⟩ := ih (CStep g x)
    refine ⟨[g.op.eval (g.inputs.map fun i => x.getD i false)] ++ suf, ?_⟩
    rw [List.foldl_cons, hsuf, CStep, List.append_assoc]

lemma foldl_cstep_getD_prefix (gs1 gs2 : List PEqualNP.CircuitLowerBounds.Gate) (x : List Bool)
    {i : ℕ} (hi : i < x.length + gs1.length) :
    ((gs1 ++ gs2).foldl (fun w g => CStep g w) x).getD i false =
      (gs1.foldl (fun w g => CStep g w) x).getD i false := by
  rw [List.foldl_append]
  set w1 := gs1.foldl (fun w g => CStep g w) x
  obtain ⟨suf, hsuf⟩ := foldl_cstep_prefix gs2 w1
  rw [hsuf]
  have hw1 : i < w1.length := by rw [foldl_cstep_length]; exact hi
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hw1]

structure CState (n : ℕ) where
  gates : List PEqualNP.CircuitLowerBounds.Gate
  mono : ∀ g ∈ gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2
  rb : ∀ j < gates.length, ∀ i ∈ (gates.getD j ⟨.or, []⟩).inputs, i < n + j

def CState.toCircuit {n : ℕ} (st : CState n) (out : ℕ) : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨st.gates, out⟩

lemma CState.monotone2 {n : ℕ} (st : CState n) (out : ℕ) :
    PEqualNP.MetaComplexity.Monotone2 (st.toCircuit out) := by
  intro g hg
  have hm := st.mono g hg
  refine ⟨?_, hm.2⟩
  rcases hm.1 with h | h <;> simp [h]

lemma CState.readsBack {n : ℕ} (st : CState n) (out : ℕ) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n (st.toCircuit out) := by
  intro j hj i hi
  exact st.rb j hj i hi

def CState.empty (n : ℕ) : CState n :=
  ⟨[], fun _ h => by simp at h, fun j hj => by simp at hj⟩

def CState.emit {n : ℕ} (st : CState n) (op : PEqualNP.CircuitLowerBounds.GateOp)
    (inputs : List ℕ) (hop : op = .and ∨ op = .or) (hlen : inputs.length ≤ 2)
    (hrb : ∀ i ∈ inputs, i < n + st.gates.length) : CState n × ℕ :=
  let g : PEqualNP.CircuitLowerBounds.Gate := ⟨op, inputs⟩
  let st' : CState n :=
    ⟨st.gates ++ [g],
     fun x hx => by
       rw [List.mem_append, List.mem_singleton] at hx
       rcases hx with hx | rfl
       · exact st.mono x hx
       · exact ⟨hop, hlen⟩,
     fun j hj i hi => by
       rw [List.length_append, List.length_singleton] at hj
       by_cases hlt : j < st.gates.length
       · have heq : (st.gates ++ [g]).getD j ⟨.or, []⟩ = st.gates.getD j ⟨.or, []⟩ := by
           simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
         rw [heq] at hi
         exact st.rb j hlt i hi
       · have hj_eq : j = st.gates.length := by omega
         subst hj_eq
         have heq : (st.gates ++ [g]).getD st.gates.length ⟨.or, []⟩ = g := by
           simp only [List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
         rw [heq] at hi
         exact hrb i hi⟩
  (st', n + st.gates.length)

lemma CState.emit_prefix {n : ℕ} (st : CState n) (op inputs hop hlen hrb) :
    st.gates <+: (st.emit op inputs hop hlen hrb).1.gates :=
  ⟨[⟨op, inputs⟩], rfl⟩

lemma CState.emit_eval {n : ℕ} (st : CState n) (op : PEqualNP.CircuitLowerBounds.GateOp)
    (inputs : List ℕ) (hop : op = .and ∨ op = .or) (hlen : inputs.length ≤ 2)
    (hrb : ∀ i ∈ inputs, i < n + st.gates.length)
    (x : List Bool) (hx : x.length = n) :
    let p := st.emit op inputs hop hlen hrb
    ((p.1.toCircuit p.2).wires x).getD p.2 false =
      op.eval (inputs.map fun i => ((st.toCircuit 0).wires x).getD i false) := by
  dsimp only [CState.emit, CState.toCircuit, PEqualNP.CircuitLowerBounds.Circuit.wires]
  change ((st.gates ++ [({ op := op, inputs := inputs } : PEqualNP.CircuitLowerBounds.Gate)]).foldl
    (fun w g => CStep g w) x).getD (n + st.gates.length) false = _
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  set w := st.gates.foldl (fun w g => CStep g w) x
  have hwlen : w.length = n + st.gates.length := by rw [foldl_cstep_length, hx]
  dsimp only [CStep]
  simp only [List.getD_eq_getElem?_getD]
  rw [← hwlen, List.getElem?_concat_length]
  rfl

lemma CState.wire_stable {n : ℕ} {st1 st2 : CState n} (hpre : st1.gates <+: st2.gates)
    {w : ℕ} (hw : w < n + st1.gates.length) (x : List Bool) (hx : x.length = n) :
    ((st2.toCircuit w).wires x).getD w false = ((st1.toCircuit w).wires x).getD w false := by
  obtain ⟨suf, hsuf⟩ := hpre
  dsimp only [CState.toCircuit, PEqualNP.CircuitLowerBounds.Circuit.wires]
  change ((st2.gates).foldl (fun w g => CStep g w) x).getD w false =
    ((st1.gates).foldl (fun w g => CStep g w) x).getD w false
  rw [← hsuf]
  exact foldl_cstep_getD_prefix st1.gates suf x (by omega)

lemma prefix_trans {α : Type*} {a b c : List α} (h1 : a <+: b) (h2 : b <+: c) : a <+: c :=
  h1.trans h2

def emitAnd2 {n : ℕ} (st : CState n) (a b : ℕ)
    (ha : a < n + st.gates.length) (hb : b < n + st.gates.length) : CState n × ℕ :=
  st.emit .and [a, b] (Or.inl rfl) (by simp) (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption)

def emitOr2 {n : ℕ} (st : CState n) (a b : ℕ)
    (ha : a < n + st.gates.length) (hb : b < n + st.gates.length) : CState n × ℕ :=
  st.emit .or [a, b] (Or.inr rfl) (by simp) (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption)

lemma emitAnd2_eval {n : ℕ} (st : CState n) (a b : ℕ)
    (ha : a < n + st.gates.length) (hb : b < n + st.gates.length) (x : List Bool) (hx : x.length = n) :
    let p := emitAnd2 st a b ha hb
    ((p.1.toCircuit p.2).wires x).getD p.2 false =
      (((st.toCircuit 0).wires x).getD a false && ((st.toCircuit 0).wires x).getD b false) := by
  dsimp only [emitAnd2]
  rw [CState.emit_eval _ _ _ _ _ _ x hx]
  simp [PEqualNP.CircuitLowerBounds.GateOp.eval]

lemma emitOr2_eval {n : ℕ} (st : CState n) (a b : ℕ)
    (ha : a < n + st.gates.length) (hb : b < n + st.gates.length) (x : List Bool) (hx : x.length = n) :
    let p := emitOr2 st a b ha hb
    ((p.1.toCircuit p.2).wires x).getD p.2 false =
      (((st.toCircuit 0).wires x).getD a false || ((st.toCircuit 0).wires x).getD b false) := by
  dsimp only [emitOr2]
  rw [CState.emit_eval _ _ _ _ _ _ x hx]
  simp [PEqualNP.CircuitLowerBounds.GateOp.eval]

def wireAt {n : ℕ} (st : CState n) (w : ℕ) (x : List Bool) : Bool :=
  ((st.toCircuit 0).wires x).getD w false

lemma wireAt_eq_eval {n : ℕ} (st : CState n) (out w : ℕ) (x : List Bool) :
    ((st.toCircuit out).wires x).getD w false = wireAt st w x := rfl

lemma CState.wireAt_stable {n : ℕ} {st1 st2 : CState n} (hpre : st1.gates <+: st2.gates)
    {w : ℕ} (hw : w < n + st1.gates.length) (x : List Bool) (hx : x.length = n) :
    wireAt st2 w x = wireAt st1 w x :=
  CState.wire_stable hpre hw x hx

def emitTrue {n : ℕ} (st : CState n) : CState n × ℕ :=
  st.emit .and [] (Or.inl rfl) (by simp) (fun _ h => by simp at h)

def emitFalse {n : ℕ} (st : CState n) : CState n × ℕ :=
  st.emit .or [] (Or.inr rfl) (by simp) (fun _ h => by simp at h)

lemma emitTrue_eval {n : ℕ} (st : CState n) (x : List Bool) (hx : x.length = n) :
    let p := emitTrue st
    wireAt p.1 p.2 x = true := by
  dsimp only [emitTrue, wireAt]
  change (((st.emit .and [] (Or.inl rfl) (by simp) (fun _ h => by simp at h)).1.toCircuit
    (st.emit .and [] (Or.inl rfl) (by simp) (fun _ h => by simp at h)).2).wires x).getD _ false = true
  rw [CState.emit_eval _ _ _ _ _ _ x hx]
  simp [PEqualNP.CircuitLowerBounds.GateOp.eval]

lemma emitFalse_eval {n : ℕ} (st : CState n) (x : List Bool) (hx : x.length = n) :
    let p := emitFalse st
    wireAt p.1 p.2 x = false := by
  dsimp only [emitFalse, wireAt]
  change (((st.emit .or [] (Or.inr rfl) (by simp) (fun _ h => by simp at h)).1.toCircuit
    (st.emit .or [] (Or.inr rfl) (by simp) (fun _ h => by simp at h)).2).wires x).getD _ false = false
  rw [CState.emit_eval _ _ _ _ _ _ x hx]
  simp [PEqualNP.CircuitLowerBounds.GateOp.eval]

lemma emitAnd2_wireAt {n : ℕ} (st : CState n) (a b : ℕ)
    (ha : a < n + st.gates.length) (hb : b < n + st.gates.length) (x : List Bool) (hx : x.length = n) :
    let p := emitAnd2 st a b ha hb
    wireAt p.1 p.2 x = (wireAt st a x && wireAt st b x) :=
  emitAnd2_eval st a b ha hb x hx

lemma emitOr2_wireAt {n : ℕ} (st : CState n) (a b : ℕ)
    (ha : a < n + st.gates.length) (hb : b < n + st.gates.length) (x : List Bool) (hx : x.length = n) :
    let p := emitOr2 st a b ha hb
    wireAt p.1 p.2 x = (wireAt st a x || wireAt st b x) :=
  emitOr2_eval st a b ha hb x hx

lemma emitTrue_bound {n : ℕ} (st : CState n) :
    st.gates <+: (emitTrue st).1.gates ∧
    (emitTrue st).2 < n + (emitTrue st).1.gates.length ∧
    (emitTrue st).1.gates.length = st.gates.length + 1 := by
  refine ⟨CState.emit_prefix _ _ _ _ _ _, ?_, ?_⟩
  · simp [emitTrue, CState.emit]
  · simp [emitTrue, CState.emit]

lemma emitFalse_bound {n : ℕ} (st : CState n) :
    st.gates <+: (emitFalse st).1.gates ∧
    (emitFalse st).2 < n + (emitFalse st).1.gates.length ∧
    (emitFalse st).1.gates.length = st.gates.length + 1 := by
  refine ⟨CState.emit_prefix _ _ _ _ _ _, ?_, ?_⟩
  · simp [emitFalse, CState.emit]
  · simp [emitFalse, CState.emit]

lemma emitAnd2_bound {n : ℕ} (st : CState n) (a b : ℕ)
    (ha : a < n + st.gates.length) (hb : b < n + st.gates.length) :
    st.gates <+: (emitAnd2 st a b ha hb).1.gates ∧
    (emitAnd2 st a b ha hb).2 < n + (emitAnd2 st a b ha hb).1.gates.length ∧
    (emitAnd2 st a b ha hb).1.gates.length = st.gates.length + 1 := by
  refine ⟨CState.emit_prefix _ _ _ _ _ _, ?_, ?_⟩
  · simp [emitAnd2, CState.emit]
  · simp [emitAnd2, CState.emit]

lemma emitOr2_bound {n : ℕ} (st : CState n) (a b : ℕ)
    (ha : a < n + st.gates.length) (hb : b < n + st.gates.length) :
    st.gates <+: (emitOr2 st a b ha hb).1.gates ∧
    (emitOr2 st a b ha hb).2 < n + (emitOr2 st a b ha hb).1.gates.length ∧
    (emitOr2 st a b ha hb).1.gates.length = st.gates.length + 1 := by
  refine ⟨CState.emit_prefix _ _ _ _ _ _, ?_, ?_⟩
  · simp [emitOr2, CState.emit]
  · simp [emitOr2, CState.emit]

def emitAndList {n : ℕ} :
    ∀ (st : CState n) (acc : ℕ) (hacc : acc < n + st.gates.length)
      (ws : List ℕ) (hws : ∀ w ∈ ws, w < n + st.gates.length), CState n × ℕ
  | st, acc, _, [], _ => (st, acc)
  | st, acc, hacc, w :: tl, hws =>
    let p := emitAnd2 st acc w hacc (hws w (by simp))
    have hpre := (emitAnd2_bound st acc w hacc (hws w (by simp))).1
    have hp_w := (emitAnd2_bound st acc w hacc (hws w (by simp))).2.1
    have hlen : st.gates.length ≤ p.1.gates.length := hpre.length_le
    emitAndList p.1 p.2 hp_w tl (fun z hz => by have := hws z (by simp [hz]); omega)

lemma emitAndList_bound {n : ℕ} (st : CState n) (acc : ℕ) (hacc : acc < n + st.gates.length)
    (ws : List ℕ) (hws : ∀ w ∈ ws, w < n + st.gates.length) :
    st.gates <+: (emitAndList st acc hacc ws hws).1.gates ∧
    (emitAndList st acc hacc ws hws).2 < n + (emitAndList st acc hacc ws hws).1.gates.length ∧
    (emitAndList st acc hacc ws hws).1.gates.length = st.gates.length + ws.length := by
  induction ws generalizing st acc with
  | nil => exact ⟨List.prefix_rfl, hacc, by simp [emitAndList]⟩
  | cons w tl ih =>
    dsimp only [emitAndList]
    have hb := emitAnd2_bound st acc w hacc (hws w (by simp))
    set p := emitAnd2 st acc w hacc (hws w (by simp))
    have hlen : st.gates.length ≤ p.1.gates.length := hb.1.length_le
    have hws' : ∀ z ∈ tl, z < n + p.1.gates.length := fun z hz => by have := hws z (by simp [hz]); omega
    have hih := ih p.1 p.2 hb.2.1 hws'
    refine ⟨prefix_trans hb.1 hih.1, hih.2.1, ?_⟩
    rw [hih.2.2, hb.2.2, List.length_cons]
    omega

lemma emitAndList_eval {n : ℕ} (st : CState n) (acc : ℕ) (hacc : acc < n + st.gates.length)
    (ws : List ℕ) (hws : ∀ w ∈ ws, w < n + st.gates.length) (x : List Bool) (hx : x.length = n) :
    wireAt (emitAndList st acc hacc ws hws).1 (emitAndList st acc hacc ws hws).2 x = true ↔
      (wireAt st acc x = true ∧ ∀ w ∈ ws, wireAt st w x = true) := by
  induction ws generalizing st acc with
  | nil => simp [emitAndList]
  | cons w tl ih =>
    dsimp only [emitAndList]
    have hb := emitAnd2_bound st acc w hacc (hws w (by simp))
    set p := emitAnd2 st acc w hacc (hws w (by simp))
    have hlen : st.gates.length ≤ p.1.gates.length := hb.1.length_le
    have hws' : ∀ z ∈ tl, z < n + p.1.gates.length := fun z hz => by have := hws z (by simp [hz]); omega
    rw [ih p.1 p.2 hb.2.1 hws']
    have hev := emitAnd2_wireAt st acc w hacc (hws w (by simp)) x hx
    dsimp only at hev
    rw [hev, Bool.and_eq_true]
    have hstab : ∀ z ∈ tl, wireAt p.1 z x = wireAt st z x :=
      fun z hz => CState.wireAt_stable hb.1 (hws z (by simp [hz])) x hx
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun z hz => ?_⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hztl
      · exact h2
      · rw [← hstab z hztl]; exact h3 z hztl
    · rintro ⟨h1, hall⟩
      refine ⟨⟨h1, hall w (by simp)⟩, fun z hz => ?_⟩
      rw [hstab z hz]; exact hall z (by simp [hz])

def emitOrList {n : ℕ} :
    ∀ (st : CState n) (acc : ℕ) (hacc : acc < n + st.gates.length)
      (ws : List ℕ) (hws : ∀ w ∈ ws, w < n + st.gates.length), CState n × ℕ
  | st, acc, _, [], _ => (st, acc)
  | st, acc, hacc, w :: tl, hws =>
    let p := emitOr2 st acc w hacc (hws w (by simp))
    have hpre := (emitOr2_bound st acc w hacc (hws w (by simp))).1
    have hp_w := (emitOr2_bound st acc w hacc (hws w (by simp))).2.1
    have hlen : st.gates.length ≤ p.1.gates.length := hpre.length_le
    emitOrList p.1 p.2 hp_w tl (fun z hz => by have := hws z (by simp [hz]); omega)

lemma emitOrList_bound {n : ℕ} (st : CState n) (acc : ℕ) (hacc : acc < n + st.gates.length)
    (ws : List ℕ) (hws : ∀ w ∈ ws, w < n + st.gates.length) :
    st.gates <+: (emitOrList st acc hacc ws hws).1.gates ∧
    (emitOrList st acc hacc ws hws).2 < n + (emitOrList st acc hacc ws hws).1.gates.length ∧
    (emitOrList st acc hacc ws hws).1.gates.length = st.gates.length + ws.length := by
  induction ws generalizing st acc with
  | nil => exact ⟨List.prefix_rfl, hacc, by simp [emitOrList]⟩
  | cons w tl ih =>
    dsimp only [emitOrList]
    have hb := emitOr2_bound st acc w hacc (hws w (by simp))
    set p := emitOr2 st acc w hacc (hws w (by simp))
    have hlen : st.gates.length ≤ p.1.gates.length := hb.1.length_le
    have hws' : ∀ z ∈ tl, z < n + p.1.gates.length := fun z hz => by have := hws z (by simp [hz]); omega
    have hih := ih p.1 p.2 hb.2.1 hws'
    refine ⟨prefix_trans hb.1 hih.1, hih.2.1, ?_⟩
    rw [hih.2.2, hb.2.2, List.length_cons]
    omega

lemma emitOrList_eval {n : ℕ} (st : CState n) (acc : ℕ) (hacc : acc < n + st.gates.length)
    (ws : List ℕ) (hws : ∀ w ∈ ws, w < n + st.gates.length) (x : List Bool) (hx : x.length = n) :
    wireAt (emitOrList st acc hacc ws hws).1 (emitOrList st acc hacc ws hws).2 x = true ↔
      (wireAt st acc x = true ∨ ∃ w ∈ ws, wireAt st w x = true) := by
  induction ws generalizing st acc with
  | nil => simp [emitOrList]
  | cons w tl ih =>
    dsimp only [emitOrList]
    have hb := emitOr2_bound st acc w hacc (hws w (by simp))
    set p := emitOr2 st acc w hacc (hws w (by simp))
    have hlen : st.gates.length ≤ p.1.gates.length := hb.1.length_le
    have hws' : ∀ z ∈ tl, z < n + p.1.gates.length := fun z hz => by have := hws z (by simp [hz]); omega
    rw [ih p.1 p.2 hb.2.1 hws']
    have hev := emitOr2_wireAt st acc w hacc (hws w (by simp)) x hx
    dsimp only at hev
    rw [hev, Bool.or_eq_true]
    have hstab : ∀ z ∈ tl, wireAt p.1 z x = wireAt st z x :=
      fun z hz => CState.wireAt_stable hb.1 (hws z (by simp [hz])) x hx
    constructor
    · rintro (⟨h1 | h2⟩ | ⟨z, hztl, hz⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨w, by simp, h2⟩
      · exact Or.inr ⟨z, by simp [hztl], by rwa [← hstab z hztl]⟩
    · rintro (h1 | ⟨z, hz, hzw⟩)
      · exact Or.inl (Or.inl h1)
      · simp only [List.mem_cons] at hz
        rcases hz with rfl | hztl
        · exact Or.inl (Or.inr hzw)
        · exact Or.inr ⟨z, hztl, by rwa [hstab z hztl]⟩

inductive ATree where
  | leaf (idx w : ℕ)
  | node (lo mid hi w : ℕ) (l r : ATree)

def ATree.root : ATree → ℕ
  | .leaf _ w => w
  | .node _ _ _ w _ _ => w

def ATree.depth : ATree → ℕ
  | .leaf _ _ => 0
  | .node _ _ _ _ l r => 1 + max l.depth r.depth

def ATree.leafWire : ATree → ℕ → ℕ
  | .leaf _ w => fun _ => w
  | .node _ mid _ _ l r => fun j => if j < mid then l.leafWire j else r.leafWire j

def ATree.WF (n stLen : ℕ) : ℕ → ℕ → ATree → Prop
  | lo, hi, .leaf idx w => lo + 1 = hi ∧ idx = lo ∧ w < n + stLen
  | lo, hi, .node lo' mid hi' w l r =>
    lo' = lo ∧ hi' = hi ∧ lo < mid ∧ mid < hi ∧ w < n + stLen ∧
    l.WF n stLen lo mid ∧ r.WF n stLen mid hi

lemma ATree.wf_mono {n s1 s2 : ℕ} (hs : s1 ≤ s2) :
    ∀ {lo hi t}, ATree.WF n s1 lo hi t → ATree.WF n s2 lo hi t
  | lo, hi, .leaf idx w, h => ⟨h.1, h.2.1, by have := h.2.2; omega⟩
  | lo, hi, .node lo' mid hi' w l r, h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by have := h.2.2.2.2.1; omega,
     wf_mono hs h.2.2.2.2.2.1, wf_mono hs h.2.2.2.2.2.2⟩

lemma ATree.wf_rt_lt {n stLen : ℕ} :
    ∀ {lo hi t}, ATree.WF n stLen lo hi t → t.root < n + stLen
  | _, _, .leaf _ _, h => h.2.2
  | _, _, .node _ _ _ _ _ _, h => h.2.2.2.2.1

lemma ATree.wf_leafWire_lt {n stLen : ℕ} :
    ∀ {lo hi t}, ATree.WF n stLen lo hi t → ∀ j, lo ≤ j → j < hi → t.leafWire j < n + stLen
  | _, _, .leaf _ _, h, j, _, _ => h.2.2
  | _, _, .node _ mid _ _ l r, h, j, hlo, hhi => by
    dsimp only [ATree.leafWire]
    split_ifs with hj
    · exact wf_leafWire_lt h.2.2.2.2.2.1 j hlo hj
    · exact wf_leafWire_lt h.2.2.2.2.2.2 j (by omega) hhi

def ATree.Valid {n : ℕ} (st : CState n) : ℕ → ℕ → ATree → Prop
  | lo, hi, .leaf idx w => lo + 1 = hi ∧ idx = lo ∧ w < n + st.gates.length
  | lo, hi, .node lo' mid hi' w l r =>
    lo' = lo ∧ hi' = hi ∧ lo < mid ∧ mid < hi ∧ w < n + st.gates.length ∧
    l.Valid st lo mid ∧ r.Valid st mid hi ∧
    ∀ x : List Bool, x.length = n → (wireAt st w x = true ↔ wireAt st l.root x = true ∧ wireAt st r.root x = true)

lemma ATree.valid_wf {n : ℕ} {st : CState n} :
    ∀ {lo hi t}, ATree.Valid st lo hi t → ATree.WF n st.gates.length lo hi t
  | _, _, .leaf _ _, h => h
  | _, _, .node _ _ _ _ _ _, h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, valid_wf h.2.2.2.2.2.1, valid_wf h.2.2.2.2.2.2.1⟩

lemma ATree.valid_mono {n : ℕ} {st1 st2 : CState n} (hpre : st1.gates <+: st2.gates) :
    ∀ {lo hi t}, ATree.Valid st1 lo hi t → ATree.Valid st2 lo hi t
  | _, _, .leaf _ _, h => ⟨h.1, h.2.1, by have := hpre.length_le; have := h.2.2; omega⟩
  | _, _, .node _ _ _ w l r, h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by have := hpre.length_le; have := h.2.2.2.2.1; omega,
     valid_mono hpre h.2.2.2.2.2.1, valid_mono hpre h.2.2.2.2.2.2.1, fun x hx => by
       have hl := wf_rt_lt (valid_wf h.2.2.2.2.2.1)
       have hr := wf_rt_lt (valid_wf h.2.2.2.2.2.2.1)
       rw [CState.wireAt_stable hpre h.2.2.2.2.1 x hx,
         CState.wireAt_stable hpre hl x hx,
         CState.wireAt_stable hpre hr x hx]
       exact h.2.2.2.2.2.2.2 x hx⟩

lemma ATree.valid_eval {n : ℕ} {st : CState n} :
    ∀ {lo hi t}, ATree.Valid st lo hi t → ∀ x : List Bool, x.length = n →
      (wireAt st t.root x = true ↔ ∀ j, lo ≤ j → j < hi → wireAt st (t.leafWire j) x = true)
  | lo, hi, .leaf idx w, h, x, hx => by
    simp only [ATree.root, ATree.leafWire]
    have h1 : lo + 1 = hi := h.1
    exact ⟨fun hw j hlo hhi => by exact hw,
      fun hall => hall lo (le_refl _) (by omega)⟩
  | lo, hi, .node _ mid _ w l r, h, x, hx => by
    simp only [ATree.root, ATree.leafWire]
    rw [h.2.2.2.2.2.2.2 x hx, valid_eval h.2.2.2.2.2.1 x hx, valid_eval h.2.2.2.2.2.2.1 x hx]
    have hmid_lo := h.2.2.1
    have hmid_hi := h.2.2.2.1
    constructor
    · rintro ⟨hL, hR⟩ j hlo hhi
      split_ifs with hjm
      · exact hL j hlo hjm
      · exact hR j (by omega) hhi
    · intro hall
      refine ⟨fun j hlo hjm => ?_, fun j hjm hhi => ?_⟩
      · have := hall j hlo (by omega); rwa [if_pos hjm] at this
      · have hnot : ¬ j < mid := by omega
        have := hall j (by omega) hhi; rwa [if_neg hnot] at this

def buildATreeAux (m : ℕ) :
    ∀ {n : ℕ} (st : CState n) (f : ℕ → ℕ) (lo hi : ℕ),
      lo < hi → hi - lo ≤ m → (∀ j, lo ≤ j → j < hi → f j < n + st.gates.length) →
      { p : CState n × ATree //
        st.gates <+: p.1.gates ∧
        ATree.Valid p.1 lo hi p.2 ∧
        (∀ j, lo ≤ j → j < hi → p.2.leafWire j = f j) ∧
        p.1.gates.length ≤ st.gates.length + (hi - lo - 1) ∧
        p.2.depth ≤ Nat.log2 (hi - lo - 1) + (if hi - lo ≤ 1 then 0 else 1) } := by
  induction m with
  | zero => intro _ _ _ _ _ hlt hle _; omega
  | succ m' ih =>
    intro n st f lo hi hlt hm hf
    by_cases h1 : hi = lo + 1
    · refine ⟨(st, .leaf lo (f lo)), List.prefix_rfl, ⟨h1.symm, rfl, hf lo (le_refl _) (by omega)⟩,
        fun j hj1 hj2 => by dsimp only [ATree.leafWire]; congr 1; omega, by simp, by simp [ATree.depth, h1]⟩
    · have h2 : lo + 1 < hi := by omega
      let mid := (lo + hi) / 2
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      have hl_m : mid - lo ≤ m' := by omega
      have hr_m : hi - mid ≤ m' := by omega
      let resL := ih st f lo mid hmid_lo hl_m (fun j hlo hhi => hf j hlo (by omega))
      have hfR : ∀ j, mid ≤ j → j < hi → f j < n + resL.1.1.gates.length := by
        intro j hlo hhi
        have := hf j (by omega) hhi
        have := resL.2.1.length_le
        omega
      let resR := ih resL.1.1 f mid hi hmid_hi hr_m hfR
      have hL_valid := ATree.valid_mono resR.2.1 resL.2.2.1
      have hR_valid := resR.2.2.1
      let pAnd := emitAnd2 resR.1.1 resL.1.2.root resR.1.2.root
        (ATree.wf_rt_lt (ATree.valid_wf hL_valid)) (ATree.wf_rt_lt (ATree.valid_wf hR_valid))
      have hb := emitAnd2_bound resR.1.1 resL.1.2.root resR.1.2.root
        (ATree.wf_rt_lt (ATree.valid_wf hL_valid)) (ATree.wf_rt_lt (ATree.valid_wf hR_valid))
      have hL_valid' := ATree.valid_mono hb.1 hL_valid
      have hR_valid' := ATree.valid_mono hb.1 hR_valid
      refine ⟨(pAnd.1, .node lo mid hi pAnd.2 resL.1.2 resR.1.2),
        prefix_trans resL.2.1 (prefix_trans resR.2.1 hb.1),
        ⟨rfl, rfl, hmid_lo, hmid_hi, hb.2.1, hL_valid', hR_valid', fun x hx => ?_⟩,
        ?_, ?_, ?_⟩
      · have hev := emitAnd2_wireAt resR.1.1 resL.1.2.root resR.1.2.root
          (ATree.wf_rt_lt (ATree.valid_wf hL_valid)) (ATree.wf_rt_lt (ATree.valid_wf hR_valid)) x hx
        change wireAt pAnd.1 pAnd.2 x = _ at hev
        rw [hev, Bool.and_eq_true,
          CState.wireAt_stable hb.1 (ATree.wf_rt_lt (ATree.valid_wf hL_valid)) x hx,
          CState.wireAt_stable hb.1 (ATree.wf_rt_lt (ATree.valid_wf hR_valid)) x hx]
      · intro j hlo hhi
        by_cases hjm : j < mid
        · simp only [ATree.leafWire, if_pos hjm]
          exact resL.2.2.2.1 j hlo hjm
        · simp only [ATree.leafWire, if_neg hjm]
          exact resR.2.2.2.1 j (Nat.le_of_not_lt hjm) hhi
      · have g1 := resL.2.2.2.2.1
        have g2 := resR.2.2.2.2.1
        have g3 := hb.2.2
        dsimp only [pAnd, mid] at g1 g2 g3 ⊢
        omega
      · simp only [ATree.depth]
        have hnot1 : ¬ hi - lo ≤ 1 := by omega
        rw [if_neg hnot1]
        have dL := resL.2.2.2.2.2
        have dR := resR.2.2.2.2.2
        have hsubL : mid - lo - 1 ≤ (hi - lo - 1) / 2 := by omega
        have hsubR : hi - mid - 1 ≤ (hi - lo - 1) / 2 := by omega
        have hlogL := nat_log2_mono hsubL
        have hlogR := nat_log2_mono hsubR
        by_cases h3 : hi - lo = 2
        · have hlz : mid - lo - 1 = 0 := by omega
          have hrz : hi - mid - 1 = 0 := by omega
          have hl1 : mid - lo ≤ 1 := by omega
          have hr1 : hi - mid ≤ 1 := by omega
          have hdL : resL.1.2.depth ≤ 0 := by simpa [hlz, hl1] using dL
          have hdR : resR.1.2.depth ≤ 0 := by simpa [hrz, hr1] using dR
          omega
        · have hge2 : 2 ≤ hi - lo - 1 := by omega
          have hlog_step : Nat.log2 ((hi - lo - 1) / 2) + 1 = Nat.log2 (hi - lo - 1) := by
            conv_rhs => rw [Nat.log2_def, if_pos hge2]
          have h01 : (if mid - lo ≤ 1 then 0 else 1) ≤ 1 := by split_ifs <;> omega
          have h02 : (if hi - mid ≤ 1 then 0 else 1) ≤ 1 := by split_ifs <;> omega
          omega

def updateATree {n : ℕ} :
    ∀ (st : CState n) (t : ATree) (lo hi : ℕ),
      ATree.Valid st lo hi t → ∀ (idx new_w : ℕ), new_w < n + st.gates.length →
      { p : CState n × ATree //
        st.gates <+: p.1.gates ∧
        ATree.Valid p.1 lo hi p.2 ∧
        p.2.depth = t.depth ∧
        (∀ j, lo ≤ j → j < hi → p.2.leafWire j = if j = idx then new_w else t.leafWire j) ∧
        p.1.gates.length ≤ st.gates.length + t.depth }
  | st, .leaf i w, lo, hi, hv, idx, new_w, hnw =>
    if hidx : lo = idx then
      ⟨(st, .leaf i new_w), List.prefix_rfl, ⟨hv.1, hv.2.1, hnw⟩, rfl,
        fun j hlo hhi => by
          have h1 : lo + 1 = hi := hv.1
          have : j = lo := by omega
          simp [ATree.leafWire, hidx, this],
        by simp [ATree.depth]⟩
    else
      ⟨(st, .leaf i w), List.prefix_rfl, hv, rfl,
        fun j hlo hhi => by
          have h1 : lo + 1 = hi := hv.1
          have : j = lo := by omega
          have hj_ne : j ≠ idx := by omega
          simp [ATree.leafWire, hj_ne],
        by simp [ATree.depth]⟩
  | st, .node lo' mid hi' w l r, lo, hi, hv, idx, new_w, hnw =>
    if hout : idx < lo ∨ hi ≤ idx then
      ⟨(st, .node lo' mid hi' w l r), List.prefix_rfl, hv, rfl,
        fun j hlo hhi => by
          have hne : j ≠ idx := by omega
          simp [hne],
        by simp [ATree.depth]⟩
    else
      have hlo_eq : lo' = lo := hv.1
      have hhi_eq : hi' = hi := hv.2.1
      have hmid_lo : lo < mid := hv.2.2.1
      have hmid_hi : mid < hi := hv.2.2.2.1
      have hvalL := hv.2.2.2.2.2.1
      have hvalR := hv.2.2.2.2.2.2.1
      if hleft : idx < mid then
        let resL := updateATree st l lo mid hvalL idx new_w hnw
        have hL' := resL.2.2.1
        have hR' := ATree.valid_mono resL.2.1 hvalR
        let pAnd := emitAnd2 resL.1.1 resL.1.2.root r.root
          (ATree.wf_rt_lt (ATree.valid_wf hL')) (ATree.wf_rt_lt (ATree.valid_wf hR'))
        have hb := emitAnd2_bound resL.1.1 resL.1.2.root r.root
          (ATree.wf_rt_lt (ATree.valid_wf hL')) (ATree.wf_rt_lt (ATree.valid_wf hR'))
        ⟨(pAnd.1, .node lo mid hi pAnd.2 resL.1.2 r),
          prefix_trans resL.2.1 hb.1,
          ⟨rfl, rfl, hmid_lo, hmid_hi, hb.2.1, ATree.valid_mono hb.1 hL', ATree.valid_mono hb.1 hR',
            fun x hx => by
              have hev := emitAnd2_wireAt resL.1.1 resL.1.2.root r.root
                (ATree.wf_rt_lt (ATree.valid_wf hL')) (ATree.wf_rt_lt (ATree.valid_wf hR')) x hx
              change wireAt pAnd.1 pAnd.2 x = _ at hev
              rw [hev, Bool.and_eq_true,
                CState.wireAt_stable hb.1 (ATree.wf_rt_lt (ATree.valid_wf hL')) x hx,
                CState.wireAt_stable hb.1 (ATree.wf_rt_lt (ATree.valid_wf hR')) x hx]⟩,
          by simp [ATree.depth, resL.2.2.2.1],
          fun j hlo hhi => by
            simp only [ATree.leafWire]
            by_cases hjm : j < mid
            · rw [if_pos hjm, if_pos hjm]; exact resL.2.2.2.2.1 j hlo hjm
            · rw [if_neg hjm, if_neg hjm, if_neg (by omega)],
          by
            have g1 := resL.2.2.2.2.2
            have g2 := hb.2.2
            dsimp only [pAnd] at g2 ⊢
            simp only [ATree.depth]
            omega⟩
      else
        let resR := updateATree st r mid hi hvalR idx new_w hnw
        have hL' := ATree.valid_mono resR.2.1 hvalL
        have hR' := resR.2.2.1
        let pAnd := emitAnd2 resR.1.1 l.root resR.1.2.root
          (ATree.wf_rt_lt (ATree.valid_wf hL')) (ATree.wf_rt_lt (ATree.valid_wf hR'))
        have hb := emitAnd2_bound resR.1.1 l.root resR.1.2.root
          (ATree.wf_rt_lt (ATree.valid_wf hL')) (ATree.wf_rt_lt (ATree.valid_wf hR'))
        ⟨(pAnd.1, .node lo mid hi pAnd.2 l resR.1.2),
          prefix_trans resR.2.1 hb.1,
          ⟨rfl, rfl, hmid_lo, hmid_hi, hb.2.1, ATree.valid_mono hb.1 hL', ATree.valid_mono hb.1 hR',
            fun x hx => by
              have hev := emitAnd2_wireAt resR.1.1 l.root resR.1.2.root
                (ATree.wf_rt_lt (ATree.valid_wf hL')) (ATree.wf_rt_lt (ATree.valid_wf hR')) x hx
              change wireAt pAnd.1 pAnd.2 x = _ at hev
              rw [hev, Bool.and_eq_true,
                CState.wireAt_stable hb.1 (ATree.wf_rt_lt (ATree.valid_wf hL')) x hx,
                CState.wireAt_stable hb.1 (ATree.wf_rt_lt (ATree.valid_wf hR')) x hx]⟩,
          by simp [ATree.depth, resR.2.2.2.1],
          fun j hlo hhi => by
            simp only [ATree.leafWire]
            by_cases hjm : j < mid
            · rw [if_pos hjm, if_pos hjm, if_neg (by omega)]
            · rw [if_neg hjm, if_neg hjm]; exact resR.2.2.2.2.1 j (by omega) hhi,
          by
            have g1 := resR.2.2.2.2.2
            have g2 := hb.2.2
            dsimp only [pAnd] at g2 ⊢
            simp only [ATree.depth]
            omega⟩

inductive SepEvalTree (V : Type) where
  | node (sep : V) (b0 b1 : Option V) (dom : Finset V)
      (tab : Fin 9 → Fin 9 → ℕ) (children : List (SepEvalTree V)) : SepEvalTree V

def SepEvalTree.sep {V : Type} : SepEvalTree V → V
  | .node s _ _ _ _ _ => s

def SepEvalTree.b0 {V : Type} : SepEvalTree V → Option V
  | .node _ b0 _ _ _ _ => b0

def SepEvalTree.b1 {V : Type} : SepEvalTree V → Option V
  | .node _ _ b1 _ _ _ => b1

def SepEvalTree.dom {V : Type} : SepEvalTree V → Finset V
  | .node _ _ _ d _ _ => d

def SepEvalTree.tab {V : Type} : SepEvalTree V → Fin 9 → Fin 9 → ℕ
  | .node _ _ _ _ tb _ => tb

def SepEvalTree.children {V : Type} : SepEvalTree V → List (SepEvalTree V)
  | .node _ _ _ _ _ cs => cs

def SepEvalTree.toSep {V : Type} : SepEvalTree V → SepTree V
  | .node s b0 b1 d _ cs => .node s b0 b1 d (cs.map SepEvalTree.toSep)

lemma SepEvalTree.toSep_dom {V : Type} : ∀ c : SepEvalTree V, c.toSep.dom = c.dom
  | .node _ _ _ _ _ _ => by simp [SepEvalTree.toSep, SepTree.dom, SepEvalTree.dom]

lemma SepEvalTree.toSep_b0 {V : Type} : ∀ c : SepEvalTree V, c.toSep.b0 = c.b0
  | .node _ _ _ _ _ _ => by simp [SepEvalTree.toSep, SepTree.b0, SepEvalTree.b0]

lemma SepEvalTree.toSep_b1 {V : Type} : ∀ c : SepEvalTree V, c.toSep.b1 = c.b1
  | .node _ _ _ _ _ _ => by simp [SepEvalTree.toSep, SepTree.b1, SepEvalTree.b1]

def SepEvalTree.Valid {n : ℕ} {V : Type} [Fintype V] (st : CState n) (T : SimpleGraph V)
    (okE : V → V → Fin 9 → Fin 9 → Prop) (vWire : V → Fin 9 → ℕ) : SepEvalTree V → Prop
  | .node sep b0 b1 dom tab children =>
    SepWF T (.node sep b0 b1 dom (children.map SepEvalTree.toSep)) ∧
    (∀ a0 a1, tab a0 a1 < n + st.gates.length) ∧
    (∀ c ∈ children, c.Valid st T okE vWire) ∧
    (∀ (x : List Bool) (okV : V → Fin 9 → Prop),
      x.length = n →
      (∀ v ∈ dom, ∀ lv, wireAt st (vWire v lv) x = true ↔ okV v lv) →
      ∀ a0 a1, wireAt st (tab a0 a1) x = true ↔ ValidDom T okV okE dom b0 b1 a0 a1)

lemma SepEvalTree.valid_wf {n : ℕ} {V : Type} [Fintype V] {st : CState n} {T : SimpleGraph V}
    {okE : V → V → Fin 9 → Fin 9 → Prop} {vWire : V → Fin 9 → ℕ} :
    ∀ t : SepEvalTree V, t.Valid st T okE vWire → SepWF T t.toSep
  | .node _ _ _ _ _ _, h => by unfold SepEvalTree.Valid at h; simpa [SepEvalTree.toSep] using h.1

lemma SepEvalTree.valid_tab_lt {n : ℕ} {V : Type} [Fintype V] {st : CState n} {T : SimpleGraph V}
    {okE : V → V → Fin 9 → Fin 9 → Prop} {vWire : V → Fin 9 → ℕ} :
    ∀ t : SepEvalTree V, t.Valid st T okE vWire → ∀ a0 a1, t.tab a0 a1 < n + st.gates.length
  | .node _ _ _ _ _ _, h => by unfold SepEvalTree.Valid at h; exact h.2.1

lemma SepEvalTree.valid_mono {n : ℕ} {V : Type} [Fintype V] {st1 st2 : CState n}
    (hpre : st1.gates <+: st2.gates) {T : SimpleGraph V}
    {okE : V → V → Fin 9 → Fin 9 → Prop} {vWire : V → Fin 9 → ℕ}
    (hvW : ∀ v lv, vWire v lv < n + st1.gates.length) :
    ∀ t : SepEvalTree V, t.Valid st1 T okE vWire → t.Valid st2 T okE vWire
  | .node sep b0 b1 dom tab cs, h => by
    unfold SepEvalTree.Valid at h ⊢
    refine ⟨h.1, fun a0 a1 => by have := h.2.1 a0 a1; have := hpre.length_le; omega,
      fun c hc => valid_mono hpre hvW c (h.2.2.1 c hc), fun x okV hx hmatch a0 a1 => ?_⟩
    have hmatch1 : ∀ v ∈ dom, ∀ lv, wireAt st1 (vWire v lv) x = true ↔ okV v lv := by
      intro v hv lv
      rw [← CState.wireAt_stable hpre (hvW v lv) x hx]
      exact hmatch v hv lv
    rw [CState.wireAt_stable hpre (h.2.1 a0 a1) x hx]
    exact h.2.2.2 x okV hx hmatch1 a0 a1

lemma SepEvalTree.valid_replace_vWire {n : ℕ} {V : Type} [Fintype V] {st : CState n}
    {T : SimpleGraph V} {okE : V → V → Fin 9 → Fin 9 → Prop}
    {vWire1 vWire2 : V → Fin 9 → ℕ} :
    ∀ t : SepEvalTree V,
      (∀ v ∈ t.dom, vWire1 v = vWire2 v) →
      t.Valid st T okE vWire1 → t.Valid st T okE vWire2
  | .node sep b0 b1 dom tab cs, heq, h => by
    unfold SepEvalTree.Valid at h ⊢
    refine ⟨h.1, h.2.1, fun c hc => ?_, fun x okV hx hmatch a0 a1 => ?_⟩
    · apply valid_replace_vWire c _ (h.2.2.1 c hc)
      intro v hv
      have hwf := h.1
      unfold SepWF at hwf
      have hc_sub : c.dom ⊆ dom := by
        have hm := hwf.2.2.2.2.2.2.1 c.toSep (List.mem_map.mpr ⟨c, hc, rfl⟩)
        rw [SepEvalTree.toSep_dom] at hm
        exact (comps_mem_subConn hm.1).2.trans (Finset.erase_subset _ _)
      exact heq v (hc_sub hv)
    · apply h.2.2.2 x okV hx _ a0 a1
      intro v hv lv
      rw [heq v hv]
      exact hmatch v hv lv

noncomputable def emitSepLVList {n : ℕ} {V : Type}
    (st : CState n) (falseW : ℕ) (hf : falseW < n + st.gates.length)
    (T : SimpleGraph V) (okE : V → V → Fin 9 → Fin 9 → Prop)
    (sep : V) (b0 b1 : Option V)
    (sepW : Fin 9 → ℕ) (hsepW : ∀ lv, sepW lv < n + st.gates.length)
    (cs : List (SepEvalTree V)) (hcsW : ∀ c ∈ cs, ∀ x y, c.tab x y < n + st.gates.length)
    (a0 a1 : Fin 9) :
    ∀ (l : List (Fin 9)) (acc : ℕ), acc < n + st.gates.length →
      { p : CState n × ℕ //
        st.gates <+: p.1.gates ∧
        p.2 < n + p.1.gates.length ∧
        p.1.gates.length ≤ st.gates.length + l.length * (cs.length + 1) ∧
        ∀ x : List Bool, x.length = n →
          (wireAt p.1 p.2 x = true ↔
            wireAt st acc x = true ∨
            ∃ lv ∈ l,
              (∀ b, some b = b0 → T.Adj sep b → okE sep b lv a0) ∧
              (∀ b, some b = b1 → T.Adj sep b → okE sep b lv a1) ∧
              wireAt st (sepW lv) x = true ∧
              ∀ c ∈ cs, wireAt st (c.tab (bndVal b0 b1 sep a0 a1 lv c.b0) (bndVal b0 b1 sep a0 a1 lv c.b1)) x = true) }
  | [], acc, hacc =>
    ⟨(st, acc), List.prefix_rfl, hacc, by simp, fun x _ => by simp⟩
  | lv :: tl, acc, hacc =>
    if hcond : (∀ b, some b = b0 → T.Adj sep b → okE sep b lv a0) ∧
               (∀ b, some b = b1 → T.Adj sep b → okE sep b lv a1) then by
      let cws := cs.map (fun c => c.tab (bndVal b0 b1 sep a0 a1 lv c.b0) (bndVal b0 b1 sep a0 a1 lv c.b1))
      have hcws : ∀ w ∈ cws, w < n + st.gates.length := by
        intro w hw
        rw [List.mem_map] at hw
        obtain ⟨c, hc, rfl⟩ := hw
        exact hcsW c hc _ _
      let p1 := emitAndList st (sepW lv) (hsepW lv) cws hcws
      have hb1 := emitAndList_bound st (sepW lv) (hsepW lv) cws hcws
      have hlen1 : st.gates.length ≤ p1.1.gates.length := hb1.1.length_le
      let p2 := emitOr2 p1.1 acc p1.2 (by omega) hb1.2.1
      have hb2 := emitOr2_bound p1.1 acc p1.2 (by omega) hb1.2.1
      have hpre12 : st.gates <+: p2.1.gates := prefix_trans hb1.1 hb2.1
      have hlen12 : st.gates.length ≤ p2.1.gates.length := hpre12.length_le
      let rest := emitSepLVList p2.1 falseW (by omega) T okE sep b0 b1
        (sepW) (fun z => by have := hsepW z; omega)
        cs (fun c hc x y => by have := hcsW c hc x y; omega)
        a0 a1 tl p2.2 hb2.2.1
      refine ⟨rest.1, prefix_trans hpre12 rest.2.1, rest.2.2.1, ?_, fun x hx => ?_⟩
      · have hg1 := hb1.2.2
        have hg2 := hb2.2.2
        have hg3 := rest.2.2.2.1
        change rest.1.1.gates.length ≤ st.gates.length + (tl.length + 1) * (cs.length + 1)
        have hcl : cws.length = cs.length := List.length_map _
        rw [hcl] at hg1
        nlinarith
      · have hrest := rest.2.2.2.2 x hx
        rw [hrest]
        have hev2 := emitOr2_wireAt p1.1 acc p1.2 (by omega) hb1.2.1 x hx
        change wireAt p2.1 p2.2 x = _ at hev2
        rw [hev2, Bool.or_eq_true, CState.wireAt_stable hb1.1 hacc x hx]
        have hev1 := emitAndList_eval st (sepW lv) (hsepW lv) cws hcws x hx
        change wireAt p1.1 p1.2 x = true ↔ _ at hev1
        rw [hev1]
        have hstab_sep : ∀ z, wireAt p2.1 (sepW z) x = wireAt st (sepW z) x :=
          fun z => CState.wireAt_stable hpre12 (hsepW z) x hx
        have hstab_c : ∀ c ∈ cs, ∀ u v, wireAt p2.1 (c.tab u v) x = wireAt st (c.tab u v) x :=
          fun c hc u v => CState.wireAt_stable hpre12 (hcsW c hc u v) x hx
        constructor
        · rintro ((hacc_t | ⟨hsep_t, hcs_t⟩) | ⟨z, hztl, hc1, hc2, hsz, hcz⟩)
          · exact Or.inl hacc_t
          · refine Or.inr ⟨lv, by simp, hcond.1, hcond.2, hsep_t, fun c hc => ?_⟩
            exact hcs_t _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
          · refine Or.inr ⟨z, by simp [hztl], hc1, hc2, ?_, fun c hc => ?_⟩
            · rw [← hstab_sep z]; exact hsz
            · rw [← hstab_c c hc _ _]; exact hcz c hc
        · rintro (hacc_t | ⟨z, hz, hc1, hc2, hsz, hcz⟩)
          · exact Or.inl (Or.inl hacc_t)
          · simp only [List.mem_cons] at hz
            rcases hz with rfl | hztl
            · refine Or.inl (Or.inr ⟨hsz, fun w hw => ?_⟩)
              rw [List.mem_map] at hw
              obtain ⟨c, hc, rfl⟩ := hw
              exact hcz c hc
            · refine Or.inr ⟨z, hztl, hc1, hc2, ?_, fun c hc => ?_⟩
              · rw [hstab_sep z]; exact hsz
              · rw [hstab_c c hc _ _]; exact hcz c hc
    else by
      let rest := emitSepLVList st falseW hf T okE sep b0 b1 sepW hsepW cs hcsW a0 a1 tl acc hacc
      refine ⟨rest.1, rest.2.1, rest.2.2.1, ?_, fun x hx => ?_⟩
      · have hg := rest.2.2.2.1
        rw [List.length_cons]
        nlinarith
      · rw [rest.2.2.2.2 x hx]
        constructor
        · rintro (h | ⟨z, hz, hrest⟩)
          · exact Or.inl h
          · exact Or.inr ⟨z, by simp [hz], hrest⟩
        · rintro (h | ⟨z, hz, hc1, hc2, hrest⟩)
          · exact Or.inl h
          · simp only [List.mem_cons] at hz
            rcases hz with rfl | hztl
            · exact absurd ⟨hc1, hc2⟩ hcond
            · exact Or.inr ⟨z, hztl, hc1, hc2, hrest⟩

noncomputable def emitSepTabList {n : ℕ} {V : Type}
    (st : CState n) (falseW : ℕ) (hf : falseW < n + st.gates.length)
    (hf_eval : ∀ x : List Bool, x.length = n → wireAt st falseW x = false)
    (T : SimpleGraph V) (okE : V → V → Fin 9 → Fin 9 → Prop)
    (sep : V) (b0 b1 : Option V)
    (sepW : Fin 9 → ℕ) (hsepW : ∀ lv, sepW lv < n + st.gates.length)
    (cs : List (SepEvalTree V)) (hcsW : ∀ c ∈ cs, ∀ x y, c.tab x y < n + st.gates.length) :
    ∀ (ps : List (Fin 9 × Fin 9)) (tab0 : Fin 9 → Fin 9 → ℕ),
      (∀ x y, tab0 x y < n + st.gates.length) →
      { p : CState n × (Fin 9 → Fin 9 → ℕ) //
        st.gates <+: p.1.gates ∧
        (∀ x y, p.2 x y < n + p.1.gates.length) ∧
        p.1.gates.length ≤ st.gates.length + ps.length * (9 * (cs.length + 1)) ∧
        (∀ x y, (x, y) ∉ ps → p.2 x y = tab0 x y) ∧
        (∀ x y, (x, y) ∈ ps →
          ∀ inp : List Bool, inp.length = n →
            (wireAt p.1 (p.2 x y) inp = true ↔
              ∃ lv : Fin 9,
                (∀ b, some b = b0 → T.Adj sep b → okE sep b lv x) ∧
                (∀ b, some b = b1 → T.Adj sep b → okE sep b lv y) ∧
                wireAt st (sepW lv) inp = true ∧
                ∀ c ∈ cs, wireAt st (c.tab (bndVal b0 b1 sep x y lv c.b0) (bndVal b0 b1 sep x y lv c.b1)) inp = true)) }
  | [], tab0, htab0 =>
    ⟨(st, tab0), List.prefix_rfl, htab0, by simp, fun _ _ _ => rfl, fun _ _ h => by simp at h⟩
  | (a0, a1) :: tl, tab0, htab0 => by
    let resE := emitSepLVList st falseW hf T okE sep b0 b1 sepW hsepW cs hcsW a0 a1
      (List.finRange 9) falseW hf
    have hpreE := resE.2.1
    have hlenE : st.gates.length ≤ resE.1.1.gates.length := hpreE.length_le
    let tab1 : Fin 9 → Fin 9 → ℕ := fun x y => if x = a0 ∧ y = a1 then resE.1.2 else tab0 x y
    have htab1 : ∀ x y, tab1 x y < n + resE.1.1.gates.length := fun x y => by
      dsimp only [tab1]
      split_ifs
      · exact resE.2.2.1
      · have := htab0 x y; omega
    let rest := emitSepTabList resE.1.1 falseW (by omega)
      (fun inp hinp => by rw [CState.wireAt_stable hpreE hf inp hinp]; exact hf_eval inp hinp)
      T okE sep b0 b1
      sepW (fun lv => by have := hsepW lv; omega)
      cs (fun c hc x y => by have := hcsW c hc x y; omega) tl tab1 htab1
    refine ⟨rest.1, prefix_trans hpreE rest.2.1, rest.2.2.1, ?_, ?_, ?_⟩
    · have hg1 : resE.1.1.gates.length ≤ st.gates.length + 9 * (cs.length + 1) := by
        simpa [List.length_finRange] using resE.2.2.2.1
      have hg2 := rest.2.2.2.1
      rw [List.length_cons]
      nlinarith
    · intro x y hnot
      have hne : ¬ (x = a0 ∧ y = a1) := fun ⟨h1, h2⟩ => hnot (by simp [h1, h2])
      have hnot_tl : (x, y) ∉ tl := fun h => hnot (by simp [h])
      rw [rest.2.2.2.2.1 x y hnot_tl]
      simp [tab1, hne]
    · intro x y hmem inp hinp
      by_cases htl : (x, y) ∈ tl
      · rw [rest.2.2.2.2.2 x y htl inp hinp]
        constructor <;> rintro ⟨lv, h1, h2, h3, h4⟩
        · refine ⟨lv, h1, h2, ?_, fun c hc => ?_⟩
          · rw [← CState.wireAt_stable hpreE (hsepW lv) inp hinp]; exact h3
          · rw [← CState.wireAt_stable hpreE (hcsW c hc _ _) inp hinp]; exact h4 c hc
        · refine ⟨lv, h1, h2, ?_, fun c hc => ?_⟩
          · rw [CState.wireAt_stable hpreE (hsepW lv) inp hinp]; exact h3
          · rw [CState.wireAt_stable hpreE (hcsW c hc _ _) inp hinp]; exact h4 c hc
      · have heq : x = a0 ∧ y = a1 := by
          simp only [List.mem_cons, Prod.mk.injEq] at hmem
          rcases hmem with h | h
          · exact h
          · exact absurd h htl
        rcases heq with ⟨rfl, rfl⟩
        rw [rest.2.2.2.2.1 x y htl]
        simp only [tab1, if_pos (⟨rfl, rfl⟩ : x = x ∧ y = y)]
        rw [CState.wireAt_stable rest.2.1 resE.2.2.1 inp hinp]
        rw [resE.2.2.2.2 inp hinp]
        constructor
        · rintro (hf_t | ⟨lv, _, h1, h2, h3, h4⟩)
          · rw [hf_eval inp hinp] at hf_t; simp at hf_t
          · exact ⟨lv, h1, h2, h3, h4⟩
        · rintro ⟨lv, h1, h2, h3, h4⟩
          exact Or.inr ⟨lv, List.mem_finRange lv, h1, h2, h3, h4⟩

def fin9Pairs : List (Fin 9 × Fin 9) :=
  (List.finRange 9).flatMap (fun a => (List.finRange 9).map (fun b => (a, b)))

lemma fin9Pairs_length : fin9Pairs.length = 81 := by decide

lemma mem_fin9Pairs (a b : Fin 9) : (a, b) ∈ fin9Pairs := by
  simp [fin9Pairs]

noncomputable def emitSepNode {n : ℕ} {V : Type} [Fintype V]
    (st : CState n) (falseW : ℕ) (hf : falseW < n + st.gates.length)
    (hf_eval : ∀ x : List Bool, x.length = n → wireAt st falseW x = false)
    (T : SimpleGraph V) (okE : V → V → Fin 9 → Fin 9 → Prop)
    (okE_symm : ∀ u w l1 l2, okE u w l1 l2 → okE w u l2 l1)
    (vWire : V → Fin 9 → ℕ) (hvW : ∀ v lv, vWire v lv < n + st.gates.length)
    (sep : V) (b0 b1 : Option V) (dom : Finset V)
    (cs : List (SepEvalTree V))
    (hwf : SepWF T (.node sep b0 b1 dom (cs.map SepEvalTree.toSep)))
    (hcs_valid : ∀ c ∈ cs, c.Valid st T okE vWire)
    (hcs3 : cs.length ≤ 3) :
    { p : CState n × SepEvalTree V //
      st.gates <+: p.1.gates ∧
      p.2.Valid p.1 T okE vWire ∧
      p.2.toSep = .node sep b0 b1 dom (cs.map SepEvalTree.toSep) ∧
      p.1.gates.length ≤ st.gates.length + 2916 } := by
  have hcsW : ∀ c ∈ cs, ∀ x y, c.tab x y < n + st.gates.length :=
    fun c hc => SepEvalTree.valid_tab_lt c (hcs_valid c hc)
  let resT := emitSepTabList st falseW hf hf_eval T okE sep b0 b1 (vWire sep) (hvW sep)
    cs hcsW fin9Pairs (fun _ _ => falseW) (fun _ _ => hf)
  have hpre := resT.2.1
  have hcs_valid' : ∀ c ∈ cs, c.Valid resT.1.1 T okE vWire :=
    fun c hc => SepEvalTree.valid_mono hpre hvW c (hcs_valid c hc)
  refine ⟨(resT.1.1, .node sep b0 b1 dom resT.1.2 cs), hpre, ?_, by simp [SepEvalTree.toSep], ?_⟩
  · unfold SepEvalTree.Valid
    refine ⟨hwf, resT.2.2.1, hcs_valid', ?_⟩
    intro x okV hx hmatch a0 a1
    rw [resT.2.2.2.2.2 a0 a1 (mem_fin9Pairs a0 a1) x hx]
    have hwf_to : SepWF T (.node sep b0 b1 dom (cs.map SepEvalTree.toSep)) := hwf
    have hvd := validDom_iff okV okE okE_symm hwf_to a0 a1
    dsimp only [SepTree.sep, SepTree.b0, SepTree.b1, SepTree.dom, SepTree.children] at hvd
    rw [hvd]
    have hsep_dom : sep ∈ dom := by unfold SepWF at hwf_to; exact hwf_to.2.1
    have hmatch_st : ∀ v ∈ dom, ∀ lv, wireAt st (vWire v lv) x = true ↔ okV v lv := by
      intro v hv lv
      rw [← CState.wireAt_stable hpre (hvW v lv) x hx]
      exact hmatch v hv lv
    constructor
    · rintro ⟨lv, hb0, hb1, hsep_w, hcs_w⟩
      refine ⟨lv, (hmatch_st sep hsep_dom lv).mp hsep_w, hb0, hb1, fun ct hct => ?_⟩
      rw [List.mem_map] at hct
      obtain ⟨c, hc, rfl⟩ := hct
      have hcw := hcs_w c hc
      have hcv := hcs_valid c hc
      have hc_sub : c.dom ⊆ dom := by
        unfold SepWF at hwf_to
        have hm := hwf_to.2.2.2.2.2.2.1 c.toSep (List.mem_map.mpr ⟨c, hc, rfl⟩)
        rw [SepEvalTree.toSep_dom] at hm
        exact (comps_mem_subConn hm.1).2.trans (Finset.erase_subset _ _)
      have hmatch_c : ∀ v ∈ c.dom, ∀ lv', wireAt st (vWire v lv') x = true ↔ okV v lv' :=
        fun v hv => hmatch_st v (hc_sub hv)
      cases c with
      | node csep cb0 cb1 cdom ctab ccs =>
        unfold SepEvalTree.Valid at hcv
        dsimp only [SepEvalTree.toSep, SepTree.dom, SepTree.b0, SepTree.b1, SepEvalTree.b0,
          SepEvalTree.b1, SepEvalTree.tab, SepEvalTree.dom] at hcw hcv hmatch_c ⊢
        simpa [SepEvalTree.toSep] using (hcv.2.2.2 x okV hx hmatch_c _ _).mp hcw
    · rintro ⟨lv, hok_sep, hb0, hb1, hct_all⟩
      refine ⟨lv, hb0, hb1, (hmatch_st sep hsep_dom lv).mpr hok_sep, fun c hc => ?_⟩
      have hcv := hcs_valid c hc
      have hc_sub : c.dom ⊆ dom := by
        unfold SepWF at hwf_to
        have hm := hwf_to.2.2.2.2.2.2.1 c.toSep (List.mem_map.mpr ⟨c, hc, rfl⟩)
        rw [SepEvalTree.toSep_dom] at hm
        exact (comps_mem_subConn hm.1).2.trans (Finset.erase_subset _ _)
      have hmatch_c : ∀ v ∈ c.dom, ∀ lv', wireAt st (vWire v lv') x = true ↔ okV v lv' :=
        fun v hv => hmatch_st v (hc_sub hv)
      have hct := hct_all c.toSep (List.mem_map.mpr ⟨c, hc, rfl⟩)
      cases c with
      | node csep cb0 cb1 cdom ctab ccs =>
        unfold SepEvalTree.Valid at hcv
        dsimp only [SepEvalTree.toSep, SepTree.dom, SepTree.b0, SepTree.b1, SepEvalTree.b0,
          SepEvalTree.b1, SepEvalTree.tab, SepEvalTree.dom] at hct hcv hmatch_c ⊢
        exact (hcv.2.2.2 x okV hx hmatch_c _ _).mpr (by simpa [SepEvalTree.toSep] using hct)
  · have hg := resT.2.2.2.1
    have hlen9 : fin9Pairs.length = 81 := fin9Pairs_length
    have h81 : 81 * (9 * (cs.length + 1)) ≤ 2916 := by nlinarith
    nlinarith

lemma sepWF_children_le3 {V : Type} [Fintype V] (T : SimpleGraph V) (hdeg3 : ∀ v, deg T v ≤ 3)
    {sep : V} {b0 b1 : Option V} {dom : Finset V} {cs : List (SepTree V)}
    (hwf : SepWF T (.node sep b0 b1 dom cs)) : cs.length ≤ 3 := by
  unfold SepWF at hwf
  rcases hwf with ⟨hC, hsep, _, _, _, hnd, hmem, _⟩
  have hsub : (cs.map SepTree.dom).toFinset ⊆ Comps T (dom.erase sep) := by
    intro D hD
    rw [List.mem_toFinset, List.mem_map] at hD
    obtain ⟨c, hc, rfl⟩ := hD
    exact (hmem c hc).1
  have hlen : cs.length = (cs.map SepTree.dom).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have h1 := Finset.card_le_card hsub
  have h2 := comps_erase_card_le_deg (T := T) hC hsep
  have h3 := hdeg3 sep
  omega

noncomputable def emitSepChildrenAux {n : ℕ} {V : Type} [Fintype V]
    (T : SimpleGraph V) (okE : V → V → Fin 9 → Fin 9 → Prop)
    (vWire : V → Fin 9 → ℕ) (falseW : ℕ) (bd : ℕ)
    (emitOne : ∀ (st : CState n), falseW < n + st.gates.length →
      (∀ x : List Bool, x.length = n → wireAt st falseW x = false) →
      (∀ v lv, vWire v lv < n + st.gates.length) →
      ∀ (c : SepTree V), SepWF T c → sepSize c ≤ bd →
        { p : CState n × SepEvalTree V //
          st.gates <+: p.1.gates ∧
          p.2.Valid p.1 T okE vWire ∧
          p.2.toSep = c ∧
          p.1.gates.length ≤ st.gates.length + 2916 * sepSize c }) :
    ∀ (st : CState n) (hf : falseW < n + st.gates.length)
      (hf_eval : ∀ x : List Bool, x.length = n → wireAt st falseW x = false)
      (hvW : ∀ v lv, vWire v lv < n + st.gates.length)
      (cs : List (SepTree V)) (hcs : ∀ c ∈ cs, SepWF T c)
      (hbd : ∀ c ∈ cs, sepSize c ≤ bd),
      { p : CState n × List (SepEvalTree V) //
        st.gates <+: p.1.gates ∧
        (∀ c' ∈ p.2, c'.Valid p.1 T okE vWire) ∧
        p.2.map SepEvalTree.toSep = cs ∧
        p.1.gates.length ≤ st.gates.length + 2916 * (cs.map sepSize).sum }
  | st, hf, hf_eval, hvW, [], _, _ =>
    ⟨(st, []), List.prefix_rfl, fun _ h => by simp at h, rfl, by simp⟩
  | st, hf, hf_eval, hvW, c :: tl, hcs, hbd => by
    let r1 := emitOne st hf hf_eval hvW c (hcs c (by simp)) (hbd c (by simp))
    have hpre1 := r1.2.1
    have hlen1 : st.gates.length ≤ r1.1.1.gates.length := hpre1.length_le
    let rest := emitSepChildrenAux T okE vWire falseW bd emitOne r1.1.1 (by omega)
      (fun x hx => by rw [CState.wireAt_stable hpre1 hf x hx]; exact hf_eval x hx)
      (fun v lv => by have := hvW v lv; omega)
      tl (fun d hd => hcs d (by simp [hd])) (fun d hd => hbd d (by simp [hd]))
    refine ⟨(rest.1.1, r1.1.2 :: rest.1.2), prefix_trans hpre1 rest.2.1, ?_, ?_, ?_⟩
    · intro c' hc'
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | htl
      · exact SepEvalTree.valid_mono rest.2.1 (fun v lv => by have := hvW v lv; omega) _ r1.2.2.1
      · exact rest.2.2.1 c' htl
    · simp only [List.map_cons, r1.2.2.2.1, rest.2.2.2.1]
    · have g1 := r1.2.2.2.2
      have g2 := rest.2.2.2.2
      simp only [List.map_cons, List.sum_cons]
      nlinarith

noncomputable def emitSepTreeAux (m : ℕ) :
    ∀ {n : ℕ} {V : Type} [Fintype V] (T : SimpleGraph V) (hdeg3 : ∀ v, deg T v ≤ 3)
      (okE : V → V → Fin 9 → Fin 9 → Prop)
      (okE_symm : ∀ u w l1 l2, okE u w l1 l2 → okE w u l2 l1)
      (vWire : V → Fin 9 → ℕ) (falseW : ℕ)
      (st : CState n) (hf : falseW < n + st.gates.length)
      (hf_eval : ∀ x : List Bool, x.length = n → wireAt st falseW x = false)
      (hvW : ∀ v lv, vWire v lv < n + st.gates.length)
      (t : SepTree V) (hwf : SepWF T t) (hm : sepSize t ≤ m),
      { p : CState n × SepEvalTree V //
        st.gates <+: p.1.gates ∧
        p.2.Valid p.1 T okE vWire ∧
        p.2.toSep = t ∧
        p.1.gates.length ≤ st.gates.length + 2916 * sepSize t } := by
  induction m with
  | zero =>
    intro n V _ T _ _ _ _ _ st _ _ _ t _ hm
    cases t with
    | node _ _ _ _ cs => simp [sepSize] at hm
  | succ m' ih =>
    intro n V _ T hdeg3 okE okE_symm vWire falseW st hf hf_eval hvW t hwf hm
    cases ht0 : t with
    | node sep b0 b1 dom cs =>
      subst ht0
      have hwf' := hwf
      unfold SepWF at hwf'
      have hcs_wf : ∀ c ∈ cs, SepWF T c := fun c hc => (hwf'.2.2.2.2.2.2.1 c hc).2
      have hcs_bd : ∀ c ∈ cs, sepSize c ≤ m' := by
        intro c hc
        have hle_sum : sepSize c ≤ (cs.map sepSize).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
        simp only [sepSize] at hm
        omega
      let chRes := emitSepChildrenAux T okE vWire falseW m'
        (fun st0 hf0 hfe0 hvW0 c hwc hcm => ih T hdeg3 okE okE_symm vWire falseW st0 hf0 hfe0 hvW0 c hwc hcm)
        st hf hf_eval hvW cs hcs_wf hcs_bd
      have hpre1 := chRes.2.1
      have hlen1 : st.gates.length ≤ chRes.1.1.gates.length := hpre1.length_le
      have hcs_eq : chRes.1.2.map SepEvalTree.toSep = cs := chRes.2.2.2.1
      have hwf_node : SepWF T (.node sep b0 b1 dom (chRes.1.2.map SepEvalTree.toSep)) := by
        rw [hcs_eq]; exact hwf
      have hcs_len3 : chRes.1.2.length ≤ 3 := by
        rw [← List.length_map (f := SepEvalTree.toSep), hcs_eq]
        exact sepWF_children_le3 T hdeg3 hwf
      let nd := emitSepNode chRes.1.1 falseW (by omega)
        (fun x hx => by rw [CState.wireAt_stable hpre1 hf x hx]; exact hf_eval x hx)
        T okE okE_symm vWire (fun v lv => by have := hvW v lv; omega)
        sep b0 b1 dom chRes.1.2 hwf_node chRes.2.2.1 hcs_len3
      refine ⟨nd.1, prefix_trans hpre1 nd.2.1, nd.2.2.1, ?_, ?_⟩
      · rw [nd.2.2.2.1, hcs_eq]
      · have g1 := chRes.2.2.2.2
        have g2 := nd.2.2.2.2
        simp only [sepSize]
        nlinarith

noncomputable def updateSepChildrenAux {n : ℕ} {V : Type} [Fintype V]
    (T : SimpleGraph V) (okE : V → V → Fin 9 → Fin 9 → Prop)
    (vWire : V → Fin 9 → ℕ) (v0 : V) (newW : Fin 9 → ℕ) (falseW : ℕ) (bd : ℕ)
    (updOne : ∀ (st : CState n), falseW < n + st.gates.length →
      (∀ x : List Bool, x.length = n → wireAt st falseW x = false) →
      (∀ v lv, vWire v lv < n + st.gates.length) →
      (∀ lv, newW lv < n + st.gates.length) →
      ∀ (c : SepEvalTree V), c.Valid st T okE vWire → sepHeight c.toSep ≤ bd →
        { p : CState n × SepEvalTree V //
          st.gates <+: p.1.gates ∧
          p.2.Valid p.1 T okE (Function.update vWire v0 newW) ∧
          p.2.toSep = c.toSep ∧
          p.1.gates.length ≤ st.gates.length + 2916 * sepHeight c.toSep }) :
    ∀ (st : CState n) (hf : falseW < n + st.gates.length)
      (hf_eval : ∀ x : List Bool, x.length = n → wireAt st falseW x = false)
      (hvW : ∀ v lv, vWire v lv < n + st.gates.length)
      (hnewW : ∀ lv, newW lv < n + st.gates.length)
      (cs : List (SepEvalTree V)) (hcs : ∀ c ∈ cs, c.Valid st T okE vWire)
      (hdisj : ∀ c1 ∈ cs, ∀ c2 ∈ cs, c1 ≠ c2 → Disjoint c1.dom c2.dom)
      (hnd : cs.Nodup)
      (hbd : ∀ c ∈ cs, sepHeight c.toSep ≤ bd),
      { p : CState n × List (SepEvalTree V) //
        st.gates <+: p.1.gates ∧
        (∀ c' ∈ p.2, c'.Valid p.1 T okE (Function.update vWire v0 newW)) ∧
        p.2.map SepEvalTree.toSep = cs.map SepEvalTree.toSep ∧
        p.1.gates.length ≤ st.gates.length + 2916 * (cs.map (fun c => sepHeight c.toSep)).foldr max 0 }
  | st, hf, hf_eval, hvW, hnewW, [], _, _, _, _ =>
    ⟨(st, []), List.prefix_rfl, fun _ h => by simp at h, rfl, by simp⟩
  | st, hf, hf_eval, hvW, hnewW, c :: tl, hcs, hdisj, hnd, hbd => by
    rw [List.nodup_cons] at hnd
    by_cases hv_in : v0 ∈ c.dom
    · let r1 := updOne st hf hf_eval hvW hnewW c (hcs c (by simp)) (hbd c (by simp))
      have hpre1 := r1.2.1
      have hvW' : ∀ v lv, Function.update vWire v0 newW v lv < n + r1.1.1.gates.length := by
        intro v lv
        have hlen1 := hpre1.length_le
        by_cases hvv : v = v0
        · subst hvv; simp only [Function.update_self]; have := hnewW lv; omega
        · simp only [Function.update_of_ne hvv]; have := hvW v lv; omega
      refine ⟨(r1.1.1, r1.1.2 :: tl), hpre1, ?_, ?_, ?_⟩
      · intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | htl
        · exact r1.2.2.1
        · have hv_not : v0 ∉ c'.dom := by
            intro hin
            have hne : c ≠ c' := fun heq => hnd.1 (heq ▸ htl)
            exact (Finset.disjoint_left.mp (hdisj c (by simp) c' (by simp [htl]) hne)) hv_in hin
          have hrep : ∀ v ∈ c'.dom, vWire v = Function.update vWire v0 newW v := fun v hv => by
            have hne : v ≠ v0 := fun heq => hv_not (heq ▸ hv)
            rw [Function.update_of_ne hne]
          exact SepEvalTree.valid_replace_vWire c' hrep
            (SepEvalTree.valid_mono hpre1 hvW c' (hcs c' (by simp [htl])))
      · simp [r1.2.2.2.1]
      · have g1 := r1.2.2.2.2
        simp only [List.map_cons, List.foldr_cons]
        have hm : sepHeight c.toSep ≤ max (sepHeight c.toSep) ((tl.map (fun d => sepHeight d.toSep)).foldr max 0) :=
          le_max_left _ _
        nlinarith
    · let rest := updateSepChildrenAux T okE vWire v0 newW falseW bd updOne st hf hf_eval hvW hnewW
        tl (fun d hd => hcs d (by simp [hd]))
        (fun c1 h1 c2 h2 hne => hdisj c1 (by simp [h1]) c2 (by simp [h2]) hne)
        hnd.2 (fun d hd => hbd d (by simp [hd]))
      have hpre := rest.2.1
      refine ⟨(rest.1.1, c :: rest.1.2), hpre, ?_, ?_, ?_⟩
      · intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | htl
        · have hrep : ∀ v ∈ c'.dom, vWire v = Function.update vWire v0 newW v := fun v hv => by
            have hne : v ≠ v0 := fun heq => hv_in (heq ▸ hv)
            rw [Function.update_of_ne hne]
          exact SepEvalTree.valid_replace_vWire c' hrep
            (SepEvalTree.valid_mono hpre hvW c' (hcs c' (by simp)))
        · exact rest.2.2.1 c' htl
      · simp [rest.2.2.2.1]
      · have g1 := rest.2.2.2.2
        simp only [List.map_cons, List.foldr_cons]
        have hm : (tl.map (fun d => sepHeight d.toSep)).foldr max 0 ≤
            max (sepHeight c.toSep) ((tl.map (fun d => sepHeight d.toSep)).foldr max 0) :=
          le_max_right _ _
        nlinarith

lemma le_foldr_max {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons x tl ih =>
    simp only [List.foldr_cons, List.mem_cons] at ha ⊢
    rcases ha with rfl | htl
    · exact le_max_left _ _
    · exact le_trans (ih htl) (le_max_right _ _)

noncomputable def updateSepTreeAux (m : ℕ) :
    ∀ {n : ℕ} {V : Type} [Fintype V] (T : SimpleGraph V) (hdeg3 : ∀ v, deg T v ≤ 3)
      (okE : V → V → Fin 9 → Fin 9 → Prop)
      (okE_symm : ∀ u w l1 l2, okE u w l1 l2 → okE w u l2 l1)
      (vWire : V → Fin 9 → ℕ) (v0 : V) (newW : Fin 9 → ℕ) (falseW : ℕ)
      (st : CState n) (hf : falseW < n + st.gates.length)
      (hf_eval : ∀ x : List Bool, x.length = n → wireAt st falseW x = false)
      (hvW : ∀ v lv, vWire v lv < n + st.gates.length)
      (hnewW : ∀ lv, newW lv < n + st.gates.length)
      (t : SepEvalTree V) (hv : t.Valid st T okE vWire) (hm : sepHeight t.toSep ≤ m),
      { p : CState n × SepEvalTree V //
        st.gates <+: p.1.gates ∧
        p.2.Valid p.1 T okE (Function.update vWire v0 newW) ∧
        p.2.toSep = t.toSep ∧
        p.1.gates.length ≤ st.gates.length + 2916 * sepHeight t.toSep } := by
  induction m with
  | zero =>
    intro n V _ T _ _ _ _ _ _ _ st _ _ _ _ t _ hm
    cases t with
    | node _ _ _ _ _ cs => simp [SepEvalTree.toSep, sepHeight] at hm
  | succ m' ih =>
    intro n V _ T hdeg3 okE okE_symm vWire v0 newW falseW st hf hf_eval hvW hnewW t hv hm
    cases ht0 : t with
    | node sep b0 b1 dom tab cs =>
      subst ht0
      by_cases hv_in : v0 ∈ dom
      · have hv_un := hv
        unfold SepEvalTree.Valid at hv_un
        have hwf := hv_un.1
        have hwf' := hwf
        unfold SepWF at hwf'
        have hcs_bd : ∀ c ∈ cs, sepHeight c.toSep ≤ m' := by
          intro c hc
          have hle_sum : sepHeight c.toSep ≤ (cs.map (fun d => sepHeight d.toSep)).foldr max 0 :=
            le_foldr_max (List.mem_map.mpr ⟨c, hc, rfl⟩)
          simp only [SepEvalTree.toSep, sepHeight] at hm
          rw [List.map_map, Function.comp_def] at hm
          omega
        have hdisj : ∀ c1 ∈ cs, ∀ c2 ∈ cs, c1 ≠ c2 → Disjoint c1.dom c2.dom := by
          intro c1 h1 c2 h2 hne
          apply comps_pairwiseDisjoint (T := T) (D := dom.erase sep) c1.dom (by
            have hm1 := (hwf'.2.2.2.2.2.2.1 c1.toSep (List.mem_map.mpr ⟨c1, h1, rfl⟩)).1
            rwa [SepEvalTree.toSep_dom] at hm1) c2.dom (by
            have hm2 := (hwf'.2.2.2.2.2.2.1 c2.toSep (List.mem_map.mpr ⟨c2, h2, rfl⟩)).1
            rwa [SepEvalTree.toSep_dom] at hm2)
          intro heq
          apply hne
          have hnd_dom : (cs.map SepEvalTree.dom).Nodup := by
            have := hwf'.2.2.2.2.2.1
            rw [List.map_map] at this
            simpa [Function.comp_def, SepEvalTree.toSep_dom] using this
          exact inj_of_map_nodup SepEvalTree.dom cs hnd_dom c1 h1 c2 h2 heq
        have hnd_cs : cs.Nodup := by
          have hnd_dom : (cs.map SepEvalTree.dom).Nodup := by
            have := hwf'.2.2.2.2.2.1
            rw [List.map_map] at this
            simpa [Function.comp_def, SepEvalTree.toSep_dom] using this
          exact hnd_dom.of_map _
        let chRes := updateSepChildrenAux T okE vWire v0 newW falseW m'
          (fun st0 hf0 hfe0 hvW0 hnw0 c hvc hcm =>
            ih T hdeg3 okE okE_symm vWire v0 newW falseW st0 hf0 hfe0 hvW0 hnw0 c hvc hcm)
          st hf hf_eval hvW hnewW cs hv_un.2.2.1 hdisj hnd_cs hcs_bd
        have hpre1 := chRes.2.1
        have hlen1 : st.gates.length ≤ chRes.1.1.gates.length := hpre1.length_le
        have hcs_eq : chRes.1.2.map SepEvalTree.toSep = cs.map SepEvalTree.toSep := chRes.2.2.2.1
        have hwf_node : SepWF T (.node sep b0 b1 dom (chRes.1.2.map SepEvalTree.toSep)) := by
          rw [hcs_eq]; exact hwf
        have hcs_len3 : chRes.1.2.length ≤ 3 := by
          rw [← List.length_map (f := SepEvalTree.toSep), hcs_eq]
          have := sepWF_children_le3 T hdeg3 hwf
          simpa using this
        have hvW' : ∀ v lv, Function.update vWire v0 newW v lv < n + chRes.1.1.gates.length := by
          intro v lv
          by_cases hvv : v = v0
          · subst hvv; simp only [Function.update_self]; have := hnewW lv; omega
          · simp only [Function.update_of_ne hvv]; have := hvW v lv; omega
        let nd := emitSepNode chRes.1.1 falseW (by omega)
          (fun x hx => by rw [CState.wireAt_stable hpre1 hf x hx]; exact hf_eval x hx)
          T okE okE_symm (Function.update vWire v0 newW) hvW'
          sep b0 b1 dom chRes.1.2 hwf_node chRes.2.2.1 hcs_len3
        refine ⟨nd.1, prefix_trans hpre1 nd.2.1, nd.2.2.1, ?_, ?_⟩
        · simp [nd.2.2.2.1, hcs_eq, SepEvalTree.toSep]
        · have g1 := chRes.2.2.2.2
          have g2 := nd.2.2.2.2
          simp only [SepEvalTree.toSep, sepHeight] at g1 g2 ⊢
          rw [List.map_map]
          change nd.1.1.gates.length ≤ st.gates.length + 2916 * (1 + (cs.map (sepHeight ∘ SepEvalTree.toSep)).foldr max 0)
          simp only [Function.comp_def] at g1 ⊢
          nlinarith
      · refine ⟨(st, .node sep b0 b1 dom tab cs), List.prefix_rfl, ?_, rfl, by simp⟩
        have hrep : ∀ v ∈ dom, vWire v = Function.update vWire v0 newW v := fun v hv' => by
          have hne : v ≠ v0 := fun heq => hv_in (heq ▸ hv')
          rw [Function.update_of_ne hne]
        exact SepEvalTree.valid_replace_vWire _ hrep hv

lemma word_length (k : ℕ) (x : Fin k → Fin 3) :
    (List.ofFn (fun i : Fin k => List.ofFn (fun a : Fin 3 => decide (x i = a)))).flatten.length = 3 * k := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
      ih (fun j => x j.succ)]
    omega

lemma word_getD (k : ℕ) (x : Fin k → Fin 3) (i : Fin k) (a : Fin 3) :
    ((List.ofFn (fun j : Fin k => List.ofFn (fun b : Fin 3 => decide (x j = b)))).flatten).getD
      (3 * i.1 + a.1) false = decide (x i = a) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k' ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, mul_zero, zero_add]
      have ha : a.1 < (List.ofFn (fun b : Fin 3 => decide (x 0 = b))).length := by
        rw [List.length_ofFn]; exact a.2
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left ha, List.getElem?_eq_getElem ha]
      simp only [Option.getD_some]
      fin_cases a <;> rfl
    · intro j
      have hlen3 : (List.ofFn (fun b : Fin 3 => decide (x 0 = b))).length = 3 := List.length_ofFn
      have hidx : 3 * j.succ.1 + a.1 = 3 + (3 * j.1 + a.1) := by
        simp only [Fin.val_succ]; omega
      rw [hidx]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hlen3, Nat.add_sub_cancel_left]
      exact ih (fun r => x r.succ) j

noncomputable def crossNbrs {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (v : Fin n) : Finset (Fin k) :=
  Finset.univ.filter (fun i => G.Adj (Sum.inl i) (Sum.inr v))

noncomputable def hidNbrs {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  S.filter (fun w => G.Adj (Sum.inr v) (Sum.inr w))

lemma cross_add_hid_le3 {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    (S : Finset (Fin n)) (v : Fin n) :
    (crossNbrs G v).card + (hidNbrs G S v).card ≤ 3 := by
  let A : Finset (Fin k ⊕ Fin n) := (crossNbrs G v).image Sum.inl
  let B : Finset (Fin k ⊕ Fin n) := (hidNbrs G S v).image Sum.inr
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    rw [Finset.mem_image] at hzA hzB
    rcases hzA with ⟨_, _, rfl⟩
    rcases hzB with ⟨_, _, h⟩
    simp at h
  have hsub : A ∪ B ⊆ Finset.univ.filter (fun w => G.Adj (Sum.inr v) w) := by
    intro z hz
    rw [Finset.mem_union] at hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hz with hzA | hzB
    · rw [Finset.mem_image] at hzA
      obtain ⟨i, hi, rfl⟩ := hzA
      rw [crossNbrs, Finset.mem_filter] at hi
      exact hi.2.symm
    · rw [Finset.mem_image] at hzB
      obtain ⟨w, hw, rfl⟩ := hzB
      rw [hidNbrs, Finset.mem_filter] at hw
      exact hw.2
  have h1 : A.card = (crossNbrs G v).card := Finset.card_image_of_injective _ Sum.inl_injective
  have h2 : B.card = (hidNbrs G S v).card := Finset.card_image_of_injective _ Sum.inr_injective
  have hu := Finset.card_union_of_disjoint hdisj
  have hc := Finset.card_le_card hsub
  have hd := hdeg3 v
  omega

noncomputable def peelAux {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) :
    ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => S
  | m + 1, S =>
    if h : ∃ v ∈ S, (crossNbrs G v).card + (hidNbrs G S v).card ≤ 2
    then peelAux G m (S.erase h.choose)
    else S

lemma peelAux_subset {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) :
    ∀ m S, peelAux G m S ⊆ S
  | 0, _ => Finset.Subset.rfl
  | m + 1, S => by
    dsimp only [peelAux]
    split_ifs with h
    · exact (peelAux_subset G m (S.erase h.choose)).trans (Finset.erase_subset _ _)
    · exact Finset.Subset.rfl

lemma peelAux_deg3 {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3) :
    ∀ m (S : Finset (Fin n)), S.card ≤ m →
      ∀ v ∈ peelAux G m S, (crossNbrs G v).card + (hidNbrs G (peelAux G m S) v).card = 3
  | 0, S, hcard, v, hv => by
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this; simp [peelAux] at hv
  | m + 1, S, hcard, v, hv => by
    dsimp only [peelAux] at hv ⊢
    by_cases h : ∃ v ∈ S, (crossNbrs G v).card + (hidNbrs G S v).card ≤ 2
    · rw [dif_pos h] at hv ⊢
      have hchosen : h.choose ∈ S := h.choose_spec.1
      have hcard' : (S.erase h.choose).card ≤ m := by
        rw [Finset.card_erase_of_mem hchosen]; omega
      exact peelAux_deg3 G hdeg3 m (S.erase h.choose) hcard' v hv
    · rw [dif_neg h] at hv ⊢
      push Not at h
      have hge3 := h v hv
      have hle3 := cross_add_hid_le3 G hdeg3 S v
      omega

def SetCol {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (S : Finset (Fin n)) (x : Fin k → Fin 3) : Prop :=
  ∃ c : {v : Fin n // v ∈ S} → Fin 3,
    (∀ u w, G.Adj (Sum.inr u.1) (Sum.inr w.1) → c u ≠ c w) ∧
    (∀ u i, G.Adj (Sum.inl i) (Sum.inr u.1) → c u ≠ x i)

lemma setCol_erase_iff {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) {S : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ S) (hdeg2 : (crossNbrs G v).card + (hidNbrs G S v).card ≤ 2) (x : Fin k → Fin 3) :
    SetCol G S x ↔ SetCol G (S.erase v) x := by
  constructor
  · rintro ⟨c, hc1, hc2⟩
    refine ⟨fun u => c ⟨u.1, Finset.erase_subset _ _ u.2⟩,
      fun u w hadj => hc1 ⟨u.1, Finset.erase_subset _ _ u.2⟩ ⟨w.1, Finset.erase_subset _ _ w.2⟩ hadj,
      fun u i hadj => hc2 ⟨u.1, Finset.erase_subset _ _ u.2⟩ i hadj⟩
  · rintro ⟨c, hc1, hc2⟩
    let forbC : Finset (Fin 3) := (crossNbrs G v).image x
    let forbH : Finset (Fin 3) :=
      ((hidNbrs G S v).attach).image (fun w =>
        if hw : w.1 ∈ S.erase v then c ⟨w.1, hw⟩ else 0)
    have hcard_forb : (forbC ∪ forbH).card ≤ 2 := by
      have h1 : forbC.card ≤ (crossNbrs G v).card := Finset.card_image_le
      have h2 : forbH.card ≤ (hidNbrs G S v).attach.card := Finset.card_image_le
      rw [Finset.card_attach] at h2
      have hu := Finset.card_union_le forbC forbH
      omega
    have hex_col : ∃ col : Fin 3, col ∉ forbC ∪ forbH := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin 3)) ⊆ forbC ∪ forbH := fun z _ => hall z
      have := Finset.card_le_card hsub
      simp at this
      omega
    obtain ⟨col, hcol⟩ := hex_col
    rw [Finset.mem_union, not_or] at hcol
    let c' : {w : Fin n // w ∈ S} → Fin 3 := fun w =>
      if hw : w.1 = v then col else c ⟨w.1, Finset.mem_erase.mpr ⟨hw, w.2⟩⟩
    refine ⟨c', ?_, ?_⟩
    · intro u w hadj
      by_cases huv : u.1 = v <;> by_cases hwv : w.1 = v
      · exfalso; rw [huv, hwv] at hadj; exact G.loopless.irrefl _ hadj
      · simp only [c', dif_pos huv, dif_neg hwv]
        intro heq
        apply hcol.2
        rw [Finset.mem_image]
        have hw_hid : w.1 ∈ hidNbrs G S v :=
          Finset.mem_filter.mpr ⟨w.2, huv ▸ hadj⟩
        refine ⟨⟨w.1, hw_hid⟩, Finset.mem_attach _ _, ?_⟩
        rw [dif_pos (Finset.mem_erase.mpr ⟨hwv, w.2⟩)]
        exact heq.symm
      · simp only [c', dif_neg huv, dif_pos hwv]
        intro heq
        apply hcol.2
        rw [Finset.mem_image]
        have hu_hid : u.1 ∈ hidNbrs G S v :=
          Finset.mem_filter.mpr ⟨u.2, (hwv ▸ hadj).symm⟩
        refine ⟨⟨u.1, hu_hid⟩, Finset.mem_attach _ _, ?_⟩
        rw [dif_pos (Finset.mem_erase.mpr ⟨huv, u.2⟩)]
        exact heq
      · simp only [c', dif_neg huv, dif_neg hwv]
        exact hc1 ⟨u.1, Finset.mem_erase.mpr ⟨huv, u.2⟩⟩ ⟨w.1, Finset.mem_erase.mpr ⟨hwv, w.2⟩⟩ hadj
    · intro u i hadj
      by_cases huv : u.1 = v
      · simp only [c', dif_pos huv]
        intro heq
        apply hcol.1
        rw [Finset.mem_image]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv ▸ hadj⟩, heq.symm⟩
      · simp only [c', dif_neg huv]
        exact hc2 ⟨u.1, Finset.mem_erase.mpr ⟨huv, u.2⟩⟩ i hadj

lemma peelAux_setCol_iff {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (x : Fin k → Fin 3) :
    ∀ m (S : Finset (Fin n)), SetCol G S x ↔ SetCol G (peelAux G m S) x
  | 0, _ => Iff.rfl
  | m + 1, S => by
    dsimp only [peelAux]
    split_ifs with h
    · rw [setCol_erase_iff G h.choose_spec.1 h.choose_spec.2 x]
      exact peelAux_setCol_iff G x m (S.erase h.choose)
    · exact Iff.rfl

lemma ext_iff_setCol_core {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (x : Fin k → Fin 3) :
    (∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧ ∀ v w, G.Adj v w → c v ≠ c w) ↔
    (∀ p : Fin k × Fin k, p.1 < p.2 → G.Adj (Sum.inl p.1) (Sum.inl p.2) → x p.1 ≠ x p.2) ∧
    SetCol G (peelAux G (n + 1) Finset.univ) x := by
  rw [← peelAux_setCol_iff G x (n + 1) Finset.univ]
  constructor
  · rintro ⟨c, hcx, hpc⟩
    refine ⟨fun p _ hadj => ?_, ⟨fun u => c (Sum.inr u.1), fun u w hadj => hpc _ _ hadj, fun u i hadj => ?_⟩⟩
    · rw [← hcx p.1, ← hcx p.2]; exact hpc _ _ hadj
    · rw [← hcx i]; exact (hpc _ _ hadj).symm
  · rintro ⟨hterm, ch, hc1, hc2⟩
    refine ⟨fun z => match z with | Sum.inl i => x i | Sum.inr v => ch ⟨v, Finset.mem_univ _⟩,
      fun i => rfl, fun v w hadj => ?_⟩
    cases v with
    | inl i =>
      cases w with
      | inl j =>
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact hterm (i, j) hij hadj
        · exact absurd hadj (G.loopless.irrefl _)
        · exact (hterm (j, i) hji hadj.symm).symm
      | inr v' => exact (hc2 ⟨v', Finset.mem_univ _⟩ i hadj).symm
    | inr v' =>
      cases w with
      | inl j => exact hc2 ⟨v', Finset.mem_univ _⟩ j hadj.symm
      | inr w' => exact hc1 ⟨v', Finset.mem_univ _⟩ ⟨w', Finset.mem_univ _⟩ hadj

def indS {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (S : Finset (Fin n)) :
    SimpleGraph {v : Fin n // v ∈ S} where
  Adj u w := G.Adj (Sum.inr u.1) (Sum.inr w.1)
  symm := ⟨fun _ _ h => SimpleGraph.adj_symm G h⟩
  loopless := ⟨fun v h => G.loopless.irrefl _ h⟩

def indR {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) {S : Finset (Fin n)}
    (R : Finset {v : Fin n // v ∈ S}) : SimpleGraph {u : {v : Fin n // v ∈ S} // u ∈ R} where
  Adj a b := (indS G S).Adj a.1 b.1
  symm := ⟨fun _ _ h => SimpleGraph.adj_symm G h⟩
  loopless := ⟨fun a h => (indS G S).loopless.irrefl _ h⟩

def SetColComp {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) {S : Finset (Fin n)}
    (R : Finset {v : Fin n // v ∈ S}) (x : Fin k → Fin 3) : Prop :=
  ∃ c : {u : {v : Fin n // v ∈ S} // u ∈ R} → Fin 3,
    ProperColor (indR G R) c ∧ ∀ a i, G.Adj (Sum.inl i) (Sum.inr a.1.1) → c a ≠ x i

lemma indR_conn {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) {S : Finset (Fin n)}
    {R : Finset {v : Fin n // v ∈ S}} (hR : R ∈ Comps (indS G S) Finset.univ) :
    Conn (indR G R) := by
  have hsub := (comps_mem_subConn hR).1
  intro a b
  obtain ⟨p, _, hpR⟩ := hsub.2 a.1 a.2 b.1 b.2
  have lift : ∀ {u w : {v : Fin n // v ∈ S}} (q : (indS G S).Walk u w)
      (hu : u ∈ R) (hw : w ∈ R), (∀ z ∈ q.support, z ∈ R) →
      Reach (indR G R) ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro u w q hu hw hq
    induction q with
    | nil => exact reach_refl _ _
    | @cons x y z hxy q' ih =>
      have hy : y ∈ R := hq y (by simp)
      obtain ⟨r⟩ := ih hy hw (fun s hs => hq s (by simp [hs]))
      have hxy' : (indR G R).Adj ⟨x, hu⟩ ⟨y, hy⟩ := hxy
      exact ⟨SimpleGraph.Walk.cons hxy' r⟩
  exact lift p a.2 b.2 hpR

lemma comps_univ_adj_mem {V : Type*} [Fintype V] (G : SimpleGraph V) {u w : V}
    {R : Finset V} (hR : R ∈ Comps G Finset.univ) (hu : u ∈ R) (hadj : G.Adj u w) : w ∈ R := by
  classical
  rw [Comps, Finset.mem_image] at hR
  obtain ⟨u0, hu0, rfl⟩ := hR
  rw [← compIn_eq_of_mem hu0 hu, CompIn, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, SimpleGraph.Walk.cons hadj .nil, fun _ _ => Finset.mem_univ _⟩

lemma mem_comps_univ_self {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    CompIn G Finset.univ u ∈ Comps G Finset.univ := by
  classical
  exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩

lemma indR_deg_add_cross {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    {S : Finset (Fin n)} (hS : S = peelAux G (n + 1) Finset.univ)
    {R : Finset {v : Fin n // v ∈ S}} (hR : R ∈ Comps (indS G S) Finset.univ)
    (a : {u : {v : Fin n // v ∈ S} // u ∈ R}) :
    (crossNbrs G a.1.1).card + deg (indR G R) a = 3 := by
  have hbal := peelAux_deg3 G hdeg3 (n + 1) Finset.univ (by simp) a.1.1 (hS ▸ a.1.2)
  rw [← hS] at hbal
  have hdeg_eq : deg (indR G R) a = (hidNbrs G S a.1.1).card := by
    let f : {u : {v : Fin n // v ∈ S} // u ∈ R} → Fin n := fun b => b.1.1
    have hinj : Function.Injective f := fun b1 b2 heq => Subtype.ext (Subtype.ext heq)
    rw [deg, ← Finset.card_image_of_injective _ hinj]
    congr 1
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hidNbrs, f]
    constructor
    · rintro ⟨b, hadj, rfl⟩
      exact ⟨b.1.2, hadj⟩
    · rintro ⟨hwS, hadj⟩
      have hadjS : (indS G S).Adj a.1 ⟨w, hwS⟩ := hadj
      have hwR : (⟨w, hwS⟩ : {v : Fin n // v ∈ S}) ∈ R :=
        comps_univ_adj_mem (indS G S) hR a.2 hadjS
      exact ⟨⟨⟨w, hwS⟩, hwR⟩, hadj, rfl⟩
  omega

lemma setCol_core_iff_comps {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (S : Finset (Fin n))
    (x : Fin k → Fin 3) :
    SetCol G S x ↔ ∀ R ∈ Comps (indS G S) Finset.univ, SetColComp G R x := by
  constructor
  · rintro ⟨c, hc1, hc2⟩ R _
    refine ⟨fun a => c a.1, fun a b hadj => hc1 a.1 b.1 hadj, fun a i hadj => hc2 a.1 i hadj⟩
  · intro hall
    let cR : ∀ (R : Finset {v : Fin n // v ∈ S}), R ∈ Comps (indS G S) Finset.univ →
        {u : {v : Fin n // v ∈ S} // u ∈ R} → Fin 3 :=
      fun R hR => (hall R hR).choose
    have hcR : ∀ (R : Finset {v : Fin n // v ∈ S}) (hR : R ∈ Comps (indS G S) Finset.univ),
        ProperColor (indR G R) (cR R hR) ∧ ∀ a i, G.Adj (Sum.inl i) (Sum.inr a.1.1) → cR R hR a ≠ x i :=
      fun R hR => (hall R hR).choose_spec
    let c : {v : Fin n // v ∈ S} → Fin 3 := fun u =>
      cR (CompIn (indS G S) Finset.univ u)
         (mem_comps_univ_self (indS G S) u)
         ⟨u, mem_compIn_self (Finset.mem_univ _)⟩
    have hc_eq : ∀ {R1 R2 : Finset {v : Fin n // v ∈ S}}
        (h1 : R1 ∈ Comps (indS G S) Finset.univ) (h2 : R2 ∈ Comps (indS G S) Finset.univ)
        (z : {v : Fin n // v ∈ S}) (hz1 : z ∈ R1) (hz2 : z ∈ R2),
        R1 = R2 → cR R1 h1 ⟨z, hz1⟩ = cR R2 h2 ⟨z, hz2⟩ := by
      rintro R1 R2 h1 h2 z hz1 hz2 rfl; rfl
    refine ⟨c, ?_, ?_⟩
    · intro u w hadj
      let Ru := CompIn (indS G S) Finset.univ u
      let Rw := CompIn (indS G S) Finset.univ w
      have hwRu : w ∈ Ru := by
        dsimp only [Ru]
        rw [CompIn, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, SimpleGraph.Walk.cons hadj .nil, fun _ _ => Finset.mem_univ _⟩
      have heq : Rw = Ru := compIn_eq_of_mem (Finset.mem_univ _) hwRu
      have hc_w : c w = cR Ru (mem_comps_univ_self (indS G S) u) ⟨w, hwRu⟩ :=
        hc_eq (mem_comps_univ_self (indS G S) w) (mem_comps_univ_self (indS G S) u)
          w (mem_compIn_self (Finset.mem_univ _)) hwRu heq
      rw [hc_w]
      exact (hcR Ru (mem_comps_univ_self (indS G S) u)).1
        ⟨u, mem_compIn_self (Finset.mem_univ _)⟩ ⟨w, hwRu⟩ hadj
    · intro u i hadj
      exact (hcR _ (mem_comps_univ_self (indS G S) u)).2 ⟨u, mem_compIn_self (Finset.mem_univ _)⟩ i hadj

lemma noncactus_comp_always_col {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    {S : Finset (Fin n)} (hS : S = peelAux G (n + 1) Finset.univ)
    {R : Finset {v : Fin n // v ∈ S}} (hR : R ∈ Comps (indS G S) Finset.univ)
    (hcross : ∃ a ∈ R, 0 < (crossNbrs G a.1).card)
    (hnotcac : ¬ IsCactus (indR G R)) (x : Fin k → Fin 3) : SetColComp G R x := by
  have hconn := indR_conn G hR
  have hbal := indR_deg_add_cross G hdeg3 hS hR
  obtain ⟨u0, hu0, hpos0⟩ := hcross
  have hle2 : deg (indR G R) ⟨u0, hu0⟩ ≤ 2 := by
    have := hbal ⟨u0, hu0⟩
    dsimp only at this
    omega
  let L : {u : {v : Fin n // v ∈ S} // u ∈ R} → Finset (Fin 3) := fun a =>
    Finset.univ.filter (fun col => ∀ i : Fin k, G.Adj (Sum.inl i) (Sum.inr a.1.1) → col ≠ x i)
  have hL : ∀ a, deg (indR G R) a ≤ (L a).card := by
    intro a
    let forb : Finset (Fin 3) := (crossNbrs G a.1.1).image x
    have hcomp : Finset.univ \ forb ⊆ L a := by
      intro col hcol
      rw [Finset.mem_sdiff] at hcol
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hadj heq => hcol.2 ?_⟩
      rw [Finset.mem_image]
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, heq.symm⟩
    have h1 := Finset.card_le_card hcomp
    have hs : forb ⊆ Finset.univ := Finset.subset_univ _
    have hcs := Finset.card_sdiff_add_card_eq_card hs
    have h2 : forb.card ≤ (crossNbrs G a.1.1).card := Finset.card_image_le
    have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
    have h4 := hbal a
    omega
  obtain ⟨c, hcL, hpc⟩ := noncactus_list_colorable (Fintype.card {u : {v : Fin n // v ∈ S} // u ∈ R})
    {u : {v : Fin n // v ∈ S} // u ∈ R} (indR G R) L rfl hconn (fun a => by have := hbal a; omega)
    ⟨⟨u0, hu0⟩, hle2⟩ hnotcac hL
  refine ⟨c, hpc, fun a i hadj => ?_⟩
  have hca := hcL a
  rw [Finset.mem_filter] at hca
  exact hca.2 i hadj

lemma cross_sum_le {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (S : Finset (Fin n)) :
    (Finset.univ : Finset {v : Fin n // v ∈ S}).sum (fun v => (crossNbrs G v.1).card) ≤
      Finset.univ.sum (fun i : Fin k => (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card) := by
  calc (Finset.univ : Finset {v : Fin n // v ∈ S}).sum (fun v => (crossNbrs G v.1).card)
      = ∑ v : {v : Fin n // v ∈ S}, ∑ i : Fin k, (if G.Adj (Sum.inl i) (Sum.inr v.1) then 1 else 0) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [crossNbrs, Finset.card_filter]
    _ = ∑ i : Fin k, ∑ v : {v : Fin n // v ∈ S}, (if G.Adj (Sum.inl i) (Sum.inr v.1) then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ i : Fin k, ∑ v ∈ S, (if G.Adj (Sum.inl i) (Sum.inr v) then 1 else 0) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (Finset.sum_coe_sort S (fun v => if G.Adj (Sum.inl i) (Sum.inr v) then 1 else 0))
    _ ≤ ∑ i : Fin k, ∑ v : Fin n, (if G.Adj (Sum.inl i) (Sum.inr v) then 1 else 0) := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
    _ = Finset.univ.sum (fun i : Fin k => (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.card_filter]

def lv9 (x : Fin 9) : Fin 3 × Fin 3 :=
  (⟨x.1 / 3, by omega⟩, ⟨x.1 % 3, by omega⟩)

def lv9_inv (p : Fin 3 × Fin 3) : Fin 9 :=
  ⟨3 * p.1.1 + p.2.1, by omega⟩

lemma lv9_left_inv (p : Fin 3 × Fin 3) : lv9 (lv9_inv p) = p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

lemma lv9_right_inv (x : Fin 9) : lv9_inv (lv9 x) = x := by
  fin_cases x <;> decide

lemma fin3_ne_iff (a b : Fin 3) : a ≠ b ↔ b = a + 1 ∨ b = a + 2 := by
  fin_cases a <;> fin_cases b <;> decide

def wordFun {k : ℕ} (x : Fin k → Fin 3) : List Bool :=
  (List.ofFn (fun i : Fin k => List.ofFn (fun a : Fin 3 => decide (x i = a)))).flatten

lemma wordBit_lt (k : ℕ) (i : Fin k) (a : Fin 3) (len : ℕ) :
    3 * i.1 + a.1 < 3 * k + len := by
  have hi := i.2
  have ha := a.2
  omega

lemma wireAt_wordBit {k : ℕ} (st : CState (3 * k)) (i : Fin k) (a : Fin 3)
    (x : Fin k → Fin 3) :
    wireAt st (3 * i.1 + a.1) (wordFun x) = decide (x i = a) := by
  dsimp only [wireAt, CState.toCircuit, PEqualNP.CircuitLowerBounds.Circuit.wires]
  change (st.gates.foldl (fun w g => CStep g w) (wordFun x)).getD (3 * i.1 + a.1) false = _
  obtain ⟨suf, hsuf⟩ := foldl_cstep_prefix st.gates (wordFun x)
  rw [hsuf]
  have hlen : (wordFun x).length = 3 * k := word_length k x
  have hlt : 3 * i.1 + a.1 < (wordFun x).length := by rw [hlen]; exact wordBit_lt k i a 0
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hlt]
  dsimp only [wordFun]
  simpa [List.getD_eq_getElem?_getD] using word_getD k x i a

def emitNeWire {k : ℕ} (st : CState (3 * k)) (j : Fin k) (c : Fin 3) : CState (3 * k) × ℕ :=
  emitOr2 st (3 * j.1 + (c + 1).1) (3 * j.1 + (c + 2).1)
    (wordBit_lt k j (c + 1) _) (wordBit_lt k j (c + 2) _)

lemma emitNeWire_bound {k : ℕ} (st : CState (3 * k)) (j : Fin k) (c : Fin 3) :
    st.gates <+: (emitNeWire st j c).1.gates ∧
    (emitNeWire st j c).2 < 3 * k + (emitNeWire st j c).1.gates.length ∧
    (emitNeWire st j c).1.gates.length = st.gates.length + 1 :=
  emitOr2_bound st _ _ _ _

lemma emitNeWire_eval {k : ℕ} (st : CState (3 * k)) (j : Fin k) (c : Fin 3) (x : Fin k → Fin 3) :
    wireAt (emitNeWire st j c).1 (emitNeWire st j c).2 (wordFun x) = true ↔ x j ≠ c := by
  dsimp only [emitNeWire]
  rw [emitOr2_wireAt _ _ _ _ _ (wordFun x) (word_length k x)]
  rw [wireAt_wordBit, wireAt_wordBit, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rw [ne_comm, fin3_ne_iff c (x j)]

def emitTermBranch {k : ℕ} (st : CState (3 * k)) (p : Fin k × Fin k) (c : Fin 3) :
    CState (3 * k) × ℕ :=
  let n0 := emitNeWire st p.2 c
  have hn0 := emitNeWire_bound st p.2 c
  emitAnd2 n0.1 (3 * p.1.1 + c.1) n0.2 (wordBit_lt k p.1 c _) hn0.2.1

lemma emitTermBranch_bound {k : ℕ} (st : CState (3 * k)) (p : Fin k × Fin k) (c : Fin 3) :
    st.gates <+: (emitTermBranch st p c).1.gates ∧
    (emitTermBranch st p c).2 < 3 * k + (emitTermBranch st p c).1.gates.length ∧
    (emitTermBranch st p c).1.gates.length = st.gates.length + 2 := by
  dsimp only [emitTermBranch]
  have h1 := emitNeWire_bound st p.2 c
  have h2 := emitAnd2_bound (emitNeWire st p.2 c).1 (3 * p.1.1 + c.1) (emitNeWire st p.2 c).2
    (wordBit_lt k p.1 c _) h1.2.1
  refine ⟨prefix_trans h1.1 h2.1, h2.2.1, ?_⟩
  omega

lemma emitTermBranch_eval {k : ℕ} (st : CState (3 * k)) (p : Fin k × Fin k) (c : Fin 3)
    (x : Fin k → Fin 3) :
    wireAt (emitTermBranch st p c).1 (emitTermBranch st p c).2 (wordFun x) = true ↔
      (x p.1 = c ∧ x p.2 ≠ c) := by
  dsimp only [emitTermBranch]
  have h1 := emitNeWire_bound st p.2 c
  rw [emitAnd2_wireAt _ _ _ _ _ (wordFun x) (word_length k x), Bool.and_eq_true]
  rw [wireAt_wordBit, decide_eq_true_eq, emitNeWire_eval]

def emitTermEdge {k : ℕ} (st : CState (3 * k)) (falseW : ℕ) (hf : falseW < 3 * k + st.gates.length)
    (p : Fin k × Fin k) : CState (3 * k) × ℕ :=
  let b0 := emitTermBranch st p 0
  have hb0 := emitTermBranch_bound st p 0
  let b1 := emitTermBranch b0.1 p 1
  have hb1 := emitTermBranch_bound b0.1 p 1
  let b2 := emitTermBranch b1.1 p 2
  have hb2 := emitTermBranch_bound b1.1 p 2
  have hb0_lt : b0.2 < 3 * k + b2.1.gates.length := by
    have := hb0.2.1; have := hb1.1.length_le; have := hb2.1.length_le
    dsimp only [b0, b1, b2] at *; omega
  have hb1_lt : b1.2 < 3 * k + b2.1.gates.length := by
    have := hb1.2.1; have := hb2.1.length_le
    dsimp only [b1, b2] at *; omega
  have hf_lt : falseW < 3 * k + b2.1.gates.length := by
    have := hb0.1.length_le; have := hb1.1.length_le; have := hb2.1.length_le
    dsimp only [b0, b1, b2] at *; omega
  emitOrList b2.1 falseW hf_lt [b0.2, b1.2, b2.2] (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hb0_lt
    · exact hb1_lt
    · exact hb2.2.1)

lemma emitTermEdge_bound {k : ℕ} (st : CState (3 * k)) (falseW : ℕ)
    (hf : falseW < 3 * k + st.gates.length) (p : Fin k × Fin k) :
    st.gates <+: (emitTermEdge st falseW hf p).1.gates ∧
    (emitTermEdge st falseW hf p).2 < 3 * k + (emitTermEdge st falseW hf p).1.gates.length ∧
    (emitTermEdge st falseW hf p).1.gates.length = st.gates.length + 9 := by
  dsimp only [emitTermEdge]
  let b0 := emitTermBranch st p 0
  have hb0 : st.gates <+: b0.1.gates ∧ b0.2 < 3 * k + b0.1.gates.length ∧
      b0.1.gates.length = st.gates.length + 2 := emitTermBranch_bound st p 0
  let b1 := emitTermBranch b0.1 p 1
  have hb1 : b0.1.gates <+: b1.1.gates ∧ b1.2 < 3 * k + b1.1.gates.length ∧
      b1.1.gates.length = b0.1.gates.length + 2 := emitTermBranch_bound b0.1 p 1
  let b2 := emitTermBranch b1.1 p 2
  have hb2 : b1.1.gates <+: b2.1.gates ∧ b2.2 < 3 * k + b2.1.gates.length ∧
      b2.1.gates.length = b1.1.gates.length + 2 := emitTermBranch_bound b1.1 p 2
  have hb0_lt : b0.2 < 3 * k + b2.1.gates.length := by
    have := hb0.2.1; have := hb1.1.length_le; have := hb2.1.length_le; omega
  have hb1_lt : b1.2 < 3 * k + b2.1.gates.length := by
    have := hb1.2.1; have := hb2.1.length_le; omega
  have hf_lt : falseW < 3 * k + b2.1.gates.length := by
    have := hb0.1.length_le; have := hb1.1.length_le; have := hb2.1.length_le; omega
  have hws : ∀ w ∈ [b0.2, b1.2, b2.2], w < 3 * k + b2.1.gates.length := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hb0_lt
    · exact hb1_lt
    · exact hb2.2.1
  have ho := emitOrList_bound b2.1 falseW hf_lt [b0.2, b1.2, b2.2] hws
  refine ⟨prefix_trans hb0.1 (prefix_trans hb1.1 (prefix_trans hb2.1 ho.1)), ho.2.1, ?_⟩
  rw [ho.2.2, hb2.2.2, hb1.2.2, hb0.2.2]
  simp

lemma emitTermEdge_eval {k : ℕ} (st : CState (3 * k)) (falseW : ℕ)
    (hf : falseW < 3 * k + st.gates.length)
    (p : Fin k × Fin k) (x : Fin k → Fin 3)
    (hf_eval : wireAt st falseW (wordFun x) = false) :
    wireAt (emitTermEdge st falseW hf p).1 (emitTermEdge st falseW hf p).2 (wordFun x) = true ↔
      x p.1 ≠ x p.2 := by
  dsimp only [emitTermEdge]
  let b0 := emitTermBranch st p 0
  have hb0 : st.gates <+: b0.1.gates ∧ b0.2 < 3 * k + b0.1.gates.length ∧
      b0.1.gates.length = st.gates.length + 2 := emitTermBranch_bound st p 0
  let b1 := emitTermBranch b0.1 p 1
  have hb1 : b0.1.gates <+: b1.1.gates ∧ b1.2 < 3 * k + b1.1.gates.length ∧
      b1.1.gates.length = b0.1.gates.length + 2 := emitTermBranch_bound b0.1 p 1
  let b2 := emitTermBranch b1.1 p 2
  have hb2 : b1.1.gates <+: b2.1.gates ∧ b2.2 < 3 * k + b2.1.gates.length ∧
      b2.1.gates.length = b1.1.gates.length + 2 := emitTermBranch_bound b1.1 p 2
  have hpre0 : st.gates <+: b2.1.gates := prefix_trans hb0.1 (prefix_trans hb1.1 hb2.1)
  have hpre_b0 : b0.1.gates <+: b2.1.gates := prefix_trans hb1.1 hb2.1
  have ho := emitOrList_eval b2.1 falseW (by
    have := hb0.1.length_le; have := hb1.1.length_le; have := hb2.1.length_le; omega)
    [b0.2, b1.2, b2.2] (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · have := hb0.2.1; have := hb1.1.length_le; have := hb2.1.length_le; omega
      · have := hb1.2.1; have := hb2.1.length_le; omega
      · exact hb2.2.1) (wordFun x) (word_length k x)
  change wireAt (emitOrList b2.1 falseW _ _ _).1 (emitOrList b2.1 falseW _ _ _).2 (wordFun x) = true ↔ _
  rw [ho]
  rw [CState.wireAt_stable hpre0 hf (wordFun x) (word_length k x), hf_eval]
  have he0 : wireAt b2.1 b0.2 (wordFun x) = true ↔ x p.1 = 0 ∧ x p.2 ≠ 0 := by
    rw [CState.wireAt_stable hpre_b0 hb0.2.1 (wordFun x) (word_length k x)]
    exact emitTermBranch_eval st p 0 x
  have he1 : wireAt b2.1 b1.2 (wordFun x) = true ↔ x p.1 = 1 ∧ x p.2 ≠ 1 := by
    rw [CState.wireAt_stable hb2.1 hb1.2.1 (wordFun x) (word_length k x)]
    exact emitTermBranch_eval b0.1 p 1 x
  have he2 : wireAt b2.1 b2.2 (wordFun x) = true ↔ x p.1 = 2 ∧ x p.2 ≠ 2 :=
    emitTermBranch_eval b1.1 p 2 x
  constructor
  · rintro (hfalse | ⟨w, hw, hwt⟩)
    · simp at hfalse
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · rcases he0.mp hwt with ⟨h1, h2⟩; rw [h1]; exact fun h => h2 h.symm
      · rcases he1.mp hwt with ⟨h1, h2⟩; rw [h1]; exact fun h => h2 h.symm
      · rcases he2.mp hwt with ⟨h1, h2⟩; rw [h1]; exact fun h => h2 h.symm
  · intro hne
    right
    have h012 : x p.1 = 0 ∨ x p.1 = 1 ∨ x p.1 = 2 := by omega
    rcases h012 with h | h | h
    · exact ⟨b0.2, by simp, he0.mpr ⟨h, fun h2 => hne (h.trans h2.symm)⟩⟩
    · exact ⟨b1.2, by simp, he1.mpr ⟨h, fun h2 => hne (h.trans h2.symm)⟩⟩
    · exact ⟨b2.2, by simp, he2.mpr ⟨h, fun h2 => hne (h.trans h2.symm)⟩⟩

def evalOpt {k : ℕ} (x : Fin k → Fin 3) : Option (Fin k × Fin 3) → Fin k → Fin 3
  | none => x
  | some (i, a) => Function.update x i a

def emitLitNe {k : ℕ} (st : CState (3 * k)) (trueW falseW : ℕ) (j : Fin k) (c : Fin 3) :
    Option (Fin k × Fin 3) → CState (3 * k) × ℕ
  | none => emitNeWire st j c
  | some (i, a) => if j = i then (st, if c ≠ a then trueW else falseW) else emitNeWire st j c

lemma emitLitNe_bound {k : ℕ} (st : CState (3 * k)) (trueW falseW : ℕ)
    (ht : trueW < 3 * k + st.gates.length) (hf : falseW < 3 * k + st.gates.length)
    (j : Fin k) (c : Fin 3) (upd : Option (Fin k × Fin 3)) :
    st.gates <+: (emitLitNe st trueW falseW j c upd).1.gates ∧
    (emitLitNe st trueW falseW j c upd).2 < 3 * k + (emitLitNe st trueW falseW j c upd).1.gates.length ∧
    (emitLitNe st trueW falseW j c upd).1.gates.length ≤ st.gates.length + 1 := by
  cases upd with
  | none =>
    have hb := emitNeWire_bound st j c
    dsimp only [emitLitNe]
    exact ⟨hb.1, hb.2.1, by omega⟩
  | some p =>
    dsimp only [emitLitNe]
    split_ifs with hji ha
    · exact ⟨List.prefix_rfl, ht, Nat.le_succ _⟩
    · exact ⟨List.prefix_rfl, hf, Nat.le_succ _⟩
    · have hb := emitNeWire_bound st j c
      exact ⟨hb.1, hb.2.1, by omega⟩

lemma emitLitNe_eval {k : ℕ} (st : CState (3 * k)) (trueW falseW : ℕ)
    (j : Fin k) (c : Fin 3) (upd : Option (Fin k × Fin 3)) (x : Fin k → Fin 3)
    (ht_eval : wireAt st trueW (wordFun x) = true)
    (hf_eval : wireAt st falseW (wordFun x) = false) :
    wireAt (emitLitNe st trueW falseW j c upd).1 (emitLitNe st trueW falseW j c upd).2 (wordFun x) = true ↔
      c ≠ evalOpt x upd j := by
  cases upd with
  | none =>
    dsimp only [emitLitNe, evalOpt]
    exact (emitNeWire_eval st j c x).trans ne_comm
  | some p =>
    rcases p with ⟨i, a⟩
    dsimp only [emitLitNe, evalOpt]
    split_ifs with hji ha
    · subst hji; simp [ht_eval, Function.update_self, ha]
    · subst hji; simp [hf_eval, Function.update_self, ha]
    · simp [Function.update_of_ne hji, emitNeWire_eval, ne_comm]

noncomputable def emitCrossList {k : ℕ} (st : CState (3 * k)) (trueW falseW : ℕ)
    (ht : trueW < 3 * k + st.gates.length) (hf : falseW < 3 * k + st.gates.length)
    (c : Fin 3) (upd : Option (Fin k × Fin 3)) :
    ∀ (is : List (Fin k)) (acc : ℕ), acc < 3 * k + st.gates.length →
      { p : CState (3 * k) × ℕ //
        st.gates <+: p.1.gates ∧
        p.2 < 3 * k + p.1.gates.length ∧
        p.1.gates.length ≤ st.gates.length + 2 * is.length ∧
        ∀ x : Fin k → Fin 3,
          wireAt st trueW (wordFun x) = true →
          wireAt st falseW (wordFun x) = false →
          (wireAt p.1 p.2 (wordFun x) = true ↔
            wireAt st acc (wordFun x) = true ∧ ∀ j ∈ is, c ≠ evalOpt x upd j) }
  | [], acc, hacc =>
    ⟨(st, acc), List.prefix_rfl, hacc, by simp, fun _ _ _ => by simp⟩
  | j :: tl, acc, hacc => by
    let p1 := emitLitNe st trueW falseW j c upd
    have hb1 : st.gates <+: p1.1.gates ∧ p1.2 < 3 * k + p1.1.gates.length ∧
        p1.1.gates.length ≤ st.gates.length + 1 := emitLitNe_bound st trueW falseW ht hf j c upd
    have hlen1 : st.gates.length ≤ p1.1.gates.length := hb1.1.length_le
    let p2 := emitAnd2 p1.1 acc p1.2 (by omega) hb1.2.1
    have hb2 : p1.1.gates <+: p2.1.gates ∧ p2.2 < 3 * k + p2.1.gates.length ∧
        p2.1.gates.length = p1.1.gates.length + 1 := emitAnd2_bound p1.1 acc p1.2 (by omega) hb1.2.1
    have hpre12 : st.gates <+: p2.1.gates := prefix_trans hb1.1 hb2.1
    have hlen12 : st.gates.length ≤ p2.1.gates.length := hpre12.length_le
    let rest := emitCrossList p2.1 trueW falseW (by omega) (by omega) c upd tl p2.2 hb2.2.1
    refine ⟨rest.1, prefix_trans hpre12 rest.2.1, rest.2.2.1, ?_, fun x ht_ev hf_ev => ?_⟩
    · have g1 : p1.1.gates.length ≤ st.gates.length + 1 := hb1.2.2
      have g2 : p2.1.gates.length = p1.1.gates.length + 1 := hb2.2.2
      have g3 : rest.1.1.gates.length ≤ p2.1.gates.length + 2 * tl.length := rest.2.2.2.1
      rw [List.length_cons]
      omega
    · have ht2 : wireAt p2.1 trueW (wordFun x) = true := by
        rw [CState.wireAt_stable hpre12 ht (wordFun x) (word_length k x)]; exact ht_ev
      have hf2 : wireAt p2.1 falseW (wordFun x) = false := by
        rw [CState.wireAt_stable hpre12 hf (wordFun x) (word_length k x)]; exact hf_ev
      rw [rest.2.2.2.2 x ht2 hf2]
      have he2 := emitAnd2_wireAt p1.1 acc p1.2 (by omega) hb1.2.1 (wordFun x) (word_length k x)
      change wireAt p2.1 p2.2 (wordFun x) = _ at he2
      rw [he2, Bool.and_eq_true, CState.wireAt_stable hb1.1 hacc (wordFun x) (word_length k x),
        emitLitNe_eval st trueW falseW j c upd x ht_ev hf_ev]
      simp [and_assoc, and_comm, and_left_comm]

noncomputable def emitVWire1 {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (st : CState (3 * k)) (trueW falseW : ℕ)
    (ht : trueW < 3 * k + st.gates.length) (hf : falseW < 3 * k + st.gates.length)
    (v : Fin n) (upd : Option (Fin k × Fin 3)) :
    { p : CState (3 * k) × (Fin 3 → ℕ) //
      st.gates <+: p.1.gates ∧
      (∀ c, p.2 c < 3 * k + p.1.gates.length) ∧
      p.1.gates.length ≤ st.gates.length + 6 * (crossNbrs G v).card ∧
      ∀ x : Fin k → Fin 3,
        wireAt st trueW (wordFun x) = true →
        wireAt st falseW (wordFun x) = false →
        ∀ c, wireAt p.1 (p.2 c) (wordFun x) = true ↔
          ∀ i : Fin k, G.Adj (Sum.inl i) (Sum.inr v) → c ≠ evalOpt x upd i } := by
  let is := (crossNbrs G v).toList
  have his_len : is.length = (crossNbrs G v).card := Finset.length_toList _
  let p0 := emitCrossList st trueW falseW ht hf 0 upd is trueW ht
  have hpre0_st : st.gates <+: p0.1.1.gates := p0.2.1
  have hlen0 : st.gates.length ≤ p0.1.1.gates.length := hpre0_st.length_le
  let p1 := emitCrossList p0.1.1 trueW falseW (by omega) (by omega) 1 upd is trueW (by omega)
  have hpre1_0 : p0.1.1.gates <+: p1.1.1.gates := p1.2.1
  have hlen1 : p0.1.1.gates.length ≤ p1.1.1.gates.length := hpre1_0.length_le
  let p2 := emitCrossList p1.1.1 trueW falseW (by omega) (by omega) 2 upd is trueW (by omega)
  have hpre2_1 : p1.1.1.gates <+: p2.1.1.gates := p2.2.1
  have hlen2 : p1.1.1.gates.length ≤ p2.1.1.gates.length := hpre2_1.length_le
  let f : Fin 3 → ℕ := fun c => match c with | 0 => p0.1.2 | 1 => p1.1.2 | 2 => p2.1.2
  have hpre02 : p0.1.1.gates <+: p2.1.1.gates := prefix_trans hpre1_0 hpre2_1
  have hpre0 : st.gates <+: p2.1.1.gates := prefix_trans hpre0_st hpre02
  refine ⟨(p2.1.1, f), hpre0, ?_, ?_, fun x ht_ev hf_ev c => ?_⟩
  · intro c
    have hp0_lt : p0.1.2 < 3 * k + p0.1.1.gates.length := p0.2.2.1
    have hp1_lt : p1.1.2 < 3 * k + p1.1.1.gates.length := p1.2.2.1
    have hp2_lt : p2.1.2 < 3 * k + p2.1.1.gates.length := p2.2.2.1
    fin_cases c
    · dsimp only [f]; omega
    · dsimp only [f]; omega
    · dsimp only [f]; exact hp2_lt
  · have g0 : p0.1.1.gates.length ≤ st.gates.length + 2 * is.length := p0.2.2.2.1
    have g1 : p1.1.1.gates.length ≤ p0.1.1.gates.length + 2 * is.length := p1.2.2.2.1
    have g2 : p2.1.1.gates.length ≤ p1.1.1.gates.length + 2 * is.length := p2.2.2.2.1
    dsimp only
    omega
  · have ht0 : wireAt p0.1.1 trueW (wordFun x) = true := by
      rw [CState.wireAt_stable hpre0_st ht (wordFun x) (word_length k x)]; exact ht_ev
    have hf0 : wireAt p0.1.1 falseW (wordFun x) = false := by
      rw [CState.wireAt_stable hpre0_st hf (wordFun x) (word_length k x)]; exact hf_ev
    have ht1 : wireAt p1.1.1 trueW (wordFun x) = true := by
      rw [CState.wireAt_stable hpre1_0 (by omega) (wordFun x) (word_length k x)]; exact ht0
    have hf1 : wireAt p1.1.1 falseW (wordFun x) = false := by
      rw [CState.wireAt_stable hpre1_0 (by omega) (wordFun x) (word_length k x)]; exact hf0
    have his_iff : ∀ col : Fin 3,
        (∀ j ∈ is, col ≠ evalOpt x upd j) ↔ ∀ i : Fin k, G.Adj (Sum.inl i) (Sum.inr v) → col ≠ evalOpt x upd i := by
      intro col
      simp only [is, Finset.mem_toList, crossNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases c
    · dsimp only [f]
      rw [CState.wireAt_stable hpre02 p0.2.2.1 (wordFun x) (word_length k x),
        p0.2.2.2.2 x ht_ev hf_ev]
      simp [ht_ev, his_iff 0]
    · dsimp only [f]
      rw [CState.wireAt_stable hpre2_1 p1.2.2.1 (wordFun x) (word_length k x),
        p1.2.2.2.2 x ht0 hf0]
      simp [ht0, his_iff 1]
    · dsimp only [f]
      rw [p2.2.2.2.2 x ht1 hf1]
      simp [ht1, his_iff 2]

def staticOKV {V : Type} [Fintype V] (K T : SimpleGraph V) [DecidableRel K.Adj] [DecidableRel T.Adj]
    (v : V) (p : Fin 3 × Fin 3) : Prop :=
  (∀ e ∈ K.edgeFinset \ T.edgeFinset, edgeB e = v → p.2 = p.1) ∧
  (∀ e ∈ K.edgeFinset \ T.edgeFinset, edgeA e = v → p.1 ≠ p.2)

noncomputable def mkVWire {V : Type} [Fintype V] (K T : SimpleGraph V)
    [DecidableRel K.Adj] [DecidableRel T.Adj] (falseW : ℕ)
    (colW : V → Fin 3 → ℕ) (u : V) (lv : Fin 9) : ℕ :=
  if staticOKV K T u (lv9 lv) then colW u (lv9 lv).1 else falseW

lemma mkVWire_eval {k n : ℕ} {G : SimpleGraph (Fin k ⊕ Fin n)} {S : Finset (Fin n)}
    {R : Finset {v : Fin n // v ∈ S}}
    (K T : SimpleGraph {u : {v : Fin n // v ∈ S} // u ∈ R})
    (hTle : T ≤ K) (hTconn : Conn T) [DecidableRel K.Adj] [DecidableRel T.Adj]
    (st : CState (3 * k)) (falseW : ℕ) (colW : {u : {v : Fin n // v ∈ S} // u ∈ R} → Fin 3 → ℕ)
    (x : Fin k → Fin 3) (y : Fin k → Fin 3)
    (hf_ev : wireAt st falseW (wordFun x) = false)
    (hcol_ev : ∀ u c, wireAt st (colW u c) (wordFun x) = true ↔
      ∀ i : Fin k, G.Adj (Sum.inl i) (Sum.inr u.1.1) → c ≠ y i)
    (u : {u : {v : Fin n // v ∈ S} // u ∈ R}) (lv : Fin 9) :
    wireAt st (mkVWire K T falseW colW u lv) (wordFun x) = true ↔
      okV_cactus K T hTle hTconn
        (fun w col => ∀ i : Fin k, G.Adj (Sum.inl i) (Sum.inr w.1.1) → col ≠ y i) u (lv9 lv) := by
  by_cases hs : staticOKV K T u (lv9 lv)
  · simp only [mkVWire, if_pos hs, hcol_ev u (lv9 lv).1, okV_cactus]
    have h1 := hs.1
    have h2 := hs.2
    exact ⟨fun h => ⟨h, h1, h2⟩, fun h => h.1⟩
  · simp only [mkVWire, if_neg hs, hf_ev, okV_cactus]
    constructor
    · intro h; simp at h
    · rintro ⟨_, h1, h2⟩; exact absurd ⟨h1, h2⟩ hs

noncomputable def emitAllVWiresAux {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (S : Finset (Fin n)) (R : Finset {v : Fin n // v ∈ S})
    (st : CState (3 * k)) (trueW falseW : ℕ)
    (ht : trueW < 3 * k + st.gates.length) (hf : falseW < 3 * k + st.gates.length) :
    ∀ (us : List {u : {v : Fin n // v ∈ S} // u ∈ R})
      (acc : {u : {v : Fin n // v ∈ S} // u ∈ R} → Fin 3 → ℕ),
      (∀ u c, acc u c < 3 * k + st.gates.length) →
      { p : CState (3 * k) × ({u : {v : Fin n // v ∈ S} // u ∈ R} → Fin 3 → ℕ) //
        st.gates <+: p.1.gates ∧
        (∀ u c, p.2 u c < 3 * k + p.1.gates.length) ∧
        p.1.gates.length ≤ st.gates.length + 6 * (us.map (fun u => (crossNbrs G u.1.1).card)).sum ∧
        (∀ u, u ∉ us → p.2 u = acc u) ∧
        (∀ u ∈ us, ∀ x : Fin k → Fin 3,
          wireAt st trueW (wordFun x) = true →
          wireAt st falseW (wordFun x) = false →
          ∀ c, wireAt p.1 (p.2 u c) (wordFun x) = true ↔
            ∀ i : Fin k, G.Adj (Sum.inl i) (Sum.inr u.1.1) → c ≠ x i) }
  | [], acc, hacc =>
    ⟨(st, acc), List.prefix_rfl, hacc, by simp, fun _ _ => rfl, fun _ h => by simp at h⟩
  | u0 :: tl, acc, hacc => by
    let p1 := emitVWire1 G st trueW falseW ht hf u0.1.1 none
    have hpre1 := p1.2.1
    have hlen1 : st.gates.length ≤ p1.1.1.gates.length := hpre1.length_le
    let f1 : {u : {v : Fin n // v ∈ S} // u ∈ R} → Fin 3 → ℕ :=
      fun u => if u = u0 then p1.1.2 else acc u
    have hf1 : ∀ u c, f1 u c < 3 * k + p1.1.1.gates.length := fun u c => by
      dsimp only [f1]
      split_ifs
      · exact p1.2.2.1 c
      · have := hacc u c; omega
    let rest := emitAllVWiresAux G S R p1.1.1 trueW falseW (by omega) (by omega) tl f1 hf1
    have hpre2 := rest.2.1
    refine ⟨rest.1, prefix_trans hpre1 hpre2, rest.2.2.1, ?_, ?_, fun u hu x ht_ev hf_ev c => ?_⟩
    · have g1 := p1.2.2.2.1
      have g2 := rest.2.2.2.1
      simp only [List.map_cons, List.sum_cons]
      omega
    · intro u hnot
      have hne : u ≠ u0 := fun h => hnot (by simp [h])
      have hnot_tl : u ∉ tl := fun h => hnot (by simp [h])
      rw [rest.2.2.2.2.1 u hnot_tl]
      simp [f1, hne]
    · by_cases hutl : u ∈ tl
      · have ht1 : wireAt p1.1.1 trueW (wordFun x) = true := by
          rw [CState.wireAt_stable hpre1 ht (wordFun x) (word_length k x)]; exact ht_ev
        have hf1_ev : wireAt p1.1.1 falseW (wordFun x) = false := by
          rw [CState.wireAt_stable hpre1 hf (wordFun x) (word_length k x)]; exact hf_ev
        exact rest.2.2.2.2.2 u hutl x ht1 hf1_ev c
      · have hu0 : u = u0 := by
          simp only [List.mem_cons] at hu
          rcases hu with rfl | h
          · rfl
          · exact absurd h hutl
        subst hu0
        rw [rest.2.2.2.2.1 u hutl]
        simp only [f1, if_pos rfl]
        rw [CState.wireAt_stable hpre2 (p1.2.2.1 c) (wordFun x) (word_length k x)]
        simpa [evalOpt] using p1.2.2.2.2 x ht_ev hf_ev c

def okL_G {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (S : Finset (Fin n))
    (R : Finset {v : Fin n // v ∈ S}) (x : Fin k → Fin 3)
    (u : {u : {v : Fin n // v ∈ S} // u ∈ R}) (c : Fin 3) : Prop :=
  ∀ i : Fin k, G.Adj (Sum.inl i) (Sum.inr u.1.1) → c ≠ x i

lemma validDom_iff_setColComp {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (S : Finset (Fin n)) (R : Finset {v : Fin n // v ∈ S})
    (T : SimpleGraph {u : {v : Fin n // v ∈ S} // u ∈ R})
    (hTle : T ≤ indR G R) (hTconn : Conn T) (hcac : IsCactus (indR G R))
    (hdeg3 : ∀ u, deg (indR G R) u ≤ 3) (x : Fin k → Fin 3) :
    ValidDom T
      (fun u lv => okV_cactus (indR G R) T hTle hTconn (okL_G G S R x) u (lv9 lv))
      (fun u w lu lw => okE_cactus (indR G R) T hTconn u w (lv9 lu) (lv9 lw))
      Finset.univ none none 0 0 ↔ SetColComp G R x := by
  have hiff := cactus_iff_tree_labels (indR G R) T hTle hTconn hcac hdeg3 (okL_G G S R x)
  rw [show SetColComp G R x ↔ (∃ c, ProperColor (indR G R) c ∧ ∀ v, okL_G G S R x v (c v)) from Iff.rfl, hiff]
  constructor
  · rintro ⟨φ, hV, hE, _, _⟩
    exact ⟨fun v => lv9 (φ v), fun v => hV v (Finset.mem_univ _),
      fun u w hadj => hE u (Finset.mem_univ _) w (Finset.mem_univ _) hadj⟩
  · rintro ⟨ψ, hV, hE⟩
    refine ⟨fun v => lv9_inv (ψ v), ?_, ?_, fun _ _ _ hb => by simp at hb, fun _ _ _ hb => by simp at hb⟩
    · intro v _; rw [lv9_left_inv]; exact hV v
    · intro u _ w _ hadj; rw [lv9_left_inv, lv9_left_inv]; exact hE u w hadj

structure CacBundle {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (S : Finset (Fin n)) where
  R : Finset {v : Fin n // v ∈ S}
  hR : R ∈ Comps (indS G S) Finset.univ
  hcac : IsCactus (indR G R)
  hcross : ∃ a ∈ R, 0 < (crossNbrs G a.1).card
  T : SimpleGraph {u : {v : Fin n // v ∈ S} // u ∈ R}
  hTle : T ≤ indR G R
  hTconn : Conn T
  hTacyc : IsAcyc T
  vWire : {u : {v : Fin n // v ∈ S} // u ∈ R} → Fin 9 → ℕ
  evalT : SepEvalTree {u : {v : Fin n // v ∈ S} // u ∈ R}

def CacBundle.okE {k n : ℕ} {G : SimpleGraph (Fin k ⊕ Fin n)} {S : Finset (Fin n)}
    (b : CacBundle G S) (u w : {u : {v : Fin n // v ∈ S} // u ∈ b.R}) (lu lw : Fin 9) : Prop :=
  okE_cactus (indR G b.R) b.T b.hTconn u w (lv9 lu) (lv9 lw)

lemma CacBundle.okE_symm {k n : ℕ} {G : SimpleGraph (Fin k ⊕ Fin n)} {S : Finset (Fin n)}
    (b : CacBundle G S) : ∀ u w lu lw, b.okE u w lu lw → b.okE w u lw lu :=
  fun _ _ _ _ h => okE_cactus_symm h

def CacBundle.WF {k n : ℕ} {G : SimpleGraph (Fin k ⊕ Fin n)} {S : Finset (Fin n)}
    (b : CacBundle G S) (st : CState (3 * k)) : Prop :=
  (∀ u lv, b.vWire u lv < 3 * k + st.gates.length) ∧
  b.evalT.Valid st b.T b.okE b.vWire ∧
  b.evalT.dom = Finset.univ ∧
  b.evalT.b0 = none ∧
  b.evalT.b1 = none

lemma CacBundle.wf_mono {k n : ℕ} {G : SimpleGraph (Fin k ⊕ Fin n)} {S : Finset (Fin n)}
    {b : CacBundle G S} {st1 st2 : CState (3 * k)} (hpre : st1.gates <+: st2.gates)
    (hwf : b.WF st1) : b.WF st2 :=
  ⟨fun u lv => by have := hwf.1 u lv; have := hpre.length_le; omega,
   SepEvalTree.valid_mono hpre hwf.1 b.evalT hwf.2.1, hwf.2.2⟩

lemma CacBundle.out_lt {k n : ℕ} {G : SimpleGraph (Fin k ⊕ Fin n)} {S : Finset (Fin n)}
    {b : CacBundle G S} {st : CState (3 * k)} (hwf : b.WF st) :
    b.evalT.tab 0 0 < 3 * k + st.gates.length :=
  SepEvalTree.valid_tab_lt b.evalT hwf.2.1 0 0

lemma CacBundle.out_eval {k n : ℕ} {G : SimpleGraph (Fin k ⊕ Fin n)} {S : Finset (Fin n)}
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    (hS : S = peelAux G (n + 1) Finset.univ)
    {b : CacBundle G S} {st : CState (3 * k)} (hwf : b.WF st)
    (x y : Fin k → Fin 3)
    (hmatch : ∀ u lv, wireAt st (b.vWire u lv) (wordFun x) = true ↔
      okV_cactus (indR G b.R) b.T b.hTle b.hTconn (okL_G G S b.R y) u (lv9 lv)) :
    wireAt st (b.evalT.tab 0 0) (wordFun x) = true ↔ SetColComp G b.R y := by
  have hval := hwf.2.1
  have hdom := hwf.2.2.1
  have hb0 := hwf.2.2.2.1
  have hb1 := hwf.2.2.2.2
  cases ht : b.evalT with
  | node sep b0 b1 dom tab cs =>
    rw [ht] at hval hdom hb0 hb1
    dsimp only [SepEvalTree.dom, SepEvalTree.b0, SepEvalTree.b1] at hdom hb0 hb1
    subst hdom hb0 hb1
    unfold SepEvalTree.Valid at hval
    dsimp only [SepEvalTree.tab]
    rw [hval.2.2.2 (wordFun x) (fun u lv => okV_cactus (indR G b.R) b.T b.hTle b.hTconn (okL_G G S b.R y) u (lv9 lv))
      (word_length k x) (fun v _ lv => hmatch v lv) 0 0]
    have hdeg_R : ∀ u, deg (indR G b.R) u ≤ 3 := fun u => by
      have := indR_deg_add_cross G hdeg3 hS b.hR u
      omega
    exact validDom_iff_setColComp G S b.R b.T b.hTle b.hTconn b.hcac hdeg_R y

lemma indR_card_le_3cross {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    {S : Finset (Fin n)} (hS : S = peelAux G (n + 1) Finset.univ)
    {R : Finset {v : Fin n // v ∈ S}} (hR : R ∈ Comps (indS G S) Finset.univ)
    (hcac : IsCactus (indR G R)) (hne : R.Nonempty) :
    Fintype.card {u : {v : Fin n // v ∈ S} // u ∈ R} ≤
      3 * (Finset.univ : Finset {u : {v : Fin n // v ∈ S} // u ∈ R}).sum (fun u => (crossNbrs G u.1.1).card) := by
  haveI : Nonempty {u : {v : Fin n // v ∈ S} // u ∈ R} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hcb := cactus_cross_card_bound (indR G R) (indR_conn G hR) hcac
    (fun u => by have := indR_deg_add_cross G hdeg3 hS hR u; omega)
  have hsum : (Finset.univ : Finset {u : {v : Fin n // v ∈ S} // u ∈ R}).sum (fun u => 3 - deg (indR G R) u) =
      (Finset.univ : Finset {u : {v : Fin n // v ∈ S} // u ∈ R}).sum (fun u => (crossNbrs G u.1.1).card) := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have := indR_deg_add_cross G hdeg3 hS hR u
    omega
  rw [hsum] at hcb
  omega

noncomputable def buildCacBundle {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    {S : Finset (Fin n)} (hS : S = peelAux G (n + 1) Finset.univ)
    (R : Finset {v : Fin n // v ∈ S}) (hR : R ∈ Comps (indS G S) Finset.univ)
    (hcac : IsCactus (indR G R)) (hcross : ∃ a ∈ R, 0 < (crossNbrs G a.1).card)
    (st : CState (3 * k)) (trueW falseW : ℕ)
    (ht : trueW < 3 * k + st.gates.length) (hf : falseW < 3 * k + st.gates.length)
    (hf_eval : ∀ x : List Bool, x.length = 3 * k → wireAt st falseW x = false) :
    { p : CState (3 * k) × CacBundle G S //
      p.2.R = R ∧
      st.gates <+: p.1.gates ∧
      p.2.WF p.1 ∧
      sepHeight p.2.evalT.toSep ≤ 2 * Nat.log2 (Fintype.card {u : {v : Fin n // v ∈ S} // u ∈ R}) + 1 ∧
      p.1.gates.length ≤ st.gates.length +
        8754 * (Finset.univ : Finset {u : {v : Fin n // v ∈ S} // u ∈ R}).sum (fun u => (crossNbrs G u.1.1).card) ∧
      ∀ x : Fin k → Fin 3, wireAt st trueW (wordFun x) = true →
        ∀ u lv, wireAt p.1 (p.2.vWire u lv) (wordFun x) = true ↔
          okV_cactus (indR G p.2.R) p.2.T p.2.hTle p.2.hTconn (okL_G G S p.2.R x) u (lv9 lv) } := by
  let V := {u : {v : Fin n // v ∈ S} // u ∈ R}
  have hsp := spanning_tree_of_graph (indR G R).edgeFinset.card V (indR G R) le_rfl (indR_conn G hR)
  let T := hsp.choose
  have hTle : T ≤ indR G R := hsp.choose_spec.1
  have hTconn : Conn T := hsp.choose_spec.2.1
  have hTacyc : IsAcyc T := hsp.choose_spec.2.2
  have hdegT : ∀ u : V, deg T u ≤ 3 := fun u => by
    have h1 : deg T u ≤ deg (indR G R) u := Finset.card_le_card (fun w hw => by
      rw [Finset.mem_filter] at hw ⊢; exact ⟨Finset.mem_univ _, hTle hw.2⟩)
    have h2 := indR_deg_add_cross G hdeg3 hS hR u
    omega
  let us : List V := (Finset.univ : Finset V).toList
  let colRes := emitAllVWiresAux G S R st trueW falseW ht hf us (fun _ _ => falseW) (fun _ _ => hf)
  have hpre1 := colRes.2.1
  have hlen1 : st.gates.length ≤ colRes.1.1.gates.length := hpre1.length_le
  let vW : V → Fin 9 → ℕ := mkVWire (indR G R) T falseW colRes.1.2
  have hvW : ∀ u lv, vW u lv < 3 * k + colRes.1.1.gates.length := fun u lv => by
    dsimp only [vW, mkVWire]
    split_ifs
    · exact colRes.2.2.1 u _
    · omega
  have hsubC : SubConn T (Finset.univ : Finset V) :=
    ⟨⟨⟨hcross.choose, hcross.choose_spec.1⟩, Finset.mem_univ _⟩,
     fun a _ b _ => let p := (hTconn a b).some.toPath; ⟨p.1, p.2, fun _ _ => Finset.mem_univ _⟩⟩
  have hBnd0 : Bnd T (Finset.univ : Finset V) = ∅ := by
    ext x
    simp [Bnd]
  have hB2 : (Bnd T (Finset.univ : Finset V)).card ≤ 2 := by rw [hBnd0]; simp
  let sepRes := buildSepAux (2 * Fintype.card V + 1) T hTacyc Finset.univ hsubC hB2 (by rw [hBnd0]; simp)
  let okE : V → V → Fin 9 → Fin 9 → Prop :=
    fun u w lu lw => okE_cactus (indR G R) T hTconn u w (lv9 lu) (lv9 lw)
  have okE_symm : ∀ u w lu lw, okE u w lu lw → okE w u lw lu := fun _ _ _ _ h => okE_cactus_symm h
  let evalRes := emitSepTreeAux (sepSize sepRes.1) T hdegT okE okE_symm vW falseW
    colRes.1.1 (by omega)
    (fun inp hinp => by rw [CState.wireAt_stable hpre1 hf inp hinp]; exact hf_eval inp hinp)
    hvW sepRes.1 sepRes.2.1 le_rfl
  have hpre2 := evalRes.2.1
  have hlen2 : colRes.1.1.gates.length ≤ evalRes.1.1.gates.length := hpre2.length_le
  have htoSep : evalRes.1.2.toSep = sepRes.1 := evalRes.2.2.2.1
  have hdom : evalRes.1.2.dom = Finset.univ := by
    rw [← SepEvalTree.toSep_dom, htoSep]; exact sepRes.2.2.1
  have hwf_eval : SepWF T evalRes.1.2.toSep := by rw [htoSep]; exact sepRes.2.1
  have hbnd_none : evalRes.1.2.b0 = none ∧ evalRes.1.2.b1 = none := by
    have hbi := sepWF_bnd_iff evalRes.1.2.toSep hwf_eval
    have hb_eq : Bnd T evalRes.1.2.toSep.dom = ∅ := by
      rw [SepEvalTree.toSep_dom, hdom]; exact hBnd0
    rw [hb_eq, SepEvalTree.toSep_b0, SepEvalTree.toSep_b1] at hbi
    constructor
    · cases hb0 : evalRes.1.2.b0 with | none => rfl | some z => exact absurd ((hbi z).mpr (Or.inl hb0.symm)) (by simp)
    · cases hb1 : evalRes.1.2.b1 with | none => rfl | some z => exact absurd ((hbi z).mpr (Or.inr hb1.symm)) (by simp)
  let b : CacBundle G S := ⟨R, hR, hcac, hcross, T, hTle, hTconn, hTacyc, vW, evalRes.1.2⟩
  have hvW_final : ∀ u lv, b.vWire u lv < 3 * k + evalRes.1.1.gates.length := fun u lv => by
    have := hvW u lv
    dsimp only [b]
    omega
  refine ⟨(evalRes.1.1, b), rfl, prefix_trans hpre1 hpre2, ⟨hvW_final,
    evalRes.2.2.1, hdom, hbnd_none.1, hbnd_none.2⟩, ?_, ?_, fun x ht_ev u lv => ?_⟩
  · have hsh : sepHeight sepRes.1 ≤
        2 * (Finset.univ : Finset V).card.log2 + if (Bnd T (Finset.univ : Finset V)).card = 2 then 2 else 1 :=
      sepRes.2.2.2
    have hBc : (Bnd T (Finset.univ : Finset V)).card = 0 := by rw [hBnd0]; simp
    have hite : (if (Bnd T (Finset.univ : Finset V)).card = 2 then 2 else 1) = 1 := if_neg (by omega)
    have hcu : (Finset.univ : Finset V).card = Fintype.card {u : {v : Fin n // v ∈ S} // u ∈ R} :=
      Finset.card_univ
    rw [htoSep]
    exact hsh.trans (by rw [hcu, hite])
  · have hg1 : colRes.1.1.gates.length ≤ st.gates.length + 6 * (us.map (fun u => (crossNbrs G u.1.1).card)).sum :=
      colRes.2.2.2.1
    have hsum_us : (us.map (fun u => (crossNbrs G u.1.1).card)).sum =
        (Finset.univ : Finset V).sum (fun u => (crossNbrs G u.1.1).card) := by
      simp [us]
    have hg1' : colRes.1.1.gates.length ≤
        st.gates.length + 6 * (Finset.univ : Finset V).sum (fun u => (crossNbrs G u.1.1).card) :=
      Nat.le_trans hg1 (by rw [hsum_us])
    have hg2 : evalRes.1.1.gates.length ≤ colRes.1.1.gates.length + 2916 * sepSize sepRes.1 := evalRes.2.2.2.2
    have hsz := sepSize_le_card sepRes.1 sepRes.2.1
    have hcard_s : sepRes.1.dom.card = Fintype.card V := by rw [sepRes.2.2.1, Finset.card_univ]
    have hcard := indR_card_le_3cross G hdeg3 hS hR hcac ⟨hcross.choose, hcross.choose_spec.1⟩
    nlinarith
  · rw [CState.wireAt_stable hpre2 (hvW u lv) (wordFun x) (word_length k x)]
    have hf_col : wireAt colRes.1.1 falseW (wordFun x) = false := by
      rw [CState.wireAt_stable hpre1 hf (wordFun x) (word_length k x)]; exact hf_eval (wordFun x) (word_length k x)
    apply mkVWire_eval (indR G R) T hTle hTconn colRes.1.1 falseW colRes.1.2 x x hf_col
    intro w c
    exact colRes.2.2.2.2.2 w (Finset.mem_toList.mpr (Finset.mem_univ _)) x ht_ev (hf_eval (wordFun x) (word_length k x)) c

noncomputable def emitCacList {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    {S : Finset (Fin n)} (hS : S = peelAux G (n + 1) Finset.univ)
    (st : CState (3 * k)) (trueW falseW : ℕ)
    (ht : trueW < 3 * k + st.gates.length) (hf : falseW < 3 * k + st.gates.length)
    (hf_eval : ∀ x : List Bool, x.length = 3 * k → wireAt st falseW x = false) :
    ∀ (rs : List (Finset {v : Fin n // v ∈ S})),
      (∀ R ∈ rs, R ∈ Comps (indS G S) Finset.univ ∧ IsCactus (indR G R) ∧ ∃ a ∈ R, 0 < (crossNbrs G a.1).card) →
      { p : CState (3 * k) × List (CacBundle G S) //
        st.gates <+: p.1.gates ∧
        p.2.map CacBundle.R = rs ∧
        p.1.gates.length ≤ st.gates.length +
          8754 * (rs.map (fun R => (Finset.univ : Finset {u : {v : Fin n // v ∈ S} // u ∈ R}).sum
            (fun u => (crossNbrs G u.1.1).card))).sum ∧
        (∀ b ∈ p.2, b.WF p.1 ∧
          sepHeight b.evalT.toSep ≤ 2 * Nat.log2 (Fintype.card {u : {v : Fin n // v ∈ S} // u ∈ b.R}) + 1 ∧
          ∀ x : Fin k → Fin 3, wireAt st trueW (wordFun x) = true →
            ∀ u lv, wireAt p.1 (b.vWire u lv) (wordFun x) = true ↔
              okV_cactus (indR G b.R) b.T b.hTle b.hTconn (okL_G G S b.R x) u (lv9 lv)) }
  | [], _ => ⟨(st, []), List.prefix_rfl, rfl, by simp, fun _ hb => by simp at hb⟩
  | R :: tl, hrs => by
    have hR := hrs R (by simp)
    let r1 := buildCacBundle G hdeg3 hS R hR.1 hR.2.1 hR.2.2 st trueW falseW ht hf hf_eval
    have hpre1 := r1.2.2.1
    have hlen1 : st.gates.length ≤ r1.1.1.gates.length := hpre1.length_le
    let rest := emitCacList G hdeg3 hS r1.1.1 trueW falseW (by omega) (by omega)
      (fun inp hinp => by rw [CState.wireAt_stable hpre1 hf inp hinp]; exact hf_eval inp hinp)
      tl (fun R' hR' => hrs R' (by simp [hR']))
    have hpre2 := rest.2.1
    refine ⟨(rest.1.1, r1.1.2 :: rest.1.2), prefix_trans hpre1 hpre2, ?_, ?_, fun b hb => ?_⟩
    · simp only [List.map_cons, r1.2.1, rest.2.2.1]
    · have g1 : r1.1.1.gates.length ≤ st.gates.length +
          8754 * (Finset.univ : Finset {u : {v : Fin n // v ∈ S} // u ∈ R}).sum (fun u => (crossNbrs G u.1.1).card) :=
        r1.2.2.2.2.2.1
      have g2 : rest.1.1.gates.length ≤ r1.1.1.gates.length +
          8754 * (tl.map (fun R => (Finset.univ : Finset {u : {v : Fin n // v ∈ S} // u ∈ R}).sum
            (fun u => (crossNbrs G u.1.1).card))).sum :=
        rest.2.2.2.1
      simp only [List.map_cons, List.sum_cons]
      omega
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hb_tl
      · have hwf1 : r1.1.2.WF r1.1.1 := r1.2.2.2.1
        have hsh1 : sepHeight r1.1.2.evalT.toSep ≤
            2 * Nat.log2 (Fintype.card {u : {v : Fin n // v ∈ S} // u ∈ r1.1.2.R}) + 1 := by
          simpa [r1.2.1] using r1.2.2.2.2.1
        refine ⟨CacBundle.wf_mono hpre2 hwf1, ?_, fun x ht_ev u lv => ?_⟩
        · exact hsh1
        · rw [CState.wireAt_stable hpre2 (hwf1.1 u lv) (wordFun x) (word_length k x)]
          exact r1.2.2.2.2.2.2 x ht_ev u lv
      · have htl := rest.2.2.2.2 b hb_tl
        refine ⟨htl.1, htl.2.1, fun x ht_ev u lv => ?_⟩
        have ht1 : wireAt r1.1.1 trueW (wordFun x) = true := by
          rw [CState.wireAt_stable hpre1 ht (wordFun x) (word_length k x)]; exact ht_ev
        exact htl.2.2 x ht1 u lv

noncomputable def updateCacVertexList {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    {S : Finset (Fin n)} (hS : S = peelAux G (n + 1) Finset.univ)
    (b : CacBundle G S) (H : ℕ) (i : Fin k) (a : Fin 3)
    (trueW falseW : ℕ) :
    ∀ (st : CState (3 * k)),
      trueW < 3 * k + st.gates.length →
      falseW < 3 * k + st.gates.length →
      (∀ x : List Bool, x.length = 3 * k → wireAt st falseW x = false) →
      ∀ (curVW : {u : {v : Fin n // v ∈ S} // u ∈ b.R} → Fin 9 → ℕ)
        (curT : SepEvalTree {u : {v : Fin n // v ∈ S} // u ∈ b.R}),
        (∀ u lv, curVW u lv < 3 * k + st.gates.length) →
        curT.Valid st b.T b.okE curVW →
        sepHeight curT.toSep ≤ H →
        ∀ (vs : List {u : {v : Fin n // v ∈ S} // u ∈ b.R}),
          { p : CState (3 * k) × (({u : {v : Fin n // v ∈ S} // u ∈ b.R} → Fin 9 → ℕ) × SepEvalTree {u : {v : Fin n // v ∈ S} // u ∈ b.R}) //
            st.gates <+: p.1.gates ∧
            (∀ u lv, p.2.1 u lv < 3 * k + p.1.gates.length) ∧
            p.2.2.Valid p.1 b.T b.okE p.2.1 ∧
            p.2.2.toSep = curT.toSep ∧
            p.1.gates.length ≤ st.gates.length + vs.length * (18 + 2916 * H) ∧
            (∀ u, u ∉ vs → p.2.1 u = curVW u) ∧
            (∀ u ∈ vs, ∀ x : Fin k → Fin 3, wireAt st trueW (wordFun x) = true →
              ∀ lv, wireAt p.1 (p.2.1 u lv) (wordFun x) = true ↔
                okV_cactus (indR G b.R) b.T b.hTle b.hTconn (okL_G G S b.R (Function.update x i a)) u (lv9 lv)) }
  | st, ht, hf, hf_ev, curVW, curT, hVW, hT, hH, [] =>
    ⟨(st, curVW, curT), List.prefix_rfl, hVW, hT, rfl, by simp, fun _ _ => rfl, fun _ h => by simp at h⟩
  | st, ht, hf, hf_ev, curVW, curT, hVW, hT, hH, u0 :: tl => by
    classical
    let col1 := emitVWire1 G st trueW falseW ht hf u0.1.1 (some (i, a))
    have hpre1 : st.gates <+: col1.1.1.gates := col1.2.1
    have hlen1 : st.gates.length ≤ col1.1.1.gates.length := hpre1.length_le
    let newW : Fin 9 → ℕ := fun lv =>
      if staticOKV (indR G b.R) b.T u0 (lv9 lv) then col1.1.2 (lv9 lv).1 else falseW
    have hnewW : ∀ lv, newW lv < 3 * k + col1.1.1.gates.length := fun lv => by
      dsimp only [newW]; split_ifs
      · exact col1.2.2.1 _
      · omega
    have hdegT : ∀ u, deg b.T u ≤ 3 := fun u => by
      have h1 : deg b.T u ≤ deg (indR G b.R) u := Finset.card_le_card (fun w hw => by
        rw [Finset.mem_filter] at hw ⊢; exact ⟨Finset.mem_univ _, b.hTle hw.2⟩)
      have h2 := indR_deg_add_cross G hdeg3 hS b.hR u
      omega
    have hf1_ev : ∀ inp : List Bool, inp.length = 3 * k → wireAt col1.1.1 falseW inp = false :=
      fun inp hinp => by rw [CState.wireAt_stable hpre1 hf inp hinp]; exact hf_ev inp hinp
    have hVW1 : ∀ u lv, curVW u lv < 3 * k + col1.1.1.gates.length := fun u lv => by
      have := hVW u lv; omega
    have hT1 : curT.Valid col1.1.1 b.T b.okE curVW := SepEvalTree.valid_mono hpre1 hVW curT hT
    let upd := updateSepTreeAux H b.T hdegT b.okE b.okE_symm curVW u0 newW falseW
      col1.1.1 (by omega) hf1_ev hVW1 hnewW curT hT1 hH
    have hpre2 : col1.1.1.gates <+: upd.1.1.gates := upd.2.1
    have hlen2 : col1.1.1.gates.length ≤ upd.1.1.gates.length := hpre2.length_le
    have hpre12 : st.gates <+: upd.1.1.gates := prefix_trans hpre1 hpre2
    have hlen12 : st.gates.length ≤ upd.1.1.gates.length := hpre12.length_le
    have hVW2 : ∀ u lv, Function.update curVW u0 newW u lv < 3 * k + upd.1.1.gates.length := fun u lv => by
      by_cases hu : u = u0
      · subst hu; simp only [Function.update_self]; have := hnewW lv; omega
      · simp only [Function.update_of_ne hu]; have := hVW1 u lv; omega
    have hH2 : sepHeight upd.1.2.toSep ≤ H := by rw [upd.2.2.2.1]; exact hH
    have hupd_val : upd.1.2.Valid upd.1.1 b.T b.okE (Function.update curVW u0 newW) := by
      convert upd.2.2.1
    let rest := updateCacVertexList G hdeg3 hS b H i a trueW falseW upd.1.1 (by omega) (by omega)
      (fun inp hinp => by rw [CState.wireAt_stable hpre12 hf inp hinp]; exact hf_ev inp hinp)
      (Function.update curVW u0 newW) upd.1.2 hVW2 hupd_val hH2 tl
    refine ⟨rest.1, prefix_trans hpre12 rest.2.1, rest.2.2.1, rest.2.2.2.1,
      rest.2.2.2.2.1.trans upd.2.2.2.1, ?_, ?_, ?_⟩
    · have g1 : col1.1.1.gates.length ≤ st.gates.length + 6 * (crossNbrs G u0.1.1).card := col1.2.2.2.1
      have g_cn : (crossNbrs G u0.1.1).card ≤ 3 := by
        have := cross_add_hid_le3 G hdeg3 Finset.univ u0.1.1; omega
      have g2 : upd.1.1.gates.length ≤ col1.1.1.gates.length + 2916 * sepHeight curT.toSep := upd.2.2.2.2
      have g3 : rest.1.1.gates.length ≤ upd.1.1.gates.length + tl.length * (18 + 2916 * H) :=
        rest.2.2.2.2.2.1
      rw [List.length_cons]
      nlinarith
    · intro u hnot
      have hne : u ≠ u0 := fun h => hnot (by simp [h])
      have hnot_tl : u ∉ tl := fun h => hnot (by simp [h])
      rw [rest.2.2.2.2.2.2.1 u hnot_tl, Function.update_of_ne hne]
    · intro u hu x ht_ev lv
      by_cases hutl : u ∈ tl
      · have ht2 : wireAt upd.1.1 trueW (wordFun x) = true := by
          rw [CState.wireAt_stable hpre12 ht (wordFun x) (word_length k x)]; exact ht_ev
        exact rest.2.2.2.2.2.2.2 u hutl x ht2 lv
      · have hu0 : u = u0 := by
          simp only [List.mem_cons] at hu
          rcases hu with rfl | h
          · rfl
          · exact absurd h hutl
        subst hu0
        rw [rest.2.2.2.2.2.2.1 u hutl, Function.update_self]
        have hpre_c1 : col1.1.1.gates <+: rest.1.1.gates := prefix_trans hpre2 rest.2.1
        rw [CState.wireAt_stable hpre_c1 (hnewW lv) (wordFun x) (word_length k x)]
        dsimp only [newW]
        by_cases hs : staticOKV (indR G b.R) b.T u (lv9 lv)
        · simp only [if_pos hs, okV_cactus]
          have hcol := col1.2.2.2.2 x ht_ev (hf_ev (wordFun x) (word_length k x)) (lv9 lv).1
          simp only [evalOpt] at hcol
          rw [hcol]
          exact ⟨fun h => ⟨h, hs.1, hs.2⟩, fun h => h.1⟩
        · simp only [if_neg hs, hf1_ev (wordFun x) (word_length k x), okV_cactus]
          exact ⟨fun h => by simp at h, fun h => absurd ⟨h.2.1, h.2.2⟩ hs⟩

lemma okL_G_update_of_not_adj {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (S : Finset (Fin n))
    (R : Finset {v : Fin n // v ∈ S}) (i : Fin k) (a : Fin 3) (x : Fin k → Fin 3)
    (u : {u : {v : Fin n // v ∈ S} // u ∈ R}) (hnot : ¬ G.Adj (Sum.inl i) (Sum.inr u.1.1)) (c : Fin 3) :
    okL_G G S R (Function.update x i a) u c ↔ okL_G G S R x u c := by
  constructor <;> intro h j hadj
  · have hne : j ≠ i := fun heq => hnot (heq ▸ hadj)
    simpa [Function.update_of_ne hne] using h j hadj
  · have hne : j ≠ i := fun heq => hnot (heq ▸ hadj)
    rw [Function.update_of_ne hne]; exact h j hadj

noncomputable def updateCacOne {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    {S : Finset (Fin n)} (hS : S = peelAux G (n + 1) Finset.univ)
    (b : CacBundle G S) (H : ℕ) (hH : sepHeight b.evalT.toSep ≤ H)
    (i : Fin k) (a : Fin 3) (st : CState (3 * k)) (trueW falseW : ℕ)
    (ht : trueW < 3 * k + st.gates.length) (hf : falseW < 3 * k + st.gates.length)
    (hf_ev : ∀ x : List Bool, x.length = 3 * k → wireAt st falseW x = false)
    (hwf : b.WF st) :
    { p : CState (3 * k) × ℕ //
      st.gates <+: p.1.gates ∧
      p.2 < 3 * k + p.1.gates.length ∧
      p.1.gates.length ≤ st.gates.length +
        (Finset.univ.filter (fun u : {u : {v : Fin n // v ∈ S} // u ∈ b.R} =>
          G.Adj (Sum.inl i) (Sum.inr u.1.1))).card * (18 + 2916 * H) ∧
      ∀ x : Fin k → Fin 3,
        wireAt st trueW (wordFun x) = true →
        (∀ u lv, wireAt st (b.vWire u lv) (wordFun x) = true ↔
          okV_cactus (indR G b.R) b.T b.hTle b.hTconn (okL_G G S b.R x) u (lv9 lv)) →
        (wireAt p.1 p.2 (wordFun x) = true ↔ SetColComp G b.R (Function.update x i a)) } := by
  let S_i := Finset.univ.filter (fun u : {u : {v : Fin n // v ∈ S} // u ∈ b.R} =>
    G.Adj (Sum.inl i) (Sum.inr u.1.1))
  let vs := S_i.toList
  by_cases hne : vs = []
  · have hzero : ∀ u : {u : {v : Fin n // v ∈ S} // u ∈ b.R}, ¬ G.Adj (Sum.inl i) (Sum.inr u.1.1) := by
      intro u hu
      have : u ∈ vs := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      rw [hne] at this
      simp at this
    refine ⟨(st, b.evalT.tab 0 0), List.prefix_rfl, b.out_lt hwf, by simp, fun x _ hx => ?_⟩
    rw [CacBundle.out_eval hdeg3 hS hwf x x hx]
    constructor <;> rintro ⟨c, hc1, hc2⟩
    · exact ⟨c, hc1, fun u j hadj => (okL_G_update_of_not_adj G S b.R i a x u (hzero u) (c u)).mpr (hc2 u) j hadj⟩
    · exact ⟨c, hc1, fun u j hadj => (okL_G_update_of_not_adj G S b.R i a x u (hzero u) (c u)).mp (hc2 u) j hadj⟩
  · let res := updateCacVertexList G hdeg3 hS b H i a trueW falseW st ht hf hf_ev
      b.vWire b.evalT hwf.1 hwf.2.1 hH vs
    have hpre := res.2.1
    let b' : CacBundle G S := ⟨b.R, b.hR, b.hcac, b.hcross, b.T, b.hTle, b.hTconn, b.hTacyc, res.1.2.1, res.1.2.2⟩
    have hdom' : res.1.2.2.dom = Finset.univ := by
      rw [← SepEvalTree.toSep_dom, res.2.2.2.2.1, SepEvalTree.toSep_dom, hwf.2.2.1]
    have hb0' : res.1.2.2.b0 = none := by
      rw [← SepEvalTree.toSep_b0, res.2.2.2.2.1, SepEvalTree.toSep_b0, hwf.2.2.2.1]
    have hb1' : res.1.2.2.b1 = none := by
      rw [← SepEvalTree.toSep_b1, res.2.2.2.2.1, SepEvalTree.toSep_b1, hwf.2.2.2.2]
    have hwf' : b'.WF res.1.1 := ⟨res.2.2.1, res.2.2.2.1, hdom', hb0', hb1'⟩
    refine ⟨(res.1.1, res.1.2.2.tab 0 0), hpre, b'.out_lt hwf', ?_, fun x ht_ev hx => ?_⟩
    · have hg := res.2.2.2.2.2.1
      exact hg.trans (by rw [Finset.length_toList])
    · have hout := CacBundle.out_eval hdeg3 hS hwf' x (Function.update x i a) (fun u lv => by
        dsimp only [b']
        by_cases huv : u ∈ vs
        · exact res.2.2.2.2.2.2.2 u huv x ht_ev lv
        · rw [res.2.2.2.2.2.2.1 u huv, CState.wireAt_stable hpre (hwf.1 u lv) (wordFun x) (word_length k x), hx u lv]
          have hnot : ¬ G.Adj (Sum.inl i) (Sum.inr u.1.1) := fun hadj =>
            huv (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩))
          constructor <;> intro h
          · exact ⟨(okL_G_update_of_not_adj G S b.R i a x u hnot (lv9 lv).1).mpr h.1, h.2.1, h.2.2⟩
          · exact ⟨(okL_G_update_of_not_adj G S b.R i a x u hnot (lv9 lv).1).mp h.1, h.2.1, h.2.2⟩)
      exact hout

def emitTermList {k : ℕ} (st : CState (3 * k)) (falseW : ℕ)
    (hf : falseW < 3 * k + st.gates.length) :
    ∀ (ps : List (Fin k × Fin k)),
      { p : CState (3 * k) × List ℕ //
        st.gates <+: p.1.gates ∧
        p.2.length = ps.length ∧
        (∀ w ∈ p.2, w < 3 * k + p.1.gates.length) ∧
        p.1.gates.length = st.gates.length + 9 * ps.length ∧
        ∀ x : Fin k → Fin 3, wireAt st falseW (wordFun x) = false →
          ∀ (idx : ℕ) (w : ℕ) (q : Fin k × Fin k),
            p.2[idx]? = some w → ps[idx]? = some q →
            (wireAt p.1 w (wordFun x) = true ↔ x q.1 ≠ x q.2) }
  | [] => ⟨(st, []), List.prefix_rfl, rfl, fun _ h => by simp at h, by simp, fun _ _ _ _ _ h => by simp at h⟩
  | q0 :: tl => by
    let r1 := emitTermEdge st falseW hf q0
    have hb1 : st.gates <+: r1.1.gates ∧ r1.2 < 3 * k + r1.1.gates.length ∧
        r1.1.gates.length = st.gates.length + 9 := emitTermEdge_bound st falseW hf q0
    have hlen1 : st.gates.length ≤ r1.1.gates.length := hb1.1.length_le
    let rest := emitTermList r1.1 falseW (by omega) tl
    have hpre2 : r1.1.gates <+: rest.1.1.gates := rest.2.1
    have hlen2 : r1.1.gates.length ≤ rest.1.1.gates.length := hpre2.length_le
    refine ⟨(rest.1.1, r1.2 :: rest.1.2), prefix_trans hb1.1 hpre2, by simp [rest.2.2.1], ?_, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hwtl
      · have := hb1.2.1; exact Nat.lt_of_lt_of_le this (Nat.add_le_add_left hlen2 _)
      · exact rest.2.2.2.1 w hwtl
    · have g1 : r1.1.gates.length = st.gates.length + 9 := hb1.2.2
      have g2 : rest.1.1.gates.length = r1.1.gates.length + 9 * tl.length := rest.2.2.2.2.1
      rw [List.length_cons, g2, g1]
      ring
    · intro x hf_ev idx w q hw hq
      have hf1 : wireAt r1.1 falseW (wordFun x) = false := by
        rw [CState.wireAt_stable hb1.1 hf (wordFun x) (word_length k x)]; exact hf_ev
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hw hq
        subst hw hq
        rw [CState.wireAt_stable hpre2 hb1.2.1 (wordFun x) (word_length k x)]
        exact emitTermEdge_eval st falseW hf q0 x hf_ev
      | succ j =>
        simp only [List.getElem?_cons_succ] at hw hq
        exact rest.2.2.2.2.2 x hf1 j w q hw hq

noncomputable def updateCacListATree {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    {S : Finset (Fin n)} (hS : S = peelAux G (n + 1) Finset.univ)
    (H lo hi : ℕ) (i : Fin k) (a : Fin 3) (trueW falseW : ℕ) :
    ∀ (st : CState (3 * k)) (atree : ATree),
      trueW < 3 * k + st.gates.length →
      falseW < 3 * k + st.gates.length →
      (∀ x : List Bool, x.length = 3 * k → wireAt st falseW x = false) →
      ATree.Valid st lo hi atree →
      ∀ (bs : List (CacBundle G S × ℕ)),
        (bs.map Prod.snd).Nodup →
        (∀ q ∈ bs, q.1.WF st ∧ sepHeight q.1.evalT.toSep ≤ H ∧ lo ≤ q.2 ∧ q.2 < hi ∧
          atree.leafWire q.2 = q.1.evalT.tab 0 0) →
        { p : CState (3 * k) × ATree //
          st.gates <+: p.1.gates ∧
          ATree.Valid p.1 lo hi p.2 ∧
          p.2.depth = atree.depth ∧
          p.1.gates.length ≤ st.gates.length +
            (bs.map (fun q => (Finset.univ.filter (fun u : {u : {v : Fin n // v ∈ S} // u ∈ q.1.R} =>
              G.Adj (Sum.inl i) (Sum.inr u.1.1))).card)).sum * (18 + 2916 * H + atree.depth) ∧
          (∀ j, lo ≤ j → j < hi → j ∉ bs.map Prod.snd → p.2.leafWire j = atree.leafWire j) ∧
          (∀ q ∈ bs, ∀ x : Fin k → Fin 3,
            wireAt st trueW (wordFun x) = true →
            (∀ u lv, wireAt st (q.1.vWire u lv) (wordFun x) = true ↔
              okV_cactus (indR G q.1.R) q.1.T q.1.hTle q.1.hTconn (okL_G G S q.1.R x) u (lv9 lv)) →
            (wireAt p.1 (p.2.leafWire q.2) (wordFun x) = true ↔ SetColComp G q.1.R (Function.update x i a))) }
  | st, atree, _, _, _, hvA, [], _, _ =>
    ⟨(st, atree), List.prefix_rfl, hvA, rfl, by simp, fun _ _ _ _ => rfl, fun _ h => by simp at h⟩
  | st, atree, ht, hf, hf_ev, hvA, (b, idx) :: tl, hnd, hbs => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hq0 := hbs (b, idx) (by simp)
    have hwf0 : b.WF st := hq0.1
    have hH0 : sepHeight b.evalT.toSep ≤ H := hq0.2.1
    have hlo0 : lo ≤ idx := hq0.2.2.1
    have hhi0 : idx < hi := hq0.2.2.2.1
    have hlw0 : atree.leafWire idx = b.evalT.tab 0 0 := hq0.2.2.2.2
    let S_i := Finset.univ.filter (fun u : {u : {v : Fin n // v ∈ S} // u ∈ b.R} =>
      G.Adj (Sum.inl i) (Sum.inr u.1.1))
    by_cases hSi : S_i.card = 0
    · have hzero : ∀ u : {u : {v : Fin n // v ∈ S} // u ∈ b.R}, ¬ G.Adj (Sum.inl i) (Sum.inr u.1.1) := by
        intro u hu
        have hmem : u ∈ S_i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        have := Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      let rest := updateCacListATree G hdeg3 hS H lo hi i a trueW falseW st atree ht hf hf_ev hvA tl hnd.2
        (fun q hq => hbs q (by simp [hq]))
      refine ⟨rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, ?_, ?_, fun q hq x ht_ev hx => ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        have hc0 : (Finset.univ.filter (fun u : {u : {v : Fin n // v ∈ S} // u ∈ b.R} =>
            G.Adj (Sum.inl i) (Sum.inr u.1.1))).card = 0 := hSi
        rw [hc0, Nat.zero_add]
        exact rest.2.2.2.2.1
      · intro j hj1 hj2 hj_not
        exact rest.2.2.2.2.2.1 j hj1 hj2 (fun h => hj_not (by simp [h]))
      · simp only [List.mem_cons] at hq
        rcases hq with rfl | hqtl
        · rw [rest.2.2.2.2.2.1 idx hlo0 hhi0 hnd.1, hlw0,
            CState.wireAt_stable rest.2.1 (b.out_lt hwf0) (wordFun x) (word_length k x),
            CacBundle.out_eval hdeg3 hS hwf0 x x hx]
          constructor <;> rintro ⟨c, hc1, hc2⟩
          · exact ⟨c, hc1, fun u j hadj => (okL_G_update_of_not_adj G S b.R i a x u (hzero u) (c u)).mpr (hc2 u) j hadj⟩
          · exact ⟨c, hc1, fun u j hadj => (okL_G_update_of_not_adj G S b.R i a x u (hzero u) (c u)).mp (hc2 u) j hadj⟩
        · exact rest.2.2.2.2.2.2 q hqtl x ht_ev hx
    · let u1 := updateCacOne G hdeg3 hS b H hH0 i a st trueW falseW ht hf hf_ev hwf0
      have hpre1 : st.gates <+: u1.1.1.gates := u1.2.1
      have hlen1 : st.gates.length ≤ u1.1.1.gates.length := hpre1.length_le
      have hvA1 : ATree.Valid u1.1.1 lo hi atree := ATree.valid_mono hpre1 hvA
      let u2 := updateATree u1.1.1 atree lo hi hvA1 idx u1.1.2 u1.2.2.1
      have hpre2 : u1.1.1.gates <+: u2.1.1.gates := u2.2.1
      have hlen2 : u1.1.1.gates.length ≤ u2.1.1.gates.length := hpre2.length_le
      have hpre12 : st.gates <+: u2.1.1.gates := prefix_trans hpre1 hpre2
      have hlen12 : st.gates.length ≤ u2.1.1.gates.length := hpre12.length_le
      have hbs_tl : ∀ q ∈ tl, q.1.WF u2.1.1 ∧ sepHeight q.1.evalT.toSep ≤ H ∧ lo ≤ q.2 ∧ q.2 < hi ∧
          u2.1.2.leafWire q.2 = q.1.evalT.tab 0 0 := by
        intro q hq
        have hqt := hbs q (by simp [hq])
        have hne : q.2 ≠ idx := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        refine ⟨CacBundle.wf_mono hpre12 hqt.1, hqt.2.1, hqt.2.2.1, hqt.2.2.2.1, ?_⟩
        rw [u2.2.2.2.2.1 q.2 hqt.2.2.1 hqt.2.2.2.1, if_neg hne, hqt.2.2.2.2]
      let rest := updateCacListATree G hdeg3 hS H lo hi i a trueW falseW u2.1.1 u2.1.2
        (by omega) (by omega) (fun inp hinp => by rw [CState.wireAt_stable hpre12 hf inp hinp]; exact hf_ev inp hinp)
        u2.2.2.1 tl hnd.2 hbs_tl
      have hpre3 : u2.1.1.gates <+: rest.1.1.gates := rest.2.1
      refine ⟨rest.1, prefix_trans hpre12 hpre3, rest.2.2.1, rest.2.2.2.1.trans u2.2.2.2.1, ?_, ?_, fun q hq x ht_ev hx => ?_⟩
      · have g1 : u1.1.1.gates.length ≤ st.gates.length + S_i.card * (18 + 2916 * H) := u1.2.2.2.1
        have g2 : u2.1.1.gates.length ≤ u1.1.1.gates.length + atree.depth := u2.2.2.2.2.2
        have hdep : u2.1.2.depth = atree.depth := u2.2.2.2.1
        have g3 : rest.1.1.gates.length ≤ u2.1.1.gates.length +
            (tl.map (fun q => (Finset.univ.filter (fun u : {u : {v : Fin n // v ∈ S} // u ∈ q.1.R} =>
              G.Adj (Sum.inl i) (Sum.inr u.1.1))).card)).sum * (18 + 2916 * H + atree.depth) := by
          simpa [hdep] using rest.2.2.2.2.1
        have hpos : 1 ≤ S_i.card := by omega
        have hm : atree.depth ≤ S_i.card * atree.depth := Nat.le_mul_of_pos_left _ hpos
        simp only [List.map_cons, List.sum_cons]
        nlinarith
      · intro j hj1 hj2 hj_not
        have hne : j ≠ idx := fun h => hj_not (by simp [h])
        have hj_tl : j ∉ tl.map Prod.snd := fun h => hj_not (by simp [h])
        rw [rest.2.2.2.2.2.1 j hj1 hj2 hj_tl, u2.2.2.2.2.1 j hj1 hj2, if_neg hne]
      · simp only [List.mem_cons] at hq
        rcases hq with rfl | hqtl
        · rw [rest.2.2.2.2.2.1 idx hlo0 hhi0 hnd.1, u2.2.2.2.2.1 idx hlo0 hhi0, if_pos rfl]
          have hpre23 : u1.1.1.gates <+: rest.1.1.gates := prefix_trans hpre2 hpre3
          rw [CState.wireAt_stable hpre23 u1.2.2.1 (wordFun x) (word_length k x)]
          exact u1.2.2.2.2 x ht_ev hx
        · have ht2 : wireAt u2.1.1 trueW (wordFun x) = true := by
            rw [CState.wireAt_stable hpre12 ht (wordFun x) (word_length k x)]; exact ht_ev
          have hq0' := (hbs q (by simp [hqtl])).1
          have hx2 : ∀ u lv, wireAt u2.1.1 (q.1.vWire u lv) (wordFun x) = true ↔
              okV_cactus (indR G q.1.R) q.1.T q.1.hTle q.1.hTconn (okL_G G S q.1.R x) u (lv9 lv) := fun u lv => by
            rw [CState.wireAt_stable hpre12 (hq0'.1 u lv) (wordFun x) (word_length k x)]; exact hx u lv
          exact rest.2.2.2.2.2.2 q hqtl x ht2 hx2

noncomputable def updateTermListATree {k : ℕ} (lo hi : ℕ) (i : Fin k) (a : Fin 3) :
    ∀ (st : CState (3 * k)) (atree : ATree),
      ATree.Valid st lo hi atree →
      ∀ (ts : List ((Fin k × Fin k) × ℕ)),
        (ts.map Prod.snd).Nodup →
        (∀ q ∈ ts, q.1.1 < q.1.2 ∧ lo ≤ q.2 ∧ q.2 < hi) →
        { p : CState (3 * k) × ATree //
          st.gates <+: p.1.gates ∧
          ATree.Valid p.1 lo hi p.2 ∧
          p.2.depth = atree.depth ∧
          p.1.gates.length ≤ st.gates.length +
            (ts.map (fun q => if q.1.1 = i ∨ q.1.2 = i then 1 else 0)).sum * (1 + atree.depth) ∧
          (∀ j, lo ≤ j → j < hi → j ∉ ts.map Prod.snd → p.2.leafWire j = atree.leafWire j) ∧
          (∀ q ∈ ts, ∀ x : Fin k → Fin 3,
            (q.1.1 ≠ i → q.1.2 ≠ i → (wireAt st (atree.leafWire q.2) (wordFun x) = true ↔ x q.1.1 ≠ x q.1.2)) →
            (wireAt p.1 (p.2.leafWire q.2) (wordFun x) = true ↔
              Function.update x i a q.1.1 ≠ Function.update x i a q.1.2)) }
  | st, atree, hvA, [], _, _ =>
    ⟨(st, atree), List.prefix_rfl, hvA, rfl, by simp, fun _ _ _ _ => rfl, fun _ h => by simp at h⟩
  | st, atree, hvA, (p, idx) :: tl, hnd, hts => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hq0 := hts (p, idx) (by simp)
    have hp_lt : p.1 < p.2 := hq0.1
    have hlo0 : lo ≤ idx := hq0.2.1
    have hhi0 : idx < hi := hq0.2.2
    by_cases hhit : p.1 = i ∨ p.2 = i
    · let nw := if p.1 = i then emitNeWire st p.2 a else emitNeWire st p.1 a
      have hnw_b : st.gates <+: nw.1.gates ∧ nw.2 < 3 * k + nw.1.gates.length ∧
          nw.1.gates.length = st.gates.length + 1 := by
        dsimp only [nw]; split_ifs
        · exact emitNeWire_bound st p.2 a
        · exact emitNeWire_bound st p.1 a
      have hvA1 : ATree.Valid nw.1 lo hi atree := ATree.valid_mono hnw_b.1 hvA
      let u2 := updateATree nw.1 atree lo hi hvA1 idx nw.2 hnw_b.2.1
      have hpre12 : st.gates <+: u2.1.1.gates := prefix_trans hnw_b.1 u2.2.1
      let rest := updateTermListATree lo hi i a u2.1.1 u2.1.2 u2.2.2.1 tl hnd.2 (fun q hq => hts q (by simp [hq]))
      have hpre3 : u2.1.1.gates <+: rest.1.1.gates := rest.2.1
      refine ⟨rest.1, prefix_trans hpre12 hpre3, rest.2.2.1, rest.2.2.2.1.trans u2.2.2.2.1, ?_, ?_, fun q hq x hkeep => ?_⟩
      · have g1 : nw.1.gates.length = st.gates.length + 1 := hnw_b.2.2
        have g2 : u2.1.1.gates.length ≤ nw.1.gates.length + atree.depth := u2.2.2.2.2.2
        have hdep : u2.1.2.depth = atree.depth := u2.2.2.2.1
        have g3 : rest.1.1.gates.length ≤ u2.1.1.gates.length +
            (tl.map (fun q => if q.1.1 = i ∨ q.1.2 = i then 1 else 0)).sum * (1 + atree.depth) := by
          simpa [hdep] using rest.2.2.2.2.1
        simp only [List.map_cons, List.sum_cons, if_pos hhit]
        nlinarith
      · intro j hj1 hj2 hj_not
        have hne : j ≠ idx := fun h => hj_not (by simp [h])
        have hj_tl : j ∉ tl.map Prod.snd := fun h => hj_not (by simp [h])
        rw [rest.2.2.2.2.2.1 j hj1 hj2 hj_tl, u2.2.2.2.2.1 j hj1 hj2, if_neg hne]
      · simp only [List.mem_cons] at hq
        rcases hq with rfl | hqtl
        · rw [rest.2.2.2.2.2.1 idx hlo0 hhi0 hnd.1, u2.2.2.2.2.1 idx hlo0 hhi0, if_pos rfl]
          have hpre23 : nw.1.gates <+: rest.1.1.gates := prefix_trans u2.2.1 hpre3
          rw [CState.wireAt_stable hpre23 hnw_b.2.1 (wordFun x) (word_length k x)]
          dsimp only [nw]
          split_ifs with hp1
          · have hne2 : p.2 ≠ i := fun h => Fin.ne_of_lt hp_lt (hp1.trans h.symm)
            rw [emitNeWire_eval, hp1, Function.update_self, Function.update_of_ne hne2, ne_comm]
          · have hp2 : p.2 = i := hhit.resolve_left hp1
            rw [emitNeWire_eval, hp2, Function.update_self, Function.update_of_ne hp1]
        · apply rest.2.2.2.2.2.2 q hqtl x
          intro hq1 hq2
          have hq_bounds := hts q (by simp [hqtl])
          have hne : q.2 ≠ idx := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨q, hqtl, rfl⟩)
          rw [u2.2.2.2.2.1 q.2 hq_bounds.2.1 hq_bounds.2.2, if_neg hne,
            CState.wireAt_stable hpre12 (ATree.wf_leafWire_lt (ATree.valid_wf hvA) q.2 hq_bounds.2.1 hq_bounds.2.2) (wordFun x) (word_length k x)]
          exact hkeep hq1 hq2
    · push Not at hhit
      let rest := updateTermListATree lo hi i a st atree hvA tl hnd.2 (fun q hq => hts q (by simp [hq]))
      refine ⟨rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, ?_, ?_, fun q hq x hkeep => ?_⟩
      · simp only [List.map_cons, List.sum_cons, if_neg (not_or.mpr hhit), Nat.zero_add]
        exact rest.2.2.2.2.1
      · intro j hj1 hj2 hj_not
        exact rest.2.2.2.2.2.1 j hj1 hj2 (fun h => hj_not (by simp [h]))
      · simp only [List.mem_cons] at hq
        rcases hq with rfl | hqtl
        · rw [rest.2.2.2.2.2.1 idx hlo0 hhi0 hnd.1,
            CState.wireAt_stable rest.2.1 (ATree.wf_leafWire_lt (ATree.valid_wf hvA) idx hlo0 hhi0) (wordFun x) (word_length k x),
            Function.update_of_ne hhit.1, Function.update_of_ne hhit.2]
          exact hkeep hhit.1 hhit.2
        · exact rest.2.2.2.2.2.2 q hqtl x hkeep

noncomputable def sumCacAt {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (S : Finset (Fin n))
    (bs : List (CacBundle G S × ℕ)) (i : Fin k) : ℕ :=
  (bs.map (fun q => (Finset.univ.filter (fun u : {u : {v : Fin n // v ∈ S} // u ∈ q.1.R} =>
    G.Adj (Sum.inl i) (Sum.inr u.1.1))).card)).sum

noncomputable def sumTermAt {k : ℕ} (ts : List ((Fin k × Fin k) × ℕ)) (i : Fin k) : ℕ :=
  (ts.map (fun q => if q.1.1 = i ∨ q.1.2 = i then 1 else 0)).sum

noncomputable def updateForIA {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    {S : Finset (Fin n)} (hS : S = peelAux G (n + 1) Finset.univ)
    (H M : ℕ) (trueW falseW : ℕ)
    (st_base : CState (3 * k)) (atree_base : ATree)
    (ht_base : trueW < 3 * k + st_base.gates.length) (hf_base : falseW < 3 * k + st_base.gates.length)
    (ht_ev : ∀ x : Fin k → Fin 3, wireAt st_base trueW (wordFun x) = true)
    (hf_ev : ∀ x : List Bool, x.length = 3 * k → wireAt st_base falseW x = false)
    (hvA_base : ATree.Valid st_base 0 M atree_base)
    (hlw0 : atree_base.leafWire 0 = trueW)
    (bs : List (CacBundle G S × ℕ))
    (hbs_nd : (bs.map Prod.snd).Nodup)
    (hbs_spec : ∀ q ∈ bs, q.1.WF st_base ∧ sepHeight q.1.evalT.toSep ≤ H ∧ 0 ≤ q.2 ∧ q.2 < M ∧
      atree_base.leafWire q.2 = q.1.evalT.tab 0 0 ∧
      ∀ x : Fin k → Fin 3, ∀ u lv, wireAt st_base (q.1.vWire u lv) (wordFun x) = true ↔
        okV_cactus (indR G q.1.R) q.1.T q.1.hTle q.1.hTconn (okL_G G S q.1.R x) u (lv9 lv))
    (ts : List ((Fin k × Fin k) × ℕ))
    (hts_nd : (ts.map Prod.snd).Nodup)
    (hts_spec : ∀ q ∈ ts, q.1.1 < q.1.2 ∧ 0 ≤ q.2 ∧ q.2 < M ∧
      ∀ x : Fin k → Fin 3, (wireAt st_base (atree_base.leafWire q.2) (wordFun x) = true ↔ x q.1.1 ≠ x q.1.2))
    (hdisj : ∀ q ∈ bs, q.2 ∉ ts.map Prod.snd)
    (hcov : ∀ j, 0 ≤ j → j < M → j = 0 ∨ j ∈ bs.map Prod.snd ∨ j ∈ ts.map Prod.snd)
    (h0_not_b : 0 ∉ bs.map Prod.snd) (h0_not_t : 0 ∉ ts.map Prod.snd)
    (i : Fin k) (a : Fin 3) (st : CState (3 * k)) (hpre_base : st_base.gates <+: st.gates) :
    { p : CState (3 * k) × ℕ //
      st.gates <+: p.1.gates ∧
      p.2 < 3 * k + p.1.gates.length ∧
      p.1.gates.length ≤ st.gates.length +
        sumCacAt G S bs i * (18 + 2916 * H + atree_base.depth) +
        sumTermAt ts i * (1 + atree_base.depth) ∧
      ∀ x : Fin k → Fin 3, wireAt p.1 p.2 (wordFun x) = true ↔
        (∀ q ∈ bs, SetColComp G q.1.R (Function.update x i a)) ∧
        (∀ q ∈ ts, Function.update x i a q.1.1 ≠ Function.update x i a q.1.2) } := by
  have hlen_b : st_base.gates.length ≤ st.gates.length := hpre_base.length_le
  have ht_st : trueW < 3 * k + st.gates.length := by omega
  have hf_st : falseW < 3 * k + st.gates.length := by omega
  have hf_ev_st : ∀ inp : List Bool, inp.length = 3 * k → wireAt st falseW inp = false :=
    fun inp hinp => by rw [CState.wireAt_stable hpre_base hf_base inp hinp]; exact hf_ev inp hinp
  have hvA_st : ATree.Valid st 0 M atree_base := ATree.valid_mono hpre_base hvA_base
  let uC := updateCacListATree G hdeg3 hS H 0 M i a trueW falseW st atree_base ht_st hf_st hf_ev_st
    hvA_st bs hbs_nd (fun q hq => by
      have hqs := hbs_spec q hq
      exact ⟨CacBundle.wf_mono hpre_base hqs.1, hqs.2.1, hqs.2.2.1, hqs.2.2.2.1, hqs.2.2.2.2.1⟩)
  have hpre1 := uC.2.1
  let uT := updateTermListATree 0 M i a uC.1.1 uC.1.2 uC.2.2.1 ts hts_nd (fun q hq => by
    have hqs := hts_spec q hq
    exact ⟨hqs.1, hqs.2.1, hqs.2.2.1⟩)
  have hpre2 := uT.2.1
  have hpre12 : st.gates <+: uT.1.1.gates := prefix_trans hpre1 hpre2
  have hrt_lt : uT.1.2.root < 3 * k + uT.1.1.gates.length := ATree.wf_rt_lt (ATree.valid_wf uT.2.2.1)
  refine ⟨(uT.1.1, uT.1.2.root), hpre12, hrt_lt, ?_, fun x => ?_⟩
  · have g1 := uC.2.2.2.2.1
    have hdep : uC.1.2.depth = atree_base.depth := uC.2.2.2.1
    have g2 : uT.1.1.gates.length ≤ uC.1.1.gates.length + sumTermAt ts i * (1 + atree_base.depth) := by
      simpa [hdep, sumTermAt] using uT.2.2.2.2.1
    dsimp only [sumCacAt] at g1 ⊢
    omega
  · rw [ATree.valid_eval uT.2.2.1 (wordFun x) (word_length k x)]
    have hpre_b2 : st_base.gates <+: uT.1.1.gates := prefix_trans hpre_base hpre12
    have hpre_b1 : st_base.gates <+: uC.1.1.gates := prefix_trans hpre_base hpre1
    constructor
    · intro hall
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · have hqs := hbs_spec q hq
        have hmem_leaf := hall q.2 hqs.2.2.1 hqs.2.2.2.1
        rw [uT.2.2.2.2.2.1 q.2 hqs.2.2.1 hqs.2.2.2.1 (hdisj q hq)] at hmem_leaf
        rw [CState.wireAt_stable hpre2 (ATree.wf_leafWire_lt (ATree.valid_wf uC.2.2.1) q.2 hqs.2.2.1 hqs.2.2.2.1) (wordFun x) (word_length k x)] at hmem_leaf
        refine (uC.2.2.2.2.2.2 q hq x ?_ ?_).mp hmem_leaf
        · rw [CState.wireAt_stable hpre_base ht_base (wordFun x) (word_length k x)]; exact ht_ev x
        · intro u lv
          rw [CState.wireAt_stable hpre_base (hqs.1.1 u lv) (wordFun x) (word_length k x)]
          exact hqs.2.2.2.2.2 x u lv
      · have hqs := hts_spec q hq
        have hmem_leaf := hall q.2 hqs.2.1 hqs.2.2.1
        refine (uT.2.2.2.2.2.2 q hq x ?_).mp hmem_leaf
        intro _ _
        have hq_not_b : q.2 ∉ bs.map Prod.snd := fun h => by
          rw [List.mem_map] at h
          obtain ⟨q', hq', heq⟩ := h
          exact hdisj q' hq' (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        rw [uC.2.2.2.2.2.1 q.2 hqs.2.1 hqs.2.2.1 hq_not_b,
          CState.wireAt_stable hpre1 (ATree.wf_leafWire_lt (ATree.valid_wf hvA_st) q.2 hqs.2.1 hqs.2.2.1) (wordFun x) (word_length k x),
          CState.wireAt_stable hpre_base (ATree.wf_leafWire_lt (ATree.valid_wf hvA_base) q.2 hqs.2.1 hqs.2.2.1) (wordFun x) (word_length k x)]
        exact hqs.2.2.2 x
    · rintro ⟨hC, hT⟩ j hj1 hj2
      rcases hcov j hj1 hj2 with rfl | hjB | hjT
      · rw [uT.2.2.2.2.2.1 0 hj1 hj2 h0_not_t, uC.2.2.2.2.2.1 0 hj1 hj2 h0_not_b, hlw0,
          CState.wireAt_stable hpre_b2 ht_base (wordFun x) (word_length k x)]
        exact ht_ev x
      · rw [List.mem_map] at hjB
        obtain ⟨q, hq, rfl⟩ := hjB
        have hqs := hbs_spec q hq
        rw [uT.2.2.2.2.2.1 q.2 hj1 hj2 (hdisj q hq),
          CState.wireAt_stable hpre2 (ATree.wf_leafWire_lt (ATree.valid_wf uC.2.2.1) q.2 hj1 hj2) (wordFun x) (word_length k x)]
        refine (uC.2.2.2.2.2.2 q hq x ?_ ?_).mpr (hC q hq)
        · rw [CState.wireAt_stable hpre_base ht_base (wordFun x) (word_length k x)]; exact ht_ev x
        · intro u lv
          rw [CState.wireAt_stable hpre_base (hqs.1.1 u lv) (wordFun x) (word_length k x)]
          exact hqs.2.2.2.2.2 x u lv
      · rw [List.mem_map] at hjT
        obtain ⟨q, hq, rfl⟩ := hjT
        have hqs := hts_spec q hq
        refine (uT.2.2.2.2.2.2 q hq x ?_).mpr (hT q hq)
        intro _ _
        have hq_not_b : q.2 ∉ bs.map Prod.snd := fun h => by
          rw [List.mem_map] at h
          obtain ⟨q', hq', heq⟩ := h
          exact hdisj q' hq' (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        rw [uC.2.2.2.2.2.1 q.2 hj1 hj2 hq_not_b,
          CState.wireAt_stable hpre1 (ATree.wf_leafWire_lt (ATree.valid_wf hvA_st) q.2 hj1 hj2) (wordFun x) (word_length k x),
          CState.wireAt_stable hpre_base (ATree.wf_leafWire_lt (ATree.valid_wf hvA_base) q.2 hj1 hj2) (wordFun x) (word_length k x)]
        exact hqs.2.2.2 x

noncomputable def emitAllTaps {k : ℕ} (st_base : CState (3 * k))
    (cost : Fin k → ℕ) (spec : Fin k → Fin 3 → (Fin k → Fin 3) → Prop)
    (step : ∀ (i : Fin k) (a : Fin 3) (st : CState (3 * k)), st_base.gates <+: st.gates →
      { p : CState (3 * k) × ℕ //
        st.gates <+: p.1.gates ∧
        p.2 < 3 * k + p.1.gates.length ∧
        p.1.gates.length ≤ st.gates.length + cost i ∧
        ∀ x : Fin k → Fin 3, wireAt p.1 p.2 (wordFun x) = true ↔ spec i a x }) :
    ∀ (ps : List (Fin k × Fin 3)) (st : CState (3 * k)) (hpre : st_base.gates <+: st.gates)
      (acc : Fin k → Fin 3 → ℕ), (∀ i a, acc i a < 3 * k + st.gates.length) →
      { p : CState (3 * k) × (Fin k → Fin 3 → ℕ) //
        st.gates <+: p.1.gates ∧
        (∀ i a, p.2 i a < 3 * k + p.1.gates.length) ∧
        p.1.gates.length ≤ st.gates.length + (ps.map (fun q => cost q.1)).sum ∧
        (∀ i' a', (i', a') ∉ ps → p.2 i' a' = acc i' a') ∧
        (∀ q ∈ ps, ∀ x : Fin k → Fin 3, wireAt p.1 (p.2 q.1 q.2) (wordFun x) = true ↔ spec q.1 q.2 x) }
  | [], st, _, acc, hacc =>
    ⟨(st, acc), List.prefix_rfl, hacc, by simp, fun _ _ _ => rfl, fun _ h => by simp at h⟩
  | (i, a) :: tl, st, hpre, acc, hacc => by
    let r1 := step i a st hpre
    have hpre1 : st.gates <+: r1.1.1.gates := r1.2.1
    have hlen1 : st.gates.length ≤ r1.1.1.gates.length := hpre1.length_le
    let f1 : Fin k → Fin 3 → ℕ := fun i' a' => if i' = i ∧ a' = a then r1.1.2 else acc i' a'
    have hf1 : ∀ i' a', f1 i' a' < 3 * k + r1.1.1.gates.length := fun i' a' => by
      dsimp only [f1]; split_ifs
      · exact r1.2.2.1
      · have := hacc i' a'; omega
    let rest := emitAllTaps st_base cost spec step tl r1.1.1 (prefix_trans hpre hpre1) f1 hf1
    have hpre2 : r1.1.1.gates <+: rest.1.1.gates := rest.2.1
    refine ⟨rest.1, prefix_trans hpre1 hpre2, rest.2.2.1, ?_, ?_, fun q hq x => ?_⟩
    · have g1 : r1.1.1.gates.length ≤ st.gates.length + cost i := r1.2.2.2.1
      have g2 : rest.1.1.gates.length ≤ r1.1.1.gates.length + (tl.map (fun q => cost q.1)).sum :=
        rest.2.2.2.1
      simp only [List.map_cons, List.sum_cons]
      omega
    · intro i' a' hnot
      have hne : ¬ (i' = i ∧ a' = a) := fun ⟨h1, h2⟩ => hnot (by simp [h1, h2])
      have hnot_tl : (i', a') ∉ tl := fun h => hnot (by simp [h])
      rw [rest.2.2.2.2.1 i' a' hnot_tl]
      simp [f1, hne]
    · by_cases htl : q ∈ tl
      · exact rest.2.2.2.2.2 q htl x
      · have hq0 : q = (i, a) := by
          simp only [List.mem_cons] at hq
          rcases hq with rfl | h
          · rfl
          · exact absurd h htl
        subst hq0
        rw [rest.2.2.2.2.1 i a htl]
        simp only [f1, if_pos (⟨rfl, rfl⟩ : i = i ∧ a = a)]
        rw [CState.wireAt_stable hpre2 r1.2.2.1 (wordFun x) (word_length k x)]
        exact r1.2.2.2.2 x

lemma list_sum_disjoint_weight_le {V : Type*} [DecidableEq V] (w : V → ℕ)
    (l : List (Finset V)) (U : Finset V) (hnd : l.Nodup) (hsub : ∀ A ∈ l, A ⊆ U)
    (hdisj : ∀ A ∈ l, ∀ B ∈ l, A ≠ B → Disjoint A B) :
    (l.map (fun A => ∑ x ∈ A, w x)).sum ≤ ∑ x ∈ U, w x := by
  induction l generalizing U with
  | nil => simp
  | cons A tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hnd
    have hA : A ⊆ U := hsub A (by simp)
    have hsub_tl : ∀ B ∈ tl, B ⊆ U \ A := fun B hB =>
      Finset.subset_sdiff.mpr ⟨hsub B (by simp [hB]),
        hdisj B (by simp [hB]) A (by simp) (fun h => hnd.1 (h ▸ hB))⟩
    have htl := ih (U \ A) hnd.2 hsub_tl (fun X hX Y hY hne => hdisj X (by simp [hX]) Y (by simp [hY]) hne)
    have hsp := Finset.sum_sdiff (f := w) hA
    omega

lemma list_sum_flatMap_3 {k : ℕ} (g : Fin k → ℕ) (l : List (Fin k)) :
    ((l.flatMap (fun i => (List.finRange 3).map (fun a : Fin 3 => (i, a)))).map
      (fun q => g q.1)).sum = 3 * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    have h3 : ((List.map (fun a : Fin 3 => (hd, a)) (List.finRange 3)).map (fun q => g q.1)).sum = 3 * g hd := by
      simp [List.finRange]; ring
    rw [h3]
    ring

lemma sum_fin_flatMap_pair {k : ℕ} (g : Fin k → ℕ) :
    (((List.finRange k).flatMap (fun i => (List.finRange 3).map (fun a : Fin 3 => (i, a)))).map
      (fun q => g q.1)).sum = 3 * ∑ i : Fin k, g i := by
  rw [list_sum_flatMap_3]
  rfl

lemma sumCacAt_sum_le {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (S : Finset (Fin n))
    (bs : List (CacBundle G S × ℕ)) (hnd : (bs.map (fun q => q.1.R)).Nodup) :
    ∑ i : Fin k, sumCacAt G S bs i ≤
      Finset.univ.sum (fun i : Fin k => (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card) := by
  have hswap : ∀ q : CacBundle G S × ℕ,
      ∑ i : Fin k, (Finset.univ.filter (fun u : {u : {v : Fin n // v ∈ S} // u ∈ q.1.R} =>
        G.Adj (Sum.inl i) (Sum.inr u.1.1))).card =
      ∑ v ∈ q.1.R, (crossNbrs G v.1).card := by
    intro q
    calc ∑ i : Fin k, (Finset.univ.filter (fun u : {u : {v : Fin n // v ∈ S} // u ∈ q.1.R} =>
          G.Adj (Sum.inl i) (Sum.inr u.1.1))).card
        = ∑ i : Fin k, ∑ u : {u : {v : Fin n // v ∈ S} // u ∈ q.1.R},
            (if G.Adj (Sum.inl i) (Sum.inr u.1.1) then 1 else 0) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.card_filter _ _)
      _ = ∑ u : {u : {v : Fin n // v ∈ S} // u ∈ q.1.R}, ∑ i : Fin k,
            (if G.Adj (Sum.inl i) (Sum.inr u.1.1) then 1 else 0) := Finset.sum_comm
      _ = ∑ u : {u : {v : Fin n // v ∈ S} // u ∈ q.1.R}, (crossNbrs G u.1.1).card := by
          refine Finset.sum_congr rfl (fun u _ => (Finset.card_filter _ _).symm)
      _ = ∑ v ∈ q.1.R, (crossNbrs G v.1).card :=
          Finset.sum_coe_sort q.1.R (fun v => (crossNbrs G v.1).card)
  calc ∑ i : Fin k, sumCacAt G S bs i
      = (bs.map (fun q => ∑ i : Fin k, (Finset.univ.filter (fun u : {u : {v : Fin n // v ∈ S} // u ∈ q.1.R} =>
          G.Adj (Sum.inl i) (Sum.inr u.1.1))).card)).sum := by
        dsimp only [sumCacAt]
        induction bs with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          congr 1
          exact ih (List.nodup_cons.mp hnd).2
    _ = ((bs.map (fun q => q.1.R)).map (fun R => ∑ v ∈ R, (crossNbrs G v.1).card)).sum := by
        rw [List.map_map]
        congr 1
        refine List.map_congr_left (fun q _ => hswap q)
    _ ≤ ∑ v : {v : Fin n // v ∈ S}, (crossNbrs G v.1).card := by
        apply list_sum_disjoint_weight_le (fun v : {v : Fin n // v ∈ S} => (crossNbrs G v.1).card)
          (bs.map (fun q => q.1.R)) Finset.univ hnd (fun _ _ => Finset.subset_univ _)
        intro R1 h1 R2 h2 hne
        rw [List.mem_map] at h1 h2
        obtain ⟨q1, _, rfl⟩ := h1
        obtain ⟨q2, _, rfl⟩ := h2
        exact comps_pairwiseDisjoint _ q1.1.hR _ q2.1.hR hne
    _ ≤ Finset.univ.sum (fun i : Fin k => (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card) :=
        cross_sum_le G S

lemma sumTermAt_sum_le {k : ℕ} (ts : List ((Fin k × Fin k) × ℕ)) :
    ∑ i : Fin k, sumTermAt ts i ≤ 2 * ts.length := by
  have h1 : ∀ p : Fin k × Fin k, ∑ i : Fin k, (if p.1 = i ∨ p.2 = i then 1 else 0) ≤ 2 := by
    intro p
    calc ∑ i : Fin k, (if p.1 = i ∨ p.2 = i then 1 else 0)
        ≤ ∑ i : Fin k, ((if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          split_ifs <;> omega
      _ = (∑ i : Fin k, if p.1 = i then 1 else 0) + (∑ i : Fin k, if p.2 = i then 1 else 0) :=
          Finset.sum_add_distrib
      _ = 1 + 1 := by simp
      _ = 2 := rfl
  induction ts with
  | nil => simp [sumTermAt]
  | cons hd tl ih =>
    simp only [sumTermAt, List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
    dsimp only [sumTermAt] at ih
    have hhd := h1 hd.1
    omega

def enumIdx {α : Type*} : ℕ → List α → List (α × ℕ)
  | _, [] => []
  | j, a :: tl => (a, j) :: enumIdx (j + 1) tl

lemma enumIdx_map_fst {α : Type*} : ∀ (j : ℕ) (l : List α), (enumIdx j l).map Prod.fst = l
  | _, [] => rfl
  | j, a :: tl => by simp [enumIdx, enumIdx_map_fst (j + 1) tl]

lemma enumIdx_bounds {α : Type*} : ∀ (j : ℕ) (l : List α) (q : α × ℕ) (hq : q ∈ enumIdx j l),
    j ≤ q.2 ∧ q.2 < j + l.length ∧ l[q.2 - j]? = some q.1
  | _, [], q, hq => by simp [enumIdx] at hq
  | j, a :: tl, q, hq => by
    simp only [enumIdx, List.mem_cons] at hq
    rcases hq with rfl | htl
    · exact ⟨le_rfl, by simp, by simp⟩
    · have ht := enumIdx_bounds (j + 1) tl q htl
      have hsub : q.2 - j = (q.2 - (j + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [hsub, List.getElem?_cons_succ]
      exact ht.2.2

lemma mem_map_snd_enumIdx {α : Type*} : ∀ (lo : ℕ) (l : List α) (x : ℕ),
    lo ≤ x → x < lo + l.length → x ∈ (enumIdx lo l).map Prod.snd
  | _, [], _, h1, h2 => by simp at h2; omega
  | lo, _ :: tl, x, h1, h2 => by
    by_cases hx : x = lo
    · subst hx; simp [enumIdx]
    · simp only [enumIdx, List.map_cons, List.mem_cons]
      right; exact mem_map_snd_enumIdx (lo + 1) tl x (by omega) (by simp at h2; omega)

lemma enumIdx_nodup {α : Type*} : ∀ (j : ℕ) (l : List α),
    ((enumIdx j l).map Prod.snd).Nodup
  | _, [] => by simp [enumIdx]
  | j, a :: tl => by
    simp only [enumIdx, List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, enumIdx_nodup (j + 1) tl⟩
    rw [List.mem_map] at h
    obtain ⟨q, hq, heq⟩ := h
    have hb := (enumIdx_bounds (j + 1) tl q hq).1
    omega

lemma log2_four_mul {s : ℕ} (hs : 1 ≤ s) : Nat.log2 (4 * s) = Nat.log2 s + 2 := by
  have h1 : Nat.log2 (2 * (2 * s)) = Nat.log2 (2 * s) + 1 := by
    conv_lhs => rw [Nat.log2_def, if_pos (by omega)]
    simp [Nat.mul_div_right _ (by decide : 0 < 2)]
  have h2 : Nat.log2 (2 * s) = Nat.log2 s + 1 := by
    conv_lhs => rw [Nat.log2_def, if_pos (by omega)]
    simp [Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [show 4 * s = 2 * (2 * s) by ring, h1, h2]

lemma ext_iff_no_cross_false {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (S : Finset (Fin n)) (hS : S = peelAux G (n + 1) Finset.univ)
    (R : Finset {v : Fin n // v ∈ S}) (hR : R ∈ Comps (indS G S) Finset.univ)
    (h0 : ∀ a ∈ R, (crossNbrs G a.1).card = 0)
    (hfail : ¬ SetColComp G R (fun _ => 0)) (y : Fin k → Fin 3) :
    ¬ (∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = y i) ∧ ∀ v w, G.Adj v w → c v ≠ c w) := by
  rw [ext_iff_setCol_core G y, ← hS, setCol_core_iff_comps]
  intro h
  apply hfail
  obtain ⟨c, hc1, hc2⟩ := h.2 R hR
  refine ⟨c, hc1, fun a i hadj => ?_⟩
  have hmem : i ∈ crossNbrs G a.1.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
  have hpos : 0 < (crossNbrs G a.1.1).card := Finset.card_pos.mpr ⟨i, hmem⟩
  have h0a := h0 a.1 a.2
  omega

lemma solve_pcx_early_false (k n : ℕ) (G : SimpleGraph (Fin k ⊕ Fin n))
    (S : Finset (Fin n)) (hS : S = peelAux G (n + 1) Finset.univ)
    (hbad : ∃ R ∈ Comps (indS G S) Finset.univ,
      (∀ a ∈ R, (crossNbrs G a.1).card = 0) ∧ ¬ SetColComp G R (fun _ => 0))
    (s : ℕ) (hs : 2 ≤ s) :
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Fin 3 → ℕ),
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (3 * k) C ∧
      C.size ≤ 60 * 1000 * s * (1 + Nat.log2 s) ∧ C.output < 3 * k + C.size ∧
      (∀ i a, tap i a < 3 * k + C.size) ∧
      ∀ x : Fin k → Fin 3, let ws := C.wires (wordFun x)
        (ws.getD C.output false = true ↔
          ∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧ ∀ v w, G.Adj v w → c v ≠ c w) ∧
        ∀ i a, ws.getD (tap i a) false = true ↔
          ∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ j, c (Sum.inl j) = Function.update x i a j) ∧
            ∀ v w, G.Adj v w → c v ≠ c w := by
  let st0 := CState.empty (3 * k)
  let pF := emitFalse st0
  have hb : st0.gates <+: pF.1.gates ∧ pF.2 < 3 * k + pF.1.gates.length ∧
      pF.1.gates.length = st0.gates.length + 1 := emitFalse_bound st0
  let C := pF.1.toCircuit pF.2
  have hsz : C.size = 1 := by
    dsimp only [C, CState.toCircuit, PEqualNP.CircuitLowerBounds.Circuit.size]
    rw [hb.2.2]; simp [st0, CState.empty]
  refine ⟨C, fun _ _ => pF.2, CState.monotone2 pF.1 pF.2, CState.readsBack pF.1 pF.2, ?_, ?_, ?_, fun x => ?_⟩
  · rw [hsz]
    have hlog1 : 1 ≤ 1 + Nat.log2 s := by omega
    nlinarith
  · simpa [C, CState.toCircuit, PEqualNP.CircuitLowerBounds.Circuit.size] using hb.2.1
  · intro _ _; simpa [C, CState.toCircuit, PEqualNP.CircuitLowerBounds.Circuit.size] using hb.2.1
  · obtain ⟨R, hR, h0, hfail⟩ := hbad
    have hev : (C.wires (wordFun x)).getD pF.2 false = false := by
      dsimp only [C]
      rw [wireAt_eq_eval]
      exact emitFalse_eval st0 (wordFun x) (word_length k x)
    refine ⟨?_, fun i a => ?_⟩
    · rw [show C.output = pF.2 from rfl, hev]
      exact ⟨fun h => by simp at h, fun h => absurd h (ext_iff_no_cross_false G S hS R hR h0 hfail x)⟩
    · rw [hev]
      exact ⟨fun h => by simp at h, fun h => absurd h (ext_iff_no_cross_false G S hS R hR h0 hfail (Function.update x i a))⟩

lemma ext_iff_term_cac {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    (S : Finset (Fin n)) (hS : S = peelAux G (n + 1) Finset.univ)
    (hgood : ∀ R ∈ Comps (indS G S) Finset.univ,
      (∀ a ∈ R, (crossNbrs G a.1).card = 0) → SetColComp G R (fun _ => 0))
    (y : Fin k → Fin 3) :
    (∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = y i) ∧ ∀ v w, G.Adj v w → c v ≠ c w) ↔
    (∀ R ∈ (Comps (indS G S) Finset.univ).toList.filter
        (fun R => IsCactus (indR G R) ∧ ∃ a ∈ R, 0 < (crossNbrs G a.1).card), SetColComp G R y) ∧
    (∀ p ∈ (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ G.Adj (Sum.inl p.1) (Sum.inl p.2))).toList,
        y p.1 ≠ y p.2) := by
  rw [ext_iff_setCol_core G y, ← hS, setCol_core_iff_comps]
  constructor
  · rintro ⟨hterm, hcomps⟩
    refine ⟨fun R hR => ?_, fun p hp => ?_⟩
    · rw [List.mem_filter, Finset.mem_toList] at hR
      exact hcomps R hR.1
    · rw [Finset.mem_toList, Finset.mem_filter] at hp
      exact hterm p hp.2.1 hp.2.2
  · rintro ⟨hcac, hterm⟩
    refine ⟨fun p hp hadj => hterm p (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hadj⟩)),
      fun R hR => ?_⟩
    by_cases hcross : ∃ a ∈ R, 0 < (crossNbrs G a.1).card
    · by_cases hcacR : IsCactus (indR G R)
      · exact hcac R (List.mem_filter.mpr ⟨Finset.mem_toList.mpr hR, decide_eq_true ⟨hcacR, hcross⟩⟩)
      · exact noncactus_comp_always_col G hdeg3 hS hR hcross hcacR y
    · push Not at hcross
      have h0 : ∀ a ∈ R, (crossNbrs G a.1).card = 0 := fun a ha => Nat.eq_zero_of_le_zero (hcross a ha)
      obtain ⟨c, hc1, _⟩ := hgood R hR h0
      refine ⟨c, hc1, fun a i hadj => ?_⟩
      have hmem : i ∈ crossNbrs G a.1.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      have hpos : 0 < (crossNbrs G a.1.1).card := Finset.card_pos.mpr ⟨i, hmem⟩
      have := h0 a.1 a.2
      omega

lemma cacRs_sum_le {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) (S : Finset (Fin n))
    (rs : List (Finset {v : Fin n // v ∈ S})) (hnd : rs.Nodup)
    (hmem : ∀ R ∈ rs, R ∈ Comps (indS G S) Finset.univ ∧ ∃ a ∈ R, 0 < (crossNbrs G a.1).card) :
    (rs.map (fun R => (Finset.univ : Finset {u : {v : Fin n // v ∈ S} // u ∈ R}).sum
      (fun u => (crossNbrs G u.1.1).card))).sum ≤
      Finset.univ.sum (fun i : Fin k => (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card) ∧
    rs.length ≤
      Finset.univ.sum (fun i : Fin k => (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card) := by
  have h1 : (rs.map (fun R => (Finset.univ : Finset {u : {v : Fin n // v ∈ S} // u ∈ R}).sum
      (fun u => (crossNbrs G u.1.1).card))).sum =
      (rs.map (fun R => ∑ v ∈ R, (crossNbrs G v.1).card)).sum := by
    congr 1
    refine List.map_congr_left (fun R _ => Finset.sum_coe_sort R (fun v => (crossNbrs G v.1).card))
  have h2 : (rs.map (fun R => ∑ v ∈ R, (crossNbrs G v.1).card)).sum ≤
      Finset.univ.sum (fun i : Fin k => (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card) := by
    refine le_trans (list_sum_disjoint_weight_le (fun v : {v : Fin n // v ∈ S} => (crossNbrs G v.1).card)
      rs Finset.univ hnd (fun _ _ => Finset.subset_univ _) ?_) (cross_sum_le G S)
    intro R1 hR1 R2 hR2 hne
    exact comps_pairwiseDisjoint _ (hmem R1 hR1).1 _ (hmem R2 hR2).1 hne
  have h3 : rs.length ≤ (rs.map (fun R => ∑ v ∈ R, (crossNbrs G v.1).card)).sum := by
    have : rs.length = (rs.map (fun _ => 1)).sum := by simp
    rw [this]
    refine list_sum_map_le rs (fun _ => 1) (fun R => ∑ v ∈ R, (crossNbrs G v.1).card) (fun R hR => ?_)
    obtain ⟨a, ha, hpos⟩ := (hmem R hR).2
    have hle := Finset.single_le_sum (fun v _ => Nat.zero_le ((crossNbrs G v.1).card)) ha
    omega
  exact ⟨h1 ▸ h2, h3.trans h2⟩

lemma solve_pcx_good (k n : ℕ) (G : SimpleGraph (Fin k ⊕ Fin n))
    (hdeg3 : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3)
    (S : Finset (Fin n)) (hS : S = peelAux G (n + 1) Finset.univ)
    (hgood : ∀ R ∈ Comps (indS G S) Finset.univ,
      (∀ a ∈ R, (crossNbrs G a.1).card = 0) → SetColComp G R (fun _ => 0)) :
    let cross := Finset.univ.sum (fun i : Fin k =>
      (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card)
    let edges := (Finset.univ.filter (fun p : Fin k × Fin k =>
      p.1 < p.2 ∧ G.Adj (Sum.inl p.1) (Sum.inl p.2))).card
    let s := cross + edges + 2
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Fin 3 → ℕ),
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (3 * k) C ∧
      C.size ≤ 60 * 1000 * s * (1 + Nat.log2 s) ∧ C.output < 3 * k + C.size ∧
      (∀ i a, tap i a < 3 * k + C.size) ∧
      ∀ x : Fin k → Fin 3, let ws := C.wires (wordFun x)
        (ws.getD C.output false = true ↔
          ∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧ ∀ v w, G.Adj v w → c v ≠ c w) ∧
        ∀ i a, ws.getD (tap i a) false = true ↔
          ∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ j, c (Sum.inl j) = Function.update x i a j) ∧
            ∀ v w, G.Adj v w → c v ≠ c w := by
  intro cross edges s
  have hs2 : 2 ≤ s := by omega
  let cacRs := (Comps (indS G S) Finset.univ).toList.filter
    (fun R => IsCactus (indR G R) ∧ ∃ a ∈ R, 0 < (crossNbrs G a.1).card)
  let termPs := (Finset.univ.filter (fun p : Fin k × Fin k =>
    p.1 < p.2 ∧ G.Adj (Sum.inl p.1) (Sum.inl p.2))).toList
  have hcacRs_nd : cacRs.Nodup := (Finset.nodup_toList _).filter _
  have hcacRs_mem : ∀ R ∈ cacRs, R ∈ Comps (indS G S) Finset.univ ∧
      IsCactus (indR G R) ∧ ∃ a ∈ R, 0 < (crossNbrs G a.1).card := fun R hR => by
    rw [List.mem_filter, Finset.mem_toList, decide_eq_true_eq] at hR
    exact ⟨hR.1, hR.2.1, hR.2.2⟩
  have hcsum := cacRs_sum_le G S cacRs hcacRs_nd (fun R hR => ⟨(hcacRs_mem R hR).1, (hcacRs_mem R hR).2.2⟩)
  have hterm_len : termPs.length = edges := Finset.length_toList _
  let st0 := CState.empty (3 * k)
  let pT := emitTrue st0
  have hbT : st0.gates <+: pT.1.gates ∧ pT.2 < 3 * k + pT.1.gates.length ∧
      pT.1.gates.length = st0.gates.length + 1 := emitTrue_bound st0
  let pF := emitFalse pT.1
  have hbF : pT.1.gates <+: pF.1.gates ∧ pF.2 < 3 * k + pF.1.gates.length ∧
      pF.1.gates.length = pT.1.gates.length + 1 := emitFalse_bound pT.1
  have hlenTF : pT.1.gates.length ≤ pF.1.gates.length := hbF.1.length_le
  have ht_evF : ∀ x : Fin k → Fin 3, wireAt pF.1 pT.2 (wordFun x) = true := fun x => by
    rw [CState.wireAt_stable hbF.1 hbT.2.1 (wordFun x) (word_length k x)]
    exact emitTrue_eval st0 (wordFun x) (word_length k x)
  have hf_evF : ∀ inp : List Bool, inp.length = 3 * k → wireAt pF.1 pF.2 inp = false :=
    fun inp hinp => emitFalse_eval pT.1 inp hinp
  let cRes := emitCacList G hdeg3 hS pF.1 pT.2 pF.2 (by have := hbT.2.1; omega) hbF.2.1 hf_evF cacRs hcacRs_mem
  have hpreC : pF.1.gates <+: cRes.1.1.gates := cRes.2.1
  have hlenC : pF.1.gates.length ≤ cRes.1.1.gates.length := hpreC.length_le
  let tRes := emitTermList cRes.1.1 pF.2 (by have := hbF.2.1; omega) termPs
  have hpreT : cRes.1.1.gates <+: tRes.1.1.gates := tRes.2.1
  have hlenT : cRes.1.1.gates.length ≤ tRes.1.1.gates.length := hpreT.length_le
  have hpreFT : pF.1.gates <+: tRes.1.1.gates := prefix_trans hpreC hpreT
  have hlenFT : pF.1.gates.length ≤ tRes.1.1.gates.length := hpreFT.length_le
  let M := 1 + cRes.1.2.length + termPs.length
  have hM_pos : 0 < M := by omega
  have hc_len : cRes.1.2.length = cacRs.length := by
    rw [← List.length_map (f := CacBundle.R), cRes.2.2.1]
  have hM_le : M ≤ s - 1 := by omega
  let leafFn : ℕ → ℕ := fun j =>
    if j = 0 then pT.2
    else if j < 1 + cRes.1.2.length then (cRes.1.2[j - 1]?).elim pT.2 (fun b => b.evalT.tab 0 0)
    else (tRes.1.2[j - (1 + cRes.1.2.length)]?).elim pT.2 id
  have hleafFn : ∀ j, 0 ≤ j → j < M → leafFn j < 3 * k + tRes.1.1.gates.length := by
    intro j hj1 hj2
    dsimp only [leafFn]
    split_ifs with h0 hC
    · have := hbT.2.1; omega
    · cases hget : cRes.1.2[j - 1]? with
      | none => dsimp only [Option.elim]; exact Nat.lt_of_lt_of_le hbT.2.1 (by omega)
      | some b =>
        dsimp only [Option.elim]
        have hmem : b ∈ cRes.1.2 := List.mem_of_getElem? hget
        have hwf := CacBundle.wf_mono hpreT (cRes.2.2.2.2 b hmem).1
        exact b.out_lt hwf
    · cases hget : tRes.1.2[j - (1 + cRes.1.2.length)]? with
      | none => dsimp only [Option.elim]; exact Nat.lt_of_lt_of_le hbT.2.1 (by omega)
      | some w =>
        dsimp only [Option.elim, id]
        exact tRes.2.2.2.1 w (List.mem_of_getElem? hget)
  let atRes := buildATreeAux M tRes.1.1 leafFn 0 M hM_pos le_rfl hleafFn
  have hpreA : tRes.1.1.gates <+: atRes.1.1.gates := atRes.2.1
  have hlenA : tRes.1.1.gates.length ≤ atRes.1.1.gates.length := hpreA.length_le
  let st_base := atRes.1.1
  let atree_base := atRes.1.2
  have hvA_base : ATree.Valid st_base 0 M atree_base := atRes.2.2.1
  have hlw_base : ∀ j, 0 ≤ j → j < M → atree_base.leafWire j = leafFn j := atRes.2.2.2.1
  have hlw0 : atree_base.leafWire 0 = pT.2 := by
    rw [hlw_base 0 (le_refl _) hM_pos]; simp [leafFn]
  have hpreF_base : pF.1.gates <+: st_base.gates := prefix_trans hpreFT hpreA
  have hlenF_base : pF.1.gates.length ≤ st_base.gates.length := hpreF_base.length_le
  have ht_base : pT.2 < 3 * k + st_base.gates.length := by have := hbT.2.1; omega
  have hf_base : pF.2 < 3 * k + st_base.gates.length := by have := hbF.2.1; omega
  have ht_ev_base : ∀ x : Fin k → Fin 3, wireAt st_base pT.2 (wordFun x) = true := fun x => by
    rw [CState.wireAt_stable hpreF_base (by have := hbT.2.1; omega) (wordFun x) (word_length k x)]; exact ht_evF x
  have hf_ev_base : ∀ inp : List Bool, inp.length = 3 * k → wireAt st_base pF.2 inp = false :=
    fun inp hinp => by rw [CState.wireAt_stable hpreF_base hbF.2.1 inp hinp]; exact hf_evF inp hinp
  let bs := enumIdx 1 cRes.1.2
  let ts := enumIdx (1 + cRes.1.2.length) termPs
  let H := 2 * Nat.log2 s + 5
  have hbs_nd : (bs.map Prod.snd).Nodup := enumIdx_nodup 1 cRes.1.2
  have hts_nd : (ts.map Prod.snd).Nodup := enumIdx_nodup (1 + cRes.1.2.length) termPs
  have hbs_spec : ∀ q ∈ bs, q.1.WF st_base ∧ sepHeight q.1.evalT.toSep ≤ H ∧ 0 ≤ q.2 ∧ q.2 < M ∧
      atree_base.leafWire q.2 = q.1.evalT.tab 0 0 ∧
      ∀ x : Fin k → Fin 3, ∀ u lv, wireAt st_base (q.1.vWire u lv) (wordFun x) = true ↔
        okV_cactus (indR G q.1.R) q.1.T q.1.hTle q.1.hTconn (okL_G G S q.1.R x) u (lv9 lv) := by
    intro q hq
    have hbnd := enumIdx_bounds 1 cRes.1.2 q hq
    have hq_mem : q.1 ∈ cRes.1.2 := List.mem_of_getElem? hbnd.2.2
    have hcs := cRes.2.2.2.2 q.1 hq_mem
    have hwf_base := CacBundle.wf_mono (prefix_trans hpreT hpreA) hcs.1
    have hcard_le : Fintype.card {u : {v : Fin n // v ∈ S} // u ∈ q.1.R} ≤ 4 * s := by
      have h1 := indR_card_le_3cross G hdeg3 hS q.1.hR q.1.hcac ⟨q.1.hcross.choose, q.1.hcross.choose_spec.1⟩
      have h2 : (Finset.univ : Finset {u : {v : Fin n // v ∈ S} // u ∈ q.1.R}).sum (fun u => (crossNbrs G u.1.1).card) =
          ∑ v ∈ q.1.R, (crossNbrs G v.1).card := Finset.sum_coe_sort q.1.R (fun v => (crossNbrs G v.1).card)
      have h3 : ∑ v ∈ q.1.R, (crossNbrs G v.1).card ≤ ∑ v : {v : Fin n // v ∈ S}, (crossNbrs G v.1).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ q.1.R)
      have h4 := cross_sum_le G S
      omega
    have hlog := nat_log2_mono hcard_le
    rw [log2_four_mul (by omega : 1 ≤ s)] at hlog
    have hH : sepHeight q.1.evalT.toSep ≤ H := by have := hcs.2.1; omega
    have hlw : atree_base.leafWire q.2 = q.1.evalT.tab 0 0 := by
      rw [hlw_base q.2 (by omega) (by omega)]
      dsimp only [leafFn]
      rw [if_neg (by omega), if_pos (by omega), hbnd.2.2]
      rfl
    refine ⟨hwf_base, hH, by omega, by omega, hlw, fun x u lv => ?_⟩
    rw [CState.wireAt_stable (prefix_trans hpreT hpreA) (hcs.1.1 u lv) (wordFun x) (word_length k x)]
    exact hcs.2.2 x (by rw [CState.wireAt_stable hbF.1 hbT.2.1 (wordFun x) (word_length k x)]; exact emitTrue_eval st0 (wordFun x) (word_length k x)) u lv
  have hts_spec : ∀ q ∈ ts, q.1.1 < q.1.2 ∧ 0 ≤ q.2 ∧ q.2 < M ∧
      ∀ x : Fin k → Fin 3, (wireAt st_base (atree_base.leafWire q.2) (wordFun x) = true ↔ x q.1.1 ≠ x q.1.2) := by
    intro q hq
    have hbnd := enumIdx_bounds (1 + cRes.1.2.length) termPs q hq
    have hq_mem : q.1 ∈ termPs := List.mem_of_getElem? hbnd.2.2
    have hlt : q.1.1 < q.1.2 := by rw [Finset.mem_toList, Finset.mem_filter] at hq_mem; exact hq_mem.2.1
    have hlw : atree_base.leafWire q.2 = (tRes.1.2[q.2 - (1 + cRes.1.2.length)]?).elim pT.2 id := by
      rw [hlw_base q.2 (by omega) (by omega)]
      dsimp only [leafFn]
      rw [if_neg (by omega), if_neg (by omega)]
    refine ⟨hlt, by omega, by omega, fun x => ?_⟩
    have hidx_lt : q.2 - (1 + cRes.1.2.length) < tRes.1.2.length := by rw [tRes.2.2.1]; omega
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp
      (by rw [ne_eq, List.getElem?_eq_none_iff]; omega : tRes.1.2[q.2 - (1 + cRes.1.2.length)]? ≠ none)
    rw [hlw, hw]
    dsimp only [Option.elim, id]
    have hw_lt : w < 3 * k + tRes.1.1.gates.length := tRes.2.2.2.1 w (List.mem_of_getElem? hw)
    rw [CState.wireAt_stable hpreA hw_lt (wordFun x) (word_length k x)]
    exact tRes.2.2.2.2.2 x (by rw [CState.wireAt_stable hpreC hbF.2.1 (wordFun x) (word_length k x)]; exact hf_evF (wordFun x) (word_length k x))
      (q.2 - (1 + cRes.1.2.length)) w q.1 hw hbnd.2.2
  have hdisj : ∀ q ∈ bs, q.2 ∉ ts.map Prod.snd := by
    intro q hq hmem
    rw [List.mem_map] at hmem
    obtain ⟨q', hq', heq⟩ := hmem
    have h1 := enumIdx_bounds 1 cRes.1.2 q hq
    have h2 := enumIdx_bounds (1 + cRes.1.2.length) termPs q' hq'
    omega
  have h0_not_b : 0 ∉ bs.map Prod.snd := fun h => by
    rw [List.mem_map] at h; obtain ⟨q, hq, heq⟩ := h; have := (enumIdx_bounds 1 cRes.1.2 q hq).1; omega
  have h0_not_t : 0 ∉ ts.map Prod.snd := fun h => by
    rw [List.mem_map] at h; obtain ⟨q, hq, heq⟩ := h; have := (enumIdx_bounds (1 + cRes.1.2.length) termPs q hq).1; omega
  have hcov : ∀ j, 0 ≤ j → j < M → j = 0 ∨ j ∈ bs.map Prod.snd ∨ j ∈ ts.map Prod.snd := by
    intro j hj1 hj2
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · by_cases hjb : j < 1 + cRes.1.2.length
      · right; left
        exact mem_map_snd_enumIdx 1 cRes.1.2 j (by omega) hjb
      · right; right
        exact mem_map_snd_enumIdx (1 + cRes.1.2.length) termPs j (by omega) hj2
  let costFn : Fin k → ℕ := fun i =>
    sumCacAt G S bs i * (18 + 2916 * H + atree_base.depth) + sumTermAt ts i * (1 + atree_base.depth)
  let specFn : Fin k → Fin 3 → (Fin k → Fin 3) → Prop := fun i a x =>
    (∀ q ∈ bs, SetColComp G q.1.R (Function.update x i a)) ∧
    (∀ q ∈ ts, Function.update x i a q.1.1 ≠ Function.update x i a q.1.2)
  let allPairs : List (Fin k × Fin 3) :=
    (List.finRange k).flatMap (fun i => (List.finRange 3).map (fun a => (i, a)))
  let tapRes := emitAllTaps st_base
    (fun i => sumCacAt G S bs i * (18 + 2916 * H + atree_base.depth) + sumTermAt ts i * (1 + atree_base.depth))
    (fun i a x => (∀ q ∈ bs, SetColComp G q.1.R (Function.update x i a)) ∧
      (∀ q ∈ ts, Function.update x i a q.1.1 ≠ Function.update x i a q.1.2))
    (fun i a st hpre => by
      let sr := updateForIA G hdeg3 hS H M pT.2 pF.2 st_base atree_base
        ht_base hf_base ht_ev_base hf_ev_base hvA_base hlw0 bs hbs_nd hbs_spec ts hts_nd hts_spec
        hdisj hcov h0_not_b h0_not_t i a st hpre
      exact ⟨sr.1, sr.2.1, sr.2.2.1, sr.2.2.2.1.trans (by rw [Nat.add_assoc]), sr.2.2.2.2⟩)
    allPairs st_base List.prefix_rfl (fun _ _ => pT.2) (fun _ _ => ht_base)
  let C := tapRes.1.1.toCircuit atree_base.root
  have hpre_final : st_base.gates <+: tapRes.1.1.gates := tapRes.2.1
  have hrt_base_lt : atree_base.root < 3 * k + st_base.gates.length :=
    ATree.wf_rt_lt (ATree.valid_wf hvA_base)
  refine ⟨C, tapRes.1.2, CState.monotone2 tapRes.1.1 atree_base.root,
    CState.readsBack tapRes.1.1 atree_base.root, ?_, ?_, ?_, fun x => ?_⟩
  · have hsz : C.size = tapRes.1.1.gates.length := rfl
    rw [hsz]
    have hg_tap := tapRes.2.2.2.1
    have hsum_pair := sum_fin_flatMap_pair costFn
    have hcac_nd_R : (bs.map (fun q => q.1.R)).Nodup := by
      have hbf : bs.map Prod.fst = cRes.1.2 := enumIdx_map_fst 1 cRes.1.2
      rw [show bs.map (fun q => q.1.R) = (bs.map Prod.fst).map CacBundle.R by simp [List.map_map, Function.comp_def]]
      rw [hbf, cRes.2.2.1]
      exact hcacRs_nd
    have hsum_cac := sumCacAt_sum_le G S bs hcac_nd_R
    have hsum_term := sumTermAt_sum_le ts
    have hts_len : ts.length = edges := by
      have := enumIdx_map_fst (1 + cRes.1.2.length) termPs
      rw [← List.length_map (f := Prod.fst), this, hterm_len]
    have hD_bd : atree_base.depth ≤ Nat.log2 s + 1 := by
      have hd : atree_base.depth ≤ Nat.log2 (M - 0 - 1) + (if M - 0 ≤ 1 then 0 else 1) := atRes.2.2.2.2.2
      have hM1 : M - 0 - 1 = M - 1 := by omega
      rw [hM1] at hd
      have hlogM := nat_log2_mono (by omega : M - 1 ≤ s)
      have h01 : (if M - 0 ≤ 1 then 0 else 1) ≤ 1 := by split_ifs <;> omega
      omega
    have hg_base : st_base.gates.length ≤ 2 + 8764 * s := by
      have g0 : pT.1.gates.length = 1 := by
        rw [show pT.1.gates.length = st0.gates.length + 1 from hbT.2.2]
        simp [st0, CState.empty]
      have g1 : pF.1.gates.length = 2 := by
        rw [show pF.1.gates.length = pT.1.gates.length + 1 from hbF.2.2, g0]
      have gc : cRes.1.1.gates.length ≤ pF.1.gates.length +
          8754 * (cacRs.map (fun R => (Finset.univ : Finset {u : {v : Fin n // v ∈ S} // u ∈ R}).sum
            (fun u => (crossNbrs G u.1.1).card))).sum := cRes.2.2.2.1
      have g2 : cRes.1.1.gates.length ≤ 2 + 8754 * cross :=
        gc.trans (Nat.le_trans (Nat.add_le_add_right (le_of_eq g1) _)
          (Nat.add_le_add_left (Nat.mul_le_mul_left 8754 hcsum.1) 2))
      have gt : tRes.1.1.gates.length = cRes.1.1.gates.length + 9 * termPs.length := tRes.2.2.2.2.1
      have g4 : st_base.gates.length ≤ tRes.1.1.gates.length + (M - 0 - 1) := atRes.2.2.2.2.1
      omega
    have hcost_sum : ∑ i : Fin k, costFn i ≤
        cross * (18 + 2916 * H + atree_base.depth) + 2 * edges * (1 + atree_base.depth) := by
      simp only [costFn, Finset.sum_add_distrib, ← Finset.sum_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hsum_cac) (Nat.mul_le_mul_right _ (by omega))
    have hA_le : 18 + 2916 * H + atree_base.depth ≤ 14599 * (1 + Nat.log2 s) := by
      dsimp only [H]; omega
    have hB_le : 1 + atree_base.depth ≤ 2 * (1 + Nat.log2 s) := by omega
    have h_tap_bd : ∑ i : Fin k, costFn i ≤ 14603 * s * (1 + Nat.log2 s) := by
      have hm1 : cross * (18 + 2916 * H + atree_base.depth) ≤ s * (14599 * (1 + Nat.log2 s)) :=
        Nat.mul_le_mul (by omega : cross ≤ s) hA_le
      have hm2 : 2 * edges * (1 + atree_base.depth) ≤ (2 * s) * (2 * (1 + Nat.log2 s)) :=
        Nat.mul_le_mul (by omega : 2 * edges ≤ 2 * s) hB_le
      have h12 : s * (14599 * (1 + Nat.log2 s)) + (2 * s) * (2 * (1 + Nat.log2 s)) =
          14603 * s * (1 + Nat.log2 s) := by ring
      omega
    have h_st_le : st_base.gates.length ≤ 8765 * s * (1 + Nat.log2 s) := by
      have hmul : s ≤ s * (1 + Nat.log2 s) := Nat.le_mul_of_pos_right s (by omega)
      have h8 : 2 + 8764 * s ≤ 8765 * s := by omega
      have h9 : st_base.gates.length ≤ 8765 * (s * (1 + Nat.log2 s)) :=
        Nat.le_trans hg_base (Nat.le_trans h8 (Nat.mul_le_mul_left 8765 hmul))
      rw [← Nat.mul_assoc] at h9
      exact h9
    have h_all : (allPairs.map (fun q =>
        sumCacAt G S bs q.1 * (18 + 2916 * H + atree_base.depth) + sumTermAt ts q.1 * (1 + atree_base.depth))).sum =
        3 * ∑ i : Fin k, costFn i := by
      simpa [costFn] using hsum_pair
    have htot : tapRes.1.1.gates.length ≤ 8765 * s * (1 + Nat.log2 s) + 3 * (14603 * s * (1 + Nat.log2 s)) :=
      hg_tap.trans (by rw [h_all]; exact Nat.add_le_add h_st_le (Nat.mul_le_mul_left 3 h_tap_bd))
    have hfinal_mul : 8765 * s * (1 + Nat.log2 s) + 3 * (14603 * s * (1 + Nat.log2 s)) ≤
        60 * 1000 * s * (1 + Nat.log2 s) := by
      have h60 : 8765 + 3 * 14603 ≤ 60 * 1000 := by decide
      calc 8765 * s * (1 + Nat.log2 s) + 3 * (14603 * s * (1 + Nat.log2 s))
          = (8765 + 3 * 14603) * (s * (1 + Nat.log2 s)) := by ring
        _ ≤ (60 * 1000) * (s * (1 + Nat.log2 s)) := Nat.mul_le_mul_right _ h60
        _ = 60 * 1000 * s * (1 + Nat.log2 s) := by ring
    exact htot.trans hfinal_mul
  · have hlen := hpre_final.length_le
    dsimp only [C, CState.toCircuit, PEqualNP.CircuitLowerBounds.Circuit.size]
    omega
  · intro i a; exact tapRes.2.2.1 i a
  · refine ⟨?_, fun i a => ?_⟩
    · dsimp only [C]
      rw [show (tapRes.1.1.toCircuit atree_base.root).output = atree_base.root from rfl,
        wireAt_eq_eval, CState.wireAt_stable hpre_final hrt_base_lt (wordFun x) (word_length k x),
        ATree.valid_eval hvA_base (wordFun x) (word_length k x), ext_iff_term_cac G hdeg3 S hS hgood x]
      constructor
      · intro hall
        refine ⟨fun R hR => ?_, fun p hp => ?_⟩
        · have hR' : R ∈ cRes.1.2.map CacBundle.R := by rw [cRes.2.2.1]; exact hR
          rw [List.mem_map] at hR'
          obtain ⟨b, hb, rfl⟩ := hR'
          have hmem_bs : b ∈ bs.map Prod.fst := by rw [enumIdx_map_fst 1 cRes.1.2]; exact hb
          rw [List.mem_map] at hmem_bs
          obtain ⟨q, hq, rfl⟩ := hmem_bs
          have hqs := hbs_spec q hq
          have hleaf := hall q.2 hqs.2.2.1 hqs.2.2.2.1
          rw [hqs.2.2.2.2.1] at hleaf
          exact (CacBundle.out_eval hdeg3 hS hqs.1 x x (hqs.2.2.2.2.2 x)).mp hleaf
        · have hp' : p ∈ ts.map Prod.fst := by rw [enumIdx_map_fst _ termPs]; exact hp
          rw [List.mem_map] at hp'
          obtain ⟨q, hq, rfl⟩ := hp'
          have hqs := hts_spec q hq
          exact (hqs.2.2.2 x).mp (hall q.2 hqs.2.1 hqs.2.2.1)
      · rintro ⟨hC, hT⟩ j hj1 hj2
        rcases hcov j hj1 hj2 with rfl | hjB | hjT
        · rw [hlw0]; exact ht_ev_base x
        · rw [List.mem_map] at hjB
          obtain ⟨q, hq, rfl⟩ := hjB
          have hqs := hbs_spec q hq
          rw [hqs.2.2.2.2.1]
          refine (CacBundle.out_eval hdeg3 hS hqs.1 x x (hqs.2.2.2.2.2 x)).mpr (hC q.1.R ?_)
          change q.1.R ∈ cacRs
          rw [← cRes.2.2.1]
          exact List.mem_map.mpr ⟨q.1, List.mem_of_getElem? (enumIdx_bounds 1 cRes.1.2 q hq).2.2, rfl⟩
        · rw [List.mem_map] at hjT
          obtain ⟨q, hq, rfl⟩ := hjT
          have hqs := hts_spec q hq
          exact (hqs.2.2.2 x).mpr (hT q.1 (List.mem_of_getElem? (enumIdx_bounds _ termPs q hq).2.2))
    · have hp_mem : (i, a) ∈ allPairs := by simp [allPairs]
      dsimp only [C]
      rw [wireAt_eq_eval, tapRes.2.2.2.2.2 (i, a) hp_mem x,
        ext_iff_term_cac G hdeg3 S hS hgood (Function.update x i a)]
      dsimp only [specFn]
      have hbs_eq : (∀ q ∈ bs, SetColComp G q.1.R (Function.update x i a)) ↔
          ∀ R ∈ cacRs, SetColComp G R (Function.update x i a) := by
        constructor
        · intro h R hR
          have hR' : R ∈ cRes.1.2.map CacBundle.R := by rw [cRes.2.2.1]; exact hR
          rw [List.mem_map] at hR'
          obtain ⟨b, hb, rfl⟩ := hR'
          have hmem_bs : b ∈ bs.map Prod.fst := by rw [enumIdx_map_fst 1 cRes.1.2]; exact hb
          rw [List.mem_map] at hmem_bs
          obtain ⟨q, hq, rfl⟩ := hmem_bs
          exact h q hq
        · intro h q hq
          apply h q.1.R
          rw [← cRes.2.2.1]
          exact List.mem_map.mpr ⟨q.1, List.mem_of_getElem? (enumIdx_bounds 1 cRes.1.2 q hq).2.2, rfl⟩
      have hts_eq : (∀ q ∈ ts, Function.update x i a q.1.1 ≠ Function.update x i a q.1.2) ↔
          ∀ p ∈ termPs, Function.update x i a p.1 ≠ Function.update x i a p.2 := by
        constructor
        · intro h p hp
          have hp' : p ∈ ts.map Prod.fst := by rw [enumIdx_map_fst _ termPs]; exact hp
          rw [List.mem_map] at hp'
          obtain ⟨q, hq, rfl⟩ := hp'
          exact h q hq
        · intro h q hq
          exact h q.1 (List.mem_of_getElem? (enumIdx_bounds _ termPs q hq).2.2)
      rw [hbs_eq, hts_eq]

lemma word_dec_eq {k : ℕ} (d1 d2 : ∀ a b : Fin 3, Decidable (a = b)) (x : Fin k → Fin 3) :
    (List.ofFn (fun i : Fin k => List.ofFn (fun a : Fin 3 => @decide (x i = a) (d1 (x i) a)))).flatten =
    (List.ofFn (fun i : Fin k => List.ofFn (fun a : Fin 3 => @decide (x i = a) (d2 (x i) a)))).flatten := by
  congr 1
  congr 1
  funext i
  congr 1
  funext a
  exact congrArg (@decide (x i = a)) (Subsingleton.elim _ _)

lemma finset_filter_dec_eq {α : Type*} [Fintype α] (p : α → Prop) (d1 d2 : DecidablePred p) :
    @Finset.filter α p d1 Finset.univ = @Finset.filter α p d2 Finset.univ := by
  ext x
  simp

lemma update_dec_eq {k : ℕ} (d1 d2 : DecidableEq (Fin k))
    (x : Fin k → Fin 3) (i : Fin k) (a : Fin 3) :
    @Function.update (Fin k) (fun _ => Fin 3) d1 x i a =
    @Function.update (Fin k) (fun _ => Fin 3) d2 x i a := by
  funext j
  by_cases hji : j = i <;> simp [Function.update, hji]

lemma main_pcx_aux :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ K : Nat, ∀ (k n : Nat) (G : SimpleGraph (Fin k ⊕ Fin n)),
      (∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3) →
      let cross := Finset.univ.sum (fun i : Fin k =>
        (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card)
      let edges := (Finset.univ.filter (fun p : Fin k × Fin k =>
        p.1 < p.2 ∧ G.Adj (Sum.inl p.1) (Sum.inl p.2))).card
      let s := cross + edges + 2
      let ext := fun x : Fin k → Fin 3 =>
        ∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
          ∀ v w, G.Adj v w → c v ≠ c w
      let word := fun x : Fin k → Fin 3 =>
        (List.ofFn (fun i : Fin k => List.ofFn (fun a : Fin 3 => decide (x i = a)))).flatten
      ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Fin 3 → Nat),
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*k) C ∧
        C.size ≤ K * s * (1 + Nat.log2 s) ∧ C.output < 3*k + C.size ∧
        (∀ i a, tap i a < 3*k + C.size) ∧
        ∀ x, let ws := C.wires (word x)
             (ws.getD C.output false = true ↔ ext x) ∧
             ∀ i a, ws.getD (tap i a) false = true ↔ ext (Function.update x i a)) := by
  refine ⟨60 * 1000, fun k n G hdeg3 => ?_⟩
  intro cross edges s ext word
  have hdeg3' : ∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3 := by
    intro v
    convert hdeg3 v using 2
  have hcross_eq : cross = Finset.univ.sum (fun i : Fin k =>
      (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card) := by
    dsimp only [cross]
  have hedges_eq : edges = (Finset.univ.filter (fun p : Fin k × Fin k =>
      p.1 < p.2 ∧ G.Adj (Sum.inl p.1) (Sum.inl p.2))).card := by
    dsimp only [edges]
    congr 1
    exact finset_filter_dec_eq _ _ _
  have hs_eq : s = Finset.univ.sum (fun i : Fin k =>
      (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card) +
      (Finset.univ.filter (fun p : Fin k × Fin k =>
        p.1 < p.2 ∧ G.Adj (Sum.inl p.1) (Sum.inl p.2))).card + 2 := by
    dsimp only [s]; rw [hcross_eq, hedges_eq]
  let S := peelAux G (n + 1) Finset.univ
  have hs2 : 2 ≤ s := Nat.le_add_left 2 (cross + edges)
  by_cases hbad : ∃ R ∈ Comps (indS G S) Finset.univ,
      (∀ a ∈ R, (crossNbrs G a.1).card = 0) ∧ ¬ SetColComp G R (fun _ => 0)
  · obtain ⟨C, tap, h1, h2, h3, h4, h5, h6⟩ := solve_pcx_early_false k n G S rfl hbad s hs2
    refine ⟨C, tap, h1, h2, h3, h4, h5, fun x => ?_⟩
    have hx := h6 x
    dsimp only at hx
    have hw : word x = wordFun x := by
      dsimp only [word, wordFun]
      exact word_dec_eq (fun a b => Classical.propDecidable (a = b)) (fun a b => instDecidableEqFin 3 a b) x
    have hupd : ∀ i a,
        @Function.update (Fin k) (fun _ => Fin 3) (fun a b => Classical.propDecidable (a = b)) x i a =
        @Function.update (Fin k) (fun _ => Fin 3) (instDecidableEqFin k) x i a :=
      fun i a => update_dec_eq _ _ x i a
    dsimp only [ext]
    rw [hw]
    simp_rw [hupd]
    exact hx
  · push Not at hbad
    obtain ⟨C, tap, h1, h2, h3, h4, h5, h6⟩ := solve_pcx_good k n G hdeg3' S rfl hbad
    rw [← hs_eq] at h3
    refine ⟨C, tap, h1, h2, h3, h4, h5, fun x => ?_⟩
    have hx := h6 x
    dsimp only at hx
    have hw : word x = wordFun x := by
      dsimp only [word, wordFun]
      exact word_dec_eq (fun a b => Classical.propDecidable (a = b)) (fun a b => instDecidableEqFin 3 a b) x
    have hupd : ∀ i a,
        @Function.update (Fin k) (fun _ => Fin 3) (fun a b => Classical.propDecidable (a = b)) x i a =
        @Function.update (Fin k) (fun _ => Fin 3) (instDecidableEqFin k) x i a :=
      fun i a => update_dec_eq _ _ x i a
    dsimp only [ext]
    rw [hw]
    simp_rw [hupd]
    exact hx

end PEqualNP.Outside.L_pcx_493_aux

theorem PEqualNP.Outside.L_pcx_493 :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ K : Nat, ∀ (k n : Nat) (G : SimpleGraph (Fin k ⊕ Fin n)),
      (∀ v : Fin n, (Finset.univ.filter (fun w => G.Adj (Sum.inr v) w)).card ≤ 3) →
      let cross := Finset.univ.sum (fun i : Fin k =>
        (Finset.univ.filter (fun v : Fin n => G.Adj (Sum.inl i) (Sum.inr v))).card)
      let edges := (Finset.univ.filter (fun p : Fin k × Fin k =>
        p.1 < p.2 ∧ G.Adj (Sum.inl p.1) (Sum.inl p.2))).card
      let s := cross + edges + 2
      let ext := fun x : Fin k → Fin 3 =>
        ∃ c : (Fin k ⊕ Fin n) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
          ∀ v w, G.Adj v w → c v ≠ c w
      let word := fun x : Fin k → Fin 3 =>
        (List.ofFn (fun i : Fin k => List.ofFn (fun a : Fin 3 => decide (x i = a)))).flatten
      ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Fin 3 → Nat),
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*k) C ∧
        C.size ≤ K * s * (1 + Nat.log2 s) ∧ C.output < 3*k + C.size ∧
        (∀ i a, tap i a < 3*k + C.size) ∧
        ∀ x, let ws := C.wires (word x)
             (ws.getD C.output false = true ↔ ext x) ∧
             ∀ i a, ws.getD (tap i a) false = true ↔ ext (Function.update x i a)) :=
  PEqualNP.Outside.L_pcx_493_aux.main_pcx_aux
