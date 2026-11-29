import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace PEqualNP.Outside.L_pcx_500

open Finset

private lemma descend {V : Type} (G : SimpleGraph V) {v r : V} (hr : G.Reachable v r) (hne : v ≠ r) :
    ∃ w, G.Adj v w ∧ G.dist w r < G.dist v r := by
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  cases p with
  | nil => exact False.elim (hne rfl)
  | @cons _ w _ h q => refine ⟨w,h,?_⟩; rw [← hp]; exact Nat.lt_succ_of_le (G.dist_le q)

private lemma fill {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (r : V) (d : V → Nat) (deg := fun v => (univ.filter (G.Adj v)).card)
    (hdeg : ∀ v ∈ C, deg v ≤ 3) (hd : ∀ v, deg v = (univ.filter (G.Adj v)).card)
    (hr : deg r ≤ 1) (pred : ∀ v ∈ C, v ≠ r → ∃ w ∈ C, G.Adj v w ∧ d w < d v)
    (pin : V → Prop) (hpin : ∀ v ∈ C, pin v → v ≠ r ∧ deg v ≤ 1) (seed old : V → Fin 3)
    (hold : ∀ v ∉ C, ∀ w ∉ C, G.Adj v w → old v ≠ old w) :
    ∃ c : V → Fin 3, (∀ v ∉ C, c v = old v) ∧ (∀ v ∈ C, pin v → c v = seed v) ∧
      ∀ v w, G.Adj v w → c v ≠ c w := by
  classical
  have sub (S : Finset V) (hS : S ⊆ C) : ∃ c : V → Fin 3, (∀ v ∉ C, c v = old v) ∧
      (∀ v ∈ S, pin v → c v = seed v) ∧
      ∀ v, v ∈ S ∨ v ∉ C → ∀ w, w ∈ S ∨ w ∉ C → G.Adj v w → c v ≠ c w := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hn
      · exact ⟨old,by simp,by simp,by simpa using hold⟩
      obtain ⟨v,hv,hmin⟩ := S.exists_min_image d hn
      obtain ⟨c,hco,hcp,hca⟩ := ih (S.erase v) (erase_ssubset hv) ((erase_subset _ _).trans hS)
      let N := univ.filter (G.Adj v)
      let used := N.filter (fun w => w ∈ S.erase v ∨ w ∉ C)
      have le : used.card ≤ deg v := by rw [hd]; exact card_filter_le ..
      have lt (hne : v ≠ r) : used.card < deg v := by
        obtain ⟨w,hw,hadj,hwlt⟩ := pred v (hS hv) hne
        have hwN : w ∈ N := by simpa [N] using hadj
        have hwU : w ∉ used := by simp [used,hw, show w ∉ S from fun hh => (hmin w hh).not_gt hwlt]
        rw [hd]; exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,fun h => hwU (h ▸ hwN)⟩)
      have sz : (used.image c).card < 3 := by
        have := card_image_le (s := used) (f := c); by_cases e : v = r
        · have := e ▸ le; omega
        · have := lt e; have := hdeg v (hS hv); omega
      have chooseCol : ∃ col : Fin 3, col ∉ used.image c ∧ (pin v → col = seed v) := by
        by_cases p : pin v
        · have hp := hpin v (hS hv) p; have := lt hp.1; have h0 : used.card = 0 := by omega
          exact ⟨seed v,by simp [card_eq_zero.mp h0],by simp⟩
        · have hn : used.image c ≠ univ := by intro h; simp [h] at sz
          obtain ⟨col,hc⟩ : ∃ col, col ∉ used.image c := by by_contra! h; exact hn (eq_univ_of_forall h)
          exact ⟨col,hc,by simp [p]⟩
      obtain ⟨col,hcol,hpc⟩ := chooseCol
      let c' := Function.update c v col
      have avoid (w) (hw : w ∈ S ∨ w ∉ C) (ha : G.Adj v w) : col ≠ c' w := by
        have ne := ha.ne.symm
        have mem : w ∈ used := by simp [used,N,ha,ne,hw]
        rw [show c' w = c w from Function.update_of_ne ne ..]; exact fun e => hcol (e ▸ mem_image_of_mem c mem)
      refine ⟨c',fun w hw => ?_,fun w hw pw => ?_,fun u hu w hw h => ?_⟩
      · have ne : w ≠ v := by rintro rfl; exact hw (hS hv)
        simpa [c',ne] using hco w hw
      · by_cases eq : w = v
        · subst w; simpa [c'] using hpc pw
        · simpa [c',eq] using hcp w (mem_erase.mpr ⟨eq,hw⟩) pw
      · by_cases e : u = v
        · subst u; simpa [c'] using avoid w hw h
        by_cases e' : w = v
        · subst w; simpa [c'] using (avoid u hu h.symm).symm
        simpa [c',e,e'] using hca u (hu.imp (fun h => mem_erase.mpr ⟨e,h⟩) id) w (hw.imp (fun h => mem_erase.mpr ⟨e',h⟩) id) h
  obtain ⟨c,h1,h2,h3⟩ := sub C Subset.rfl
  exact ⟨c,h1,h2,fun v w => h3 v (em _) w (em _)⟩

private lemma cross_bound {V A : Type} [Fintype V] [DecidableEq V] [DecidableEq A]
    (G : SimpleGraph V) (con : G.Connected) (tag : V → A) (E : Finset (V × V))
    (cross : ∀ u v, G.Adj u v → tag u ≠ tag v → (u,v) ∈ E ∨ (v,u) ∈ E) :
    (univ.image tag).card ≤ 1 + E.card := by
  classical
  obtain ⟨r⟩ := con.nonempty
  let keys := (univ.image tag).erase (tag r)
  have get (t) (ht : t ∈ keys) : ∃ e ∈ E, ∃ u v, tag u = t ∧ G.dist v r < G.dist u r ∧ (e = (u,v) ∨ e = (v,u)) := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp ht
    obtain ⟨x,_,hx⟩ := mem_image.mp hmem
    let F := univ.filter (fun v => tag v = t)
    obtain ⟨u,hu,hmin⟩ := F.exists_min_image (fun u => G.dist u r) ⟨x,by simp [F,hx]⟩
    have he := (mem_filter.mp hu).2
    obtain ⟨v,hv,hl⟩ := descend G (con u r) (by rintro rfl; exact hne he.symm)
    have ne : tag u ≠ tag v := by intro eq; exact (hmin v (by simp [F,← eq,he])).not_gt hl
    rcases cross u v hv ne with h|h
    · exact ⟨_,h,u,v,he,hl,Or.inl rfl⟩
    · exact ⟨_,h,u,v,he,hl,Or.inr rfl⟩
  choose pick hp using fun t : keys => get t.val t.property
  have inj : Function.Injective pick := by
    intro t s eq
    obtain ⟨u,v,hu,hl,h1⟩ := (hp t).2
    obtain ⟨u',v',hu',hl',h2⟩ := (hp s).2
    apply Subtype.ext; rw [← hu,← hu']; rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rw [h1,h2] at eq <;> cases eq <;> first | rfl | omega
  have bound := card_le_card_of_injOn (s := (univ : Finset keys)) (t := E) pick (fun t _ => (hp t).1) inj.injOn
  simp only [card_univ,Fintype.card_coe] at bound; have he := card_erase_add_one (mem_image_of_mem tag (mem_univ r)); dsimp [keys] at bound; omega

private lemma price {n k : Nat} {A : Type} [DecidableEq A] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (con : G.Connected) (port : Fin k → Fin n) (tag : Fin n → A) (D F : Finset (Fin n))
    (df : Disjoint D F) (pp : ∀ i, port i ∉ D ∪ F)
    (iso : ∀ v ∈ D ∪ F, ∀ w, tag w = tag v → w = v)
    (outside : ∀ u ∉ D, ∀ v ∉ D, G.Adj u v → tag u = tag v)
    (pos : ∀ v ∈ D, 0 < (univ.filter (G.Adj v)).card) :
    (univ.image (tag ∘ port)).card + F.card + D.sum (fun v => (D.filter (fun w => v < w ∧ G.Adj v w)).card) ≤
      1 + D.sum (fun v => (univ.filter (G.Adj v)).card - 1) := by
  classical
  let N := fun v => univ.filter (G.Adj v)
  let I := fun v => D.filter (fun w => v < w ∧ G.Adj v w)
  let E := D.biUnion (fun v => ((N v) \ (I v)).image (Prod.mk v))
  have cm (u v) (hu : u ∈ D) (ha : G.Adj u v) (hs : ¬ (v ∈ D ∧ u < v)) : (u,v) ∈ E := by
    apply mem_biUnion.mpr; refine ⟨u,hu,mem_image.mpr ⟨v,?_,rfl⟩⟩; simpa [N,I,ha] using hs
  have cross := cross_bound G con tag E (by
    intro u v ha ht; by_cases hu : u ∈ D <;> by_cases hv : v ∈ D
    · by_cases h : u < v
      · exact Or.inr (cm v u hv ha.symm (by omega))
      · exact Or.inl (cm u v hu ha (by tauto))
    · exact Or.inl (cm u v hu ha (by tauto))
    · exact Or.inr (cm v u hv ha.symm (by tauto))
    · exact False.elim (ht (outside u hu v hv ha)))
  have count := (card_biUnion_le : E.card ≤ _).trans (sum_le_sum (s := D) fun v _ => (card_image_le (s := N v \ I v) (f := Prod.mk v)))
  have eq : (∑ v ∈ D, (N v \ I v).card) + D.sum (fun v => (I v).card) = D.sum (fun v => (N v).card) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro v _; apply card_sdiff_add_card_eq_card
    exact fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.2⟩
  have eq' : D.sum (fun v => (N v).card - 1) + D.card = D.sum (fun v => (N v).card) := by
    rw [show D.card = ∑ _v ∈ D, 1 by simp,← sum_add_distrib]; apply sum_congr rfl; intro v hv; exact Nat.sub_add_cancel (pos v hv)
  let T := univ.image (tag ∘ port)
  have inj := card_image_of_injOn (s := D ∪ F) (f := tag) (fun u _ v hv h => iso v hv u h)
  have dis : Disjoint T ((D ∪ F).image tag) := by
    apply disjoint_left.mpr; intro t ht h'; obtain ⟨i,_,rfl⟩ := mem_image.mp ht; obtain ⟨v,hv,he⟩ := mem_image.mp h'
    exact pp i ((iso v hv (port i) he.symm).symm ▸ hv)
  have sub : T ∪ (D ∪ F).image tag ⊆ univ.image tag := by
    intro z hz; rcases mem_union.mp hz with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact mem_image_of_mem _ (mem_univ (port i))
    · exact image_subset_image (subset_univ _) h
  have card := card_le_card sub; rw [card_union_of_disjoint dis,inj,card_union_of_disjoint df] at card
  change E.card ≤ ∑ v ∈ D, (N v \ I v).card at count
  change T.card + F.card + D.sum (fun v => (I v).card) ≤ 1 + D.sum (fun v => (N v).card - 1); omega

private lemma profile {n k q : Nat} {A : Type} [DecidableEq A] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Finset (Fin n)) (port : Fin k ↪ Fin n) (ref : Fin k → Fin 3) (fixed : Fin n → Option (Fin 3))
    (deg : Fin n → Nat) (hd : ∀ v, deg v = (univ.filter (G.Adj v)).card)
    (small : ∀ v ∉ D, deg v ≤ 3) (hp : ∀ i, deg (port i) = 1 ∧ fixed (port i) = none)
    (hfix : ∀ v col, fixed v = some col → deg v = 1)
    (tag : Fin n → A) (group : Fin k → Fin q) (grp : ∀ i j, group i = group j ↔ tag (port i) = tag (port j))
    (outside : ∀ u ∉ D, ∀ v ∉ D, G.Adj u v → tag u = tag v)
    (low : ∀ v i, tag v = tag (port i) → v ∉ D)
    (desc : ∀ i, ∃ d : Fin n → Nat, ∀ v, tag v = tag (port i) → v ≠ port i →
      ∃ w, tag w = tag (port i) ∧ G.Adj v w ∧ d w < d v)
    (bd : D → Fin 3) : ∃ need : Option (Finset (Fin q)), ∀ x : Fin k → Bool,
    (∃ c : Fin n → Fin 3, (∀ v w, G.Adj v w → c v ≠ c w) ∧ (∀ v col, fixed v = some col → c v = col) ∧
      (∀ v : D, c v.val = bd v) ∧ ∀ i, x i = false → c (port i) = ref i) ↔
    ∃ B, need = some B ∧ ∀ b ∈ B, ∃ i, group i = b ∧ x i = true := by
  classical
  let ok := fun c : Fin n → Fin 3 => (∀ v w, G.Adj v w → c v ≠ c w) ∧ (∀ v col, fixed v = some col → c v = col) ∧ ∀ v : D, c v.val = bd v
  by_cases base : ∃ c, ok c
  swap
  · refine ⟨none, fun x => ⟨?_,by simp⟩⟩; rintro ⟨c,h1,h2,h3,_⟩; exact False.elim (base ⟨c,h1,h2,h3⟩)
  obtain ⟨old,ho,hf,hb⟩ := base
  let good := fun b : Fin q => ∃ c, ok c ∧ ∀ i, group i = b → c (port i) = ref i
  let B := univ.filter (fun b => ¬ good b)
  refine ⟨some B, fun x => ⟨?_,?_⟩⟩
  · rintro ⟨c,h1,h2,h3,h4⟩; refine ⟨B,rfl,fun b hb => ?_⟩
    by_contra! h; exact (mem_filter.mp hb).2 ⟨c,⟨h1,h2,h3⟩,fun i hi => h4 i (by simpa using h i hi)⟩
  · rintro ⟨B',eqB,hB⟩
    have eB := Option.some.inj eqB
    subst B'
    have localSol (i : Fin k) : ∃ c, ok c ∧ ∀ j, group j = group i → x j = false → c (port j) = ref j := by
      by_cases goodI : good (group i)
      · obtain ⟨c,hc,h⟩ := goodI; exact ⟨c,hc,fun j hj _ => h j hj⟩
      obtain ⟨r,hri,hx⟩ := hB (group i) (by simp [B,goodI])
      let C := univ.filter (fun v => tag v = tag (port r))
      let pin := fun v => (fixed v).isSome ∨ ∃ j, port j = v ∧ x j = false
      let seed := fun v => if h : ∃ j, port j = v then ref h.choose else old v
      have seedport (j) : seed (port j) = ref j := by
        have hh : ∃ l, port l = port j := ⟨j,rfl⟩; simp [seed,hh,port.injective hh.choose_spec]
      obtain ⟨d,hdec⟩ := desc r
      obtain ⟨c,co,cp,ca⟩ := fill G C (port r) d deg (fun v hv => small v (low v r (mem_filter.mp hv).2)) hd (hp r).1.le
        (fun v hv ne => by obtain ⟨w,hw,ha,hl⟩ := hdec v (mem_filter.mp hv).2 ne; exact ⟨w,by simp [C,hw],ha,hl⟩)
        pin (by
          intro v _ h; rcases h with f|⟨j,rfl,hj⟩
          · cases eq : fixed v with
            | none => simp [eq] at f
            | some a => exact ⟨fun e => by subst v; simp [(hp r).2] at eq,(hfix v a eq).le⟩
          · exact ⟨fun eq => by have := port.injective eq; subst j; simp [hx] at hj,(hp j).1.le⟩)
        seed old (fun v _ w _ => ho v w)
      refine ⟨c,⟨ca,fun v col eq => ?_,fun v => ?_⟩,fun j hj hfalse => ?_⟩
      · by_cases hv : v ∈ C
        · have nop : ¬∃ j, port j = v := by rintro ⟨j,rfl⟩; simp [(hp j).2] at eq
          exact (cp v hv (Or.inl (by simp [eq]))).trans (by simpa [seed,nop] using hf v col eq)
        · exact (co v hv).trans (hf v col eq)
      · exact (co v.val (fun h => low _ r (mem_filter.mp h).2 v.property)).trans (hb v)
      · have hv : port j ∈ C := by simp [C,(grp j r).mp (hj.trans hri.symm)]
        exact (cp _ hv (Or.inr ⟨j,rfl,hfalse⟩)).trans (seedport j)
    choose sol hok hkeep using localSol
    let rep := fun v : Fin n => ∃ i, tag v = tag (port i)
    let c := fun v => if h : rep v then sol h.choose v else old v
    have onD (v : D) : c v = bd v := by
      have hn : ¬rep v := fun ⟨i,hi⟩ => low _ i hi v.property
      simpa [c,hn] using hb v
    refine ⟨c,fun v w adj => ?_,fun v col eq => ?_,onD,fun i hfalse => ?_⟩
    · by_cases vd : v ∈ D
      · have hcv := onD ⟨v,vd⟩; by_cases h : rep w
        · have eq := (hok h.choose).2.2 ⟨v,vd⟩; simpa [c,h,← hcv] using ((eq ▸ (hok h.choose).1 v w adj) : bd ⟨v,vd⟩ ≠ sol h.choose w)
        · rw [hcv,← hb ⟨v,vd⟩]; simpa [c,h] using ho v w adj
      by_cases wd : w ∈ D
      · have hcw := onD ⟨w,wd⟩; by_cases h : rep v
        · have eq := (hok h.choose).2.2 ⟨w,wd⟩; rw [hcw,← eq]; simpa [c,h] using (hok h.choose).1 v w adj
        · rw [hcw,← hb ⟨w,wd⟩]; simpa [c,h] using ho v w adj
      have same := outside v vd w wd adj
      by_cases hv : rep v
      · have hw : rep w := ⟨hv.choose,same.symm.trans hv.choose_spec⟩
        have unique (s t : A) (hs : ∃ i, s = tag (port i)) (ht : ∃ i, t = tag (port i)) (e : s = t) : hs.choose = ht.choose := by subst t; rfl
        have eq := unique _ _ hv hw same
        simpa [c,hv,hw,eq] using (hok hw.choose).1 v w adj
      · have hw : ¬rep w := by intro hw; exact hv ⟨hw.choose,same.trans hw.choose_spec⟩
        simpa [c,hv,hw] using ho v w adj
    · by_cases h : rep v
      · simpa [c,h] using (hok h.choose).2.1 v col eq
      · simpa [c,h] using hf v col eq
    · have h : rep (port i) := ⟨i,rfl⟩
      simpa [c,h] using hkeep h.choose i ((grp ..).2 h.choose_spec) hfalse

open Classical in
private theorem main : (
∀ (n k : Nat) (G : SimpleGraph (Fin n)) (port : Fin k ↪ Fin n)
  (refColor : Fin k → Fin 3) (fixed : Fin n → Option (Fin 3)),
  let vertices : Finset (Fin n) := Finset.univ
  let deg := fun v => (vertices.filter (fun w => G.Adj v w)).card
  let D := vertices.filter (fun v => 4 ≤ deg v)
  let edgesInside := D.sum (fun v => (D.filter (fun w => v < w ∧ G.Adj v w)).card)
  let fixedTouch := (vertices.filter
    (fun w => (fixed w).isSome = true ∧ ∃ v ∈ D, G.Adj w v)).card
  G.Connected →
  (∀ i, deg (port i) = 1 ∧ fixed (port i) = none) →
  (∀ v a, fixed v = some a → deg v = 1) →
  ∃ (q : Nat) (group : Fin k → Fin q), Function.Surjective group ∧
    (∀ i j, group i = group j ↔
      ∃ (hi : port i ∉ D) (hj : port j ∉ D),
        (G.induce {v : Fin n | v ∉ D}).Reachable ⟨port i, hi⟩ ⟨port j, hj⟩) ∧
    q + fixedTouch + edgesInside ≤ 1 + D.sum (fun v => deg v - 1) ∧
    ∀ boundary : (v : ↥D) → Fin 3, ∃ need : Option (Finset (Fin q)),
      ∀ x : Fin k → Bool,
        (∃ c : Fin n → Fin 3, (∀ v w, G.Adj v w → c v ≠ c w) ∧
          (∀ v a, fixed v = some a → c v = a) ∧
          (∀ v : ↥D, c v.val = boundary v) ∧
          ∀ i, x i = false → c (port i) = refColor i) ↔
        ∃ B, need = some B ∧ ∀ b ∈ B, ∃ i, group i = b ∧ x i = true) := by
  classical
  intro n k G port ref fixed vertices deg D inside touch con hp hf
  let H := G.induce {v : Fin n | v ∉ D}
  let tag (v : Fin n) : Fin n ⊕ H.ConnectedComponent := if hv : v ∈ D then Sum.inl v else Sum.inr (H.connectedComponentMk ⟨v,hv⟩)
  have portlow (i) : port i ∉ D := by
    intro hi; have h := (Finset.mem_filter.mp hi).2; change 4 ≤ deg (port i) at h; rw [(hp i).1] at h; omega
  have low (v i) (h : tag v = tag (port i)) : v ∉ D := by intro hv; simp [tag,hv,portlow] at h
  have outside (v) (hv : v ∉ D) (w) (hw : w ∉ D) (ha : G.Adj v w) : tag v = tag w := by
    simp only [tag,dif_neg hv,dif_neg hw,Sum.inr.injEq,SimpleGraph.ConnectedComponent.eq]
    exact (show H.Adj ⟨v,hv⟩ ⟨w,hw⟩ from ha).reachable
  let T := Finset.univ.image (tag ∘ port)
  let rep (i : Fin k) : T := ⟨tag (port i),Finset.mem_image_of_mem (tag ∘ port) (Finset.mem_univ _)⟩
  let e := Finset.equivFinOfCardEq (rfl : T.card = T.card)
  let group := fun i => e (rep i)
  have grp (i j) : group i = group j ↔ tag (port i) = tag (port j) := by change e _ = e _ ↔ _; rw [e.injective.eq_iff]; exact Subtype.ext_iff
  refine ⟨T.card,group,?_,?_,?_,?_⟩
  · intro j; obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (e.symm j).property
    exact ⟨i, (e.apply_eq_iff_eq_symm_apply.mpr (Subtype.ext hi))⟩
  · intro i j; rw [grp]; simp [tag,portlow,SimpleGraph.ConnectedComponent.eq,H]
  · let F := vertices.filter (fun w => (fixed w).isSome = true ∧ ∃ v ∈ D, G.Adj w v)
    have fdeg (v) (hv : v ∈ F) : deg v = 1 := by
      have := (Finset.mem_filter.mp hv).2.1; cases eq : fixed v with
      | none => simp [eq] at this
      | some a => exact hf v a eq
    have dis : Disjoint D F := by
      apply Finset.disjoint_left.mpr; intro v hv hw; have h := (Finset.mem_filter.mp hv).2
      change 4 ≤ deg v at h; rw [fdeg v hw] at h; omega
    refine price G con port tag D F dis ?_ ?_ outside ?_
    · intro i hi; rcases Finset.mem_union.mp hi with hd|hF
      · exact portlow i hd
      · have := (Finset.mem_filter.mp hF).2.1; simp [(hp i).2] at this
    · intro v hv w ht; by_cases vd : v ∈ D
      · by_cases wd : w ∈ D <;> simpa [tag,wd,vd] using ht
      have vf := (Finset.mem_union.mp hv).resolve_left vd
      obtain ⟨z,hz,hvz⟩ := (Finset.mem_filter.mp vf).2.2
      by_cases wd : w ∈ D
      · simp [tag,vd,wd] at ht
      have reach : H.Reachable ⟨v,vd⟩ ⟨w,wd⟩ := by simpa [tag,vd,wd,SimpleGraph.ConnectedComponent.eq] using ht.symm
      obtain ⟨walk⟩ := reach
      suffices eq : (⟨v,vd⟩ : {v : Fin n // v ∉ D}) = ⟨w,wd⟩ by exact (congrArg Subtype.val eq).symm
      have isolated : ∀ t, ¬ H.Adj ⟨v,vd⟩ t := by
        intro t ht; have one : (vertices.filter (G.Adj v)).card ≤ 1 := (fdeg v vf).le
        have eq := Finset.card_le_one.mp one z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvz⟩) t.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)
        exact t.property (eq ▸ hz)
      exact (show ∀ {u t}, H.Walk u t → (∀ z, ¬ H.Adj u z) → u = t by
        intro u t p h; cases p with | nil => rfl | cons ha _ => exact False.elim (h _ ha)) walk isolated
    · intro v hv; have h : 4 ≤ deg v := (Finset.mem_filter.mp hv).2; change 0 < deg v; omega
  · refine profile G D port ref fixed deg (fun _ => rfl) ?_ hp hf tag group grp outside low ?_
    · intro v hv; by_contra! h; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · intro i
      let r : {v : Fin n // v ∉ D} := ⟨port i,portlow i⟩
      let d (v : Fin n) := if hv : v ∈ D then 0 else H.dist ⟨v,hv⟩ r
      refine ⟨d,fun v eq ne => ?_⟩
      have hv := low _ _ eq; have reach : H.Reachable ⟨v,hv⟩ r := by simpa [tag,hv,portlow,r,SimpleGraph.ConnectedComponent.eq] using eq
      obtain ⟨w,ha,hl⟩ := PEqualNP.Outside.L_pcx_500.descend H reach (fun e => ne (congrArg Subtype.val e))
      refine ⟨w.val,(outside v hv w w.property ha).symm.trans eq,ha,?_⟩
      have hw : w.val ∉ D := w.property
      simpa [d,hv,hw] using hl

end PEqualNP.Outside.L_pcx_500

theorem PEqualNP.Outside.L_pcx_500 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k : Nat) (G : SimpleGraph (Fin n)) (port : Fin k ↪ Fin n)
  (refColor : Fin k → Fin 3) (fixed : Fin n → Option (Fin 3)),
  let vertices : Finset (Fin n) := Finset.univ
  let deg := fun v => (vertices.filter (fun w => G.Adj v w)).card
  let D := vertices.filter (fun v => 4 ≤ deg v)
  let edgesInside := D.sum (fun v => (D.filter (fun w => v < w ∧ G.Adj v w)).card)
  let fixedTouch := (vertices.filter
    (fun w => (fixed w).isSome = true ∧ ∃ v ∈ D, G.Adj w v)).card
  G.Connected →
  (∀ i, deg (port i) = 1 ∧ fixed (port i) = none) →
  (∀ v a, fixed v = some a → deg v = 1) →
  ∃ (q : Nat) (group : Fin k → Fin q), Function.Surjective group ∧
    (∀ i j, group i = group j ↔
      ∃ (hi : port i ∉ D) (hj : port j ∉ D),
        (G.induce {v : Fin n | v ∉ D}).Reachable ⟨port i, hi⟩ ⟨port j, hj⟩) ∧
    q + fixedTouch + edgesInside ≤ 1 + D.sum (fun v => deg v - 1) ∧
    ∀ boundary : (v : ↥D) → Fin 3, ∃ need : Option (Finset (Fin q)),
      ∀ x : Fin k → Bool,
        (∃ c : Fin n → Fin 3, (∀ v w, G.Adj v w → c v ≠ c w) ∧
          (∀ v a, fixed v = some a → c v = a) ∧
          (∀ v : ↥D, c v.val = boundary v) ∧
          ∀ i, x i = false → c (port i) = refColor i) ↔
        ∃ B, need = some B ∧ ∀ b ∈ B, ∃ i, group i = b ∧ x i = true) := by
  classical
  intro n k G port ref fixed vertices deg D inside touch
  have hD : D = Finset.univ.filter (fun v => 4 ≤ (Finset.univ.filter (G.Adj v)).card) := by ext v; simp [D,deg,vertices]
  dsimp only [touch,inside]
  rw [hD]
  convert PEqualNP.Outside.L_pcx_500.main n k G port ref fixed using 0 <;> congr!
