import Mathlib

namespace PEqualNP.Outside.L_lib_3223


open scoped BigOperators

private noncomputable def properScore {V : Type} [Fintype V] [DecidableEq V]
    (f : (V → Fin 2) → ℤ) (G : SimpleGraph V) : ℤ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun x => ∀ u v, G.Adj u v → x u ≠ x v)).sum f

private def boundedTest {V : Type} (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ parts : List (List V), parts.flatten.Nodup ∧
    (∀ u : V, u ∈ parts.flatten) ∧ (∀ p ∈ parts, p.length ≤ k) ∧
    ∀ u v, G.Adj u v ↔ ∃ p ∈ parts,
      (u,v) ∈ p.zip p.tail ∨ (v,u) ∈ p.zip p.tail

private def pathEdges {V : Type} : List V → List (V × V)
  | a :: b :: bs => (a,b) :: pathEdges (b :: bs)
  | _ => []

private lemma pathEdges_eq_zip {V : Type} (p : List V) : pathEdges p = p.zip p.tail := by
  induction p with
  | nil => rfl
  | cons a p ih => cases p <;> simp_all [pathEdges]

private lemma chain_iff_edges {V : Type} (R : V → V → Prop) (p : List V) :
    p.IsChain R ↔ ∀ e ∈ pathEdges p, R e.1 e.2 := by
  induction p with
  | nil => simp [pathEdges]
  | cons a p ih =>
    cases p with
    | nil => simp [pathEdges]
    | cons b bs => simp [pathEdges, List.isChain_cons_cons, ih]

private lemma edgeEnds {V : Type} {p : List V} {u v : V} (h : (u,v) ∈ pathEdges p) :
    u ∈ p ∧ v ∈ p := by
  induction p with
  | nil => simp [pathEdges] at h
  | cons a p ih =>
    cases p with
    | nil => simp [pathEdges] at h
    | cons b bs =>
      rcases List.mem_cons.mp h with h | h
      · cases h; simp
      · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

private lemma edgeNe {V : Type} {p : List V} {u v : V} (hn : p.Nodup)
    (h : (u,v) ∈ pathEdges p) : u ≠ v := by
  induction p with
  | nil => simp [pathEdges] at h
  | cons a p ih =>
    cases p with
    | nil => simp [pathEdges] at h
    | cons b bs =>
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact fun e => (List.nodup_cons.mp hn).1 (e ▸ List.mem_cons_self)
      · exact ih (List.nodup_cons.mp hn).2 h

private def testGraph {V : Type} (parts : List (List V)) (hn : parts.flatten.Nodup) :
    SimpleGraph V where
  Adj u v := ∃ p ∈ parts, (u,v) ∈ pathEdges p ∨ (v,u) ∈ pathEdges p
  symm := ⟨by rintro u v ⟨p,hp,he⟩; exact ⟨p,hp,he.symm⟩⟩
  loopless := ⟨by
    rintro u ⟨p,hp,he⟩
    exact edgeNe ((List.nodup_flatten.mp hn).1 p hp) (he.elim id id) rfl⟩

private lemma proper_testGraph_iff {V : Type} (parts : List (List V))
    (hn : parts.flatten.Nodup) (x : V → Fin 2) :
    (∀ u v, (testGraph parts hn).Adj u v → x u ≠ x v) ↔
      ∀ p ∈ parts, p.IsChain (fun u v => x u ≠ x v) := by
  simp only [chain_iff_edges]
  constructor
  · intro h p hp e he
    exact h _ _ ⟨p,hp,Or.inl he⟩
  · intro h u v hadj
    rcases hadj with ⟨p,hp,he | he⟩
    · exact h p hp (u,v) he
    · exact Ne.symm (h p hp (v,u) he)

private def splitRuns {V : Type} (r : V → V → Bool) (a : V) :
    List V → List V × List (List V)
  | [] => ([], [])
  | b :: bs =>
    let q := splitRuns r b bs
    if r a b then (b :: q.1, q.2) else ([], (b :: q.1) :: q.2)

private def splitParts {V : Type} (r : V → V → Bool) : List V → List (List V)
  | [] => []
  | a :: as => (a :: (splitRuns r a as).1) :: (splitRuns r a as).2

private lemma splitRuns_flat {V : Type} (r : V → V → Bool) (a : V) (p : List V) :
    (splitRuns r a p).1 ++ (splitRuns r a p).2.flatten = p := by
  induction p generalizing a with
  | nil => rfl
  | cons b bs ih => by_cases h : r a b <;> simp [splitRuns, h, ih]

private lemma splitParts_flat {V : Type} (r : V → V → Bool) (p : List V) :
    (splitParts r p).flatten = p := by
  cases p with
  | nil => rfl
  | cons a as => simp [splitParts, splitRuns_flat]

private lemma splitParts_chain {V : Type} (r : V → V → Bool) (R : V → V → Prop) (p : List V) :
    (∀ q ∈ splitParts r p, q.IsChain R) ↔
      p.IsChain (fun a b => r a b = true → R a b) := by
  induction p with
  | nil => simp [splitParts]
  | cons a p ih =>
    cases p with
    | nil => simp [splitParts, splitRuns]
    | cons b bs =>
      simp only [splitParts, List.forall_mem_cons] at ih
      rw [List.isChain_cons_cons, ← ih]
      by_cases h : r a b <;> simp [splitParts, splitRuns, h, List.isChain_cons_cons, and_assoc]

private lemma splitFlat_flat {V : Type} (r : V → V → Bool) (parts : List (List V)) :
    (parts.flatMap (splitParts r)).flatten = parts.flatten := by
  induction parts with
  | nil => rfl
  | cons p ps ih => simp [splitParts_flat, ih]

private lemma length_flatten_ge {V : Type} {l : List V} {ls : List (List V)} (h : l ∈ ls) :
    l.length ≤ ls.flatten.length := by
  induction ls with
  | nil => simp at h
  | cons q qs ih =>
    simp only [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

open Classical in

private lemma bounded_unsigned {V : Type} [Fintype V] [DecidableEq V] {D : ℤ} {k : ℕ}
    {f : (V → Fin 2) → ℤ} (hf : ∀ G, boundedTest k G → D ∣ properScore f G)
    (parts : List (List V)) (hn : parts.flatten.Nodup)
    (hc : ∀ v : V, v ∈ parts.flatten) (hk : ∀ p ∈ parts, p.length ≤ k)
    (r : V → V → Bool) :
    D ∣ ∑ x : V → Fin 2, if ∀ p ∈ parts,
      p.IsChain (fun u v => r u v = true → x u ≠ x v) then f x else 0 := by
  classical
  let qs := parts.flatMap (splitParts r)
  have heq : qs.flatten = parts.flatten := splitFlat_flat r parts
  have hnd : qs.flatten.Nodup := heq ▸ hn
  have ht : boundedTest k (testGraph qs hnd) := by
    refine ⟨qs, hnd, fun v => heq ▸ hc v, ?_, ?_⟩
    · intro q hq
      obtain ⟨p,hp,hqp⟩ := List.mem_flatMap.mp hq
      exact (length_flatten_ge hqp).trans (by simpa [splitParts_flat] using hk p hp)
    · intro u v
      change (∃ p ∈ qs, (u,v) ∈ pathEdges p ∨ (v,u) ∈ pathEdges p) ↔ _
      simp only [pathEdges_eq_zip]
  have h := hf _ ht
  unfold properScore at h
  rw [Finset.sum_filter] at h
  convert h using 1
  apply Finset.sum_congr (by ext x; simp)
  intro x _
  congr 1
  try apply propext
  rw [proper_testGraph_iff]
  simp only [qs, List.mem_flatMap]
  constructor
  · intro h q hq
    obtain ⟨p,hp,hm⟩ := hq
    exact (splitParts_chain r _ p).2 (h p hp) q hm
  · intro h p hp
    exact (splitParts_chain r _ p).1 (fun q hq => h q ⟨p,hp,hq⟩)

private def allEdges {V : Type} [DecidableEq V] (parts : List (List V)) : Finset (V × V) :=
  (parts.flatMap pathEdges).toFinset

private noncomputable def signedScore {V : Type} [Fintype V] [DecidableEq V]
    (f : (V → Fin 2) → ℤ) (pos neg : Finset (V × V)) : ℤ := by
  classical
  exact ∑ x : V → Fin 2, if (∀ e ∈ pos, x e.1 ≠ x e.2) ∧
    (∀ e ∈ neg, x e.1 = x e.2) then f x else 0

private lemma bounded_signed {V : Type} [Fintype V] [DecidableEq V] {D : ℤ} {k : ℕ}
    {f : (V → Fin 2) → ℤ} (hf : ∀ G, boundedTest k G → D ∣ properScore f G)
    (parts : List (List V)) (hn : parts.flatten.Nodup)
    (hc : ∀ v : V, v ∈ parts.flatten) (hk : ∀ p ∈ parts, p.length ≤ k)
    (pos neg : Finset (V × V)) (hneg : neg ⊆ allEdges parts) :
    D ∣ signedScore f (pos ∩ allEdges parts) neg := by
  classical
  induction neg using Finset.induction_on generalizing pos with
  | empty =>
    have h := bounded_unsigned hf parts hn hc hk (fun u v => decide ((u,v) ∈ pos))
    convert h using 1
    unfold signedScore
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    try apply propext
    simp only [Finset.notMem_empty, false_implies, implies_true, and_true,
      decide_eq_true_eq, chain_iff_edges, Finset.mem_inter, allEdges, List.mem_toFinset,
      List.mem_flatMap]
    grind
  | @insert e neg' he ih =>
    have he' : e ∈ allEdges parts := hneg (Finset.mem_insert_self _ _)
    have hn' : neg' ⊆ allEdges parts := fun x hx => hneg (Finset.mem_insert_of_mem hx)
    convert dvd_sub (ih pos hn') (ih (insert e pos) hn') using 1
    unfold signedScore
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Finset.forall_mem_insert]
    have hp : insert e pos ∩ allEdges parts = insert e (pos ∩ allEdges parts) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert]
      aesop
    simp only [hp, Finset.forall_mem_insert]
    by_cases h : x e.1 = x e.2 <;> simp [h, and_assoc, and_comm, and_left_comm]



open scoped BigOperators

private lemma chunks_bounded {V : Type} (q : ℕ) (hq : 0 < q) (m : ℕ) (l : List V)
    (hl : l.length ≤ m*q) :
    ∃ parts : List (List V), parts.flatten = l ∧ parts.length ≤ m ∧
      ∀ p ∈ parts, p ≠ [] ∧ p.length ≤ q := by
  induction m generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst l
    exact ⟨[], rfl, by simp, by simp⟩
  | succ m ih =>
    by_cases h : l = []
    · subst l
      exact ⟨[], rfl, by simp, by simp⟩
    have hh : (l.drop q).length ≤ m*q := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at hl
      omega
    obtain ⟨parts, hf, hm, hp⟩ := ih _ hh
    refine ⟨l.take q :: parts, ?_, by simpa using hm, ?_⟩
    · simp [hf, List.take_append_drop]
    · simp only [List.forall_mem_cons]
      refine ⟨⟨?_, by simp⟩, hp⟩
      cases l <;> cases q <;> simp_all

private lemma partition_blocks {V : Type} (k b : ℕ) (hk : 2 ≤ k) (l : List V) (hl : l ≠ [])
    (hbound : l.length ≤ 2*(k/2)*(b+1) + k%2) :
    ∃ (p : List V) (ps : List (List V)), (p::ps).flatten = l ∧ (p::ps).length ≤ 2*(b+1) ∧
      p ≠ [] ∧ p.length ≤ k/2 + k%2 ∧ ∀ q ∈ ps, q ≠ [] ∧ q.length ≤ k/2 := by
  let q := k/2
  let s := k%2
  let c := 2*b+1
  have hq : 0 < q := by omega
  have hl' : l.length ≤ c*q + (q+s) := by
    have he : 2*q*(b+1)+s = c*q+(q+s) := by dsimp [c]; ring
    exact he ▸ hbound
  have hh : (l.drop (q+s)).length ≤ c*q := by rw [List.length_drop]; omega
  obtain ⟨ps, hf, hm, hp⟩ := chunks_bounded q hq c _ hh
  refine ⟨l.take (q+s), ps, ?_, ?_, ?_, by simp [q,s], hp⟩
  · simp [hf, List.take_append_drop]
  · simp only [List.length_cons]; dsimp [c] at hm; omega
  · cases l with
    | nil => contradiction
    | cons a as =>
      have hpos : q+s ≠ 0 := by omega
      exact fun h => hpos (by simpa using congrArg List.length h)

private def blockTags {V : Type} (tag : Fin 2) : List (List V) → List (Fin 2 × List V)
  | [] => []
  | p::ps => (tag,p) :: blockTags (tag+1) ps

private lemma blockTags_project {V : Type} (tag : Fin 2) (ps : List (List V)) :
    (blockTags tag ps).map Prod.snd = ps := by
  induction ps generalizing tag with
  | nil => rfl
  | cons p ps ih => change p :: (blockTags (tag+1) ps).map Prod.snd = p :: ps; rw [ih]

private lemma blockTags_length {V : Type} (tag : Fin 2) (ps : List (List V)) :
    (blockTags tag ps).length = ps.length := by
  simpa using congrArg List.length (blockTags_project tag ps)

private lemma nodup_nonempty_parts {V : Type} (ps : List (List V))
    (h : ps.flatten.Nodup) (hne : ∀ p ∈ ps, p ≠ []) : ps.Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_flatten, List.pairwise_cons] at h
    rw [List.nodup_cons]
    refine ⟨?_, ih (List.nodup_flatten.mpr ⟨fun q hq => h.1 q (by simp [hq]), h.2.2⟩)
      (fun q hq => hne q (by simp [hq]))⟩
    intro hp
    have hp' := hne p (by simp)
    exact (List.disjoint_left.mp (h.2.1 _ hp)) (List.head_mem hp') (List.head_mem hp')

private lemma tags_nodup_of_parts {V : Type} (tag : Fin 2) (ps : List (List V))
    (h : ps.Nodup) : (blockTags tag ps).Nodup := by
  have h' : ((blockTags tag ps).map Prod.snd).Nodup := by rwa [blockTags_project]
  exact h'.of_map _

private lemma binary_offset (u v a b : Fin 2) :
    (u-a = v-b) ↔ ((u=v) ↔ (a=b)) := by decide +revert

private lemma binary_alternate (u v t : Fin 2) :
    (t+u ≠ (t+1)+v) ↔ u=v := by decide +revert

private lemma binary_flip (u v : Fin 2) : (u ≠ v) ↔ u = v+1 := by decide +revert

private lemma consistent_chain {V : Type} (z : V → Fin 2) (p : List V) (v : V)
    (hv : v ∈ p) (h : p.IsChain (fun x y => z x = z y)) :
    ∀ w ∈ p, z w = z v := by
  induction p generalizing v with
  | nil => simp at hv
  | cons a p ih =>
    cases p with
    | nil => intro w hw; simp_all
    | cons b bs =>
      obtain ⟨hab,ht⟩ := List.isChain_cons_cons.mp h
      have hh : ∀ w ∈ a :: b :: bs, z w = z b := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hab
        · exact ih b (by simp) ht w hw
      intro w hw
      exact (hh w hw).trans (hh v hv).symm

private lemma tags_chain {V : Type} (z : V → Fin 2) (root : V) (ps : List (List V))
    (tag : Fin 2) :
    (blockTags tag ps).IsChain (fun p q => p.1+z (p.2.headD root) ≠ q.1+z (q.2.headD root)) ↔
      ps.IsChain (fun p q => z (p.headD root) = z (q.headD root)) := by
  induction ps generalizing tag with
  | nil => simp [blockTags]
  | cons p ps ih =>
    cases ps with
    | nil => simp [blockTags]
    | cons q qs =>
      change (blockTags tag (p::q::qs)).IsChain _ ↔ _
      rw [show blockTags tag (p::q::qs) = (tag,p) :: (tag+1,q) :: blockTags ((tag+1)+1) qs from rfl]
      rw [List.isChain_cons_cons, List.isChain_cons_cons]
      exact and_congr (binary_alternate _ _ _) (ih (tag+1))

private lemma headD_in {V : Type} (p : List V) (root : V) (h : p ≠ []) : p.headD root ∈ p := by
  cases p <;> simp_all

private lemma chain_of_total {V : Type} (R : V → V → Prop) (h : ∀ u v, R u v) (p : List V) :
    p.IsChain R := by
  induction p with
  | nil => simp
  | cons a p ih => exact List.isChain_cons.mpr ⟨fun v _ => h a v, ih⟩

private lemma global_norm {V : Type} (z : V → Fin 2) (root : V) (ps : List (List V))
    (hne : ∀ p ∈ ps, p ≠ []) (hc : ∀ v : V, v ∈ ps.flatten) :
    ((∀ p ∈ ps, p.IsChain (fun a b => z a = z b)) ∧
        ps.IsChain (fun p q => z (p.headD root) = z (q.headD root))) ↔
      ∀ u v, z u = z v := by
  constructor
  · rintro ⟨hlocal, hheads⟩ u v
    obtain ⟨p,hp,hu⟩ := List.mem_flatten.mp (hc u)
    obtain ⟨q,hq,hv⟩ := List.mem_flatten.mp (hc v)
    have hu' := consistent_chain z p u hu (hlocal p hp) (p.headD root)
      (headD_in p root (hne p hp))
    have hv' := consistent_chain z q v hv (hlocal q hq) (q.headD root)
      (headD_in q root (hne q hq))
    have hh := consistent_chain (fun p : List V => z (p.headD root)) ps p hp hheads q hq
    exact hu'.symm.trans (hh.symm.trans hv')
  · intro h
    exact ⟨fun p _ => chain_of_total _ h p, chain_of_total _ (fun _ _ => h _ _) ps⟩

private def joinedPaths {V : Type} (pairs : List ((Fin 2 × List V) × (Fin 2 × List V))) :
    List (List (V × Fin 2)) := pairs.map fun (p,q) =>
      p.2.map (fun v => (v,p.1)) ++ q.2.map (fun v => (v,q.1+1))

private def untagPaths {V : Type} (ps : List (List (V × Fin 2))) : List (List V) :=
  ps.map (List.map Prod.fst)

private lemma joined_flat_perm {V : Type} (pairs : List ((Fin 2 × List V) × (Fin 2 × List V)))
    {ps : List (List V)} {tags : List (Fin 2 × List V)}
    (hp : (pairs.flatMap (fun p => [p.1,p.2])).Perm tags)
    (ht : (tags.map Prod.snd).flatten = ps.flatten) :
    (untagPaths (joinedPaths pairs)).flatten.Perm ps.flatten := by
  have h := (hp.map Prod.snd).flatten
  rw [ht] at h
  convert h using 1
  clear h hp ht tags ps
  induction pairs with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨⟨t,p⟩,⟨s,q⟩⟩
    change ((p.map (fun v => (v,t)) ++ q.map (fun v => (v,s+1))).map Prod.fst) ++
      (untagPaths (joinedPaths es)).flatten = _
    rw [ih]
    simp [Function.comp_def, List.append_assoc]

private lemma pair_sublist {V : Type} {r : V × V} {rs : List (V × V)} (hr : r ∈ rs) :
    [r.1,r.2].Sublist (rs.flatMap (fun p => [p.1,p.2])) := by
  induction rs with
  | nil => simp at hr
  | cons e es ih =>
    change [r.1,r.2].Sublist (e.1 :: e.2 :: es.flatMap (fun p => [p.1,p.2]))
    rcases List.mem_cons.mp hr with h | hr
    · rw [h]
      exact List.sublist_append_left [e.1,e.2] _
    · exact (ih hr).cons _ |>.cons _

private lemma joined_bound {V : Type} {k : ℕ} (hk : 2 ≤ k)
    (p : List V) (ps : List (List V)) (hp : p.length ≤ k/2+k%2)
    (hs : ∀ q ∈ ps, q.length ≤ k/2)
    (pairs : List ((Fin 2 × List V) × (Fin 2 × List V)))
    (hnd : (pairs.flatMap (fun p => [p.1,p.2])).Nodup)
    (hlt : ∀ e ∈ pairs, e.1 = (0,p) ∨ e.1.2 ∈ []::ps)
    (hrt : ∀ e ∈ pairs, e.2 = (0,p) ∨ e.2.2 ∈ []::ps) :
    ∀ q ∈ untagPaths (joinedPaths pairs), q.length ≤ k := by
  intro q hq
  obtain ⟨e,he,rfl⟩ : ∃ e ∈ pairs, List.map Prod.fst
      (e.1.2.map (fun v => (v,e.1.1)) ++ e.2.2.map (fun v => (v,e.2.1+1))) = q := by
    simpa [joinedPaths, untagPaths, List.map_map, Function.comp_def] using hq
  simp only [List.length_map, List.length_append]
  have hs' : ∀ x ∈ []::ps, List.length x ≤ k/2 := by simpa using hs
  rcases hlt e he with h | h <;> rcases hrt e he with hh | hh
  · have hne : e.1 ≠ e.2 := by
      have hsub := pair_sublist he
      simpa using hnd.sublist hsub
    exact False.elim (hne (h.trans hh.symm))
  · rw [h]; change p.length + e.2.2.length ≤ k; have := hs' _ hh; omega
  · rw [hh]; change e.1.2.length + p.length ≤ k; have := hs' _ h; omega
  · have := hs' _ h; have := hs' _ hh; omega


open scoped BigOperators

open Classical in
private lemma bounded_normalized {V : Type} [Fintype V] [DecidableEq V] {D : ℤ} {k : ℕ}
    {f : (V → Fin 2) → ℤ} (hf : ∀ G, boundedTest k G → D ∣ properScore f G)
    (parts : List (List V)) (hn : parts.flatten.Nodup)
    (hc : ∀ v : V, v ∈ parts.flatten) (hk : ∀ p ∈ parts, p.length ≤ k) (w : V → Fin 2) :
    D ∣ ∑ x : V → Fin 2, if ∀ p ∈ parts,
      p.IsChain (fun u v => x u - w u = x v - w v) then f x else 0 := by
  classical
  let pos := (allEdges parts).filter (fun e => w e.1 ≠ w e.2)
  let neg := (allEdges parts).filter (fun e => w e.1 = w e.2)
  have hp : pos ⊆ allEdges parts := Finset.filter_subset _ _
  have h := bounded_signed hf parts hn hc hk pos neg (Finset.filter_subset _ _)
  rw [Finset.inter_eq_left.mpr hp] at h
  convert h using 1
  unfold signedScore
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  try apply propext
  simp only [chain_iff_edges, binary_offset, pos, neg, Finset.mem_filter, allEdges,
    List.mem_toFinset, List.mem_flatMap]
  grind

private lemma tag_val_unique {V : Type} (l : List (V × Fin 2))
    (h : (l.map Prod.fst).Nodup) {v : V} {c d : Fin 2} (hc : (v,c) ∈ l) (hd : (v,d) ∈ l) :
    c = d := by
  induction l with
  | nil => simp at hc
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hc with e | hc <;> rcases List.mem_cons.mp hd with e' | hd
    · exact congrArg Prod.snd (e.trans e'.symm)
    · have h' := congrArg (fun x : V × Fin 2 => x.1) e
      exact False.elim (h.1 (List.mem_map.mpr ⟨(v,d), hd, h'⟩))
    · have h' := congrArg (fun x : V × Fin 2 => x.1) e'
      exact False.elim (h.1 (List.mem_map.mpr ⟨(v,c), hc, h'⟩))
    · exact ih h.2 hc hd

private lemma binary_word (x w t : Fin 2) : x - (w - t) = (x - w) + t := by decide +revert

open Classical in
private lemma bounded_tagged {V : Type} [Fintype V] [DecidableEq V] {D : ℤ} {k : ℕ}
    {f : (V → Fin 2) → ℤ} (hf : ∀ G, boundedTest k G → D ∣ properScore f G)
    (parts : List (List (V × Fin 2))) (hn : (untagPaths parts).flatten.Nodup)
    (hc : ∀ v : V, v ∈ (untagPaths parts).flatten)
    (hk : ∀ p ∈ untagPaths parts, p.length ≤ k) (w : V → Fin 2) :
    D ∣ ∑ x : V → Fin 2, if ∀ p ∈ parts,
      p.IsChain (fun u v => (x u.1 - w u.1) + u.2 = (x v.1 - w v.1) + v.2)
      then f x else 0 := by
  classical
  let flag : V → Fin 2 := fun v => if h : ∃ c, (v,c) ∈ parts.flatten then h.choose else 0
  have hproj : parts.flatten.map Prod.fst = (untagPaths parts).flatten := by
    induction parts with
    | nil => rfl
    | cons p ps ih => simp [untagPaths] at ih ⊢
  have heq : ∀ {v c}, (v,c) ∈ parts.flatten → flag v = c := by
    intro v c hv
    have h : ∃ c, (v,c) ∈ parts.flatten := ⟨c,hv⟩
    simp only [flag, dif_pos h]
    exact tag_val_unique _ (hproj.symm ▸ hn) h.choose_spec hv
  have h := bounded_normalized hf (untagPaths parts) hn hc hk (fun v => w v - flag v)
  convert h using 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  try apply propext
  unfold untagPaths
  simp only [List.forall_mem_map]
  simp only [List.isChain_map]
  simp only [binary_word, chain_iff_edges]
  constructor <;> intro h p hp e hae
  · have h₁ := heq (List.mem_flatten.mpr ⟨p,hp,(edgeEnds hae).1⟩)
    have h₂ := heq (List.mem_flatten.mpr ⟨p,hp,(edgeEnds hae).2⟩)
    simpa [h₁,h₂] using h p hp e hae
  · have h₁ := heq (List.mem_flatten.mpr ⟨p,hp,(edgeEnds hae).1⟩)
    have h₂ := heq (List.mem_flatten.mpr ⟨p,hp,(edgeEnds hae).2⟩)
    simpa [h₁,h₂] using h p hp e hae

private def edgeOK {V : Type} (z : V → Fin 2) (r : V)
    (e : (Fin 2 × List V) × (Fin 2 × List V)) : Prop :=
  e.1.2 = [] ∨ e.2.2 = [] ∨
    e.1.1 + z (e.1.2.headD r) ≠ e.2.1 + z (e.2.2.headD r)

private lemma binary_link (a b t s : Fin 2) :
    a+t = b+(s+1) ↔ t+a ≠ s+b := by decide +revert

private lemma chain_joined_pair {V : Type} (z : V → Fin 2) (r : V)
    (t s : Fin 2) (p q : List V) :
    ((p.map (fun v => (v,t))) ++ (q.map (fun v => (v,s+1)))).IsChain
      (fun u v => z u.1 + u.2 = z v.1 + v.2) ↔
    (p.IsChain (fun u v => z u = z v) ∧ q.IsChain (fun u v => z u = z v)) ∧
      edgeOK z r ((t,p),(s,q)) := by
  rw [List.isChain_append]
  simp only [List.isChain_map, add_left_inj, List.getLast?_map, List.head?_map]
  rw [← and_assoc]
  apply and_congr_right
  rintro ⟨hp,hq⟩
  cases p with
  | nil => simp [edgeOK]
  | cons a as =>
    cases q with
    | nil => simp [edgeOK]
    | cons b bs =>
      have ha := consistent_chain z (a::as) a (by simp) hp
      have ha' : z ((a::as).getLast (by simp)) = z a := ha _ (List.getLast_mem _)
      have he : (a::as).getLast? = some ((a::as).getLast (by simp)) :=
        List.getLast?_eq_some_getLast (by simp)
      simpa [edgeOK, he, ha', binary_link]

private lemma chain_joined {V : Type} (z : V → Fin 2) (r : V)
    (pairs : List ((Fin 2 × List V) × (Fin 2 × List V)))
    {ps : List (List V)} {tags : List (Fin 2 × List V)}
    (hp : (pairs.flatMap (fun p => [p.1,p.2])).Perm tags)
    (ht : (tags.map Prod.snd).Perm ([] :: ps) ∨ (tags.map Prod.snd).Perm ps) :
    (∀ p ∈ joinedPaths pairs, p.IsChain (fun u v => z u.1+u.2 = z v.1+v.2)) ↔
      (∀ p ∈ ps, p.IsChain (fun u v => z u = z v)) ∧ ∀ e ∈ pairs, edgeOK z r e := by
  simp only [joinedPaths, List.forall_mem_map]
  have hpair : ∀ e : (Fin 2 × List V) × (Fin 2 × List V),
      (((e.1.2.map fun v => (v,e.1.1)) ++ e.2.2.map (fun v => (v,e.2.1+1))).IsChain
        fun u v => z u.1 + u.2 = z v.1 + v.2) ↔
      (e.1.2.IsChain (fun u v => z u = z v) ∧ e.2.2.IsChain (fun u v => z u = z v)) ∧
      edgeOK z r e := by
    rintro ⟨⟨t,p⟩,⟨s,q⟩⟩
    exact chain_joined_pair z r t s p q
  simp only [hpair]
  have hlocal : (∀ p ∈ ps, p.IsChain (fun u v => z u = z v)) ↔
      ∀ e ∈ pairs, e.1.2.IsChain (fun u v => z u = z v) ∧ e.2.2.IsChain (fun u v => z u = z v) := by
    have hlocal' : (∀ p ∈ (tags.map Prod.snd), p.IsChain (fun u v => z u = z v)) ↔
        ∀ e ∈ pairs, e.1.2.IsChain (fun u v => z u = z v) ∧ e.2.2.IsChain (fun u v => z u = z v) := by
      constructor
      · intro h e he
        have hh := (pair_sublist he).subset
        exact ⟨h _ ((hp.map Prod.snd).mem_iff.mp (List.mem_map.mpr ⟨e.1,hh (by simp),rfl⟩)),
          h _ ((hp.map Prod.snd).mem_iff.mp (List.mem_map.mpr ⟨e.2,hh (by simp),rfl⟩))⟩
      · intro h v hv
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ((hp.map Prod.snd).mem_iff.mpr hv)
        obtain ⟨e,he,hqe⟩ := List.mem_flatMap.mp hq
        rcases (show q = e.1 ∨ q = e.2 by simpa using hqe) with rfl | rfl
        · exact (h e he).1
        · exact (h e he).2
    rcases ht with ht | ht
    · rw [← hlocal']; simp only [ht.mem_iff, List.forall_mem_cons, List.isChain_nil, true_and]
    · rw [← hlocal']; simp only [ht.mem_iff]
  rw [hlocal]
  exact ⟨fun h => ⟨fun e he => (h e he).1, fun e he => (h e he).2⟩,
    fun ⟨h₁,h₂⟩ e he => ⟨h₁ e he,h₂ e he⟩⟩



variable {α : Type*}

private def matchingPairEndpoints (p : α × α) : List α := [p.1, p.2]

private def matchingPairList : List α → List (α × α)
  | u :: v :: rest => (u, v) :: matchingPairList rest
  | _ => []

private theorem matchingPairList_shape (source : List α) (d : Nat)
    (hlen : source.length = 2 * d) :
    ((matchingPairList source).flatMap matchingPairEndpoints = source) ∧
      (matchingPairList source).length = d := by
  induction d generalizing source with
  | zero =>
    have hs : source = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst source
    simp [matchingPairList]
  | succ d ih =>
    cases source with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons a rest =>
      cases rest with
      | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
      | cons b tail =>
        have ht : tail.length = 2 * d := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨hflat, hl⟩ := ih tail ht
        simp [matchingPairList, matchingPairEndpoints, hflat, hl]

private def matchingPrefix (sgn : ℤ) (ps : List (α × α))
    (ts : List (ℤ × List (α × α))) : List (ℤ × List (α × α)) :=
  ts.map (fun t => (sgn * t.1, ps ++ t.2))

-- Select an even subset of the consecutive pairs. Pair the selected positions
-- in order; each such couple contributes the difference of two crossings.
private def matchingPairTerms : List (α × α) → Option (α × α) →
    List (ℤ × List (α × α))
  | [], none => [(1, [])]
  | [], some _ => []
  | q :: qs, none => matchingPrefix 1 [q] (matchingPairTerms qs none) ++
      matchingPairTerms qs (some q)
  | q :: qs, some p => matchingPrefix 1 [q] (matchingPairTerms qs (some p)) ++
      (matchingPrefix 1 [(p.1, q.2), (p.2, q.1)] (matchingPairTerms qs none) ++
      matchingPrefix (-1) [(p.1, q.1), (p.2, q.2)] (matchingPairTerms qs none))

/-- Signed matchings on consecutive pairs of an even-length source list. -/
def matchingTerms (source : List α) : List (ℤ × List (α × α)) :=
  matchingPairTerms (matchingPairList source) none

private theorem matchingPrefix_endpoints {sgn : ℤ} {ps : List (α × α)}
    {ts : List (ℤ × List (α × α))} {rest : List α}
    (ih : ∀ t ∈ ts, List.Perm (t.2.flatMap matchingPairEndpoints) rest)
    {t : ℤ × List (α × α)} (ht : t ∈ matchingPrefix sgn ps ts) :
    List.Perm (t.2.flatMap matchingPairEndpoints)
      (ps.flatMap matchingPairEndpoints ++ rest) := by
  change t ∈ ts.map (fun u => (sgn * u.1, ps ++ u.2)) at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  change List.Perm ((ps ++ u.2).flatMap matchingPairEndpoints) _
  rw [List.flatMap_append]
  exact (ih u hu).append_left _

private theorem matchingPairTerms_endpoints (ps : List (α × α)) :
    ∀ (pending : Option (α × α)) (t : ℤ × List (α × α)),
      t ∈ matchingPairTerms ps pending →
      List.Perm (t.2.flatMap matchingPairEndpoints)
        (pending.elim [] matchingPairEndpoints ++ ps.flatMap matchingPairEndpoints) := by
  induction ps with
  | nil =>
    intro pending t ht
    cases pending with
    | none =>
      have ht' : t = (1, []) := by simpa [matchingPairTerms] using ht
      subst t
      exact List.Perm.nil
    | some p => simp [matchingPairTerms] at ht
  | cons q qs ih =>
    intro pending t ht
    cases pending with
    | none =>
      change List.Perm _ (matchingPairEndpoints q ++ qs.flatMap matchingPairEndpoints)
      simp only [matchingPairTerms, List.mem_append] at ht
      rcases ht with h | h
      · exact matchingPrefix_endpoints (ih none) h
      · exact ih (some q) t h
    | some p =>
      change List.Perm _ (matchingPairEndpoints p ++
        (matchingPairEndpoints q ++ qs.flatMap matchingPairEndpoints))
      simp only [matchingPairTerms, List.mem_append] at ht
      rcases ht with h | h | h
      · exact (matchingPrefix_endpoints (ih (some p)) h).trans
          (List.perm_append_comm_assoc _ _ _)
      · have hperm : List.Perm [p.1, q.2, p.2, q.1] [p.1, p.2, q.1, q.2] :=
          .cons p.1 ((List.Perm.swap p.2 q.2 [q.1]).trans
            (List.Perm.cons p.2 (List.Perm.swap q.1 q.2 [])))
        exact (matchingPrefix_endpoints (ih none) h).trans (hperm.append_right _)
      · have hperm : List.Perm [p.1, q.1, p.2, q.2] [p.1, p.2, q.1, q.2] :=
          .cons p.1 (List.Perm.swap p.2 q.1 [q.2])
        exact (matchingPrefix_endpoints (ih none) h).trans (hperm.append_right _)

/-- The endpoints of every generated term, with multiplicity, are the source vertices. -/
lemma matchingTerms_endpoints {source : List α} {term : ℤ × List (α × α)}
    (hEven : Even source.length) (ht : term ∈ matchingTerms source) :
    List.Perm (term.2.flatMap (fun p => [p.1, p.2])) source := by
  obtain ⟨d, hd⟩ := even_iff_exists_two_mul.mp hEven
  have hflat := (matchingPairList_shape source d hd).1
  change List.Perm (term.2.flatMap matchingPairEndpoints) source
  rw [← hflat]
  exact matchingPairTerms_endpoints (matchingPairList source) none term ht

private def matchingDiff (a b : Fin 2) : ℤ := if a ≠ b then 1 else 0

private def matchingSpin (a : Fin 2) : ℤ := if a = 0 then 1 else -1

private def matchingU (bits : α → Fin 2) (p : α × α) : ℤ :=
  matchingDiff (bits p.1) (bits p.2)

private def matchingV (bits : α → Fin 2) (p : α × α) : ℤ :=
  matchingU bits p * matchingSpin (bits p.1)

private theorem matchingCrossBits (a b c d : Fin 2) :
    matchingDiff a d * matchingDiff b c - matchingDiff a c * matchingDiff b d =
      (matchingDiff a b * matchingSpin a) * (matchingDiff c d * matchingSpin c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private def matchingEval (bits : α → Fin 2) (ts : List (ℤ × List (α × α))) : ℤ :=
  (ts.map (fun t => t.1 * (t.2.map (matchingU bits)).prod)).sum

private theorem matchingEval_append (bits : α → Fin 2) (ts us : List (ℤ × List (α × α))) :
    matchingEval bits (ts ++ us) = matchingEval bits ts + matchingEval bits us := by
  simp only [matchingEval, List.map_append, List.sum_append]

private theorem matchingEval_prefix (bits : α → Fin 2) (sgn : ℤ) (ps : List (α × α))
    (ts : List (ℤ × List (α × α))) :
    matchingEval bits (matchingPrefix sgn ps ts) =
      sgn * (ps.map (matchingU bits)).prod * matchingEval bits ts := by
  induction ts with
  | nil => simp [matchingEval, matchingPrefix]
  | cons t ts ih =>
    change sgn * t.1 * ((ps ++ t.2).map (matchingU bits)).prod +
      matchingEval bits (matchingPrefix sgn ps ts) =
      sgn * (ps.map (matchingU bits)).prod *
        (t.1 * (t.2.map (matchingU bits)).prod + matchingEval bits ts)
    rw [List.map_append, List.prod_append, ih]
    ring

private theorem matchingEval_form (bits : α → Fin 2) (ps : List (α × α)) :
    (2 * matchingEval bits (matchingPairTerms ps none) =
      (ps.map (fun p => matchingU bits p + matchingV bits p)).prod +
      (ps.map (fun p => matchingU bits p - matchingV bits p)).prod) ∧
    (∀ p, 2 * matchingEval bits (matchingPairTerms ps (some p)) =
      matchingV bits p *
        ((ps.map (fun q => matchingU bits q + matchingV bits q)).prod -
          (ps.map (fun q => matchingU bits q - matchingV bits q)).prod)) := by
  induction ps with
  | nil => simp [matchingPairTerms, matchingEval]
  | cons q qs ih =>
    obtain ⟨ihnone, ihsome⟩ := ih
    constructor
    · simp only [matchingPairTerms, matchingEval_append, matchingEval_prefix,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
      calc
        _ = matchingU bits q * (2 * matchingEval bits (matchingPairTerms qs none)) +
              2 * matchingEval bits (matchingPairTerms qs (some q)) := by ring
        _ = _ := by rw [ihnone, ihsome q]; ring
    · intro p
      have hc : matchingU bits (p.1, q.2) * matchingU bits (p.2, q.1) -
          matchingU bits (p.1, q.1) * matchingU bits (p.2, q.2) =
          matchingV bits p * matchingV bits q :=
        matchingCrossBits (bits p.1) (bits p.2) (bits q.1) (bits q.2)
      simp only [matchingPairTerms, matchingEval_append, matchingEval_prefix,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
      calc
        _ = matchingU bits q * (2 * matchingEval bits (matchingPairTerms qs (some p))) +
            (matchingU bits (p.1, q.2) * matchingU bits (p.2, q.1) -
              matchingU bits (p.1, q.1) * matchingU bits (p.2, q.2)) *
                (2 * matchingEval bits (matchingPairTerms qs none)) := by ring
        _ = _ := by rw [hc, ihsome p, ihnone]; ring

private def matchingUniform (bits : α → Fin 2) (x : Fin 2) : List (α × α) → Prop
  | [] => True
  | p :: ps => (bits p.1 = x ∧ bits p.1 ≠ bits p.2) ∧ matchingUniform bits x ps

private instance matchingUniformDecidable (bits : α → Fin 2) (x : Fin 2)
    (ps : List (α × α)) : Decidable (matchingUniform bits x ps) := by
  induction ps with
  | nil =>
    change Decidable True
    infer_instance
  | cons p ps ih =>
    letI := ih
    change Decidable ((bits p.1 = x ∧ bits p.1 ≠ bits p.2) ∧ matchingUniform bits x ps)
    infer_instance

private theorem matchingChoiceBits (a b x : Fin 2) :
    (if x = 0 then matchingDiff a b + matchingDiff a b * matchingSpin a
      else matchingDiff a b - matchingDiff a b * matchingSpin a) =
      (if a = x ∧ a ≠ b then 2 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> decide

private theorem matchingProduct (bits : α → Fin 2) (x : Fin 2) (ps : List (α × α)) :
    ((ps.map (fun p => if x = 0 then matchingU bits p + matchingV bits p
      else matchingU bits p - matchingV bits p)).prod) =
      if matchingUniform bits x ps then (2 : ℤ) ^ ps.length else 0 := by
  induction ps with
  | nil => simp [matchingUniform]
  | cons p ps ih =>
    have hc : (if x = 0 then matchingU bits p + matchingV bits p
        else matchingU bits p - matchingV bits p) =
        (if bits p.1 = x ∧ bits p.1 ≠ bits p.2 then (2 : ℤ) else 0) :=
      matchingChoiceBits (bits p.1) (bits p.2) x
    simp only [List.map_cons, List.prod_cons, hc, ih, matchingUniform, List.length_cons]
    by_cases hp : bits p.1 = x ∧ bits p.1 ≠ bits p.2
    · by_cases hs : matchingUniform bits x ps
      · have hboth : (bits p.1 = x ∧ bits p.1 ≠ bits p.2) ∧ matchingUniform bits x ps := ⟨hp, hs⟩
        simp only [ite_eq_left hp, ite_eq_left hs, ite_eq_left hboth, pow_succ, mul_comm]
      · have hboth : ¬ ((bits p.1 = x ∧ bits p.1 ≠ bits p.2) ∧ matchingUniform bits x ps) :=
          fun h => hs h.2
        simp only [ite_eq_left hp, ite_eq_right hs, ite_eq_right hboth, mul_zero]
    · have hboth : ¬ ((bits p.1 = x ∧ bits p.1 ≠ bits p.2) ∧ matchingUniform bits x ps) :=
        fun h => hp h.1
      simp only [ite_eq_right hp, ite_eq_right hboth, zero_mul]

private theorem matchingOpposite (a x y : Fin 2) (h : a ≠ x) : a ≠ y ↔ y = x := by
  revert h
  fin_cases a <;> fin_cases x <;> fin_cases y <;> decide

private theorem matchingChainTail (bits : α → Fin 2) (x : Fin 2) (ps : List (α × α))
    (prev : α) (hprev : bits prev ≠ x) :
    (prev :: ps.flatMap matchingPairEndpoints).IsChain (fun u v => bits u ≠ bits v) ↔
      matchingUniform bits x ps := by
  induction ps generalizing prev with
  | nil => simp [matchingUniform]
  | cons p ps ih =>
    change (prev :: p.1 :: p.2 :: ps.flatMap matchingPairEndpoints).IsChain
        (fun u v => bits u ≠ bits v) ↔
      (bits p.1 = x ∧ bits p.1 ≠ bits p.2) ∧ matchingUniform bits x ps
    rw [List.isChain_cons_cons, List.isChain_cons_cons,
      matchingOpposite (bits prev) x (bits p.1) hprev]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      have hx : bits p.2 ≠ x := by simpa only [← h₁] using Ne.symm h₂
      exact ⟨⟨h₁, h₂⟩, (ih p.2 hx).mp h₃⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      have hx : bits p.2 ≠ x := by simpa only [← h₁] using Ne.symm h₂
      exact ⟨h₁, h₂, (ih p.2 hx).mpr h₃⟩

private theorem matchingChain (bits : α → Fin 2) (p : α × α) (ps : List (α × α)) :
    ((p :: ps).flatMap matchingPairEndpoints).IsChain (fun u v => bits u ≠ bits v) ↔
      matchingUniform bits 0 (p :: ps) ∨ matchingUniform bits 1 (p :: ps) := by
  change (p.1 :: p.2 :: ps.flatMap matchingPairEndpoints).IsChain (fun u v => bits u ≠ bits v) ↔ _
  rw [List.isChain_cons_cons]
  constructor
  · rintro ⟨h, ht⟩
    have hb : bits p.1 = 0 ∨ bits p.1 = 1 := by
      generalize bits p.1 = x
      fin_cases x <;> decide
    rcases hb with h₀ | h₁
    · have hx : bits p.2 ≠ 0 := by simpa only [← h₀] using Ne.symm h
      exact Or.inl ⟨⟨h₀, h⟩, (matchingChainTail bits 0 ps p.2 hx).mp ht⟩
    · have hx : bits p.2 ≠ 1 := by simpa only [← h₁] using Ne.symm h
      exact Or.inr ⟨⟨h₁, h⟩, (matchingChainTail bits 1 ps p.2 hx).mp ht⟩
  · rintro (⟨⟨h₀, h⟩, ht⟩ | ⟨⟨h₁, h⟩, ht⟩)
    · have hx : bits p.2 ≠ 0 := by simpa only [← h₀] using Ne.symm h
      exact ⟨h, (matchingChainTail bits 0 ps p.2 hx).mpr ht⟩
    · have hx : bits p.2 ≠ 1 := by simpa only [← h₁] using Ne.symm h
      exact ⟨h, (matchingChainTail bits 1 ps p.2 hx).mpr ht⟩

/-- The signed matching score detects alternation, with the factor `2^(d-1)`. -/
lemma matchingTerms_sum (bits : α → Fin 2) (source : List α) (d : Nat)
    (hlen : source.length = 2 * d) (hd : 0 < d) :
    ((matchingTerms source).map (fun term => term.1 *
      (term.2.map (fun p => if bits p.1 ≠ bits p.2 then (1 : ℤ) else 0)).prod)).sum =
      (2 : ℤ) ^ (d - 1) * (if source.IsChain (fun u v => bits u ≠ bits v) then 1 else 0) := by
  classical
  obtain ⟨hflat, hlenPairs⟩ := matchingPairList_shape source d hlen
  have hscore := (matchingEval_form bits (matchingPairList source)).1
  change matchingEval bits (matchingPairTerms (matchingPairList source) none) = _
  generalize hpairs : matchingPairList source = ps at hflat hlenPairs hscore ⊢
  have hm₀ := matchingProduct bits 0 ps
  have hm₁ := matchingProduct bits 1 ps
  simp only [ite_true] at hm₀
  simp only [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] at hm₁
  rw [hm₀, hm₁, hlenPairs] at hscore
  have hpow : (2 : ℤ) ^ d = 2 * (2 : ℤ) ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ n => simp [pow_succ, mul_comm]
  rw [hpow] at hscore
  cases ps with
  | nil => simp at hlenPairs; omega
  | cons p ps =>
    have hchain : source.IsChain (fun u v => bits u ≠ bits v) ↔
        matchingUniform bits 0 (p :: ps) ∨ matchingUniform bits 1 (p :: ps) := by
      rw [← hflat]
      exact matchingChain bits p ps
    by_cases h₀ : matchingUniform bits 0 (p :: ps)
    · have hn₁ : ¬ matchingUniform bits 1 (p :: ps) := fun h₁ =>
        (show (0 : Fin 2) ≠ 1 by decide) (h₀.1.1.symm.trans h₁.1.1)
      simp only [ite_eq_left h₀, ite_eq_right hn₁, add_zero] at hscore
      simp only [ite_eq_left (hchain.mpr (Or.inl h₀)), mul_one]
      omega
    · by_cases h₁ : matchingUniform bits 1 (p :: ps)
      · simp only [ite_eq_right h₀, ite_eq_left h₁, zero_add] at hscore
        simp only [ite_eq_left (hchain.mpr (Or.inr h₁)), mul_one]
        omega
      · have hn : ¬ source.IsChain (fun u v => bits u ≠ bits v) := fun hc =>
          (hchain.mp hc).elim h₀ h₁
        simp only [ite_eq_right h₀, ite_eq_right h₁, add_zero] at hscore
        simp only [ite_eq_right hn, mul_zero]
        omega



open scoped BigOperators Classical

private def necessityProper {V : Type*} (G : SimpleGraph V) (x : V → Fin 2) : Prop :=
  ∀ u v, G.Adj u v → x u ≠ x v

private noncomputable def necessityScore {n : ℕ}
    (f : (Fin n → Fin 2) → ℤ) (G : SimpleGraph (Fin n)) : ℤ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ : Finset (Fin n → Fin 2)).filter (necessityProper G)).sum f

private lemma necessity_mem_univ {n : ℕ} (x : Fin n → Fin 2) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    x ∈ (Finset.univ : Finset (Fin n → Fin 2)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.mem_univ x

private def necessityTests {V : Type*} (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ parts : List (List V), parts.flatten.Nodup ∧
    (∀ u : V, u ∈ parts.flatten) ∧ (∀ p ∈ parts, p.length ≤ k) ∧
    ∀ u v, G.Adj u v ↔ ∃ p ∈ parts, (u, v) ∈ p.zip p.tail ∨ (v, u) ∈ p.zip p.tail

private def necessityFlip (e : Bool) (z : Fin 2) : Fin 2 :=
  if e then (if z = 0 then 1 else 0) else z

private lemma necessityFlip_ne (e : Bool) {x y : Fin 2} (h : x ≠ y) :
    necessityFlip e x ≠ necessityFlip e y := by
  cases e <;> fin_cases x <;> fin_cases y <;> simp_all [necessityFlip]

private lemma necessityFlip_encode (e : Bool) (z : Fin 2) :
    decide (necessityFlip e z ≠ z) = e := by
  cases e <;> fin_cases z <;> decide

private lemma necessityFlip_decode (x y : Fin 2) : necessityFlip (decide (y ≠ x)) x = y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma necessityFlip_const {x₁ x₂ y₁ y₂ : Fin 2} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    (x₁ ≠ y₁ ↔ x₂ ≠ y₂) := by
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> simp_all

private def necessitySign (z : Fin 2) : ℤ := if z = 0 then 1 else -1

private lemma necessitySign_flip (z : Fin 2) :
    necessitySign (necessityFlip true z) = (-1) * necessitySign z := by
  fin_cases z <;> decide

private noncomputable def necessityWeight {V : Type*} (r : V) (M : Finset V)
    (x : V → Fin 2) : ℤ :=
  if x r = 0 then ∏ v ∈ M, necessitySign (x v) else 0

private lemma necessity_part_unique {V : Type*} {parts : List (List V)}
    (h : parts.Pairwise List.Disjoint) {v : V} {p q : List V}
    (hp : p ∈ parts) (hq : q ∈ parts) (hvp : v ∈ p) (hvq : v ∈ q) : p = q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (List.disjoint_left.mp (h.rel_getElem_of_lt hi hj hlt) hvp hvq).elim
  · subst j; rfl
  · exact (List.disjoint_left.mp (h.rel_getElem_of_lt hj hi hgt) hvq hvp).elim

private lemma necessity_path_const {V : Type*} (P : V → Prop) (p : List V) :
    (∀ u v, (u, v) ∈ p.zip p.tail → (P u ↔ P v)) →
    ∀ u ∈ p, ∀ v ∈ p, P u ↔ P v := by
  induction p with
  | nil => simp
  | cons w l ih =>
    cases l with
    | nil =>
      intro _ u hu v hv
      simp only [List.mem_singleton] at hu hv
      rw [hu, hv]
    | cons z zs =>
      intro h u hu v hv
      have hwz : P w ↔ P z := h w z (by simp)
      have ht : ∀ s t, (s, t) ∈ (z :: zs).zip (z :: zs).tail → (P s ↔ P t) := by
        intro s t hst
        apply h
        exact List.mem_cons_of_mem _ hst
      have hw : ∀ t ∈ w :: z :: zs, P w ↔ P t := by
        intro t ht'
        rcases List.mem_cons.mp ht' with rfl | ht'
        · rfl
        · exact hwz.trans (ih ht z (by simp) t ht')
      exact (hw u hu).symm.trans (hw v hv)

private def necessityStar {V : Type*} (r : V) : SimpleGraph V where
  Adj u v := (u = r ∧ v ≠ r) ∨ (v = r ∧ u ≠ r)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro v; simp⟩

private lemma necessity_star_score {n : ℕ} (r : Fin n) (M : Finset (Fin n))
    (a : ℕ) (ha : 0 < a) :
    ¬ (2 : ℤ)^a ∣ necessityScore (fun x => (2 : ℤ)^(a-1) * necessityWeight r M x)
      (necessityStar r) := by
  classical
  let x₀ : Fin n → Fin 2 := fun v => if v = r then 0 else 1
  have hx₀ : necessityProper (necessityStar r) x₀ := by
    intro u v h
    change (u = r ∧ v ≠ r) ∨ (v = r ∧ u ≠ r) at h
    rcases h with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · simp [x₀, hv]
    · simp [x₀, hu]
  have hunique (x : Fin n → Fin 2) (hx : necessityProper (necessityStar r) x)
      (hr : x r = 0) : x = x₀ := by
    funext v
    by_cases hv : v = r
    · subst v
      simpa [x₀] using hr
    · have hne := hx r v (Or.inl ⟨rfl, hv⟩)
      rw [hr] at hne
      have h1 (z : Fin 2) (hz : 0 ≠ z) : z = 1 := by fin_cases z <;> simp_all
      simpa [x₀, hv] using h1 (x v) hne
  have hscore : necessityScore (fun x => (2 : ℤ)^(a-1) * necessityWeight r M x)
      (necessityStar r) = (2 : ℤ)^(a-1) * ∏ v ∈ M, necessitySign (x₀ v) := by
    unfold necessityScore
    calc
      _ = (2 : ℤ)^(a-1) * necessityWeight r M x₀ := by
        refine Finset.sum_eq_single_of_mem x₀ (Finset.mem_filter.mpr ⟨necessity_mem_univ x₀, hx₀⟩) ?_
        intro y hy hne
        have hy0 : y r ≠ 0 := fun h => hne (hunique y (Finset.mem_filter.mp hy).2 h)
        simp [necessityWeight, hy0]
      _ = _ := by simp [necessityWeight, x₀]
  have hsign : (∏ v ∈ M, necessitySign (x₀ v)).natAbs = 1 := by
    rw [Int.natAbs_prod]
    apply Finset.prod_eq_one
    intro v _
    by_cases hv : x₀ v = 0 <;> simp [necessitySign, hv]
  intro hd
  rw [hscore] at hd
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_mul, hsign, mul_one, Int.natAbs_pow] at hd'
  change (2 : ℕ)^a ∣ (2 : ℕ)^(a-1) at hd'
  have hle := Nat.le_of_dvd (show 0 < (2 : ℕ)^(a-1) by positivity) hd'
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by omega : a-1 < a))) hle

set_option maxHeartbeats 1000000 in
private lemma necessity_test_score {n k a b : ℕ} (ha : 0 < a) (r : Fin n)
    (A M : Finset (Fin n))
    (hlarge : 2*(k/2)*(b+1) < A.card) (hmarks : k % 2 ≠ 0 → M = A ∧ Even A.card)
    (G : SimpleGraph (Fin n)) (hG : necessityTests k G) :
    (2 : ℤ)^(a+b) ∣ necessityScore (fun x => (2 : ℤ)^(a-1) * necessityWeight r M x) G := by
  classical
  have hscale : necessityScore (fun x => (2 : ℤ)^(a-1) * necessityWeight r M x) G =
      (2 : ℤ)^(a-1) * necessityScore (necessityWeight r M) G := by
    simp only [necessityScore, Finset.mul_sum]
  rw [hscale]
  have hab : a+b = (a-1) + (b+1) := by omega
  rw [hab, pow_add]
  apply mul_dvd_mul_left
  by_cases hex : ∃ x, necessityProper G x
  · obtain ⟨x₀, hx₀⟩ := hex
    obtain ⟨parts, hnodup, hcover, hlen, hadj⟩ := hG
    let ps := parts.toFinset.filter (fun p => p ≠ [])
    let C := {p : List (Fin n) // p ∈ ps}
    letI : Fintype C := inferInstanceAs (Fintype ↥ps)
    have hps (i : C) : i.val ∈ parts ∧ i.val ≠ [] := by
      simpa only [ps, Finset.mem_filter, List.mem_toFinset] using i.property
    have howner (v : Fin n) : ∃ i : C, v ∈ i.val := by
      obtain ⟨p, hp, hvp⟩ := List.mem_flatten.mp (hcover v)
      refine ⟨⟨p, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, ?_⟩⟩, hvp⟩
      exact List.ne_nil_of_mem hvp
    let owner (v : Fin n) : C := Classical.choose (howner v)
    have hown (v : Fin n) : v ∈ (owner v).val := Classical.choose_spec (howner v)
    have huniq {v : Fin n} {i : C} (h : v ∈ i.val) : owner v = i := by
      apply Subtype.ext
      exact necessity_part_unique (List.nodup_flatten.mp hnodup).2
        (hps (owner v)).1 (hps i).1 (hown v) h
    let rep (i : C) : Fin n := i.val.head (hps i).2
    have hrep (i : C) : rep i ∈ i.val := List.head_mem _
    have heq {u v : Fin n} (h : G.Adj u v) : owner u = owner v := by
      obtain ⟨p, hp, hpv | hpu⟩ := (hadj u v).mp h
      · obtain ⟨hu, hv⟩ := List.of_mem_zip hpv
        let i : C := ⟨p, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, List.ne_nil_of_mem hu⟩⟩
        exact (huniq (i := i) hu).trans (huniq (i := i) ((List.tail_sublist p).subset hv)).symm
      · obtain ⟨hv, hu⟩ := List.of_mem_zip hpu
        let i : C := ⟨p, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, List.ne_nil_of_mem hv⟩⟩
        exact (huniq (i := i) ((List.tail_sublist p).subset hu)).trans (huniq (i := i) hv).symm
    -- A coloring differs from the baseline by an independent flip on each nonempty part.
    let inflate (t : C → Bool) (v : Fin n) := necessityFlip (t (owner v)) (x₀ v)
    let read (x : Fin n → Fin 2) (i : C) := decide (x (rep i) ≠ x₀ (rep i))
    have hproper (t : C → Bool) : necessityProper G (inflate t) := by
      intro u v huv
      change necessityFlip (t (owner u)) (x₀ u) ≠ necessityFlip (t (owner v)) (x₀ v)
      rw [heq huv]
      exact necessityFlip_ne _ (hx₀ u v huv)
    have hleft (t : C → Bool) : read (inflate t) = t := by
      funext i
      change decide (necessityFlip (t (owner (rep i))) (x₀ (rep i)) ≠ x₀ (rep i)) = t i
      rw [huniq (i := i) (hrep i), necessityFlip_encode]
    have hright (x : Fin n → Fin 2) (hx : necessityProper G x) : inflate (read x) = x := by
      funext v
      let i := owner v
      have hconst : x (rep i) ≠ x₀ (rep i) ↔ x v ≠ x₀ v := by
        refine necessity_path_const (fun u => x u ≠ x₀ u) i.val ?_ (rep i) (hrep i) v (hown v)
        intro s t hst
        have hh := (hadj s t).mpr ⟨i.val, (hps i).1, Or.inl hst⟩
        exact necessityFlip_const (hx s t hh) (hx₀ s t hh)
      change necessityFlip (decide (x (rep i) ≠ x₀ (rep i))) (x₀ v) = x v
      rw [Bool.decide_congr hconst, necessityFlip_decode]
    let R := owner r
    let fiber (S : Finset (Fin n)) (i : C) := S.filter (fun v => owner v = i)
    let T (i : C) (e : Bool) : ℤ :=
      if i = R ∧ necessityFlip e (x₀ r) ≠ 0 then 0
      else ∏ v ∈ fiber M i, necessitySign (necessityFlip e (x₀ v))
    have hw (t : C → Bool) : necessityWeight r M (inflate t) = ∏ i : C, T i (t i) := by
      by_cases hr : inflate t r = 0
      · rw [necessityWeight, ite_eq_left hr]
        calc
          _ = ∏ i : C, ∏ v ∈ fiber M i, necessitySign (inflate t v) :=
            (Finset.prod_fiberwise M owner _).symm
          _ = _ := by
            apply Finset.prod_congr rfl
            intro i _
            have hi : ¬ (i = R ∧ necessityFlip (t i) (x₀ r) ≠ 0) := by
              rintro ⟨rfl, h⟩
              exact h hr
            rw [show T i (t i) = _ from ite_eq_right hi]
            apply Finset.prod_congr rfl
            intro v hv
            change necessitySign (necessityFlip (t (owner v)) (x₀ v)) = _
            rw [(Finset.mem_filter.mp hv).2]
      · rw [necessityWeight, ite_eq_right hr]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ R) (ite_eq_left ⟨rfl, hr⟩)
    let S (i : C) : ℤ := ∑ e : Bool, T i e
    have hproduct : necessityScore (necessityWeight r M) G = ∏ i : C, S i := by
      calc
        _ = ∑ t : C → Bool, necessityWeight r M (inflate t) := by
          symm
          unfold necessityScore
          exact Finset.sum_nbij' inflate read
            (fun t _ => Finset.mem_filter.mpr ⟨necessity_mem_univ (inflate t), hproper t⟩)
            (fun _ _ => Finset.mem_univ _) (fun t _ => hleft t)
            (fun x hx => hright x (Finset.mem_filter.mp hx).2) (fun _ _ => rfl)
        _ = ∑ t : C → Bool, ∏ i : C, T i (t i) := Finset.sum_congr rfl (fun t _ => hw t)
        _ = _ := (Fintype.prod_sum T).symm
    rw [hproduct]
    have hS (i : C) (hi : i ≠ R) : S i =
        ((-1 : ℤ)^(fiber M i).card + 1) * ∏ v ∈ fiber M i, necessitySign (x₀ v) := by
      have hT (e : Bool) : T i e = ∏ v ∈ fiber M i, necessitySign (necessityFlip e (x₀ v)) :=
        ite_eq_right (fun h => hi h.1)
      have hf (z : Fin 2) : necessityFlip false z = z := rfl
      change (∑ e : Bool, T i e) = _
      rw [Fintype.univ_bool, Finset.sum_insert (by simp : true ∉ ({false} : Finset Bool)),
        Finset.sum_singleton, hT true, hT false]
      simp only [necessitySign_flip, hf, Finset.prod_mul_distrib, Finset.prod_const]
      ring
    by_cases hodd : ∃ i : C, i ≠ R ∧ ¬ Even (fiber M i).card
    · obtain ⟨i, hi, hodd⟩ := hodd
      have hz : S i = 0 := by
        rw [hS i hi, (Nat.not_even_iff_odd.mp hodd).neg_one_pow]
        ring
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
      exact dvd_zero _
    · have heven (i : C) (hi : i ≠ R) : Even (fiber M i).card :=
        not_not.mp (fun h => hodd ⟨i, hi, h⟩)
      have hsum : A.card = ∑ i : C, (fiber A i).card :=
        Finset.card_eq_sum_card_fiberwise (f := owner) (s := A) (t := Finset.univ)
          (fun v _ => Finset.mem_univ (owner v))
      have hcap (i : C) : (fiber A i).card ≤ 2*(k/2) := by
        have hle : (fiber A i).card ≤ k := calc
          _ ≤ i.val.toFinset.card := by
            apply Finset.card_le_card
            intro v hv
            have hvi : owner v = i := (Finset.mem_filter.mp hv).2
            exact List.mem_toFinset.mpr (hvi ▸ hown v)
          _ ≤ i.val.length := List.toFinset_card_le i.val
          _ ≤ k := hlen _ (hps i).1
        by_cases hk : k % 2 = 0
        · omega
        · obtain ⟨hm, htotal⟩ := hmarks hk
          have he (j : C) (hj : j ≠ R) : Even (fiber A j).card := hm ▸ heven j hj
          have he' : Even (∑ j ∈ (Finset.univ : Finset C).erase R, (fiber A j).card) := by
            rw [even_iff_two_dvd]
            exact Finset.dvd_sum (fun j hj => (he j (Finset.mem_erase.mp hj).1).two_dvd)
          -- The root part also has an even number of marks when all other parts do.
          have heR : Even (fiber A R).card := by
            rw [hsum, ← Finset.add_sum_erase Finset.univ (fun j : C => (fiber A j).card)
              (Finset.mem_univ R)] at htotal
            exact (Nat.even_add.mp htotal).mpr he'
          have hei : Even (fiber A i).card := by
            by_cases hi : i = R
            · rwa [hi]
            · exact he i hi
          rw [Nat.even_iff] at hei
          omega
      have hcard : b+1 ≤ Fintype.card C - 1 := by
        have hcount : A.card ≤ 2*(k/2)*Fintype.card C := calc
          A.card = ∑ i : C, (fiber A i).card := hsum
          _ ≤ ∑ _ : C, 2*(k/2) := Finset.sum_le_sum (fun i _ => hcap i)
          _ = 2*(k/2)*Fintype.card C := by simp [Nat.mul_comm]
        by_contra h
        have hle : Fintype.card C ≤ b+1 := by omega
        exact (not_le_of_gt hlarge) (hcount.trans (Nat.mul_le_mul_left _ hle))
      have hprod : (2 : ℤ)^(Fintype.card C - 1) ∣
          ∏ i ∈ (Finset.univ : Finset C).erase R, S i := by
        calc
          (2 : ℤ)^(Fintype.card C - 1) = ∏ _ ∈ (Finset.univ : Finset C).erase R, (2 : ℤ) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ R), Finset.card_univ]
          _ ∣ _ := by
            apply Finset.prod_dvd_prod_of_dvd
            intro i hi
            have hi' := (Finset.mem_erase.mp hi).1
            rw [hS i hi', (heven i hi').neg_one_pow]
            exact ⟨∏ v ∈ fiber M i, necessitySign (x₀ v), by ring⟩
      rw [← Finset.mul_prod_erase Finset.univ S (Finset.mem_univ R)]
      exact (pow_dvd_pow _ hcard).trans (dvd_mul_of_dvd_right hprod _)
  · have hzero : necessityScore (necessityWeight r M) G = 0 := by
      unfold necessityScore
      apply Finset.sum_eq_zero
      intro x hx
      exact (hex ⟨x, (Finset.mem_filter.mp hx).2⟩).elim
    rw [hzero]
    exact dvd_zero _

lemma necessity (n k a b : ℕ) (hn : 0 < n) (_hk : 2 ≤ k) (ha : 0 < a) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let V := Fin n
    let W := V → Fin 2
    let score := fun (f : W → ℤ) (G : SimpleGraph V) =>
      ((Finset.univ : Finset W).filter (fun x => ∀ u v, G.Adj u v → x u ≠ x v)).sum f
    let tests := fun (G : SimpleGraph V) =>
      ∃ parts : List (List V), parts.flatten.Nodup ∧
        (∀ u : V, u ∈ parts.flatten) ∧ (∀ p ∈ parts, p.length ≤ k) ∧
        ∀ u v, G.Adj u v ↔ ∃ p ∈ parts,
          (u,v) ∈ p.zip p.tail ∨ (v,u) ∈ p.zip p.tail
    (∀ f : W → ℤ,
      (∀ G : SimpleGraph V, tests G → (2 : ℤ)^(a+b) ∣ score f G) →
      ∀ G : SimpleGraph V, (2 : ℤ)^a ∣ score f G) →
        n ≤ 2*(k/2)*(b+1) + k % 2 := by
  classical
  change (∀ f : (Fin n → Fin 2) → ℤ,
    (∀ G, necessityTests k G → (2 : ℤ)^(a+b) ∣ necessityScore f G) →
    ∀ G, (2 : ℤ)^a ∣ necessityScore f G) → _
  intro h
  by_contra hnlarge
  let r : Fin n := ⟨0, hn⟩
  let A : Finset (Fin n) := if k % 2 = 1 ∧ n % 2 = 1 then Finset.univ.erase r else Finset.univ
  let M : Finset (Fin n) := if k % 2 = 0 then ∅ else A
  have hlarge : 2*(k/2)*(b+1) < A.card := by
    by_cases hkn : k % 2 = 1 ∧ n % 2 = 1
    · rw [show A = Finset.univ.erase r from ite_eq_left hkn,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      omega
    · rw [show A = Finset.univ from ite_eq_right hkn, Finset.card_univ, Fintype.card_fin]
      omega
  have hmarks (hk : k % 2 ≠ 0) : M = A ∧ Even A.card := by
    refine ⟨ite_eq_right hk, Nat.even_iff.mpr ?_⟩
    have hk' : k % 2 = 1 := by omega
    by_cases hkn : n % 2 = 1
    · rw [show A = Finset.univ.erase r from ite_eq_left ⟨hk', hkn⟩,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      omega
    · rw [show A = Finset.univ from ite_eq_right (fun h => hkn h.2), Finset.card_univ, Fintype.card_fin]
      omega
  exact necessity_star_score r M a ha
    (h _ (fun G hG => necessity_test_score ha r A M hlarge hmarks G hG) (necessityStar r))


open scoped BigOperators

private noncomputable def yesInt (P : Prop) : ℤ := by
  classical
  exact if P then 1 else 0

private lemma yesInt_of_iff {P Q : Prop} (h : P ↔ Q) : yesInt P = yesInt Q := by rw [h]

private lemma yesInt_product {α : Type*} (P : α → Prop) (l : List α) :
    (l.map (fun e => yesInt (P e))).prod = yesInt (∀ e ∈ l, P e) := by
  classical
  induction l with
  | nil => simp [yesInt]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.forall_mem_cons]
    by_cases ha : P a <;> by_cases hl : ∀ e ∈ l, P e <;> simp [yesInt,ha,hl]

private def endpoints {α : Type*} (pairs : List (α × α)) : List α :=
  pairs.flatMap (fun e => [e.1,e.2])

private noncomputable def setBit {α : Type*} (f : α → Fin 2) (δ : α) (i : Fin 2) : α → Fin 2 := by
  classical
  exact fun a => if a = δ then i else f a

private lemma endpoints_cons {α : Type*} (e : α × α) (es : List (α × α)) :
    endpoints (e::es) = e.1::e.2::endpoints es := rfl

private lemma endpoints_in {α : Type*} {es : List (α × α)} {e : α × α} (he : e ∈ es) :
    e.1 ∈ endpoints es ∧ e.2 ∈ endpoints es := by
  exact ⟨List.mem_flatMap.mpr ⟨e,he,by simp⟩, List.mem_flatMap.mpr ⟨e,he,by simp⟩⟩

private lemma prod_no_dummy {α : Type*} (f : α → Fin 2) (δ : α) (i : Fin 2)
    (es : List (α × α)) (hn : δ ∉ endpoints es) :
    (es.map (fun e => yesInt (setBit f δ i e.1 ≠ setBit f δ i e.2))).prod =
      (es.map (fun e => yesInt (e.1 = δ ∨ e.2 = δ ∨ f e.1 ≠ f e.2))).prod := by
  classical
  congr 1
  apply List.map_congr_left
  intro e he
  have h₁ : e.1 ≠ δ := fun h => hn (h ▸ (endpoints_in he).1)
  have h₂ : e.2 ≠ δ := fun h => hn (h ▸ (endpoints_in he).2)
  simp [setBit,h₁,h₂]

private lemma binary_sum_left (v : Fin 2) : yesInt (0 ≠ v) + yesInt (1 ≠ v) = 1 := by
  fin_cases v <;> norm_num [yesInt]

private lemma binary_sum_right (v : Fin 2) : yesInt (v ≠ 0) + yesInt (v ≠ 1) = 1 := by
  simpa only [ne_comm] using binary_sum_left v

private lemma prod_one_dummy {α : Type*} (f : α → Fin 2) (δ : α) (es : List (α × α))
    (hm : δ ∈ endpoints es) (hn : (endpoints es).Nodup) :
    (es.map (fun e => yesInt (setBit f δ 0 e.1 ≠ setBit f δ 0 e.2))).prod +
      (es.map (fun e => yesInt (setBit f δ 1 e.1 ≠ setBit f δ 1 e.2))).prod =
      (es.map (fun e => yesInt (e.1 = δ ∨ e.2 = δ ∨ f e.1 ≠ f e.2))).prod := by
  classical
  induction es with
  | nil => simp [endpoints] at hm
  | cons e es ih =>
    simp only [endpoints_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    simp only [List.map_cons, List.prod_cons]
    by_cases h₁ : e.1 = δ
    · have h₂ : e.2 ≠ δ := fun h₂ => hn.1.1 (h₁.trans h₂.symm)
      have ht : δ ∉ endpoints es := h₁ ▸ hn.1.2
      rw [prod_no_dummy f δ 0 es ht, prod_no_dummy f δ 1 es ht, ← add_mul]
      have hh : yesInt (e.1 = δ ∨ e.2 = δ ∨ f e.1 ≠ f e.2) = 1 := by simp [yesInt,h₁]
      rw [hh,one_mul]
      simp only [setBit, if_pos h₁, if_neg h₂, binary_sum_left, one_mul]
    · by_cases h₂ : e.2 = δ
      · have ht : δ ∉ endpoints es := h₂ ▸ hn.2.1
        rw [prod_no_dummy f δ 0 es ht, prod_no_dummy f δ 1 es ht, ← add_mul]
        have hh : yesInt (e.1 = δ ∨ e.2 = δ ∨ f e.1 ≠ f e.2) = 1 := by simp [yesInt,h₂]
        rw [hh,one_mul]
        simp only [setBit, if_neg h₁, if_pos h₂, binary_sum_right, one_mul]
      · have ht : δ ∈ endpoints es := by simpa [endpoints_cons, Ne.symm h₁, Ne.symm h₂] using hm
        have hbit (i : Fin 2) :
            setBit f δ i e.1 = f e.1 ∧ setBit f δ i e.2 = f e.2 := by
          simp [setBit,h₁,h₂]
        rw [(hbit 0).1,(hbit 0).2,(hbit 1).1,(hbit 1).2,← mul_add,ih ht hn.2.2]
        simp [h₁,h₂]

private lemma chain_bit_change {α : Type} (f g : α → Fin 2) (l : List α)
    (h : ∀ a ∈ l, f a = g a) :
    l.IsChain (fun u v => f u ≠ f v) ↔ l.IsChain (fun u v => g u ≠ g v) := by
  simp only [chain_iff_edges]
  constructor <;> intro hc e he
  · have hm := edgeEnds he
    rw [← h e.1 hm.1, ← h e.2 hm.2]
    exact hc e he
  · have hm := edgeEnds he
    rw [h e.1 hm.1, h e.2 hm.2]
    exact hc e he

private lemma append_dummy_sum {α : Type} (f : α → Fin 2) (δ : α) (l : List α)
    (hl : l ≠ []) (hδ : δ ∉ l) :
    yesInt ((l ++ [δ]).IsChain (fun u v => setBit f δ 0 u ≠ setBit f δ 0 v)) +
      yesInt ((l ++ [δ]).IsChain (fun u v => setBit f δ 1 u ≠ setBit f δ 1 v)) =
      yesInt (l.IsChain (fun u v => f u ≠ f v)) := by
  classical
  have heq (i : Fin 2) (a : α) (ha : a ∈ l) : setBit f δ i a = f a := by
    have : a ≠ δ := fun e => hδ (e ▸ ha)
    simp [setBit,this]
  have hlast : l.getLast? = some (l.getLast hl) := List.getLast?_eq_some_getLast hl
  have hlast' : l.getLast hl ≠ δ := fun h => hδ (h ▸ List.getLast_mem hl)
  have hchain (i : Fin 2) :
      (l ++ [δ]).IsChain (fun u v => setBit f δ i u ≠ setBit f δ i v) ↔
        l.IsChain (fun u v => f u ≠ f v) ∧ f (l.getLast hl) ≠ i := by
    rw [List.isChain_append, chain_bit_change _ _ _ (heq i)]
    simp [hlast,setBit,hlast']
  rw [yesInt_of_iff (hchain 0), yesInt_of_iff (hchain 1)]
  by_cases h : l.IsChain (fun u v => f u ≠ f v)
  · rw [yesInt_of_iff (and_iff_right h), yesInt_of_iff (and_iff_right h), binary_sum_right]
    simp [yesInt,h]
  · simp [h,yesInt]

private lemma list_sum_add {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l <;> simp_all [add_assoc, add_comm, add_left_comm]

private lemma matching_masked {α : Type} (f : α → Fin 2) (δ : α) (real source : List α)
    (d : ℕ) (hd : 0 < d) (hlen : source.length = 2*d)
    (hnd : source.Nodup) (hne : real ≠ []) (hδ : δ ∉ real)
    (hs : source = real ∨ source = real ++ [δ]) :
    ((matchingTerms source).map (fun term => term.1 *
        (term.2.map fun e => yesInt (e.1 = δ ∨ e.2 = δ ∨ f e.1 ≠ f e.2)).prod)).sum =
      (2:ℤ)^(d-1) * yesInt (real.IsChain (fun u v => f u ≠ f v)) := by
  classical
  have hev : Even source.length := ⟨d, by omega⟩
  let eval (i : Fin 2) (term : ℤ × List (α × α)) : ℤ := term.1 *
    (term.2.map fun e => yesInt (setBit f δ i e.1 ≠ setBit f δ i e.2)).prod
  have hmatch (i : Fin 2) :
      ((matchingTerms source).map (eval i)).sum =
        (2:ℤ)^(d-1) * yesInt (source.IsChain (fun u v => setBit f δ i u ≠ setBit f δ i v)) := by
    have he : (matchingTerms source).map (eval i) =
        (matchingTerms source).map (fun term => term.1 *
          (term.2.map fun e => if setBit f δ i e.1 ≠ setBit f δ i e.2 then (1:ℤ) else 0).prod) := by
      apply List.map_congr_left
      intro term hm
      unfold eval
      congr 2
      apply List.map_congr_left
      intro e he
      by_cases h : setBit f δ i e.1 ≠ setBit f δ i e.2 <;> simp [yesInt,h]
    rw [he,matchingTerms_sum _ _ d hlen hd]
    congr 1
    by_cases h : source.IsChain (fun u v => setBit f δ i u ≠ setBit f δ i v) <;> simp [yesInt,h]
  rcases hs with h | h
  · have ht : ((matchingTerms source).map (fun term => term.1 *
          (term.2.map fun e => yesInt (e.1 = δ ∨ e.2 = δ ∨ f e.1 ≠ f e.2)).prod)).sum =
        ((matchingTerms source).map (eval 0)).sum := by
      congr 1
      apply List.map_congr_left
      intro term hm
      have hep : (endpoints term.2).Perm source := matchingTerms_endpoints hev hm
      have hn' : δ ∉ endpoints term.2 := fun he => hδ (h ▸ hep.mem_iff.mp he)
      simp only [eval,prod_no_dummy _ _ _ _ hn']
    rw [ht,hmatch,h]
    congr 1
    apply yesInt_of_iff
    apply chain_bit_change
    intro a ha
    have : a ≠ δ := fun e => hδ (e ▸ ha)
    simp [setBit,this]
  · have ht : ((matchingTerms source).map (fun term => term.1 *
          (term.2.map fun e => yesInt (e.1 = δ ∨ e.2 = δ ∨ f e.1 ≠ f e.2)).prod)).sum =
        ((matchingTerms source).map (eval 0)).sum + ((matchingTerms source).map (eval 1)).sum := by
      rw [← list_sum_add]
      congr 1
      apply List.map_congr_left
      intro term hm
      have hep : (endpoints term.2).Perm source := matchingTerms_endpoints hev hm
      have hm' : δ ∈ endpoints term.2 := hep.mem_iff.mpr (by simp [h])
      simp only [eval,← mul_add, prod_one_dummy _ _ _ hm' (hep.nodup_iff.mpr hnd)]
    rw [ht,hmatch,hmatch,← mul_add,h,append_dummy_sum _ _ _ hne hδ]


open scoped BigOperators

private noncomputable def colorSum {V : Type} [Fintype V] [DecidableEq V]
    (f : (V → Fin 2) → ℤ) (P : (V → Fin 2) → Prop) : ℤ := by
  classical
  exact ∑ x, if P x then f x else 0

private def constDiff {V : Type} (w x : V → Fin 2) : Prop :=
  ∀ u v, x u - w u = x v - w v

private lemma pad_blocks {α : Type} (l : List α) (δ : α) (B : ℕ)
    (hlen : l.length ≤ 2*B) (hne : l ≠ []) (hnd : l.Nodup) (hδ : δ ∉ l) :
    ∃ (s : List α) (d : ℕ), (s = l ∨ s = l ++ [δ]) ∧ s.Nodup ∧ s.length = 2*d ∧ 0 < d ∧ d ≤ B := by
  by_cases he : Even l.length
  · obtain ⟨d,hd⟩ := he
    refine ⟨l,d,Or.inl rfl,hnd,by omega,?_ , by omega⟩
    have := List.length_pos_iff.mpr hne
    omega
  · let d := (l.length+1)/2
    have hf : l.length % 2 = 1 := by rw [Nat.even_iff] at he; omega
    have hh : (l ++ [δ]).Nodup := by
      simp [List.nodup_append,hnd]
      exact fun a ha e => hδ (e ▸ ha)
    refine ⟨l++[δ],d,Or.inr rfl,hh,?_,?_,?_⟩ <;>
      simp only [List.length_append,List.length_singleton,d] <;> omega

private lemma term_sum_exchange {V : Type} [Fintype V] [DecidableEq V] {α : Type*}
    (terms : List (ℤ × α)) (f : (V → Fin 2) → ℤ) (P : α → (V → Fin 2) → Prop) :
    (terms.map (fun t => t.1 * colorSum f (P t.2))).sum =
      ∑ x : V → Fin 2, (terms.map fun t => t.1 * (if P t.2 x then f x else 0)).sum := by
  classical
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,Finset.sum_add_distrib]
    congr 1
    unfold colorSum
    rw [Finset.mul_sum]

private lemma bounded_orbit {V : Type} [Fintype V] [DecidableEq V] (root : V)
    {f : (V → Fin 2) → ℤ} {a b k : ℕ} (hk : 2 ≤ k)
    (hf : ∀ G, boundedTest k G → (2:ℤ)^(a+b) ∣ properScore f G)
    (p : List V) (ps : List (List V)) (hn : (p::ps).flatten.Nodup)
    (hc : ∀ v : V, v ∈ (p::ps).flatten) (hm : (p::ps).length ≤ 2*(b+1))
    (hpne : p ≠ []) (hpl : p.length ≤ k/2+k%2) (hps : ∀ q ∈ ps, q ≠ [] ∧ q.length ≤ k/2)
    (w : V → Fin 2) : (2:ℤ)^a ∣ colorSum f (constDiff w) := by
  classical
  let real := blockTags 0 (p::ps)
  let δ : Fin 2 × List V := (0,[])
  have hne : ∀ q ∈ p::ps, q ≠ [] := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hpne
    · exact (hps _ hq).1
  have hmreal : ∀ t ∈ real, t.2 ∈ p::ps := by
    intro t ht
    rw [← blockTags_project 0 (p::ps)]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  have hδ : δ ∉ real := fun h => hne _ (hmreal δ h) rfl
  obtain ⟨s,d,hshape,hnd,hlen,hd,hdb⟩ := pad_blocks real δ (b+1)
    (by simpa only [real,blockTags_length] using hm) (by simp [real,blockTags])
    (tags_nodup_of_parts _ _ (nodup_nonempty_parts _ hn hne)) hδ
  have hev : Even s.length := ⟨d,by omega⟩
  have hproj : (s.map Prod.snd).Perm ([]::p::ps) ∨ (s.map Prod.snd).Perm (p::ps) := by
    rcases hshape with h | h
    · right; rw [h,show real.map Prod.snd = p::ps from blockTags_project _ _]
    · left
      rw [h,List.map_append,show real.map Prod.snd = p::ps from blockTags_project _ _]
      change ((p::ps) ++ [[]]).Perm ([]::p::ps)
      exact List.perm_append_comm
  have hflat : (s.map Prod.snd).flatten = (p::ps).flatten := by
    rcases hshape with h | h <;> simp [h,real,δ,blockTags_project]
  have hsmall : ∀ t ∈ s, t = (0,p) ∨ t.2 ∈ []::ps := by
    intro t ht
    have hh : t ∈ real ∨ t = δ := by
      rcases hshape with h | h <;> simp_all
    rcases hh with ht' | rfl
    · change t ∈ (0,p) :: blockTags 1 ps at ht'
      rcases List.mem_cons.mp ht' with h | h
      · exact Or.inl h
      · right
        apply List.mem_cons_of_mem
        rw [← blockTags_project 1 ps]
        exact List.mem_map.mpr ⟨t,h,rfl⟩
    · simp [δ]
  have hempty : ∀ t ∈ s, t.2 = [] ↔ t = δ := by
    intro t ht
    have hh : t ∈ real ∨ t = δ := by
      rcases hshape with h | h <;> simp_all
    constructor
    · intro h
      exact hh.elim (fun ht => (hne _ (hmreal _ ht) h).elim) id
    · rintro rfl; rfl
  let P (es : List ((Fin 2 × List V) × (Fin 2 × List V))) (x : V → Fin 2) :=
    ∀ q ∈ joinedPaths es, q.IsChain (fun u v => (x u.1 - w u.1) + u.2 = (x v.1 - w v.1) + v.2)
  have hscore : (2:ℤ)^(a+b) ∣ ((matchingTerms s).map (fun t => t.1 * colorSum f (P t.2))).sum := by
    apply List.dvd_sum
    intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    have hep : (endpoints t.2).Perm s := matchingTerms_endpoints hev ht
    have hpa : (untagPaths (joinedPaths t.2)).flatten.Perm (p::ps).flatten :=
      joined_flat_perm t.2 hep hflat
    have hK := joined_bound hk p ps hpl (fun q hq => (hps q hq).2) t.2 (hep.nodup_iff.mpr hnd)
      (fun e he => hsmall _ (hep.mem_iff.mp (endpoints_in he).1))
      (fun e he => hsmall _ (hep.mem_iff.mp (endpoints_in he).2))
    apply dvd_mul_of_dvd_right _ _
    have hh := bounded_tagged hf _ (hpa.nodup_iff.mpr hn) (fun v => hpa.mem_iff.mpr (hc v)) hK w
    unfold colorSum
    convert hh using 1
    apply Finset.sum_congr (by ext x; simp)
    intro x _
    by_cases h : P t.2 x <;> simp only [P] at h ⊢
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
  have hpoint (x : V → Fin 2) :
      ((matchingTerms s).map fun t => t.1 * (if P t.2 x then f x else 0)).sum =
        (2:ℤ)^(d-1) * (if constDiff w x then f x else 0) := by
    let z : V → Fin 2 := fun v => x v - w v
    let bits : Fin 2 × List V → Fin 2 := fun t => t.1 + z (t.2.headD root)
    let localOK : Prop := ∀ q ∈ p::ps, q.IsChain (fun u v => z u = z v)
    let good (e : (Fin 2 × List V) × (Fin 2 × List V)) : Prop :=
      e.1 = δ ∨ e.2 = δ ∨ bits e.1 ≠ bits e.2
    have hformula := matching_masked bits δ real s d hd hlen hnd (by simp [real,blockTags]) hδ hshape
    have ht (t : ℤ × List ((Fin 2 × List V) × (Fin 2 × List V))) (ht : t ∈ matchingTerms s) :
        P t.2 x ↔ localOK ∧ ∀ e ∈ t.2, good e := by
      have hep : (endpoints t.2).Perm s := matchingTerms_endpoints hev ht
      change (∀ q ∈ joinedPaths t.2, q.IsChain (fun u v => z u.1+u.2 = z v.1+v.2)) ↔ _
      rw [chain_joined z root t.2 hep hproj]
      apply and_congr_right
      intro _
      apply forall₂_congr
      intro e he
      simp only [good, edgeOK, bits,
        hempty _ (hep.mem_iff.mp (endpoints_in he).1), hempty _ (hep.mem_iff.mp (endpoints_in he).2)]
    have hglobal : (localOK ∧ real.IsChain (fun u v => bits u ≠ bits v)) ↔ constDiff w x := by
      change (localOK ∧ (blockTags 0 (p::ps)).IsChain (fun u v =>
        u.1+z (u.2.headD root) ≠ v.1+z (v.2.headD root))) ↔ _
      rw [tags_chain]
      exact global_norm z root (p::ps) hne hc
    by_cases hloc : localOK
    · have he : (matchingTerms s).map (fun t => t.1 * (if P t.2 x then f x else 0)) =
          (matchingTerms s).map (fun t => (t.1 * (t.2.map fun e => yesInt (good e)).prod) * f x) := by
        apply List.map_congr_left
        intro t ht'
        rw [yesInt_product]
        by_cases hgood : ∀ e ∈ t.2, good e
        · have hp' := (ht t ht').2 ⟨hloc,hgood⟩
          rw [if_pos hp']
          simp only [yesInt, if_pos hgood, mul_one]
        · have hp' : ¬ P t.2 x := fun h => hgood ((ht t ht').1 h).2
          rw [if_neg hp']
          simp only [yesInt, if_neg hgood, mul_zero, zero_mul]
      rw [he,List.sum_map_mul_right]
      change _ = _ at hformula
      rw [hformula]
      by_cases hh : real.IsChain (fun u v => bits u ≠ bits v)
      · have hg := hglobal.mp ⟨hloc,hh⟩
        simp [yesInt,hh,hg]
      · have hg : ¬constDiff w x := fun h => hh (hglobal.mpr h).2
        simp [yesInt,hh,hg]
    · have he : (matchingTerms s).map (fun t => t.1 * (if P t.2 x then f x else 0)) =
          (matchingTerms s).map (fun _ => (0:ℤ)) := by
        apply List.map_congr_left
        intro t ht'
        have ht'': ¬P t.2 x := fun h => hloc ((ht t ht').1 h).1
        simp [ht'']
      have hg : ¬constDiff w x := fun h => hloc (hglobal.mpr h).1
      rw [he]
      simp [hg]
  rw [term_sum_exchange] at hscore
  have hex :
      (∑ x : V → Fin 2, ((matchingTerms s).map fun t => t.1 * (if P t.2 x then f x else 0)).sum) =
        (2:ℤ)^(d-1) * colorSum f (constDiff w) := by
    unfold colorSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr (by ext x; simp)
    intro x _
    exact hpoint x
  have hscaled : (2:ℤ)^(a+b) ∣ (2:ℤ)^(d-1) * colorSum f (constDiff w) := by
    rw [←hex]
    convert hscore using 1
    apply Finset.sum_congr (by ext x; simp)
    intro x _
    congr 1
    apply List.map_congr_left
    intro t _
    by_cases h : P t.2 x
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
  have hpow : (2:ℤ)^(d-1) * (2:ℤ)^a ∣ (2:ℤ)^(d-1) * colorSum f (constDiff w) := by
    rw [← pow_add]
    exact (pow_dvd_pow _ (show d-1+a ≤ a+b by omega)).trans hscaled
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (2:ℤ) ≠ 0))).mp hpow

private lemma binary_switch (x y a b : Fin 2) : x-a = y-b ↔ x-y = a-b := by decide +revert
private lemma binary_sub_zero (x : Fin 2) : x-0 = x := by decide +revert
private lemma binary_sub_self (x : Fin 2) : x-x = 0 := by decide +revert
private lemma binary_sub_ne (x y t : Fin 2) : x-t ≠ y-t ↔ x ≠ y := by decide +revert

private lemma all_orbits {V : Type} [Fintype V] [DecidableEq V] (r : V) {D : ℤ}
    (f : (V → Fin 2) → ℤ) (G : SimpleGraph V)
    (hd : ∀ w, D ∣ colorSum f (constDiff w)) : D ∣ properScore f G := by
  classical
  let proper (x : V → Fin 2) := ∀ u v, G.Adj u v → x u ≠ x v
  let canon (x : V → Fin 2) : V → Fin 2 := fun v => x v - x r
  have hc (x : V → Fin 2) : proper (canon x) ↔ proper x := by
    simp only [proper,canon,binary_sub_ne]
  have hcanon (x w : V → Fin 2) (hw : w r = 0) : constDiff w x ↔ w = canon x := by
    constructor
    · intro h
      funext v
      simpa only [canon, hw,binary_sub_zero] using ((binary_switch _ _ _ _).mp (h v r)).symm
    · rintro rfl
      have hzero : ∀ v, x v - canon x v = x r := by
        intro v
        have h := (binary_switch (x v) (x r) (canon x v) (0:Fin 2)).2
          (by simp [canon,binary_sub_zero])
        simpa only [binary_sub_zero] using h
      exact fun u v => (hzero u).trans (hzero v).symm
  have h := Finset.dvd_sum (s := (Finset.univ : Finset (V → Fin 2)))
      (f := fun w => if w r = 0 ∧ proper w then colorSum f (constDiff w) else 0)
      (fun w _ => by split_ifs; exacts [hd w,dvd_zero D])
  have he (w : V → Fin 2) : (if w r = 0 ∧ proper w then colorSum f (constDiff w) else 0) =
      ∑ x : V → Fin 2, if (w r = 0 ∧ proper w) ∧ constDiff w x then f x else 0 := by
    by_cases hw : w r = 0 ∧ proper w <;> simp [hw,colorSum]
  simp_rw [he] at h
  rw [Finset.sum_comm] at h
  have hx (x : V → Fin 2) :
      (∑ w : V → Fin 2, if (w r = 0 ∧ proper w) ∧ constDiff w x then f x else 0) =
        if proper x then f x else 0 := by
    rw [Finset.sum_eq_single_of_mem (canon x) (Finset.mem_univ _)]; swap
    · intro w _ hw
      apply if_neg
      rintro ⟨⟨hr,_⟩,hc⟩
      exact hw ((hcanon x w hr).mp hc)
    have hzero : canon x r = 0 := binary_sub_self _
    simp [hzero,hc x,hcanon x _ hzero]
  simp_rw [hx] at h
  unfold properScore
  rw [Finset.sum_filter]
  convert h using 1
  apply Finset.sum_congr (by ext x; simp)
  intro x _
  by_cases hp : proper x <;> simp [proper] at hp ⊢ <;> simp [hp]

private lemma sufficiency (n k a b : ℕ) (hn : 0 < n) (hk : 2 ≤ k)
    (hbound : n ≤ 2*(k/2)*(b+1) + k%2) (f : (Fin n → Fin 2) → ℤ)
    (hf : ∀ G, boundedTest k G → (2:ℤ)^(a+b) ∣ properScore f G)
    (G : SimpleGraph (Fin n)) : (2:ℤ)^a ∣ properScore f G := by
  classical
  let r : Fin n := ⟨0,hn⟩
  let l := List.finRange n
  have hlen : l.length = n := List.length_finRange
  have hlne : l ≠ [] := by
    intro he
    simp [he] at hlen
    omega
  obtain ⟨p,ps,hflat,hm,hpne,hpl,hps⟩ := partition_blocks k b hk l hlne (by rwa [hlen])
  exact all_orbits r f G (fun w => bounded_orbit r hk hf p ps
    (hflat ▸ List.nodup_finRange n) (fun v => hflat ▸ List.mem_finRange v) hm hpne hpl hps w)

end PEqualNP.Outside.L_lib_3223

theorem PEqualNP.Outside.L_lib_3223 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k a b : Nat), 0 < n → 2 ≤ k → 0 < a →
  let V := Fin n
  let W := V → Fin 2
  let score := fun (f : W → ℤ) (G : SimpleGraph V) =>
    ((Finset.univ : Finset W).filter (fun x => ∀ u v, G.Adj u v → x u ≠ x v)).sum f
  let tests := fun (G : SimpleGraph V) =>
    ∃ parts : List (List V), parts.flatten.Nodup ∧
      (∀ u : V, u ∈ parts.flatten) ∧ (∀ p ∈ parts, p.length ≤ k) ∧
      ∀ u v, G.Adj u v ↔ ∃ p ∈ parts,
        (u,v) ∈ p.zip p.tail ∨ (v,u) ∈ p.zip p.tail
  (∀ f : W → ℤ,
    (∀ G : SimpleGraph V, tests G → (2 : ℤ)^(a+b) ∣ score f G) →
    ∀ G : SimpleGraph V, (2 : ℤ)^a ∣ score f G) ↔
      n ≤ 2*(k/2)*(b+1) + k % 2 := by
  dsimp only
  intro n k a b hn hk ha
  constructor
  · exact PEqualNP.Outside.L_lib_3223.necessity n k a b hn hk ha
  · intro hb
    exact PEqualNP.Outside.L_lib_3223.sufficiency n k a b hn hk hb
