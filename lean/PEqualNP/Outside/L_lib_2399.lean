import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2399_aux

open Relation
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def Arc (E : Finset (V × V)) (u v : V) : Prop := u ≠ v ∧ (u,v) ∈ E

def Count (E : Finset (V × V)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Equiv.Perm V)).filter
    (fun σ => ∀ i, (i, σ i) ∈ E)).card

def Reach (E : Finset (V × V)) := ReflTransGen (Arc E)

lemma arc_mem {E : Finset (V × V)} {a b : V} (h : Arc E a b) : (a,b) ∈ E := h.2

lemma reach_list {E : Finset (V × V)} {a b : V} (h : Reach E a b) :
    ∃ l : List V, l.Nodup ∧ l.IsChain (Arc E) ∧ l.head? = some a ∧ l.getLast? = some b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], by simp, by simp, rfl, rfl⟩
  | @head x y edge path ih =>
    obtain ⟨l, distinct, chain, first, last⟩ := ih
    by_cases hx : x ∈ l
    · obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hx
      refine ⟨l.drop i, distinct.sublist (List.drop_sublist _ _), chain.drop _, ?_, ?_⟩
      · rw [List.head?_drop, List.getElem?_eq_getElem hi, ei]
      · rw [List.getLast?_drop, if_neg]
        · exact last
        · omega
    · refine ⟨x :: l, List.nodup_cons.mpr ⟨hx,distinct⟩, ?_, rfl, ?_⟩
      · apply List.isChain_cons.mpr
        refine ⟨?_, chain⟩
        intro z hz
        rw [first] at hz
        have hzy : y = z := by simpa using hz
        exact hzy ▸ edge
      · cases l with
        | nil => simp at first
        | cons c rest => simpa using last

lemma count_lt_cell {E : Finset (V × V)} {u v : V}
    (hne : (u,v) ∉ E) : Count E < Count (insert (u,v) E) ↔
      ∃ σ : Equiv.Perm V, σ u = v ∧ ∀ x, (x, σ x) ∈ insert (u,v) E := by
  classical
  let old : Finset (Equiv.Perm V) := Finset.univ.filter (fun σ => ∀ i, (i, σ i) ∈ E)
  let new : Finset (Equiv.Perm V) := Finset.univ.filter (fun σ => ∀ i, (i, σ i) ∈ insert (u,v) E)
  change old.card < new.card ↔ _
  have incl : old ⊆ new := by
    intro σ hσ
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact fun i => Finset.mem_insert_of_mem ((Finset.mem_filter.mp hσ).2 i)
  constructor
  · intro h
    have hnot : ¬ new ⊆ old := fun incl' => (Nat.not_le_of_lt h) (Finset.card_le_card incl')
    obtain ⟨σ, inNew, outOld⟩ := Finset.not_subset.mp hnot
    have good := (Finset.mem_filter.mp inNew).2
    have bad : ¬ ∀ i, (i,σ i) ∈ E := fun hall => outOld (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hall⟩)
    push Not at bad
    obtain ⟨x,hx⟩ := bad
    have e := (Finset.mem_insert.mp (good x)).resolve_right hx
    have eq := Prod.mk.inj e
    exact ⟨σ, by rw [← eq.1]; exact eq.2, good⟩
  · rintro ⟨σ, eq, good⟩
    apply Finset.card_lt_card
    refine ⟨incl, ?_⟩
    intro reverse
    have oldOK := (Finset.mem_filter.mp (reverse (Finset.mem_filter.mpr ⟨Finset.mem_univ _,good⟩))).2 u
    exact hne (by simpa [eq] using oldOK)

lemma permutation_reach {E : Finset (V × V)} {u v : V} (σ : Equiv.Perm V)
    (eq : σ u = v) (well : ∀ x, (x, σ x) ∈ insert (u,v) E) : Reach E v u := by
  classical
  by_contra h
  let S : Finset V := Finset.univ.filter (Reach E v)
  have sub : S.image σ ⊆ S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have hx' := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_cases same : x = σ x
    · rwa [← same]
    have ex : x ≠ u := by
      rintro rfl
      exact h hx'
    obtain new | old := Finset.mem_insert.mp (well x)
    · exact (ex (Prod.mk.inj new).1).elim
    · exact hx'.tail ⟨same,old⟩
  have sameCard : (S.image σ).card = S.card := Finset.card_image_of_injective _ σ.injective
  have same : S.image σ = S := Finset.eq_of_subset_of_card_le sub (by omega)
  have inside : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ReflTransGen.refl⟩
  rw [← same] at inside
  obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp inside
  have ident : x = u := σ.injective (ex.trans eq.symm)
  subst x
  exact h (Finset.mem_filter.mp hx).2

lemma reach_permutation {E : Finset (V × V)} {u v : V}
    (diag : ∀ x, (x,x) ∈ E) (h : Reach E v u) :
    ∃ σ : Equiv.Perm V, σ u = v ∧ ∀ x, (x, σ x) ∈ insert (u,v) E := by
  obtain ⟨l, distinct, chain, first, last⟩ := reach_list h
  cases l with
  | nil => simp at first
  | cons top tail =>
    have topv : top = v := by simpa using first
    subst top
    have endu : (v :: tail).getLast (List.cons_ne_nil _ _) = u := by
      rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at last
      exact Option.some.inj last
    refine ⟨(v :: tail).formPerm, ?_, ?_⟩
    · rw [← endu, List.formPerm_apply_getLast]
    intro x
    by_cases hx : x ∈ v :: tail
    · obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.mp hx
      rw [← hx, List.formPerm_apply_getElem _ distinct]
      by_cases inner : i + 1 < (v :: tail).length
      · have good : ((v :: tail)[i], (v :: tail)[i + 1]) ∈ insert (u,v) E :=
          Finset.mem_insert.mpr (Or.inr (arc_mem (List.isChain_iff_getElem.mp chain i inner)))
        simpa only [Nat.mod_eq_of_lt inner] using good
      · have endi : i = tail.length := by
          simp only [List.length_cons] at hi inner
          omega
        subst i
        simp only [List.length_cons, Nat.mod_self, List.getElem_cons_zero]
        have hu : (v :: tail)[tail.length] = u := by
          rw [List.getElem_cons_length rfl, endu]
        rw [hu]
        exact Finset.mem_insert_self _ _
    · rw [List.formPerm_apply_of_notMem hx]
      exact Finset.mem_insert_of_mem (diag x)

lemma gain_iff_reach {E : Finset (V × V)} (diag : ∀ x, (x,x) ∈ E) {u v : V}
    (missing : (u,v) ∉ E) : Count E < Count (insert (u,v) E) ↔ Reach E v u := by
  rw [count_lt_cell missing]
  exact ⟨fun ⟨σ,hσ,good⟩ => permutation_reach σ hσ good, reach_permutation diag⟩

def Weak (E : Finset (V × V)) := ReflTransGen (fun a b => Arc E a b ∨ Arc E b a)

def Internal (E : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  E.filter fun p => p.1 ≠ p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S

lemma reach_closed {r : V → V → Prop} {a b : V} {S : Finset V}
    (start : a ∈ S) (edge : ∀ x ∈ S, ∀ y, r x y → y ∈ S)
    (h : ReflTransGen r a b) : b ∈ S := by
  induction h with
  | refl => exact start
  | tail path e ih => exact edge _ ih _ e

lemma reach_weak {E : Finset (V × V)} {a b : V} (h : Reach E a b) : Weak E a b := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail path e ih => exact ih.tail (Or.inl e)

lemma weak_symm {E : Finset (V × V)} {a b : V} (h : Weak E a b) : Weak E b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail path e ih => exact ReflTransGen.head (e.elim Or.inr Or.inl) ih

lemma internal_mono {E : Finset (V × V)} {S T : Finset V} (h : S ⊆ T) :
    Internal E S ⊆ Internal E T := by
  intro p hp
  obtain ⟨he,hn,ha,hb⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨he,hn,h ha,h hb⟩

lemma internal_singleton (E : Finset (V × V)) (x : V) : Internal E {x} = ∅ := by
  ext p
  rcases p with ⟨a,b⟩
  simp only [Internal,Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false]
  rintro ⟨_,hne,rfl,rfl⟩
  exact hne rfl

lemma crossing {E : Finset (V × V)} {W S : Finset V} (inside : W ⊆ S) (nonempty : W.Nonempty)
    (proper : W ≠ S) (conn : ∀ x ∈ S, ∀ y ∈ S, Weak E x y)
    (closed : ∀ x ∈ S, ∀ y, (Arc E x y ∨ Arc E y x) → y ∈ S) :
    ∃ a ∈ W, ∃ b ∈ S, b ∉ W ∧ (Arc E a b ∨ Arc E b a) := by
  obtain ⟨x,hx⟩ := nonempty
  have has : ¬ S ⊆ W := fun h => proper (Finset.Subset.antisymm inside h)
  obtain ⟨y,hy,hout⟩ := Finset.not_subset.mp has
  by_contra bad
  apply hout
  apply reach_closed hx _ (conn x (inside hx) y hy)
  intro a ha b hb
  by_contra hb'
  exact bad ⟨a,ha,b,closed a (inside ha) b hb,hb',hb⟩

lemma component_growth {E : Finset (V × V)} {W S : Finset V} (inside : W ⊆ S) (nonempty : W.Nonempty)
    (conn : ∀ x ∈ S, ∀ y ∈ S, Weak E x y)
    (closed : ∀ x ∈ S, ∀ y, (Arc E x y ∨ Arc E y x) → y ∈ S) :
    S.card + (Internal E W).card ≤ W.card + (Internal E S).card := by
  classical
  generalize hs : S.card - W.card = n
  induction n using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    by_cases eq : W = S
    · subst W
      exact le_rfl
    obtain ⟨a,ha,b,hb,hb',e⟩ := crossing inside nonempty eq conn closed
    let T := insert b W
    have oldToNew : W ⊆ T := fun _ hx => Finset.mem_insert_of_mem hx
    have newToFull : T ⊆ S := by
      intro x hx
      exact (Finset.mem_insert.mp hx).elim (fun ex => ex.symm ▸ hb) (fun hx => inside hx)
    have step : W.card + 1 = T.card := (Finset.card_insert_of_notMem hb').symm
    have grow : (Internal E W).card < (Internal E T).card := by
      apply Finset.card_lt_card
      refine ⟨internal_mono oldToNew,?_⟩
      intro undo
      rcases e with e | e
      · have enew : (a,b) ∈ Internal E T :=
          Finset.mem_filter.mpr ⟨e.2,e.1,oldToNew ha,Finset.mem_insert_self _ _⟩
        exact hb' ((Finset.mem_filter.mp (undo enew)).2.2.2)
      · have enew : (b,a) ∈ Internal E T :=
          Finset.mem_filter.mpr ⟨e.2,e.1,Finset.mem_insert_self _ _,oldToNew ha⟩
        exact hb' ((Finset.mem_filter.mp (undo enew)).2.2.1)
    have leCard : T.card ≤ S.card := Finset.card_le_card newToFull
    have decrease : S.card - T.card < n := by omega
    have more := ih (S.card - T.card) decrease newToFull (nonempty.mono oldToNew) rfl
    omega

lemma component_arc_count {E : Finset (V × V)} {S : Finset V} (hS : S.Nonempty)
    (conn : ∀ x ∈ S, ∀ y ∈ S, Weak E x y)
    (closed : ∀ x ∈ S, ∀ y, (Arc E x y ∨ Arc E y x) → y ∈ S) :
    S.card ≤ (Internal E S).card + 1 := by
  obtain ⟨v,hv⟩ := hS
  have base : ({v} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hv
  have grow := component_growth base (Finset.singleton_nonempty v) conn closed
  simp [internal_singleton] at grow
  omega

lemma sparse_antisymm {E : Finset (V × V)} (diag : ∀ x, (x,x) ∈ E) {S : Finset V}
    (conn : ∀ x ∈ S, ∀ y ∈ S, Weak E x y)
    (closed : ∀ x ∈ S, ∀ y, (Arc E x y ∨ Arc E y x) → y ∈ S)
    (sparse : S.card = (Internal E S).card + 1)
    {a b : V} (ha : a ∈ S) (ab : Reach E a b) (ba : Reach E b a) : a = b := by
  classical
  by_contra ne
  obtain ⟨v,ev,vb⟩ := (ReflTransGen.cases_head ab).resolve_left ne
  obtain ⟨σ, hσ, inserted⟩ := reach_permutation diag (vb.trans ba)
  have good : ∀ x, (x,σ x) ∈ E := by
    intro x
    have hx := inserted x
    rwa [Finset.insert_eq_of_mem ev.2] at hx
  let W := S.filter (fun x => σ x ≠ x)
  have hav : a ∈ W := Finset.mem_filter.mpr ⟨ha, by rw [hσ]; exact ev.1.symm⟩
  have inc : W ⊆ S := fun _ hx => (Finset.mem_filter.mp hx).1
  have growth := component_growth inc (⟨a,hav⟩ : W.Nonempty) conn closed
  have cover : (W.image (fun x => (x,σ x))) ⊆ Internal E W := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hxS,moves⟩ := Finset.mem_filter.mp hx
    have road : Arc E x (σ x) := ⟨moves.symm,good x⟩
    have dest : σ x ∈ W := Finset.mem_filter.mpr
      ⟨closed x hxS (σ x) (Or.inl road), fun eq => moves (σ.injective eq)⟩
    exact Finset.mem_filter.mpr ⟨road.2,road.1,hx,dest⟩
  have enough := Finset.card_le_card cover
  rw [Finset.card_image_of_injective W (fun _ _ h => (Prod.mk.inj h).1)] at enough
  omega

noncomputable def Gains (E : Finset (V × V)) (S : Finset V) : Finset (V × V) := by
  classical
  exact (S ×ˢ S).filter (fun p => p ∉ E ∧ Reach E p.2 p.1)

lemma gains_spec {E : Finset (V × V)} {S : Finset V} {a b : V} :
    (a,b) ∈ Gains E S ↔ a ∈ S ∧ b ∈ S ∧ (a,b) ∉ E ∧ Reach E b a := by
  simp [Gains, and_assoc]

lemma gains_ne {E : Finset (V × V)} (diag : ∀ x, (x,x) ∈ E) {S : Finset V} {a b : V}
    (h : (a,b) ∈ Gains E S) : a ≠ b := by
  rintro rfl
  exact (gains_spec.mp h).2.2.1 (diag a)

section Ordered
variable [LinearOrder V]

def lowerSlots (S : Finset V) : Finset (V × V) := (S ×ˢ S).filter (fun a => a.1 < a.2)

def sortPair (a : V × V) : V × V := if a.1 < a.2 then a else a.swap

lemma sorted_gains_subset {E : Finset (V × V)} (diag : ∀ x, (x,x) ∈ E) (S : Finset V) :
    (Gains E S).image sortPair ⊆ lowerSlots S := by
  intro pair hp
  obtain ⟨⟨a,b⟩,h,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨ha,hb,_,_⟩ := gains_spec.mp h
  rcases lt_or_gt_of_ne (gains_ne diag h) with hab | hab
  · simp [sortPair,lowerSlots,ha,hb,hab]
  · simp [sortPair,lowerSlots,ha,hb,hab,not_lt_of_gt hab]

lemma sorted_gains_card {E : Finset (V × V)} (diag : ∀ x, (x,x) ∈ E) (S : Finset V)
    (anti : ∀ a ∈ S, ∀ b ∈ S, Reach E a b → Reach E b a → a = b) :
    ((Gains E S).image sortPair).card = (Gains E S).card := by
  classical
  apply Finset.card_image_of_injOn
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq same
  have hn := gains_ne diag hp
  have hqne := gains_ne diag hq
  rcases gains_spec.mp hp with ⟨ha,hb,_,rp⟩
  rcases gains_spec.mp hq with ⟨hc,hd,_,rq⟩
  rcases lt_or_gt_of_ne hn with h1 | h1 <;> rcases lt_or_gt_of_ne hqne with h2 | h2
  · simpa [sortPair,h1,h2] using same
  · simp only [sortPair, Prod.fst, Prod.snd, if_pos h1, if_neg (not_lt_of_gt h2), Prod.swap_prod_mk, Prod.mk.injEq] at same
    rcases same with ⟨rfl,rfl⟩
    exact (hn (anti a ha b hb rq rp)).elim
  · simp only [sortPair, Prod.fst, Prod.snd, if_neg (not_lt_of_gt h1), if_pos h2, Prod.swap_prod_mk, Prod.mk.injEq] at same
    rcases same with ⟨rfl,rfl⟩
    exact (hn (anti a ha b hb rq rp)).elim
  · simpa [sortPair,not_lt_of_gt h1,not_lt_of_gt h2,Prod.mk.injEq,and_comm] using same

lemma sparse_gain_bound {E : Finset (V × V)} (diag : ∀ x, (x,x) ∈ E) (S : Finset V)
    (anti : ∀ a ∈ S, ∀ b ∈ S, Reach E a b → Reach E b a → a = b) :
    (Gains E S).card ≤ S.card.choose 2 := by
  have h := Finset.card_le_card (sorted_gains_subset diag S)
  rwa [sorted_gains_card diag S anti, lowerSlots, Finset.card_product_filter_lt] at h

lemma sparse_gain_total {E : Finset (V × V)} (diag : ∀ x, (x,x) ∈ E) (S : Finset V)
    (anti : ∀ a ∈ S, ∀ b ∈ S, Reach E a b → Reach E b a → a = b)
    (eq : (Gains E S).card = S.card.choose 2) :
    ∀ a ∈ S, ∀ b ∈ S, Reach E a b ∨ Reach E b a := by
  have surj : (Gains E S).image sortPair = lowerSlots S := by
    apply Finset.eq_of_subset_of_card_le (sorted_gains_subset diag S)
    rw [sorted_gains_card diag S anti, eq]
    exact le_of_eq ((Finset.card_product_filter_lt (s := S)))
  have ordered : ∀ a ∈ S, ∀ b ∈ S, a < b → Reach E a b ∨ Reach E b a := by
    intro a ha b hb hab
    have pair : (a,b) ∈ lowerSlots S := by simp [lowerSlots,ha,hb,hab]
    rw [← surj] at pair
    obtain ⟨⟨c,d⟩,good,eq⟩ := Finset.mem_image.mp pair
    have hreach := (gains_spec.mp good).2.2.2
    by_cases h : c < d
    · simp only [sortPair,Prod.fst,Prod.snd,if_pos h,Prod.mk.injEq] at eq
      rcases eq with ⟨rfl,rfl⟩
      exact Or.inr hreach
    · simp only [sortPair,Prod.fst,Prod.snd,if_neg h,Prod.swap_prod_mk,Prod.mk.injEq] at eq
      rcases eq with ⟨rfl,rfl⟩
      exact Or.inl hreach
  intro a ha b hb
  rcases lt_trichotomy a b with lt | rfl | gt
  · exact ordered a ha b hb lt
  · exact Or.inl ReflTransGen.refl
  · exact (ordered b hb a ha gt).symm
end Ordered

lemma internal_sub_offDiag {E : Finset (V × V)} {S : Finset V} : Internal E S ⊆ S.offDiag := by
  rintro ⟨a,b⟩ h
  have vals := (Finset.mem_filter.mp h).2
  exact Finset.mem_offDiag.mpr ⟨vals.2.1,vals.2.2,vals.1⟩

lemma gains_sub_remaining {E : Finset (V × V)} (diag : ∀ x, (x,x) ∈ E) {S : Finset V} :
    Gains E S ⊆ S.offDiag \ Internal E S := by
  rintro ⟨a,b⟩ h
  have vals := gains_spec.mp h
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_offDiag.mpr ⟨vals.1,vals.2.1,gains_ne diag h⟩,
    fun he => vals.2.2.1 (Finset.mem_filter.mp he).1⟩

lemma remaining_card (E : Finset (V × V)) (S : Finset V) :
    (S.offDiag \ Internal E S).card = S.card * (S.card - 1) - (Internal E S).card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr internal_sub_offDiag, Finset.offDiag_card]
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]

lemma internal_idem (E : Finset (V × V)) (S : Finset V) : Internal (Internal E S) S = Internal E S := by
  ext p
  simp only [Internal,Finset.mem_filter]
  tauto

lemma reach_restrict_forward {E : Finset (V × V)} {S : Finset V} {x y : V}
    (inside : x ∈ S) (closed : ∀ a ∈ S, ∀ b, Arc E a b → b ∈ S)
    (h : Reach E x y) : y ∈ S ∧ Reach (Internal E S) x y := by
  induction h with
  | refl => exact ⟨inside,ReflTransGen.refl⟩
  | tail before edge ih =>
    have inS := closed _ ih.1 _ edge
    exact ⟨inS,ih.2.tail ⟨edge.1,Finset.mem_filter.mpr ⟨edge.2,edge.1,ih.1,inS⟩⟩⟩

lemma reach_restrict_backward {E : Finset (V × V)} {S : Finset V} {x y : V}
    (inside : y ∈ S) (closed : ∀ b ∈ S, ∀ a, Arc E a b → a ∈ S)
    (h : Reach E x y) : x ∈ S ∧ Reach (Internal E S) x y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨inside,ReflTransGen.refl⟩
  | head edge after ih =>
    have inS := closed _ ih.1 _ edge
    exact ⟨inS,ReflTransGen.head ⟨edge.1,Finset.mem_filter.mpr ⟨edge.2,edge.1,inS,ih.1⟩⟩ ih.2⟩

lemma mul_pred_sub (k : ℕ) : k * (k-1) - k = k * (k-2) := by
  calc
    _ = k*(k-1)-k*1 := by simp
    _ = k*((k-1)-1) := (Nat.mul_sub_left_distrib _ _ _).symm
    _ = k*(k-2) := by congr 1

lemma mul_gt_add {a b : ℕ} (a2 : 2 ≤ a) (b3 : 3 ≤ b) : a+b < a*b := by
  have step := Nat.mul_le_mul_right (b-1) a2
  have e : a*(b-1)+a = a*b := by
    rw [← Nat.mul_succ]
    congr 1 <;> omega
  omega

lemma dense_gain_bound {E : Finset (V × V)} (diag : ∀ x, (x,x) ∈ E) (S : Finset V)
    (dense : S.card ≤ (Internal E S).card) :
    (Gains E S).card ≤ (Internal E S).card * ((Internal E S).card-2) := by
  have h := Finset.card_le_card (gains_sub_remaining diag (S:=S))
  rw [remaining_card] at h
  have hm := Nat.mul_le_mul dense (Nat.sub_le_sub_right dense 1)
  have step := Nat.sub_le_sub_right hm (Internal E S).card
  exact h.trans (step.trans (le_of_eq (mul_pred_sub _)))

lemma dense_gain_tight {E : Finset (V × V)} (diag : ∀ x, (x,x) ∈ E) (S : Finset V)
    (dense : S.card ≤ (Internal E S).card) (large : 5 ≤ (Internal E S).card)
    (eq : (Gains E S).card = (Internal E S).card * ((Internal E S).card-2)) :
    S.card = (Internal E S).card ∧ Gains E S = S.offDiag \ Internal E S := by
  have remaining := Finset.card_le_card (gains_sub_remaining diag (S:=S))
  rw [remaining_card,eq] at remaining
  obtain same : S.card = (Internal E S).card := by
    by_contra neq
    have lt : S.card < (Internal E S).card := by omega
    have hprod : S.card * (S.card-1) < (Internal E S).card * ((Internal E S).card-1) :=
      calc
        S.card * (S.card-1) ≤ S.card * ((Internal E S).card-1) := Nat.mul_le_mul_left _ (by omega)
        _ < (Internal E S).card * ((Internal E S).card-1) := Nat.mul_lt_mul_of_pos_right lt (by omega)
    let k := (Internal E S).card
    have bound : k*(k-1) = k*(k-2) + k := by
      have step : k-1 = (k-2)+1 := by omega
      rw [step,Nat.mul_add,Nat.mul_one]
    have pos : 0 < k*(k-2) := Nat.mul_pos (by omega) (by omega)
    change S.card * (S.card-1) < k*(k-1) at hprod
    change k*(k-2) ≤ S.card * (S.card-1) - k at remaining
    omega
  refine ⟨same,Finset.eq_of_subset_of_card_le (gains_sub_remaining diag) ?_⟩
  rw [remaining_card,same,eq,mul_pred_sub]

lemma dense_strong {E : Finset (V × V)} {S : Finset V} (vertices : 5 ≤ S.card)
    (edges : (Internal E S).card = S.card)
    (closed : ∀ x ∈ S, ∀ y, Arc E x y → y ∈ S)
    (full : Gains E S = S.offDiag \ Internal E S) :
    ∀ a ∈ S, ∀ b ∈ S, Reach E a b := by
  classical
  have requested : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a,b) ∉ E → Reach E b a := by
    intro a ha b hb ne missing
    have hx : (a,b) ∈ S.offDiag \ Internal E S := Finset.mem_sdiff.mpr
      ⟨Finset.mem_offDiag.mpr ⟨ha,hb,ne⟩, fun h => missing (Finset.mem_filter.mp h).1⟩
    rw [← full, gains_spec] at hx
    exact hx.2.2.2
  have comparable : ∀ a ∈ S, ∀ b ∈ S, Reach E a b ∨ Reach E b a := by
    intro a ha b hb
    by_cases he : a=b
    · subst b; left; exact ReflTransGen.refl
    by_cases h : (a,b) ∈ E
    · exact Or.inl (ReflTransGen.single ⟨he,h⟩)
    · exact Or.inr (requested a ha b hb he h)
  intro a ha b hb
  by_contra no
  let W := S.filter (Reach E a)
  let T := S \ W
  have subW : W ⊆ S := Finset.filter_subset _ _
  have subT : T ⊆ S := Finset.sdiff_subset
  have wPos : 0 < W.card := Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,ReflTransGen.refl⟩⟩
  have tPos : 0 < T.card := Finset.card_pos.mpr ⟨b,Finset.mem_sdiff.mpr ⟨hb,fun h => no (Finset.mem_filter.mp h).2⟩⟩
  have cards : T.card + W.card = S.card := Finset.card_sdiff_add_card_eq_card subW
  have wclosed : ∀ x ∈ W, ∀ y, Arc E x y → y ∈ W := by
    intro x hx y hxy
    exact Finset.mem_filter.mpr ⟨closed x (subW hx) y hxy,(Finset.mem_filter.mp hx).2.tail hxy⟩
  have tclosed : ∀ y ∈ T, ∀ x, x ∈ S → Arc E x y → x ∈ T := by
    intro y hy x hx e
    exact Finset.mem_sdiff.mpr ⟨hx,fun hx' => (Finset.mem_sdiff.mp hy).2 (wclosed x hx' y e)⟩
  have wsub : Internal E W ⊆ Internal E S := internal_mono subW
  have tsub : Internal E T ⊆ Internal E S := internal_mono subT
  have cross : T ×ˢ W ⊆ Internal E S := by
    rintro ⟨x,y⟩ he
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp he
    have hneq : x ≠ y := fun heq => (Finset.mem_sdiff.mp hx).2 (heq.symm ▸ hy)
    have hmem : (x,y) ∈ E := by
      by_contra missing
      have yx := requested x (subT hx) y (subW hy) hneq missing
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr
        ⟨subT hx,(Finset.mem_filter.mp hy).2.trans yx⟩)
    exact Finset.mem_filter.mpr ⟨hmem,hneq,subT hx,subW hy⟩
  have notBoth : ¬ (2 ≤ T.card ∧ 2 ≤ W.card) := by
    rintro ⟨t2,w2⟩
    have cc := Finset.card_le_card cross
    rw [Finset.card_product,edges] at cc
    have h3 : 3 ≤ T.card ∨ 3 ≤ W.card := by omega
    rcases h3 with ht3 | hw3
    · have h := mul_gt_add w2 ht3
      rw [Nat.add_comm,Nat.mul_comm] at h
      omega
    · have h := mul_gt_add t2 hw3
      omega
  have countW : W.card ≤ (Internal E W).card + 1 := by
    have conn : ∀ x ∈ W, ∀ y ∈ W, Weak (Internal E W) x y := by
      intro x hx y hy
      rcases comparable x (subW hx) y (subW hy) with xy | yx
      · exact reach_weak (reach_restrict_forward hx wclosed xy).2
      · exact weak_symm (reach_weak (reach_restrict_forward hy wclosed yx).2)
    simpa only [internal_idem] using component_arc_count (Finset.card_pos.mp wPos) conn
      (fun x hx y h => h.elim (fun h => (Finset.mem_filter.mp h.2).2.2.2)
        (fun h => (Finset.mem_filter.mp h.2).2.2.1))
  have countT : T.card ≤ (Internal E T).card + 1 := by
    let F := Internal E S
    have back : ∀ y ∈ T, ∀ x, Arc F x y → x ∈ T := by
      intro y hy x edge
      obtain ⟨actual,_,inS,_⟩ := Finset.mem_filter.mp edge.2
      exact tclosed y hy x inS ⟨edge.1,actual⟩
    have conn : ∀ x ∈ T, ∀ y ∈ T, Weak (Internal F T) x y := by
      intro x hx y hy
      rcases comparable x (subT hx) y (subT hy) with xy | yx
      · exact reach_weak (reach_restrict_backward hy back (reach_restrict_forward (subT hx) closed xy).2).2
      · exact weak_symm (reach_weak (reach_restrict_backward hx back (reach_restrict_forward (subT hy) closed yx).2).2)
    have nested : Internal (Internal F T) T = Internal E T := by
      rw [internal_idem]
      ext e
      simp only [F, Internal,Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,subT h.2.2.1,subT h.2.2.2⟩,h.2⟩⟩
    rw [← nested]
    exact component_arc_count (Finset.card_pos.mp tPos) conn
      (fun x hx y h => h.elim (fun h => (Finset.mem_filter.mp h.2).2.2.2)
        (fun h => (Finset.mem_filter.mp h.2).2.2.1))
  have crossW : Disjoint (T ×ˢ W) (Internal E W) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ h h'
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp h).1).2 ((Finset.mem_filter.mp h').2.2.1)
  have crossT : Disjoint (T ×ˢ W) (Internal E T) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ h h'
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h').2.2.2).2 (Finset.mem_product.mp h).2
  have budget (U : Finset (V × V)) (sub : U ⊆ Internal E S) (sep : Disjoint (T ×ˢ W) U) :
      T.card * W.card + U.card ≤ S.card := by
    rw [← Finset.card_product,← Finset.card_union_of_disjoint sep,← edges]
    exact Finset.card_le_card (Finset.union_subset cross sub)
  by_cases one : T.card = 1
  · have exceed := budget _ wsub crossW
    rw [one,Nat.one_mul] at exceed
    omega
  · have ww : W.card = 1 := by omega
    have exceed := budget _ tsub crossT
    rw [ww,Nat.mul_one] at exceed
    omega

section Partition
variable [LinearOrder V]

noncomputable def block (E : Finset (V × V)) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (Weak E x)

lemma block_spec {E : Finset (V × V)} {x z : V} : z ∈ block E x ↔ Weak E x z := by
  simp [block]

noncomputable def root (E : Finset (V × V)) (x : V) : V :=
  (block E x).min' ⟨x,block_spec.mpr ReflTransGen.refl⟩

lemma root_iff {E : Finset (V × V)} {x y : V} : root E x = root E y ↔ Weak E x y := by
  constructor
  · intro eq
    have wx : Weak E x (root E x) := block_spec.mp (Finset.min'_mem _ _)
    have wy : Weak E y (root E y) := block_spec.mp (Finset.min'_mem _ _)
    rw [eq] at wx
    exact wx.trans (weak_symm wy)
  · intro weak
    have same : block E x = block E y := by
      ext z
      exact block_spec.trans ((Iff.intro (fun xz => (weak_symm weak).trans xz)
        (fun yz => weak.trans yz)).trans block_spec.symm)
    have hx : root E x ∈ block E x := Finset.min'_mem _ _
    have hy : root E y ∈ block E y := Finset.min'_mem _ _
    exact le_antisymm (Finset.min'_le _ _ (same.symm ▸ hy)) (Finset.min'_le _ _ (same ▸ hx))

noncomputable def part (E : Finset (V × V)) (i : V) : Finset V :=
  Finset.univ.filter (fun x => root E x = i)

lemma part_spec {E : Finset (V × V)} {i x : V} : x ∈ part E i ↔ root E x = i := by simp [part]

lemma part_connected {E : Finset (V × V)} (i : V) : ∀ x ∈ part E i, ∀ y ∈ part E i, Weak E x y := by
  intro x hx y hy
  exact root_iff.mp ((part_spec.mp hx).trans (part_spec.mp hy).symm)

lemma part_closed {E : Finset (V × V)} (i : V) : ∀ x ∈ part E i, ∀ y, (Arc E x y ∨ Arc E y x) → y ∈ part E i := by
  intro x hx y edge
  exact part_spec.mpr ((root_iff.mpr (ReflTransGen.single edge)).symm.trans (part_spec.mp hx))

lemma sum_internal (E : Finset (V × V)) :
    ∑ i : V, (Internal E (part E i)).card = (Internal E Finset.univ).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => root E p.1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext p
  rcases p with ⟨a,b⟩
  simp only [Internal,Finset.mem_filter,Finset.mem_univ,true_and,and_true,part_spec]
  constructor
  · exact fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.1⟩
  · rintro ⟨⟨arc,ne⟩,rootA⟩
    have rootB : root E a = root E b := root_iff.mpr (ReflTransGen.single (Or.inl ⟨ne,arc⟩))
    exact ⟨arc,ne,rootA,rootB.symm.trans rootA⟩

lemma sum_gains (E : Finset (V × V)) :
    ∑ i : V, (Gains E (part E i)).card = (Gains E Finset.univ).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => root E p.1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext p
  rcases p with ⟨a,b⟩
  simp only [Finset.mem_filter,gains_spec,Finset.mem_univ,true_and,and_true,part_spec]
  constructor
  · exact fun h => ⟨⟨h.2.2.1,h.2.2.2⟩,h.1⟩
  · rintro ⟨⟨missing, reach⟩,rootA⟩
    have rootB := root_iff.mpr (reach_weak reach)
    exact ⟨rootA,rootB.trans rootA,missing,reach⟩

lemma two_choose (t : ℕ) : 2 * (t+1).choose 2 = t * (t+1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have step : (t+1+1).choose 2 = (t+1).choose 2 + (t+1) := by
      rw [Nat.choose_succ_succ]
      simp [Nat.add_comm]
    change 2 * (t+1+1).choose 2 = (t+1)*(t+1+1)
    rw [step,Nat.mul_add,ih]
    ring

def coefficient (t : ℕ) := max (t+1) (2*(t-2))

def optimum (t : ℕ) := max ((t+1).choose 2) (t*(t-2))

lemma twice_optimum (t : ℕ) : 2 * optimum t = t * coefficient t := by
  unfold optimum coefficient
  rw [mul_max, mul_max, two_choose]
  congr 1
  ring

lemma coefficient_strict {d t : ℕ} (lt : d < t) : coefficient d < coefficient t := by
  unfold coefficient
  apply max_lt_iff.mpr
  constructor
  · exact lt_of_lt_of_le (by omega) (le_max_left _ _)
  · by_cases small : d ≤ 2
    · exact lt_of_lt_of_le (by omega) (le_max_left _ _)
    · exact lt_of_lt_of_le (by omega) (le_max_right _ _)

lemma component_bound {E : Finset (V × V)} (diag : ∀ x, (x,x) ∈ E) (i : V) :
    (Gains E (part E i)).card ≤ optimum (Internal E (part E i)).card := by
  by_cases empty : (part E i).Nonempty
  · have count := component_arc_count empty (part_connected i) (part_closed i)
    by_cases sparse : (part E i).card = (Internal E (part E i)).card + 1
    · have sortBound := sparse_gain_bound diag (part E i)
        (fun a ha b _ ab ba => sparse_antisymm diag (part_connected i) (part_closed i) sparse ha ab ba)
      rw [sparse] at sortBound
      exact sortBound.trans (le_max_left _ _)
    · have dense : (part E i).card ≤ (Internal E (part E i)).card := by omega
      exact (dense_gain_bound diag (part E i) dense).trans (le_max_right _ _)
  · have eq : part E i = ∅ := Finset.not_nonempty_iff_eq_empty.mp empty
    rw [eq]; simp [Gains,optimum]

lemma only_one_component {E : Finset (V × V)} (diag : ∀ x, (x,x) ∈ E) {t : ℕ} (positive : 0 < t)
    (edges : (Internal E Finset.univ).card = t)
    (tight : (Gains E Finset.univ).card = optimum t) :
    ∃ i : V, Internal E (part E i) = Internal E Finset.univ := by
  classical
  let d := fun i : V => (Internal E (part E i)).card
  let g := fun i : V => (Gains E (part E i)).card
  have ds : ∑ i, d i = t := (sum_internal E).trans edges
  have gs : ∑ i, g i = optimum t := (sum_gains E).trans tight
  have somePos : ∃ i, 0 < d i := by
    by_contra h
    push Not at h
    have zero : ∀ i, d i = 0 := fun i => by have := h i; omega
    simp [zero] at ds
    omega
  obtain ⟨i,ip⟩ := somePos
  have leAll : ∀ j, d j ≤ t := fun j => ds ▸ Finset.single_le_sum (fun k _ => Nat.zero_le (d k)) (Finset.mem_univ j)
  have tightCard : d i = t := by
    by_contra nee
    have cmp (j : V) : 2 * g j ≤ d j * coefficient t := by
      calc
        2 * g j ≤ 2 * optimum (d j) := Nat.mul_le_mul_left _ (component_bound diag j)
        _ = d j * coefficient (d j) := twice_optimum _
        _ ≤ d j * coefficient t := Nat.mul_le_mul_left _ (by
          rcases eq_or_lt_of_le (leAll j) with h | h
          · rw [h]
          · exact (coefficient_strict h).le)
    have strict : 2*g i < d i * coefficient t := by
      calc
        2*g i ≤ 2*optimum (d i) := Nat.mul_le_mul_left _ (component_bound diag i)
        _ = d i * coefficient (d i) := twice_optimum _
        _ < d i * coefficient t := Nat.mul_lt_mul_of_pos_left
          (coefficient_strict (lt_of_le_of_ne (leAll i) nee)) ip
    have bad := Finset.sum_lt_sum (fun j _ => cmp j) ⟨i, Finset.mem_univ _, strict⟩
    rw [← Finset.mul_sum,gs, ← Finset.sum_mul,ds,twice_optimum] at bad
    exact (lt_irrefl _ bad)
  refine ⟨i,Finset.eq_of_subset_of_card_le (internal_mono (Finset.subset_univ _)) ?_⟩
  rw [edges]
  exact (show t ≤ d i by omega)
end Partition

lemma exists_listing_perm {n : ℕ} (l : List (Fin n)) (nd : l.Nodup) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i (hi : i < l.length), (σ l[i]).val = i := by
  classical
  let unused := (Finset.univ : Finset (Fin n)) \ l.toFinset
  let full := l ++ unused.toList
  have clean : full.Nodup := List.nodup_append.mpr ⟨nd,Finset.nodup_toList _,by
    intro x hx y hy hxy
    subst y
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).2 (List.mem_toFinset.mpr hx)⟩
  have covers : ∀ x : Fin n, x ∈ full := by
    intro x
    by_cases h : x ∈ l
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (Finset.mem_toList.mpr
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using h⟩))
  have hset : full.toFinset = Finset.univ := by
    ext x
    simp [covers x]
  have length : full.length = n := by
    rw [← List.toFinset_card_of_nodup clean,hset,Finset.card_univ,Fintype.card_fin]
  let f (i : Fin n) := full.get ⟨i.val, by rw [length]; exact i.isLt⟩
  have one : Function.Injective f := by
    intro i j eq
    have h := clean.injective_get eq
    exact Fin.ext (congrArg (fun v : Fin full.length => v.val) h)
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp (covers y)
    have lt : i < n := length ▸ hi
    exact ⟨⟨i,lt⟩,eq⟩
  let e := Equiv.ofBijective f ⟨one,onto⟩
  refine ⟨e.symm,?_⟩
  intro i hi
  have hab : i < full.length := by simp [full]; omega
  have eq : e ⟨i,length ▸ hab⟩ = l[i] := List.getElem_append_left hi
  rw [← eq,e.symm_apply_apply]

lemma index_arcs_shape {n k : ℕ} {E : Finset (Fin n × Fin n)} (diag : ∀ x, (x,x) ∈ E)
    (edges : (Internal E Finset.univ).card = k) (l : List (Fin n)) (nd : l.Nodup)
    (next : Fin k → ℕ) (hfirst : k ≤ l.length)
    (hnext : ∀ i, next i < l.length)
    (arcs : ∀ i : Fin k, Arc E (l.get ⟨i.val,lt_of_lt_of_le i.isLt hfirst⟩) (l.get ⟨next i,hnext i⟩)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a b, (a,b) ∈ E ↔
      a=b ∨ ∃ i : Fin k, (σ a).val=i.val ∧ (σ b).val=next i := by
  classical
  let p (i : Fin k) := (l.get ⟨i.val,lt_of_lt_of_le i.isLt hfirst⟩, l.get ⟨next i,hnext i⟩)
  have one : Function.Injective p := by
    intro i j eq
    have it := nd.injective_get (congrArg Prod.fst eq)
    exact Fin.ext (congrArg (fun v : Fin l.length => v.val) it)
  have sub : (Finset.univ.image p) ⊆ Internal E Finset.univ := by
    intro pair hpair
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpair
    exact Finset.mem_filter.mpr ⟨(arcs i).2,(arcs i).1,Finset.mem_univ _,Finset.mem_univ _⟩
  have same : Finset.univ.image p = Internal E Finset.univ := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_image_of_injective _ one,Finset.card_univ,Fintype.card_fin,edges]
  obtain ⟨σ, indexed⟩ := exists_listing_perm l nd
  refine ⟨σ,?_⟩
  intro a b
  constructor
  · intro edge
    by_cases h : a=b
    · exact Or.inl h
    have m : (a,b) ∈ Internal E Finset.univ := Finset.mem_filter.mpr ⟨edge,h,Finset.mem_univ _,Finset.mem_univ _⟩
    rw [← same] at m
    obtain ⟨i,_,ei⟩ := Finset.mem_image.mp m
    obtain ⟨ea, eb⟩ := Prod.mk.inj ei
    exact Or.inr ⟨i,ea ▸ indexed i.val _,eb ▸ indexed (next i) _⟩
  · rintro (rfl | ⟨i, ai, bi⟩)
    · exact diag a
    have ea : l.get ⟨i.val,lt_of_lt_of_le i.isLt hfirst⟩ = a :=
      σ.injective (Fin.ext ((indexed i.val (lt_of_lt_of_le i.isLt hfirst)).trans ai.symm))
    have eb : l.get ⟨next i,hnext i⟩ = b :=
      σ.injective (Fin.ext ((indexed (next i) (hnext i)).trans bi.symm))
    exact ea ▸ eb ▸ (arcs i).2

lemma sorted_chain {E : Finset (V × V)} {S : Finset V}
    (closed : ∀ a ∈ S, ∀ b, Arc E a b → b ∈ S)
    (total : ∀ a ∈ S, ∀ b ∈ S, Reach E a b ∨ Reach E b a)
    (anti : ∀ a ∈ S, ∀ b ∈ S, Reach E a b → Reach E b a → a=b) :
    ∃ l : List V, l.Nodup ∧ l.length = S.card ∧ l.IsChain (Arc E) := by
  classical
  let r : {x // x ∈ S} → {x // x ∈ S} → Prop := fun a b => Reach E a.val b.val
  letI : IsTrans {x // x ∈ S} r := ⟨fun _ _ _ xy yz => xy.trans yz⟩
  letI : Std.Antisymm r := ⟨fun a b xy yx => Subtype.ext (anti a.val a.property b.val b.property xy yx)⟩
  letI : Std.Total r := ⟨fun a b => total a.val a.property b.val b.property⟩
  let l := (Finset.univ : Finset {x // x ∈ S}).sort r
  have nd : l.Nodup := Finset.sort_nodup _ r
  have ordered : l.Pairwise r := Finset.pairwise_sort _ r
  have pos (i j : ℕ) (hi : i < l.length) (hj : j < l.length) (h : i<j) :
      Reach E l[i].val l[j].val := List.pairwise_iff_getElem.mp ordered i j hi hj h
  have reflect (i j : ℕ) (hi : i < l.length) (hj : j < l.length)
      (h : Reach E l[i].val l[j].val) : i ≤ j := by
    by_contra! hji
    have eq : l[i] = l[j] := Subtype.ext (anti _ l[i].property _ l[j].property h (pos j i hj hi hji))
    have e := nd.getElem_inj_iff.mp eq
    omega
  refine ⟨l.map Subtype.val,nd.map Subtype.val_injective,?_,?_⟩
  · simp [l]
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have ne : l[i].val ≠ l[i+1].val := by
      intro eq
      have q := nd.getElem_inj_iff.mp (show l[i] = l[i+1] from Subtype.ext eq)
      omega
    obtain ⟨c, ac, cb⟩ := (ReflTransGen.cases_head (pos i (i+1) (by omega) hi (by omega))).resolve_left ne
    let c' : {x // x ∈ S} := ⟨c,closed _ l[i].property c ac⟩
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp (show c' ∈ l by simp [l])
    have ej : l[j].val=c := congrArg Subtype.val e
    have ij := reflect i j (by omega) hj (by rw [ej]; exact ReflTransGen.single ac)
    have ji := reflect j (i+1) hj hi (by rwa [ej])
    have jn : i ≠ j := by
      intro same
      subst j
      exact ac.1 ej
    have last : j=i+1 := by omega
    subst j
    simpa only [ej] using ac

lemma chain_inside {E : Finset (V × V)} {S : Finset V} (closed : ∀ a ∈ S, ∀ b, Arc E a b → b ∈ S)
    (l : List V) (chain : l.IsChain (Arc E)) (first : ∀ x ∈ l.head?, x ∈ S) : ∀ x ∈ l, x ∈ S := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ∈ S := first a (by simp)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact ha
    · obtain ⟨next, tail⟩ := List.isChain_cons.mp chain
      exact ih tail (fun y hy => closed a ha y (next y hy)) x rest

lemma cycle_listing {E : Finset (V × V)} {S : Finset V} (large : 2 ≤ S.card)
    (edges : (Internal E S).card = S.card)
    (closed : ∀ a ∈ S, ∀ b, Arc E a b → b ∈ S)
    (strong : ∀ a ∈ S, ∀ b ∈ S, Reach E a b) :
    ∃ l : List V, l.Nodup ∧ l.length = S.card ∧ l.IsChain (Arc E) ∧
      ∃ a b, l.head? = some a ∧ l.getLast? = some b ∧ Arc E b a := by
  classical
  have another : ∀ a : V, ∃ b ∈ S, b ≠ a := by
    intro a
    have bad : ¬ S ⊆ {a} := by
      intro sub
      have bound := Finset.card_le_card sub
      simp at bound
      omega
    obtain ⟨b,hb,nb⟩ := Finset.not_subset.mp bad
    exact ⟨b,hb,by simpa using nb⟩
  have step : ∀ a : {x // x∈S}, ∃ b, Arc E a.val b := by
    intro a
    obtain ⟨b,hb,ne⟩ := another a.val
    obtain ⟨c,hc,_⟩ := (ReflTransGen.cases_head (strong _ a.property b hb)).resolve_left ne.symm
    exact ⟨c,hc⟩
  choose next nextEdge using step
  let pairs (a : {x // x∈S}) := (a.val,next a)
  have unique : Function.Injective pairs := fun _ _ eq => Subtype.ext (congrArg Prod.fst eq)
  have sub : Finset.univ.image pairs ⊆ Internal E S := by
    intro pair hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
    have edge := nextEdge a
    exact Finset.mem_filter.mpr ⟨edge.2,edge.1,a.property,closed _ a.property _ edge⟩
  have same : Finset.univ.image pairs = Internal E S := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_image_of_injective _ unique, Finset.card_univ,edges]
    simp
  have only (a b c : V) (ha : a∈S) (ab : Arc E a b) (ac : Arc E a c) : b=c := by
    have bb : (a,b) ∈ Internal E S := Finset.mem_filter.mpr ⟨ab.2,ab.1,ha,closed a ha b ab⟩
    have cc : (a,c) ∈ Internal E S := Finset.mem_filter.mpr ⟨ac.2,ac.1,ha,closed a ha c ac⟩
    rw [← same] at bb cc
    obtain ⟨x,_,ex⟩ := Finset.mem_image.mp bb
    obtain ⟨y,_,ey⟩ := Finset.mem_image.mp cc
    obtain ⟨xa,xb⟩ := Prod.mk.inj ex
    obtain ⟨ya,yc⟩ := Prod.mk.inj ey
    have xy : x=y := Subtype.ext (xa.trans ya.symm)
    exact xb.symm.trans (xy ▸ yc)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨z,hz,ne⟩ := another a
  obtain ⟨b,zb,ba⟩ := (ReflTransGen.cases_tail (strong z hz a ha)).resolve_left ne.symm
  have hb := reach_closed hz closed zb
  obtain ⟨l,nd,chain,first,last⟩ := reach_list (strong a ha b hb)
  have ins : ∀ x∈l, x∈S := chain_inside closed l chain (by simpa [first] using ha)
  have stops : ∀ x ∈ l.toFinset, ∀ y, Arc E x y → y ∈ l.toFinset := by
    intro x hx y xy
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    by_cases inside : i+1 < l.length
    · have edge : Arc E l[i] l[i+1] := List.isChain_iff_getElem.mp chain i inside
      have val := only x y l[i+1] (ins x (List.mem_toFinset.mp hx)) xy (eq ▸ edge)
      exact List.mem_toFinset.mpr (val.symm ▸ List.getElem_mem inside)
    · have ef : l[i]? = some b := by
        have eqi : l.length-1=i := by omega
        rwa [List.getLast?_eq_getElem?,eqi] at last
      rw [List.getElem?_eq_getElem hi,eq,Option.some.injEq] at ef
      have val := only x y a (ins x (List.mem_toFinset.mp hx)) xy (ef.symm ▸ ba)
      have mema := List.mem_of_mem_head? (show a ∈ l.head? by rw [first]; simp)
      exact List.mem_toFinset.mpr (val.symm ▸ mema)
  have mema := List.mem_toFinset.mpr (List.mem_of_mem_head? (show a ∈ l.head? by rw [first]; simp))
  have all : l.toFinset = S := by
    ext x
    exact ⟨fun h => ins x (List.mem_toFinset.mp h), fun hx => reach_closed mema stops (strong a ha x hx)⟩
  exact ⟨l,nd,by rw [← List.toFinset_card_of_nodup nd,all],chain,a,b,first,last,ba⟩

def PathShape {n : ℕ} (E : Finset (Fin n × Fin n)) (t : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n,
    (i,j) ∈ E ↔ i = j ∨ ((σ i).val < t ∧ (σ j).val = (σ i).val+1)

def CycleShape {n : ℕ} (E : Finset (Fin n × Fin n)) (t : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n,
    (i,j) ∈ E ↔ i = j ∨ ((σ i).val < t ∧ (σ j).val = ((σ i).val+1) % t)

lemma arc_count {n t : ℕ} {E : Finset (Fin n × Fin n)} (diag : ∀ x, (x,x) ∈ E)
    (card : E.card = n+t) : (Internal E Finset.univ).card = t := by
  classical
  let D := (Finset.univ : Finset (Fin n)).image (fun x => (x,x))
  have d : D.card=n := by
    rw [Finset.card_image_of_injective _ (fun _ _ eq => (Prod.mk.inj eq).1),Finset.card_univ,Fintype.card_fin]
  have disj : Disjoint (Internal E Finset.univ) D := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ h h'
    obtain ⟨z,_,eq⟩ := Finset.mem_image.mp h'
    have ⟨hz,hw⟩ := Prod.mk.inj eq
    exact (Finset.mem_filter.mp h).2.1 (hz.symm.trans hw)
  have cover : Internal E Finset.univ ∪ D = E := by
    ext pair
    rcases pair with ⟨x,y⟩
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_filter.mp h).1
      · obtain ⟨z,_,eq⟩ := Finset.mem_image.mp h
        exact eq ▸ diag z
    · intro h
      by_cases eq : x=y
      · subst y
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,eq,Finset.mem_univ _,Finset.mem_univ _⟩)
  have done := Finset.card_union_of_disjoint disj
  rw [cover,card,d] at done
  omega

lemma nontrivial_reach_in {E : Finset (V × V)} {S : Finset V}
    (cover : ∀ x y, Arc E x y → x∈S ∧ y∈S) {a b : V} (ne : a≠b) (h : Reach E a b) :
    a∈S ∧ b∈S := by
  obtain ⟨v,av,_⟩ := (ReflTransGen.cases_head h).resolve_left ne
  obtain ⟨w,_,wb⟩ := (ReflTransGen.cases_tail h).resolve_left ne.symm
  exact ⟨(cover _ _ av).1,(cover _ _ wb).2⟩

lemma gains_local {E : Finset (V × V)} (diag : ∀ x, (x,x) ∈ E) {S : Finset V}
    (cover : ∀ x y, Arc E x y → x∈S ∧ y∈S) : Gains E S = Gains E Finset.univ := by
  ext pair
  rcases pair with ⟨a,b⟩
  constructor
  · intro h
    obtain ⟨_,_,missing,reach⟩ := gains_spec.mp h
    exact gains_spec.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,missing,reach⟩
  · intro h
    obtain ⟨_,_,missing,reach⟩ := gains_spec.mp h
    have inS := nontrivial_reach_in cover (gains_ne diag h).symm reach
    exact gains_spec.mpr ⟨inS.2,inS.1,missing,reach⟩

def initial (n k : ℕ) (hk : k ≤ n) : Finset (Fin n) := (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk)

lemma mem_initial {n k : ℕ} {hk : k ≤ n} {a : Fin n} : a ∈ initial n k hk ↔ a.val < k := by
  constructor
  · intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
    rw [← eq]
    exact i.isLt
  · intro h
    exact Finset.mem_map.mpr ⟨⟨a.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩

lemma initial_card {n k : ℕ} (hk : k ≤ n) : (initial n k hk).card = k := by simp [initial]

lemma upstream {n k : ℕ} {E : Finset (Fin n × Fin n)} (σ : Equiv.Perm (Fin n))
    (advance : ∀ i (h : i+1 < n), i+1 < k →
      Arc E (σ.symm ⟨i,by omega⟩) (σ.symm ⟨i+1,h⟩)) :
    ∀ i j (hi : i<n) (hj : j<n), i ≤ j → j < k →
      Reach E (σ.symm ⟨i,hi⟩) (σ.symm ⟨j,hj⟩) := by
  intro i j
  induction j with
  | zero =>
    intro hi hj le hk
    have h : i=0 := by omega
    subst i
    exact ReflTransGen.refl
  | succ j ih =>
    intro hi hj le hk
    by_cases eq : i=j+1
    · subst i
      exact ReflTransGen.refl
    · have a := ih hi (by omega) (by omega) (by omega)
      exact a.tail (advance j (by omega) (by omega))

lemma path_gain_count {n t : ℕ} {E : Finset (Fin n × Fin n)} (diag : ∀ x, (x,x) ∈ E)
    (cap : t<n) (shape : PathShape E t) : (Gains E Finset.univ).card = (t+1).choose 2 := by
  classical
  obtain ⟨σ,pattern⟩ := shape
  have ar (a b : Fin n) (e : Arc E a b) :
      (σ a).val < t ∧ (σ b).val = (σ a).val+1 := ((pattern a b).mp e.2).resolve_left e.1
  have advance : ∀ i (h : i+1 < n), i+1 < t+1 →
      Arc E (σ.symm ⟨i,by omega⟩) (σ.symm ⟨i+1,h⟩) := by
    intro i h lt
    constructor
    · intro eq
      have e : i = i+1 := congrArg (fun x : Fin n => x.val) (σ.symm.injective eq)
      omega
    · exact (pattern _ _).mpr (Or.inr (by simp; omega))
  have inc {a b : Fin n} (h : Reach E a b) : (σ a).val ≤ (σ b).val := by
    induction h with
    | refl => exact le_rfl
    | tail hs e ih => have edge := ar _ _ e; omega
  have form (a b : Fin n) : (a,b) ∈ Gains E Finset.univ ↔
      (σ b).val < (σ a).val ∧ (σ a).val < t+1 := by
    constructor
    · intro h
      have ne := gains_ne diag h
      have r := (gains_spec.mp h).2.2.2
      have e : (σ b).val ≠ (σ a).val := fun bad => ne (σ.injective (Fin.ext bad)).symm
      obtain ⟨w,_,edge⟩ := (ReflTransGen.cases_tail r).resolve_left ne
      have last := ar w a edge
      exact ⟨lt_of_le_of_ne (inc r) e,by omega⟩
    · rintro ⟨lt,within⟩
      have missing : (a,b) ∉ E := by
        intro edge
        rcases (pattern a b).mp edge with eq | ⟨_,bad⟩
        · subst b; omega
        · omega
      have r := upstream σ advance (σ b).val (σ a).val (σ b).isLt (σ a).isLt lt.le within
      exact gains_spec.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,missing,by simpa using r⟩
  let F := initial n (t+1) (by omega)
  have bij := Finset.card_equiv ((Equiv.prodComm (Fin n) (Fin n)).trans (Equiv.prodCongr σ σ))
    (s := Gains E Finset.univ) (t := lowerSlots F) (by
      rintro ⟨a,b⟩
      simp only [Equiv.trans_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,Equiv.prodCongr_apply]
      rw [form]
      simp only [lowerSlots,F,Finset.mem_filter,Finset.mem_product,mem_initial,Fin.lt_def]
      change ((σ b).val < (σ a).val ∧ (σ a).val < t+1) ↔
        (((σ b).val < t+1 ∧ (σ a).val < t+1) ∧ (σ b).val < (σ a).val)
      omega)
  rw [bij,lowerSlots,Finset.card_product_filter_lt,initial_card]

lemma cycle_gain_count {n t : ℕ} {E : Finset (Fin n × Fin n)} (diag : ∀ x, (x,x) ∈ E)
    (pos : 0<t) (cap : t<n) (edges : (Internal E Finset.univ).card=t)
    (shape : CycleShape E t) : (Gains E Finset.univ).card = t*(t-2) := by
  classical
  obtain ⟨σ,pattern⟩ := shape
  let F := (Finset.univ : Finset (Fin n)).filter (fun x => (σ x).val < t)
  have member : ∀ x : Fin n, x ∈ F ↔ (σ x).val < t := fun x => by simp [F]
  have verts : F.card = t := by
    have count := Finset.card_equiv σ (s:=F) (t:=initial n t cap.le) (fun x => (member x).trans mem_initial.symm)
    exact count.trans (initial_card _)
  have endpoints : ∀ a b : Fin n, Arc E a b → a ∈ F ∧ b ∈ F := by
    intro a b e
    obtain ⟨ha,hb⟩ := ((pattern a b).mp e.2).resolve_left e.1
    exact ⟨(member a).mpr ha,(member b).mpr (hb ▸ Nat.mod_lt _ pos)⟩
  have same : Internal E F = Internal E Finset.univ := by
    ext p
    rcases p with ⟨a,b⟩
    constructor
    · apply internal_mono (Finset.subset_univ _)
    · intro h
      obtain ⟨e,ne,_,_⟩ := Finset.mem_filter.mp h
      obtain ⟨ina,inb⟩ := endpoints a b ⟨ne,e⟩
      exact Finset.mem_filter.mpr ⟨e,ne,ina,inb⟩
  have advance : ∀ i (h : i+1<n), i+1<t →
      Arc E (σ.symm ⟨i,by omega⟩) (σ.symm ⟨i+1,h⟩) := by
    intro i h lt
    constructor
    · intro eq
      have e : i = i+1 := congrArg (fun x : Fin n => x.val) (σ.symm.injective eq)
      omega
    · exact (pattern _ _).mpr (Or.inr (by simp [Nat.mod_eq_of_lt lt]; omega))
  have strong : ∀ a ∈ F, ∀ b ∈ F, Reach E a b := by
    intro a ha b hb
    have ha := (member a).mp ha
    have hb := (member b).mp hb
    by_cases ord : (σ a).val ≤ (σ b).val
    · simpa using upstream σ advance (σ a).val (σ b).val (σ a).isLt (σ b).isLt ord hb
    · let last : Fin n := ⟨t-1,by omega⟩
      let first : Fin n := ⟨0,by omega⟩
      have wrapped : Arc E (σ.symm last) (σ.symm first) := by
        have t2 : 2≤t := by omega
        constructor
        · intro eq
          have e := congrArg Fin.val (σ.symm.injective eq)
          simp [last,first] at e
          omega
        · refine (pattern _ _).mpr (Or.inr ?_)
          have ht : t-1+1=t := by omega
          simp [last,first,ht]
          omega
      have r1 : Reach E a (σ.symm last) := by
        simpa [last] using upstream σ advance (σ a).val (t-1) (σ a).isLt (by omega) (by omega) (by omega)
      have r2 : Reach E (σ.symm first) b := by
        simpa [first] using upstream σ advance 0 (σ b).val (by omega) (σ b).isLt (by omega) hb
      exact (r1.tail wrapped).trans r2
  have full : Gains E F = F.offDiag \ Internal E F := by
    apply Finset.Subset.antisymm (gains_sub_remaining diag)
    rintro ⟨a,b⟩ h
    have ⟨left,right⟩ := Finset.mem_sdiff.mp h
    have ⟨ha,hb,ne⟩ := Finset.mem_offDiag.mp left
    have absent : (a,b) ∉ E := fun e => right (Finset.mem_filter.mpr ⟨e,ne,ha,hb⟩)
    exact gains_spec.mpr ⟨ha,hb,absent,strong b hb a ha⟩
  rw [← gains_local diag endpoints,full,remaining_card,verts,same,edges,mul_pred_sub]

lemma path_vs_cycle (t : ℕ) (pos : 0<t) :
    ((t+1).choose 2 ≤ t*(t-2) ↔ 5≤t) ∧
    (t*(t-2) ≤ (t+1).choose 2 ↔ t≤5) := by
  have doubled := two_choose t
  have mul2 : 2*(t*(t-2)) = t*(2*(t-2)) := by ring
  have p (a b : ℕ) : t*a ≤ t*b ↔ a≤b := by
    constructor
    · intro h
      by_contra! no
      exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left no pos)) h
    · exact Nat.mul_le_mul_left t
  constructor
  · calc
      _ ↔ 2*(t+1).choose 2 ≤ 2*(t*(t-2)) := by omega
      _ ↔ t+1 ≤ 2*(t-2) := by rw [doubled,mul2,p]
      _ ↔ 5≤t := by omega
  · calc
      _ ↔ 2*(t*(t-2)) ≤ 2*(t+1).choose 2 := by omega
      _ ↔ 2*(t-2) ≤ t+1 := by rw [doubled,mul2,p]
      _ ↔ t≤5 := by omega

lemma path_of_tight {n t : ℕ} {E : Finset (Fin n × Fin n)} (diag : ∀ x, (x,x) ∈ E)
    {S : Finset (Fin n)} (hS : S.card=t+1)
    (edges : (Internal E Finset.univ).card=t)
    (closed : ∀ x∈S,∀ y, Arc E x y → y∈S)
    (total : ∀ a∈S,∀ b∈S, Reach E a b ∨ Reach E b a)
    (anti : ∀ a∈S,∀ b∈S, Reach E a b → Reach E b a → a=b) : PathShape E t := by
  obtain ⟨l,nd,len,chain⟩ := sorted_chain closed total anti
  rw [hS] at len
  obtain ⟨σ,sh⟩ := index_arcs_shape diag edges l nd (fun i=>i.val+1) (by omega)
    (by intro i; have := i.isLt; omega)
    (by intro i; have lim : i.val+1<l.length := by have := i.isLt; omega
        exact List.isChain_iff_getElem.mp chain i.val lim)
  refine ⟨σ,?_⟩
  intro a b
  rw [sh]
  constructor
  · exact fun h => h.imp_right (fun ⟨i,h1,h2⟩ => ⟨h1 ▸ i.isLt, by omega⟩)
  · exact fun h => h.imp_right (fun ⟨h1,h2⟩ => ⟨⟨(σ a).val,h1⟩,rfl,h2⟩)

lemma cycle_of_tight {n t : ℕ} {E : Finset (Fin n × Fin n)} (diag : ∀ x, (x,x) ∈ E)
    {S : Finset (Fin n)} (hS : S.card=t) (pos : 2≤t)
    (edgesS : (Internal E S).card=t) (edges : (Internal E Finset.univ).card=t)
    (closed : ∀ x∈S,∀ y, Arc E x y → y∈S)
    (strong : ∀ a∈S,∀ b∈S, Reach E a b) : CycleShape E t := by
  obtain ⟨l,nd,len,chain,a,b,first,last,close⟩ := cycle_listing (by omega) (by omega) closed strong
  rw [hS] at len
  have close1 : l[0]'(by omega) = a := by
    have eq := first
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at eq
    exact eq
  have close2 : l[t-1]'(by omega) = b := by
    have eq := last
    rw [List.getLast?_eq_getElem?,len,List.getElem?_eq_getElem (by omega),Option.some.injEq] at eq
    exact eq
  have next (i : Fin t) : (i.val+1)%t < l.length := by
    rw [len]
    exact Nat.mod_lt _ (by omega)
  have ar (i : Fin t) : Arc E (l.get ⟨i.val,by omega⟩) (l.get ⟨(i.val+1)%t,next i⟩) := by
    by_cases inner : i.val+1<t
    · have arc := List.isChain_iff_getElem.mp chain i.val (by omega : i.val+1<l.length)
      simpa only [List.get_eq_getElem,Nat.mod_eq_of_lt inner] using arc
    · have idx : i.val=t-1 := by have := i.isLt; omega
      have endmod : (i.val+1)%t=0 := by rw [show i.val+1=t by omega,Nat.mod_self]
      rw [idx] at endmod
      simpa only [List.get_eq_getElem,idx,endmod,close1,close2] using close
  obtain ⟨σ,sh⟩ := index_arcs_shape diag edges l nd (fun i=>(i.val+1)%t) (by omega) next ar
  refine ⟨σ,?_⟩
  intro a b
  rw [sh]
  constructor
  · exact fun h => h.imp_right (fun ⟨i,h1,h2⟩ => ⟨h1 ▸ i.isLt,by simpa only [h1] using h2⟩)
  · exact fun h => h.imp_right (fun ⟨h1,h2⟩ => ⟨⟨(σ a).val,h1⟩,rfl,h2⟩)

lemma all_shapes {n t : ℕ} {E : Finset (Fin n × Fin n)} (diag : ∀ x, (x,x) ∈ E)
    (size : E.card=n+t) (pos : 0<t) (cap : t<n) :
    (Gains E Finset.univ).card = optimum t ↔
      (t≤5 ∧ PathShape E t) ∨ (5≤t ∧ CycleShape E t) := by
  classical
  have edges := arc_count diag size
  obtain ⟨cycleLe,pathLe⟩ := path_vs_cycle t pos
  constructor
  · intro target
    obtain ⟨i,partAll⟩ := only_one_component diag pos edges target
    let S := part E i
    have hs : (Internal E S).card=t := congrArg Finset.card partAll |>.trans edges
    have allArcs : ∀ a b, Arc E a b → a∈S ∧ b∈S := by
      intro a b e
      have pair : (a,b) ∈ Internal E Finset.univ :=
        Finset.mem_filter.mpr ⟨e.2,e.1,Finset.mem_univ _,Finset.mem_univ _⟩
      rw [← partAll] at pair
      exact (Finset.mem_filter.mp pair).2.2
    have tight : (Gains E S).card = optimum t := by rw [gains_local diag allArcs,target]
    have closed : ∀ a∈S,∀ b, Arc E a b → b∈S := fun a _ b e => (allArcs a b e).2
    have existsVertex : S.Nonempty := by
      by_contra h
      have empty := Finset.not_nonempty_iff_eq_empty.mp h
      simp [empty,Internal] at hs
      omega
    have budget := component_arc_count existsVertex (part_connected i) (part_closed i)
    by_cases sparse : S.card=t+1
    · have sparse' : S.card = (Internal E S).card+1 := by rw [sparse,hs]
      have anti : ∀ a∈S,∀ b∈S, Reach E a b → Reach E b a → a=b :=
        fun a ha b _ => sparse_antisymm diag (part_connected i) (part_closed i) sparse' ha
      have upper := sparse_gain_bound diag S anti
      rw [tight,sparse] at upper
      have x : t*(t-2) ≤ (t+1).choose 2 := (le_max_right _ _).trans upper
      have exactGain : (Gains E S).card = S.card.choose 2 := by
        rw [tight,sparse,optimum,max_eq_left x]
      have total := sparse_gain_total diag S anti exactGain
      exact Or.inl ⟨pathLe.mp x,path_of_tight diag sparse edges closed total anti⟩
    · have dense : S.card ≤ (Internal E S).card := by omega
      have upper := dense_gain_bound diag S dense
      rw [tight,hs] at upper
      have x : (t+1).choose 2 ≤ t*(t-2) := (le_max_left _ _).trans upper
      have lg := cycleLe.mp x
      have gx : (Gains E S).card = (Internal E S).card*((Internal E S).card-2) := by
        rw [tight,hs,optimum,max_eq_right x]
      obtain ⟨card,full⟩ := dense_gain_tight diag S dense (by omega) gx
      have strong := dense_strong (by omega) card.symm closed full
      exact Or.inr ⟨lg,cycle_of_tight diag (card.trans hs) (by omega) hs edges closed strong⟩
  · rintro (⟨small,path⟩ | ⟨big,cycle⟩)
    · rw [path_gain_count diag cap path,optimum,max_eq_left (pathLe.mpr small)]
    · rw [cycle_gain_count diag pos cap edges cycle,optimum,max_eq_right (cycleLe.mpr big)]

end
end PEqualNP.Outside.L_lib_2399_aux


open PEqualNP.Outside.L_lib_2399_aux in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem PEqualNP.Outside.L_lib_2399 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n t : Nat, 0 < t → t < n →
  let V := Fin n
  let count := fun B : Finset (V × V) =>
    ((Finset.univ : Finset (Equiv.Perm V)).filter (fun σ => ∀ i, (i, σ i) ∈ B)).card
  ∀ E : Finset (V × V), (∀ i, (i,i) ∈ E) → E.card = n+t →
    let gains := ((Finset.univ : Finset (V × V)).filter
      (fun e => e ∉ E ∧ count E < count (insert e E))).card
    let pathShape := ∃ σ : Equiv.Perm V, ∀ i j : V,
      (i,j) ∈ E ↔ i = j ∨ ((σ i).val < t ∧ (σ j).val = (σ i).val+1)
    let cycleShape := ∃ σ : Equiv.Perm V, ∀ i j : V,
      (i,j) ∈ E ↔ i = j ∨ ((σ i).val < t ∧ (σ j).val = ((σ i).val+1) % t)
    gains = max ((t+1).choose 2) (t*(t-2)) ↔
      (t ≤ 5 ∧ pathShape) ∨ (5 ≤ t ∧ cycleShape)) := by
  classical
  intro n t positive cap V boardCount E diag size gains pathShape cycleShape
  have countEq (B : Finset (Fin n × Fin n)) : boardCount B = Count B := by
    unfold boardCount Count
    exact congrArg Finset.card (Finset.ext fun σ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl)
  have effective (a b : V) (missing : (a,b) ∉ E) :
      boardCount E < boardCount (insert (a,b) E) ↔ Reach E b a :=
    (Iff.of_eq (congrArg₂ (fun x y : ℕ => x < y) (countEq E) (countEq (insert (a,b) E)))).trans
      (gain_iff_reach diag missing)
  have equalGains : gains = (Gains E Finset.univ).card := by
    unfold gains
    refine congrArg Finset.card (Finset.ext ?_)
    rintro ⟨a,b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, gains_spec]
    have insertEq : @insert (V × V) (Finset (V × V))
        (@Finset.instInsert (V × V) (fun x y => Classical.propDecidable (x=y))) (a,b) E = insert (a,b) E := by
      ext e
      simp only [Finset.mem_insert]
    rw [insertEq]
    exact and_congr_right (effective a b)
  have translate : (gains = max ((t+1).choose 2) (t*(t-2))) ↔ (Gains E Finset.univ).card = optimum t :=
    ⟨fun h => equalGains ▸ h, fun h => equalGains.symm ▸ h⟩
  exact translate.trans (all_shapes diag size positive cap)
