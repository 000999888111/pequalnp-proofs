import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_712.Bridge

open Relation Classical

abbrev Walk (E : ℕ → ℕ → Prop) := Relation.ReflTransGen E

theorem walk_le {E : ℕ → ℕ → Prop} (dec : ∀ {i j}, E i j → j < i)
    {i j : ℕ} (w : Walk E i j) : j ≤ i := by
  induction w with
  | refl => exact Nat.le_refl _
  | tail _ e ih => exact (Nat.le_of_lt (dec e)).trans ih

theorem walk_sub {E E' : ℕ → ℕ → Prop} (sub : ∀ {i j}, E i j → E' i j)
    {i j : ℕ} (w : Walk E i j) : Walk E' i j := by
  induction w with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (sub e)
end PEqualNP.Outside.L_pcx_712.Bridge
open PEqualNP.Outside.L_pcx_712.Bridge PEqualNP.ProofComplexity

namespace PEqualNP.Outside.L_pcx_712.Graph

abbrev ClauseMap (V : Type) := Nat → LinClause V
abbrev Parents := Nat → List Nat

def Rule {V : Type} [DecidableEq V] (F : Set (LinClause V))
    (C : ClauseMap V) (P : Parents) (i : Nat) : Prop :=
    (P i = [] ∧ C i ∈ F) ∨
    (∃ j < i, P i = [j] ∧ (∀ a, LinClauseSat a (C j) → LinClauseSat a (C i))) ∨
    (∃ j < i, ∃ k < i, P i = [j, k] ∧ IsLinResolvent (C j) (C k) (C i))

def Encoded {V : Type} [DecidableEq V] (F : Set (LinClause V))
    (C : ClauseMap V) (P : Parents) (lines : List (LinClause V)) : Prop :=
  (∀ i < lines.length, Rule F C P i) ∧
  (∀ D, D ∈ lines ↔ ∃ i < lines.length, C i = D)

theorem rule_congr {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C D : ClauseMap V} {P Q : Parents} {i : Nat}
    (same : ∀ j ≤ i, D j = C j) (parents : Q i = P i)
    (h : Rule F C P i) : Rule F D Q i := by
  rw [Rule, parents, same i le_rfl]
  rcases h with h | ⟨j, ji, e, weak⟩ | ⟨j, ji, k, ki, e, res⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨j, ji, e, by simpa only [same _ ji.le] using weak⟩)
  · exact Or.inr (Or.inr ⟨j, ji, k, ki, e, by simpa only [same _ ji.le, same _ ki.le] using res⟩)

theorem extend {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {π : List (LinClause V)} {C : ClauseMap V} {P : Parents} (enc : Encoded F C P π)
    (D : LinClause V) (q : List Nat)
    (hr : Rule F (Function.update C π.length D) (Function.update P π.length q) π.length) :
    Encoded F (Function.update C π.length D) (Function.update P π.length q) (D :: π) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have ib : i ≤ π.length := Nat.lt_succ_iff.1 (by simpa only [List.length_cons] using hi)
    rcases eq_or_lt_of_le ib with rfl | lt
    · exact hr
    · refine rule_congr (fun j ji => Function.update_of_ne (ne_of_lt (ji.trans_lt lt)) _ _) ?_ (enc.1 i lt)
      exact Function.update_of_ne (ne_of_lt lt) _ _
  · intro A
    simp only [List.mem_cons, List.length_cons]
    constructor
    · intro h
      rcases h with rfl | h
      · exact ⟨π.length, Nat.lt_succ_self _, by simp⟩
      · obtain ⟨i, hi, eq⟩ := (enc.2 _).1 h
        exact ⟨i, by omega, by simpa [Function.update_of_ne (ne_of_lt hi)] using eq⟩
    · rintro ⟨i, hi, eq⟩
      have ib : i ≤ π.length := by omega
      rcases eq_or_lt_of_le ib with rfl | lt
      · exact Or.inl (by simpa using eq.symm)
      · exact Or.inr ((enc.2 _).2 ⟨i, lt, by simpa [Function.update_of_ne (ne_of_lt lt)] using eq⟩)

theorem build_graph {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {π : List (LinClause V)} (der : IsLinDerivation F π) : ∃ C P, Encoded F C P π := by
  induction der with
  | nil => exact ⟨fun _ => ∅, fun _ => [], by simp [Encoded]⟩
  | @ax π D _ hD ih =>
    obtain ⟨C, P, enc⟩ := ih
    refine ⟨_, _, extend enc D [] ?_⟩
    exact Or.inl (by simpa using hD)
  | @res π D H R _ d h res ih =>
    obtain ⟨C, P, enc⟩ := ih
    obtain ⟨i, hi, di⟩ := (enc.2 _).1 d
    obtain ⟨j, hj, ej⟩ := (enc.2 _).1 h
    refine ⟨_, _, extend enc R [i, j] (Or.inr (Or.inr ⟨i, hi, j, hj, by simp, ?_⟩))⟩
    simpa [Function.update_of_ne (ne_of_lt hi), Function.update_of_ne (ne_of_lt hj), di, ej] using res
  | @weak π D R _ hD hw ih =>
    obtain ⟨C, P, enc⟩ := ih
    obtain ⟨i, hi, eq⟩ := (enc.2 _).1 hD
    refine ⟨_, _, extend enc R [i] (Or.inr (Or.inl ⟨i, hi, by simp, ?_⟩))⟩
    simpa [Function.update_of_ne (ne_of_lt hi), eq] using hw

def Edge (P : Parents) (i j : Nat) : Prop := j ∈ P i

theorem edge_desc {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {i j : Nat} (h : Rule F C P i)
    (e : Edge P i j) : j < i := by
  rcases h with ⟨r, _⟩ | ⟨k, ki, r, _⟩ | ⟨k, ki, m, mi, r, _⟩
  · simp [Edge, r] at e
  · have eq : j = k := by simpa [Edge, r] using e
    simpa [eq] using ki
  · simp only [Edge, r, List.mem_cons, List.mem_nil_iff, or_false] at e
    rcases e with rfl | rfl <;> assumption

def FalseAt {V : Type} (C : ClauseMap V) (a : V → Bool) (i : Nat) : Prop :=
  ¬ LinClauseSat a (C i)

theorem resolve_branch {V : Type} [DecidableEq V] {D H R : LinClause V}
    (a : V → Bool) {f : Finset V}
    (rr : R = D.erase (f, false) ∪ H.erase (f, true))
    (fr : ¬ LinClauseSat a R) :
    if Odd (f.filter (fun x => a x = true)).card
    then ¬ LinClauseSat a D else ¬ LinClauseSat a H := by
  subst R
  by_cases h : Odd (f.filter (fun x => a x = true)).card
  · rw [ite_eq_left h]
    rintro ⟨q, hq, sat⟩
    apply fr
    refine ⟨q, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, hq⟩), sat⟩
    rintro rfl
    simp [LinEqSat, h] at sat
  · rw [ite_eq_right h]
    rintro ⟨q, hq, sat⟩
    apply fr
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hq⟩), sat⟩
    rintro rfl
    simp [LinEqSat, h] at sat

theorem follow {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {n : Nat} (rule : ∀ i < n, Rule F C P i) (a : V → Bool)
    {i : Nat} (hi : i < n) (fi : FalseAt C a i) :
    ∃ j, P j = [] ∧ C j ∈ F ∧ FalseAt C a j ∧
      Walk (fun u v => Edge P u v ∧ FalseAt C a v) i j := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have visit : ∀ j < i, Edge P i j → FalseAt C a j →
        ∃ k, P k = [] ∧ C k ∈ F ∧ FalseAt C a k ∧
          Walk (fun u v => Edge P u v ∧ FalseAt C a v) i k := by
      intro j lt ej fj
      obtain ⟨k, p0, fm, fk, w⟩ := ih j lt (lt.trans hi) fj
      exact ⟨k, p0, fm, fk, Relation.ReflTransGen.head ⟨ej, fj⟩ w⟩
    rcases rule i hi with ⟨p0, hF⟩ | ⟨j, ji, pp, hw⟩ | ⟨j, ji, k, ki, pp, f, h1, h2, rr⟩
    · exact ⟨i, p0, hF, fi, .refl⟩
    · exact visit j ji (by simp [Edge, pp]) (fun h => fi (hw a h))
    · have br := resolve_branch a rr fi
      split at br
      · exact visit j ji (by simp [Edge, pp]) br
      · exact visit k ki (by simp [Edge, pp]) br

theorem first_false {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {π : List (LinClause V)}
    (graph : Encoded F C P π) (empty : ∅ ∈ π)
    (axsat : ∀ D ∈ F, ∃ a, LinClauseSat a D) :
    ∃ r < π.length, (∀ a, FalseAt C a r) ∧
      (∀ j < r, ∃ a, LinClauseSat a (C j)) ∧
      ∃ j < r, ∃ k < r, j ≠ k ∧ P r = [j, k] ∧ ∃ f : Finset V,
          f ≠ ∅ ∧ ∀ a, if Odd (f.filter (fun x => a x = true)).card
            then FalseAt C a j else FalseAt C a k := by
  classical
  have existsFalse : ∃ j, j < π.length ∧ ∀ a, FalseAt C a j := by
    obtain ⟨j, hj, he⟩ := (graph.2 _).1 empty
    exact ⟨j, hj, by simp [FalseAt, he, LinClauseSat]⟩
  let r := Nat.find existsFalse
  obtain ⟨ri, fr⟩ := Nat.find_spec existsFalse
  have prev : ∀ j < r, ∃ a, LinClauseSat a (C j) := by
    intro j hj
    by_contra! h
    exact Nat.find_min existsFalse hj ⟨hj.trans ri, h⟩
  refine ⟨r, ri, fr, prev, ?_⟩
  rcases graph.1 r ri with ⟨_, hF⟩ | ⟨j, jr, _, hw⟩ | ⟨j, jr, k, kr, p, f, df, dk, rr⟩
  · obtain ⟨a, ha⟩ := axsat _ hF
    exact (fr a ha).elim
  · obtain ⟨a, ha⟩ := prev j jr
    exact (fr a (hw a ha)).elim
  · have br : ∀ a, if Odd (f.filter (fun x => a x = true)).card
      then FalseAt C a j else FalseAt C a k := fun a => resolve_branch a rr (fr a)
    have ne : j ≠ k := by
      intro eq
      obtain ⟨a, sat⟩ := prev j jr
      have no := br a
      rw [eq] at no sat
      split at no <;> exact no sat
    have nz : f ≠ ∅ := by
      intro eq
      obtain ⟨a, sat⟩ := prev k kr
      exact (by simpa [eq] using br a : FalseAt C a k) sat
    exact ⟨j, jr, k, kr, ne, p, f, nz, br⟩

open scoped BigOperators

def LocalEdge (P : Parents) (r i j : Nat) : Prop := i ≤ r ∧ Edge P i j

noncomputable def Live (P : Parents) (r : Nat) : Finset Nat := by
  classical
  exact (Finset.range (r+1)).filter (fun v => Walk (LocalEdge P r) r v)

theorem bounded_edge {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    {i j : Nat} (e : LocalEdge P r i j) : j < i := edge_desc (rules i e.1) e.2

theorem live_iff {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r i : Nat} (rules : ∀ i ≤ r, Rule F C P i) :
    i ∈ Live P r ↔ Walk (LocalEdge P r) r i := by
  classical
  simp only [Live, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => h.2, fun w => ⟨walk_le (bounded_edge rules) w, w⟩⟩

theorem live_closed {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r i j : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (hi : i ∈ Live P r) (e : Edge P i j) :
    j ∈ Live P r := by
  have w := (live_iff rules).1 hi
  exact (live_iff rules).2 (.tail w ⟨walk_le (bounded_edge rules) w, e⟩)

def InDegree (P : Parents) (s : Finset Nat) (j : Nat) : Nat :=
  ∑ i ∈ s, (P i).count j

theorem inDegree_pos {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r j : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (hj : j ∈ Live P r) (ne : j ≠ r) : 1 ≤ InDegree P (Live P r) j := by
  obtain ⟨i, wi, ei⟩ := ((live_iff rules).1 hj).cases_tail.resolve_left ne
  have im : i ∈ Live P r := (live_iff rules).2 wi
  have h := Finset.single_le_sum (f := fun u => (P u).count j) (fun _ _ => Nat.zero_le _) im
  exact (Nat.succ_le_of_lt (List.count_pos_iff.2 ei.2)).trans h

noncomputable def WithArity (P : Parents) (r n : Nat) : Finset Nat :=
  (Live P r).filter (fun j => (P j).length = n)

theorem walk_localize {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    {a : V → Bool} {i j : Nat} (hi : i ≤ r)
    (w : Walk (fun u v => Edge P u v ∧ FalseAt C a v) i j) :
    Walk (fun u v => LocalEdge P r u v ∧ (v ≤ r ∧ FalseAt C a v)) i j ∧ j ≤ r := by
  induction w with
  | refl => exact ⟨.refl, hi⟩
  | tail _ e ih =>
    have next := (edge_desc (rules _ ih.2) e.1).le.trans ih.2
    exact ⟨.tail ih.1 ⟨⟨ih.2, e.1⟩, next, e.2⟩, next⟩

theorem localized_route {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (a : V → Bool) {i : Nat} (hi : i ≤ r) (fi : FalseAt C a i) :
    ∃ j, P j = [] ∧ C j ∈ F ∧ FalseAt C a j ∧
      Walk (fun u v => LocalEdge P r u v ∧ (v ≤ r ∧ FalseAt C a v)) i j := by
  obtain ⟨j, h0, ha, ff, w⟩ := follow (n := r+1)
    (fun i hi => rules i (Nat.lt_succ_iff.1 hi)) a (Nat.lt_succ_iff.2 hi) fi
  exact ⟨j, h0, ha, ff, (walk_localize rules hi w).1⟩

theorem live_card_le (P : Parents) (r : Nat) : (Live P r).card ≤ r + 1 := by
  classical
  unfold Live
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem unique_leaves {V κ : Type} [DecidableEq V] [Fintype κ]
    {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (fr : ∀ a, FalseAt C a r)
    (ax : κ → LinClause V) (exh : F = Set.range ax)
    (critical : ∀ k, ∃ a : V → Bool, ∀ j, ¬ LinClauseSat a (ax j) ↔ j = k) :
    ∃ leaf : κ → Nat, Function.Injective leaf ∧
      (∀ k, leaf k ∈ WithArity P r 0 ∧ C (leaf k) = ax k) ∧
      Fintype.card κ ≤ (WithArity P r 0).card ∧
      ((WithArity P r 0).card = Fintype.card κ →
        ∀ j ∈ WithArity P r 0, ∃ k, leaf k = j) := by
  classical
  have located : ∀ k, ∃ j, j ∈ WithArity P r 0 ∧ C j = ax k := by
    intro k
    obtain ⟨a, cert⟩ := critical k
    obtain ⟨j, hj, hc, ff, w⟩ := localized_route rules a le_rfl (fr a)
    rw [exh] at hc
    obtain ⟨k', hk'⟩ := hc
    have h : ¬ LinClauseSat a (ax k') := by simpa [FalseAt, hk'] using ff
    have eq := (cert k').1 h
    subst k'
    refine ⟨j, ?_, hk'.symm⟩
    simp only [WithArity, Finset.mem_filter, hj, List.length_nil, and_true]
    exact (live_iff rules).2 (walk_sub (fun e => e.1) w)
  choose leaf spec using located
  have inj : Function.Injective leaf := by
    intro u v h
    obtain ⟨a, cert⟩ := critical u
    have hEq := (spec u).2.symm.trans ((congrArg C h).trans (spec v).2)
    have no := (cert u).2 rfl
    rw [hEq] at no
    exact ((cert v).1 no).symm
  have ss : Finset.univ.image leaf ⊆ WithArity P r 0 := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hj
    exact (spec k).1
  have card : (Finset.univ.image leaf).card = Fintype.card κ := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
  refine ⟨leaf, inj, spec, by simpa [card] using Finset.card_le_card ss, ?_⟩
  intro eq j hj
  have e : Finset.univ.image leaf = WithArity P r 0 :=
    Finset.eq_of_subset_of_card_le ss (by rw [eq, card])
  rw [← e] at hj
  obtain ⟨k, _, e⟩ := Finset.mem_image.1 hj
  exact ⟨k, e⟩

noncomputable def useful {V : Type} (R : LinClause V) : Bool := by
  classical
  exact decide (∃ a, ¬ LinClauseSat a R)

theorem useful_spec {V : Type} (R : LinClause V) :
    useful R = true ↔ ∃ a, ¬ LinClauseSat a R := by
  classical
  simp [useful]

theorem prune_taut {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {π : List (LinClause V)} (der : IsLinDerivation F π) :
    IsLinDerivation F (π.filter useful) := by
  induction der with
  | nil => exact .nil
  | @ax π D _ hD ih =>
    simp only [List.filter_cons]
    split
    · exact .ax ih hD
    · exact ih
  | @res π D H R _ d h resolvent ih =>
    simp only [List.filter_cons]
    by_cases ur : useful R = true
    · rw [ite_eq_left ur]
      obtain ⟨f, df, hf, rr⟩ := resolvent
      by_cases ud : useful D = true
      · have md := List.mem_filter.2 ⟨d, ud⟩
        by_cases uh : useful H = true
        · exact .res ih md (List.mem_filter.2 ⟨h, uh⟩) ⟨f, df, hf, rr⟩
        · exact .weak ih md (by
            intro a sat
            by_contra no
            have b := resolve_branch a rr no
            split at b
            · exact b sat
            · exact uh ((useful_spec _).2 ⟨a, b⟩))
      · have weak : ∀ a, LinClauseSat a H → LinClauseSat a R := by
          intro a sat
          by_contra no
          have b := resolve_branch a rr no
          split at b
          · exact ud ((useful_spec _).2 ⟨a, b⟩)
          · exact b sat
        obtain ⟨a, ff⟩ := (useful_spec _).1 ur
        have hu : useful H = true := (useful_spec _).2 ⟨a, fun s => ff (weak a s)⟩
        exact .weak ih (List.mem_filter.2 ⟨h, hu⟩) weak
    · rw [ite_eq_right ur]
      exact ih
  | @weak π D R _ hD hw ih =>
    simp only [List.filter_cons]
    by_cases ur : useful R = true
    · rw [ite_eq_left ur]
      obtain ⟨a, no⟩ := (useful_spec _).1 ur
      exact .weak ih (List.mem_filter.2 ⟨hD, (useful_spec _).2 ⟨a, fun h => no (hw a h)⟩⟩) hw
    · rw [ite_eq_right ur]
      exact ih

theorem encoded_useful {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {π : List (LinClause V)} {C : ClauseMap V} {P : Parents}
    (h : Encoded F C P (π.filter useful)) {i : Nat} (hi : i < (π.filter useful).length) :
    ∃ a, FalseAt C a i := by
  have mm := (h.2 _).2 ⟨i, hi, rfl⟩
  exact (useful_spec _).1 (List.mem_filter.1 mm).2

end PEqualNP.Outside.L_pcx_712.Graph
namespace PEqualNP.Outside.L_pcx_712.Orientation

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem axis_sat (a : V → Bool) (v : V) (s : Bool) :
    LinEqSat a ({v}, s) ↔ a v = s := by
  cases h : a v <;> cases s <;> simp [LinEqSat, Finset.filter_singleton, h]

def lower (a : V → Bool) (S : Finset V) (v : V) : Bool :=
  if v ∈ S then false else a v

theorem filter_lower (a : V → Bool) (S f : Finset V) :
    f.filter (fun x => lower a S x = true) = (f.filter (fun x => a x = true)) \ S := by
  ext x
  by_cases hx : x ∈ S <;> simp [lower, hx]

theorem lower_sat (a : V → Bool) (S : Finset V) (q : LinEq V)
    (heven : ((q.1.filter (fun x => a x = true)) ∩ S).card % 2 = 0) :
    LinEqSat (lower a S) q ↔ LinEqSat a q := by
  unfold LinEqSat
  rw [filter_lower, Nat.odd_iff, Nat.odd_iff]
  have hc := Finset.card_sdiff_add_card_inter (q.1.filter (fun x => a x = true)) S
  have hh : ((q.1.filter (fun x => a x = true)) \ S).card % 2 = 1 ↔
      (q.1.filter (fun x => a x = true)).card % 2 = 1 := by omega
  exact iff_congr hh Iff.rfl

theorem weak_lost_neg_injective {C D : LinClause V} {f : Finset V}
    (shape : ∀ q ∈ D, q.1.card = 1 ∨ q.1 = f)
    (weak : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D)
    {a : V → Bool} (hD : ¬ LinClauseSat a D)
    {v w : V} (hv : ({v}, false) ∈ C) (hw : ({w}, false) ∈ C)
    (hv' : ({v}, false) ∉ D) (hw' : ({w}, false) ∉ D) : v = w := by
  by_contra hne
  have hc : ¬ LinClauseSat a C := fun h => hD (weak _ h)
  have value {x : V} (hx : ({x}, false) ∈ C) : a x = true := by
    cases h : a x
    · exact False.elim (hc ⟨_, hx, (axis_sat _ _ _).2 h⟩)
    · rfl
  have hal : a v = true := value hv
  have har : a w = true := value hw
  have absent {x : V} (hx : a x = true) (hx' : ({x}, false) ∉ D)
      (s : Bool) : ({x}, s) ∉ D := by
    cases s
    · exact hx'
    · intro hm
      exact hD ⟨_, hm, (axis_sat _ _ _).2 hx⟩
  have protect {S : Finset V} (hs : S ⊆ {v, w})
      (hp : ((f.filter (fun x => a x = true)) ∩ S).card % 2 = 0) :
      ¬ LinClauseSat (lower a S) D := by
    rintro ⟨q, hq, h⟩
    apply hD
    refine ⟨q, hq, ?_⟩
    rcases shape q hq with h1 | hf
    · rcases q with ⟨Q, s⟩
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      change Q = {x} at hx
      subst Q
      have hxS : x ∉ S := by
        intro hsx
        have hxv : x = v ∨ x = w := by simpa using hs hsx
        rcases hxv with rfl | rfl
        · exact absent hal hv' s hq
        · exact absent har hw' s hq
      exact (axis_sat _ _ _).2 (by
        simpa [lower, hxS] using (axis_sat _ _ _).1 h)
    · exact (lower_sat a S q (by simpa only [hf] using hp)).1 h
  have relapse {S : Finset V} (hs : S ⊆ {v, w})
      (hp : ((f.filter (fun x => a x = true)) ∩ S).card % 2 = 0)
      (hx : v ∈ S ∨ w ∈ S) : False := by
    apply protect hs hp
    apply weak
    rcases hx with h | h
    · exact ⟨_, hv, (axis_sat _ _ _).2 (by simp [lower, h])⟩
    · exact ⟨_, hw, (axis_sat _ _ _).2 (by simp [lower, h])⟩
  by_cases hvf : v ∈ f
  · by_cases hwf : w ∈ f
    · have hsub : ({v, w} : Finset V) ⊆ f.filter (fun x => a x = true) := by
        intro x hx
        rcases (show x = v ∨ x = w by simpa using hx) with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hvf, hal⟩
        · exact Finset.mem_filter.mpr ⟨hwf, har⟩
      apply relapse (S := {v, w}) (fun _ h => h) _ (Or.inl (by simp))
      rw [Finset.inter_eq_right.mpr hsub]
      simp [hne]
    · apply relapse (S := {w}) (by simp) _ (Or.inr (by simp))
      have he : (f.filter (fun x => a x = true)) ∩ {w} = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨h, rfl⟩
        exact hwf (Finset.mem_filter.mp h).1
      simp [he]
  · apply relapse (S := {v}) (by simp) _ (Or.inl (by simp))
    have he : (f.filter (fun x => a x = true)) ∩ {v} = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨h, rfl⟩
      exact hvf (Finset.mem_filter.mp h).1
    simp [he]


def neg (v : V) : LinEq V := ({v}, false)

theorem loss_edge {E : ℕ → ℕ → Prop} {C : ℕ → LinClause V}
    {r t : ℕ} {v : V} (route : Relation.ReflTransGen E r t)
    (hroot : neg v ∉ C r) (htip : neg v ∈ C t) :
    ∃ i j, Relation.ReflTransGen E r i ∧ E i j ∧ Relation.ReflTransGen E j t ∧
      neg v ∉ C i ∧ neg v ∈ C j := by
  induction route with
  | refl => exact (hroot htip).elim
  | @tail u t walk step ih =>
    by_cases h : neg v ∈ C u
    · obtain ⟨i, j, pr, edge, su, hm, hp⟩ := ih h
      exact ⟨i, j, pr, edge, su.tail step, hm, hp⟩
    · exact ⟨u, t, walk, step, .refl, h, htip⟩

theorem loss_edge_internal {E : ℕ → ℕ → Prop} {j t : ℕ}
    (route : Relation.ReflTransGen E j t) (exit : ∃ k, E t k) : ∃ k, E j k := by
  rcases route.cases_head with rfl | ⟨k, hk, _⟩
  · exact exit
  · exact ⟨k,hk⟩

theorem loss_resolvent {C D R : LinClause V} {v : V} {f : Finset V}
    (hR : R = C.erase (f, false) ∪ D.erase (f, true))
    (hn : neg v ∉ R) (hm : neg v ∈ C ∨ neg v ∈ D) : neg v ∈ C ∧ neg v ∉ D ∧ f = {v} := by
  have hbad : neg v ∉ D := by
    intro h
    apply hn
    rw [hR]
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp [neg], h⟩)
  have hC : neg v ∈ C := hm.resolve_right hbad
  refine ⟨hC, hbad, ?_⟩
  by_contra he
  apply hn
  rw [hR]
  apply Finset.mem_union_left
  exact Finset.mem_erase.mpr ⟨fun h => he ((congrArg Prod.fst h).symm), hC⟩

theorem collision_heads_card {S : Finset (Fin 4 × Fin 3)}
    (cover : ∀ (i j : Fin 4) (h : Fin 3), i ≠ j → (i, h) ∈ S ∨ (j, h) ∈ S) : 9 ≤ S.card := by
  let T := Finset.univ \ S
  have hinj : Set.InjOn Prod.snd (T : Set (Fin 4 × Fin 3)) := by
    rintro ⟨i,h⟩ hi ⟨j,k⟩ hj eq
    change h = k at eq
    subst k
    have hi' : (i,h) ∉ S := (Finset.mem_sdiff.mp hi).2
    have hj' : (j,h) ∉ S := (Finset.mem_sdiff.mp hj).2
    by_cases he : i = j
    · simp [he]
    · exact False.elim ((cover i j h he).elim hi' hj')
  have hT : T.card ≤ 3 := by
    rw [← Finset.card_image_of_injOn hinj]
    simpa using (Finset.card_le_univ (T.image Prod.snd))
  have hCard : T.card = 12 - S.card := by
    simp [T, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  omega

omit [DecidableEq V] in
theorem no_axis_in_form {a : V → Bool} {D : LinClause V} {v : V}
    (hD : ¬ LinClauseSat a D) (hav : a v = true) (hn : neg v ∉ D)
    {q : LinEq V} (hq : q ∈ D) (hcard : q.1.card = 1) : v ∉ q.1 := by
  intro h
  rcases q with ⟨Q, sign⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  change Q = {x} at hx
  subst Q
  have he : v = x := Finset.mem_singleton.mp h
  subst x
  cases sign
  · exact hn hq
  · exact hD ⟨_, hq, (axis_sat _ _ _).2 hav⟩

theorem keep_axis_free_parity (a : V → Bool) (q : LinEq V) {v : V}
    (hv : v ∉ q.1) : LinEqSat (lower a {v}) q ↔ LinEqSat a q := by
  apply lower_sat
  have h : (q.1.filter (fun x => a x = true)) ∩ {v} = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨hm, rfl⟩
    exact hv (Finset.mem_filter.mp hm).1
  simp [h]

theorem weak_lost_axis_supported {C D : LinClause V}
    (weak : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D)
    {a : V → Bool} (hD : ¬ LinClauseSat a D) {v : V}
    (hin : neg v ∈ C) (hout : neg v ∉ D) :
    ∃ q ∈ D, q.1.card ≠ 1 ∧ v ∈ q.1 := by
  have hav : a v = true := by
    cases h : a v
    · exact False.elim (hD (weak _ ⟨_, hin, (axis_sat _ _ _).2 h⟩))
    · rfl
  by_contra hn
  have hnew : LinClauseSat (lower a {v}) D := by
    exact weak _ ⟨_, hin, (axis_sat _ _ _).2 (by simp [lower])⟩
  obtain ⟨q, hq, hs⟩ := hnew
  have hv : v ∉ q.1 := by
    by_cases hcard : q.1.card = 1
    · exact no_axis_in_form hD hav hout hq hcard
    · exact fun h => hn ⟨q, hq, hcard, h⟩
  exact hD ⟨q, hq, (keep_axis_free_parity a q hv).1 hs⟩

theorem flip_axis_parity (a : V → Bool) (q : LinEq V) {v : V}
    (hv : v ∈ q.1) (hav : a v = true) :
    LinEqSat (lower a {v}) q ↔ ¬ LinEqSat a q := by
  unfold LinEqSat
  rw [filter_lower, Nat.odd_iff, Nat.odd_iff]
  have hs : ({v} : Finset V) ⊆ q.1.filter (fun x => a x = true) := by
    simp [hv, hav]
  have hn := Finset.card_sdiff_add_card_inter (q.1.filter (fun x => a x = true)) {v}
  rw [Finset.inter_eq_right.mpr hs, Finset.card_singleton] at hn
  have hops : ((q.1.filter (fun x => a x = true)) \ {v}).card % 2 = 1 ↔
      ¬ (q.1.filter (fun x => a x = true)).card % 2 = 1 := by omega
  cases q.2 <;> simp [hops]

theorem weak_pure_recovers_axis {C D : LinClause V}
    (pure : ∀ q ∈ D, q.1.card = 1)
    (weak : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D)
    {a : V → Bool} (hD : ¬ LinClauseSat a D) {q : LinEq V}
    (hq : q ∈ C) {v : V} (hv : v ∈ q.1) (hav : a v = true) : neg v ∈ D := by
  by_contra hn
  have hnq : ¬ LinEqSat a q := fun hs => hD (weak _ ⟨_, hq, hs⟩)
  have news : LinClauseSat (lower a {v}) D :=
    weak _ ⟨_, hq, (flip_axis_parity a q hv hav).2 hnq⟩
  obtain ⟨p, hp, hs⟩ := news
  have hvp : v ∉ p.1 := no_axis_in_form hD hav hn hp (pure p hp)
  exact hD ⟨p, hp, (keep_axis_free_parity a p hvp).1 hs⟩
end PEqualNP.Outside.L_pcx_712.Orientation
namespace PEqualNP.Outside.L_pcx_712.ParShape

variable {X : Type} [DecidableEq X]

abbrev Edge (P : ℕ → List ℕ) (i j : ℕ) : Prop := j ∈ P i
abbrev Reach (P : ℕ → List ℕ) := Relation.ReflTransGen (Edge P)

def Pivot (C : ℕ → Finset (X × Bool)) (P : ℕ → List ℕ) (i : ℕ) : Prop :=
  ∃ j k f, P i = [j,k] ∧ (f,false) ∈ C j ∧ (f,true) ∈ C k ∧
    C i = (C j).erase (f,false) ∪ (C k).erase (f,true)

structure Rules (C : ℕ → Finset (X × Bool)) (P : ℕ → List ℕ)
    (r u v : ℕ) : Prop where
  dec : ∀ {i j}, Edge P i j → j < i
  root : C r = ∅
  clean : ∀ {i}, Reach P r i → ∀ f, (f,false) ∈ C i → (f,true) ∉ C i
  cases : ∀ {i}, Reach P r i →
    (i = u ∨ i = v) ∨ (P i = [] ∧ C i = ∅) ∨
    (∃ j k, P i = [j,k] ∧ C i = C j ∪ C k) ∨ Pivot C P i

def opp (q : X × Bool) : X × Bool := (q.1, !q.2)

theorem all_origins {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v : ℕ}
    (R : Rules C P r u v) (i : ℕ) (hi : Reach P r i) : C i ⊆ C u ∪ C v := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases R.cases hi with (rfl | rfl) | ⟨_,heq⟩ | ⟨j,k,hp,hc⟩ | ⟨j,k,f,hp,_,_,hc⟩
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
    · simp [heq]
    all_goals
      have hj : Edge P i j := by simp [Edge,hp]
      have hk : Edge P i k := by simp [Edge,hp]
      have sj := ih j (R.dec hj) (hi.tail hj)
      have sk := ih k (R.dec hk) (hi.tail hk)
      intro x hx
      rw [hc] at hx
      rcases Finset.mem_union.mp hx with hm | hm
      · apply sj
        first | exact hm | exact Finset.mem_of_mem_erase hm
      · apply sk
        first | exact hm | exact Finset.mem_of_mem_erase hm

def Built (C : ℕ → Finset (X × Bool)) (u v i : ℕ) : Prop :=
  ∃ a b : Bool, (a = true → u ≤ i) ∧ (b = true → v ≤ i) ∧
    C i = (if a then C u else ∅) ∪ (if b then C v else ∅)

theorem before_first {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v t : ℕ}
    (R : Rules C P r u v) (no : ∀ i < t, Reach P r i → ¬ Pivot C P i)
    (i : ℕ) (hi : Reach P r i) (lt : i < t) : Built C u v i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases R.cases hi with (rfl | rfl) | ⟨hp,hc⟩ | ⟨j,k,hp,hc⟩ | piv
    · exact ⟨true, false, by simp, by simp, by simp⟩
    · exact ⟨false, true, by simp, by simp, by simp⟩
    · exact ⟨false, false, by simp, by simp, by simp [hc]⟩
    · have hj : Edge P i j := by simp [Edge,hp]
      have hk : Edge P i k := by simp [Edge,hp]
      have ji := R.dec hj
      have ki := R.dec hk
      obtain ⟨a,b,ha,hb,hj'⟩ := ih j ji (hi.tail hj) (ji.trans lt)
      obtain ⟨c,d,hc',hd,hk'⟩ := ih k ki (hi.tail hk) (ki.trans lt)
      refine ⟨a || c, b || d, ?_, ?_, ?_⟩
      · intro hab
        rcases (show a = true ∨ c = true by simpa using hab) with h | h
        · exact (ha h).trans ji.le
        · exact (hc' h).trans ki.le
      · intro hbd
        rcases (show b = true ∨ d = true by simpa using hbd) with h | h
        · exact (hb h).trans ji.le
        · exact (hd h).trans ki.le
      · rw [hc, hj', hk']
        cases a <;> cases b <;> cases c <;> cases d <;>
          simp [Finset.union_comm]
    · exact False.elim (no i lt hi piv)

theorem one_step_persist {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v i j : ℕ}
    (R : Rules C P r u v) (hi : Reach P r i) (e : Edge P i j)
    (neU : i ≠ u) (neV : i ≠ v) {q : X × Bool} (hq : q ∈ C j)
    (missing : opp q ∉ C u ∪ C v) : q ∈ C i := by
  rcases R.cases hi with (he | he) | ⟨p0,_⟩ | ⟨a,b,eq,hu⟩ | ⟨a,b,f,eq,ha,hb,hu⟩
  · exact (neU he).elim
  · exact (neV he).elim
  · simp [Edge,p0] at e
  · rw [hu]
    rcases (show j = a ∨ j = b by simpa [Edge,eq] using e) with rfl | rfl
    · exact Finset.mem_union_left _ hq
    · exact Finset.mem_union_right _ hq
  · rw [hu]
    have ea : Edge P i a := by simp [Edge,eq]
    have eb : Edge P i b := by simp [Edge,eq]
    rcases (show j = a ∨ j = b by simpa [Edge,eq] using e) with rfl | rfl
    · apply Finset.mem_union_left
      refine Finset.mem_erase.mpr ⟨?_,hq⟩
      intro h
      subst q
      exact missing (all_origins R b (hi.tail eb) (by simpa [opp] using hb))
    · apply Finset.mem_union_right
      refine Finset.mem_erase.mpr ⟨?_,hq⟩
      intro h
      subst q
      exact missing (all_origins R a (hi.tail ea) (by simpa [opp] using ha))

theorem unopposed_persists {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v i : ℕ}
    (R : Rules C P r u v) (path : Reach P r i) (hu : u ≤ i) (hv : v ≤ i)
    {q : X × Bool} (hq : q ∈ C i) (miss : opp q ∉ C u ∪ C v) : q ∈ C r := by
  induction path with
  | refl => exact hq
  | @tail a b route e ih =>
    have ua := hu.trans_lt (R.dec e)
    have va := hv.trans_lt (R.dec e)
    exact ih ua.le va.le (one_step_persist R route e (ne_of_gt ua) (ne_of_gt va) hq miss)


theorem no_both_forms {A B : Finset (X × Bool)} {f : X} {q : X × Bool}
    (nA : (f,true) ∉ A) (nB : (f,false) ∉ B)
    (hq : q ∈ A.erase (f,false) ∪ B.erase (f,true)) :
    opp q ∈ A ∪ B → opp q ∈ A.erase (f,false) ∪ B.erase (f,true) := by
  have neg : q ≠ (f,false) := by
    intro h
    subst q
    rcases Finset.mem_union.mp hq with h | h
    · simp at h
    · exact nB (Finset.mem_of_mem_erase h)
  have pos : q ≠ (f,true) := by
    intro h
    subst q
    rcases Finset.mem_union.mp hq with h | h
    · exact nA (Finset.mem_of_mem_erase h)
    · simp at h
  intro ho
  rcases Finset.mem_union.mp ho with hm | hm
  · apply Finset.mem_union_left
    refine Finset.mem_erase.mpr ⟨?_,hm⟩
    intro e
    exact pos (by simpa [opp] using congrArg opp e)
  · apply Finset.mem_union_right
    refine Finset.mem_erase.mpr ⟨?_,hm⟩
    intro e
    exact neg (by simpa [opp] using congrArg opp e)

theorem built_single_source {C : ℕ → Finset (X × Bool)} {u v j : ℕ}
    (build : Built C u v j) {q : X × Bool} (hit : q ∈ C j)
    (avoid : opp q ∉ C j) (other : opp q ∈ C u ∪ C v) :
    (u ≤ j ∧ C j = C u) ∨ (v ≤ j ∧ C j = C v) := by
  obtain ⟨a,b,ha,hb,eq⟩ := build
  cases a <;> cases b
  · simp at eq
    rw [eq] at hit
    simp at hit
  · exact Or.inr ⟨hb rfl, by simpa using eq⟩
  · exact Or.inl ⟨ha rfl, by simpa using eq⟩
  · simp at eq
    exact False.elim (avoid (by rwa [eq]))

theorem single_form_sources {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v : ℕ}
    (R : Rules C P r u v) (existsPivot : ∃ i, Reach P r i ∧ Pivot C P i) :
    ∃ f : X, (C u = {(f,false)} ∧ C v = {(f,true)}) ∨
             (C u = {(f,true)} ∧ C v = {(f,false)}) := by
  classical
  let t := Nat.find existsPivot
  have found : Reach P r t ∧ Pivot C P t := Nat.find_spec existsPivot
  have earlier (i : ℕ) (lt : i < t) (hi : Reach P r i) : ¬ Pivot C P i := by
    intro piv
    exact (Nat.not_le_of_lt lt) (Nat.find_min' existsPivot ⟨hi,piv⟩)
  obtain ⟨j,k,f,hp,hj,hk,ht⟩ := found.2
  have ej : Edge P t j := by simp [Edge,hp]
  have ek : Edge P t k := by simp [Edge,hp]
  have rj := found.1.tail ej
  have rk := found.1.tail ek
  have jlt := R.dec ej
  have klt := R.dec ek
  have nhj := R.clean rj f hj
  have nhk : (f,false) ∉ C k := fun h => R.clean rk f h hk
  have js := built_single_source (before_first R earlier j rj jlt) hj
    (by simpa [opp] using nhj)
    (by simpa [opp] using all_origins R k rk hk)
  have ks := built_single_source (before_first R earlier k rk klt) hk
    (by simpa [opp] using nhk)
    (by simpa [opp] using all_origins R j rj hj)
  have hsource :
      ((u ≤ j ∧ C j = C u) ∧ (v ≤ k ∧ C k = C v)) ∨
      ((v ≤ j ∧ C j = C v) ∧ (u ≤ k ∧ C k = C u)) := by
    rcases js with a | a <;> rcases ks with b | b
    · exfalso
      apply nhj
      rwa [a.2, ← b.2]
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨a,b⟩
    · exfalso
      apply nhj
      rwa [a.2, ← b.2]
  have hEnds : u ≤ t ∧ v ≤ t ∧ C u ∪ C v = C j ∪ C k := by
    rcases hsource with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨a.1.trans jlt.le, b.1.trans klt.le, by rw [a.2,b.2]⟩
    · exact ⟨b.1.trans klt.le, a.1.trans jlt.le, by rw [a.2,b.2,Finset.union_comm]⟩
  obtain ⟨hu,hv,he⟩ := hEnds
  have hEmpty : C t = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    by_cases hq' : opp q ∈ C u ∪ C v
    · have hq'' : opp q ∈ C t := by
        rw [ht]
        apply no_both_forms nhj nhk (ht ▸ hq)
        simpa only [he] using hq'
      rcases q with ⟨g,b⟩
      cases b
      · exact R.clean found.1 g hq (by simpa [opp] using hq'')
      · exact R.clean found.1 g (by simpa [opp] using hq'') hq
    · have hbad := unopposed_persists R found.1 hu hv hq hq'
      simp [R.root] at hbad
  have ha : (C j).erase (f,false) = ∅ ∧ (C k).erase (f,true) = ∅ :=
    Finset.union_eq_empty.mp (ht.symm.trans hEmpty)
  have hj' : C j = {(f,false)} := by
    rw [← Finset.insert_erase hj, ha.1]
    rfl
  have hk' : C k = {(f,true)} := by
    rw [← Finset.insert_erase hk, ha.2]
    rfl
  refine ⟨f,?_⟩
  rcases hsource with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨a.2.symm.trans hj', b.2.symm.trans hk'⟩
  · exact Or.inr ⟨b.2.symm.trans hk', a.2.symm.trans hj'⟩

theorem pass_at {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v i j : ℕ}
    (R : Rules C P r u v) (no : ∀ n, Reach P r n → ¬ Pivot C P n)
    (hi : Reach P r i) (e : Edge P i j) (neU : i ≠ u) (neV : i ≠ v) :
    C j ⊆ C i := by
  rcases R.cases hi with (he | he) | ⟨p0,_⟩ | ⟨a,b,eq,hu⟩ | piv
  · exact (neU he).elim
  · exact (neV he).elim
  · simp [Edge,p0] at e
  · rw [hu]
    rcases (show j = a ∨ j = b by simpa [Edge,eq] using e) with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  · exact (no i hi piv).elim

theorem pure_after_sources {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v i : ℕ}
    (R : Rules C P r u v) (no : ∀ n, Reach P r n → ¬ Pivot C P n)
    (hi : Reach P r i) (hu : u ≤ i) (hv : v ≤ i) : C i = ∅ := by
  induction hi with
  | refl => exact R.root
  | @tail a b path0 e ih =>
    have ult := hu.trans_lt (R.dec e)
    have vlt := hv.trans_lt (R.dec e)
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := pass_at R no path0 e (ne_of_gt ult) (ne_of_gt vlt) hx
    rw [ih ult.le vlt.le] at h
    simp at h

theorem mark_to_reach {P : ℕ → List ℕ} {E : ℕ → ℕ → Prop} {i j : ℕ}
    (sub : ∀ {a b}, E a b → Edge P a b)
    (path : Relation.ReflTransGen E i j) : Reach P i j := by
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (sub e)

theorem passive_cross_core {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ}
    {E : ℕ → ℕ → Prop} {r u v i : ℕ} {q : X × Bool}
    (R : Rules C P r u v) (no : ∀ n, Reach P r n → ¬ Pivot C P n)
    (sub : ∀ {a b}, E a b → Edge P a b)
    (path : Relation.ReflTransGen E r i) (bound : u ≤ i) (hit : q ∈ C i)
    (tail : Relation.ReflTransGen E i u) :
    ∃ j, Relation.ReflTransGen E r v ∧ E v j ∧ Relation.ReflTransGen E j u ∧ q ∈ C j := by
  induction path with
  | refl => simp [R.root] at hit
  | @tail a b path0 e ih =>
    by_cases h : a = v
    · subst a
      exact ⟨b,path0,e,tail,hit⟩
    · have dec := R.dec (sub e)
      have ul := bound.trans_lt dec
      have here := pass_at R no (mark_to_reach sub path0) (sub e) (ne_of_gt ul) h hit
      exact ih ul.le here (.head e tail)

theorem passive_cross {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ}
    {E : ℕ → ℕ → Prop} {r u v : ℕ} {q : X × Bool}
    (R : Rules C P r u v) (no : ∀ n, Reach P r n → ¬ Pivot C P n)
    (sub : ∀ {a b}, E a b → Edge P a b)
    (path : Relation.ReflTransGen E r u) (hit : q ∈ C u) :
    ∃ j, Relation.ReflTransGen E r v ∧ E v j ∧ Relation.ReflTransGen E j u ∧ q ∈ C j :=
  passive_cross_core R no sub path (Nat.le_refl _) hit .refl

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

def parity (C : LinClause V) : LinClause V := C.filter (fun q => q.1.card ≠ 1)

omit [DecidableEq V] in
theorem parity_mem {C : LinClause V} {q : LinEq V} :
    q ∈ parity C ↔ q ∈ C ∧ q.1.card ≠ 1 := by
  simp [parity]

theorem filtered_res {L H R : LinClause V} {f : Finset V}
    (he : R = L.erase (f,false) ∪ H.erase (f,true)) :
    parity R = (parity L).erase (f,false) ∪ (parity H).erase (f,true) := by
  simp [parity, he, Finset.filter_erase, Finset.filter_union]

theorem filtered_axis_res {L H R : LinClause V} {f : Finset V}
    (he : R = L.erase (f,false) ∪ H.erase (f,true)) (hf : f.card = 1) :
    parity R = parity L ∪ parity H := by
  rw [filtered_res he]
  have hnL : (f,false) ∉ parity L := by simp [parity,hf]
  have hnH : (f,true) ∉ parity H := by simp [parity,hf]
  rw [Finset.erase_eq_of_notMem hnL, Finset.erase_eq_of_notMem hnH]

omit [DecidableEq V] in
theorem parity_clean_of_false {C : LinClause V} {a : V → Bool}
    (ha : ¬ LinClauseSat a C) (f : Finset V) :
    (f,false) ∈ parity C → (f,true) ∉ parity C := by
  intro h0 h1
  have h0 := (parity_mem.mp h0).1
  have h1 := (parity_mem.mp h1).1
  by_cases hd : Odd (f.filter (fun x => a x = true)).card
  · exact ha ⟨_,h1, by simp [LinEqSat,hd]⟩
  · exact ha ⟨_,h0, by simp [LinEqSat,hd]⟩

def clip (P : ℕ → List ℕ) (r i : ℕ) : List ℕ :=
  if i ≤ r then P i else []

theorem edge_clip {P : ℕ → List ℕ} {r i j : ℕ} :
    Edge (clip P r) i j ↔ i ≤ r ∧ j ∈ P i := by
  by_cases hi : i ≤ r <;> simp [Edge,clip,hi]

theorem clip_desc {P : ℕ → List ℕ} {r : ℕ}
    (steps : ∀ i ≤ r, ∀ j ∈ P i, j < i)
    {i j : ℕ} (e : Edge (clip P r) i j) : j < i :=
  steps i (edge_clip.mp e).1 j (edge_clip.mp e).2

theorem clip_le {P : ℕ → List ℕ} {r i : ℕ}
    (steps : ∀ i ≤ r, ∀ j ∈ P i, j < i) (h : Reach (clip P r) r i) : i ≤ r := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ e ih => exact (clip_desc steps e).le.trans ih

theorem mk_rules {C : ℕ → LinClause V} {P : ℕ → List ℕ} {F : Set (LinClause V)}
    {r u v : ℕ}
    (given : ∀ i ≤ r,
      (P i = [] ∧ C i ∈ F) ∨
      (∃ j < i, P i = [j] ∧ (∀ a, LinClauseSat a (C j) → LinClauseSat a (C i))) ∨
      (∃ j < i, ∃ k < i, P i = [j,k] ∧ IsLinResolvent (C j) (C k) (C i)))
    (pure : ∀ D ∈ F, ∀ q ∈ D, q.1.card = 1)
    (empty : C r = ∅) (useful : ∀ i ≤ r, ∃ a, ¬ LinClauseSat a (C i))
    (weak_cover : ∀ i, Reach (clip P r) r i → (P i).length = 1 → i = u ∨ i = v) :
    Rules (fun i => parity (C i)) (clip P r) r u v := by
  have desc : ∀ i ≤ r, ∀ j ∈ P i, j < i := by
    intro i hi j hj
    rcases given i hi with ⟨p0,_⟩ | ⟨k,lt,hp,_⟩ | ⟨k,lt,l,llt,hp,_⟩
    · simp [p0] at hj
    · have eq : j = k := by simpa [hp] using hj
      rwa [eq]
    · rcases (show j = k ∨ j = l by simpa [hp] using hj) with rfl | rfl
      · exact lt
      · exact llt
  refine ⟨clip_desc desc, by simp [parity,empty], ?_, ?_⟩
  · intro i hi f
    obtain ⟨a,ha⟩ := useful i (clip_le desc hi)
    exact parity_clean_of_false ha f
  · intro i hi
    have ir := clip_le desc hi
    have eq : clip P r i = P i := by simp [clip,ir]
    rcases given i ir with ⟨p0,hF⟩ | ⟨j,lt,hp,_⟩ | ⟨j,jlt,k,klt,hp,res⟩
    · right; left
      refine ⟨eq.trans p0, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro q hq
      obtain ⟨hm,hn⟩ := parity_mem.mp hq
      exact hn (pure _ hF q hm)
    · exact Or.inl (weak_cover i hi (by simp [hp]))
    · obtain ⟨f,hL,hR,he⟩ := res
      by_cases h : f.card = 1
      · exact Or.inr (Or.inr (Or.inl ⟨j,k,eq.trans hp, filtered_axis_res he h⟩))
      · exact Or.inr (Or.inr (Or.inr
          ⟨j,k,f,eq.trans hp,parity_mem.mpr ⟨hL,h⟩,parity_mem.mpr ⟨hR,h⟩,filtered_res he⟩))
end PEqualNP.Outside.L_pcx_712.ParShape
namespace PEqualNP.Outside.L_pcx_712.Orientation

open PEqualNP.ProofComplexity ParShape

variable {V : Type} [DecidableEq V]

def Wide (C : LinClause V) : Prop :=
  ¬ ∃ f : Finset V, ∀ q ∈ C, q.1.card = 1 ∨ q.1 = f

omit [DecidableEq V] in
theorem not_wide_of_empty_parity {C : LinClause V} (empty : parity C = ∅) : ¬ Wide C := by
  intro h
  apply h
  refine ⟨∅, ?_⟩
  intro q hq
  left
  by_contra hn
  have h := parity_mem.mpr ⟨hq,hn⟩
  rw [empty] at h
  simp at h

omit [DecidableEq V] in
theorem not_wide_of_singleton_parity {C : LinClause V} {f : Finset V} {b : Bool}
    (single : parity C = {(f,b)}) : ¬ Wide C := by
  intro h
  apply h
  refine ⟨f, ?_⟩
  intro q hq
  by_cases hn : q.1.card = 1
  · exact Or.inl hn
  · have h := parity_mem.mpr ⟨hq,hn⟩
    rw [single] at h
    exact Or.inr (congrArg Prod.fst (Finset.mem_singleton.mp h))

def ParityRules {V : Type} [DecidableEq V] (C : ℕ → LinClause V) (P : ℕ → List ℕ)
    (r u v : ℕ) : Prop := Rules (fun i => parity (C i)) P r u v

theorem wide_forbids_pivot {C : ℕ → LinClause V} {P : ℕ → List ℕ}
    {r u v i : ℕ} (R : ParityRules C P r u v)
    (location : i = u ∨ i = v) (wide : Wide (C i)) :
    ∀ j, Reach P r j → ¬ Pivot (fun k => parity (C k)) P j := by
  intro j hr hp
  obtain ⟨f, hh⟩ := single_form_sources R ⟨j,hr,hp⟩
  rcases location with rfl | rfl <;> rcases hh with ⟨a,b⟩ | ⟨a,b⟩
  · exact not_wide_of_singleton_parity a wide
  · exact not_wide_of_singleton_parity a wide
  · exact not_wide_of_singleton_parity b wide
  · exact not_wide_of_singleton_parity b wide

theorem wide_source_is_older {C : ℕ → LinClause V} {P : ℕ → List ℕ}
    {r u v i : ℕ} (R : ParityRules C P r u v) (order : u ≤ v)
    (seen : Reach P r i) (location : i = u ∨ i = v) (wide : Wide (C i)) : i = u := by
  rcases location with h | e
  · exact h
  · subst i
    have np := wide_forbids_pivot R (Or.inr rfl) wide
    exact (not_wide_of_empty_parity (pure_after_sources R np seen order (Nat.le_refl _)) wide).elim

omit [DecidableEq V] in
theorem path_false {C : ℕ → LinClause V} {E : ℕ → ℕ → Prop} {a : V → Bool}
    {r i : ℕ} (rootFalse : ¬ LinClauseSat a (C r))
    (edgeFalse : ∀ {j k}, E j k → ¬ LinClauseSat a (C k))
    (path : Relation.ReflTransGen E r i) : ¬ LinClauseSat a (C i) := by
  cases path with
  | refl => exact rootFalse
  | tail _ e => exact edgeFalse e

theorem recover_large_weak {C : ℕ → LinClause V} {P : ℕ → List ℕ} {E : ℕ → ℕ → Prop}
    {r u v j : ℕ} (R : ParityRules C P r u v) (order : u ≤ v)
    (wide : Wide (C u))
    (old_weak : ∀ a : V → Bool, LinClauseSat a (C j) → LinClauseSat a (C u))
    (new_weak : ∀ k, Edge P v k → ∀ a : V → Bool, LinClauseSat a (C k) → LinClauseSat a (C v))
    (sub : ∀ {i k}, E i k → Edge P i k) {a : V → Bool}
    (rootFalse : ¬ LinClauseSat a (C r))
    (edgeFalse : ∀ {i k}, E i k → ¬ LinClauseSat a (C k))
    (walk : Relation.ReflTransGen E r u)
    {x : V} (hneg : neg x ∈ C j) (hgone : neg x ∉ C u) :
    Relation.ReflTransGen E r v ∧ Relation.ReflTransGen E v u ∧ neg x ∈ C v := by
  have fu := path_false rootFalse edgeFalse walk
  have tj : ¬ LinClauseSat a (C j) := fun h => fu (old_weak a h)
  have hx : a x = true := by
    cases h : a x
    · exact False.elim (tj ⟨_,hneg,(axis_sat _ _ _).2 h⟩)
    · rfl
  obtain ⟨q,hq,hn,qx⟩ := weak_lost_axis_supported old_weak fu hneg hgone
  have no := wide_forbids_pivot R (Or.inl rfl) wide
  obtain ⟨k,pathv,ek,suf,hsrc⟩ := passive_cross R no sub walk (parity_mem.mpr ⟨hq,hn⟩)
  have pure : ∀ p ∈ C v, p.1.card = 1 := by
    intro p hp
    have h := pure_after_sources R no (mark_to_reach sub pathv) order (Nat.le_refl _)
    by_contra hn'
    have e := parity_mem.mpr ⟨hp,hn'⟩
    rw [h] at e
    simp at e
  exact ⟨pathv, .head ek suf, weak_pure_recovers_axis pure (new_weak k (sub ek))
    (path_false rootFalse edgeFalse pathv) (parity_mem.mp hsrc).1 qx hx⟩

end PEqualNP.Outside.L_pcx_712.Orientation
namespace PEqualNP.Outside.L_pcx_712.Orientation

theorem two_cover_sources {S T : Finset ℕ} {root : ℕ}
    (rootLive : root ∈ T) (inLive : S ⊆ T) (small : S.card ≤ 2) :
    ∃ u v, u ∈ T ∧ v ∈ T ∧ u ≤ v ∧ (S.Nonempty → u ∈ S ∧ v ∈ S) ∧ ∀ i ∈ S, i = u ∨ i = v := by
  by_cases h0 : S = ∅
  · exact ⟨root, root, rootLive, rootLive, Nat.le_refl _, by simp [h0], by simp [h0]⟩
  by_cases h1 : S.card = 1
  · obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp h1
    have live : u ∈ T := inLive (by simp)
    exact ⟨u,u,live,live,Nat.le_refl _,by simp,by simp⟩
  have htwo : 1 < S.card := by
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    omega
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp htwo
  have both : ({a,b} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
    · exact ha
    · exact hb
  have equal : ({a,b} : Finset ℕ) = S :=
    Finset.eq_of_subset_of_card_le both (by simpa [ne] using small)
  rcases le_total a b with ord | ord
  · refine ⟨a,b,inLive ha,inLive hb,ord,(fun _ => ⟨ha,hb⟩),?_⟩
    intro x hx
    simpa [← equal] using hx
  · refine ⟨b,a,inLive hb,inLive ha,ord,(fun _ => ⟨hb,ha⟩),?_⟩
    intro x hx
    have e : x = a ∨ x = b := by simpa [← equal] using hx
    exact e.symm

end PEqualNP.Outside.L_pcx_712.Orientation
namespace PEqualNP.Outside.L_pcx_712.Charge

open PEqualNP.Outside.L_pcx_712.Bridge PEqualNP.Outside.L_pcx_712.Graph PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_712.Orientation (neg loss_resolvent collision_heads_card)

variable {V : Type} [DecidableEq V]
variable {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {r : Nat}

def NegOnly (D : LinClause V) : Prop := ∀ q ∈ D, q.2 = false

def FirstUse (i j : Nat) : Prop :=
  Edge P i j ∧ P j = [] ∧ NegOnly (C j)

theorem unique_firstUse {i j k : Nat} (rule : Rule F C P i)
    (h : FirstUse (P := P) (C := C) i j) (g : FirstUse (P := P) (C := C) i k) : j = k := by
  rcases h with ⟨hj, _, hn⟩
  rcases g with ⟨hk, _, gn⟩
  rcases rule with ⟨p0, _⟩ | ⟨l, _, pl, _⟩ | ⟨l, _, m, _, pm, f, _, mf, _⟩
  · simp [Edge, p0] at hj
  · simp only [Edge, pl, List.mem_singleton] at hj hk
    exact hj.trans hk.symm
  · simp only [Edge, pm, List.mem_cons, List.not_mem_nil, or_false] at hj hk
    rcases hj with rfl | rfl
    · rcases hk with rfl | rfl
      · rfl
      · have no := gn (f, true) mf
        contradiction
    · have no := hn (f, true) mf
      contradiction

def Loss (i j : Nat) (v : V) : Prop :=
  Edge P i j ∧ P j ≠ [] ∧ neg v ∉ C i ∧ neg v ∈ C j

theorem loss_rule {i j : Nat} {v : V} (rule : Rule F C P i)
    (h : Loss (P := P) (C := C) i j v) :
    (P i = [j] ∧ ∀ a, LinClauseSat a (C j) → LinClauseSat a (C i)) ∨
    (∃ k, P i = [j, k] ∧ (({v}, true) : LinEq V) ∈ C k ∧
      C i = (C j).erase (neg v) ∪ (C k).erase ({v}, true)) := by
  obtain ⟨he, _, hi, hj⟩ := h
  rcases rule with ⟨p0, _⟩ | ⟨l, _, pl, hw⟩ | ⟨l, _, k, _, pr, f, _, hfk, rr⟩
  · simp [Edge, p0] at he
  · have eq : j = l := by simpa [Edge, pl] using he
    subst l
    exact Or.inl ⟨pl, hw⟩
  · have mem : neg v ∈ C l ∨ neg v ∈ C k := by
      simp only [Edge, pr, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> tauto
    obtain ⟨_, nk, mv⟩ := loss_resolvent rr hi mem
    have eq : j = l := by
      simp only [Edge, pr, List.mem_cons, List.not_mem_nil, or_false] at he
      exact he.resolve_right (fun e => nk (e ▸ hj))
    subst l
    subst f
    exact Or.inr ⟨k, pr, hfk, rr⟩

theorem loss_not_firstUse {i j k : Nat} {v : V} (rule : Rule F C P i)
    (h : Loss (P := P) (C := C) i j v) :
    ¬ FirstUse (P := P) (C := C) i k := by
  rintro ⟨ek, k0, kn⟩
  have j0 := h.2.1
  rcases loss_rule rule h with ⟨pl, _⟩ | ⟨m, pl, hm, _⟩
  · have eq : k = j := by simpa [Edge, pl] using ek
    exact j0 (eq ▸ k0)
  · simp only [Edge, pl, List.mem_cons, List.not_mem_nil, or_false] at ek
    rcases ek with rfl | rfl
    · exact j0 k0
    · have no := kn _ hm
      contradiction

theorem binary_loss_unique {i j k : Nat} {v w : V} (rule : Rule F C P i)
    (two : (P i).length = 2) (h : Loss (P := P) (C := C) i j v)
    (g : Loss (P := P) (C := C) i k w) : v = w := by
  rcases loss_rule rule h with ⟨e, _⟩ | ⟨a, e, _, rv⟩
  · simp [e] at two
  rcases loss_rule rule g with ⟨f, _⟩ | ⟨b, f, _, _⟩
  · simp [f] at two
  have same : j = k := (List.cons.inj (e.symm.trans f)).1
  subst k
  have has := g.2.2.2
  by_contra ne
  apply g.2.2.1
  rw [rv]
  refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, has⟩)
  intro he
  apply ne
  simpa [neg] using (congrArg Prod.fst he).symm

theorem first_loss {E : Nat → Nat → Prop} {i j : Nat} {v : V}
    (w : Walk E i j) (h0 : neg v ∉ C i) (h1 : neg v ∈ C j) :
    ∃ p q, Walk (fun u v' => E u v' ∧ neg v ∉ C v') i p ∧
       E p q ∧ Walk E q j ∧ neg v ∉ C p ∧ neg v ∈ C q := by
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact (h0 h1).elim
  | @head i x e w ih =>
    by_cases hx : neg v ∈ C x
    · exact ⟨i, x, .refl, e, w, h0, hx⟩
    · obtain ⟨p, q, pr, ep, suf, np, yq⟩ := ih hx
      exact ⟨p, q, .head ⟨e, hx⟩ pr, ep, suf, np, yq⟩

abbrev Grid := Fin 4 × Fin 3
abbrev Collision := {t : Fin 4 × Fin 4 × Fin 3 // t.1 < t.2.1}

def first (k : Collision) : Grid := (k.val.1, k.val.2.2)
def second (k : Collision) : Grid := (k.val.2.1, k.val.2.2)
def collision (k : Collision) : LinClause Grid := {neg (first k), neg (second k)}

theorem nCollision : Fintype.card Collision = 18 := by decide +kernel

theorem collision_injective : Function.Injective collision := by decide +kernel

theorem collision_negative (k : Collision) : NegOnly (collision k) := by
  intro a ha
  simp only [collision, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl <;> rfl

theorem heads_large (endpoint : Collision → Grid)
    (each : ∀ k, endpoint k = first k ∨ endpoint k = second k) :
    9 ≤ (Finset.univ.image endpoint).card := by
  apply collision_heads_card
  intro i j h ne
  rcases lt_or_gt_of_ne ne with ij | ji
  · let k : Collision := ⟨(i,j,h), ij⟩
    have hm : endpoint k ∈ (Finset.univ.image endpoint : Finset Grid) := Finset.mem_image.2 ⟨_, by simp, rfl⟩
    rcases each k with eq | eq
    · simpa [k, eq, first] using Or.inl (b := (j,h) ∈ (Finset.univ.image endpoint : Finset Grid)) hm
    · simpa [k, eq, second] using Or.inr (a := (i,h) ∈ (Finset.univ.image endpoint : Finset Grid)) hm
  · let k : Collision := ⟨(j,i,h), ji⟩
    have hm : endpoint k ∈ (Finset.univ.image endpoint : Finset Grid) := Finset.mem_image.2 ⟨_, by simp, rfl⟩
    rcases each k with eq | eq
    · simpa [k, eq, first] using Or.inr (a := (i,h) ∈ (Finset.univ.image endpoint : Finset Grid)) hm
    · simpa [k, eq, second] using Or.inl (b := (j,h) ∈ (Finset.univ.image endpoint : Finset Grid)) hm

theorem collision_charges {F : Set (LinClause Grid)} {C : ClauseMap Grid}
    {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (axes : 22 ≤ (WithArity P r 0).card)
    (good : Nat → Nat → Grid → Prop)
    (is_loss : ∀ i j v, good i j v → Loss (C := C) (P := P) i j v)
    (one_loss : ∀ i j k v w, i ∈ Live P r → good i j v → good i k w → v = w)
    (witnesses : ∀ k : Collision, ∃ i j, i ∈ Live P r ∧ Edge P i j ∧ P j = [] ∧ C j = collision k ∧
        ∃ v l t, (v = first k ∨ v = second k) ∧ l ∈ Live P r ∧ good l t v) :
    49 ≤ (Live P r).card := by
  classical
  choose i j hi eij j0 cj kk using witnesses
  choose endpoint loss target endp loss_live loss_good using kk
  have firstuse (k : Collision) : FirstUse (C := C) (P := P) (i k) (j k) :=
    ⟨eij k, j0 k, cj k ▸ collision_negative k⟩
  have rule_live : ∀ u ∈ Live P r, Rule F C P u := by
    intro u hu
    exact rules _ (walk_le (bounded_edge rules) ((live_iff rules).1 hu))
  have ii : Function.Injective i := by
    intro k l eq
    have same := unique_firstUse (rule_live (i k) (hi k)) (firstuse k) (eq ▸ firstuse l)
    have e := (cj k).symm.trans ((congrArg C same).trans (cj l))
    exact collision_injective e
  let I := Finset.univ.image i
  have ic : I.card = 18 := by simp [I, Finset.card_image_of_injective _ ii, nCollision]
  let S := Finset.univ.image endpoint
  have sc : 9 ≤ S.card := heads_large endpoint endp
  have all : ∀ v ∈ S, ∃ l t, l ∈ Live P r ∧ good l t v := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨loss k, target k, loss_live k, loss_good k⟩
  choose ll tt hl ht using all
  let L := S.attach.image (fun v => ll v.val v.property)
  have lc : L.card = S.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a b ee
    apply Subtype.ext
    change ll a.val a.property = ll b.val b.property at ee
    have hb := ht b.val b.property
    rw [← ee] at hb
    exact one_loss _ _ _ _ _ (hl a.val a.property) (ht a.val a.property) hb
  let A := WithArity P r 0
  have Asub : A ⊆ Live P r := Finset.filter_subset _ _
  have Isub : I ⊆ Live P r := by
    intro u hu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hu
    exact hi k
  have Lsub : L ⊆ Live P r := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hu
    exact hl v.val v.property
  have AI : Disjoint A I := by
    apply Finset.disjoint_left.2
    intro u au iu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 iu
    have p0 := (Finset.mem_filter.1 au).2
    simp at p0
    have ee := eij k
    simp [Edge, p0] at ee
  have AL : Disjoint A L := by
    apply Finset.disjoint_left.2
    intro u au lu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 lu
    have p0 := (Finset.mem_filter.1 au).2
    simp at p0
    have ee := (is_loss _ _ _ (ht v.val v.property)).1
    simp [Edge, p0] at ee
  have IL : Disjoint I L := by
    apply Finset.disjoint_left.2
    intro u iu lu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 lu
    obtain ⟨k, _, e⟩ := Finset.mem_image.1 iu
    exact loss_not_firstUse (rule_live _ (hl v.val v.property))
      (is_loss _ _ _ (ht v.val v.property)) (e ▸ firstuse k)
  have hist : A ∪ I ∪ L ⊆ Live P r :=
    Finset.union_subset (Finset.union_subset Asub Isub) Lsub
  have bound := Finset.card_le_card hist
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨AL, IL⟩),
    Finset.card_union_of_disjoint AI, ic, lc] at bound
  change 22 ≤ A.card at axes
  omega

open PEqualNP.Outside.L_pcx_712.Orientation (weak_lost_neg_injective)

def SmallForms (D : LinClause V) : Prop :=
  ∃ q : Finset V, ∀ e ∈ D, e.1.card = 1 ∨ e.1 = q

def GoodLoss (i j : Nat) (v : V) : Prop :=
  Loss (C := C) (P := P) i j v ∧ (∃ a, FalseAt C a i) ∧
    ((P i).length = 2 ∨ SmallForms (C i))

theorem good_unique {i j k : Nat} {v w : V} (rule : Rule F C P i)
    (h : GoodLoss (C := C) (P := P) i j v)
    (g : GoodLoss (C := C) (P := P) i k w) : v = w := by
  obtain ⟨hl, ⟨a, ff⟩, two | ⟨q, shape⟩⟩ := h
  · exact binary_loss_unique rule two hl g.1
  · rcases loss_rule rule hl with ⟨vj, weak⟩ | ⟨l, vv, _, _⟩
    · have eq : k = j := by simpa [Edge, vj] using g.1.1
      subst k
      exact weak_lost_neg_injective shape weak ff hl.2.2.2 g.1.2.2.2 hl.2.2.1 g.1.2.2.1
    · exact binary_loss_unique rule (by simp [vv]) hl g.1

theorem collision_residue {F : Set (LinClause Grid)} {C : ClauseMap Grid}
    {P : Parents} {i j : Nat} {k : Collision} (rule : Rule F C P i)
    (he : Edge P i j) (cj : C j = collision k) (two : (P i).length = 2) :
    neg (first k) ∈ C i ∨ neg (second k) ∈ C i := by
  rcases rule with ⟨p0, _⟩ | ⟨l, _, p1, _⟩ | ⟨l, _, m, _, pm, f, fl, fm, rr⟩
  · simp [p0] at two
  · simp [p1] at two
  · simp only [Edge, pm, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · have first_ne_second : first k ≠ second k := fun eq => (ne_of_lt k.property) (congrArg Prod.fst eq)
      rw [cj] at fl rr
      have opts : (f, false) = neg (first k) ∨ (f, false) = neg (second k) := by
        simpa only [collision, Finset.mem_insert, Finset.mem_singleton] using fl
      rcases opts with ho | ho
      · right
        rw [rr]
        exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun eq => first_ne_second
          ((Finset.singleton_inj.1 (congrArg Prod.fst (eq.trans ho))).symm), by simp [collision]⟩)
      · left
        rw [rr]
        exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun eq => first_ne_second
          (Finset.singleton_inj.1 (congrArg Prod.fst (eq.trans ho))), by simp [collision]⟩)
    · have zz := collision_negative k (f, true) (cj ▸ fm)
      contradiction

def Mark (C : ClauseMap V) (P : Parents) (r : Nat) (a : V → Bool) (i j : Nat) : Prop :=
  LocalEdge P r i j ∧ FalseAt C a j

omit [DecidableEq V] in
theorem rootRawAbsent {v : V} (h : ∀ a, FalseAt C a r) : neg v ∉ C r := by
  intro hm
  apply h (fun _ => false)
  exact ⟨_, hm, by simp [neg, LinEqSat]⟩

omit [DecidableEq V] in
theorem false_on_mark {a : V → Bool} {i j : Nat}
    (w : Walk (Mark C P r a) i j) (h : FalseAt C a i) : FalseAt C a j := by
  rcases w.cases_tail with rfl | ⟨k, _, hk⟩
  · exact h
  · exact hk.2

omit [DecidableEq V] in
theorem has_child_from_path {a : V → Bool} {i j k : Nat}
    (w : Walk (Mark C P r a) i j) (out : Edge P j k) : P i ≠ [] := by
  rcases w.cases_head with rfl | ⟨l, hl, _⟩
  · intro he
    simp [Edge, he] at out
  · intro he
    have ho := hl.1.2
    simp [Edge, he] at ho

def Recover (C : ClauseMap V) (P : Parents) (r : Nat) : Prop :=
  ∀ (a : V → Bool) i j v, P i = [j] → ¬ SmallForms (C i) →
    neg v ∈ C j → neg v ∉ C i →
    ∀ Q : Nat → Nat → Prop, (∀ {u z}, Q u z → Mark C P r a u z) →
      Walk Q r i → ∃ t, Walk Q r t ∧ Walk Q t i ∧ neg v ∈ C t

theorem charge_path {F : Set (LinClause Grid)} {C : ClauseMap Grid}
    {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (fr : ∀ a, FalseAt C a r) (rootInternal : P r ≠ []) (recover : Recover C P r)
    (k : Collision) (crit : ∃ a, ∀ D ∈ F, ¬ LinClauseSat a D → D = collision k) :
    ∃ i j, i ∈ Live P r ∧ Edge P i j ∧ P j = [] ∧ C j = collision k ∧
      ∃ v l t, (v = first k ∨ v = second k) ∧ l ∈ Live P r ∧
        GoodLoss (C := C) (P := P) l t v := by
  classical
  obtain ⟨a, ua⟩ := crit
  obtain ⟨j, j0, jf, af, wj⟩ := localized_route rules a le_rfl (fr a)
  have cj : C j = collision k := ua _ jf af
  obtain ⟨i, wi0, ei0⟩ := wj.cases_tail.resolve_left (fun e => rootInternal (e ▸ j0))
  have wi : Walk (Mark C P r a) r i :=
    walk_sub (fun e => ⟨e.1, e.2.2⟩) wi0
  have ir : i ≤ r := ei0.1.1
  have eij : Edge P i j := ei0.1.2
  have fi := false_on_mark wi (fr a)
  have il := (live_iff rules).2 (walk_sub (fun e => e.1) wi)
  refine ⟨i, j, il, eij, j0, cj, ?_⟩
  have pay : ∃ v t, (v = first k ∨ v = second k) ∧ neg v ∈ C t ∧
      Walk (Mark C P r a) r t ∧ Walk (Mark C P r a) t i := by
    by_cases has : neg (first k) ∈ C i ∨ neg (second k) ∈ C i
    · rcases has with h | h
      · exact ⟨first k, i, Or.inl rfl, h, wi, .refl⟩
      · exact ⟨second k, i, Or.inr rfl, h, wi, .refl⟩
    push Not at has
    have possible : ∀ u, P i = [u] → u = j := by
      intro u pu
      exact (by simpa [Edge, pu] using eij : j = u).symm
    have ic := rules i ir
    rcases ic with ⟨p0, _⟩ | ⟨u, _, pu, wu⟩ | ⟨u, _, z, _, e, _⟩
    · simp [Edge, p0] at eij
    · have ji := possible u pu
      subst u
      have fv : neg (first k) ∈ C j := by simp [cj, collision]
      have sv : neg (second k) ∈ C j := by simp [cj, collision]
      have nonsmall : ¬ SmallForms (C i) := by
        rintro ⟨q, sq⟩
        have hh := weak_lost_neg_injective sq wu fi fv sv has.1 has.2
        exact (ne_of_lt k.property) (congrArg Prod.fst hh)
      obtain ⟨t, wt, ws, ht⟩ := recover a i j (first k) pu nonsmall fv has.1 _ (fun e => e) wi
      exact ⟨first k, t, Or.inl rfl, ht, wt, ws⟩
    · exact False.elim ((collision_residue (rules i ir) eij cj (by simp [e])).elim has.1 has.2)
  obtain ⟨v, t, hv, tv, wt, ti⟩ := pay
  have nr := rootRawAbsent (v := v) fr
  obtain ⟨l, u, pre, edge, suffix, nv, pv⟩ := first_loss (C := C) wt nr tv
  have marked : Walk (Mark C P r a) r l := walk_sub (fun e => e.1) pre
  have fl := false_on_mark marked (fr a)
  have ll := (live_iff rules).2 (walk_sub (fun e => e.1) marked)
  have hinternal := has_child_from_path (suffix.trans ti) eij
  have loss : Loss (C := C) (P := P) l u v := ⟨edge.1.2, hinternal, nv, pv⟩
  have shape : (P l).length = 2 ∨ SmallForms (C l) := by
    rcases loss_rule (rules l edge.1.1) loss with ⟨pu, _⟩ | ⟨x, pe, _, _⟩
    · right
      by_contra h
      obtain ⟨z, wz, _, nz⟩ := recover a l u v pu h pv nv _ (fun e => e.1) pre
      rcases wz.cases_tail with e | ⟨z0, _, e⟩
      · exact nr (e ▸ nz)
      · exact e.2 nz
    · left
      simp [pe]
  exact ⟨v, l, u, hv, ll, loss, ⟨a, fl⟩, shape⟩

theorem low_bound_of_recover {F : Set (LinClause Grid)} {C : ClauseMap Grid}
    {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (fr : ∀ a, FalseAt C a r) (rootInternal : P r ≠ [])
    (axes : 22 ≤ (WithArity P r 0).card) (recover : Recover C P r)
    (crits : ∀ k : Collision, ∃ a, ∀ D ∈ F, ¬ LinClauseSat a D → D = collision k) :
    49 ≤ (Live P r).card := by
  apply collision_charges rules axes (GoodLoss (C := C) (P := P)) (fun _ _ _ h => h.1)
  · intro i j k v w il h g
    have ir := walk_le (bounded_edge rules) ((live_iff rules).1 il)
    exact good_unique (rules i ir) h g
  · exact fun k => charge_path rules fr rootInternal recover k (crits k)

end PEqualNP.Outside.L_pcx_712.Charge
namespace PEqualNP.Outside.L_pcx_712.Strip

open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Graph

variable {V : Type} [DecidableEq V]

def strip (D : LinClause V) : LinClause V := D.filter (fun q => q.1 ≠ ∅)

omit [DecidableEq V] in
theorem no_false_empty {D : LinClause V} (live : ∃ a, ¬ LinClauseSat a D) :
    (∅, false) ∉ D := by
  intro hm
  obtain ⟨a,ha⟩ := live
  exact ha ⟨_,hm,by simp [LinEqSat]⟩

theorem strip_sat {D : LinClause V} (live : ∃ a, ¬ LinClauseSat a D) (a : V → Bool) :
    LinClauseSat a (strip D) ↔ LinClauseSat a D := by
  constructor
  · rintro ⟨q, hq, hs⟩
    exact ⟨q, (Finset.mem_filter.1 hq).1, hs⟩
  · rintro ⟨⟨f,b⟩, hq, hs⟩
    have hn : f ≠ ∅ := by
      rintro rfl
      cases b
      · exact no_false_empty live hq
      · simp [LinEqSat] at hs
    exact ⟨_, Finset.mem_filter.2 ⟨hq,hn⟩,hs⟩

theorem nonempty_equation_sat (q : LinEq V) (hn : q.1 ≠ ∅) :
    ∃ a : V → Bool, LinEqSat a q := by
  rcases q with ⟨f,b⟩
  cases b
  · exact ⟨fun _ => false, by simp [LinEqSat]⟩
  · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.2 hn
    let a := fun j : V => decide (j = v)
    have fe : f.filter (fun j => a j = true) = {v} := by
      ext j
      simp only [a, Finset.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hv, h⟩⟩
    exact ⟨a, by simp [LinEqSat, fe]⟩

theorem strip_false {D : LinClause V} (h : ∀ a, ¬ LinClauseSat a D) : strip D = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro q hq
  obtain ⟨hm,hn⟩ := Finset.mem_filter.1 hq
  obtain ⟨a,ha⟩ := nonempty_equation_sat q hn
  exact h a ⟨q,hm,ha⟩

theorem strip_ax {D : LinClause V} (axes : ∀ q ∈ D, q.1.card = 1) : strip D = D := by
  refine Finset.filter_true_of_mem ?_
  intro q hq he
  have eq := axes q hq
  simp [he] at eq

theorem strip_rules {F : Set (LinClause V)} {C : ClauseMap V}
    {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (useful : ∀ i ≤ r, ∃ a, FalseAt C a i)
    (pure : ∀ D ∈ F, ∀ q ∈ D, q.1.card = 1) :
    ∀ i ≤ r, Rule F (fun i => strip (C i)) P i := by
  intro i hi
  rcases rules i hi with ⟨p0, f⟩ | ⟨j,ji,p1,hw⟩ | ⟨j,ji,k,ki,p2,g,hj,hk,hr⟩
  · exact Or.inl ⟨p0, by simpa only [strip_ax (pure _ f)] using f⟩
  · refine Or.inr (Or.inl ⟨j,ji,p1,fun a ha => ?_⟩)
    have hs := strip_sat (useful j (ji.le.trans hi)) a
    exact (strip_sat (useful i hi) a).2 (hw a (hs.1 ha))
  · have nz : g ≠ ∅ := by
      rintro rfl
      exact no_false_empty (useful j (ji.le.trans hi)) hj
    refine Or.inr (Or.inr ⟨j,ji,k,ki,p2,g,Finset.mem_filter.2 ⟨hj,nz⟩,
      Finset.mem_filter.2 ⟨hk,nz⟩,?_⟩)
    simp [strip, hr, Finset.filter_erase, Finset.filter_union]

theorem php_pure {D : LinClause (Fin 4 × Fin 3)}
    (h : D ∈ (linOfClause '' PHP 4 3)) : ∀ q ∈ D, q.1.card = 1 := by
  obtain ⟨C, _, rfl⟩ := h
  intro q hq
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.1 hq
  simp

end PEqualNP.Outside.L_pcx_712.Strip
namespace PEqualNP.Outside.L_pcx_712.Recovery

open PEqualNP.Outside.L_pcx_712.Graph PEqualNP.Outside.L_pcx_712.Bridge PEqualNP.Outside.L_pcx_712.Charge PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_712.Orientation

variable {V : Type} [DecidableEq V]

theorem weaken_edge {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents}
    {i j : Nat} (rule : Rule F C P i)
    (hw : (P i).length = 1) (he : Edge P i j) :
    ∀ a, LinClauseSat a (C j) → LinClauseSat a (C i) := by
  rcases rule with ⟨p0, _⟩ | ⟨k, _, p1, wk⟩ | ⟨k, _, l, _, p2, _⟩
  · simp [p0] at hw
  · have eq : j = k := by simpa [Edge, p1] using he
    exact eq.symm ▸ wk
  · simp [p2] at hw

theorem recover_of_few {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents}
    {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (pure : ∀ D ∈ F, ∀ q ∈ D, q.1.card = 1)
    (root : C r = ∅) (live : ∀ i ≤ r, ∃ a, FalseAt C a i)
    (few : (WithArity P r 1).card ≤ 2) : Recover C P r := by
  have rt : r ∈ Live P r := (live_iff rules).2 .refl
  obtain ⟨u,v,_,hv,order,real,cover⟩ :=
    two_cover_sources rt (Finset.filter_subset _ _) few
  have weak_cover : ∀ i, PEqualNP.Outside.L_pcx_712.ParShape.Reach (PEqualNP.Outside.L_pcx_712.ParShape.clip P r) r i →
      (P i).length = 1 → i = u ∨ i = v := by
    intro i w h
    have wr := walk_sub (fun e => PEqualNP.Outside.L_pcx_712.ParShape.edge_clip.mp e) w
    exact cover i (Finset.mem_filter.2 ⟨(live_iff rules).2 wr,h⟩)
  have R : ParityRules C (PEqualNP.Outside.L_pcx_712.ParShape.clip P r) r u v :=
    PEqualNP.Outside.L_pcx_712.ParShape.mk_rules rules pure root live weak_cover
  intro a i j x pj wide hn hg Q sub path
  have sub_clip : ∀ {h k}, Q h k → PEqualNP.Outside.L_pcx_712.ParShape.Edge (PEqualNP.Outside.L_pcx_712.ParShape.clip P r) h k :=
    fun e => PEqualNP.Outside.L_pcx_712.ParShape.edge_clip.mpr (sub e).1
  have rpath : PEqualNP.Outside.L_pcx_712.ParShape.Reach (PEqualNP.Outside.L_pcx_712.ParShape.clip P r) r i := walk_sub sub_clip path
  have lm : i ∈ Live P r := (live_iff rules).2 (walk_sub (fun h => (sub h).1) path)
  have one : (P i).length = 1 := by simp [pj]
  have im : i ∈ WithArity P r 1 := Finset.mem_filter.2 ⟨lm,one⟩
  have loc := cover i im
  have iu := wide_source_is_older R order rpath loc wide
  have vweak := (Finset.mem_filter.1 (real ⟨i,im⟩).2).2
  have wi : i ≤ r := walk_le (bounded_edge rules) ((live_iff rules).1 lm)
  have wv : v ≤ r := walk_le (bounded_edge rules) ((live_iff rules).1 hv)
  have old := weaken_edge (rules i wi) one (j := j) (by simp [Edge,pj])
  have newer : ∀ k, PEqualNP.Outside.L_pcx_712.ParShape.Edge (PEqualNP.Outside.L_pcx_712.ParShape.clip P r) v k →
      ∀ a, LinClauseSat a (C k) → LinClauseSat a (C v) := by
    intro k ek
    exact weaken_edge (rules v wv) vweak (PEqualNP.Outside.L_pcx_712.ParShape.edge_clip.mp ek).2
  subst i
  have rf : FalseAt C a r := by simp [FalseAt,root,LinClauseSat]
  obtain ⟨pr,post,ax⟩ := recover_large_weak R order wide old newer sub_clip
    rf (fun e => (sub e).2) path hn hg
  exact ⟨v,pr,post,ax⟩

end PEqualNP.Outside.L_pcx_712.Recovery
namespace PEqualNP.Outside.L_pcx_712.Rows
open PEqualNP.ProofComplexity
abbrev Row := Fin 4
abbrev Hole := Fin 3
abbrev V := Row × Hole
abbrev C := Clause V

def rowAx (i : Row) : C := (Finset.univ : Finset Hole).image (fun j => ((i, j), true))

def colAx (i k : Row) (j : Hole) : C := {((i, j), false), ((k, j), false)}

def Coll (N : C) : Prop := ∃ (i k : Row) (j : Hole), i ≠ k ∧ N = colAx i k j

theorem collisionPHP {B : C} (hB : Coll B) : B ∈ PHP 4 3 := by
  obtain ⟨i, k, j, hik, rfl⟩ := hB
  exact Or.inr ⟨i, k, j, hik, rfl⟩
theorem phpCases {B : C} : B ∈ PHP 4 3 ↔ (∃ r : Row, B = rowAx r) ∨ Coll B := by
  change ((∃ r : Row, B = rowAx r) ∨ (∃ i k : Row, ∃ j : Hole, i ≠ k ∧ B = colAx i k j)) ↔ _
  rfl

def rowMatch (i : Row) (v : V) : Bool :=
  (v.1 != i) && ((if v.1.val < i.val then v.1.val else v.1.val - 1) == v.2.val)

theorem rowMatch_spec :
    ∀ i : Row,
      (∀ j : Hole, rowMatch i (i, j) = false) ∧
      (∀ r : Row, r ≠ i → ∃ j : Hole, rowMatch i (r, j) = true) ∧
      (∀ r s : Row, ∀ j : Hole, rowMatch i (r, j) = true → rowMatch i (s, j) = true → r = s) := by
  decide +kernel

def colMatch (i k : Row) (j : Hole) (v : V) : Bool :=
  if v.1 == i || v.1 == k then v.2 == j
  else if v.2 == j then false
  else
    let rk := v.1.val - (if i.val < v.1.val then 1 else 0) - (if k.val < v.1.val then 1 else 0)
    let hq := v.2.val - (if j.val < v.2.val then 1 else 0)
    rk == hq

theorem colMatch_spec :
    ∀ i k : Row, ∀ j : Hole, i ≠ k →
      colMatch i k j (i, j) = true ∧
      colMatch i k j (k, j) = true ∧
      (∀ r : Row, ∃ q : Hole, colMatch i k j (r, q) = true) ∧
      (∀ r s : Row, ∀ q : Hole, r ≠ s →
        colMatch i k j (r, q) = true → colMatch i k j (s, q) = true →
        q = j ∧ ((r = i ∧ s = k) ∨ (r = k ∧ s = i))) := by
  decide +kernel

theorem satRowOf {a : V → Bool} {r : Row} {j : Hole} (h : a (r, j) = true) :
    ClauseSat a (rowAx r) :=
  ⟨((r, j), true), Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, h⟩

theorem satColOf {a : V → Bool} {r s : Row} {j : Hole}
    (h : ¬ (a (r, j) = true ∧ a (s, j) = true)) : ClauseSat a (colAx r s j) := by
  by_cases hr : a (r, j) = true
  · by_cases hs : a (s, j) = true
    · exact (h ⟨hr, hs⟩).elim
    · exact ⟨((s, j), false), by simp [colAx], Bool.eq_false_iff.mpr hs⟩
  · exact ⟨((r, j), false), by simp [colAx], Bool.eq_false_iff.mpr hr⟩

theorem critical {B : C} (hB : B ∈ PHP 4 3) :
    ∃ a : V → Bool, ¬ ClauseSat a B ∧ ∀ D ∈ PHP 4 3, D ≠ B → ClauseSat a D := by
  rcases phpCases.mp hB with ⟨i, rfl⟩ | ⟨i, k, j, hik, rfl⟩
  · obtain ⟨h0, hrow, hinj⟩ := rowMatch_spec i
    refine ⟨rowMatch i, ?_, ?_⟩
    · rintro ⟨l, hl, hal⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
      have := h0 j
      simp [this] at hal
    · intro D hD hne
      rcases phpCases.mp hD with ⟨r, rfl⟩ | ⟨r, s, q, hrs, rfl⟩
      · have hri : r ≠ i := fun e => hne (congrArg rowAx e)
        obtain ⟨j, hj⟩ := hrow r hri
        exact satRowOf hj
      · exact satColOf (fun ⟨hr, hs⟩ => hrs (hinj r s q hr hs))
  · obtain ⟨hi, hk, hrow, hinj⟩ := colMatch_spec i k j hik
    refine ⟨colMatch i k j, ?_, ?_⟩
    · rintro ⟨l, hl, hal⟩
      simp only [colAx, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · simp [hi] at hal
      · simp [hk] at hal
    · intro D hD hne
      rcases phpCases.mp hD with ⟨r, rfl⟩ | ⟨r, s, q, hrs, rfl⟩
      · obtain ⟨q, hq⟩ := hrow r
        exact satRowOf hq
      · apply satColOf
        intro ⟨hr, hs⟩
        obtain ⟨hqj, ⟨hri, hsk⟩ | ⟨hrk, hsi⟩⟩ := hinj r s q hrs hr hs
        · rw [hri, hsk, hqj] at hne; exact hne rfl
        · rw [hrk, hsi, hqj] at hne; exact hne (Finset.pair_comm ((k, j), false) ((i, j), false))

def collisionBank : Finset C :=
  ((Finset.univ : Finset (Row × Row × Hole)).filter (fun p => p.1 < p.2.1)).image
    (fun p => colAx p.1 p.2.1 p.2.2)

theorem mem_collisionBank (B : C) : B ∈ collisionBank ↔ Coll B := by
  unfold collisionBank
  constructor
  · intro hB
    obtain ⟨⟨i, k, j⟩, hp, he⟩ := Finset.mem_image.mp hB
    exact ⟨i, k, j, ne_of_lt (Finset.mem_filter.mp hp).2, he.symm⟩
  · rintro ⟨i, k, j, hik, rfl⟩
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · exact Finset.mem_image.mpr ⟨(i, k, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · refine Finset.mem_image.mpr ⟨(k, i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      exact Finset.pair_comm ((k, j), false) ((i, j), false)

theorem collisionBank_card : collisionBank.card = 18 := by decide +kernel

def axiomBank : Finset C :=
  (Finset.univ.image (fun r : Row => rowAx r)) ∪ collisionBank

theorem mem_axiomBank (B : C) : B ∈ axiomBank ↔ B ∈ PHP 4 3 := by
  rw [phpCases]
  simp only [axiomBank, Finset.mem_union, mem_collisionBank, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro (⟨r, he⟩ | h)
    · exact Or.inl ⟨r, he.symm⟩
    · exact Or.inr h
  · rintro (⟨r, he⟩ | h)
    · exact Or.inl ⟨r, he.symm⟩
    · exact Or.inr h

theorem axiomBank_card : axiomBank.card = 22 := by decide +kernel
def asg (h : Hole → Row) (v : V) : Bool := decide (h v.2 = v.1)
theorem asg_sat_coll (h : Hole → Row) {N : C} (hN : Coll N) : ClauseSat (asg h) N := by
  obtain ⟨i, k, j, hik, rfl⟩ := hN
  by_cases hi : h j = i
  · refine ⟨((k, j), false), by simp [colAx], ?_⟩
    simp [asg, hi, hik]
  · refine ⟨((i, j), false), by simp [colAx], ?_⟩
    simp [asg, hi]
theorem singleton_sat (a : V → Bool) (v : V) (s : Bool) :
    LinEqSat a ({v}, s) ↔ a v = s := by
  cases hv : a v <;> cases s <;> simp [LinEqSat, Finset.filter_singleton, hv]

theorem linear_iff (a : V → Bool) (C : Clause V) :
    LinClauseSat a (linOfClause C) ↔ ClauseSat a C := by
  simp only [LinClauseSat, linOfClause, Finset.mem_image, ClauseSat]
  constructor
  · rintro ⟨q, ⟨⟨v,s⟩, hs, rfl⟩, hq⟩
    exact ⟨(v,s), hs, (singleton_sat _ _ _).1 hq⟩
  · rintro ⟨⟨v,s⟩, hs, hv⟩
    exact ⟨({v},s), ⟨(v,s), hs, rfl⟩, (singleton_sat _ _ _).2 hv⟩
end PEqualNP.Outside.L_pcx_712.Rows
namespace PEqualNP.Outside.L_pcx_712.Occupancy

open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Rows

abbrev Point := Hole → Row
abbrev Form := Finset V
def misses (i : Row) (h : Point) : Prop := ∀ j, h j ≠ i
def test (f : Form) (h : Point) : Bool := decide (Odd (f.filter (fun v => asg h v = true)).card)
def bad (D : LinClause V) (h : Point) : Prop := ¬ LinClauseSat (asg h) D

theorem bad_row (i : Row) (h : Point) : bad (linOfClause (rowAx i)) h ↔ misses i h := by
  rw [bad, linear_iff]
  constructor
  · intro hn j e
    exact hn (satRowOf (by simp [asg,e] : asg h (i,j) = true))
  · rintro m ⟨q,hq,sat⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    simp [asg, m j] at sat

theorem bad_ax {D : LinClause V} (hd : D ∈ linOfClause '' PHP 4 3)
    {h : Point} (hh : bad D h) : ∃ i, ∀ g, bad D g → misses i g := by
  obtain ⟨B,hB,rfl⟩ := hd
  rcases phpCases.mp hB with ⟨i,rfl⟩ | col
  · exact ⟨i,fun g => (bad_row i g).1⟩
  · exact (hh ((linear_iff _ _).2 (asg_sat_coll h col))).elim

def oddBits (p : Hole → Bool) : Bool := decide (Odd (Finset.univ.filter (fun j => p j = true)).card)

theorem test_bits (f : Form) (h : Point) :
    test f h = oddBits (fun j => decide ((h j, j) ∈ f)) := by
  let emb : Hole ↪ V := ⟨fun j => (h j, j), fun _ _ e => congrArg Prod.snd e⟩
  have he : f.filter (fun v => asg h v = true) =
      (Finset.univ.filter (fun j => (h j,j) ∈ f)).map emb := by
    ext v
    rcases v with ⟨i,j⟩
    simp only [Finset.mem_filter, asg, decide_eq_true_eq, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨mem,e⟩
      subst i
      exact ⟨j,mem,rfl⟩
    · rintro ⟨k,mem,eq⟩
      change (h k,k) = (i,j) at eq
      cases eq
      exact ⟨mem,rfl⟩
  simp [test, oddBits, he]

def mix (p q s : Hole → Bool) (j : Hole) : Bool := if s j then q j else p j

theorem toggle_exists (p q t u : Hole → Bool) :
    ∃ s : Hole → Bool, (∃ j, s j = true) ∧ oddBits (mix p q s) = oddBits p ∧
      oddBits (mix t u s) = oddBits t := by
  revert p q t u
  decide +kernel

/-- Two parity observations cannot certify that a pigeon is missing. -/
theorem escape (f g : Form) (h : Point) (i : Row) :
    ∃ h' : Point, test f h' = test f h ∧ test g h' = test g h ∧ ¬ misses i h' := by
  obtain ⟨s,⟨j,hj⟩,hf,hg⟩ := toggle_exists
    (fun j => decide ((h j,j) ∈ f)) (fun j => decide ((i,j) ∈ f))
    (fun j => decide ((h j,j) ∈ g)) (fun j => decide ((i,j) ∈ g))
  let h' : Point := fun j => if s j then i else h j
  have bits (a : Form) : (fun j : Hole => decide ((h' j,j) ∈ a)) =
      mix (fun j => decide ((h j,j) ∈ a)) (fun j => decide ((i,j) ∈ a)) s := by
    funext j
    cases hs : s j <;> simp [h', mix, hs]
  refine ⟨h', ?_, ?_, fun m => m j (by simp [h', hj])⟩
  · simpa only [test_bits, bits] using hf
  · simpa only [test_bits, bits] using hg

theorem single_missing : ∀ i : Row, ∃ h : Point, ∀ j, misses j h → j = i := by
  unfold misses
  decide +kernel

theorem eq_sat (h : Point) (q : LinEq V) : LinEqSat (asg h) q ↔ test q.1 h = q.2 := by
  cases b : q.2 <;> simp [LinEqSat, test, b]

end PEqualNP.Outside.L_pcx_712.Occupancy


namespace PEqualNP.Outside.L_pcx_712.Occupancy

open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Rows

abbrev Source := Row ⊕ Nat
def holds (C : Nat → LinClause V) (x : Source) (h : Point) : Prop :=
  match x with
  | .inl row => misses row h
  | .inr i => bad (C i) h

def allowed (S : Finset Nat) (i : Nat) (x : Source) : Prop :=
  match x with
  | .inl _ => True
  | .inr j => j ∈ S ∧ j < i

structure Program (C : Nat → LinClause V) (S : Finset Nat) where
  pivot : Nat → Form
  next : Nat → Bool → Source
  older : ∀ i ∈ S, ∀ b, allowed S i (next i b)
  route : ∀ i ∈ S, ∀ h, bad (C i) h → holds C (next i (test (pivot i) h)) h

variable {C : Nat → LinClause V} {S : Finset Nat}
def entry (p : Program C S) (i : Nat) : Prop := ∃ b row, p.next i b = .inl row

/-- At the earliest gate covering a nonempty halfspace, both parents are gates.
The whole space is also a halfspace, using the zero test. -/
theorem first_half (p : Program C S) (f : Form) (b : Bool) (x : Point)
    (hx : test f x = b) (i : Nat) (hi : i ∈ S)
    (covers : ∀ h, test f h = b → bad (C i) h)
    (minimal : ∀ j < i, j ∈ S → ¬ ∀ h, test f h = b → bad (C j) h) : ¬ entry p i := by
  rintro ⟨branch,row,leaf⟩
  have empty : ∀ h, test f h = b → test (p.pivot i) h ≠ branch := by
    intro h hh hb
    obtain ⟨g,gf,gt,hit⟩ := escape f (p.pivot i) h row
    have rr := p.route i hi g (covers g (gf.trans hh))
    rw [gt,hb,leaf] at rr
    exact hit rr
  have flip : ∀ h, test f h = b → test (p.pivot i) h = !branch := by
    intro h hh
    exact (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ (empty h hh)
  have other : ∀ h, test f h = b → holds C (p.next i (!branch)) h := by
    intro h hh
    simpa only [flip h hh] using p.route i hi h (covers h hh)
  cases eq : p.next i (!branch) with
  | inl k =>
    obtain ⟨g,gf,_,hit⟩ := escape f f x k
    exact hit (by simpa only [eq,holds] using other g (gf.trans hx))
  | inr j =>
    have ord := p.older i hi (!branch)
    rw [eq] at ord
    exact minimal j ord.2 ord.1 (by simpa only [eq,holds] using other)

/-- The first whole-space gate and the first gate on each of its two sides are distinct. -/
theorem internal_three (p : Program C S) (full : ∃ i ∈ S, ∀ h, bad (C i) h) :
    ∃ a b c, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ¬ entry p a ∧ ¬ entry p b ∧ ¬ entry p c := by
  classical
  let r := Nat.find full
  obtain ⟨hr,allr⟩ := Nat.find_spec full
  have early : ∀ j < r, j ∈ S → ¬ ∀ h, bad (C j) h :=
    fun j hj hm hh => Nat.find_min full hj ⟨hm,hh⟩
  have trivialTest (h : Point) : test ∅ h = false := by simp [test]
  have noR : ¬ entry p r := first_half p ∅ false (fun _ => 0) (trivialTest _) r hr
    (fun h _ => allr h) (fun j hj hm hh => early j hj hm (fun h => hh h (trivialTest h)))
  let f := p.pivot r
  have side (b : Bool) : ∃ j, j ∈ S ∧ j < r ∧ ∀ h, test f h = b → bad (C j) h := by
    cases e : p.next r b with
    | inl k => exact (noR ⟨b,k,e⟩).elim
    | inr j =>
      have ord := p.older r hr b
      rw [e] at ord
      refine ⟨j,ord.1,ord.2,?_⟩
      intro h hb
      have hh := p.route r hr h (allr h)
      simpa only [← show f = p.pivot r from rfl, hb,e,holds] using hh
  have nonemptySide (b : Bool) : ∃ h, test f h = b := by
    by_contra! hn
    obtain ⟨j,jm,lt,hj⟩ := side (!b)
    apply early j lt jm
    intro h
    apply hj
    exact (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ (hn h)
  let m := fun b => Nat.find (side b)
  have spec (b : Bool) := Nat.find_spec (side b)
  have internal (b : Bool) : ¬ entry p (m b) := by
    obtain ⟨x,hx⟩ := nonemptySide b
    exact first_half p f b x hx (m b) (spec b).1 (spec b).2.2 (fun j hj jm cov =>
      Nat.find_min (side b) hj ⟨jm, hj.trans (spec b).2.1, cov⟩)
  have ne : m false ≠ m true := by
    intro he
    apply early (m false) (spec false).2.1 (spec false).1
    intro h
    cases hb : test f h with
    | false => exact (spec false).2.2 h hb
    | true => rw [he]; exact (spec true).2.2 h hb
  exact ⟨m false,m true,r,(spec false).1,(spec true).1,hr,ne,
    ne_of_lt (spec false).2.1,ne_of_lt (spec true).2.1,internal false,internal true,noR⟩

theorem first_point (p : Program C S) (full : ∃ i ∈ S, ∀ h, bad (C i) h) (h : Point) :
    ∃ i ∈ S, bad (C i) h ∧ ∃ b row, p.next i b = .inl row ∧ misses row h := by
  classical
  obtain ⟨r,hr,allr⟩ := full
  have ex : ∃ i, i ∈ S ∧ bad (C i) h := ⟨r,hr,allr h⟩
  let i := Nat.find ex
  obtain ⟨hi,hb⟩ := Nat.find_spec ex
  let b := test (p.pivot i) h
  have hh : holds C (p.next i b) h := p.route i hi h hb
  cases eq : p.next i b with
  | inl row => exact ⟨i,hi,hb,b,row,eq,by simpa only [eq,holds] using hh⟩
  | inr j =>
    have ord := p.older i hi b
    rw [eq] at ord
    exact (Nat.find_min ex ord.2 ⟨ord.1,by simpa only [eq,holds] using hh⟩).elim

/-- An affine falsification set with two row parents cannot cover a nonempty halfspace. -/
theorem pair_not_half (p : Program C S) {i : Nat} (hi : i ∈ S)
    (both : ∀ b, ∃ row, p.next i b = .inl row)
    (f : Form) (x : Point) : ¬ ∀ h, test f h = test f x → bad (C i) h := by
  intro cov
  obtain ⟨row,er⟩ := both (test (p.pivot i) x)
  obtain ⟨g,gf,gt,hit⟩ := escape f (p.pivot i) x row
  have rr := p.route i hi g (cov g gf)
  rw [gt,er] at rr
  exact hit rr

theorem six (p : Program C S) (full : ∃ i ∈ S, ∀ h, bad (C i) h) : 6 ≤ S.card := by
  classical
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc,na,nb,nc⟩ := internal_three p full
  let E := S.filter (entry p)
  have three : 3 ≤ (S \ E).card := by
    have sub : ({a,b,c} : Finset Nat) ⊆ S \ E := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp_all [E]
    simpa [ab,ac,bc] using Finset.card_le_card sub
  have partition := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (entry p) S)
  change (S \ E).card + E.card = S.card at partition
  by_contra! small
  have two : E.card ≤ 2 := by omega
  obtain ⟨r,hr,_⟩ := (show ∃ i ∈ S, ∀ h, bad (C i) h from full)
  obtain ⟨u,v,hu,hv,_,_,uv⟩ := PEqualNP.Outside.L_pcx_712.Orientation.two_cover_sources hr
    (show E ⊆ S from Finset.filter_subset _ _) two
  let gate (b : Bool) := if b then u else v
  have loc {i} (em : i ∈ E) : ∃ k, gate k = i := by
    rcases uv i em with e | e
    · exact ⟨true,e.symm⟩
    · exact ⟨false,e.symm⟩
  have allrows (row : Row) : ∃ t : Bool × Bool, p.next (gate t.1) t.2 = .inl row := by
    obtain ⟨h,only⟩ := single_missing row
    obtain ⟨i,im,_,s,k,hs,miss⟩ := first_point p full h
    obtain ⟨d,hd⟩ := loc (Finset.mem_filter.2 ⟨im,⟨s,k,hs⟩⟩)
    exact ⟨(d,s),by simpa only [hd, only k miss] using hs⟩
  choose slot spec using allrows
  have inj : Function.Injective slot := by
    intro k j eq
    exact Sum.inl.inj ((spec k).symm.trans (eq ▸ spec j))
  have onto := (Fintype.bijective_iff_injective_and_card slot).2
    ⟨inj,by decide +kernel⟩
  have terminals (d s : Bool) : ∃ row, p.next (gate d) s = .inl row := by
    obtain ⟨row,eq⟩ := onto.2 (d,s)
    exact ⟨row,by simpa only [eq] using spec row⟩
  have pairU := pair_not_half p hu (terminals true)
  have pairV := pair_not_half p hv (terminals false)
  have unionUV (h : Point) : bad (C u) h ∨ bad (C v) h := by
    obtain ⟨i,im,hi,s,k,hs,_⟩ := first_point p full h
    rcases uv i (Finset.mem_filter.2 ⟨im,⟨s,k,hs⟩⟩) with e | e
    · exact Or.inl (e ▸ hi)
    · exact Or.inr (e ▸ hi)
  have someSat : ∃ x, ¬ bad (C u) x := by
    by_contra! allU
    exact pairU ∅ (fun _ => 0) (fun h _ => allU h)
  obtain ⟨x,sat⟩ := someSat
  obtain ⟨q,hq,qx⟩ := Classical.byContradiction (p := LinClauseSat (asg x) (C u)) sat
  apply pairV q.1 x
  intro h eq
  apply (unionUV h).resolve_left
  intro no
  exact no ⟨q,hq,(eq_sat h q).2 (eq.trans ((eq_sat x q).1 qx))⟩

end PEqualNP.Outside.L_pcx_712.Occupancy


namespace PEqualNP.Outside.L_pcx_712.Occupancy

open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Rows PEqualNP.Outside.L_pcx_712.Graph
abbrev Formula := (linOfClause : Clause V → LinClause V) '' PHP 4 3
def zero (C : ClauseMap V) (i : Nat) : Prop := ¬ ∃ h : Point, bad (C i) h
def advances (C : ClauseMap V) (P : Parents) (i : Nat) : Prop :=
  (P i).length = 2 ∧ ¬ zero C i ∧ ∀ j ∈ P i, ¬ zero C j

noncomputable def steps (C : ClauseMap V) (P : Parents) (r : Nat) : Finset Nat := by
  classical
  exact (Live P r).filter (advances C P)

theorem split_bad {C D R : LinClause V} (h : Point) {f : Form}
    (eq : R = C.erase (f,false) ∪ D.erase (f,true)) (no : bad R h) :
    if test f h then bad C h else bad D h := by
  simpa only [test, decide_eq_true_eq, bad] using resolve_branch (asg h) eq no

theorem allowed_mono {S : Finset Nat} {n m : Nat} {x : Source}
    (hn : allowed S n x) (le : n ≤ m) : allowed S m x := by
  cases x with
  | inl => trivial
  | inr j => exact ⟨hn.1,lt_of_lt_of_le hn.2 le⟩

/-- Weakening and a resolution with a zero parent need no gate on the occupancy cube. -/
theorem proxy {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (i : Nat) (il : i ∈ Live P r)
    (pos : ¬ zero C i) :
    ∃ x : Source, allowed (steps C P r) (i+1) x ∧ ∀ h, bad (C i) h → holds C x h := by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have le := walk_le (bounded_edge rules) ((live_iff rules).1 il)
    have pass (j : Nat) (ji : j < i) (ej : j ∈ P i) (inc : ∀ h, bad (C i) h → bad (C j) h) :
        ∃ x, allowed (steps C P r) (i+1) x ∧ ∀ h, bad (C i) h → holds C x h := by
      obtain ⟨h,hh⟩ := Classical.byContradiction (p := ∃ h, bad (C i) h) pos
      have jp : ¬ zero C j := fun z => z ⟨h,inc h hh⟩
      obtain ⟨x,ok,cov⟩ := ih j ji (live_closed rules il ej) jp
      exact ⟨x,allowed_mono ok (by omega),fun h hi => cov h (inc h hi)⟩
    rcases rules i le with ⟨_,ax⟩ | ⟨j,ji,pp,imp⟩ | ⟨j,ji,k,ki,pp,f,_,_,eq⟩
    · obtain ⟨h,hh⟩ := Classical.byContradiction (p := ∃ h, bad (C i) h) pos
      obtain ⟨row,cov⟩ := bad_ax ax hh
      exact ⟨.inl row,trivial,cov⟩
    · exact pass j ji (by simp [pp]) (fun h hn sat => hn (imp _ sat))
    · by_cases zj : zero C j
      · apply pass k ki (by simp [pp])
        intro h hh
        have sp := split_bad h eq hh
        split at sp
        · exact (zj ⟨h,sp⟩).elim
        · exact sp
      by_cases zk : zero C k
      · apply pass j ji (by simp [pp])
        intro h hh
        have sp := split_bad h eq hh
        split at sp
        · exact sp
        · exact (zk ⟨h,sp⟩).elim
      have mem : i ∈ steps C P r :=
        Finset.mem_filter.2 ⟨il,by simp [advances,pp,pos,zj,zk]⟩
      exact ⟨.inr i,⟨mem,Nat.lt_succ_self _⟩,fun _ => id⟩

theorem compressed {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) : Nonempty (Program C (steps C P r)) := by
  classical
  let S := steps C P r
  have data (i : Nat) : ∃ f : Form, ∃ nxt : Bool → Source,
      i ∈ S → (∀ b, allowed S i (nxt b)) ∧ ∀ h, bad (C i) h → holds C (nxt (test f h)) h := by
    by_cases im : i ∈ S
    · obtain ⟨il,bin,_,pars⟩ := Finset.mem_filter.1 im
      have le := walk_le (bounded_edge rules) ((live_iff rules).1 il)
      rcases rules i le with ⟨pp,_⟩ | ⟨j,_,pp,_⟩ | ⟨j,ji,k,ki,pp,f,_,_,eq⟩
      · simp [pp] at bin
      · simp [pp] at bin
      · have ej : j ∈ P i := by simp [pp]
        have ek : k ∈ P i := by simp [pp]
        obtain ⟨x,ox,cx⟩ := proxy rules j (live_closed rules il ej) (pars j ej)
        obtain ⟨y,oy,cy⟩ := proxy rules k (live_closed rules il ek) (pars k ek)
        refine ⟨f,fun b => if b then x else y,fun _ => ⟨?_,?_⟩⟩
        · intro b
          cases b
          · exact allowed_mono oy ki
          · exact allowed_mono ox ji
        · intro h hh
          have sp := split_bad h eq hh
          cases e : test f h <;> simp only [e, Bool.false_eq_true, ite_false, ite_true] at sp ⊢
          · exact cy h sp
          · exact cx h sp
    · exact ⟨∅,fun _ => .inl 0,fun hm => (im hm).elim⟩
  choose f nxt spec using data
  exact ⟨⟨f,nxt,fun i im => (spec i im).1,fun i im => (spec i im).2⟩⟩

theorem many_steps {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (root : ∀ h, bad (C r) h) : 6 ≤ (steps C P r).card := by
  obtain ⟨p⟩ := compressed rules
  have rn : ¬ zero C r := fun z => z ⟨fun _ => 0,root _⟩
  obtain ⟨x,ok,cov⟩ := proxy rules r ((live_iff rules).2 .refl) rn
  cases x with
  | inl row => exact ((cov (fun _ => row) (root _) : misses row (fun _ => row)) 0 rfl).elim
  | inr j => exact six p ⟨j,ok.1,fun h => cov h (root h)⟩

end PEqualNP.Outside.L_pcx_712.Occupancy


namespace PEqualNP.Outside.L_pcx_712.Occupancy

open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Rows PEqualNP.Outside.L_pcx_712.Graph PEqualNP.Outside.L_pcx_712.Charge

def ZLeaf (C : ClauseMap V) (P : Parents) (i : Nat) : Prop := P i = [] ∧ zero C i

noncomputable def zeroLeaves (C : ClauseMap V) (P : Parents) (r : Nat) : Finset Nat := by
  classical
  exact (Live P r).filter (ZLeaf C P)

theorem conservation {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (root : ∀ h, bad (C r) h) :
    (WithArity P r 0).card + (WithArity P r 1).card + (steps C P r).card +
      (zeroLeaves C P r).card
      ≤ (Live P r).card := by
  classical
  let L := Live P r
  let Z := L.filter (zero C)
  let A := L.filter (ZLeaf C P)
  have lower : Z.card ≤ ∑ i ∈ L, ∑ j ∈ Z, (P i).count j := by
    rw [Finset.sum_comm]
    calc
      Z.card = ∑ _ ∈ Z, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨jm,zj⟩ := Finset.mem_filter.1 hj
        have ne : j ≠ r := fun eq => zj ⟨fun _ => 0,eq ▸ root _⟩
        exact inDegree_pos rules jm ne
  have countOne (j : Nat) : (∑ z ∈ Z, [j].count z) = (if j ∈ Z then 1 else 0) := by
    simp [List.count_cons]
  have countPair (j k : Nat) : (∑ z ∈ Z, [j,k].count z) =
      (if k ∈ Z then 1 else 0) + (if j ∈ Z then 1 else 0) := by
    simp [List.count_cons, Finset.sum_add_distrib]
  have localBound (i : Nat) (im : i ∈ L) :
      (if (P i).length = 0 then 1 else 0) + (if (P i).length = 1 then 1 else 0) +
      (if advances C P i then 1 else 0) + (if ZLeaf C P i then 1 else 0) +
      (∑ j ∈ Z, (P i).count j) ≤ 1 + (if zero C i then 1 else 0) := by
    have le := walk_le (bounded_edge rules) ((live_iff rules).1 im)
    have memZ (j : Nat) (ej : j ∈ P i) : j ∈ Z ↔ zero C j :=
      ⟨fun h => (Finset.mem_filter.1 h).2,fun h => Finset.mem_filter.2 ⟨live_closed rules im ej,h⟩⟩
    rcases rules i le with ⟨pp,_⟩ | ⟨j,_,pp,imp⟩ | ⟨j,_,k,_,pp,f,_,_,eq⟩
    · by_cases zi : zero C i <;> simp [pp,advances,ZLeaf,zi]
    · have hmem := memZ j (by simp [pp])
      have force : zero C j → zero C i := by
        rintro zj ⟨h,hh⟩
        exact zj ⟨h,fun sat => hh (imp _ sat)⟩
      rw [pp,countOne]
      by_cases zj : zero C j <;> by_cases zi : zero C i <;>
        simp_all [advances, ZLeaf]
    · have jm := memZ j (by simp [pp])
      have km := memZ k (by simp [pp])
      have force : zero C j → zero C k → zero C i := by
        rintro zj zk ⟨h,hh⟩
        have sp := split_bad h eq hh
        split at sp
        · exact zj ⟨h,sp⟩
        · exact zk ⟨h,sp⟩
      rw [pp,countPair]
      by_cases zj : zero C j <;> by_cases zk : zero C k <;> by_cases zi : zero C i <;>
        simp_all [advances, ZLeaf]
  have sumBound := Finset.sum_le_sum localBound
  simp only [Finset.sum_add_distrib] at sumBound
  have count (Q : Nat → Prop) [DecidablePred Q] :
      (∑ i ∈ L, if Q i then 1 else 0) = (L.filter Q).card := by
    rw [← Finset.sum_filter]; simp
  simp only [count, Finset.sum_const, nsmul_eq_mul, mul_one] at sumBound
  change (WithArity P r 0).card + (WithArity P r 1).card + (steps C P r).card + A.card +
    (∑ i ∈ L, ∑ j ∈ Z, (P i).count j) ≤ L.card + Z.card at sumBound
  suffices (WithArity P r 0).card + (WithArity P r 1).card + (steps C P r).card + A.card ≤ L.card by
    exact this
  omega

abbrev AxId := ↥axiomBank
def labeled (k : AxId) := linOfClause k.val
theorem ax_range : Formula = Set.range labeled := by
  ext D
  constructor
  · rintro ⟨B,hB,rfl⟩
    exact ⟨⟨B,(mem_axiomBank B).2 hB⟩,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k.val,(mem_axiomBank _).1 k.property,rfl⟩

theorem ax_critical (k : AxId) : ∃ a : V → Bool, ∀ j, (¬ LinClauseSat a (labeled j)) ↔ j = k := by
  obtain ⟨a,no,yes⟩ := critical ((mem_axiomBank _).1 k.property)
  refine ⟨a, fun j => ?_⟩
  rw [labeled,linear_iff]
  constructor
  · intro hn
    by_contra ne
    exact hn (yes _ ((mem_axiomBank _).1 j.property) (fun e => ne (Subtype.ext e)))
  · rintro rfl
    exact no

theorem ax_count {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (fr : ∀ a, FalseAt C a r) :
    22 ≤ (WithArity P r 0).card := by
  obtain ⟨_,_,_,lb,_⟩ := unique_leaves rules fr labeled ax_range ax_critical
  simpa [AxId, axiomBank_card] using lb

theorem col_lin (k : Collision) : linOfClause (colAx k.val.1 k.val.2.1 k.val.2.2) = collision k := by
  simp [linOfClause,colAx,collision,PEqualNP.Outside.L_pcx_712.Orientation.neg,first,second]

theorem col_critical (k : Collision) : ∃ a, ∀ D ∈ Formula, ¬ LinClauseSat a D → D = collision k := by
  let B := colAx k.val.1 k.val.2.1 k.val.2.2
  have mem : B ∈ PHP 4 3 := collisionPHP ⟨_,_,_,ne_of_lt k.property,rfl⟩
  obtain ⟨a,_,yes⟩ := critical mem
  refine ⟨a,?_⟩
  rintro _ ⟨D,hD,rfl⟩ hn
  have eq : D = B := by
    by_contra ne
    exact hn ((linear_iff _ _).2 (yes _ hD ne))
  rw [eq]
  exact col_lin k

theorem col_count {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (fr : ∀ a, FalseAt C a r) :
    18 ≤ (zeroLeaves C P r).card := by
  classical
  let A := (Live P r).filter (ZLeaf C P)
  have locate (k : Collision) : ∃ j ∈ A, C j = collision k := by
    obtain ⟨a,one⟩ := col_critical k
    obtain ⟨j,jp,ax,no,walk⟩ := localized_route rules a le_rfl (fr a)
    have eq := one _ ax no
    have jm := (live_iff rules).2 (walk_sub (fun e => e.1) walk)
    refine ⟨j,Finset.mem_filter.2 ⟨jm,jp,?_⟩,eq⟩
    rintro ⟨h,hh⟩
    rw [eq,← col_lin] at hh
    exact hh ((linear_iff _ _).2 (asg_sat_coll h ⟨_,_,_,ne_of_lt k.property,rfl⟩))
  choose j jm je using locate
  have inj : Function.Injective j := fun k l he =>
    collision_injective ((je k).symm.trans ((congrArg C he).trans (je l)))
  have sub : Finset.univ.image j ⊆ A := by
    rintro _ hh
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.1 hh
    exact jm k
  have lb := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,nCollision] at lb
  exact lb

/-- Each additional reachable weakening adds one line to the occupancy lower bound. -/
theorem length_by_weakenings {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (fr : ∀ a, FalseAt C a r) :
    46 + (WithArity P r 1).card ≤ (Live P r).card := by
  have root : ∀ h, bad (C r) h := fun h => fr _
  have budget := conservation rules root
  have progress := many_steps rules root
  have axes := ax_count rules fr
  have collisions := col_count rules fr
  omega

end PEqualNP.Outside.L_pcx_712.Occupancy


namespace PEqualNP.Outside.L_pcx_712.Main

open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Graph PEqualNP.Outside.L_pcx_712.Occupancy PEqualNP.Outside.L_pcx_712.Charge PEqualNP.Outside.L_pcx_712.Strip
open PEqualNP.Outside.L_pcx_712.Orientation (axis_sat)

theorem php_ax_sat (D : LinClause Grid) (h : D ∈ Formula) : ∃ a : Grid → Bool, LinClauseSat a D := by
  obtain ⟨C, hC, rfl⟩ := h
  rcases hC with ⟨i, rfl⟩ | ⟨i,j,h,hne,rfl⟩
  · refine ⟨fun _ => true, ({(i, (0 : Fin 3))}, true), ?_, (axis_sat _ _ _).2 rfl⟩
    exact Finset.mem_image.2 ⟨((i,(0 : Fin 3)),true), by simp, rfl⟩
  · refine ⟨fun _ => false, ({(i, h)}, false), ?_, (axis_sat _ _ _).2 rfl⟩
    exact Finset.mem_image.2 ⟨((i,h),false), by simp, rfl⟩

theorem verify (π : List (LinClause Grid)) (refute : IsLinRefutation (PHP 4 3) π)
    (small : π.length ≤ 48) : False := by
  classical
  let π' := π.filter useful
  have hempty : ∅ ∈ π' := List.mem_filter.2
    ⟨refute.2, (useful_spec _).2 ⟨fun _ => false, by simp [LinClauseSat]⟩⟩
  obtain ⟨C, P, graph⟩ := build_graph (prune_taut refute.1)
  obtain ⟨r, lr, fr, _, c, _, d, _, _, introP, _, _, _⟩ := first_false graph hempty php_ax_sat
  have size : (Live P r).card ≤ 48 := by
    have hs : π'.length ≤ π.length := List.length_filter_le _ _
    exact (live_card_le P r).trans ((Nat.succ_le_of_lt lr).trans (hs.trans small))
  have rules : ∀ i ≤ r, Rule Formula C P i := fun i h => graph.1 i (h.trans_lt lr)
  by_cases high : 3 ≤ (WithArity P r 1).card
  · have bound := length_by_weakenings rules fr
    omega
  · let C' := fun i => strip (C i)
    have pu : ∀ D ∈ Formula, ∀ q ∈ D, q.1.card = 1 := fun _ h => php_pure h
    have live : ∀ i ≤ r, ∃ a, FalseAt C a i := fun i h => encoded_useful graph (h.trans_lt lr)
    have root : C' r = ∅ := strip_false fr
    have ss : ∀ i ≤ r, Rule Formula C' P i := strip_rules rules live pu
    have sf : ∀ a, FalseAt C' a r := by simp [FalseAt,root,LinClauseSat]
    have sl : ∀ i ≤ r, ∃ a, FalseAt C' a i := by
      intro i hi
      obtain ⟨a,ha⟩ := live i hi
      exact ⟨a, fun h => ha ((strip_sat (live i hi) a).1 h)⟩
    have recover := PEqualNP.Outside.L_pcx_712.Recovery.recover_of_few ss pu root sl (by omega)
    have bound := low_bound_of_recover ss sf (by simp [introP]) (ax_count ss sf) recover col_critical
    omega

end PEqualNP.Outside.L_pcx_712.Main

theorem PEqualNP.Outside.L_pcx_712 :
    (¬ (∃ π : List (PEqualNP.ProofComplexity.LinClause (Fin 4 × Fin 3)), PEqualNP.ProofComplexity.IsLinRefutation (PEqualNP.ProofComplexity.PHP 4 3) π ∧ π.length ≤ 48)) := by
  rintro ⟨π, refute, small⟩
  exact PEqualNP.Outside.L_pcx_712.Main.verify π refute small


