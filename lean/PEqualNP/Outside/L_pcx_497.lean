import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_497

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def edges : List (Fin 38 × Fin 38) :=
  [(0,5),(1,6),(2,7),(3,8),(4,9),(4,10),(0,1),(1,2),(2,3),(3,4),
   (11,15),(12,16),(13,17),(14,18),(11,12),(12,13),(13,14),
   (19,23),(20,24),(21,25),(22,26),(19,20),(20,21),(21,22),
   (27,28),(28,29),(27,29),(12,27),(20,28),(0,29),
   (14,30),(30,31),(31,2),(22,32),(32,33),(33,4),(30,34),(31,35),(32,36),(33,37)]

def eb (i j : Fin 38) : Bool := edges.contains (i,j) || edges.contains (j,i)

def cap (i : Fin 38) : ℕ := if i ∈ ([0,11,14,19,22] : List (Fin 38)) then 1 else 0

def nbl (i : Fin 38) : List (Fin 38) :=
  (edges.filter (fun e => e.1 = i)).map (fun e => e.2) ++
    (edges.filter (fun e => e.2 = i)).map (fun e => e.1)

def idg (i : Fin 38) : ℕ := (nbl i).length

theorem eb_nbl (i j : Fin 38) (h : eb i j = true) : j ∈ nbl i := by
  unfold eb at h
  rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at h
  unfold nbl
  rw [List.mem_append, List.mem_map, List.mem_map]
  rcases h with h | h
  · exact Or.inl ⟨(i, j), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩
  · exact Or.inr ⟨(j, i), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

def big (i : Fin 38) : Bool := decide (i ∈ ([0,2,4,12,14,20,22] : List (Fin 38)))

def pin2 (i : Fin 38) : Bool :=
  decide (i ∈ ([5,6,7,8,9,15,16,17,18,23,24,25,26] : List (Fin 38)))

def boolv (i : Fin 38) : Bool :=
  decide (i ∈ ([0,1,2,3,4,11,12,13,14,19,20,21,22] : List (Fin 38)))

def pin1 (i : Fin 38) : Bool := decide (i ∈ ([34,35,36,37] : List (Fin 38)))

def mI (s : Fin 2) : Fin 38 := if s = 0 then 11 else 19
def tI (s : Fin 2) : Fin 38 := if s = 0 then 12 else 20
def nI (s : Fin 2) : Fin 38 := if s = 0 then 13 else 21
def rI (s : Fin 2) : Fin 38 := if s = 0 then 14 else 22

def par : Fin 38 → Fin 38 :=
  ![0,0,1,2,3, 0,1,2,3,4, 4, 12,27,12,13, 11,12,13,14, 20,28,20,21, 19,20,21,22,
    29,29,0, 31,2,33,4, 30,31,32,33]

def bc (x : Bool) : Fin 3 := if x then 1 else 0

def lc (u v o : Bool) (pc : Fin 3) : Fin 38 → Fin 3 :=
  ![bc o, bc !o, bc o, bc !o, bc o, 2, 2, 2, 2, 2, pc,
    bc !u, bc u, bc !u, bc u, 2, 2, 2, 2,
    bc !v, bc v, bc !v, bc v, 2, 2, 2, 2,
    bc !u, (if u = v then 2 else bc !v), (if u = v then bc u else 2),
    (if u then 0 else 2), (if u then 2 else if o then 0 else 1),
    (if v then 0 else 2), (if v then 2 else if o then 0 else 1),
    1, (if (!u && !o) then 2 else 1), 1, (if (!v && !o) then 2 else 1)]

theorem eb_symm (i j : Fin 38) : eb i j = eb j i := by
  unfold eb
  exact Bool.or_comm _ _

theorem eb_irrefl : ∀ i : Fin 38, eb i i = false := by decide +kernel

theorem idg_cap_le : ∀ i : Fin 38, idg i + cap i ≤ 4 := by decide +kernel

theorem small_le : ∀ i : Fin 38, big i = false → idg i + cap i ≤ 3 := by decide +kernel

theorem big_nonadj : ∀ i j : Fin 38, eb i j = true → big i = true → big j = true → False := by
  decide +kernel

theorem big_leaf : ∀ i : Fin 38, big i = true → ∃ j, eb i j = true ∧ pin2 j = true := by decide +kernel

theorem leaf_deg : ∀ i : Fin 38, (pin2 i || pin1 i || decide (i = 10)) = true →
    idg i + cap i = 1 ∧ ∃ j, eb i j = true := by decide +kernel

theorem bool_leaf : ∀ i : Fin 38, boolv i = true → ∃ j, eb i j = true ∧ pin2 j = true := by
  decide +kernel

theorem slot_facts : ∀ s : Fin 2, big (mI s) = false ∧ cap (mI s) = 1 ∧ cap (rI s) = 1 ∧
    eb (mI s) (tI s) = true ∧ eb (tI s) (nI s) = true ∧ eb (nI s) (rI s) = true ∧
    boolv (mI s) = true ∧ boolv (tI s) = true ∧ boolv (nI s) = true ∧ boolv (rI s) = true := by
  decide +kernel

theorem slot_ne : ∀ s t : Fin 2, mI s ≠ rI t ∧ mI s ≠ 0 ∧ rI t ≠ 0 ∧
    (mI s = mI t → s = t) ∧ (rI s = rI t → s = t) := by decide +kernel

theorem par_ok : ∀ i : Fin 38, i = 0 ∨ eb i (par i) = true := by decide +kernel

theorem par_iter : ∀ i : Fin 38, par^[8] i = 0 := by decide +kernel

theorem lc_all : ∀ (u v o : Bool) (pc : Fin 3), ¬ (u = v ∧ v = o) → pc ≠ bc o →
    ∀ e ∈ edges, lc u v o pc e.1 ≠ lc u v o pc e.2 := by decide +kernel

theorem lc_edge (u v o : Bool) (pc : Fin 3) (h1 : ¬ (u = v ∧ v = o)) (h2 : pc ≠ bc o)
    (i j : Fin 38) (h : eb i j = true) : lc u v o pc i ≠ lc u v o pc j := by
  unfold eb at h
  rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at h
  rcases h with h | h
  · exact lc_all u v o pc h1 h2 _ h
  · exact (lc_all u v o pc h1 h2 _ h).symm

theorem lc_m (f : Fin 2 → Bool) (o : Bool) (pc : Fin 3) (s : Fin 2) :
    lc (f 0) (f 1) o pc (mI s) = bc (!f s) := by
  fin_cases s <;> rfl

theorem lc_r (f : Fin 2 → Bool) (o : Bool) (pc : Fin 3) (s : Fin 2) :
    lc (f 0) (f 1) o pc (rI s) = bc (f s) := by
  fin_cases s <;> rfl

theorem lc_o (u v o : Bool) (pc : Fin 3) : lc u v o pc 0 = bc o := rfl

theorem lc_p (u v o : Bool) (pc : Fin 3) : lc u v o pc 10 = pc := rfl

theorem lc_pin2 : ∀ (u v o : Bool) (pc : Fin 3) (i : Fin 38), pin2 i = true →
    lc u v o pc i = 2 := by decide +kernel

theorem lc_pin1 : ∀ (u v o : Bool) (pc : Fin 3) (i : Fin 38), pin1 i = true →
    o = (!(u && v)) → lc u v o pc i = 1 := by decide +kernel

theorem bc_ne : ∀ a : Bool, bc (!a) ≠ bc a := by decide +kernel

theorem slot_fin3 : ∀ k m t n r : Fin 3, (k ≠ 2 ∧ m ≠ k ∧ m ≠ 2 ∧ m ≠ t ∧ t ≠ 2 ∧ t ≠ n ∧
    n ≠ 2 ∧ n ≠ r ∧ r ≠ 2) → t = k ∧ r = k := by decide +kernel

theorem oside_fin3 : ∀ o n x m y : Fin 3, (o ≠ 2 ∧ n ≠ 2 ∧ x ≠ 2 ∧ m ≠ 2 ∧ y ≠ 2 ∧
    o ≠ n ∧ n ≠ x ∧ x ≠ m ∧ m ≠ y) → x = o ∧ y = o := by decide +kernel

theorem tri_fin3 : ∀ t u o a b c : Fin 3, (t ≠ 2 ∧ u ≠ 2 ∧ o ≠ 2 ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    t ≠ a ∧ u ≠ b ∧ o ≠ c) → ¬ (t = u ∧ u = o) := by decide +kernel

theorem path_fin3 : ∀ r a b x : Fin 3, (r ≠ 2 ∧ x ≠ 2 ∧ r ≠ a ∧ a ≠ b ∧ b ≠ x ∧ a ≠ 1 ∧
    b ≠ 1) → ¬ (r = 0 ∧ x = 0) := by decide +kernel

theorem comb_fin3 : ∀ u v o : Fin 3, (u ≠ 2 ∧ v ≠ 2 ∧ o ≠ 2 ∧ ¬ (u = v ∧ v = o) ∧
    ¬ (u = 0 ∧ o = 0) ∧ ¬ (v = 0 ∧ o = 0)) →
    decide (o = 1) = (!(decide (u = 1) && decide (v = 1))) := by decide +kernel

theorem bc_dec : ∀ o : Fin 3, o ≠ 2 → o = bc (decide (o = 1)) := by decide +kernel

theorem p_fin3 : ∀ o y p : Fin 3, o ≠ 2 → y = o → y ≠ p → p = 1 → decide (o = 1) = false := by
  decide +kernel


theorem card_filter_ncard {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = Set.ncard {w | p w} := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

def src {β : Type} (S : β → Fin 2 → β) (p : β × Fin 2) : β := S p.1 p.2

def Link {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ) (q p : β × Fin 2) : Prop :=
  src S q = src S p ∧ ord q < ord p ∧
    ∀ t, src S t = src S p → ord t < ord p → ord t ≤ ord q

def First {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ) (p : β × Fin 2) : Prop :=
  ∀ t, src S t = src S p → ¬ ord t < ord p

def XAdj {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ) (v w : β × Fin 38) : Prop :=
  ∃ s : Fin 2, v.2 = mI s ∧
    ((∃ t : Fin 2, w.2 = rI t ∧ Link S ord (w.1, t) (v.1, s)) ∨
      (w.2 = 0 ∧ w.1 = S v.1 s ∧ First S ord (v.1, s)))

def XX {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ) (v w : β × Fin 38) : Prop :=
  XAdj S ord v w ∨ XAdj S ord w v

def GAdj {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ) (v w : β × Fin 38) : Prop :=
  (v.1 = w.1 ∧ eb v.2 w.2 = true) ∨ XX S ord v w

theorem link_or_first {β : Type} [Fintype β] (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    (p : β × Fin 2) : First S ord p ∨ ∃ q, Link S ord q p := by
  classical
  by_cases h : ∃ t, src S t = src S p ∧ ord t < ord p
  · right
    have hne : (Finset.univ.filter (fun t => src S t = src S p ∧ ord t < ord p)).Nonempty := by
      obtain ⟨t, ht⟩ := h
      exact ⟨t, by simp [ht]⟩
    obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image _ ord hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq hmax
    exact ⟨q, hq.1, hq.2, fun t h1 h2 => hmax t ⟨h1, h2⟩⟩
  · left
    intro t h1 h2
    exact h ⟨t, h1, h2⟩

theorem link_left {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    (hord : Function.Injective ord) {q q' p : β × Fin 2}
    (h : Link S ord q p) (h' : Link S ord q' p) : q = q' :=
  hord (le_antisymm (h'.2.2 q h.1 h.2.1) (h.2.2 q' h'.1 h'.2.1))

theorem link_right {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    (hord : Function.Injective ord) {q p p' : β × Fin 2}
    (h : Link S ord q p) (h' : Link S ord q p') : p = p' := by
  rcases lt_trichotomy (ord p) (ord p') with hlt | heq | hlt
  · have := h'.2.2 p (h.1.symm.trans h'.1) hlt
    have := h.2.1
    omega
  · exact hord heq
  · have := h.2.2 p' (h'.1.symm.trans h.1) hlt
    have := h'.2.1
    omega

theorem first_unique {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    (hord : Function.Injective ord) {p p' : β × Fin 2}
    (h : First S ord p) (h' : First S ord p') (hs : src S p = src S p') : p = p' := by
  rcases lt_trichotomy (ord p) (ord p') with hlt | heq | hlt
  · exact absurd hlt (h' p hs)
  · exact hord heq
  · exact absurd hlt (h p' hs.symm)

theorem first_not_link {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    {q p : β × Fin 2} (h : First S ord p) (h' : Link S ord q p) : False :=
  h q h'.1 h'.2.1

theorem xadj_out {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    (hord : Function.Injective ord) {v w w' : β × Fin 38}
    (h : XAdj S ord v w) (h' : XAdj S ord v w') : w = w' := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨s', hs', h'⟩ := h'
  have hss : s = s' := (slot_ne s s').2.2.2.1 (hs.symm.trans hs')
  subst hss
  rcases h with ⟨t, ht, hl⟩ | ⟨h0, h1, hf⟩
  · rcases h' with ⟨t', ht', hl'⟩ | ⟨h0', h1', hf'⟩
    · have := link_left S ord hord hl hl'
      have e1 : w.1 = w'.1 := (Prod.mk.inj this).1
      have e2 : t = t' := (Prod.mk.inj this).2
      exact Prod.ext e1 (by rw [ht, ht', e2])
    · exact (first_not_link S ord hf' hl).elim
  · rcases h' with ⟨t', ht', hl'⟩ | ⟨h0', h1', hf'⟩
    · exact (first_not_link S ord hf hl').elim
    · exact Prod.ext (h1.trans h1'.symm) (h0.trans h0'.symm)

theorem xadj_in {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    (hord : Function.Injective ord) {v w w' : β × Fin 38}
    (h : XAdj S ord w v) (h' : XAdj S ord w' v) : w = w' := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨s', hs', h'⟩ := h'
  rcases h with ⟨t, ht, hl⟩ | ⟨h0, h1, hf⟩
  · rcases h' with ⟨t', ht', hl'⟩ | ⟨h0', h1', hf'⟩
    · have htt : t = t' := (slot_ne t t').2.2.2.2 (ht.symm.trans ht')
      subst htt
      have := link_right S ord hord hl hl'
      have e1 : w.1 = w'.1 := (Prod.mk.inj this).1
      have e2 : s = s' := (Prod.mk.inj this).2
      exact Prod.ext e1 (by rw [hs, hs', e2])
    · exact absurd (ht.symm.trans h0') (slot_ne s t).2.2.1
  · rcases h' with ⟨t', ht', hl'⟩ | ⟨h0', h1', hf'⟩
    · exact absurd (ht'.symm.trans h0) (slot_ne s t').2.2.1
    · have := first_unique S ord hord hf hf' (h1.symm.trans h1')
      have e1 : w.1 = w'.1 := (Prod.mk.inj this).1
      have e2 : s = s' := (Prod.mk.inj this).2
      exact Prod.ext e1 (by rw [hs, hs', e2])

theorem xadj_excl {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    {v w w' : β × Fin 38} (h : XAdj S ord v w) (h' : XAdj S ord w' v) : False := by
  obtain ⟨s, hs, -⟩ := h
  obtain ⟨s', -, h'⟩ := h'
  rcases h' with ⟨t, ht, -⟩ | ⟨h0, -, -⟩
  · exact (slot_ne s t).1 (hs.symm.trans ht)
  · exact (slot_ne s s).2.1 (hs.symm.trans h0)

theorem xx_unique {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    (hord : Function.Injective ord) {v w w' : β × Fin 38}
    (h : XX S ord v w) (h' : XX S ord v w') : w = w' := by
  rcases h with h | h
  · rcases h' with h' | h'
    · exact xadj_out S ord hord h h'
    · exact (xadj_excl S ord h h').elim
  · rcases h' with h' | h'
    · exact (xadj_excl S ord h' h).elim
    · exact xadj_in S ord hord h h'

theorem xx_cap {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    {v w : β × Fin 38} (h : XX S ord v w) : cap v.2 = 1 := by
  rcases h with ⟨s, hs, -⟩ | ⟨s, -, h⟩
  · rw [hs]
    exact (slot_facts s).2.1
  · rcases h with ⟨t, ht, -⟩ | ⟨h0, -, -⟩
    · rw [ht]
      exact (slot_facts t).2.2.1
    · rw [h0]
      rfl

theorem xx_small {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    {v w : β × Fin 38} (h : XX S ord v w) : big v.2 = false ∨ big w.2 = false := by
  rcases h with ⟨s, hs, -⟩ | ⟨s, hs, -⟩
  · left
    rw [hs]
    exact (slot_facts s).1
  · right
    rw [hs]
    exact (slot_facts s).1

theorem gadj_symm {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    {v w : β × Fin 38} (h : GAdj S ord v w) : GAdj S ord w v := by
  rcases h with ⟨h1, h2⟩ | h
  · exact Or.inl ⟨h1.symm, by rw [eb_symm]; exact h2⟩
  · exact Or.inr (Or.symm h)

theorem gadj_irrefl {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    (v : β × Fin 38) : ¬ GAdj S ord v v := by
  rintro (⟨-, h2⟩ | h)
  · rw [eb_irrefl] at h2
    exact Bool.false_ne_true h2
  · rcases h with h | h <;> exact xadj_excl S ord h h

def Gr {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ) : SimpleGraph (β × Fin 38) :=
  SimpleGraph.mk (GAdj S ord) ⟨fun _ _ h => gadj_symm S ord h⟩ ⟨fun v => gadj_irrefl S ord v⟩

theorem deg_le {β : Type} [Fintype β] [DecidableEq β] (S : β → Fin 2 → β)
    (ord : β × Fin 2 → ℕ) (hord : Function.Injective ord) (v : β × Fin 38) :
    Set.ncard {w | GAdj S ord v w} ≤ idg v.2 + cap v.2 := by
  classical
  rw [← card_filter_ncard]
  have hsub : Finset.univ.filter (fun w => GAdj S ord v w) ⊆
      ((nbl v.2).map (fun j => (v.1, j))).toFinset ∪
        Finset.univ.filter (fun w => XX S ord v w) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_union]
    rcases hw.2 with ⟨h1, h2⟩ | h
    · left
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨w.2, eb_nbl _ _ h2, Prod.ext h1 rfl⟩
    · right
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h⟩
  have hx : (Finset.univ.filter (fun w => XX S ord v w)).card ≤ cap v.2 := by
    by_cases hex : ∃ w, XX S ord v w
    · obtain ⟨w0, hw0⟩ := hex
      rw [xx_cap S ord hw0]
      apply Finset.card_le_one.mpr
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact xx_unique S ord hord ha.2 hb.2
    · have : Finset.univ.filter (fun w => XX S ord v w) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro w _ hw
        exact hex ⟨w, hw⟩
      rw [this]
      simp
  calc (Finset.univ.filter (fun w => GAdj S ord v w)).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ idg v.2 + cap v.2 := by
        apply Nat.add_le_add _ hx
        refine le_trans (List.toFinset_card_le _) ?_
        rw [List.length_map]
        rfl

theorem deg_pos {β : Type} [Fintype β] (S : β → Fin 2 → β)
    (ord : β × Fin 2 → ℕ) (v : β × Fin 38) (j : Fin 38) (h : eb v.2 j = true) :
    0 < Set.ncard {w | GAdj S ord v w} := by
  rw [Set.ncard_pos (Set.toFinite _)]
  exact ⟨(v.1, j), Or.inl ⟨rfl, h⟩⟩

theorem reach_intra {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ) (b : β)
    (i : Fin 38) : (Gr S ord).Reachable (b, i) (b, 0) := by
  have step : ∀ i : Fin 38, (Gr S ord).Reachable (b, i) (b, par i) := by
    intro i
    rcases par_ok i with h | h
    · rw [h]
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, h⟩)
  have iter : ∀ (k : ℕ) (i : Fin 38), (Gr S ord).Reachable (b, i) (b, par^[k] i) := by
    intro k
    induction k with
    | zero => intro i; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply]
      exact (step i).trans (ih (par i))
  have := iter 8 i
  rw [par_iter] at this
  exact this

theorem reach_src {β : Type} [Fintype β] (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ) :
    ∀ (n : ℕ) (p : β × Fin 2), ord p = n → (Gr S ord).Reachable (p.1, 0) (src S p, 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn
    have h0 : (Gr S ord).Reachable (p.1, 0) (p.1, mI p.2) := (reach_intra S ord p.1 _).symm
    rcases link_or_first S ord p with hF | ⟨q, hq⟩
    · have hadj : (Gr S ord).Adj (p.1, mI p.2) (src S p, 0) :=
        Or.inr (Or.inl ⟨p.2, rfl, Or.inr ⟨rfl, rfl, hF⟩⟩)
      exact h0.trans hadj.reachable
    · have hadj : (Gr S ord).Adj (p.1, mI p.2) (q.1, rI q.2) :=
        Or.inr (Or.inl ⟨p.2, rfl, Or.inl ⟨q.2, rfl, hq⟩⟩)
      have h1 := ih (ord q) (hn ▸ hq.2.1) q rfl
      rw [hq.1] at h1
      exact (h0.trans hadj.reachable).trans ((reach_intra S ord q.1 _).trans h1)

theorem reach_root {β : Type} [Fintype β] (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    (root : β) (rk : β → ℕ) (hrk : ∀ b, b = root ∨ rk (S b 0) < rk b) :
    ∀ (n : ℕ) (b : β), rk b = n → (Gr S ord).Reachable (b, 0) (root, 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hn
    rcases hrk b with h | h
    · rw [h]
    · exact (reach_src S ord _ (b, 0) rfl).trans (ih _ (hn ▸ h) _ rfl)

theorem gr_connected {β : Type} [Fintype β] (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    (root : β) (rk : β → ℕ) (hrk : ∀ b, b = root ∨ rk (S b 0) < rk b) :
    (Gr S ord).Connected := by
  have h : ∀ v : β × Fin 38, (Gr S ord).Reachable v (root, 0) := fun v =>
    (reach_intra S ord v.1 v.2).trans (reach_root S ord root rk hrk _ v.1 rfl)
  exact (SimpleGraph.connected_iff _).mpr ⟨fun v w => (h v).trans (h w).symm, ⟨(root, 0)⟩⟩

theorem sound {β : Type} [Fintype β] (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ)
    (mode : β → Bool) (c : β × Fin 38 → Fin 3)
    (hprop : ∀ v w, GAdj S ord v w → c v ≠ c w)
    (h2 : ∀ b i, pin2 i = true → c (b, i) = 2)
    (h1 : ∀ b i, pin1 i = true → mode b = true → c (b, i) = 1) :
    ∃ bv : β → Bool, (∀ b, c (b, 0) = bc (bv b)) ∧
      (∀ b, mode b = true → bv b = !(bv (S b 0) && bv (S b 1))) ∧
      (∀ b, c (b, 10) = 1 → bv b = false) := by
  have hin : ∀ b i j, eb i j = true → c (b, i) ≠ c (b, j) :=
    fun b i j h => hprop _ _ (Or.inl ⟨rfl, h⟩)
  have hb : ∀ b i, boolv i = true → c (b, i) ≠ 2 := by
    intro b i hi
    obtain ⟨j, hj, hp⟩ := bool_leaf i hi
    have := hin b i j hj
    rw [h2 b j hp] at this
    exact this
  have hslot : ∀ (n : ℕ) (p : β × Fin 2), ord p = n →
      c (p.1, tI p.2) = c (src S p, 0) ∧ c (p.1, rI p.2) = c (src S p, 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hn
      have hk : ∃ w, GAdj S ord (p.1, mI p.2) w ∧ c w = c (src S p, 0) := by
        rcases link_or_first S ord p with hF | ⟨q, hq⟩
        · exact ⟨(src S p, 0), Or.inr (Or.inl ⟨p.2, rfl, Or.inr ⟨rfl, rfl, hF⟩⟩), rfl⟩
        · refine ⟨(q.1, rI q.2), Or.inr (Or.inl ⟨p.2, rfl, Or.inl ⟨q.2, rfl, hq⟩⟩), ?_⟩
          rw [(ih (ord q) (hn ▸ hq.2.1) q rfl).2, hq.1]
      obtain ⟨w, hw, hc⟩ := hk
      have e1 := hprop _ _ hw
      rw [hc] at e1
      have sf := slot_facts p.2
      exact slot_fin3 _ _ _ _ _ ⟨hb _ 0 rfl, e1, hb _ _ sf.2.2.2.2.2.2.1,
        hin _ _ _ sf.2.2.2.1, hb _ _ sf.2.2.2.2.2.2.2.1, hin _ _ _ sf.2.2.2.2.1,
        hb _ _ sf.2.2.2.2.2.2.2.2.1, hin _ _ _ sf.2.2.2.2.2.1, hb _ _ sf.2.2.2.2.2.2.2.2.2⟩
  have hos : ∀ b, c (b, 2) = c (b, 0) ∧ c (b, 4) = c (b, 0) := by
    intro b
    exact oside_fin3 _ (c (b, 1)) _ (c (b, 3)) _ ⟨hb b 0 rfl, hb b 1 rfl, hb b 2 rfl,
      hb b 3 rfl, hb b 4 rfl, hin b 0 1 rfl, hin b 1 2 rfl, hin b 2 3 rfl, hin b 3 4 rfl⟩
  refine ⟨fun b => decide (c (b, 0) = 1), fun b => bc_dec _ (hb b 0 rfl), ?_, ?_⟩
  · intro b hm
    have s0 := hslot _ (b, 0) rfl
    have s1 := hslot _ (b, 1) rfl
    change c (b, 12) = c (S b 0, 0) ∧ c (b, 14) = c (S b 0, 0) at s0
    change c (b, 20) = c (S b 1, 0) ∧ c (b, 22) = c (S b 1, 0) at s1
    have ht := tri_fin3 (c (b, 12)) (c (b, 20)) (c (b, 0)) (c (b, 27)) (c (b, 28)) (c (b, 29))
      ⟨hb b 12 rfl, hb b 20 rfl, hb b 0 rfl, hin b 27 28 rfl, hin b 28 29 rfl, hin b 27 29 rfl,
        hin b 12 27 rfl, hin b 20 28 rfl, hin b 0 29 rfl⟩
    have a0 : c (b, 30) ≠ 1 := by
      have := hin b 30 34 rfl
      rw [h1 b 34 rfl hm] at this
      exact this
    have b0 : c (b, 31) ≠ 1 := by
      have := hin b 31 35 rfl
      rw [h1 b 35 rfl hm] at this
      exact this
    have a1 : c (b, 32) ≠ 1 := by
      have := hin b 32 36 rfl
      rw [h1 b 36 rfl hm] at this
      exact this
    have b1 : c (b, 33) ≠ 1 := by
      have := hin b 33 37 rfl
      rw [h1 b 37 rfl hm] at this
      exact this
    have hp0 := path_fin3 (c (b, 14)) (c (b, 30)) (c (b, 31)) (c (b, 2))
      ⟨hb b 14 rfl, hb b 2 rfl, hin b 14 30 rfl, hin b 30 31 rfl, hin b 31 2 rfl, a0, b0⟩
    have hp1 := path_fin3 (c (b, 22)) (c (b, 32)) (c (b, 33)) (c (b, 4))
      ⟨hb b 22 rfl, hb b 4 rfl, hin b 22 32 rfl, hin b 32 33 rfl, hin b 33 4 rfl, a1, b1⟩
    rw [s0.1, s1.1] at ht
    rw [s0.2, (hos b).1] at hp0
    rw [s1.2, (hos b).2] at hp1
    exact comb_fin3 _ _ _ ⟨hb _ 0 rfl, hb _ 0 rfl, hb _ 0 rfl, ht, hp0, hp1⟩
  · intro b hp
    exact p_fin3 _ _ _ (hb b 0 rfl) (hos b).2 (hin b 4 10 rfl) hp

def gc {β : Type} (S : β → Fin 2 → β) (bv : β → Bool) (pc : β → Fin 3) (v : β × Fin 38) :
    Fin 3 :=
  lc (bv (S v.1 0)) (bv (S v.1 1)) (bv v.1) (pc v.1) v.2

theorem gc_xadj {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ) (bv : β → Bool)
    (pc : β → Fin 3) {v w : β × Fin 38} (h : XAdj S ord v w) : gc S bv pc v ≠ gc S bv pc w := by
  obtain ⟨s, hs, h⟩ := h
  have hv : gc S bv pc v = bc (!bv (S v.1 s)) := by
    unfold gc
    rw [hs]
    exact lc_m (fun s => bv (S v.1 s)) _ _ s
  rw [hv]
  rcases h with ⟨t, ht, hl⟩ | ⟨h0, h1, -⟩
  · have hw : gc S bv pc w = bc (bv (S w.1 t)) := by
      unfold gc
      rw [ht]
      exact lc_r (fun s => bv (S w.1 s)) _ _ t
    rw [hw]
    have : S w.1 t = S v.1 s := hl.1
    rw [this]
    exact bc_ne _
  · have hw : gc S bv pc w = bc (bv w.1) := by
      unfold gc
      rw [h0]
      rfl
    rw [hw, h1]
    exact bc_ne _

theorem gc_proper {β : Type} (S : β → Fin 2 → β) (ord : β × Fin 2 → ℕ) (bv : β → Bool)
    (pc : β → Fin 3) (hnae : ∀ b, ¬ (bv (S b 0) = bv (S b 1) ∧ bv (S b 1) = bv b))
    (hpc : ∀ b, pc b ≠ bc (bv b)) :
    ∀ v w, GAdj S ord v w → gc S bv pc v ≠ gc S bv pc w := by
  intro v w h
  rcases h with ⟨h1, h2⟩ | h | h
  · unfold gc
    rw [← h1]
    exact lc_edge _ _ _ _ (hnae v.1) (hpc v.1) _ _ h2
  · exact gc_xadj S ord bv pc h
  · exact (gc_xadj S ord bv pc h).symm

def fx {β : Type} (mode pp : β → Bool) (v : β × Fin 38) : Option (Fin 3) :=
  if pin2 v.2 = true then some 2
  else if pin1 v.2 = true ∧ mode v.1 = true then some 1
  else if v.2 = 10 ∧ pp v.1 = true then some 1 else none

theorem fx_leaf {β : Type} (mode pp : β → Bool) (v : β × Fin 38) (a : Fin 3)
    (h : fx mode pp v = some a) :
    (pin2 v.2 || pin1 v.2 || decide (v.2 = 10)) = true ∧ a ≠ 0 := by
  unfold fx at h
  split_ifs at h with h1 h2 h3
  · simp only [Option.some.injEq] at h
    subst h
    simp [h1]
  · simp only [Option.some.injEq] at h
    subst h
    simp [h2.1]
  · simp only [Option.some.injEq] at h
    subst h
    simp [h3.1]

theorem fx_pin2 {β : Type} (mode pp : β → Bool) (b : β) (i : Fin 38) (h : pin2 i = true) :
    fx mode pp (b, i) = some 2 := by
  simp [fx, h]

theorem fx_port {β : Type} (mode pp : β → Bool) (b : β) (h : pp b = false) :
    fx mode pp (b, 10) = none := by
  have e1 : pin2 10 = false := by decide
  have e2 : pin1 10 = false := by decide
  simp [fx, h, e1, e2]

theorem fx_pp {β : Type} (mode pp : β → Bool) (b : β) (h : pp b = true) :
    fx mode pp (b, 10) = some 1 := by
  have e1 : pin2 10 = false := by decide
  have e2 : pin1 10 = false := by decide
  simp [fx, h, e1, e2]

theorem fx_pin1 {β : Type} (mode pp : β → Bool) (b : β) (i : Fin 38) (h : pin1 i = true)
    (hm : mode b = true) : fx mode pp (b, i) = some 1 := by
  have h2 : pin2 i = false := by
    revert i
    decide
  simp [fx, h, h2, hm]

theorem gc_fixed {β : Type} (S : β → Fin 2 → β) (bv : β → Bool) (pc : β → Fin 3)
    (mode pp : β → Bool)
    (hnand : ∀ b, mode b = true → bv b = !(bv (S b 0) && bv (S b 1)))
    (hpp : ∀ b, pp b = true → pc b = 1) :
    ∀ v a, fx mode pp v = some a → gc S bv pc v = a := by
  intro v a h
  unfold fx at h
  unfold gc
  split_ifs at h with h1 h2 h3
  · simp only [Option.some.injEq] at h
    rw [← h]
    exact lc_pin2 _ _ _ _ _ h1
  · simp only [Option.some.injEq] at h
    rw [← h]
    exact lc_pin1 _ _ _ _ _ h2.1 (hnand _ h2.2)
  · simp only [Option.some.injEq] at h
    rw [← h, h3.1]
    exact hpp _ h3.2

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def wiresOf (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl stepWire x

theorem wiresOf_length (gs : List Gate) (x : List Bool) :
    (wiresOf gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wiresOf]
  | cons g gs ih =>
    simp only [wiresOf, List.foldl_cons] at ih ⊢
    rw [ih]
    simp [stepWire]
    omega

theorem wiresOf_append (gs1 gs2 : List Gate) (x : List Bool) :
    wiresOf (gs1 ++ gs2) x = wiresOf gs2 (wiresOf gs1 x) := by
  simp [wiresOf, List.foldl_append]

theorem wiresOf_pre (gs : List Gate) (x : List Bool) :
    ∃ t : List Bool, wiresOf gs x = x ++ t := by
  induction gs generalizing x with
  | nil => exact ⟨[], by simp [wiresOf]⟩
  | cons g gs ih =>
    obtain ⟨t, ht⟩ := ih (stepWire x g)
    refine ⟨[g.op.eval (g.inputs.map fun i => x.getD i false)] ++ t, ?_⟩
    simp only [wiresOf, List.foldl_cons] at ht ⊢
    rw [ht]
    simp [stepWire, List.append_assoc]

theorem wiresOf_getD_lt (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (wiresOf gs x).getD w false = x.getD w false := by
  obtain ⟨t, ht⟩ := wiresOf_pre gs x
  rw [ht, List.getD_append _ _ _ _ hw]

theorem wiresOf_getD_gate (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length) :
    (wiresOf gs x).getD (x.length + j) false =
      (gs[j]'hj).op.eval ((gs[j]'hj).inputs.map fun i =>
        (wiresOf (gs.take j) x).getD i false) := by
  have hsplit : gs = gs.take j ++ (gs[j]'hj) :: gs.drop (j + 1) := by
    have := (List.take_append_drop j gs).symm
    rw [List.drop_eq_getElem_cons hj] at this
    exact this
  conv_lhs => rw [hsplit, wiresOf_append]
  change (wiresOf (gs.drop (j + 1)) (stepWire (wiresOf (gs.take j) x) (gs[j]'hj))).getD
    (x.length + j) false = _
  have hlen : (wiresOf (gs.take j) x).length = x.length + j := by
    rw [wiresOf_length, List.length_take]
    omega
  rw [wiresOf_getD_lt (gs.drop (j + 1)) (stepWire (wiresOf (gs.take j) x) (gs[j]'hj))
    (x.length + j) (by simp [stepWire, hlen])]
  simp [stepWire, hlen]

theorem wiresOf_getD_gate_rb (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length)
    (hrb : ∀ i ∈ (gs[j]'hj).inputs, i < x.length + j) :
    (wiresOf gs x).getD (x.length + j) false =
      (gs[j]'hj).op.eval ((gs[j]'hj).inputs.map fun i => (wiresOf gs x).getD i false) := by
  rw [wiresOf_getD_gate gs x j hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < x.length + j := hrb i hi
  have hsplit : gs = gs.take j ++ gs.drop j := (List.take_append_drop j gs).symm
  have hlen : (wiresOf (gs.take j) x).length = x.length + j := by
    rw [wiresOf_length, List.length_take]
    omega
  conv_rhs => rw [hsplit, wiresOf_append]
  rw [wiresOf_getD_lt (gs.drop j) (wiresOf (gs.take j) x) i (by omega)]

theorem gateAt_eq (V : Circuit) (j : ℕ) (hj : j < V.gates.length) :
    gateAt V j = V.gates[j]'hj := by
  unfold gateAt
  exact List.getD_eq_getElem _ _ hj

theorem val_gate (V : Circuit) (x : List Bool) (hR : ReadsBack x.length V) (j : ℕ)
    (hj : j < V.size) :
    (V.wires x).getD (x.length + j) false =
      (gateAt V j).op.eval ((gateAt V j).inputs.map fun i => (V.wires x).getD i false) := by
  have hj' : j < V.gates.length := hj
  rw [gateAt_eq V j hj']
  refine wiresOf_getD_gate_rb V.gates x j hj' ?_
  intro i hi
  have := hR j hj' i
  rw [gateAt_eq V j hj'] at this
  exact this hi

theorem val_input (V : Circuit) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (V.wires x).getD i false = x.getD i false :=
  wiresOf_getD_lt V.gates x i hi

theorem gate_fan (V : Circuit) (hF : FanInTwo V) (j : ℕ) (hj : j < V.size) :
    (gateAt V j).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (gateAt V j).inputs.length ≤ 2 := by
  have hj' : j < V.gates.length := hj
  rw [gateAt_eq V j hj']
  exact hF _ (List.getElem_mem hj')

abbrev BT (r h m : ℕ) : Type := Fin 2 ⊕ Fin (r + h) ⊕ (Fin m × Fin 3) ⊕ Unit

def wireBlk (r h m i : ℕ) : BT r h m :=
  if h1 : i < r + h then Sum.inr (Sum.inl ⟨i, h1⟩)
  else if h2 : i - (r + h) < m then Sum.inr (Sum.inr (Sum.inl (⟨i - (r + h), h2⟩, 2)))
  else Sum.inl 0

def srcOf (r h m : ℕ) (o : Option ℕ) (d : Fin 2) : BT r h m :=
  match o with
  | some i => wireBlk r h m i
  | none => Sum.inl d

def opD : GateOp → Fin 2
  | GateOp.and => 1
  | _ => 0

def gateSrc (r h m : ℕ) (g : Gate) (j : Fin m) (k : Fin 3) (s : Fin 2) : BT r h m :=
  if k = 0 then
    (match g.op with
     | GateOp.and =>
        if s = 0 then srcOf r h m g.inputs[0]? (opD g.op) else srcOf r h m g.inputs[1]? (opD g.op)
     | _ => srcOf r h m g.inputs[0]? (opD g.op))
  else if k = 1 then srcOf r h m g.inputs[1]? (opD g.op)
  else
    (match g.op with
     | GateOp.and => Sum.inr (Sum.inr (Sum.inl (j, 0)))
     | GateOp.or => Sum.inr (Sum.inr (Sum.inl (j, if s = 0 then 0 else 1)))
     | _ => srcOf r h m g.inputs[0]? (opD g.op))

def gS (r h : ℕ) (V : Circuit) : BT r h V.size → Fin 2 → BT r h V.size
  | Sum.inl t, s => if t = 0 then Sum.inl s else Sum.inl 0
  | Sum.inr (Sum.inl _), s => Sum.inl s
  | Sum.inr (Sum.inr (Sum.inl (j, k))), s => gateSrc r h V.size (gateAt V j.val) j k s
  | Sum.inr (Sum.inr (Sum.inr _)), _ => wireBlk r h V.size V.output

def gMode (r h m : ℕ) : BT r h m → Bool
  | Sum.inl t => decide (t = 1)
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr _) => true

def gPP (r h m : ℕ) : BT r h m → Bool
  | Sum.inl t => decide (t = 0)
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr (Sum.inl _)) => false
  | Sum.inr (Sum.inr (Sum.inr _)) => true

def gRk (r h m : ℕ) : BT r h m → ℕ
  | Sum.inl t => t.val
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl (j, k))) => 2 + 3 * j.val + k.val
  | Sum.inr (Sum.inr (Sum.inr _)) => 5 + 3 * m

def gVal (g : Gate) (val : ℕ → Bool) (k : ℕ) : Bool :=
  (g.inputs[k]?.map val).getD (decide (opD g.op = 1))

def gBv (r h : ℕ) (V : Circuit) (val : ℕ → Bool) : BT r h V.size → Bool
  | Sum.inl t => decide (t = 1)
  | Sum.inr (Sum.inl i) => val i.val
  | Sum.inr (Sum.inr (Sum.inl (j, k))) =>
      if k = 0 then
        (match (gateAt V j.val).op with
         | GateOp.and => !(gVal (gateAt V j.val) val 0 && gVal (gateAt V j.val) val 1)
         | _ => !(gVal (gateAt V j.val) val 0))
      else if k = 1 then !(gVal (gateAt V j.val) val 1)
      else val (r + h + j.val)
  | Sum.inr (Sum.inr (Sum.inr _)) => !(val V.output)

def gPc (r h m : ℕ) (x : Fin r → Bool) : BT r h m → Fin 3
  | Sum.inl t => if t = 0 then 1 else 2
  | Sum.inr (Sum.inl i) => if hi : i.val < r then (if x ⟨i.val, hi⟩ = true then 2 else 1) else 2
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 1

theorem eval_two (g : Gate) (val : ℕ → Bool)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) :
    g.op.eval (g.inputs.map val) =
      (match g.op with
       | GateOp.and => gVal g val 0 && gVal g val 1
       | GateOp.or => gVal g val 0 || gVal g val 1
       | _ => !(gVal g val 0)) := by
  obtain ⟨op, inputs⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [GateOp.eval, gVal, opD]
  · rcases hop with rfl | rfl | rfl <;> simp [GateOp.eval, gVal, opD]
  · rcases hop with rfl | rfl | rfl <;> simp [GateOp.eval, gVal, opD]
  · simp at hlen

theorem gate_rel (r h m : ℕ) (g : Gate) (j : Fin m) (val : ℕ → Bool) (bv : BT r h m → Bool)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2)
    (hsrc : ∀ k, bv (srcOf r h m g.inputs[k]? (opD g.op)) = gVal g val k) :
    ((∀ k : Fin 3, bv (Sum.inr (Sum.inr (Sum.inl (j, k)))) =
        !(bv (gateSrc r h m g j k 0) && bv (gateSrc r h m g j k 1))) →
      bv (Sum.inr (Sum.inr (Sum.inl (j, 2)))) = g.op.eval (g.inputs.map val)) ∧
    (bv (Sum.inr (Sum.inr (Sum.inl (j, 0)))) =
        (match g.op with
         | GateOp.and => !(gVal g val 0 && gVal g val 1)
         | _ => !(gVal g val 0)) →
      bv (Sum.inr (Sum.inr (Sum.inl (j, 1)))) = !(gVal g val 1) →
      bv (Sum.inr (Sum.inr (Sum.inl (j, 2)))) = g.op.eval (g.inputs.map val) →
      ∀ k : Fin 3, bv (Sum.inr (Sum.inr (Sum.inl (j, k)))) =
        !(bv (gateSrc r h m g j k 0) && bv (gateSrc r h m g j k 1))) := by
  rw [eval_two g val hop hlen]
  have h0 := hsrc 0
  have h1 := hsrc 1
  obtain ⟨op, inputs⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at h0 h1 ⊢
  generalize gVal ⟨op, inputs⟩ val 0 = a at *
  generalize gVal ⟨op, inputs⟩ val 1 = b at *
  constructor
  · intro hn
    have e0 := hn 0
    have e1 := hn 1
    have e2 := hn 2
    rcases hop with rfl | rfl | rfl <;> simp [gateSrc, h0, h1] at e0 e1 e2 ⊢ <;>
      simp [e2, e0, e1]
  · intro e0 e1 e2 k
    rcases hop with rfl | rfl | rfl <;> fin_cases k <;>
      simp [gateSrc, h0, h1, e0, e1, e2]

theorem src_val (r h m : ℕ) (g : Gate) (val : ℕ → Bool) (bv : BT r h m → Bool)
    (hc : ∀ d : Fin 2, bv (Sum.inl d) = decide (d = 1))
    (hw : ∀ i ∈ g.inputs, bv (wireBlk r h m i) = val i) (k : ℕ) :
    bv (srcOf r h m g.inputs[k]? (opD g.op)) = gVal g val k := by
  unfold gVal srcOf
  cases hk : g.inputs[k]? with
  | none => simp [hc]
  | some i =>
    simp only [Option.map_some, Option.getD_some]
    exact hw i (List.mem_of_getElem? hk)

theorem wireBlk_val (r h m : ℕ) (bv : BT r h m → Bool) (val : ℕ → Bool) (j : ℕ)
    (hin : ∀ i : Fin (r + h), bv (Sum.inr (Sum.inl i)) = val i.val)
    (hg : ∀ (j' : ℕ) (hj : j' < m), j' < j →
      bv (Sum.inr (Sum.inr (Sum.inl (⟨j', hj⟩, 2)))) = val (r + h + j'))
    (hjm : j ≤ m) (i : ℕ) (hi : i < r + h + j) : bv (wireBlk r h m i) = val i := by
  unfold wireBlk
  by_cases h1 : i < r + h
  · rw [dite_eq_left h1]
    exact hin ⟨i, h1⟩
  · have h2 : i - (r + h) < m := by omega
    rw [dite_eq_right h1, dite_eq_left h2, hg _ h2 (by omega)]
    congr 1
    omega

theorem wireBlk_rk (r h m : ℕ) (j : ℕ) (i : ℕ) (hi : i < r + h + j) :
    gRk r h m (wireBlk r h m i) < 2 + 3 * j := by
  unfold wireBlk
  by_cases h1 : i < r + h
  · rw [dite_eq_left h1]
    simp only [gRk]
    omega
  · rw [dite_eq_right h1]
    by_cases h2 : i - (r + h) < m
    · rw [dite_eq_left h2]
      simp only [gRk]
      have : ((2 : Fin 3) : ℕ) = 2 := rfl
      omega
    · rw [dite_eq_right h2]
      simp only [gRk]
      have : ((0 : Fin 2) : ℕ) = 0 := rfl
      omega


theorem ite_bc (b : Bool) [inst : Decidable (b = true)] :
    @ite (Fin 3) (b = true) inst 1 0 = bc b := by
  cases b <;> simp [bc]

def Spec {α : Type} (r h : ℕ) (G : SimpleGraph α) (port : Fin r → α)
    (view : Fin r ⊕ Fin h → α) (fixed : α → Option (Fin 3))
    (acc : (Fin r → Bool) → (Fin r → Bool) → (Fin h → Bool) → Prop) : Prop :=
  G.Connected ∧ (∃ c : α → Fin 3, ∀ v w, G.Adj v w → c v ≠ c w) ∧
  (∀ v, Set.ncard {u | G.Adj v u} ≤ 4) ∧
  (∀ v w, Set.ncard {u | G.Adj v u} = 4 → Set.ncard {u | G.Adj w u} = 4 → ¬ G.Adj v w) ∧
  (∀ v, Set.ncard {u | G.Adj v u} = 4 → ∃ w, G.Adj v w ∧ fixed w = some 2) ∧
  (∀ i, Set.ncard {u | G.Adj (port i) u} = 1 ∧ fixed (port i) = none) ∧
  (∀ v a, fixed v = some a → Set.ncard {u | G.Adj v u} = 1 ∧ a ≠ 0) ∧
  (∀ c : α → Fin 3, (∀ v w, G.Adj v w → c v ≠ c w) → (∀ v a, fixed v = some a → c v = a) →
    ∀ j, c (view j) ≠ 2) ∧
  ∀ x z y, (∃ c : α → Fin 3, ((∀ v w, G.Adj v w → c v ≠ c w) ∧
      ∀ v a, fixed v = some a → c v = a) ∧ (∀ i, x i = false → c (port i) = 1) ∧
      (∀ i, c (view (Sum.inl i)) = bc (z i)) ∧ ∀ j, c (view (Sum.inr j)) = bc (y j)) ↔
    acc x z y

theorem transfer {α : Type} [Fintype α] (r h : ℕ) (G : SimpleGraph α) (port : Fin r → α)
    (hport : Function.Injective port) (view : Fin r ⊕ Fin h → α)
    (hview : Function.Injective view) (fixed : α → Option (Fin 3))
    (acc : (Fin r → Bool) → (Fin r → Bool) → (Fin h → Bool) → Prop)
    (H : Spec r h G port view fixed acc) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (n : Nat) (G : SimpleGraph (Fin n)) (port : Fin r ↪ Fin n)
    (view : (Fin r ⊕ Fin h) ↪ Fin n) (fixed : Fin n → Option (Fin 3)),
    n = Fintype.card α ∧
    (let deg := fun v : Fin n => (Finset.univ.filter (fun w => G.Adj v w)).card
    let proper := fun c : Fin n → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
    let base := fun c : Fin n → Fin 3 => proper c ∧ ∀ v a, fixed v = some a → c v = a
    G.Connected ∧ (∃ c, proper c) ∧
    (∀ v, deg v ≤ 4) ∧ (∀ v w, deg v = 4 → deg w = 4 → ¬ G.Adj v w) ∧
    (∀ v, deg v = 4 → ∃ w, G.Adj v w ∧ fixed w = some 2) ∧
    (∀ i, deg (port i) = 1 ∧ fixed (port i) = none) ∧
    (∀ v a, fixed v = some a → deg v = 1 ∧ a ≠ 0) ∧
    (∀ c, base c → ∀ j, c (view j) ≠ 2) ∧
    ∀ (x z : Fin r → Bool) (y : Fin h → Bool),
      (∃ c, base c ∧ (∀ i, x i = false → c (port i) = 1) ∧
        (∀ i, c (view (Sum.inl i)) = (if z i then 1 else 0)) ∧
        ∀ j, c (view (Sum.inr j)) = (if y j then 1 else 0)) ↔
      acc x z y)) := by
  obtain ⟨hconn, ⟨c0, hc0⟩, hd4, hnadj, hpin, hpt, hfx, hvw, hiff⟩ := H
  refine ⟨Fintype.card α, G.comap (Fintype.equivFin α).symm,
    ⟨fun i => Fintype.equivFin α (port i), fun a b hab => hport ((Fintype.equivFin α).injective hab)⟩,
    ⟨fun j => Fintype.equivFin α (view j), fun a b hab => hview ((Fintype.equivFin α).injective hab)⟩,
    fun v => fixed ((Fintype.equivFin α).symm v), rfl, ?_⟩
  intro deg proper base
  have hdeg : ∀ v, deg v = Set.ncard {u | G.Adj ((Fintype.equivFin α).symm v) u} := by
    intro v
    simp only [deg]
    rw [card_filter_ncard]
    have : {w | (G.comap (Fintype.equivFin α).symm).Adj v w} =
        (Fintype.equivFin α) '' {u | G.Adj ((Fintype.equivFin α).symm v) u} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_image, SimpleGraph.comap_adj]
      constructor
      · intro hw
        exact ⟨_, hw, Equiv.apply_symm_apply _ _⟩
      · rintro ⟨u, hu, rfl⟩
        rw [Equiv.symm_apply_apply]
        exact hu
    rw [this, Set.ncard_image_of_injective _ (Fintype.equivFin α).injective]
  have hpr : ∀ c : Fin (Fintype.card α) → Fin 3, proper c →
      ∀ v w, G.Adj v w → c (Fintype.equivFin α v) ≠ c (Fintype.equivFin α w) := by
    intro c hc v w hvw'
    apply hc
    simp only [SimpleGraph.comap_adj, Equiv.symm_apply_apply]
    exact hvw'
  have hfb : ∀ c : Fin (Fintype.card α) → Fin 3,
      (∀ v a, fixed ((Fintype.equivFin α).symm v) = some a → c v = a) →
      ∀ v a, fixed v = some a → c (Fintype.equivFin α v) = a := by
    intro c hc v a hva
    apply hc
    rw [Equiv.symm_apply_apply]
    exact hva
  have hsa : ∀ a, (Fintype.equivFin α).symm (Fintype.equivFin α a) = a :=
    fun a => Equiv.symm_apply_apply _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (SimpleGraph.Iso.comap (Fintype.equivFin α).symm G).connected_iff.mpr hconn
  · exact ⟨fun v => c0 ((Fintype.equivFin α).symm v), fun v w hvw' => hc0 _ _ hvw'⟩
  · intro v
    rw [hdeg]
    exact hd4 _
  · intro v w hv hw
    rw [hdeg] at hv hw
    exact hnadj _ _ hv hw
  · intro v hv
    rw [hdeg] at hv
    obtain ⟨w, hw, hw2⟩ := hpin _ hv
    refine ⟨Fintype.equivFin α w, ?_, ?_⟩
    · simp only [SimpleGraph.comap_adj, Equiv.symm_apply_apply]
      exact hw
    · simp only [Equiv.symm_apply_apply]
      exact hw2
  · intro i
    rw [hdeg]
    have := hpt i
    rw [← hsa (port i)] at this
    exact this
  · intro v a hva
    rw [hdeg]
    exact hfx _ a hva
  · intro c hc j
    exact hvw (fun v => c (Fintype.equivFin α v)) (hpr c hc.1) (hfb c hc.2) j
  · intro x z y
    rw [← hiff x z y]
    constructor
    · rintro ⟨c, hc, hp, hz, hy⟩
      refine ⟨fun v => c (Fintype.equivFin α v), ⟨hpr c hc.1, hfb c hc.2⟩, hp, ?_, ?_⟩
      · intro i
        have := hz i
        rw [ite_bc] at this
        exact this
      · intro j
        have := hy j
        rw [ite_bc] at this
        exact this
    · rintro ⟨c, hc, hp, hz, hy⟩
      refine ⟨fun v => c ((Fintype.equivFin α).symm v), ⟨fun v w hvw' => hc.1 _ _ hvw',
        fun v a hva => hc.2 _ a hva⟩, ?_, ?_, ?_⟩
      · intro i hi
        have := hp i hi
        rw [← hsa (port i)] at this
        exact this
      · intro i
        rw [ite_bc]
        have := hz i
        rw [← hsa (view (Sum.inl i))] at this
        exact this
      · intro j
        rw [ite_bc]
        have := hy j
        rw [← hsa (view (Sum.inr j))] at this
        exact this


theorem src_rk (r h m : ℕ) (g : Gate) (j : ℕ) (hw : ∀ i ∈ g.inputs, i < r + h + j) (k : ℕ)
    (d : Fin 2) : gRk r h m (srcOf r h m g.inputs[k]? d) < 2 + 3 * j := by
  unfold srcOf
  cases hk : g.inputs[k]? with
  | none =>
    simp only [gRk]
    omega
  | some i => exact wireBlk_rk r h m j i (hw i (List.mem_of_getElem? hk))

theorem gateSrc_rk (r h m : ℕ) (g : Gate) (j : Fin m) (k : Fin 3)
    (h0 : gRk r h m (srcOf r h m g.inputs[0]? (opD g.op)) < 2 + 3 * j.val)
    (h1 : gRk r h m (srcOf r h m g.inputs[1]? (opD g.op)) < 2 + 3 * j.val) :
    gRk r h m (gateSrc r h m g j k 0) < gRk r h m (Sum.inr (Sum.inr (Sum.inl (j, k)))) := by
  obtain ⟨op, inputs⟩ := g
  simp only at h0 h1
  have e : ∀ k' : Fin 3, gRk r h m (Sum.inr (Sum.inr (Sum.inl (j, k')))) = 2 + 3 * j.val + k'.val :=
    fun _ => rfl
  rw [e]
  cases op <;> fin_cases k <;> simp [gateSrc, e] <;> omega

theorem rk_ok (r h : ℕ) (V : Circuit) (hR : ReadsBack (r + h) V)
    (hout : V.output < r + h + V.size) :
    ∀ b : BT r h V.size, b = Sum.inl 0 ∨
      gRk r h V.size (gS r h V b 0) < gRk r h V.size b := by
  rintro (t | i | ⟨j, k⟩ | u)
  · fin_cases t
    · left
      rfl
    · right
      simp [gS, gRk]
  · right
    simp [gS, gRk]
  · right
    have hs := src_rk r h V.size (gateAt V j.val) j.val (hR j.val j.isLt)
    have h0 := hs 0 (opD (gateAt V j.val).op)
    have h1 := hs 1 (opD (gateAt V j.val).op)
    exact gateSrc_rk r h V.size (gateAt V j.val) j k h0 h1
  · right
    have := wireBlk_rk r h V.size V.size V.output hout
    change gRk r h V.size (wireBlk r h V.size V.output) < 5 + 3 * V.size
    omega

theorem gbv_ok (r h : ℕ) (V : Circuit) (hF : FanInTwo V) (hR : ReadsBack (r + h) V)
    (hout : V.output < r + h + V.size) (x : List Bool) (hx : x.length = r + h) :
    ∀ b : BT r h V.size,
      (gMode r h V.size b = true →
        gBv r h V (fun i => (V.wires x).getD i false) b =
          !(gBv r h V (fun i => (V.wires x).getD i false) (gS r h V b 0) &&
            gBv r h V (fun i => (V.wires x).getD i false) (gS r h V b 1))) ∧
      (gMode r h V.size b = false →
        gBv r h V (fun i => (V.wires x).getD i false) (gS r h V b 0) ≠
          gBv r h V (fun i => (V.wires x).getD i false) (gS r h V b 1)) := by
  have hwb : ∀ i, i < r + h + V.size →
      gBv r h V (fun i => (V.wires x).getD i false) (wireBlk r h V.size i) =
        (V.wires x).getD i false :=
    wireBlk_val r h V.size (gBv r h V (fun i => (V.wires x).getD i false))
      (fun i => (V.wires x).getD i false) V.size (fun i => rfl)
      (fun j' hj' _ => by simp [gBv]) le_rfl
  rintro (t | i | ⟨j, k⟩ | u)
  · fin_cases t <;> simp [gMode, gS, gBv]
  · simp [gMode, gS, gBv]
  · constructor
    · intro _
      have hj := j.isLt
      have hfan := gate_fan V hF j.val hj
      have hw : ∀ i ∈ (gateAt V j.val).inputs,
          gBv r h V (fun i => (V.wires x).getD i false) (wireBlk r h V.size i) =
            (V.wires x).getD i false := by
        intro i hi
        have := hR j.val hj i hi
        exact hwb i (by omega)
      have hsrc := src_val r h V.size (gateAt V j.val) (fun i => (V.wires x).getD i false)
        (gBv r h V (fun i => (V.wires x).getD i false)) (fun d => rfl) hw
      have hv := val_gate V x (by rw [hx]; exact hR) j.val hj
      rw [hx] at hv
      exact (gate_rel r h V.size (gateAt V j.val) j (fun i => (V.wires x).getD i false)
        (gBv r h V (fun i => (V.wires x).getD i false)) hfan.1 hfan.2 hsrc).2
        (by simp [gBv]) (by simp [gBv]) (by simp only [gBv]; exact hv) k
    · intro hm
      simp [gMode] at hm
  · constructor
    · intro _
      change (!(V.wires x).getD V.output false) =
        !(gBv r h V (fun i => (V.wires x).getD i false) (wireBlk r h V.size V.output) &&
          gBv r h V (fun i => (V.wires x).getD i false) (wireBlk r h V.size V.output))
      rw [hwb _ hout]
      simp
    · intro hm
      simp [gMode] at hm


theorem in_left {r h : ℕ} (z : Fin r → Bool) (y : Fin h → Bool) (a : Fin r) :
    (List.ofFn z ++ List.ofFn y).getD a.val false = z a := by
  rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
  simp

theorem in_right {r h : ℕ} (z : Fin r → Bool) (y : Fin h → Bool) (b : Fin h) :
    (List.ofFn z ++ List.ofFn y).getD (r + b.val) false = y b := by
  rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
  simp

theorem two_ne_bc : ∀ a : Bool, (2 : Fin 3) ≠ bc a := by decide

theorem bc_inj : ∀ a b : Bool, bc a = bc b → a = b := by decide

theorem nand_nae : ∀ u v o : Bool, o = (!(u && v)) → ¬ (u = v ∧ v = o) := by decide

theorem deg4_big {β : Type} [Fintype β] [DecidableEq β] (S : β → Fin 2 → β)
    (ord : β × Fin 2 → ℕ) (hord : Function.Injective ord) (v : β × Fin 38)
    (h : Set.ncard {w | GAdj S ord v w} = 4) : big v.2 = true := by
  by_contra hb
  have h1 := deg_le S ord hord v
  have h2 := small_le v.2 (by simpa using hb)
  omega

theorem core (r h : ℕ) (V : Circuit) (hF : FanInTwo V) (hR : ReadsBack (r + h) V)
    (hout : V.output < r + h + V.size)
    (ord : BT r h V.size × Fin 2 → ℕ) (hord : Function.Injective ord) :
    Spec r h (Gr (gS r h V) ord)
      (fun i => (Sum.inr (Sum.inl (Fin.castAdd h i)), 10))
      (fun j => (Sum.inr (Sum.inl (finSumFinEquiv j)), 0))
      (fx (gMode r h V.size) (gPP r h V.size))
      (fun x z y => (∀ i, z i = true → x i = true) ∧
        (V.wires (List.ofFn z ++ List.ofFn y)).getD V.output false = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact gr_connected (gS r h V) ord (Sum.inl 0) (gRk r h V.size) (rk_ok r h V hR hout)
  · have hok := gbv_ok r h V hF hR hout (List.replicate (r + h) false) (by simp)
    refine ⟨gc (gS r h V) (gBv r h V (fun i =>
      (V.wires (List.replicate (r + h) false)).getD i false)) (fun _ => 2), ?_⟩
    refine gc_proper (gS r h V) ord _ _ ?_ (fun b => two_ne_bc _)
    intro b
    cases hm : gMode r h V.size b with
    | false => exact fun hh => (hok b).2 hm hh.1
    | true => exact nand_nae _ _ _ ((hok b).1 hm)
  · intro v
    exact (deg_le (gS r h V) ord hord v).trans (idg_cap_le v.2)
  · intro v w hv hw hadj
    have bv := deg4_big (gS r h V) ord hord v hv
    have bw := deg4_big (gS r h V) ord hord w hw
    rcases hadj with ⟨-, h2⟩ | hx
    · exact big_nonadj _ _ h2 bv bw
    · rcases xx_small (gS r h V) ord hx with h3 | h3
      · rw [bv] at h3
        exact Bool.noConfusion h3
      · rw [bw] at h3
        exact Bool.noConfusion h3
  · intro v hv
    obtain ⟨j, hj, hp⟩ := big_leaf v.2 (deg4_big (gS r h V) ord hord v hv)
    exact ⟨(v.1, j), Or.inl ⟨rfl, hj⟩, fx_pin2 _ _ _ _ hp⟩
  · intro i
    refine ⟨?_, fx_port _ _ _ rfl⟩
    have h1 := deg_le (gS r h V) ord hord (Sum.inr (Sum.inl (Fin.castAdd h i)), 10)
    have h2 := leaf_deg 10 rfl
    obtain ⟨j, hj⟩ := h2.2
    have h3 := deg_pos (gS r h V) ord (Sum.inr (Sum.inl (Fin.castAdd h i)), 10) j hj
    have h4 := h2.1
    change Set.ncard {w | GAdj (gS r h V) ord (Sum.inr (Sum.inl (Fin.castAdd h i)), 10) w} = 1
    simp only at h1
    omega
  · intro v a hva
    have hl := fx_leaf _ _ v a hva
    refine ⟨?_, hl.2⟩
    have h1 := deg_le (gS r h V) ord hord v
    have h2 := leaf_deg v.2 hl.1
    obtain ⟨j, hj⟩ := h2.2
    have h3 := deg_pos (gS r h V) ord v j hj
    have h4 := h2.1
    change Set.ncard {w | GAdj (gS r h V) ord v w} = 1
    omega
  · intro c hc hfix j
    have h1 : c (Sum.inr (Sum.inl (finSumFinEquiv j)), 0) ≠
        c (Sum.inr (Sum.inl (finSumFinEquiv j)), 5) := hc _ _ (Or.inl ⟨rfl, rfl⟩)
    rw [hfix _ 2 (fx_pin2 _ _ _ 5 rfl)] at h1
    exact h1
  · intro x z y
    have hx0 : (List.ofFn z ++ List.ofFn y).length = r + h := by simp
    constructor
    · rintro ⟨c, ⟨hprop, hfix⟩, hp, hz, hy⟩
      obtain ⟨bv, hbv0, hnand, hP⟩ := sound (gS r h V) ord (gMode r h V.size) c hprop
        (fun b i hi => hfix _ _ (fx_pin2 _ _ b i hi))
        (fun b i hi hm => hfix _ _ (fx_pin1 _ _ b i hi hm))
      have f0 : bv (Sum.inl 0) = false := hP _ (hfix _ _ (fx_pp _ _ (Sum.inl 0) rfl))
      have f1 : bv (Sum.inl 1) = true := by
        have := hnand (Sum.inl 1) rfl
        change bv (Sum.inl 1) = !(bv (Sum.inl 0) && bv (Sum.inl 0)) at this
        rw [this, f0]
        rfl
      have hc : ∀ d : Fin 2, bv (Sum.inl d) = decide (d = 1) := by
        intro d
        fin_cases d
        · exact f0
        · exact f1
      have hin : ∀ i : Fin (r + h), bv (Sum.inr (Sum.inl i)) =
          (V.wires (List.ofFn z ++ List.ofFn y)).getD i.val false := by
        intro i
        obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
        rw [val_input V _ _ (by rw [hx0]; exact (finSumFinEquiv j).isLt)]
        rcases j with a | b
        · have := hz a
          rw [hbv0] at this
          rw [bc_inj _ _ this]
          exact (in_left z y a).symm
        · have := hy b
          rw [hbv0] at this
          rw [bc_inj _ _ this]
          exact (in_right z y b).symm
      have hg : ∀ (j : ℕ) (hj : j < V.size),
          bv (Sum.inr (Sum.inr (Sum.inl (⟨j, hj⟩, 2)))) =
            (V.wires (List.ofFn z ++ List.ofFn y)).getD (r + h + j) false := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ih =>
          intro hj
          have hfan := gate_fan V hF j hj
          have hw : ∀ i ∈ (gateAt V j).inputs, bv (wireBlk r h V.size i) =
              (V.wires (List.ofFn z ++ List.ofFn y)).getD i false :=
            fun i hi => wireBlk_val r h V.size bv
              (fun i => (V.wires (List.ofFn z ++ List.ofFn y)).getD i false) j hin
              (fun j' hj' hlt => ih j' hlt hj') hj.le i (hR j hj i hi)
          have hsrc := src_val r h V.size (gateAt V j)
            (fun i => (V.wires (List.ofFn z ++ List.ofFn y)).getD i false) bv hc hw
          have hrel := (gate_rel r h V.size (gateAt V j) ⟨j, hj⟩
            (fun i => (V.wires (List.ofFn z ++ List.ofFn y)).getD i false) bv
            hfan.1 hfan.2 hsrc).1
            (fun k => hnand (Sum.inr (Sum.inr (Sum.inl (⟨j, hj⟩, k)))) rfl)
          rw [hrel]
          have hv := val_gate V (List.ofFn z ++ List.ofFn y) (by rw [hx0]; exact hR) j hj
          rw [hx0] at hv
          exact hv.symm
      have hwb : ∀ i, i < r + h + V.size → bv (wireBlk r h V.size i) =
          (V.wires (List.ofFn z ++ List.ofFn y)).getD i false :=
        wireBlk_val r h V.size bv _ V.size hin (fun j' hj' _ => hg j' hj') le_rfl
      constructor
      · intro i hzi
        by_contra hxi
        have hxf : x i = false := by simpa using hxi
        have h1 := hP _ (hp i hxf)
        rw [hin (Fin.castAdd h i), val_input V _ _ (by rw [hx0]; exact (Fin.castAdd h i).isLt)]
          at h1
        have h2 := in_left z y i
        change (List.ofFn z ++ List.ofFn y).getD i.val false = false at h1
        rw [h2, hzi] at h1
        exact Bool.noConfusion h1
      · have ff : bv (Sum.inr (Sum.inr (Sum.inr ()))) = false :=
          hP _ (hfix _ _ (fx_pp _ _ (Sum.inr (Sum.inr (Sum.inr ()))) rfl))
        have hn := hnand (Sum.inr (Sum.inr (Sum.inr ()))) rfl
        change bv (Sum.inr (Sum.inr (Sum.inr ()))) =
          !(bv (wireBlk r h V.size V.output) && bv (wireBlk r h V.size V.output)) at hn
        rw [hwb _ hout, ff] at hn
        simpa using hn
    · rintro ⟨hzx, hacc⟩
      have hok := gbv_ok r h V hF hR hout (List.ofFn z ++ List.ofFn y) hx0
      have hpc : ∀ b : BT r h V.size, gPc r h V.size x b ≠
          bc (gBv r h V (fun i => (V.wires (List.ofFn z ++ List.ofFn y)).getD i false) b) := by
        rintro (t | i | ⟨j, k⟩ | u)
        · fin_cases t <;> simp [gPc, gBv, bc]
        · change (if hi : i.val < r then (if x ⟨i.val, hi⟩ = true then 2 else 1) else 2) ≠
            bc ((V.wires (List.ofFn z ++ List.ofFn y)).getD i.val false)
          by_cases hi : i.val < r
          · rw [dite_eq_left hi]
            by_cases hxi : x ⟨i.val, hi⟩ = true
            · rw [ite_eq_left hxi]
              exact two_ne_bc _
            · rw [ite_eq_right hxi]
              rw [val_input V _ _ (by rw [hx0]; exact i.isLt)]
              have h2 := in_left z y ⟨i.val, hi⟩
              rw [h2]
              have : z ⟨i.val, hi⟩ = false := by
                by_contra hh
                exact hxi (hzx _ (by simpa using hh))
              rw [this]
              decide
          · rw [dite_eq_right hi]
            exact two_ne_bc _
        · exact two_ne_bc _
        · change (1 : Fin 3) ≠
            bc (!(V.wires (List.ofFn z ++ List.ofFn y)).getD V.output false)
          rw [hacc]
          decide
      have hpp : ∀ b : BT r h V.size, gPP r h V.size b = true → gPc r h V.size x b = 1 := by
        rintro (t | i | ⟨j, k⟩ | u)
        · fin_cases t <;> simp [gPP, gPc]
        · simp [gPP]
        · simp [gPP]
        · intro _
          rfl
      refine ⟨gc (gS r h V) (gBv r h V (fun i =>
        (V.wires (List.ofFn z ++ List.ofFn y)).getD i false)) (gPc r h V.size x),
        ⟨gc_proper (gS r h V) ord _ _ ?_ hpc,
          gc_fixed (gS r h V) _ _ _ _ (fun b hm => (hok b).1 hm) hpp⟩, ?_, ?_, ?_⟩
      · intro b
        cases hm : gMode r h V.size b with
        | false => exact fun hh => (hok b).2 hm hh.1
        | true => exact nand_nae _ _ _ ((hok b).1 hm)
      · intro i hxi
        change gPc r h V.size x (Sum.inr (Sum.inl (Fin.castAdd h i))) = 1
        change (if hi : (Fin.castAdd h i).val < r then
          (if x ⟨(Fin.castAdd h i).val, hi⟩ = true then 2 else 1) else 2) = (1 : Fin 3)
        rw [dite_eq_left (show (Fin.castAdd h i).val < r from i.isLt)]
        have : x ⟨(Fin.castAdd h i).val, i.isLt⟩ = false := hxi
        rw [this]
        rfl
      · intro i
        change bc ((V.wires (List.ofFn z ++ List.ofFn y)).getD
          (finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin h)).val false) = bc (z i)
        rw [val_input V _ _ (by rw [hx0]; exact (finSumFinEquiv _).isLt)]
        exact congrArg bc (in_left z y i)
      · intro j
        change bc ((V.wires (List.ofFn z ++ List.ofFn y)).getD
          (finSumFinEquiv (Sum.inr j : Fin r ⊕ Fin h)).val false) = bc (y j)
        rw [val_input V _ _ (by rw [hx0]; exact (finSumFinEquiv _).isLt)]
        exact congrArg bc (in_right z y j)

theorem main : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ (r h : Nat) (V : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo V →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (r+h) V → V.output < r+h+V.size →
  ∃ (n : Nat) (G : SimpleGraph (Fin n)) (port : Fin r ↪ Fin n)
    (view : (Fin r ⊕ Fin h) ↪ Fin n) (fixed : Fin n → Option (Fin 3)),
    let deg := fun v : Fin n => (Finset.univ.filter (fun w => G.Adj v w)).card
    let proper := fun c : Fin n → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
    let base := fun c : Fin n → Fin 3 => proper c ∧ ∀ v a, fixed v = some a → c v = a
    n ≤ K*(r+h+V.size+1) ∧ G.Connected ∧ (∃ c, proper c) ∧
    (∀ v, deg v ≤ 4) ∧ (∀ v w, deg v = 4 → deg w = 4 → ¬ G.Adj v w) ∧
    (∀ v, deg v = 4 → ∃ w, G.Adj v w ∧ fixed w = some 2) ∧
    (∀ i, deg (port i) = 1 ∧ fixed (port i) = none) ∧
    (∀ v a, fixed v = some a → deg v = 1 ∧ a ≠ 0) ∧
    (∀ c, base c → ∀ j, c (view j) ≠ 2) ∧
    ∀ (x z : Fin r → Bool) (y : Fin h → Bool),
      (∃ c, base c ∧ (∀ i, x i = false → c (port i) = 1) ∧
        (∀ i, c (view (Sum.inl i)) = (if z i then 1 else 0)) ∧
        ∀ j, c (view (Sum.inr j)) = (if y j then 1 else 0)) ↔
      (∀ i, z i = true → x i = true) ∧
        (V.wires (List.ofFn z ++ List.ofFn y)).getD V.output false = true) := by
  refine ⟨114, ?_⟩
  intro r h V hF hR hout
  have hord : Function.Injective
      (fun p : BT r h V.size × Fin 2 => (Fintype.equivFin (BT r h V.size × Fin 2) p).val) :=
    fun a b hab => (Fintype.equivFin (BT r h V.size × Fin 2)).injective (Fin.ext hab)
  have hcore := core r h V hF hR hout _ hord
  obtain ⟨n, G, port, view, fixed, hn, rest⟩ := transfer r h _ _
    (fun a b hab => by
      have := (Prod.mk.inj hab).1
      exact Fin.castAdd_injective _ _ (Sum.inl_injective (Sum.inr_injective this)))
    _
    (fun a b hab => by
      have := (Prod.mk.inj hab).1
      exact finSumFinEquiv.injective (Sum.inl_injective (Sum.inr_injective this)))
    _ _ hcore
  refine ⟨n, G, port, view, fixed, ?_⟩
  intro deg proper base
  refine ⟨?_, rest⟩
  rw [hn]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

end PEqualNP.Outside.L_pcx_497

theorem PEqualNP.Outside.L_pcx_497 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ (r h : Nat) (V : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo V →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (r+h) V → V.output < r+h+V.size →
  ∃ (n : Nat) (G : SimpleGraph (Fin n)) (port : Fin r ↪ Fin n)
    (view : (Fin r ⊕ Fin h) ↪ Fin n) (fixed : Fin n → Option (Fin 3)),
    let deg := fun v : Fin n => (Finset.univ.filter (fun w => G.Adj v w)).card
    let proper := fun c : Fin n → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
    let base := fun c : Fin n → Fin 3 => proper c ∧ ∀ v a, fixed v = some a → c v = a
    n ≤ K*(r+h+V.size+1) ∧ G.Connected ∧ (∃ c, proper c) ∧
    (∀ v, deg v ≤ 4) ∧ (∀ v w, deg v = 4 → deg w = 4 → ¬ G.Adj v w) ∧
    (∀ v, deg v = 4 → ∃ w, G.Adj v w ∧ fixed w = some 2) ∧
    (∀ i, deg (port i) = 1 ∧ fixed (port i) = none) ∧
    (∀ v a, fixed v = some a → deg v = 1 ∧ a ≠ 0) ∧
    (∀ c, base c → ∀ j, c (view j) ≠ 2) ∧
    ∀ (x z : Fin r → Bool) (y : Fin h → Bool),
      (∃ c, base c ∧ (∀ i, x i = false → c (port i) = 1) ∧
        (∀ i, c (view (Sum.inl i)) = (if z i then 1 else 0)) ∧
        ∀ j, c (view (Sum.inr j)) = (if y j then 1 else 0)) ↔
      (∀ i, z i = true → x i = true) ∧
        (V.wires (List.ofFn z ++ List.ofFn y)).getD V.output false = true) := by
  exact PEqualNP.Outside.L_pcx_497.main
