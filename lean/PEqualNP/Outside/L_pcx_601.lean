import PEqualNP.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.L_pcx_601
open Finset Classical

abbrev Matching (n : ℕ) := {p : Equiv.Perm (Fin n) // (∀ i, p (p i) = i) ∧ ∀ i, p i ≠ i}
abbrev BP (n : ℕ) := Matching n × Matching n
abbrev mt {n : ℕ} (p : Matching n) (i : Fin n) := p.val i
variable {n : ℕ}

def Stable (p : Matching n) (X : Finset (Fin n)) := ∀ i, i ∈ X ↔ mt p i ∈ X
noncomputable def hit (p : Matching n) (X : Finset (Fin n)) : ℕ :=
  @ite Nat (Stable p X) (Classical.propDecidable _) 1 0
noncomputable def cnt (A : BP n) (X : Finset (Fin n)) := hit A.1 X + hit A.2 X
def Edge (A B : BP n) := ∀ X : Finset (Fin n), X.card = 2 → cnt A X = cnt B X
def Same (A B : BP n) := A = B ∨ A.1 = B.2 ∧ A.2 = B.1
def At (A B : BP n) (i : Fin n) :=
  (mt B.1 i = mt A.1 i ∧ mt B.2 i = mt A.2 i) ∨ (mt B.1 i = mt A.2 i ∧ mt B.2 i = mt A.1 i)
def Str (A B : BP n) (i : Fin n) := mt B.1 i = mt A.1 i
abbrev Reach (A : BP n) := Relation.EqvGen (fun i j => mt A.1 i = j ∨ mt A.2 i = j)

lemma stable_iff (p : Matching n) (X : Finset (Fin n)) : Stable p X ↔ ∀ i ∈ X, mt p i ∈ X := by
  refine ⟨fun h i hi => (h i).mp hi, fun h i => ⟨h i, fun hi => ?_⟩⟩
  simpa only [mt,p.property.1] using h (mt p i) hi

lemma stable_pair (p : Matching n) {i j : Fin n} (hne : i ≠ j) : Stable p {i,j} ↔ mt p i = j := by
  rw [stable_iff]
  constructor
  · intro h
    have H := h i (by simp)
    simpa [p.property.2 i, mt] using H
  · intro h x hx
    have h' : mt p j = i := h ▸ p.property.1 i
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [h,h']

lemma hit_pair (p : Matching n) {i j : Fin n} (h : i ≠ j) :
    hit p {i,j} = if mt p i = j then 1 else 0 := by
  unfold hit
  simp only [stable_pair p h]

lemma edge_iff (A B : BP n) : Edge A B ↔ ∀ i, At A B i := by
  constructor
  · intro h i
    have fre (j : Fin n) : (if mt A.1 i = j then 1 else 0) + (if mt A.2 i = j then 1 else 0) =
        (if mt B.1 i = j then 1 else 0) + (if mt B.2 i = j then 1 else 0) := by
      by_cases e : i = j
      · subst j; simp [A.1.property.2 i, A.2.property.2 i, B.1.property.2 i, B.2.property.2 i, mt]
      · simpa only [cnt, hit_pair _ e] using h {i,j} (by simp [e])
    have f := fre (mt A.1 i)
    have g := fre (mt A.2 i)
    unfold At; grind
  · intro h X hc
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
    specialize h i
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp only [cnt, hit_pair _ hij, h₁, h₂]; omega

lemma edge_l (A : BP n) (i : Fin n) : Reach A i (mt A.1 i) := .rel _ _ (Or.inl rfl)
lemma edge_r (A : BP n) (i : Fin n) : Reach A i (mt A.2 i) := .rel _ _ (Or.inr rfl)
lemma compare_along (p q : Matching n) (i : Fin n) :
    mt p i = mt q i ↔ mt p (mt q i) = mt q (mt q i) := by
  change p.val i = q.val i ↔ p.val (q.val i) = q.val (q.val i)
  rw [q.property.1]
  constructor
  · intro h; rw [← h, p.property.1]
  · intro h; simpa only [p.property.1] using (congrArg p.val h).symm

lemma coherent (A B : BP n) (h : ∀ i, At A B i) {i j : Fin n} (hr : Reach A i j) :
    Str A B i ↔ Str A B j := by
  have both (v : Fin n) : Str A B v ↔ mt B.2 v = mt A.2 v := by
    rcases h v with ⟨l,r⟩ | ⟨l,r⟩ <;> simp [Str,l,r,eq_comm]
  induction hr with
  | rel i j e =>
    rcases e with e | e <;> subst j
    · exact compare_along B.1 A.1 i
    · exact (both i).trans ((compare_along B.2 A.2 i).trans (both _).symm)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

lemma active_reach (A : BP n) {i j : Fin n} (hr : Reach A i j) :
    mt A.1 i ≠ mt A.2 i ↔ mt A.1 j ≠ mt A.2 j := by
  have h := coherent A (A.2,A.1) (fun _ => Or.inr ⟨rfl,rfl⟩) hr
  change mt A.2 i = mt A.1 i ↔ mt A.2 j = mt A.1 j at h
  exact not_congr ((eq_comm).trans (h.trans eq_comm))

noncomputable def comp (A : BP n) (i : Fin n) := univ.filter (fun j => Reach A j i)
lemma comp_mem (A : BP n) (i : Fin n) : i ∈ comp A i := mem_filter.mpr ⟨mem_univ _, .refl _⟩
noncomputable def rep (A : BP n) (i : Fin n) := (comp A i).min' ⟨i, comp_mem A i⟩
lemma rep_reaches (A : BP n) (i : Fin n) : Reach A (rep A i) i :=
  (mem_filter.mp ((comp A i).min'_mem _)).2
lemma rep_le (A : BP n) {u v : Fin n} (h : Reach A u v) : rep A v ≤ u :=
  min'_le (comp A v) u (mem_filter.mpr ⟨mem_univ _, h⟩)
lemma rep_eq (A : BP n) {i j : Fin n} (h : Reach A i j) : rep A i = rep A j := by
  apply le_antisymm
  · exact rep_le A (.trans _ _ _ (rep_reaches A j) (.symm _ _ h))
  · exact rep_le A (.trans _ _ _ (rep_reaches A i) h)
noncomputable def roots (A : BP n) : Finset (Fin n) :=
  @Finset.filter _ (fun v => mt A.1 v ≠ mt A.2 v ∧ ∀ u, Reach A u v → v ≤ u)
    (fun _ => Classical.propDecidable _) univ
lemma root_spec (A : BP n) {v : Fin n} : v ∈ roots A ↔ mt A.1 v ≠ mt A.2 v ∧ ∀ u, Reach A u v → v ≤ u := by
  simp [roots]
lemma rep_root (A : BP n) {i : Fin n} (h : mt A.1 i ≠ mt A.2 i) : rep A i ∈ roots A := by
  apply (root_spec A).2
  exact ⟨(active_reach A (rep_reaches A i)).2 h, fun u hu => rep_le A (.trans _ _ _ hu (rep_reaches A i))⟩
lemma root_fixed (A : BP n) {i : Fin n} (hi : i ∈ roots A) : rep A i = i :=
  le_antisymm (rep_le A (.refl _)) ((root_spec A).mp hi |>.2 _ (rep_reaches A i))

lemma pair_ext {A B : BP n} (l : ∀ i, mt A.1 i = mt B.1 i) (r : ∀ i, mt A.2 i = mt B.2 i) : A = B :=
  Prod.ext (Subtype.ext (Equiv.ext l)) (Subtype.ext (Equiv.ext r))

def arm (A : BP n) (i : Fin n) : Finset (Fin n) := {i,mt A.1 i}
lemma arm_rep (A : BP n) (i : Fin n) {u : Fin n} (hu : u ∈ arm A i) : rep A u = rep A i := by
  rcases mem_insert.mp hu with rfl | h
  · rfl
  · rw [mem_singleton.mp h]; exact (rep_eq A (edge_l A _)).symm
lemma arm_card (A : BP n) (i : Fin n) : (arm A i).card = 2 := by
  simp [arm, Ne.symm (A.1.property.2 i), mt]



lemma tags (A B : BP n) (h : ∀ i, At A B i) (i : Fin n) :
    rep A (mt B.1 i) = rep A i ∧ rep A (mt B.2 i) = rep A i := by
  have l := (rep_eq A (edge_l A i)).symm
  have r := (rep_eq A (edge_r A i)).symm
  rcases h i with ⟨e,f⟩ | ⟨e,f⟩
  · simpa only [e,f] using And.intro l r
  · simpa only [e,f] using And.intro r l

def query (A : BP n) (z v : Fin n) := arm A z ∪ arm A v
lemma query_card (A : BP n) {z v : Fin n} (hne : rep A z ≠ rep A v) : (query A z v).card = 4 := by
  have hd : Disjoint (arm A z) (arm A v) := disjoint_left.mpr fun _ h h' => hne ((arm_rep A z h).symm.trans (arm_rep A v h'))
  simp [query, card_union_of_disjoint hd, arm_card]

lemma stable_query (A : BP n) {p : Matching n} (h : ∀ i, rep A (mt p i) = rep A i)
    {z v : Fin n} (hne : rep A z ≠ rep A v) :
    Stable p (query A z v) ↔ mt p z = mt A.1 z ∧ mt p v = mt A.1 v := by
  change Stable p (arm A z ∪ arm A v) ↔ _
  have split : Stable p (arm A z ∪ arm A v) ↔ Stable p (arm A z) ∧ Stable p (arm A v) := by
    simp only [stable_iff]
    constructor
    · intro hh
      constructor
      · intro x hx
        rcases mem_union.mp (hh x (mem_union_left _ hx)) with ok | no
        · exact ok
        · exact (hne ((arm_rep A z hx).symm.trans ((h x).symm.trans (arm_rep A v no)))).elim
      · intro x hx
        rcases mem_union.mp (hh x (mem_union_right _ hx)) with no | ok
        · exact (hne ((arm_rep A z no).symm.trans ((h x).trans (arm_rep A v hx)))).elim
        · exact ok
    · rintro ⟨l,r⟩ i hi
      rcases mem_union.mp hi with hl | hr
      · exact mem_union_left _ (l i hl)
      · exact mem_union_right _ (r i hr)
  rw [split]; unfold arm; simp only [stable_pair _ (A.1.property.2 _).symm]

lemma read_query (A B : BP n) (h : ∀ i, At A B i) {z v : Fin n}
    (hz : z ∈ roots A) (hv : v ∈ roots A) (hn : z ≠ v) :
    cnt B (query A z v) = 1 ↔ (Str A B z ↔ Str A B v) := by
  have ne : rep A z ≠ rep A v := by rwa [root_fixed A hz, root_fixed A hv]
  have l := stable_query A (fun i => (tags A B h i).1) ne
  have r := stable_query A (fun i => (tags A B h i).2) ne
  have ze := ((root_spec A).mp hz).1
  have ve := ((root_spec A).mp hv).1
  unfold cnt hit Str
  rw [if_congr l rfl rfl, if_congr r rfl rfl]
  rcases h z with ⟨zl,zr⟩ | ⟨zl,zr⟩ <;> rcases h v with ⟨vl,vr⟩ | ⟨vl,vr⟩ <;>
    simp [zl,zr,vl,vr,Ne.symm ze,Ne.symm ve]

lemma upper (A : BP n) :
    ∃ H : Finset (Finset (Fin n)), H.card = (roots A).card-1 ∧ (∀ X ∈ H, X.card = 4) ∧
      ∀ B D, Edge A B → Edge A D → (∀ X ∈ H, cnt B X = cnt D X) → Same B D := by
  classical
  by_cases hn : (roots A).Nonempty
  · obtain ⟨z,hz⟩ := hn
    let S := (roots A).erase z
    let H := S.image (query A z)
    have inj : Set.InjOn (query A z) (S : Set (Fin n)) := by
      intro i hi j hj eq
      have hi' := mem_erase.mp hi
      have hj' := mem_erase.mp hj
      have hmem : i ∈ query A z i := mem_union_right _ (by simp [arm])
      rw [eq] at hmem
      rcases mem_union.mp hmem with l | r
      · exact (hi'.1 ((root_fixed A hi'.2).symm.trans ((arm_rep A z l).trans (root_fixed A hz)))).elim
      · exact (root_fixed A hi'.2).symm.trans ((arm_rep A j r).trans (root_fixed A hj'.2))
    refine ⟨H, (card_image_of_injOn inj).trans (card_erase_of_mem hz), ?_, ?_⟩
    · intro X hX; obtain ⟨v,hv,rfl⟩ := mem_image.mp hX; have hh := mem_erase.mp hv
      apply query_card; rw [root_fixed A hz,root_fixed A hh.2]; exact Ne.symm hh.1
    · intro B D he hf eq
      have b := (edge_iff A B).1 he; have d := (edge_iff A D).1 hf
      have align (i : Fin n) (hi : mt A.1 i ≠ mt A.2 i) :
          (Str A B z ↔ Str A B i) ↔ (Str A D z ↔ Str A D i) := by
        let v := rep A i
        have hv : v ∈ roots A := rep_root A hi
        have cb := coherent A B b (rep_reaches A i)
        have cd := coherent A D d (rep_reaches A i)
        rw [←cb, ←cd]
        by_cases zv : v=z
        · change (Str A B z ↔ Str A B v) ↔ (Str A D z ↔ Str A D v); simp [zv]
        · have e := eq (query A z v) (mem_image_of_mem _ (mem_erase.mpr ⟨zv,hv⟩))
          rw [←read_query A B b hz hv (Ne.symm zv), ←read_query A D d hz hv (Ne.symm zv), e]
      by_cases sh : Str A B z ↔ Str A D z
      · left; apply pair_ext <;> intro i
        all_goals
          have cb := b i; have cd := d i; have co := align i
          unfold Str at co sh; unfold At at cb cd; grind
      · right
        suffices sw : B = (D.2,D.1) from ⟨congrArg Prod.fst sw, congrArg Prod.snd sw⟩
        apply pair_ext <;> intro i
        all_goals
          have cb := b i; have cd := d i; have co := align i
          unfold Str at co sh; unfold At at cb cd; grind
  · have eq0 := not_nonempty_iff_eq_empty.mp hn
    refine ⟨∅, by simp [eq0], by simp, ?_⟩
    intro B D hb hd _; left
    apply pair_ext <;> intro i
    all_goals
      have eq : mt A.1 i = mt A.2 i := by by_contra e; exact hn ⟨_, rep_root A e⟩
      have cb := (edge_iff A B).1 hb i; have cd := (edge_iff A D).1 hd i
      unfold At at cb cd; grind


noncomputable def splice (p q : Matching n) (tag : Fin n → Bool)
    (hp : ∀ i, tag (mt p i) = tag i) (hq : ∀ i, tag (mt q i) = tag i) : Matching n := by
  let f := fun i => if tag i then mt q i else mt p i
  have inv (i : Fin n) : f (f i) = i := by
    cases e : tag i <;> simp only [f,e,hp,hq,Bool.false_eq_true,ite_false,ite_true]
    · exact p.property.1 _
    · exact q.property.1 _
  refine ⟨⟨f,f,inv,inv⟩, inv, fun i => ?_⟩
  change (if tag i then mt q i else mt p i) ≠ i
  split
  · exact q.property.2 i
  · exact p.property.2 i

noncomputable def mixed (A : BP n) (U : Finset (Fin n)) : BP n :=
  let t := fun i => decide (rep A i ∈ U)
  let l : ∀ i, t (mt A.1 i) = t i := fun i => by simp only [t,←rep_eq A (edge_l A i)]
  let r : ∀ i, t (mt A.2 i) = t i := fun i => by simp only [t,←rep_eq A (edge_r A i)]
  (splice A.1 A.2 t l r, splice A.2 A.1 t r l)

lemma mixed_l (A : BP n) (U : Finset (Fin n)) (i : Fin n) : mt (mixed A U).1 i =
    if rep A i ∈ U then mt A.2 i else mt A.1 i := by
  change (if decide (rep A i ∈ U) = true then _ else _) = _; simp
lemma mixed_r (A : BP n) (U : Finset (Fin n)) (i : Fin n) : mt (mixed A U).2 i =
    if rep A i ∈ U then mt A.1 i else mt A.2 i := by
  change (if decide (rep A i ∈ U) = true then _ else _) = _; simp
lemma mixed_at (A : BP n) (U : Finset (Fin n)) (i : Fin n) : At A (mixed A U) i := by
  unfold At; rw [mixed_l,mixed_r]; split <;> simp

lemma fixed_mix_inj (A : BP n) {z : Fin n} (hz : z ∈ roots A)
    {U T : Finset (Fin n)} (hU : U ⊆ (roots A).erase z) (hT : T ⊆ (roots A).erase z)
    (h : Same (mixed A U) (mixed A T)) : U = T := by
  classical
  rcases h with eq | ⟨eq,_⟩
  · ext i
    by_cases hr : i ∈ roots A
    · have h := congrArg (fun P : BP n => mt P.1 i) eq
      change mt (mixed A U).1 i = mt (mixed A T).1 i at h
      rw [mixed_l, mixed_l, root_fixed A hr] at h
      have ne := ((root_spec A).mp hr).1
      split_ifs at h <;> tauto
    · have u : i ∉ U := fun hi => hr (mem_erase.mp (hU hi)).2
      have t : i ∉ T := fun hi => hr (mem_erase.mp (hT hi)).2
      simp [u,t]
  · have u : z ∉ U := fun h => (mem_erase.mp (hU h)).1 rfl
    have t : z ∉ T := fun h => (mem_erase.mp (hT h)).1 rfl
    have bad := congrArg (fun p : Matching n => mt p z) eq
    change mt (mixed A U).1 z = mt (mixed A T).2 z at bad
    rw [mixed_l, mixed_r, root_fixed A hz, ite_eq_right u, ite_eq_right t] at bad
    exact (((root_spec A).mp hz).1 bad).elim

lemma two_iff (A : BP n) (X : Finset (Fin n)) : cnt A X = 2 ↔ Stable A.1 X ∧ Stable A.2 X := by
  unfold cnt hit; split_ifs <;> simp_all

lemma two_fixed {A B : BP n} (h : ∀ i, At A B i) (X : Finset (Fin n)) : cnt A X = 2 ↔ cnt B X = 2 := by
  rw [two_iff,two_iff]; simp only [Stable]
  constructor <;> rintro ⟨p,q⟩ <;> constructor <;> intro i
  all_goals
    have t := h i; obtain ⟨l,r⟩ | ⟨l,r⟩ := t <;> first | simpa only [l,r] using p i | simpa only [l,r] using q i

lemma count_cap (A : BP n) (X : Finset (Fin n)) : cnt A X ≤ 2 := by
  unfold cnt hit; split_ifs <;> decide

lemma reply_eq (A : BP n) (U T X : Finset (Fin n))
    (h : decide (cnt (mixed A U) X = 1) = decide (cnt (mixed A T) X = 1)) :
    cnt (mixed A U) X = cnt (mixed A T) X := by
  have e := (two_fixed (mixed_at A U) X).symm.trans (two_fixed (mixed_at A T) X)
  have b : cnt (mixed A U) X = 1 ↔ cnt (mixed A T) X = 1 := by simpa using h
  have u := count_cap (mixed A U) X; have t := count_cap (mixed A T) X; omega

noncomputable def transcript (B : BP n) (ask : List Nat → Finset (Fin n)) : Nat → List Nat
  | 0 => []
  | k+1 => let s := transcript B ask k; s ++ [cnt B (ask s)]

lemma length_transcript (B : BP n) (ask) (d : Nat) : (transcript B ask d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [transcript,ih]

lemma prefix_transcript (B : BP n) (ask) (d i : Nat) (hi : i ≤ d) :
    (transcript B ask d).take i = transcript B ask i := by
  induction d with
  | zero =>
    obtain rfl : i=0 := by omega
    rfl
  | succ d ih =>
    by_cases e : i=d+1
    · subst i; exact List.take_of_length_le (by rw [length_transcript])
    · rw [transcript, List.take_append_of_le_length (by rw [length_transcript]; omega), ih (by omega)]

lemma get_transcript (B : BP n) (ask) (d i : Nat) (hi : i < d) :
    (transcript B ask d)[i]? = some (cnt B (ask (transcript B ask i))) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : i=d
    · subst i
      simp [transcript,length_transcript]
    · rw [transcript,List.getElem?_append_left (by rw [length_transcript]; omega),ih (by omega)]

def Cons (B : BP n) (ask : List Nat → Finset (Fin n)) (d : ℕ) (s : List Nat) :=
  s.length=d ∧ ∀ i, i<d → s[i]? = some (cnt B (ask (s.take i)))
lemma transcript_ok (B : BP n) (ask) (d : Nat) : Cons B ask d (transcript B ask d) :=
  ⟨length_transcript B ask d, fun i hi => by rw [prefix_transcript _ _ _ _ hi.le, get_transcript _ _ _ _ hi]⟩

lemma lower (A : BP n) (d : Nat) (ask : List Nat → Finset (Fin n))
    (unique : ∀ B D s, Edge A B → Edge A D → Cons B ask d s → Cons D ask d s → Same B D) :
    (roots A).card-1 ≤ d := by
  classical
  by_cases hn : (roots A).Nonempty
  · obtain ⟨z,hz⟩ := hn
    let S := (roots A).erase z
    let P := S.powerset
    let enc : ↥P → Fin d → Bool := fun U i =>
      decide (cnt (mixed A U.val) (ask (transcript (mixed A U.val) ask i.val)) = 1)
    have inj : Function.Injective enc := by
      intro U T eq
      have eqs (k : ℕ) (hk : k ≤ d) : transcript (mixed A U.val) ask k = transcript (mixed A T.val) ask k := by
        induction k with
        | zero => rfl
        | succ k ih =>
          have pre := ih (by omega)
          have b := congrFun eq (⟨k,by omega⟩ : Fin d)
          change decide (cnt (mixed A U.val) (ask (transcript (mixed A U.val) ask k)) = 1) =
            decide (cnt (mixed A T.val) (ask (transcript (mixed A T.val) ask k)) = 1) at b
          rw [pre] at b
          simp only [transcript,pre,reply_eq A U.val T.val _ b]
      have hc := unique (mixed A U.val) (mixed A T.val) (transcript (mixed A U.val) ask d)
        ((edge_iff _ _).2 (mixed_at A _)) ((edge_iff _ _).2 (mixed_at A _)) (transcript_ok _ _ d)
        (by rw [eqs d (le_refl d)]; exact transcript_ok _ _ d)
      exact Subtype.ext (fixed_mix_inj A hz (mem_powerset.mp U.2) (mem_powerset.mp T.2) hc)
    have bound := Fintype.card_le_of_injective enc inj
    have hh : 2^S.card ≤ 2^d := by
      simpa only [Fintype.card_coe, P, card_powerset, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using bound
    have sc : S.card = (roots A).card-1 := card_erase_of_mem hz
    rw [←sc]; exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  · simp [not_nonempty_iff_eq_empty.mp hn]

end PEqualNP.Outside.L_pcx_601

theorem PEqualNP.Outside.L_pcx_601 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q : Nat,
  let V := Fin (2*q)
  let M := {p : Equiv.Perm V // (∀ i, p (p i) = i) ∧ ∀ i, p i ≠ i}
  let hit := fun (p : M) (X : Finset V) =>
    if ∀ i : V, i ∈ X ↔ p.val i ∈ X then (1 : Nat) else 0
  let count := fun (A : M × M) (X : Finset V) => hit A.1 X + hit A.2 X
  let same := fun (A B : M × M) => A = B ∨ (A.1 = B.2 ∧ A.2 = B.1)
  let edgeEq := fun (A B : M × M) =>
    ∀ X : Finset V, X.card = 2 → count A X = count B X
  ∀ A₀ : M × M,
    let reach := Relation.EqvGen (fun i j : V => A₀.1.val i = j ∨ A₀.2.val i = j)
    let c := (Finset.univ.filter (fun v : V =>
      A₀.1.val v ≠ A₀.2.val v ∧ ∀ u : V, reach u v → v ≤ u)).card
    (∃ H : Finset (Finset V), H.card = c-1 ∧ (∀ X ∈ H, X.card = 4) ∧
      ∀ A B : M × M, edgeEq A₀ A → edgeEq A₀ B →
        (∀ X ∈ H, count A X = count B X) → same A B) ∧
    ∀ (d : Nat) (ask : List Nat → Finset V),
      let consistent := fun (A : M × M) (s : List Nat) =>
        s.length = d ∧ ∀ i : Nat, i < d → s[i]? = some (count A (ask (s.take i)))
      (∀ (A B : M × M) (s : List Nat), edgeEq A₀ A → edgeEq A₀ B →
        consistent A s → consistent B s → same A B) → c-1 ≤ d) := by
  intro q V M hit count same edgeEq A reach c
  exact ⟨PEqualNP.Outside.L_pcx_601.upper A, PEqualNP.Outside.L_pcx_601.lower A⟩
