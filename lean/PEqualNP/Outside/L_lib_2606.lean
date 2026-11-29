import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ByContra

namespace PEqualNP.Outside.L_lib_2606_aux

open scoped BigOperators

section
variable {R J P : Type*} [Fintype R] [Fintype J] [Fintype P]
variable [DecidableEq R] [DecidableEq J] [DecidableEq P]

def valid (F : J → Finset R) (S : Finset R) : Prop :=
  ∀ c, (S ∩ F c).card = 1

noncomputable def words (F : J → Finset R) (w : Finset R → P → Bool) :
    Finset (P → Bool) := by
  classical
  exact (Finset.univ.powerset.filter (valid F)).image w

lemma mem_words {F : J → Finset R} {w : Finset R → P → Bool} {x : P → Bool} :
    x ∈ words F w ↔ ∃ S, valid F S ∧ w S = x := by
  classical
  simp [words, Finset.mem_filter]

def tracks (F : J → Finset R) (w : Finset R → P → Bool)
    (p : P) (r : R) (b : Bool) : Prop :=
  ∀ S, valid F S → (r ∈ S ↔ w S p = b)

def tracked (F : J → Finset R) (w : Finset R → P → Bool) (p : P) (r : R) : Prop :=
  ∃ b, tracks F w p r b

def anyTracked (F : J → Finset R) (w : Finset R → P → Bool) (r : R) : Prop :=
  ∃ p, tracked F w p r

def supp (H : Finset (P → Bool)) (p : P) (b : Bool) : Finset (P → Bool) :=
  H.filter fun x => x p = b

lemma mem_supp {H : Finset (P → Bool)} {p : P} {b : Bool} {x : P → Bool} :
    x ∈ supp H p b ↔ x ∈ H ∧ x p = b := by
  simp only [supp, Finset.mem_filter]

lemma le_filter_card_of_decidablePred {X : Type*} (A : Finset X) (p : X → Prop)
    {d e : DecidablePred p} {k : ℕ} (h : k ≤ (@Finset.filter X p d A).card) :
    k ≤ (@Finset.filter X p e A).card := by
  have he : @Finset.filter X p d A = @Finset.filter X p e A := by
    ext x
    simp only [Finset.mem_filter]
  exact he ▸ h

lemma supp_subset (H : Finset (P → Bool)) (p : P) (b : Bool) : supp H p b ⊆ H :=
  Finset.filter_subset _ _

lemma supp_compl (H : Finset (P → Bool)) (p : P) :
    supp H p false = H \ supp H p true := by
  classical
  ext x
  cases h : x p <;> simp [supp,h]

lemma supp_card {H : Finset (P → Bool)} {a : ℕ}
    (ha : ∀ p, (supp H p true).card = a) (p : P) (b : Bool) :
    (supp H p b).card = if b then a else H.card-a := by
  cases b
  · rw [supp_compl, Finset.card_sdiff_of_subset (supp_subset _ _ _), ha]; rfl
  · exact ha p

lemma supp_nonempty {H : Finset (P → Bool)} {a : ℕ}
    (hpos : 0 < a) (hsmall : 3*a < H.card) (ha : ∀ p, (supp H p true).card = a)
    (p : P) (b : Bool) : (supp H p b).Nonempty := by
  rw [← Finset.card_pos, supp_card ha]
  cases b <;> simp <;> omega

lemma row_not_constant {F : J → Finset R} {w : Finset R → P → Bool} {a : ℕ}
    (hpos : 0 < a) (hsmall : 3*a < (words F w).card)
    (ha : ∀ p, (supp (words F w) p true).card = a)
    {p : P} {r : R} {b : Bool} (ht : tracks F w p r b) (on : Bool) :
    ∃ S, valid F S ∧ decide (r ∈ S) = on := by
  classical
  obtain ⟨x,hx⟩ := supp_nonempty hpos hsmall ha p (if on then b else !b)
  have hx' := Finset.mem_filter.mp hx
  obtain ⟨S,hv,hS⟩ := mem_words.mp hx'.1
  refine ⟨S,hv,?_⟩
  have hbit := congrFun hS p
  cases on <;> cases b <;> simp_all [tracks, ht S hv]

lemma tracked_unique {F : J → Finset R} {w : Finset R → P → Bool} {a : ℕ}
    (hsmall : 3*a < (words F w).card)
    (ha : ∀ p, (supp (words F w) p true).card = a)
    (hdist : ∀ p q, p ≠ q → ∃ x ∈ words F w, x p ≠ x q)
    {p q : P} {r : R} (hp : tracked F w p r) (hq : tracked F w q r) : p=q := by
  classical
  obtain ⟨b,hb⟩ := hp
  obtain ⟨c,hc⟩ := hq
  by_contra hn
  have hr (x : P → Bool) (hx : x ∈ words F w) : (x p=b ↔ x q=c) := by
    obtain ⟨S,hS,he⟩ := mem_words.mp hx
    rw [← he]
    exact (hb S hS).symm.trans (hc S hS)
  by_cases h : b=c
  · subst c
    obtain ⟨x,hx,hne⟩ := hdist p q hn
    have hh := hr x hx
    cases b <;> cases hp' : x p <;> cases hq' : x q <;> simp_all
  · have heq : supp (words F w) p true = supp (words F w) q false := by
      ext x
      simp only [supp, Finset.mem_filter]
      constructor
      · rintro ⟨hx,hp'⟩
        refine ⟨hx,?_⟩
        have hh := hr x hx
        cases b <;> cases c <;> cases hq' : x q <;> simp_all
      · rintro ⟨hx,hq'⟩
        refine ⟨hx,?_⟩
        have hh := hr x hx
        cases b <;> cases c <;> cases hp' : x p <;> simp_all
    have hc' := congrArg Finset.card heq
    rw [ha, supp_card ha] at hc'
    simp at hc'
    omega

lemma inter_pair_left {S : Finset R} {r s : R} (hrs : r≠s)
    (h : (S ∩ ({r,s} : Finset R)).card = 1) : (r∈S ↔ s∉S) := by
  classical
  by_cases hr : r∈S <;> by_cases hs : s∈S
  · have he : S ∩ ({r,s} : Finset R) = {r,s} := by ext x; simp_all [Finset.mem_insert]
    rw [he] at h
    simp [hrs] at h
  · simp [hr,hs]
  · simp [hr,hs]
  · have he : S ∩ ({r,s} : Finset R) = ∅ := by ext x; simp_all [Finset.mem_insert]
    simp [he] at h

lemma pair_complement {F : J → Finset R} {w : Finset R → P → Bool}
    {c : J} {r s : R} (hrs : r≠s) (hc : F c={r,s}) {p : P} {b : Bool}
    (h : tracks F w p r b) : tracks F w p s (!b) := by
  classical
  intro S hS
  have hcard := hS c
  rw [hc] at hcard
  have hpair := inter_pair_left hrs hcard
  have htr := h S hS
  cases b <;> cases hw : w S p <;> simp_all

lemma not_two_selected {F : J → Finset R} {S : Finset R} (hS : valid F S)
    {c : J} {r s : R} (hneq : r≠s) (hr : r∈F c) (hs : s∈F c) :
    ¬ (r∈S ∧ s∈S) := by
  classical
  rintro ⟨hrS,hsS⟩
  have hsub : ({r,s} : Finset R) ⊆ S ∩ F c := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_inter.mpr ⟨hrS,hr⟩
    · exact Finset.mem_inter.mpr ⟨hsS,hs⟩
  have h := Finset.card_mono hsub
  simp [hneq,hS c] at h

lemma support_disjoint {F : J → Finset R} {w : Finset R → P → Bool}
    {c : J} {r s : R} {p q : P} {b d : Bool}
    (hneq : r≠s) (hr : r∈F c) (hs : s∈F c)
    (hp : tracks F w p r b) (hq : tracks F w q s d) :
    Disjoint (supp (words F w) p b) (supp (words F w) q d) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro x hxp hxq
  have hx := Finset.mem_filter.mp hxp
  have hy := Finset.mem_filter.mp hxq
  obtain ⟨S,hS,he⟩ := mem_words.mp hx.1
  exact not_two_selected hS hneq hr hs
    ⟨(hp S hS).mpr (he.symm ▸ hx.2), (hq S hS).mpr (he.symm ▸ hy.2)⟩

lemma mixed_support_implies_equal {H : Finset (P → Bool)} {a : ℕ}
    (ha : ∀ p, (supp H p true).card = a) {p q : P}
    (h : Disjoint (supp H p false) (supp H q true)) :
    ∀ x ∈ H, x p = x q := by
  classical
  have sub : supp H q true ⊆ supp H p true := by
    intro x hq
    have hx := (Finset.mem_filter.mp hq).1
    have notFalse : x p ≠ false := fun hf =>
      Finset.disjoint_left.mp h (Finset.mem_filter.mpr ⟨hx,hf⟩) hq
    exact Finset.mem_filter.mpr ⟨hx, by cases hp : x p <;> simp_all⟩
  have he : supp H q true = supp H p true := Finset.eq_of_subset_of_card_le sub (by rw [ha,ha])
  intro x hx
  have hiff : x ∈ supp H q true ↔ x ∈ supp H p true := by rw [he]
  simp only [supp, Finset.mem_filter, hx, true_and] at hiff
  cases hp : x p <;> cases hq : x q <;> simp_all

lemma pair_orientation {F : J → Finset R} {w : Finset R → P → Bool}
    {a : ℕ} (hsmall : 3*a < (words F w).card)
    (ha : ∀ p, (supp (words F w) p true).card = a)
    (hdist : ∀ p q, p ≠ q → ∃ x ∈ words F w, x p ≠ x q)
    {c : J} {r s : R} {p q : P} {b d : Bool}
    (hneq : r≠s) (hr : r∈F c) (hs : s∈F c) (hpq : p≠q)
    (hp : tracks F w p r b) (hq : tracks F w q s d) : b=true ∧ d=true := by
  classical
  have disj := support_disjoint hneq hr hs hp hq
  obtain ⟨x,hx,hxne⟩ := hdist p q hpq
  cases b <;> cases d
  · have hsub : supp (words F w) p false ∪ supp (words F w) q false ⊆ words F w :=
      Finset.union_subset (supp_subset _ _ _) (supp_subset _ _ _)
    have hc := Finset.card_mono hsub
    rw [Finset.card_union_of_disjoint disj, supp_card ha, supp_card ha] at hc
    simp at hc
    omega
  · exact False.elim (hxne (mixed_support_implies_equal ha disj x hx))
  · exact False.elim (hxne (mixed_support_implies_equal ha disj.symm x hx).symm)
  · trivial

lemma cubic_capacity {F : J → Finset R} {w : Finset R → P → Bool} {a : ℕ}
    (hpos : 0<a) (hsmall : 3*a < (words F w).card)
    (ha : ∀ p, (supp (words F w) p true).card = a)
    {c : J} (hc : (F c).card=3) :
    letI : DecidablePred (anyTracked F w) := Classical.decPred _
    ((F c).filter (anyTracked F w)).card ≤ 2 := by
  classical
  letI : DecidablePred (anyTracked F w) := Classical.decPred _
  let G := (F c).filter (anyTracked F w)
  change G.card ≤ 2
  have sub : G ⊆ F c := Finset.filter_subset _ _
  have hle := Finset.card_mono sub
  by_contra! hgt
  have he : G=F c := Finset.eq_of_subset_of_card_le sub (by omega)
  obtain ⟨r,s,t,hrs,hrt,hst,hF⟩ := Finset.card_eq_three.mp hc
  have hrr : r∈F c := by simp [hF]
  have hss : s∈F c := by simp [hF]
  have htt : t∈F c := by simp [hF]
  have lift (x : R) (hx : x∈F c) : anyTracked F w x :=
    (Finset.mem_filter.mp (he.symm ▸ hx)).2
  obtain ⟨p,b,hp⟩ := lift r hrr
  obtain ⟨q,d,hq⟩ := lift s hss
  obtain ⟨v,e,hv⟩ := lift t htt
  let A := supp (words F w) p b
  let B := supp (words F w) q d
  let C := supp (words F w) v e
  have hdAB : Disjoint A B := support_disjoint hrs hrr hss hp hq
  have hdAC : Disjoint A C := support_disjoint hrt hrr htt hp hv
  have hdBC : Disjoint B C := support_disjoint hst hss htt hq hv
  have hdABC : Disjoint (A ∪ B) C := by
    refine Finset.disjoint_left.mpr fun x hx hc' => ?_
    rcases Finset.mem_union.mp hx with hx|hx
    · exact Finset.disjoint_left.mp hdAC hx hc'
    · exact Finset.disjoint_left.mp hdBC hx hc'
  have hcov : A ∪ B ∪ C = words F w := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset (Finset.union_subset (supp_subset _ _ _) (supp_subset _ _ _))
        (supp_subset _ _ _)
    · intro x hx
      obtain ⟨S,hS,hEq⟩ := mem_words.mp hx
      have hn : (S ∩ F c).Nonempty := Finset.card_pos.mp (by rw [hS c]; decide)
      obtain ⟨y,hy⟩ := hn
      obtain ⟨hyS,hyF⟩ := Finset.mem_inter.mp hy
      rw [hF] at hyF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyF
      rcases hyF with rfl | rfl | rfl
      · have hxP : x p=b := by rw [← hEq]; exact (hp S hS).mp hyS
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx,hxP⟩))))
      · have hxQ : x q=d := by rw [← hEq]; exact (hq S hS).mp hyS
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,hxQ⟩))))
      · have hxV : x v=e := by rw [← hEq]; exact (hv S hS).mp hyS
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,hxV⟩))
  have hCount := congrArg Finset.card hcov
  rw [Finset.card_union_of_disjoint hdABC, Finset.card_union_of_disjoint hdAB] at hCount
  change (supp (words F w) p b).card + (supp (words F w) q d).card +
      (supp (words F w) v e).card = (words F w).card at hCount
  rw [supp_card ha, supp_card ha, supp_card ha] at hCount
  cases b <;> cases d <;> cases e <;> simp at hCount <;> omega

noncomputable def toggled (F : J → Finset R) (w : Finset R → P → Bool)
    (U : Finset P) : Finset R := by
  classical
  exact Finset.univ.filter fun r => ∃ p∈U, tracked F w p r

lemma mem_toggled {F : J → Finset R} {w : Finset R → P → Bool} {U : Finset P} {r : R} :
    r ∈ toggled F w U ↔ ∃ p∈U, tracked F w p r := by
  classical
  simp [toggled]

def flip (S T : Finset R) : Finset R := (S \ T) ∪ (T \ S)

lemma mem_flip {r : R} {S T : Finset R} :
    r∈flip S T ↔ (r∈S ∧ r∉T) ∨ (r∈T ∧ r∉S) := by
  simp [flip]

lemma stable_inter {S T C : Finset R} (h : ∀ r∈C, r∉T) : flip S T ∩ C = S ∩ C := by
  classical
  ext r
  by_cases hr : r∈C
  · simp [Finset.mem_inter,hr,mem_flip,h r hr]
  · simp [Finset.mem_inter,hr]

lemma swap_inter {S T C : Finset R} {r s : R} (hr : r∈C) (hs : s∈C)
    (hne : r≠s) (hS : S∩C = {r}) (hrT : r∈T) (hsT : s∈T)
    (hrest : ∀ x∈C, x≠r → x≠s → x∉T) :
    flip S T ∩ C = {s} := by
  classical
  have hR : r∈S := (Finset.mem_inter.mp (hS.symm ▸ Finset.mem_singleton_self r)).1
  have hF (x : R) (hx : x∈C) (hxr : x≠r) : x∉S := by
    intro h
    have hm : x∈S∩C := Finset.mem_inter.mpr ⟨h,hx⟩
    rw [hS] at hm
    exact hxr (Finset.mem_singleton.mp hm)
  ext x
  by_cases hxC : x∈C
  · by_cases hxR : x=r
    · subst x; simp [mem_flip,hr,hrT,hR,hne]
    · by_cases hxS : x=s
      · subst x; simp [mem_flip,hs,hsT,hF _ hs hxR]
      · simp [mem_flip,hxC,hxS,hF _ hxC hxR,hrest _ hxC hxR hxS]
  · have hxs : x≠s := fun h => hxC (h ▸ hs)
    simp [hxC,hxs]

lemma valid_flip_of_cubic {F : J → Finset R} {w : Finset R → P → Bool}
    {a : ℕ} (hpos : 0<a) (hsmall : 3*a < (words F w).card)
    (ha : ∀ p, (supp (words F w) p true).card=a)
    (hcap : ∀ c, (F c).card≤3) {S : Finset R} (hS : valid F S) (U : Finset P)
    (hC : ∀ c, (F c).card=3 → (flip S (toggled F w U) ∩ F c).card=1) :
    valid F (flip S (toggled F w U)) := by
  classical
  let T := toggled F w U
  intro c
  have hs₁ := hS c
  have hnonzero : 1 ≤ (F c).card := by
    have hc := Finset.card_mono (Finset.inter_subset_right : S ∩ F c ⊆ F c)
    omega
  rcases (show (F c).card=1 ∨ (F c).card=2 ∨ (F c).card=3 by
    have hi := hcap c
    omega) with h₁ | h₂ | h₃
  · obtain ⟨r,hr⟩ := Finset.card_eq_one.mp h₁
    have hrt : r∉T := by
      intro h
      obtain ⟨p,_,b,hb⟩ := mem_toggled.mp h
      obtain ⟨S',hv,hoff⟩ := row_not_constant hpos hsmall ha hb false
      have hno := of_decide_eq_false hoff
      have H := hv c
      rw [hr] at H
      have hE : S' ∩ ({r} : Finset R) = ∅ := by ext x; simp [hno] 
      simp [hE] at H
    have hn : ∀ x∈F c, x∉T := by
      intro x hx
      rw [hr,Finset.mem_singleton] at hx
      simpa only [hx] using hrt
    rw [stable_inter hn]
    exact hs₁
  · obtain ⟨r,s,hrs,hpair⟩ := Finset.card_eq_two.mp h₂
    have hrt : r∈T ↔ s∈T := by
      constructor
      · intro h
        obtain ⟨p,hp,b,hb⟩ := mem_toggled.mp h
        exact mem_toggled.mpr ⟨p,hp,!b,pair_complement hrs hpair hb⟩
      · intro h
        obtain ⟨p,hp,b,hb⟩ := mem_toggled.mp h
        have hpair' : F c = {s,r} := by rw [hpair,Finset.pair_comm]
        exact mem_toggled.mpr ⟨p,hp,!b,pair_complement hrs.symm hpair' hb⟩
    have hcard : (S ∩ ({r,s} : Finset R)).card=1 := by simpa only [hpair] using hs₁
    have hcomp : r∈S ↔ s∉S := inter_pair_left hrs hcard
    have hxor : r∈flip S T ↔ s∉flip S T := by
      by_cases br : r∈T <;> by_cases bs : s∈T <;> simp_all [mem_flip]
    rw [hpair]
    by_cases br : r∈flip S T
    · have bs : s∉flip S T := hxor.mp br
      have he : flip S T ∩ ({r,s} : Finset R) = {r} := by
        ext x
        by_cases hx : x=r <;> by_cases hx' : x=s <;> simp_all
      change (flip S T ∩ ({r,s} : Finset R)).card = 1
      exact he.symm ▸ Finset.card_singleton r
    · have bs : s∈flip S T := by
        by_contra hn
        exact br (hxor.mpr hn)
      have he : flip S T ∩ ({r,s} : Finset R) = {s} := by
        ext x
        by_cases hx : x=r <;> by_cases hx' : x=s <;> simp_all
      change (flip S T ∩ ({r,s} : Finset R)).card = 1
      exact he.symm ▸ Finset.card_singleton s
  · exact hC c h₃

lemma toggle_word {F : J → Finset R} {w : Finset R → P → Bool}
    (uniq : ∀ {p q : P} {r : R}, tracked F w p r → tracked F w q r → p=q)
    (report : ∀ p, ∃ r, tracked F w p r)
    {S : Finset R} (hS : valid F S) {U : Finset P}
    (hSv : valid F (flip S (toggled F w U))) (p : P) :
    w (flip S (toggled F w U)) p = if p∈U then !(w S p) else w S p := by
  classical
  obtain ⟨r,b,hb⟩ := report p
  have ht : r∈toggled F w U ↔ p∈U := by
    constructor
    · intro h
      obtain ⟨q,hq,hqr⟩ := mem_toggled.mp h
      simpa only [uniq (⟨b,hb⟩) hqr] using hq
    · intro h
      exact mem_toggled.mpr ⟨p,h,b,hb⟩
  have h₁ := hb S hS
  have h₂ := hb (flip S (toggled F w U)) hSv
  cases b <;> cases hb₁ : w S p <;> cases hb₂ : w (flip S (toggled F w U)) p <;>
    by_cases hp : p∈U <;> simp_all [mem_flip]

lemma no_small_valid_toggle {F : J → Finset R} {w : Finset R → P → Bool}
    (uniq : ∀ {p q : P} {r : R}, tracked F w p r → tracked F w q r → p=q)
    (report : ∀ p, ∃ r, tracked F w p r)
    (distance : ∀ x∈words F w, ∀ y∈words F w, x≠y →
      3 ≤ (Finset.univ.filter fun p => x p ≠ y p).card)
    {U : Finset P} (hU : U.Nonempty) (hcard : U.card<3) {S : Finset R}
    (hS : valid F S) (hSv : valid F (flip S (toggled F w U))) : False := by
  classical
  let S' := flip S (toggled F w U)
  have he : (Finset.univ.filter fun p => w S p ≠ w S' p) = U := by
    ext p
    by_cases hp : p∈U
    · rw [Finset.mem_filter, toggle_word uniq report hS hSv p, if_pos hp]
      cases h : w S p <;> simp [hp,h]
    · rw [Finset.mem_filter, toggle_word uniq report hS hSv p, if_neg hp]
      simp [hp]
  have hneq : w S ≠ w S' := by
    obtain ⟨p,hp⟩ := hU
    have h := Finset.mem_filter.mp (he.symm ▸ hp)
    exact fun eq => h.2 (congrFun eq p)
  have h := distance (w S) (mem_words.mpr ⟨S,hS,rfl⟩)
    (w S') (mem_words.mpr ⟨S',hSv,rfl⟩) hneq
  rw [he] at h
  omega

noncomputable def cubics (F : J → Finset R) : Finset J := by
  classical
  exact Finset.univ.filter fun c => (F c).card=3

noncomputable def incidences (F : J → Finset R) (w : Finset R → P → Bool) :
    Finset (J × R) := by
  classical
  exact (cubics F ×ˢ Finset.univ).filter fun e => e.2∈F e.1 ∧ anyTracked F w e.2

lemma mem_incidences {F : J → Finset R} {w : Finset R → P → Bool} {c : J} {r : R} :
    (c,r) ∈ incidences F w ↔ (F c).card=3 ∧ r∈F c ∧ anyTracked F w r := by
  classical
  simp [incidences,cubics,Finset.mem_filter, Finset.mem_product, and_assoc]

lemma distinct_two_exhaust {F : J → Finset R} {w : Finset R → P → Bool} {a : ℕ}
    (hpos : 0<a) (hsmall : 3*a < (words F w).card)
    (ha : ∀ p, (supp (words F w) p true).card=a)
    {c : J} {r s : R} (hre : r≠s)
    (hr : (c,r)∈incidences F w) (hs : (c,s)∈incidences F w) :
    ∀ t, (c,t)∈incidences F w → t=r ∨ t=s := by
  classical
  intro t ht
  by_contra! he
  have hsub : ({r,s,t} : Finset R) ⊆ (F c).filter (anyTracked F w) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr (mem_incidences.mp hr).2
    · exact Finset.mem_filter.mpr (mem_incidences.mp hs).2
    · exact Finset.mem_filter.mpr (mem_incidences.mp ht).2
  have hcard := Finset.card_mono hsub
  have up := cubic_capacity hpos hsmall ha (mem_incidences.mp hr).1
  simp [hre,ne_comm.mp he.1,ne_comm.mp he.2] at hcard
  omega

lemma selected_singleton {F : J → Finset R} {S : Finset R} (hS : valid F S)
    {c : J} {r : R} (hr : r∈F c) (hrS : r∈S) :
    S∩F c = {r} := by
  classical
  have sub : ({r} : Finset R) ⊆ S∩F c :=
    Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hrS,hr⟩)
  exact (Finset.eq_of_subset_of_card_le sub (by simp [hS c])).symm

lemma choose_valid_true {F : J → Finset R} {w : Finset R → P → Bool} {a : ℕ}
    (hpos : 0<a) (ha : ∀ p, (supp (words F w) p true).card=a)
    (p : P) : ∃ S, valid F S ∧ w S p=true := by
  classical
  have hn : (supp (words F w) p true).Nonempty := Finset.card_pos.mp (by rwa [ha])
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hxW,hxT⟩ := Finset.mem_filter.mp hx
  obtain ⟨S,hS,hEq⟩ := mem_words.mp hxW
  exact ⟨S,hS,by rw [hEq]; exact hxT⟩

lemma choose_owner {F : J → Finset R} {w : Finset R → P → Bool} [Nonempty P]
    (uniq : ∀ {p q : P} {r : R}, tracked F w p r → tracked F w q r → p=q) :
    ∃ owner : R → P, ∀ r p,
      tracked F w p r ↔ anyTracked F w r ∧ owner r=p := by
  classical
  let owner := fun r : R => if h : anyTracked F w r then Classical.choose h else Classical.choice ‹Nonempty P›
  refine ⟨owner,?_⟩
  intro r p
  constructor
  · intro h
    have ht : anyTracked F w r := ⟨p,h⟩
    exact ⟨ht, by simpa only [owner,dif_pos ht] using uniq (Classical.choose_spec ht) h⟩
  · rintro ⟨ht,hp⟩
    have he : Classical.choose ht=p := by simpa only [owner,dif_pos ht] using hp
    simpa only [he] using Classical.choose_spec ht

set_option maxHeartbeats 1000000 in
lemma incidence_bound {F : J → Finset R} {w : Finset R → P → Bool} {a : ℕ}
    (hcap : ∀ c, (F c).card≤3)
    (hpos : 0<a) (hsmall : 3*a<(words F w).card)
    (ha : ∀ p, (supp (words F w) p true).card=a)
    (distinct : ∀ p q, p≠q → ∃ x∈words F w, x p≠x q)
    (dist : ∀ x∈words F w, ∀ y∈words F w, x≠y →
      3≤(Finset.univ.filter fun p => x p≠y p).card)
    (report : ∀ p, ∃ r, tracked F w p r) :
    3 * Fintype.card P ≤ 4*(cubics F).card := by
  classical
  by_cases hP : Nonempty P
  swap
  · haveI : IsEmpty P := not_nonempty_iff.mp hP
    simp
  letI : Nonempty P := hP
  have uniq {p q : P} {r : R} (hp : tracked F w p r) (hq : tracked F w q r) : p=q :=
    tracked_unique hsmall ha distinct hp hq
  obtain ⟨owner,hOwn⟩ := choose_owner (@uniq)
  let V := incidences F w
  let I := fun p : P => V.filter fun e => owner e.2=p
  have own (p : P) {c : J} {r : R} (h : (c,r)∈I p) : tracked F w p r := by
    obtain ⟨hv,ho⟩ := Finset.mem_filter.mp h
    exact (hOwn r p).mpr ⟨(mem_incidences.mp hv).2.2,ho⟩
  have inc_mk {c : J} {r : R} {p : P} (hc : (F c).card=3) (hr : r∈F c)
      (ht : tracked F w p r) : (c,r)∈I p := by
    have h := (hOwn r p).mp ht
    exact Finset.mem_filter.mpr ⟨mem_incidences.mpr ⟨hc,hr,h.1⟩,h.2⟩
  have toggle_on_cube {U : Finset P} {c : J} {r : R} (hc : (F c).card=3) (hr : r∈F c) :
      r∈toggled F w U ↔ ∃ p∈U, (c,r)∈I p := by
    constructor
    · intro h
      obtain ⟨p,hp,htr⟩ := mem_toggled.mp h
      exact ⟨p,hp,inc_mk hc hr htr⟩
    · rintro ⟨p,hp,h⟩
      exact mem_toggled.mpr ⟨p,hp,own p h⟩
  have inc_pos (p : P) : 0<(I p).card := by
    by_contra! h0
    obtain ⟨S,hS,_⟩ := choose_valid_true hpos ha p
    let U : Finset P := {p}
    have hSv : valid F (flip S (toggled F w U)) := by
      apply valid_flip_of_cubic hpos hsmall ha hcap hS
      intro c hc
      rw [stable_inter]
      · exact hS c
      · intro r hr ht
        obtain ⟨p',hp',hI⟩ := (toggle_on_cube hc hr).mp ht
        have he : p'=p := Finset.mem_singleton.mp hp'
        subst p'
        have hh := Finset.card_pos.mpr (show (I p).Nonempty from ⟨_,hI⟩)
        omega
    exact no_small_valid_toggle (@uniq) report dist (U := U) (by simp [U]) (by simp [U]) hS hSv
  let L := (Finset.univ : Finset P).filter fun p => (I p).card=1
  have leaf_card {p : P} (hp : p∈L) : (I p).card=1 := (Finset.mem_filter.mp hp).2
  have leaf_one {p : P} (hp : p∈L) {e f : J × R} (he : e∈I p) (hf : f∈I p) : e=f :=
    Finset.card_le_one_iff.mp (leaf_card hp).le he hf
  have one_leaf_per_cube {c : J} {r s : R} {p q : P}
      (hp : p∈L) (hq : q∈L) (he : (c,r)∈I p) (hf : (c,s)∈I q) : p=q := by
    by_contra hne
    have htr := own p he
    have hts := own q hf
    have hrs : r≠s := fun hh => hne (uniq htr (by simpa only [hh] using hts))
    have hVR := (Finset.mem_filter.mp he).1
    have hVS := (Finset.mem_filter.mp hf).1
    obtain ⟨hc,hr,_⟩ := mem_incidences.mp hVR
    have hs := (mem_incidences.mp hVS).2.1
    obtain ⟨b,hbr⟩ := htr
    obtain ⟨d,hds⟩ := hts
    obtain ⟨rfl,rfl⟩ := pair_orientation hsmall ha distinct hrs hr hs hne hbr hds
    obtain ⟨S,hS,hpS⟩ := choose_valid_true hpos ha p
    have hrS := (hbr S hS).mpr hpS
    let U : Finset P := {p,q}
    have hValid : valid F (flip S (toggled F w U)) := by
      apply valid_flip_of_cubic hpos hsmall ha hcap hS
      intro c' hc'
      by_cases hcc : c'=c
      · subst c'
        have rT := (toggle_on_cube (U := U) hc hr).mpr ⟨p,by simp [U],he⟩
        have sT := (toggle_on_cube (U := U) hc hs).mpr ⟨q,by simp [U],hf⟩
        have hrest : ∀ x∈F c, x≠r → x≠s → x∉toggled F w U := by
          intro x hx hxr hxs ht
          obtain ⟨z,hz,hI⟩ := (toggle_on_cube hc hx).mp ht
          simp only [U,Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with rfl|rfl
          · exact hxr (congrArg Prod.snd (leaf_one hp hI he))
          · exact hxs (congrArg Prod.snd (leaf_one hq hI hf))
        rw [swap_inter hr hs hrs (selected_singleton hS hr hrS) rT sT hrest]
        simp
      · rw [stable_inter]
        · exact hS c'
        · intro x hx ht
          obtain ⟨z,hz,hI⟩ := (toggle_on_cube hc' hx).mp ht
          simp only [U,Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with rfl|rfl
          · exact hcc (congrArg Prod.fst (leaf_one hp hI he))
          · exact hcc (congrArg Prod.fst (leaf_one hq hI hf))
    exact no_small_valid_toggle (@uniq) report dist (U := U) (by simp [U]) (by simp [U,hne]) hS hValid
  let leafEvents := V.filter fun e => owner e.2 ∈ L
  let leafCubics := leafEvents.image Prod.fst
  have leaf_partner {e : J × R} (he : e.1∈leafCubics) :
      ∃ f, f.1=e.1 ∧ owner f.2∈L ∧ f∈I (owner f.2) := by
    obtain ⟨f,hf,hfEq⟩ := Finset.mem_image.mp he
    obtain ⟨hfV,hfL⟩ := Finset.mem_filter.mp hf
    exact ⟨f,hfEq,hfL,Finset.mem_filter.mpr ⟨hfV,rfl⟩⟩
  let adjacentLeaves := fun p : P => L.filter fun q =>
    ∃ e∈I p, ∃ f∈I q, e.1=f.1
  have leafless (p : P) (hp : p∉L) : ∃ e∈I p, e.1∉leafCubics := by
    by_contra! hAll
    have hOne : 1 < (I p).card := by
      have hpos' := inc_pos p
      have hne : (I p).card≠1 := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      omega
    let N := adjacentLeaves p
    have no_p : p∉N := fun h => hp (Finset.mem_filter.mp h).1
    have pair_for (e : J × R) (he : e∈I p) :
        ∃ f, f.1=e.1 ∧ owner f.2∈N ∧ f∈I (owner f.2) := by
      obtain ⟨f,hle,hl,hI⟩ := leaf_partner (hAll e he)
      exact ⟨f,hle,Finset.mem_filter.mpr ⟨hl,e,he,f,hI,hle.symm⟩,hI⟩
    have neighbors : N.Nontrivial := by
      obtain ⟨e,he,e',he',hne⟩ := Finset.one_lt_card_iff_nontrivial.mp hOne
      obtain ⟨f,hf,hn,hI⟩ := pair_for e he
      obtain ⟨f',hf',hn',hI'⟩ := pair_for e' he'
      refine ⟨owner f.2,hn,owner f'.2,hn',?_⟩
      intro hOwnEq
      have hq : owner f.2∈L := (Finset.mem_filter.mp hn).1
      have fEq : f=f' := leaf_one hq hI (by simpa only [hOwnEq] using hI')
      have ec : e.1=e'.1 := hf.symm.trans ((congrArg Prod.fst fEq).trans hf')
      have rneq : e.2≠f.2 := by
        intro hh
        have ho : owner e.2=p := (Finset.mem_filter.mp he).2
        rw [hh] at ho
        exact no_p (ho ▸ hn)
      have hve : (e.1,e.2)∈incidences F w := (Finset.mem_filter.mp he).1
      have hvf : (e.1,f.2)∈incidences F w := by
        rw [← hf]
        exact (Finset.mem_filter.mp hI).1
      have hve' : (e.1,e'.2)∈incidences F w := by
        rw [ec]
        exact (Finset.mem_filter.mp he').1
      rcases distinct_two_exhaust hpos hsmall ha rneq hve hvf e'.2 hve' with h | h
      · exact hne (Prod.ext ec h.symm)
      · have ho : owner e'.2=p := (Finset.mem_filter.mp he').2
        rw [h] at ho
        exact no_p (ho ▸ hn)
    let U := insert p N
    have toggles (S : Finset R) (hS : valid F S) (hpS : w S p=true) :
        valid F (flip S (toggled F w U)) ∧ ∀ q∈N, w S q=false := by
      have neigh (q : P) (hq : q∈N) : q≠p ∧ q∈L ∧
          ∃ e∈I p, ∃ f∈I q, e.1=f.1 := by
        have hh := Finset.mem_filter.mp hq
        exact ⟨fun he => no_p (he ▸ hq),hh.1,hh.2⟩
      have with_leaf {c : J} {r s : R} {q : P} (he : (c,r)∈I p) (hf : (c,s)∈I q) (hq : q∈N) :
          r≠s ∧ r∈S ∧ w S q=false := by
        have hneq := (neigh q hq).1
        have htr := own p he
        have hts := own q hf
        have hrs : r≠s := fun eq => hneq (uniq hts (by simpa only [eq] using htr))
        have hr := (mem_incidences.mp (Finset.mem_filter.mp he).1).2.1
        have hs := (mem_incidences.mp (Finset.mem_filter.mp hf).1).2.1
        obtain ⟨b,hbr⟩ := htr
        obtain ⟨d,hds⟩ := hts
        obtain ⟨rfl,rfl⟩ := pair_orientation hsmall ha distinct hrs hr hs hneq.symm hbr hds
        have hrS := (hbr S hS).mpr hpS
        have hsS : s∉S := fun h => not_two_selected hS hrs hr hs ⟨hrS,h⟩
        exact ⟨hrs,hrS,by
          cases hq' : w S q
          · rfl
          · exact False.elim (hsS ((hds S hS).mpr hq'))⟩
      constructor
      · apply valid_flip_of_cubic hpos hsmall ha hcap hS
        intro c hc
        by_cases hex : ∃ r, (c,r)∈I p
        · obtain ⟨r,he⟩ := hex
          obtain ⟨⟨c',s⟩,hf,hn,hI⟩ := pair_for (c,r) he
          change c'=c at hf
          subst c'
          let q := owner s
          have hvR := (Finset.mem_filter.mp he).1
          have hvS := (Finset.mem_filter.mp hI).1
          have hr := (mem_incidences.mp hvR).2.1
          have hs := (mem_incidences.mp hvS).2.1
          obtain ⟨hrs,hrS,_⟩ := with_leaf he hI hn
          have hrest : ∀ x∈F c, x≠r → x≠s → x∉toggled F w U := by
            intro x hx hxr hxs ht
            obtain ⟨z,_,hz⟩ := (toggle_on_cube hc hx).mp ht
            rcases distinct_two_exhaust hpos hsmall ha hrs hvR hvS x (Finset.mem_filter.mp hz).1 with l | l
            · exact hxr l
            · exact hxs l
          have hrT := (toggle_on_cube (U := U) hc hr).mpr ⟨p,Finset.mem_insert_self _ _,he⟩
          have hsT := (toggle_on_cube (U := U) hc hs).mpr ⟨q,Finset.mem_insert_of_mem hn,hI⟩
          rw [swap_inter hr hs hrs (selected_singleton hS hr hrS) hrT hsT hrest]
          simp
        · rw [stable_inter]
          · exact hS c
          · intro x hx ht
            obtain ⟨q,hq,hI⟩ := (toggle_on_cube hc hx).mp ht
            rcases Finset.mem_insert.mp hq with rfl|hq
            · exact hex ⟨x,hI⟩
            · obtain ⟨_,hql,⟨a,r⟩,he,⟨b,s⟩,hf,hEq⟩ := neigh q hq
              have hb := congrArg Prod.fst (leaf_one hql hI hf)
              change c=b at hb
              change a=b at hEq
              have hca : a=c := hEq.trans hb.symm
              exact hex ⟨r,by simpa only [hca] using he⟩
      · intro q hq
        obtain ⟨_,_,⟨c,r⟩,he,⟨c',s⟩,hf,hEq⟩ := neigh q hq
        change c=c' at hEq
        subst c'
        exact (with_leaf he hf hq).2.2
    let f := fun (x : P → Bool) (q : P) => if q∈U then !(x q) else x q
    have fInj : Function.Injective f := by
      intro x y h
      funext q
      have hq := congrFun h q
      by_cases hm : q∈U
      · cases hx : x q <;> cases hy : y q <;> simp_all [f]
      · simpa only [f,if_neg hm] using hq
    let B := (supp (words F w) p true).image f
    have support_eq (q : P) (hq : q∈N) : B=supp (words F w) q true := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hxW,hxT⟩ := Finset.mem_filter.mp hx
        obtain ⟨S,hS,hEq⟩ := mem_words.mp hxW
        have hpS : w S p=true := by rw [hEq]; exact hxT
        obtain ⟨hSv,hqS⟩ := toggles S hS hpS
        have he : w (flip S (toggled F w U))=f x := by
          funext i
          simpa only [f, hEq] using toggle_word (@uniq) report hS hSv i
        have hqu : q∈U := Finset.mem_insert_of_mem hq
        have hqx : x q=false := (congrFun hEq q).symm.trans (hqS q hq)
        exact Finset.mem_filter.mpr ⟨mem_words.mpr ⟨_,hSv,he⟩, by simp [f,hqu,hqx]⟩
      · rw [Finset.card_image_of_injective _ fInj, ha,ha]
    obtain ⟨q,hq,q',hq',hn⟩ := neighbors
    obtain ⟨x,hx,hneq⟩ := distinct q q' hn
    have he : supp (words F w) q true = supp (words F w) q' true :=
      (support_eq q hq).symm.trans (support_eq q' hq')
    have hiff : x∈supp (words F w) q true ↔ x∈supp (words F w) q' true := by rw [he]
    simp only [supp,Finset.mem_filter,hx,true_and] at hiff
    apply hneq
    cases hk : x q <;> cases hk' : x q' <;> simp [hk,hk'] at hiff ⊢
  have leaf_count : leafEvents.card=L.card := by
    have hm : (leafEvents : Set (J × R)).MapsTo (fun e => owner e.2) L :=
      fun e he => (Finset.mem_filter.mp he).2
    rw [Finset.card_eq_sum_card_fiberwise hm]
    calc
      _ = ∑ q ∈ L, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro q hq
        have he : (leafEvents.filter fun e => owner e.2=q) = I q := by
          ext e
          simp only [leafEvents,I,Finset.mem_filter]
          constructor
          · exact fun h => ⟨h.1.1,h.2⟩
          · rintro ⟨hV,he⟩
            exact ⟨⟨hV,by rw [he]; exact hq⟩,he⟩
        rw [he]
        exact leaf_card hq
      _ = _ := by simp
  have leaf_cubics_count : leafCubics.card=L.card := by
    change (leafEvents.image Prod.fst).card = L.card
    rw [Finset.card_image_of_injOn, leaf_count]
    rintro ⟨c,r⟩ hre ⟨c',s⟩ hse hEq
    change c=c' at hEq
    subst c'
    obtain ⟨hrV,hrL⟩ := Finset.mem_filter.mp hre
    obtain ⟨hsV,hsL⟩ := Finset.mem_filter.mp hse
    have hrI : (c,r)∈I (owner r) := Finset.mem_filter.mpr ⟨hrV,rfl⟩
    have hsI : (c,s)∈I (owner s) := Finset.mem_filter.mpr ⟨hsV,rfl⟩
    have he := one_leaf_per_cube hrL hsL hrI hsI
    exact leaf_one hrL hrI (by simpa only [he] using hsI)
  have leaf_subset : leafCubics ⊆ cubics F := by
    intro c hc
    obtain ⟨⟨d,r⟩,hr,hc'⟩ := Finset.mem_image.mp hc
    change d=c at hc'
    subst d
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_incidences.mp (Finset.mem_filter.mp hr).1).1⟩
  have count_by_cubes (E' : Finset (J × R)) (C' : Finset J)
      (hE : E' ⊆ V) (hC' : C' ⊆ cubics F)
      (hm : (E' : Set (J × R)).MapsTo Prod.fst C') : E'.card≤2*C'.card := by
    rw [Finset.card_eq_sum_card_fiberwise hm]
    calc
      _ ≤ ∑ _c ∈ C', (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro c hc
        have hcube := (Finset.mem_filter.mp (hC' hc)).2
        have hi : ((E'.filter fun e => e.1=c).card) ≤ ((F c).filter (anyTracked F w)).card := by
          apply Finset.card_le_card_of_injOn Prod.snd
          · rintro ⟨d,r⟩ h
            obtain ⟨he,hEq⟩ := Finset.mem_filter.mp h
            change d=c at hEq
            subst d
            exact Finset.mem_filter.mpr (mem_incidences.mp (hE he)).2
          · intro e he f hf hs
            exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) hs
        exact hi.trans (cubic_capacity hpos hsmall ha hcube)
      _ = _ := by simp [Nat.mul_comm]
  have hVup : V.card≤2*(cubics F).card :=
    count_by_cubes V (cubics F) (fun _ h => h) (fun _ h => h) (by
      rintro ⟨c,r⟩ h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_incidences.mp h).1⟩)
  have hVsum : V.card= ∑ p : P, (I p).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  have hFirst : 2*Fintype.card P ≤ V.card+L.card := by
    have hs : (∑ _p : P, (2 : ℕ)) ≤ ∑ p : P, ((I p).card + (if p∈L then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hl : p∈L
      · simp [hl,leaf_card hl]
      · simp only [hl,if_false,Nat.add_zero]
        have hne : (I p).card≠1 := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        have := inc_pos p
        omega
    rw [Finset.sum_add_distrib, ← hVsum, Finset.sum_boole] at hs
    simpa [Nat.mul_comm] using hs
  let E₀ := V.filter fun e => e.1∉leafCubics
  have hZeroUp : E₀.card ≤ 2*((cubics F) \ leafCubics).card := by
    apply count_by_cubes E₀ (cubics F \ leafCubics)
    · exact Finset.filter_subset _ _
    · exact Finset.sdiff_subset
    · rintro ⟨c,r⟩ h
      obtain ⟨hv,hno⟩ := Finset.mem_filter.mp h
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_incidences.mp hv).1⟩,hno⟩
  have hZeroLo : ((Finset.univ : Finset P) \ L).card≤E₀.card := by
    have hs : (Finset.univ : Finset P) \ L ⊆ E₀.image (fun e => owner e.2) := by
      intro p hp
      obtain ⟨e,he,hnot⟩ := leafless p (Finset.mem_sdiff.mp hp).2
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,hnot⟩,
        (Finset.mem_filter.mp he).2⟩
    exact (Finset.card_mono hs).trans Finset.card_image_le
  have hLsub : L ⊆ (Finset.univ : Finset P) := Finset.subset_univ _
  have hLle : L.card ≤ Fintype.card P := by simpa using Finset.card_mono hLsub
  have hCLe := Finset.card_mono leaf_subset
  rw [leaf_cubics_count] at hCLe
  rw [Finset.card_sdiff_of_subset hLsub, Finset.card_univ] at hZeroLo
  rw [Finset.card_sdiff_of_subset leaf_subset, leaf_cubics_count] at hZeroUp
  omega

end
end PEqualNP.Outside.L_lib_2606_aux

theorem PEqualNP.Outside.L_lib_2606 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q m k : Nat) (E : Fin m → Fin 3 → Fin (n+q)), Function.Injective E →
  let fiber := fun (i : Fin 3) (j : Nat) => Finset.univ.filter (fun r : Fin m => (E r i).val = j)
  let cubic := Finset.univ.filter (fun p : Fin 3 × Fin q => (fiber p.1 (n+p.2.val)).card = 3)
  (∀ i j, (fiber i j).card ≤ if j < n then 1 else 3) →
  ∀ (loc : Fin k ↪ (Fin 3 × Fin n)) (sign : Fin k → Bool),
    let valid := fun (S : Finset (Fin m)) => ∀ (i : Fin 3) (j : Fin q),
      (S ∩ fiber i (n+j.val)).card = 1
    let word := fun (S : Finset (Fin m)) (p : Fin k) =>
      decide (decide ((S ∩ fiber (loc p).1 (loc p).2.val).Nonempty) = sign p)
    let H := (((Finset.univ : Finset (Fin m)).powerset).filter valid).image word
    ∀ a : Nat, 0 < a → 3*a < H.card →
      (∀ p, (H.filter (fun x => x p = true)).card = a) →
      (∀ p z : Fin k, p ≠ z → ∃ x ∈ H, x p ≠ x z) →
      (∀ x ∈ H, ∀ y ∈ H, x ≠ y → 3 ≤ (Finset.univ.filter (fun p => x p ≠ y p)).card) →
      3*k ≤ 4*cubic.card) := by
  intro n q m k E hE fiber cubic cap loc sign admissible report H a hpos hsparse hMarg hDistinct hDist
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let F : Fin 3 × Fin q → Finset (Fin m) := fun c => fiber c.1 (n+c.2.val)
  have hValid (S : Finset (Fin m)) : admissible S ↔ PEqualNP.Outside.L_lib_2606_aux.valid F S := by
    constructor
    · intro h c
      exact h c.1 c.2
    · intro h i j
      exact h (i,j)
  have hH : H = PEqualNP.Outside.L_lib_2606_aux.words F report := by
    ext x
    rw [PEqualNP.Outside.L_lib_2606_aux.mem_words]
    change x ∈ (((Finset.univ : Finset (Fin m)).powerset).filter admissible).image report ↔ _
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, hValid]
  have hMarg' : ∀ p, (PEqualNP.Outside.L_lib_2606_aux.supp
      (PEqualNP.Outside.L_lib_2606_aux.words F report) p true).card=a := by
    intro p
    rw [← hH]
    have he : PEqualNP.Outside.L_lib_2606_aux.supp H p true =
        H.filter (fun x => x p = true) := by
      ext x
      simp only [PEqualNP.Outside.L_lib_2606_aux.supp, Finset.mem_filter]
    rw [he]
    exact hMarg p
  have hcap : ∀ c, (F c).card≤3 := fun c => by
    have h := cap c.1 (n+c.2.val)
    simpa only [F,if_neg (Nat.not_lt_of_ge (Nat.le_add_right n c.2.val))] using h
  have hObs : ∀ p, ∃ r, PEqualNP.Outside.L_lib_2606_aux.tracked F report p r := by
    intro p
    let A := fiber (loc p).1 (loc p).2.val
    have hA : A.card≤1 := by
      have hh := cap (loc p).1 (loc p).2.val
      simpa [A,(loc p).2.isLt] using hh
    have hne : A.Nonempty := by
      by_contra hNo
      have he := Finset.not_nonempty_iff_eq_empty.mp hNo
      have hsmall : 3*a<(PEqualNP.Outside.L_lib_2606_aux.words F report).card := by
        rw [← hH]
        exact hsparse
      obtain ⟨x,hx⟩ := PEqualNP.Outside.L_lib_2606_aux.supp_nonempty hpos hsmall hMarg' p (sign p)
      obtain ⟨hxW,hxS⟩ := PEqualNP.Outside.L_lib_2606_aux.mem_supp.mp hx
      obtain ⟨S,hS,hr⟩ := PEqualNP.Outside.L_lib_2606_aux.mem_words.mp hxW
      have hrep : report S p = sign p := by rw [hr]; exact hxS
      change decide (decide ((S ∩ A).Nonempty) = sign p) = sign p at hrep
      rw [he] at hrep
      cases hsign : sign p <;> simp [hsign] at hrep
    obtain ⟨r,hr⟩ := hne
    have he : A={r} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hr) (by simpa using hA)).symm
    refine ⟨r,sign p,?_⟩
    intro S hS
    have hne : (S∩A).Nonempty ↔ r∈S := by
      rw [he]
      constructor
      · rintro ⟨x,hx⟩
        obtain ⟨hxS,hxr⟩ := Finset.mem_inter.mp hx
        simpa only [Finset.mem_singleton.mp hxr] using hxS
      · intro hrS
        exact ⟨r,Finset.mem_inter.mpr ⟨hrS,Finset.mem_singleton_self _⟩⟩
    change r∈S ↔ decide (decide ((S∩A).Nonempty) = sign p) = sign p
    by_cases hrS : r∈S <;> cases hs : sign p <;> simp [hne,hrS,hs]
  have hCubic : PEqualNP.Outside.L_lib_2606_aux.cubics F = cubic := by
    ext c
    simp only [PEqualNP.Outside.L_lib_2606_aux.cubics, cubic, F, Finset.mem_filter]
  have result := PEqualNP.Outside.L_lib_2606_aux.incidence_bound
      (F := F) (w := report) hcap hpos (by rw [← hH]; exact hsparse) hMarg'
      (by rw [← hH]; exact hDistinct) (by
        rw [← hH]
        intro x hx y hy hne
        exact PEqualNP.Outside.L_lib_2606_aux.le_filter_card_of_decidablePred
          Finset.univ (fun p => x p ≠ y p) (hDist x hx y hy hne)) hObs
  simpa only [hCubic,Fintype.card_fin] using result
