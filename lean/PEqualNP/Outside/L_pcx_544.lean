import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.List
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_544_aux.PairFacts544

def permits {m n : Nat} (pos : Fin m → Fin n × Fin n) (F H : Finset (Fin n × Fin n))
    (X : Finset (Fin m)) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ r, (r,p r) ∈ ((F ∪ X.image pos) ∩ H)

def accepts {m n : Nat} (pos : Fin m → Fin n × Fin n) (F H : Finset (Fin n × Fin n))
    (X : Finset (Fin m)) : Prop := ∃ p, permits pos F H X p

def fitsPairs {m n : Nat} (G : SimpleGraph (Fin m)) (pos : Fin m → Fin n × Fin n)
    (F H : Finset (Fin n × Fin n)) : Prop :=
  ∀ X : Finset (Fin m), X.card ≤ 2 →
    (accepts pos F H X ↔ ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)

theorem noEmpty {m n : Nat} {G : SimpleGraph (Fin m)} {pos : Fin m → Fin n × Fin n}
    {F H : Finset (Fin n × Fin n)} (h : fitsPairs G pos F H) :
    ¬ accepts pos F H ∅ := by
  intro yes
  obtain ⟨i,hi, _⟩ := (h ∅ (by simp)).mp yes
  exact Finset.notMem_empty i hi

theorem noSingleton {m n : Nat} {G : SimpleGraph (Fin m)} {pos : Fin m → Fin n × Fin n}
    {F H : Finset (Fin n × Fin n)} (h : fitsPairs G pos F H) (i : Fin m) :
    ¬ accepts pos F H {i} := by
  intro yes
  obtain ⟨j,hj,k,hk,edge⟩ := (h {i} (by simp)).mp yes
  have jEq := Finset.mem_singleton.mp hj
  have kEq := Finset.mem_singleton.mp hk
  subst j
  subst k
  exact edge.ne rfl

def uses {m n : Nat} (pos : Fin m → Fin n × Fin n) (p : Equiv.Perm (Fin n))
    (i : Fin m) : Prop := p (pos i).1 = (pos i).2

theorem dropUnused {m n : Nat} {pos : Fin m → Fin n × Fin n}
    {F H : Finset (Fin n × Fin n)} {X : Finset (Fin m)} {p : Equiv.Perm (Fin n)}
    (hp : permits pos F H X p) (i : Fin m) (unused : ¬ uses pos p i) :
    permits pos F H (X.erase i) p := by
  intro r
  obtain ⟨allowed,masked⟩ := Finset.mem_inter.mp (hp r)
  refine Finset.mem_inter.mpr ⟨?_,masked⟩
  rcases Finset.mem_union.mp allowed with base | added
  · exact Finset.mem_union_left _ base
  · obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp added
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨?_,hk⟩,eq⟩)
    intro ki
    subst k
    have ea : (pos i).1 = r := congrArg Prod.fst eq
    have eb : (pos i).2 = p r := congrArg Prod.snd eq
    exact unused (by unfold uses; rw [ea,eb])

theorem bothUsed {m n : Nat} {G : SimpleGraph (Fin m)} {pos : Fin m → Fin n × Fin n}
    {F H : Finset (Fin n × Fin n)} (h : fitsPairs G pos F H) {i j : Fin m}
    (edge : G.Adj i j) :
    ∃ p, permits pos F H {i,j} p ∧ uses pos p i ∧ uses pos p j := by
  have card : ({i,j} : Finset (Fin m)).card ≤ 2 := by
    have h := Finset.card_insert_le i ({j} : Finset (Fin m))
    simpa only [Finset.card_singleton] using h
  obtain ⟨p,pair⟩ := (h {i,j} card).mpr ⟨i,by simp,j,by simp,edge⟩
  have hn : i ≠ j := edge.ne
  have used (a b : Fin m) (ab : a ≠ b) (shape : permits pos F H {a,b} p) :
      uses pos p a := by
    by_contra bad
    have reduced := dropUnused shape a bad
    have eq : ({a,b} : Finset (Fin m)).erase a = {b} := by ext x; simp [ab]
    rw [eq] at reduced
    exact noSingleton h b ⟨p,reduced⟩
  refine ⟨p,pair,used i j hn pair,used j i hn.symm ?_⟩
  simpa only [Finset.pair_comm] using pair

theorem edgeSeparation {m n : Nat} {G : SimpleGraph (Fin m)} {pos : Fin m → Fin n × Fin n}
    {F H : Finset (Fin n × Fin n)} (h : fitsPairs G pos F H)
    (inj : Function.Injective pos) {i j : Fin m} (edge : G.Adj i j) :
    (pos i).1 ≠ (pos j).1 ∧ (pos i).2 ≠ (pos j).2 := by
  obtain ⟨p,_,pi,pj⟩ := bothUsed h edge
  have ne : pos i ≠ pos j := fun same => edge.ne (inj same)
  have first (r : (pos i).1 = (pos j).1) : (pos i).2 = (pos j).2 :=
    pi.symm.trans ((congrArg p r).trans pj)
  have second (s : (pos i).2 = (pos j).2) : (pos i).1 = (pos j).1 :=
    p.injective (pi.trans (s.trans pj.symm))
  exact ⟨fun r => ne (Prod.ext r (first r)), fun s => ne (Prod.ext (second s) s)⟩

theorem backgroundExceptPair {m n : Nat} {G : SimpleGraph (Fin m)} {pos : Fin m → Fin n × Fin n}
    {F H : Finset (Fin n × Fin n)} (h : fitsPairs G pos F H) {i j : Fin m}
    (edge : G.Adj i j) :
    ∃ p : Equiv.Perm (Fin n), uses pos p i ∧ uses pos p j ∧
      pos i ∈ H ∧ pos j ∈ H ∧
      ∀ r, r ≠ (pos i).1 → r ≠ (pos j).1 → (r,p r) ∈ F ∩ H := by
  obtain ⟨p,perm,pi,pj⟩ := bothUsed h edge
  have posMask (k : Fin m) (hk : uses pos p k) : pos k ∈ H := by
    have mem := (Finset.mem_inter.mp (perm (pos k).1)).2
    rw [hk] at mem
    exact mem
  refine ⟨p,pi,pj,posMask i pi,posMask j pj,?_⟩
  intro r ri rj
  obtain ⟨allowed,masked⟩ := Finset.mem_inter.mp (perm r)
  refine Finset.mem_inter.mpr ⟨?_,masked⟩
  rcases Finset.mem_union.mp allowed with base | added
  · exact base
  · obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp added
    have row : (pos k).1 = r := congrArg Prod.fst eq
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hk : k=i ∨ k=j) with rfl|rfl
    · exact False.elim (ri row.symm)
    · exact False.elim (rj row.symm)

end PEqualNP.Outside.L_pcx_544_aux.PairFacts544

namespace PEqualNP.Outside.L_pcx_544_aux.Deficiency544

open PairFacts544

def isPartial {n : Nat} (s : Finset (Fin n × Fin n)) : Prop :=
  ∀ xy ∈ s, ∀ zw ∈ s, xy.1 = zw.1 ∨ xy.2 = zw.2 → xy = zw

theorem backgroundHasNoPerfect {m n : Nat} {G : SimpleGraph (Fin m)}
    {pos : Fin m → Fin n × Fin n} {F H : Finset (Fin n × Fin n)}
    (h : fitsPairs G pos F H) :
    ¬ ∃ p : Equiv.Perm (Fin n), ∀ r, (r,p r) ∈ F ∩ H := by
  intro p
  apply noEmpty h
  obtain ⟨p,works⟩ := p
  refine ⟨p,?_⟩
  intro r
  simpa only [Finset.image_empty,Finset.union_empty] using works r

theorem backgroundHasAllButTwo {m n : Nat} {G : SimpleGraph (Fin m)}
    {pos : Fin m → Fin n × Fin n} {F H : Finset (Fin n × Fin n)}
    (h : fitsPairs G pos F H) (inj : Function.Injective pos) {i j : Fin m} (edge : G.Adj i j) :
    ∃ s : Finset (Fin n × Fin n), s ⊆ F ∩ H ∧ isPartial s ∧ s.card = n-2 := by
  obtain ⟨p,_,_,_,_,background⟩ := backgroundExceptPair h edge
  have neq := (edgeSeparation h inj edge).1
  let ri := (pos i).1
  let rj := (pos j).1
  let keep := (Finset.univ.erase ri).erase rj
  let map := fun r : Fin n => (r,p r)
  have mapInj : Function.Injective map := fun a b eq => congrArg Prod.fst eq
  refine ⟨keep.image map,?_,?_,?_⟩
  · intro xy member
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨rjNot,remaining⟩ := Finset.mem_erase.mp hr
    exact background r (Finset.mem_erase.mp remaining).1 rjNot
  · intro xy hxy zw hzw compared
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hxy
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hzw
    rcases compared with row | col
    · exact congrArg map row
    · exact congrArg map (p.injective col)
  · have rm : rj ∈ Finset.univ.erase ri := by
      exact Finset.mem_erase.mpr ⟨neq.symm, Finset.mem_univ _⟩
    rw [Finset.card_image_of_injective _ mapInj]
    calc
      keep.card = ((Finset.univ.erase ri).card - 1) := Finset.card_erase_of_mem rm
      _ = n-2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ ri)]
        simp [Finset.card_univ,Fintype.card_fin]; omega

end PEqualNP.Outside.L_pcx_544_aux.Deficiency544

namespace PEqualNP.Outside.L_pcx_544_aux.MaxDeficiency544

open PairFacts544 Deficiency544

theorem noFullPartial {m n : Nat} {G : SimpleGraph (Fin m)}
    {pos : Fin m → Fin n × Fin n} {F H : Finset (Fin n × Fin n)}
    (h : fitsPairs G pos F H) (s : Finset (Fin n × Fin n))
    (inside : s ⊆ F ∩ H) (part : isPartial s) :
    s.card < n := by
  let l : s → Fin n := fun z => z.val.1
  let r : s → Fin n := fun z => z.val.2
  have hl : Function.Injective l := by
    intro x y eq
    exact Subtype.ext (part x x.property y y.property (.inl eq))
  have hr : Function.Injective r := by
    intro x y eq
    exact Subtype.ext (part x x.property y y.property (.inr eq))
  have le : s.card ≤ n := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective l hl
  by_contra! large
  have eq : Fintype.card s = Fintype.card (Fin n) := by
    simp only [Fintype.card_coe,Fintype.card_fin]
    omega
  let el : s ≃ Fin n := Equiv.ofBijective l ((Fintype.bijective_iff_injective_and_card l).mpr ⟨hl,eq⟩)
  let er : s ≃ Fin n := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hr,eq⟩)
  let p : Equiv.Perm (Fin n) := el.symm.trans er
  apply backgroundHasNoPerfect h
  refine ⟨p,?_⟩
  intro i
  have good : (el.symm i).val ∈ F ∩ H := inside (el.symm i).property
  have pair : (el.symm i).val = (i,p i) := Prod.ext (el.apply_symm_apply i) rfl
  rwa [pair] at good

theorem atMostTwoMissing {m n : Nat} {G : SimpleGraph (Fin m)}
    {pos : Fin m → Fin n × Fin n} {F H : Finset (Fin n × Fin n)}
    (h : fitsPairs G pos F H) (inj : Function.Injective pos) {i j : Fin m} (edge : G.Adj i j) :
    ∃ k : Nat, (k=1 ∨ k=2) ∧
      (∃ s : Finset (Fin n × Fin n), s ⊆ F ∩ H ∧ isPartial s ∧ s.card = n-k) ∧
      ∀ s : Finset (Fin n × Fin n), s ⊆ F ∩ H → isPartial s → s.card ≤ n-k := by
  by_cases found : ∃ s : Finset (Fin n × Fin n), s ⊆ F ∩ H ∧ isPartial s ∧ s.card = n-1
  · refine ⟨1,.inl rfl,found,?_⟩
    intro s sub part
    have := noFullPartial h s sub part
    omega
  · refine ⟨2,.inr rfl,backgroundHasAllButTwo h inj edge,?_⟩
    intro s sub part
    have small := noFullPartial h s sub part
    have neq : s.card ≠ n-1 := fun same => found ⟨s,sub,part,same⟩
    omega

end PEqualNP.Outside.L_pcx_544_aux.MaxDeficiency544

namespace PEqualNP.Outside.L_pcx_544_aux.HallCuts544

open Deficiency544
open scoped Classical

noncomputable def neighbors {L R : Type} [Fintype R] (allowed : L → R → Prop)
    (S : Finset L) : Finset R := Finset.univ.filter (fun r => ∃ l ∈ S, allowed l r)

theorem mem_neighbors {L R : Type} [Fintype R] {allowed : L → R → Prop}
    {S : Finset L} {r : R} : r ∈ neighbors allowed S ↔ ∃ l ∈ S, allowed l r := by
  simp [neighbors]

noncomputable def deficiency {L R : Type} [Fintype R] (allowed : L → R → Prop)
    (S : Finset L) : ℤ := (S.card : ℤ) - (neighbors allowed S).card

theorem neighbors_mono {L R : Type} [Fintype R] (allowed : L → R → Prop)
    {S T : Finset L} (h : S ⊆ T) : neighbors allowed S ⊆ neighbors allowed T := by
  intro r hr
  obtain ⟨l,hl,ok⟩ := mem_neighbors.mp hr
  exact mem_neighbors.mpr ⟨l,h hl,ok⟩

theorem supermodular {L R : Type} [Fintype R] [DecidableEq L] [DecidableEq R]
    (allowed : L → R → Prop) (S T : Finset L) :
    deficiency allowed S + deficiency allowed T ≤
      deficiency allowed (S ∩ T) + deficiency allowed (S ∪ T) := by
  have hu : neighbors allowed (S ∪ T) = neighbors allowed S ∪ neighbors allowed T := by
    ext r
    simp only [Finset.mem_union,mem_neighbors]
    grind
  have hi : neighbors allowed (S ∩ T) ⊆ neighbors allowed S ∩ neighbors allowed T := by
    intro r hr
    obtain ⟨l,hl,ok⟩ := mem_neighbors.mp hr
    obtain ⟨hs,ht⟩ := Finset.mem_inter.mp hl
    exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr ⟨l,hs,ok⟩,mem_neighbors.mpr ⟨l,ht,ok⟩⟩
  have ns := Finset.card_le_card hi
  have both := Finset.card_union_add_card_inter (neighbors allowed S) (neighbors allowed T)
  have rows := Finset.card_union_add_card_inter S T
  unfold deficiency
  rw [hu]
  omega

theorem perfectIff {n : Nat} (allowed : Fin n → Fin n → Prop) :
    (∃ p : Equiv.Perm (Fin n), ∀ r, allowed r (p r)) ↔ ∀ S, deficiency allowed S ≤ 0 := by
  have h := Fintype.all_card_le_filter_rel_iff_exists_injective allowed
  change (∀ S : Finset (Fin n), S.card ≤ (neighbors allowed S).card) ↔ _ at h
  rw [← iff_comm] at h
  convert h using 1
  · constructor
    · rintro ⟨p,hp⟩
      exact ⟨p,p.injective,hp⟩
    · rintro ⟨f,inj,hf⟩
      exact ⟨Equiv.ofBijective f ⟨inj, Finite.injective_iff_surjective.mp inj⟩,hf⟩
  · constructor <;> intro h S
    · have := h S
      unfold deficiency at this
      omega
    · have := h S
      unfold deficiency
      omega

theorem boundOfPartial {n : Nat} (E : Finset (Fin n × Fin n)) {m : Finset (Fin n × Fin n)}
    (hm : m ⊆ E) (uniq : isPartial m) (S : Finset (Fin n)) :
    deficiency (fun l r => (l,r) ∈ E) S ≤ (n : ℤ) - m.card := by
  let a := m.filter (fun z => z.1 ∈ S)
  let b := m.filter (fun z => z.1 ∉ S)
  have injL : Set.InjOn Prod.fst (m : Set (Fin n × Fin n)) := by
    intro x hx y hy eq
    exact uniq x hx y hy (.inl eq)
  have injR : Set.InjOn Prod.snd (a : Set (Fin n × Fin n)) := by
    intro x hx y hy eq
    exact uniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 (.inr eq)
  have na : a.image Prod.snd ⊆ neighbors (fun l r => (l,r) ∈ E) S := by
    intro r hr
    obtain ⟨⟨l,r⟩,mem,rfl⟩ := Finset.mem_image.mp hr
    have hmem := Finset.mem_filter.mp mem
    exact mem_neighbors.mpr ⟨l,hmem.2,hm hmem.1⟩
  have nb : b.image Prod.fst ⊆ Sᶜ := by
    intro l hl
    obtain ⟨⟨l,r⟩,mem,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_compl.mpr (Finset.mem_filter.mp mem).2
  have ca := Finset.card_le_card na
  have cb := Finset.card_le_card nb
  rw [Finset.card_image_of_injOn injR] at ca
  rw [Finset.card_image_of_injOn (fun x hx y hy => injL (Finset.mem_filter.mp hx).1
    (Finset.mem_filter.mp hy).1), Finset.card_compl, Fintype.card_fin] at cb
  change a.card ≤ _ at ca
  change b.card ≤ n - S.card at cb
  have together : a.card + b.card = m.card := Finset.card_filter_add_card_filter_not _
  have sBound : S.card ≤ n := by simpa using S.card_le_univ
  unfold deficiency
  omega

end PEqualNP.Outside.L_pcx_544_aux.HallCuts544

namespace PEqualNP.Outside.L_pcx_544_aux.HallDummy544

open HallCuts544 Deficiency544
open scoped Classical

theorem makePartial {n : Nat} (E : Finset (Fin n × Fin n)) (k : Nat)
    (bound : ∀ S, deficiency (fun l r => (l,r) ∈ E) S ≤ (k : ℤ)) :
    ∃ m : Finset (Fin n × Fin n), m ⊆ E ∧ isPartial m ∧ n ≤ m.card + k := by
  let R (l : Fin n) (r : Fin n ⊕ Fin k) : Prop :=
    match r with
    | .inl r => (l,r) ∈ E
    | .inr _ => True
  have hall : ∀ S : Finset (Fin n), S.card ≤ (neighbors R S).card := by
    intro S
    by_cases he : S.Nonempty
    · let N := neighbors (fun l r => (l,r) ∈ E) S
      let a := N.image (Sum.inl : Fin n → Fin n ⊕ Fin k)
      let b := Finset.univ.image (Sum.inr : Fin k → Fin n ⊕ Fin k)
      have ha : a.card = N.card := Finset.card_image_of_injective _ Sum.inl_injective
      have hb : b.card = k := by simp only [b,Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_univ,Fintype.card_fin]
      have disj : Disjoint a b := by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨d,_,eq⟩ := Finset.mem_image.mp hz'
        cases eq
      have incl : a ∪ b ⊆ neighbors R S := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz | hz
        · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨l,hl,edge⟩ := mem_neighbors.mp hr
          exact mem_neighbors.mpr ⟨l,hl,edge⟩
        · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨l,hl⟩ := he
          exact mem_neighbors.mpr ⟨l,hl,trivial⟩
      have c := Finset.card_le_card incl
      rw [Finset.card_union_of_disjoint disj,ha,hb] at c
      have h := bound S
      change (S.card : ℤ) - N.card ≤ k at h
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  obtain ⟨f,inj,hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  let keep := Finset.univ.filter (fun z : Fin n × Fin n => f z.1 = .inl z.2)
  have spec {z : Fin n × Fin n} : z ∈ keep ↔ f z.1 = .inl z.2 := by simp [keep]
  have supported : keep ⊆ E := by
    intro z hz
    have h := hf z.1
    rw [spec.mp hz] at h
    exact h
  have keepPart : isPartial keep := by
    intro x hx y hy eq
    have hx' := spec.mp hx
    have hy' := spec.mp hy
    rcases eq with eq | eq
    · exact Prod.ext eq (Sum.inl.inj (hx'.symm.trans ((congrArg f eq).trans hy')))
    · exact Prod.ext (inj (hx'.trans ((congrArg Sum.inl eq).trans hy'.symm))) eq
  refine ⟨keep,supported,keepPart,?_⟩
  let left := keep.image Prod.fst
  have leftCard : left.card = keep.card := Finset.card_image_of_injOn
    (fun x hx y hy eq => keepPart x hx y hy (.inl eq))
  have leftSpec (l : Fin n) : l ∈ left ↔ ∃ r, f l = Sum.inl r := by
    constructor
    · intro hl
      obtain ⟨⟨a,r⟩,ha,rfl⟩ := Finset.mem_image.mp hl
      exact ⟨r,spec.mp ha⟩
    · rintro ⟨r,hr⟩
      exact Finset.mem_image.mpr ⟨(l,r),spec.mpr hr,rfl⟩
  let missing := leftᶜ
  let dummy := Finset.univ.image (Sum.inr : Fin k → Fin n ⊕ Fin k)
  have allDummy : missing.image f ⊆ dummy := by
    intro z hz
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
    cases h : f l with
    | inl r => exact False.elim (Finset.mem_compl.mp hl ((leftSpec l).mpr ⟨r,h⟩))
    | inr d => exact Finset.mem_image.mpr ⟨d,Finset.mem_univ d,rfl⟩
  have dCard := Finset.card_le_card allDummy
  rw [Finset.card_image_of_injective _ inj] at dCard
  have dummyCard : dummy.card = k := by
    simp only [dummy,Finset.card_image_of_injective _ Sum.inr_injective,Finset.card_univ,Fintype.card_fin]
  have missingCard : missing.card = n - left.card := by
    simp only [missing,Finset.card_compl,Fintype.card_fin]
  rw [dummyCard,missingCard,leftCard] at dCard
  omega

theorem tightCut {n k : Nat} (E : Finset (Fin n × Fin n))
    (minK : 1 ≤ k) (enough : k ≤ n)
    (bound : ∀ S, deficiency (fun l r => (l,r) ∈ E) S ≤ (k : ℤ))
    (cap : ∀ m : Finset (Fin n × Fin n), m ⊆ E → isPartial m → m.card ≤ n-k) :
    ∃ S, deficiency (fun l r => (l,r) ∈ E) S = (k : ℤ) := by
  by_contra! noEq
  have smaller (S : Finset (Fin n)) : deficiency (fun l r => (l,r) ∈ E) S ≤ ((k-1 : Nat) : ℤ) := by
    specialize noEq S
    have b := bound S
    omega
  obtain ⟨m,hm,part,more⟩ := makePartial E (k-1) smaller
  have cap := cap m hm part
  omega

end PEqualNP.Outside.L_pcx_544_aux.HallDummy544

namespace PEqualNP.Outside.L_pcx_544_aux.OneCut544

open HallCuts544 PairFacts544
open scoped Classical

def base {n : Nat} (F H : Finset (Fin n × Fin n)) (l r : Fin n) : Prop :=
  (l,r) ∈ F ∩ H

def augmented {m n : Nat} (pos : Fin m → Fin n × Fin n) (F H : Finset (Fin n × Fin n))
    (X : Finset (Fin m)) (l r : Fin n) : Prop := (l,r) ∈ (F ∪ X.image pos) ∩ H

def repairs {m n : Nat} (pos : Fin m → Fin n × Fin n) (F H : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (i : Fin m) : Prop :=
  pos i ∈ H ∧ (pos i).1 ∈ S ∧ (pos i).2 ∉ neighbors (base F H) S

theorem addedNeighbor {m n : Nat} (pos : Fin m → Fin n × Fin n)
    (F H : Finset (Fin n × Fin n)) (X : Finset (Fin m)) (S : Finset (Fin n)) (r : Fin n) :
    r ∈ neighbors (augmented pos F H X) S ↔ r ∈ neighbors (base F H) S ∨
      ∃ i ∈ X, pos i ∈ H ∧ (pos i).1 ∈ S ∧ (pos i).2 = r := by
  simp only [mem_neighbors,augmented,base,Finset.mem_inter,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨l,hl,h,hmask⟩
    rcases h with b | ⟨i,hi,eq⟩
    · exact .inl ⟨l,hl,b,hmask⟩
    · obtain ⟨a,b⟩ := Prod.ext_iff.mp eq
      exact .inr ⟨i,hi,eq.symm ▸ hmask,a.symm ▸ hl,b⟩
  · rintro (⟨l,hl,h,hmask⟩ | ⟨i,hi,mask,row,rfl⟩)
    · exact ⟨l,hl,.inl h,hmask⟩
    · exact ⟨(pos i).1,row,.inr ⟨i,hi,rfl⟩,mask⟩

theorem acceptIff {m n : Nat} (pos : Fin m → Fin n × Fin n)
    (F H : Finset (Fin n × Fin n))
    (bound : ∀ S, deficiency (base F H) S ≤ 1) (X : Finset (Fin m)) :
    accepts pos F H X ↔ ∀ S, deficiency (base F H) S = 1 → ∃ i ∈ X, repairs pos F H S i := by
  change (∃ p : Equiv.Perm (Fin n), ∀ r, augmented pos F H X r (p r)) ↔ _
  rw [perfectIff]
  have sub (S : Finset (Fin n)) : neighbors (base F H) S ⊆ neighbors (augmented pos F H X) S :=
    fun r hr => (addedNeighbor pos F H X S r).mpr (.inl hr)
  constructor
  · intro h S hS
    by_contra! bad
    have other : neighbors (augmented pos F H X) S ⊆ neighbors (base F H) S := by
      intro r hr
      rcases (addedNeighbor pos F H X S r).mp hr with b | ⟨i,hi,mask,row,eq⟩
      · exact b
      · subst r
        by_contra absent
        exact bad i hi ⟨mask,row,absent⟩
    have hs := h S
    unfold deficiency at hs hS
    rw [Finset.Subset.antisymm other (sub S)] at hs
    omega
  · intro h S
    have le := Finset.card_le_card (sub S)
    have ub := bound S
    by_cases eq : deficiency (base F H) S = 1
    · obtain ⟨i,hi,mask,row,absent⟩ := h S eq
      have inAug : (pos i).2 ∈ neighbors (augmented pos F H X) S :=
        (addedNeighbor pos F H X S _).mpr (.inr ⟨i,hi,mask,row,rfl⟩)
      have ext : insert (pos i).2 (neighbors (base F H) S) ⊆ neighbors (augmented pos F H X) S :=
        Finset.insert_subset_iff.mpr ⟨inAug,sub S⟩
      have card := Finset.card_le_card ext
      rw [Finset.card_insert_of_notMem absent] at card
      unfold deficiency at eq ⊢
      omega
    · unfold deficiency at ub eq ⊢
      omega

theorem extremes {n : Nat} (R : Fin n → Fin n → Prop)
    (bound : ∀ S, deficiency R S ≤ 1) (existsTight : ∃ S, deficiency R S = 1) :
    ∃ small big : Finset (Fin n), deficiency R small = 1 ∧ deficiency R big = 1 ∧
      ∀ S, deficiency R S = 1 → small ⊆ S ∧ S ⊆ big := by
  let family : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => deficiency R S = 1)
  have spec {S : Finset (Fin n)} : S ∈ family ↔ deficiency R S = 1 := by simp [family]
  obtain ⟨one,hone⟩ := existsTight
  have hn : family.Nonempty := ⟨one,spec.mpr hone⟩
  obtain ⟨small,hs,hmin⟩ := Finset.exists_max_image family (fun S => -(S.card : ℤ)) hn
  obtain ⟨big,hb,hmax⟩ := Finset.exists_max_image family Finset.card hn
  have closed (S T : Finset (Fin n)) (hS : deficiency R S = 1) (hT : deficiency R T = 1) :
      deficiency R (S ∩ T) = 1 ∧ deficiency R (S ∪ T) = 1 := by
    have h := supermodular R S T
    have hi := bound (S ∩ T)
    have hu := bound (S ∪ T)
    omega
  refine ⟨small,big,spec.mp hs,spec.mp hb,?_⟩
  intro S hS
  constructor
  · have inter := (closed small S (spec.mp hs) hS).1
    have le := hmin (small ∩ S) (spec.mpr inter)
    have equal : small ∩ S = small :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact fun x hx => (Finset.mem_inter.mp (equal.symm ▸ hx)).2
  · have union := (closed S big hS (spec.mp hb)).2
    have le := hmax (S ∪ big) (spec.mpr union)
    have equal : S ∪ big = big := (Finset.eq_of_subset_of_card_le Finset.subset_union_right le).symm
    exact fun x hx => equal ▸ Finset.mem_union_left big hx

theorem bipartite {m n : Nat} {G : SimpleGraph (Fin m)} {pos : Fin m → Fin n × Fin n}
    {F H : Finset (Fin n × Fin n)} (h : fitsPairs G pos F H)
    (bound : ∀ S, deficiency (base F H) S ≤ 1)
    (existsTight : ∃ S, deficiency (base F H) S = 1) :
    ∃ c : Fin m → Bool, ∀ i j, G.Adj i j → c i ≠ c j := by
  obtain ⟨small,big,hs,hb,extreme⟩ := extremes (base F H) bound existsTight
  let rp := repairs pos F H
  let color : Fin m → Bool := fun i => decide (rp small i)
  refine ⟨color,?_⟩
  have incompatible (i : Fin m) (a : rp small i) (b : rp big i) : False := by
    apply noSingleton h i
    apply (acceptIff pos F H bound {i}).mpr
    intro S tight
    have sub := extreme S tight
    exact ⟨i,Finset.mem_singleton_self _,a.1,sub.1 a.2.1,
      fun seen => b.2.2 (neighbors_mono _ sub.2 seen)⟩
  intro i j edge equal
  obtain ⟨perm,hperm,_,_⟩ := bothUsed h edge
  have works := (acceptIff pos F H bound {i,j}).mp ⟨perm,hperm⟩
  obtain ⟨a,ha,smallRepair⟩ := works small hs
  obtain ⟨b,hb',bigRepair⟩ := works big hb
  have hc : color a = true := decide_eq_true smallRepair
  have hd : color b = true := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb'
    rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
  exact incompatible b (of_decide_eq_true hd) bigRepair

end PEqualNP.Outside.L_pcx_544_aux.OneCut544

namespace PEqualNP.Outside.L_pcx_544_aux.Deletion544

open HallCuts544
open scoped Classical

def survives {n : Nat} (R : Fin n → Fin n → Prop) (I : Finset (Fin n)) : Prop :=
  ∃ f : ↥Iᶜ → Fin n, Function.Injective f ∧ ∀ x, R x.val (f x)

theorem deletionHall {n : Nat} (R : Fin n → Fin n → Prop) (I : Finset (Fin n)) :
    survives R I ↔ ∀ S, deficiency R S ≤ ((I ∩ S).card : ℤ) := by
  constructor
  · rintro ⟨f,inj,hf⟩ S
    let T := Finset.univ.filter (fun x : ↥Iᶜ => x.val ∈ S)
    have imageEq : T.image Subtype.val = S \ I := by
      ext x
      constructor
      · intro h
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hy).2,Finset.mem_compl.mp y.property⟩
      · intro h
        obtain ⟨hs,hi⟩ := Finset.mem_sdiff.mp h
        exact Finset.mem_image.mpr ⟨⟨x,Finset.mem_compl.mpr hi⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
    have fits : T.image f ⊆ neighbors R S := by
      intro r hr
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
      exact mem_neighbors.mpr ⟨x.val,(Finset.mem_filter.mp hx).2,hf x⟩
    have hsize := Finset.card_le_card fits
    rw [Finset.card_image_of_injective _ inj, ← Finset.card_image_of_injective _ Subtype.val_injective,
      imageEq] at hsize
    have split := Finset.card_sdiff_add_card_inter S I
    rw [Finset.inter_comm S I] at split
    unfold deficiency
    omega
  · intro h
    apply (Fintype.all_card_le_filter_rel_iff_exists_injective (fun (x : ↥Iᶜ) r => R x.val r)).mp
    intro T
    let S := T.image Subtype.val
    have no : I ∩ S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hi,hs⟩ := Finset.mem_inter.mp hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hs
      exact (Finset.mem_compl.mp y.property) hi
    have eq : neighbors (fun (x : ↥Iᶜ) r => R x.val r) T = neighbors R S := by
      ext r
      simp only [mem_neighbors,S,Finset.mem_image]
      grind
    change T.card ≤ (neighbors (fun (x : ↥Iᶜ) r => R x.val r) T).card
    rw [eq]
    have size : S.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
    have spec := h S
    rw [no,Finset.card_empty] at spec
    unfold deficiency at spec
    omega

def separates {n : Nat} (R : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  x ≠ y ∧ survives R {x,y}

theorem forced {n : Nat} {R : Fin n → Fin n → Prop} {x y : Fin n} {S : Finset (Fin n)}
    (pair : separates R x y) (tight : deficiency R S = 2) : x ∈ S ∧ y ∈ S := by
  obtain ⟨ne,works⟩ := pair
  have cap := (deletionHall R {x,y}).mp works S
  have both : ({x,y} : Finset (Fin n)) ∩ S = {x,y} := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    have c : ({x,y} : Finset (Fin n)).card = 2 := by simp [ne]
    omega
  constructor
  · exact (Finset.mem_inter.mp (both.symm ▸ Finset.mem_insert_self x ({y} : Finset (Fin n)))).2
  · have hy : y ∈ ({x,y} : Finset (Fin n)) := by simp
    exact (Finset.mem_inter.mp (both.symm ▸ hy)).2

def dependence {n : Nat} (R : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  x = y ∨ ∃ S, deficiency R S = 1 ∧ x ∉ S ∧ y ∉ S

theorem dependenceIff {n : Nat} (R : Fin n → Fin n → Prop) (x y : Fin n)
    (bound : ∀ S, deficiency R S ≤ 2)
    (hasX : ∃ z, separates R x z) (hasY : ∃ z, separates R y z) :
    dependence R x y ↔ ¬separates R x y := by
  obtain ⟨a,ha⟩ := hasX
  obtain ⟨b,hb⟩ := hasY
  constructor
  · rintro (eq | ⟨S,tight,hx,hy⟩) ⟨ne,works⟩
    · exact ne eq
    · have cap := (deletionHall R {x,y}).mp works S
      have no : ({x,y} : Finset (Fin n)) ∩ S = ∅ := by
        ext i
        simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,iff_false]
        rintro ⟨rfl | rfl,hi⟩
        · exact hx hi
        · exact hy hi
      rw [no,Finset.card_empty,tight] at cap
      omega
  · intro bad
    by_cases eq : x = y
    · exact .inl eq
    have fail : ¬ survives R {x,y} := fun yes => bad ⟨eq,yes⟩
    obtain ⟨S,contr⟩ := not_forall.mp (fun h => fail ((deletionHall R {x,y}).mpr h))
    have upper := bound S
    have n2 : deficiency R S ≠ 2 := by
      intro two
      have bx := (forced ha two).1
      have by' := (forced hb two).1
      have whole : ({x,y} : Finset (Fin n)) ⊆ S := by
        intro z hz
        rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hz : z=x ∨ z=y) with rfl|rfl
        · exact bx
        · exact by'
      have ce : ({x,y} : Finset (Fin n)).card = 2 := by simp [eq]
      rw [Finset.inter_eq_left.mpr whole,ce,two] at contr
      exact contr (by norm_num)
    have one : deficiency R S = 1 := by omega
    have empty : ({x,y} : Finset (Fin n)) ∩ S = ∅ := by
      have zero : (({x,y} : Finset (Fin n)) ∩ S).card = 0 := by omega
      exact Finset.card_eq_zero.mp zero
    refine .inr ⟨S,one,?_,?_⟩
    · intro hx
      have bad := Finset.mem_inter.mpr ⟨Finset.mem_insert_self x ({y} : Finset (Fin n)),hx⟩
      rw [empty] at bad
      exact Finset.notMem_empty x bad
    · intro hy
      have inPair : y ∈ ({x,y} : Finset (Fin n)) := by simp
      have bad := Finset.mem_inter.mpr ⟨inPair,hy⟩
      rw [empty] at bad
      exact Finset.notMem_empty y bad

theorem dependenceTrans {n : Nat} {R : Fin n → Fin n → Prop} {x y z : Fin n}
    (bound : ∀ S, deficiency R S ≤ 2) (hasY : ∃ a, separates R y a)
    (xy : dependence R x y) (yz : dependence R y z) : dependence R x z := by
  rcases xy with rfl | ⟨S,hS,xS,yS⟩
  · exact yz
  rcases yz with rfl | ⟨T,hT,yT,zT⟩
  · exact .inr ⟨S,hS,xS,yS⟩
  obtain ⟨a,ha⟩ := hasY
  have u : y ∉ S ∪ T := by simp [yS,yT]
  have i : y ∉ S ∩ T := fun h => yS (Finset.mem_inter.mp h).1
  have ub := bound (S ∪ T)
  have ib := bound (S ∩ T)
  have uneq : deficiency R (S ∪ T) ≠ 2 := fun h => u (forced ha h).1
  have ineq : deficiency R (S ∩ T) ≠ 2 := fun h => i (forced ha h).1
  have d := supermodular R S T
  exact .inr ⟨S ∩ T,by omega,fun h => xS (Finset.mem_inter.mp h).1,
    fun h => zT (Finset.mem_inter.mp h).2⟩

end PEqualNP.Outside.L_pcx_544_aux.Deletion544

namespace PEqualNP.Outside.L_pcx_544_aux.Fuse544

open HallCuts544 Deletion544
open scoped Classical

theorem fuse {n : Nat} (R : Fin n → Fin n → Prop)
    {D I J : Finset (Fin n)} (tight : deficiency R D = 2)
    (iCard : I.card = 2) (jCard : J.card = 2)
    (left : survives R I) (right : survives (fun r l => R l r) J)
    (outside : J ⊆ (neighbors R D)ᶜ) :
    ∃ g : ↥Iᶜ ≃ ↥Jᶜ, ∀ x, R x.val (g x).val := by
  obtain ⟨f,fi,ff⟩ := left
  obtain ⟨g,gi,gg⟩ := right
  let N := neighbors R D
  let U := Finset.univ.filter (fun y : ↥Jᶜ => y.val ∉ N)
  have uEq : U.image Subtype.val = Nᶜ \ J := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (Finset.mem_filter.mp hz).2,
        Finset.mem_compl.mp z.property⟩
    · intro hy
      obtain ⟨hn,hj⟩ := Finset.mem_sdiff.mp hy
      exact Finset.mem_image.mpr ⟨⟨y,Finset.mem_compl.mpr hj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_compl.mp hn⟩,rfl⟩
  have sub : U.image g ⊆ Dᶜ := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_compl.mpr
    intro inD
    exact (Finset.mem_filter.mp hy).2 (mem_neighbors.mpr ⟨g y,inD,gg y⟩)
  have same : (U.image g).card = Dᶜ.card := by
    rw [Finset.card_image_of_injective _ gi,← Finset.card_image_of_injective _ Subtype.val_injective,
      uEq,Finset.card_sdiff_of_subset outside,Finset.card_compl,Finset.card_compl,
      Fintype.card_fin,jCard]
    change (D.card : ℤ) - N.card = 2 at tight
    have eq : D.card = N.card + 2 := by omega
    change n - N.card - 2 = n - D.card
    rw [eq, Nat.sub_sub]
  have cover : U.image g = Dᶜ := Finset.eq_of_subset_of_card_le sub (by rw [same])
  have inverse (x : Fin n) (hx : x ∉ D) : ∃ y : ↥Jᶜ, y.val ∉ N ∧ g y = x := by
    have mem : x ∈ U.image g := cover ▸ (Finset.mem_compl.mpr hx)
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp mem
    exact ⟨y,(Finset.mem_filter.mp hy).2,eq⟩
  have inner (x : ↥Iᶜ) (hx : x.val ∈ D) : f x ∈ N := mem_neighbors.mpr ⟨x.val,hx,ff x⟩
  have available (z : Fin n) (hz : z ∈ N) : z ∈ Jᶜ := by
    apply Finset.mem_compl.mpr
    intro bad
    exact (Finset.mem_compl.mp (outside bad)) hz
  let h (x : ↥Iᶜ) : ↥Jᶜ :=
    if hx : x.val ∈ D then ⟨f x,available _ (inner x hx)⟩ else (inverse x.val hx).choose
  have inCase {x : ↥Iᶜ} (hx : x.val ∈ D) : (h x).val = f x := by simp [h,hx]
  have outCase {x : ↥Iᶜ} (hx : x.val ∉ D) : (h x).val ∉ N ∧ g (h x) = x.val := by
    simpa only [h,dite_eq_right hx] using (inverse x.val hx).choose_spec
  have domain (x : ↥Iᶜ) : x.val ∈ D ↔ (h x).val ∈ N := by
    constructor
    · intro hx
      rw [inCase hx]
      exact inner x hx
    · intro hx
      by_contra bad
      exact (outCase bad).1 hx
  have unique : Function.Injective h := by
    intro x y eq
    by_cases hx : x.val ∈ D
    · have hy : y.val ∈ D := (domain y).mpr (eq ▸ (domain x).mp hx)
      apply fi
      rw [← inCase hx,← inCase hy,eq]
    · have hy : y.val ∉ D := by
        intro hy
        exact hx ((domain x).mpr (eq.symm ▸ (domain y).mp hy))
      exact Subtype.ext ((outCase hx).2.symm.trans ((congrArg g eq).trans (outCase hy).2))
  have card : Fintype.card ↥Iᶜ = Fintype.card ↥Jᶜ := by
    simp [Finset.card_compl,iCard,jCard]
  let matchBoth := Equiv.ofBijective h ((Fintype.bijective_iff_injective_and_card h).mpr ⟨unique,card⟩)
  refine ⟨matchBoth,?_⟩
  intro x
  change R x.val (h x).val
  by_cases hx : x.val ∈ D
  · rw [inCase hx]
    exact ff x
  · rw [← (outCase hx).2]
    exact gg (h x)

theorem inverseCut {n : Nat} (R : Fin n → Fin n → Prop) {D : Finset (Fin n)}
    (tight : deficiency R D = 2) (bound : ∀ S, deficiency (fun r l => R l r) S ≤ 2) :
    deficiency (fun r l => R l r) (neighbors R D)ᶜ = 2 := by
  let N := neighbors R D
  have sub : neighbors (fun r l => R l r) Nᶜ ⊆ Dᶜ := by
    intro l hl
    obtain ⟨r,hr,edge⟩ := mem_neighbors.mp hl
    apply Finset.mem_compl.mpr
    intro h
    exact (Finset.mem_compl.mp hr) (mem_neighbors.mpr ⟨l,h,edge⟩)
  have cap := Finset.card_le_card sub
  have b := bound Nᶜ
  have cD : D.card ≤ n := by simpa using D.card_le_univ
  have cN : N.card ≤ n := by simpa using N.card_le_univ
  change (D.card : ℤ) - N.card = 2 at tight
  change ((Nᶜ.card : Nat) : ℤ) - (neighbors (fun r l => R l r) Nᶜ).card ≤ 2 at b
  change ((Nᶜ.card : Nat) : ℤ) - (neighbors (fun r l => R l r) Nᶜ).card = 2
  simp only [Finset.card_compl,Fintype.card_fin] at cap b ⊢
  omega

end PEqualNP.Outside.L_pcx_544_aux.Fuse544

namespace PEqualNP.Outside.L_pcx_544_aux.PairComplete544

open PairFacts544 HallCuts544 OneCut544 Deletion544 Fuse544
open scoped Classical

theorem sepOfEdge {m n : Nat} {G : SimpleGraph (Fin m)} {pos : Fin m → Fin n × Fin n}
    {F H : Finset (Fin n × Fin n)} (h : fitsPairs G pos F H) (inj : Function.Injective pos)
    {i j : Fin m} (edge : G.Adj i j) :
    pos i ∈ H ∧ pos j ∈ H ∧
      separates (base F H) (pos i).1 (pos j).1 ∧
      separates (fun r l => base F H l r) (pos i).2 (pos j).2 := by
  obtain ⟨p,pi,pj,hi,hj,work⟩ := backgroundExceptPair h edge
  obtain ⟨rows,cols⟩ := edgeSeparation h inj edge
  refine ⟨hi,hj,⟨rows,?_⟩,⟨cols,?_⟩⟩
  · let f (x : ↥({(pos i).1,(pos j).1} : Finset (Fin n))ᶜ) := p x.val
    refine ⟨f,fun x y eq => Subtype.ext (p.injective eq),?_⟩
    intro x
    have avoids := Finset.mem_compl.mp x.property
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at avoids
    exact work x.val avoids.1 avoids.2
  · let f (x : ↥({(pos i).2,(pos j).2} : Finset (Fin n))ᶜ) := p.symm x.val
    refine ⟨f,fun x y eq => Subtype.ext (p.symm.injective eq),?_⟩
    intro x
    have avoids := Finset.mem_compl.mp x.property
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at avoids
    have ri : p.symm x.val ≠ (pos i).1 := fun eq =>
      avoids.1 ((p.symm_apply_eq).mp eq |>.trans pi)
    have rj : p.symm x.val ≠ (pos j).1 := fun eq =>
      avoids.2 ((p.symm_apply_eq).mp eq |>.trans pj)
    have known := work (p.symm x.val) ri rj
    rw [p.apply_symm_apply] at known
    exact known

theorem completePair {m n : Nat} {pos : Fin m → Fin n × Fin n}
    {F H : Finset (Fin n × Fin n)} {i j : Fin m} (hi : pos i ∈ H) (hj : pos j ∈ H)
    (hr : (pos i).1 ≠ (pos j).1) (hc : (pos i).2 ≠ (pos j).2)
    (p : ↥({(pos i).1,(pos j).1} : Finset (Fin n))ᶜ ≃ ↥({(pos i).2,(pos j).2} : Finset (Fin n))ᶜ)
    (hp : ∀ x, base F H x.val (p x).val) : accepts pos F H {i,j} := by
  let ri := (pos i).1
  let rj := (pos j).1
  let ci := (pos i).2
  let cj := (pos j).2
  have other (r : Fin n) (hri : r ≠ ri) (hrj : r ≠ rj) :
      r ∈ ({ri,rj} : Finset (Fin n))ᶜ := Finset.mem_compl.mpr (by simp [hri,hrj])
  let f (r : Fin n) : Fin n :=
    if ei : r = ri then ci else if ej : r = rj then cj else (p ⟨r,other r ei ej⟩).val
  have fi : f ri = ci := by simp [f]
  have fj : f rj = cj := by simp [f,hr.symm,ri,rj]
  have fo (r : Fin n) (hri : r ≠ ri) (hrj : r ≠ rj) :
      f r = (p ⟨r,other r hri hrj⟩).val := by simp [f,hri,hrj]
  have outside (r : Fin n) (hri : r ≠ ri) (hrj : r ≠ rj) : f r ≠ ci ∧ f r ≠ cj := by
    rw [fo r hri hrj]
    have mem := Finset.mem_compl.mp (p ⟨r,other r hri hrj⟩).property
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using mem
  have fiIff (r : Fin n) : f r = ci ↔ r = ri := by
    by_cases eq : r = ri
    · simp [eq,fi]
    · by_cases otherEq : r = rj
      · simp [otherEq,fj,hc.symm,hr.symm,ci,cj,ri,rj]
      · simp [(outside r eq otherEq).1,eq]
  have fjIff (r : Fin n) : f r = cj ↔ r = rj := by
    by_cases eq : r = rj
    · simp [eq,fj]
    · by_cases otherEq : r = ri
      · simp [otherEq,fi,hc,hr,ci,cj,ri,rj]
      · simp [(outside r otherEq eq).2,eq]
  have inj : Function.Injective f := by
    intro r s eq
    by_cases hri : r = ri
    · exact hri.trans ((fiIff s).mp (eq.symm.trans ((fiIff r).mpr hri))).symm
    by_cases hrj : r = rj
    · exact hrj.trans ((fjIff s).mp (eq.symm.trans ((fjIff r).mpr hrj))).symm
    have hsi : s ≠ ri := fun e => hri ((fiIff r).mp (eq.trans ((fiIff s).mpr e)))
    have hsj : s ≠ rj := fun e => hrj ((fjIff r).mp (eq.trans ((fjIff s).mpr e)))
    rw [fo r hri hrj,fo s hsi hsj] at eq
    exact congrArg Subtype.val (p.injective (Subtype.ext eq))
  let perm : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨perm,?_⟩
  intro r
  change (r,f r) ∈ (F ∪ ({i,j} : Finset (Fin m)).image pos) ∩ H
  by_cases hri : r = ri
  · subst r
    rw [fi]
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,by simp,rfl⟩),hi⟩
  by_cases hrj : r = rj
  · subst r
    rw [fj]
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,by simp,rfl⟩),hj⟩
  rw [fo r hri hrj]
  obtain ⟨back,mask⟩ := Finset.mem_inter.mp (hp ⟨r,other r hri hrj⟩)
  exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ back,mask⟩

theorem edgeIff {m n : Nat} {G : SimpleGraph (Fin m)} {pos : Fin m → Fin n × Fin n}
    {F H : Finset (Fin n × Fin n)} (h : fitsPairs G pos F H) (inj : Function.Injective pos)
    (rowTight : ∃ S, deficiency (base F H) S = 2)
    (colBound : ∀ S, deficiency (fun r l => base F H l r) S ≤ 2)
    {i j : Fin m} (hi : pos i ∈ H) (hj : pos j ∈ H) :
    G.Adj i j ↔ separates (base F H) (pos i).1 (pos j).1 ∧
      separates (fun r l => base F H l r) (pos i).2 (pos j).2 := by
  constructor
  · intro edge
    exact (sepOfEdge h inj edge).2.2
  · intro both
    obtain ⟨D,tight⟩ := rowTight
    let I : Finset (Fin n) := {(pos i).1,(pos j).1}
    let J : Finset (Fin n) := {(pos i).2,(pos j).2}
    have iCard : I.card = 2 := by simp [I,both.1.1]
    have jCard : J.card = 2 := by simp [J,both.2.1]
    have ht := inverseCut (base F H) tight colBound
    have hcols := forced both.2 ht
    have outside : J ⊆ (neighbors (base F H) D)ᶜ :=
      Finset.insert_subset_iff.mpr ⟨hcols.1,Finset.singleton_subset_iff.mpr hcols.2⟩
    obtain ⟨p,hp⟩ := fuse (base F H) tight iCard jCard both.1.2 both.2.2 outside
    have matching := completePair hi hj both.1.1 both.2.1 p hp
    have pairCard : ({i,j} : Finset (Fin m)).card ≤ 2 := by
      simpa only [Finset.card_singleton] using Finset.card_insert_le i ({j} : Finset (Fin m))
    obtain ⟨a,ha,b,hb,edge⟩ := (h {i,j} pairCard).mp matching
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (edge.ne rfl).elim
    · exact edge
    · exact edge.symm
    · exact (edge.ne rfl).elim

end PEqualNP.Outside.L_pcx_544_aux.PairComplete544

namespace PEqualNP.Outside.L_pcx_544_aux.LabelClasses544

variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]

def cls (label : α → β) (c : β) : Finset α :=
  Finset.univ.filter (fun a => label a = c)

def privateSlots (label : α → β) (rep : β → α) : Finset α :=
  Finset.univ.filter (fun a => a ≠ rep (label a))

theorem slotsByClass (label : α → β) (rep : β → α) (c : β) :
    privateSlots label rep ∩ cls label c = (cls label c).erase (rep c) := by
  ext a
  by_cases lab : label a = c <;> simp [privateSlots,cls,lab]

theorem capacity (label : α → β) (rep : β → α) (c : β)
    (representative : label (rep c) = c) (keep : Finset α) :
    ((cls label c).erase (rep c)).card ≤ (cls label c ∩ keep).card ↔
      (cls label c \ keep).card ≤ 1 := by
  have there : rep c ∈ cls label c := by simp [cls,representative]
  have positive : 0 < (cls label c).card := Finset.card_pos.mpr ⟨_,there⟩
  rw [Finset.card_erase_of_mem there,Finset.card_sdiff,Finset.inter_comm keep (cls label c)]
  omega

theorem localEmbedding (label : α → β) (rep : β → α) (c : β)
    (representative : label (rep c) = c) (keep : Finset α) :
    Nonempty (↥((cls label c).erase (rep c)) ↪ ↥(cls label c ∩ keep)) ↔
      (cls label c \ keep).card ≤ 1 := by
  rw [Function.Embedding.nonempty_iff_card_le]
  simp only [Fintype.card_coe]
  exact capacity label rep c representative keep

theorem differentForTwoDrops (label : α → β) (rep : β → α)
    (representative : ∀ c, (cls label c).Nonempty → label (rep c) = c)
    {a b : α} (ab : a ≠ b)
    (allFit : ∀ c, Nonempty (↥((cls label c).erase (rep c)) ↪
      ↥(cls label c ∩ ((Finset.univ.erase a).erase b)))) :
    label a ≠ label b := by
  intro same
  let c := label a
  have ha : a ∈ cls label c := by simp [cls,c]
  have hb : b ∈ cls label c := by simp [cls,c,same]
  let keep := ((Finset.univ.erase a).erase b)
  have eligible := (localEmbedding label rep c (representative c ⟨a,ha⟩) keep).mp (allFit c)
  have sub : ({a,b} : Finset α) ⊆ cls label c \ keep := by
    intro x hx
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hx : x=a ∨ x=b) with rfl|rfl
    · simp [ha,keep]
    · simp [hb,keep]
  have count := Finset.card_le_card sub
  simp [ab] at count
  omega

end PEqualNP.Outside.L_pcx_544_aux.LabelClasses544

namespace PEqualNP.Outside.L_pcx_544_aux.CombineLabels544

open LabelClasses544

variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]

theorem classwisePlacement (fallback : α) (label : α → β) (rep : β → α) (keep : Finset α)
    (representative : ∀ c, (cls label c).Nonempty → label (rep c) = c)
    (noOverdraw : ∀ c, (cls label c \ keep).card ≤ 1) :
    ∃ f : α → α, Set.MapsTo f (privateSlots label rep) keep ∧
      (privateSlots label rep : Set α).InjOn f ∧
      ∀ a ∈ privateSlots label rep, label (f a) = label a := by
  classical
  let source := fun c => privateSlots label rep ∩ cls label c
  let destination := fun c => keep ∩ cls label c
  have localChoice (c : β) :
      ∃ f : α → α, Set.MapsTo f (source c) (destination c) ∧ (source c : Set α).InjOn f := by
    have bound : (source c).card ≤ (destination c).card := by
      by_cases yes : (cls label c).Nonempty
      · have enough := (capacity label rep c (representative c yes) keep).mpr (noOverdraw c)
        simpa [source,destination,slotsByClass,Finset.inter_comm keep (cls label c)] using enough
      · have empty := Finset.not_nonempty_iff_eq_empty.mp yes
        simp [source,empty]
    have bounded : Fintype.card (↥(source c)) ≤ Fintype.card (↥(destination c)) := by
      simpa only [Fintype.card_coe] using bound
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bounded
    let f : α → α := fun a => if h : a ∈ source c then (e ⟨a,h⟩).val else fallback
    have value (a : α) (ha : a ∈ source c) : f a = (e ⟨a,ha⟩).val := by
      unfold f
      rw [dite_eq_left ha]
    refine ⟨f,?_,?_⟩
    · intro a ha
      change a ∈ source c at ha
      rw [value a ha]
      exact (e ⟨a,ha⟩).property
    · intro a ha b hb same
      change a ∈ source c at ha
      change b ∈ source c at hb
      have eq : e ⟨a,ha⟩ = e ⟨b,hb⟩ := by
        apply Subtype.ext
        rw [← value a ha,← value b hb]
        exact same
      exact congrArg Subtype.val (e.injective eq)
  choose localF localMaps localInj using localChoice
  let out : α → α := fun a => localF (label a) a
  have inSource (a : α) (ha : a ∈ privateSlots label rep) : a ∈ source (label a) :=
    Finset.mem_inter.mpr ⟨ha,by simp [cls]⟩
  have onLabel (a : α) (ha : a ∈ privateSlots label rep) : label (out a) = label a := by
    have atDest := (Finset.mem_inter.mp (localMaps _ (inSource a ha))).2
    exact (Finset.mem_filter.mp atDest).2
  refine ⟨out,?_,?_,onLabel⟩
  · intro a ha
    exact (Finset.mem_inter.mp (localMaps _ (inSource a ha))).1
  · intro a ha b hb same
    have labelEq := (onLabel a ha).symm.trans ((congrArg label same).trans (onLabel b hb))
    have bIn : b ∈ source (label a) := labelEq.symm ▸ inSource b hb
    have localEq : localF (label a) a = localF (label a) b := by
      simpa only [out,← labelEq] using same
    exact localInj _ (inSource a ha) bIn localEq

end PEqualNP.Outside.L_pcx_544_aux.CombineLabels544

namespace PEqualNP.Outside.L_pcx_544_aux.FillSlots544

open LabelClasses544

theorem extendOnSlots {α β : Type} [DecidableEq α] [DecidableEq β]
    (allSlots : Finset α) (privateBank : Finset α) (keep : Finset β)
    (part : privateBank ⊆ allSlots) (sizes : allSlots.card = keep.card)
    (assign : α → β) (goes : Set.MapsTo assign privateBank keep)
    (injects : (privateBank : Set α).InjOn assign) :
    ∃ placed : (↥allSlots) ≃ (↥keep),
      ∀ a : ↥allSlots, a.val ∈ privateBank → (placed a).val = assign a.val := by
  classical
  let used := privateBank.image assign
  let leftover := allSlots \ privateBank
  let space := keep \ used
  have usedIn : used ⊆ keep := by
    intro a h
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    exact goes hb
  have balance : Fintype.card (↥leftover) = Fintype.card (↥space) := by
    simp only [Fintype.card_coe,leftover,space]
    rw [Finset.card_sdiff_of_subset part,Finset.card_sdiff_of_subset usedIn]
    have usedCard : used.card = privateBank.card := Finset.card_image_of_injOn injects
    rw [usedCard,sizes]
  let fill : (↥leftover) ≃ (↥space) := Fintype.equivOfCardEq balance
  let f : (↥allSlots) → (↥keep) := fun a =>
    if ha : a.val ∈ privateBank then ⟨assign a.val,goes ha⟩
    else
      let b := fill ⟨a.val,Finset.mem_sdiff.mpr ⟨a.property,ha⟩⟩
      ⟨b.val,(Finset.mem_sdiff.mp b.property).1⟩
  have f_private (a : ↥allSlots) (ha : a.val ∈ privateBank) :
      (f a).val = assign a.val := by simp only [f,dite_eq_left ha]
  have f_used (a : ↥allSlots) (ha : a.val ∈ privateBank) : (f a).val ∈ used := by
    rw [f_private a ha]
    exact Finset.mem_image.mpr ⟨a.val,ha,rfl⟩
  have f_unused (a : ↥allSlots) (ha : a.val ∉ privateBank) : (f a).val ∉ used := by
    simpa only [f,dite_eq_right ha] using
      (Finset.mem_sdiff.mp (fill ⟨a.val,Finset.mem_sdiff.mpr ⟨a.property,ha⟩⟩).property).2
  have independent : Function.Injective f := by
    intro a b same
    have eq := congrArg Subtype.val same
    by_cases ha : a.val ∈ privateBank <;> by_cases hb : b.val ∈ privateBank
    · apply Subtype.ext
      apply injects ha hb
      simpa only [f_private a ha,f_private b hb] using eq
    · exact False.elim (f_unused b hb (eq ▸ f_used a ha))
    · exact False.elim (f_unused a ha (eq.symm ▸ f_used b hb))
    · have mapped :
          (fill ⟨a.val,Finset.mem_sdiff.mpr ⟨a.property,ha⟩⟩) =
          (fill ⟨b.val,Finset.mem_sdiff.mpr ⟨b.property,hb⟩⟩) := by
        apply Subtype.ext
        simpa only [f,dite_eq_right ha,dite_eq_right hb] using eq
      have equal : a.val = b.val := congrArg (fun z : ↥leftover => z.val) (fill.injective mapped)
      exact Subtype.ext equal
  have sameCard : Fintype.card (↥allSlots) = Fintype.card (↥keep) := by
    simpa only [Fintype.card_coe] using sizes
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨independent,sameCard⟩)
  exact ⟨e,f_private⟩

end PEqualNP.Outside.L_pcx_544_aux.FillSlots544

namespace PEqualNP.Outside.L_pcx_544_aux.Flank544

open LabelClasses544 CombineLabels544 FillSlots544

variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]

def remaining (a b : α) : Finset α := (Finset.univ.erase a).erase b

theorem noOverdraw_of_labels (label : α → β) {a b : α}
    (different : label a ≠ label b) (c : β) :
    (cls label c \ remaining a b).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨xc,xout⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨yc,yout⟩ := Finset.mem_sdiff.mp hy
  have xs : x=a ∨ x=b := by
    simp only [remaining,Finset.mem_erase,Finset.mem_univ,and_true,not_and_or,not_ne_iff] at xout
    exact xout.symm
  have ys : y=a ∨ y=b := by
    simp only [remaining,Finset.mem_erase,Finset.mem_univ,and_true,not_and_or,not_ne_iff] at yout
    exact yout.symm
  have xx : label x = c := (Finset.mem_filter.mp xc).2
  have yy : label y = c := (Finset.mem_filter.mp yc).2
  rcases xs with rfl | rfl <;> rcases ys with rfl | rfl
  · rfl
  · exact False.elim (different (xx.trans yy.symm))
  · exact False.elim (different (yy.trans xx.symm))
  · rfl

theorem feasibleIff {a b : α} (different : a ≠ b) (label : α → β) (rep : β → α)
    (slots : Finset α) (included : privateSlots label rep ⊆ slots)
    (size : slots.card = (remaining a b).card)
    (repIsInClass : ∀ c, (cls label c).Nonempty → label (rep c) = c) :
    (∃ e : (↥slots) ≃ (↥(remaining a b)),
      ∀ x : ↥slots, x.val ∈ privateSlots label rep → label (e x).val = label x.val) ↔
      label a ≠ label b := by
  constructor
  · rintro ⟨e,respects⟩
    apply differentForTwoDrops label rep repIsInClass different
    intro c
    have privateMem (x : ↥((cls label c).erase (rep c))) : x.val ∈ privateSlots label rep := by
      have h : x.val ∈ privateSlots label rep ∩ cls label c := by
        rw [slotsByClass]
        exact x.property
      exact (Finset.mem_inter.mp h).1
    let prep (x : ↥((cls label c).erase (rep c))) : ↥slots := ⟨x.val,included (privateMem x)⟩
    let place (x : ↥((cls label c).erase (rep c))) : ↥(cls label c ∩ remaining a b) := by
      refine ⟨(e (prep x)).val,Finset.mem_inter.mpr ⟨?_,(e (prep x)).property⟩⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, (respects (prep x) (privateMem x)).trans ?_⟩
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp x.property).2).2
    refine ⟨⟨place,?_⟩⟩
    intro x y same
    have eq : e (prep x) = e (prep y) := Subtype.ext (congrArg (fun z : ↥(cls label c ∩ remaining a b) => z.val) same)
    have sameInput : x.val = y.val := congrArg (fun z : ↥slots => z.val) (e.injective eq)
    exact Subtype.ext sameInput
  · intro colors
    obtain ⟨f,good,one,respects⟩ := classwisePlacement a label rep (remaining a b) repIsInClass
      (noOverdraw_of_labels label colors)
    obtain ⟨e,agree⟩ := extendOnSlots slots (privateSlots label rep) (remaining a b)
      included size f good one
    refine ⟨e,?_⟩
    intro x hx
    rw [agree x hx]
    exact respects x.val hx

end PEqualNP.Outside.L_pcx_544_aux.Flank544

namespace PEqualNP.Outside.L_pcx_544_aux.TwoFlanks544

open LabelClasses544 Flank544

variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]

theorem remainingSize {a b : α} (different : a ≠ b) :
    (remaining a b).card = Fintype.card α - 2 := by
  unfold remaining
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨different.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  omega

theorem slotsContain (label : α → β) (rep : β → α) (c d : β)
    (hc : label (rep c) = c) (hd : label (rep d) = d) :
    privateSlots label rep ⊆ remaining (rep c) (rep d) := by
  intro x hx
  have noSelf : x ≠ rep (label x) := (Finset.mem_filter.mp hx).2
  have nc : x ≠ rep c := by
    intro e
    subst x
    exact noSelf (by rw [hc])
  have nd : x ≠ rep d := by
    intro e
    subst x
    exact noSelf (by rw [hd])
  exact Finset.mem_erase.mpr ⟨nd,Finset.mem_erase.mpr ⟨nc, Finset.mem_univ x⟩⟩

theorem classBankIff (label : α → β) (rep : β → α) (c d : β)
    (cd : c ≠ d) (hc : label (rep c) = c) (hd : label (rep d) = d)
    (allRep : ∀ k, (cls label k).Nonempty → label (rep k) = k)
    {a b : α} (different : a ≠ b) :
    (∃ e : (↥(remaining (rep c) (rep d))) ≃ (↥(remaining a b)),
      ∀ x : ↥(remaining (rep c) (rep d)),
        x.val ∈ privateSlots label rep → label (e x).val = label x.val) ↔
      label a ≠ label b := by
  have cdRep : rep c ≠ rep d := fun eq => cd (hc.symm.trans ((congrArg label eq).trans hd))
  have slotsSize := (remainingSize cdRep).trans (remainingSize different).symm
  exact feasibleIff different label rep _ (slotsContain label rep c d hc hd) slotsSize allRep

end PEqualNP.Outside.L_pcx_544_aux.TwoFlanks544

namespace PEqualNP.Outside.L_pcx_544_aux.Blocks544

variable {M A B : Type} [Fintype M] [DecidableEq M]

def permitted (left : A → M → Prop) (right : B → M → Prop) (X : Finset M) :
    M ⊕ B → M ⊕ A → Prop
  | .inl i, .inl j => i = j ∧ i ∈ X
  | .inl i, .inr a => left a i
  | .inr b, .inl i => right b i
  | .inr _, .inr _ => False

noncomputable def used (p : (M ⊕ B) ≃ (M ⊕ A)) : Finset M := by
  classical
  exact Finset.univ.filter (fun i => p (.inl i) = .inl i)

theorem used_iff (p : (M ⊕ B) ≃ (M ⊕ A)) (i : M) :
    i ∈ used p ↔ p (.inl i) = .inl i := by
  classical
  simp [used]

theorem allUsedMarked {left : A → M → Prop} {right : B → M → Prop} {X : Finset M}
    {p : (M ⊕ B) ≃ (M ⊕ A)} (hp : ∀ r, permitted left right X r (p r)) :
    used p ⊆ X := by
  intro i hi
  have row := hp (.inl i)
  rw [(used_iff p i).mp hi] at row
  exact row.2

theorem reverseAllowed {left : A → M → Prop} {right : B → M → Prop} {X : Finset M}
    {p : (M ⊕ B) ≃ (M ⊕ A)} (hp : ∀ r, permitted left right X r (p r)) :
    ∀ q, permitted right left X q (p.symm q) := by
  intro q
  have row := hp (p.symm q)
  rw [p.apply_symm_apply] at row
  generalize h : p.symm q = r at row ⊢
  cases q <;> cases r
  · exact ⟨row.1.symm, row.1 ▸ row.2⟩
  · exact row
  · exact row
  · exact row

theorem usedReverse (p : (M ⊕ B) ≃ (M ⊕ A)) : used p.symm = used p := by
  ext i
  rw [used_iff, used_iff]
  exact (p.symm_apply_eq).trans eq_comm

theorem leftBank {left : A → M → Prop} {right : B → M → Prop} {X : Finset M}
    {p : (M ⊕ B) ≃ (M ⊕ A)} (hp : ∀ r, permitted left right X r (p r)) :
    ∃ e : A ≃ ↥((used p)ᶜ), ∀ a, left a (e a).val := by
  classical
  have into (i : ↥((used p)ᶜ)) : ∃ a, p (.inl i.val) = .inr a := by
    have hgood := hp (.inl i.val)
    cases value : p (.inl i.val) with
    | inl j =>
      rw [value] at hgood
      have eq : i.val = j := hgood.1
      exact False.elim ((Finset.mem_compl.mp i.property) ((used_iff p i.val).mpr (eq.symm ▸ value)))
    | inr a => exact ⟨a,rfl⟩
  choose slot intoSlot using into
  have one : Function.Injective slot := by
    intro i j eq
    apply Subtype.ext
    have same : p (.inl i.val) = p (.inl j.val) := (intoSlot i).trans (eq ▸ (intoSlot j).symm)
    exact Sum.inl.inj (p.injective same)
  have onto : Function.Surjective slot := by
    intro a
    have h := p.apply_symm_apply (Sum.inr a)
    have good := hp (p.symm (Sum.inr a))
    rw [h] at good
    cases pre : p.symm (Sum.inr a) with
    | inl i =>
      rw [pre] at h
      have saysNo : i ∈ (used p)ᶜ := by
        apply Finset.mem_compl.mpr
        intro yes
        have val := (used_iff p i).mp yes
        rw [h] at val
        cases val
      exact ⟨⟨i,saysNo⟩,Sum.inr.inj ((intoSlot ⟨i,saysNo⟩).symm.trans h)⟩
    | inr b =>
      rw [pre] at good
      exact False.elim good
  let way : (↥((used p)ᶜ)) ≃ A := Equiv.ofBijective slot ⟨one,onto⟩
  refine ⟨way.symm,?_⟩
  intro a
  have row := hp (.inl (way.symm a).val)
  have eq : slot (way.symm a) = a := way.apply_symm_apply a
  rw [intoSlot (way.symm a),eq] at row
  exact row

theorem bothBanks {left : A → M → Prop} {right : B → M → Prop} {X : Finset M}
    {p : (M ⊕ B) ≃ (M ⊕ A)} (hp : ∀ r, permitted left right X r (p r)) :
    (∃ e : A ≃ ↥((used p)ᶜ), ∀ a, left a (e a).val) ∧
    (∃ e : B ≃ ↥((used p)ᶜ), ∀ b, right b (e b).val) := by
  refine ⟨leftBank hp,?_⟩
  have rev := leftBank (reverseAllowed hp)
  rw [usedReverse] at rev
  exact rev

theorem makeBanks {left : A → M → Prop} {right : B → M → Prop} {X T : Finset M}
    (chosen : T ⊆ X) (a : A ≃ ↥(Tᶜ)) (aFits : ∀ x, left x (a x).val)
    (b : B ≃ ↥(Tᶜ)) (bFits : ∀ x, right x (b x).val) :
    ∃ p : (M ⊕ B) ≃ (M ⊕ A), ∀ r, permitted left right X r (p r) := by
  classical
  let forward : M ⊕ B → M ⊕ A := fun r =>
    match r with
    | .inl i => if hi : i ∈ T then .inl i else .inr (a.symm ⟨i,Finset.mem_compl.mpr hi⟩)
    | .inr j => .inl (b j).val
  let inv : M ⊕ A → M ⊕ B := fun q =>
    match q with
    | .inl i => if hi : i ∈ T then .inl i else .inr (b.symm ⟨i,Finset.mem_compl.mpr hi⟩)
    | .inr j => .inl (a j).val
  have aNo (j : A) : (a j).val ∉ T := Finset.mem_compl.mp (a j).property
  have bNo (j : B) : (b j).val ∉ T := Finset.mem_compl.mp (b j).property
  have il : Function.LeftInverse inv forward := by
    intro r
    cases r with
    | inl i =>
      by_cases h : i ∈ T
      · simp [forward,inv,h]
      · simp [forward,inv,h]
    | inr j =>
      simp [forward,inv,bNo]
  have ir : Function.RightInverse inv forward := by
    intro q
    cases q with
    | inl i =>
      by_cases h : i ∈ T
      · simp [forward,inv,h]
      · simp [forward,inv,h]
    | inr j =>
      simp [forward,inv,aNo]
  refine ⟨⟨forward,inv,il,ir⟩,?_⟩
  intro r
  change permitted left right X r (forward r)
  cases r with
  | inl i =>
    by_cases hi : i ∈ T
    · simp only [forward,dite_eq_left hi]
      exact ⟨rfl,chosen hi⟩
    · simp only [forward,dite_eq_right hi,permitted]
      have cond := aFits (a.symm ⟨i,Finset.mem_compl.mpr hi⟩)
      rw [a.apply_symm_apply] at cond
      exact cond
  | inr j => exact bFits j

end PEqualNP.Outside.L_pcx_544_aux.Blocks544

namespace PEqualNP.Outside.L_pcx_544_aux.DoubleLabel544

open LabelClasses544 Flank544 TwoFlanks544
open scoped Finset Classical

def active {m : Nat} (G : SimpleGraph (Fin m)) (i : Fin m) : Prop := ∃ j, G.Adj i j

noncomputable def representative {m : Nat} (label : Fin m → Fin m) (base : Fin m) (k : Fin m) :
    Fin m := by
  classical
  exact if h : (cls label k).Nonempty then h.choose else base

theorem representative_spec {m : Nat} (label : Fin m → Fin m) (base k : Fin m)
    (h : (cls label k).Nonempty) : label (representative label base k) = k := by
  classical
  have hm := h.choose_spec
  unfold representative
  rw [dite_eq_left h]
  exact (Finset.mem_filter.mp hm).2

theorem representative_value {m : Nat} (label : Fin m → Fin m) (base i : Fin m) :
    label (representative label base (label i)) = label i := by
  apply representative_spec
  exact ⟨i,by simp [cls]⟩

theorem complementPair {m : Nat} (i j : Fin m) :
    ({i,j} : Finset (Fin m))ᶜ = remaining i j := by
  ext k
  simp [remaining,and_comm]

theorem criterion {m : Nat} (G : SimpleGraph (Fin m)) (a b : Fin m → Fin m)
    (shape : ∀ i j, active G i → active G j → (G.Adj i j ↔ a i ≠ a j ∧ b i ≠ b j))
    {u v : Fin m} (edge : G.Adj u v) (X : Finset (Fin m)) :
    let ra := representative a u
    let rb := representative b u
    let As := remaining (ra (a u)) (ra (a v))
    let Bs := remaining (rb (b u)) (rb (b v))
    let left := fun (slot : ↥As) i => slot.val ∈ privateSlots a ra → a i = a slot.val
    let right := fun (slot : ↥Bs) i => slot.val ∈ privateSlots b rb → b i = b slot.val
    (∃ p : (Fin m ⊕ ↥Bs) ≃ (Fin m ⊕ ↥As), ∀ r,
        Blocks544.permitted left right (X.filter (active G)) r (p r)) ↔
      ∃ i ∈ X, ∃ j ∈ X, G.Adj i j := by
  classical
  dsimp only
  let ra := representative a u
  let rb := representative b u
  let As := remaining (ra (a u)) (ra (a v))
  let Bs := remaining (rb (b u)) (rb (b v))
  let left := fun (slot : ↥As) i => slot.val ∈ privateSlots a ra → a i = a slot.val
  let right := fun (slot : ↥Bs) i => slot.val ∈ privateSlots b rb → b i = b slot.val
  let Y := X.filter (active G)
  change (∃ p : (Fin m ⊕ ↥Bs) ≃ (Fin m ⊕ ↥As), ∀ r, Blocks544.permitted left right Y r (p r)) ↔ _
  have different := (shape u v ⟨v,edge⟩ ⟨u,edge.symm⟩).mp edge
  have ha (i : Fin m) : a (ra (a i)) = a i := representative_value _ _ _
  have hb (i : Fin m) : b (rb (b i)) = b i := representative_value _ _ _
  have Asize : As.card = m - 2 := by
    simpa using (remainingSize (a := ra (a u)) (b := ra (a v))
      (fun eq => different.1 (by simpa only [ha] using congrArg a eq)))
  have bankA {i j : Fin m} (ne : i ≠ j) :
      (∃ e : ↥As ≃ ↥(remaining i j), ∀ s, left s (e s).val) ↔ a i ≠ a j :=
    classBankIff a ra (a u) (a v) different.1 (ha u) (ha v) (representative_spec a u) ne
  have bankB {i j : Fin m} (ne : i ≠ j) :
      (∃ e : ↥Bs ≃ ↥(remaining i j), ∀ s, right s (e s).val) ↔ b i ≠ b j :=
    classBankIff b rb (b u) (b v) different.2 (hb u) (hb v) (representative_spec b u) ne
  constructor
  · rintro ⟨p,hp⟩
    let T := Blocks544.used p
    have ht : T ⊆ Y := Blocks544.allUsedMarked hp
    have bs := Blocks544.bothBanks hp
    change (∃ e : ↥As ≃ ↥Tᶜ, ∀ s, left s (e s).val) ∧
      (∃ e : ↥Bs ≃ ↥Tᶜ, ∀ s, right s (e s).val) at bs
    obtain ⟨e,_⟩ := bs.1
    have equal : As.card = m - T.card := by simpa using Fintype.card_congr e
    have minM : 2 ≤ m := by
      have uv := edge.ne
      have lu := u.isLt
      have lv := v.isLt
      have neq : u.val ≠ v.val := fun e => uv (Fin.ext e)
      omega
    have bound : T.card ≤ m := by simpa using T.card_le_univ
    have tcard : T.card = 2 := by omega
    obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp tcard
    have hi : i ∈ Y := ht (by simp [eq])
    have hj : j ∈ Y := ht (by simp [eq])
    have heq : Tᶜ = remaining i j := eq ▸ complementPair i j
    rw [heq] at bs
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    exact ⟨i,hi'.1,j,hj'.1,(shape i j hi'.2 hj'.2).mpr
      ⟨(bankA ne).mp bs.1,(bankB ne).mp bs.2⟩⟩
  · rintro ⟨i,hi,j,hj,h⟩
    have hai : active G i := ⟨j,h⟩
    have haj : active G j := ⟨i,h.symm⟩
    have labels := (shape i j hai haj).mp h
    have ba := (bankA h.ne).mpr labels.1
    have bb := (bankB h.ne).mpr labels.2
    rw [← complementPair] at ba bb
    obtain ⟨ea,fa⟩ := ba
    obtain ⟨eb,fb⟩ := bb
    have sub : ({i,j} : Finset (Fin m)) ⊆ Y := by
      intro k hk
      rcases Finset.mem_insert.mp hk with same | rest
      · subst k
        exact Finset.mem_filter.mpr ⟨hi,hai⟩
      · have same := Finset.mem_singleton.mp rest
        subst k
        exact Finset.mem_filter.mpr ⟨hj,haj⟩
    exact Blocks544.makeBanks sub ea fa eb fb

end PEqualNP.Outside.L_pcx_544_aux.DoubleLabel544

namespace PEqualNP.Outside.L_pcx_544_aux.LabelsNec544

open HallCuts544 OneCut544 Deletion544 DoubleLabel544 PairComplete544
open scoped Classical

theorem labels {m n : Nat} (R : Fin n → Fin n → Prop) (c : Fin m → Fin n)
    (usable : Fin m → Prop)
    (canUse : ∀ i, usable i → ∃ y, separates R (c i) y)
    (bound : ∀ S, deficiency R S ≤ 2) :
    ∃ a : Fin m → Fin m, ∀ i j, usable i → usable j →
      (separates R (c i) (c j) ↔ a i ≠ a j) := by
  let rel (i j : Fin m) := i = j ∨ usable i ∧ usable j ∧ dependence R (c i) (c j)
  have refl (i : Fin m) : rel i i := .inl rfl
  have symm {i j : Fin m} : rel i j → rel j i := by
    rintro (eq | ⟨ui,uj,(eq | ⟨S,d,h1,h2⟩)⟩)
    · exact .inl eq.symm
    · exact .inr ⟨uj,ui,.inl eq.symm⟩
    · exact .inr ⟨uj,ui,.inr ⟨S,d,h2,h1⟩⟩
  have trans {i j k : Fin m} : rel i j → rel j k → rel i k := by
    rintro (rfl | ⟨ui,uj,hij⟩) hjk
    · exact hjk
    rcases hjk with rfl | ⟨_,uk,hjk⟩
    · exact .inr ⟨ui,uj,hij⟩
    · exact .inr ⟨ui,uk,dependenceTrans bound (canUse j uj) hij hjk⟩
  let cls (i : Fin m) := Finset.univ.filter (rel i)
  have memCls {i j : Fin m} : j ∈ cls i ↔ rel i j := by simp [cls]
  have clsNE (i : Fin m) : (cls i).Nonempty := ⟨i,memCls.mpr (refl i)⟩
  let a (i : Fin m) := (cls i).min' (clsNE i)
  have has (i : Fin m) : rel i (a i) := memCls.mp (Finset.min'_mem _ _)
  have equiv (i j : Fin m) : a i = a j ↔ rel i j := by
    constructor
    · intro eq
      exact trans (has i) (symm (eq.symm ▸ has j))
    · intro hij
      have eq : cls i = cls j := by
        ext k
        rw [memCls,memCls]
        exact ⟨fun h => trans (symm hij) h,fun h => trans hij h⟩
      unfold a
      congr
  refine ⟨a,?_⟩
  intro i j ui uj
  have d : dependence R (c i) (c j) ↔ rel i j := by
    refine ⟨fun h => .inr ⟨ui,uj,h⟩,?_⟩
    rintro (rfl | ⟨_,_,h⟩)
    · exact .inl rfl
    · exact h
  rw [ne_eq,equiv,← d,dependenceIff R (c i) (c j) bound (canUse i ui) (canUse j uj),not_not]

theorem shape {m n : Nat} {G : SimpleGraph (Fin m)} {pos : Fin m → Fin n × Fin n}
    {F H : Finset (Fin n × Fin n)} (h : PairFacts544.fitsPairs G pos F H) (inj : Function.Injective pos)
    (rowTight : ∃ S, deficiency (base F H) S = 2)
    (rowBound : ∀ S, deficiency (base F H) S ≤ 2)
    (colBound : ∀ S, deficiency (fun r l => base F H l r) S ≤ 2) :
    ∃ a b : Fin m → Fin m, ∀ i j, active G i → active G j →
      (G.Adj i j ↔ a i ≠ a j ∧ b i ≠ b j) := by
  have near (i : Fin m) (ha : active G i) := sepOfEdge h inj ha.choose_spec
  have usableL (i : Fin m) (ha : active G i) : ∃ y, separates (base F H) (pos i).1 y :=
    ⟨(pos ha.choose).1,(near i ha).2.2.1⟩
  have usableR (i : Fin m) (ha : active G i) :
      ∃ y, separates (fun r l => base F H l r) (pos i).2 y :=
    ⟨(pos ha.choose).2,(near i ha).2.2.2⟩
  obtain ⟨a,ha⟩ := labels (base F H) (fun i => (pos i).1) (active G) usableL rowBound
  obtain ⟨b,hb⟩ := labels (fun r l => base F H l r) (fun i => (pos i).2) (active G) usableR colBound
  refine ⟨a,b,?_⟩
  intro i j ui uj
  exact (edgeIff h inj rowTight colBound (near i ui).1 (near j uj).1).trans
    (and_congr (ha i j ui uj) (hb i j ui uj))

end PEqualNP.Outside.L_pcx_544_aux.LabelsNec544

namespace PEqualNP.Outside.L_pcx_544_aux.Bipartite544

abbrev Addr (m : Nat) := Option (Fin m ⊕ Fin m)

def low {m : Nat} (i : Fin m) : Addr m := some (.inl i)
def high {m : Nat} (i : Fin m) : Addr m := some (.inr i)

def back {m : Nat} (G : SimpleGraph (Fin m)) (c : Fin m → Bool) : Addr m → Addr m → Prop
  | none, some (.inl j) => c j = false
  | some (.inl i), some (.inl j) => i = j
  | some (.inr i), some (.inr j) => i = j
  | some (.inr i), some (.inl j) => c i = false ∧ c j = true ∧ G.Adj i j
  | some (.inr i), none => c i = true
  | _, _ => False

def marked {m : Nat} (X : Finset (Fin m)) (a b : Addr m) : Prop :=
  ∃ i ∈ X, a = low i ∧ b = high i

def allowed {m : Nat} (G : SimpleGraph (Fin m)) (c : Fin m → Bool)
    (X : Finset (Fin m)) (a b : Addr m) : Prop :=
  back G c a b ∨ marked X a b

theorem start {m : Nat} {G : SimpleGraph (Fin m)} {c : Fin m → Bool}
    {X : Finset (Fin m)} {b : Addr m} (h : allowed G c X none b) :
    ∃ i, b = low i ∧ c i = false := by
  rcases h with h | ⟨i,hi,im,eq⟩
  · cases b with
    | none => simp [back] at h
    | some s =>
      cases s with
      | inl i => exact ⟨i,rfl,h⟩
      | inr i => simp [back] at h
  · simp [low] at im

theorem takeMark {m : Nat} {G : SimpleGraph (Fin m)} {c : Fin m → Bool}
    {X : Finset (Fin m)} {i : Fin m} {b : Addr m}
    (h : allowed G c X (low i) b) (next : b ≠ low i) :
    i ∈ X ∧ b = high i := by
  rcases h with h | ⟨j,jx,eq,changeTo⟩
  · cases b with
    | none => simp [back,low] at h
    | some s =>
      cases s with
      | inl j =>
        have he : i = j := h
        subst j
        exact False.elim (next rfl)
      | inr j => simp [back,low] at h
  · have same : i = j := by simpa [low] using eq
    subst j
    exact ⟨jx,changeTo⟩

theorem jump {m : Nat} {G : SimpleGraph (Fin m)} {c : Fin m → Bool}
    {X : Finset (Fin m)} {i : Fin m} {b : Addr m}
    (d : c i = false) (next : b ≠ high i) (h : allowed G c X (high i) b) :
    ∃ j, b = low j ∧ c j = true ∧ G.Adj i j := by
  rcases h with h | ⟨j,_,bad,_⟩
  · cases b with
    | none =>
      have yes : c i = true := h
      cases d.symm.trans yes
    | some s =>
      cases s with
      | inl j => exact ⟨j,rfl,h.2⟩
      | inr j =>
        have same : i = j := h
        subst j
        exact False.elim (next rfl)
  · simp [high,low] at bad

theorem pairOfPerm {m : Nat} {G : SimpleGraph (Fin m)} {c : Fin m → Bool}
    {X : Finset (Fin m)} (p : Equiv.Perm (Addr m))
    (hp : ∀ r, allowed G c X r (p r)) :
    ∃ i ∈ X, ∃ j ∈ X, G.Adj i j := by
  obtain ⟨i,first,pol⟩ := start (hp none)
  have moveLow (r : Addr m) (j : Fin m) (pre : p r = low j) (ne : r ≠ low j) :
      j ∈ X ∧ p (low j) = high j := by
    apply takeMark (hp _)
    intro fixed
    exact ne (p.injective (pre.trans fixed.symm))
  obtain ⟨ix,second⟩ := moveLow none i first (by simp [low])
  have moveHigh : p (high i) ≠ high i := by
    intro fixed
    have same : low i = high i := p.injective (second.trans fixed.symm)
    simp [low,high] at same
  obtain ⟨j,third,_,edge⟩ := jump pol moveHigh (hp (high i))
  obtain ⟨jx,_⟩ := moveLow (high i) j third (by simp [low,high])
  exact ⟨i,ix,j,jx,edge⟩

theorem permOfOrderedPair {m : Nat} {G : SimpleGraph (Fin m)} {c : Fin m → Bool}
    {X : Finset (Fin m)} {i j : Fin m} (ix : i ∈ X) (jx : j ∈ X)
    (edge : G.Adj i j) (ic : c i = false) (jc : c j = true) :
    ∃ p : Equiv.Perm (Addr m), ∀ r, allowed G c X r (p r) := by
  let l : List (Addr m) := [none,low i,high i,low j,high j]
  have nij : i ≠ j := edge.ne
  have nd : l.Nodup := by simp [l,low,high,nij]
  refine ⟨l.formPerm,?_⟩
  intro r
  have e0 : l.formPerm none = low i := l.formPerm_apply_lt_getElem nd 0 (by simp [l])
  have e1 : l.formPerm (low i) = high i := l.formPerm_apply_lt_getElem nd 1 (by simp [l])
  have e2 : l.formPerm (high i) = low j := l.formPerm_apply_lt_getElem nd 2 (by simp [l])
  have e3 : l.formPerm (low j) = high j := l.formPerm_apply_lt_getElem nd 3 (by simp [l])
  have e4 : l.formPerm (high j) = none := List.formPerm_cons_concat_apply_last none (high j) [low i,high i,low j]
  by_cases inside : r ∈ l
  · simp only [l,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl
    · rw [e0]
      exact .inl ic
    · rw [e1]
      exact .inr ⟨i,ix,rfl,rfl⟩
    · rw [e2]
      exact .inl ⟨ic,jc,edge⟩
    · rw [e3]
      exact .inr ⟨j,jx,rfl,rfl⟩
    · rw [e4]
      exact .inl jc
  · rw [List.formPerm_apply_of_notMem inside]
    left
    cases r with
    | none => exact False.elim (inside (by simp [l]))
    | some s => cases s <;> exact rfl

theorem detector {m : Nat} (G : SimpleGraph (Fin m)) (c : Fin m → Bool)
    (bip : ∀ i j, G.Adj i j → c i ≠ c j) (X : Finset (Fin m)) :
    (∃ p : Equiv.Perm (Addr m), ∀ r, allowed G c X r (p r)) ↔
      ∃ i ∈ X, ∃ j ∈ X, G.Adj i j := by
  constructor
  · rintro ⟨p,hp⟩
    exact pairOfPerm p hp
  · rintro ⟨i,ix,j,jx,edge⟩
    have different := bip i j edge
    cases ic : c i <;> cases jc : c j
    · exact False.elim (different (ic.trans jc.symm))
    · exact permOfOrderedPair ix jx edge ic jc
    · exact permOfOrderedPair jx ix edge.symm jc ic
    · exact False.elim (different (ic.trans jc.symm))

end PEqualNP.Outside.L_pcx_544_aux.Bipartite544

namespace PEqualNP.Outside.L_pcx_544_aux.Encode544

open Bipartite544

noncomputable def index (m : Nat) : Addr m ≃ Fin (2*m+1) :=
  Fintype.equivFinOfCardEq (by simp [Addr]; omega)

def markPos {m : Nat} {n : Nat} (e : Addr m ≃ Fin n) (i : Fin m) : Fin n × Fin n :=
  (e (low i),e (high i))

noncomputable def background {m n : Nat} (G : SimpleGraph (Fin m)) (c : Fin m → Bool)
    (e : Addr m ≃ Fin n) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun xy => back G c (e.symm xy.1) (e.symm xy.2))

theorem disjointMarks {m n : Nat} (G : SimpleGraph (Fin m)) (c : Fin m → Bool)
    (e : Addr m ≃ Fin n) :
    Disjoint (background G c e) (Finset.univ.image (markPos e)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz mark
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mark
  have h : back G c (low i) (high i) := by
    simpa only [background,Finset.mem_filter,Finset.mem_univ,true_and,markPos,
      Equiv.symm_apply_apply] using hz
  exact h

theorem edgeEncoding {m n : Nat} (G : SimpleGraph (Fin m)) (c : Fin m → Bool)
    (e : Addr m ≃ Fin n) (X : Finset (Fin m)) (r s : Fin n) :
    (r,s) ∈ background G c e ∪ X.image (markPos e) ↔
      allowed G c X (e.symm r) (e.symm s) := by
  classical
  simp only [Finset.mem_union,allowed,background,Finset.mem_filter,Finset.mem_univ,true_and]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
    refine ⟨i,hi,?_,?_⟩
    · have known := congrArg Prod.fst eq
      exact (e.symm_apply_eq.mpr known.symm)
    · have known := congrArg Prod.snd eq
      exact (e.symm_apply_eq.mpr known.symm)
  · rintro ⟨i,hi,row,col⟩
    apply Finset.mem_image.mpr
    refine ⟨i,hi,Prod.ext ?_ ?_⟩
    · exact (e.symm_apply_eq.mp row).symm
    · exact (e.symm_apply_eq.mp col).symm

theorem matchingEncoding {m n : Nat} (G : SimpleGraph (Fin m)) (c : Fin m → Bool)
    (e : Addr m ≃ Fin n) (X : Finset (Fin m)) :
    (∃ p : Equiv.Perm (Fin n), ∀ r,
      (r,p r) ∈ ((background G c e ∪ X.image (markPos e)) ∩ Finset.univ)) ↔
    (∃ p : Equiv.Perm (Addr m), ∀ r, allowed G c X r (p r)) := by
  classical
  constructor
  · rintro ⟨q,hq⟩
    let p : Equiv.Perm (Addr m) := (e.trans q).trans e.symm
    refine ⟨p,?_⟩
    intro r
    have value := (edgeEncoding G c e X (e r) (q (e r))).mp (Finset.mem_inter.mp (hq (e r))).1
    simpa only [p,Equiv.trans_apply,Equiv.symm_apply_apply] using value
  · rintro ⟨p,hp⟩
    let q : Equiv.Perm (Fin n) := (e.symm.trans p).trans e
    refine ⟨q,?_⟩
    intro r
    apply Finset.mem_inter.mpr
    refine ⟨(edgeEncoding G c e X r (q r)).mpr ?_,Finset.mem_univ _⟩
    simpa only [q,Equiv.trans_apply,Equiv.symm_apply_apply] using hp (e.symm r)

theorem bipartiteFits (m : Nat) (G : SimpleGraph (Fin m))
    (existsColor : ∃ c : Fin m → Bool, ∀ i j, G.Adj i j → c i ≠ c j) :
    ∃ pos : Fin m → Fin (2*m+1) × Fin (2*m+1),
      Function.Injective (fun i => (pos i).1) ∧ Function.Injective (fun i => (pos i).2) ∧
      ∃ F H : Finset (Fin (2*m+1) × Fin (2*m+1)), Disjoint F (Finset.univ.image pos) ∧
      ∀ X : Finset (Fin m),
        ((∃ p : Equiv.Perm (Fin (2*m+1)), ∀ r, (r,p r) ∈ ((F ∪ X.image pos) ∩ H)) ↔
          ∃ i ∈ X, ∃ j ∈ X, G.Adj i j) := by
  classical
  obtain ⟨c,hc⟩ := existsColor
  let e := index m
  refine ⟨markPos e,?_,?_,background G c e,Finset.univ,disjointMarks G c e,?_⟩
  · intro i j eq
    have same : low i = low j := e.injective eq
    simpa [low] using same
  · intro i j eq
    have same : high i = high j := e.injective eq
    simpa [high] using same
  · intro X
    exact (matchingEncoding G c e X).trans (detector G c hc X)

end PEqualNP.Outside.L_pcx_544_aux.Encode544

namespace PEqualNP.Outside.L_pcx_544_aux.Padding544

variable {R C : Type}

def permitted (allowed : R → C → Prop) : R ⊕ Fin 3 → C ⊕ Fin 3 → Prop
  | .inl r, .inl c => allowed r c
  | .inr i, .inr j => i=j
  | _, _ => False

theorem matchesIff (allowed : R → C → Prop) :
    (∃ p : (R ⊕ Fin 3) ≃ (C ⊕ Fin 3), ∀ r, permitted allowed r (p r)) ↔
    (∃ p : R ≃ C, ∀ r, allowed r (p r)) := by
  constructor
  · rintro ⟨p,hp⟩
    have row (r : R) : ∃ c : C, p (.inl r) = .inl c := by
      have known := hp (.inl r)
      cases h : p (.inl r) with
      | inl c => exact ⟨c,rfl⟩
      | inr i =>
        rw [h] at known
        exact False.elim known
    choose col col_eq using row
    have inj : Function.Injective col := by
      intro i j eq
      apply Sum.inl.inj (α := R) (β := Fin 3)
      apply p.injective
      exact (col_eq i).trans ((congrArg Sum.inl eq).trans (col_eq j).symm)
    have surj : Function.Surjective col := by
      intro c
      have h := p.apply_symm_apply (Sum.inl c)
      have known := hp (p.symm (Sum.inl c))
      rw [h] at known
      cases loc : p.symm (.inl c) with
      | inl r =>
        rw [loc] at h
        exact ⟨r,Sum.inl.inj ((col_eq r).symm.trans h)⟩
      | inr i =>
        rw [loc] at known
        exact False.elim known
    refine ⟨Equiv.ofBijective col ⟨inj,surj⟩,?_⟩
    intro r
    have known := hp (.inl r)
    rw [col_eq r] at known
    exact known
  · rintro ⟨p,hp⟩
    refine ⟨Equiv.sumCongr p (Equiv.refl (Fin 3)),?_⟩
    rintro (r|i)
    · exact hp r
    · rfl

end PEqualNP.Outside.L_pcx_544_aux.Padding544

namespace PEqualNP.Outside.L_pcx_544_aux.PaddedEncode544

open scoped Classical

variable {M A B : Type} [Fintype M] [DecidableEq M] {n : Nat}

def rowMark (i : M) : (M ⊕ B) ⊕ Fin 3 := .inl (.inl i)
def colMark (i : M) : (M ⊕ A) ⊕ Fin 3 := .inl (.inl i)

def markPos (er : ((M ⊕ B) ⊕ Fin 3) ≃ Fin n) (ec : ((M ⊕ A) ⊕ Fin 3) ≃ Fin n)
    (i : M) : Fin n × Fin n := (er (rowMark i),ec (colMark i))

noncomputable def allowedSet (left : A → M → Prop) (right : B → M → Prop) (X : Finset M)
    (er : ((M ⊕ B) ⊕ Fin 3) ≃ Fin n) (ec : ((M ⊕ A) ⊕ Fin 3) ≃ Fin n) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun z =>
    Padding544.permitted (Blocks544.permitted left right X) (er.symm z.1) (ec.symm z.2))

theorem rawSplit (left : A → M → Prop) (right : B → M → Prop) (active : M → Prop)
    (X : Finset M) (r : (M ⊕ B) ⊕ Fin 3) (c : (M ⊕ A) ⊕ Fin 3) :
    (Padding544.permitted (Blocks544.permitted left right ∅) r c ∨
      ∃ i ∈ X, r = rowMark i ∧ c = colMark i) ∧
      Padding544.permitted (Blocks544.permitted left right (Finset.univ.filter active)) r c ↔
    Padding544.permitted (Blocks544.permitted left right (X.filter active)) r c := by
  rcases r with (r|r)
  · rcases r with (r|r)
    · rcases c with (c|c)
      · rcases c with (c|c)
        · simp [Padding544.permitted, Blocks544.permitted, rowMark, colMark]
          grind
        · simp [Padding544.permitted, Blocks544.permitted, rowMark, colMark]
      · simp [Padding544.permitted, Blocks544.permitted]
    · rcases c with (c|c)
      · rcases c with (c|c) <;>
          simp [Padding544.permitted, Blocks544.permitted, rowMark, colMark]
      · simp [Padding544.permitted, Blocks544.permitted]
  · rcases c with (c|c) <;>
      simp [Padding544.permitted, Blocks544.permitted, rowMark]

theorem imageMark (er : ((M ⊕ B) ⊕ Fin 3) ≃ Fin n) (ec : ((M ⊕ A) ⊕ Fin 3) ≃ Fin n)
    (X : Finset M) (r c : Fin n) :
    (r,c) ∈ X.image (markPos er ec) ↔ ∃ i ∈ X, er.symm r = rowMark i ∧ ec.symm c = colMark i := by
  constructor
  · intro h
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
    refine ⟨i,hi,er.symm_apply_eq.mpr ?_,ec.symm_apply_eq.mpr ?_⟩
    · exact (congrArg Prod.fst eq).symm
    · exact (congrArg Prod.snd eq).symm
  · rintro ⟨i,hi,hr,hc⟩
    exact Finset.mem_image.mpr ⟨i,hi,Prod.ext (er.symm_apply_eq.mp hr).symm (ec.symm_apply_eq.mp hc).symm⟩

theorem disjointMarks (left : A → M → Prop) (right : B → M → Prop)
    (er : ((M ⊕ B) ⊕ Fin 3) ≃ Fin n) (ec : ((M ⊕ A) ⊕ Fin 3) ≃ Fin n) :
    Disjoint (allowedSet left right ∅ er ec) (Finset.univ.image (markPos er ec)) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨r,c⟩ hbg hm
  obtain ⟨i,_,hr,hc⟩ := (imageMark er ec Finset.univ r c).mp hm
  simpa [allowedSet,hr,hc,rowMark,colMark,Padding544.permitted,Blocks544.permitted] using hbg

theorem edgeEncoding (left : A → M → Prop) (right : B → M → Prop) (active : M → Prop)
    (er : ((M ⊕ B) ⊕ Fin 3) ≃ Fin n) (ec : ((M ⊕ A) ⊕ Fin 3) ≃ Fin n)
    (X : Finset M) (r c : Fin n) :
    (r,c) ∈ ((allowedSet left right ∅ er ec ∪ X.image (markPos er ec)) ∩
      allowedSet left right (Finset.univ.filter active) er ec) ↔
      Padding544.permitted (Blocks544.permitted left right (X.filter active)) (er.symm r) (ec.symm c) := by
  simp only [Finset.mem_inter,Finset.mem_union,allowedSet,Finset.mem_filter,Finset.mem_univ,true_and,imageMark]
  exact rawSplit left right active X _ _

theorem matchingEncoding (left : A → M → Prop) (right : B → M → Prop) (active : M → Prop)
    (er : ((M ⊕ B) ⊕ Fin 3) ≃ Fin n) (ec : ((M ⊕ A) ⊕ Fin 3) ≃ Fin n) (X : Finset M) :
    (∃ p : Equiv.Perm (Fin n), ∀ r,
      (r,p r) ∈ ((allowedSet left right ∅ er ec ∪ X.image (markPos er ec)) ∩
        allowedSet left right (Finset.univ.filter active) er ec)) ↔
    (∃ p : (M ⊕ B) ≃ (M ⊕ A), ∀ r,
      Blocks544.permitted left right (X.filter active) r (p r)) := by
  rw [← Padding544.matchesIff]
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨(er.trans p).trans ec.symm,?_⟩
    intro r
    have h := (edgeEncoding left right active er ec X (er r) (p (er r))).mp (hp (er r))
    simpa only [Equiv.symm_apply_apply,Equiv.trans_apply] using h
  · rintro ⟨p,hp⟩
    refine ⟨(er.symm.trans p).trans ec,?_⟩
    intro r
    apply (edgeEncoding left right active er ec X r _).mpr
    simpa only [Equiv.symm_apply_apply,Equiv.trans_apply] using hp (er.symm r)

end PEqualNP.Outside.L_pcx_544_aux.PaddedEncode544

namespace PEqualNP.Outside.L_pcx_544_aux.Sufficiency544

open LabelClasses544 Flank544 TwoFlanks544 DoubleLabel544 PaddedEncode544
open scoped Classical

def shape {m : Nat} (G : SimpleGraph (Fin m)) : Prop :=
  (∃ c : Fin m → Bool, ∀ i j, G.Adj i j → c i ≠ c j) ∨
  (∃ a b : Fin m → Fin m, ∀ i j, active G i → active G j →
    (G.Adj i j ↔ a i ≠ a j ∧ b i ≠ b j))

theorem sufficient {m : Nat} (G : SimpleGraph (Fin m)) (hshape : shape G) :
    ∃ pos : Fin m → Fin (2*m+1) × Fin (2*m+1),
      Function.Injective (fun i => (pos i).1) ∧ Function.Injective (fun i => (pos i).2) ∧
      ∃ F H : Finset (Fin (2*m+1) × Fin (2*m+1)), Disjoint F (Finset.univ.image pos) ∧
      ∀ X : Finset (Fin m),
        ((∃ p : Equiv.Perm (Fin (2*m+1)), ∀ r, (r,p r) ∈ ((F ∪ X.image pos) ∩ H)) ↔
          ∃ i ∈ X, ∃ j ∈ X, G.Adj i j) := by
  rcases hshape with colored | ⟨a,b,labels⟩
  · exact Encode544.bipartiteFits m G colored
  by_cases someEdge : ∃ u v, G.Adj u v
  · obtain ⟨u,v,h⟩ := someEdge
    let ra := representative a u
    let rb := representative b u
    let As := remaining (ra (a u)) (ra (a v))
    let Bs := remaining (rb (b u)) (rb (b v))
    let left := fun (slot : ↥As) i => slot.val ∈ privateSlots a ra → a i = a slot.val
    let right := fun (slot : ↥Bs) i => slot.val ∈ privateSlots b rb → b i = b slot.val
    have different := (labels u v ⟨v,h⟩ ⟨u,h.symm⟩).mp h
    have minM : 2 ≤ m := by
      have lu := u.isLt
      have lv := v.isLt
      have neq : u.val ≠ v.val := fun e => h.ne (Fin.ext e)
      omega
    have aSize : As.card = m - 2 := by
      apply (remainingSize ?_).trans (by rw [Fintype.card_fin])
      intro eq
      exact different.1 (by simpa only [ra,representative_value] using congrArg a eq)
    have bSize : Bs.card = m - 2 := by
      apply (remainingSize ?_).trans (by rw [Fintype.card_fin])
      intro eq
      exact different.2 (by simpa only [rb,representative_value] using congrArg b eq)
    let er : ((Fin m ⊕ ↥Bs) ⊕ Fin 3) ≃ Fin (2*m+1) :=
      Fintype.equivFinOfCardEq (by simp [bSize]; omega)
    let ec : ((Fin m ⊕ ↥As) ⊕ Fin 3) ≃ Fin (2*m+1) :=
      Fintype.equivFinOfCardEq (by simp [aSize]; omega)
    refine ⟨markPos er ec,?_,?_, allowedSet left right ∅ er ec,
      allowedSet left right (Finset.univ.filter (active G)) er ec,
      disjointMarks left right er ec,?_⟩
    · intro i j eq
      exact Sum.inl.inj (Sum.inl.inj (er.injective eq))
    · intro i j eq
      exact Sum.inl.inj (Sum.inl.inj (ec.injective eq))
    · intro X
      exact (matchingEncoding left right (active G) er ec X).trans (criterion G a b labels h X)
  · exact Encode544.bipartiteFits m G
      ⟨fun _ => false, fun i j h => (someEdge ⟨i,j,h⟩).elim⟩

end PEqualNP.Outside.L_pcx_544_aux.Sufficiency544

namespace PEqualNP.Outside.L_pcx_544_aux.Necessity544

open PairFacts544 Deficiency544 MaxDeficiency544 HallCuts544 HallDummy544 OneCut544
open scoped Classical

theorem transposeBound {n : Nat} (E : Finset (Fin n × Fin n)) {s : Finset (Fin n × Fin n)}
    (sub : s ⊆ E) (work : isPartial s) (S : Finset (Fin n)) :
    deficiency (fun r l => (l,r) ∈ E) S ≤ (n : ℤ) - s.card := by
  let sw : Fin n × Fin n → Fin n × Fin n := Prod.swap
  have inj : Function.Injective sw := fun x y eq =>
    Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)
  have hsub : s.image sw ⊆ E.image sw := Finset.image_subset_image sub
  have hw : isPartial (s.image sw) := by
    intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rcases eq with fst | snd
    · exact congrArg sw (work a ha b hb (.inr fst))
    · exact congrArg sw (work a ha b hb (.inl snd))
  have edge (x y : Fin n) : (x,y) ∈ E.image sw ↔ (y,x) ∈ E := by
    constructor
    · intro yes
      obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp yes
      have eq' : a = (y,x) := inj eq
      exact eq' ▸ ha
    · intro h
      exact Finset.mem_image.mpr ⟨(y,x),h,rfl⟩
  have hb := boundOfPartial (E.image sw) hsub hw S
  rw [Finset.card_image_of_injective _ inj] at hb
  have same : (fun r l => (r,l) ∈ E.image sw) = (fun r l => (l,r) ∈ E) := by
    funext r l
    exact propext (edge r l)
  rw [same] at hb
  exact hb

theorem necessary {m n : Nat} (G : SimpleGraph (Fin m)) {pos : Fin m → Fin n × Fin n}
    {F H : Finset (Fin n × Fin n)} (h : fitsPairs G pos F H) (inj : Function.Injective pos) :
    Sufficiency544.shape G := by
  by_cases someEdge : ∃ u v, G.Adj u v
  · obtain ⟨u,v,edge⟩ := someEdge
    have enough : 2 ≤ n := by
      have h := (edgeSeparation h inj edge).1
      have a := (pos u).1.isLt
      have b := (pos v).1.isLt
      have ne : (pos u).1.val ≠ (pos v).1.val := fun eq => h (Fin.ext eq)
      omega
    obtain ⟨k,kcase,⟨s,sub,pm,sz⟩,cap⟩ := atMostTwoMissing h inj edge
    have kPos : 1 ≤ k := by rcases kcase with h|h <;> omega
    have kLe : k ≤ n := by rcases kcase with h|h <;> omega
    have bound (S : Finset (Fin n)) : deficiency (base F H) S ≤ (k : ℤ) := by
      have hb := boundOfPartial (F ∩ H) sub pm S
      change deficiency (base F H) S ≤ (n : ℤ) - s.card at hb
      omega
    have tight : ∃ S, deficiency (base F H) S = (k : ℤ) :=
      tightCut (F ∩ H) kPos kLe bound cap
    rcases kcase with one | two
    · subst k
      exact .inl (bipartite h (by simpa using bound) (by simpa using tight))
    · subst k
      have cb (S : Finset (Fin n)) : deficiency (fun r l => base F H l r) S ≤ 2 := by
        have hb := transposeBound (F ∩ H) sub pm S
        change deficiency (fun r l => base F H l r) S ≤ (n : ℤ) - s.card at hb
        omega
      exact .inr (LabelsNec544.shape h inj (by simpa using tight) (by simpa using bound) cb)
  · exact .inl ⟨fun _ => false,fun i j h => (someEdge ⟨i,j,h⟩).elim⟩

end PEqualNP.Outside.L_pcx_544_aux.Necessity544

open PEqualNP.Outside.L_pcx_544_aux

theorem PEqualNP.Outside.L_pcx_544 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m : Nat) (G : SimpleGraph (Fin m)),
  let active := fun i => ∃ j, G.Adj i j
  let shape : Prop :=
    (∃ c : Fin m → Bool, ∀ i j, G.Adj i j → c i ≠ c j) ∨
    (∃ a b : Fin m → Fin m, ∀ i j, active i → active j →
      (G.Adj i j ↔ a i ≠ a j ∧ b i ≠ b j))
  let fits := fun (n limit : Nat) (pos : Fin m → Fin n × Fin n) =>
    ∃ F H : Finset (Fin n × Fin n), Disjoint F (Finset.univ.image pos) ∧
      ∀ X : Finset (Fin m), X.card ≤ limit →
        ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ ((F ∪ X.image pos) ∩ H)) ↔
          ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)
  ((∃ (n : Nat) (pos : Fin m → Fin n × Fin n), Function.Injective pos ∧
    fits n 2 pos) ↔ shape) ∧
  (shape → ∃ pos : Fin m → Fin (2*m+1) × Fin (2*m+1),
    Function.Injective (fun i => (pos i).1) ∧ Function.Injective (fun i => (pos i).2) ∧
    fits (2*m+1) m pos)) := by
  classical
  intro m G
  dsimp only
  simp only [Finset.disjoint_left, Finset.mem_inter, Finset.mem_union, Finset.mem_image]
  constructor
  · constructor
    · rintro ⟨n,pos,inj,F,H,_,h⟩
      have hp : PairFacts544.fitsPairs G pos F H := by
        simpa only [PairFacts544.fitsPairs,PairFacts544.accepts,PairFacts544.permits,
          Finset.mem_inter,Finset.mem_union,Finset.mem_image] using h
      exact Necessity544.necessary G hp inj
    · intro shape
      obtain ⟨pos,rows,_,F,H,disj,works⟩ := Sufficiency544.sufficient G shape
      simp only [Finset.disjoint_left,Finset.mem_inter,Finset.mem_union,Finset.mem_image] at disj works
      have inj : Function.Injective pos := fun i j eq => rows (congrArg Prod.fst eq)
      exact ⟨2*m+1,pos,inj,F,H,disj,fun X _ => works X⟩
  · intro shape
    obtain ⟨pos,rows,cols,F,H,disj,works⟩ := Sufficiency544.sufficient G shape
    simp only [Finset.disjoint_left,Finset.mem_inter,Finset.mem_union,Finset.mem_image] at disj works
    exact ⟨pos,rows,cols,F,H,disj,fun X _ => works X⟩
