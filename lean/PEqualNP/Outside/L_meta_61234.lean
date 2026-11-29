import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_meta_61234_aux

open Finset

abbrev Tint := Fin 3
abbrev Color (A : Type) := A → Tint

def proper {A : Type} (G : SimpleGraph A) (f : Color A) :=
  ∀ i j, G.Adj i j → f i ≠ f j

noncomputable def solutions {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) :=
  letI := Classical.decPred (proper G)
  (univ : Finset (Color A)).filter (proper G)

theorem solutionMem {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (f : Color A) :
    f∈solutions G ↔ proper G f := by simp [solutions]

def rooted {A : Type} (H : SimpleGraph A) (root : A) (f : Color A) := f root=0 ∧ proper H f

noncomputable def rootSet {A : Type} [Fintype A] [DecidableEq A] (H : SimpleGraph A) (root : A) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ : Finset (Color A)).filter (rooted H root)

theorem rootMem {A : Type} [Fintype A] [DecidableEq A] (H : SimpleGraph A) (root : A) (f : Color A) :
    f∈rootSet H root ↔ rooted H root f := by simp [rootSet]

noncomputable def tipSet {A : Type} [Fintype A] [DecidableEq A] (H : SimpleGraph A) (root tip : A) (a : Tint) :=
  (rootSet H root).filter (fun f => f tip=a)

theorem tipMem {A : Type} [Fintype A] [DecidableEq A] (H : SimpleGraph A) (root tip : A) (a : Tint) (f : Color A) :
    f∈tipSet H root tip a ↔ rooted H root f ∧ f tip=a := by simp only [tipSet,mem_filter,rootMem]

def rename {A : Type} (π : Equiv.Perm Tint) : Equiv.Perm (Color A) where
  toFun := fun f => π ∘ f
  invFun := fun f => π.symm ∘ f
  left_inv := fun f => by funext i; simp
  right_inv := fun f => by funext i; simp

theorem properMoved {A : Type} (G : SimpleGraph A) (π : Equiv.Perm Tint) {f : Color A} :
    proper G (rename π f) ↔ proper G f := by
  constructor
  · intro h i j e q
    exact h i j e (congrArg π q)
  · intro h i j e q
    exact h i j e (π.injective q)

theorem movedTip {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (root tip : A) (π : Equiv.Perm Tint) (kept : π 0=0) (a : Tint) :
    (tipSet G root tip a).map (rename (A:=A) π).toEmbedding=tipSet G root tip (π a) := by
  have f (c : Color A) : rooted G root (rename π c) ↔ rooted G root c := by
    unfold rooted
    rw [properMoved]
    change (π (c root)=0 ∧ _) ↔ _
    rw [show (π (c root)=0) ↔ c root=0 by
      constructor
      · intro h
        exact π.injective (h.trans kept.symm)
      · intro h
        rwa [h]]
  ext c
  simp only [mem_map,Equiv.toEmbedding_apply,tipMem]
  constructor
  · rintro ⟨b,⟨h,j⟩,rfl⟩
    exact ⟨(f b).mpr h,congrArg π j⟩
  · intro ⟨h,j⟩
    let b := (rename π).symm c
    have eq : rename π b=c := (rename π).apply_symm_apply _
    refine ⟨b,⟨(f b).mp (eq.symm ▸ h),π.injective ?_⟩,eq⟩
    exact congrFun eq tip |>.trans j

theorem tipSameSize {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (root tip : A) :
    (tipSet G root tip 1).card=(tipSet G root tip 2).card := by
  have h := movedTip G root tip (Equiv.swap 1 2) (by decide) 1
  rw [show (Equiv.swap (1:Tint) 2) 1=2 by decide] at h
  rw [← h,card_map]

theorem tipTotal {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (root tip : A) :
    (rootSet G root).card=(tipSet G root tip 0).card+2*(tipSet G root tip 1).card := by
  have s := card_eq_sum_card_fiberwise
    (s:=rootSet G root) (t:=(univ : Finset Tint)) (f:=fun f => f tip) (fun _ _ => mem_univ _)
  change (rootSet G root).card=∑ a : Tint,(tipSet G root tip a).card at s
  rw [show (univ : Finset Tint)={0,1,2} by decide,sum_insert (by decide),sum_insert (by decide),sum_singleton,
    ← tipSameSize] at s
  omega

def boolTint (c : Bool) : Tint := if c then 1 else 0

theorem boolTintInj : Function.Injective boolTint := by
  intro a b
  cases a <;> cases b <;> decide

theorem fromSides {A : Type} {H : SimpleGraph A} (side : A→Bool)
    (ok : ∀ i j,H.Adj i j → side i≠side j) (root : A) :
    rooted H root (fun u => boolTint (side root ^^ side u)) := by
  constructor
  · simp [boolTint]
  · intro i j e eq
    have v := boolTintInj eq
    exact ok i j e (by cases h : side root <;> simpa [h] using v)

theorem topColorCount {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) :
    (solutions G).card≤3^(Fintype.card A) := by
  simpa [Fintype.card_fun] using card_le_card (subset_univ (solutions G))

noncomputable def partials {A : Type} [Fintype A] [DecidableEq A] (H : SimpleGraph A) (r : A)
    (S : Finset A) : Finset (Color A) := (rootSet H r).image (fun f i => if i∈S then f i else 0)

theorem partialOrigin {A : Type} [Fintype A] [DecidableEq A] (H : SimpleGraph A) (r : A)
    (S : Finset A) (c : Color A) :
    c∈partials H r S ↔ ∃ f∈rootSet H r, ∀ i, c i = if i∈S then f i else 0 := by
  simp only [partials,mem_image]
  constructor
  · rintro ⟨f,h,rfl⟩
    exact ⟨f,h,fun _ => rfl⟩
  · rintro ⟨f,h,e⟩
    exact ⟨f,h,funext (fun i => (e i).symm)⟩

theorem partialAdd {A : Type} [Fintype A] [DecidableEq A] (H : SimpleGraph A) (r : A)
    (S : Finset A) {u v : A} (hu : u∈S) (hv : v∉S) (e : H.Adj u v) :
    (partials H r (insert v S)).card ≤ 2*(partials H r S).card := by
  classical
  let trim (c : Color A) : Color A := fun i => if i∈S then c i else 0
  have maps : ∀ c∈partials H r (insert v S), trim c∈partials H r S := by
    intro c hc
    obtain ⟨f,hf,h⟩ := (partialOrigin _ _ _ _).mp hc
    refine (partialOrigin _ _ _ _).mpr ⟨f,hf,fun i => ?_⟩
    by_cases v : i∈S
    · simp [trim,v,h i,mem_insert_of_mem v]
    · simp [trim,v]
  have fiber (d : Color A) (hd : d∈partials H r S) :
      ((partials H r (insert v S)).filter (fun c => trim c=d)).card≤2 := by
    let F := (partials H r (insert v S)).filter (fun c => trim c=d)
    have inj : Set.InjOn (fun c : Color A => c v) (↑F : Set (Color A)) := by
      intro a ha b hb val
      have hA := mem_filter.mp ha
      have hB := mem_filter.mp hb
      funext i
      by_cases h : i∈S
      · have d' := congrFun (hA.2.trans hB.2.symm) i
        simpa [trim,h] using d'
      by_cases j : i=v
      · simpa [j] using val
      · obtain ⟨f,hf,ef⟩ := (partialOrigin _ _ _ _).mp hA.1
        obtain ⟨g,hg,eg⟩ := (partialOrigin _ _ _ _).mp hB.1
        have z : i∉insert v S := by simp [j,h]
        simp only [ef i,eg i,ite_eq_right z]
    have sub : F.image (fun c => c v) ⊆ (univ : Finset Tint).erase (d u) := by
      intro a ha
      obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
      obtain ⟨h,hh⟩ := mem_filter.mp hc
      obtain ⟨f,hf,same⟩ := (partialOrigin _ _ _ _).mp h
      have cu : c u=d u := by simpa [trim,hu] using congrFun hh u
      have fu : c u=f u := by simp only [same u,ite_eq_left (mem_insert_of_mem hu)]
      have fv : c v=f v := by simp only [same v,mem_insert_self,ite_true]
      have neq := ((rootMem _ _ _).mp hf).2 u v e
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rw [← cu,fu,fv]
      exact Ne.symm neq
    have h := card_le_card sub
    rw [card_image_of_injOn inj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
    exact h
  exact card_le_mul_card_image_of_maps_to maps 2 fiber

theorem crossesSet {A : Type} [DecidableEq A] (H : SimpleGraph A) (r : A)
    (S : Finset A) (hr : r∈S) {t : A} (ht : t∉S) (walk : Relation.ReflTransGen H.Adj r t) :
    ∃ u∈S, ∃ v∉S, H.Adj u v := by
  induction walk with
  | refl => exact (ht hr).elim
  | tail h e ih =>
    rename_i u v
    by_cases hu : u∈S
    · exact ⟨u,hu,v,ht,e⟩
    · exact ih hu

theorem rootedBound {A : Type} [Fintype A] [DecidableEq A] (H : SimpleGraph A) (r : A)
    (conn : ∀ a, Relation.ReflTransGen H.Adj r a) :
    (rootSet H r).card≤2^(Fintype.card A-1) := by
  classical
  have g : ∀ S : Finset A, r∈S →
      (rootSet H r).card≤2^(Fintype.card A-S.card)*(partials H r S).card := by
    intro S
    induction S using (measure (fun S : Finset A => Fintype.card A-S.card)).wf.induction with
    | h S ih =>
      intro hr
      by_cases eq : S=univ
      · subst S
        have e : partials H r univ=rootSet H r := by
          ext c
          simp only [partialOrigin,mem_univ,ite_true,← funext_iff]
          simp
        simp [e]
      · obtain ⟨a,_,na⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,eq⟩)
        obtain ⟨u,hu,v,hv,edge⟩ := crossesSet H r S hr na (conn a)
        have hN : S.card<Fintype.card A := by
          have x := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S,eq⟩)
          simpa using x
        have step := ih (insert v S) (by
          change Fintype.card A-(insert v S).card<Fintype.card A-S.card
          rw [card_insert_of_notMem hv]
          omega) (mem_insert_of_mem hr)
        have size : Fintype.card A-S.card=(Fintype.card A-(insert v S).card)+1 := by
          rw [card_insert_of_notMem hv]
          omega
        refine step.trans ((Nat.mul_le_mul_left _ (partialAdd H r S hu hv edge)).trans_eq ?_)
        rw [size,pow_succ]
        ring
  have h : (partials H r {r}).card≤1 := by
    have e : partials H r {r} ⊆ ({(fun _ => 0)} : Finset (Color A)) := by
      intro c hc
      obtain ⟨f,hf,g⟩ := (partialOrigin _ _ _ _).mp hc
      apply mem_singleton.mpr
      funext i
      by_cases h : i=r
      · subst i
        simp [g r,((rootMem _ _ _).mp hf).1]
      · simp [g i,h]
    simpa using card_le_card e
  have a := g {r} (mem_singleton_self r)
  rw [card_singleton] at a
  exact a.trans ((Nat.mul_le_mul_left _ h).trans_eq (mul_one _))

def twoEdge {A : Type} (H : SimpleGraph A) (f : Color A) (x y : A) :=
  H.Adj x y ∧ f x≠2 ∧ f y≠2

def camp {A : Type} (H : SimpleGraph A) (f : Color A) (tip u : A) :=
  Relation.ReflTransGen (twoEdge H f) tip u

theorem campActive {A : Type} {H : SimpleGraph A} {f : Color A} {tip u : A}
    (t : f tip ≠ 2) (c : camp H f tip u) : f u≠2 := by
  induction c with
  | refl => exact t
  | tail h e _ => exact e.2.2

def flipsTint (a : Tint) : Tint := Equiv.swap 0 1 a

theorem flipFacts : ∀ a : Tint,
    flipsTint (flipsTint a)=a ∧ (flipsTint a=2 ↔ a=2) := by decide +kernel

theorem flipInj : Function.Injective flipsTint := (Equiv.swap (0:Tint) 1).injective

noncomputable def flipCamp {A : Type} (H : SimpleGraph A) (tip : A) (f : Color A) : Color A :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  fun u => if camp H f tip u then flipsTint (f u) else f u

theorem flipRetains {A : Type} (H : SimpleGraph A) (tip u : A) (f : Color A) :
    flipCamp H tip f u=2 ↔ f u=2 := by
  unfold flipCamp
  split_ifs <;> simp only [flipFacts]

theorem flipRegions {A : Type} (H : SimpleGraph A) (tip u : A) (f : Color A) :
    camp H (flipCamp H tip f) tip u ↔ camp H f tip u := by
  have eq : twoEdge H (flipCamp H tip f)=twoEdge H f := by
    funext a b
    apply propext
    simp only [twoEdge,ne_eq,flipRetains]
  unfold camp
  rw [eq]

theorem flipCampTwice {A : Type} (H : SimpleGraph A) (tip : A) (f : Color A) :
    flipCamp H tip (flipCamp H tip f)=f := by
  funext u
  classical
  by_cases h : camp H f tip u
  · have g := (flipRegions H tip u f).mpr h
    simp only [flipCamp,ite_eq_left h,ite_eq_left g,(flipFacts (f u)).1]
  · have g := mt (flipRegions H tip u f).mp h
    simp only [flipCamp,ite_eq_right h,ite_eq_right g]

theorem flipProper {A : Type} {H : SimpleGraph A} {f : Color A} {tip : A}
    (t : f tip ≠ 2) (h : proper H f) : proper H (flipCamp H tip f) := by
  intro u v e
  classical
  by_cases a : camp H f tip u <;> by_cases b : camp H f tip v
  · simpa only [flipCamp,ite_eq_left a,ite_eq_left b] using fun z => h u v e (flipInj z)
  · have v2 : f v=2 := by
      by_contra v2
      exact b (a.tail ⟨e,campActive t a,v2⟩)
    have v' : flipCamp H tip f v=2 := (flipRetains _ _ _ _).mpr v2
    have u' : flipCamp H tip f u≠2 := mt (flipRetains _ _ _ _).mp (campActive t a)
    rw [v']
    exact u'
  · have u2 : f u=2 := by
      by_contra u2
      exact a (b.tail ⟨H.symm.symm _ _ e,campActive t b,u2⟩)
    have u' : flipCamp H tip f u=2 := (flipRetains _ _ _ _).mpr u2
    have v' : flipCamp H tip f v≠2 := mt (flipRetains _ _ _ _).mp (campActive t b)
    rw [u']
    exact Ne.symm v'
  · simpa only [flipCamp,ite_eq_right a,ite_eq_right b] using h u v e

theorem flipTip {A : Type} (H : SimpleGraph A) (tip : A) (f : Color A) :
    flipCamp H tip f tip=flipsTint (f tip) :=
  if_pos Relation.ReflTransGen.refl

theorem fourBools : ∀ (a b : Tint) (u v : Bool), a≠2 → b≠2 → a≠b → u≠v →
    (a=0 ↔ u=true) → (b=0 ↔ v=true) := by decide +kernel

theorem reverseWalk {A : Type} {adj : A→A→Prop} (sym : ∀ {a b}, adj a b → adj b a)
    {x y : A} (h : Relation.ReflTransGen adj x y) : Relation.ReflTransGen adj y x := by
  induction h with
  | refl => exact .refl
  | tail h e ih => exact (Relation.ReflTransGen.single (sym e)).trans ih

theorem campAgrees {A : Type} {H : SimpleGraph A} {f : Color A} {side : A→Bool} {tip r : A}
    (b : ∀ u v,H.Adj u v → side u≠side v) (ok : proper H f)
    (h : camp H f tip r) (zero : f r=0) :
    (f tip=0 ↔ side tip=side r) := by
  have back : Relation.ReflTransGen (twoEdge H f) r tip := by
    exact reverseWalk (fun e => ⟨H.symm.symm _ _ e.1,e.2.2,e.2.1⟩) h
  have g : ∀ x, Relation.ReflTransGen (twoEdge H f) r x → (f x=0 ↔ side x=side r) := by
    intro x h'
    induction h' with
    | refl => exact ⟨fun _ => rfl,fun _ => zero⟩
    | tail s e ih =>
      rename_i a t
      exact fourBools (f a) (f t) (side a == side r) (side t == side r)
        e.2.1 e.2.2 (ok a t e.1)
        (by cases h : side r <;> simpa [h] using b a t e.1)
        (by simpa using ih) |>.trans beq_iff_eq
  exact g _ back

theorem connectedCamp {A : Type} {H : SimpleGraph A} {side : A→Bool} {tip r : A}
    (walk : Relation.ReflTransGen H.Adj r tip) :
    camp H (fun x => boolTint (side r ^^ side x)) tip r := by
  have back : Relation.ReflTransGen H.Adj tip r := reverseWalk (fun e => H.symm.symm _ _ e) walk
  have h (x : A) : boolTint (side r ^^ side x) ≠ 2 := by cases h : side r ^^ side x <;> simp [h,boolTint]
  have go (y : A) (v : Relation.ReflTransGen H.Adj tip y) :
      camp H (fun x => boolTint (side r ^^ side x)) tip y := by
    induction v with
    | refl => exact .refl
    | tail s e ih => exact ih.tail ⟨e,h _,h _⟩
  exact go r back

theorem euTip {A : Type} {side : A→Bool} (x y : A) :
    boolTint (side x ^^ side y)=(if side x=side y then 0 else 1) := by
  cases a : side x <;> cases b : side y <;> decide

theorem strictBias {A : Type} [Fintype A] [DecidableEq A] (H : SimpleGraph A) (root tip : A)
    (walk : Relation.ReflTransGen H.Adj root tip)
    (side : A→Bool) (ok : ∀ i j,H.Adj i j → side i≠side j) :
    (tipSet H root tip 0).card ≠ (tipSet H root tip 1).card := by
  let c : Tint := if side tip=side root then 0 else 1
  let d : Tint := flipsTint c
  let x : Color A := fun u => boolTint (side root ^^ side u)
  let Ad := tipSet H root tip d
  let Ac := tipSet H root tip c
  have cd : (c=0 ∧ d=1) ∨ (c=1 ∧ d=0) := by
    by_cases h : side tip=side root
    · exact Or.inl (by simp [c,d,h,flipsTint])
    · exact Or.inr (by simp [c,d,h,flipsTint])
  have not2 : d≠2 := by rcases cd with h|h <;> rw [h.2] <;> decide
  have noLink (f : Color A) (hf : f∈Ad) : ¬ camp H f tip root := by
    obtain ⟨⟨r,h⟩,td⟩ := (tipMem _ _ _ _ _).mp hf
    intro L
    have hh := campAgrees ok h L r
    by_cases v : side tip=side root
    · have vd : d=1 := by simp [d,c,v,flipsTint]
      exact (by decide : (1:Tint)≠0) (vd.symm.trans (td.symm.trans (hh.mpr v)))
    · have vd : d=0 := by simp [d,c,v,flipsTint]
      exact v (hh.mp (td.trans vd))
  have Good (f : Color A) (hf : f∈Ad) : flipCamp H tip f∈Ac := by
    obtain ⟨⟨r,proper⟩,td⟩ := (tipMem _ _ _ _ _).mp hf
    have t : f tip≠2 := fun h => not2 (td.symm.trans h)
    have notLink := noLink f hf
    apply (tipMem _ _ _ _ _).mpr
    refine ⟨⟨?_,flipProper t proper⟩,?_⟩
    · simpa only [flipCamp,ite_eq_right notLink] using r
    · rw [flipTip,td]
      exact (flipFacts c).1
  have inj : Function.Injective (flipCamp H tip) := by
    intro f g e
    simpa only [flipCampTwice] using congrArg (flipCamp H tip) e
  have eq : x tip=c := by
    unfold x c
    rw [euTip]
    by_cases h : side tip=side root
    · rw [ite_eq_left h.symm,ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h),ite_eq_right h]
  have mem : x∈Ac := (tipMem _ _ _ _ _).mpr ⟨fromSides side ok root,eq⟩
  have fresh : x∉Ad.image (flipCamp H tip) := by
    intro h
    obtain ⟨f,hf,ef⟩ := mem_image.mp h
    have xR : camp H x tip root := connectedCamp (side:=side) walk
    rw [← ef,flipRegions] at xR
    exact noLink f hf xR
  have sub : Ad.image (flipCamp H tip)⊂Ac := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h => fresh (h.symm ▸ mem)⟩
    intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    exact Good f hf
  have sz := card_lt_card sub
  rw [card_image_of_injective _ inj] at sz
  change (tipSet H root tip d).card<(tipSet H root tip c).card at sz
  rcases cd with h|h <;> rw [h.1,h.2] at sz <;> omega

noncomputable def bundles {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H : SimpleGraph B) (r t : B) (G : SimpleGraph A) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ : Finset (A → Color B)).filter (fun f => (∀ i, rooted H r (f i)) ∧ proper G (fun i => f i t))

theorem bundleMem {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H : SimpleGraph B) (r t : B) (G : SimpleGraph A) (f : A → Color B) :
    f∈bundles H r t G ↔ (∀ i, rooted H r (f i)) ∧ proper G (fun i => f i t) := by simp [bundles]

theorem bundleCard {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H : SimpleGraph B) (r t : B) (G : SimpleGraph A) :
    (bundles H r t G).card =
      ∑ z∈solutions G, ∏ i : A,(tipSet H r t (z i)).card := by
  classical
  let f (z : A → Color B) : Color A := fun i => z i t
  have maps : ∀ z∈bundles H r t G, f z∈solutions G := by
    intro z hz
    exact (solutionMem _ _).mpr ((bundleMem _ _ _ _ _).mp hz).2
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro z hz
  have h : ((bundles H r t G).filter (fun y => f y=z)) =
      Fintype.piFinset (fun i => tipSet H r t (z i)) := by
    ext y
    simp only [mem_filter,bundleMem,Fintype.mem_piFinset,tipMem]
    constructor
    · rintro ⟨⟨p,_⟩,e⟩ i
      exact ⟨p i,congrFun e i⟩
    · intro a
      have e : f y=z := funext (fun i => (a i).2)
      refine ⟨⟨fun i => (a i).1,?_⟩,e⟩
      rw [← e] at hz
      exact (solutionMem _ _).mp hz
  rw [h,Fintype.card_piFinset]

def singleEdge {A : Type} (a b : A) (ne : a≠b) : SimpleGraph A where
  Adj x y := (x=a ∧ y=b) ∨ (x=b ∧ y=a)
  symm := ⟨fun _ _ h => by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ne h
    · exact ne h.symm⟩

theorem edgeIsNe {A : Type} (a b : A) (ne : a≠b) (c : Color A) :
    proper (singleEdge a b ne) c ↔ c a≠c b := by
  constructor
  · intro h
    apply h a b
    exact Or.inl ⟨rfl,rfl⟩
  · intro h x y e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact Ne.symm h

theorem uniformProduct {A : Type} [Fintype A] [DecidableEq A] (k : Tint→ℚ)
    {a b : A} (ne : a≠b) (d : Tint→Tint→ℚ) :
    (∑ z : Color A,d (z a) (z b)*∏ i : A,k (z i)) =
      ((∑ c : Tint, ∑ e : Tint,d c e*k c*k e)*(∑ c : Tint,k c)^(Fintype.card A-2)) := by
  classical
  let f (z : Color A) := d (z a) (z b) * ∏ i : A,k (z i)
  let P (c e : Tint) := (univ : Finset (Color A)).filter (fun z => z a=c ∧ z b=e)
  let g (z : Color A) := (z a,z b)
  have split : (∑ z : Color A,f z) =
      ∑ c : Tint,∑ e : Tint,∑ z∈P c e,f z := by
    have h := Finset.sum_fiberwise_of_maps_to
      (s:=(univ : Finset (Color A))) (t:=(univ : Finset (Tint×Tint))) (g:=g)
      (fun z _ => mem_univ (g z)) f
    rw [show (univ : Finset (Tint×Tint))=univ×ˢ univ by ext; simp,sum_product] at h
    simpa only [P,g,Prod.mk.injEq] using h.symm
  have each (c e : Tint) :
      (∑ z∈P c e,f z)=d c e*k c*k e*(∑ c : Tint,k c)^(Fintype.card A-2) := by
    let M (i : A) : Finset Tint := if i=a then {c} else if i=b then {e} else univ
    have eq : P c e=Fintype.piFinset M := by
      ext z
      simp only [P,mem_filter,mem_univ,true_and,Fintype.mem_piFinset,M]
      constructor
      · intro h i
        by_cases ha : i=a
        · subst i; simp [h.1]
        · by_cases hb : i=b
          · subst i; simp [ha,h.2]
          · simp [ha,hb]
      · intro hz
        exact ⟨by simpa using hz a,by simpa [Ne.symm ne] using hz b⟩
    have s : (∑ z∈P c e,f z)=d c e*(∑ z∈P c e,∏ i : A,k (z i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      unfold f
      obtain ⟨_,x,y⟩ := mem_filter.mp hz
      rw [x,y]
    rw [s,eq,← Finset.prod_univ_sum M (fun _ z => k z)]
    let v (i : A) := ∑ x∈M i,k x
    have va : v a=k c := by simp [v,M]
    have vb : v b=k e := by simp [v,M,Ne.symm ne]
    change d c e*(∏ i : A,v i)=_
    rw [← prod_erase_mul _ _ (mem_univ a),va]
    have h : b∈(univ : Finset A).erase a := mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩
    rw [← prod_erase_mul _ _ h,vb]
    have terms : ∀ i∈((univ : Finset A).erase a).erase b, v i=∑ c : Tint,k c := by
      intro i hi
      have x := mem_erase.mp hi
      have y := mem_erase.mp x.2
      simp [v,M,x.1,y.1]
    rw [prod_congr rfl terms,prod_const,card_erase_of_mem h,card_erase_of_mem (mem_univ _),card_univ]
    rw [show Fintype.card A-1-1=Fintype.card A-2 by omega]
    ring
  rw [split]
  simp only [each,sum_mul]

def oneWeight (a : Tint) (r : ℚ) : ℚ := if a=0 then 1+2*r else 1-r

theorem unitMass (r : ℚ) : (∑ c : Tint,oneWeight c r)=3 := by
  rw [show (univ : Finset Tint)={0,1,2} by decide,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  norm_num [oneWeight]
  ring

theorem pairMass (r : ℚ) :
    (∑ c : Tint,∑ e : Tint,(if c≠e then (1:ℚ) else 0)*oneWeight c r*oneWeight e r)=6-6*r^2 := by
  have C : (univ : Finset Tint)={0,1,2} := by decide
  simp [C,Finset.sum_insert,oneWeight]
  ring

noncomputable def bias {A : Type} [Fintype A] [DecidableEq A] (H : SimpleGraph A) (r t : A) : ℚ :=
  (((tipSet H r t 0).card:ℚ)-((tipSet H r t 1).card:ℚ))/((rootSet H r).card:ℚ)

theorem scaleWeight {A : Type} [Fintype A] [DecidableEq A] (H : SimpleGraph A) (r t : A)
    (pos : 0<(rootSet H r).card) (a : Tint) :
    3*((tipSet H r t a).card:ℚ)/((rootSet H r).card:ℚ)=oneWeight a (bias H r t) := by
  have W : ((rootSet H r).card:ℚ) =
      ((tipSet H r t 0).card:ℚ)+2*((tipSet H r t 1).card:ℚ) := by exact_mod_cast tipTotal H r t
  have nz : ((rootSet H r).card:ℚ)≠0 := by exact_mod_cast pos.ne'
  fin_cases a
  · simp [oneWeight,bias]
    field_simp
    linarith
  · norm_num [oneWeight,bias]
    field_simp
    linarith
  · change 3*((tipSet H r t 2).card:ℚ)/((rootSet H r).card:ℚ)=oneWeight 2 (bias H r t)
    rw [← tipSameSize]
    norm_num [oneWeight,bias]
    field_simp
    linarith

theorem scaledBundle {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H : SimpleGraph B) (r t : B) (G : SimpleGraph A) (pos : 0<(rootSet H r).card) :
    (↑(bundles H r t G).card:ℚ)*3^(Fintype.card A)/((rootSet H r).card:ℚ)^(Fintype.card A)=
      ∑ z∈solutions G, ∏ i : A,oneWeight (z i) (bias H r t) := by
  rw [bundleCard]
  push_cast
  simp only [sum_mul,sum_div]
  apply sum_congr rfl
  intro z _
  simp only [← scaleWeight H r t pos,prod_div_distrib,prod_mul_distrib,prod_const,card_univ]
  rw [mul_comm ((3:ℚ)^Fintype.card A)]

theorem oneEdgeError {A : Type} [Fintype A] [DecidableEq A]
    (a b : A) (ne : a≠b) (r : ℚ) :
    (∑ z∈solutions (singleEdge a b ne), ∏ i : A,oneWeight (z i) r)-
      ((solutions (singleEdge a b ne)).card:ℚ) = -2*(3:ℚ)^(Fintype.card A-1)*r^2 := by
  have f : ∀ r : ℚ, (∑ z∈solutions (singleEdge a b ne), ∏ i : A,oneWeight (z i) r)=
      (6-6*r^2)*(3:ℚ)^(Fintype.card A-2) := by
    intro v
    have e : solutions (singleEdge a b ne)=univ.filter (fun z : Color A => z a≠z b) := by
      ext z
      simp [solutionMem,edgeIsNe]
    rw [e,sum_filter]
    have g (z : Color A) : (if z a≠z b then ∏ i,oneWeight (z i) v else 0)=
        (if z a≠z b then (1:ℚ) else 0)*∏ i,oneWeight (z i) v := by split_ifs <;> simp
    simp only [g]
    have u := uniformProduct (fun x => oneWeight x v) ne (fun x y => if x≠y then (1:ℚ) else 0)
    rw [pairMass,unitMass] at u
    exact u
  have eq : ((solutions (singleEdge a b ne)).card:ℚ) =
      ∑ z∈solutions (singleEdge a b ne), ∏ i : A,oneWeight (z i) 0 := by
    simp [oneWeight,sum_const,nsmul_eq_mul]
  have n : 2≤Fintype.card A := by
    have z := card_le_card (subset_univ ({a,b} : Finset A))
    simpa [ne] using z
  rw [eq,f,f,show Fintype.card A-1=Fintype.card A-2+1 by omega,pow_succ]
  ring

def pathGraph (m : ℕ) : SimpleGraph (Fin (m+1)) where
  Adj i j := i.val+1=j.val ∨ j.val+1=i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

theorem stepsProper {m : ℕ} (f : Color (Fin (m+1))) :
    proper (pathGraph m) f ↔ ∀ i : Fin m, f i.castSucc≠f i.succ := by
  constructor
  · intro h i
    exact h _ _ (Or.inl rfl)
  · intro he i j hij
    rcases hij with h|h
    · let k : Fin m := ⟨i.val,by omega⟩
      have a : k.castSucc=i := Fin.ext rfl
      have b : k.succ=j := Fin.ext h
      simpa only [a,b] using he k
    · let k : Fin m := ⟨j.val,by omega⟩
      have a : k.castSucc=j := Fin.ext rfl
      have b : k.succ=i := Fin.ext h
      simpa only [a,b] using (Ne.symm (he k))

theorem pathExtend {m : ℕ} (f : Color (Fin (m+1))) (a : Tint) :
    rooted (pathGraph (m+1)) 0 (Fin.snoc f a) ↔
      rooted (pathGraph m) 0 f ∧ f (Fin.last m)≠a := by
  unfold rooted
  have z : ((0:Fin (m+1)).castSucc : Fin (m+2))=0 := Fin.ext rfl
  rw [← z,Fin.snoc_castSucc,stepsProper,stepsProper]
  have e : (∀ i : Fin (m+1), (Fin.snoc f a : Color (Fin (m+2))) i.castSucc ≠
      (Fin.snoc f a : Color (Fin (m+2))) i.succ) ↔ (∀ j : Fin m,f j.castSucc≠f j.succ) ∧ f (Fin.last m)≠a := by
    have last : (Fin.last m).succ=Fin.last (m+1) := Fin.ext rfl
    have before (j : Fin m) : (j.castSucc).succ=(j.succ).castSucc := Fin.ext rfl
    constructor
    · intro h
      exact ⟨fun j => by simpa only [before,Fin.snoc_castSucc] using h j.castSucc,
        by simpa only [last,Fin.snoc_last,Fin.snoc_castSucc] using h (Fin.last m)⟩
    · intro ⟨h₁,h₂⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [last,Fin.snoc_last,Fin.snoc_castSucc] using h₂
      · simpa only [before,Fin.snoc_castSucc] using h₁ j
  rw [e,and_assoc]

theorem pathNext (m : ℕ) (a : Tint) :
    (tipSet (pathGraph (m+1)) 0 (Fin.last (m+1)) a).card=
      (rootSet (pathGraph m) 0).card-(tipSet (pathGraph m) 0 (Fin.last m) a).card := by
  classical
  let R := rootSet (pathGraph m) 0
  let T := tipSet (pathGraph m) 0 (Fin.last m) a
  let emb : Color (Fin (m+1)) ↪ Color (Fin (m+2)) :=
    ⟨fun c => Fin.snoc c a,fun u v e => Fin.snoc_injective2 e |>.1⟩
  have sub : T⊆R := filter_subset _ _
  have h : (R\T).map emb=tipSet (pathGraph (m+1)) 0 (Fin.last (m+1)) a := by
    ext f
    simp only [mem_map,mem_sdiff,R,T,tipMem,rootMem]
    constructor
    · rintro ⟨x,⟨hx,hh⟩,rfl⟩
      change rooted (pathGraph (m+1)) 0 (Fin.snoc x a) ∧
        (Fin.snoc x a : Color (Fin (m+2))) (Fin.last (m+1))=a
      rw [pathExtend,Fin.snoc_last]
      exact ⟨⟨hx,fun v => hh ⟨hx,v⟩⟩,rfl⟩
    · intro ⟨h,eq⟩
      have e : emb (Fin.init f)=f := by
        change Fin.snoc (Fin.init f) a=f
        rw [← eq,Fin.snoc_init_self]
      rw [← e] at h
      change rooted (pathGraph (m+1)) 0 (Fin.snoc (Fin.init f) a) at h
      obtain ⟨h1,h2⟩ := (pathExtend (Fin.init f) a).mp h
      exact ⟨Fin.init f,⟨h1,fun v => h2 v.2⟩,e⟩
  rw [← h,card_map,card_sdiff_of_subset sub]

theorem pathBase (a : Tint) :
    (tipSet (pathGraph 0) 0 (Fin.last 0) a).card=if a=0 then 1 else 0 := by
  classical
  have eq : (Fin.last 0)=0 := Fin.ext rfl
  rw [eq]
  by_cases h : a=0
  · subst a
    have e : tipSet (pathGraph 0) 0 0 0 = ({(fun _ => 0)} : Finset (Color (Fin 1))) := by
      ext f
      simp only [tipMem,mem_singleton]
      constructor
      · rintro ⟨⟨x,_⟩,_⟩
        funext i
        fin_cases i
        exact x
      · rintro rfl
        refine ⟨⟨rfl,?_⟩,rfl⟩
        intro i j h
        have e : j=i := Fin.ext (by omega)
        exact ((pathGraph 0).loopless.irrefl i (e ▸ h)).elim
    simp [e]
  · have e : tipSet (pathGraph 0) 0 0 a=∅ := by
      ext f
      simp only [tipMem,Finset.notMem_empty]
      exact ⟨fun v => h (v.2.symm.trans v.1.1),False.elim⟩
    simp [e,h]

theorem pathCounts (m : ℕ) :
    (rootSet (pathGraph m) 0).card=2^m ∧
      ((tipSet (pathGraph m) 0 (Fin.last m) 0).card:ℚ)-
      ((tipSet (pathGraph m) 0 (Fin.last m) 1).card:ℚ)=(-1:ℚ)^m := by
  induction m with
  | zero =>
    rw [tipTotal (pathGraph 0) 0 (Fin.last 0)]
    rw [pathBase,pathBase]
    norm_num
  | succ m ih =>
    have tot := tipTotal (pathGraph m) 0 (Fin.last m)
    rw [tipTotal (pathGraph (m+1)) 0 (Fin.last (m+1)),pathNext,pathNext,pow_succ]
    constructor
    · omega
    · have a : (tipSet (pathGraph m) 0 (Fin.last m) 0).card≤(rootSet (pathGraph m) 0).card :=
        card_le_card (filter_subset _ _)
      have b : (tipSet (pathGraph m) 0 (Fin.last m) 1).card≤(rootSet (pathGraph m) 0).card :=
        card_le_card (filter_subset _ _)
      rw [Nat.cast_sub a,Nat.cast_sub b,pow_succ]
      linarith [ih.2]

theorem pathBias (m : ℕ) :
    |bias (pathGraph m) (0:Fin (m+1)) (Fin.last m)|=(1:ℚ)/2^m := by
  have h := pathCounts m
  unfold bias
  rw [h.1,h.2,abs_div,abs_pow,abs_neg,abs_one,one_pow,Nat.cast_pow,Nat.cast_ofNat,abs_of_nonneg (by positivity)]

noncomputable def weighted {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (v : Tint→ℚ) : ℚ :=
  ∑ c ∈ solutions G, ∏ i : A,v (c i)

theorem weightedOne {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) :
    weighted G (fun _ => 1)=((solutions G).card:ℚ) := by
  simp [weighted,sum_const,nsmul_eq_mul]

def activeSet {A : Type} (G : SimpleGraph A) : Set A := {i | ∃ j,G.Adj i j}

theorem activeInduced {A : Type} (G : SimpleGraph A) :
    ∀ x : activeSet G, ∃ y : activeSet G,(G.induce (activeSet G)).Adj x y := by
  intro x
  obtain ⟨y,h⟩ := x.property
  exact ⟨⟨y,⟨x.val,G.symm.symm _ _ h⟩⟩,h⟩

theorem activeColor {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (v : Tint→ℚ) :
    letI : DecidablePred (· ∈ activeSet G) := Classical.decPred _
    weighted G v=weighted (G.induce (activeSet G)) v *
      (∑ a : Tint,v a)^(Fintype.card ↥((activeSet G)ᶜ : Set A)) := by
  classical
  letI : DecidablePred (· ∈ activeSet G) := Classical.decPred _
  let S := activeSet G
  let U := (Sᶜ : Set A)
  let e := Equiv.Set.sumCompl S
  let Φ : Color S × Color U ≃ Color A :=
    { toFun := fun p => Sum.elim p.1 p.2 ∘ e.symm
      invFun := fun f => (fun x : S => f x.val,fun x : U => f x.val)
      left_inv := by
        rintro ⟨x,y⟩
        apply Prod.ext <;> funext i
        · change Sum.elim x y (e.symm (e (Sum.inl i)))=_
          rw [Equiv.symm_apply_apply]
          rfl
        · change Sum.elim x y (e.symm (e (Sum.inr i)))=_
          rw [Equiv.symm_apply_apply]
          rfl
      right_inv := by
        intro f
        funext x
        have h := e.apply_symm_apply x
        change Sum.elim (fun x : S => f x.val) (fun x : U => f x.val) (e.symm x)=f x
        cases hx : e.symm x with
        | inl l => rw [hx] at h; exact congrArg f h
        | inr r => rw [hx] at h; exact congrArg f h }
  have fS (a : Color S) (b : Color U) (x : S) : Φ (a,b) x.val=a x := by
    change Sum.elim a b (e.symm (e (Sum.inl x)))=_
    rw [Equiv.symm_apply_apply]
    rfl
  have fU (a : Color S) (b : Color U) (x : U) : Φ (a,b) x.val=b x := by
    change Sum.elim a b (e.symm (e (Sum.inr x)))=_
    rw [Equiv.symm_apply_apply]
    rfl
  have good (a : Color S) (b : Color U) :
      proper G (Φ (a,b)) ↔ proper (G.induce S) a := by
    constructor
    · intro h x y xy
      have g := h x.val y.val xy
      rwa [fS,fS] at g
    · intro h x y xy
      let a' : S := ⟨x,⟨y,xy⟩⟩
      let b' : S := ⟨y,⟨x,G.symm.symm _ _ xy⟩⟩
      have g := h a' b' xy
      change Φ (a,b) a'.val≠Φ (a,b) b'.val
      rwa [fS,fS]
  have weights (a : Color S) (b : Color U) :
      (∏ x : A,v (Φ (a,b) x))=(∏ x : S,v (a x))*(∏ x : U,v (b x)) := by
    have x := Equiv.prod_comp e (fun x => v (Φ (a,b) x))
    rw [Fintype.prod_sum_type] at x
    simpa only [e,Equiv.Set.sumCompl_apply_inl,Equiv.Set.sumCompl_apply_inr,fS,fU] using x.symm
  have pure : (∑ b : Color U,∏ x : U,v (b x))=(∑ a : Tint,v a)^(Fintype.card U) := by
    have h := Finset.prod_univ_sum (fun _ : U => (univ : Finset Tint)) (fun _ a => v a)
    have top : (Fintype.piFinset (fun _ : U => (univ : Finset Tint)))=univ := by ext b; simp
    rw [top,prod_const,card_univ] at h
    exact h.symm
  unfold weighted
  simp only [solutions,sum_filter]
  let h (z : Color A) := if proper G z then ∏ i : A,v (z i) else 0
  change (∑ z : Color A,h z)=_
  rw [← Equiv.sum_comp Φ h,Fintype.sum_prod_type]
  have split (a : Color S) (b : Color U) : h (Φ (a,b)) =
      (if proper (G.induce S) a then ∏ x : S,v (a x) else 0)*(∏ x : U,v (b x)) := by
    unfold h
    rw [weights]
    by_cases H : proper (G.induce S) a
    · simp [H,(good a b).mpr H]
    · simp [H,mt (good a b).mp H]
  simp only [split,← mul_sum,pure,← sum_mul]
  congr 1

def centered (a : Tint) : ℚ := if a=0 then 2 else -1

theorem centeredBound (a : Tint) : |centered a|≤2 := by unfold centered; split_ifs <;> norm_num

theorem centeredWeight (a : Tint) (r : ℚ) : oneWeight a r=1+r*centered a := by
  by_cases h : a=0 <;> simp [h,oneWeight,centered] <;> ring

theorem centeredCycle : ∀ a : Tint, centered a+centered ((Equiv.swap 0 1) a)+centered ((Equiv.swap 0 2) a)=0 := by
  intro a
  fin_cases a <;> norm_num [centered,Equiv.swap_apply_def]

theorem gaugeZero {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (i : A) :
    (∑ z∈solutions G,centered (z i))=0 := by
  have perm (π : Equiv.Perm Tint) : (solutions G).map (rename (A:=A) π).toEmbedding=solutions G := by
    ext f
    simp only [solutionMem,mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨g,h,rfl⟩
      exact properMoved G π |>.mpr h
    · intro h
      let f' := (rename π).symm f
      have e : rename π f'=f := Equiv.apply_symm_apply _ _
      exact ⟨f',(properMoved G π).mp (e.symm ▸ h),e⟩
  have eq (π : Equiv.Perm Tint) :
      (∑ z∈solutions G,centered (π (z i)))=∑ z∈solutions G,centered (z i) := by
    have h := sum_map (solutions G) (rename (A:=A) π).toEmbedding (fun z => centered (z i))
    rw [perm] at h
    exact h.symm
  have h := sum_congr (s₁:=solutions G) (s₂:=solutions G) rfl (fun z _ => centeredCycle (z i))
  simp only [sum_add_distrib,eq,sum_const_zero] at h
  linarith

theorem weightError {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (r : ℚ)
    (quad : ∀ f : A→ℚ, (∀ a, |f a|≤2*|r|) →
      |(∏ i : A,(1+f i))-1-(∑ i : A,f i)| ≤
        (2*|r|)^2*((Fintype.card A).choose 2:ℚ)*(1+2*|r|)^(Fintype.card A-2)) :
    |weighted G (fun a => oneWeight a r)-((solutions G).card:ℚ)|≤
      ((solutions G).card:ℚ)*
        ((2*|r|)^2*((Fintype.card A).choose 2:ℚ)*(1+2*|r|)^(Fintype.card A-2)) := by
  let δ (z : Color A) (i : A) := r*centered (z i)
  have e : (∑ z∈solutions G,∑ i : A, δ z i)=0 := by
    rw [sum_comm]
    simp only [δ,← mul_sum,gaugeZero,mul_zero,sum_const_zero]
  have diff : weighted G (fun a => oneWeight a r)-((solutions G).card:ℚ) =
      ∑ z∈solutions G,((∏ i : A,(1+δ z i))-1-(∑ i : A,δ z i)) := by
    rw [sum_sub_distrib,e,sub_zero,sum_sub_distrib]
    simp only [weighted,centeredWeight,δ,sum_const,nsmul_eq_mul,mul_one]
  rw [diff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (z : Color A) : ∀ i, |δ z i|≤2*|r| := by
    intro i
    dsimp only [δ]
    rw [abs_mul,mul_comm (2:ℚ)]
    exact mul_le_mul_of_nonneg_left (centeredBound _) (abs_nonneg _)
  calc
    _ ≤ ∑ _z∈solutions G,(2*|r|)^2*((Fintype.card A).choose 2:ℚ)*(1+2*|r|)^(Fintype.card A-2) :=
      sum_le_sum (fun z _ => quad (δ z) (h z))
    _ = _ := by simp [sum_const,nsmul_eq_mul]

def rounds {n m : ℕ} (H : SimpleGraph (Fin (m+1))) :=
  ∀ G : SimpleGraph (Fin n),
    2*|(↑(bundles H 0 (Fin.last m) G).card:ℚ)*3^n/((rootSet H 0).card:ℚ)^n-((solutions G).card:ℚ)|<1

theorem powFour (m : ℕ) : ((2:ℚ)^m)^2=(4:ℚ)^m := by
  rw [← pow_mul,mul_comm,pow_mul]
  norm_num

theorem reciprocalSquare (m : ℕ) : (1/(2:ℚ)^m)^2=1/(4:ℚ)^m := by
  rw [div_pow,one_pow,powFour]

theorem lowerBias {m : ℕ} (H : SimpleGraph (Fin (m+1)))
    (conn : ∀ x, Relation.ReflTransGen H.Adj (0:Fin (m+1)) x) (side : Fin (m+1)→Bool)
    (hs : ∀ i j,H.Adj i j → side i≠side j) :
    0<(rootSet H 0).card ∧ 1/(2:ℚ)^m≤|bias H 0 (Fin.last m)| := by
  let t := Fin.last m
  let W := (rootSet H 0).card
  let A := (tipSet H 0 t 0).card
  let B := (tipSet H 0 t 1).card
  have nw : 0<W := card_pos.mpr ⟨_,(rootMem _ _ _).mpr (fromSides side hs 0)⟩
  have w : W≤2^m := by simpa [W] using rootedBound H 0 conn
  have n : A≠B := strictBias H 0 t (conn t) side hs
  have q : (1:ℚ)≤|(A:ℚ)-(B:ℚ)| := by
    rcases lt_or_gt_of_ne n with h|h
    · have e : (A:ℚ)+1≤B := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have e : (B:ℚ)+1≤A := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  refine ⟨nw,?_⟩
  have pos : 0<(W:ℚ) := by exact_mod_cast nw
  unfold bias
  change 1/(2:ℚ)^m ≤ |((A:ℚ)-B)/(W:ℚ)|
  rw [abs_div,abs_of_pos pos]
  apply (div_le_div_iff₀ (by positivity) pos).mpr
  have tt : (W:ℚ)≤(2:ℚ)^m := by exact_mod_cast w
  calc
    1*(W:ℚ) ≤ 1*((2:ℚ)^m) := mul_le_mul_of_nonneg_left tt (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right q (by positivity)

theorem lowerRound {n m : ℕ} (n2 : 2≤n) (H : SimpleGraph (Fin (m+1)))
    (conn : ∀ x, Relation.ReflTransGen H.Adj (0:Fin (m+1)) x) (side : Fin (m+1)→Bool)
    (hs : ∀ i j,H.Adj i j → side i≠side j) (good : rounds (n:=n) H) :
    4*3^(n-1)<4^m := by
  obtain ⟨w,bb⟩ := lowerBias H conn side hs
  let r := bias H 0 (Fin.last m)
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have ab : a≠b := fun e => by have h := congrArg (fun x : Fin n => x.val) e; simp [a,b] at h
  let G := singleEdge a b ab
  have e := good G
  have f := scaledBundle H 0 (Fin.last m) G w
  simp only [Fintype.card_fin] at f
  rw [f] at e
  change 2*|(∑ c∈solutions G, ∏ i : Fin n,oneWeight (c i) r)-((solutions G).card:ℚ)|<1 at e
  rw [oneEdgeError a b ab r,Fintype.card_fin,abs_of_nonpos (by
    have h : 0≤(2:ℚ)*3^(n-1)*r^2 := by positivity
    linarith)] at e
  have rr : 1/(4:ℚ)^m≤r^2 := by
    simpa only [reciprocalSquare,sq_abs] using pow_le_pow_left₀ (by positivity : 0≤1/(2:ℚ)^m) bb 2
  have b := mul_le_mul_of_nonneg_left rr (by positivity : 0≤(4:ℚ)*3^(n-1))
  have f' : (4:ℚ)*3^(n-1)*r^2<1 := by convert e using 1 <;> ring
  have h : (4:ℚ)*3^(n-1)/(4:ℚ)^m<1 := by
    rw [div_eq_mul_inv,← one_div]
    exact b.trans_lt f'
  have t := (div_lt_iff₀ (by positivity : 0<(4:ℚ)^m)).mp h
  rw [one_mul] at t
  exact_mod_cast t

theorem upperBridge {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℚ)
    (quad : ∀ (A : Type) [Fintype A] (f : A → ℚ), (∀ a, |f a|≤2*|r|) →
      |(∏ i : A,(1+f i))-1-(∑ i : A,f i)| ≤
        (2*|r|)^2*((Fintype.card A).choose 2:ℚ)*(1+2*|r|)^(Fintype.card A-2))
    (decay : ∀ t : ℕ, ((14:ℚ)/17)^t*((2*|r|)^2*(t.choose 2:ℚ)*(1+2*|r|)^(t-2))≤256*r^2)
    (sparse : ∀ (A : Type) [Fintype A] [DecidableEq A] (G : SimpleGraph A), (∀ a, ∃ b,G.Adj a b) →
      ((solutions G).card:ℚ)≤3^(Fintype.card A)*((14:ℚ)/17)^(Fintype.card A)) :
    |weighted G (fun a => oneWeight a r)-((solutions G).card:ℚ)|≤(3:ℚ)^n*(256*r^2) := by
  classical
  letI : DecidablePred (· ∈ activeSet G) := Classical.decPred _
  let S := activeSet G
  let U := (Sᶜ : Set (Fin n))
  let T := G.induce S
  let m := Fintype.card S
  let k := Fintype.card U
  have c : m+k=n := by
    have x := Fintype.card_congr (Equiv.Set.sumCompl S)
    simpa only [Fintype.card_sum,Fintype.card_fin,S,U,m,k] using x
  have weight := activeColor G (fun a => oneWeight a r)
  have ordinary := activeColor G (fun _ => 1)
  simp only [unitMass] at weight
  have h : (∑ _a : Tint,(1:ℚ))=3 := by simp [sum_const,nsmul_eq_mul]
  rw [h,weightedOne,weightedOne] at ordinary
  rw [weight,ordinary]
  change |weighted T (fun a => oneWeight a r)*(3:ℚ)^k - ((solutions T).card:ℚ)*3^k|≤_
  rw [← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(3:ℚ)^k)]
  let E := (2*|r|)^2*(m.choose 2:ℚ)*(1+2*|r|)^(m-2)
  have pos : 0≤E := by unfold E; positivity
  have a : |weighted T (fun a => oneWeight a r)-((solutions T).card:ℚ)|≤
      ((solutions T).card:ℚ)*E := weightError T r (quad S)
  have b : ((solutions T).card:ℚ)≤3^m*((14:ℚ)/17)^m := sparse S T (activeInduced G)
  have e : |weighted T (fun a => oneWeight a r)-((solutions T).card:ℚ)|≤(3:ℚ)^m*(256*r^2) := by
    calc
      _ ≤ _ := a
      _ ≤ ((3:ℚ)^m*((14:ℚ)/17)^m)*E := mul_le_mul_of_nonneg_right b pos
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (decay m) (by positivity)
  refine (mul_le_mul_of_nonneg_right e (by positivity : 0≤(3:ℚ)^k)).trans_eq ?_
  calc
    _ = ((3:ℚ)^m*(3:ℚ)^k)*(256*r^2) := by ring
    _ = _ := by rw [← pow_add,c]

theorem quadraticProduct {A : Type} [DecidableEq A] (S : Finset A) (f : A→ℚ)
    {d : ℚ} (d0 : 0≤d) (cap : ∀ i∈S, |f i|≤d) :
    |(∏ i∈S,(1+f i))-1-(∑ i∈S,f i)| ≤ d^2*(S.card.choose 2:ℚ)*(1+d)^(S.card-2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S no ih =>
    have c := cap x (mem_insert_self _ _)
    have p : ∀ i ∈ S, |f i|≤d := fun i hi => cap i (mem_insert_of_mem hi)
    specialize ih p
    rw [prod_insert no,sum_insert no,card_insert_of_notMem no]
    let a := ∏ i∈S,(1+f i)
    let b := ∑ i∈S,f i
    have tr : (1+f x)*a-1-(f x+b)=(1+f x)*(a-1-b)+f x*b := by ring
    change |(1+f x)*a-1-(f x+b)|≤_
    rw [tr]
    have e : |b|≤((S.card:ℕ):ℚ)*d := by
      calc
        _ ≤ ∑ i∈S,|f i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i∈S,d := sum_le_sum p
        _ = _ := by simp [sum_const,nsmul_eq_mul]
    have z : |(1:ℚ)+f x|≤1+d := by
      have h := abs_add_le (1:ℚ) (f x)
      simp only [abs_one] at h
      linarith
    have R : |a-1-b|≤d^2*(S.card.choose 2:ℚ)*(1+d)^(S.card-2) := ih
    have k1 := mul_le_mul z R (abs_nonneg _) (by positivity : 0≤1+d)
    have k2 := mul_le_mul c e (abs_nonneg _) d0
    calc
      _ ≤ |(1+f x)*(a-1-b)|+|f x*b| := abs_add_le _ _
      _ ≤ (1+d)*(d^2*(S.card.choose 2:ℚ)*(1+d)^(S.card-2))+d*((S.card:ℚ)*d) := by
        simpa only [abs_mul] using add_le_add k1 k2
      _ ≤ _ := by
        let n := S.card
        have choose : ((n+1).choose 2:ℚ)=(n.choose 2:ℚ)+(n:ℚ) := by
          rw [show (n+1).choose 2=n.choose 1+n.choose 2 from Nat.choose_succ_succ n 1]
          simp [add_comm]
        change (1+d)*(d^2*(n.choose 2:ℚ)*(1+d)^(n-2))+d*((n:ℚ)*d)≤_
        by_cases small : n<2
        · rw [Nat.choose_eq_zero_of_lt small,Nat.cast_zero] at choose ⊢
          rw [choose]
          have h : n+1-2=0 := by omega
          rw [h,pow_zero]
          ring_nf
          linarith
        · rw [choose,show n+1-2=n-2+1 by omega,pow_succ]
          have pos : 1≤(1+d)^(n-2)*(1+d) := by
            rw [← pow_succ]
            exact one_le_pow₀ (by linarith)
          have h := mul_le_mul_of_nonneg_left pos (by positivity : 0≤d^2*(n:ℚ))
          have e := add_le_add_left h ((1+d)*(d^2*(n.choose 2:ℚ)*(1+d)^(n-2)))
          convert e using 1 <;> ring

theorem binomDecay (n : ℕ) :
    (n.choose 2:ℚ)*((7:ℚ)/8)^(n-2)≤64 := by
  by_cases h : n<2
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul]
    norm_num
  have v := add_pow ((1:ℚ)/8) (7/8) n
  have u : (∑ i∈range (n+1), (1/8:ℚ)^i*(7/8:ℚ)^(n-i)*(n.choose i:ℚ))=1 := by
    rw [← v]
    norm_num
  have z := single_le_sum (f:=fun i => (1/8:ℚ)^i*(7/8:ℚ)^(n-i)*(n.choose i:ℚ))
    (fun i (_ : i∈range (n+1)) => by positivity) (show 2∈range (n+1) by simp; omega)
  rw [u] at z
  norm_num at z
  linarith

theorem remainderDecay {t : ℕ} {r : ℚ} (bound : |r|≤1/32) :
    ((14:ℚ)/17)^t*((2*|r|)^2*(t.choose 2:ℚ)*(1+2*|r|)^(t-2))≤256*r^2 := by
  by_cases ha : t<2
  · rw [Nat.choose_eq_zero_of_lt ha,Nat.cast_zero,mul_zero,zero_mul,mul_zero]
    positivity
  have h : t=t-2+2 := by omega
  have e : ((14:ℚ)/17)^t*(1+2*|r|)^(t-2)≤((7:ℚ)/8)^(t-2) := by
    calc
      _ = ((14/17:ℚ)^2)*(((14:ℚ)/17)*(1+2*|r|))^(t-2) := by
        nth_rw 1 [h]
        simp only [pow_add,mul_pow]
        ring
      _ ≤ ((14/17:ℚ)^2)*(7/8:ℚ)^(t-2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply pow_le_pow_left₀ (by positivity)
        linarith
      _ ≤ _ := by
        have a : ((14:ℚ)/17)^2≤1 := by norm_num
        simpa using mul_le_mul_of_nonneg_right a
          (by positivity : 0≤((7:ℚ)/8)^(t-2))
  calc
    _ = (4*r^2*(t.choose 2:ℚ))*(((14:ℚ)/17)^t*(1+2*|r|)^(t-2)) := by
      rw [mul_pow,sq_abs]
      ring
    _ ≤ (4*r^2*(t.choose 2:ℚ))*((7:ℚ)/8)^(t-2) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = (4*r^2)*((t.choose 2:ℚ)*((7:ℚ)/8)^(t-2)) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (binomDecay t) (by positivity : 0≤4*r^2)
      linarith

noncomputable def cutSet {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (S : Finset A) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ : Finset (A×A)).filter (fun z => G.Adj z.1 z.2 ∧ ¬(z.1∈S ↔ z.2∈S))

theorem cutMem {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (S : Finset A) (u v : A) :
    (u,v)∈cutSet G S ↔ G.Adj u v ∧ ¬(u∈S ↔ v∈S) := by simp [cutSet]

def toggle {A : Type} [DecidableEq A] (S : Finset A) (u : A) :=
  if u∈S then S.erase u else insert u S

theorem toggleSame {A : Type} [DecidableEq A] (S : Finset A) {u v : A} (h : v≠u) :
    v∈toggle S u ↔ v∈S := by unfold toggle; split_ifs <;> simp [h]

theorem toggleDiff {A : Type} [DecidableEq A] (S : Finset A) (u : A) :
    u∈toggle S u ↔ u∉S := by unfold toggle; split_ifs with h <;> simp [h]

theorem cutCover {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (active : ∀ a, ∃ b,G.Adj a b) :
    ∃ S : Finset A, 2*S.card≤Fintype.card A ∧ ∀ u∉S, ∃ v∈S,G.Adj u v := by
  classical
  obtain ⟨S,_,max⟩ := exists_max_image (univ : Finset (Finset A)) (fun S => (cutSet G S).card)
    (⟨∅,mem_univ _⟩ : (univ : Finset (Finset A)).Nonempty)
  have dom (u : A) : ∃ v, G.Adj u v ∧ ¬(u∈S ↔ v∈S) := by
    by_contra absent
    have same (v : A) (adj : G.Adj u v) : u∈S ↔ v∈S := by
      by_contra h
      exact absent ⟨v,adj,h⟩
    let T := toggle S u
    have sub : cutSet G S⊆cutSet G T := by
      rintro ⟨a,b⟩ h
      obtain ⟨adj,different⟩ := (cutMem _ _ _ _).mp h
      have da : a≠u := by
        rintro rfl
        exact different (same b adj)
      have db : b≠u := by
        rintro rfl
        exact different (same a (G.symm.symm _ _ adj)).symm
      exact (cutMem _ _ _ _).mpr ⟨adj,by change ¬(a∈toggle S u ↔ b∈toggle S u); rwa [toggleSame S da,toggleSame S db]⟩
    obtain ⟨v,adj⟩ := active u
    have adjNe : v≠u := fun h => G.loopless.irrefl u (h ▸ adj)
    have old : (u,v)∉cutSet G S := fun h => ((cutMem _ _ _ _).mp h).2 (same v adj)
    have new : (u,v)∈cutSet G T := (cutMem _ _ _ _).mpr ⟨adj,by
      change ¬(u∈toggle S u ↔ v∈toggle S u)
      rw [toggleDiff,toggleSame _ adjNe,← same v adj]
      tauto⟩
    let P := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => old (eq.symm ▸ new)⟩
    exact (not_lt_of_ge (max _ (mem_univ _))) (card_lt_card P)
  by_cases small : 2*S.card≤Fintype.card A
  · refine ⟨S,small,fun u notU => ?_⟩
    obtain ⟨v,adj,cross⟩ := dom u
    exact ⟨v,by_contra (fun hn => cross (⟨fun h => (notU h).elim,fun h => (hn h).elim⟩)),adj⟩
  · refine ⟨Sᶜ,?_,fun u notU => ?_⟩
    · rw [card_compl]
      omega
    · have uS : u∈S := by simpa using notU
      obtain ⟨v,adj,cross⟩ := dom u
      refine ⟨v,mem_compl.mpr ?_,adj⟩
      intro vS
      exact cross ⟨fun _ => vS,fun _ => uS⟩

def restTint (a x : Fin 3) : Bool := x=a+1

theorem restUnique : ∀ a x y : Fin 3, x≠a → y≠a → restTint a x=restTint a y → x=y := by
  decide +kernel

theorem sparseArithmetic {s n : ℕ} (h : 2*s≤n) :
    (3:ℚ)^s*2^(n-s) ≤ 3^n*((14:ℚ)/17)^n := by
  let d := n-2*s
  have eq : n=s+s+d := by unfold d; omega
  have sq : (6:ℚ)≤(42/17:ℚ)^2 := by norm_num
  have one : (2:ℚ)≤(42/17:ℚ) := by norm_num
  calc
    _ = (6:ℚ)^s*2^d := by
      rw [show n-s=s+d by omega,pow_add,← mul_assoc,← mul_pow]
      norm_num
    _ ≤ ((42/17:ℚ)^2)^s*(42/17:ℚ)^d :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) sq _) (pow_le_pow_left₀ (by norm_num) one _)
        (by positivity) (by positivity)
    _ = (42/17:ℚ)^n := by rw [← pow_mul,← pow_add,show 2*s+d=n by omega]
    _ = _ := by rw [← mul_pow]; norm_num

theorem sparseCount {A : Type} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (active : ∀ a, ∃ b,G.Adj a b) :
    ((solutions G).card:ℚ) ≤ 3^(Fintype.card A)*((14:ℚ)/17)^(Fintype.card A) := by
  classical
  obtain ⟨S,small,neigh⟩ := cutCover G active
  let C := solutions G
  let W := (Sᶜ : Finset A)
  have near (x : W) : ∃ y∈S,G.Adj x.val y := neigh x.val (mem_compl.mp x.property)
  choose parent mem adjacent using near
  let enc (f : C) : (↥S → Fin 3) × (↥W → Bool) :=
    (fun s => f.val s.val,fun w => restTint (f.val (parent w)) (f.val w.val))
  have inj : Function.Injective enc := by
    intro f g e
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    change (fun s : S => f.val s.val)=(fun s : S => g.val s.val) at a
    change (fun s : W => restTint (f.val (parent s)) (f.val s.val))=
      (fun s : W => restTint (g.val (parent s)) (g.val s.val)) at b
    apply Subtype.ext
    funext x
    by_cases h : x∈S
    · exact congrFun a ⟨x,h⟩
    · let w : W := ⟨x,mem_compl.mpr h⟩
      have p := congrFun a ⟨parent w,mem w⟩
      have hx := (solutionMem _ _ |>.mp f.property) _ _ (adjacent w)
      have hy := (solutionMem _ _ |>.mp g.property) _ _ (adjacent w)
      have v := congrFun b w
      change restTint (f.val (parent w)) (f.val x)=restTint (g.val (parent w)) (g.val x) at v
      change f.val (parent w)=g.val (parent w) at p
      rw [p] at v hx
      exact restUnique _ _ _ hx hy v
  have z := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,W,card_compl] at z
  have h := sparseArithmetic small
  exact (by exact_mod_cast z : (C.card:ℚ)≤(3:ℚ)^S.card*2^(Fintype.card A-S.card)).trans h

theorem upperRound {n m : ℕ} (size : 512*3^n < 4^m) : rounds (n:=n) (pathGraph m) := by
  intro G
  let r := bias (pathGraph m) (0:Fin (m+1)) (Fin.last m)
  have val : |r|=1/(2:ℚ)^m := pathBias m
  have large : 5 ≤ m := by
    by_contra h
    have a : 4^m≤4^4 := Nat.pow_le_pow_right (by decide) (by omega)
    have b : 1≤(3:ℕ)^n := Nat.one_le_pow n _ (by decide)
    have c := Nat.mul_le_mul_left 512 b
    norm_num at a c
    omega
  have rsmall : |r|≤1/32 := by
    rw [val]
    have h : (2:ℚ)^5≤(2:ℚ)^m := pow_le_pow_right₀ (by norm_num) large
    have s := div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤1) (by positivity : 0<(2:ℚ)^5) h
    norm_num at s
    simpa only [one_div] using s
  have d : r^2=1/(4:ℚ)^m := by rw [← sq_abs,val,reciprocalSquare]
  have pos : 0<(rootSet (pathGraph m) 0).card := by rw [(pathCounts m).1]; positivity
  have w := scaledBundle (pathGraph m) 0 (Fin.last m) G pos
  simp only [Fintype.card_fin] at w
  change 2*|(↑(bundles (pathGraph m) 0 (Fin.last m) G).card:ℚ)*3^n/
      ((rootSet (pathGraph m) 0).card:ℚ)^n-((solutions G).card:ℚ)|<1
  rw [w]
  have e := upperBridge G r (fun A _ f h => by
    classical
    simpa only [card_univ] using quadraticProduct (univ : Finset A) f (by positivity)
      (fun a _ => h a)) (fun _ => remainderDecay rsmall) (fun _ _ _ G active => sparseCount G active)
  change |(∑ c∈solutions G, ∏ i : Fin n, oneWeight (c i) r)-((solutions G).card:ℚ)|≤_ at e
  change 2*|(∑ c∈solutions G, ∏ i : Fin n, oneWeight (c i) r)-((solutions G).card:ℚ)|<1
  refine (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℚ)≤2)).trans_lt ?_
  rw [d]
  have f : (512:ℚ)*(3:ℚ)^n < (4:ℚ)^m := by exact_mod_cast size
  have h : (512:ℚ)*3^n/(4:ℚ)^m<1 := (div_lt_iff₀ (by positivity)).mpr (by rwa [one_mul])
  convert h using 1 <;> ring

theorem pathIdentity {m : ℕ} (G : SimpleGraph (Fin (m+1)))
    (a : ∀ i j,G.Adj i j ↔ i.val+1=j.val ∨ j.val+1=i.val) : G=pathGraph m := by
  apply SimpleGraph.ext
  funext i j
  exact propext (a i j)

end PEqualNP.Outside.L_meta_61234_aux

open PEqualNP.Outside.L_meta_61234_aux in
theorem PEqualNP.Outside.L_meta_61234 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m : Nat), 2 ≤ n → 0 < m →
  let V := Fin (m+1)
  let root : V := 0
  let tip : V := Fin.last m
  let proper := fun (G : SimpleGraph (Fin n)) (z : Fin n → Fin 3) =>
    ∀ i j, G.Adj i j → z i ≠ z j
  let ans := fun (G : SimpleGraph (Fin n)) =>
    ((Finset.univ : Finset (Fin n → Fin 3)).filter (proper G)).card
  let rooted := fun (H : SimpleGraph V) (c : V → Fin 3) =>
    c root = 0 ∧ ∀ i j, H.Adj i j → c i ≠ c j
  let weight := fun (H : SimpleGraph V) =>
    ((Finset.univ : Finset (V → Fin 3)).filter (rooted H)).card
  let count := fun (H : SimpleGraph V) (G : SimpleGraph (Fin n)) =>
    ((Finset.univ : Finset (Fin n → V → Fin 3)).filter (fun f =>
      (∀ i, rooted H (f i)) ∧ proper G (fun i => f i tip))).card
  let rounds := fun (H : SimpleGraph V) => ∀ G : SimpleGraph (Fin n),
    2 * |(count H G : ℚ) * 3^n / (weight H : ℚ)^n - (ans G : ℚ)| < 1
  (∀ H : SimpleGraph V, (∀ x, Relation.ReflTransGen H.Adj root x) →
    (∃ side : V → Bool, ∀ i j, H.Adj i j → side i ≠ side j) →
    rounds H → 4*3^(n-1) < 4^m) ∧
  (∀ P : SimpleGraph V, (∀ i j, P.Adj i j ↔ i.val+1 = j.val ∨ j.val+1 = i.val) →
    512*3^n < 4^m → rounds P) := by
  intro n m n2 positive
  dsimp only
  have eq (H : SimpleGraph (Fin (m+1))) :
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
       ∀ G : SimpleGraph (Fin n),
          2 * |(((Finset.univ : Finset (Fin n → Fin (m+1) → Fin 3)).filter (fun f =>
            (∀ i, f i 0 = 0 ∧ ∀ u v, H.Adj u v → f i u ≠ f i v) ∧
            ∀ i j, G.Adj i j → f i (Fin.last m) ≠ f j (Fin.last m))).card:ℚ) * 3^n /
          (((Finset.univ : Finset (Fin (m+1) → Fin 3)).filter (fun f =>
            f 0=0 ∧ ∀ i j, H.Adj i j → f i ≠ f j)).card:ℚ)^n -
          (((Finset.univ : Finset (Fin n → Fin 3)).filter (fun f =>
            ∀ i j, G.Adj i j → f i ≠ f j)).card:ℚ)| < 1) ↔
      rounds (n:=n) H := by
    unfold rounds
    apply forall_congr'
    intro G
    have f :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
         (Finset.univ : Finset (Fin n → Fin (m+1) → Fin 3)).filter (fun f =>
          (∀ i, f i 0 = 0 ∧ ∀ u v, H.Adj u v → f i u ≠ f i v) ∧
          ∀ i j, G.Adj i j → f i (Fin.last m) ≠ f j (Fin.last m))) = bundles H 0 (Fin.last m) G := by
      ext f
      simp [Finset.mem_filter,bundleMem,rooted,proper]
    have w :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
         (Finset.univ : Finset (Fin (m+1) → Fin 3)).filter (fun f =>
          f 0=0 ∧ ∀ i j,H.Adj i j → f i≠f j)) = rootSet H 0 := by
      ext f
      simp [rootMem,rooted,proper]
    have a :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
         (Finset.univ : Finset (Fin n → Fin 3)).filter (fun f =>
          ∀ i j,G.Adj i j → f i≠f j)) = solutions G := by
      ext f
      simp [solutionMem,proper]
    rw [f,w,a]
  constructor
  · intro H conn ⟨side,hs⟩ h
    exact lowerRound n2 H conn side hs ((eq _).mp h)
  · intro P path large
    apply (eq _).mpr
    rw [pathIdentity P path]
    exact upperRound large
