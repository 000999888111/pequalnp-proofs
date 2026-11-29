import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_689_aux

open Finset

abbrev Colour := ZMod 3
abbrev Word (t : ℕ) := Fin t → Colour
abbrev Vert (t a : ℕ) := Fin t ⊕ Fin a
abbrev Node (m : ℕ) := Fin (m+1)

inductive Anc {m : ℕ} (p : Node m → Node m) (i : Node m) : Node m → Prop
  | here : Anc p i i
  | down {j : Node m} : j≠0 → Anc p i (p j) → Anc p i j

theorem ancLe {m : ℕ} {p : Node m→Node m} (decr : ∀ j,j≠0 → p j<j)
    {i j : Node m} (h : Anc p i j) : i≤j := by
  induction h with
  | here => rfl
  | @down k nz _ ih => exact ih.trans (decr k nz).le

theorem ancTrans {m : ℕ} {p : Node m→Node m} {i j k : Node m} (h : Anc p i j) (g : Anc p j k) :
    Anc p i k := by
  induction g with
  | here => exact h
  | down nz _ ih => exact .down nz ih

theorem ancStep {m : ℕ} {p : Node m→Node m} {i k : Node m} (h : Anc p i k) (ne : k≠i) :
    k≠0 ∧ Anc p i (p k) := by
  cases h with
  | here => exact (ne rfl).elim
  | down nz ch => exact ⟨nz,ch⟩

theorem ancCompare {m : ℕ} {p : Node m→Node m} {i j k : Node m} (h : Anc p i k) (g : Anc p j k) :
    Anc p i j ∨ Anc p j i := by
  induction h with
  | here => exact .inr g
  | @down k nz h ih =>
    by_cases kj : k=j
    · subst k
      exact .inl (.down nz h)
    · exact ih (ancStep g kj).2

theorem rootAnc {m : ℕ} {p : Node m→Node m} (decr : ∀ j,j≠0 → p j<j) (j : Node m) :
    Anc p 0 j := by
  have go : ∀ k : ℕ,∀ j : Node m,j.val=k → Anc p 0 j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j eq
      by_cases h : j=0
      · subst j; exact .here
      · have lt : (p j).val<k := eq ▸ decr j h
        exact .down h (ih _ lt _ rfl)
  exact go _ j rfl

def childOf {m : ℕ} (p : Node m→Node m) (j k : Node m) :=
  k≠0 ∧ p k=j

theorem childAnc {m : ℕ} {p : Node m→Node m} {j k : Node m} (c : childOf p j k) : Anc p j k :=
  .down c.1 (c.2.symm ▸ Anc.here)

theorem ancChild {m : ℕ} {p : Node m→Node m} {j r : Node m} (h : Anc p j r) :
    r=j ∨ ∃ k,childOf p j k ∧ Anc p k r := by
  induction h with
  | here => exact .inl rfl
  | @down s nz _ ih =>
    rcases ih with q|⟨k,c,ak⟩
    · exact .inr ⟨s,⟨nz,q⟩,.here⟩
    · exact .inr ⟨k,c,.down nz ak⟩

theorem siblingsDisjoint {m : ℕ} {p : Node m→Node m} (decr : ∀ j,j≠0 → p j<j)
    {j k l r : Node m} (c : childOf p j k) (d : childOf p j l) (ne : k≠l)
    (h : Anc p k r) (g : Anc p l r) : False := by
  have lt : j<k := c.2 ▸ decr k c.1
  have lu : j<l := d.2 ▸ decr l d.1
  rcases ancCompare h g with a|a
  · have a' : Anc p k j := d.2 ▸ (ancStep a ne.symm).2
    exact (not_le_of_gt lt) (ancLe decr a')
  · have a' : Anc p l j := c.2 ▸ (ancStep a ne).2
    exact (not_le_of_gt lu) (ancLe decr a')

def introAt {t a m : ℕ} (p : Node m→Node m) (bags : Node m→Finset (Vert t a))
    (v : Vert t a) (j : Node m) :=
  v∈bags j ∧ (j=0 ∨ v∉bags (p j))

structure Owners {t a m : ℕ} (p : Node m→Node m) (bags : Node m→Finset (Vert t a)) where
  own : Vert t a→Node m
  top : ∀ v,introAt p bags v (own v)
  unique : ∀ v j,introAt p bags v j → j=own v

noncomputable def owners {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (h : ∀ v,∃! j,introAt p bags v j) : Owners p bags :=
  ⟨fun v => Classical.choose (h v),fun v => (Classical.choose_spec (h v)).1,
    fun v j jh => (Classical.choose_spec (h v)).2 j jh⟩

theorem ownerUp {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (o : Owners p bags) {v : Vert t a} {j : Node m}
    (h : v∈bags j) (own : j≠o.own v) : v∈bags (p j) := by
  by_contra he
  exact own (o.unique v j ⟨h,.inr he⟩)

theorem ownerAnc {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (decr : ∀ j,j≠0 → p j<j) (o : Owners p bags) (v : Vert t a) (j : Node m)
    (h : v∈bags j) : Anc p (o.own v) j := by
  have aux : ∀ k : ℕ,∀ j : Node m, j.val=k → v∈bags j → Anc p (o.own v) j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j eq mem
      by_cases same : j=o.own v
      · exact same.symm ▸ Anc.here
      have nz : j≠0 := fun h => same (o.unique v j ⟨mem,.inl h⟩)
      have smaller : (p j).val<k := eq ▸ decr j nz
      exact .down nz (ih _ smaller _ rfl (ownerUp o mem same))
  exact aux _ j rfl h

theorem followBag {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (o : Owners p bags) {v : Vert t a} {j r : Node m}
    (h : Anc p j r) (outside : ¬Anc p j (o.own v)) (rmem : v∈bags r) : v∈bags j := by
  induction h with
  | here => exact rmem
  | @down k nz ch ih =>
    have ne : k≠o.own v := fun eq => outside (eq ▸ Anc.down nz ch)
    exact ih (ownerUp o rmem ne)

def sep {t a : ℕ} (G : SimpleGraph (Vert t a)) (B : Finset (Vert t a)) (S : Finset (Fin t)) :=
  ∃ pick : Vert t a→Prop,
    (∀ i,pick (Sum.inl i) ↔ i∈S) ∧
      ∀ v u,G.Adj v u → pick v → ¬pick u → v∈B ∨ u∈B

theorem sepUnion {t a : ℕ} {G : SimpleGraph (Vert t a)} {B : Finset (Vert t a)} {S T : Finset (Fin t)}
    (aS : sep G B S) (aT : sep G B T) : sep G B (S∪T) := by
  obtain ⟨f,fp,fs⟩ := aS
  obtain ⟨g,gp,gs⟩ := aT
  refine ⟨fun v => f v ∨ g v,fun i => ?_,fun v u e y n => ?_⟩
  · change (f (Sum.inl i) ∨ g (Sum.inl i)) ↔ i∈S∪T
    rw [fp,gp,mem_union]
  · exact y.elim (fun h => fs v u e h (fun i => n (.inl i))) (fun h => gs v u e h (fun i => n (.inr i)))

theorem sepPin {t a : ℕ} {G : SimpleGraph (Vert t a)} {B : Finset (Vert t a)}
    (i : Fin t) (h : Sum.inl i∈B) : sep G B {i} := by
  exact ⟨(· = Sum.inl i),fun j => by simp,fun _ _ _ a _ => .inl (a.symm ▸ h)⟩

theorem sepEmpty {t a : ℕ} {G : SimpleGraph (Vert t a)} {B : Finset (Vert t a)} :
    sep G B ∅ :=
  ⟨fun _ => False,fun _ => by simp,fun _ _ _ h _ => h.elim⟩

noncomputable def pinsBelow {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (o : Owners p bags) (j : Node m) : Finset (Fin t) := by
  classical exact univ.filter fun i => Anc p j (o.own (Sum.inl i))

theorem pinsMem {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    {o : Owners p bags} {j : Node m} {i : Fin t} :
    i∈pinsBelow o j ↔ Anc p j (o.own (Sum.inl i)) := by
  classical simp [pinsBelow]

theorem childSep {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (decr : ∀ j,j≠0→p j<j) (o : Owners p bags) (G : SimpleGraph (Vert t a))
    (seen : ∀ v u,G.Adj v u → ∃ j,v∈bags j ∧ u∈bags j)
    {j k : Node m} (c : childOf p j k) : sep G (bags j) (pinsBelow o k) := by
  refine ⟨fun v => Anc p k (o.own v),fun _ => pinsMem.symm,?_⟩
  intro v u ed inK outK
  obtain ⟨r,vr,ur⟩ := seen v u ed
  have ar := ancTrans inK (ownerAnc decr o v r vr)
  have uk := followBag o ar outK ur
  have uh := ownerUp o uk (fun eq => outK (eq ▸ Anc.here))
  exact .inr (c.2 ▸ uh)

structure Plan {t : ℕ} (allowed : Finset (Fin t)→Finset (Fin t)→Finset (Fin t)→Prop)
    (U : Finset (Fin t)) where
  F : Finset (Finset (Fin t))
  root : U∈F
  sub : ∀ S∈F,S⊆U
  singles : ∀ i∈U,{i}∈F
  laminar : ∀ S∈F,∀ T∈F,S⊆T ∨ T⊆S ∨ Disjoint S T
  forks : ∀ S∈F,2≤S.card → ∃ A∈F,∃ B∈F,
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A∪B=S ∧ allowed S A B

def planEmpty {t : ℕ} (P : Finset (Fin t)→Finset (Fin t)→Finset (Fin t)→Prop) :
    Plan P ∅ := by
  refine ⟨{∅},mem_singleton_self _,?_,?_,?_,?_⟩
  · intro S m; rw [mem_singleton.mp m]
  · intro i h; exact (notMem_empty _ h).elim
  · intro S sm T tm; rw [mem_singleton.mp sm,mem_singleton.mp tm]; exact .inl le_rfl
  · intro S sm s; rw [mem_singleton.mp sm,card_empty] at s; omega

def planOne {t : ℕ} (P : Finset (Fin t)→Finset (Fin t)→Finset (Fin t)→Prop) (i : Fin t) :
    Plan P {i} := by
  refine ⟨{{i}},mem_singleton_self _,?_,?_,?_,?_⟩
  · intro S m; rw [mem_singleton.mp m]
  · intro j h; rw [mem_singleton.mp h]; exact mem_singleton_self _
  · intro S sm T tm; rw [mem_singleton.mp sm,mem_singleton.mp tm]; exact .inl le_rfl
  · intro S sm s; rw [mem_singleton.mp sm,card_singleton] at s; omega

def planMerge {t : ℕ} {P : Finset (Fin t)→Finset (Fin t)→Finset (Fin t)→Prop}
    {U V : Finset (Fin t)} (u : Plan P U) (v : Plan P V) (dis : Disjoint U V)
    (allowed : P (U∪V) U V) : Plan P (U∪V) := by
  classical
  by_cases ne : U.Nonempty ∧ V.Nonempty
  · let J := insert (U∪V) (u.F∪v.F)
    have parts (S : Finset (Fin t)) : S∈J ↔ S=U∪V ∨ S∈u.F ∨ S∈v.F := by simp only [J,mem_insert,mem_union]
    have sub (S : Finset (Fin t)) (m : S∈J) : S⊆U∪V := by
      rcases (parts S).mp m with rfl|a|b
      · rfl
      · exact (u.sub S a).trans subset_union_left
      · exact (v.sub S b).trans subset_union_right
    have l (S : Finset (Fin t)) (m : S∈u.F) : S∈J := (parts S).mpr (.inr (.inl m))
    have r (S : Finset (Fin t)) (m : S∈v.F) : S∈J := (parts S).mpr (.inr (.inr m))
    refine ⟨J,(parts _).mpr (.inl rfl),sub,?_,?_,?_⟩
    · intro i m
      rcases mem_union.mp m with a|b
      · exact l _ (u.singles i a)
      · exact r _ (v.singles i b)
    · intro S sm T tm
      rcases (parts S).mp sm with rfl|a|b
      · exact .inr (.inl (sub T tm))
      · rcases (parts T).mp tm with rfl|c|c
        · exact .inl (sub S sm)
        · exact u.laminar S a T c
        · exact .inr (.inr (dis.mono (u.sub S a) (v.sub T c)))
      · rcases (parts T).mp tm with rfl|c|c
        · exact .inl (sub S sm)
        · exact .inr (.inr (dis.symm.mono (v.sub S b) (u.sub T c)))
        · exact v.laminar S b T c
    · intro S hm sc
      rcases (parts S).mp hm with rfl|a|b
      · exact ⟨U,l _ u.root,V,r _ v.root,ne.1,ne.2,dis,rfl,allowed⟩
      · obtain ⟨A,aa,B,bb,an,bn,d,e,c⟩ := u.forks S a sc
        exact ⟨A,l _ aa,B,l _ bb,an,bn,d,e,c⟩
      · obtain ⟨A,aa,B,bb,an,bn,d,e,c⟩ := v.forks S b sc
        exact ⟨A,r _ aa,B,r _ bb,an,bn,d,e,c⟩
  · by_cases emp : U=∅
    · simpa [emp] using v
    · have h : V=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h => ne ⟨Finset.nonempty_iff_ne_empty.mpr emp,h⟩)
      simpa [h] using u

theorem assembly {t a : ℕ} {ι : Type} [DecidableEq ι]
    {P : Finset (Fin t)→Finset (Fin t)→Finset (Fin t)→Prop}
    {G : SimpleGraph (Vert t a)} {B : Finset (Vert t a)} (groups : Finset ι) (pin : ι→Finset (Fin t))
    (disj : (↑groups : Set ι).PairwiseDisjoint pin)
    (allowed : ∀ A C,Disjoint A C → sep G B A → sep G B C → P (A∪C) A C)
    (each : ∀ i∈groups, Nonempty (Plan P (pin i)) ∧ sep G B (pin i)) :
    Nonempty (Plan P (groups.biUnion pin)) ∧ sep G B (groups.biUnion pin) := by
  induction groups using Finset.induction_on with
  | empty => simpa using (show Nonempty (Plan P ∅) ∧ sep G B ∅ from ⟨⟨planEmpty P⟩,sepEmpty⟩)
  | @insert j grp out ih =>
    have gd : (↑grp : Set ι).PairwiseDisjoint pin := by
      intro i hi k hk h
      exact disj (mem_insert_of_mem hi) (mem_insert_of_mem hk) h
    obtain ⟨⟨a⟩,aS⟩ := ih gd (fun i hi => each i (mem_insert_of_mem hi))
    obtain ⟨⟨b⟩,bS⟩ := each j (mem_insert_self _ _)
    have h : Disjoint (pin j) (grp.biUnion pin) := by
      apply Finset.disjoint_left.mpr
      intro i hi hm
      obtain ⟨k,km,hk⟩ := mem_biUnion.mp hm
      have dk := disj (mem_insert_self j grp) (mem_insert_of_mem km) (fun e => out (e.symm ▸ km))
      exact (Finset.disjoint_left.mp dk) hi hk
    rw [biUnion_insert]
    exact ⟨⟨planMerge b a h (allowed _ _ h bS aS)⟩,sepUnion bS aS⟩

noncomputable def children {m : ℕ} (p : Node m→Node m) (j : Node m) : Finset (Node m) := by
  classical exact univ.filter (childOf p j)

theorem childrenMem {m : ℕ} {p : Node m→Node m} {j k : Node m} :
    k∈children p j ↔ childOf p j k := by classical simp [children]

def localPins {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (o : Owners p bags) (j : Node m) : Finset (Fin t) := univ.filter (fun i => o.own (Sum.inl i)=j)

theorem localMem {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    {o : Owners p bags} {j : Node m} {i : Fin t} :
    i∈localPins o j ↔ o.own (Sum.inl i)=j := by simp [localPins]

theorem splitPins {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (o : Owners p bags) (j : Node m) :
    pinsBelow o j=localPins o j∪(children p j).biUnion (pinsBelow o) := by
  ext i
  rw [pinsMem,mem_union,localMem,mem_biUnion]
  simp only [childrenMem,pinsMem]
  constructor
  · exact ancChild
  · rintro (e|⟨k,ck,a⟩)
    · exact e.symm ▸ Anc.here
    · exact ancTrans (childAnc ck) a

theorem makePlan {t a m : ℕ} {p : Node m→Node m} {bags : Node m→Finset (Vert t a)}
    (decr : ∀ j,j≠0→p j<j) (o : Owners p bags) (G : SimpleGraph (Vert t a))
    (edgeBag : ∀ v u,G.Adj v u → ∃ j,v∈bags j ∧ u∈bags j)
    {P : Finset (Fin t)→Finset (Fin t)→Finset (Fin t)→Prop}
    (allowed : ∀ j A B,Disjoint A B → sep G (bags j) A → sep G (bags j) B → P (A∪B) A B) :
    Nonempty (Plan P (univ : Finset (Fin t))) := by
  classical
  have go : ∀ r : ℕ,∀ j : Node m,m-j.val=r → Nonempty (Plan P (pinsBelow o j)) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro j eq
      let S := localPins o j
      let K := children p j
      have loc : Nonempty (Plan P S) ∧ sep G (bags j) S := by
        have a := assembly S (fun i => ({i} : Finset (Fin t))) (by
          intro i _ k _ e
          exact disjoint_singleton.mpr e) (allowed j) (by
          intro i hi
          have e := localMem.mp hi
          exact ⟨⟨planOne P i⟩,sepPin i (e ▸ (o.top (Sum.inl i)).1)⟩)
        have ee : S.biUnion (fun i => {i})=S := by ext i; simp
        rwa [ee] at a
      have part : Nonempty (Plan P (K.biUnion (pinsBelow o))) ∧ sep G (bags j) (K.biUnion (pinsBelow o)) := by
        refine assembly K (pinsBelow o) ?_ (allowed j) ?_
        · intro k kk l ll kn
          apply Finset.disjoint_left.mpr
          intro i ki li
          exact siblingsDisjoint decr (childrenMem.mp kk) (childrenMem.mp ll) kn (pinsMem.mp ki) (pinsMem.mp li)
        · intro k km
          have child := childrenMem.mp km
          have lt : j.val<k.val := child.2 ▸ decr k child.1
          have kLt := k.isLt
          have smaller : m-k.val<r := by omega
          exact ⟨ih _ smaller k rfl,childSep decr o G edgeBag child⟩
      have dis : Disjoint S (K.biUnion (pinsBelow o)) := by
        apply Finset.disjoint_left.mpr
        intro i hi h
        have ij := localMem.mp hi
        obtain ⟨k,km,ki⟩ := mem_biUnion.mp h
        have q : Anc p k j := ij ▸ pinsMem.mp ki
        have c := childrenMem.mp km
        have lt : j<k := c.2 ▸ decr k c.1
        exact (not_le_of_gt lt) (ancLe decr q)
      obtain ⟨⟨L⟩,ls⟩ := loc
      obtain ⟨⟨R⟩,rs⟩ := part
      rw [splitPins]
      exact ⟨planMerge L R dis (allowed j _ _ dis ls rs)⟩
  have k := go m 0 (by simp)
  have e : pinsBelow o 0=univ := by ext i; simp only [mem_univ,pinsMem,iff_true]; exact rootAnc decr _
  rwa [e] at k

def legal {t a : ℕ} (G : SimpleGraph (Vert t a)) (f : Vert t a→Colour) :=
  ∀ v u,G.Adj v u → f v≠f u

def graphCode {t a : ℕ} (G : SimpleGraph (Vert t a)) (U : Submodule Colour (Word t)) :=
  ∀ x : Word t, x∈U ↔ ∃ z : Fin a→Colour,legal G (Sum.elim x z)

def pinWord {t a : ℕ} (f : Vert t a→Colour) : Word t := fun v => f (Sum.inl v)

theorem fromGraph {t a : ℕ} {G : SimpleGraph (Vert t a)} {U : Submodule Colour (Word t)}
    (recog : graphCode G U) {f : Vert t a→Colour} (h : legal G f) : pinWord f∈U := by
  apply (recog _).mpr
  refine ⟨fun i => f (Sum.inr i),?_⟩
  have eq : Sum.elim (pinWord f) (fun i => f (Sum.inr i))=f := by
    funext v
    cases v <;> rfl
  rwa [eq]

def part {t : ℕ} (S : Finset (Fin t)) (x : Word t) : Word t := fun i =>
  if i∈S then x i else 0

def ind {t : ℕ} (S : Finset (Fin t)) : Word t := part S (fun _ => 1)

noncomputable def words {t : ℕ} (U : Submodule Colour (Word t)) : Finset (Word t) := by
  classical exact univ.filter (fun x => x∈U)

noncomputable def shortWords {t : ℕ} (U : Submodule Colour (Word t)) (S : Finset (Fin t)) :=
  (words U).filter (fun x => ∀ i,i∉S → x i=0)

noncomputable abbrev short {t : ℕ} (U : Submodule Colour (Word t)) (S : Finset (Fin t)) :=
  (shortWords U S).card

theorem wordMem {t : ℕ} {U : Submodule Colour (Word t)} {x : Word t} :
    x∈words U ↔ x∈U := by classical simp [words]

theorem shortMem {t : ℕ} {U : Submodule Colour (Word t)} {S : Finset (Fin t)} {x : Word t} :
    x∈shortWords U S ↔ x∈U ∧ ∀ i,i∉S → x i=0 := by
  classical simp [shortWords,wordMem]

theorem shortPart {t : ℕ} {U : Submodule Colour (Word t)} {S : Finset (Fin t)} {x : Word t}
    (mem : part S x∈U) : part S x∈shortWords U S :=
  shortMem.mpr ⟨mem,fun _ hi => ite_eq_right hi⟩

noncomputable def lift {t a : ℕ} {G : SimpleGraph (Vert t a)} {U : Submodule Colour (Word t)}
    (recog : graphCode G U) (x : ↥(words U)) : Vert t a→Colour :=
  Sum.elim x.val (Classical.choose ((recog x.val).mp (wordMem.mp x.property)))

theorem liftLegal {t a : ℕ} {G : SimpleGraph (Vert t a)} {U : Submodule Colour (Word t)}
    (recog : graphCode G U) (x : ↥(words U)) : legal G (lift recog x) :=
  Classical.choose_spec ((recog x.val).mp (wordMem.mp x.property))

theorem splicePart {t a : ℕ} {G : SimpleGraph (Vert t a)} {U : Submodule Colour (Word t)}
    (recog : graphCode G U) {B : Finset (Vert t a)} {S : Finset (Fin t)} (s : sep G B S)
    {x y : Vert t a→Colour} (hx : legal G x) (hy : legal G y) (same : ∀ v∈B,x v=y v) :
    part S (pinWord x-pinWord y)∈U := by
  classical
  obtain ⟨pick,pin,edges⟩ := s
  let z (v : Vert t a) := if pick v then x v else y v
  have leg : legal G z := by
    intro v u ed
    dsimp only [z]
    by_cases vP : pick v <;> by_cases uP : pick u
    · simpa only [ite_eq_left vP,ite_eq_left uP] using hx v u ed
    · rw [ite_eq_left vP,ite_eq_right uP]
      rcases edges v u ed vP uP with vb|ub
      · rw [same v vb]; exact hy v u ed
      · rw [←same u ub]; exact hx v u ed
    · rw [ite_eq_right vP,ite_eq_left uP]
      rcases edges u v ed.symm uP vP with ub|vb
      · rw [same u ub]; exact hy v u ed
      · rw [←same v vb]; exact hx v u ed
    · simpa only [ite_eq_right vP,ite_eq_right uP] using hy v u ed
  have eq : part S (pinWord x-pinWord y)=pinWord z-pinWord y := by
    funext i
    by_cases hi : i∈S
    · simp [part,z,pinWord,hi,(pin i).mpr hi]
    · have hp : ¬pick (Sum.inl i) := fun h => hi ((pin i).mp h)
      simp [part,z,pinWord,hi,hp]
  rw [eq]
  exact U.sub_mem (fromGraph recog leg) (fromGraph recog hy)

theorem partBreak {t : ℕ} (A B : Finset (Fin t)) (dis : Disjoint A B) (x : Word t) :
    part A x+part B x+part (univ\(A∪B)) x=x := by
  funext i
  have ds := Finset.disjoint_left.mp dis
  by_cases a : i∈A <;> by_cases b : i∈B
  · exact (ds a b).elim
  all_goals simp [part,a,b]

theorem otherPart {t : ℕ} (U : Submodule Colour (Word t)) {A B : Finset (Fin t)}
    (dis : Disjoint A B) {x : Word t} (hx : x∈U) (ha : part A x∈U) (hb : part B x∈U) :
    part (univ\(A∪B)) x∈U := by
  have eq := congrArg (· - (part A x+part B x)) (partBreak A B dis x)
  rw [add_sub_cancel_left] at eq
  rw [eq]
  exact U.sub_mem hx (U.add_mem ha hb)

theorem profileCount {t : ℕ} {ι : Type} [Fintype ι] (U : Submodule Colour (Word t))
    (A B : Finset (Fin t)) (dis : Disjoint A B) (f : ↥(words U)→ι)
    (h : ∀ x y, f x=f y → part A (x.val-y.val)∈U ∧ part B (x.val-y.val)∈U) :
    (words U).card≤Fintype.card ι*(short U A*short U B*short U (univ\(A∪B))) := by
  classical
  let O := univ\(A∪B)
  let z : ↥(words U) := ⟨0,wordMem.mpr U.zero_mem⟩
  let base (i : ι) : ↥(words U) := if h : ∃ x,f x=i then Classical.choose h else z
  have fe (x : ↥(words U)) : f (base (f x))=f x := by
    have h : ∃ y,f y=f x := ⟨x,rfl⟩
    simpa only [base,dite_eq_left h] using Classical.choose_spec h
  let d (x : ↥(words U)) := x.val-(base (f x)).val
  have ab (x : ↥(words U)) : part A (d x)∈U ∧ part B (d x)∈U := h x _ (fe x).symm
  have oc (x : ↥(words U)) : part O (d x)∈U :=
    otherPart U dis (U.sub_mem (wordMem.mp x.property) (wordMem.mp (base (f x)).property)) (ab x).1 (ab x).2
  let code (x : ↥(words U)) :
      ι × (↥(shortWords U A) × ↥(shortWords U B)) × ↥(shortWords U O) :=
    (f x,(⟨part A (d x),shortPart (ab x).1⟩,⟨part B (d x),shortPart (ab x).2⟩),⟨part O (d x),shortPart (oc x)⟩)
  have inject : Function.Injective code := by
    intro x y he
    have feq : f x=f y := congrArg Prod.fst he
    have x₁ : part A (d x)=part A (d y) :=
      congrArg (fun u : ι × (↥(shortWords U A) × ↥(shortWords U B)) × ↥(shortWords U O) => u.2.1.1.val) he
    have x₂ : part B (d x)=part B (d y) :=
      congrArg (fun u : ι × (↥(shortWords U A) × ↥(shortWords U B)) × ↥(shortWords U O) => u.2.1.2.val) he
    have x₃ : part O (d x)=part O (d y) :=
      congrArg (fun u : ι × (↥(shortWords U A) × ↥(shortWords U B)) × ↥(shortWords U O) => u.2.2.val) he
    have full := partBreak A B dis (d x)
    change part A (d x)+part B (d x)+part O (d x)=d x at full
    rw [x₁,x₂,x₃] at full
    have e : d x=d y := full.symm.trans (partBreak A B dis (d y))
    dsimp only [d] at e
    rw [feq] at e
    exact Subtype.ext (by simpa only [sub_add_cancel] using congrArg (· + (base (f y)).val) e)
  have le := Fintype.card_le_of_injective code inject
  simpa only [Fintype.card_prod,Fintype.card_coe] using le

theorem shiftedLegal {t a : ℕ} {G : SimpleGraph (Vert t a)} {x : Vert t a→Colour}
    (h : legal G x) (k : Colour) : legal G (fun v => x v-k) :=
  fun v u adj eq => h v u adj (by simpa only [sub_add_cancel] using congrArg (· + k) eq)

theorem shiftPart {t a : ℕ} {G : SimpleGraph (Vert t a)} {U : Submodule Colour (Word t)}
    (recog : graphCode G U) {B : Finset (Vert t a)} {S : Finset (Fin t)} (s : sep G B S)
    (indU : ind S∈U) (x y : ↥(words U)) {c d : Colour}
    (eq : ∀ v∈B,lift recog x v-c=lift recog y v-d) :
    part S (x.val-y.val)∈U := by
  have mem := splicePart recog s (shiftedLegal (liftLegal recog x) c) (shiftedLegal (liftLegal recog y) d) eq
  have back : part S (x.val-y.val) =
      part S (pinWord (fun v => lift recog x v-c)-pinWord (fun v => lift recog y v-d)) + (c-d) • ind S := by
    funext i
    by_cases h : i∈S
    · simp only [part,ind,pinWord,lift,Sum.elim_inl,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,h,ite_true,smul_eq_mul]
      ring
    · simp [part,ind,h]
  rw [back]
  exact U.add_mem mem (U.smul_mem _ indU)

def cutRule {t : ℕ} (U : Submodule Colour (Word t)) (w : ℕ) (S A B : Finset (Fin t)) : Prop := by
  classical
  let O := univ\S
  let N := short U A*short U B*short U O
  exact (words U).card*(if N<(words U).card ∧ ind A∈U ∧ ind B∈U ∧ ind O∈U then 3 else 1)≤3^w*N

theorem codeBagBound {t a : ℕ} {G : SimpleGraph (Vert t a)} {U : Submodule Colour (Word t)}
    (recog : graphCode G U) (V : Finset (Vert t a)) {w : ℕ} (bagCap : V.card≤w)
    (A B : Finset (Fin t)) (dis : Disjoint A B) (sA : sep G V A) (sB : sep G V B) :
    cutRule U w (A∪B) A B := by
  classical
  let O := univ\(A∪B)
  let N := short U A*short U B*short U O
  have width : (3:ℕ)^V.card≤3^w := Nat.pow_le_pow_right (by decide) bagCap
  have raw (x y : ↥(words U)) (agree : ∀ v∈V,lift recog x v=lift recog y v) :
      part A (x.val-y.val)∈U ∧ part B (x.val-y.val)∈U :=
    ⟨splicePart recog sA (liftLegal recog x) (liftLegal recog y) agree,
      splicePart recog sB (liftLegal recog x) (liftLegal recog y) agree⟩
  change (words U).card*(if N<(words U).card ∧ ind A∈U ∧ ind B∈U ∧ ind O∈U then 3 else 1)≤3^w*N
  by_cases h : N<(words U).card ∧ ind A∈U ∧ ind B∈U ∧ ind O∈U
  · rw [ite_eq_left h]
    have noEmpty : V.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro empty
      have s := profileCount U A B dis (fun _ => ()) (fun x y _ => raw x y (fun v vM => by rw [empty] at vM; exact (notMem_empty _ vM).elim))
      simp only [Fintype.card_unit,Nat.one_mul] at s
      exact (Nat.not_lt_of_ge s) h.1
    obtain ⟨v,vV⟩ := noEmpty
    let f (x : ↥(words U)) (u : ↥(V.erase v)) : Colour :=
      lift recog x u.val - lift recog x v
    have agrees (x y : ↥(words U)) (he : f x=f y) :
        ∀ u∈V,lift recog x u-lift recog x v=lift recog y u-lift recog y v := by
      intro u uV
      by_cases e : u=v
      · simp [e]
      · exact congrFun he ⟨u,mem_erase.mpr ⟨e,uV⟩⟩
    have le := profileCount U A B dis f (fun x y eq =>
      ⟨shiftPart recog sA h.2.1 x y (agrees x y eq),shiftPart recog sB h.2.2.1 x y (agrees x y eq)⟩)
    rw [Fintype.card_fun,ZMod.card,Fintype.card_coe,card_erase_of_mem vV] at le
    change (words U).card≤3^(V.card-1)*N at le
    have pos := card_pos.mpr (show V.Nonempty from ⟨v,vV⟩)
    calc
      _ ≤ (3^(V.card-1)*N)*3 := Nat.mul_le_mul_right _ le
      _ = (3^(V.card-1)*3)*N := by ring
      _ = 3^V.card*N := by
        have eq : V.card-1+1=V.card := by omega
        rw [←pow_succ,eq]
      _ ≤ _ := Nat.mul_le_mul_right _ width
  · rw [ite_eq_right h,Nat.mul_one]
    let f (x : ↥(words U)) (v : ↥V) := lift recog x v.val
    have le := profileCount U A B dis f
      (fun x y eq => raw x y (fun v mv => congrFun eq ⟨v,mv⟩))
    rw [Fintype.card_fun,ZMod.card,Fintype.card_coe] at le
    exact le.trans (Nat.mul_le_mul_right _ width)

end PEqualNP.Outside.L_pcx_689_aux

open PEqualNP.Outside.L_pcx_689_aux

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem PEqualNP.Outside.L_pcx_689 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ t : ℕ,
  let W := Fin t → ZMod 3
  ∀ U : Submodule (ZMod 3) W, (fun _ => (1 : ZMod 3)) ∈ U →
    let words := Finset.univ.filter (fun x : W => x ∈ U)
    let short := fun S : Finset (Fin t) =>
      (words.filter (fun x => ∀ i, i ∉ S → x i = 0)).card
    let ind := fun (S : Finset (Fin t)) (i : Fin t) => if i ∈ S then (1 : ZMod 3) else 0
    ∀ (a m w : ℕ) (G : SimpleGraph (Fin t ⊕ Fin a))
        (parent : Fin (m+1) → Fin (m+1)) (bag : Fin (m+1) → Finset (Fin t ⊕ Fin a)),
      (∀ j, j ≠ 0 → parent j < j) → (∀ j, (bag j).card ≤ w) →
      (∀ v, ∃! j, v ∈ bag j ∧ (j = 0 ∨ v ∉ bag (parent j))) →
      (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) →
      (∀ x : W, x ∈ U ↔ ∃ y : Fin a → ZMod 3,
        ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u) →
      ∃ F : Finset (Finset (Fin t)), Finset.univ ∈ F ∧ (∀ i : Fin t, {i} ∈ F) ∧
        (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧
        ∀ S ∈ F, 2 ≤ S.card → ∃ A ∈ F, ∃ B ∈ F,
          A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
          let O := Finset.univ \ S
          let N := short A * short B * short O
          words.card * (if N < words.card ∧ ind A ∈ U ∧ ind B ∈ U ∧ ind O ∈ U
            then 3 else 1) ≤ 3^w * N := by
  intro t W U ones all sw indicator a m w G parent bags descending bound introUnique edgemem recog
  let o := owners introUnique
  have r : graphCode G U := recog
  have good (j : Fin (m+1)) (A B : Finset (Fin t)) (dis : Disjoint A B)
      (hA : sep G (bags j) A) (hB : sep G (bags j) B) :
      cutRule U w (A∪B) A B :=
    codeBagBound r (bags j) (bound j) A B dis hA hB
  obtain ⟨plan⟩ := makePlan descending o G edgemem good
  refine ⟨plan.F,plan.root,fun i => plan.singles i (Finset.mem_univ _),plan.laminar,?_⟩
  intro S s width
  obtain ⟨A,aa,B,bb,an,bn,dis,cover,final⟩ := plan.forks S s width
  refine ⟨A,aa,B,bb,an,bn,dis,?_,?_⟩
  · convert cover using 1
    congr!
  have allEq : all=words U := by
    apply Finset.ext
    intro x
    dsimp only [all,words]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have shortEq (T : Finset (Fin t)) : sw T=short U T := by
    unfold short shortWords
    dsimp only [sw]
    rw [allEq]
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter]
  have indEq (T : Finset (Fin t)) : indicator T=ind T := by
    funext i
    by_cases h : i∈T <;> simp [indicator,ind,part,h]
  have ss : sw=fun T => short U T := funext shortEq
  have dd : indicator=ind := funext indEq
  simp only [allEq,ss,dd]
  unfold cutRule at final
  dsimp only at final
  convert final using 1 <;> congr!
