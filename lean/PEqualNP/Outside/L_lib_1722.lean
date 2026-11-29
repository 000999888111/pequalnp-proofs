import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1722_aux
abbrev Word (h : Nat) := Fin h→Bool
def dist (x y : Word h) := (Finset.univ.filter (fun i=>x i≠y i)).card
def disturb (x : Word h) (i : Option (Fin h)) : Word h := fun j=>if i=some j then !(x j) else x j
theorem sameCenter (x : Word h) {i j : Option (Fin h)} (e : disturb x i=disturb x j) : i=j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b => have u:=congrFun e b;cases v:x b <;> simp [disturb,v] at u
  | some a =>
    by_contra bad;have u:=congrFun e a;have ne : j≠some a := Ne.symm bad
    cases v:x a <;> simp [disturb,v,ne] at u
theorem overlap {x y : Word h} {i j : Option (Fin h)} (e : disturb x i=disturb y j) : dist x y≤2 := by
  classical
  let pos (o : Option (Fin h)) : Finset (Fin h) := o.elim ∅ (fun z=>{z})
  have mem (o : Option (Fin h)) (z) : z∈pos o ↔ o=some z := by cases o <;> simp [pos,eq_comm]
  have sz (o : Option (Fin h)) : (pos o).card≤1 := by cases o <;> simp [pos]
  have sub : Finset.univ.filter (fun z=>x z≠y z) ⊆ pos i ∪ pos j := by
    intro z hz;by_contra missing;have h:=congrFun e z
    have hi : i≠some z := fun eq=>missing (Finset.mem_union_left _ ((mem _ _).mpr eq))
    have hj : j≠some z := fun eq=>missing (Finset.mem_union_right _ ((mem _ _).mpr eq))
    exact (Finset.mem_filter.mp hz).2 (by simpa [disturb,hi,hj] using h)
  have a:=Finset.card_le_card sub;have b:=Finset.card_union_le (pos i) (pos j)
  have u:=sz i;have v:=sz j;unfold dist;omega
theorem spherePacking {k h : Nat} (encode : Word k→Word h)
    (sep : ∀x y,x≠y→3≤dist (encode x) (encode y)) : 2^k*(h+1)≤2^h := by
  let expand (s : Word k × Option (Fin h)):=disturb (encode s.1) s.2
  have inj : Function.Injective expand := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq;change disturb (encode x) i=disturb (encode y) j at eq
    have same : x=y := by by_contra ne;have hi:=sep _ _ ne;have lo:=overlap eq;omega
    subst y;exact Prod.ext rfl (sameCenter _ eq)
  simpa using Fintype.card_le_of_injective _ inj
end PEqualNP.Outside.L_lib_1722_aux

namespace PEqualNP.Outside.L_lib_1722_aux
abbrev Board (n : Nat) := Fin n→Fin n→Prop
abbrev Perm (n : Nat) := Equiv.Perm (Fin n)
def Good (E : Board n) (π : Perm n) := ∀i,E i (π i)
def Share (E : Board n) (x y : Fin n) := ∃ (i : Fin n) (π ρ : Perm n),Good E π ∧ Good E ρ ∧ π i=x ∧ ρ i=y
def Reach (E : Board n) := Relation.ReflTransGen (Share E)
noncomputable def block (E : Board n) (x : Fin n) := Finset.univ.filter (fun y=>@decide (Reach E x y) (Classical.propDecidable _) = true)
theorem memBlock {E : Board n} {x y} : y∈block E x ↔ Reach E x y := by
  classical
  simp [block]
theorem sameShare {E : Board n} {x y} (s : Share E x y) : Share E y x := by
  obtain ⟨i,π,ρ,h,g,a,b⟩:=s;exact ⟨i,ρ,π,g,h,b,a⟩
theorem back {E : Board n} {x y} (h : Reach E x y) : Reach E y x := by
  induction h with
  | refl => exact .refl
  | tail h step ih => exact (Relation.ReflTransGen.single (sameShare step)).trans ih
theorem ownBlock (E : Board n) (x) : x∈block E x := memBlock.mpr .refl
theorem eqBlock {E : Board n} {x y} (h : y∈block E x) : block E x=block E y := by
  ext z;rw [memBlock,memBlock];have e:=memBlock.mp h
  exact ⟨fun h=>(back e).trans h,fun h=>e.trans h⟩
theorem imageBlock {E : Board n} {base π : Perm n} (b : Good E base) (g : Good E π) (i) :
    block E (base i)=block E (π i) :=
  eqBlock (memBlock.mpr (.single ⟨i,base,π,b,g,rfl,rfl⟩))
noncomputable def sources (E : Board n) (base : Perm n) (x : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun y=>∃π : Perm n,Good E π ∧ π (base.symm y)=x)
theorem sourceSpec {E : Board n} {base : Perm n} {x y} :
    y∈sources E base x ↔ ∃π : Perm n,Good E π ∧ π (base.symm y)=x := by
  classical
  simp [sources]
theorem sourceSub {E : Board n} {base : Perm n} (b : Good E base) (x) :
    sources E base x⊆block E x := by
  intro y hy;obtain ⟨π,g,e⟩:=sourceSpec.mp hy
  exact memBlock.mpr (.single ⟨base.symm y,π,base,g,b,e,base.apply_symm_apply _⟩)
theorem twoSources {E : Board n} {base : Perm n} (b : Good E base) {x y}
    (ne : x≠y) (reach : Reach E x y) : 2≤(sources E base x).card := by
  classical
  by_contra bad
  have self : x∈sources E base x := sourceSpec.mpr ⟨base,b,by simp⟩
  have only {z} (mem : z∈sources E base x) : z=x := Finset.card_le_one.mp (by omega) _ mem _ self
  have fix (π : Perm n) (g : Good E π) : π (base.symm x)=x := by
    have h : base (π.symm x)∈sources E base x := sourceSpec.mpr ⟨π,g,by simp⟩
    have rev : π.symm x=base.symm x := base.injective ((only h).trans (base.apply_symm_apply _).symm)
    rw [←rev];exact π.apply_symm_apply x
  have stuck {z} (s : Share E x z) : x=z := by
    obtain ⟨i,π,ρ,g,f,ex,ez⟩:=s
    have ix : i=base.symm x := π.injective (ex.trans (fix π g).symm)
    exact (fix ρ f).symm.trans (ix ▸ ez)
  have frozen {z} (path : Reach E x z) : x=z := by
    induction path with
    | refl => rfl
    | tail prev edge ih => exact stuck (ih ▸ edge)
  exact ne (frozen reach)
theorem shareAll {E : Board n} {base : Perm n} (b : Good E base) {x y} (ne : x≠y)
    (reach : Reach E x y) (sz : (block E x).card≤3) : Share E x y := by
  classical
  have a:=twoSources b ne reach;have c:=twoSources b ne.symm (back reach)
  have eq:=eqBlock (memBlock.mpr reach)
  have sub : sources E base x∪sources E base y⊆block E x := Finset.union_subset (sourceSub b _) (by rw [eq];exact sourceSub b _)
  have existsBoth : ∃u,u∈sources E base x ∧ u∈sources E base y := by
    by_contra! none
    have dis:=Finset.disjoint_left.mpr none
    have h:=Finset.card_le_card sub;rw [Finset.card_union_of_disjoint dis] at h;omega
  obtain ⟨u,l,r⟩:=existsBoth;obtain ⟨π,g,a⟩:=sourceSpec.mp l;obtain ⟨ρ,f,c⟩:=sourceSpec.mp r
  exact ⟨base.symm u,π,ρ,g,f,a,c⟩
theorem combinePerm {E : Board n} {base : Perm n} (b : Good E base) (choice : Finset (Fin n)→Perm n)
    (ok : ∀B,Good E (choice B)) : ∃π : Perm n,Good E π ∧ ∀i,π i=choice (block E (base i)) i := by
  let f (i : Fin n):=choice (block E (base i)) i
  have preserve i : block E (base i)=block E (f i) := imageBlock b (ok _) i
  have inj : Function.Injective f := by
    intro i j eq;have same : block E (base i)=block E (base j) := (preserve i).trans ((congrArg (block E) eq).trans (preserve j).symm)
    change choice (block E (base i)) i=choice (block E (base j)) j at eq
    rw [same] at eq;exact (choice _).injective eq
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,fun i=>ok _ i,fun _=>rfl⟩
end PEqualNP.Outside.L_lib_1722_aux

namespace PEqualNP.Outside.L_lib_1722_aux
abbrev SetN (n : Nat) := Finset (Fin n)
noncomputable def parts (E : Board n) : Finset (SetN n) := Finset.univ.image (block E)
theorem partSelf (E : Board n) (x) : block E x∈parts E := Finset.mem_image_of_mem _ (Finset.mem_univ _)
theorem inPart {E : Board n} {B : SetN n} (hb:B∈parts E) (x) : x∈B ↔ block E x=B := by
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hb
  exact ⟨fun h=>(eqBlock h).symm,fun h=>h ▸ ownBlock E x⟩
def delta (X Y : SetN n) := (X \ Y) ∪ (Y \ X)
def Possible (E : Board n) (D : SetN n) := ∃(U : SetN n) (π ρ : Perm n),
  Good E π ∧ Good E ρ ∧ delta (U.image (fun i=>π i)) (U.image (fun i=>ρ i))=D
theorem realizeEven {E : Board n} {base : Perm n} (valid : Good E base)
    (small : ∀B∈parts E,B.card≤3) (D : SetN n) (even : ∀B∈parts E,(D∩B).card % 2=0) : Possible E D := by
  classical
  let active:=(parts E).filter (fun B=>(D∩B).Nonempty)
  have inParts (B : ↥active) : B.val∈parts E := (Finset.mem_filter.mp B.property).1
  have per (B : ↥active) : ∃ (i : Fin n) (π ρ : Perm n),
      Good E π ∧ Good E ρ ∧ π i≠ρ i ∧ {π i,ρ i}=D∩B.val ∧ block E (base i)=B.val := by
    have pos:=Finset.card_pos.mpr (Finset.mem_filter.mp B.property).2
    have bound:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=D) (s₂:=B.val))).trans (small _ (inParts B))
    have e:=even _ (inParts B);have two : (D∩B.val).card=2 := by omega
    obtain ⟨x,y,ne,pair⟩:=Finset.card_eq_two.mp two
    have hx:x∈B.val := (Finset.mem_inter.mp (show x∈D∩B.val by rw [pair];simp)).2
    have hy:y∈B.val := (Finset.mem_inter.mp (show y∈D∩B.val by rw [pair];simp)).2
    have bx:=(inPart (inParts B) x).mp hx
    obtain ⟨i,π,ρ,g,h,a,b⟩:=shareAll valid ne (memBlock.mp (by rwa [bx])) (by rw [bx];exact small _ (inParts B))
    exact ⟨i,π,ρ,g,h,by simpa [a,b],by simpa [a,b] using pair.symm,(imageBlock valid g i).trans (a ▸ bx)⟩
  choose row left right lgood rgood distinct pair slot using per
  let perm (f : ↥active→Perm n) (B : SetN n) := if h:B∈active then f ⟨B,h⟩ else base
  have legal (f : ↥active→Perm n) (g : ∀t,Good E (f t)) (B) : Good E (perm f B) := by
    by_cases h:B∈active <;> simp [perm,h,g,valid]
  obtain ⟨π,pg,pl⟩:=combinePerm valid (perm left) (legal _ lgood)
  obtain ⟨ρ,rg,rr⟩:=combinePerm valid (perm right) (legal _ rgood)
  have atL (B : ↥active) : π (row B)=left B (row B) := by rw [pl,slot];simp [perm,B.property]
  have atR (B : ↥active) : ρ (row B)=right B (row B) := by rw [rr,slot];simp [perm,B.property]
  let U:=(Finset.univ : Finset (↥active)).image row
  let X:=U.image (fun i=>π i)
  let Y:=U.image (fun i=>ρ i)
  have memX (x) : x∈X ↔ ∃B,left B (row B)=x := by simp [X,U,atL]
  have memY (x) : x∈Y ↔ ∃B,right B (row B)=x := by simp [Y,U,atR]
  have bl (B : ↥active) : block E (left B (row B))=B.val := (imageBlock valid (lgood _) _).symm.trans (slot B)
  have br (B : ↥active) : block E (right B (row B))=B.val := (imageBlock valid (rgood _) _).symm.trans (slot B)
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr;intro x hx hy;obtain ⟨B,rfl⟩:=(memX _).mp hx;obtain ⟨C,eq⟩:=(memY _).mp hy
    have cb:C=B := Subtype.ext ((br C).symm.trans ((congrArg (block E) eq).trans (bl B)))
    subst C;exact distinct _ eq.symm
  refine ⟨U,π,ρ,pg,rg,?_⟩
  change delta X Y=D
  rw [delta,Finset.sdiff_eq_self_of_disjoint dis,Finset.sdiff_eq_self_of_disjoint dis.symm]
  ext x;constructor
  · intro h;rcases Finset.mem_union.mp h with hx|hy
    · obtain ⟨B,rfl⟩:=(memX _).mp hx
      have e:=pair B;exact (Finset.mem_inter.mp (e ▸ Finset.mem_insert_self _ _)).1
    · obtain ⟨B,rfl⟩:=(memY _).mp hy
      have e:=pair B;exact (Finset.mem_inter.mp (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  · intro hx;let B:=block E x
    have xb : x∈D∩B := Finset.mem_inter.mpr ⟨hx,ownBlock _ _⟩
    let t:↥active:=⟨B,Finset.mem_filter.mpr ⟨partSelf _ _,⟨x,xb⟩⟩⟩
    have q:x∈({left t (row t),right t (row t)} : SetN n) := by rw [pair];exact xb
    rcases Finset.mem_insert.mp q with a|b
    · exact Finset.mem_union_left _ ((memX _).mpr ⟨t,a.symm⟩)
    · exact Finset.mem_union_right _ ((memY _).mpr ⟨t,(Finset.mem_singleton.mp b).symm⟩)
end PEqualNP.Outside.L_lib_1722_aux

namespace PEqualNP.Outside.L_lib_1722_aux
theorem deltaParity (X Y P : SetN n) :
    ((delta X Y ∩ P).card)%2=((X∩P).card+(Y∩P).card)%2 := by
  classical
  let A:=X∩P;let B:=Y∩P
  have eq : delta X Y∩P=(A \ B)∪(B \ A) := by ext;simp [delta,A,B];tauto
  have dis : Disjoint (A \ B) (B \ A) := by rw [Finset.disjoint_left];simp;tauto
  have l:=Finset.card_sdiff_add_card_inter A B;have r:=Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at r;rw [eq,Finset.card_union_of_disjoint dis]
  change _=(A.card+B.card)%2;omega
theorem deltaNot (X Y : SetN n) : (delta X Y).Nonempty ↔ X≠Y := by
  constructor
  · rintro ⟨v,h⟩ rfl;simp [delta] at h
  · intro ne;by_contra h;apply ne;ext i
    have no:i∉delta X Y := fun mem=>h ⟨i,mem⟩
    simp [delta] at no;tauto
theorem feasibleEven {E : Board n} {D : SetN n} (h : Possible E D) (B : SetN n) (hb : B∈parts E) : (D∩B).card % 2=0 := by
  obtain ⟨U,π,ρ,g,f,rfl⟩:=h
  have same (i) : π i∈B ↔ ρ i∈B := by rw [inPart hb,inPart hb,imageBlock g f i]
  have filt {σ : Perm n} : U.image (fun i=>σ i)∩B=(U.filter (fun i=>σ i∈B)).image (fun i=>σ i) := by
    ext x;simp only [Finset.mem_inter,Finset.mem_image,Finset.mem_filter];constructor
    · rintro ⟨⟨i,hi,rfl⟩,hm⟩;exact ⟨i,⟨hi,hm⟩,rfl⟩
    · rintro ⟨i,⟨hi,hm⟩,rfl⟩;exact ⟨⟨i,hi,rfl⟩,hm⟩
  have eq : U.filter (fun i=>π i∈B)=U.filter (fun i=>ρ i∈B) := by ext i;simp [same]
  rw [deltaParity,filt,filt,Finset.card_image_of_injective _ π.injective,Finset.card_image_of_injective _ ρ.injective,eq];omega
def Works (E : Board n) (P : Fin h→SetN n) :=
  ∀U : SetN n,∀π ρ : Perm n,Good E π→Good E ρ→U.image (fun i=>π i)≠U.image (fun i=>ρ i)→
    3≤(Finset.univ.filter (fun j=>((U.image (fun i=>π i))∩P j).card % 2≠((U.image (fun i=>ρ i))∩P j).card % 2)).card
def answers (P : Fin h→SetN n) (D : SetN n) (j : Fin h) := decide ((D∩P j).card % 2=1)
def wt (P : Fin h→SetN n) (D : SetN n) := (Finset.univ.filter (fun j=>answers P D j=true)).card
theorem packDist (P : Fin h→SetN n) (X Y : SetN n) :
    wt P (delta X Y)=(Finset.univ.filter (fun j=>(X∩P j).card % 2 ≠ (Y∩P j).card % 2)).card := by
  unfold wt;congr 1;ext j;simp only [Finset.mem_filter,Finset.mem_univ,true_and,answers,decide_eq_true_eq,deltaParity];omega
theorem worksIff {E : Board n} {base : Perm n} (valid : Good E base) (small : ∀B∈parts E,B.card≤3) (P : Fin h→SetN n) :
    Works E P ↔ ∀D : SetN n,D.Nonempty→(∀B∈parts E,(D∩B).card % 2=0)→3≤wt P D := by
  constructor
  · intro w D ne even;obtain ⟨U,π,ρ,g,f,rfl⟩:=realizeEven valid small D even
    rw [packDist];exact w _ _ _ g f ((deltaNot _ _).mp ne)
  · intro h U π ρ g f ne;rw [←packDist]
    apply h _ ((deltaNot _ _).mpr ne);exact feasibleEven ⟨U,π,ρ,g,f,rfl⟩
end PEqualNP.Outside.L_lib_1722_aux

namespace PEqualNP.Outside.L_lib_1722_aux
noncomputable def rep (B : SetN n) (h : B.Nonempty) := B.min' h
theorem partNE {E : Board n} {B : SetN n} (h:B∈parts E) : B.Nonempty := by
  obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp h;exact ⟨x,ownBlock E x⟩
noncomputable def root (E : Board n) (B : ↥(parts E)) := rep B.val (partNE B.property)
theorem rootMem {E : Board n} (B : ↥(parts E)) : root E B∈B.val := Finset.min'_mem B.val (partNE B.property)
theorem rootBlock {E : Board n} (B : ↥(parts E)) : block E (root E B)=B.val := (inPart B.property _).mp (rootMem B)
theorem rootInj (E : Board n) : Function.Injective (root E) := by
  intro B C h;exact Subtype.ext ((rootBlock B).symm.trans ((congrArg (block E) h).trans (rootBlock C)))
noncomputable def roots (E : Board n) := Finset.univ.image (root E)
noncomputable def free (E : Board n) := (roots E)ᶜ
theorem countFree (E : Board n) : (free E).card=n-(parts E).card := by
  rw [free,Finset.card_compl,roots,Finset.card_image_of_injective _ (rootInj E)];simp
theorem uniqueRoot {E : Board n} (B : ↥(parts E)) {x} (hx : x∈B.val) (nr : x∉free E) : x=root E B := by
  have inRoots : x∈roots E := by simpa [free] using nr
  obtain ⟨C,_,rfl⟩:=Finset.mem_image.mp inRoots
  have eq : C=B := Subtype.ext ((rootBlock C).symm.trans ((inPart B.property _).mp hx))
  rw [eq]
theorem rootNotFree {E : Board n} (B : ↥(parts E)) : root E B∉free E :=
  Finset.notMem_compl.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ B))
noncomputable def completeSet (E : Board n) (X : SetN n) := X ∪ ((Finset.univ : Finset (↥(parts E))).filter
    (fun B=>(X∩B.val).card % 2=1)).image (root E)
theorem completeFree {E : Board n} {X : SetN n} (sub:X⊆free E) :
    completeSet E X ∩ free E=X := by
  classical
  ext x;constructor
  · intro h;obtain ⟨a,b⟩:=Finset.mem_inter.mp h;rcases Finset.mem_union.mp a with yes|no
    · exact yes
    · obtain ⟨B,_,rfl⟩:=Finset.mem_image.mp no;exact (rootNotFree B b).elim
  · intro hx;exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx,sub hx⟩
theorem completeEven {E : Board n} {X : SetN n} (sub:X⊆free E) (B : ↥(parts E)) :
    (completeSet E X ∩ B.val).card % 2=0 := by
  classical
  let extras:=((Finset.univ : Finset (↥(parts E))).filter (fun C=>(X∩C.val).card % 2=1)).image (root E)
  have mem {x} (hx : x∈B.val) : x∈extras ↔ x=root E B ∧ (X∩B.val).card % 2=1 := by
    constructor
    · intro h;obtain ⟨C,hc,rfl⟩:=Finset.mem_image.mp h
      have eq : C=B := Subtype.ext ((rootBlock C).symm.trans ((inPart B.property _).mp hx))
      subst C;exact ⟨rfl,(Finset.mem_filter.mp hc).2⟩
    · rintro ⟨rfl,h⟩;exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have eq : completeSet E X∩B.val=if (X∩B.val).card % 2=1 then insert (root E B) (X∩B.val) else X∩B.val := by
    ext x;change x∈(X∪extras)∩B.val ↔ _
    by_cases bx:x∈B.val
    · by_cases h:(X∩B.val).card % 2=1 <;> simp [h,bx,mem bx,or_comm]
    · have nr : x≠root E B := fun e=>bx (e ▸ rootMem B)
      by_cases h:(X∩B.val).card % 2=1 <;> simp [h,bx,nr]
  have nr : root E B∉X∩B.val := fun e=>rootNotFree B (sub (Finset.mem_inter.mp e).1)
  rw [eq];split_ifs with h
  · rw [Finset.card_insert_of_notMem nr];omega
  · omega
theorem nonemptyFree {E : Board n} {D : SetN n} (ne : D.Nonempty) (even : ∀B∈parts E,(D∩B).card % 2=0) : (D∩free E).Nonempty := by
  classical
  by_contra no;obtain ⟨x,dx⟩:=ne
  let B:↥(parts E):=⟨block E x,partSelf E x⟩
  have has : x∈B.val := ownBlock _ _
  have uniq {z} (m : z∈D∩B.val) : z=root E B := uniqueRoot B (Finset.mem_inter.mp m).2 (fun h=>no ⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp m).1,h⟩⟩)
  have eq : D∩B.val={root E B} := by
    ext z;simp only [Finset.mem_singleton];constructor
    · exact uniq
    · rintro rfl;exact (uniq (Finset.mem_inter.mpr ⟨dx,has⟩)) ▸ Finset.mem_inter.mpr ⟨dx,has⟩
  have e:=even B.val B.property;rw [eq,Finset.card_singleton] at e;contradiction
end PEqualNP.Outside.L_lib_1722_aux

namespace PEqualNP.Outside.L_lib_1722_aux
theorem answerDist (P : Fin h→SetN n) (X Y : SetN n) :
    dist (answers P X) (answers P Y)=wt P (delta X Y) := by
  rw [packDist];unfold dist;congr 1;ext j
  simp only [answers,Finset.mem_filter,Finset.mem_univ,true_and,ne_eq,decide_eq_decide]
  omega
theorem lengthLower {E : Board n} {base : Perm n} (b : Good E base)
    (small : ∀B∈parts E,B.card≤3) (P : Fin h→SetN n) (works : Works E P) :
    2^(n-(parts E).card)*(h+1)≤2^h := by
  classical
  let enc : Word (free E).card ≃ Finset (↥(free E)) := Fintype.equivOfCardEq (by simp)
  let raw (x : Word (free E).card) := (enc x).map (Function.Embedding.subtype _)
  have sub x : raw x⊆free E := by intro j hj;obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hj;exact i.property
  have rawInj : Function.Injective raw := by
    intro x y eq;apply enc.injective
    exact Finset.map_injective (Function.Embedding.subtype _) eq
  let lift (x : Word (free E).card):=completeSet E (raw x)
  have unique : Function.Injective lift := by
    intro x y eq;apply rawInj;rw [←completeFree (sub x),←completeFree (sub y)];exact congrArg (fun A=>A∩free E) eq
  rw [←countFree E]
  apply spherePacking (fun x=>answers P (lift x));intro x y ne;rw [answerDist]
  apply (worksIff b small P).mp works _ ((deltaNot _ _).mpr (fun e=>ne (unique e)))
  intro B hB;rw [deltaParity]
  have l:=completeEven (sub x) (⟨B,hB⟩ : ↥(parts E));have r:=completeEven (sub y) (⟨B,hB⟩ : ↥(parts E))
  change (lift x∩B).card % 2=0 at l;change (lift y∩B).card % 2=0 at r;omega
end PEqualNP.Outside.L_lib_1722_aux

namespace PEqualNP.Outside.L_lib_1722_aux
def label (j : Fin h) := j.val+1
def power (j : Fin h) := 2^(label j).log2
theorem logSplit (j : Fin h) : power j≤label j ∧ label j<2*power j := by
  have nz : label j≠0 := Nat.succ_ne_zero _
  constructor
  · exact (Nat.le_log2 nz).mp (le_refl _)
  · have hi:=(Nat.log2_lt nz).mp (Nat.lt_succ_self (label j).log2)
    simpa [power,pow_succ,Nat.mul_comm] using hi
theorem indices (k h : Nat) (budget : 2^k*(h+1)≤2^h) :
    ∃pivot : Fin k→Fin h,Function.Injective pivot ∧ ∀i,power (pivot i)≠label (pivot i) := by
  classical
  have kp : 2^k≤2^h := (Nat.le_mul_of_pos_right _ (by omega)).trans budget
  have kh : k≤h := by by_contra! n;have z:=Nat.pow_lt_pow_right (a:=2) (by decide) n;omega
  have de : h=k+(h-k) := by omega
  have bound : h+1≤2^(h-k) := by
    have up:2^h=2^k*2^(h-k) := by rw [←pow_add,←de]
    rw [up] at budget;exact Nat.le_of_mul_le_mul_left budget (by positivity)
  let single:=Finset.univ.filter (fun j : Fin h=>power j=label j)
  let rest:=singleᶜ
  let log (j : ↥single) : Fin (h-k) := ⟨(label j.val).log2,(Nat.log2_lt (Nat.succ_ne_zero _)).mpr (by have l:=j.val.isLt;omega)⟩
  have inj : Function.Injective log := by
    intro i j eq;have e:(label i.val).log2=(label j.val).log2 := congrArg Fin.val eq
    have a:=(Finset.mem_filter.mp i.property).2;have b:=(Finset.mem_filter.mp j.property).2
    have v:label i.val=label j.val := a.symm.trans ((congrArg (fun l=>2^l) e).trans b)
    exact Subtype.ext (Fin.ext (Nat.succ.inj v))
  have card : single.card≤h-k := by simpa using Fintype.card_le_of_injective _ inj
  have room : k≤rest.card := by rw [show rest=singleᶜ from rfl,Finset.card_compl,Fintype.card_fin];omega
  let f (i : Fin k) := rest.orderEmbOfFin rfl (Fin.castLE room i)
  refine ⟨f,fun i j e=>Fin.ext (congrArg (fun x : Fin rest.card=>x.val) ((rest.orderEmbOfFin rfl).injective e)),?_⟩
  intro i;have m:f i∈rest := rest.orderEmbOfFin_mem rfl _
  have nn:=Finset.mem_compl.mp m;simpa [single] using nn
def splitSet (j : Fin h) : SetN h :=
  Finset.univ.filter (fun u=>label u=label j ∨ label u=power j ∨ label u=label j-power j)
theorem decodeLabel {x y : Fin h} (e : label x=label y) : x=y := Fin.ext (Nat.succ.inj e)
theorem tripleData (j : Fin h) (non : power j≠label j) :
    (splitSet j).card=3 ∧ j∈splitSet j ∧ (∀u∈splitSet j,u≤j) ∧
    ∀b : Nat, ((splitSet j).filter (fun u=>(label u).testBit b)).card % 2=0 := by
  classical
  obtain ⟨le,lt⟩:=logSplit j;have pw : 0<power j := Nat.two_pow_pos _
  let u : Fin h:=⟨power j-1,by have lj:=j.isLt;unfold label at le non;omega⟩
  let v : Fin h:=⟨label j-power j-1,by have lj:=j.isLt;unfold label at *;omega⟩
  have a : label u=power j := by change power j-1+1=_;omega
  have b : label v=label j-power j := by change label j-power j-1+1=_;omega
  have ju:j≠u := fun eq=>non (a.symm.trans (congrArg label eq.symm))
  have jv:j≠v := by intro eq;have e:label j=label v:=congrArg label eq;omega
  have uv:u≠v := by intro eq;have e:label u=label v:=congrArg label eq;omega
  have eq : splitSet j={j,u,v} := by
    ext x;simp only [splitSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    rw [←b,←a];constructor <;> rintro (t|t|t)
    · exact Or.inl (decodeLabel t)
    · exact Or.inr (Or.inl (decodeLabel t))
    · exact Or.inr (Or.inr (decodeLabel t))
    · exact Or.inl (congrArg label t)
    · exact Or.inr (Or.inl (congrArg label t))
    · exact Or.inr (Or.inr (congrArg label t))
  refine ⟨by rw [eq];simp [ju,jv,uv],Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩,?_,?_⟩
  · intro z hz;have l:= (Finset.mem_filter.mp hz).2
    change z.val≤j.val;unfold label at *;omega
  · intro i;have rem : label v<2^(label j).log2 := by change label v<power j;omega
    have sum : label v+2^(label j).log2=label j := by change label v+power j=_;omega
    have dis : ¬ ((label u).testBit i=true ∧ (label v).testBit i=true) := by
      rw [a];unfold power;by_cases e:i=(label j).log2
      · subst i;simp [Nat.testBit_eq_false_of_lt rem]
      · simp [Nat.testBit_two_pow,Nat.ne_of_lt,e,Ne.symm e]
    have val : (label j).testBit i=((label v).testBit i || (label u).testBit i) :=
      by conv_lhs => rw [←sum,←Nat.or_two_pow_eq_add_of_lt rem,Nat.testBit_or]
         rw [a];rfl
    rw [eq];cases A:(label u).testBit i <;> cases B:(label v).testBit i <;>
      simp_all [Finset.filter_insert,Finset.filter_singleton,ju,jv,uv]
end PEqualNP.Outside.L_lib_1722_aux

namespace PEqualNP.Outside.L_lib_1722_aux
def toggles (G : Fin k→SetN h) (S : SetN k) : SetN h :=
  Finset.univ.filter (fun j=>(S.filter (fun i=>j∈G i)).card % 2=1)
theorem addToggle (G : Fin k→SetN h) (S : SetN k) {i} (hi:i∉S) :
    toggles G (insert i S)=delta (G i) (toggles G S) := by
  ext j;by_cases mem:j∈G i
  · have no : i∉S.filter (fun u=>j∈G u) := fun h=>hi (Finset.mem_filter.mp h).1
    simp [toggles,delta,Finset.filter_insert,mem,no];omega
  · simp [toggles,delta,Finset.filter_insert,mem]
theorem totalEven (G : Fin k→SetN h) (S : SetN k) (R : SetN h) (even : ∀i,(G i∩R).card % 2=0) :
    (toggles G S ∩R).card % 2=0 := by
  induction S using Finset.induction_on with
  | empty => simp [toggles]
  | insert a A ha ih => rw [addToggle G A ha,deltaParity];have e:=even a;omega
theorem validTriples {k h} (budget : 2^k*(h+1)≤2^h) :
    ∃G : Fin k→SetN h,(∀i,(G i).card=3) ∧ ∀S : SetN k,S.Nonempty→3≤(toggles G S).card := by
  classical
  obtain ⟨p,inj,np⟩:=indices k h budget
  let G (i : Fin k):=splitSet (p i)
  have data (i) := tripleData (p i) (np i)
  refine ⟨G,fun i=>(data i).1,?_⟩
  intro S ne
  let V:=toggles G S
  let A:=S.image p
  have pos : A.Nonempty := ne.image _
  let m:=A.max' pos
  obtain ⟨z,hz,pm⟩:=Finset.mem_image.mp (A.max'_mem pos)
  have peak : S.filter (fun i=>m∈G i)={z} := by
    ext v;simp only [Finset.mem_filter,Finset.mem_singleton];constructor
    · rintro ⟨hs,h⟩;have hi:= (data v).2.2.1 _ h
      have lo:=Finset.le_max' A (p v) (Finset.mem_image_of_mem _ hs)
      exact inj ((le_antisymm lo hi).trans pm.symm)
    · rintro rfl;exact ⟨hz,by change A.max' pos∈G _;rw [←pm];exact (data _).2.1⟩
  have nonempty : V.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [peak,Finset.card_singleton]⟩⟩
  let R (b : Nat):=Finset.univ.filter (fun j : Fin h=>(label j).testBit b)
  have even b : (V∩R b).card % 2=0 := totalEven G S _ (fun i=>by
    have eq : G i∩R b=(G i).filter (fun j=>(label j).testBit b) := by ext;simp [R]
    rw [eq];exact (data i).2.2.2 b)
  have only : V.card≠1 := by
    intro one;obtain ⟨v,eq⟩:=Finset.card_eq_one.mp one
    have zero : label v=0 := Nat.eq_of_testBit_eq (fun b=>by
      have e:=even b;rw [eq] at e;by_cases vbit:(label v).testBit b=true
      · have yes:v∈R b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,vbit⟩
        simp [yes] at e
      · simpa using vbit)
    exact Nat.succ_ne_zero _ zero
  have two : V.card≠2 := by
    intro two;obtain ⟨u,v,ne,eq⟩:=Finset.card_eq_two.mp two
    have same : label u=label v := Nat.eq_of_testBit_eq (fun b=>by
      have e:=even b;rw [eq] at e
      have fi : ({u,v} : SetN h)∩R b=({u,v} : SetN h).filter (fun x=>(label x).testBit b) := by ext;simp [R]
      rw [fi] at e
      cases a:(label u).testBit b <;> cases c:(label v).testBit b <;> simp_all [Finset.filter_insert,Finset.filter_singleton,ne])
    exact ne (decodeLabel same)
  change 3≤V.card;have hpos:=Finset.card_pos.mpr nonempty;omega
end PEqualNP.Outside.L_lib_1722_aux

namespace PEqualNP.Outside.L_lib_1722_aux
theorem witnesses {E : Board n} {base : Perm n} (valid : Good E base) (small : ∀B∈parts E,B.card≤3)
    {h : Nat} (budget : 2^(n-(parts E).card)*(h+1)≤2^h) :
    ∃P : Fin h→SetN n,Works E P ∧ ∑j,(P j).card=3*(free E).card := by
  classical
  rw [←countFree E] at budget
  obtain ⟨G,three,lower⟩:=validTriples budget
  let w:= (free E).orderEmbOfFin rfl
  have cover {x} (hx:x∈free E) : ∃i,w i=x := by
    have im:=Finset.image_orderEmbOfFin_univ (s:=free E) rfl
    exact (by obtain ⟨i,_,eq⟩:=Finset.mem_image.mp (im.symm ▸ hx);exact ⟨i,eq⟩)
  let rows (j : Fin h):=Finset.univ.filter (fun i=>j∈G i)
  let P (j : Fin h):=(rows j).image w
  refine ⟨P,(worksIff valid small P).mpr ?_,?_⟩
  · intro D dne de;obtain ⟨x,hx⟩:=nonemptyFree dne de
    let S:=Finset.univ.filter (fun i=>w i∈D)
    have sne : S.Nonempty := by
      obtain ⟨i,eq⟩:=cover (Finset.mem_inter.mp hx).2
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ (Finset.mem_inter.mp hx).1⟩⟩
    have cut j : D∩P j=(S.filter (fun i=>j∈G i)).image w := by
      ext x;simp only [P,rows,S,Finset.mem_image,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨hx,⟨i,hi,rfl⟩⟩;exact ⟨i,⟨hx,hi⟩,rfl⟩
      · rintro ⟨i,⟨hx,hi⟩,rfl⟩;exact ⟨hx,⟨i,hi,rfl⟩⟩
    have same : wt P D=(toggles G S).card := by
      simp only [wt,answers,decide_eq_true_eq,cut,Finset.card_image_of_injective _ w.injective,toggles]
    rw [same];exact lower S sne
  · calc
      ∑j,(P j).card = ∑ j : Fin h, ∑i : Fin (free E).card, if j∈G i then 1 else 0 := by
        simp only [P,rows,Finset.card_image_of_injective _ w.injective,Finset.card_filter]
      _ = ∑i : Fin (free E).card, ∑ j : Fin h, if j∈G i then 1 else 0 := Finset.sum_comm
      _ = ∑i : Fin (free E).card, (G i).card := by simp
      _ = _ := by simp [three,Nat.mul_comm]
end PEqualNP.Outside.L_lib_1722_aux

namespace PEqualNP.Outside.L_lib_1722_aux
theorem splitCount (E : Board n) (A : SetN n) : ∑B∈parts E,(A∩B).card=A.card := by
  classical
  have point (x : Fin n) : (parts E).filter (fun B=>x∈B)={block E x} := by
    ext B;simp only [Finset.mem_filter,Finset.mem_singleton];constructor
    · rintro ⟨h,m⟩;exact ((inPart h _).mp m).symm
    · rintro rfl;exact ⟨partSelf _ _,ownBlock _ _⟩
  calc
    _ = ∑ B∈parts E, ∑x∈A,if x∈B then 1 else 0 := by
      congr 1;funext B;have eq:A∩B=A.filter (fun x=>x∈B) := by ext;simp
      rw [eq,Finset.card_filter]
    _ = ∑x∈A,∑B∈parts E,if x∈B then 1 else 0 := Finset.sum_comm
    _ = ∑_x∈A,1 := by
      apply Finset.sum_congr rfl;intro x hx
      rw [←Finset.card_filter,point,Finset.card_singleton]
    _ = _ := by simp
noncomputable def pairs (E : Board n) := (parts E).filter (fun B=>B.card=2)
theorem pairCount {E : Board n} (small : ∀B∈parts E,B.card≤2) : (free E).card=(pairs E).card := by
  classical
  have nsum : ∑B∈parts E,B.card=n := by simpa using splitCount E Finset.univ
  have e : ∑B∈parts E,B.card=∑B∈parts E,(1+(if B.card=2 then 1 else 0)) := by
    apply Finset.sum_congr rfl;intro B hb
    have pos:=Finset.card_pos.mpr (partNE hb);have le:=small _ hb;split_ifs <;> omega
  rw [Finset.sum_add_distrib,←Finset.card_filter] at e
  change _=_+(pairs E).card at e
  rw [countFree];simp at e;omega
theorem minCost {E : Board n} {base : Perm n} (valid : Good E base)
    (small : ∀B∈parts E,B.card≤2) (P : Fin h→SetN n) (w : Works E P) :
    3*(pairs E).card≤∑j,(P j).card := by
  classical
  have forPair {B : SetN n} (hb:B∈parts E) (two:B.card=2) : 3≤∑j,(P j∩B).card := by
    have size : ∀T∈parts E,T.card≤3 := fun T t=>(small T t).trans (by decide)
    have enough:=(worksIff valid size P).mp w B (Finset.card_pos.mp (by omega)) (by
      intro T ht;by_cases eq:B=T
      · subst T;simp [two]
      · have ds : Disjoint B T := Finset.disjoint_left.mpr (fun x bx tx=>eq (((inPart hb x).mp bx).symm.trans ((inPart ht x).mp tx)))
        simp [Finset.disjoint_iff_inter_eq_empty.mp ds])
    apply enough.trans
    unfold wt;rw [Finset.card_filter];apply Finset.sum_le_sum;intro j _
    change (if answers P B j=true then 1 else 0)≤_
    by_cases bit:answers P B j=true
    · simp only [bit,ite_true];have q:(B∩P j).card % 2=1 := of_decide_eq_true bit;rw [Finset.inter_comm];omega
    · simp [bit]
  calc
    3*(pairs E).card = ∑B∈parts E, if B.card=2 then 3 else 0 := by
      rw [Finset.sum_ite,Finset.sum_const_zero,add_zero];simp [pairs,Nat.mul_comm]
    _ ≤ ∑B∈parts E,∑j,(P j∩B).card := by
      apply Finset.sum_le_sum;intro B hb;split_ifs with h
      · exact forPair hb h
      · omega
    _ = ∑j,∑B∈parts E,(P j∩B).card := Finset.sum_comm
    _ = _ := by simp only [splitCount]
end PEqualNP.Outside.L_lib_1722_aux

namespace PEqualNP.Outside.L_lib_1722_aux
noncomputable def fixedFilter {α : Type*} (P : α → Prop) (A : Finset α) := @Finset.filter α P (fun _ => Classical.propDecidable _) A
theorem filterUnique {α : Type*} (P : α → Prop) (d : DecidablePred P) (A : Finset α) :
    @Finset.filter α P d A=fixedFilter P A := by ext;simp only [fixedFilter,Finset.mem_filter]
noncomputable def fixedInter {α : Type} (A B : Finset α) := letI:=Classical.decEq α;A ∩ B
theorem interUnique {α : Type} (d : DecidableEq α) (A B : Finset α) : (letI:=d;A ∩ B)=fixedInter A B := by ext;simp [fixedInter]
noncomputable def fixedImage {α β : Type} (f : α→β) (A : Finset α) := letI:=Classical.decEq β;A.image f
theorem imageUnique {α β : Type} (d : DecidableEq β) (f : α→β) (A : Finset α) : (letI:=d;A.image f)=fixedImage f A := by ext;simp [fixedImage]
end PEqualNP.Outside.L_lib_1722_aux
open PEqualNP.Outside.L_lib_1722_aux in
theorem PEqualNP.Outside.L_lib_1722 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n : Nat) (E : Fin n → Fin n → Prop),
    let good := fun π : Equiv.Perm (Fin n) => ∀ i, E i (π i)
    (∃ π, good π) →
    let share := fun x y : Fin n => ∃ i π ρ, good π ∧ good ρ ∧ π i = x ∧ ρ i = y
    let comp := fun x => Finset.univ.filter (fun y => Relation.ReflTransGen share x y)
    let parts := (Finset.univ : Finset (Fin n)).image comp
    let pairs := parts.filter (fun B => B.card = 2)
    let RowSet := Finset (Fin n)
    let image := fun (U : RowSet) (π : Equiv.Perm (Fin n)) => U.image (fun i => π i)
    let cost := fun {h : Nat} (P : Fin h → RowSet) => ∑ j, (P j).card
    let works := fun {h : Nat} (P : Fin h → RowSet) (r : Nat) =>
      ∀ U π ρ, good π → good ρ → image U π ≠ image U ρ →
        r ≤ (Finset.univ.filter (fun j =>
          ((image U π) ∩ P j).card % 2 ≠ ((image U ρ) ∩ P j).card % 2)).card
    (∀ B ∈ parts, B.card ≤ 3) →
    let k := n - parts.card
    ∀ h : Nat,
      ((∃ P : Fin h → RowSet, works P 3) ↔ 2^k * (h+1) ≤ 2^h) ∧
      ((∀ B ∈ parts, B.card ≤ 2) →
        (∀ P : Fin h → RowSet, works P 3 → 3*pairs.card ≤ cost P) ∧
        ((∃ P : Fin h → RowSet, works P 3 ∧ cost P = 3*pairs.card) ↔
          2^k * (h+1) ≤ 2^h))) := by
  classical
  intro n E good existsGood share comp parts' pairs' RowSet image cost works allSmall k h
  obtain ⟨base,valid⟩:=existsGood
  have compEq (x) : comp x=block E x := by
    ext y;rw [memBlock];simp only [comp,Finset.mem_filter,Finset.mem_univ,true_and];rfl
  have partsEq : parts'=parts E := by
    ext B;simp only [parts',parts,Finset.mem_image,Finset.mem_univ,true_and,compEq]
  have pairsEq : pairs'=pairs E := by
    ext B;simp only [pairs',pairs,Finset.mem_filter,partsEq]
  have ws (P : Fin h→SetN n) : works P 3 ↔ Works E P := by
    simp only [works,Works,image,good,Good,imageUnique,interUnique,filterUnique];rfl
  have bound : ∀ B∈parts E,B.card≤3 := fun B hb=>allSmall B (partsEq.symm ▸ hb)
  have target : k=n-(parts E).card := by dsimp only [k];rw [partsEq]
  rw [target,pairsEq]
  constructor
  · constructor
    · rintro ⟨P,w⟩;exact lengthLower valid bound P ((ws P).mp w)
    · intro budget;obtain ⟨P,w,_⟩:=witnesses valid bound budget;exact ⟨P,(ws P).mpr w⟩
  · intro small
    have size : ∀B∈parts E,B.card≤2 := fun B hb=>small B (partsEq.symm ▸ hb)
    refine ⟨fun P w=>minCost valid size P ((ws P).mp w),?_⟩
    constructor
    · rintro ⟨P,w,_⟩;exact lengthLower valid bound P ((ws P).mp w)
    · intro budget;obtain ⟨P,w,c⟩:=witnesses valid bound budget
      exact ⟨P,(ws P).mpr w,by simpa only [cost,pairCount size] using c⟩
