import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1706_aux
open scoped Classical
abbrev Side (n : Nat) := Finset (Fin n)
abbrev Rel (n : Nat) := Fin n → Fin n → Prop
def Match (R : Rel n) (X Y : Side n) := ∃f : Fin n → Fin n,Set.InjOn f X ∧ ∀i∈X,f i∈Y ∧ R i (f i)
def Reaches (R : Rel n) (U S : Side n) := ∃π : Equiv.Perm (Fin n),(∀i,R i (π i)) ∧ ∀i,i∈U ↔ π i∈S
theorem merge {R : Rel n} {X Y V W : Side n} (dis : Disjoint X V) (sep : Disjoint Y W) (a : Match R X Y) (b : Match R V W) : Match R (X∪V) (Y∪W) := by
  classical
  obtain ⟨f,fi,fe⟩:=a;obtain ⟨g,gi,ge⟩:=b
  let h (i : Fin n):=if i∈X then f i else g i
  have note {i} (v : i∈V) : i∉X := fun x => Finset.disjoint_left.mp dis x v
  have diff {i j} (xi : i∈X) (vj : j∈V) : f i≠g j := by
    intro eq;exact Finset.disjoint_left.mp sep (eq ▸ (fe i xi).1) (ge j vj).1
  refine ⟨h,?_,?_⟩
  · intro i a j b eq;rcases Finset.mem_union.mp a with ix|iv <;> rcases Finset.mem_union.mp b with jx|jv
    · exact fi ix jx (by simpa [h,ix,jx] using eq)
    · exact ((diff ix jv) (by simpa [h,ix,note jv] using eq)).elim
    · exact ((diff jx iv) (by simpa [h,jx,note iv] using eq.symm)).elim
    · exact gi iv jv (by simpa [h,note iv,note jv] using eq)
  · intro i hi;rcases Finset.mem_union.mp hi with x|v
    · simp only [h,if_pos x];exact ⟨Finset.mem_union_left _ (fe i x).1,(fe i x).2⟩
    · simp only [h,if_neg (note v)];exact ⟨Finset.mem_union_right _ (ge i v).1,(ge i v).2⟩
theorem completeMatch {R : Rel n} {X Y : Side n} (size : X.card=Y.card) (all : ∀i∈X,∀j∈Y,R i j) : Match R X Y := by
  classical
  let e:=Finset.equivOfCardEq size
  let f (i : Fin n):=if h:i∈X then (e ⟨i,h⟩).val else i
  have atX {i} (hi : i∈X) : f i=(e ⟨i,hi⟩).val := by simp [f,hi]
  refine ⟨f,?_,?_⟩
  · intro i hi j hj eq
    have pair : (⟨i,hi⟩ : ↥X)=⟨j,hj⟩ := e.injective (Subtype.ext (by simpa only [atX hi,atX hj] using eq))
    exact congrArg Subtype.val pair
  · intro i hi;rw [atX hi];exact ⟨(e ⟨i,hi⟩).property,all _ hi _ (e ⟨i,hi⟩).property⟩
theorem extendMatch {R : Rel n} {X T Y : Side n} (inc : T⊆X) (sz : X.card=Y.card)
    (seed : Match R T Y) (rest : ∀i∈X \ T,∀j∈Y,R i j) : Match R X Y := by
  classical
  obtain ⟨f,inj,works⟩:=seed
  let V:=T.image f
  have sub : V⊆Y := by intro j hj;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj;exact (works _ hi).1
  have vs : V.card=T.card := Finset.card_image_of_injOn inj
  have exactSeed : Match R T V := ⟨f,inj,fun i hi => ⟨Finset.mem_image_of_mem f hi,(works _ hi).2⟩⟩
  have ex : Match R (X \ T) (Y \ V) := completeMatch (by rw [Finset.card_sdiff_of_subset inc,Finset.card_sdiff_of_subset sub,sz,vs]) (fun i hi j hj => rest i hi j (Finset.mem_sdiff.mp hj).1)
  have first : T∪(X \ T)=X := by ext i;simp;grind
  have second : V∪(Y \ V)=Y := by ext i;simp;grind
  rw [←first,←second];exact merge (by apply Finset.disjoint_left.mpr;intro i h g;exact (Finset.mem_sdiff.mp g).2 h) (by apply Finset.disjoint_left.mpr;intro i h g;exact (Finset.mem_sdiff.mp g).2 h) exactSeed ex
theorem glue {R : Rel n} {U S : Side n} (a : Match R U S) (b : Match R Uᶜ Sᶜ) : Reaches R U S := by
  classical
  obtain ⟨f,fi,fu⟩:=a;obtain ⟨g,gi,gu⟩:=b
  let h (i : Fin n):=if i∈U then f i else g i
  have dest i : i∈U ↔ h i∈S := by
    by_cases mem:i∈U
    · simp [h,mem,(fu i mem).1]
    · simp [h,mem,Finset.mem_compl.mp (gu i (Finset.mem_compl.mpr mem)).1]
  have inject : Function.Injective h := by
    intro i j eq;have same := (dest i).trans ((eq ▸ Iff.rfl : h i∈S ↔ h j∈S).trans (dest j).symm)
    by_cases iu:i∈U
    · have ju:=same.mp iu;exact fi iu ju (by simpa [h,iu,ju] using eq)
    · have ju : j∉U := fun x => iu (same.mpr x)
      exact gi (Finset.mem_compl.mpr iu) (Finset.mem_compl.mpr ju) (by simpa [h,iu,ju] using eq)
  let perm:=Equiv.ofBijective h ⟨inject,Finite.surjective_of_injective inject⟩
  refine ⟨perm,?_,dest⟩;intro i;change R i (h i);by_cases hi:i∈U
  · simpa [h,hi] using (fu i hi).2
  · simpa [h,hi] using (gu i (Finset.mem_compl.mpr hi)).2
end PEqualNP.Outside.L_lib_1706_aux

namespace PEqualNP.Outside.L_lib_1706_aux
open scoped Classical
def Small (H : Rel n) : Rel n := fun i j => i=j ∨ H i j ∨ H j i
def Large (U : Side n) (H : Rel n) : Rel n := fun i j => (i∈U ↔ j∈U) ∨ H i j ∨ H j i
def Sane (U : Side n) (H : Rel n) := ∀i j,H i j → i∈U ∧ j∉U
theorem largeSym {U : Side n} {H : Rel n} {i j} (h : Large U H i j) : Large U H j i := by unfold Large at *;tauto
theorem inverseReach {R : Rel n} {U S : Side n} (symm : ∀i j,R i j → R j i) (reach : Reaches R U S) : Reaches R S U := by
  obtain ⟨π,edge,dest⟩:=reach
  exact ⟨π.symm,fun i => by simpa using symm _ _ (edge (π.symm i)),fun i => by simpa using (dest (π.symm i)).symm⟩
theorem diffSize {U S : Side n} : (U \ S).card=(S \ U).card ↔ U.card=S.card := by
  have a:=Finset.card_sdiff_add_card_inter U S
  have b:=Finset.card_sdiff_add_card_inter S U
  rw [Finset.inter_comm S U] at b;omega
theorem destImage {U S : Side n} {π : Equiv.Perm (Fin n)} : U.image (fun i=>π i)=S ↔ ∀i,i∈U ↔ π i∈S := by
  constructor
  · rintro rfl i;simp
  · intro dest;ext j;constructor
    · intro h;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h;exact (dest _).mp hi
    · intro h;exact Finset.mem_image.mpr ⟨π.symm j,(dest _).mpr (by simpa),by simp⟩
theorem reachSize {R : Rel n} {U S : Side n} (reach : Reaches R U S) : U.card=S.card := by
  obtain ⟨π,_,d⟩:=reach;rw [←destImage.mpr d,Finset.card_image_of_injective _ π.injective]
theorem mapMatch {R Q : Rel n} {X Y : Side n} (f : ∀i j,R i j→Q i j) (m : Match R X Y) : Match Q X Y := by
  obtain ⟨g,inj,ok⟩:=m;exact ⟨g,inj,fun i hi => ⟨(ok i hi).1,f _ _ (ok i hi).2⟩⟩
theorem flipMatch {R : Rel n} {X Y : Side n} (size : X.card=Y.card) (m : Match R X Y) : Match (fun j i => R i j) Y X := by
  classical
  obtain ⟨f,inj,ok⟩:=m
  have cover : X.image f=Y := Finset.eq_of_subset_of_card_le (by intro j hj;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj;exact (ok _ hi).1) (by rw [Finset.card_image_of_injOn inj,size])
  let g (i : ↥X) : ↥Y := ⟨f i,(ok _ i.property).1⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j eq;exact Subtype.ext (inj i.property j.property (congrArg Subtype.val eq))
    · intro j;have mem : j.val∈X.image f := cover.symm ▸ j.property
      obtain ⟨i,hi,ij⟩:=Finset.mem_image.mp mem;exact ⟨⟨i,hi⟩,Subtype.ext ij⟩
  let e:=Equiv.ofBijective g bij
  let back (j : Fin n):=if h:j∈Y then (e.symm ⟨j,h⟩).val else j
  have val {j} (hj : j∈Y) : back j=(e.symm ⟨j,hj⟩).val := by simp [back,hj]
  refine ⟨back,?_,?_⟩
  · intro i hi j hj eq
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext (by simpa only [val hi,val hj] using eq)))
  · intro j hj;rw [val hj]
    let i:=e.symm ⟨j,hj⟩
    have eq : f i.val=j := congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩)
    refine ⟨i.property,?_⟩;change R i.val j;exact eq ▸ (ok i.val i.property).2
end PEqualNP.Outside.L_lib_1706_aux

namespace PEqualNP.Outside.L_lib_1706_aux
open scoped Classical
theorem sameMatch {H : Rel n} (V : Side n) : Match (Small H) V V :=
  ⟨id,fun _ _ _ _ h => h, fun _ hi => ⟨hi,Or.inl rfl⟩⟩
theorem sparse {H : Rel n} {U S : Side n} (hs : Sane U H) :
  Reaches (Small H) U S ↔ (U \ S).card=(S \ U).card ∧ Match H (U \ S) (S \ U) := by
  classical
  constructor
  · intro reach;refine ⟨diffSize.mpr (reachSize reach),?_⟩
    obtain ⟨π,edge,d⟩:=reach;refine ⟨π,π.injective.injOn,?_⟩
    intro i hi;obtain ⟨iu,is'⟩:=Finset.mem_sdiff.mp hi;have ps:=(d _).mp iu
    have good : H i (π i) := by
      rcases edge i with eq|f|b
      · exact (is' (eq ▸ ps)).elim
      · exact f
      · exact ((hs _ _ b).2 iu).elim
    exact ⟨Finset.mem_sdiff.mpr ⟨ps,(hs _ _ good).2⟩,good⟩
  · rintro ⟨size,m⟩
    have f:=mapMatch (fun i j (e : H i j)=>show Small H i j from Or.inr (Or.inl e)) m
    have b:=mapMatch (fun j i (e : H i j)=>show Small H j i from Or.inr (Or.inr e)) (flipMatch size m)
    have a:=merge (X:=U \ S) (V:=U∩S) (Y:=S \ U) (W:=U∩S) (by rw [Finset.disjoint_left];simp;tauto) (by rw [Finset.disjoint_left];simp;tauto) f (sameMatch _)
    have c:=merge (X:=S \ U) (Y:=U \ S) (V:=Uᶜ∩Sᶜ) (W:=Uᶜ∩Sᶜ) (by rw [Finset.disjoint_left];simp;tauto) (by rw [Finset.disjoint_left];simp;tauto) b (sameMatch _)
    apply glue
    · convert a using 1 <;> ext i <;> simp <;> tauto
    · convert c using 1 <;> ext i <;> simp <;> tauto
end PEqualNP.Outside.L_lib_1706_aux

namespace PEqualNP.Outside.L_lib_1706_aux
open scoped Classical
theorem largeSpec {H : Rel n} {U S : Side n} (hs : Sane U H) :
  Reaches (Large U H) U S ↔ (U \ S).card=(S \ U).card ∧ Match H (U \ S) Uᶜ ∧ Match (fun j i=>H i j) (S \ U) U := by
  classical
  have symm : ∀i j,Large U H i j→Large U H j i := fun _ _ h => largeSym h
  constructor
  · intro reach;refine ⟨diffSize.mpr (reachSize reach),?_⟩
    obtain ⟨π,edge,d⟩:=inverseReach symm reach
    constructor
    · refine ⟨π,π.injective.injOn,?_⟩;intro i hi
      obtain ⟨iu,is'⟩:=Finset.mem_sdiff.mp hi;have pu:π i∉U := fun h => is' ((d i).mpr h)
      refine ⟨Finset.mem_compl.mpr pu,?_⟩
      rcases edge i with same|f|b
      · exact (pu (same.mp iu)).elim
      · exact f
      · exact ((hs _ _ b).2 iu).elim
    · refine ⟨π,π.injective.injOn,?_⟩;intro j hj
      obtain ⟨js,ju⟩:=Finset.mem_sdiff.mp hj;have pu:=(d j).mp js;refine ⟨pu,?_⟩
      rcases edge j with same|f|b
      · exact (ju (same.mpr pu)).elim
      · exact (ju (hs _ _ f).1).elim
      · exact b
  · rintro ⟨eq,f,b⟩;have size:=diffSize.mp eq
    apply inverseReach symm;apply glue
    · apply extendMatch (T:=S \ U) Finset.sdiff_subset size.symm (mapMatch (fun _ _ h=>Or.inr (Or.inr h)) b)
      intro i hi j hj;apply Or.inl
      have iu : i∈U := by simp at hi;tauto
      exact iff_of_true iu hj
    · apply extendMatch (T:=U \ S) (by intro i hi;exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2) (by simp [Finset.card_compl,size]) (mapMatch (fun _ _ h=>Or.inr (Or.inl h)) f)
      intro i hi j hj;apply Or.inl
      have iu : i∉U := by simp at hi;tauto
      exact iff_of_false iu (Finset.mem_compl.mp hj)
end PEqualNP.Outside.L_lib_1706_aux

namespace PEqualNP.Outside.L_lib_1706_aux
open scoped Classical
theorem reachMono {R Q : Rel n} {U S : Side n} (inc : ∀i j,R i j→Q i j) (reach : Reaches R U S) : Reaches Q U S := by
  obtain ⟨π,e,d⟩:=reach;exact ⟨π,fun i=>inc _ _ (e i),d⟩
theorem singletonMatch {R : Rel n} {X : Side n} {i j} (hj : j∈X) (e : R i j) : Match R {i} X := by
  refine ⟨fun _=>j,?_,?_⟩
  · intro a ha b hb _;have aa:a=i:=Finset.mem_singleton.mp ha;have bb:b=i:=Finset.mem_singleton.mp hb;exact aa.trans bb.symm
  · intro a ha;simpa only [Finset.mem_singleton.mp ha] using And.intro hj e
theorem edgeSpec {H : Rel n} {U : Side n} (hs : Sane U H) :
    (∀S,Reaches (Large U H) U S → Reaches (Small H) U S) ↔
    ∀i j,(∃v,H i v)→(∃u,H u j)→H i j := by
  classical
  constructor
  · intro inc i j ⟨v,iv⟩ ⟨u,uj⟩
    obtain ⟨hi,hv⟩:=hs _ _ iv;obtain ⟨hu,hj⟩:=hs _ _ uj
    have ne : i≠j := fun eq=>hj (eq ▸ hi)
    let S:=insert j (U.erase i)
    have a : U \ S={i} := by ext x;simp [S];grind
    have b : S \ U={j} := by ext x;simp [S];grind
    have large : Reaches (Large U H) U S := by
      apply (largeSpec hs).mpr;rw [a,b]
      exact ⟨by simp,singletonMatch (Finset.mem_compl.mpr hv) iv,singletonMatch hu uj⟩
    have small:=((sparse hs).mp (inc S large)).2;rw [a,b] at small
    obtain ⟨f,_,ok⟩:=small;obtain ⟨mem,edge⟩:=ok i (Finset.mem_singleton_self i)
    simpa only [Finset.mem_singleton.mp mem] using edge
  · intro complete S large
    obtain ⟨size,⟨f,_,forward⟩,⟨g,_,back⟩⟩:=(largeSpec hs).mp large
    exact (sparse hs).mpr ⟨size,completeMatch size (fun i hi j hj=>complete _ _ ⟨_,(forward i hi).2⟩ ⟨_,(back j hj).2⟩)⟩
end PEqualNP.Outside.L_lib_1706_aux

namespace PEqualNP.Outside.L_lib_1706_aux
noncomputable def fixedDiff {α : Type} (A B : Finset α) := letI:=Classical.decEq α;A \ B
theorem diffUnique {α : Type} (d : DecidableEq α) (A B : Finset α) : (letI:=d;A \ B)=fixedDiff A B := by ext;simp [fixedDiff]
noncomputable def fixedImage {α β : Type} (f : α→β) (A : Finset α) := letI:=Classical.decEq β;A.image f
theorem imageUnique {α β : Type} (d : DecidableEq β) (f : α→β) (A : Finset α) : (letI:=d;A.image f)=fixedImage f A := by ext;simp [fixedImage]
noncomputable def fixedUniv (α : Type) [Finite α] := @Finset.univ α (Fintype.ofFinite α)
theorem univUnique {α : Type} [Finite α] (d : Fintype α) : @Finset.univ α d=fixedUniv α := by ext;simp only [fixedUniv,Finset.mem_univ]
end PEqualNP.Outside.L_lib_1706_aux
open PEqualNP.Outside.L_lib_1706_aux in
theorem PEqualNP.Outside.L_lib_1706 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n : Nat) (U : Finset (Fin n)) (H : Fin n → Fin n → Prop),
    (∀ i j, H i j → i ∈ U ∧ j ∉ U) →
    let cross := fun i j => H i j ∨ H j i
    let small := fun i j => i = j ∨ cross i j
    let large := fun i j => (i ∈ U ↔ j ∈ U) ∨ cross i j
    let states := fun E : Fin n → Fin n → Prop =>
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, E i (π i))).image
        (fun π => U.image (fun i => π i))
    let fits := fun (A B : Finset (Fin n)) (forward : Bool) =>
      ∃ f : Fin n → Fin n, Set.InjOn f (↑A : Set (Fin n)) ∧
        ∀ i ∈ A, f i ∈ B ∧ (if forward then H i (f i) else H (f i) i)
    (∀ E : Fin n → Fin n → Prop, (∀ i j, small i j → E i j) →
      (∀ i j, E i j → large i j) → states small ⊆ states E ∧ states E ⊆ states large) ∧
    (∀ S : Finset (Fin n),
      let A := U \ S
      let B := S \ U
      (S ∈ states small ↔ A.card = B.card ∧ fits A B true) ∧
      (S ∈ states large ↔ A.card = B.card ∧
        fits A (Finset.univ \ U) true ∧ fits B U false)) ∧
    ((states small = states large) ↔
      ∀ i j, (∃ v, H i v) → (∃ u, H u j) → H i j)) := by
  classical
  intro n U H hs cross small large states fits
  have spec (E : Rel n) (S : Side n) : S∈states E ↔ Reaches E U S := by
    simp only [states,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨π,edge,im⟩;exact ⟨π,edge,destImage.mp (by simpa only [imageUnique] using im)⟩
    · rintro ⟨π,edge,d⟩;exact ⟨π,edge,by simpa only [imageUnique] using destImage.mpr d⟩
  have sm : small=PEqualNP.Outside.L_lib_1706_aux.Small H := rfl
  have lg : large=Large U H := rfl
  have sl : ∀i j,small i j → large i j := by
    intro i j h;rcases h with rfl|h
    · exact Or.inl Iff.rfl
    · exact Or.inr h
  have mono (E F : Rel n) (h : ∀i j,E i j→F i j) : states E⊆states F :=
    fun S mem => (spec F S).mpr (reachMono h ((spec E S).mp mem))
  refine ⟨fun E a b=>⟨mono _ _ a,mono _ _ b⟩,?_,?_⟩
  · intro S;dsimp only;constructor
    · rw [spec,sm];simpa only [Match,fits,Bool.true_eq,ite_true,diffUnique] using sparse (S:=S) hs
    · rw [spec,lg];simpa only [Match,fits,Bool.true_eq,ite_true,Bool.false_eq_true,ite_false,Finset.compl_eq_univ_sdiff,diffUnique,univUnique] using largeSpec (S:=S) hs
  · constructor
    · intro eq;apply (edgeSpec hs).mp;intro S h
      apply (spec small S).mp;rw [eq];exact (spec large S).mpr h
    · intro complete;apply Finset.Subset.antisymm (mono _ _ sl);intro S h
      exact (spec small S).mpr ((edgeSpec hs).mpr complete S ((spec large S).mp h))
