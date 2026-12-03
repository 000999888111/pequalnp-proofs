import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2834_aux
open Finset Function Relation
private lemma mf1 {α:Type*} {s:Finset α} {p:α→ Prop} [DecidablePred p] {a:α} (h:a∈s.filter p):a∈s∧p a:=mem_filter.mp h
private lemma mf2 {α:Type*} {s:Finset α} {p:α→ Prop} [DecidablePred p] {a:α} (h:a∈s∧p a):a∈s.filter p:=mem_filter.mpr h
private lemma mi1 {α β:Type*} [DecidableEq β] {s:Finset α} {f:α→ β} {b:β} (h:b∈s.image f):∃ a∈s,f a=b:=mem_image.mp h
private lemma mi2 {α β:Type*} [DecidableEq β] {s:Finset α} {f:α→ β} {b:β} (h:∃ a∈s,f a=b):b∈s.image f:=mem_image.mpr h
private lemma me1 {α:Type*} [DecidableEq α] {s:Finset α} {a b:α} (h:a∈s.erase b):a≠b∧a∈s:=mem_erase.mp h
private lemma me2 {α:Type*} [DecidableEq α] {s:Finset α} {a b:α} (h:a≠b∧a∈s):a∈s.erase b:=mem_erase.mpr h
private lemma mu1 {α:Type*} [DecidableEq α] {s t:Finset α} {a:α} (h:a∈s∪t):a∈s∨a∈t:=mem_union.mp h
private lemma mu2 {α:Type*} [DecidableEq α] {s t:Finset α} {a:α} (h:a∈s∨a∈t):a∈s∪t:=mem_union.mpr h
private lemma ms1 {α:Type*} [DecidableEq α] {s t:Finset α} {a:α} (h:a∈s\t):a∈s∧a∉t:=mem_sdiff.mp h
private lemma ms2 {α:Type*} [DecidableEq α] {s t:Finset α} {a:α} (h:a∈s∧a∉t):a∈s\t:=mem_sdiff.mpr h
private lemma mb1 {α β:Type*} [DecidableEq β] {s:Finset α} {t:α→ Finset β} {b:β} (h:b∈s.biUnion t):∃ a∈s,b∈t a:=mem_biUnion.mp h
private lemma mb2 {α β:Type*} [DecidableEq β] {s:Finset α} {t:α→ Finset β} {b:β} (h:∃ a∈s,b∈t a):b∈s.biUnion t:=mem_biUnion.mpr h
private lemma mn1 {α:Type*} [DecidableEq α] {s:Finset α} {a b:α} (h:a∈insert b s):a=b∨a∈s:=mem_insert.mp h
private lemma mn2 {α:Type*} [DecidableEq α] {s:Finset α} {a b:α} (h:a=b∨a∈s):a∈insert b s:=mem_insert.mpr h
private lemma mg1 {α:Type*} {a b:α} (h:a∈({b}:Finset α)):a=b:=mem_singleton.mp h
private lemma mg2 {α:Type*} {a b:α} (h:a=b):a∈({b}:Finset α):=mem_singleton.mpr h
private lemma mv {α:Type*} [Fintype α] (a:α):a∈(univ:Finset α):=mem_univ a
private lemma miom {α:Type*} [DecidableEq α] {s:Finset α} {a b:α} (h:a∈s):a∈insert b s:=mem_insert_of_mem h
private lemma esub {α:Type*} [DecidableEq α] (a:α) (s:Finset α):s.erase a⊆s:=erase_subset a s
private lemma its' {α:Type*} (f:α→ α) (n:ℕ) (x:α):f^[n.succ] x=f (f^[n] x):=iterate_succ_apply' f n x
private lemma its {α:Type*} (f:α→ α) (n:ℕ) (x:α):f^[n.succ] x=f^[n] (f x):=iterate_succ_apply f n x
private lemma ita {α:Type*} (f:α→ α) (m n:ℕ) (x:α):f^[m+n] x=f^[m] (f^[n] x):=iterate_add_apply f m n x
private lemma rtr {α:Type*} {r:α→ α→ Prop} {a b c:α} (h1:ReflTransGen r a b) (h2:ReflTransGen r b c):ReflTransGen r a c:=ReflTransGen.trans h1 h2
private lemma rsg {α:Type*} {r:α→ α→ Prop} {a b:α} (h:r a b):ReflTransGen r a b:=ReflTransGen.single h
private lemma rtl {α:Type*} {r:α→ α→ Prop} {a b c:α} (h1:ReflTransGen r a b) (h2:r b c):ReflTransGen r a c:=ReflTransGen.tail h1 h2
private lemma nml {a b:ℕ} (h:0<b):a%b<b:=Nat.mod_lt a h
private lemma nme {a b:ℕ} (h:a<b):a%b=a:=Nat.mod_eq_of_lt h
private lemma cA {α β:Sort*} (f:α→ β) {a b:α} (h:a=b):f a=f b:=congrArg f h
private def ab {p:Prop} {q:Sort*} (h1:p) (h2:¬ p):q:=absurd h1 h2
section NonCrossing
def qah (w:ℕ) (R:Fin w→ Fin w→ Prop):Prop :=
 ∀ a b c d:Fin w,a < b→ b < c→ c < d→ R a c→ R b d→ R a b
open Classical in
noncomputable def qaP (w:ℕ) (R:Fin w→ Fin w→ Prop):Fin w→ Bool × Bool :=
 fun i=>(decide (∀ j:Fin w,j < i→ ¬ R i j),decide (∀ j:Fin w,i < j→ ¬ R i j))
open Classical in
lemma qav (w:ℕ) (R₁ R₂:Fin w→ Fin w→ Prop)
 (heq₁:Equivalence R₁) (hnc₁:qah w R₁)
 (heq₂:Equivalence R₂) (hnc₂:qah w R₂)
 (hcode:qaP w R₁=qaP w R₂):R₁=R₂:= by
 have ja:∀ i:Fin w,
  ((∀ j:Fin w,j < i→ ¬ R₁ i j)↔(∀ j:Fin w,j < i→ ¬ R₂ i j)) ∧
  ((∀ j:Fin w,i < j→ ¬ R₁ i j)↔(∀ j:Fin w,i < j→ ¬ R₂ i j)):= by
  intro i;have hi:=congrFun hcode i;simp only [qaP,Prod.mk.injEq,decide_eq_decide] at hi;exact hi
 have jb:∀ m:ℕ,m≤ w→ ∀ (a b:Fin w),a.val < m→ b.val < m→ (R₁ a b↔R₂ a b):= by
  intro m
  induction m with
  | zero=>intro _ a _ ha;omega
  | succ k ih =>
   intro hk;have jc:∀ a b:Fin w,a.val < k→ b.val < k→ (R₁ a b↔R₂ a b):=ih (by omega)
   let I:Fin w:=⟨k,hk⟩;have jd:∀ j:Fin w,j < I→ (R₁ I j↔R₂ I j):= by
    by_cases hmin1:∀ j:Fin w,j < I→ ¬ R₁ I j
    · have je:∀ j:Fin w,j < I→ ¬ R₂ I j:=(ja I).1.mp hmin1;intro j hj;exact ⟨fun h=>ab h (hmin1 j hj),fun h=>ab h (je j hj)⟩
    · have je:¬ ∀ j:Fin w,j < I→ ¬ R₂ I j:= fun h=>hmin1 ((ja I).1.mpr h);have jf:∃ a:Fin w,a < I∧R₁ I a:= by
       by_contra h;apply hmin1;intro j hj h1;exact h ⟨j,hj,h1⟩
      have jg:∃ a:Fin w,a < I∧R₂ I a:= by
       by_contra h;apply je;intro j hj h2;exact h ⟨j,hj,h2⟩
      let Open₁:Finset (Fin w):=univ.filter (fun j=>j < I∧∃ m:Fin w,I≤ m∧R₁ j m);let Open₂:Finset (Fin w):=univ.filter (fun j=>j < I∧∃ m:Fin w,I≤ m∧R₂ j m);have jh:Open₁=Open₂:= by
       ext j;simp only [Open₁,Open₂,mem_filter,mem_univ,true_and];constructor
       · rintro ⟨hjI,m,hmI,hjm⟩
         refine ⟨hjI,?_⟩
         let Cl:Finset (Fin w):=univ.filter (fun u=>u < I∧R₁ u j);have ji:Cl.Nonempty:=⟨j,mf2 ⟨mv _,hjI,heq₁.refl j⟩⟩;let u:=Cl.max' ji;have jj:u∈Cl:=max'_mem Cl ji;obtain ⟨huI,ju⟩:=(mf1 jj).2;have jk:R₁ u m:=heq₁.trans ju hjm;have jl:¬ (∀ z:Fin w,u < z→ ¬ R₁ u z) :=
          fun hall=>hall m (lt_of_lt_of_le huI hmI) jk
         have jm:¬ (∀ z:Fin w,u < z→ ¬ R₂ u z) :=
          fun hall=>jl ((ja u).2.mpr hall)
         have jn:∃ z:Fin w,u < z∧R₂ u z:= by
          by_contra h;apply jm;intro z hz h2;exact h ⟨z,hz,h2⟩
         obtain ⟨z,huz,jt⟩:=jn;have hzI:I≤ z:= by
          by_contra hlt
          have jo:z < I:=lt_of_not_ge hlt;have jp:R₁ u z:=(jc u z huI jo).mpr jt;have jq:z∈Cl:=mf2 ⟨mv _,jo,heq₁.trans (heq₁.symm jp) ju⟩;have hle:z≤ u:=Finset.le_max' Cl z jq;exact not_lt_of_ge hle huz
         have jr:R₂ u j:=(jc u j huI hjI).mp ju;exact ⟨z,hzI,heq₂.trans (heq₂.symm jr) jt⟩
       · rintro ⟨hjI,m,hmI,hjm⟩
         refine ⟨hjI,?_⟩
         let Cl:Finset (Fin w):=univ.filter (fun u=>u < I∧R₂ u j);have ji:Cl.Nonempty:=⟨j,mf2 ⟨mv _,hjI,heq₂.refl j⟩⟩;let u:=Cl.max' ji;have jj:u∈Cl:=max'_mem Cl ji;obtain ⟨huI,jr⟩:=(mf1 jj).2;have js:R₂ u m:=heq₂.trans jr hjm;have jm:¬ (∀ z:Fin w,u < z→ ¬ R₂ u z) :=
          fun hall=>hall m (lt_of_lt_of_le huI hmI) js
         have jl:¬ (∀ z:Fin w,u < z→ ¬ R₁ u z) :=
          fun hall=>jm ((ja u).2.mp hall)
         have jn:∃ z:Fin w,u < z∧R₁ u z:= by
          by_contra h;apply jl;intro z hz h1;exact h ⟨z,hz,h1⟩
         obtain ⟨z,huz,jp⟩:=jn;have hzI:I≤ z:= by
          by_contra hlt
          have jo:z < I:=lt_of_not_ge hlt;have jt:R₂ u z:=(jc u z huI jo).mp jp;have jq:z∈Cl:=mf2 ⟨mv _,jo,heq₂.trans (heq₂.symm jt) jr⟩;have hle:z≤ u:=Finset.le_max' Cl z jq;exact not_lt_of_ge hle huz
         have ju:R₁ u j:=(jc u j huI hjI).mpr jr;exact ⟨z,hzI,heq₁.trans (heq₁.symm ju) jp⟩
      obtain ⟨a₁,ha₁I,ha₁R⟩:=jf;have jv:Open₁.Nonempty :=
       ⟨a₁,mf2 ⟨mv _,ha₁I,I,le_refl I,heq₁.symm ha₁R⟩⟩
      let jstar:=Open₁.max' jv;have jw:jstar∈Open₁:=max'_mem Open₁ jv;have jx:jstar∈Open₂:=jh ▸ jw;obtain ⟨hjstarI,m₁,hm₁I,hjm₁⟩:=(mf1 jw).2;obtain ⟨_,m₂,hm₂I,hjm₂⟩:=(mf1 jx).2;have jy:R₁ I jstar:= by
       have jz:a₁≤ jstar :=
        Finset.le_max' Open₁ a₁ (mf2 ⟨mv _,ha₁I,I,le_refl I,heq₁.symm ha₁R⟩)
       rcases eq_or_lt_of_le jz with rfl | ha₁_lt
       · exact ha₁R
       · rcases eq_or_lt_of_le hm₁I with rfl | hI_lt
         · exact heq₁.symm hjm₁
         · have:=hnc₁ a₁ jstar I m₁ ha₁_lt hjstarI hI_lt (heq₁.symm ha₁R) hjm₁
           exact heq₁.trans ha₁R this
      have jA:R₂ I jstar:= by
       obtain ⟨a₂,ha₂I,ha₂R⟩:=jg;have jB:a₂∈Open₁:= by
        rw [jh];exact mf2 ⟨mv _,ha₂I,I,le_refl I,heq₂.symm ha₂R⟩
       have jC:a₂≤ jstar:=Finset.le_max' Open₁ a₂ jB
       rcases eq_or_lt_of_le jC with rfl | ha₂_lt
       · exact ha₂R
       · rcases eq_or_lt_of_le hm₂I with rfl | hI_lt
         · exact heq₂.symm hjm₂
         · have:=hnc₂ a₂ jstar I m₂ ha₂_lt hjstarI hI_lt (heq₂.symm ha₂R) hjm₂
           exact heq₂.trans ha₂R this
      intro j hjI;constructor
      · intro h1;have h1':R₁ jstar j:=heq₁.trans (heq₁.symm jy) h1;have h2':R₂ jstar j:=(jc jstar j hjstarI hjI).mp h1';exact heq₂.trans jA h2'
      · intro h2;have h2':R₂ jstar j:=heq₂.trans (heq₂.symm jA) h2;have h1':R₁ jstar j:=(jc jstar j hjstarI hjI).mpr h2';exact heq₁.trans jy h1'
   intro a b ha hb
   by_cases ha_lt:a.val < k <;> by_cases hb_lt:b.val < k
   · exact jc a b ha_lt hb_lt
   · have hbk:b=I:=Fin.ext (show b.val=k by omega)
     subst hbk;have haI:a < I:=ha_lt;exact ⟨fun h=>heq₂.symm ((jd a haI).mp (heq₁.symm h)),
      fun h=>heq₁.symm ((jd a haI).mpr (heq₂.symm h))⟩
   · have hak:a=I:=Fin.ext (show a.val=k by omega)
     subst hak;exact jd b hb_lt
   · have hak:a=I:=Fin.ext (show a.val=k by omega)
     have hbk:b=I:=Fin.ext (show b.val=k by omega)
     subst hak;subst hbk;exact ⟨fun _=>heq₂.refl I,fun _=>heq₁.refl I⟩
 funext a b
 exact propext (jb w (le_refl w) a b a.isLt b.isLt)
open Classical in
lemma qt (w:ℕ) :
 ((univ:Finset (Fin w→ Fin w→ Prop)).filter (fun R=>Equivalence R∧qah w R)).card≤ 4 ^ w:= by
 let S:=(univ:Finset (Fin w→ Fin w→ Prop)).filter (fun R=>Equivalence R∧qah w R);have ja:Set.InjOn (qaP w) S:= by
  intro R₁ h1 R₂ h2 hcode;have h1':=(mf1 (Finset.mem_coe.mp h1)).2;have h2':=(mf1 (Finset.mem_coe.mp h2)).2;exact qav w R₁ R₂ h1'.1 h1'.2 h2'.1 h2'.2 hcode
 calc S.card=(S.image (qaP w)).card:=(card_image_of_injOn ja).symm
  _≤ (univ:Finset (Fin w→ Bool × Bool)).card:=card_le_card (Finset.subset_univ _)
  _=4 ^ w:= by simp [Fintype.card_prod,Fintype.card_bool]
lemma qG (a b c d s:Bool)
 (h1:Bool.xor a b=s) (h2:Bool.xor c d=s) :
 Bool.xor a c=Bool.xor b d:= by
 cases a <;> cases b <;> cases c <;> cases d <;> cases s <;> first | rfl | exact ab (h1.trans h2.symm) (by decide)
lemma qJ (a b c d e f g h:Bool)
 (h1:Bool.xor a c=Bool.xor b d)
 (h2:Bool.xor c g=Bool.xor e h)
 (h3:Bool.xor d g=Bool.xor f h) :
 Bool.xor a e=Bool.xor b f:= by
 cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
  simp_all
lemma qV (a b c d e:Bool)
 (h:Bool.xor c b=Bool.xor d e) :
 Bool.xor (Bool.xor a (Bool.xor b c)) a=Bool.xor d e:= by
 cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all
lemma qL (a b c d s:Bool)
 (h1:Bool.xor a c=Bool.xor b d) (h2:Bool.xor c d=s) :
 Bool.xor a b=s:= by
 cases a <;> cases b <;> cases c <;> cases d <;> cases s <;> simp_all
open Classical in
lemma qa
 (c k:ℕ) (u v:Fin k→ Fin c) (sign:Fin k→ Bool)
 (A:Finset (Fin k)) (w:ℕ) (σ:Fin w→ Fin c)
 (InA:Fin c→ Prop)
 (hA_in:∀ e∈A,(u e∈univ.image σ∨InA (u e))∧(v e∈univ.image σ∨InA (v e)))
 (hAc_out:∀ e∈Aᶜ,u e≠v e→ (u e∉univ.image σ→ ¬ InA (u e))∧(v e∉univ.image σ→ ¬ InA (v e)))
 (hnc:∀ X⊆A,qah w (fun i j =>
  Relation.EqvGen (fun x y=>∃ e∈X,(u e=x∧v e=y)∨(u e=y∧v e=x)) (σ i) (σ j))) :
 let good:= fun D:Finset (Fin k)=>∃ b:Fin c→ Bool,∀ e∈D,Bool.xor (b (u e)) (b (v e))=sign e
 (A.powerset.image (fun X=>Aᶜ.powerset.filter (fun Y=>good (X∪Y)))).card≤ 1+8 ^ w:= by
 intro good;let relOf:Finset (Fin k)→ Fin c→ Fin c→ Prop:= fun X =>
  Relation.EqvGen (fun x y=>∃ e∈X,(u e=x∧v e=y)∨(u e=y∧v e=x))
 let pinRel:Finset (Fin k)→ Fin w→ Fin w→ Prop:= fun X i j=>relOf X (σ i) (σ j);have ja:∀ X,Equivalence (relOf X):= fun X=>Relation.EqvGen.is_equivalence _;have jb:∀ X,Equivalence (pinRel X):= fun X =>
  ⟨fun i=>(ja X).refl (σ i),
   fun h=>(ja X).symm h,
   fun h1 h2=>(ja X).trans h1 h2⟩
 have jc:∀ (X:Finset (Fin k)) (b₁ b₂:Fin c→ Bool),
  (∀ e∈X,Bool.xor (b₁ (u e)) (b₁ (v e))=sign e) →
  (∀ e∈X,Bool.xor (b₂ (u e)) (b₂ (v e))=sign e) →
  ∀ x y,relOf X x y→ Bool.xor (b₁ x) (b₂ x)=Bool.xor (b₁ y) (b₂ y):= by
  intro X b₁ b₂ h1 h2 x y hxy
  induction hxy with
  | rel a b hab =>
   obtain ⟨e,heX,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩:=hab
   · exact qG _ _ _ _ (sign e) (h1 e heX) (h2 e heX)
   · exact (qG _ _ _ _ (sign e) (h1 e heX) (h2 e heX)).symm
  | refl _=>rfl
  | symm _ _ _ ih=>exact ih.symm
  | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
 let minRep:Finset (Fin k)→ Fin w→ Fin w:= fun X i =>
  (univ.filter (fun j:Fin w=>pinRel X i j)).min'
   ⟨i,mf2 ⟨mv _,(jb X).refl i⟩⟩
 have jd:∀ X i,pinRel X i (minRep X i):= fun X i =>
  (mf1 (min'_mem _ _)).2
 have je:∀ X i j,pinRel X i j→ minRep X i=minRep X j:= by
  intro X i j hij;have jf:univ.filter (fun t:Fin w=>pinRel X i t) =
   univ.filter (fun t:Fin w=>pinRel X j t):= by
   ext t;simp only [mem_filter,mem_univ,true_and];exact ⟨fun h=>(jb X).trans ((jb X).symm hij) h,
    fun h=>(jb X).trans hij h⟩
  dsimp only [minRep]
  congr 1
 let NCSet:=(univ:Finset (Fin w→ Fin w→ Prop)).filter (fun R=>Equivalence R∧qah w R);let summary:Finset (Fin k)→ Option ((Fin w→ Fin w→ Prop) × (Fin w→ Bool)):= fun X =>
  if hX:good X then
   let bX:=Classical.choose hX
   some (pinRel X,fun i=>Bool.xor (bX (σ i)) (bX (σ (minRep X i))))
  else none
 have jg:∀ X₁∈A.powerset,∀ X₂∈A.powerset,
  summary X₁=summary X₂ →
  Aᶜ.powerset.filter (fun Y=>good (X₁∪Y))=Aᶜ.powerset.filter (fun Y=>good (X₂∪Y)):= by
  intro X₁ hX1 X₂ hX2 hsum;have jh:X₁⊆A:=mem_powerset.mp hX1;have ji:X₂⊆A:=mem_powerset.mp hX2;have jj:good X₁↔good X₂:= by
   constructor
   · intro h1;by_contra h2;simp only [summary,h1,h2,↓reduceDIte] at hsum;cases hsum
   · intro h2;by_contra h1;simp only [summary,h1,h2,↓reduceDIte] at hsum;cases hsum
  ext Y;simp only [mem_filter,mem_powerset]
  refine and_congr_right (fun hYsub=>?_)
  by_cases hg1:good X₁
  · have hg2:good X₂:=jj.mp hg1;simp only [summary,hg1,hg2,↓reduceDIte,Option.some.injEq,Prod.mk.injEq] at hsum;obtain ⟨hR_eq,hP_eq⟩:=hsum;have jk:∀ (X₁' X₂':Finset (Fin k))
     (h1sub:X₁'⊆A) (h2sub:X₂'⊆A)
     (hg1':good X₁') (hg2':good X₂'),
     pinRel X₁'=pinRel X₂' →
     (fun i=>Bool.xor (Classical.choose hg1' (σ i)) (Classical.choose hg1' (σ (minRep X₁' i)))) =
     (fun i=>Bool.xor (Classical.choose hg2' (σ i)) (Classical.choose hg2' (σ (minRep X₂' i)))) →
     good (X₁'∪Y)→ good (X₂'∪Y):= by
     intro X₁' X₂' _ h2sub hg1' hg2' hReq hPeq ⟨b,hb⟩;let b1:=Classical.choose hg1';have hb1:∀ e∈X₁',Bool.xor (b1 (u e)) (b1 (v e))=sign e:=Classical.choose_spec hg1';let b2:=Classical.choose hg2';have hb2:∀ e∈X₂',Bool.xor (b2 (u e)) (b2 (v e))=sign e:=Classical.choose_spec hg2';have jl:∀ e∈X₁',Bool.xor (b (u e)) (b (v e))=sign e :=
      fun e he=>hb e (mem_union_left _ he)
     have hbY:∀ e∈Y,Bool.xor (b (u e)) (b (v e))=sign e :=
      fun e he=>hb e (mem_union_right _ he)
     have jm:minRep X₁'=minRep X₂':= by
      funext i;dsimp only [minRep];congr 1;ext j;rw [hReq]
     have jn:∀ i j:Fin w,pinRel X₂' i j →
      Bool.xor (b (σ i)) (b2 (σ i))=Bool.xor (b (σ j)) (b2 (σ j)):= by
      intro i j hij;have jo:pinRel X₁' i j:= by rw [hReq];exact hij
      have hd1:=jc X₁' b b1 jl hb1 (σ i) (σ j) jo;have hri:minRep X₁' i=minRep X₁' j:=je X₁' i j jo;have jp:minRep X₂' i=minRep X₂' j:=je X₂' i j hij;have hpi:=congrFun hPeq i;have hpj:=congrFun hPeq j;rw [hri] at hpi;rw [jp] at hpi;exact qJ _ _ _ _ _ _ _ _ hd1 hpi hpj
     let b':Fin c→ Bool:= fun x =>
      if hS:x∈univ.image σ∨¬ InA x then b x
      else if hx:∃ i:Fin w,relOf X₂' x (σ i) then
       let i:=Classical.choose hx
       Bool.xor (b2 x) (Bool.xor (b2 (σ i)) (b (σ i)))
      else b2 x
     have jq:∀ i:Fin w,b' (σ i)=b (σ i):= by
      intro i;dsimp only [b'];have hm:σ i∈univ.image σ∨¬ InA (σ i) :=
       Or.inl (mi2 ⟨i,mv _,rfl⟩)
      simp only [hm,↓reduceDIte]
     have jr:∀ x y:Fin c,
      (x∈univ.image σ∨InA x)→ (y∈univ.image σ∨InA y) →
      relOf X₂' x y →
      Bool.xor (b' x) (b2 x)=Bool.xor (b' y) (b2 y):= by
      have hpt:∀ x:Fin c,(x∈univ.image σ∨InA x) →
       ∀ i:Fin w,relOf X₂' x (σ i) →
       Bool.xor (b' x) (b2 x)=Bool.xor (b (σ i)) (b2 (σ i)):= by
       intro x hxA i hxi
       by_cases hS:x∈univ.image σ
       · obtain ⟨j,_,rfl⟩:=mi1 hS;rw [jq j];exact jn j i hxi
       · have js:InA x:=hxA.resolve_left hS;have jt:¬ (x∈univ.image σ∨¬ InA x):= fun h=>h.elim hS (fun hn=>hn js);have hex:∃ j:Fin w,relOf X₂' x (σ j):=⟨i,hxi⟩;dsimp only [b'];simp only [jt,hex,↓reduceDIte];have hj:=Classical.choose_spec hex;have hji:pinRel X₂' (Classical.choose hex) i:=(ja X₂').trans ((ja X₂').symm hj) hxi;have hd:=jn (Classical.choose hex) i hji
         exact qV _ _ _ _ _ hd
      intro x y hxA hyA hxy
      by_cases hex:∃ i:Fin w,relOf X₂' x (σ i)
      · obtain ⟨i,hxi⟩:=hex;have hyi:relOf X₂' y (σ i):=(ja X₂').trans ((ja X₂').symm hxy) hxi;exact (hpt x hxA i hxi).trans (hpt y hyA i hyi).symm
      · have ju:x∉univ.image σ:= by
         intro hm;obtain ⟨i,_,rfl⟩:=mi1 hm;exact hex ⟨i,(ja X₂').refl _⟩
        have jv:¬ ∃ i:Fin w,relOf X₂' y (σ i):= fun ⟨i,hyi⟩=>hex ⟨i,(ja X₂').trans hxy hyi⟩;have jw:y∉univ.image σ:= by
         intro hm;obtain ⟨i,_,rfl⟩:=mi1 hm;exact jv ⟨i,(ja X₂').refl _⟩
        have js:InA x:=hxA.resolve_left ju;have jx:InA y:=hyA.resolve_left jw;have hnx:¬ (x∈univ.image σ∨¬ InA x):= fun h=>h.elim ju (fun hn=>hn js);have hny:¬ (y∈univ.image σ∨¬ InA y):= fun h=>h.elim jw (fun hn=>hn jx);dsimp only [b'];simp only [hnx,hny,hex,jv,↓reduceDIte]
        cases b2 x <;> cases b2 y <;> rfl
     refine ⟨b',fun e he=>?_⟩
     rcases mu1 he with he2 | heY
     · have hA:=hA_in e (h2sub he2);have jy:relOf X₂' (u e) (v e):=Relation.EqvGen.rel _ _ ⟨e,he2,Or.inl ⟨rfl,rfl⟩⟩;have hd:=jr (u e) (v e) hA.1 hA.2 jy;exact qL _ _ _ _ (sign e) hd (hb2 e he2)
     · by_cases hloop:u e=v e
       · rw [hloop];have hbe:=hbY e heY;rw [hloop] at hbe;simp only [Bool.xor_self] at hbe ⊢;exact hbe
       · have hAc:=hAc_out e (hYsub heY) hloop;have hu:u e∈univ.image σ∨¬ InA (u e):= by
          by_cases h:u e∈univ.image σ
          · exact Or.inl h
          · exact Or.inr (hAc.1 h)
         have hv:v e∈univ.image σ∨¬ InA (v e):= by
          by_cases h:v e∈univ.image σ
          · exact Or.inl h
          · exact Or.inr (hAc.2 h)
         have hbu:b' (u e)=b (u e):= by dsimp only [b'];simp only [hu,↓reduceDIte]
         have hbv:b' (v e)=b (v e):= by dsimp only [b'];simp only [hv,↓reduceDIte]
         rw [hbu,hbv];exact hbY e heY
    exact ⟨jk X₁ X₂ jh ji hg1 hg2 hR_eq hP_eq,
     jk X₂ X₁ ji jh hg2 hg1 hR_eq.symm hP_eq.symm⟩
  · have hg2:¬ good X₂:= fun h=>hg1 (jj.mpr h);have jz:¬ good (X₁∪Y):= fun ⟨b,hb⟩=>hg1 ⟨b,fun e he=>hb e (mem_union_left _ he)⟩;have jA:¬ good (X₂∪Y):= fun ⟨b,hb⟩=>hg2 ⟨b,fun e he=>hb e (mem_union_left _ he)⟩;exact ⟨fun h=>ab h jz,fun h=>ab h jA⟩
 let Img:=A.powerset.image summary;have jB:(A.powerset.image (fun X=>Aᶜ.powerset.filter (fun Y=>good (X∪Y)))).card≤ Img.card:= by
  let F:Finset (Fin k)→ Finset (Finset (Fin k)):= fun X=>Aᶜ.powerset.filter (fun Y=>good (X∪Y));let lift:Option ((Fin w→ Fin w→ Prop) × (Fin w→ Bool))→ Finset (Finset (Fin k)):= fun o =>
   if ho:∃ X∈A.powerset,summary X=o then F (Classical.choose ho) else ∅
  have jC:A.powerset.image F⊆Img.image lift:= by
   intro S hS;obtain ⟨X,hX,rfl⟩:=mi1 hS
   refine mi2 ⟨summary X,mi2 ⟨X,hX,rfl⟩,?_⟩
   have hex:∃ X'∈A.powerset,summary X'=summary X:=⟨X,hX,rfl⟩;dsimp only [lift];simp only [hex,↓reduceDIte];have hsp:=Classical.choose_spec hex;exact jg (Classical.choose hex) hsp.1 X hX hsp.2
  exact (card_le_card jC).trans card_image_le
 let Target:Finset (Option ((Fin w→ Fin w→ Prop) × (Fin w→ Bool))) :=
  insert none ((NCSet ×ˢ (univ:Finset (Fin w→ Bool))).image some)
 have jD:Img⊆Target:= by
  intro o ho;obtain ⟨X,hX,rfl⟩:=mi1 ho;dsimp only [summary]
  split_ifs with hg
  · refine miom (mi2 ⟨(pinRel X,_),mem_product.mpr ⟨?_,mv _⟩,rfl⟩)
    exact mf2 ⟨mv _,jb X,hnc X (mem_powerset.mp hX)⟩
  · exact mem_insert_self _ _
 have jE:Target.card≤ 1+8 ^ w:= by
  calc Target.card
        ≤ 1+((NCSet ×ˢ (univ:Finset (Fin w→ Bool))).image some).card:= by
          dsimp only [Target]
          have:=card_insert_le none ((NCSet ×ˢ (univ:Finset (Fin w→ Bool))).image some);omega
   _≤ 1+(NCSet ×ˢ (univ:Finset (Fin w→ Bool))).card:=Nat.add_le_add_left card_image_le 1
   _=1+NCSet.card*2 ^ w:= by rw [card_product,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
   _≤ 1+4 ^ w*2 ^ w:=Nat.add_le_add_left (Nat.mul_le_mul_right _ (qt w)) 1
   _=1+8 ^ w:= by rw [← mul_pow];norm_num
 exact le_trans jB (le_trans (card_le_card jD) jE)
end NonCrossing
section CombMapCore
variable {α:Type*} [DecidableEq α]
def qaK (D:Finset α) (f:α→ α):Prop :=
 (∀ d∈D,f d∈D)∧Set.InjOn f D
omit [DecidableEq α] in
lemma qad (D:Finset α) (f:α→ α) (hf:qaK D f) (n:ℕ) {x:α} (hx:x∈D) :
 f^[n] x∈D:= by
 induction n generalizing x with
 | zero=>exact hx
 | succ k ih=>rw [its];exact ih (hf.1 x hx)
lemma qZ (D:Finset α) (f:α→ α) (hf:qaK D f) {x:α} (hx:x∈D) :
 ∃ k:ℕ,0 < k∧f^[k] x=x:= by
 have ja:¬ Injective (fun n:Fin (D.card+1)=>f^[n.val] x):= by
  intro hinj;have jb:(univ.image (fun n:Fin (D.card+1)=>f^[n.val] x))⊆D :=
   Finset.image_subset_iff.mpr (fun n _=>qad D f hf n.val hx)
  have hc:=card_le_card jb;rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at hc;omega
 have hex:∃ a b:Fin (D.card+1),a.val < b.val∧f^[a.val] x=f^[b.val] x:= by
  by_contra h
  apply ja
  intro a b hab
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · exact ab ⟨a,b,hlt,hab⟩ h
  · exact Fin.ext heq
  · exact ab ⟨b,a,hgt,hab.symm⟩ h
 obtain ⟨a,b,hlt,hab⟩:=hex;have jc:∀ m:ℕ,∀ u∈D,∀ v∈D,f^[m] u=f^[m] v→ u=v:= by
  intro m
  induction m with
  | zero=>intro u _ v _ h;exact h
  | succ k ih =>
   intro u hu v hv h;rw [its,its] at h;exact hf.2 hu hv (ih _ (hf.1 u hu) _ (hf.1 v hv) h)
 have jd:f^[b.val] x=f^[a.val] (f^[b.val - a.val] x):= by
  rw [← ita,Nat.add_sub_cancel' (le_of_lt hlt)]
 rw [jd] at hab;exact ⟨b.val - a.val,by omega,(jc a.val x hx (f^[b.val - a.val] x) (qad D f hf _ hx) hab).symm⟩
def qaD (f:α→ α) (x y:α):Prop :=
 ∃ n:ℕ,f^[n] x=y
lemma qaj (D:Finset α) (f:α→ α) (hf:qaK D f) :
 (∀ x∈D,qaD f x x) ∧
 (∀ x∈D,∀ y∈D,qaD f x y→ qaD f y x) ∧
 (∀ x∈D,∀ y∈D,∀ z∈D,qaD f x y→ qaD f y z→ qaD f x z):= by
 refine ⟨fun x _=>⟨0,rfl⟩,?_,?_⟩
 · intro x hx y _ ⟨n,hxy⟩;obtain ⟨k,hk,hper⟩:=qZ D f hf hx;have ja:∀ m:ℕ,f^[m*k] x=x:= by
    intro m
    induction m with
    | zero=>simp
    | succ m ih=>rw [Nat.succ_mul,ita,hper,ih]
   let m:=n+1;have hle:n≤ m*k:= by
    calc n≤ m:=Nat.le_succ n
     _=m*1:=(Nat.mul_one m).symm
     _≤ m*k:=Nat.mul_le_mul_left m hk
   refine ⟨m*k - n,?_⟩
   rw [← hxy,← ita,Nat.sub_add_cancel hle,ja m]
 · intro x _ y _ z _ ⟨n1,h1⟩ ⟨n2,h2⟩;exact ⟨n2+n1,by rw [ita,h1,h2]⟩
open Classical in
noncomputable def qau (D:Finset α) (f:α→ α) (x:α):Finset α :=
 D.filter (fun y=>qaD f x y)
open Classical in
noncomputable def qaw (D:Finset α) (f:α→ α):ℕ :=
 (D.image (qau D f)).card
open Classical in
lemma qE (D:Finset α) (f:α→ α) (hf:qaK D f) {x y:α} (hx:x∈D) (hy:y∈D) :
 qau D f x=qau D f y↔qaD f x y:= by
 have he:=qaj D f hf;constructor
 · intro h;have ja:y∈qau D f x:= by rw [h];exact mf2 ⟨hy,he.1 y hy⟩
   exact (mf1 ja).2
 · intro hxy;ext z;simp only [qau,mem_filter];exact ⟨fun ⟨hz,hxz⟩=>⟨hz,he.2.2 y hy x hx z hz (he.2.1 x hx y hy hxy) hxz⟩,
    fun ⟨hz,hyz⟩=>⟨hz,he.2.2 x hx y hy z hz hxy hyz⟩⟩
def qaB (f:α→ α) (x:α):α→ α :=
 fun y=>if f y=x then f x else f y
lemma qae (D:Finset α) (f:α→ α) (hf:qaK D f) {x:α} (hx:x∈D) (hfx:f x≠x) :
 qaK (D.erase x) (qaB f x):= by
 constructor
 · intro y hy;obtain ⟨hyx,hyD⟩:=me1 hy;dsimp only [qaB]
   split_ifs with h
   · exact me2 ⟨hfx,hf.1 x hx⟩
   · exact me2 ⟨h,hf.1 y hyD⟩
 · intro y₁ hy₁ y₂ hy₂ heq;obtain ⟨hy₁x,hy₁D⟩:=me1 (Finset.mem_coe.mp hy₁);obtain ⟨hy₂x,hy₂D⟩:=me1 (Finset.mem_coe.mp hy₂);dsimp only [qaB] at heq
   split_ifs at heq with h1 h2 h2
   · exact hf.2 hy₁D hy₂D (h1.trans h2.symm)
   · exact ab (hf.2 hx hy₂D heq) hy₂x.symm
   · exact ab (hf.2 hy₁D hx heq) hy₁x
   · exact hf.2 hy₁D hy₂D heq
lemma qz (D:Finset α) (f:α→ α) (hf:qaK D f) {x:α} (hx:x∈D) (hfx:f x≠x) :
 ∀ u∈D.erase x,∀ v∈D.erase x,qaD (qaB f x) u v↔qaD f u v:= by
 have hsb:=qae D f hf hx hfx;intro u hu v hv;constructor
 · rintro ⟨n,rfl⟩
   induction n generalizing u with
   | zero=>exact ⟨0,rfl⟩
   | succ k ih =>
    rw [its];have hu':qaB f x u∈D.erase x:=hsb.1 u hu;have h1:qaD f u (qaB f x u):= by
     dsimp only [qaB]
     split_ifs with h
     · exact ⟨2,by simp [its,h]⟩
     · exact ⟨1,rfl⟩
    exact (qaj D f hf).2.2 u (esub _ _ hu) _ (esub _ _ hu')
     _ (esub _ _ (qad _ _ hsb k hu')) h1 (ih _ hu' (qad _ _ hsb k hu'))
 · rintro ⟨n,hEq⟩
   induction n using Nat.strong_induction_on generalizing u with
   | ind n ih =>
    cases n with
    | zero=>exact ⟨0,hEq⟩
    | succ k =>
     rw [its] at hEq
     by_cases hfu:f u=x
     · have ja:0 < k:= by
        by_contra hk0
        have hk0':k=0:= by omega
        subst hk0';simp [hfu] at hEq;exact (me1 hv).1 hEq.symm
       obtain ⟨k',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0)
       rw [its,hfu] at hEq;have jc:f x∈D.erase x:=me2 ⟨hfx,hf.1 x hx⟩;have jd:qaB f x u=f x:= by dsimp only [qaB];simp only [hfu,↓reduceIte]
       obtain ⟨m,hm⟩:=ih k' (by omega) (f x) jc hEq
       exact ⟨m+1,by rw [its,jd,hm]⟩
     · have je:f u∈D.erase x:=me2 ⟨hfu,hf.1 u (esub _ _ hu)⟩;have jd:qaB f x u=f u:= by dsimp only [qaB];simp only [hfu,↓reduceIte]
       obtain ⟨m,hm⟩:=ih k (by omega) (f u) je hEq
       exact ⟨m+1,by rw [its,jd,hm]⟩
open Classical in
lemma qN (D:Finset α) (f:α→ α) (hf:qaK D f) {x:α} (hx:x∈D) (hfx:f x≠x) :
 qaw (D.erase x) (qaB f x)=qaw D f:= by
 have hsb:=qae D f hf hx hfx;have ja:=qz D f hf hx hfx
 refine Finset.card_bij (fun C _=>D.filter (fun y=>∃ u∈C,qaD f u y)) ?_ ?_ ?_
 · intro C hC;obtain ⟨u,hu,rfl⟩:=mi1 hC;have huD:u∈D:=esub _ _ hu
   refine mi2 ⟨u,huD,?_⟩
   ext y;simp only [qau,mem_filter];constructor
   · intro ⟨hyD,huy⟩;exact ⟨hyD,u,⟨hu,0,rfl⟩,huy⟩
   · rintro ⟨hyD,w,⟨hwE,huw⟩,hwy⟩;have huw':qaD f u w:=(ja u hu w hwE).mp huw;exact ⟨hyD,(qaj D f hf).2.2 u huD w (esub _ _ hwE) y hyD huw' hwy⟩
 · intro C₁ h1 C₂ h2 heq;obtain ⟨u₁,hu₁,rfl⟩:=mi1 h1;obtain ⟨u₂,hu₂,rfl⟩:=mi1 h2;have jc:u₁∈D:=esub _ _ hu₁;have jd:u₂∈D:=esub _ _ hu₂;have je:u₁∈D.filter (fun y=>∃ u∈qau (D.erase x) (qaB f x) u₁,qaD f u y) :=
    mf2 ⟨jc,u₁,mf2 ⟨hu₁,0,rfl⟩,0,rfl⟩
   rw [heq] at je;obtain ⟨_,w,hw,hwu₁⟩:=mf1 je;obtain ⟨hwE,hu₂w⟩:=mf1 hw;have jf:qaD f u₂ u₁ :=
    (qaj D f hf).2.2 u₂ jd w (esub _ _ hwE) u₁ jc ((ja u₂ hu₂ w hwE).mp hu₂w) hwu₁
   exact (qE (D.erase x) (qaB f x) hsb hu₁ hu₂).mpr
    ((ja u₁ hu₁ u₂ hu₂).mpr ((qaj D f hf).2.1 u₂ jd u₁ jc jf))
 · intro C hC;obtain ⟨u,hu,rfl⟩:=mi1 hC;have hex_u':∃ u'∈D.erase x,qaD f u u':= by
    by_cases hux:u=x
    · subst u;exact ⟨f x,me2 ⟨hfx,hf.1 x hx⟩,1,rfl⟩
    · exact ⟨u,me2 ⟨hux,hu⟩,0,rfl⟩
   obtain ⟨u',hu'E,huu'⟩:=hex_u';have jh:u'∈D:=esub _ _ hu'E
   refine ⟨qau (D.erase x) (qaB f x) u',mi2 ⟨u',hu'E,rfl⟩,?_⟩
   ext y;simp only [qau,mem_filter];constructor
   · rintro ⟨hyD,w,⟨hwE,hu'w⟩,hwy⟩;have hu'w':=(ja u' hu'E w hwE).mp hu'w;exact ⟨hyD,(qaj D f hf).2.2 u hu u' jh y hyD huu'
      ((qaj D f hf).2.2 u' jh w (esub _ _ hwE) y hyD hu'w' hwy)⟩
   · intro ⟨hyD,huy⟩;exact ⟨hyD,u',⟨hu'E,0,rfl⟩,
      (qaj D f hf).2.2 u' jh u hu y hyD ((qaj D f hf).2.1 u hu u' jh huu') huy⟩
def qaF (a b x:α):α :=
 if x=a then b else if x=b then a else x
lemma qaq (a b x:α):qaF a b (qaF a b x)=x:= by
 dsimp only [qaF]
 by_cases h1:x=a
 · subst x;by_cases h2:a=b <;> simp [h2]
 · by_cases h2:x=b
   · subst x;simp [h1]
   · simp [h1,h2]
def qay (f:α→ α) (a b:α):α→ α :=
 fun x=>f (qaF a b x)
lemma qak (f:α→ α) (a b:α):qay (qay f a b) a b=f:= by
 funext x;dsimp only [qay];rw [qaq]
lemma qX (D:Finset α) (f:α→ α) (hf:qaK D f) {a b:α} (ha:a∈D) (hb:b∈D) :
 qaK D (qay f a b):= by
 constructor
 · intro x hx
   apply hf.1
   dsimp only [qaF];split_ifs <;> assumption
 · intro x₁ hx₁ x₂ hx₂ heq;have hs1:qaF a b x₁∈D:= by dsimp only [qaF];split_ifs <;> first | exact ha | exact hb | exact hx₁
   have hs2:qaF a b x₂∈D:= by dsimp only [qaF];split_ifs <;> first | exact ha | exact hb | exact hx₂
   have hsw:=hf.2 hs1 hs2 heq
   have:=cA (qaF a b) hsw
   rwa [qaq,qaq] at this
lemma qI (D:Finset α) (f:α→ α) (hf:qaK D f) {x:α} (hx:x∈D) :
 ∃ k:ℕ,0 < k∧f^[k] x=x∧∀ t:ℕ,0 < t→ t < k→ f^[t] x≠x:= by
 classical
 have hex:=qZ D f hf hx;let k:=Nat.find hex;have hk:=Nat.find_spec hex
 refine ⟨k,hk.1,hk.2,fun t ht htk hEq=>?_⟩
 exact Nat.find_min hex htk ⟨ht,hEq⟩
lemma qK (D:Finset α) (f:α→ α) (_hf:qaK D f) {x y:α}
 (_hx:x∈D) (hxy:qaD f x y) (hne:x≠y) :
 ∃ k:ℕ,0 < k∧f^[k] x=y∧(∀ t:ℕ,0 < t→ t < k→ f^[t] x≠y) ∧
  (∀ t:ℕ,0 < t→ t < k→ f^[t] x≠x):= by
 classical
 have hex:∃ n:ℕ,0 < n∧f^[n] x=y:= by
  obtain ⟨n,hn⟩:=hxy
  cases n with
  | zero=>exact ab hn hne
  | succ m=>exact ⟨m+1,Nat.succ_pos m,hn⟩
 let k:=Nat.find hex;have hk:=Nat.find_spec hex
 refine ⟨k,hk.1,hk.2,fun t ht htk hEq=>Nat.find_min hex htk ⟨ht,hEq⟩,fun t ht htk hEq=>?_⟩
 have hlt:k - t < k:= by omega
 have ja:0 < k - t:= by omega
 have jb:f^[k - t] x=y:= by
  have jc:(k - t)+t=k:=Nat.sub_add_cancel (le_of_lt htk)
  calc f^[k - t] x=f^[k - t] (f^[t] x):= by rw [hEq]
   _=f^[(k - t)+t] x:=(ita f (k - t) t x).symm
   _=f^[k] x:= by rw [jc]
   _=y:=hk.2
 exact Nat.find_min hex hlt ⟨ja,jb⟩
open Classical in
lemma qw (D:Finset α) (f:α→ α) (hf:qaK D f)
 {a b:α} (ha:a∈D) (hb:b∈D) (hdiff:¬ qaD f a b) :
 qaw D (qay f a b)+1=qaw D f:= by
 let g:=qay f a b;have hg:qaK D g:=qX D f hf ha hb;have ja:=qaj D f hf;have jb:=qaj D g hg;obtain ⟨ka,hka_pos,hka_eq,hka_min⟩:=qI D f hf ha;obtain ⟨kb,hkb_pos,hkb_eq,hkb_min⟩:=qI D f hf hb;have jc:∀ t:ℕ,1≤ t→ t≤ kb→ g^[t] a=f^[t] b:= by
  intro t ht1 ht2
  induction t with
  | zero=>omega
  | succ m ih =>
   cases m with
   | zero =>
    change g a=f b;simp only [g,qay,qaF,↓reduceIte]
   | succ m' =>
    rw [its' g (m'+1),its' f (m'+1)];rw [ih (by omega) (by omega)]
    have jd:f^[m'+1] b≠b:=hkb_min (m'+1) (by omega) (by omega)
    have je:f^[m'+1] b≠a:= fun h=>hdiff (ja.2.1 b hb a ha ⟨m'+1,h⟩);dsimp only [g,qay,qaF];simp only [je,jd,↓reduceIte]
 have jf:∀ t:ℕ,1≤ t→ t≤ ka→ g^[t] b=f^[t] a:= by
  intro t ht1 ht2
  induction t with
  | zero=>omega
  | succ m ih =>
   cases m with
   | zero =>
    have hba:b≠a:= fun h=>hdiff (h ▸ ja.1 a ha);change g b=f a;simp only [g,qay,qaF,hba,↓reduceIte]
   | succ m' =>
    rw [its' g (m'+1),its' f (m'+1)];rw [ih (by omega) (by omega)]
    have je:f^[m'+1] a≠a:=hka_min (m'+1) (by omega) (by omega)
    have jd:f^[m'+1] a≠b:= fun h=>hdiff ⟨m'+1,h⟩;dsimp only [g,qay,qaF];simp only [je,jd,↓reduceIte]
 have jg:qaD g a b:=⟨kb,(jc kb hkb_pos (le_refl kb)).trans hkb_eq⟩;have jh:qaD g b a:=⟨ka,(jf ka hka_pos (le_refl ka)).trans hka_eq⟩;have ji:∀ x∈D,qaD f a x→ qaD g a x:= by
  intro x hx ⟨n,hnx⟩;have jj:f^[n%ka] a=x:= by
   have jk:f^[ka*(n / ka)+n%ka] a=x:= by rw [Nat.div_add_mod];exact hnx
   rw [ita] at jk;have jl:∀ m:ℕ,f^[ka*m] a=a:= by
    intro m;induction m with
    | zero=>simp
    | succ m ih=>rw [Nat.mul_succ,ita,hka_eq,ih]
   have jm:f^[ka*(n / ka)] (f^[n%ka] a)=f^[n%ka] (f^[ka*(n / ka)] a):= by
    rw [← ita,← ita,Nat.add_comm]
   rw [jm,jl] at jk;exact jk
  by_cases h0:n%ka=0
  · rw [h0] at jj;simp at jj;exact jj ▸ jb.1 a ha
  · have h1:1≤ n%ka:= by omega
    have h2:n%ka≤ ka:=le_of_lt (Nat.mod_lt n hka_pos);have hbx:qaD g b x:=⟨n%ka,(jf (n%ka) h1 h2).trans jj⟩;exact jb.2.2 a ha b hb x hx jg hbx
 have jn:∀ x∈D,qaD f b x→ qaD g a x:= by
  intro x hx ⟨n,hnx⟩;have jj:f^[n%kb] b=x:= by
   have jk:f^[kb*(n / kb)+n%kb] b=x:= by rw [Nat.div_add_mod];exact hnx
   rw [ita] at jk;have jl:∀ m:ℕ,f^[kb*m] b=b:= by
    intro m;induction m with
    | zero=>simp
    | succ m ih=>rw [Nat.mul_succ,ita,hkb_eq,ih]
   have jm:f^[kb*(n / kb)] (f^[n%kb] b)=f^[n%kb] (f^[kb*(n / kb)] b):= by
    rw [← ita,← ita,Nat.add_comm]
   rw [jm,jl] at jk;exact jk
  by_cases h0:n%kb=0
  · rw [h0] at jj;simp at jj;exact jj ▸ jg
  · have h1:1≤ n%kb:= by omega
    have h2:n%kb≤ kb:=le_of_lt (Nat.mod_lt n hkb_pos);exact ⟨n%kb,(jc (n%kb) h1 h2).trans jj⟩
 have jo:∀ x∈D,¬ qaD f a x→ ¬ qaD f b x →
  g x=f x∧¬ qaD f a (f x)∧¬ qaD f b (f x):= by
  intro x hx hna hnb;have hxa:x≠a:= fun h=>hna (h ▸ ja.1 a ha);have hxb:x≠b:= fun h=>hnb (h ▸ ja.1 b hb)
  refine ⟨by dsimp only [g,qay,qaF];simp only [hxa,hxb,↓reduceIte],?_,?_⟩
  · intro h;exact hna (ja.2.2 a ha (f x) (hf.1 x hx) x hx h (ja.2.1 x hx (f x) (hf.1 x hx) ⟨1,rfl⟩))
  · intro h;exact hnb (ja.2.2 b hb (f x) (hf.1 x hx) x hx h (ja.2.1 x hx (f x) (hf.1 x hx) ⟨1,rfl⟩))
 have jp:∀ x∈D,¬ qaD f a x→ ¬ qaD f b x→ ∀ n:ℕ,g^[n] x=f^[n] x:= by
  intro x hx hna hnb n
  induction n generalizing x with
  | zero=>rfl
  | succ k ih =>
   rw [its,its];have hs:=jo x hx hna hnb;rw [hs.1];exact ih (f x) (hf.1 x hx) hs.2.1 hs.2.2
 have jq:qau D f a≠qau D f b:= by
  intro h;exact hdiff ((qE D f hf ha hb).mp h)
 have jr:qau D f b∈D.image (qau D f):=mi2 ⟨b,hb,rfl⟩;have js:(D.image (qau D g)).card=((D.image (qau D f)).erase (qau D f b)).card:= by
  refine Finset.card_bij (fun C _ =>
   if qau D g a=C then qau D f a else C) ?_ ?_ ?_
  · intro C hC;obtain ⟨x,hx,rfl⟩:=mi1 hC
    by_cases hxa:qau D g a=qau D g x
    · simp only [hxa,↓reduceIte];exact me2 ⟨jq,mi2 ⟨a,ha,rfl⟩⟩
    · simp only [hxa,↓reduceIte];have hna:¬ qaD f a x:= fun h=>hxa ((qE D g hg ha hx).mpr (ji x hx h));have hnb:¬ qaD f b x:= fun h=>hxa ((qE D g hg ha hx).mpr (jn x hx h));have jt:qau D g x=qau D f x:= by
       ext y;simp only [qau,mem_filter]
       refine and_congr_right fun _=>?_
       constructor
       · rintro ⟨n,rfl⟩;exact ⟨n,(jp x hx hna hnb n).symm⟩
       · rintro ⟨n,rfl⟩;exact ⟨n,jp x hx hna hnb n⟩
      rw [jt]
      refine me2 ⟨fun heq=>hnb ((qE D f hf hb hx).mp heq.symm),
       mi2 ⟨x,hx,rfl⟩⟩
  · intro C₁ h1 C₂ h2 heq;obtain ⟨x₁,hx₁,rfl⟩:=mi1 h1;obtain ⟨x₂,hx₂,rfl⟩:=mi1 h2
    by_cases h1a:qau D g a=qau D g x₁ <;>
    by_cases h2a:qau D g a=qau D g x₂
    · exact h1a.symm.trans h2a
    · have he1:(if qau D g a=qau D g x₁ then qau D f a else qau D g x₁)=qau D f a:= by simp [h1a]
      have he2:(if qau D g a=qau D g x₂ then qau D f a else qau D g x₂)=qau D g x₂:= by simp [h2a]
      rw [he1,he2] at heq;have ju:¬ qaD f a x₂:= fun h=>h2a ((qE D g hg ha hx₂).mpr (ji x₂ hx₂ h));have jv:x₂∈qau D f a:= by rw [heq];exact mf2 ⟨hx₂,jb.1 x₂ hx₂⟩
      exact ab (mf1 jv).2 ju
    · have he1:(if qau D g a=qau D g x₁ then qau D f a else qau D g x₁)=qau D g x₁:= by simp [h1a]
      have he2:(if qau D g a=qau D g x₂ then qau D f a else qau D g x₂)=qau D f a:= by simp [h2a]
      rw [he1,he2] at heq;have jw:¬ qaD f a x₁:= fun h=>h1a ((qE D g hg ha hx₁).mpr (ji x₁ hx₁ h));have jx:x₁∈qau D f a:= by rw [← heq];exact mf2 ⟨hx₁,jb.1 x₁ hx₁⟩
      exact ab (mf1 jx).2 jw
    · simp only [h1a,h2a,↓reduceIte] at heq;exact heq
  · intro C hC;obtain ⟨hCne,hCim⟩:=me1 hC;obtain ⟨x,hx,rfl⟩:=mi1 hCim
    by_cases hxa:qaD f a x
    · refine ⟨qau D g a,mi2 ⟨a,ha,rfl⟩,?_⟩
      simp only [↓reduceIte];exact (qE D f hf ha hx).mpr hxa
    · have hxb:¬ qaD f b x:= fun h=>hCne ((qE D f hf hx hb).mpr (ja.2.1 b hb x hx h));have jy:qau D g x=qau D f x:= by
       ext y;simp only [qau,mem_filter]
       refine and_congr_right fun _=>?_
       constructor
       · rintro ⟨n,rfl⟩;exact ⟨n,(jp x hx hxa hxb n).symm⟩
       · rintro ⟨n,rfl⟩;exact ⟨n,jp x hx hxa hxb n⟩
      have jz:qau D g a≠qau D g x:= by
       intro h;have jA:a∈qau D f x:= by rw [← jy,← h];exact mf2 ⟨ha,jb.1 a ha⟩
       exact hxa (ja.2.1 x hx a ha (mf1 jA).2)
      refine ⟨qau D g x,mi2 ⟨x,hx,rfl⟩,?_⟩
      simp only [jz,↓reduceIte];exact jy
 dsimp only [qaw];rw [js,card_erase_of_mem jr];have jB:0 < (D.image (qau D f)).card:=card_pos.mpr ⟨_,jr⟩;omega
open Classical in
lemma qu (D:Finset α) (f:α→ α) (hf:qaK D f)
 {a b:α} (ha:a∈D) (hb:b∈D) (hne:a≠b) (hsame:qaD f a b) :
 qaw D f+1=qaw D (qay f a b):= by
 let g:=qay f a b;have hg:qaK D g:=qX D f hf ha hb;have ja:=qaj D f hf;have hba:qaD f b a:=ja.2.1 a ha b hb hsame;obtain ⟨r,hr_pos,hr_eq,hr_min_a,hr_min_b⟩:=qK D f hf hb hba hne.symm;have jb:∀ t:ℕ,1≤ t→ t≤ r→ g^[t] a=f^[t] b:= by
  intro t ht1 ht2
  induction t with
  | zero=>omega
  | succ m ih =>
   cases m with
   | zero =>
    change g a=f b;simp only [g,qay,qaF,↓reduceIte]
   | succ m' =>
    rw [its' g (m'+1),its' f (m'+1)];rw [ih (by omega) (by omega)]
    have jc:f^[m'+1] b≠a:=hr_min_a (m'+1) (by omega) (by omega)
    have jd:f^[m'+1] b≠b:=hr_min_b (m'+1) (by omega) (by omega)
    dsimp only [g,qay,qaF];simp only [jc,jd,↓reduceIte]
 have hgr:g^[r] a=a:=(jb r hr_pos (le_refl r)).trans hr_eq;have je:¬ qaD g a b:= by
  rintro ⟨n,hnb⟩;have jf:∀ m:ℕ,g^[r*m] a=a:= by
   intro m;induction m with
   | zero=>simp
   | succ m ih=>rw [Nat.mul_succ,ita,hgr,ih]
  have jg:g^[n%r] a=b:= by
   have jh:g^[r*(n / r)+n%r] a=b:= by rw [Nat.div_add_mod];exact hnb
   rw [ita] at jh;have ji:g^[r*(n / r)] (g^[n%r] a)=g^[n%r] (g^[r*(n / r)] a):= by
    rw [← ita,← ita,Nat.add_comm]
   rw [ji,jf] at jh;exact jh
  by_cases h0:n%r=0
  · rw [h0] at jg;simp at jg;exact hne jg
  · have h1:1≤ n%r:= by omega
    have h2:n%r < r:=Nat.mod_lt n hr_pos;rw [jb (n%r) h1 (le_of_lt h2)] at jg;exact hr_min_b (n%r) h1 h2 jg
 have jj:=qw D g hg ha hb je;rw [show qay g a b=f from qak f a b] at jj;exact jj
structure CMap (α:Type*) [DecidableEq α] where
 D:Finset α
 rev:α→ α
 rot:α→ α
 rev_mem:∀ d∈D,rev d∈D
 rot_mem:∀ d∈D,rot d∈D
 rev_inv:∀ d∈D,rev (rev d)=d
 rev_nfp:∀ d∈D,rev d≠d
 rot_inj:Set.InjOn rot D
def CMap.face (M:CMap α):α→ α:= fun d=>M.rot (M.rev d)
lemma CMap.qby (M:CMap α):qaK M.D M.rev :=
 ⟨M.rev_mem,fun d₁ h1 d₂ h2 h=> by
  have:=cA M.rev h
  rwa [M.rev_inv d₁ h1,M.rev_inv d₂ h2] at this⟩
lemma CMap.qbz (M:CMap α):qaK M.D M.rot:=⟨M.rot_mem,M.rot_inj⟩
lemma CMap.qbv (M:CMap α):qaK M.D M.face :=
 ⟨fun d hd=>M.rot_mem _ (M.rev_mem d hd),
  fun d₁ h1 d₂ h2 h=>M.qby.2 h1 h2 (M.rot_inj (M.rev_mem d₁ h1) (M.rev_mem d₂ h2) h)⟩
def CMap.dual (M:CMap α):CMap α where
 D:=M.D
 rev:=M.rev
 rot:=M.face
 rev_mem:=M.rev_mem
 rot_mem:=M.qbv.1
 rev_inv:=M.rev_inv
 rev_nfp:=M.rev_nfp
 rot_inj:=M.qbv.2
lemma CMap.qbr (M:CMap α) {d:α} (hd:d∈M.D) :
 M.dual.face d=M.rot d:= by
 dsimp only [CMap.dual,CMap.face];rw [M.rev_inv d hd]
open Classical in
noncomputable def CMap.numV (M:CMap α):ℕ:=qaw M.D M.rot
open Classical in
noncomputable def CMap.numF (M:CMap α):ℕ:=qaw M.D M.face
def CMap.numE (M:CMap α):ℕ:=M.D.card / 2
lemma CMap.card_even (M:CMap α):2*M.numE=M.D.card:= by
 dsimp only [CMap.numE];have hev:Even M.D.card:= by
  induction hn:M.D.card using Nat.strong_induction_on generalizing M with
  | ind m ih =>
   by_cases h0:M.D=∅
   · rw [← hn,h0,card_empty];exact ⟨0,rfl⟩
   · obtain ⟨d,hd⟩:=Finset.nonempty_iff_ne_empty.mpr h0;let D':=(M.D.erase d).erase (M.rev d);have ja:M.rev d∈M.D.erase d:=me2 ⟨M.rev_nfp d hd,M.rev_mem d hd⟩;have hcard':D'.card+2=m:= by
      dsimp only [D'];rw [card_erase_of_mem ja,card_erase_of_mem hd];have jc:2≤ M.D.card:= by
       have jd:({d,M.rev d}:Finset α)⊆M.D:= by
        intro z hz;simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hd
        · exact M.rev_mem d hd
       calc 2=({d,M.rev d}:Finset α).card:=(card_pair (M.rev_nfp d hd).symm).symm
        _≤ M.D.card:=card_le_card jd
      omega
     let M':CMap α :=
      { D:=D'
        rev:=M.rev
        rot:=id
        rev_mem:= fun x hx=> by
         obtain ⟨hx1,hx2⟩:=me1 hx;obtain ⟨hx3,hxD⟩:=me1 hx2
         refine me2 ⟨fun h=>hx3 (by rw [← M.rev_inv x hxD,h,M.rev_inv d hd]),
          me2 ⟨fun h=>hx1 (by rw [← M.rev_inv x hxD,h]),M.rev_mem x hxD⟩⟩
        rot_mem:= fun _ hx=>hx
        rev_inv:= fun x hx=>M.rev_inv x (esub _ _ (esub _ _ hx))
        rev_nfp:= fun x hx=>M.rev_nfp x (esub _ _ (esub _ _ hx))
        rot_inj:= fun _ _ _ _ h=>h }
     obtain ⟨k,hk⟩:=ih D'.card (by omega) M' rfl
     exact ⟨k+1,by omega⟩
 obtain ⟨k,hk⟩:=hev;omega
open Classical in
lemma CMap.qbA (M:CMap α):M.dual.numV=M.numF:=rfl
open Classical in
lemma CMap.qbx (M:CMap α):M.dual.numF=M.numV:= by
 dsimp only [CMap.numF,CMap.numV,qaw]
 congr 1
 refine image_congr fun x hx=>?_
 ext y;simp only [qau,mem_filter]
 refine and_congr_right fun _=>?_
 have ja:∀ n:ℕ,∀ u∈M.D,M.dual.face^[n] u=M.rot^[n] u:= by
  intro n
  induction n with
  | zero=>intro _ _;rfl
  | succ k ih =>
   intro u hu;rw [its,its,M.qbr hu];exact ih (M.rot u) (M.rot_mem u hu)
 exact ⟨fun ⟨n,h⟩=>⟨n,(ja n x hx).symm.trans h⟩,fun ⟨n,h⟩=>⟨n,(ja n x hx).trans h⟩⟩
def CMap.qbG (M:CMap α):α→ α→ Prop :=
 ReflTransGen (fun a b=>M.rot a=b∨M.rev a=b)
def CMap.qbK (M:CMap α):Prop :=
 M.D.Nonempty∧∀ a∈M.D,∀ b∈M.D,M.qbG a b
open Classical in
def CMap.qbJ (M:CMap α):Prop :=
 M.qbK∧M.numV+M.numF=M.numE+2
def CMap.qbw (M:CMap α) (d₀:α) (hd₀:d₀∈M.D)
 (h1:M.rot d₀≠d₀) (h2:qaB M.rot d₀ (M.rev d₀)≠M.rev d₀):CMap α :=
 let r₀:=M.rev d₀;let D1:=M.D.erase d₀;let D':=D1.erase r₀;let rot1:=qaB M.rot d₀;let rot2:=qaB rot1 r₀;have hb1:qaK D1 rot1:=qae M.D M.rot M.qbz hd₀ h1;have hr₀_mem:r₀∈D1:=me2 ⟨M.rev_nfp d₀ hd₀,M.rev_mem d₀ hd₀⟩;have hb2:qaK D' rot2:=qae D1 rot1 hb1 hr₀_mem h2
 { D:=D'
   rev:=M.rev
   rot:=rot2
   rev_mem:= fun x hx=> by
    obtain ⟨hx1,hx2⟩:=me1 hx;obtain ⟨hx3,hxD⟩:=me1 hx2;exact me2 ⟨fun h=>hx3 (by rw [← M.rev_inv x hxD,h,M.rev_inv d₀ hd₀]),
     me2 ⟨fun h=>hx1 (by rw [← M.rev_inv x hxD,h]),M.rev_mem x hxD⟩⟩
   rot_mem:=hb2.1
   rev_inv:= fun x hx=>M.rev_inv x (esub _ _ (esub _ _ hx))
   rev_nfp:= fun x hx=>M.rev_nfp x (esub _ _ (esub _ _ hx))
   rot_inj:=hb2.2 }
open Classical in
lemma CMap.qbj (M:CMap α) (d₀:α) (hd₀:d₀∈M.D)
 (h1:M.rot d₀≠d₀) (h2:qaB M.rot d₀ (M.rev d₀)≠M.rev d₀) :
 (M.qbw d₀ hd₀ h1 h2).numV=M.numV:= by
 dsimp only [CMap.qbw,CMap.numV];have hb1:qaK (M.D.erase d₀) (qaB M.rot d₀):=qae M.D M.rot M.qbz hd₀ h1;have ja:M.rev d₀∈M.D.erase d₀:=me2 ⟨M.rev_nfp d₀ hd₀,M.rev_mem d₀ hd₀⟩;rw [qN (M.D.erase d₀) (qaB M.rot d₀) hb1 ja h2,
  qN M.D M.rot M.qbz hd₀ h1]
lemma CMap.qbk (M:CMap α) (d₀:α) (hd₀:d₀∈M.D)
 (h1:M.rot d₀≠d₀) (h2:qaB M.rot d₀ (M.rev d₀)≠M.rev d₀) :
 (M.qbw d₀ hd₀ h1 h2).numE+1=M.numE:= by
 have h1c:=M.card_even;have h2c:=(M.qbw d₀ hd₀ h1 h2).card_even;have hrm:M.rev d₀∈M.D.erase d₀:=me2 ⟨M.rev_nfp d₀ hd₀,M.rev_mem d₀ hd₀⟩;have ja:(M.qbw d₀ hd₀ h1 h2).D.card+2=M.D.card:= by
  dsimp only [CMap.qbw];rw [card_erase_of_mem hrm,card_erase_of_mem hd₀];have jb:2≤ M.D.card:= by
   have jc:({d₀,M.rev d₀}:Finset α)⊆M.D:= by
    intro z hz;simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hd₀
    · exact M.rev_mem d₀ hd₀
   calc 2=({d₀,M.rev d₀}:Finset α).card:=(card_pair (M.rev_nfp d₀ hd₀).symm).symm
    _≤ M.D.card:=card_le_card jc
  omega
 omega
lemma CMap.qbc (M:CMap α) (d₀:α) (hd₀:d₀∈M.D)
 (h1:M.rot d₀≠d₀) (h2:qaB M.rot d₀ (M.rev d₀)≠M.rev d₀)
 {x:α} (hx:x∈(M.qbw d₀ hd₀ h1 h2).D) :
 (M.qbw d₀ hd₀ h1 h2).face x =
  qaB (qaB (qay M.face d₀ (M.rev d₀)) d₀) (M.rev d₀) x:= by
 have hxD:x∈M.D:=esub _ _ (esub _ _ hx);have ja:M.rev x∈M.D:=M.rev_mem x hxD;have jb:M.rev x≠d₀:= by
  intro h;exact (me1 hx).1 (by rw [← M.rev_inv x hxD,h])
 have jc:M.rev x≠M.rev d₀:= by
  intro h;exact (me1 (me1 hx).2).1 (M.qby.2 hxD hd₀ h)
 have jd:M.rev d₀≠d₀:=M.rev_nfp d₀ hd₀;have je:M.rev (M.rev d₀)=d₀:=M.rev_inv d₀ hd₀;have hgx:qay M.face d₀ (M.rev d₀) x=M.face x:= by
  dsimp only [qay,qaF];have jf:x≠d₀:=(me1 (me1 hx).2).1;have jg:x≠M.rev d₀:=(me1 hx).1;simp only [jf,jg,↓reduceIte]
 have jh:qay M.face d₀ (M.rev d₀) d₀=M.rot d₀:= by
  dsimp only [qay,qaF,CMap.face];simp only [↓reduceIte,je]
 have ji:qay M.face d₀ (M.rev d₀) (M.rev d₀)=M.rot (M.rev d₀):= by
  dsimp only [qay,qaF,CMap.face];simp only [jd,↓reduceIte]
 dsimp only [CMap.qbw,CMap.face,qaB];simp only [hgx,jh,ji];rfl
open Classical in
lemma CMap.qaT (M:CMap α) (d₀:α) (hd₀:d₀∈M.D)
 (hconn:M.qbK) (he2:2≤ M.numE)
 (hdiff:¬ qaD M.face d₀ (M.rev d₀)) :
 ∃ (h1:M.rot d₀≠d₀) (h2:qaB M.rot d₀ (M.rev d₀)≠M.rev d₀),
  (M.qbw d₀ hd₀ h1 h2).numF+1=M.numF:= by
 have ja:M.rev d₀∈M.D:=M.rev_mem d₀ hd₀;have jb:M.rev d₀≠d₀:=M.rev_nfp d₀ hd₀;have jc:M.rev (M.rev d₀)=d₀:=M.rev_inv d₀ hd₀;have h1:M.rot d₀≠d₀:= by
  intro h;have hfr:M.face (M.rev d₀)=d₀:= by dsimp only [CMap.face];rw [jc,h]
  exact hdiff ((qaj M.D M.face M.qbv).2.1 (M.rev d₀) ja d₀ hd₀ ⟨1,hfr⟩)
 have h2:qaB M.rot d₀ (M.rev d₀)≠M.rev d₀:= by
  intro h;dsimp only [qaB] at h
  split_ifs at h with hrr
  · have jd:∀ x,M.qbG d₀ x→ x=d₀∨x=M.rev d₀:= by
     intro x hx
     induction hx with
     | refl=>exact Or.inl rfl
     | tail _ hstep ih =>
      rcases ih with rfl | rfl
      · rcases hstep with rfl | rfl
        · exact Or.inr h
        · exact Or.inr rfl
      · rcases hstep with rfl | rfl
        · exact Or.inl hrr
        · exact Or.inl jc
    have je:M.D⊆({d₀,M.rev d₀}:Finset α):= fun x hx=> by
     simp only [mem_insert,mem_singleton];exact jd x (hconn.2 d₀ hd₀ x hx)
    have hc:=card_le_card je;have jf:({d₀,M.rev d₀}:Finset α).card≤ 2:=Finset.card_le_two;have hev:=M.card_even;omega
  · exact hdiff ⟨1,h⟩
 refine ⟨h1,h2,?_⟩
 let g:=qay M.face d₀ (M.rev d₀);have hg:qaK M.D g:=qX M.D M.face M.qbv hd₀ ja;have jg:g d₀≠d₀:= by
  dsimp only [g,qay,qaF,CMap.face];simp only [↓reduceIte,jc];exact h1
 have jh:qaB g d₀ (M.rev d₀)≠M.rev d₀:= by
  dsimp only [qaB,g,qay,qaF,CMap.face];simp only [jb,↓reduceIte,jc];exact h2
 have hb1:qaK (M.D.erase d₀) (qaB g d₀):=qae M.D g hg hd₀ jg;have ji:M.rev d₀∈M.D.erase d₀:=me2 ⟨jb,ja⟩;have jj:(M.qbw d₀ hd₀ h1 h2).numF =
  qaw ((M.D.erase d₀).erase (M.rev d₀)) (qaB (qaB g d₀) (M.rev d₀)):= by
  dsimp only [CMap.numF,qaw]
  congr 1
  refine image_congr fun x hx=>?_
  ext y;simp only [qau,mem_filter]
  refine and_congr_right fun _=>?_
  have jk:∀ n:ℕ,∀ u∈(M.qbw d₀ hd₀ h1 h2).D,
   (M.qbw d₀ hd₀ h1 h2).face^[n] u=(qaB (qaB g d₀) (M.rev d₀))^[n] u:= by
   intro n
   induction n with
   | zero=>intro _ _;rfl
   | succ k ih =>
    intro u hu;rw [its,its,M.qbc d₀ hd₀ h1 h2 hu];exact ih _ ((M.qbw d₀ hd₀ h1 h2).qbv.1 u hu |> fun h=> by rwa [M.qbc d₀ hd₀ h1 h2 hu] at h)
  exact ⟨fun ⟨n,h⟩=>⟨n,(jk n x hx).symm.trans h⟩,fun ⟨n,h⟩=>⟨n,(jk n x hx).trans h⟩⟩
 rw [jj,qN (M.D.erase d₀) (qaB g d₀) hb1 ji jh,
  qN M.D g hg hd₀ jg]
 exact qw M.D M.face M.qbv hd₀ ja hdiff
lemma CMap.qbt (M:CMap α) {a b:α} (ha:a∈M.D) (h:M.qbG a b):b∈M.D:= by
 induction h with
 | refl=>exact ha
 | tail _ hstep ih =>
  rcases hstep with rfl | rfl
  · exact M.rot_mem _ ih
  · exact M.rev_mem _ ih
lemma CMap.qaX (M:CMap α) (a:α) (n:ℕ):M.qbG a (M.rot^[n] a):= by
 induction n with
 | zero=>exact ReflTransGen.refl
 | succ k ih =>
  rw [its'];exact rtl ih (Or.inl rfl)
lemma CMap.qaS (M:CMap α) {a b:α} (h:qaD M.rot a b):M.qbG a b:= by
 obtain ⟨n,rfl⟩:=h;exact M.qaX a n
lemma CMap.qbq (M:CMap α) {a b:α} (ha:a∈M.D) (h:M.qbG a b):M.qbG b a:= by
 induction h with
 | refl=>exact ReflTransGen.refl
 | @tail y z hxy hstep ih =>
  have hy:y∈M.D:=M.qbt ha hxy;have hzy:M.qbG z y:= by
   rcases hstep with rfl | rfl
   · obtain ⟨k,hk_pos,hk_eq⟩:=qZ M.D M.rot M.qbz hy;have ja:M.rot^[k - 1] (M.rot y)=y:= by
      rw [← its,show (k - 1).succ=k by omega]
      exact hk_eq
     have jb:=M.qaX (M.rot y) (k - 1);rwa [ja] at jb
   · exact rsg (Or.inr (M.rev_inv y hy))
  exact rtr hzy ih
lemma CMap.qbh (M:CMap α) {a b:α} (ha:a∈M.D) (h:M.qbG a b) :
 M.dual.qbG a b:= by
 induction h with
 | refl=>exact ReflTransGen.refl
 | @tail y z hxy hstep ih =>
  have hy:y∈M.D:=M.qbt ha hxy
  rcases hstep with rfl | rfl
  · have h1:M.dual.qbG y (M.rev y):=rsg (Or.inr rfl);have h2:M.dual.qbG (M.rev y) (M.rot y) :=
     rsg (Or.inl (by dsimp only [CMap.dual,CMap.face];rw [M.rev_inv y hy]))
    exact rtr ih (rtr h1 h2)
  · exact rtl ih (Or.inr rfl)
lemma CMap.qbg (M:CMap α) {a b:α} (h:M.dual.qbG a b) :
 M.qbG a b:= by
 induction h with
 | refl=>exact ReflTransGen.refl
 | @tail y z hxy hstep ih =>
  rcases hstep with rfl | rfl
  · have h1:M.qbG y (M.rev y):=rsg (Or.inr rfl);have h2:M.qbG (M.rev y) (M.rot (M.rev y)):=rsg (Or.inl rfl);exact rtr ih (rtr h1 h2)
  · exact rtl ih (Or.inr rfl)
lemma CMap.qbs (M:CMap α):M.dual.qbK↔M.qbK :=
 ⟨fun ⟨hne,hc⟩=>⟨hne,fun a ha b hb=>M.qbg (hc a ha b hb)⟩,
  fun ⟨hne,hc⟩=>⟨hne,fun a ha b hb=>M.qbh ha (hc a ha b hb)⟩⟩
open Classical in
open Classical in
lemma CMap.qaU (M:CMap α) (d₀:α) (hd₀:d₀∈M.D)
 (h1:M.rot d₀≠d₀) (h2:qaB M.rot d₀ (M.rev d₀)≠M.rev d₀)
 (hsame:qaD M.face d₀ (M.rev d₀)) :
 M.numF+1=(M.qbw d₀ hd₀ h1 h2).numF:= by
 have ja:M.rev d₀∈M.D:=M.rev_mem d₀ hd₀;have jb:M.rev d₀≠d₀:=M.rev_nfp d₀ hd₀;have jc:M.rev (M.rev d₀)=d₀:=M.rev_inv d₀ hd₀;let g:=qay M.face d₀ (M.rev d₀);have hg:qaK M.D g:=qX M.D M.face M.qbv hd₀ ja;have jd:g d₀≠d₀:= by
  dsimp only [g,qay,qaF,CMap.face];simp only [↓reduceIte,jc];exact h1
 have je:qaB g d₀ (M.rev d₀)≠M.rev d₀:= by
  dsimp only [qaB,g,qay,qaF,CMap.face];simp only [jb,↓reduceIte,jc];exact h2
 have hb1:qaK (M.D.erase d₀) (qaB g d₀):=qae M.D g hg hd₀ jd;have jf:M.rev d₀∈M.D.erase d₀:=me2 ⟨jb,ja⟩;have jg:(M.qbw d₀ hd₀ h1 h2).numF =
  qaw ((M.D.erase d₀).erase (M.rev d₀)) (qaB (qaB g d₀) (M.rev d₀)):= by
  dsimp only [CMap.numF,qaw]
  congr 1
  refine image_congr fun x hx=>?_
  ext y;simp only [qau,mem_filter]
  refine and_congr_right fun _=>?_
  have jh:∀ n:ℕ,∀ u∈(M.qbw d₀ hd₀ h1 h2).D,
   (M.qbw d₀ hd₀ h1 h2).face^[n] u=(qaB (qaB g d₀) (M.rev d₀))^[n] u:= by
   intro n
   induction n with
   | zero=>intro _ _;rfl
   | succ k ih =>
    intro u hu;rw [its,its,M.qbc d₀ hd₀ h1 h2 hu];exact ih _ ((M.qbw d₀ hd₀ h1 h2).qbv.1 u hu |> fun h=> by rwa [M.qbc d₀ hd₀ h1 h2 hu] at h)
  exact ⟨fun ⟨n,h⟩=>⟨n,(jh n x hx).symm.trans h⟩,fun ⟨n,h⟩=>⟨n,(jh n x hx).trans h⟩⟩
 rw [jg,qN (M.D.erase d₀) (qaB g d₀) hb1 jf je,
  qN M.D g hg hd₀ jd]
 exact qu M.D M.face M.qbv hd₀ ja jb.symm hsame
lemma CMap.qbf (M:CMap α) (d₀:α) (hd₀:d₀∈M.D)
 (hconn:M.qbK) (he2:2≤ M.numE)
 (hdiff:¬ qaD M.face d₀ (M.rev d₀))
 (h1:M.rot d₀≠d₀) (h2:qaB M.rot d₀ (M.rev d₀)≠M.rev d₀) :
 (M.qbw d₀ hd₀ h1 h2).qbK:= by
 let r₀:=M.rev d₀;let M':=M.qbw d₀ hd₀ h1 h2;have ja:r₀∈M.D:=M.rev_mem d₀ hd₀;have jb:r₀≠d₀:=M.rev_nfp d₀ hd₀;have jc:M.rev r₀=d₀:=M.rev_inv d₀ hd₀;have jd:=qaj M.D M.rot M.qbz;have hne':M'.D.Nonempty:= by
  have hev:=M'.card_even;have he':M'.numE+1=M.numE:=M.qbk d₀ hd₀ h1 h2;exact card_pos.mp (by omega)
 have jf:∀ x∈M'.D,∀ y∈M'.D,qaD M.rot x y→ M'.qbG x y:= by
  intro x hx y hy hxy;have hb1:qaK (M.D.erase d₀) (qaB M.rot d₀):=qae M.D M.rot M.qbz hd₀ h1;have jg:r₀∈M.D.erase d₀:=me2 ⟨jb,ja⟩;have hx1:x∈M.D.erase d₀:=esub _ _ hx;have hy1:y∈M.D.erase d₀:=esub _ _ hy;have jh:qaD (qaB M.rot d₀) x y :=
   (qz M.D M.rot M.qbz hd₀ h1 x hx1 y hy1).mpr hxy
  have ji:qaD M'.rot x y :=
   (qz (M.D.erase d₀) (qaB M.rot d₀) hb1 jg h2 x hx y hy).mpr jh
  exact M'.qaS ji
 let rep:α→ α:= fun x =>
  if x=d₀ then (if M.rot d₀=r₀ then M.rot r₀ else M.rot d₀)
  else if x=r₀ then (if M.rot r₀=d₀ then M.rot d₀ else M.rot r₀)
  else x
 have jj:M.rot r₀≠r₀:= by
  intro h;have h2':qaB M.rot d₀ r₀≠r₀:=h2;dsimp only [qaB] at h2';have hne:M.rot r₀≠d₀:= fun h'=>jb (h.symm.trans h');simp only [hne,↓reduceIte] at h2';exact h2' h
 have jk:¬ (M.rot d₀=r₀∧M.rot r₀=d₀):= by
  rintro ⟨ha,hb⟩;have h2':qaB M.rot d₀ r₀≠r₀:=h2;dsimp only [qaB] at h2';simp only [hb,↓reduceIte] at h2';exact h2' ha
 have jl:∀ x∈M.D,rep x∈M'.D:= by
  intro x hx;dsimp only [rep,M',CMap.qbw]
  by_cases hxd:x=d₀
  · simp only [hxd,↓reduceIte]
    by_cases hrd:M.rot d₀=r₀
    · simp only [hrd,↓reduceIte];have jm:M.rot r₀≠d₀:= fun h=>jk ⟨hrd,h⟩;exact me2 ⟨jj,me2 ⟨jm,M.rot_mem r₀ ja⟩⟩
    · simp only [hrd,↓reduceIte];exact me2 ⟨hrd,me2 ⟨h1,M.rot_mem d₀ hd₀⟩⟩
  · simp only [hxd,↓reduceIte]
    by_cases hxr:x=r₀
    · simp only [hxr,↓reduceIte]
      by_cases hrr:M.rot r₀=d₀
      · simp only [hrr,↓reduceIte];have jn:M.rot d₀≠r₀:= fun h=>jk ⟨h,hrr⟩;exact me2 ⟨jn,me2 ⟨h1,M.rot_mem d₀ hd₀⟩⟩
      · simp only [hrr,↓reduceIte];exact me2 ⟨jj,me2 ⟨hrr,M.rot_mem r₀ ja⟩⟩
    · simp only [hxr,↓reduceIte];exact me2 ⟨hxr,me2 ⟨hxd,hx⟩⟩
 have jo:∀ x∈M.D,qaD M.rot x (rep x):= by
  intro x hx;dsimp only [rep]
  by_cases hxd:x=d₀
  · rw [hxd];simp only [↓reduceIte]
    by_cases hrd:M.rot d₀=r₀
    · simp only [hrd,↓reduceIte];exact ⟨2,by simp [its,hrd]⟩
    · simp only [hrd,↓reduceIte];exact ⟨1,rfl⟩
  · simp only [hxd,↓reduceIte]
    by_cases hxr:x=r₀
    · rw [hxr];simp only [↓reduceIte]
      by_cases hrr:M.rot r₀=d₀
      · simp only [hrr,↓reduceIte];exact ⟨2,by simp [its,hrr]⟩
      · simp only [hrr,↓reduceIte];exact ⟨1,rfl⟩
    · simp only [hxr,↓reduceIte];exact jd.1 x hx
 have jp:M'.qbG (rep r₀) (rep d₀):= by
  obtain ⟨k,hk_pos,hk_eq,hk_min⟩:=qI M.D M.face M.qbv hd₀
  by_cases hk1:k=1
  · rw [hk1] at hk_eq;have hrr:M.rot r₀=d₀:= by simpa [CMap.face] using hk_eq
    have jn:M.rot d₀≠r₀:= fun h=>jk ⟨h,hrr⟩;have jq:rep r₀=rep d₀:= by
     dsimp only [rep];simp only [jb,hrr,jn,↓reduceIte]
    rw [jq];exact ReflTransGen.refl
  · have hk2:2≤ k:= by omega
    have jr:∀ i:ℕ,1≤ i→ i < k→ M.face^[i] d₀∈M'.D:= by
     intro i hi1 hi2;have hD:M.face^[i] d₀∈M.D:=qad M.D M.face M.qbv i hd₀;have js:M.face^[i] d₀≠d₀:=hk_min i hi1 hi2;have jt:M.face^[i] d₀≠r₀:= fun h=>hdiff ⟨i,h⟩;exact me2 ⟨jt,me2 ⟨js,hD⟩⟩
    have ju:∀ i:ℕ,1≤ i→ i < k→ M'.qbG (M.face^[1] d₀) (M.face^[i] d₀):= by
     intro i hi1 hi2
     induction i with
     | zero=>omega
     | succ m ih =>
      by_cases hm:m=0
      · subst hm;exact ReflTransGen.refl
      · have jv:=ih (by omega) (by omega)
        have jw:M.face^[m] d₀∈M'.D:=jr m (by omega) (by omega)
        have jx:M.face^[m+1] d₀∈M'.D:=jr (m+1) (by omega) hi2
        have jy:M.rev (M.face^[m] d₀)∈M'.D:=M'.rev_mem _ jw;have jz:M'.qbG (M.face^[m] d₀) (M.rev (M.face^[m] d₀)) :=
         rsg (Or.inr rfl)
        have jA:M'.qbG (M.rev (M.face^[m] d₀)) (M.face^[m+1] d₀):= by
         have jB:qaD M.rot (M.rev (M.face^[m] d₀)) (M.face^[m+1] d₀):= by
          refine ⟨1,?_⟩
          rw [iterate_one,its'];rfl
         exact jf _ jy _ jx jB
        exact rtr jv (rtr jz jA)
    have jC:M.face^[1] d₀∈M'.D:=jr 1 (le_refl 1) (by omega)
    have jD:M.face^[k - 1] d₀∈M'.D:=jr (k - 1) (by omega) (by omega)
    have jE:M.rev (M.face^[k - 1] d₀)∈M'.D:=M'.rev_mem _ jD;have jF:M'.qbG (rep r₀) (M.face^[1] d₀):= by
     have jG:rep r₀∈M.D:=esub _ _ (esub _ _ (jl r₀ ja));have jH:qaD M.rot r₀ (M.face^[1] d₀):=⟨1,rfl⟩;have jI:qaD M.rot (rep r₀) (M.face^[1] d₀) :=
      jd.2.2 (rep r₀) jG r₀ ja (M.face^[1] d₀) (esub _ _ (esub _ _ jC))
       (jd.2.1 r₀ ja (rep r₀) jG (jo r₀ ja)) jH
     exact jf _ (jl r₀ ja) _ jC jI
    have jJ:M'.qbG (M.face^[1] d₀) (M.rev (M.face^[k - 1] d₀)) :=
     rtl (ju (k - 1) (by omega) (by omega)) (Or.inr rfl)
    have jK:M'.qbG (M.rev (M.face^[k - 1] d₀)) (rep d₀):= by
     have jL:M.rev (M.face^[k - 1] d₀)∈M.D :=
      esub _ _ (esub _ _ jE)
     have jM:qaD M.rot (M.rev (M.face^[k - 1] d₀)) d₀:= by
      refine ⟨1,?_⟩
      rw [iterate_one];change M.face (M.face^[k - 1] d₀)=d₀;rw [← its' M.face (k - 1),show (k - 1).succ=k by omega]
      exact hk_eq
     have jN:qaD M.rot (M.rev (M.face^[k - 1] d₀)) (rep d₀) :=
      jd.2.2 _ jL d₀ hd₀ (rep d₀) (esub _ _ (esub _ _ (jl d₀ hd₀)))
       jM (jo d₀ hd₀)
     exact jf _ jE _ (jl d₀ hd₀) jN
    exact rtr jF (rtr jJ jK)
 have jO:M'.qbG (rep d₀) (rep r₀) :=
  M'.qbq (jl r₀ ja) jp
 refine ⟨hne',fun a ha b hb=>?_⟩
 have haD:a∈M.D:=esub _ _ (esub _ _ ha);have hbD:b∈M.D:=esub _ _ (esub _ _ hb);have jP:∀ x,M.qbG a x→ M'.qbG (rep a) (rep x):= by
  intro x hax
  induction hax with
  | refl=>exact ReflTransGen.refl
  | @tail y z hay hstep ih =>
   have hyD:y∈M.D:=M.qbt haD hay;have hstep':M'.qbG (rep y) (rep z):= by
    rcases hstep with rfl | rfl
    · have hzD:M.rot y∈M.D:=M.rot_mem y hyD;have jR:rep y∈M.D:=esub _ _ (esub _ _ (jl y hyD));have jS:rep (M.rot y)∈M.D:=esub _ _ (esub _ _ (jl _ hzD));have h1o:=jd.2.1 y hyD (rep y) jR (jo y hyD);have h2o:qaD M.rot y (rep (M.rot y)) :=
       jd.2.2 y hyD (M.rot y) hzD (rep (M.rot y)) jS ⟨1,rfl⟩ (jo _ hzD)
      exact jf _ (jl y hyD) _ (jl _ hzD)
       (jd.2.2 (rep y) jR y hyD (rep (M.rot y)) jS h1o h2o)
    · by_cases hyd:y=d₀
      · subst hyd;exact jO
      · by_cases hyr:y=r₀
        · subst hyr;rw [jc];exact jp
        · have hyM':y∈M'.D:=me2 ⟨hyr,me2 ⟨hyd,hyD⟩⟩;have hryM':M.rev y∈M'.D:=M'.rev_mem y hyM';have jV:rep y=y:= by dsimp only [rep];simp only [hyd,hyr,↓reduceIte]
          have jW:M.rev y≠d₀:=(me1 (me1 hryM').2).1;have jX:M.rev y≠r₀:=(me1 hryM').1;have jY:rep (M.rev y)=M.rev y:= by
           dsimp only [rep];simp only [jW,jX,↓reduceIte]
          rw [jV,jY];exact rsg (Or.inr rfl)
   exact rtr ih hstep'
 have jZ:=jP b (hconn.2 a haD b hbD);have jaa:a≠d₀:=(me1 (me1 ha).2).1;have jab:a≠r₀:=(me1 ha).1;have jac:b≠d₀:=(me1 (me1 hb).2).1;have jad:b≠r₀:=(me1 hb).1;have hra:rep a=a:= by dsimp only [rep];simp only [jaa,jab,↓reduceIte]
 have hrb:rep b=b:= by dsimp only [rep];simp only [jac,jad,↓reduceIte]
 rwa [hra,hrb] at jZ
open Classical in
lemma CMap.qbd (M:CMap α) (d₀:α) (hd₀:d₀∈M.D)
 (hg:M.qbJ) (he2:2≤ M.numE)
 (hdiff:¬ qaD M.face d₀ (M.rev d₀)) :
 ∃ (h1:M.rot d₀≠d₀) (h2:qaB M.rot d₀ (M.rev d₀)≠M.rev d₀),
  (M.qbw d₀ hd₀ h1 h2).qbJ ∧
  (M.qbw d₀ hd₀ h1 h2).numV=M.numV ∧
  (M.qbw d₀ hd₀ h1 h2).numF+1=M.numF ∧
  (M.qbw d₀ hd₀ h1 h2).numE+1=M.numE:= by
 obtain ⟨h1,h2,hF⟩:=M.qaT d₀ hd₀ hg.1 he2 hdiff;have hV:=M.qbj d₀ hd₀ h1 h2;have hE:=M.qbk d₀ hd₀ h1 h2;have hC:=M.qbf d₀ hd₀ hg.1 he2 hdiff h1 h2;exact ⟨h1,h2,⟨hC,by have:=hg.2;omega⟩,hV,hF,hE⟩
def CMap.qbp (M:CMap α) (d₀:α) (hd₀:d₀∈M.D)
 (h1:M.face d₀≠d₀) (h2:qaB M.face d₀ (M.rev d₀)≠M.rev d₀):CMap α :=
 (M.dual.qbw d₀ hd₀ h1 h2).dual
open Classical in
lemma CMap.qaZ (M:CMap α) (d₀:α) (hd₀:d₀∈M.D)
 (hconn:M.qbK) (he2:2≤ M.numE)
 (hnonloop:¬ qaD M.rot d₀ (M.rev d₀)) :
 ∃ (h1:M.face d₀≠d₀) (h2:qaB M.face d₀ (M.rev d₀)≠M.rev d₀),
  (M.qbp d₀ hd₀ h1 h2).qbK ∧
  (M.qbp d₀ hd₀ h1 h2).numV+1=M.numV ∧
  (M.qbp d₀ hd₀ h1 h2).numF=M.numF ∧
  (M.qbp d₀ hd₀ h1 h2).numE+1=M.numE:= by
 have ja:¬ qaD M.dual.face d₀ (M.dual.rev d₀):= by
  intro ⟨n,hn⟩;have jb:∀ m:ℕ,∀ u∈M.D,M.dual.face^[m] u=M.rot^[m] u:= by
   intro m;induction m with
   | zero=>intro _ _;rfl
   | succ k ih =>
    intro u hu;rw [its,its,M.qbr hu];exact ih (M.rot u) (M.rot_mem u hu)
  exact hnonloop ⟨n,(jb n d₀ hd₀).symm.trans hn⟩
 have jc:M.dual.qbK:=M.qbs.mpr hconn;have jd:2≤ M.dual.numE:=he2;obtain ⟨h1,h2,hF⟩:=M.dual.qaT d₀ hd₀ jc jd ja;have hV:=M.dual.qbj d₀ hd₀ h1 h2;have hE:=M.dual.qbk d₀ hd₀ h1 h2;have hC:=M.dual.qbf d₀ hd₀ jc jd ja h1 h2
 refine ⟨h1,h2,?_,?_,?_,?_⟩
 · exact (M.dual.qbw d₀ hd₀ h1 h2).qbs.mpr hC
 · dsimp only [CMap.qbp];rw [CMap.qbA,← M.qbx];exact hF
 · dsimp only [CMap.qbp];rw [CMap.qbx,← M.qbA];exact hV
 · exact hE
open Classical in
lemma CMap.qaV (M:CMap α) (d₀:α) (hd₀:d₀∈M.D)
 (hg:M.qbJ) (he2:2≤ M.numE)
 (hnonloop:¬ qaD M.rot d₀ (M.rev d₀)) :
 ∃ (h1:M.face d₀≠d₀) (h2:qaB M.face d₀ (M.rev d₀)≠M.rev d₀),
  (M.qbp d₀ hd₀ h1 h2).qbJ ∧
  (M.qbp d₀ hd₀ h1 h2).numV+1=M.numV ∧
  (M.qbp d₀ hd₀ h1 h2).numF=M.numF ∧
  (M.qbp d₀ hd₀ h1 h2).numE+1=M.numE:= by
 obtain ⟨h1,h2,hC,hV,hF,hE⟩:=M.qaZ d₀ hd₀ hg.1 he2 hnonloop;exact ⟨h1,h2,⟨hC,by have:=hg.2;omega⟩,hV,hF,hE⟩
open Classical in
lemma CMap.qbE (M:CMap α) (hconn:M.qbK) :
 M.numV+M.numF≤ M.numE+2:= by
 induction hn:M.numE using Nat.strong_induction_on generalizing M with
 | ind m ih =>
  have hev:=M.card_even;obtain ⟨d₀,hd₀⟩:=hconn.1;have ja:2≤ M.D.card:= by
   have jb:({d₀,M.rev d₀}:Finset α)⊆M.D:= by
    intro z hz;simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hd₀
    · exact M.rev_mem d₀ hd₀
   calc 2=({d₀,M.rev d₀}:Finset α).card:=(card_pair (M.rev_nfp d₀ hd₀).symm).symm
    _≤ M.D.card:=card_le_card jb
  have hm1:1≤ m:= by omega
  by_cases he1:m=1
  · have hD2:M.D.card=2:= by omega
    have jc:({d₀,M.rev d₀}:Finset α)=M.D:= by
     refine Finset.eq_of_subset_of_card_le ?_ ?_
     · intro z hz;simp only [mem_insert,mem_singleton] at hz
       rcases hz with rfl | rfl
       · exact hd₀
       · exact M.rev_mem d₀ hd₀
     · rw [card_pair (M.rev_nfp d₀ hd₀).symm,hD2]
    have jd:M.numV≤ 2:= by
     dsimp only [CMap.numV,qaw];exact (card_image_le).trans (by omega)
    have je:M.numF≤ 2:= by
     dsimp only [CMap.numF,qaw];exact (card_image_le).trans (by omega)
    have jf:M.rot d₀=d₀∨M.rot d₀=M.rev d₀:= by
     have hm':M.rot d₀∈({d₀,M.rev d₀}:Finset α):=jc.symm ▸ M.rot_mem d₀ hd₀
     simpa using hm'
    rcases jf with hfix | hswap
    · have jg:M.rot (M.rev d₀)=M.rev d₀:= by
       have hm':M.rot (M.rev d₀)∈({d₀,M.rev d₀}:Finset α):=jc.symm ▸ M.rot_mem _ (M.rev_mem d₀ hd₀);simp only [mem_insert,mem_singleton] at hm'
       rcases hm' with h | h
       · exact ab (M.rot_inj (M.rev_mem d₀ hd₀) hd₀ (h.trans hfix.symm)) (M.rev_nfp d₀ hd₀)
       · exact h
      have hF1:M.numF=1:= by
       have jh:qaD M.face d₀ (M.rev d₀):=⟨1,by rw [iterate_one];exact jg⟩
       have ji:qau M.D M.face d₀=qau M.D M.face (M.rev d₀) :=
        (qE M.D M.face M.qbv hd₀ (M.rev_mem d₀ hd₀)).mpr jh
       dsimp only [CMap.numF,qaw];have him:M.D.image (qau M.D M.face)={qau M.D M.face d₀}:= by
        ext C;simp only [mem_image,mem_singleton];constructor
        · rintro ⟨x,hx,rfl⟩;have hx2:x∈({d₀,M.rev d₀}:Finset α):=jc.symm ▸ hx;simp only [mem_insert,mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · rfl
          · exact ji.symm
        · rintro rfl;exact ⟨d₀,hd₀,rfl⟩
       rw [him,card_singleton]
      omega
    · have hV1:M.numV=1:= by
       have jj:qaD M.rot d₀ (M.rev d₀):=⟨1,hswap⟩;have ji:qau M.D M.rot d₀=qau M.D M.rot (M.rev d₀) :=
        (qE M.D M.rot M.qbz hd₀ (M.rev_mem d₀ hd₀)).mpr jj
       dsimp only [CMap.numV,qaw];have him:M.D.image (qau M.D M.rot)={qau M.D M.rot d₀}:= by
        ext C;simp only [mem_image,mem_singleton];constructor
        · rintro ⟨x,hx,rfl⟩;have hx2:x∈({d₀,M.rev d₀}:Finset α):=jc.symm ▸ hx;simp only [mem_insert,mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · rfl
          · exact ji.symm
        · rintro rfl;exact ⟨d₀,hd₀,rfl⟩
       rw [him,card_singleton]
      omega
  · have he2:2≤ M.numE:= by omega
    by_cases hnl:∃ d∈M.D,¬ qaD M.rot d (M.rev d)
    · obtain ⟨d,hd,hnonloop⟩:=hnl;obtain ⟨h1,h2,hC,hV,hF,hE⟩:=M.qaZ d hd hconn he2 hnonloop;have hih:=ih (M.qbp d hd h1 h2).numE (by omega) (M.qbp d hd h1 h2) hC rfl
      omega
    · push Not at hnl;have jk:=qaj M.D M.rot M.qbz;have jl:∀ x∈M.D,qaD M.rot d₀ x:= by
       intro x hx;have hc:=hconn.2 d₀ hd₀ x hx
       induction hc with
       | refl=>exact jk.1 d₀ hd₀
       | @tail y z hdy hstep ihc =>
        have hyD:y∈M.D:=M.qbt hd₀ hdy
        rcases hstep with rfl | rfl
        · exact jk.2.2 d₀ hd₀ y hyD (M.rot y) (M.rot_mem y hyD) (ihc hyD) ⟨1,rfl⟩
        · exact jk.2.2 d₀ hd₀ y hyD (M.rev y) (M.rev_mem y hyD) (ihc hyD) (hnl y hyD)
      have jm:4≤ M.D.card:= by omega
      have h1:M.rot d₀≠d₀:= by
       intro hfix;have jn:∀ k:ℕ,M.rot^[k] d₀=d₀:= by
        intro k;induction k with
        | zero=>rfl
        | succ k ihk=>rw [its',ihk,hfix]
       have jb:M.D⊆({d₀}:Finset α):= fun x hx=> by
        obtain ⟨k,hk⟩:=jl x hx;rw [mem_singleton,← hk,jn k]
       have:=card_le_card jb
       simp at this;omega
      have h2:qaB M.rot d₀ (M.rev d₀)≠M.rev d₀:= by
       intro hsp;dsimp only [qaB] at hsp
       split_ifs at hsp with hrr
       · have jn:∀ k:ℕ,M.rot^[k] d₀=d₀∨M.rot^[k] d₀=M.rev d₀:= by
          intro k;induction k with
          | zero=>exact Or.inl rfl
          | succ k ihk =>
           rw [its']
           rcases ihk with h | h
           · rw [h];exact Or.inr hsp
           · rw [h];exact Or.inl hrr
         have jb:M.D⊆({d₀,M.rev d₀}:Finset α):= fun x hx=> by
          obtain ⟨k,hk⟩:=jl x hx;simp only [mem_insert,mem_singleton];rw [← hk];exact jn k
         have:=card_le_card jb
         have jo:({d₀,M.rev d₀}:Finset α).card≤ 2:=Finset.card_le_two;omega
       · have jn:∀ k:ℕ,M.rot^[k] (M.rev d₀)=M.rev d₀:= by
          intro k;induction k with
          | zero=>rfl
          | succ k ihk=>rw [its',ihk,hsp]
         obtain ⟨k,hk⟩:=jk.2.1 d₀ hd₀ (M.rev d₀) (M.rev_mem d₀ hd₀) (jl _ (M.rev_mem d₀ hd₀));exact M.rev_nfp d₀ hd₀ ((jn k).symm.trans hk)
      let M':=M.qbw d₀ hd₀ h1 h2;have hV':M'.numV=M.numV:=M.qbj d₀ hd₀ h1 h2;have hE':M'.numE+1=M.numE:=M.qbk d₀ hd₀ h1 h2;have hC':M'.qbK:= by
       have hne':M'.D.Nonempty:= by
        have:=M'.card_even;exact card_pos.mp (by omega)
       refine ⟨hne',fun a ha b hb=>?_⟩
       have haD:a∈M.D:=esub _ _ (esub _ _ ha);have hbD:b∈M.D:=esub _ _ (esub _ _ hb);have hab:qaD M.rot a b :=
        jk.2.2 a haD d₀ hd₀ b hbD (jk.2.1 d₀ hd₀ a haD (jl a haD)) (jl b hbD)
       have hb1:qaK (M.D.erase d₀) (qaB M.rot d₀):=qae M.D M.rot M.qbz hd₀ h1;have jq:M.rev d₀∈M.D.erase d₀:=me2 ⟨M.rev_nfp d₀ hd₀,M.rev_mem d₀ hd₀⟩;have jr:=(qz M.D M.rot M.qbz hd₀ h1 a
        (esub _ _ ha) b (esub _ _ hb)).mpr hab
       have js:=(qz (M.D.erase d₀) (qaB M.rot d₀) hb1 jq h2 a ha b hb).mpr jr;exact M'.qaS js
      have hih:=ih M'.numE (by omega) M' hC' rfl
      by_cases hsf:qaD M.face d₀ (M.rev d₀)
      · have hF':M.numF+1=M'.numF:=M.qaU d₀ hd₀ h1 h2 hsf;omega
      · obtain ⟨h1',h2',hF'⟩:=M.qaT d₀ hd₀ hconn he2 hsf;have jt:M'.numF=(M.qbw d₀ hd₀ h1' h2').numF:=rfl;omega
open Classical in
lemma CMap.qaQ (M:CMap α) (d₀:α) (hd₀:d₀∈M.D)
 (hg:M.qbJ) (he2:2≤ M.numE)
 (h1:M.rot d₀≠d₀) (h2:qaB M.rot d₀ (M.rev d₀)≠M.rev d₀)
 (hconn':(M.qbw d₀ hd₀ h1 h2).qbK) :
 ¬ qaD M.face d₀ (M.rev d₀) ∧
 (M.qbw d₀ hd₀ h1 h2).qbJ:= by
 have ja:¬ qaD M.face d₀ (M.rev d₀):= by
  intro hsame;have hV:=M.qbj d₀ hd₀ h1 h2;have hE:=M.qbk d₀ hd₀ h1 h2;have hF:=M.qaU d₀ hd₀ h1 h2 hsame;have jb:=(M.qbw d₀ hd₀ h1 h2).qbE hconn';have hg2:=hg.2;omega
 obtain ⟨h1',h2',hg',_,_,_⟩:=M.qbd d₀ hd₀ hg he2 ja;exact ⟨ja,hg'⟩
def CMap.qbu (M:CMap α) (u₁ u₂ e₁ e₂:α)
 (hu₁:u₁∈M.D) (hu₂:u₂∈M.D) (hu_ne:u₁≠u₂)
 (he₁:e₁∉M.D) (he₂:e₂∉M.D) (he_ne:e₁≠e₂):CMap α where
 D:=insert e₂ (insert e₁ M.D)
 rev:= fun x=>if x=e₁ then e₂ else if x=e₂ then e₁ else M.rev x
 rot:= fun x =>
  if x=u₁ then e₁
  else if x=e₁ then M.rot u₁
  else if x=u₂ then e₂
  else if x=e₂ then M.rot u₂
  else M.rot x
 rev_mem:= fun x hx=> by
  simp only [mem_insert] at hx ⊢
  rcases hx with hx | hx | hxD
  · rw [hx];simp only [he_ne.symm,↓reduceIte];exact Or.inr (Or.inl trivial)
  · rw [hx];simp only [↓reduceIte];exact Or.inl trivial
  · have h1:x≠e₁:= fun h=>he₁ (h ▸ hxD);have h2:x≠e₂:= fun h=>he₂ (h ▸ hxD);simp only [h1,h2,↓reduceIte];exact Or.inr (Or.inr (M.rev_mem x hxD))
 rot_mem:= fun x hx=> by
  simp only [mem_insert] at hx ⊢
  rcases hx with hx | hx | hxD
  · rw [hx];have h1:e₂≠u₁:= fun h=>he₂ (h ▸ hu₁);have h2:e₂≠u₂:= fun h=>he₂ (h ▸ hu₂);simp only [h1,he_ne.symm,h2,↓reduceIte];exact Or.inr (Or.inr (M.rot_mem u₂ hu₂))
  · rw [hx];have h1:e₁≠u₁:= fun h=>he₁ (h ▸ hu₁);simp only [h1,↓reduceIte];exact Or.inr (Or.inr (M.rot_mem u₁ hu₁))
  · by_cases hx1:x=u₁
    · rw [hx1];simp only [↓reduceIte];exact Or.inr (Or.inl trivial)
    · have hne1:x≠e₁:= fun h=>he₁ (h ▸ hxD)
      by_cases hx2:x=u₂
      · have hu2_ne1:u₂≠e₁:= fun h=>he₁ (h ▸ hu₂);rw [hx2];simp only [hu_ne.symm,hu2_ne1,↓reduceIte];exact Or.inl trivial
      · have hne2:x≠e₂:= fun h=>he₂ (h ▸ hxD);simp only [hx1,hne1,hx2,hne2,↓reduceIte];exact Or.inr (Or.inr (M.rot_mem x hxD))
 rev_inv:= fun x hx=> by
  simp only [mem_insert] at hx
  rcases hx with hx | hx | hxD
  · rw [hx];simp only [he_ne.symm,↓reduceIte]
  · rw [hx];simp only [↓reduceIte,he_ne.symm]
  · have h1:x≠e₁:= fun h=>he₁ (h ▸ hxD);have h2:x≠e₂:= fun h=>he₂ (h ▸ hxD);have hr1:M.rev x≠e₁:= fun h=>he₁ (h ▸ M.rev_mem x hxD);have hr2:M.rev x≠e₂:= fun h=>he₂ (h ▸ M.rev_mem x hxD);simp only [h1,h2,hr1,hr2,↓reduceIte,M.rev_inv x hxD]
 rev_nfp:= fun x hx=> by
  simp only [mem_insert] at hx
  rcases hx with hx | hx | hxD
  · rw [hx];simp only [he_ne.symm,↓reduceIte];exact he_ne
  · rw [hx];simp only [↓reduceIte];exact he_ne.symm
  · have h1:x≠e₁:= fun h=>he₁ (h ▸ hxD);have h2:x≠e₂:= fun h=>he₂ (h ▸ hxD);simp only [h1,h2,↓reduceIte];exact M.rev_nfp x hxD
 rot_inj:= fun x hx y hy hxy=> by
  have hmem_D:∀ z∈M.D,z≠e₁∧z≠e₂:= fun z hz=>⟨fun h=>he₁ (h ▸ hz),fun h=>he₂ (h ▸ hz)⟩;have hrot_ne:∀ z∈M.D,M.rot z≠e₁∧M.rot z≠e₂:= fun z hz=>hmem_D _ (M.rot_mem z hz);let f:α→ α:= fun z =>
   if z=u₁ then e₁ else if z=e₁ then M.rot u₁ else if z=u₂ then e₂ else if z=e₂ then M.rot u₂ else M.rot z
  change f x=f y at hxy;have hfu1:f u₁=e₁:= by dsimp only [f];simp
  have ja:f e₁=M.rot u₁:= by dsimp only [f];simp only [(hmem_D u₁ hu₁).1.symm,↓reduceIte]
  have jb:f u₂=e₂:= by dsimp only [f];simp only [hu_ne.symm,(hmem_D u₂ hu₂).1,↓reduceIte]
  have jc:f e₂=M.rot u₂:= by dsimp only [f];simp only [(hmem_D u₁ hu₁).2.symm,he_ne.symm,(hmem_D u₂ hu₂).2.symm,↓reduceIte]
  have jd:∀ z∈M.D,z≠u₁→ z≠u₂→ f z=M.rot z:= by
   intro z hz h1 h2;dsimp only [f];simp only [h1,(hmem_D z hz).1,h2,(hmem_D z hz).2,↓reduceIte]
  have je:∀ z,z∈insert e₂ (insert e₁ M.D) →
   (z=u₁∧f z=e₁)∨(z=u₂∧f z=e₂) ∨
   (z=e₁∧f z=M.rot u₁)∨(z=e₂∧f z=M.rot u₂) ∨
   (z∈M.D∧z≠u₁∧z≠u₂∧f z=M.rot z):= by
   intro z hz;simp only [mem_insert] at hz
   rcases hz with hz | hz | hzD
   · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz,hz ▸ jc⟩)))
   · exact Or.inr (Or.inr (Or.inl ⟨hz,hz ▸ ja⟩))
   · by_cases h1:z=u₁
     · exact Or.inl ⟨h1,h1 ▸ hfu1⟩
     · by_cases h2:z=u₂
       · exact Or.inr (Or.inl ⟨h2,h2 ▸ jb⟩)
       · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hzD,h1,h2,jd z hzD h1 h2⟩)))
  have hfx:=je x hx;have hfy:=je y hy
  rcases hfx with ⟨hx_e,hx_eq⟩ | ⟨hx_e,hx_eq⟩ | ⟨hx_e,hx_eq⟩ | ⟨hx_e,hx_eq⟩ | ⟨hxD,hx1,hx2,hx_eq⟩ <;>
  rcases hfy with ⟨hy_e,hy_eq⟩ | ⟨hy_e,hy_eq⟩ | ⟨hy_e,hy_eq⟩ | ⟨hy_e,hy_eq⟩ | ⟨hyD,hy1,hy2,hy_eq⟩ <;>
  replace hxy:=hx_eq.symm.trans (hxy.trans hy_eq)
  · exact hx_e.trans hy_e.symm
  · exact ab hxy he_ne
  · exact ab hxy.symm (hrot_ne u₁ hu₁).1
  · exact ab hxy.symm (hrot_ne u₂ hu₂).1
  · exact ab hxy.symm (hrot_ne y hyD).1
  · exact ab hxy.symm he_ne
  · exact hx_e.trans hy_e.symm
  · exact ab hxy.symm (hrot_ne u₁ hu₁).2
  · exact ab hxy.symm (hrot_ne u₂ hu₂).2
  · exact ab hxy.symm (hrot_ne y hyD).2
  · exact ab hxy (hrot_ne u₁ hu₁).1
  · exact ab hxy (hrot_ne u₁ hu₁).2
  · exact hx_e.trans hy_e.symm
  · exact ab (M.rot_inj hu₁ hu₂ hxy) hu_ne
  · exact ab (M.rot_inj hu₁ hyD hxy).symm hy1
  · exact ab hxy (hrot_ne u₂ hu₂).1
  · exact ab hxy (hrot_ne u₂ hu₂).2
  · exact ab (M.rot_inj hu₂ hu₁ hxy) hu_ne.symm
  · exact hx_e.trans hy_e.symm
  · exact ab (M.rot_inj hu₂ hyD hxy).symm hy2
  · exact ab hxy (hrot_ne x hxD).1
  · exact ab hxy (hrot_ne x hxD).2
  · exact ab (M.rot_inj hxD hu₁ hxy) hx1
  · exact ab (M.rot_inj hxD hu₂ hxy) hx2
  · exact M.rot_inj hxD hyD hxy
open Classical in
lemma CMap.qbe (M:CMap α) (u₁ u₂ e₁ e₂:α)
 (hu₁:u₁∈M.D) (hu₂:u₂∈M.D) (hu_ne:u₁≠u₂)
 (he₁:e₁∉M.D) (he₂:e₂∉M.D) (he_ne:e₁≠e₂)
 (hg:M.qbJ) (hface:qaD M.face (M.rev u₁) (M.rev u₂)) :
 let M':=M.qbu u₁ u₂ e₁ e₂ hu₁ hu₂ hu_ne he₁ he₂ he_ne
 M'.qbJ∧M'.numV=M.numV∧M.numF+1=M'.numF∧M.numE+1=M'.numE:= by
 intro M';have ja:e₁∈M'.D:= by
  dsimp only [M',CMap.qbu];exact miom (mem_insert_self e₁ M.D)
 have jb:M'.rev e₁=e₂:= by dsimp only [M',CMap.qbu];simp
 have jc:M'.rot e₁=M.rot u₁:= by
  dsimp only [M',CMap.qbu]
  have:e₁≠u₁:= fun h=>he₁ (h ▸ hu₁)
  simp only [this,↓reduceIte]
 have jd:M'.rot e₂=M.rot u₂:= by
  dsimp only [M',CMap.qbu];have h1:e₂≠u₁:= fun h=>he₂ (h ▸ hu₁);have h2:e₂≠u₂:= fun h=>he₂ (h ▸ hu₂);simp only [h1,he_ne.symm,h2,↓reduceIte]
 have h1:M'.rot e₁≠e₁:= by rw [jc];exact fun h=>he₁ (h ▸ M.rot_mem u₁ hu₁)
 have h2:qaB M'.rot e₁ (M'.rev e₁)≠M'.rev e₁:= by
  rw [jb];dsimp only [qaB];rw [jd];have je:M.rot u₂≠e₁:= fun h=>he₁ (h ▸ M.rot_mem u₂ hu₂);have jf:M.rot u₂≠e₂:= fun h=>he₂ (h ▸ M.rot_mem u₂ hu₂);simp only [je,↓reduceIte];exact jf
 let M'':=M'.qbw e₁ ja h1 h2;have jg:M''.D=M.D:= by
  dsimp only [M'',CMap.qbw];rw [jb];dsimp only [M',CMap.qbu];ext x;simp only [mem_erase,mem_insert];constructor
  · rintro ⟨hx2,hx1,rfl | rfl | hxD⟩
    · exact ab rfl hx2
    · exact ab rfl hx1
    · exact hxD
  · intro hxD;exact ⟨fun h=>he₂ (h ▸ hxD),fun h=>he₁ (h ▸ hxD),Or.inr (Or.inr hxD)⟩
 have jh:∀ x∈M.D,M''.rot x=M.rot x:= by
  intro x hx;dsimp only [M'',CMap.qbw,qaB];rw [jb];have ji:x≠e₁:= fun h=>he₁ (h ▸ hx);have jj:x≠e₂:= fun h=>he₂ (h ▸ hx)
  by_cases hxu1:x=u₁
  · rw [hxu1];have jk:M'.rot u₁=e₁:= by dsimp only [M',CMap.qbu];simp
    simp only [jk,↓reduceIte,jc];have jf:M.rot u₁≠e₂:= fun h=>he₂ (h ▸ M.rot_mem u₁ hu₁);simp only [jf,↓reduceIte]
  · by_cases hxu2:x=u₂
    · rw [hxu2];have jl:u₂≠e₁:= fun h=>he₁ (h ▸ hu₂);have jm:M'.rot u₂=e₂:= by
       dsimp only [M',CMap.qbu];simp only [hu_ne.symm,jl,↓reduceIte]
      have jn:M.rot u₂≠e₁:= fun h=>he₁ (h ▸ M.rot_mem u₂ hu₂);simp only [jm,he_ne.symm,↓reduceIte,jd,jn]
    · have hrx:M'.rot x=M.rot x:= by
       dsimp only [M',CMap.qbu];simp only [hxu1,ji,hxu2,jj,↓reduceIte]
      have je:M.rot x≠e₁:= fun h=>he₁ (h ▸ M.rot_mem x hx);have jf:M.rot x≠e₂:= fun h=>he₂ (h ▸ M.rot_mem x hx);simp only [hrx,je,jf,↓reduceIte]
 have jo:∀ x∈M.D,M''.face x=M.face x:= by
  intro x hx;dsimp only [CMap.face];have hrx:M''.rev x=M.rev x:= by
   dsimp only [M'',CMap.qbw,M',CMap.qbu];have h1':x≠e₁:= fun h=>he₁ (h ▸ hx);have h2':x≠e₂:= fun h=>he₂ (h ▸ hx);simp only [h1',h2',↓reduceIte]
  rw [hrx,jh _ (M.rev_mem x hx)]
 have jp:M''.numV=M.numV:= by
  dsimp only [CMap.numV,qaw];rw [jg];congr 1
  refine image_congr fun x hx=>?_
  ext y;simp only [qau,mem_filter];refine and_congr_right fun _=>?_;have jq:∀ n:ℕ,∀ z∈M.D,M''.rot^[n] z=M.rot^[n] z:= by
   intro n;induction n with
   | zero=>intro _ _;rfl
   | succ k ih=>intro z hz;rw [its,its,jh z hz];exact ih _ (M.rot_mem z hz)
  exact ⟨fun ⟨n,h⟩=>⟨n,(jq n x hx).symm.trans h⟩,fun ⟨n,h⟩=>⟨n,(jq n x hx).trans h⟩⟩
 have jr:M''.numF=M.numF:= by
  dsimp only [CMap.numF,qaw];rw [jg];congr 1
  refine image_congr fun x hx=>?_
  ext y;simp only [qau,mem_filter];refine and_congr_right fun _=>?_;have jq:∀ n:ℕ,∀ z∈M.D,M''.face^[n] z=M.face^[n] z:= by
   intro n;induction n with
   | zero=>intro _ _;rfl
   | succ k ih=>intro z hz;rw [its,its,jo z hz];exact ih _ (M.qbv.1 z hz)
  exact ⟨fun ⟨n,h⟩=>⟨n,(jq n x hx).symm.trans h⟩,fun ⟨n,h⟩=>⟨n,(jq n x hx).trans h⟩⟩
 have js:M''.numE=M.numE:= by dsimp only [CMap.numE];rw [jg]
 have hV:M'.numV=M.numV:=(M'.qbj e₁ ja h1 h2).symm.trans jp;have hE:M.numE+1=M'.numE:= by
  have hE'':M''.numE+1=M'.numE:=M'.qbk e₁ ja h1 h2;omega
 have hconn':M'.qbK:= by
  have jv:∀ x∈M.D,∀ y,M.qbG x y→ M'.qbG x y:= by
   intro x hx y hxy
   induction hxy with
   | refl=>exact ReflTransGen.refl
   | @tail a b hxa hstep ih =>
    have haD:a∈M.D:=M.qbt hx hxa;have ha1:a≠e₁:= fun h=>he₁ (h ▸ haD);have ha2:a≠e₂:= fun h=>he₂ (h ▸ haD)
    rcases hstep with rfl | rfl
    · by_cases hau1:a=u₁
      · rw [hau1] at ih ⊢;have s1:M'.qbG u₁ e₁:=rsg (Or.inl (by dsimp only [M',CMap.qbu];simp))
        have s2:M'.qbG e₁ (M.rot u₁):=rsg (Or.inl jc);exact rtr ih (rtr s1 s2)
      · by_cases hau2:a=u₂
        · rw [hau2] at ih ⊢;have jl:u₂≠e₁:= fun h=>he₁ (h ▸ hu₂);have s1:M'.qbG u₂ e₂:=rsg (Or.inl (by dsimp only [M',CMap.qbu];simp only [hu_ne.symm,jl,↓reduceIte]))
          have s2:M'.qbG e₂ (M.rot u₂):=rsg (Or.inl jd);exact rtr ih (rtr s1 s2)
        · have s:M'.rot a=M.rot a:= by dsimp only [M',CMap.qbu];simp only [hau1,ha1,hau2,ha2,↓reduceIte]
          exact rtl ih (Or.inl s)
    · have s:M'.rev a=M.rev a:= by dsimp only [M',CMap.qbu];simp only [ha1,ha2,↓reduceIte]
      exact rtl ih (Or.inr s)
  have jw:M'.qbG u₁ e₁:=rsg (Or.inl (by dsimp only [M',CMap.qbu];simp))
  have jx:M'.qbG e₁ e₂:=rsg (Or.inr jb);have jy:∀ x∈M'.D,M'.qbG u₁ x:= by
   intro x hx;simp only [M',CMap.qbu,mem_insert] at hx
   rcases hx with rfl | rfl | hxD
   · exact rtr jw jx
   · exact jw
   · exact jv u₁ hu₁ x (hg.1.2 u₁ hu₁ x hxD)
  refine ⟨⟨e₁,ja⟩,fun a ha b hb=>?_⟩
  exact rtr (M'.qbq (miom (miom hu₁)) (jy a ha)) (jy b hb)
 have hdiff':¬ qaD M'.face e₁ (M'.rev e₁):= by
  rw [jb];have jA:M.rev u₁∈M.D:=M.rev_mem u₁ hu₁;have jB:M.rev u₂∈M.D:=M.rev_mem u₂ hu₂;have jC:M.rev u₁≠M.rev u₂:= fun h=>hu_ne (M.qby.2 hu₁ hu₂ h);have jD:=qaj M.D M.face M.qbv;have jE:qaD M.face (M.rev u₂) (M.rev u₁):=jD.2.1 _ jA _ jB hface;obtain ⟨r,hr_pos,hr_eq,hr_min1,hr_min2⟩:=qK M.D M.face M.qbv jB jE jC.symm;have jF:M'.face e₁=M.face (M.rev u₂):= by
   dsimp only [CMap.face];rw [jb,jd,M.rev_inv u₂ hu₂]
  have jG:M'.face (M.rev u₁)=e₁:= by
   dsimp only [CMap.face];have h1':M.rev u₁≠e₁:= fun h=>he₁ (h ▸ jA);have h2':M.rev u₁≠e₂:= fun h=>he₂ (h ▸ jA);have hrv:M'.rev (M.rev u₁)=u₁:= by
    dsimp only [M',CMap.qbu];simp only [h1',h2',↓reduceIte,M.rev_inv u₁ hu₁]
   rw [hrv];dsimp only [M',CMap.qbu];simp
  have jH:∀ x∈M.D,x≠M.rev u₁→ x≠M.rev u₂→ M'.face x=M.face x:= by
   intro x hx je jf;dsimp only [CMap.face];have hx1:x≠e₁:= fun h=>he₁ (h ▸ hx);have hx2:x≠e₂:= fun h=>he₂ (h ▸ hx);have hrv:M'.rev x=M.rev x:= by dsimp only [M',CMap.qbu];simp only [hx1,hx2,↓reduceIte]
   rw [hrv];have hrD:M.rev x∈M.D:=M.rev_mem x hx;have hr1:M.rev x≠e₁:= fun h=>he₁ (h ▸ hrD);have hr2:M.rev x≠e₂:= fun h=>he₂ (h ▸ hrD);have jk:M.rev x≠u₁:= fun h=>je (by rw [← M.rev_inv x hx,h])
   have jm:M.rev x≠u₂:= fun h=>jf (by rw [← M.rev_inv x hx,h])
   dsimp only [M',CMap.qbu];simp only [jk,hr1,jm,hr2,↓reduceIte]
  have jq:∀ t:ℕ,1≤ t→ t≤ r→ M'.face^[t] e₁=M.face^[t] (M.rev u₂):= by
   intro t ht1 ht2
   induction t with
   | zero=>omega
   | succ m ih =>
    cases m with
    | zero=>exact jF
    | succ m' =>
     rw [its' M'.face (m'+1),its' M.face (m'+1),ih (by omega) (by omega)]
     exact jH _ (qad M.D M.face M.qbv (m'+1) jB)
      (hr_min1 (m'+1) (by omega) (by omega)) (hr_min2 (m'+1) (by omega) (by omega))
  have jI:M'.face^[r+1] e₁=e₁:= by
   rw [its',jq r hr_pos (le_refl r),hr_eq,jG]
  rintro ⟨n,hn⟩;have jJ:∀ m:ℕ,M'.face^[(r+1)*m] e₁=e₁:= by
   intro m;induction m with
   | zero=>simp
   | succ m ihm=>rw [Nat.mul_succ,ita,jI,ihm]
  have jK:M'.face^[n%(r+1)] e₁=e₂:= by
   have jL:M'.face^[(r+1)*(n / (r+1))+n%(r+1)] e₁=e₂:= by
    rw [Nat.div_add_mod];exact hn
   rw [ita] at jL;have jM:M'.face^[(r+1)*(n / (r+1))] (M'.face^[n%(r+1)] e₁) =
    M'.face^[n%(r+1)] (M'.face^[(r+1)*(n / (r+1))] e₁):= by
    rw [← ita,← ita,Nat.add_comm]
   rw [jM,jJ] at jL;exact jL
  by_cases h0:n%(r+1)=0
  · rw [h0] at jK;simp at jK;exact he_ne jK
  · have hlt:n%(r+1) < r+1:=Nat.mod_lt n (by omega)
    rw [jq (n%(r+1)) (by omega) (by omega)] at jK
    exact he₂ (jK ▸ qad M.D M.face M.qbv (n%(r+1)) jB)
 have he2':2≤ M'.numE:= by
  have hne:=hg.1.1;obtain ⟨d₀,hd₀⟩:=hne;have hD2:2≤ M.D.card:= by
   have jO:({d₀,M.rev d₀}:Finset α)⊆M.D:= by
    intro z hz;simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hd₀
    · exact M.rev_mem d₀ hd₀
   calc 2=({d₀,M.rev d₀}:Finset α).card:=(card_pair (M.rev_nfp d₀ hd₀).symm).symm
    _≤ M.D.card:=card_le_card jO
  have:=M.card_even
  omega
 obtain ⟨h1',h2',hF'⟩:=M'.qaT e₁ ja hconn' he2' hdiff';have hF:M.numF+1=M'.numF:= by
  have heq:(M'.qbw e₁ ja h1' h2').numF=M.numF:=jr;omega
 exact ⟨⟨hconn',by have:=hg.2;omega⟩,hV,hF,hE⟩
def CMap.qbD (M:CMap α):Prop :=
 (∀ d∈M.D,¬ qaD M.rot d (M.rev d)) ∧
 (∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂→ qaD M.rot (M.rev d₁) (M.rev d₂)→ d₁=d₂)
open Classical in
lemma CMap.qbi (M:CMap α) (hg:M.qbJ) (hsimp:M.qbD) (he2:2≤ M.numE) :
 M.numE+6≤ 3*M.numV:= by
 have ja:=qaj M.D M.rot M.qbz;have jb:=qaj M.D M.face M.qbv;have jc:∀ d∈M.D,3≤ (qau M.D M.face d).card:= by
  intro d hd;have jd:M.face d∈M.D:=M.qbv.1 d hd;have je:M.face (M.face d)∈M.D:=M.qbv.1 _ jd;have jf:M.face d≠d:= by
   intro h;exact hsimp.1 d hd (ja.2.1 (M.rev d) (M.rev_mem d hd) d hd ⟨1,h⟩)
  have jg:M.face (M.face d)≠d:= by
   intro h;let d':=M.face d;have h1o:qaD M.rot d (M.rev d') :=
    ja.2.1 (M.rev d') (M.rev_mem d' jd) d hd ⟨1,h⟩
   have h2o:qaD M.rot (M.rev d) (M.rev (M.rev d')):= by
    rw [M.rev_inv d' jd];exact ⟨1,rfl⟩
   have heq_dd':d=M.rev d':=hsimp.2 d hd (M.rev d') (M.rev_mem d' jd) h1o h2o;have ji:d'=M.rev d:= by rw [heq_dd',M.rev_inv d' jd]
   have jj:M.rot (M.rev d)=M.rev d:=ji;have jk:M.rot d=d:= by
    have:M.face (M.face d)=M.rot d:= by
     change M.rot (M.rev d')=M.rot d;rw [← heq_dd']
    exact this.symm.trans h
   have jl:∀ x,M.qbG d x→ x=d∨x=M.rev d:= by
    intro x hx
    induction hx with
    | refl=>exact Or.inl rfl
    | tail _ hstep ih =>
     rcases ih with rfl | rfl
     · rcases hstep with rfl | rfl
       · exact Or.inl jk
       · exact Or.inr rfl
     · rcases hstep with rfl | rfl
       · exact Or.inr jj
       · exact Or.inl (M.rev_inv d hd)
   have jm:M.D⊆({d,M.rev d}:Finset α):= fun x hx=> by
    simp only [mem_insert,mem_singleton];exact jl x (hg.1.2 d hd x hx)
   have hc:=card_le_card jm;have jn:({d,M.rev d}:Finset α).card≤ 2:=Finset.card_le_two;have hev:=M.card_even;omega
  have jo:M.face (M.face d)≠M.face d:= by
   intro h;exact jf (M.qbv.2 jd hd h)
  have jm:({d,M.face d,M.face (M.face d)}:Finset α)⊆qau M.D M.face d:= by
   intro z hz;simp only [mem_insert,mem_singleton] at hz
   rcases hz with hz | hz | hz
   · rw [hz];exact mf2 ⟨hd,jb.1 d hd⟩
   · rw [hz];exact mf2 ⟨jd,⟨1,rfl⟩⟩
   · rw [hz];exact mf2 ⟨je,⟨2,rfl⟩⟩
  have jp:({d,M.face d,M.face (M.face d)}:Finset α).card=3:= by
   rw [card_insert_of_notMem,card_pair jo.symm];simp only [mem_insert,mem_singleton,not_or];exact ⟨jf.symm,jg.symm⟩
  calc 3=({d,M.face d,M.face (M.face d)}:Finset α).card:=jp.symm
   _≤ (qau M.D M.face d).card:=card_le_card jm
 have jq:(M.D.image (qau M.D M.face)).biUnion id=M.D:= by
  ext x;simp only [mem_biUnion,mem_image,id_eq];constructor
  · rintro ⟨C,⟨y,hy,rfl⟩,hxC⟩;exact (mf1 hxC).1
  · intro hx;exact ⟨qau M.D M.face x,⟨x,hx,rfl⟩,mf2 ⟨hx,jb.1 x hx⟩⟩
 have jr:((M.D.image (qau M.D M.face)):Set (Finset α)).PairwiseDisjoint id:= by
  intro C₁ h1 C₂ h2 hne;simp only [Finset.mem_coe,mem_image] at h1 h2;obtain ⟨x₁,hx₁,rfl⟩:=h1;obtain ⟨x₂,hx₂,rfl⟩:=h2;rw [Function.onFun,id_eq,id_eq,disjoint_left];intro z hz1 hz2;have h1z:=(mf1 hz1).2;have h2z:=(mf1 hz2).2;have hzD:=(mf1 hz1).1;exact hne ((qE M.D M.face M.qbv hx₁ hx₂).mpr
   (jb.2.2 x₁ hx₁ z hzD x₂ hx₂ h1z (jb.2.1 x₂ hx₂ z hzD h2z)))
 have js:∑ C∈M.D.image (qau M.D M.face),C.card=M.D.card:= by
  have hcb:((M.D.image (qau M.D M.face)).biUnion id).card =
   ∑ C∈M.D.image (qau M.D M.face),C.card:=card_biUnion jr
  rw [← hcb,jq]
 have jt:3*M.numF≤ M.D.card:= by
  rw [← js]
  calc 3*M.numF=∑ _C∈M.D.image (qau M.D M.face),3:= by
         dsimp only [CMap.numF,qaw];rw [sum_const,smul_eq_mul,mul_comm]
   _≤ ∑ C∈M.D.image (qau M.D M.face),C.card:= by
      refine sum_le_sum fun C hC=>?_
      obtain ⟨d,hd,rfl⟩:=mi1 hC;exact jc d hd
 have hev:=M.card_even;have hg2:=hg.2;omega
def CMap.qbH (M:CMap α) (u e₁ e₂:α)
 (hu:u∈M.D) (he₁:e₁∉M.D) (he₂:e₂∉M.D) (he_ne:e₁≠e₂):CMap α where
 D:=insert e₂ (insert e₁ M.D)
 rev:= fun x=>if x=e₁ then e₂ else if x=e₂ then e₁ else M.rev x
 rot:= fun x =>
  if x=u then e₁
  else if x=e₁ then M.rot u
  else if x=e₂ then e₂
  else M.rot x
 rev_mem:= fun x hx=> by
  simp only [mem_insert] at hx ⊢
  rcases hx with hx | hx | hxD
  · rw [hx];simp only [he_ne.symm,↓reduceIte];exact Or.inr (Or.inl trivial)
  · rw [hx];simp only [↓reduceIte];exact Or.inl trivial
  · have h1:x≠e₁:= fun h=>he₁ (h ▸ hxD);have h2:x≠e₂:= fun h=>he₂ (h ▸ hxD);simp only [h1,h2,↓reduceIte];exact Or.inr (Or.inr (M.rev_mem x hxD))
 rot_mem:= fun x hx=> by
  simp only [mem_insert] at hx ⊢
  rcases hx with hx | hx | hxD
  · rw [hx];have h1:e₂≠u:= fun h=>he₂ (h ▸ hu);simp only [h1,he_ne.symm,↓reduceIte];exact Or.inl trivial
  · rw [hx];have h1:e₁≠u:= fun h=>he₁ (h ▸ hu);simp only [h1,↓reduceIte];exact Or.inr (Or.inr (M.rot_mem u hu))
  · by_cases hxu:x=u
    · rw [hxu];simp only [↓reduceIte];exact Or.inr (Or.inl trivial)
    · have h1:x≠e₁:= fun h=>he₁ (h ▸ hxD);have h2:x≠e₂:= fun h=>he₂ (h ▸ hxD);simp only [hxu,h1,h2,↓reduceIte];exact Or.inr (Or.inr (M.rot_mem x hxD))
 rev_inv:= fun x hx=> by
  simp only [mem_insert] at hx
  rcases hx with hx | hx | hxD
  · rw [hx];simp only [he_ne.symm,↓reduceIte]
  · rw [hx];simp only [↓reduceIte,he_ne.symm]
  · have h1:x≠e₁:= fun h=>he₁ (h ▸ hxD);have h2:x≠e₂:= fun h=>he₂ (h ▸ hxD);have hr1:M.rev x≠e₁:= fun h=>he₁ (h ▸ M.rev_mem x hxD);have hr2:M.rev x≠e₂:= fun h=>he₂ (h ▸ M.rev_mem x hxD);simp only [h1,h2,hr1,hr2,↓reduceIte,M.rev_inv x hxD]
 rev_nfp:= fun x hx=> by
  simp only [mem_insert] at hx
  rcases hx with hx | hx | hxD
  · rw [hx];simp only [he_ne.symm,↓reduceIte];exact he_ne
  · rw [hx];simp only [↓reduceIte];exact he_ne.symm
  · have h1:x≠e₁:= fun h=>he₁ (h ▸ hxD);have h2:x≠e₂:= fun h=>he₂ (h ▸ hxD);simp only [h1,h2,↓reduceIte];exact M.rev_nfp x hxD
 rot_inj:= fun x hx y hy hxy=> by
  have hmem_D:∀ z∈M.D,z≠e₁∧z≠e₂:= fun z hz=>⟨fun h=>he₁ (h ▸ hz),fun h=>he₂ (h ▸ hz)⟩;have hrot_ne:∀ z∈M.D,M.rot z≠e₁∧M.rot z≠e₂:= fun z hz=>hmem_D _ (M.rot_mem z hz);let f:α→ α:= fun z =>
   if z=u then e₁ else if z=e₁ then M.rot u else if z=e₂ then e₂ else M.rot z
  change f x=f y at hxy;have hfu:f u=e₁:= by dsimp only [f];simp
  have ja:f e₁=M.rot u:= by dsimp only [f];simp only [(hmem_D u hu).1.symm,↓reduceIte]
  have jb:f e₂=e₂:= by dsimp only [f];simp only [(hmem_D u hu).2.symm,he_ne.symm,↓reduceIte]
  have jc:∀ z∈M.D,z≠u→ f z=M.rot z:= by
   intro z hz h1;dsimp only [f];simp only [h1,(hmem_D z hz).1,(hmem_D z hz).2,↓reduceIte]
  have jd:∀ z,z∈insert e₂ (insert e₁ M.D) →
   (z=u∧f z=e₁)∨(z=e₁∧f z=M.rot u)∨(z=e₂∧f z=e₂) ∨
   (z∈M.D∧z≠u∧f z=M.rot z):= by
   intro z hz;simp only [mem_insert] at hz
   rcases hz with hz | hz | hzD
   · exact Or.inr (Or.inr (Or.inl ⟨hz,hz ▸ jb⟩))
   · exact Or.inr (Or.inl ⟨hz,hz ▸ ja⟩)
   · by_cases h1:z=u
     · exact Or.inl ⟨h1,h1 ▸ hfu⟩
     · exact Or.inr (Or.inr (Or.inr ⟨hzD,h1,jc z hzD h1⟩))
  have hfx:=jd x hx;have hfy:=jd y hy
  rcases hfx with ⟨hx_e,hx_eq⟩ | ⟨hx_e,hx_eq⟩ | ⟨hx_e,hx_eq⟩ | ⟨hxD,hx1,hx_eq⟩ <;>
  rcases hfy with ⟨hy_e,hy_eq⟩ | ⟨hy_e,hy_eq⟩ | ⟨hy_e,hy_eq⟩ | ⟨hyD,hy1,hy_eq⟩ <;>
  replace hxy:=hx_eq.symm.trans (hxy.trans hy_eq)
  · exact hx_e.trans hy_e.symm
  · exact ab hxy.symm (hrot_ne u hu).1
  · exact ab hxy he_ne
  · exact ab hxy.symm (hrot_ne y hyD).1
  · exact ab hxy (hrot_ne u hu).1
  · exact hx_e.trans hy_e.symm
  · exact ab hxy (hrot_ne u hu).2
  · exact ab (M.rot_inj hu hyD hxy).symm hy1
  · exact ab hxy.symm he_ne
  · exact ab hxy.symm (hrot_ne u hu).2
  · exact hx_e.trans hy_e.symm
  · exact ab hxy.symm (hrot_ne y hyD).2
  · exact ab hxy (hrot_ne x hxD).1
  · exact ab (M.rot_inj hxD hu hxy) hx1
  · exact ab hxy (hrot_ne x hxD).2
  · exact M.rot_inj hxD hyD hxy
open Classical in
lemma CMap.qbm (M:CMap α) (u e₁ e₂:α)
 (hu:u∈M.D) (he₁:e₁∉M.D) (he₂:e₂∉M.D) (he_ne:e₁≠e₂)
 (hg:M.qbJ) :
 let M':=M.qbH u e₁ e₂ hu he₁ he₂ he_ne
 M'.qbJ∧M.numV+1=M'.numV∧M'.numF=M.numF∧M.numE+1=M'.numE ∧
 qaD M'.face (M.rev u) e₂ ∧
 ∀ d∈M.D,qaD M.face (M.rev u) d→ qaD M'.face e₂ d:= by
 intro M';have ja:e₁∈M'.D:= by
  dsimp only [M',CMap.qbH];exact miom (mem_insert_self e₁ M.D)
 have jb:e₂∈M'.D:= by
  dsimp only [M',CMap.qbH];exact mem_insert_self e₂ _
 have jc:M'.rev e₁=e₂:= by dsimp only [M',CMap.qbH];simp
 have jd:M'.rev e₂=e₁:= by dsimp only [M',CMap.qbH];simp only [he_ne.symm,↓reduceIte]
 have je:M'.rot u=e₁:= by dsimp only [M',CMap.qbH];simp
 have jf:M'.rot e₁=M.rot u:= by
  dsimp only [M',CMap.qbH];have:e₁≠u:= fun h=>he₁ (h ▸ hu);simp only [this,↓reduceIte]
 have jg:M'.rot e₂=e₂:= by
  dsimp only [M',CMap.qbH];have:e₂≠u:= fun h=>he₂ (h ▸ hu);simp only [this,he_ne.symm,↓reduceIte]
 have jh:M'.face e₁=e₂:= by dsimp only [CMap.face];rw [jc,jg]
 have ji:M'.face e₂=M.rot u:= by dsimp only [CMap.face];rw [jd,jf]
 have jj:M.rev u∈M.D:=M.rev_mem u hu;have jk:M'.face (M.rev u)=e₁:= by
  dsimp only [CMap.face];have h1:M.rev u≠e₁:= fun h=>he₁ (h ▸ jj);have h2:M.rev u≠e₂:= fun h=>he₂ (h ▸ jj);have hrv:M'.rev (M.rev u)=u:= by dsimp only [M',CMap.qbH];simp only [h1,h2,↓reduceIte,M.rev_inv u hu]
  rw [hrv,je]
 have jl:∀ x∈M.D,x≠M.rev u→ M'.face x=M.face x:= by
  intro x hx hne;dsimp only [CMap.face];have h1:x≠e₁:= fun h=>he₁ (h ▸ hx);have h2:x≠e₂:= fun h=>he₂ (h ▸ hx);have hrv:M'.rev x=M.rev x:= by dsimp only [M',CMap.qbH];simp only [h1,h2,↓reduceIte]
  rw [hrv];have hrD:M.rev x∈M.D:=M.rev_mem x hx;have hr1:M.rev x≠e₁:= fun h=>he₁ (h ▸ hrD);have hr2:M.rev x≠e₂:= fun h=>he₂ (h ▸ hrD);have hru:M.rev x≠u:= fun h=>hne (by rw [← M.rev_inv x hx,h])
  dsimp only [M',CMap.qbH];simp only [hru,hr1,hr2,↓reduceIte]
 have h1:M'.face e₁≠e₁:= by rw [jh];exact he_ne.symm
 have h2:qaB M'.face e₁ (M'.rev e₁)≠M'.rev e₁:= by
  rw [jc];dsimp only [qaB];rw [ji];have jm:M.rot u≠e₁:= fun h=>he₁ (h ▸ M.rot_mem u hu);have jn:M.rot u≠e₂:= fun h=>he₂ (h ▸ M.rot_mem u hu);simp only [jm,↓reduceIte];exact jn
 have hconn':M'.qbK:= by
  have jp:∀ x∈M.D,∀ y,M.qbG x y→ M'.qbG x y:= by
   intro x hx y hxy
   induction hxy with
   | refl=>exact ReflTransGen.refl
   | @tail a b hxa hstep ih =>
    have haD:a∈M.D:=M.qbt hx hxa;have ha1:a≠e₁:= fun h=>he₁ (h ▸ haD);have ha2:a≠e₂:= fun h=>he₂ (h ▸ haD)
    rcases hstep with rfl | rfl
    · by_cases hau:a=u
      · rw [hau] at ih ⊢;exact rtr ih
         (rtr (rsg (Or.inl je))
          (rsg (Or.inl jf)))
      · have s:M'.rot a=M.rot a:= by dsimp only [M',CMap.qbH];simp only [hau,ha1,ha2,↓reduceIte]
        exact rtl ih (Or.inl s)
    · have s:M'.rev a=M.rev a:= by dsimp only [M',CMap.qbH];simp only [ha1,ha2,↓reduceIte]
      exact rtl ih (Or.inr s)
  have jq:M'.qbG u e₁:=rsg (Or.inl je);have jr:M'.qbG e₁ e₂:=rsg (Or.inr jc);have js:∀ x∈M'.D,M'.qbG u x:= by
   intro x hx;simp only [M',CMap.qbH,mem_insert] at hx
   rcases hx with rfl | rfl | hxD
   · exact rtr jq jr
   · exact jq
   · exact jp u hu x (hg.1.2 u hu x hxD)
  refine ⟨⟨e₁,ja⟩,fun a ha b hb=>?_⟩
  exact rtr
   (M'.qbq (by dsimp only [M',CMap.qbH];exact miom (miom hu)) (js a ha))
   (js b hb)
 have jt:¬ qaD M'.rot e₁ (M'.rev e₁):= by
  rw [jc];have ju:∀ n:ℕ,M'.rot^[n] e₁≠e₂:= by
   have jn:∀ z∈insert e₁ M.D,M'.rot z∈insert e₁ M.D:= by
    intro z hz;simp only [mem_insert] at hz ⊢
    rcases hz with hz | hzD
    · rw [hz,jf];exact Or.inr (M.rot_mem u hu)
    · by_cases hzu:z=u
      · rw [hzu,je];exact Or.inl rfl
      · have h1':z≠e₁:= fun h=>he₁ (h ▸ hzD);have h2':z≠e₂:= fun h=>he₂ (h ▸ hzD);have hr:M'.rot z=M.rot z:= by dsimp only [M',CMap.qbH];simp only [hzu,h1',h2',↓reduceIte]
        rw [hr];exact Or.inr (M.rot_mem z hzD)
   intro n;have jv:M'.rot^[n] e₁∈insert e₁ M.D:= by
    induction n with
    | zero=>exact mem_insert_self e₁ M.D
    | succ k ih=>rw [its'];exact jn _ ih
   intro h;rw [h] at jv;simp only [mem_insert] at jv
   rcases jv with h' | h'
   · exact he_ne h'.symm
   · exact he₂ h'
  rintro ⟨n,hn⟩;exact ju n hn
 have hcard':M'.D.card=M.D.card+2:= by
  dsimp only [M',CMap.qbH];have jx:e₂∉insert e₁ M.D:= by
   simp only [mem_insert,not_or];exact ⟨he_ne.symm,he₂⟩
  rw [card_insert_of_notMem jx,card_insert_of_notMem he₁]
 have he2':2≤ M'.numE:= by
  have hD2:2≤ M.D.card:= by
   have jz:({u,M.rev u}:Finset α)⊆M.D:= by
    intro z hz;simp only [mem_insert,mem_singleton] at hz
    rcases hz with hz | hz
    · rw [hz];exact hu
    · rw [hz];exact M.rev_mem u hu
   calc 2=({u,M.rev u}:Finset α).card:=(card_pair (M.rev_nfp u hu).symm).symm
    _≤ M.D.card:=card_le_card jz
  have:=M'.card_even;omega
 obtain ⟨h1',h2',_,hV',hF',hE'⟩:=M'.qaZ e₁ ja hconn' he2' jt;let M'':=M'.qbp e₁ ja h1' h2';have jA:M''.D=M.D:= by
  dsimp only [M'',CMap.qbp,CMap.dual,CMap.qbw];rw [jc];dsimp only [M',CMap.qbH];ext x;simp only [mem_erase,mem_insert];constructor
  · rintro ⟨hx2,hx1,rfl | rfl | hxD⟩
    · exact ab rfl hx2
    · exact ab rfl hx1
    · exact hxD
  · intro hxD;exact ⟨fun h=>he₂ (h ▸ hxD),fun h=>he₁ (h ▸ hxD),Or.inr (Or.inr hxD)⟩
 have jB:∀ x∈M.D,M''.face x=M.face x:= by
  intro x hx;have hx'':x∈M''.D:=jA.symm ▸ hx;have jD:M''.face x=(M'.dual.qbw e₁ ja h1' h2').rot x :=
   (M'.dual.qbw e₁ ja h1' h2').qbr hx''
  rw [jD];dsimp only [CMap.qbw,CMap.dual,qaB];rw [jc]
  by_cases hxru:x=M.rev u
  · rw [hxru];have jm:M.rot u≠e₁:= fun h=>he₁ (h ▸ M.rot_mem u hu);simp only [jk,↓reduceIte,jh,ji,jm];dsimp only [CMap.face];rw [M.rev_inv u hu]
  · have jm:M.face x≠e₁:= fun h=>he₁ (h ▸ M.qbv.1 x hx);have jn:M.face x≠e₂:= fun h=>he₂ (h ▸ M.qbv.1 x hx);simp only [jl x hx hxru,jm,jn,↓reduceIte]
 have jE:∀ x∈M.D,M''.rot x=M.rot x:= by
  intro x hx;have jF:M.rev x∈M.D:=M.rev_mem x hx;have jG:M''.rev (M.rev x)=x:= by
   dsimp only [M'',CMap.qbp,CMap.dual,CMap.qbw,M',CMap.qbH];have h1':M.rev x≠e₁:= fun h=>he₁ (h ▸ jF);have h2':M.rev x≠e₂:= fun h=>he₂ (h ▸ jF);simp only [h1',h2',↓reduceIte,M.rev_inv x hx]
  have h1'':M''.face (M.rev x)=M''.rot x:= by
   dsimp only [CMap.face];rw [jG]
  have h2'':M.face (M.rev x)=M.rot x:= by
   dsimp only [CMap.face];rw [M.rev_inv x hx]
  rw [← h1'',← h2''];exact jB _ jF
 have jJ:M''.numV=M.numV:= by
  dsimp only [CMap.numV,qaw];rw [jA];congr 1
  refine image_congr fun x hx=>?_
  ext y;simp only [qau,mem_filter];refine and_congr_right fun _=>?_;have jK:∀ n:ℕ,∀ z∈M.D,M''.rot^[n] z=M.rot^[n] z:= by
   intro n;induction n with
   | zero=>intro _ _;rfl
   | succ k ih=>intro z hz;rw [its,its,jE z hz];exact ih _ (M.rot_mem z hz)
  exact ⟨fun ⟨n,h⟩=>⟨n,(jK n x hx).symm.trans h⟩,fun ⟨n,h⟩=>⟨n,(jK n x hx).trans h⟩⟩
 have jL:M''.numF=M.numF:= by
  dsimp only [CMap.numF,qaw];rw [jA];congr 1
  refine image_congr fun x hx=>?_
  ext y;simp only [qau,mem_filter];refine and_congr_right fun _=>?_;have jK:∀ n:ℕ,∀ z∈M.D,M''.face^[n] z=M.face^[n] z:= by
   intro n;induction n with
   | zero=>intro _ _;rfl
   | succ k ih=>intro z hz;rw [its,its,jB z hz];exact ih _ (M.qbv.1 z hz)
  exact ⟨fun ⟨n,h⟩=>⟨n,(jK n x hx).symm.trans h⟩,fun ⟨n,h⟩=>⟨n,(jK n x hx).trans h⟩⟩
 have jM:M''.numE=M.numE:= by dsimp only [CMap.numE];rw [jA]
 have jN:M.numV+1=M'.numV:= by have:M''.numV+1=M'.numV:=hV';omega
 have jO:M'.numF=M.numF:= by have:M''.numF=M'.numF:=hF';omega
 have jP:M.numE+1=M'.numE:= by have:M''.numE+1=M'.numE:=hE';omega
 have jQ:qaD M'.face (M.rev u) e₂:=⟨2,by simp [its,jk,jh]⟩
 have heqF':=qaj M'.D M'.face M'.qbv;have jS:∀ d∈M.D,qaD M.face (M.rev u) d→ qaD M'.face e₂ d:= by
  intro d hd ⟨n,hn⟩;have jT:∀ x∈M.D,qaD M'.face x (M.face x):= by
   intro x hx
   by_cases hxru:x=M.rev u
   · rw [hxru]
     refine ⟨3,?_⟩
     simp only [its,Function.iterate_zero,id_eq,jk,jh,ji];dsimp only [CMap.face];rw [M.rev_inv u hu]
   · exact ⟨1,by rw [iterate_one];exact jl x hx hxru⟩
  have jU:∀ m:ℕ,qaD M'.face (M.rev u) (M.face^[m] (M.rev u)):= by
   intro m;induction m with
   | zero=>exact heqF'.1 _ (by dsimp only [M',CMap.qbH];exact miom (miom jj))
   | succ k ih =>
    rw [its'];have hkD:M.face^[k] (M.rev u)∈M.D:=qad M.D M.face M.qbv k jj;have hkD':M.face^[k] (M.rev u)∈M'.D:= by
     dsimp only [M',CMap.qbH];exact miom (miom hkD)
    have hksD':M.face (M.face^[k] (M.rev u))∈M'.D:= by
     dsimp only [M',CMap.qbH];exact miom (miom (M.qbv.1 _ hkD))
    exact heqF'.2.2 _ (by dsimp only [M',CMap.qbH];exact miom (miom jj))
     _ hkD' _ hksD' ih (jT _ hkD)
  have jX:qaD M'.face (M.rev u) d:=hn ▸ jU n;have hru_D':M.rev u∈M'.D:= by dsimp only [M',CMap.qbH];exact miom (miom jj)
  have hd_D':d∈M'.D:= by dsimp only [M',CMap.qbH];exact miom (miom hd)
  exact heqF'.2.2 e₂ jb (M.rev u) hru_D' d hd_D' (heqF'.2.1 _ hru_D' e₂ jb jQ) jX
 exact ⟨⟨hconn',by have:=hg.2;omega⟩,jN,jO,jP,jQ,jS⟩
end CombMapCore
section GridMap
def qaA (N:ℕ) (i j:Fin (N+1) × Fin (N+1)):Prop :=
 (i.1.val+1=j.1.val∧i.2=j.2)∨(i.2.val+1=j.2.val∧i.1=j.1)
def qaE (N:ℕ) (i j:Fin (N+1) × Fin (N+1)):Prop :=
 qaA N i j∨qaA N j i
lemma qai (N:ℕ) {i j:Fin (N+1) × Fin (N+1)} (h:qaE N i j) :
 qaE N j i:=h.symm
lemma qab (N:ℕ) (p q:Fin (N+1) × Fin (N+1)) :
 ReflTransGen (qaE N) p q:= by
 have ja:∀ x:Fin (N+1) × Fin (N+1),ReflTransGen (qaE N) x (⟨0,Nat.zero_lt_succ N⟩,⟨0,Nat.zero_lt_succ N⟩):= by
  intro ⟨⟨a,ha⟩,⟨b,hb⟩⟩;have hx:∀ m (hm:m < N+1),ReflTransGen (qaE N) (⟨m,hm⟩,⟨b,hb⟩) (⟨0,Nat.zero_lt_succ N⟩,⟨b,hb⟩):= by
   intro m;induction m with
   | zero=>intro _;exact ReflTransGen.refl
   | succ k ih =>
    intro hk;have h1:qaE N (⟨k+1,hk⟩,⟨b,hb⟩) (⟨k,by omega⟩,⟨b,hb⟩) :=
     Or.inr (Or.inl ⟨rfl,rfl⟩)
    exact ReflTransGen.head h1 (ih (by omega))
  have hy:∀ m (hm:m < N+1),ReflTransGen (qaE N) (⟨0,Nat.zero_lt_succ N⟩,⟨m,hm⟩) (⟨0,Nat.zero_lt_succ N⟩,⟨0,Nat.zero_lt_succ N⟩):= by
   intro m;induction m with
   | zero=>intro _;exact ReflTransGen.refl
   | succ k ih =>
    intro hk;have h1:qaE N (⟨0,Nat.zero_lt_succ N⟩,⟨k+1,hk⟩) (⟨0,Nat.zero_lt_succ N⟩,⟨k,by omega⟩) :=
     Or.inr (Or.inr ⟨rfl,rfl⟩)
    exact ReflTransGen.head h1 (ih (by omega))
  exact rtr (hx a ha) (hy b hb)
 have jb:∀ a b,ReflTransGen (qaE N) a b→ ReflTransGen (qaE N) b a:= by
  intro a b h;induction h with
  | refl=>exact ReflTransGen.refl
  | tail _ hstep ih=>exact ReflTransGen.head (qai N hstep) ih
 exact rtr (ja p) (jb _ _ (ja q))
open Classical in
lemma qaM {N c:ℕ} (hc:0 < c) (loc:Fin (N+1) × Fin (N+1)→ Option (Fin c))
 (hne:∀ a:Fin c,∃ p,loc p=some a)
 (hconn:∀ a p q,loc p=some a→ loc q=some a →
  ReflTransGen (fun i j=>qaE N i j∧loc i=some a∧loc j=some a) p q) :
 ∃ loc':Fin (N+1) × Fin (N+1)→ Fin c,
  (∀ p a,loc p=some a→ loc' p=a) ∧
  (∀ a:Fin c,∃ p,loc' p=a) ∧
  (∀ a p q,loc' p=a→ loc' q=a →
   ReflTransGen (fun i j=>qaE N i j∧loc' i=a∧loc' j=a) p q):= by
 suffices hgen:∀ m:ℕ,∀ f:Fin (N+1) × Fin (N+1)→ Option (Fin c),
  (univ.filter (fun p=>f p=none)).card=m →
  (∀ a:Fin c,∃ p,f p=some a) →
  (∀ a p q,f p=some a→ f q=some a →
   ReflTransGen (fun i j=>qaE N i j∧f i=some a∧f j=some a) p q) →
  ∃ loc':Fin (N+1) × Fin (N+1)→ Fin c,
   (∀ p a,f p=some a→ loc' p=a) ∧
   (∀ a:Fin c,∃ p,loc' p=a) ∧
   (∀ a p q,loc' p=a→ loc' q=a →
    ReflTransGen (fun i j=>qaE N i j∧loc' i=a∧loc' j=a) p q) by
  exact hgen _ loc rfl hne hconn
 intro m
 induction m with
 | zero =>
  intro f hm hne_f hconn_f;have ja:∀ p,f p≠none:= by
   intro p hp;have jb:p∈univ.filter (fun q=>f q=none):=mf2 ⟨mem_univ p,hp⟩;have jc:=card_pos.mpr ⟨p,jb⟩;omega
  have jd:∀ p,∃ a,f p=some a:= fun p=>Option.ne_none_iff_exists'.mp (ja p);let loc':Fin (N+1) × Fin (N+1)→ Fin c:= fun p=>Classical.choose (jd p);have je:∀ p,f p=some (loc' p):= fun p=>Classical.choose_spec (jd p)
  refine ⟨loc',?_,?_,?_⟩
  · intro p a hpa;have h1:=(je p).symm.trans hpa;exact Option.some.inj h1
  · intro a;obtain ⟨p,hp⟩:=hne_f a;exact ⟨p,Option.some.inj ((je p).symm.trans hp)⟩
  · intro a p q hp hq;have hfp:f p=some a:= by rw [je p,hp]
    have hfq:f q=some a:= by rw [je q,hq]
    have jf:=hconn_f a p q hfp hfq
    clear hq hfq
    induction jf with
    | refl=>exact ReflTransGen.refl
    | tail _ hs ihw =>
     exact rtl ihw
      ⟨hs.1,Option.some.inj ((je _).symm.trans hs.2.1),Option.some.inj ((je _).symm.trans hs.2.2)⟩
 | succ k ih =>
  intro f hm hne_f hconn_f;have jc:0 < (univ.filter (fun p=>f p=none)).card:= by omega
  obtain ⟨p0,hp0_mem⟩:=card_pos.mp jc;have hp0:f p0=none:=(mf1 hp0_mem).2;obtain ⟨q0,hq0⟩:=hne_f ⟨0,hc⟩;have jg:∃ p q,qaE N p q∧f p=none∧f q≠none:= by
   have jf:=qab N p0 q0;have jh:f q0≠none:= by rw [hq0];simp
   clear hq0
   induction jf with
   | refl=>exact ab hp0 jh
   | @tail u v _ huv ihw =>
    by_cases hu:f u=none
    · exact ⟨u,v,huv,hu,jh⟩
    · exact ihw hu
  obtain ⟨p,q,hpq,hfp,hfq_ne⟩:=jg;obtain ⟨a₀,ha₀⟩:=Option.ne_none_iff_exists'.mp hfq_ne;let f':Fin (N+1) × Fin (N+1)→ Option (Fin c):= fun x=>if x=p then some a₀ else f x
  have hcard':(univ.filter (fun x=>f' x=none)).card=k:= by
   have jj:univ.filter (fun x=>f' x=none)=(univ.filter (fun x=>f x=none)).erase p:= by
    ext x;simp only [mem_filter,mem_univ,true_and,mem_erase,f']
    by_cases hxp:x=p
    · rw [hxp];simp
    · simp [hxp]
   rw [jj,card_erase_of_mem (mf2 ⟨mem_univ p,hfp⟩)];omega
  have hne':∀ a:Fin c,∃ x,f' x=some a:= by
   intro a;obtain ⟨x,hx⟩:=hne_f a;have hxp:x≠p:= fun h=> by rw [h,hfp] at hx;simp at hx
   exact ⟨x,by dsimp only [f'];simp [hxp,hx]⟩
  have hconn':∀ a x y,f' x=some a→ f' y=some a →
   ReflTransGen (fun i j=>qaE N i j∧f' i=some a∧f' j=some a) x y:= by
   intro a x y hx hy;have jm:∀ u v,ReflTransGen (fun i j=>qaE N i j∧f i=some a∧f j=some a) u v →
    ReflTransGen (fun i j=>qaE N i j∧f' i=some a∧f' j=some a) u v:= by
    intro u v h
    induction h with
    | refl=>exact ReflTransGen.refl
    | @tail i j _ hij ihw =>
     have hip:i≠p:= fun he=> by rw [he,hfp] at hij;simp at hij
     have hjp:j≠p:= fun he=> by rw [he,hfp] at hij;simp at hij
     exact rtl ihw ⟨hij.1,by dsimp only [f'];simp [hip,hij.2.1],by dsimp only [f'];simp [hjp,hij.2.2]⟩
   have hqp:q≠p:= fun he=> by rw [he,hfp] at ha₀;simp at ha₀
   have hfp':f' p=some a₀:= by dsimp only [f'];simp
   have hfq':f' q=some a₀:= by dsimp only [f'];simp [hqp,ha₀]
   by_cases hxp:x=p <;> by_cases hyp:y=p
   · rw [hxp,hyp]
   · rw [hxp] at hx ⊢;have jp:a₀=a:= by dsimp only [f'] at hx;simp at hx;exact hx
     subst jp;have hfy:f y=some a₀:= by dsimp only [f'] at hy;simp [hyp] at hy;exact hy
     have s1:qaE N p q∧f' p=some a₀∧f' q=some a₀:=⟨hpq,hfp',hfq'⟩;exact ReflTransGen.head s1 (jm q y (hconn_f a₀ q y ha₀ hfy))
   · rw [hyp] at hy ⊢;have jp:a₀=a:= by dsimp only [f'] at hy;simp at hy;exact hy
     subst jp;have hfx:f x=some a₀:= by dsimp only [f'] at hx;simp [hxp] at hx;exact hx
     have s1:qaE N q p∧f' q=some a₀∧f' p=some a₀:=⟨qai N hpq,hfq',hfp'⟩;exact rtl (jm x q (hconn_f a₀ x q hfx ha₀)) s1
   · have hfx:f x=some a:= by dsimp only [f'] at hx;simp [hxp] at hx;exact hx
     have hfy:f y=some a:= by dsimp only [f'] at hy;simp [hyp] at hy;exact hy
     exact jm x y (hconn_f a x y hfx hfy)
  obtain ⟨loc',hpres',hne_l,hconn_l⟩:=ih f' hcard' hne' hconn'
  refine ⟨loc',fun x a hfx=>?_,hne_l,hconn_l⟩
  have hxp:x≠p:= fun he=> by rw [he,hfp] at hfx;simp at hfx
  exact hpres' x a (by dsimp only [f'];simp [hxp,hfx])
abbrev qaz (N:ℕ):=(Fin (N+1) × Fin (N+1)) × Fin 4
def qax (N:ℕ) (d:qaz N):Bool :=
 match d.2.val with
 | 0=>decide (d.1.1.val < N)
 | 1=>decide (d.1.2.val < N)
 | 2=>decide (0 < d.1.1.val)
 | _=>decide (0 < d.1.2.val)
def qaG (dir:Fin 4):Fin 4:=⟨(dir.val+1)%4,nml (by omega)⟩
def qaJ (dir:Fin 4):Fin 4:=⟨(dir.val+3)%4,nml (by omega)⟩
def qaL (N:ℕ) (d:qaz N):qaz N :=
 if h0:d.2.val=0 then
  if hx:d.1.1.val < N then ((⟨d.1.1.val+1,by omega⟩,d.1.2),2) else d
 else if h1:d.2.val=1 then
  if hy:d.1.2.val < N then ((d.1.1,⟨d.1.2.val+1,by omega⟩),3) else d
 else if h2:d.2.val=2 then
  if hx:0 < d.1.1.val then ((⟨d.1.1.val - 1,by omega⟩,d.1.2),0) else d
 else
  if hy:0 < d.1.2.val then ((d.1.1,⟨d.1.2.val - 1,by omega⟩),1) else d
def qaN (N:ℕ) (d:qaz N):qaz N :=
 let d1:=(d.1,qaG d.2);let d2:=(d.1,qaG (qaG d.2));let d3:=(d.1,qaG (qaG (qaG d.2)))
 if qax N d1 then d1
 else if qax N d2 then d2
 else if qax N d3 then d3
 else d
def qat (N:ℕ) (d:qaz N):qaz N :=
 let d1:=(d.1,qaJ d.2);let d2:=(d.1,qaJ (qaJ d.2));let d3:=(d.1,qaJ (qaJ (qaJ d.2)))
 if qax N d1 then d1
 else if qax N d2 then d2
 else if qax N d3 then d3
 else d
lemma qD (N:ℕ) (d:qaz N) (hd:qax N d=true) :
 qat N (qaN N d)=d:= by
 rcases d with ⟨p,⟨dv,hdv⟩⟩
 dsimp only [qaN,qat,qaG,qaJ];have hv0:qax N (p,⟨0,by omega⟩)=qax N (p,0):=rfl
 have hv1:qax N (p,⟨1,by omega⟩)=qax N (p,1):=rfl
 have hv2:qax N (p,⟨2,by omega⟩)=qax N (p,2):=rfl
 have hv3:qax N (p,⟨3,by omega⟩)=qax N (p,3):=rfl
 interval_cases dv
 · have h0:qax N (p,0)=true:=hd
   cases h1:qax N (p,1) <;> cases h2:qax N (p,2) <;> cases h3:qax N (p,3) <;>
    simp [h0,h1,h2,h3]
 · have h1:qax N (p,1)=true:=hd
   cases h0:qax N (p,0) <;> cases h2:qax N (p,2) <;> cases h3:qax N (p,3) <;>
    simp [h0,h1,h2,h3]
 · have h2:qax N (p,2)=true:=hd
   cases h0:qax N (p,0) <;> cases h1:qax N (p,1) <;> cases h3:qax N (p,3) <;>
    simp [h0,h1,h2,h3]
 · have h3:qax N (p,3)=true:=hd
   cases h0:qax N (p,0) <;> cases h1:qax N (p,1) <;> cases h2:qax N (p,2) <;>
    simp [h0,h1,h2,h3]
def qaH (N:ℕ):CMap (qaz N) where
 D:=univ.filter (fun d=>qax N d=true)
 rev:=qaL N
 rot:=qaN N
 rev_mem:= fun d hd=> by
  have hv:qax N d=true:=(mf1 hd).2
  refine mf2 ⟨mv _,?_⟩
  rcases d with ⟨⟨x,y⟩,⟨dv,hdv⟩⟩
  interval_cases dv <;> simp only [qax,qaL] at hv ⊢
  · have hx:x.val < N:= by simpa using hv
    simp [hx]
  · have hy:y.val < N:= by simpa using hv
    simp [hy]
  · have hx:0 < x.val:= by simpa using hv
    simp [hx];omega
  · have hy:0 < y.val:= by simpa using hv
    simp [hy];omega
 rot_mem:= fun d hd=> by
  have hv:qax N d=true:=(mf1 hd).2
  refine mf2 ⟨mv _,?_⟩
  dsimp only [qaN]
  split_ifs with h1 h2 h3
  · exact h1
  · exact h2
  · exact h3
  · exact hv
 rev_inv:= fun d hd=> by
  have hv:qax N d=true:=(mf1 hd).2
  rcases d with ⟨⟨x,y⟩,⟨dv,hdv⟩⟩
  interval_cases dv
  · have hx:x.val < N:= by simpa [qax] using hv
    have h1:qaL N ((x,y),⟨0,hdv⟩)=((⟨x.val+1,by omega⟩,y),2):= by simp [qaL,hx]
    rw [h1];simp only [qaL,Fin.val_two,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,↓reduceDIte,Nat.zero_lt_succ];ext <;> simp
  · have hy:y.val < N:= by simpa [qax] using hv
    have h1:qaL N ((x,y),⟨1,hdv⟩)=((x,⟨y.val+1,by omega⟩),3):= by simp [qaL,hy]
    rw [h1];simp only [qaL,Nat.zero_lt_succ,↓reduceDIte];ext <;> simp
  · have hx:0 < x.val:= by simpa [qax] using hv
    have hxm:x.val - 1 < N:= by omega
    have h1:qaL N ((x,y),⟨2,hdv⟩)=((⟨x.val - 1,by omega⟩,y),0):= by simp [qaL,hx]
    rw [h1];simp only [qaL,Fin.val_zero,↓reduceDIte,hxm];ext <;> simp [Nat.sub_add_cancel hx]
  · have hy:0 < y.val:= by simpa [qax] using hv
    have hym:y.val - 1 < N:= by omega
    have h1:qaL N ((x,y),⟨3,hdv⟩)=((x,⟨y.val - 1,by omega⟩),1):= by simp [qaL,hy]
    rw [h1];simp only [qaL,Fin.val_one,one_ne_zero,↓reduceDIte,hym];ext <;> simp [Nat.sub_add_cancel hy]
 rev_nfp:= fun d hd=> by
  have hv:qax N d=true:=(mf1 hd).2
  rcases d with ⟨⟨x,y⟩,⟨dv,hdv⟩⟩
  interval_cases dv <;> simp only [qax,qaL] at hv ⊢
  · have hx:x.val < N:= by simpa using hv
    simp only [hx,↓reduceDIte];intro h;have:=cA (fun z:qaz N=>z.2.val) h;simp at this
  · have hy:y.val < N:= by simpa using hv
    simp only [hy,↓reduceDIte];intro h;have:=cA (fun z:qaz N=>z.2.val) h;simp at this
  · have hx:0 < x.val:= by simpa using hv
    simp only [hx,↓reduceDIte];intro h;have:=cA (fun z:qaz N=>z.2.val) h;simp at this
  · have hy:0 < y.val:= by simpa using hv
    simp only [hy,↓reduceDIte];intro h;have:=cA (fun z:qaz N=>z.2.val) h;simp at this
 rot_inj:= fun x hx y hy hxy=> by
  have hxv:qax N x=true:=(mf1 hx).2;have hyv:qax N y=true:=(mf1 hy).2;have h1:=qD N x hxv;have h2:=qD N y hyv;rw [← h1,← h2,hxy]
def qap (N:ℕ) (d:qaz N):(Fin N × Fin N) ⊕ Unit :=
 if h0:d.2.val=0 then
  if h:d.1.1.val < N∧0 < d.1.2.val then
   Sum.inl (⟨d.1.1.val,h.1⟩,⟨d.1.2.val - 1,by omega⟩)
  else Sum.inr ()
 else if h1:d.2.val=1 then
  if h:d.1.1.val < N∧d.1.2.val < N then
   Sum.inl (⟨d.1.1.val,h.1⟩,⟨d.1.2.val,h.2⟩)
  else Sum.inr ()
 else if h2:d.2.val=2 then
  if h:0 < d.1.1.val∧d.1.2.val < N then
   Sum.inl (⟨d.1.1.val - 1,by omega⟩,⟨d.1.2.val,h.2⟩)
  else Sum.inr ()
 else
  if h:0 < d.1.1.val∧0 < d.1.2.val then
   Sum.inl (⟨d.1.1.val - 1,by omega⟩,⟨d.1.2.val - 1,by omega⟩)
  else Sum.inr ()
lemma qr (N:ℕ) (hN:1≤ N) (d:qaz N) (hd:d∈(qaH N).D) :
 qap N ((qaH N).face d)=qap N d:= by
 have hv:qax N d=true:=(mf1 hd).2
 rcases d with ⟨⟨x,y⟩,⟨dv,hdv⟩⟩
 dsimp only [CMap.face,qaH]
 interval_cases dv
 · have hx:x.val < N:= by simpa [qax] using hv
   have ja:qaL N ((x,y),⟨0,by omega⟩)=((⟨x.val+1,by omega⟩,y),2):= by simp [qaL,hx]
   rw [ja]
   by_cases hy:0 < y.val
   · have jb:qaN N ((⟨x.val+1,by omega⟩,y),2)=((⟨x.val+1,by omega⟩,y),3):= by
      simp [qaN,qaG,qax,hy]
     rw [jb];simp [qap,hx,hy]
   · have hy0:y.val=0:= by omega
     by_cases hx1:x.val+1 < N
     · have jb:qaN N ((⟨x.val+1,by omega⟩,y),2)=((⟨x.val+1,by omega⟩,y),0):= by
        simp [qaN,qaG,qax,hy0,hx1]
       rw [jb];simp [qap,hy0]
     · have jb:qaN N ((⟨x.val+1,by omega⟩,y),2)=((⟨x.val+1,by omega⟩,y),1):= by
        simp [qaN,qaG,qax,hy0,hx1];omega
       rw [jb];simp [qap,hy0,hx1]
 · have hy:y.val < N:= by simpa [qax] using hv
   have ja:qaL N ((x,y),⟨1,by omega⟩)=((x,⟨y.val+1,by omega⟩),3):= by simp [qaL,hy]
   rw [ja]
   by_cases hx:x.val < N
   · have jb:qaN N ((x,⟨y.val+1,by omega⟩),3)=((x,⟨y.val+1,by omega⟩),0):= by
      simp [qaN,qaG,qax,hx]
     rw [jb];simp [qap,hx,hy]
   · have hxN:x.val=N:= by omega
     by_cases hy1:y.val+1 < N
     · have jb:qaN N ((x,⟨y.val+1,by omega⟩),3)=((x,⟨y.val+1,by omega⟩),1):= by
        simp [qaN,qaG,qax,hxN,hy1]
       rw [jb];simp [qap,hxN]
     · have jb:qaN N ((x,⟨y.val+1,by omega⟩),3)=((x,⟨y.val+1,by omega⟩),2):= by
        simp [qaN,qaG,qax,hxN,hy1];omega
       rw [jb];simp [qap,hxN,hy1]
 · have hx:0 < x.val:= by simpa [qax] using hv
   have ja:qaL N ((x,y),⟨2,by omega⟩)=((⟨x.val - 1,by omega⟩,y),0):= by simp [qaL,hx]
   rw [ja]
   by_cases hy:y.val < N
   · have jb:qaN N ((⟨x.val - 1,by omega⟩,y),0)=((⟨x.val - 1,by omega⟩,y),1):= by
      simp [qaN,qaG,qax,hy]
     rw [jb];have hxm:x.val - 1 < N:= by omega
     simp [qap,hx,hy,hxm]
   · have hyN:y.val=N:= by omega
     by_cases hx1:0 < x.val - 1
     · have jb:qaN N ((⟨x.val - 1,by omega⟩,y),0)=((⟨x.val - 1,by omega⟩,y),2):= by
        simp [qaN,qaG,qax,hyN,hx1]
       rw [jb];simp [qap,hyN]
     · have jb:qaN N ((⟨x.val - 1,by omega⟩,y),0)=((⟨x.val - 1,by omega⟩,y),3):= by
        simp [qaN,qaG,qax,hyN,hx1];omega
       rw [jb];have hx0:x.val - 1=0:= by omega
       simp [qap,hyN,hx0]
 · have hy:0 < y.val:= by simpa [qax] using hv
   have ja:qaL N ((x,y),⟨3,by omega⟩)=((x,⟨y.val - 1,by omega⟩),1):= by simp [qaL,hy]
   rw [ja]
   by_cases hx:0 < x.val
   · have jb:qaN N ((x,⟨y.val - 1,by omega⟩),1)=((x,⟨y.val - 1,by omega⟩),2):= by
      simp [qaN,qaG,qax,hx]
     rw [jb];have hym:y.val - 1 < N:= by omega
     simp [qap,hx,hy,hym]
   · have hx0:x.val=0:= by omega
     by_cases hy1:0 < y.val - 1
     · have jb:qaN N ((x,⟨y.val - 1,by omega⟩),1)=((x,⟨y.val - 1,by omega⟩),3):= by
        simp [qaN,qaG,qax,hx0,hy1]
       rw [jb];simp [qap,hx0]
     · have jb:qaN N ((x,⟨y.val - 1,by omega⟩),1)=((x,⟨y.val - 1,by omega⟩),0):= by
        simp [qaN,qaG,qax,hx0,hy1];omega
       rw [jb];have hy0:y.val - 1=0:= by omega
       simp [qap,hx0,hy0]
open Classical in
lemma qaa (N:ℕ) (hN:1≤ N):(qaH N).qbJ:= by
 let M:=qaH N;have ja:∀ d:qaz N,(M.rot d).1=d.1:= by
  intro d;dsimp only [M,qaH,qaN];split_ifs <;> rfl
 have jb:∀ p:Fin (N+1) × Fin (N+1),∀ dir₁ dir₂:Fin 4,
  qax N (p,dir₁)=true→ qax N (p,dir₂)=true →
  qaD M.rot (p,dir₁) (p,dir₂):= by
  intro p ⟨d1,hd1⟩ ⟨d2,hd2⟩ hv1 hv2;have jc:∀ k:ℕ,∀ dir:Fin 4,qax N (p,dir)=true →
   qax N (p,⟨(dir.val+k)%4,nml (by omega)⟩)=true →
   qaD M.rot (p,dir) (p,⟨(dir.val+k)%4,nml (by omega)⟩):= by
   have jd:=qaj M.D M.rot M.qbz;have je:∀ dir:Fin 4,qax N (p,dir)=true →
    ∃ t:ℕ,1≤ t∧t≤ 4 ∧
    M.rot (p,dir)=(p,⟨(dir.val+t)%4,nml (by omega)⟩) ∧
    ∀ j:ℕ,1≤ j→ j < t→ qax N (p,⟨(dir.val+j)%4,nml (by omega)⟩)=false:= by
    intro ⟨dv,hdv⟩ hv
    interval_cases dv <;> dsimp only [M,qaH,qaN,qaG]
    · cases h1:qax N (p,1)
      · cases h2:qax N (p,2)
        · cases h3:qax N (p,3)
          · exact ⟨4,by omega,by omega,by simp [h1,h2,h3],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
          · exact ⟨3,by omega,by omega,by simp [h1,h2,h3],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
        · exact ⟨2,by omega,by omega,by simp [h1,h2],fun j hj1 hj2=> by interval_cases j;exact h1⟩
      · exact ⟨1,by omega,by omega,by simp [h1],fun j hj1 hj2=> by omega⟩
    · cases h2:qax N (p,2)
      · cases h3:qax N (p,3)
        · cases h0:qax N (p,0)
          · exact ⟨4,by omega,by omega,by simp [h2,h3,h0],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
          · exact ⟨3,by omega,by omega,by simp [h2,h3,h0],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
        · exact ⟨2,by omega,by omega,by simp [h2,h3],fun j hj1 hj2=> by interval_cases j;exact h2⟩
      · exact ⟨1,by omega,by omega,by simp [h2],fun j hj1 hj2=> by omega⟩
    · cases h3:qax N (p,3)
      · cases h0:qax N (p,0)
        · cases h1:qax N (p,1)
          · exact ⟨4,by omega,by omega,by simp [h3,h0,h1],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
          · exact ⟨3,by omega,by omega,by simp [h3,h0,h1],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
        · exact ⟨2,by omega,by omega,by simp [h3,h0],fun j hj1 hj2=> by interval_cases j;exact h3⟩
      · exact ⟨1,by omega,by omega,by simp [h3],fun j hj1 hj2=> by omega⟩
    · cases h0:qax N (p,0)
      · cases h1:qax N (p,1)
        · cases h2:qax N (p,2)
          · exact ⟨4,by omega,by omega,by simp [h0,h1,h2],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
          · exact ⟨3,by omega,by omega,by simp [h0,h1,h2],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
        · exact ⟨2,by omega,by omega,by simp [h0,h1],fun j hj1 hj2=> by interval_cases j;exact h0⟩
      · exact ⟨1,by omega,by omega,by simp [h0],fun j hj1 hj2=> by omega⟩
   intro k
   induction k using Nat.strong_induction_on with
   | ind m ih =>
    intro dir hv1' hv2'
    by_cases hm0:m=0
    · subst hm0;have heq:(⟨(dir.val+0)%4,nml (by omega)⟩:Fin 4)=dir:= by
       ext;simp [nme dir.isLt]
      rw [heq];exact ⟨0,rfl⟩
    · obtain ⟨t,ht1,ht4,hrot_eq,hskip⟩:=je dir hv1';have hmt:t≤ m:= by
       by_contra hlt;push Not at hlt
       have jf:=hskip m (by omega) hlt
       rw [hv2'] at jf;exact Bool.noConfusion jf
      have jg:(p,⟨(dir.val+t)%4,nml (by omega)⟩)∈M.D:= by
       rw [← hrot_eq];exact M.rot_mem _ (mf2 ⟨mv _,hv1'⟩)
      have jh:qax N (p,⟨(dir.val+t)%4,nml (by omega)⟩)=true :=
       (mf1 jg).2
      have ji:((dir.val+t)%4+(m - t))%4=(dir.val+m)%4:= by omega
      have jj:(⟨((dir.val+t)%4+(m - t))%4,nml (by omega)⟩:Fin 4) =
       ⟨(dir.val+m)%4,nml (by omega)⟩:=Fin.ext ji
      have hv2'':qax N (p,⟨((dir.val+t)%4+(m - t))%4,nml (by omega)⟩)=true:= by
       rw [jj];exact hv2'
      have jl:=ih (m - t) (by omega) ⟨(dir.val+t)%4,nml (by omega)⟩ jh hv2''
      rw [jj] at jl;exact jd.2.2 _ (mf2 ⟨mv _,hv1'⟩) _ jg
       _ (mf2 ⟨mv _,hv2'⟩) ⟨1,hrot_eq⟩ jl
  let k:=(d2+4 - d1)%4;have jm:(⟨(d1+k)%4,nml (by omega)⟩:Fin 4)=⟨d2,hd2⟩:= by
   ext;dsimp only [k];omega
  have hv2':qax N (p,⟨(d1+k)%4,nml (by omega)⟩)=true:= by
   rw [jm];exact hv2
  have jo:=jc k ⟨d1,hd1⟩ hv1 hv2';rwa [jm] at jo
 have jp:∀ p:Fin (N+1) × Fin (N+1),∃ dir:Fin 4,(p,dir)∈M.D:= by
  intro ⟨x,y⟩
  by_cases hx:x.val < N
  · exact ⟨0,mf2 ⟨mv _,by simp [qax,hx]⟩⟩
  · exact ⟨2,mf2 ⟨mv _,by
     have hxN:0 < x.val:= by have:=x.isLt;omega
     simp [qax,hxN]⟩⟩
 have jq:M.numV=(N+1)*(N+1):= by
  have jr:∀ d∈M.D,qau M.D M.rot d=M.D.filter (fun z=>z.1=d.1):= by
   intro d hd;ext z;simp only [qau,mem_filter]
   refine and_congr_right fun hz=>⟨fun ⟨n,hn⟩=>?_,fun h1=>?_⟩
   · rw [← hn]
     clear hn;induction n with
     | zero=>rfl
     | succ k ih=>rw [its',ja,ih]
   · rcases d with ⟨p,dir₁⟩;rcases z with ⟨q,dir₂⟩
     dsimp only at h1;rw [h1] at hz;have hq:q=p:=h1;rw [hq];exact jb p dir₁ dir₂ (mf1 hd).2 (mf1 hz).2
  have him:M.D.image (qau M.D M.rot) =
   (univ:Finset (Fin (N+1) × Fin (N+1))).image (fun p=>M.D.filter (fun z=>z.1=p)):= by
   ext C;simp only [mem_image,mem_univ,true_and];constructor
   · rintro ⟨d,hd,rfl⟩;exact ⟨d.1,(jr d hd).symm⟩
   · rintro ⟨p,rfl⟩;obtain ⟨dir,hdir⟩:=jp p;exact ⟨(p,dir),hdir,jr (p,dir) hdir⟩
  have js:Injective (fun p:Fin (N+1) × Fin (N+1)=>M.D.filter (fun z=>z.1=p)):= by
   intro p₁ p₂ h;dsimp only at h;obtain ⟨dir,hdir⟩:=jp p₁;have jt:(p₁,dir)∈M.D.filter (fun z=>z.1=p₁):=mf2 ⟨hdir,rfl⟩;rw [h] at jt;exact (mf1 jt).2
  dsimp only [CMap.numV,qaw];rw [him,card_image_of_injective _ js,card_univ,Fintype.card_prod,Fintype.card_fin]
 have ju:M.numE=2*N*(N+1):= by
  have jv:M.D.card=4*N*(N+1):= by
   have jw:M.D=((univ:Finset (Fin 4)).biUnion (fun dir=>M.D.filter (fun d=>d.2=dir))):= by
    ext d;simp only [mem_biUnion,mem_univ,true_and,mem_filter];exact ⟨fun hd=>⟨d.2,hd,rfl⟩,fun ⟨_,hd,_⟩=>hd⟩
   have jx:((univ:Finset (Fin 4)):Set (Fin 4)).PairwiseDisjoint (fun dir=>M.D.filter (fun d=>d.2=dir)):= by
    intro a _ b _ hab;rw [Function.onFun,disjoint_left];intro d hd1 hd2;exact hab ((mf1 hd1).2.symm.trans (mf1 hd2).2)
   rw [jw,card_biUnion jx];have h0:(M.D.filter (fun d=>d.2=0)).card=N*(N+1):= by
    have him:M.D.filter (fun d=>d.2=0) =
     (univ:Finset (Fin N × Fin (N+1))).image (fun p=>((⟨p.1.val,by omega⟩,p.2),0)):= by
     ext ⟨⟨x,y⟩,dir⟩;simp only [mem_filter,M,qaH,mem_univ,true_and,mem_image];constructor
     · rintro ⟨hv,rfl⟩;have hx:x.val < N:= by simpa [qax] using hv
       exact ⟨(⟨x.val,hx⟩,y),rfl⟩
     · rintro ⟨⟨⟨a,ha⟩,b⟩,h⟩
       cases h;exact ⟨by simp [qax,ha],rfl⟩
    have js:Injective (fun p:Fin N × Fin (N+1)=>(((⟨p.1.val,by omega⟩:Fin (N+1)),p.2),(0:Fin 4))):= by
     intro ⟨⟨a₁,_⟩,b₁⟩ ⟨⟨a₂,_⟩,b₂⟩ h;have h1:=cA (fun z:qaz N=>z.1.1.val) h;have h2:=cA (fun z:qaz N=>z.1.2) h
     ext;exact h1;exact cA Fin.val h2
    rw [him,card_image_of_injective _ js,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
   have h1:(M.D.filter (fun d=>d.2=1)).card=(N+1)*N:= by
    have him:M.D.filter (fun d=>d.2=1) =
     (univ:Finset (Fin (N+1) × Fin N)).image (fun p=>((p.1,⟨p.2.val,by omega⟩),1)):= by
     ext ⟨⟨x,y⟩,dir⟩;simp only [mem_filter,M,qaH,mem_univ,true_and,mem_image];constructor
     · rintro ⟨hv,rfl⟩;have hy:y.val < N:= by simpa [qax] using hv
       exact ⟨(x,⟨y.val,hy⟩),rfl⟩
     · rintro ⟨⟨a,⟨b,hb⟩⟩,h⟩
       cases h;exact ⟨by simp [qax,hb],rfl⟩
    have js:Injective (fun p:Fin (N+1) × Fin N=>((p.1,(⟨p.2.val,by omega⟩:Fin (N+1))),(1:Fin 4))):= by
     intro ⟨a₁,⟨b₁,_⟩⟩ ⟨a₂,⟨b₂,_⟩⟩ h;have h1:=cA (fun z:qaz N=>z.1.1) h;have h2:=cA (fun z:qaz N=>z.1.2.val) h
     ext;exact cA Fin.val h1;exact h2
    rw [him,card_image_of_injective _ js,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
   have h2:(M.D.filter (fun d=>d.2=2)).card=N*(N+1):= by
    have him:M.D.filter (fun d=>d.2=2) =
     (univ:Finset (Fin N × Fin (N+1))).image (fun p=>((⟨p.1.val+1,by omega⟩,p.2),2)):= by
     ext ⟨⟨x,y⟩,dir⟩;simp only [mem_filter,M,qaH,mem_univ,true_and,mem_image];constructor
     · rintro ⟨hv,rfl⟩;have hx:0 < x.val:= by simpa [qax] using hv
       refine ⟨(⟨x.val - 1,by omega⟩,y),?_⟩
       ext <;> simp [Nat.sub_add_cancel hx]
     · rintro ⟨⟨⟨a,ha⟩,b⟩,h⟩
       cases h;exact ⟨by simp [qax],rfl⟩
    have js:Injective (fun p:Fin N × Fin (N+1)=>(((⟨p.1.val+1,by omega⟩:Fin (N+1)),p.2),(2:Fin 4))):= by
     intro ⟨⟨a₁,_⟩,b₁⟩ ⟨⟨a₂,_⟩,b₂⟩ h;have h1:a₁+1=a₂+1:=cA (fun z:qaz N=>z.1.1.val) h;have h2:b₁=b₂:=cA (fun z:qaz N=>z.1.2) h
     ext;dsimp only;omega;exact cA Fin.val h2
    rw [him,card_image_of_injective _ js,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
   have h3:(M.D.filter (fun d=>d.2=3)).card=(N+1)*N:= by
    have him:M.D.filter (fun d=>d.2=3) =
     (univ:Finset (Fin (N+1) × Fin N)).image (fun p=>((p.1,⟨p.2.val+1,by omega⟩),3)):= by
     ext ⟨⟨x,y⟩,dir⟩;simp only [mem_filter,M,qaH,mem_univ,true_and,mem_image];constructor
     · rintro ⟨hv,rfl⟩;have hy:0 < y.val:= by simpa [qax] using hv
       refine ⟨(x,⟨y.val - 1,by omega⟩),?_⟩
       ext <;> simp [Nat.sub_add_cancel hy]
     · rintro ⟨⟨a,⟨b,hb⟩⟩,h⟩
       cases h;exact ⟨by simp [qax],rfl⟩
    have js:Injective (fun p:Fin (N+1) × Fin N=>((p.1,(⟨p.2.val+1,by omega⟩:Fin (N+1))),(3:Fin 4))):= by
     intro ⟨a₁,⟨b₁,_⟩⟩ ⟨a₂,⟨b₂,_⟩⟩ h;have h1:a₁=a₂:=cA (fun z:qaz N=>z.1.1) h;have h2:b₁+1=b₂+1:=cA (fun z:qaz N=>z.1.2.val) h
     ext;exact cA Fin.val h1;dsimp only;omega
    rw [him,card_image_of_injective _ js,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
   rw [Fin.sum_univ_four,h0,h1,h2,h3]
   ring
  have hev:2*M.numE=M.D.card:=M.card_even;have jy:2*M.numE=2*(2*N*(N+1)):= by rw [hev,jv];ring
  omega
 have jz:M.numF=N*N+1:= by
  have jA:=qaj M.D M.face M.qbv;have h0N:0 < N:= by omega
  let repF:(Fin N × Fin N) ⊕ Unit→ qaz N:= fun t =>
   match t with
   | Sum.inl (i,j)=>((⟨i.val,by omega⟩,⟨j.val,by omega⟩),1)
   | Sum.inr ()=>((⟨0,by omega⟩,⟨0,by omega⟩),0)
  have jB:∀ t,repF t∈M.D:= by
   intro t;rcases t with ⟨⟨i,hi⟩,⟨j,hj⟩⟩ | ⟨⟩
   · exact mf2 ⟨mv _,by simp [repF,qax,hj]⟩
   · exact mf2 ⟨mv _,by simp [repF,qax,h0N]⟩
  have jC:∀ t,qap N (repF t)=t:= by
   intro t;rcases t with ⟨⟨i,hi⟩,⟨j,hj⟩⟩ | ⟨⟩
   · simp [repF,qap,hi,hj]
   · simp [repF,qap]
  have jD:∀ d∈M.D,qaD M.face d (repF (qap N d)):= by
   have jE:∀ y:ℕ,(hy0:0 < y)→ (hy:y < N+1) →
    qaD M.face ((⟨0,by omega⟩,⟨y,hy⟩),3) (repF (Sum.inr ())):= by
    intro y;induction y with
    | zero=>intro h0;omega
    | succ k ih =>
     intro _ hk
     by_cases hk0:k=0
     · subst hk0
       refine ⟨1,?_⟩
       rw [iterate_one];dsimp only [CMap.face,M,qaH,qaL,qaN,qaG,qax,repF];simp [h0N]
     · have je:M.face ((⟨0,by omega⟩,⟨k+1,hk⟩),3)=((⟨0,by omega⟩,⟨k,by omega⟩),3):= by
        dsimp only [CMap.face,M,qaH,qaL,qaN,qaG,qax]
        have:0 < k:= by omega
        simp [this]
       have h1:qaD M.face ((⟨0,by omega⟩,⟨k+1,hk⟩),3) ((⟨0,by omega⟩,⟨k,by omega⟩),3):=⟨1,je⟩
       have hd1:((⟨0,by omega⟩,⟨k+1,hk⟩),(3:Fin 4))∈M.D :=
        mf2 ⟨mv _,by simp [qax]⟩
       have hd2:((⟨0,by omega⟩,⟨k,by omega⟩),(3:Fin 4))∈M.D :=
        mf2 ⟨mv _,by simp [qax];omega⟩
       exact jA.2.2 _ hd1 _ hd2 _ (jB (Sum.inr ())) h1 (ih (by omega) (by omega))
   have jF:∀ x:ℕ,(hx0:0 < x)→ (hx:x < N+1) →
    qaD M.face ((⟨x,hx⟩,⟨N,Nat.lt_succ_self N⟩),2) (repF (Sum.inr ())):= by
    intro x;induction x with
    | zero=>intro h0;omega
    | succ k ih =>
     intro _ hk;have hd1:((⟨k+1,hk⟩,⟨N,Nat.lt_succ_self N⟩),(2:Fin 4))∈M.D :=
      mf2 ⟨mv _,by simp [qax]⟩
     by_cases hk0:k=0
     · subst hk0;have je:M.face ((⟨1,hk⟩,⟨N,Nat.lt_succ_self N⟩),2)=((⟨0,by omega⟩,⟨N,Nat.lt_succ_self N⟩),3):= by
        dsimp only [CMap.face,M,qaH,qaL,qaN,qaG,qax];simp [h0N]
       have hd2:((⟨0,by omega⟩,⟨N,Nat.lt_succ_self N⟩),(3:Fin 4))∈M.D :=
        mf2 ⟨mv _,by simp [qax,h0N]⟩
       exact jA.2.2 _ hd1 _ hd2 _ (jB (Sum.inr ())) ⟨1,je⟩ (jE N h0N (Nat.lt_succ_self N))
     · have je:M.face ((⟨k+1,hk⟩,⟨N,Nat.lt_succ_self N⟩),2)=((⟨k,by omega⟩,⟨N,Nat.lt_succ_self N⟩),2):= by
        dsimp only [CMap.face,M,qaH,qaL,qaN,qaG,qax]
        have:0 < k:= by omega
        simp [this]
       have hd2:((⟨k,by omega⟩,⟨N,Nat.lt_succ_self N⟩),(2:Fin 4))∈M.D :=
        mf2 ⟨mv _,by simp [qax];omega⟩
       exact jA.2.2 _ hd1 _ hd2 _ (jB (Sum.inr ())) ⟨1,je⟩ (ih (by omega) (by omega))
   have jG:∀ m:ℕ,∀ y:ℕ,(hy:y < N)→ N - y=m →
    qaD M.face ((⟨N,Nat.lt_succ_self N⟩,⟨y,by omega⟩),1) (repF (Sum.inr ())):= by
    intro m;induction m with
    | zero=>intro y hy hm;omega
    | succ k ih =>
     intro y hy hm;have hd1:((⟨N,Nat.lt_succ_self N⟩,⟨y,by omega⟩),(1:Fin 4))∈M.D :=
      mf2 ⟨mv _,by simp [qax,hy]⟩
     by_cases hy1:y+1 < N
     · have je:M.face ((⟨N,Nat.lt_succ_self N⟩,⟨y,by omega⟩),1) =
        ((⟨N,Nat.lt_succ_self N⟩,⟨y+1,by omega⟩),1):= by
        dsimp only [CMap.face,M,qaH,qaL,qaN,qaG,qax];simp [hy,hy1]
       have hd2:((⟨N,Nat.lt_succ_self N⟩,⟨y+1,by omega⟩),(1:Fin 4))∈M.D :=
        mf2 ⟨mv _,by simp [qax,hy1]⟩
       exact jA.2.2 _ hd1 _ hd2 _ (jB (Sum.inr ())) ⟨1,je⟩ (ih (y+1) hy1 (by omega))
     · have hyN:y+1=N:= by omega
       have je:M.face ((⟨N,Nat.lt_succ_self N⟩,⟨y,by omega⟩),1) =
        ((⟨N,Nat.lt_succ_self N⟩,⟨N,Nat.lt_succ_self N⟩),2):= by
        dsimp only [CMap.face,M,qaH,qaL,qaN,qaG,qax];simp [hy,hyN,h0N]
       have hd2:((⟨N,Nat.lt_succ_self N⟩,⟨N,Nat.lt_succ_self N⟩),(2:Fin 4))∈M.D :=
        mf2 ⟨mv _,by simp [qax,h0N]⟩
       exact jA.2.2 _ hd1 _ hd2 _ (jB (Sum.inr ())) ⟨1,je⟩ (jF N h0N (Nat.lt_succ_self N))
   have jH:∀ m:ℕ,∀ x:ℕ,(hx:x < N)→ N - x=m →
    qaD M.face ((⟨x,by omega⟩,⟨0,by omega⟩),0) (repF (Sum.inr ())):= by
    intro m;induction m with
    | zero=>intro x hx hm;omega
    | succ k ih =>
     intro x hx hm;have hd1:((⟨x,by omega⟩,⟨0,by omega⟩),(0:Fin 4))∈M.D :=
      mf2 ⟨mv _,by simp [qax,hx]⟩
     by_cases hx1:x+1 < N
     · have je:M.face ((⟨x,by omega⟩,⟨0,by omega⟩),0) =
        ((⟨x+1,by omega⟩,⟨0,by omega⟩),0):= by
        dsimp only [CMap.face,M,qaH,qaL,qaN,qaG,qax];simp [hx,hx1]
       have hd2:((⟨x+1,by omega⟩,⟨0,by omega⟩),(0:Fin 4))∈M.D :=
        mf2 ⟨mv _,by simp [qax,hx1]⟩
       exact jA.2.2 _ hd1 _ hd2 _ (jB (Sum.inr ())) ⟨1,je⟩ (ih (x+1) hx1 (by omega))
     · have hxN:x+1=N:= by omega
       have je:M.face ((⟨x,by omega⟩,⟨0,by omega⟩),0) =
        ((⟨N,Nat.lt_succ_self N⟩,⟨0,by omega⟩),1):= by
        dsimp only [CMap.face,M,qaH,qaL,qaN,qaG,qax];simp [hx,hxN,h0N]
       have hd2:((⟨N,Nat.lt_succ_self N⟩,⟨0,by omega⟩),(1:Fin 4))∈M.D :=
        mf2 ⟨mv _,by simp [qax,h0N]⟩
       exact jA.2.2 _ hd1 _ hd2 _ (jB (Sum.inr ())) ⟨1,je⟩ (jG N 0 h0N (by omega))
   intro ⟨⟨⟨x,hx_lt⟩,⟨y,hy_lt⟩⟩,⟨dv,hdv⟩⟩ hd;have hv:qax N ((⟨x,hx_lt⟩,⟨y,hy_lt⟩),⟨dv,hdv⟩)=true:=(mf1 hd).2
   interval_cases dv
   · have hx:x < N:= by simpa [qax] using hv
     by_cases hy:0 < y
     · have jI:qap N ((⟨x,hx_lt⟩,⟨y,hy_lt⟩),⟨0,by omega⟩)=Sum.inl (⟨x,hx⟩,⟨y - 1,by omega⟩):= by
        simp [qap,hx,hy]
       rw [jI]
       refine ⟨3,?_⟩
       simp only [its,Function.iterate_zero,id_eq,CMap.face,M,qaH,qaL,qaN,qaG,qax,repF];have hym:y - 1 < N:= by omega
       simp [hx,hy,hym]
     · have hy0:y=0:= by omega
       subst y;have jI:qap N ((⟨x,hx_lt⟩,⟨0,hy_lt⟩),⟨0,by omega⟩)=Sum.inr ():= by simp [qap]
       rw [jI];exact jH (N - x) x hx rfl
   · have hy:y < N:= by simpa [qax] using hv
     by_cases hx:x < N
     · have jI:qap N ((⟨x,hx_lt⟩,⟨y,hy_lt⟩),⟨1,by omega⟩)=Sum.inl (⟨x,hx⟩,⟨y,hy⟩):= by
        simp [qap,hx,hy]
       rw [jI];exact ⟨0,rfl⟩
     · have hxN:x=N:= by omega
       subst x;have jI:qap N ((⟨N,hx_lt⟩,⟨y,hy_lt⟩),⟨1,by omega⟩)=Sum.inr ():= by simp [qap]
       rw [jI];exact jG (N - y) y hy rfl
   · have hx:0 < x:= by simpa [qax] using hv
     by_cases hy:y < N
     · have jI:qap N ((⟨x,hx_lt⟩,⟨y,hy_lt⟩),⟨2,by omega⟩)=Sum.inl (⟨x - 1,by omega⟩,⟨y,hy⟩):= by
        simp [qap,hx,hy]
       rw [jI]
       refine ⟨1,?_⟩
       simp only [iterate_one,CMap.face,M,qaH,qaL,qaN,qaG,qax,repF];simp [hx,hy]
     · have hyN:y=N:= by omega
       subst y;have jI:qap N ((⟨x,hx_lt⟩,⟨N,hy_lt⟩),⟨2,by omega⟩)=Sum.inr ():= by simp [qap]
       rw [jI];exact jF x hx hx_lt
   · have hy:0 < y:= by simpa [qax] using hv
     by_cases hx:0 < x
     · have jI:qap N ((⟨x,hx_lt⟩,⟨y,hy_lt⟩),⟨3,by omega⟩)=Sum.inl (⟨x - 1,by omega⟩,⟨y - 1,by omega⟩):= by
        simp [qap,hx,hy]
       rw [jI]
       refine ⟨2,?_⟩
       simp only [its,Function.iterate_zero,id_eq,CMap.face,M,qaH,qaL,qaN,qaG,qax,repF];have hym:y - 1 < N:= by omega
       simp [hx,hy,hym]
     · have hx0:x=0:= by omega
       subst x;have jI:qap N ((⟨0,hx_lt⟩,⟨y,hy_lt⟩),⟨3,by omega⟩)=Sum.inr ():= by simp [qap]
       rw [jI];exact jE y hy hy_lt
  have jJ:∀ d∈M.D,qau M.D M.face d=M.D.filter (fun z=>qap N z=qap N d):= by
   intro d hd;ext z;simp only [qau,mem_filter]
   refine and_congr_right fun hz=>⟨fun ⟨n,hn⟩=>?_,fun jI=>?_⟩
   · rw [← hn]
     clear hn;induction n with
     | zero=>rfl
     | succ k ih =>
      rw [its',qr N hN _ (qad M.D M.face M.qbv k hd),ih]
   · have h1:=jD d hd;have h2:=jD z hz;rw [jI] at h2;exact jA.2.2 d hd (repF (qap N d)) (jB _) z hz h1 (jA.2.1 z hz _ (jB _) h2)
  have him:M.D.image (qau M.D M.face) =
   (univ:Finset ((Fin N × Fin N) ⊕ Unit)).image (fun t=>M.D.filter (fun z=>qap N z=t)):= by
   ext C;simp only [mem_image,mem_univ,true_and];constructor
   · rintro ⟨d,hd,rfl⟩;exact ⟨qap N d,(jJ d hd).symm⟩
   · rintro ⟨t,rfl⟩;exact ⟨repF t,jB t,by rw [jJ _ (jB t),jC t]⟩
  have js:Injective (fun t:(Fin N × Fin N) ⊕ Unit=>M.D.filter (fun z=>qap N z=t)):= by
   intro t₁ t₂ h;dsimp only at h;have jt:repF t₁∈M.D.filter (fun z=>qap N z=t₁):=mf2 ⟨jB t₁,jC t₁⟩;rw [h] at jt;exact (jC t₁).symm.trans (mf1 jt).2
  dsimp only [CMap.numF,qaw];rw [him,card_image_of_injective _ js,card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
 have jK:M.qbK:= by
  have jL:∀ p q:Fin (N+1) × Fin (N+1),qaE N p q →
   ∀ dir₁ dir₂:Fin 4,(p,dir₁)∈M.D→ (q,dir₂)∈M.D→ M.qbG (p,dir₁) (q,dir₂):= by
   intro p q hnear dir₁ dir₂ hd1 hd2;have jM:∀ a b:Fin (N+1) × Fin (N+1),qaA N a b →
    ∃ da db:Fin 4,(a,da)∈M.D∧(b,db)∈M.D∧M.rev (a,da)=(b,db):= by
    rintro ⟨⟨ax,hax⟩,⟨ay,hay⟩⟩ ⟨⟨bx,hbx⟩,⟨by_,hby⟩⟩ (⟨hx,hy⟩ | ⟨hy,hx⟩)
    · dsimp only at hx hy;have hy':ay=by_:=Fin.mk.inj hy;subst hy';have jN:ax < N:= by omega
      refine ⟨0,2,mf2 ⟨mv _,by simp [qax,jN]⟩,
       mf2 ⟨mv _,by simp [qax];omega⟩,?_⟩
      dsimp only [M,qaH,qaL];simp only [jN,↓reduceDIte];ext <;> simp [hx]
    · dsimp only at hx hy;have hx':ax=bx:=Fin.mk.inj hx;subst hx';have jO:ay < N:= by omega
      refine ⟨1,3,mf2 ⟨mv _,by simp [qax,jO]⟩,
       mf2 ⟨mv _,by simp [qax];omega⟩,?_⟩
      dsimp only [M,qaH,qaL];simp only [jO,↓reduceDIte];ext <;> simp [hy]
   have jP:∃ da db:Fin 4,(p,da)∈M.D∧(q,db)∈M.D∧M.rev (p,da)=(q,db):= by
    rcases hnear with h | h
    · exact jM p q h
    · obtain ⟨db,da,hdb,hda,hrev⟩:=jM q p h;exact ⟨da,db,hda,hdb,by rw [← hrev,M.rev_inv _ hdb]⟩
   obtain ⟨da,db,hda,hdb,hrev⟩:=jP;have c1:M.qbG (p,dir₁) (p,da) :=
    M.qaS (jb p dir₁ da (mf1 hd1).2 (mf1 hda).2)
   have c2:M.qbG (p,da) (q,db):=rsg (Or.inr hrev);have c3:M.qbG (q,db) (q,dir₂) :=
    M.qaS (jb q db dir₂ (mf1 hdb).2 (mf1 hd2).2)
   exact rtr c1 (rtr c2 c3)
  obtain ⟨d0,hd0⟩:=jp (⟨0,by omega⟩,⟨0,by omega⟩)
  refine ⟨⟨((⟨0,by omega⟩,⟨0,by omega⟩),d0),hd0⟩,fun a ha b hb=>?_⟩
  have jQ:=qab N a.1 b.1
  rcases a with ⟨pa,da⟩;rcases b with ⟨pb,db⟩
  dsimp only at jQ;have jR:∀ p q,ReflTransGen (qaE N) p q →
   ∀ dir₁ dir₂:Fin 4,(p,dir₁)∈M.D→ (q,dir₂)∈M.D→ M.qbG (p,dir₁) (q,dir₂):= by
   intro p q h
   induction h with
   | refl=>intro dir₁ dir₂ h1 h2;exact M.qaS (jb p dir₁ dir₂ (mf1 h1).2 (mf1 h2).2)
   | @tail u v _ huv ih =>
    intro dir₁ dir₂ h1 h2;obtain ⟨du,hdu⟩:=jp u;exact rtr (ih dir₁ du h1 hdu) (jL u v huv du dir₂ hdu h2)
  exact jR pa pb jQ da db ha hb
 refine ⟨jK,?_⟩
 rw [jq,jz,ju]
 ring
end GridMap
section GridToSimpleMap
variable {α:Type*} [DecidableEq α]
def CMap.qbF (M:CMap α):CMap (α ⊕ ℕ) where
 D:=M.D.image Sum.inl
 rev:= fun x=>match x with | Sum.inl d=>Sum.inl (M.rev d) | Sum.inr n=>Sum.inr n
 rot:= fun x=>match x with | Sum.inl d=>Sum.inl (M.rot d) | Sum.inr n=>Sum.inr n
 rev_mem:= fun x hx=> by
  obtain ⟨d,hd,rfl⟩:=mi1 hx;exact mi2 ⟨M.rev d,M.rev_mem d hd,rfl⟩
 rot_mem:= fun x hx=> by
  obtain ⟨d,hd,rfl⟩:=mi1 hx;exact mi2 ⟨M.rot d,M.rot_mem d hd,rfl⟩
 rev_inv:= fun x hx=> by
  obtain ⟨d,hd,rfl⟩:=mi1 hx;exact cA Sum.inl (M.rev_inv d hd)
 rev_nfp:= fun x hx=> by
  obtain ⟨d,hd,rfl⟩:=mi1 hx;intro h;exact M.rev_nfp d hd (Sum.inl.inj h)
 rot_inj:= fun x hx y hy hxy=> by
  obtain ⟨dx,hdx,rfl⟩:=mi1 hx;obtain ⟨dy,hdy,rfl⟩:=mi1 hy;exact cA Sum.inl (M.rot_inj hdx hdy (Sum.inl.inj hxy))
open Classical in
lemma CMap.qbn (M:CMap α) (hg:M.qbJ):M.qbF.qbJ:= by
 have hE:M.qbF.numE=M.numE:= by
  dsimp only [CMap.numE,CMap.qbF];rw [card_image_of_injective _ Sum.inl_injective]
 have hV:M.qbF.numV=M.numV:= by
  have ja:∀ n:ℕ,∀ d:α,M.qbF.rot^[n] (Sum.inl d)=Sum.inl (M.rot^[n] d):= by
   intro n;induction n with
   | zero=>intro _;rfl
   | succ k ih=>intro d;rw [its,its];exact ih (M.rot d)
  have jb:∀ d:α,qau M.qbF.D M.qbF.rot (Sum.inl d) =
   (qau M.D M.rot d).image Sum.inl:= by
   intro d;ext x;simp only [qau,mem_filter,mem_image];constructor
   · rintro ⟨hxD,⟨n,hn⟩⟩;obtain ⟨y,hy,rfl⟩:=mi1 hxD;rw [ja n d] at hn;exact ⟨y,⟨hy,⟨n,Sum.inl.inj hn⟩⟩,rfl⟩
   · rintro ⟨y,⟨hy,⟨n,hn⟩⟩,rfl⟩;exact ⟨mi2 ⟨y,hy,rfl⟩,⟨n,(ja n d).trans (cA Sum.inl hn)⟩⟩
  have him:M.qbF.D.image (qau M.qbF.D M.qbF.rot) =
   (M.D.image (qau M.D M.rot)).image (fun C=>C.image Sum.inl):= by
   ext S;simp only [mem_image,CMap.qbF];constructor
   · rintro ⟨_,⟨d,hd,rfl⟩,rfl⟩;exact ⟨qau M.D M.rot d,⟨d,hd,rfl⟩,(jb d).symm⟩
   · rintro ⟨_,⟨d,hd,rfl⟩,rfl⟩;exact ⟨Sum.inl d,⟨d,hd,rfl⟩,jb d⟩
  have jc:Injective (fun C:Finset α=>C.image (Sum.inl:α→ α ⊕ ℕ)):= by
   intro C₁ C₂ h;ext a
   have:=Finset.ext_iff.mp h (Sum.inl a)
   simpa using this
  dsimp only [CMap.numV,qaw];rw [him,card_image_of_injective _ jc]
 have hF:M.qbF.numF=M.numF:= by
  have jd:∀ d:α,M.qbF.face (Sum.inl d)=Sum.inl (M.face d):= fun _=>rfl;have ja:∀ n:ℕ,∀ d:α,M.qbF.face^[n] (Sum.inl d)=Sum.inl (M.face^[n] d):= by
   intro n;induction n with
   | zero=>intro _;rfl
   | succ k ih=>intro d;rw [its,its,jd];exact ih (M.face d)
  have jb:∀ d:α,qau M.qbF.D M.qbF.face (Sum.inl d) =
   (qau M.D M.face d).image Sum.inl:= by
   intro d;ext x;simp only [qau,mem_filter,mem_image];constructor
   · rintro ⟨hxD,⟨n,hn⟩⟩;obtain ⟨y,hy,rfl⟩:=mi1 hxD;rw [ja n d] at hn;exact ⟨y,⟨hy,⟨n,Sum.inl.inj hn⟩⟩,rfl⟩
   · rintro ⟨y,⟨hy,⟨n,hn⟩⟩,rfl⟩;exact ⟨mi2 ⟨y,hy,rfl⟩,⟨n,(ja n d).trans (cA Sum.inl hn)⟩⟩
  have him:M.qbF.D.image (qau M.qbF.D M.qbF.face) =
   (M.D.image (qau M.D M.face)).image (fun C=>C.image Sum.inl):= by
   ext S;simp only [mem_image,CMap.qbF];constructor
   · rintro ⟨_,⟨d,hd,rfl⟩,rfl⟩;exact ⟨qau M.D M.face d,⟨d,hd,rfl⟩,(jb d).symm⟩
   · rintro ⟨_,⟨d,hd,rfl⟩,rfl⟩;exact ⟨Sum.inl d,⟨d,hd,rfl⟩,jb d⟩
  have jc:Injective (fun C:Finset α=>C.image (Sum.inl:α→ α ⊕ ℕ)):= by
   intro C₁ C₂ h;ext a
   have:=Finset.ext_iff.mp h (Sum.inl a)
   simpa using this
  dsimp only [CMap.numF,qaw];rw [him,card_image_of_injective _ jc]
 have hC:M.qbF.qbK:= by
  have je:∀ a b:α,M.qbG a b→ M.qbF.qbG (Sum.inl a) (Sum.inl b):= by
   intro a b hc;induction hc with
   | refl=>exact ReflTransGen.refl
   | tail _ hs ih =>
    rcases hs with rfl | rfl
    · exact rtl ih (Or.inl rfl)
    · exact rtl ih (Or.inr rfl)
  obtain ⟨d₀,hd₀⟩:=hg.1.1
  refine ⟨⟨Sum.inl d₀,mi2 ⟨d₀,hd₀,rfl⟩⟩,fun x hx y hy=>?_⟩
  obtain ⟨dx,hdx,rfl⟩:=mi1 hx;obtain ⟨dy,hdy,rfl⟩:=mi1 hy;exact je dx dy (hg.1.2 dx hdx dy hdy)
 exact ⟨hC,by rw [hV,hF,hE];exact hg.2⟩
omit [DecidableEq α] in
lemma qF (S:Finset (α ⊕ ℕ)) :
 ∃ e₁ e₂:α ⊕ ℕ,e₁∉S∧e₂∉S∧e₁≠e₂:= by
 let m:=(S.image (fun x=>match x with | Sum.inr n=>n | Sum.inl _=>0)).sup id+1
 refine ⟨Sum.inr m,Sum.inr (m+1),?_,?_,fun h=> by have:=Sum.inr.inj h;omega⟩
 · intro hm;have hle:m≤ (S.image (fun x=>match x with | Sum.inr n=>n | Sum.inl _=>0)).sup id :=
    Finset.le_sup (f:=id) (mi2 ⟨Sum.inr m,hm,rfl⟩)
   dsimp only [m] at hle;omega
 · intro hm;have hle:m+1≤ (S.image (fun x=>match x with | Sum.inr n=>n | Sum.inl _=>0)).sup id :=
    Finset.le_sup (f:=id) (mi2 ⟨Sum.inr (m+1),hm,rfl⟩)
   dsimp only [m] at hle;omega
lemma qq (D:Finset α) (f:α→ α) (hf:qaK D f)
 {a b:α} (ha:a∈D) (hb:b∈D) (hdiff:¬ qaD f a b) :
 let g:=qay f a b
 qaD g a b ∧
 (∀ x∈D,∀ y∈D,qaD f x y→ qaD g x y):= by
 intro g;have hg:qaK D g:=qX D f hf ha hb;have ja:=qaj D f hf;have jb:=qaj D g hg;obtain ⟨ka,hka_pos,hka_eq,hka_min⟩:=qI D f hf ha;obtain ⟨kb,hkb_pos,hkb_eq,hkb_min⟩:=qI D f hf hb;have jc:∀ t:ℕ,1≤ t→ t≤ kb→ g^[t] a=f^[t] b:= by
  intro t ht1 ht2;induction t with
  | zero=>omega
  | succ m ih =>
   cases m with
   | zero=>change g a=f b;simp only [g,qay,qaF,↓reduceIte]
   | succ m' =>
    rw [its' g (m'+1),its' f (m'+1),ih (by omega) (by omega)]
    have jd:f^[m'+1] b≠b:=hkb_min (m'+1) (by omega) (by omega)
    have je:f^[m'+1] b≠a:= fun h=>hdiff (ja.2.1 b hb a ha ⟨m'+1,h⟩);dsimp only [g,qay,qaF];simp only [je,jd,↓reduceIte]
 have jf:∀ t:ℕ,1≤ t→ t≤ ka→ g^[t] b=f^[t] a:= by
  intro t ht1 ht2;induction t with
  | zero=>omega
  | succ m ih =>
   cases m with
   | zero =>
    have hba:b≠a:= fun h=>hdiff (h ▸ ja.1 a ha);change g b=f a;simp only [g,qay,qaF,hba,↓reduceIte]
   | succ m' =>
    rw [its' g (m'+1),its' f (m'+1),ih (by omega) (by omega)]
    have je:f^[m'+1] a≠a:=hka_min (m'+1) (by omega) (by omega)
    have jd:f^[m'+1] a≠b:= fun h=>hdiff ⟨m'+1,h⟩;dsimp only [g,qay,qaF];simp only [je,jd,↓reduceIte]
 have jg:qaD g a b:=⟨kb,(jc kb hkb_pos (le_refl kb)).trans hkb_eq⟩;have jh:∀ x∈D,qaD f a x→ qaD g a x:= by
  intro x hx ⟨n,hnx⟩;have ji:f^[n%ka] a=x:= by
   have jj:f^[ka*(n / ka)+n%ka] a=x:= by rw [Nat.div_add_mod];exact hnx
   rw [ita] at jj;have jk:∀ m:ℕ,f^[ka*m] a=a:= by
    intro m;induction m with
    | zero=>simp
    | succ m ih=>rw [Nat.mul_succ,ita,hka_eq,ih]
   have jl:f^[ka*(n / ka)] (f^[n%ka] a)=f^[n%ka] (f^[ka*(n / ka)] a):= by
    rw [← ita,← ita,Nat.add_comm]
   rw [jl,jk] at jj;exact jj
  by_cases h0:n%ka=0
  · rw [h0] at ji;simp at ji;exact ji ▸ jb.1 a ha
  · have h2:n%ka≤ ka:=le_of_lt (Nat.mod_lt n hka_pos);exact jb.2.2 a ha b hb x hx jg ⟨n%ka,(jf (n%ka) (by omega) h2).trans ji⟩
 have jm:∀ x∈D,qaD f b x→ qaD g a x:= by
  intro x hx ⟨n,hnx⟩;have ji:f^[n%kb] b=x:= by
   have jj:f^[kb*(n / kb)+n%kb] b=x:= by rw [Nat.div_add_mod];exact hnx
   rw [ita] at jj;have jk:∀ m:ℕ,f^[kb*m] b=b:= by
    intro m;induction m with
    | zero=>simp
    | succ m ih=>rw [Nat.mul_succ,ita,hkb_eq,ih]
   have jl:f^[kb*(n / kb)] (f^[n%kb] b)=f^[n%kb] (f^[kb*(n / kb)] b):= by
    rw [← ita,← ita,Nat.add_comm]
   rw [jl,jk] at jj;exact jj
  by_cases h0:n%kb=0
  · rw [h0] at ji;simp at ji;exact ji ▸ jg
  · have h2:n%kb≤ kb:=le_of_lt (Nat.mod_lt n hkb_pos);exact ⟨n%kb,(jc (n%kb) (by omega) h2).trans ji⟩
 refine ⟨jg,fun x hx y hy hxy=>?_⟩
 by_cases hax:qaD f a x
 · have hay:qaD f a y:=ja.2.2 a ha x hx y hy hax hxy;exact jb.2.2 x hx a ha y hy (jb.2.1 a ha x hx (jh x hx hax)) (jh y hy hay)
 · by_cases hbx:qaD f b x
   · have hby:qaD f b y:=ja.2.2 b hb x hx y hy hbx hxy;exact jb.2.2 x hx a ha y hy (jb.2.1 a ha x hx (jm x hx hbx)) (jm y hy hby)
   · have jn:∀ z∈D,¬ qaD f a z→ ¬ qaD f b z →
      g z=f z∧¬ qaD f a (f z)∧¬ qaD f b (f z):= by
      intro z hz hna hnb;have hza:z≠a:= fun h=>hna (h ▸ ja.1 a ha);have hzb:z≠b:= fun h=>hnb (h ▸ ja.1 b hb)
      refine ⟨by dsimp only [g,qay,qaF];simp only [hza,hzb,↓reduceIte],?_,?_⟩
      · intro h;exact hna (ja.2.2 a ha (f z) (hf.1 z hz) z hz h (ja.2.1 z hz (f z) (hf.1 z hz) ⟨1,rfl⟩))
      · intro h;exact hnb (ja.2.2 b hb (f z) (hf.1 z hz) z hz h (ja.2.1 z hz (f z) (hf.1 z hz) ⟨1,rfl⟩))
     have jo:∀ n:ℕ,∀ z∈D,¬ qaD f a z→ ¬ qaD f b z→ g^[n] z=f^[n] z:= by
      intro n;induction n with
      | zero=>intro _ _ _ _;rfl
      | succ k ih =>
       intro z hz hna hnb;rw [its,its];have hs:=jn z hz hna hnb;rw [hs.1];exact ih (f z) (hf.1 z hz) hs.2.1 hs.2.2
     obtain ⟨n,hn⟩:=hxy;exact ⟨n,(jo n x hx hax hbx).trans hn⟩
lemma CMap.qaY (M:CMap α) (d₀:α) (hd₀:d₀∈M.D)
 (h1:M.face d₀≠d₀) (h2:qaB M.face d₀ (M.rev d₀)≠M.rev d₀)
 {x:α} (hx:x∈(M.qbp d₀ hd₀ h1 h2).D) :
 (M.qbp d₀ hd₀ h1 h2).rot x =
  qaB (qaB (qay M.rot d₀ (M.rev d₀)) d₀) (M.rev d₀) x:= by
 have hx':x∈(M.dual.qbw d₀ hd₀ h1 h2).D:=hx;have ja:=M.dual.qbc d₀ hd₀ h1 h2 hx';change (M.dual.qbw d₀ hd₀ h1 h2).face x=_;rw [ja];have hxD:x∈M.D:=esub _ _ (esub _ _ hx');have jb:M.rev d₀∈M.D:=M.rev_mem d₀ hd₀;have hsw:∀ z∈M.D,qay M.dual.face d₀ (M.rev d₀) z=qay M.rot d₀ (M.rev d₀) z:= by
  intro z hz;dsimp only [qay];have jc:qaF d₀ (M.rev d₀) z∈M.D:= by
   dsimp only [qaF];split_ifs
   · exact jb
   · exact hd₀
   · exact hz
  exact M.qbr jc
 have hs1:qay M.dual.face d₀ (M.rev d₀) x=qay M.rot d₀ (M.rev d₀) x:=hsw x hxD;have hs2:qay M.dual.face d₀ (M.rev d₀) d₀=qay M.rot d₀ (M.rev d₀) d₀:=hsw d₀ hd₀;have hs3:qay M.dual.face d₀ (M.rev d₀) (M.rev d₀)=qay M.rot d₀ (M.rev d₀) (M.rev d₀):=hsw _ jb;change qaB (qaB (qay M.dual.face d₀ (M.rev d₀)) d₀) (M.rev d₀) x=_;dsimp only [qaB];simp only [hs1,hs2,hs3]
 rfl
open Classical in
lemma qB {N c k:ℕ} (hN:1≤ N) (hc:7≤ c)
 (u v:Fin k→ Fin c)
 (loc':Fin (N+1) × Fin (N+1)→ Fin c)
 (hne:∀ a:Fin c,∃ p,loc' p=a)
 (hconn:∀ a p q,loc' p=a→ loc' q=a →
  ReflTransGen (fun i j=>qaE N i j∧loc' i=a∧loc' j=a) p q)
 (hedges:∀ e:Fin k,u e≠v e→ ∃ p q,qaE N p q∧loc' p=u e∧loc' q=v e) :
 ∃ (M:CMap (qaz N ⊕ ℕ)) (col:qaz N ⊕ ℕ→ Fin c),
  M.qbJ∧M.qbD∧M.numV=c ∧
  (∀ d∈M.D,col (M.rot d)=col d) ∧
  (∀ a:Fin c,∃ d∈M.D,col d=a) ∧
  (∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂) ∧
  (∀ e:Fin k,u e≠v e→ ∃ d∈M.D,col d=u e∧col (M.rev d)=v e):= by
 let α:=qaz N ⊕ ℕ;let M₀:CMap α:=(qaH N).qbF;let col₀:α→ Fin c:= fun x=>match x with | Sum.inl d=>loc' d.1 | Sum.inr _=>⟨0,by omega⟩
 have ja:M₀.qbJ:=(qaH N).qbn (qaa N hN);have jb:∀ d∈M₀.D,col₀ (M₀.rot d)=col₀ d:= by
  intro d hd;obtain ⟨gd,_,rfl⟩:=mi1 hd;dsimp only [col₀,M₀,CMap.qbF,qaH,qaN]
  split_ifs <;> rfl
 have jc:∀ p:Fin (N+1) × Fin (N+1),∃ dir:Fin 4,(p,dir)∈(qaH N).D:= by
  intro ⟨x,y⟩
  by_cases hx:x.val < N
  · exact ⟨0,mf2 ⟨mv _,by simp [qax,hx]⟩⟩
  · have hx0:0 < x.val:= by have:=x.isLt;omega
    exact ⟨2,mf2 ⟨mv _,by simp [qax,hx0]⟩⟩
 have jd:∀ a:Fin c,∃ d∈M₀.D,col₀ d=a:= by
  intro a;obtain ⟨p,hp⟩:=hne a;obtain ⟨dir,hdir⟩:=jc p;exact ⟨Sum.inl (p,dir),mi2 ⟨(p,dir),hdir,rfl⟩,hp⟩
 have je:∀ p q:Fin (N+1) × Fin (N+1),qaE N p q →
  ∃ da db:Fin 4,(p,da)∈(qaH N).D∧(q,db)∈(qaH N).D∧(qaH N).rev (p,da)=(q,db):= by
  have jf:∀ a b:Fin (N+1) × Fin (N+1),qaA N a b →
   ∃ da db:Fin 4,(a,da)∈(qaH N).D∧(b,db)∈(qaH N).D∧(qaH N).rev (a,da)=(b,db):= by
   rintro ⟨⟨ax,hax⟩,⟨ay,hay⟩⟩ ⟨⟨bx,hbx⟩,⟨by_,hby⟩⟩ (⟨hx,hy⟩ | ⟨hy,hx⟩)
   · dsimp only at hx hy;have hy':ay=by_:=Fin.mk.inj hy;subst hy';have jg:ax < N:= by omega
     refine ⟨0,2,mf2 ⟨mv _,by simp [qax,jg]⟩,
      mf2 ⟨mv _,by simp [qax];omega⟩,?_⟩
     dsimp only [qaH,qaL];simp only [jg,↓reduceDIte];ext <;> simp [hx]
   · dsimp only at hx hy;have hx':ax=bx:=Fin.mk.inj hx;subst hx';have jh:ay < N:= by omega
     refine ⟨1,3,mf2 ⟨mv _,by simp [qax,jh]⟩,
      mf2 ⟨mv _,by simp [qax];omega⟩,?_⟩
     dsimp only [qaH,qaL];simp only [jh,↓reduceDIte];ext <;> simp [hy]
  intro p q hnear
  rcases hnear with h | h
  · exact jf p q h
  · obtain ⟨db,da,hdb,hda,hrev⟩:=jf q p h;exact ⟨da,db,hda,hdb,by rw [← hrev,(qaH N).rev_inv _ hdb]⟩
 have ji:∀ e:Fin k,u e≠v e→ ∃ d∈M₀.D,col₀ d=u e∧col₀ (M₀.rev d)=v e:= by
  intro e he;obtain ⟨p,q,hpq,hp,hq⟩:=hedges e he;obtain ⟨da,db,hda,_,hrev⟩:=je p q hpq
  refine ⟨Sum.inl (p,da),mi2 ⟨(p,da),hda,rfl⟩,hp,?_⟩
  change col₀ (Sum.inl ((qaH N).rev (p,da)))=v e;rw [hrev];exact hq
 have jj:∀ p:Fin (N+1) × Fin (N+1),∀ dir₁ dir₂:Fin 4,
  (p,dir₁)∈(qaH N).D→ (p,dir₂)∈(qaH N).D →
  qaD M₀.rot (Sum.inl (p,dir₁)) (Sum.inl (p,dir₂)):= by
  intro p dir₁ dir₂ h1 h2;have jk:∀ d:qaz N,((qaH N).rot d).1=d.1:= by
   intro d;dsimp only [qaH,qaN];split_ifs <;> rfl
  have jl:∀ d∈(qaH N).D,∃ t:ℕ,1≤ t∧t≤ 4 ∧
   (qaH N).rot d=(d.1,⟨(d.2.val+t)%4,nml (by omega)⟩) ∧
   ∀ j:ℕ,1≤ j→ j < t→ qax N (d.1,⟨(d.2.val+j)%4,nml (by omega)⟩)=false:= by
   rintro ⟨q,⟨dv,hdv⟩⟩ _
   interval_cases dv <;> dsimp only [qaH,qaN,qaG]
   · cases hb1:qax N (q,1)
     · cases hb2:qax N (q,2)
       · cases hb3:qax N (q,3)
         · exact ⟨4,by omega,by omega,by simp [hb1,hb2,hb3],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
         · exact ⟨3,by omega,by omega,by simp [hb1,hb2,hb3],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
       · exact ⟨2,by omega,by omega,by simp [hb1,hb2],fun j hj1 hj2=> by interval_cases j;exact hb1⟩
     · exact ⟨1,by omega,by omega,by simp [hb1],fun j hj1 hj2=> by omega⟩
   · cases hb2:qax N (q,2)
     · cases hb3:qax N (q,3)
       · cases hb0:qax N (q,0)
         · exact ⟨4,by omega,by omega,by simp [hb2,hb3,hb0],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
         · exact ⟨3,by omega,by omega,by simp [hb2,hb3,hb0],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
       · exact ⟨2,by omega,by omega,by simp [hb2,hb3],fun j hj1 hj2=> by interval_cases j;exact hb2⟩
     · exact ⟨1,by omega,by omega,by simp [hb2],fun j hj1 hj2=> by omega⟩
   · cases hb3:qax N (q,3)
     · cases hb0:qax N (q,0)
       · cases hb1:qax N (q,1)
         · exact ⟨4,by omega,by omega,by simp [hb3,hb0,hb1],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
         · exact ⟨3,by omega,by omega,by simp [hb3,hb0,hb1],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
       · exact ⟨2,by omega,by omega,by simp [hb3,hb0],fun j hj1 hj2=> by interval_cases j;exact hb3⟩
     · exact ⟨1,by omega,by omega,by simp [hb3],fun j hj1 hj2=> by omega⟩
   · cases hb0:qax N (q,0)
     · cases hb1:qax N (q,1)
       · cases hb2:qax N (q,2)
         · exact ⟨4,by omega,by omega,by simp [hb0,hb1,hb2],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
         · exact ⟨3,by omega,by omega,by simp [hb0,hb1,hb2],fun j hj1 hj2=> by interval_cases j <;> assumption⟩
       · exact ⟨2,by omega,by omega,by simp [hb0,hb1],fun j hj1 hj2=> by interval_cases j;exact hb0⟩
     · exact ⟨1,by omega,by omega,by simp [hb0],fun j hj1 hj2=> by omega⟩
  have jm:=qaj (qaH N).D (qaH N).rot (qaH N).qbz;have jn:∀ m:ℕ,∀ dir:Fin 4,(p,dir)∈(qaH N).D →
   (p,⟨(dir.val+m)%4,nml (by omega)⟩)∈(qaH N).D →
   qaD (qaH N).rot (p,dir) (p,⟨(dir.val+m)%4,nml (by omega)⟩):= by
   intro m;induction m using Nat.strong_induction_on with
   | ind m ih =>
    intro dir hd1 hd2
    by_cases hm0:m=0
    · subst hm0;have hf:(⟨(dir.val+0)%4,nml (by omega)⟩:Fin 4)=dir:= by ext;simp [nme dir.isLt]
      rw [hf];exact ⟨0,rfl⟩
    · obtain ⟨t,ht1,ht4,hreq,hskip⟩:=jl (p,dir) hd1;have hmt:t≤ m:= by
       by_contra hlt;push Not at hlt
       have hf:=hskip m (by omega) hlt
       have hv2:=(mf1 hd2).2;rw [hv2] at hf;exact Bool.noConfusion hf
      have jo:(p,⟨(dir.val+t)%4,nml (by omega)⟩)∈(qaH N).D:= by
       rw [← hreq];exact (qaH N).rot_mem _ hd1
      have jp:(⟨((dir.val+t)%4+(m - t))%4,nml (by omega)⟩:Fin 4) =
       ⟨(dir.val+m)%4,nml (by omega)⟩:=Fin.ext (by dsimp only;have:=dir.isLt;omega)
      have jq:=ih (m - t) (by omega) ⟨(dir.val+t)%4,nml (by omega)⟩ jo (jp.symm ▸ hd2)
      rw [jp] at jq;exact jm.2.2 _ hd1 _ jo _ hd2 ⟨1,hreq⟩ jq
  let km:=(dir₂.val+4 - dir₁.val)%4;have jr:(⟨(dir₁.val+km)%4,nml (by omega)⟩:Fin 4)=dir₂:= by ext;dsimp only [km];omega
  have hr:=jn km dir₁ h1 (jr.symm ▸ h2);rw [jr] at hr;obtain ⟨n,hn⟩:=hr
  refine ⟨n,?_⟩
  have js:∀ t:ℕ,∀ gd:qaz N,M₀.rot^[t] (Sum.inl gd)=Sum.inl ((qaH N).rot^[t] gd):= by
   intro t;induction t with
   | zero=>intro _;rfl
   | succ s ihs=>intro gd;rw [its,its];exact ihs _
  rw [js n,hn]
 have jt:∀ a:Fin c,∀ d₁∈M₀.D,∀ d₂∈M₀.D,col₀ d₁=a→ col₀ d₂=a →
  ReflTransGen (fun x y=>x∈M₀.D∧y∈M₀.D ∧
   (M₀.rot x=y∨(M₀.rev x=y∧col₀ y=a))) d₁ d₂:= by
  intro a d₁ hd₁ d₂ hd₂ hc1 hc2;obtain ⟨⟨p₁,dir₁⟩,hp1,rfl⟩:=mi1 hd₁;obtain ⟨⟨p₂,dir₂⟩,hp2,rfl⟩:=mi1 hd₂;have ju:∀ x∈M₀.D,∀ y∈M₀.D,qaD M₀.rot x y →
   ReflTransGen (fun z w=>z∈M₀.D∧w∈M₀.D ∧
    (M₀.rot z=w∨(M₀.rev z=w∧col₀ w=a))) x y:= by
   intro x hx y _ ⟨n,hn⟩;rw [← hn];clear hn
   induction n with
   | zero=>exact ReflTransGen.refl
   | succ s ih =>
    rw [its'];have hsm:M₀.rot^[s] x∈M₀.D:=qad M₀.D M₀.rot M₀.qbz s hx;exact rtl ih ⟨hsm,M₀.rot_mem _ hsm,Or.inl rfl⟩
  have jv:=hconn a p₁ p₂ hc1 hc2;have jw:∀ q₁ q₂,ReflTransGen (fun i j=>qaE N i j∧loc' i=a∧loc' j=a) q₁ q₂ →
   ∀ dr₁ dr₂:Fin 4,(q₁,dr₁)∈(qaH N).D→ (q₂,dr₂)∈(qaH N).D →
   ReflTransGen (fun z w=>z∈M₀.D∧w∈M₀.D ∧
    (M₀.rot z=w∨(M₀.rev z=w∧col₀ w=a))) (Sum.inl (q₁,dr₁)) (Sum.inl (q₂,dr₂)):= by
   intro q₁ q₂ hw
   induction hw with
   | refl =>
    intro dr₁ dr₂ h1 h2;exact ju _ (mi2 ⟨_,h1,rfl⟩) _ (mi2 ⟨_,h2,rfl⟩) (jj q₁ dr₁ dr₂ h1 h2)
   | @tail u w _ huw ih =>
    intro dr₁ dr₂ h1 h2;obtain ⟨du,dw,hdu,hdw,hrev⟩:=je u w huw.1;have c1:=ih dr₁ du h1 hdu;have c2:ReflTransGen (fun z w=>z∈M₀.D∧w∈M₀.D ∧
     (M₀.rot z=w∨(M₀.rev z=w∧col₀ w=a))) (Sum.inl (u,du)) (Sum.inl (w,dw)) :=
     rsg ⟨mi2 ⟨_,hdu,rfl⟩,mi2 ⟨_,hdw,rfl⟩,
      Or.inr ⟨cA Sum.inl hrev,huw.2.2⟩⟩
    have c3:=ju _ (mi2 ⟨_,hdw,rfl⟩) _ (mi2 ⟨_,h2,rfl⟩) (jj w dw dr₂ hdw h2);exact rtr c1 (rtr c2 c3)
  exact jw p₁ p₂ jv dir₁ dir₂ hp1 hp2
 have jx:∀ m:ℕ,∀ M:CMap α,M.numV=m →
  M.qbJ →
  (∀ d∈M.D,col₀ (M.rot d)=col₀ d) →
  (∀ a:Fin c,∃ d∈M.D,col₀ d=a) →
  (∀ a:Fin c,∀ d₁∈M.D,∀ d₂∈M.D,col₀ d₁=a→ col₀ d₂=a →
   ReflTransGen (fun x y=>x∈M.D∧y∈M.D ∧
    (M.rot x=y∨(M.rev x=y∧col₀ y=a))) d₁ d₂) →
  (∀ e:Fin k,u e≠v e→ ∃ d∈M.D,col₀ d=u e∧col₀ (M.rev d)=v e) →
  ∃ M':CMap α,
   M'.qbJ∧M'.numV=c ∧
   (∀ d∈M'.D,col₀ (M'.rot d)=col₀ d) ∧
   (∀ a:Fin c,∃ d∈M'.D,col₀ d=a) ∧
   (∀ d₁∈M'.D,∀ d₂∈M'.D,qaD M'.rot d₁ d₂↔col₀ d₁=col₀ d₂) ∧
   (∀ e:Fin k,u e≠v e→ ∃ d∈M'.D,col₀ d=u e∧col₀ (M'.rev d)=v e):= by
  intro m;induction m using Nat.strong_induction_on with
  | ind m ih =>
   intro M hm hg hcr hsurj hmono hed;have jy:∀ x∈M.D,∀ y∈M.D,qaD M.rot x y→ col₀ x=col₀ y:= by
    intro x hx y _ ⟨n,hn⟩;rw [← hn];clear hn;induction n with
    | zero=>rfl
    | succ s ihs =>
     rw [its',hcr _ (qad M.D M.rot M.qbz s hx),ihs]
   by_cases hex:∃ d₀∈M.D,col₀ d₀=col₀ (M.rev d₀)∧¬ qaD M.rot d₀ (M.rev d₀)
   · obtain ⟨d₀,hd₀,hsame_c,hnl⟩:=hex;have jz:c≤ M.numV:= by
      have jA:Injective (fun a:Fin c =>
       qau M.D M.rot (Classical.choose (hsurj a))):= by
       intro a₁ a₂ h;have h1:=Classical.choose_spec (hsurj a₁);have h2:=Classical.choose_spec (hsurj a₂);have jB:=(qE M.D M.rot M.qbz h1.1 h2.1).mp h;rw [← h1.2,← h2.2];exact jy _ h1.1 _ h2.1 jB
      have jC:(univ:Finset (Fin c)).image (fun a=>qau M.D M.rot (Classical.choose (hsurj a))) ⊆
       M.D.image (qau M.D M.rot):= by
       intro C hC;obtain ⟨a,_,rfl⟩:=mi1 hC;exact mi2 ⟨_,(Classical.choose_spec (hsurj a)).1,rfl⟩
      calc c=(univ:Finset (Fin c)).card:= by simp
       _=((univ:Finset (Fin c)).image (fun a=>qau M.D M.rot (Classical.choose (hsurj a)))).card :=
          (card_image_of_injective _ jA).symm
       _≤ M.numV:=card_le_card jC
     have jD:1≤ M.numF:= by
      obtain ⟨dx,hdx⟩:=hg.1.1;exact card_pos.mpr ⟨qau M.D M.face dx,mi2 ⟨dx,hdx,rfl⟩⟩
     have he2:2≤ M.numE:= by have:=hg.2;omega
     obtain ⟨h1,h2,hg',hV',_,_⟩:=M.qaV d₀ hd₀ hg he2 hnl;let M':=M.qbp d₀ hd₀ h1 h2;have jE:M.rev d₀∈M.D:=M.rev_mem d₀ hd₀;have jF:M.rev d₀≠d₀:=M.rev_nfp d₀ hd₀;have jG:∀ z∈M.D,col₀ (qay M.rot d₀ (M.rev d₀) z)=col₀ z:= by
      intro z hz;dsimp only [qay,qaF]
      split_ifs with hz1 hz2
      · rw [hz1,hcr _ jE,hsame_c]
      · rw [hz2,hcr _ hd₀,← hsame_c]
      · exact hcr z hz
     have hcr':∀ d∈M'.D,col₀ (M'.rot d)=col₀ d:= by
      let g:=qay M.rot d₀ (M.rev d₀);have jI:qaK M.D g:=qX M.D M.rot M.qbz hd₀ jE;have jJ:∀ f:α→ α,∀ S:Finset α,(∀ z∈S,f z∈S∧col₀ (f z)=col₀ z) →
       ∀ a∈S,∀ z∈S,qaB f a z∈S∧col₀ (qaB f a z)=col₀ z:= by
       intro f S hf a ha z hz;dsimp only [qaB]
       split_ifs with hfa
       · exact ⟨(hf a ha).1,(hf a ha).2.trans (hfa ▸ (hf z hz).2)⟩
       · exact hf z hz
      have jK:∀ z∈M.D,g z∈M.D∧col₀ (g z)=col₀ z:= fun z hz=>⟨jI.1 z hz,jG z hz⟩;have jL:=jJ g M.D jK d₀ hd₀;have jM:=jJ (qaB g d₀) M.D jL (M.rev d₀) jE;intro d hd;rw [M.qaY d₀ hd₀ h1 h2 hd];exact (jM d (esub _ _ (esub _ _ hd))).2
     have jN:=qq M.D M.rot M.qbz hd₀ jE hnl;let g:=qay M.rot d₀ (M.rev d₀);have jI:qaK M.D g:=qX M.D M.rot M.qbz hd₀ jE;have jO:g d₀≠d₀:= by
      dsimp only [g,qay,qaF];simp only [↓reduceIte];intro h;exact hnl ((qaj M.D M.rot M.qbz).2.1 _ jE _ hd₀ ⟨1,h⟩)
     have jP:qaB g d₀ (M.rev d₀)≠M.rev d₀:= by
      dsimp only [qaB,g,qay,qaF];simp only [jF,↓reduceIte]
      split_ifs with hrt
      · intro h;have jQ:∀ x,M.qbG d₀ x→ x=d₀∨x=M.rev d₀:= by
         intro x hx;induction hx with
         | refl=>exact Or.inl rfl
         | tail _ hs ihx =>
          rcases ihx with rfl | rfl
          · rcases hs with rfl | rfl
            · exact Or.inl hrt
            · exact Or.inr rfl
          · rcases hs with rfl | rfl
            · exact Or.inr h
            · exact Or.inl (M.rev_inv d₀ hd₀)
        have jC:M.D⊆({d₀,M.rev d₀}:Finset α):= fun x hx=> by
         simp only [mem_insert,mem_singleton];exact jQ x (hg.1.2 d₀ hd₀ x hx)
        have:=card_le_card jC
        have h2c:({d₀,M.rev d₀}:Finset α).card≤ 2:=Finset.card_le_two
        have:=M.card_even;omega
      · intro h;exact hnl ⟨1,h⟩
     have jR:∀ x∈M'.D,∀ y∈M'.D,qaD g x y→ qaD M'.rot x y:= by
      intro x hx y hy hxy;have hb1:qaK (M.D.erase d₀) (qaB g d₀):=qae M.D g jI hd₀ jO;have jS:M.rev d₀∈M.D.erase d₀:=me2 ⟨jF,jE⟩;have jT:=(qz M.D g jI hd₀ jO x (esub _ _ hx) y (esub _ _ hy)).mpr hxy;have jU:=(qz (M.D.erase d₀) (qaB g d₀) hb1 jS jP x hx y hy).mpr jT;obtain ⟨n,hn⟩:=jU
      refine ⟨n,?_⟩
      have js:∀ t:ℕ,∀ z∈M'.D,M'.rot^[t] z=(qaB (qaB g d₀) (M.rev d₀))^[t] z:= by
       intro t;induction t with
       | zero=>intro _ _;rfl
       | succ s ihs =>
        intro z hz;rw [its,its,M.qaY d₀ hd₀ h1 h2 hz];exact ihs _ ((M.qaY d₀ hd₀ h1 h2 hz) ▸ M'.rot_mem z hz)
      exact (js n x hx).trans hn
     have jV:∃ w∈M'.D,col₀ w=col₀ d₀:= by
      have jW:∃ b:Fin c,b≠col₀ d₀:= by
       by_cases h0:(⟨0,by omega⟩:Fin c)=col₀ d₀
       · exact ⟨⟨1,by omega⟩,fun h=> by have:=cA Fin.val (h.trans h0.symm);simp at this⟩
       · exact ⟨⟨0,by omega⟩,h0⟩
      obtain ⟨b,hb_ne⟩:=jW;obtain ⟨db,hdb,hcb⟩:=hsurj b;have jv:=hg.1.2 d₀ hd₀ db hdb;have jX:∃ x∈M.D,col₀ x=col₀ d₀∧col₀ (M.rev x)≠col₀ d₀:= by
       have jY:col₀ db≠col₀ d₀:=hcb.symm ▸ hb_ne
       clear hsurj hmono hed hcb hb_ne b
       induction jv with
       | refl=>exact ab rfl jY
       | @tail y z hdy hs ihy =>
        have hyD:y∈M.D:=M.qbt hd₀ hdy
        by_cases hyc:col₀ y=col₀ d₀
        · rcases hs with rfl | rfl
          · rw [hcr y hyD] at jY;exact ab hyc jY
          · exact ⟨y,hyD,hyc,jY⟩
        · exact ihy hyD hyc
      obtain ⟨x,hxD,hxc,hxrc⟩:=jX;have hx1:x≠d₀:= fun h=>hxrc (h ▸ hsame_c.symm);have hx2:x≠M.rev d₀:= fun h=>hxrc (by rw [h,M.rev_inv d₀ hd₀])
      exact ⟨x,me2 ⟨hx2,me2 ⟨hx1,hxD⟩⟩,hxc⟩
     have hsurj':∀ a:Fin c,∃ d∈M'.D,col₀ d=a:= by
      intro a
      by_cases ha:a=col₀ d₀
      · rw [ha];exact jV
      · obtain ⟨d,hd,hcd⟩:=hsurj a;have hd1:d≠d₀:= fun h=>ha (hcd.symm.trans (cA col₀ h));have hd2:d≠M.rev d₀:= fun h=>ha (hcd.symm.trans ((cA col₀ h).trans hsame_c.symm));exact ⟨d,me2 ⟨hd2,me2 ⟨hd1,hd⟩⟩,hcd⟩
     have hed':∀ e:Fin k,u e≠v e→ ∃ d∈M'.D,col₀ d=u e∧col₀ (M'.rev d)=v e:= by
      intro e he;obtain ⟨d,hd,hdu,hdv⟩:=hed e he;have hd1:d≠d₀:= fun h=>he (hdu.symm.trans ((cA col₀ h).trans (hsame_c.trans ((cA (fun z=>col₀ (M.rev z)) h.symm).trans hdv))));have hd2:d≠M.rev d₀:= fun h=>he (hdu.symm.trans ((cA col₀ h).trans (hsame_c.symm.trans (by rw [← M.rev_inv d₀ hd₀,← h];exact hdv))))
      exact ⟨d,me2 ⟨hd2,me2 ⟨hd1,hd⟩⟩,hdu,hdv⟩
     have hmono':∀ a:Fin c,∀ d₁∈M'.D,∀ d₂∈M'.D,col₀ d₁=a→ col₀ d₂=a →
      ReflTransGen (fun x y=>x∈M'.D∧y∈M'.D ∧
       (M'.rot x=y∨(M'.rev x=y∧col₀ y=a))) d₁ d₂:= by
      intro a d₁ hd₁ d₂ hd₂ hc1 hc2;have jac:∀ x∈M'.D,∀ y∈M'.D,qaD M'.rot x y →
       ReflTransGen (fun z w=>z∈M'.D∧w∈M'.D ∧
        (M'.rot z=w∨(M'.rev z=w∧col₀ w=a))) x y:= by
       intro x hx y _ ⟨n,hn⟩;rw [← hn];clear hn
       induction n with
       | zero=>exact ReflTransGen.refl
       | succ s ihs =>
        rw [its'];have hsm:M'.rot^[s] x∈M'.D:=qad M'.D M'.rot M'.qbz s hx;exact rtl ihs ⟨hsm,M'.rot_mem _ hsm,Or.inl rfl⟩
      have jad:=qaj M.D g jI;obtain ⟨w_rep,hw_mem,hw_col⟩:=jV;have hwD:w_rep∈M.D:=esub _ _ (esub _ _ hw_mem);have jae:∀ z∈M.D,∃ r∈M'.D,qaD g z r:= by
       intro z hz
       by_cases hz1:z=d₀
       · rw [hz1];have hgd:g d₀∈M.D:=jI.1 d₀ hd₀
         by_cases h1r:g d₀=M.rev d₀
         · have hg2:g (M.rev d₀)∈M'.D:= by
            have jaf:g (M.rev d₀)≠d₀:= by
             intro he
             have:qaB g d₀ (M.rev d₀)=M.rev d₀:= by dsimp only [qaB];simp only [he,↓reduceIte,h1r]
             exact jP this
            have jag:g (M.rev d₀)≠M.rev d₀:= fun he=>jF (jI.2 jE hd₀ (he.trans h1r.symm));exact me2 ⟨jag,me2 ⟨jaf,jI.1 _ jE⟩⟩
           exact ⟨g (M.rev d₀),hg2,⟨2,by rw [its,iterate_one,h1r]⟩⟩
         · exact ⟨g d₀,me2 ⟨h1r,me2 ⟨jO,hgd⟩⟩,⟨1,rfl⟩⟩
       · by_cases hz2:z=M.rev d₀
         · rw [hz2];have hgr:g (M.rev d₀)∈M.D:=jI.1 _ jE
           by_cases h1d:g (M.rev d₀)=d₀
           · have hg2:g d₀∈M'.D:= by
              have jag:g d₀≠M.rev d₀:= by
               intro he
               have:qaB g d₀ (M.rev d₀)=M.rev d₀:= by dsimp only [qaB];simp only [h1d,↓reduceIte,he]
               exact jP this
              exact me2 ⟨jag,me2 ⟨jO,jI.1 d₀ hd₀⟩⟩
             exact ⟨g d₀,hg2,⟨2,by rw [its,iterate_one,h1d]⟩⟩
           · have jag:g (M.rev d₀)≠M.rev d₀:= by
              intro he;have:qaB g d₀ (M.rev d₀)=M.rev d₀:= by dsimp only [qaB];simp only [he,jF,↓reduceIte]
              exact jP this
             exact ⟨g (M.rev d₀),me2 ⟨jag,me2 ⟨h1d,hgr⟩⟩,⟨1,rfl⟩⟩
         · exact ⟨z,me2 ⟨hz2,me2 ⟨hz1,hz⟩⟩,jad.1 z hz⟩
      let rep:α→ α:= fun z=>if h:z∈M'.D then z else if hD:z∈M.D then Classical.choose (jae z hD) else z
      have jah:∀ z∈M.D,rep z∈M'.D:= by
       intro z hz;dsimp only [rep];split_ifs with h1'
       · exact h1'
       · exact (Classical.choose_spec (jae z hz)).1
      have jai:∀ z∈M.D,qaD g z (rep z):= by
       intro z hz;dsimp only [rep];split_ifs with h1'
       · exact jad.1 z hz
       · exact (Classical.choose_spec (jae z hz)).2
      have jaj:d₁∈M.D:=esub _ _ (esub _ _ hd₁);have jak:d₂∈M.D:=esub _ _ (esub _ _ hd₂);have hw:=hmono a d₁ jaj d₂ jak hc1 hc2;have jw:∀ z,ReflTransGen (fun x y=>x∈M.D∧y∈M.D ∧
       (M.rot x=y∨(M.rev x=y∧col₀ y=a))) d₁ z →
       ReflTransGen (fun x y=>x∈M'.D∧y∈M'.D ∧
        (M'.rot x=y∨(M'.rev x=y∧col₀ y=a))) (rep d₁) (rep z):= by
       intro z hdz;induction hdz with
       | refl=>exact ReflTransGen.refl
       | @tail x y _ hxy ihz =>
        have hrx:=jah x hxy.1;have hry:=jah y hxy.2.1;have jal:rep x∈M.D:=esub _ _ (esub _ _ hrx);have jam:rep y∈M.D:=esub _ _ (esub _ _ hry)
        rcases hxy.2.2 with hrot_xy | ⟨hrev_xy,hcy⟩
        · have jan:qaD g x y:=jN.2 x hxy.1 y hxy.2.1 ⟨1,hrot_xy⟩;have jao:qaD g (rep x) (rep y) :=
           jad.2.2 _ jal x hxy.1 _ jam (jad.2.1 x hxy.1 _ jal (jai x hxy.1))
            (jad.2.2 x hxy.1 y hxy.2.1 _ jam jan (jai y hxy.2.1))
          exact rtr ihz (jac _ hrx _ hry (jR _ hrx _ hry jao))
        · by_cases hxd:x=d₀
          · have hyr:y=M.rev d₀:=hrev_xy.symm.trans (cA M.rev hxd);rw [hxd] at ihz hrx jal;rw [hyr] at hry jam ⊢;have jao:qaD g (rep d₀) (rep (M.rev d₀)) :=
             jad.2.2 _ jal d₀ hd₀ _ jam (jad.2.1 d₀ hd₀ _ jal (jai d₀ hd₀))
              (jad.2.2 d₀ hd₀ (M.rev d₀) jE _ jam jN.1 (jai _ jE))
            exact rtr ihz (jac _ hrx _ hry (jR _ hrx _ hry jao))
          · by_cases hxr:x=M.rev d₀
            · have hyd:y=d₀:=hrev_xy.symm.trans ((cA M.rev hxr).trans (M.rev_inv d₀ hd₀));rw [hxr] at ihz hrx jal;rw [hyd] at hry jam ⊢;have jao:qaD g (rep (M.rev d₀)) (rep d₀) :=
               jad.2.2 _ jal (M.rev d₀) jE _ jam (jad.2.1 _ jE _ jal (jai _ jE))
                (jad.2.2 _ jE d₀ hd₀ _ jam (jad.2.1 d₀ hd₀ _ jE jN.1) (jai d₀ hd₀))
              exact rtr ihz (jac _ hrx _ hry (jR _ hrx _ hry jao))
            · have hxM':x∈M'.D:=me2 ⟨hxr,me2 ⟨hxd,hxy.1⟩⟩;have hyM':y∈M'.D:=hrev_xy ▸ M'.rev_mem x hxM';have jar:rep x=x:= by dsimp only [rep];simp only [hxM',↓reduceDIte]
              have jas:rep y=y:= by dsimp only [rep];simp only [hyM',↓reduceDIte]
              rw [jar] at ihz;rw [jas];exact rtl ihz ⟨hxM',hyM',Or.inr ⟨hrev_xy,hcy⟩⟩
      have jr:=jw d₂ hw;have hr1:rep d₁=d₁:= by dsimp only [rep];simp only [hd₁,↓reduceDIte]
      have hr2:rep d₂=d₂:= by dsimp only [rep];simp only [hd₂,↓reduceDIte]
      rwa [hr1,hr2] at jr
     have hV'':M'.numV+1=M.numV:=hV';exact ih M'.numV (by omega) M' rfl hg' hcr' hsurj' hmono' hed'
   · push Not at hex;have jau:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col₀ d₁=col₀ d₂:= by
      intro d₁ hd₁ d₂ hd₂
      refine ⟨jy d₁ hd₁ d₂ hd₂,fun hceq=>?_⟩
      have hw:=hmono (col₀ d₁) d₁ hd₁ d₂ hd₂ rfl hceq.symm;have jm:=qaj M.D M.rot M.qbz
      clear hd₂ hceq
      induction hw with
      | refl=>exact jm.1 d₁ hd₁
      | @tail x y hdx hxy ihw =>
       have hcx:col₀ x=col₀ d₁:=(jy d₁ hd₁ x hxy.1 ihw).symm
       rcases hxy.2.2 with hrot_xy | ⟨hrev_xy,hcy⟩
       · exact jm.2.2 d₁ hd₁ x hxy.1 y hxy.2.1 ihw ⟨1,hrot_xy⟩
       · have jav:qaD M.rot x (M.rev x):=hex x hxy.1 (by rw [hcx,hrev_xy,hcy])
         rw [hrev_xy] at jav;exact jm.2.2 d₁ hd₁ x hxy.1 y hxy.2.1 ihw jav
     have jaw:M.numV=c:= by
      have him:M.D.image (qau M.D M.rot) =
       (univ:Finset (Fin c)).image (fun a=>M.D.filter (fun z=>col₀ z=a)):= by
       ext C;simp only [mem_image,mem_univ,true_and];constructor
       · rintro ⟨d,hd,rfl⟩
         refine ⟨col₀ d,?_⟩
         ext z;simp only [qau,mem_filter];exact and_congr_right fun hz =>
          ⟨fun h=>(jau d hd z hz).mpr h.symm,fun h=>((jau d hd z hz).mp h).symm⟩
       · rintro ⟨a,rfl⟩;obtain ⟨d,hd,hcd⟩:=hsurj a
         refine ⟨d,hd,?_⟩
         ext z;simp only [qau,mem_filter];exact and_congr_right fun hz =>
          ⟨fun h=>((jau d hd z hz).mp h).symm.trans hcd,fun h=>(jau d hd z hz).mpr (hcd.trans h.symm)⟩
      have jA:Injective (fun a:Fin c=>M.D.filter (fun z=>col₀ z=a)):= by
       intro a₁ a₂ h;dsimp only at h;obtain ⟨d,hd,hcd⟩:=hsurj a₁;have hm:d∈M.D.filter (fun z=>col₀ z=a₁):=mf2 ⟨hd,hcd⟩;rw [h] at hm;exact hcd.symm.trans (mf1 hm).2
      dsimp only [CMap.numV,qaw];rw [him,card_image_of_injective _ jA,card_univ,Fintype.card_fin]
     exact ⟨M,hg,jaw,hcr,hsurj,jau,hed⟩
 obtain ⟨M₁,hg1,hV1,hcr1,hsurj1,horb1,hed1⟩:=jx M₀.numV M₀ rfl ja jb jd jt ji;have jax:∀ m:ℕ,∀ M:CMap α,M.numE=m →
  M.qbJ→ M.numV=c →
  (∀ d∈M.D,col₀ (M.rot d)=col₀ d) →
  (∀ a:Fin c,∃ d∈M.D,col₀ d=a) →
  (∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col₀ d₁=col₀ d₂) →
  (∀ e:Fin k,u e≠v e→ ∃ d∈M.D,col₀ d=u e∧col₀ (M.rev d)=v e) →
  ∃ M':CMap α,
   M'.qbJ∧M'.qbD∧M'.numV=c ∧
   (∀ d∈M'.D,col₀ (M'.rot d)=col₀ d) ∧
   (∀ a:Fin c,∃ d∈M'.D,col₀ d=a) ∧
   (∀ d₁∈M'.D,∀ d₂∈M'.D,qaD M'.rot d₁ d₂↔col₀ d₁=col₀ d₂) ∧
   (∀ e:Fin k,u e≠v e→ ∃ d∈M'.D,col₀ d=u e∧col₀ (M'.rev d)=v e):= by
  intro m;induction m using Nat.strong_induction_on with
  | ind m ih =>
   intro M hm hg hVc hcr hsurj jB hed;have jD:1≤ M.numF:= by
    obtain ⟨dx,hdx⟩:=hg.1.1;exact card_pos.mpr ⟨qau M.D M.face dx,mi2 ⟨dx,hdx,rfl⟩⟩
   have he2:2≤ M.numE:= by have:=hg.2;omega
   have jay:∀ d₀∈M.D,
    (∃ w∈M.D,w≠d₀∧w≠M.rev d₀∧col₀ w=col₀ d₀) →
    (∃ w∈M.D,w≠d₀∧w≠M.rev d₀∧col₀ w=col₀ (M.rev d₀)) →
    (col₀ d₀=col₀ (M.rev d₀)∨∃ d₂∈M.D,d₂≠d₀∧d₂≠M.rev d₀∧col₀ d₂=col₀ d₀∧col₀ (M.rev d₂)=col₀ (M.rev d₀)) →
    ∃ M':CMap α,M'.numE < M.numE∧M'.qbJ∧M'.numV=c ∧
     (∀ d∈M'.D,col₀ (M'.rot d)=col₀ d) ∧
     (∀ a:Fin c,∃ d∈M'.D,col₀ d=a) ∧
     (∀ d₁∈M'.D,∀ d₂∈M'.D,qaD M'.rot d₁ d₂↔col₀ d₁=col₀ d₂) ∧
     (∀ e:Fin k,u e≠v e→ ∃ d∈M'.D,col₀ d=u e∧col₀ (M'.rev d)=v e):= by
    intro d₀ hd₀ ⟨w₁,hw1D,hw1_1,hw1_2,hw1_c⟩ ⟨w₂,hw2D,hw2_1,hw2_2,hw2_c⟩ hred;have jE:M.rev d₀∈M.D:=M.rev_mem d₀ hd₀;have jF:M.rev d₀≠d₀:=M.rev_nfp d₀ hd₀;have h1:M.rot d₀≠d₀:= by
     intro hfix;have js:∀ t:ℕ,M.rot^[t] d₀=d₀:= by
      intro t;induction t with | zero=>rfl | succ s ihs=>rw [its',ihs,hfix]
     obtain ⟨t,ht⟩:=(jB d₀ hd₀ w₁ hw1D).mpr hw1_c.symm;exact hw1_1 ((js t).symm.trans ht).symm
    have h2:qaB M.rot d₀ (M.rev d₀)≠M.rev d₀:= by
     intro hsp;dsimp only [qaB] at hsp;split_ifs at hsp with hrr
     · have js:∀ t:ℕ,M.rot^[t] (M.rev d₀)=d₀∨M.rot^[t] (M.rev d₀)=M.rev d₀:= by
        intro t;induction t with
        | zero=>exact Or.inr rfl
        | succ s ihs=>rw [its'];rcases ihs with h | h <;> rw [h] <;> [exact Or.inr hsp;exact Or.inl hrr]
       obtain ⟨t,ht⟩:=(jB (M.rev d₀) jE w₂ hw2D).mpr hw2_c.symm
       rcases js t with h | h
       · exact hw2_1 (h.symm.trans ht).symm
       · exact hw2_2 (h.symm.trans ht).symm
     · have js:∀ t:ℕ,M.rot^[t] (M.rev d₀)=M.rev d₀:= by
        intro t;induction t with | zero=>rfl | succ s ihs=>rw [its',ihs,hsp]
       obtain ⟨t,ht⟩:=(jB (M.rev d₀) jE w₂ hw2D).mpr hw2_c.symm;exact hw2_2 ((js t).symm.trans ht).symm
    let M':=M.qbw d₀ hd₀ h1 h2;have hE':M'.numE+1=M.numE:=M.qbk d₀ hd₀ h1 h2;have hV':M'.numV=M.numV:=M.qbj d₀ hd₀ h1 h2;have hb1:qaK (M.D.erase d₀) (qaB M.rot d₀):=qae M.D M.rot M.qbz hd₀ h1;have jS:M.rev d₀∈M.D.erase d₀:=me2 ⟨jF,jE⟩;have jB':∀ x∈M'.D,∀ y∈M'.D,qaD M'.rot x y↔col₀ x=col₀ y:= by
     intro x hx y hy;have h1o:=qz (M.D.erase d₀) (qaB M.rot d₀) hb1 jS h2 x hx y hy;have h2o:=qz M.D M.rot M.qbz hd₀ h1 x (esub _ _ hx) y (esub _ _ hy);exact h1o.trans (h2o.trans (jB x (esub _ _ (esub _ _ hx)) y (esub _ _ (esub _ _ hy))))
    have hcr':∀ x∈M'.D,col₀ (M'.rot x)=col₀ x:= fun x hx =>
     ((jB' x hx (M'.rot x) (M'.rot_mem x hx)).mp ⟨1,rfl⟩).symm
    have hw1M':w₁∈M'.D:=me2 ⟨hw1_2,me2 ⟨hw1_1,hw1D⟩⟩;have hw2M':w₂∈M'.D:=me2 ⟨hw2_2,me2 ⟨hw2_1,hw2D⟩⟩;have hsurj':∀ a:Fin c,∃ d∈M'.D,col₀ d=a:= by
     intro a
     by_cases ha1:a=col₀ d₀
     · exact ⟨w₁,hw1M',hw1_c.trans ha1.symm⟩
     · by_cases ha2:a=col₀ (M.rev d₀)
       · exact ⟨w₂,hw2M',hw2_c.trans ha2.symm⟩
       · obtain ⟨d,hd,hcd⟩:=hsurj a;exact ⟨d,me2 ⟨fun h=>ha2 (hcd.symm.trans (cA col₀ h)),
          me2 ⟨fun h=>ha1 (hcd.symm.trans (cA col₀ h)),hd⟩⟩,hcd⟩
    have hconn':M'.qbK:= by
     let rep:α→ α:= fun z =>
      if z=d₀ then w₁ else if z=M.rev d₀ then w₂ else z
     have jah:∀ z∈M.D,rep z∈M'.D:= by
      intro z hz;dsimp only [rep];split_ifs with h1' h2'
      · exact hw1M'
      · exact hw2M'
      · exact me2 ⟨h2',me2 ⟨h1',hz⟩⟩
     have jaD:∀ z∈M.D,col₀ (rep z)=col₀ z:= by
      intro z _;dsimp only [rep];split_ifs with h1' h2'
      · rw [h1'];exact hw1_c
      · rw [h2'];exact hw2_c
      · rfl
     have jaE:M'.qbG w₁ w₂:= by
      rcases hred with hsame | ⟨d₂,jak,hd2_1,hd2_2,hd2_c1,hd2_c2⟩
      · exact M'.qaS ((jB' w₁ hw1M' w₂ hw2M').mpr (hw1_c.trans (hsame.trans hw2_c.symm)))
      · have hd2M':d₂∈M'.D:=me2 ⟨hd2_2,me2 ⟨hd2_1,jak⟩⟩;have c1:=M'.qaS ((jB' w₁ hw1M' d₂ hd2M').mpr (hw1_c.trans hd2_c1.symm));have c2:M'.qbG d₂ (M'.rev d₂):=rsg (Or.inr rfl);have c3:=M'.qaS ((jB' (M'.rev d₂) (M'.rev_mem d₂ hd2M') w₂ hw2M').mpr (hd2_c2.trans hw2_c.symm));exact rtr c1 (rtr c2 c3)
     refine ⟨⟨w₁,hw1M'⟩,fun a ha b hb=>?_⟩
     have haD:a∈M.D:=esub _ _ (esub _ _ ha);have hbD:b∈M.D:=esub _ _ (esub _ _ hb);have jw:∀ x,M.qbG a x→ M'.qbG (rep a) (rep x):= by
      intro x hax;induction hax with
      | refl=>exact ReflTransGen.refl
      | @tail y z hay hs ihy =>
       have hyD:y∈M.D:=M.qbt haD hay
       rcases hs with rfl | rfl
       · have jl:=M'.qaS ((jB' _ (jah y hyD) _ (jah _ (M.rot_mem y hyD))).mpr
          ((jaD y hyD).trans ((hcr y hyD).symm.trans (jaD _ (M.rot_mem y hyD)).symm)))
         exact rtr ihy jl
       · by_cases hyd:y=d₀
         · rw [hyd] at ihy ⊢;have h1':rep d₀=w₁:= by dsimp only [rep];simp
           have h2':rep (M.rev d₀)=w₂:= by dsimp only [rep];simp [jF]
           rw [h1'] at ihy;rw [h2'];exact rtr ihy jaE
         · by_cases hyr:y=M.rev d₀
           · rw [hyr] at ihy ⊢;have h1':rep (M.rev d₀)=w₂:= by dsimp only [rep];simp [jF]
             have h2':rep (M.rev (M.rev d₀))=w₁:= by rw [M.rev_inv d₀ hd₀];dsimp only [rep];simp
             rw [h1'] at ihy;rw [h2'];exact rtr ihy (M'.qbq hw1M' jaE)
           · have hyM':y∈M'.D:=me2 ⟨hyr,me2 ⟨hyd,hyD⟩⟩;have hryM':M.rev y∈M'.D:=M'.rev_mem y hyM';have h1':rep y=y:= by dsimp only [rep];simp [hyd,hyr]
             have h2':rep (M.rev y)=M.rev y:= by
              dsimp only [rep];simp [(me1 (me1 hryM').2).1,(me1 hryM').1]
             rw [h1'] at ihy;rw [h2'];exact rtl ihy (Or.inr rfl)
     have jr:=jw b (hg.1.2 a haD b hbD);have hra:rep a=a:= by dsimp only [rep];simp [(me1 (me1 ha).2).1,(me1 ha).1]
     have hrb:rep b=b:= by dsimp only [rep];simp [(me1 (me1 hb).2).1,(me1 hb).1]
     rwa [hra,hrb] at jr
    have hg':M'.qbJ:=(M.qaQ d₀ hd₀ hg he2 h1 h2 hconn').2;have hed':∀ e:Fin k,u e≠v e→ ∃ d∈M'.D,col₀ d=u e∧col₀ (M'.rev d)=v e:= by
     intro e he;obtain ⟨d,hd,hdu,hdv⟩:=hed e he
     by_cases hd1:d=d₀
     · subst hd1
       rcases hred with hsame | ⟨d₂,jak,hd2_1,hd2_2,hd2_c1,hd2_c2⟩
       · exact ab (hdu.symm.trans (hsame.trans hdv)) he
       · exact ⟨d₂,me2 ⟨hd2_2,me2 ⟨hd2_1,jak⟩⟩,hd2_c1.trans hdu,hd2_c2.trans hdv⟩
     · by_cases hd2:d=M.rev d₀
       · subst hd2
         rcases hred with hsame | ⟨d₂,jak,hd2_1,hd2_2,hd2_c1,hd2_c2⟩
         · rw [M.rev_inv d₀ hd₀] at hdv;exact ab (hdu.symm.trans (hsame.symm.trans hdv)) he
         · have hd2M':d₂∈M'.D:=me2 ⟨hd2_2,me2 ⟨hd2_1,jak⟩⟩
           refine ⟨M'.rev d₂,M'.rev_mem d₂ hd2M',hd2_c2.trans hdu,?_⟩
           rw [M'.rev_inv d₂ hd2M'];exact hd2_c1.trans (by rw [← M.rev_inv d₀ hd₀];exact hdv)
       · exact ⟨d,me2 ⟨hd2,me2 ⟨hd1,hd⟩⟩,hdu,hdv⟩
    exact ⟨M',by omega,hg',hV'.trans hVc,hcr',hsurj',jB',hed'⟩
   by_cases jav:∃ d₀∈M.D,col₀ d₀=col₀ (M.rev d₀)
   · obtain ⟨d₀,hd₀,hsame⟩:=jav;have jaH:∃ w∈M.D,w≠d₀∧w≠M.rev d₀∧col₀ w=col₀ d₀:= by
      have jW:∃ b:Fin c,b≠col₀ d₀:= by
       by_cases h0:(⟨0,by omega⟩:Fin c)=col₀ d₀
       · exact ⟨⟨1,by omega⟩,fun h=> by have:=cA Fin.val (h.trans h0.symm);simp at this⟩
       · exact ⟨⟨0,by omega⟩,h0⟩
      obtain ⟨b,hb_ne⟩:=jW;obtain ⟨db,hdb,hcb⟩:=hsurj b;have jv:=hg.1.2 d₀ hd₀ db hdb;have jX:∃ x∈M.D,col₀ x=col₀ d₀∧col₀ (M.rev x)≠col₀ d₀:= by
       have jY:col₀ db≠col₀ d₀:=hcb.symm ▸ hb_ne
       clear hsurj hed hcb hb_ne b
       induction jv with
       | refl=>exact ab rfl jY
       | @tail y z hdy hs ihy =>
        have hyD:y∈M.D:=M.qbt hd₀ hdy
        by_cases hyc:col₀ y=col₀ d₀
        · rcases hs with rfl | rfl
          · rw [hcr y hyD] at jY;exact ab hyc jY
          · exact ⟨y,hyD,hyc,jY⟩
        · exact ihy hyD hyc
      obtain ⟨x,hxD,hxc,hxrc⟩:=jX;exact ⟨x,hxD,fun h=>hxrc (h ▸ hsame.symm),fun h=>hxrc (by rw [h,M.rev_inv d₀ hd₀]),hxc⟩
     obtain ⟨w,hwD,hw1,hw2,hwc⟩:=jaH;obtain ⟨M',hlt,hg',hVc',hcr',hsurj',jB',hed'⟩ :=
      jay d₀ hd₀ ⟨w,hwD,hw1,hw2,hwc⟩ ⟨w,hwD,hw1,hw2,hwc.trans hsame⟩ (Or.inl hsame)
     exact ih M'.numE (by omega) M' rfl hg' hVc' hcr' hsurj' jB' hed'
   · push Not at jav
     by_cases hpar:∃ d₁∈M.D,∃ d₂∈M.D,d₁≠d₂∧col₀ d₁=col₀ d₂∧col₀ (M.rev d₁)=col₀ (M.rev d₂)
     · obtain ⟨d₁,hd1,d₂,hd2,hne12,hc1,hc2⟩:=hpar;have jaI:d₂≠M.rev d₁:= fun h=>jav d₁ hd1 (hc1.trans (cA col₀ h));have jaJ:M.rev d₂≠d₁:= fun h=>jav d₂ hd2 (by rw [h];exact hc1.symm)
       have jaK:M.rev d₂≠M.rev d₁:= fun h=>hne12 (M.qby.2 hd1 hd2 h.symm);obtain ⟨M',hlt,hg',hVc',hcr',hsurj',jB',hed'⟩ :=
        jay d₁ hd1 ⟨d₂,hd2,hne12.symm,jaI,hc1.symm⟩
         ⟨M.rev d₂,M.rev_mem d₂ hd2,jaJ,jaK,hc2.symm⟩
         (Or.inr ⟨d₂,hd2,hne12.symm,jaI,hc1.symm,hc2.symm⟩)
       exact ih M'.numE (by omega) M' rfl hg' hVc' hcr' hsurj' jB' hed'
     · push Not at hpar;have jaL:M.qbD:= by
        refine ⟨fun d hd h=>jav d hd ((jB d hd (M.rev d) (M.rev_mem d hd)).mp h),
         fun d₁ hd1 d₂ hd2 h1 h2=>?_⟩
        by_contra hne
        exact hpar d₁ hd1 d₂ hd2 hne ((jB d₁ hd1 d₂ hd2).mp h1)
         ((jB (M.rev d₁) (M.rev_mem d₁ hd1) (M.rev d₂) (M.rev_mem d₂ hd2)).mp h2)
       exact ⟨M,hg,jaL,hVc,hcr,hsurj,jB,hed⟩
 obtain ⟨M₂,hg2,hs2,hV2,hcr2,hsurj2,horb2,hed2⟩:=jax M₁.numE M₁ rfl hg1 hV1 hcr1 hsurj1 horb1 hed1;exact ⟨M₂,col₀,hg2,hs2,hV2,hcr2,hsurj2,horb2,hed2⟩
end GridToSimpleMap
section MinorAndTriangulation
variable {α:Type*} [DecidableEq α]
lemma CMap.qba {V:Type*} (M:CMap α) (col:α→ V)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 (u₁ u₂ e₁ e₂:α) (hu₁:u₁∈M.D) (hu₂:u₂∈M.D) (hu_ne:u₁≠u₂)
 (he₁:e₁∉M.D) (he₂:e₂∉M.D) (he_ne:e₁≠e₂) :
 let M':=M.qbu u₁ u₂ e₁ e₂ hu₁ hu₂ hu_ne he₁ he₂ he_ne;let col':α→ V:= fun x=>if x=e₁ then col u₁ else if x=e₂ then col u₂ else col x
 (∀ d∈M'.D,col' (M'.rot d)=col' d) ∧
 (∀ d₁∈M'.D,∀ d₂∈M'.D,qaD M'.rot d₁ d₂↔col' d₁=col' d₂):= by
 intro M' col';have ja:∀ d∈M.D,col (M.rot d)=col d:= fun d hd =>
  ((horb d hd (M.rot d) (M.rot_mem d hd)).mp ⟨1,rfl⟩).symm
 have jb:∀ z∈M.D,z≠e₁∧z≠e₂:= fun z hz=>⟨fun h=>he₁ (h ▸ hz),fun h=>he₂ (h ▸ hz)⟩;have hcr':∀ d∈M'.D,col' (M'.rot d)=col' d:= by
  intro d hd;dsimp only [M',CMap.qbu] at hd ⊢;simp only [mem_insert] at hd
  rcases hd with hd | hd | hdD
  · rw [hd];have h1:e₂≠u₁:= fun h=>he₂ (h ▸ hu₁);have h2:e₂≠u₂:= fun h=>he₂ (h ▸ hu₂);simp only [h1,he_ne.symm,h2,↓reduceIte];dsimp only [col'];have hm:=jb _ (M.rot_mem u₂ hu₂);simp only [hm.1,hm.2,he_ne.symm,↓reduceIte];exact ja u₂ hu₂
  · rw [hd];have h1:e₁≠u₁:= fun h=>he₁ (h ▸ hu₁);simp only [h1,↓reduceIte];dsimp only [col'];have hm:=jb _ (M.rot_mem u₁ hu₁);simp only [hm.1,hm.2,↓reduceIte];exact ja u₁ hu₁
  · have hm:=jb d hdD
    by_cases h1:d=u₁
    · rw [h1];dsimp only [col'];simp only [↓reduceIte,(jb u₁ hu₁).1,(jb u₁ hu₁).2]
    · by_cases h2:d=u₂
      · rw [h2];dsimp only [col'];have jd:u₂≠e₁:=(jb u₂ hu₂).1;simp only [hu_ne.symm,jd,↓reduceIte,he_ne.symm,(jb u₂ hu₂).2]
      · simp only [h1,hm.1,h2,hm.2,↓reduceIte];dsimp only [col'];have hrm:=jb _ (M.rot_mem d hdD);simp only [hrm.1,hrm.2,hm.1,hm.2,↓reduceIte];exact ja d hdD
 have je:∀ x∈M'.D,∀ y∈M'.D,qaD M'.rot x y→ col' x=col' y:= by
  intro x hx y _ ⟨n,hn⟩;rw [← hn];clear hn
  induction n with
  | zero=>rfl
  | succ k ih=>rw [its',hcr' _ (qad M'.D M'.rot M'.qbz k hx),ih]
 have heqR':=qaj M'.D M'.rot M'.qbz;have jg:M'.rot u₁=e₁:= by dsimp only [M',CMap.qbu];simp
 have jh:M'.rot e₁=M.rot u₁:= by
  dsimp only [M',CMap.qbu];have:e₁≠u₁:=(jb u₁ hu₁).1.symm;simp only [this,↓reduceIte]
 have ji:M'.rot u₂=e₂:= by
  dsimp only [M',CMap.qbu];simp only [hu_ne.symm,(jb u₂ hu₂).1,↓reduceIte]
 have jj:M'.rot e₂=M.rot u₂:= by
  dsimp only [M',CMap.qbu];simp only [(jb u₁ hu₁).2.symm,he_ne.symm,(jb u₂ hu₂).2.symm,↓reduceIte]
 have jk:∀ x∈M.D,qaD M'.rot x (M.rot x):= by
  intro x hx
  by_cases h1:x=u₁
  · rw [h1];exact ⟨2,by rw [its,iterate_one,jg,jh]⟩
  · by_cases h2:x=u₂
    · rw [h2];exact ⟨2,by rw [its,iterate_one,ji,jj]⟩
    · exact ⟨1,by rw [iterate_one];dsimp only [M',CMap.qbu];simp only [h1,(jb x hx).1,h2,(jb x hx).2,↓reduceIte]⟩
 have jl:∀ x∈M.D,∀ y∈M.D,qaD M.rot x y→ qaD M'.rot x y:= by
  intro x hx y _ ⟨n,hn⟩;rw [← hn];clear hn
  induction n with
  | zero=>exact heqR'.1 x (by dsimp only [M',CMap.qbu];exact miom (miom hx))
  | succ k ih =>
   rw [its'];have hkD:M.rot^[k] x∈M.D:=qad M.D M.rot M.qbz k hx;exact heqR'.2.2 x (by dsimp only [M',CMap.qbu];exact miom (miom hx))
    _ (by dsimp only [M',CMap.qbu];exact miom (miom hkD))
    _ (by dsimp only [M',CMap.qbu];exact miom (miom (M.rot_mem _ hkD)))
    ih (jk _ hkD)
 have jm:u₁∈M'.D:= by dsimp only [M',CMap.qbu];exact miom (miom hu₁)
 have jn:u₂∈M'.D:= by dsimp only [M',CMap.qbu];exact miom (miom hu₂)
 have jo:e₁∈M'.D:= by dsimp only [M',CMap.qbu];exact miom (mem_insert_self e₁ _)
 have jp:e₂∈M'.D:= by dsimp only [M',CMap.qbu];exact mem_insert_self e₂ _
 have jq:∀ d∈M'.D,∃ r∈M.D,qaD M'.rot d r∧col r=col' d:= by
  intro d hd;dsimp only [M',CMap.qbu] at hd;simp only [mem_insert] at hd
  rcases hd with hd | hd | hdD
  · rw [hd]
    refine ⟨u₂,hu₂,heqR'.2.1 u₂ jn e₂ jp ⟨1,ji⟩,?_⟩
    dsimp only [col'];simp only [he_ne.symm,↓reduceIte]
  · rw [hd]
    refine ⟨u₁,hu₁,heqR'.2.1 u₁ jm e₁ jo ⟨1,jg⟩,?_⟩
    dsimp only [col'];simp only [↓reduceIte]
  · refine ⟨d,hdD,heqR'.1 d (by dsimp only [M',CMap.qbu];exact miom (miom hdD)),?_⟩
    dsimp only [col'];simp only [(jb d hdD).1,(jb d hdD).2,↓reduceIte]
 refine ⟨hcr',fun d₁ hd1 d₂ hd2=>⟨je d₁ hd1 d₂ hd2,fun hceq=>?_⟩⟩
 obtain ⟨r₁,hr1D,h1r,hc1⟩:=jq d₁ hd1;obtain ⟨r₂,hr2D,h2r,hc2⟩:=jq d₂ hd2;have jr:r₁∈M'.D:= by dsimp only [M',CMap.qbu];exact miom (miom hr1D)
 have js:r₂∈M'.D:= by dsimp only [M',CMap.qbu];exact miom (miom hr2D)
 have h12:qaD M'.rot r₁ r₂:=jl r₁ hr1D r₂ hr2D ((horb r₁ hr1D r₂ hr2D).mpr (hc1.trans (hceq.trans hc2.symm)));exact heqR'.2.2 d₁ hd1 r₁ jr d₂ hd2 h1r (heqR'.2.2 r₁ jr r₂ js d₂ hd2 h12 (heqR'.2.1 d₂ hd2 r₂ js h2r))
lemma CMap.qaR (M:CMap α) (u₁ u₂ e₁ e₂:α)
 (hu₁:u₁∈M.D) (hu₂:u₂∈M.D) (hu_ne:u₁≠u₂)
 (he₁:e₁∉M.D) (he₂:e₂∉M.D) (he_ne:e₁≠e₂)
 (_hface:qaD M.face (M.rev u₁) (M.rev u₂)) :
 let M':=M.qbu u₁ u₂ e₁ e₂ hu₁ hu₂ hu_ne he₁ he₂ he_ne
 ∀ d∈M.D,qaD M.face (M.rev u₁) d →
  qaD M'.face (M.rev u₁) d∨qaD M'.face e₂ d:= by
 intro M' d hd hfd;have ja:M.rev u₁∈M.D:=M.rev_mem u₁ hu₁;have jb:M.rev u₂∈M.D:=M.rev_mem u₂ hu₂;have jc:∀ z∈M.D,z≠e₁∧z≠e₂:= fun z hz=>⟨fun h=>he₁ (h ▸ hz),fun h=>he₂ (h ▸ hz)⟩;have jd:M'.rev e₁=e₂:= by dsimp only [M',CMap.qbu];simp
 have je:M'.rev e₂=e₁:= by dsimp only [M',CMap.qbu];simp only [he_ne.symm,↓reduceIte]
 have jf:M'.rot e₁=M.rot u₁:= by
  dsimp only [M',CMap.qbu];simp only [(jc u₁ hu₁).1.symm,↓reduceIte]
 have jg:M'.rot e₂=M.rot u₂:= by
  dsimp only [M',CMap.qbu];simp only [(jc u₁ hu₁).2.symm,he_ne.symm,(jc u₂ hu₂).2.symm,↓reduceIte]
 have jh:M'.face e₁=M.face (M.rev u₂):= by
  dsimp only [CMap.face];rw [jd,jg,M.rev_inv u₂ hu₂]
 have ji:M'.face e₂=M.face (M.rev u₁):= by
  dsimp only [CMap.face];rw [je,jf,M.rev_inv u₁ hu₁]
 have jj:M'.face (M.rev u₁)=e₁:= by
  dsimp only [CMap.face];have hrv:M'.rev (M.rev u₁)=u₁:= by
   dsimp only [M',CMap.qbu];simp only [(jc _ ja).1,(jc _ ja).2,↓reduceIte,M.rev_inv u₁ hu₁]
  rw [hrv];dsimp only [M',CMap.qbu];simp
 have jk:M'.face (M.rev u₂)=e₂:= by
  dsimp only [CMap.face];have hrv:M'.rev (M.rev u₂)=u₂:= by
   dsimp only [M',CMap.qbu];simp only [(jc _ jb).1,(jc _ jb).2,↓reduceIte,M.rev_inv u₂ hu₂]
  rw [hrv];dsimp only [M',CMap.qbu];simp only [hu_ne.symm,(jc u₂ hu₂).1,↓reduceIte]
 have jl:∀ x∈M.D,x≠M.rev u₁→ x≠M.rev u₂→ M'.face x=M.face x:= by
  intro x hx hne1 hne2;dsimp only [CMap.face];have hrv:M'.rev x=M.rev x:= by dsimp only [M',CMap.qbu];simp only [(jc x hx).1,(jc x hx).2,↓reduceIte]
  rw [hrv];have hrD:M.rev x∈M.D:=M.rev_mem x hx;have jm:M.rev x≠u₁:= fun h=>hne1 (by rw [← M.rev_inv x hx,h])
  have jn:M.rev x≠u₂:= fun h=>hne2 (by rw [← M.rev_inv x hx,h])
  dsimp only [M',CMap.qbu];simp only [jm,(jc _ hrD).1,jn,(jc _ hrD).2,↓reduceIte]
 have heqF':=qaj M'.D M'.face M'.qbv;have hd1_m':M.rev u₁∈M'.D:= by dsimp only [M',CMap.qbu];exact miom (miom ja)
 have he2_m':e₂∈M'.D:= by dsimp only [M',CMap.qbu];exact mem_insert_self e₂ _
 obtain ⟨n,hn⟩:=hfd;rw [← hn];clear hn hd d
 induction n with
 | zero=>exact Or.inl (heqF'.1 _ hd1_m')
 | succ k ih =>
  rw [its'];have hkD:M.face^[k] (M.rev u₁)∈M.D:=qad M.D M.face M.qbv k ja;have hk_m':M.face^[k] (M.rev u₁)∈M'.D:= by dsimp only [M',CMap.qbu];exact miom (miom hkD)
  have hks_m':M.face (M.face^[k] (M.rev u₁))∈M'.D:= by
   dsimp only [M',CMap.qbu];exact miom (miom (M.qbv.1 _ hkD))
  by_cases h1:M.face^[k] (M.rev u₁)=M.rev u₁
  · rw [h1];exact Or.inr ⟨1,ji⟩
  · by_cases h2:M.face^[k] (M.rev u₁)=M.rev u₂
    · rw [h2];exact Or.inl ⟨2,by rw [its,iterate_one,jj,jh]⟩
    · have jt:qaD M'.face (M.face^[k] (M.rev u₁)) (M.face (M.face^[k] (M.rev u₁))) :=
       ⟨1,jl _ hkD h1 h2⟩
      rcases ih with hL | hR
      · exact Or.inl (heqF'.2.2 _ hd1_m' _ hk_m' _ hks_m' hL jt)
      · exact Or.inr (heqF'.2.2 _ he2_m' _ hk_m' _ hks_m' hR jt)
lemma CMap.qbl {V:Type*} (M:CMap α) (col:α→ V)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 (u e₁ e₂:α) (hu:u∈M.D) (he₁:e₁∉M.D) (he₂:e₂∉M.D) (he_ne:e₁≠e₂) :
 let M':=M.qbH u e₁ e₂ hu he₁ he₂ he_ne;let col':α→ Option V:= fun x=>if x=e₁ then some (col u) else if x=e₂ then none else some (col x)
 (∀ d∈M'.D,col' (M'.rot d)=col' d) ∧
 (∀ d₁∈M'.D,∀ d₂∈M'.D,qaD M'.rot d₁ d₂↔col' d₁=col' d₂):= by
 intro M' col';have ja:∀ d∈M.D,col (M.rot d)=col d:= fun d hd =>
  ((horb d hd (M.rot d) (M.rot_mem d hd)).mp ⟨1,rfl⟩).symm
 have jb:∀ z∈M.D,z≠e₁∧z≠e₂:= fun z hz=>⟨fun h=>he₁ (h ▸ hz),fun h=>he₂ (h ▸ hz)⟩;have jc:M'.rot u=e₁:= by dsimp only [M',CMap.qbH];simp
 have jd:M'.rot e₁=M.rot u:= by
  dsimp only [M',CMap.qbH];simp only [(jb u hu).1.symm,↓reduceIte]
 have je:M'.rot e₂=e₂:= by
  dsimp only [M',CMap.qbH];simp only [(jb u hu).2.symm,he_ne.symm,↓reduceIte]
 have hcr':∀ d∈M'.D,col' (M'.rot d)=col' d:= by
  intro d hd;dsimp only [M',CMap.qbH] at hd ⊢;simp only [mem_insert] at hd
  rcases hd with hd | hd | hdD
  · rw [hd];simp only [(jb u hu).2.symm,he_ne.symm,↓reduceIte]
  · rw [hd];simp only [(jb u hu).1.symm,↓reduceIte];dsimp only [col'];simp only [(jb _ (M.rot_mem u hu)).1,(jb _ (M.rot_mem u hu)).2,↓reduceIte];exact cA some (ja u hu)
  · by_cases h1:d=u
    · rw [h1];dsimp only [col'];simp only [↓reduceIte,(jb u hu).1,(jb u hu).2]
    · simp only [h1,(jb d hdD).1,(jb d hdD).2,↓reduceIte];dsimp only [col'];simp only [(jb _ (M.rot_mem d hdD)).1,(jb _ (M.rot_mem d hdD)).2,(jb d hdD).1,(jb d hdD).2,↓reduceIte];exact cA some (ja d hdD)
 have jg:∀ x∈M'.D,∀ y∈M'.D,qaD M'.rot x y→ col' x=col' y:= by
  intro x hx y _ ⟨n,hn⟩;rw [← hn];clear hn
  induction n with
  | zero=>rfl
  | succ k ih=>rw [its',hcr' _ (qad M'.D M'.rot M'.qbz k hx),ih]
 have heqR':=qaj M'.D M'.rot M'.qbz;have hu_m':u∈M'.D:= by dsimp only [M',CMap.qbH];exact miom (miom hu)
 have he1_m':e₁∈M'.D:= by dsimp only [M',CMap.qbH];exact miom (mem_insert_self e₁ _)
 have he2_m':e₂∈M'.D:= by dsimp only [M',CMap.qbH];exact mem_insert_self e₂ _
 have jl:∀ x∈M.D,∀ y∈M.D,qaD M.rot x y→ qaD M'.rot x y:= by
  intro x hx y _ ⟨n,hn⟩;rw [← hn];clear hn
  induction n with
  | zero=>exact heqR'.1 x (by dsimp only [M',CMap.qbH];exact miom (miom hx))
  | succ k ih =>
   rw [its'];have hkD:M.rot^[k] x∈M.D:=qad M.D M.rot M.qbz k hx;have hst:qaD M'.rot (M.rot^[k] x) (M.rot (M.rot^[k] x)):= by
    by_cases h1:M.rot^[k] x=u
    · rw [h1];exact ⟨2,by rw [its,iterate_one,jc,jd]⟩
    · exact ⟨1,by rw [iterate_one];dsimp only [M',CMap.qbH];simp only [h1,(jb _ hkD).1,(jb _ hkD).2,↓reduceIte]⟩
   exact heqR'.2.2 x (by dsimp only [M',CMap.qbH];exact miom (miom hx))
    _ (by dsimp only [M',CMap.qbH];exact miom (miom hkD))
    _ (by dsimp only [M',CMap.qbH];exact miom (miom (M.rot_mem _ hkD)))
    ih hst
 refine ⟨hcr',fun d₁ hd1 d₂ hd2=>⟨jg d₁ hd1 d₂ hd2,fun hceq=>?_⟩⟩
 have jm:∀ d∈M'.D,(d=e₂∧col' d=none)∨(∃ r∈M.D,qaD M'.rot d r∧col' d=some (col r)):= by
  intro d hd;dsimp only [M',CMap.qbH] at hd;simp only [mem_insert] at hd
  rcases hd with hd | hd | hdD
  · exact Or.inl ⟨hd,by rw [hd];dsimp only [col'];simp only [he_ne.symm,↓reduceIte]⟩
  · exact Or.inr ⟨u,hu,by rw [hd];exact heqR'.2.1 u hu_m' e₁ he1_m' ⟨1,jc⟩,by rw [hd];dsimp only [col'];simp⟩
  · exact Or.inr ⟨d,hdD,heqR'.1 d (by dsimp only [M',CMap.qbH];exact miom (miom hdD)),
     by dsimp only [col'];simp only [(jb d hdD).1,(jb d hdD).2,↓reduceIte]⟩
 rcases jm d₁ hd1 with ⟨h1,hc1⟩ | ⟨r₁,hr1D,h1r,hc1⟩ <;>
 rcases jm d₂ hd2 with ⟨h2,hc2⟩ | ⟨r₂,hr2D,h2r,hc2⟩
 · rw [h1,h2];exact heqR'.1 e₂ he2_m'
 · rw [hc1,hc2] at hceq;simp at hceq
 · rw [hc1,hc2] at hceq;simp at hceq
 · rw [hc1,hc2] at hceq;have jn:col r₁=col r₂:=Option.some.inj hceq;have hr1_m':r₁∈M'.D:= by dsimp only [M',CMap.qbH];exact miom (miom hr1D)
   have hr2_m':r₂∈M'.D:= by dsimp only [M',CMap.qbH];exact miom (miom hr2D)
   exact heqR'.2.2 d₁ hd1 r₁ hr1_m' d₂ hd2 h1r
    (heqR'.2.2 r₁ hr1_m' r₂ hr2_m' d₂ hd2 (jl r₁ hr1D r₂ hr2D ((horb r₁ hr1D r₂ hr2D).mpr jn))
     (heqR'.2.1 d₂ hd2 r₂ hr2_m' h2r))
open Classical in
lemma qal {β V:Type*} [DecidableEq β]
 (M:CMap (β ⊕ ℕ)) (col:β ⊕ ℕ→ V)
 (hg:M.qbJ)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 (u₀:β ⊕ ℕ) (hu₀:u₀∈M.D)
 (L:List (β ⊕ ℕ))
 (hL_mem:∀ u∈L,u∈M.D)
 (hL_face:∀ u∈L,qaD M.face (M.rev u₀) (M.rev u)) :
 ∃ (M':CMap (β ⊕ ℕ)) (col':β ⊕ ℕ→ Option V),
  M'.qbJ ∧
  (∀ d∈M.D,d∈M'.D∧M'.rev d=M.rev d∧col' d=some (col d)) ∧
  (∀ d₁∈M'.D,∀ d₂∈M'.D,qaD M'.rot d₁ d₂↔col' d₁=col' d₂) ∧
  (∃ d∈M'.D,col' d=none∧col' (M'.rev d)=some (col u₀)) ∧
  (∀ u∈L,∃ d∈M'.D,col' d=none∧col' (M'.rev d)=some (col u)):= by
 obtain ⟨e₁,e₂,he1,he2,hene⟩:=qF M.D;let M1:=M.qbH u₀ e₁ e₂ hu₀ he1 he2 hene;let col1:β ⊕ ℕ→ Option V:= fun x=>if x=e₁ then some (col u₀) else if x=e₂ then none else some (col x)
 have ja:=M.qbm u₀ e₁ e₂ hu₀ he1 he2 hene hg;have jb:=M.qbl col horb u₀ e₁ e₂ hu₀ he1 he2 hene;have jc:∀ d∈M.D,d∈M1.D∧M1.rev d=M.rev d∧col1 d=some (col d):= by
  intro d hd;have h1:d≠e₁:= fun h=>he1 (h ▸ hd);have h2:d≠e₂:= fun h=>he2 (h ▸ hd);exact ⟨by dsimp only [M1,CMap.qbH];exact miom (miom hd),
   by dsimp only [M1,CMap.qbH];simp only [h1,h2,↓reduceIte],
   by dsimp only [col1];simp only [h1,h2,↓reduceIte]⟩
 have jd:∃ d∈M1.D,col1 d=none∧col1 (M1.rev d)=some (col u₀):= by
  refine ⟨e₂,by dsimp only [M1,CMap.qbH];exact mem_insert_self e₂ _,?_,?_⟩
  · dsimp only [col1];simp only [hene.symm,↓reduceIte]
  · have hr:M1.rev e₂=e₁:= by dsimp only [M1,CMap.qbH];simp only [hene.symm,↓reduceIte]
    rw [hr];dsimp only [col1];simp
 have je:∀ u∈L,∃ w∈M1.D,col1 w=none∧qaD M1.face (M1.rev w) (M1.rev u):= by
  intro u hu;have huD:u∈M.D:=hL_mem u hu;have jf:M.rev u∈M.D:=M.rev_mem u huD;have jg:M1.rev u=M.rev u:=(jc u huD).2.1;have hf1:qaD M1.face e₂ (M.rev u):=ja.2.2.2.2.2 (M.rev u) jf (hL_face u hu)
  refine ⟨e₂,by dsimp only [M1,CMap.qbH];exact mem_insert_self e₂ _,
   by dsimp only [col1];simp only [hene.symm,↓reduceIte],?_⟩
  have jh:M1.rev e₂=e₁:= by dsimp only [M1,CMap.qbH];simp only [hene.symm,↓reduceIte]
  have ji:M1.face e₁=e₂:= by
   dsimp only [CMap.face,M1,CMap.qbH];have h1':e₂≠u₀:= fun h=>he2 (h ▸ hu₀);simp only [↓reduceIte,h1',hene.symm]
  rw [jh,jg];have jj:=qaj M1.D M1.face M1.qbv;exact jj.2.2 e₁ (by dsimp only [M1,CMap.qbH];exact miom (mem_insert_self e₁ _))
   e₂ (by dsimp only [M1,CMap.qbH];exact mem_insert_self e₂ _)
   (M.rev u) (jc _ jf).1 ⟨1,ji⟩ hf1
 suffices hstep:∀ (K:List (β ⊕ ℕ)) (Mk:CMap (β ⊕ ℕ)) (colk:β ⊕ ℕ→ Option V),
  Mk.qbJ →
  (∀ d∈M.D,d∈Mk.D∧Mk.rev d=M.rev d∧colk d=some (col d)) →
  (∀ d₁∈Mk.D,∀ d₂∈Mk.D,qaD Mk.rot d₁ d₂↔colk d₁=colk d₂) →
  (∀ u∈K,u∈M.D∧∃ w∈Mk.D,colk w=none∧qaD Mk.face (Mk.rev w) (Mk.rev u)) →
  ∃ (M':CMap (β ⊕ ℕ)) (col':β ⊕ ℕ→ Option V),
   M'.qbJ ∧
   (∀ d∈Mk.D,d∈M'.D∧M'.rev d=Mk.rev d∧col' d=colk d) ∧
   (∀ d₁∈M'.D,∀ d₂∈M'.D,qaD M'.rot d₁ d₂↔col' d₁=col' d₂) ∧
   (∀ u∈K,∃ d∈M'.D,col' d=none∧col' (M'.rev d)=some (col u)) by
  obtain ⟨M',col',hg',hsub',horb',hKz⟩ :=
   hstep L M1 col1 ja.1 jc jb.2 (fun u hu=>⟨hL_mem u hu,je u hu⟩)
  obtain ⟨dz,hdz1,hdzc1,hdzc2⟩:=jd;have hdz':=hsub' dz hdz1;have hrdz':=hsub' (M1.rev dz) (M1.rev_mem dz hdz1)
  refine ⟨M',col',hg',fun d hd=>?_,horb',⟨dz,hdz'.1,hdz'.2.2.trans hdzc1,by rw [hdz'.2.1];exact hrdz'.2.2.trans hdzc2⟩,hKz⟩
  have h1:=jc d hd;have h2:=hsub' d h1.1;exact ⟨h2.1,h2.2.1.trans h1.2.1,h2.2.2.trans h1.2.2⟩
 intro K;induction K with
 | nil =>
  intro Mk colk hgk _ horbk _;exact ⟨Mk,colk,hgk,fun d hd=>⟨hd,rfl,rfl⟩,horbk,fun _ h=>ab h List.not_mem_nil⟩
 | cons u rest ih =>
  intro Mk colk hgk hsubk horbk hK;obtain ⟨huM,w,hwD,hwc,hwf⟩:=hK u List.mem_cons_self;have jm:u∈Mk.D:=(hsubk u huM).1;have huc:colk u=some (col u):=(hsubk u huM).2.2;have jn:w≠u:= fun h=> by rw [h,huc] at hwc;simp at hwc
  obtain ⟨f₁,f₂,hf1,hf2,hfne⟩:=qF Mk.D;let Mk':=Mk.qbu w u f₁ f₂ hwD jm jn hf1 hf2 hfne;let colk':β ⊕ ℕ→ Option V:= fun x=>if x=f₁ then colk w else if x=f₂ then colk u else colk x
  have jo:=Mk.qbe w u f₁ f₂ hwD jm jn hf1 hf2 hfne hgk hwf;have hrot':=Mk.qba colk horbk w u f₁ f₂ hwD jm jn hf1 hf2 hfne;have jq:=Mk.qaR w u f₁ f₂ hwD jm jn hf1 hf2 hfne hwf;have jr:∀ d∈Mk.D,d∈Mk'.D∧Mk'.rev d=Mk.rev d∧colk' d=colk d:= by
   intro d hd;have h1:d≠f₁:= fun h=>hf1 (h ▸ hd);have h2:d≠f₂:= fun h=>hf2 (h ▸ hd);exact ⟨by dsimp only [Mk',CMap.qbu];exact miom (miom hd),
    by dsimp only [Mk',CMap.qbu];simp only [h1,h2,↓reduceIte],
    by dsimp only [colk'];simp only [h1,h2,↓reduceIte]⟩
  have hsubk':∀ d∈M.D,d∈Mk'.D∧Mk'.rev d=M.rev d∧colk' d=some (col d):= by
   intro d hd;have h1:=hsubk d hd;have h2:=jr d h1.1;exact ⟨h2.1,h2.2.1.trans h1.2.1,h2.2.2.trans h1.2.2⟩
  have jt:∀ v∈rest,v∈M.D∧∃ w'∈Mk'.D,colk' w'=none∧qaD Mk'.face (Mk'.rev w') (Mk'.rev v):= by
   intro v hv;obtain ⟨hvM,wv,hwvD,hwvc,hwvf⟩:=hK v (List.mem_cons_of_mem u hv)
   refine ⟨hvM,?_⟩
   have ju:Mk.rev v∈Mk.D:=Mk.rev_mem v (hsubk v hvM).1;have jv:Mk'.rev v=Mk.rev v:=(jr v (hsubk v hvM).1).2.1
   by_cases hsame_f:qaD Mk.face (Mk.rev w) (Mk.rev v)
   · rcases jq (Mk.rev v) ju hsame_f with hL | hR
     · refine ⟨w,(jr w hwD).1,(jr w hwD).2.2.trans hwc,?_⟩
       rw [(jr w hwD).2.1,jv];exact hL
     · refine ⟨f₁,by dsimp only [Mk',CMap.qbu];exact miom (mem_insert_self f₁ _),
        by dsimp only [colk'];simp [hwc],?_⟩
       have jw:Mk'.rev f₁=f₂:= by dsimp only [Mk',CMap.qbu];simp
       rw [jw,jv];exact hR
   · refine ⟨wv,(jr wv hwvD).1,(jr wv hwvD).2.2.trans hwvc,?_⟩
     rw [(jr wv hwvD).2.1,jv];have jx:=qaj Mk.D Mk.face Mk.qbv;have jy:¬ qaD Mk.face (Mk.rev w) (Mk.rev wv):= fun h =>
      hsame_f (jx.2.2 _ (Mk.rev_mem w hwD) _ (Mk.rev_mem wv hwvD) _ ju h hwvf)
     have jz:¬ qaD Mk.face (Mk.rev u) (Mk.rev wv):= fun h =>
      jy (jx.2.2 _ (Mk.rev_mem w hwD) _ (Mk.rev_mem u jm) _ (Mk.rev_mem wv hwvD) hwf h)
     have jA:∀ n:ℕ,Mk'.face^[n] (Mk.rev wv)=Mk.face^[n] (Mk.rev wv):= by
      intro n;induction n with
      | zero=>rfl
      | succ m ihm =>
       rw [its',its',ihm];have hmD:Mk.face^[m] (Mk.rev wv)∈Mk.D:=qad Mk.D Mk.face Mk.qbv m (Mk.rev_mem wv hwvD);have jB:Mk.face^[m] (Mk.rev wv)≠Mk.rev w:= fun h =>
        jy (jx.2.1 _ (Mk.rev_mem wv hwvD) _ (Mk.rev_mem w hwD) ⟨m,h⟩)
       have jC:Mk.face^[m] (Mk.rev wv)≠Mk.rev u:= fun h =>
        jz (jx.2.1 _ (Mk.rev_mem wv hwvD) _ (Mk.rev_mem u jm) ⟨m,h⟩)
       dsimp only [CMap.face];rw [(jr _ hmD).2.1];have jD:Mk.rev (Mk.face^[m] (Mk.rev wv))∈Mk.D:=Mk.rev_mem _ hmD;have hrw:Mk.rev (Mk.face^[m] (Mk.rev wv))≠w:= fun h=>jB (by rw [← Mk.rev_inv _ hmD,h])
       have hru:Mk.rev (Mk.face^[m] (Mk.rev wv))≠u:= fun h=>jC (by rw [← Mk.rev_inv _ hmD,h])
       have hf1':Mk.rev (Mk.face^[m] (Mk.rev wv))≠f₁:= fun h=>hf1 (h ▸ jD);have hf2':Mk.rev (Mk.face^[m] (Mk.rev wv))≠f₂:= fun h=>hf2 (h ▸ jD);dsimp only [Mk',CMap.qbu];simp only [hrw,hf1',hru,hf2',↓reduceIte]
     obtain ⟨n,hn⟩:=hwvf;exact ⟨n,(jA n).trans hn⟩
  obtain ⟨M',col',hg',hsub',horb',hrest_z⟩:=ih Mk' colk' jo.1 hsubk' hrot'.2 jt;have jG:f₁∈Mk'.D:= by dsimp only [Mk',CMap.qbu];exact miom (mem_insert_self f₁ _)
  have jH:f₂∈Mk'.D:= by dsimp only [Mk',CMap.qbu];exact mem_insert_self f₂ _
  have jw:Mk'.rev f₁=f₂:= by dsimp only [Mk',CMap.qbu];simp
  have jI:colk' f₁=none:= by dsimp only [colk'];simp [hwc]
  have jJ:colk' f₂=some (col u):= by dsimp only [colk'];simp [hfne.symm,huc]
  have jK:∃ d∈M'.D,col' d=none∧col' (M'.rev d)=some (col u) :=
   ⟨f₁,(hsub' f₁ jG).1,(hsub' f₁ jG).2.2.trans jI,
    by rw [(hsub' f₁ jG).2.1,jw];exact (hsub' f₂ jH).2.2.trans jJ⟩
  refine ⟨M',col',hg',fun d hd=>?_,horb',fun v hv=>?_⟩
  · have h1:=jr d hd;have h2:=hsub' d h1.1;exact ⟨h2.1,h2.2.1.trans h1.2.1,h2.2.2.trans h1.2.2⟩
  · rcases List.mem_cons.mp hv with rfl | hvr
    · exact jK
    · exact hrest_z v hvr
open Classical in
lemma qi {c:ℕ} (hc:3≤ c)
 (M₀:CMap α) (col₀:α→ Fin c)
 (hg0:M₀.qbJ)
 (hcr0:∀ d∈M₀.D,col₀ (M₀.rot d)=col₀ d)
 (hsurj0:∀ a:Fin c,∃ d∈M₀.D,col₀ d=a)
 (hmono0:∀ a:Fin c,∀ d₁∈M₀.D,∀ d₂∈M₀.D,col₀ d₁=a→ col₀ d₂=a →
  ReflTransGen (fun x y=>x∈M₀.D∧y∈M₀.D ∧
   (M₀.rot x=y∨(M₀.rev x=y∧col₀ y=a))) d₁ d₂) :
 ∃ M':CMap α,
  M'.qbJ∧M'.qbD∧M'.numV=c ∧
  (∀ d₁∈M'.D,∀ d₂∈M'.D,qaD M'.rot d₁ d₂↔col₀ d₁=col₀ d₂) ∧
  (∀ a b:Fin c,a≠b→ (∃ d∈M₀.D,col₀ d=a∧col₀ (M₀.rev d)=b) →
   ∃ d∈M'.D,col₀ d=a∧col₀ (M'.rev d)=b):= by
 have ja:∀ m:ℕ,∀ M:CMap α,M.numV=m →
  M.qbJ →
  (∀ d∈M.D,col₀ (M.rot d)=col₀ d) →
  (∀ a:Fin c,∃ d∈M.D,col₀ d=a) →
  (∀ a:Fin c,∀ d₁∈M.D,∀ d₂∈M.D,col₀ d₁=a→ col₀ d₂=a →
   ReflTransGen (fun x y=>x∈M.D∧y∈M.D ∧
    (M.rot x=y∨(M.rev x=y∧col₀ y=a))) d₁ d₂) →
  (∀ a b:Fin c,a≠b→ (∃ d∈M₀.D,col₀ d=a∧col₀ (M₀.rev d)=b) →
   ∃ d∈M.D,col₀ d=a∧col₀ (M.rev d)=b) →
  ∃ M':CMap α,
   M'.qbJ∧M'.numV=c ∧
   (∀ d∈M'.D,col₀ (M'.rot d)=col₀ d) ∧
   (∀ a:Fin c,∃ d∈M'.D,col₀ d=a) ∧
   (∀ d₁∈M'.D,∀ d₂∈M'.D,qaD M'.rot d₁ d₂↔col₀ d₁=col₀ d₂) ∧
   (∀ a b:Fin c,a≠b→ (∃ d∈M₀.D,col₀ d=a∧col₀ (M₀.rev d)=b) →
    ∃ d∈M'.D,col₀ d=a∧col₀ (M'.rev d)=b):= by
  intro m;induction m using Nat.strong_induction_on with
  | ind m ih =>
   intro M hm hg hcr hsurj hmono hed;have jb:∀ x∈M.D,∀ y∈M.D,qaD M.rot x y→ col₀ x=col₀ y:= by
    intro x hx y _ ⟨n,hn⟩;rw [← hn];clear hn
    induction n with | zero=>rfl | succ s ihs=>rw [its',hcr _ (qad M.D M.rot M.qbz s hx),ihs]
   by_cases hex:∃ d₀∈M.D,col₀ d₀=col₀ (M.rev d₀)∧¬ qaD M.rot d₀ (M.rev d₀)
   · obtain ⟨d₀,hd₀,hsame_c,hnl⟩:=hex;have jc:c≤ M.numV:= by
      have jd:Injective (fun a:Fin c=>qau M.D M.rot (Classical.choose (hsurj a))):= by
       intro a₁ a₂ h;have h1:=Classical.choose_spec (hsurj a₁);have h2:=Classical.choose_spec (hsurj a₂);rw [← h1.2,← h2.2];exact jb _ h1.1 _ h2.1 ((qE M.D M.rot M.qbz h1.1 h2.1).mp h)
      calc c=((univ:Finset (Fin c)).image (fun a=>qau M.D M.rot (Classical.choose (hsurj a)))).card:= by
             rw [card_image_of_injective _ jd];simp
       _≤ M.numV:=card_le_card (fun C hC=> by
          obtain ⟨a,_,rfl⟩:=mi1 hC;exact mi2 ⟨_,(Classical.choose_spec (hsurj a)).1,rfl⟩)
     have je:1≤ M.numF:= by
      obtain ⟨dx,hdx⟩:=hg.1.1;exact card_pos.mpr ⟨qau M.D M.face dx,mi2 ⟨dx,hdx,rfl⟩⟩
     have he2:2≤ M.numE:= by have:=hg.2;omega
     obtain ⟨h1,h2,hg',hV',_,_⟩:=M.qaV d₀ hd₀ hg he2 hnl;let M':=M.qbp d₀ hd₀ h1 h2;have jf:M.rev d₀∈M.D:=M.rev_mem d₀ hd₀;have jg:M.rev d₀≠d₀:=M.rev_nfp d₀ hd₀;let g:=qay M.rot d₀ (M.rev d₀);have jh:qaK M.D g:=qX M.D M.rot M.qbz hd₀ jf;have ji:∀ z∈M.D,col₀ (g z)=col₀ z:= by
      intro z hz;dsimp only [g,qay,qaF];split_ifs with hz1 hz2
      · rw [hz1,hcr _ jf,hsame_c]
      · rw [hz2,hcr _ hd₀,← hsame_c]
      · exact hcr z hz
     have hcr':∀ d∈M'.D,col₀ (M'.rot d)=col₀ d:= by
      have jk:∀ f:α→ α,(∀ z∈M.D,f z∈M.D∧col₀ (f z)=col₀ z) →
       ∀ a∈M.D,∀ z∈M.D,qaB f a z∈M.D∧col₀ (qaB f a z)=col₀ z:= by
       intro f hf a ha z hz;dsimp only [qaB];split_ifs with hfa
       · exact ⟨(hf a ha).1,(hf a ha).2.trans (hfa ▸ (hf z hz).2)⟩
       · exact hf z hz
      have hg1:=jk g (fun z hz=>⟨jh.1 z hz,ji z hz⟩) d₀ hd₀;have hg2:=jk (qaB g d₀) hg1 (M.rev d₀) jf;intro d hd;rw [M.qaY d₀ hd₀ h1 h2 hd];exact (hg2 d (esub _ _ (esub _ _ hd))).2
     have jl:=qq M.D M.rot M.qbz hd₀ jf hnl;have jm:g d₀≠d₀:= by
      dsimp only [g,qay,qaF];simp only [↓reduceIte];intro h;exact hnl ((qaj M.D M.rot M.qbz).2.1 _ jf _ hd₀ ⟨1,h⟩)
     have jn:qaB g d₀ (M.rev d₀)≠M.rev d₀:= by
      dsimp only [qaB,g,qay,qaF];simp only [jg,↓reduceIte]
      split_ifs with hrt
      · intro h;have jo:∀ x,M.qbG d₀ x→ x=d₀∨x=M.rev d₀:= by
         intro x hx;induction hx with
         | refl=>exact Or.inl rfl
         | tail _ hs ihx =>
          rcases ihx with rfl | rfl
          · rcases hs with rfl | rfl
            · exact Or.inl hrt
            · exact Or.inr rfl
          · rcases hs with rfl | rfl
            · exact Or.inr h
            · exact Or.inl (M.rev_inv d₀ hd₀)
        have jp:M.D⊆({d₀,M.rev d₀}:Finset α):= fun x hx=> by
         simp only [mem_insert,mem_singleton];exact jo x (hg.1.2 d₀ hd₀ x hx)
        have:=card_le_card jp;have:({d₀,M.rev d₀}:Finset α).card≤ 2:=Finset.card_le_two
        have:=M.card_even;omega
      · intro h;exact hnl ⟨1,h⟩
     have jq:∀ x∈M'.D,∀ y∈M'.D,qaD g x y→ qaD M'.rot x y:= by
      intro x hx y hy hxy;have hb1:=qae M.D g jh hd₀ jm;have jr:M.rev d₀∈M.D.erase d₀:=me2 ⟨jg,jf⟩;have js:=(qz (M.D.erase d₀) (qaB g d₀) hb1 jr jn x hx y hy).mpr
       ((qz M.D g jh hd₀ jm x (esub _ _ hx) y (esub _ _ hy)).mpr hxy)
      obtain ⟨n,hn⟩:=js;refine ⟨n,?_⟩;have jt:∀ t:ℕ,∀ z∈M'.D,M'.rot^[t] z=(qaB (qaB g d₀) (M.rev d₀))^[t] z:= by
       intro t;induction t with
       | zero=>intro _ _;rfl
       | succ s ihs=>intro z hz;rw [its,its,M.qaY d₀ hd₀ h1 h2 hz];exact ihs _ ((M.qaY d₀ hd₀ h1 h2 hz) ▸ M'.rot_mem z hz)
      exact (jt n x hx).trans hn
     have ju:∃ w∈M'.D,col₀ w=col₀ d₀:= by
      have jv:∃ b:Fin c,b≠col₀ d₀:= by
       by_cases h0:(⟨0,by omega⟩:Fin c)=col₀ d₀
       · exact ⟨⟨1,by omega⟩,fun h=> by have:=cA Fin.val (h.trans h0.symm);simp at this⟩
       · exact ⟨⟨0,by omega⟩,h0⟩
      obtain ⟨b,hb_ne⟩:=jv;obtain ⟨db,hdb,hcb⟩:=hsurj b;have jw:=hg.1.2 d₀ hd₀ db hdb;have jx:∃ x∈M.D,col₀ x=col₀ d₀∧col₀ (M.rev x)≠col₀ d₀:= by
       have jy:col₀ db≠col₀ d₀:=hcb.symm ▸ hb_ne
       clear hsurj hmono hed hcb hb_ne b
       induction jw with
       | refl=>exact ab rfl jy
       | @tail y z hdy hs ihy =>
        have hyD:y∈M.D:=M.qbt hd₀ hdy
        by_cases hyc:col₀ y=col₀ d₀
        · rcases hs with rfl | rfl
          · rw [hcr y hyD] at jy;exact ab hyc jy
          · exact ⟨y,hyD,hyc,jy⟩
        · exact ihy hyD hyc
      obtain ⟨x,hxD,hxc,hxrc⟩:=jx;exact ⟨x,me2 ⟨fun h=>hxrc (by change x=M.rev d₀ at h;rw [h,M.rev_inv d₀ hd₀]),
       me2 ⟨fun h=>hxrc (h ▸ hsame_c.symm),hxD⟩⟩,hxc⟩
     have hsurj':∀ a:Fin c,∃ d∈M'.D,col₀ d=a:= by
      intro a;by_cases ha:a=col₀ d₀
      · rw [ha];exact ju
      · obtain ⟨d,hd,hcd⟩:=hsurj a;exact ⟨d,me2 ⟨fun h=>ha (hcd.symm.trans ((cA col₀ h).trans hsame_c.symm)),
         me2 ⟨fun h=>ha (hcd.symm.trans (cA col₀ h)),hd⟩⟩,hcd⟩
     have hed':∀ a b:Fin c,a≠b→ (∃ d∈M₀.D,col₀ d=a∧col₀ (M₀.rev d)=b) →
      ∃ d∈M'.D,col₀ d=a∧col₀ (M'.rev d)=b:= by
      intro a b hab hex0;obtain ⟨d,hd,hda,hdb⟩:=hed a b hab hex0;have hd1:d≠d₀:= fun h=>hab (hda.symm.trans ((cA col₀ h).trans (hsame_c.trans ((cA (fun z=>col₀ (M.rev z)) h.symm).trans hdb))));have hd2:d≠M.rev d₀:= fun h=>hab (hda.symm.trans ((cA col₀ h).trans (hsame_c.symm.trans (by rw [← M.rev_inv d₀ hd₀,← h];exact hdb))))
      exact ⟨d,me2 ⟨hd2,me2 ⟨hd1,hd⟩⟩,hda,hdb⟩
     have hmono':∀ a:Fin c,∀ d₁∈M'.D,∀ d₂∈M'.D,col₀ d₁=a→ col₀ d₂=a →
      ReflTransGen (fun x y=>x∈M'.D∧y∈M'.D ∧
       (M'.rot x=y∨(M'.rev x=y∧col₀ y=a))) d₁ d₂:= by
      intro a d₁ hd₁ d₂ hd₂ hc1 hc2;have jC:∀ x∈M'.D,∀ y∈M'.D,qaD M'.rot x y →
       ReflTransGen (fun z w=>z∈M'.D∧w∈M'.D ∧
        (M'.rot z=w∨(M'.rev z=w∧col₀ w=a))) x y:= by
       intro x hx y _ ⟨n,hn⟩;rw [← hn];clear hn
       induction n with
       | zero=>exact ReflTransGen.refl
       | succ s ihs =>
        rw [its'];have hsm:M'.rot^[s] x∈M'.D:=qad M'.D M'.rot M'.qbz s hx;exact rtl ihs ⟨hsm,M'.rot_mem _ hsm,Or.inl rfl⟩
      have jD:=qaj M.D g jh;have jE:∀ z∈M.D,∃ r∈M'.D,qaD g z r:= by
       intro z hz
       by_cases hz1:z=d₀
       · rw [hz1]
         by_cases h1r:g d₀=M.rev d₀
         · have jF:g (M.rev d₀)≠d₀:= fun he=>jn (by dsimp only [qaB];simp only [he,↓reduceIte,h1r])
           have jG:g (M.rev d₀)≠M.rev d₀:= fun he=>jg (jh.2 jf hd₀ (he.trans h1r.symm));exact ⟨g (M.rev d₀),me2 ⟨jG,me2 ⟨jF,jh.1 _ jf⟩⟩,
            ⟨2,by rw [its,iterate_one,h1r]⟩⟩
         · exact ⟨g d₀,me2 ⟨h1r,me2 ⟨jm,jh.1 d₀ hd₀⟩⟩,⟨1,rfl⟩⟩
       · by_cases hz2:z=M.rev d₀
         · rw [hz2]
           by_cases h1d:g (M.rev d₀)=d₀
           · have jG:g d₀≠M.rev d₀:= fun he=>jn (by dsimp only [qaB];simp only [h1d,↓reduceIte,he])
             exact ⟨g d₀,me2 ⟨jG,me2 ⟨jm,jh.1 d₀ hd₀⟩⟩,
              ⟨2,by rw [its,iterate_one,h1d]⟩⟩
           · have jG:g (M.rev d₀)≠M.rev d₀:= fun he=>jn (by dsimp only [qaB];simp only [he,jg,↓reduceIte])
             exact ⟨g (M.rev d₀),me2 ⟨jG,me2 ⟨h1d,jh.1 _ jf⟩⟩,⟨1,rfl⟩⟩
         · exact ⟨z,me2 ⟨hz2,me2 ⟨hz1,hz⟩⟩,jD.1 z hz⟩
      let rep:α→ α:= fun z=>if z∈M'.D then z else if hD:z∈M.D then Classical.choose (jE z hD) else z
      have jH:∀ z∈M.D,rep z∈M'.D:= by
       intro z hz;dsimp only [rep];split_ifs with h1'
       · exact h1'
       · exact (Classical.choose_spec (jE z hz)).1
      have jI:∀ z∈M.D,qaD g z (rep z):= by
       intro z hz;dsimp only [rep];split_ifs with h1'
       · exact jD.1 z hz
       · exact (Classical.choose_spec (jE z hz)).2
      have hw:=hmono a d₁ (esub _ _ (esub _ _ hd₁)) d₂ (esub _ _ (esub _ _ hd₂)) hc1 hc2;have jJ:∀ z,ReflTransGen (fun x y=>x∈M.D∧y∈M.D ∧
       (M.rot x=y∨(M.rev x=y∧col₀ y=a))) d₁ z →
       ReflTransGen (fun x y=>x∈M'.D∧y∈M'.D ∧
        (M'.rot x=y∨(M'.rev x=y∧col₀ y=a))) (rep d₁) (rep z):= by
       intro z hdz;induction hdz with
       | refl=>exact ReflTransGen.refl
       | @tail x y _ hxy ihz =>
        have hrx:=jH x hxy.1;have hry:=jH y hxy.2.1;have jK:rep x∈M.D:=esub _ _ (esub _ _ hrx);have jL:rep y∈M.D:=esub _ _ (esub _ _ hry)
        rcases hxy.2.2 with hrot_xy | ⟨hrev_xy,hcy⟩
        · have jM:qaD g (rep x) (rep y) :=
           jD.2.2 _ jK x hxy.1 _ jL (jD.2.1 x hxy.1 _ jK (jI x hxy.1))
            (jD.2.2 x hxy.1 y hxy.2.1 _ jL (jl.2 x hxy.1 y hxy.2.1 ⟨1,hrot_xy⟩) (jI y hxy.2.1))
          exact rtr ihz (jC _ hrx _ hry (jq _ hrx _ hry jM))
        · by_cases hxd:x=d₀
          · have hyr:y=M.rev d₀:=hrev_xy.symm.trans (cA M.rev hxd);rw [hxd] at ihz hrx jK;rw [hyr] at hry jL ⊢;have jM:qaD g (rep d₀) (rep (M.rev d₀)) :=
             jD.2.2 _ jK d₀ hd₀ _ jL (jD.2.1 d₀ hd₀ _ jK (jI d₀ hd₀))
              (jD.2.2 d₀ hd₀ (M.rev d₀) jf _ jL jl.1 (jI _ jf))
            exact rtr ihz (jC _ hrx _ hry (jq _ hrx _ hry jM))
          · by_cases hxr:x=M.rev d₀
            · have hyd:y=d₀:=hrev_xy.symm.trans ((cA M.rev hxr).trans (M.rev_inv d₀ hd₀));rw [hxr] at ihz hrx jK;rw [hyd] at hry jL ⊢;have jM:qaD g (rep (M.rev d₀)) (rep d₀) :=
               jD.2.2 _ jK (M.rev d₀) jf _ jL (jD.2.1 _ jf _ jK (jI _ jf))
                (jD.2.2 _ jf d₀ hd₀ _ jL (jD.2.1 d₀ hd₀ _ jf jl.1) (jI d₀ hd₀))
              exact rtr ihz (jC _ hrx _ hry (jq _ hrx _ hry jM))
            · have hxM':x∈M'.D:=me2 ⟨hxr,me2 ⟨hxd,hxy.1⟩⟩;have hyM':y∈M'.D:=hrev_xy ▸ M'.rev_mem x hxM';have jP:rep x=x:= by dsimp only [rep];simp only [hxM',↓reduceIte]
              have jQ:rep y=y:= by dsimp only [rep];simp only [hyM',↓reduceIte]
              rw [jP] at ihz;rw [jQ];exact rtl ihz ⟨hxM',hyM',Or.inr ⟨hrev_xy,hcy⟩⟩
      have jR:=jJ d₂ hw;have hr1:rep d₁=d₁:= by dsimp only [rep];simp only [hd₁,↓reduceIte]
      have hr2:rep d₂=d₂:= by dsimp only [rep];simp only [hd₂,↓reduceIte]
      rwa [hr1,hr2] at jR
     have hV'':M'.numV+1=M.numV:=hV';exact ih M'.numV (by omega) M' rfl hg' hcr' hsurj' hmono' hed'
   · push Not at hex;have jT:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col₀ d₁=col₀ d₂:= by
      intro d₁ hd₁ d₂ hd₂
      refine ⟨jb d₁ hd₁ d₂ hd₂,fun hceq=>?_⟩
      have hw:=hmono (col₀ d₁) d₁ hd₁ d₂ hd₂ rfl hceq.symm;have jU:=qaj M.D M.rot M.qbz
      clear hd₂ hceq
      induction hw with
      | refl=>exact jU.1 d₁ hd₁
      | @tail x y _ hxy ihw =>
       have hcx:col₀ x=col₀ d₁:=(jb d₁ hd₁ x hxy.1 ihw).symm
       rcases hxy.2.2 with hrot_xy | ⟨hrev_xy,hcy⟩
       · exact jU.2.2 d₁ hd₁ x hxy.1 y hxy.2.1 ihw ⟨1,hrot_xy⟩
       · have jV:qaD M.rot x (M.rev x):=hex x hxy.1 (by rw [hcx,hrev_xy,hcy])
         rw [hrev_xy] at jV;exact jU.2.2 d₁ hd₁ x hxy.1 y hxy.2.1 ihw jV
     have jW:M.numV=c:= by
      have him:M.D.image (qau M.D M.rot) =
       (univ:Finset (Fin c)).image (fun a=>M.D.filter (fun z=>col₀ z=a)):= by
       ext C;simp only [mem_image,mem_univ,true_and];constructor
       · rintro ⟨d,hd,rfl⟩;refine ⟨col₀ d,?_⟩;ext z;simp only [qau,mem_filter];exact and_congr_right fun hz=>⟨fun h=>(jT d hd z hz).mpr h.symm,fun h=>((jT d hd z hz).mp h).symm⟩
       · rintro ⟨a,rfl⟩;obtain ⟨d,hd,hcd⟩:=hsurj a;refine ⟨d,hd,?_⟩;ext z;simp only [qau,mem_filter];exact and_congr_right fun hz=>⟨fun h=>((jT d hd z hz).mp h).symm.trans hcd,fun h=>(jT d hd z hz).mpr (hcd.trans h.symm)⟩
      have jd:Injective (fun a:Fin c=>M.D.filter (fun z=>col₀ z=a)):= by
       intro a₁ a₂ h;dsimp only at h;obtain ⟨d,hd,hcd⟩:=hsurj a₁;have hm:d∈M.D.filter (fun z=>col₀ z=a₁):=mf2 ⟨hd,hcd⟩;rw [h] at hm;exact hcd.symm.trans (mf1 hm).2
      dsimp only [CMap.numV,qaw];rw [him,card_image_of_injective _ jd,card_univ,Fintype.card_fin]
     exact ⟨M,hg,jW,hcr,hsurj,jT,hed⟩
 obtain ⟨M₁,hg1,hV1,hcr1,hsurj1,horb1,hed1⟩ :=
  ja M₀.numV M₀ rfl hg0 hcr0 hsurj0 hmono0 (fun _ _ _ h=>h)
 have jX:∀ m:ℕ,∀ M:CMap α,M.numE=m →
  M.qbJ→ M.numV=c →
  (∀ d∈M.D,col₀ (M.rot d)=col₀ d) →
  (∀ a:Fin c,∃ d∈M.D,col₀ d=a) →
  (∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col₀ d₁=col₀ d₂) →
  (∀ a b:Fin c,a≠b→ (∃ d∈M₀.D,col₀ d=a∧col₀ (M₀.rev d)=b) →
   ∃ d∈M.D,col₀ d=a∧col₀ (M.rev d)=b) →
  ∃ M':CMap α,
   M'.qbJ∧M'.qbD∧M'.numV=c ∧
   (∀ d₁∈M'.D,∀ d₂∈M'.D,qaD M'.rot d₁ d₂↔col₀ d₁=col₀ d₂) ∧
   (∀ a b:Fin c,a≠b→ (∃ d∈M₀.D,col₀ d=a∧col₀ (M₀.rev d)=b) →
    ∃ d∈M'.D,col₀ d=a∧col₀ (M'.rev d)=b):= by
  intro m;induction m using Nat.strong_induction_on with
  | ind m ih =>
   intro M hm hg hVc hcr hsurj horb hed;have je:1≤ M.numF:= by
    obtain ⟨dx,hdx⟩:=hg.1.1;exact card_pos.mpr ⟨qau M.D M.face dx,mi2 ⟨dx,hdx,rfl⟩⟩
   have he2:2≤ M.numE:= by have:=hg.2;omega
   have jY:∀ d₀∈M.D,
    (∃ w∈M.D,w≠d₀∧w≠M.rev d₀∧col₀ w=col₀ d₀) →
    (∃ w∈M.D,w≠d₀∧w≠M.rev d₀∧col₀ w=col₀ (M.rev d₀)) →
    (col₀ d₀=col₀ (M.rev d₀)∨∃ d₂∈M.D,d₂≠d₀∧d₂≠M.rev d₀∧col₀ d₂=col₀ d₀∧col₀ (M.rev d₂)=col₀ (M.rev d₀)) →
    ∃ M':CMap α,M'.numE < M.numE∧M'.qbJ∧M'.numV=c ∧
     (∀ d∈M'.D,col₀ (M'.rot d)=col₀ d) ∧
     (∀ a:Fin c,∃ d∈M'.D,col₀ d=a) ∧
     (∀ d₁∈M'.D,∀ d₂∈M'.D,qaD M'.rot d₁ d₂↔col₀ d₁=col₀ d₂) ∧
     (∀ a b:Fin c,a≠b→ (∃ d∈M₀.D,col₀ d=a∧col₀ (M₀.rev d)=b) →
      ∃ d∈M'.D,col₀ d=a∧col₀ (M'.rev d)=b):= by
    intro d₀ hd₀ ⟨w₁,hw1D,hw1_1,hw1_2,hw1_c⟩ ⟨w₂,hw2D,hw2_1,hw2_2,hw2_c⟩ hred;have jf:M.rev d₀∈M.D:=M.rev_mem d₀ hd₀;have jg:M.rev d₀≠d₀:=M.rev_nfp d₀ hd₀;have h1:M.rot d₀≠d₀:= by
     intro hfix;have jt:∀ t:ℕ,M.rot^[t] d₀=d₀:= fun t=> by induction t with | zero=>rfl | succ s ihs=>rw [its',ihs,hfix]
     obtain ⟨t,ht⟩:=(horb d₀ hd₀ w₁ hw1D).mpr hw1_c.symm;exact hw1_1 ((jt t).symm.trans ht).symm
    have h2:qaB M.rot d₀ (M.rev d₀)≠M.rev d₀:= by
     intro hsp;dsimp only [qaB] at hsp;split_ifs at hsp with hrr
     · have jt:∀ t:ℕ,M.rot^[t] (M.rev d₀)=d₀∨M.rot^[t] (M.rev d₀)=M.rev d₀:= fun t=> by
        induction t with | zero=>exact Or.inr rfl | succ s ihs=>rw [its'];rcases ihs with h | h <;> rw [h] <;> [exact Or.inr hsp;exact Or.inl hrr]
       obtain ⟨t,ht⟩:=(horb (M.rev d₀) jf w₂ hw2D).mpr hw2_c.symm
       rcases jt t with h | h
       · exact hw2_1 (h.symm.trans ht).symm
       · exact hw2_2 (h.symm.trans ht).symm
     · have jt:∀ t:ℕ,M.rot^[t] (M.rev d₀)=M.rev d₀:= fun t=> by induction t with | zero=>rfl | succ s ihs=>rw [its',ihs,hsp]
       obtain ⟨t,ht⟩:=(horb (M.rev d₀) jf w₂ hw2D).mpr hw2_c.symm;exact hw2_2 ((jt t).symm.trans ht).symm
    let M':=M.qbw d₀ hd₀ h1 h2;have hE':M'.numE+1=M.numE:=M.qbk d₀ hd₀ h1 h2;have hV':M'.numV=M.numV:=M.qbj d₀ hd₀ h1 h2;have hb1:=qae M.D M.rot M.qbz hd₀ h1;have jr:M.rev d₀∈M.D.erase d₀:=me2 ⟨jg,jf⟩;have horb':∀ x∈M'.D,∀ y∈M'.D,qaD M'.rot x y↔col₀ x=col₀ y:= fun x hx y hy =>
     (qz (M.D.erase d₀) (qaB M.rot d₀) hb1 jr h2 x hx y hy).trans
      ((qz M.D M.rot M.qbz hd₀ h1 x (esub _ _ hx) y (esub _ _ hy)).trans
       (horb x (esub _ _ (esub _ _ hx)) y (esub _ _ (esub _ _ hy))))
    have hcr':∀ x∈M'.D,col₀ (M'.rot x)=col₀ x:= fun x hx=>((horb' x hx (M'.rot x) (M'.rot_mem x hx)).mp ⟨1,rfl⟩).symm;have hw1M':w₁∈M'.D:=me2 ⟨hw1_2,me2 ⟨hw1_1,hw1D⟩⟩;have hw2M':w₂∈M'.D:=me2 ⟨hw2_2,me2 ⟨hw2_1,hw2D⟩⟩;have hsurj':∀ a:Fin c,∃ d∈M'.D,col₀ d=a:= by
     intro a;by_cases ha1:a=col₀ d₀
     · exact ⟨w₁,hw1M',hw1_c.trans ha1.symm⟩
     · by_cases ha2:a=col₀ (M.rev d₀)
       · exact ⟨w₂,hw2M',hw2_c.trans ha2.symm⟩
       · obtain ⟨d,hd,hcd⟩:=hsurj a;exact ⟨d,me2 ⟨fun h=>ha2 (hcd.symm.trans (cA col₀ h)),
          me2 ⟨fun h=>ha1 (hcd.symm.trans (cA col₀ h)),hd⟩⟩,hcd⟩
    have hconn':M'.qbK:= by
     let rep:α→ α:= fun z=>if z=d₀ then w₁ else if z=M.rev d₀ then w₂ else z
     have jH:∀ z∈M.D,rep z∈M'.D:= fun z hz=> by
      dsimp only [rep];split_ifs with h1' h2'
      · exact hw1M'
      · exact hw2M'
      · exact me2 ⟨h2',me2 ⟨h1',hz⟩⟩
     have jad:∀ z∈M.D,col₀ (rep z)=col₀ z:= fun z _=> by
      dsimp only [rep];split_ifs with h1' h2'
      · rw [h1'];exact hw1_c
      · rw [h2'];exact hw2_c
      · rfl
     have jae:M'.qbG w₁ w₂:= by
      rcases hred with hsame | ⟨d₂,hd2D,hd2_1,hd2_2,hd2_c1,hd2_c2⟩
      · exact M'.qaS ((horb' w₁ hw1M' w₂ hw2M').mpr (hw1_c.trans (hsame.trans hw2_c.symm)))
      · have hd2M':d₂∈M'.D:=me2 ⟨hd2_2,me2 ⟨hd2_1,hd2D⟩⟩;exact rtr (M'.qaS ((horb' w₁ hw1M' d₂ hd2M').mpr (hw1_c.trans hd2_c1.symm)))
         (rtr (rsg (Or.inr rfl))
          (M'.qaS ((horb' (M'.rev d₂) (M'.rev_mem d₂ hd2M') w₂ hw2M').mpr (hd2_c2.trans hw2_c.symm))))
     refine ⟨⟨w₁,hw1M'⟩,fun a ha b hb=>?_⟩
     have haD:a∈M.D:=esub _ _ (esub _ _ ha);have hbD:b∈M.D:=esub _ _ (esub _ _ hb);have jJ:∀ x,M.qbG a x→ M'.qbG (rep a) (rep x):= by
      intro x hax;induction hax with
      | refl=>exact ReflTransGen.refl
      | @tail y z hay hs ihy =>
       have hyD:y∈M.D:=M.qbt haD hay
       rcases hs with rfl | rfl
       · exact rtr ihy (M'.qaS ((horb' _ (jH y hyD) _ (jH _ (M.rot_mem y hyD))).mpr
          ((jad y hyD).trans ((hcr y hyD).symm.trans (jad _ (M.rot_mem y hyD)).symm))))
       · by_cases hyd:y=d₀
         · rw [hyd] at ihy ⊢;have h1':rep d₀=w₁:= by dsimp only [rep];simp
           have h2':rep (M.rev d₀)=w₂:= by dsimp only [rep];simp [jg]
           rw [h1'] at ihy;rw [h2'];exact rtr ihy jae
         · by_cases hyr:y=M.rev d₀
           · rw [hyr] at ihy ⊢;have h1':rep (M.rev d₀)=w₂:= by dsimp only [rep];simp [jg]
             have h2':rep (M.rev (M.rev d₀))=w₁:= by rw [M.rev_inv d₀ hd₀];dsimp only [rep];simp
             rw [h1'] at ihy;rw [h2'];exact rtr ihy (M'.qbq hw1M' jae)
           · have hyM':y∈M'.D:=me2 ⟨hyr,me2 ⟨hyd,hyD⟩⟩;have hryM':M.rev y∈M'.D:=M'.rev_mem y hyM';have h1':rep y=y:= by dsimp only [rep];simp [hyd,hyr]
             have h2':rep (M.rev y)=M.rev y:= by
              dsimp only [rep];simp [(me1 (me1 hryM').2).1,(me1 hryM').1]
             rw [h1'] at ihy;rw [h2'];exact rtl ihy (Or.inr rfl)
     have jR:=jJ b (hg.1.2 a haD b hbD);have hra:rep a=a:= by dsimp only [rep];simp [(me1 (me1 ha).2).1,(me1 ha).1]
     have hrb:rep b=b:= by dsimp only [rep];simp [(me1 (me1 hb).2).1,(me1 hb).1]
     rwa [hra,hrb] at jR
    have hg':M'.qbJ:=(M.qaQ d₀ hd₀ hg he2 h1 h2 hconn').2;have hed':∀ a b:Fin c,a≠b→ (∃ d∈M₀.D,col₀ d=a∧col₀ (M₀.rev d)=b) →
     ∃ d∈M'.D,col₀ d=a∧col₀ (M'.rev d)=b:= by
     intro a b hab hex0;obtain ⟨d,hd,hda,hdb⟩:=hed a b hab hex0
     by_cases hd1:d=d₀
     · subst hd1
       rcases hred with hsame | ⟨d₂,hd2D,hd2_1,hd2_2,hd2_c1,hd2_c2⟩
       · exact ab (hda.symm.trans (hsame.trans hdb)) hab
       · exact ⟨d₂,me2 ⟨hd2_2,me2 ⟨hd2_1,hd2D⟩⟩,hd2_c1.trans hda,hd2_c2.trans hdb⟩
     · by_cases hd2:d=M.rev d₀
       · subst hd2
         rcases hred with hsame | ⟨d₂,hd2D,hd2_1,hd2_2,hd2_c1,hd2_c2⟩
         · rw [M.rev_inv d₀ hd₀] at hdb;exact ab (hda.symm.trans (hsame.symm.trans hdb)) hab
         · have hd2M':d₂∈M'.D:=me2 ⟨hd2_2,me2 ⟨hd2_1,hd2D⟩⟩
           refine ⟨M'.rev d₂,M'.rev_mem d₂ hd2M',hd2_c2.trans hda,?_⟩
           rw [M'.rev_inv d₂ hd2M'];exact hd2_c1.trans (by rw [← M.rev_inv d₀ hd₀];exact hdb)
       · exact ⟨d,me2 ⟨hd2,me2 ⟨hd1,hd⟩⟩,hda,hdb⟩
    exact ⟨M',by omega,hg',hV'.trans hVc,hcr',hsurj',horb',hed'⟩
   by_cases jV:∃ d₀∈M.D,col₀ d₀=col₀ (M.rev d₀)
   · obtain ⟨d₀,hd₀,hsame⟩:=jV;have jah:∃ w∈M.D,w≠d₀∧w≠M.rev d₀∧col₀ w=col₀ d₀:= by
      have jv:∃ b:Fin c,b≠col₀ d₀:= by
       by_cases h0:(⟨0,by omega⟩:Fin c)=col₀ d₀
       · exact ⟨⟨1,by omega⟩,fun h=> by have:=cA Fin.val (h.trans h0.symm);simp at this⟩
       · exact ⟨⟨0,by omega⟩,h0⟩
      obtain ⟨b,hb_ne⟩:=jv;obtain ⟨db,hdb,hcb⟩:=hsurj b;have jw:=hg.1.2 d₀ hd₀ db hdb;have jx:∃ x∈M.D,col₀ x=col₀ d₀∧col₀ (M.rev x)≠col₀ d₀:= by
       have jy:col₀ db≠col₀ d₀:=hcb.symm ▸ hb_ne
       clear hsurj hed hcb hb_ne b
       induction jw with
       | refl=>exact ab rfl jy
       | @tail y z hdy hs ihy =>
        have hyD:y∈M.D:=M.qbt hd₀ hdy
        by_cases hyc:col₀ y=col₀ d₀
        · rcases hs with rfl | rfl
          · rw [hcr y hyD] at jy;exact ab hyc jy
          · exact ⟨y,hyD,hyc,jy⟩
        · exact ihy hyD hyc
      obtain ⟨x,hxD,hxc,hxrc⟩:=jx;exact ⟨x,hxD,fun h=>hxrc (h ▸ hsame.symm),fun h=>hxrc (by rw [h,M.rev_inv d₀ hd₀]),hxc⟩
     obtain ⟨w,hwD,hw1,hw2,hwc⟩:=jah;obtain ⟨M',hlt,hg',hVc',hcr',hsurj',horb',hed'⟩ :=
      jY d₀ hd₀ ⟨w,hwD,hw1,hw2,hwc⟩ ⟨w,hwD,hw1,hw2,hwc.trans hsame⟩ (Or.inl hsame)
     exact ih M'.numE (by omega) M' rfl hg' hVc' hcr' hsurj' horb' hed'
   · push Not at jV
     by_cases hpar:∃ d₁∈M.D,∃ d₂∈M.D,d₁≠d₂∧col₀ d₁=col₀ d₂∧col₀ (M.rev d₁)=col₀ (M.rev d₂)
     · obtain ⟨d₁,hd1,d₂,hd2,hne12,hc1,hc2⟩:=hpar;have jai:d₂≠M.rev d₁:= fun h=>jV d₁ hd1 (hc1.trans (cA col₀ h));have jaj:M.rev d₂≠d₁:= fun h=>jV d₂ hd2 (by rw [h];exact hc1.symm)
       have jak:M.rev d₂≠M.rev d₁:= fun h=>hne12 (M.qby.2 hd1 hd2 h.symm);obtain ⟨M',hlt,hg',hVc',hcr',hsurj',horb',hed'⟩ :=
        jY d₁ hd1 ⟨d₂,hd2,hne12.symm,jai,hc1.symm⟩
         ⟨M.rev d₂,M.rev_mem d₂ hd2,jaj,jak,hc2.symm⟩
         (Or.inr ⟨d₂,hd2,hne12.symm,jai,hc1.symm,hc2.symm⟩)
       exact ih M'.numE (by omega) M' rfl hg' hVc' hcr' hsurj' horb' hed'
     · push Not at hpar;have jal:M.qbD :=
        ⟨fun d hd h=>jV d hd ((horb d hd (M.rev d) (M.rev_mem d hd)).mp h),
         fun d₁ hd1 d₂ hd2 h1 h2=> by
          by_contra hne
          exact hpar d₁ hd1 d₂ hd2 hne ((horb d₁ hd1 d₂ hd2).mp h1)
           ((horb (M.rev d₁) (M.rev_mem d₁ hd1) (M.rev d₂) (M.rev_mem d₂ hd2)).mp h2)⟩
       exact ⟨M,hg,jal,hVc,horb,hed⟩
 exact jX M₁.numE M₁ rfl hg1 hV1 hcr1 hsurj1 horb1 hed1
open Classical in
lemma qao {V:Type*} [DecidableEq V]
 (M:CMap α) (col:α→ V)
 (hg:M.qbJ)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 (C:Fin 5→ Finset V)
 (hne:∀ i:Fin 5,∃ d∈M.D,col d∈C i)
 (hdisj:∀ i j:Fin 5,i≠j→ Disjoint (C i) (C j))
 (hconnC:∀ i:Fin 5,∀ d₁∈M.D,∀ d₂∈M.D,col d₁∈C i→ col d₂∈C i →
  ReflTransGen (fun x y=>x∈M.D∧y∈M.D ∧
   (M.rot x=y∨(M.rev x=y∧col y∈C i))) d₁ d₂)
 (hcross:∀ i j:Fin 5,i≠j→ ∃ d∈M.D,col d∈C i∧col (M.rev d)∈C j) :
 False:= by
 have ja:∀ d∈M.D,col (M.rot d)=col d:= fun d hd =>
  ((horb d hd (M.rot d) (M.rot_mem d hd)).mp ⟨1,rfl⟩).symm
 let Vset:Finset V:=M.D.image col;let f₀:V→ Option (Fin 5):= fun v =>
  if h:∃ i:Fin 5,v∈C i then some (Classical.choose h) else none
 have jb:∀ i:Fin 5,∀ v∈C i,f₀ v=some i:= by
  intro i v hv;dsimp only [f₀];have hex:∃ j:Fin 5,v∈C j:=⟨i,hv⟩;simp only [hex,↓reduceDIte];have hsp:=Classical.choose_spec hex
  by_contra hne_i
  have hne_i':Classical.choose hex≠i:= fun h=>hne_i (cA some h);exact disjoint_left.mp (hdisj _ _ hne_i') hsp hv
 have jd:∀ i:Fin 5,∀ v,f₀ v=some i→ v∈C i:= by
  intro i v hv;dsimp only [f₀] at hv
  split_ifs at hv with hex
  have:=Option.some.inj hv;rw [← this];exact Classical.choose_spec hex
 have je:∀ m:ℕ,∀ f:V→ Option (Fin 5),
  (Vset.filter (fun v=>f v=none)).card=m →
  (∀ i:Fin 5,∃ d∈M.D,f (col d)=some i) →
  (∀ i:Fin 5,∀ d₁∈M.D,∀ d₂∈M.D,f (col d₁)=some i→ f (col d₂)=some i →
   ReflTransGen (fun x y=>x∈M.D∧y∈M.D ∧
    (M.rot x=y∨(M.rev x=y∧f (col y)=some i))) d₁ d₂) →
  (∀ i j:Fin 5,i≠j→ ∃ d∈M.D,f (col d)=some i∧f (col (M.rev d))=some j) →
  ∃ g:V→ Fin 5,
   (∀ i:Fin 5,∃ d∈M.D,g (col d)=i) ∧
   (∀ i:Fin 5,∀ d₁∈M.D,∀ d₂∈M.D,g (col d₁)=i→ g (col d₂)=i →
    ReflTransGen (fun x y=>x∈M.D∧y∈M.D ∧
     (M.rot x=y∨(M.rev x=y∧g (col y)=i))) d₁ d₂) ∧
   (∀ i j:Fin 5,i≠j→ ∃ d∈M.D,g (col d)=i∧g (col (M.rev d))=j):= by
  intro m;induction m with
  | zero =>
   intro f hm hne_f hconn_f hcr_f;have jf:∀ v∈Vset,f v≠none:= by
    intro v hv hfn;have jg:0 < (Vset.filter (fun w=>f w=none)).card :=
     card_pos.mpr ⟨v,mf2 ⟨hv,hfn⟩⟩
    omega
   let g:V→ Fin 5:= fun v=>if h:f v≠none then Classical.choose (Option.ne_none_iff_exists'.mp h) else 0
   have jh:∀ v∈Vset,f v=some (g v):= by
    intro v hv;dsimp only [g]
    split_ifs with h1
    · exact Classical.choose_spec (Option.ne_none_iff_exists'.mp h1)
    · exact ab (jf v hv) h1
   refine ⟨g,fun i=>?_,fun i d₁ hd1 d₂ hd2 hg1 hg2=>?_,fun i j hij=>?_⟩
   · obtain ⟨d,hd,hfd⟩:=hne_f i;exact ⟨d,hd,Option.some.inj ((jh (col d) (mi2 ⟨d,hd,rfl⟩)).symm.trans hfd)⟩
   · have hf1:f (col d₁)=some i:= by rw [jh (col d₁) (mi2 ⟨d₁,hd1,rfl⟩),hg1]
     have hf2:f (col d₂)=some i:= by rw [jh (col d₂) (mi2 ⟨d₂,hd2,rfl⟩),hg2]
     have hw:=hconn_f i d₁ hd1 d₂ hd2 hf1 hf2
     clear hd2 hg2 hf2
     induction hw with
     | refl=>exact ReflTransGen.refl
     | @tail x y _ hxy ihw =>
      rcases hxy.2.2 with h1 | ⟨h2,hfy⟩
      · exact rtl ihw ⟨hxy.1,hxy.2.1,Or.inl h1⟩
      · exact rtl ihw ⟨hxy.1,hxy.2.1,Or.inr ⟨h2,
         Option.some.inj ((jh (col y) (mi2 ⟨y,hxy.2.1,rfl⟩)).symm.trans hfy)⟩⟩
   · obtain ⟨d,hd,h1,h2⟩:=hcr_f i j hij;exact ⟨d,hd,Option.some.inj ((jh (col d) (mi2 ⟨d,hd,rfl⟩)).symm.trans h1),
      Option.some.inj ((jh (col (M.rev d)) (mi2 ⟨M.rev d,M.rev_mem d hd,rfl⟩)).symm.trans h2)⟩
  | succ k ih =>
   intro f hm hne_f hconn_f hcr_f;obtain ⟨v0,hv0_m⟩:=card_pos.mp (by omega:0 < (Vset.filter (fun v=>f v=none)).card)
   obtain ⟨hv0_V,hv0_n⟩:=mf1 hv0_m;obtain ⟨d0,hd0,hcd0⟩:=mi1 hv0_V;obtain ⟨dq,hdq,hfdq⟩:=hne_f 0;have ji:∃ d∈M.D,f (col d)=none∧f (col (M.rev d))≠none:= by
    have jj:=hg.1.2 d0 hd0 dq hdq;have jk:f (col dq)≠none:= by rw [hfdq];simp
    have jl:f (col d0)=none:=hcd0.symm ▸ hv0_n
    clear hne_f hconn_f hcr_f hfdq
    induction jj with
    | refl=>exact ab jl jk
    | @tail y z hdy hs ihy =>
     have hyD:y∈M.D:=M.qbt hd0 hdy
     by_cases hyn:f (col y)=none
     · rcases hs with rfl | rfl
       · rw [ja y hyD] at jk;exact ab hyn jk
       · exact ⟨y,hyD,hyn,jk⟩
     · exact ihy hyD hyn
   obtain ⟨de,hde,hfe_n,hfre_ne⟩:=ji;obtain ⟨i₀,hi₀⟩:=Option.ne_none_iff_exists'.mp hfre_ne;let vp:=col de;let f':V→ Option (Fin 5):= fun v=>if v=vp then some i₀ else f v
   have hcard':(Vset.filter (fun v=>f' v=none)).card=k:= by
    have jn:Vset.filter (fun v=>f' v=none)=(Vset.filter (fun v=>f v=none)).erase vp:= by
     ext v;simp only [mem_filter,mem_erase,f']
     by_cases hv:v=vp
     · rw [hv];simp
     · simp [hv]
    have jo:vp∈Vset.filter (fun v=>f v=none) :=
     mf2 ⟨mi2 ⟨de,hde,rfl⟩,hfe_n⟩
    rw [jn,card_erase_of_mem jo];omega
   have jp:∀ v,∀ j:Fin 5,f v=some j→ f' v=some j:= by
    intro v j hv;have jq:v≠vp:= fun h=> by rw [h,hfe_n] at hv;simp at hv
    dsimp only [f'];simp only [jq,↓reduceIte];exact hv
   have hne':∀ i:Fin 5,∃ d∈M.D,f' (col d)=some i:= fun i=> by
    obtain ⟨d,hd,hfd⟩:=hne_f i;exact ⟨d,hd,jp _ i hfd⟩
   have hcr':∀ i j:Fin 5,i≠j→ ∃ d∈M.D,f' (col d)=some i∧f' (col (M.rev d))=some j:= fun i j hij=> by
    obtain ⟨d,hd,h1,h2⟩:=hcr_f i j hij;exact ⟨d,hd,jp _ i h1,jp _ j h2⟩
   have hconn':∀ i:Fin 5,∀ d₁∈M.D,∀ d₂∈M.D,f' (col d₁)=some i→ f' (col d₂)=some i →
    ReflTransGen (fun x y=>x∈M.D∧y∈M.D ∧
     (M.rot x=y∨(M.rev x=y∧f' (col y)=some i))) d₁ d₂:= by
    intro i d₁ hd1 d₂ hd2 hc1 hc2;have ju:∀ x∈M.D,∀ y∈M.D,col x=col y →
     ReflTransGen (fun z w=>z∈M.D∧w∈M.D ∧
      (M.rot z=w∨(M.rev z=w∧f' (col w)=some i))) x y:= by
     intro x hx y hy hxy;obtain ⟨n,hn⟩:=(horb x hx y hy).mpr hxy;rw [← hn];clear hn
     induction n with
     | zero=>exact ReflTransGen.refl
     | succ s ihs =>
      rw [its'];have hsm:M.rot^[s] x∈M.D:=qad M.D M.rot M.qbz s hx;exact rtl ihs ⟨hsm,M.rot_mem _ hsm,Or.inl rfl⟩
    have jv:∀ u v,ReflTransGen (fun x y=>x∈M.D∧y∈M.D ∧
     (M.rot x=y∨(M.rev x=y∧f (col y)=some i))) u v →
     ReflTransGen (fun x y=>x∈M.D∧y∈M.D ∧
      (M.rot x=y∨(M.rev x=y∧f' (col y)=some i))) u v:= by
     intro u v hw;induction hw with
     | refl=>exact ReflTransGen.refl
     | tail _ hs ihw =>
      rcases hs.2.2 with h1 | ⟨h2,hfy⟩
      · exact rtl ihw ⟨hs.1,hs.2.1,Or.inl h1⟩
      · exact rtl ihw ⟨hs.1,hs.2.1,Or.inr ⟨h2,jp _ i hfy⟩⟩
    by_cases h1p:col d₁=vp <;> by_cases h2p:col d₂=vp
    · exact ju d₁ hd1 d₂ hd2 (h1p.trans h2p.symm)
    · have jw:i₀=i:=Option.some.inj (by dsimp only [f'] at hc1;simp only [h1p,↓reduceIte] at hc1;exact hc1)
      subst jw;have hf2:f (col d₂)=some i₀:= by dsimp only [f'] at hc2;simp only [h2p,↓reduceIte] at hc2;exact hc2
      have c1:=ju d₁ hd1 de hde h1p;have c2:ReflTransGen (fun x y=>x∈M.D∧y∈M.D ∧
       (M.rot x=y∨(M.rev x=y∧f' (col y)=some i₀))) de (M.rev de) :=
       rsg ⟨hde,M.rev_mem de hde,Or.inr ⟨rfl,jp _ i₀ hi₀⟩⟩
      exact rtr c1 (rtr c2 (jv (M.rev de) d₂ (hconn_f i₀ (M.rev de) (M.rev_mem de hde) d₂ hd2 hi₀ hf2)))
    · have jw:i₀=i:=Option.some.inj (by dsimp only [f'] at hc2;simp only [h2p,↓reduceIte] at hc2;exact hc2)
      subst jw;have hf1:f (col d₁)=some i₀:= by dsimp only [f'] at hc1;simp only [h1p,↓reduceIte] at hc1;exact hc1
      have c1:=jv d₁ (M.rev de) (hconn_f i₀ d₁ hd1 (M.rev de) (M.rev_mem de hde) hf1 hi₀);have c2:ReflTransGen (fun x y=>x∈M.D∧y∈M.D ∧
       (M.rot x=y∨(M.rev x=y∧f' (col y)=some i₀))) (M.rev de) de :=
       rsg ⟨M.rev_mem de hde,hde,Or.inr ⟨M.rev_inv de hde,by dsimp only [f'];simp [vp]⟩⟩
      exact rtr c1 (rtr c2 (ju de hde d₂ hd2 h2p.symm))
    · have hf1:f (col d₁)=some i:= by dsimp only [f'] at hc1;simp only [h1p,↓reduceIte] at hc1;exact hc1
      have hf2:f (col d₂)=some i:= by dsimp only [f'] at hc2;simp only [h2p,↓reduceIte] at hc2;exact hc2
      exact jv d₁ d₂ (hconn_f i d₁ hd1 d₂ hd2 hf1 hf2)
   exact ih f' hcard' hne' hconn' hcr'
 obtain ⟨g,hg_surj,hg_conn,hg_cross⟩:=je (Vset.filter (fun v=>f₀ v=none)).card f₀ rfl
  (fun i=> by obtain ⟨d,hd,hcd⟩:=hne i;exact ⟨d,hd,jb i _ hcd⟩)
  (fun i d₁ hd1 d₂ hd2 h1 h2=> by
   have hw:=hconnC i d₁ hd1 d₂ hd2 (jd i _ h1) (jd i _ h2)
   clear hd2 h2
   induction hw with
   | refl=>exact ReflTransGen.refl
   | tail _ hs ihw =>
    rcases hs.2.2 with h | ⟨hr,hC⟩
    · exact rtl ihw ⟨hs.1,hs.2.1,Or.inl h⟩
    · exact rtl ihw ⟨hs.1,hs.2.1,Or.inr ⟨hr,jb i _ hC⟩⟩)
  (fun i j hij=> by obtain ⟨d,hd,h1,h2⟩:=hcross i j hij;exact ⟨d,hd,jb i _ h1,jb j _ h2⟩)
 obtain ⟨M₅,hg5,hsimp5,hV5,_,hed5⟩:=qi (by omega:3≤ 5) M (fun d=>g (col d)) hg
  (fun d hd=>cA g (ja d hd)) hg_surj hg_conn
 have jx:20≤ M₅.D.card:= by
  let pairs:Finset (Fin 5 × Fin 5):=univ.filter (fun p=>p.1≠p.2);have jy:pairs.card=20:= by decide
  have jz:∀ p∈pairs,∃ d∈M₅.D,g (col d)=p.1∧g (col (M₅.rev d))=p.2:= fun p hp =>
   hed5 p.1 p.2 (mf1 hp).2 (hg_cross p.1 p.2 (mf1 hp).2)
  have jn:pairs⊆M₅.D.image (fun d=>(g (col d),g (col (M₅.rev d)))):= by
   intro p hp;obtain ⟨d,hd,h1,h2⟩:=jz p hp;exact mi2 ⟨d,hd,Prod.ext h1 h2⟩
  calc 20=pairs.card:=jy.symm
   _≤ (M₅.D.image (fun d=>(g (col d),g (col (M₅.rev d))))).card:=card_le_card jn
   _≤ M₅.D.card:=card_image_le
 have jA:=M₅.card_even;have jB:2≤ M₅.numE:= by omega
 have hle:=M₅.qbi hg5 hsimp5 jB;omega
open Classical in
def CMap.qbB (M:CMap α):Finset (Finset α) :=
 M.D.powerset.filter (fun S=>∀ d∈S,M.rev d∈S)
open Classical in
noncomputable def CMap.qbI (M:CMap α):Finset (Finset α) :=
 M.qbB.filter (fun S=>∀ d∈M.D,Even (S∩qau M.D M.rot d).card)
open Classical in
noncomputable def CMap.qbL (M:CMap α):Finset (Finset α) :=
 M.D.image (qau M.D M.face)
open Classical in
noncomputable def CMap.qbM (M:CMap α):Finset (Finset α) :=
 M.D.image (qau M.D M.rot)
open Classical in
noncomputable def CMap.qbC (M:CMap α) (A:Finset (Finset α)):Finset α :=
 M.D.filter (fun d=>(qau M.D M.face d∈A)≠(qau M.D M.face (M.rev d)∈A))
lemma qm (n:ℕ) (b:ℕ→ Bool) (hcyc:b n=b 0) :
 Even ((Finset.range n).filter (fun i=>b i≠b (i+1))).card:= by
 suffices h:∀ m:ℕ,
  (Even ((Finset.range m).filter (fun i=>b i≠b (i+1))).card↔b m=b 0) by
  exact (h n).mpr hcyc
 intro m;induction m with
 | zero=>simp
 | succ k ih =>
  have ja:k∉(Finset.range k).filter (fun i=>b i≠b (i+1)):= by simp
  by_cases hne:b k≠b (k+1)
  · have jb:(Finset.range (k+1)).filter (fun i=>b i≠b (i+1)) =
     insert k ((Finset.range k).filter (fun i=>b i≠b (i+1))):= by
     ext i;simp only [mem_filter,mem_range,mem_insert];constructor
     · rintro ⟨hlt,hbi⟩
       by_cases hik:i=k
       · exact Or.inl hik
       · exact Or.inr ⟨by omega,hbi⟩
     · rintro (rfl | ⟨hlt,hbi⟩)
       · exact ⟨by omega,hne⟩
       · exact ⟨by omega,hbi⟩
    rw [jb,card_insert_of_notMem ja]
    cases h0:b 0 <;> cases hk:b k <;> cases hk1:b (k+1) <;> simp_all [Nat.even_add_one]
  · have jb:(Finset.range (k+1)).filter (fun i=>b i≠b (i+1)) =
     (Finset.range k).filter (fun i=>b i≠b (i+1)):= by
     ext i;simp only [mem_filter,mem_range];constructor
     · rintro ⟨hlt,hbi⟩;have hik:i≠k:= fun h=>hne (h ▸ hbi);exact ⟨by omega,hbi⟩
     · rintro ⟨hlt,hbi⟩;exact ⟨by omega,hbi⟩
    rw [jb];have jc:b k=b (k+1):= by revert hne;cases b k <;> cases b (k+1) <;> decide
    rw [← jc];exact ih
open Classical in
lemma CMap.qbo (M:CMap α):M.qbB.card=2 ^ M.numE:= by
 induction hn:M.numE using Nat.strong_induction_on generalizing M with
 | ind m ih =>
  have hev:=M.card_even
  by_cases hm0:m=0
  · have hD0:M.D=∅:=card_eq_zero.mp (by omega)
    have hes:M.qbB={∅}:= by
     ext S;simp only [CMap.qbB,mem_filter,mem_powerset,hD0,Finset.subset_empty,mem_singleton];exact ⟨fun h=>h.1,fun h=>⟨h,fun d hd=> by rw [h] at hd;exact ab hd (notMem_empty d)⟩⟩
    rw [hes,card_singleton,hm0,pow_zero]
  · obtain ⟨d₀,hd₀⟩:=card_pos.mp (by omega:0 < M.D.card)
    let D':=(M.D.erase d₀).erase (M.rev d₀);have ja:M.rev d₀∈M.D.erase d₀:=me2 ⟨M.rev_nfp d₀ hd₀,M.rev_mem d₀ hd₀⟩;have jb:D'.card+2=M.D.card:= by
     dsimp only [D'];rw [card_erase_of_mem ja,card_erase_of_mem hd₀];have jc:({d₀,M.rev d₀}:Finset α)⊆M.D:= fun z hz=> by
      simp only [mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl <;> [exact hd₀;exact M.rev_mem d₀ hd₀]
     have:=card_le_card jc;rw [card_pair (M.rev_nfp d₀ hd₀).symm] at this;omega
    let M':CMap α :=
     { D:=D',rev:=M.rev,rot:=id,
       rev_mem:= fun x hx=> by
        obtain ⟨hx1,hx2⟩:=me1 hx;obtain ⟨hx3,hxD⟩:=me1 hx2;exact me2 ⟨fun h=>hx3 (by rw [← M.rev_inv x hxD,h,M.rev_inv d₀ hd₀]),
         me2 ⟨fun h=>hx1 (by rw [← M.rev_inv x hxD,h]),M.rev_mem x hxD⟩⟩,
       rot_mem:= fun _ hx=>hx,
       rev_inv:= fun x hx=>M.rev_inv x (esub _ _ (esub _ _ hx)),
       rev_nfp:= fun x hx=>M.rev_nfp x (esub _ _ (esub _ _ hx)),
       rot_inj:= fun _ _ _ _ h=>h }
    have hE':M'.numE+1=m:= by
     have jd:2*M'.numE=D'.card:=M'.card_even;omega
    have hih:=ih M'.numE (by omega) M' rfl
    have je:M.qbB.card=(M'.qbB ×ˢ (univ:Finset Bool)).card:= by
     refine Finset.card_bij (fun S _=>(S∩D',decide (d₀∈S))) ?_ ?_ ?_
     · intro S hS;obtain ⟨hSD,hSrev⟩:=mf1 hS;have jc:S∩D'⊆D':=Finset.inter_subset_right
       refine mem_product.mpr ⟨mf2 ⟨mem_powerset.mpr jc,fun x hx=>?_⟩,mv _⟩
       obtain ⟨hxS,hxD'⟩:=mem_inter.mp hx;exact mem_inter.mpr ⟨hSrev x hxS,M'.rev_mem x hxD'⟩
     · intro S₁ h1 S₂ h2 heq;obtain ⟨h1D,h1rev⟩:=mf1 h1;obtain ⟨h2D,h2rev⟩:=mf1 h2;have jf:S₁∩D'=S₂∩D':=cA Prod.fst heq;have jg:(d₀∈S₁)↔(d₀∈S₂):= by
        have:=cA Prod.snd heq;simpa using this
       ext x
       by_cases hx1:x=d₀
       · rw [hx1];exact jg
       · by_cases hx2:x=M.rev d₀
         · rw [hx2];exact ⟨fun h=> by have:=jg.mp (M.rev_inv d₀ hd₀ ▸ h1rev _ h);exact h2rev d₀ this,
            fun h=> by have:=jg.mpr (M.rev_inv d₀ hd₀ ▸ h2rev _ h);exact h1rev d₀ this⟩
         · constructor
           · intro hxS1;have hxD':x∈D':=me2 ⟨hx2,me2 ⟨hx1,mem_powerset.mp h1D hxS1⟩⟩
             have:x∈S₂∩D':=jf ▸ mem_inter.mpr ⟨hxS1,hxD'⟩
             exact (mem_inter.mp this).1
           · intro hxS2;have hxD':x∈D':=me2 ⟨hx2,me2 ⟨hx1,mem_powerset.mp h2D hxS2⟩⟩
             have:x∈S₁∩D':=jf.symm ▸ mem_inter.mpr ⟨hxS2,hxD'⟩
             exact (mem_inter.mp this).1
     · intro ⟨T,b⟩ hTb;obtain ⟨hT,_⟩:=mem_product.mp hTb;obtain ⟨hTD',hTrev⟩:=mf1 hT;have ji:T⊆D':=mem_powerset.mp hTD';have jj:d₀∉T:= fun h=>(me1 (me1 (ji h)).2).1 rfl;have jk:M.rev d₀∉T:= fun h=>(me1 (ji h)).1 rfl
       cases b
       · refine ⟨T,mf2 ⟨mem_powerset.mpr (ji.trans (esub _ _ |> fun h=>h.trans (esub _ _))),hTrev⟩,?_⟩
         ext1
         · exact Finset.inter_eq_left.mpr ji
         · simp [jj]
       · let S:=insert d₀ (insert (M.rev d₀) T);have jl:S∈M.qbB:= by
          refine mf2 ⟨mem_powerset.mpr fun x hx=>?_,fun x hx=>?_⟩
          · simp only [S,mem_insert] at hx;rcases hx with rfl | rfl | hxT
            · exact hd₀
            · exact M.rev_mem d₀ hd₀
            · exact esub _ _ (esub _ _ (ji hxT))
          · simp only [S,mem_insert] at hx ⊢;rcases hx with rfl | rfl | hxT
            · exact Or.inr (Or.inl rfl)
            · rw [M.rev_inv d₀ hd₀];exact Or.inl rfl
            · exact Or.inr (Or.inr (hTrev x hxT))
         refine ⟨S,jl,?_⟩
         ext1
         · ext x;simp only [mem_inter,S,mem_insert];constructor
           · rintro ⟨rfl | rfl | hxT,hxD'⟩
             · exact ab rfl (me1 (me1 hxD').2).1
             · exact ab rfl (me1 hxD').1
             · exact hxT
           · intro hxT;exact ⟨Or.inr (Or.inr hxT),ji hxT⟩
         · simp [S]
    rw [je,card_product,hih,card_univ,Fintype.card_bool,show m=M'.numE+1 by omega,pow_succ]
lemma qd (A B V:Finset α) :
 (Even (symmDiff A B∩V).card↔(Even (A∩V).card↔Even (B∩V).card)):= by
 have h1:symmDiff A B∩V=symmDiff (A∩V) (B∩V):= by
  ext x;simp only [mem_inter,Finset.mem_symmDiff];tauto
 rw [h1];have ja:(symmDiff (A∩V) (B∩V)).card+2*((A∩V)∩(B∩V)).card=(A∩V).card+(B∩V).card:= by
  have jb:Disjoint (symmDiff (A∩V) (B∩V)) ((A∩V)∩(B∩V)):= by
   rw [disjoint_left];intro x hx1 hx2;simp only [Finset.mem_symmDiff,mem_inter] at hx1 hx2;tauto
  have jc:symmDiff (A∩V) (B∩V)∪((A∩V)∩(B∩V))=(A∩V)∪(B∩V):= by
   ext x;simp only [mem_union,Finset.mem_symmDiff,mem_inter];tauto
  have h1c:=card_union_of_disjoint jb;rw [jc] at h1c;have h2c:=card_union_add_card_inter (A∩V) (B∩V);omega
 constructor
 · rintro ⟨k,hk⟩;constructor
   · rintro ⟨a,ha⟩;exact ⟨k+((A∩V)∩(B∩V)).card - a,by omega⟩
   · rintro ⟨b,hb⟩;exact ⟨k+((A∩V)∩(B∩V)).card - b,by omega⟩
 · intro hiff
   by_cases ha:Even (A∩V).card
   · obtain ⟨a,hae⟩:=ha;obtain ⟨b,hbe⟩:=hiff.mp ⟨a,hae⟩;exact ⟨a+b - ((A∩V)∩(B∩V)).card,by omega⟩
   · have hb:¬ Even (B∩V).card:= fun h=>ha (hiff.mpr h);rw [Nat.not_even_iff_odd] at ha hb;obtain ⟨a,hae⟩:=ha;obtain ⟨b,hbe⟩:=hb;exact ⟨a+b+1 - ((A∩V)∩(B∩V)).card,by omega⟩
open Classical in
lemma CMap.qaW (M:CMap α) (A:Finset (Finset α)) :
 M.qbC A∈M.qbI:= by
 have hes:M.qbC A∈M.qbB:= by
  refine mf2 ⟨mem_powerset.mpr (filter_subset _ _),fun d hd=>?_⟩
  obtain ⟨hdD,hne⟩:=mf1 hd
  refine mf2 ⟨M.rev_mem d hdD,?_⟩
  rw [M.rev_inv d hdD];exact hne.symm
 refine mf2 ⟨hes,fun d₀ hd₀=>?_⟩
 obtain ⟨k,hk_pos,hk_eq,hk_min⟩:=qI M.D M.rot M.qbz hd₀;let b:ℕ→ Bool:= fun i=>decide (qau M.D M.face (M.rot^[i] d₀)∈A);have ja:b k=b 0:= by dsimp only [b];rw [hk_eq];rfl
 have hev:=qm k b ja;have jb:(M.qbC A∩qau M.D M.rot d₀).card =
  ((Finset.range k).filter (fun i=>b i≠b (i+1))).card:= by
  refine Finset.card_bij (fun x _=>Classical.choose (show ∃ i < k,M.rot^[i] d₀=x by
   obtain ⟨_,hxO⟩:=mem_inter.mp ‹_›;obtain ⟨n,hn⟩:=(mf1 hxO).2
   refine ⟨n%k,Nat.mod_lt n hk_pos,?_⟩
   have jc:∀ m:ℕ,M.rot^[k*m] d₀=d₀:= fun m=> by
    induction m with | zero=>simp | succ s ihs=>rw [Nat.mul_succ,ita,hk_eq,ihs]
   have jd:M.rot^[k*(n / k)+n%k] d₀=x:= by rw [Nat.div_add_mod];exact hn
   rw [ita] at jd;have je:M.rot^[k*(n / k)] (M.rot^[n%k] d₀)=M.rot^[n%k] (M.rot^[k*(n / k)] d₀):= by
    rw [← ita,← ita,Nat.add_comm]
   rwa [je,jc] at jd)) ?_ ?_ ?_
  · intro x hx;have hsp:=Classical.choose_spec (show ∃ i < k,M.rot^[i] d₀=x from by
     obtain ⟨n,hn⟩:=(mf1 (mem_inter.mp hx).2).2
     refine ⟨n%k,Nat.mod_lt n hk_pos,?_⟩
     have jc:∀ m:ℕ,M.rot^[k*m] d₀=d₀:= fun m=> by
      induction m with | zero=>simp | succ s ihs=>rw [Nat.mul_succ,ita,hk_eq,ihs]
     have jd:M.rot^[k*(n / k)+n%k] d₀=x:= by rw [Nat.div_add_mod];exact hn
     rw [ita] at jd;have je:M.rot^[k*(n / k)] (M.rot^[n%k] d₀)=M.rot^[n%k] (M.rot^[k*(n / k)] d₀):= by
      rw [← ita,← ita,Nat.add_comm]
     rwa [je,jc] at jd)
    refine mf2 ⟨mem_range.mpr hsp.1,?_⟩
    have hfx:(qau M.D M.face x∈A)≠(qau M.D M.face (M.rev x)∈A) :=
     (mf1 (mem_inter.mp hx).1).2
    have hxD:x∈M.D:=(mf1 (mem_inter.mp hx).1).1;have jf:qau M.D M.face (M.rot x)=qau M.D M.face (M.rev x) :=
     ((qE M.D M.face M.qbv (M.rev_mem x hxD) (M.rot_mem x hxD)).mpr
      ⟨1,by rw [iterate_one];dsimp only [CMap.face];rw [M.rev_inv x hxD]⟩).symm
    dsimp only [b];rw [its',hsp.2,jf];intro hdec;exact hfx (by simpa using hdec)
  · intro x₁ h1 x₂ h2 heq;have jg:=Classical.choose_spec (show ∃ i < k,M.rot^[i] d₀=x₁ from by
     obtain ⟨n,hn⟩:=(mf1 (mem_inter.mp h1).2).2
     refine ⟨n%k,Nat.mod_lt n hk_pos,?_⟩
     have jc:∀ m:ℕ,M.rot^[k*m] d₀=d₀:= fun m=> by
      induction m with | zero=>simp | succ s ihs=>rw [Nat.mul_succ,ita,hk_eq,ihs]
     have jd:M.rot^[k*(n / k)+n%k] d₀=x₁:= by rw [Nat.div_add_mod];exact hn
     rw [ita] at jd;have je:M.rot^[k*(n / k)] (M.rot^[n%k] d₀)=M.rot^[n%k] (M.rot^[k*(n / k)] d₀):= by
      rw [← ita,← ita,Nat.add_comm]
     rwa [je,jc] at jd)
    have jh:=Classical.choose_spec (show ∃ i < k,M.rot^[i] d₀=x₂ from by
     obtain ⟨n,hn⟩:=(mf1 (mem_inter.mp h2).2).2
     refine ⟨n%k,Nat.mod_lt n hk_pos,?_⟩
     have jc:∀ m:ℕ,M.rot^[k*m] d₀=d₀:= fun m=> by
      induction m with | zero=>simp | succ s ihs=>rw [Nat.mul_succ,ita,hk_eq,ihs]
     have jd:M.rot^[k*(n / k)+n%k] d₀=x₂:= by rw [Nat.div_add_mod];exact hn
     rw [ita] at jd;have je:M.rot^[k*(n / k)] (M.rot^[n%k] d₀)=M.rot^[n%k] (M.rot^[k*(n / k)] d₀):= by
      rw [← ita,← ita,Nat.add_comm]
     rwa [je,jc] at jd)
    rw [← jg.2,← jh.2,heq]
  · intro i hi;obtain ⟨hilt,hbi⟩:=mf1 hi;have hilt':i < k:=mem_range.mp hilt;let x:=M.rot^[i] d₀;have hxD:x∈M.D:=qad M.D M.rot M.qbz i hd₀;have jf:qau M.D M.face (M.rot x)=qau M.D M.face (M.rev x) :=
     ((qE M.D M.face M.qbv (M.rev_mem x hxD) (M.rot_mem x hxD)).mpr
      ⟨1,by rw [iterate_one];dsimp only [CMap.face];rw [M.rev_inv x hxD]⟩).symm
    have jj:x∈M.qbC A:= by
     refine mf2 ⟨hxD,fun h=>hbi ?_⟩
     dsimp only [b];rw [its'];change decide (qau M.D M.face x∈A)=decide (qau M.D M.face (M.rot x)∈A);rw [jf];simp [h]
    have jk:x∈M.qbC A∩qau M.D M.rot d₀ :=
     mem_inter.mpr ⟨jj,mf2 ⟨hxD,⟨i,rfl⟩⟩⟩
    refine ⟨x,jk,?_⟩
    have hsp:=Classical.choose_spec (show ∃ j < k,M.rot^[j] d₀=x from ⟨i,hilt',rfl⟩);set j:=Classical.choose (show ∃ j < k,M.rot^[j] d₀=x from ⟨i,hilt',rfl⟩)
    by_contra hne_ji
    have jl:∀ a b_n:ℕ,a < b_n→ b_n < k→ M.rot^[a] d₀=M.rot^[b_n] d₀→ False:= by
     intro a bn hab hbk heq;have jm:M.rot^[bn - a] d₀=d₀:= by
      have jn:∀ t:ℕ,∀ u∈M.D,∀ v∈M.D,M.rot^[t] u=M.rot^[t] v→ u=v:= by
       intro t;induction t with
       | zero=>intro _ _ _ _ h;exact h
       | succ s ihs =>
        intro u hu v hv h;rw [its',its'] at h;exact ihs u hu v hv (M.rot_inj (qad M.D M.rot M.qbz s hu) (qad M.D M.rot M.qbz s hv) h)
      have jo:M.rot^[a] (M.rot^[bn - a] d₀)=M.rot^[a] d₀:= by
       rw [← ita,show a+(bn - a)=bn by omega];exact heq.symm
      exact jn a _ (qad M.D M.rot M.qbz (bn - a) hd₀) d₀ hd₀ jo
     exact hk_min (bn - a) (by omega) (by omega) jm
    rcases lt_or_gt_of_ne hne_ji with hlt | hgt
    · exact jl j i hlt hilt' hsp.2
    · exact jl i j hgt hsp.1 hsp.2.symm
 rwa [jb]
open Classical in
lemma CMap.qbb (M:CMap α) (hg:M.qbJ) (F₀:Finset α) (hF₀:F₀∈M.qbL) :
 ∀ S∈M.qbI,∃ A⊆(M.qbL.erase F₀),M.qbC A=S:= by
 have ja:(M.qbL.erase F₀).powerset.image M.qbC⊆M.qbI:= by
  intro S hS;obtain ⟨A,_,rfl⟩:=mi1 hS;exact M.qaW A
 have jb:Set.InjOn M.qbC ((M.qbL.erase F₀).powerset:Set (Finset (Finset α))):= by
  intro A₁ h1 A₂ h2 heq;have jc:A₁⊆M.qbL.erase F₀:=mem_powerset.mp h1;have jd:A₂⊆M.qbL.erase F₀:=mem_powerset.mp h2;have je:F₀∉A₁:= fun h=>(me1 (jc h)).1 rfl;have jf:F₀∉A₂:= fun h=>(me1 (jd h)).1 rfl;obtain ⟨d₀,hd₀,rfl⟩:=mi1 hF₀;have jg:∀ d∈M.D,(qau M.D M.face d∈A₁↔qau M.D M.face d∈A₂):= by
   intro d hd;have jh:=(M.qbs.mpr hg.1).2 d₀ hd₀ d hd;have h0:qau M.D M.face d₀∈A₁↔qau M.D M.face d₀∈A₂:=⟨fun h=>ab h je,fun h=>ab h jf⟩
   clear hd
   induction jh with
   | refl=>exact h0
   | @tail x y hdx hs ih =>
    have hxD:x∈M.D:=M.dual.qbt hd₀ hdx
    rcases hs with rfl | rfl
    · have ji:qau M.D M.face (M.face x)=qau M.D M.face x :=
       ((qE M.D M.face M.qbv hxD (M.qbv.1 x hxD)).mpr ⟨1,rfl⟩).symm
      change qau M.D M.face (M.face x)∈A₁↔qau M.D M.face (M.face x)∈A₂;rwa [ji]
    · have jj:x∈M.qbC A₁↔x∈M.qbC A₂:= by rw [heq]
      simp only [CMap.qbC,mem_filter,hxD,true_and] at jj;change qau M.D M.face (M.rev x)∈A₁↔qau M.D M.face (M.rev x)∈A₂
      tauto
  ext F
  by_cases hFM:F∈M.qbL
  · obtain ⟨d,hd,rfl⟩:=mi1 hFM;exact jg d hd
  · exact ⟨fun h=>ab (esub _ _ (jc h)) hFM,fun h=>ab (esub _ _ (jd h)) hFM⟩
 have jk:((M.qbL.erase F₀).powerset.image M.qbC).card=2 ^ (M.numF - 1):= by
  rw [card_image_of_injOn jb,Finset.card_powerset,card_erase_of_mem hF₀];rfl
 obtain ⟨v₀_d,hv₀_d⟩:=hg.1.1;let V₀:=qau M.D M.rot v₀_d;have hV₀:V₀∈M.qbM:=mi2 ⟨v₀_d,hv₀_d,rfl⟩;have jl:∀ V∈M.qbM.erase V₀,∃ S∈M.qbB,
  ∀ W∈M.qbM.erase V₀,Odd (S∩W).card↔W=V:= by
  intro V hV;obtain ⟨hVne,hVM⟩:=me1 hV;obtain ⟨dv,hdv,rfl⟩:=mi1 hVM;have jh:=hg.1.2 v₀_d hv₀_d dv hdv;have jm:∀ x,M.qbG v₀_d x→ ∃ S∈M.qbB,
   ∀ W∈M.qbM.erase V₀,Odd (S∩W).card↔W=qau M.D M.rot x:= by
   intro x hx;induction hx with
   | refl =>
    refine ⟨∅,mf2 ⟨mem_powerset.mpr (Finset.empty_subset _),fun _ h=>ab h (notMem_empty _)⟩,fun W hW=>?_⟩
    simp only [Finset.empty_inter,card_empty,Nat.not_odd_zero,false_iff];exact (me1 hW).1
   | @tail y z hdy hs ih =>
    have hyD:y∈M.D:=M.qbt hv₀_d hdy;obtain ⟨S,jz,hSodd⟩:=ih
    rcases hs with rfl | rfl
    · refine ⟨S,jz,fun W hW=>?_⟩
      have hro:qau M.D M.rot (M.rot y)=qau M.D M.rot y :=
       ((qE M.D M.rot M.qbz hyD (M.rot_mem y hyD)).mpr ⟨1,rfl⟩).symm
      rw [hro];exact hSodd W hW
    · let E_y:Finset α:={y,M.rev y};have jn:E_y∈M.qbB:= by
       refine mf2 ⟨mem_powerset.mpr fun a ha=>?_,fun a ha=>?_⟩
       · simp only [E_y,mem_insert,mem_singleton] at ha;rcases ha with rfl | rfl <;> [exact hyD;exact M.rev_mem y hyD]
       · simp only [E_y,mem_insert,mem_singleton] at ha ⊢;rcases ha with rfl | rfl <;> [exact Or.inr rfl;exact Or.inl (M.rev_inv y hyD)]
      let S':=symmDiff S E_y;have jo:S'∈M.qbB:= by
       obtain ⟨hSD,hSrev⟩:=mf1 jz;obtain ⟨hED,hErev⟩:=mf1 jn
       refine mf2 ⟨mem_powerset.mpr fun a ha=>?_,fun a ha=>?_⟩
       · simp only [S',Finset.mem_symmDiff] at ha
         rcases ha with ⟨haS,_⟩ | ⟨haE,_⟩ <;> [exact mem_powerset.mp hSD haS;exact mem_powerset.mp hED haE]
       · simp only [S',Finset.mem_symmDiff] at ha ⊢
         rcases ha with ⟨haS,haE⟩ | ⟨haE,haS⟩
         · exact Or.inl ⟨hSrev a haS,fun h=>haE (M.rev_inv a (mem_powerset.mp hSD haS) ▸ hErev _ h)⟩
         · exact Or.inr ⟨hErev a haE,fun h=>haS (M.rev_inv a (mem_powerset.mp hED haE) ▸ hSrev _ h)⟩
      refine ⟨S',jo,fun W hW=>?_⟩
      have jp:Odd (E_y∩W).card↔(W=qau M.D M.rot y)≠(W=qau M.D M.rot (M.rev y)):= by
       obtain ⟨_,hWM⟩:=me1 hW;obtain ⟨dw,hdw,rfl⟩:=mi1 hWM;have jq:y∈qau M.D M.rot dw↔qau M.D M.rot dw=qau M.D M.rot y:= by
        simp only [qau,mem_filter,hyD,true_and];exact (qE M.D M.rot M.qbz hdw hyD).symm
       have jr:M.rev y∈qau M.D M.rot dw↔qau M.D M.rot dw=qau M.D M.rot (M.rev y):= by
        simp only [qau,mem_filter,M.rev_mem y hyD,true_and];exact (qE M.D M.rot M.qbz hdw (M.rev_mem y hyD)).symm
       by_cases h1:y∈qau M.D M.rot dw <;> by_cases h2:M.rev y∈qau M.D M.rot dw
       · have js:E_y∩qau M.D M.rot dw={y,M.rev y}:= by
          ext a;simp only [mem_inter,E_y,mem_insert,mem_singleton];exact ⟨fun h=>h.1,fun h=>⟨h,by rcases h with rfl | rfl <;> assumption⟩⟩
         rw [js,card_pair (M.rev_nfp y hyD).symm];have jt:¬ Odd 2:= by decide
         have h1e:=jq.mp h1;have h2e:=jr.mp h2;exact ⟨fun h=>ab h jt,fun hne=>ab (propext ⟨fun _=>h2e,fun _=>h1e⟩) hne⟩
       · have js:E_y∩qau M.D M.rot dw={y}:= by
          ext a;simp only [mem_inter,E_y,mem_insert,mem_singleton];exact ⟨fun ⟨h,ha⟩=> by rcases h with rfl | rfl <;> [rfl;exact ab ha h2],fun h=>⟨Or.inl h,h ▸ h1⟩⟩
         rw [js,card_singleton];have ju:Odd 1:=⟨0,rfl⟩;have h1e:=jq.mp h1;have h2n:=jr.not.mp h2;exact ⟨fun _ he=>h2n (he ▸ h1e),fun _=>ju⟩
       · have js:E_y∩qau M.D M.rot dw={M.rev y}:= by
          ext a;simp only [mem_inter,E_y,mem_insert,mem_singleton];exact ⟨fun ⟨h,ha⟩=> by rcases h with rfl | rfl <;> [exact ab ha h1;rfl],fun h=>⟨Or.inr h,h ▸ h2⟩⟩
         rw [js,card_singleton];have ju:Odd 1:=⟨0,rfl⟩;have h1n:=jq.not.mp h1;have h2e:=jr.mp h2;exact ⟨fun _ he=>h1n (he.symm ▸ h2e),fun _=>ju⟩
       · have js:E_y∩qau M.D M.rot dw=∅:= by
          ext a;simp only [mem_inter,E_y,mem_insert,mem_singleton,notMem_empty,iff_false,not_and];rintro (rfl | rfl) <;> assumption
         rw [js,card_empty];have jv:¬ Odd 0:= by decide
         have h1n:=jq.not.mp h1;have h2n:=jr.not.mp h2;exact ⟨fun h=>ab h jv,fun hne=>ab (propext ⟨fun h=>ab h h1n,fun h=>ab h h2n⟩) hne⟩
      have jw:=qd S E_y W;have jx:=hSodd W hW;rw [← Nat.not_even_iff_odd] at jp jx ⊢;change ¬ Even (symmDiff S E_y∩W).card↔W=qau M.D M.rot (M.rev y);rw [jw]
      by_cases hA:W=qau M.D M.rot y
      · by_cases hB:W=qau M.D M.rot (M.rev y)
        · have hS1:¬ Even (S∩W).card:=jx.mpr hA;have hE1:Even (E_y∩W).card:= by by_contra h;exact (jp.mp h) (propext ⟨fun _=>hB,fun _=>hA⟩)
          exact ⟨fun _=>hB,fun _ hiff=>hS1 (hiff.mpr hE1)⟩
        · have hS1:¬ Even (S∩W).card:=jx.mpr hA;have hE1:¬ Even (E_y∩W).card:=jp.mpr (fun he=>hB (he ▸ hA));exact ⟨fun h=>ab ⟨fun hs=>ab hs hS1,fun he=>ab he hE1⟩ h,fun h=>ab h hB⟩
      · by_cases hB:W=qau M.D M.rot (M.rev y)
        · have hS1:Even (S∩W).card:= by by_contra h;exact hA (jx.mp h)
          have hE1:¬ Even (E_y∩W).card:=jp.mpr (fun he=>hA (he.symm ▸ hB));exact ⟨fun _=>hB,fun _ hiff=>hE1 (hiff.mp hS1)⟩
        · have hS1:Even (S∩W).card:= by by_contra h;exact hA (jx.mp h)
          have hE1:Even (E_y∩W).card:= by by_contra h;exact (jp.mp h) (propext ⟨fun x=>ab x hA,fun x=>ab x hB⟩)
          exact ⟨fun h=>ab ⟨fun _=>hE1,fun _=>hS1⟩ h,fun h=>ab h hB⟩
  exact jm dv jh
 have jy:∀ U⊆M.qbM.erase V₀,∃ S∈M.qbB,
  ∀ W∈M.qbM.erase V₀,Odd (S∩W).card↔W∈U:= by
  intro U
  induction U using Finset.induction_on with
  | empty =>
   intro _;exact ⟨∅,mf2 ⟨mem_powerset.mpr (Finset.empty_subset _),fun _ h=>ab h (notMem_empty _)⟩,
    fun _ _=> by simp⟩
  | @insert V U' hVU' ih =>
   intro jR;have hVM:V∈M.qbM.erase V₀:=jR (mem_insert_self V U');obtain ⟨S₁,hS1,ju⟩:=jl V hVM;obtain ⟨S₂,hS2,hodd2⟩:=ih ((Finset.subset_insert V U').trans jR);let S:=symmDiff S₁ S₂;have jz:S∈M.qbB:= by
    obtain ⟨h1D,h1r⟩:=mf1 hS1;obtain ⟨h2D,h2r⟩:=mf1 hS2
    refine mf2 ⟨mem_powerset.mpr fun a ha=>?_,fun a ha=>?_⟩
    · simp only [S,Finset.mem_symmDiff] at ha
      rcases ha with ⟨h,_⟩ | ⟨h,_⟩ <;> [exact mem_powerset.mp h1D h;exact mem_powerset.mp h2D h]
    · simp only [S,Finset.mem_symmDiff] at ha ⊢
      rcases ha with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl ⟨h1r a h1,fun h=>h2 (M.rev_inv a (mem_powerset.mp h1D h1) ▸ h2r _ h)⟩
      · exact Or.inr ⟨h2r a h1,fun h=>h2 (M.rev_inv a (mem_powerset.mp h2D h1) ▸ h1r _ h)⟩
   refine ⟨S,jz,fun W hW=>?_⟩
   have jw:=qd S₁ S₂ W;have ho1:=ju W hW;have ho2:=hodd2 W hW;rw [← Nat.not_even_iff_odd] at ho1 ho2 ⊢;change ¬ Even (symmDiff S₁ S₂∩W).card↔W∈insert V U';rw [jw,mem_insert]
   by_cases hWV:W=V
   · rw [hWV] at ho1 ho2 ⊢;have jA:¬ Even (S₁∩V).card:=ho1.mpr rfl;have jB:Even (S₂∩V).card:= by by_contra h;exact hVU' (ho2.mp h)
     simp [jA,jB]
   · have jC:Even (S₁∩W).card:= by by_contra h;exact hWV (ho1.mp h)
     simp [hWV,jC,ho2]
 let pickS:Finset (Finset α)→ Finset α:= fun U =>
  if h:U⊆M.qbM.erase V₀ then Classical.choose (jy U h) else ∅
 have jD:(M.qbI ×ˢ (M.qbM.erase V₀).powerset).card≤ M.qbB.card:= by
  have jE:Set.InjOn (fun p:Finset α × Finset (Finset α)=>symmDiff p.1 (pickS p.2))
   (↑(M.qbI ×ˢ (M.qbM.erase V₀).powerset):Set (Finset α × Finset (Finset α))):= by
   rintro ⟨C₁,U₁⟩ h1 ⟨C₂,U₂⟩ h2 heq;obtain ⟨hC1,hU1⟩:=mem_product.mp (Finset.mem_coe.mp h1);obtain ⟨hC2,hU2⟩:=mem_product.mp (Finset.mem_coe.mp h2);have jF:U₁⊆M.qbM.erase V₀:=mem_powerset.mp hU1;have jG:U₂⊆M.qbM.erase V₀:=mem_powerset.mp hU2;have jH:=Classical.choose_spec (jy U₁ jF);have jI:=Classical.choose_spec (jy U₂ jG);have jJ:U₁=U₂:= by
    ext W
    by_cases hWM:W∈M.qbM.erase V₀
    · obtain ⟨_,hWV⟩:=me1 hWM;obtain ⟨dw,hdw,rfl⟩:=mi1 hWV;have he1:Even (C₁∩qau M.D M.rot dw).card:=(mf1 hC1).2 dw hdw;have he2:Even (C₂∩qau M.D M.rot dw).card:=(mf1 hC2).2 dw hdw;have hp1:=qd C₁ (pickS U₁) (qau M.D M.rot dw);have hp2:=qd C₂ (pickS U₂) (qau M.D M.rot dw);have jK:pickS U₁=Classical.choose (jy U₁ jF):= by dsimp only [pickS];simp only [jF,↓reduceDIte]
      have jL:pickS U₂=Classical.choose (jy U₂ jG):= by dsimp only [pickS];simp only [jG,↓reduceDIte]
      have ho1:=jH.2 _ hWM;have ho2:=jI.2 _ hWM;rw [← jK] at ho1;rw [← jL] at ho2;rw [← Nat.not_even_iff_odd] at ho1 ho2;dsimp only at heq;have jM:Even (symmDiff C₁ (pickS U₁)∩qau M.D M.rot dw).card ↔
       Even (symmDiff C₂ (pickS U₂)∩qau M.D M.rot dw).card:= by rw [heq]
      have jN:Even (symmDiff C₁ (pickS U₁)∩qau M.D M.rot dw).card ↔
       Even (pickS U₁∩qau M.D M.rot dw).card :=
       hp1.trans ⟨fun h=>h.mp he1,fun h=>⟨fun _=>h,fun _=>he1⟩⟩
      have jO:Even (symmDiff C₂ (pickS U₂)∩qau M.D M.rot dw).card ↔
       Even (pickS U₂∩qau M.D M.rot dw).card :=
       hp2.trans ⟨fun h=>h.mp he2,fun h=>⟨fun _=>h,fun _=>he2⟩⟩
      have jP:Even (pickS U₁∩qau M.D M.rot dw).card ↔
       Even (pickS U₂∩qau M.D M.rot dw).card:=jN.symm.trans (jM.trans jO)
      exact ho1.symm.trans ((not_congr jP).trans ho2)
    · exact ⟨fun h=>ab (jF h) hWM,fun h=>ab (jG h) hWM⟩
   subst jJ;dsimp only at heq;have jQ:C₁=C₂:= by
    have:=cA (fun X=>symmDiff X (pickS U₁)) heq
    simpa [symmDiff_assoc] using this
   exact Prod.ext jQ rfl
  have jR:(M.qbI ×ˢ (M.qbM.erase V₀).powerset).image (fun p=>symmDiff p.1 (pickS p.2))⊆M.qbB:= by
   intro X hX;obtain ⟨⟨C,U⟩,hCU,rfl⟩:=mi1 hX;obtain ⟨hC,hU⟩:=mem_product.mp hCU;have hUs:U⊆M.qbM.erase V₀:=mem_powerset.mp hU;have hS:pickS U∈M.qbB:= by dsimp only [pickS];simp only [hUs,↓reduceDIte];exact (Classical.choose_spec (jy U hUs)).1
   obtain ⟨h1D,h1r⟩:=mf1 (mf1 hC).1;obtain ⟨h2D,h2r⟩:=mf1 hS
   refine mf2 ⟨mem_powerset.mpr fun a ha=>?_,fun a ha=>?_⟩
   · simp only [Finset.mem_symmDiff] at ha
     rcases ha with ⟨h,_⟩ | ⟨h,_⟩ <;> [exact mem_powerset.mp h1D h;exact mem_powerset.mp h2D h]
   · simp only [Finset.mem_symmDiff] at ha ⊢
     rcases ha with ⟨h1,h2⟩ | ⟨h1,h2⟩
     · exact Or.inl ⟨h1r a h1,fun h=>h2 (M.rev_inv a (mem_powerset.mp h1D h1) ▸ h2r _ h)⟩
     · exact Or.inr ⟨h2r a h1,fun h=>h2 (M.rev_inv a (mem_powerset.mp h2D h1) ▸ h1r _ h)⟩
  calc (M.qbI ×ˢ (M.qbM.erase V₀).powerset).card
        = ((M.qbI ×ˢ (M.qbM.erase V₀).powerset).image (fun p=>symmDiff p.1 (pickS p.2))).card :=
          (card_image_of_injOn jE).symm
   _≤ M.qbB.card:=card_le_card jR
 rw [card_product,Finset.card_powerset,card_erase_of_mem hV₀,M.qbo] at jD;have jS:1≤ M.numV:=card_pos.mpr ⟨V₀,hV₀⟩;have jT:1≤ M.numF:=card_pos.mpr ⟨F₀,hF₀⟩;have jU:2 ^ M.numE=2 ^ (M.numF - 1)*2 ^ (M.numV - 1):= by
  rw [← pow_add];congr 1;have:=hg.2;omega
 have jV:M.qbI.card≤ 2 ^ (M.numF - 1):= by
  have jW:0 < 2 ^ (M.numV - 1):=Nat.two_pow_pos _;have jX:M.qbI.card*2 ^ (M.numV - 1)≤ 2 ^ (M.numF - 1)*2 ^ (M.numV - 1):= by
   have hVe:M.qbM.card=M.numV:=rfl;rw [hVe] at jD;exact jD.trans_eq jU
  exact Nat.le_of_mul_le_mul_right jX jW
 have jY:(M.qbL.erase F₀).powerset.image M.qbC=M.qbI :=
  Finset.eq_of_subset_of_card_le ja (by rw [jk];exact jV)
 intro S hS;rw [← jY] at hS;obtain ⟨A,hA,hAS⟩:=mi1 hS;exact ⟨A,mem_powerset.mp hA,hAS⟩
open Classical in
lemma qb (D:Finset α) (f:α→ α) (hf:qaK D f)
 {d₀:α} (hd₀:d₀∈D) (L:ℕ) (hL_pos:0 < L) (hL_eq:f^[L] d₀=d₀)
 (hL_min:∀ t:ℕ,0 < t→ t < L→ f^[t] d₀≠d₀) :
 (qau D f d₀).card=L:= by
 have him:qau D f d₀=(Finset.range L).image (fun i=>f^[i] d₀):= by
  ext x;simp only [qau,mem_filter,mem_image,mem_range];constructor
  · rintro ⟨_,⟨n,hn⟩⟩
    refine ⟨n%L,Nat.mod_lt n hL_pos,?_⟩
    have ja:∀ m:ℕ,f^[L*m] d₀=d₀:= fun m=> by
     induction m with | zero=>simp | succ s ihs=>rw [Nat.mul_succ,ita,hL_eq,ihs]
    have jb:f^[L*(n / L)+n%L] d₀=x:= by rw [Nat.div_add_mod];exact hn
    rw [ita] at jb;have jc:f^[L*(n / L)] (f^[n%L] d₀)=f^[n%L] (f^[L*(n / L)] d₀):= by
     rw [← ita,← ita,Nat.add_comm]
    rwa [jc,ja] at jb
  · rintro ⟨i,_,rfl⟩;exact ⟨qad D f hf i hd₀,⟨i,rfl⟩⟩
 have jd:Set.InjOn (fun i:ℕ=>f^[i] d₀) (Finset.range L:Set ℕ):= by
  intro a ha b hb heq;have ha':a < L:=mem_range.mp ha;have hb':b < L:=mem_range.mp hb;have je:∀ x y:ℕ,x < y→ y < L→ f^[x] d₀=f^[y] d₀→ False:= by
   intro x y hxy hyL h;have jf:∀ t:ℕ,∀ u∈D,∀ v∈D,f^[t] u=f^[t] v→ u=v:= fun t=> by
    induction t with
    | zero=>intro _ _ _ _ he;exact he
    | succ s ihs =>
     intro u hu v hv he;rw [its',its'] at he;exact ihs u hu v hv (hf.2 (qad D f hf s hu) (qad D f hf s hv) he)
   have jg:f^[x] (f^[y - x] d₀)=f^[x] d₀:= by
    rw [← ita,show x+(y - x)=y by omega];exact h.symm
   exact hL_min (y - x) (by omega) (by omega) (jf x _ (qad D f hf (y - x) hd₀) d₀ hd₀ jg)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact je a b hlt hb' heq
  · exact je b a hgt ha' heq.symm
 rw [him,card_image_of_injOn jd,Finset.card_range]
open Classical in
lemma qU {β:Type*} [DecidableEq β] {c k:ℕ} (hc:7≤ c)
 (u v:Fin k→ Fin c)
 (M₀:CMap (β ⊕ ℕ)) (col₀:β ⊕ ℕ→ Fin c)
 (hg0:M₀.qbJ) (hs0:M₀.qbD) (hV0:M₀.numV=c)
 (horb0:∀ d₁∈M₀.D,∀ d₂∈M₀.D,qaD M₀.rot d₁ d₂↔col₀ d₁=col₀ d₂)
 (hed0:∀ e:Fin k,u e≠v e→ ∃ d∈M₀.D,col₀ d=u e∧col₀ (M₀.rev d)=v e) :
 ∃ (M:CMap (β ⊕ ℕ)) (col:β ⊕ ℕ→ Fin c),
  M.qbJ∧M.qbD∧M.numV=c ∧
  (∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂) ∧
  (∀ e:Fin k,u e≠v e→ ∃ d∈M.D,col d=u e∧col (M.rev d)=v e) ∧
  (∀ d∈M.D,M.face (M.face (M.face d))=d∧(qau M.D M.face d).card=3):= by
 suffices hgen:∀ m:ℕ,∀ (M:CMap (β ⊕ ℕ)) (col:β ⊕ ℕ→ Fin c),
  3*c - 6 - M.numE=m →
  M.qbJ→ M.qbD→ M.numV=c →
  (∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂) →
  (∀ e:Fin k,u e≠v e→ ∃ d∈M.D,col d=u e∧col (M.rev d)=v e) →
  ∃ (M':CMap (β ⊕ ℕ)) (col':β ⊕ ℕ→ Fin c),
   M'.qbJ∧M'.qbD∧M'.numV=c ∧
   (∀ d₁∈M'.D,∀ d₂∈M'.D,qaD M'.rot d₁ d₂↔col' d₁=col' d₂) ∧
   (∀ e:Fin k,u e≠v e→ ∃ d∈M'.D,col' d=u e∧col' (M'.rev d)=v e) ∧
   (∀ d∈M'.D,M'.face (M'.face (M'.face d))=d∧(qau M'.D M'.face d).card=3) by
  exact hgen (3*c - 6 - M₀.numE) M₀ col₀ rfl hg0 hs0 hV0 horb0 hed0
 intro m;induction m using Nat.strong_induction_on with
 | ind m ih =>
  intro M col hm hg hsimp hVc horb hed;have ja:∀ d∈M.D,col (M.rot d)=col d:= fun d hd =>
   ((horb d hd (M.rot d) (M.rot_mem d hd)).mp ⟨1,rfl⟩).symm
  have jb:1≤ M.numF:= by
   obtain ⟨dx,hdx⟩:=hg.1.1;exact card_pos.mpr ⟨qau M.D M.face dx,mi2 ⟨dx,hdx,rfl⟩⟩
  have he2:2≤ M.numE:= by have:=hg.2;omega
  have jc:M.numE+6≤ 3*c:= by rw [← hVc];exact M.qbi hg hsimp he2
  have jd:∀ u₁ u₂:β ⊕ ℕ,u₁∈M.D→ u₂∈M.D →
   qaD M.face (M.rev u₁) (M.rev u₂) →
   col u₁≠col u₂ →
   (¬ ∃ d∈M.D,col d=col u₁∧col (M.rev d)=col u₂) →
   ∃ (M':CMap (β ⊕ ℕ)) (col':β ⊕ ℕ→ Fin c),
    M'.qbJ∧M'.qbD∧M'.numV=c ∧
    (∀ d₁∈M'.D,∀ d₂∈M'.D,qaD M'.rot d₁ d₂↔col' d₁=col' d₂) ∧
    (∀ e:Fin k,u e≠v e→ ∃ d∈M'.D,col' d=u e∧col' (M'.rev d)=v e) ∧
    (∀ d∈M'.D,M'.face (M'.face (M'.face d))=d∧(qau M'.D M'.face d).card=3):= by
   intro u₁ u₂ hu1 hu2 hface hcne hno_edge;have je:u₁≠u₂:= fun h=>hcne (cA col h);obtain ⟨e₁,e₂,he1,he2',hene⟩:=qF M.D;let M':=M.qbu u₁ u₂ e₁ e₂ hu1 hu2 je he1 he2' hene;let col':β ⊕ ℕ→ Fin c:= fun x=>if x=e₁ then col u₁ else if x=e₂ then col u₂ else col x
   have jf:=M.qbe u₁ u₂ e₁ e₂ hu1 hu2 je he1 he2' hene hg hface;have hrot':=M.qba col horb u₁ u₂ e₁ e₂ hu1 hu2 je he1 he2' hene;have jh:∀ d∈M.D,d∈M'.D∧M'.rev d=M.rev d∧col' d=col d:= fun d hd=> by
    have h1:d≠e₁:= fun h=>he1 (h ▸ hd);have h2:d≠e₂:= fun h=>he2' (h ▸ hd);exact ⟨by dsimp only [M',CMap.qbu];exact miom (miom hd),
     by dsimp only [M',CMap.qbu];simp only [h1,h2,↓reduceIte],
     by dsimp only [col'];simp only [h1,h2,↓reduceIte]⟩
   have ji:M'.rev e₁=e₂:= by dsimp only [M',CMap.qbu];simp
   have jj:M'.rev e₂=e₁:= by dsimp only [M',CMap.qbu];simp only [hene.symm,↓reduceIte]
   have jk:col' e₁=col u₁:= by dsimp only [col'];simp
   have jl:col' e₂=col u₂:= by dsimp only [col'];simp only [hene.symm,↓reduceIte]
   have hsimp':M'.qbD:= by
    refine ⟨fun d hd hor=>?_,fun d₁ hd1 d₂ hd2 ho1 ho2=>?_⟩
    · have jn:col' d=col' (M'.rev d):=(hrot'.2 d hd (M'.rev d) (M'.rev_mem d hd)).mp hor;dsimp only [M',CMap.qbu] at hd;simp only [mem_insert] at hd
      rcases hd with rfl | rfl | hdD
      · rw [jj,jl,jk] at jn;exact hcne jn.symm
      · rw [ji,jk,jl] at jn;exact hcne jn
      · rw [(jh d hdD).2.1,(jh d hdD).2.2,(jh _ (M.rev_mem d hdD)).2.2] at jn;exact hsimp.1 d hdD ((horb d hdD (M.rev d) (M.rev_mem d hdD)).mpr jn)
    · have hc1:col' d₁=col' d₂:=(hrot'.2 d₁ hd1 d₂ hd2).mp ho1;have hc2:col' (M'.rev d₁)=col' (M'.rev d₂):=(hrot'.2 _ (M'.rev_mem d₁ hd1) _ (M'.rev_mem d₂ hd2)).mp ho2;dsimp only [M',CMap.qbu] at hd1 hd2;simp only [mem_insert] at hd1 hd2
      rcases hd1 with rfl | rfl | h1D <;> rcases hd2 with rfl | rfl | h2D
      · rfl
      · rw [jl,jk] at hc1;exact ab hc1.symm hcne
      · rw [jl,(jh d₂ h2D).2.2] at hc1;rw [jj,jk,(jh d₂ h2D).2.1,(jh _ (M.rev_mem d₂ h2D)).2.2] at hc2;exact ab ⟨M.rev d₂,M.rev_mem d₂ h2D,hc2.symm,by rw [M.rev_inv d₂ h2D];exact hc1.symm⟩ hno_edge
      · rw [jk,jl] at hc1;exact ab hc1 hcne
      · rfl
      · rw [jk,(jh d₂ h2D).2.2] at hc1;rw [ji,jl,(jh d₂ h2D).2.1,(jh _ (M.rev_mem d₂ h2D)).2.2] at hc2;exact ab ⟨d₂,h2D,hc1.symm,hc2.symm⟩ hno_edge
      · rw [jl,(jh d₁ h1D).2.2] at hc1;rw [jj,jk,(jh d₁ h1D).2.1,(jh _ (M.rev_mem d₁ h1D)).2.2] at hc2;exact ab ⟨M.rev d₁,M.rev_mem d₁ h1D,hc2,by rw [M.rev_inv d₁ h1D];exact hc1⟩ hno_edge
      · rw [jk,(jh d₁ h1D).2.2] at hc1;rw [ji,jl,(jh d₁ h1D).2.1,(jh _ (M.rev_mem d₁ h1D)).2.2] at hc2;exact ab ⟨d₁,h1D,hc1,hc2⟩ hno_edge
      · rw [(jh d₁ h1D).2.2,(jh d₂ h2D).2.2] at hc1;rw [(jh d₁ h1D).2.1,(jh d₂ h2D).2.1,
         (jh _ (M.rev_mem d₁ h1D)).2.2,(jh _ (M.rev_mem d₂ h2D)).2.2] at hc2
        exact hsimp.2 d₁ h1D d₂ h2D ((horb d₁ h1D d₂ h2D).mpr hc1)
         ((horb _ (M.rev_mem d₁ h1D) _ (M.rev_mem d₂ h2D)).mpr hc2)
   have hed':∀ e:Fin k,u e≠v e→ ∃ d∈M'.D,col' d=u e∧col' (M'.rev d)=v e:= fun e he=> by
    obtain ⟨d,hd,h1,h2⟩:=hed e he;exact ⟨d,(jh d hd).1,(jh d hd).2.2.trans h1,
     by rw [(jh d hd).2.1];exact (jh _ (M.rev_mem d hd)).2.2.trans h2⟩
   have hE':M.numE+1=M'.numE:=jf.2.2.2;have jp:M'.numE+6≤ 3*c:= by
    have jq:1≤ M'.numF:= by
     obtain ⟨dx,hdx⟩:=jf.1.1.1;exact card_pos.mpr ⟨qau M'.D M'.face dx,mi2 ⟨dx,hdx,rfl⟩⟩
    rw [← jf.2.1.trans hVc];exact M'.qbi jf.1 hsimp' (by omega)
   exact ih (3*c - 6 - M'.numE) (by omega) M' col' rfl jf.1 hsimp' (jf.2.1.trans hVc) hrot'.2 hed'
  by_cases hbig:∃ d₀∈M.D,4≤ (qau M.D M.face d₀).card
  · obtain ⟨d₀,hd₀,h4⟩:=hbig;obtain ⟨L,hL_pos,hL_eq,hL_min⟩:=qI M.D M.face M.qbv hd₀;have jr:(qau M.D M.face d₀).card=L :=
     qb M.D M.face M.qbv hd₀ L hL_pos hL_eq hL_min
    have hL4:4≤ L:= by omega
    have js:∀ i:ℕ,M.face^[i] d₀∈M.D:= fun i=>qad M.D M.face M.qbv i hd₀;have jt:∀ i:ℕ,qaD M.face d₀ (M.face^[i] d₀):= fun i=>⟨i,rfl⟩;have ju:=qaj M.D M.face M.qbv;have jv:∀ i:ℕ,M.rot (M.rev (M.face^[i] d₀))=M.face^[i+1] d₀:= fun i=> by
     rw [its'];rfl
    have jw:∀ i:ℕ,col (M.rev (M.face^[i] d₀))=col (M.face^[i+1] d₀):= fun i=> by
     rw [← ja _ (M.rev_mem _ (js i)),jv i]
    by_cases hrep:∃ i < L,∃ j < L,i < j∧col (M.face^[i] d₀)=col (M.face^[j] d₀)
    · obtain ⟨i₀,hi₀,j₀,hj₀,hij,hcij⟩:=hrep;let d':=M.face^[i₀] d₀;have hd':d'∈M.D:=js i₀;have hL_eq':M.face^[L] d'=d':= by
       dsimp only [d'];rw [← ita,Nat.add_comm,ita,hL_eq]
      have hL_min':∀ t:ℕ,0 < t→ t < L→ M.face^[t] d'≠d':= by
       intro t ht1 ht2 h;dsimp only [d'] at h;have jz:∀ s:ℕ,∀ x∈M.D,∀ y∈M.D,M.face^[s] x=M.face^[s] y→ x=y:= fun s=> by
        induction s with
        | zero=>intro _ _ _ _ he;exact he
        | succ r ihr =>
         intro x hx y hy he;rw [its',its'] at he;exact ihr x hx y hy (M.qbv.2 (qad M.D M.face M.qbv r hx) (qad M.D M.face M.qbv r hy) he)
       have h1:M.face^[i₀] (M.face^[t] d₀)=M.face^[i₀] d₀:= by
        rw [← ita,Nat.add_comm,ita];exact h
       exact hL_min t ht1 ht2 (jz i₀ _ (js t) d₀ hd₀ h1)
      let q:=j₀ - i₀;have jA:0 < q:= by omega
      have jB:q < L:= by omega
      have hcq:col (M.face^[q] d')=col d':= by
       dsimp only [q,d'];rw [← ita,show j₀ - i₀+i₀=j₀ by omega];exact hcij.symm
      let a0:=d';let a1:=M.face d';let aLm1:=M.face^[L - 1] d';let aLm2:=M.face^[L - 2] d';have jC:a0∈M.D:=hd';have jD:a1∈M.D:=M.qbv.1 d' hd';have jE:aLm1∈M.D:=qad M.D M.face M.qbv (L - 1) hd';have jF:aLm2∈M.D:=qad M.D M.face M.qbv (L - 2) hd';have jG:M.face aLm1=a0:= by
       dsimp only [aLm1,a0];rw [← its' M.face (L - 1),show (L - 1).succ=L by omega];exact hL_eq'
      have jH:M.face aLm2=aLm1:= by
       dsimp only [aLm2,aLm1];rw [← its' M.face (L - 2),show (L - 2).succ=L - 1 by omega]
      have jI:col (M.rev a0)=col a1:= by
       rw [← ja _ (M.rev_mem a0 jC)];rfl
      have jJ:col (M.rev aLm2)=col aLm1:= by
       rw [← ja _ (M.rev_mem aLm2 jF)];exact cA col jH
      have jK:col (M.rev aLm1)=col a0:= by
       rw [← ja _ (M.rev_mem aLm1 jE)];exact cA col jG
      have jL:col (M.rev a0)≠col (M.rev aLm2):= by
       intro hsame;rw [jI,jJ] at hsame;have ho1:qaD M.rot aLm1 (M.rev a0):=(horb aLm1 jE (M.rev a0) (M.rev_mem a0 jC)).mpr (hsame.symm.trans jI.symm);have ho2:qaD M.rot (M.rev aLm1) (M.rev (M.rev a0)):= by
        rw [M.rev_inv a0 jC];exact (horb _ (M.rev_mem aLm1 jE) a0 jC).mpr jK
       have jM:aLm1=M.rev a0:=hsimp.2 aLm1 jE (M.rev a0) (M.rev_mem a0 jC) ho1 ho2;have jN:M.rot a0=a0:= by
        have:M.face aLm1=M.rot a0:= by dsimp only [CMap.face];rw [jM,M.rev_inv a0 jC]
        exact this.symm.trans jG
       have jO:∀ t:ℕ,M.rot^[t] a0=a0:= fun t=> by
        induction t with | zero=>rfl | succ s ihs=>rw [its',ihs,jN]
       obtain ⟨t,ht⟩:=(horb a0 jC (M.face^[q] d') (qad M.D M.face M.qbv q hd')).mpr hcq.symm;exact hL_min' q jA jB ((jO t).symm.trans ht).symm
      have jP:¬ ∃ d∈M.D,col d=col (M.rev a0)∧col (M.rev d)=col (M.rev aLm2):= by
       rintro ⟨eadj,headjD,jk,jl⟩;rw [jI] at jk;rw [jJ] at jl;have jQ:col a0≠col a1:= fun h=>hsimp.1 a0 jC ((horb a0 jC (M.rev a0) (M.rev_mem a0 jC)).mpr (h.trans jI.symm));have jR:col a0≠col aLm1:= fun h=>hsimp.1 aLm1 jE ((horb aLm1 jE (M.rev aLm1) (M.rev_mem aLm1 jE)).mpr (h.symm.trans jK.symm));have jL':col a1≠col aLm1:= by rw [← jI,← jJ];exact jL
       let S:Finset (β ⊕ ℕ):={a0,M.rev a0,aLm1,M.rev aLm1,eadj,M.rev eadj};have jT:S∈M.qbB:= by
        refine mf2 ⟨mem_powerset.mpr fun x hx=>?_,fun x hx=>?_⟩
        · simp only [S,mem_insert,mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact jC | exact M.rev_mem _ jC | exact jE | exact M.rev_mem _ jE | exact headjD | exact M.rev_mem _ headjD
        · simp only [S,mem_insert,mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · rw [M.rev_inv a0 jC];exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · rw [M.rev_inv aLm1 jE];exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · rw [M.rev_inv eadj headjD];exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
       have jU:S∈M.qbI:= by
        refine mf2 ⟨jT,fun x hx=>?_⟩
        have jV:∀ z∈M.D,z∈qau M.D M.rot x↔col z=col x:= fun z hz=> by
         simp only [qau,mem_filter,hz,true_and];exact (horb x hx z hz).trans eq_comm
        by_cases hx0:col x=col a0
        · have jW:S∩qau M.D M.rot x={a0,M.rev aLm1}:= by
           ext z;simp only [mem_inter,S,mem_insert,mem_singleton];constructor
           · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl,hzO⟩
             · exact Or.inl rfl
             · have h:=(jV _ (M.rev_mem a0 jC)).mp hzO;rw [jI,hx0] at h;exact ab h.symm jQ
             · have h:=(jV _ jE).mp hzO;rw [hx0] at h;exact ab h.symm jR
             · exact Or.inr rfl
             · have h:=(jV _ headjD).mp hzO;rw [jk,hx0] at h;exact ab h.symm jQ
             · have h:=(jV _ (M.rev_mem eadj headjD)).mp hzO;rw [jl,hx0] at h;exact ab h.symm jR
           · rintro (rfl | rfl)
             · exact ⟨Or.inl rfl,(jV a0 jC).mpr hx0.symm⟩
             · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))),(jV _ (M.rev_mem aLm1 jE)).mpr (jK.trans hx0.symm)⟩
          have jX:a0≠M.rev aLm1:= fun h=>jL' (by rw [← jI,h,M.rev_inv aLm1 jE])
          rw [jW,card_pair jX];exact ⟨1,rfl⟩
        · by_cases hx1:col x=col a1
          · have jW:S∩qau M.D M.rot x={M.rev a0,eadj}:= by
             ext z;simp only [mem_inter,S,mem_insert,mem_singleton];constructor
             · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl,hzO⟩
               · have h:=(jV _ jC).mp hzO;rw [hx1] at h;exact ab h jQ
               · exact Or.inl rfl
               · have h:=(jV _ jE).mp hzO;rw [hx1] at h;exact ab h.symm jL'
               · have h:=(jV _ (M.rev_mem aLm1 jE)).mp hzO;rw [jK,hx1] at h;exact ab h jQ
               · exact Or.inr rfl
               · have h:=(jV _ (M.rev_mem eadj headjD)).mp hzO;rw [jl,hx1] at h;exact ab h.symm jL'
             · rintro (hz | hz)
               · rw [hz];exact ⟨Or.inr (Or.inl rfl),(jV _ (M.rev_mem a0 jC)).mpr (jI.trans hx1.symm)⟩
               · rw [hz];exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),(jV eadj headjD).mpr (jk.trans hx1.symm)⟩
            have jX:M.rev a0≠eadj:= fun h=>jR (by rw [← M.rev_inv a0 jC,h];exact jl)
            rw [jW,card_pair jX];exact ⟨1,rfl⟩
          · by_cases hx2:col x=col aLm1
            · have jW:S∩qau M.D M.rot x={aLm1,M.rev eadj}:= by
               ext z;simp only [mem_inter,S,mem_insert,mem_singleton];constructor
               · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl,hzO⟩
                 · have h:=(jV _ jC).mp hzO;rw [hx2] at h;exact ab h jR
                 · have h:=(jV _ (M.rev_mem a0 jC)).mp hzO;rw [jI,hx2] at h;exact ab h jL'
                 · exact Or.inl rfl
                 · have h:=(jV _ (M.rev_mem aLm1 jE)).mp hzO;rw [jK,hx2] at h;exact ab h jR
                 · have h:=(jV _ headjD).mp hzO;rw [jk,hx2] at h;exact ab h jL'
                 · exact Or.inr rfl
               · rintro (rfl | rfl)
                 · exact ⟨Or.inr (Or.inr (Or.inl rfl)),(jV aLm1 jE).mpr hx2.symm⟩
                 · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),(jV _ (M.rev_mem eadj headjD)).mpr (jl.trans hx2.symm)⟩
              have jX:aLm1≠M.rev eadj:= fun h=>jQ (by rw [← jK,h,M.rev_inv eadj headjD];exact jk)
              rw [jW,card_pair jX];exact ⟨1,rfl⟩
            · have jW:S∩qau M.D M.rot x=∅:= by
               ext z;simp only [mem_inter,S,mem_insert,mem_singleton,notMem_empty,iff_false,not_and];rintro (rfl | rfl | rfl | rfl | rfl | rfl) hzO
               · exact hx0 ((jV _ jC).mp hzO).symm
               · exact hx1 (jI.symm.trans ((jV _ (M.rev_mem a0 jC)).mp hzO)).symm
               · exact hx2 ((jV _ jE).mp hzO).symm
               · exact hx0 (jK.symm.trans ((jV _ (M.rev_mem aLm1 jE)).mp hzO)).symm
               · exact hx1 (jk.symm.trans ((jV _ headjD).mp hzO)).symm
               · exact hx2 (jl.symm.trans ((jV _ (M.rev_mem eadj headjD)).mp hzO)).symm
              rw [jW,card_empty];exact ⟨0,rfl⟩
       let F₀:=qau M.D M.face a0;have hF₀:F₀∈M.qbL:=mi2 ⟨a0,jC,rfl⟩;obtain ⟨A,hAsub,hAS⟩:=M.qbb hg F₀ hF₀ S jU;have jY:F₀∉A:= fun h=>(me1 (hAsub h)).1 rfl;have jZ:a0∈M.qbC A:=hAS.symm ▸ mem_insert_self a0 _;have jaa:qau M.D M.face (M.rev a0)∈A:= by
        have hne:=(mf1 jZ).2
        by_contra hnot;exact hne (propext ⟨fun h=>ab h jY,fun h=>ab h hnot⟩)
       have jab:qau M.D M.face (M.rot a0)∈A:= by
        have jac:qau M.D M.face (M.rot a0)=qau M.D M.face (M.rev a0) :=
         ((qE M.D M.face M.qbv (M.rev_mem a0 jC) (M.rot_mem a0 jC)).mpr
          ⟨1,by rw [iterate_one];dsimp only [CMap.face];rw [M.rev_inv a0 jC]⟩).symm
        rwa [jac]
       obtain ⟨k,hk_pos,hk_eq,hk_min⟩:=qI M.D M.rot M.qbz jC;have jad:M.rot (M.rev aLm1)=a0:=jG;have jae:∀ t:ℕ,1≤ t→ t < k→ qau M.D M.face (M.rot^[t] a0)∈A:= by
        intro t ht1 ht2;induction t with
        | zero=>omega
        | succ s ihs =>
         by_cases hs0:s=0
         · subst hs0;rwa [iterate_one]
         · have jaf:=ihs (by omega) (by omega)
           have hsD:M.rot^[s] a0∈M.D:=qad M.D M.rot M.qbz s jC;have jag:M.rot^[s] a0≠a0:=hk_min s (by omega) (by omega)
           have jah:M.rot^[s] a0≠M.rev aLm1:= by
            intro h;have h1:M.rot^[s+1] a0=a0:= by rw [its',h,jad]
            exact hk_min (s+1) (by omega) ht2 h1
           have jai:M.rot^[s] a0∉S:= by
            simp only [S,mem_insert,mem_singleton,not_or];have hcs:col (M.rot^[s] a0)=col a0:=((horb a0 jC _ hsD).mp ⟨s,rfl⟩).symm
            refine ⟨jag,fun h=>jQ (hcs.symm.trans (h ▸ jI)),
             fun h=>jR (hcs.symm.trans (cA col h)),jah,
             fun h=>jQ (hcs.symm.trans (h ▸ jk)),
             fun h=>jR (hcs.symm.trans (h ▸ jl))⟩
           have jaj:M.rot^[s] a0∉M.qbC A:=hAS.symm ▸ jai;have jak:(qau M.D M.face (M.rot^[s] a0)∈A)=(qau M.D M.face (M.rev (M.rot^[s] a0))∈A):= by
            by_contra hne;exact jaj (mf2 ⟨hsD,hne⟩)
           have jac:qau M.D M.face (M.rot (M.rot^[s] a0))=qau M.D M.face (M.rev (M.rot^[s] a0)) :=
            ((qE M.D M.face M.qbv (M.rev_mem _ hsD) (M.rot_mem _ hsD)).mpr
             ⟨1,by rw [iterate_one];dsimp only [CMap.face];rw [M.rev_inv _ hsD]⟩).symm
           rw [its',jac,← jak];exact jaf
       have jal:M.face^[q] d'∈M.D:=qad M.D M.face M.qbv q hd';obtain ⟨n,hn⟩:=(horb a0 jC _ jal).mpr hcq.symm;have jam:M.rot^[n%k] a0=M.face^[q] d':= by
        have jan:∀ s:ℕ,M.rot^[k*s] a0=a0:= fun s=> by
         induction s with | zero=>simp | succ r ihr=>rw [Nat.mul_succ,ita,hk_eq,ihr]
        have jao:M.rot^[k*(n / k)+n%k] a0=M.face^[q] d':= by rw [Nat.div_add_mod];exact hn
        rw [ita] at jao;have jap:M.rot^[k*(n / k)] (M.rot^[n%k] a0)=M.rot^[n%k] (M.rot^[k*(n / k)] a0):= by
         rw [← ita,← ita,Nat.add_comm]
        rwa [jap,jan] at jao
       have jaq:n%k≠0:= by
        intro h0;rw [h0] at jam;simp at jam;exact hL_min' q jA jB jam.symm
       have jar:qau M.D M.face (M.face^[q] d')∈A:= by
        rw [← jam];exact jae (n%k) (by omega) (Nat.mod_lt n hk_pos)
       have jas:qau M.D M.face (M.face^[q] d')=F₀ :=
        ((qE M.D M.face M.qbv jC jal).mpr ⟨q,rfl⟩).symm
       rw [jas] at jar;exact jY jar
      have jat:qaD M.face (M.rev (M.rev a0)) (M.rev (M.rev aLm2)):= by
       rw [M.rev_inv a0 jC,M.rev_inv aLm2 jF];exact ⟨L - 2,rfl⟩
      exact jd (M.rev a0) (M.rev aLm2) (M.rev_mem a0 jC) (M.rev_mem aLm2 jF) jat jL jP
    · push Not at hrep;have jau:∀ i < L,∀ j < L,col (M.face^[i] d₀)=col (M.face^[j] d₀)→ i=j:= by
       intro i hi j hj heq;by_contra hne
       rcases lt_or_gt_of_ne hne with hlt | hgt
       · exact hrep i hi j hj hlt heq
       · exact hrep j hj i hi hgt heq.symm
      let u0:=M.rev (M.face^[L - 1] d₀);let u1:=M.rev d₀;let u2:=M.rev (M.face^[1] d₀);let u3:=M.rev (M.face^[2] d₀);have jav:u0∈M.D:=M.rev_mem _ (js (L - 1));have jaw:u1∈M.D:=M.rev_mem _ hd₀;have jax:u2∈M.D:=M.rev_mem _ (js 1);have jay:u3∈M.D:=M.rev_mem _ (js 2);have jaz:col u0=col d₀:= by
       dsimp only [u0];rw [jw (L - 1),show L - 1+1=L by omega,hL_eq]
      have jaA:col u1=col (M.face^[1] d₀):=jw 0;have jaB:col u2=col (M.face^[2] d₀):=jw 1;have jaC:col u3=col (M.face^[3] d₀):=jw 2;have jaD:qaD M.face (M.rev u0) (M.rev u2):= by
       dsimp only [u0,u2];rw [M.rev_inv _ (js (L - 1)),M.rev_inv _ (js 1)];exact ju.2.2 _ (js (L - 1)) d₀ hd₀ _ (js 1) (ju.2.1 d₀ hd₀ _ (js (L - 1)) ⟨L - 1,rfl⟩) ⟨1,rfl⟩
      have jaE:qaD M.face (M.rev u1) (M.rev u3):= by
       dsimp only [u1,u3];rw [M.rev_inv _ hd₀,M.rev_inv _ (js 2)];exact ⟨2,rfl⟩
      by_cases he02:∃ d∈M.D,col d=col u0∧col (M.rev d)=col u2
      · by_cases he13:∃ d∈M.D,col d=col u1∧col (M.rev d)=col u3
        · obtain ⟨M',col',hg',jaY',horb',hzu0,hzuL⟩ :=
           qal M col hg horb u0 jav [u1,u2,u3]
            (fun x hx=> by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with rfl | rfl | rfl <;> assumption)
            (fun x hx=> by
             simp only [List.mem_cons,List.not_mem_nil,or_false] at hx;dsimp only [u0];rw [M.rev_inv _ (js (L - 1))]
             rcases hx with rfl | rfl | rfl
             · rw [M.rev_inv _ hd₀];exact ju.2.1 d₀ hd₀ _ (js (L - 1)) ⟨L - 1,rfl⟩
             · rw [M.rev_inv _ (js 1)];exact ju.2.2 _ (js (L - 1)) d₀ hd₀ _ (js 1) (ju.2.1 d₀ hd₀ _ (js (L - 1)) ⟨L - 1,rfl⟩) ⟨1,rfl⟩
             · rw [M.rev_inv _ (js 2)];exact ju.2.2 _ (js (L - 1)) d₀ hd₀ _ (js 2) (ju.2.1 d₀ hd₀ _ (js (L - 1)) ⟨L - 1,rfl⟩) ⟨2,rfl⟩)
          let C:Fin 5→ Finset (Option (Fin c)):= fun i =>
           match i.val with
           | 0=>{some (col d₀)}
           | 1=>{some (col (M.face^[1] d₀))}
           | 2=>{some (col (M.face^[2] d₀))}
           | 3=>(Ico 3 L).image (fun t=>some (col (M.face^[t] d₀)))
           | _=>{none}
          exfalso
          refine qao M' col' hg' horb' C ?_ ?_ ?_ ?_
          · intro ⟨iv,hiv⟩;interval_cases iv
            · exact ⟨d₀,(jaY' d₀ hd₀).1,by simp [C,(jaY' d₀ hd₀).2.2]⟩
            · exact ⟨M.face^[1] d₀,(jaY' _ (js 1)).1,by rw [(jaY' _ (js 1)).2.2];simp [C]⟩
            · exact ⟨M.face^[2] d₀,(jaY' _ (js 2)).1,by rw [(jaY' _ (js 2)).2.2];simp [C]⟩
            · refine ⟨M.face^[3] d₀,(jaY' _ (js 3)).1,?_⟩
              rw [(jaY' _ (js 3)).2.2];exact mi2 ⟨3,mem_Ico.mpr ⟨le_refl 3,by omega⟩,rfl⟩
            · obtain ⟨dz,hdz,hdz1,_⟩:=hzu0;exact ⟨dz,hdz,by simp [C,hdz1]⟩
          · intro ⟨i,hi⟩ ⟨j,hj⟩ hij;have jaF:i≠j:= fun h=>hij (Fin.ext h);have jaG:∀ a b:Fin 5,a.val < b.val→ Disjoint (C a) (C b):= by
             rintro ⟨a,ha⟩ ⟨b,hb⟩ hab;rw [disjoint_left];intro z hz1 hz2
             interval_cases a <;> interval_cases b <;> simp only [C,mem_singleton,mem_image,mem_Ico] at hz1 hz2
             · exact ab (jau 0 (by omega) 1 (by omega) (Option.some.inj (hz1.symm.trans hz2))) (by omega)
             · exact ab (jau 0 (by omega) 2 (by omega) (Option.some.inj (hz1.symm.trans hz2))) (by omega)
             · obtain ⟨t,⟨ht1,ht2⟩,hte⟩:=hz2;exact ab (jau 0 (by omega) t ht2 (Option.some.inj (hz1.symm.trans hte.symm))) (by omega)
             · rw [hz1] at hz2;simp at hz2
             · exact ab (jau 1 (by omega) 2 (by omega) (Option.some.inj (hz1.symm.trans hz2))) (by omega)
             · obtain ⟨t,⟨ht1,ht2⟩,hte⟩:=hz2;exact ab (jau 1 (by omega) t ht2 (Option.some.inj (hz1.symm.trans hte.symm))) (by omega)
             · rw [hz1] at hz2;simp at hz2
             · obtain ⟨t,⟨ht1,ht2⟩,hte⟩:=hz2;exact ab (jau 2 (by omega) t ht2 (Option.some.inj (hz1.symm.trans hte.symm))) (by omega)
             · rw [hz1] at hz2;simp at hz2
             · obtain ⟨t,_,hte⟩:=hz1;rw [hz2] at hte;simp at hte
            rcases lt_or_gt_of_ne jaF with hlt | hgt
            · exact jaG ⟨i,hi⟩ ⟨j,hj⟩ hlt
            · exact (jaG ⟨j,hj⟩ ⟨i,hi⟩ hgt).symm
          · intro ⟨iv,hiv⟩ d₁ hd1 d₂ hd2 hc1 hc2;have jaH:∀ x∈M'.D,∀ y∈M'.D,col' x=col' y →
             ReflTransGen (fun z w=>z∈M'.D∧w∈M'.D ∧
              (M'.rot z=w∨(M'.rev z=w∧col' w∈C ⟨iv,hiv⟩))) x y:= by
             intro x hx y hy hxy;obtain ⟨n,hn⟩:=(horb' x hx y hy).mpr hxy;rw [← hn];clear hn
             induction n with
             | zero=>exact ReflTransGen.refl
             | succ s ihs =>
              rw [its'];have hsm:M'.rot^[s] x∈M'.D:=qad M'.D M'.rot M'.qbz s hx;exact rtl ihs ⟨hsm,M'.rot_mem _ hsm,Or.inl rfl⟩
            interval_cases iv
            · simp only [C,mem_singleton] at hc1 hc2;exact jaH d₁ hd1 d₂ hd2 (hc1.trans hc2.symm)
            · simp only [C,mem_singleton] at hc1 hc2;exact jaH d₁ hd1 d₂ hd2 (hc1.trans hc2.symm)
            · simp only [C,mem_singleton] at hc1 hc2;exact jaH d₁ hd1 d₂ hd2 (hc1.trans hc2.symm)
            · simp only [C,mem_image,mem_Ico] at hc1 hc2;obtain ⟨t₁,⟨ht1a,ht1b⟩,hct1⟩:=hc1;obtain ⟨t₂,⟨ht2a,ht2b⟩,hct2⟩:=hc2;have jaI:∀ t:ℕ,3≤ t→ t < L →
               ReflTransGen (fun z w=>z∈M'.D∧w∈M'.D ∧
                (M'.rot z=w∨(M'.rev z=w∧col' w∈C ⟨3,by omega⟩))) (M.face^[3] d₀) (M.face^[t] d₀):= by
               intro t ht_ge ht_lt
               induction t with
               | zero=>omega
               | succ s ihs =>
                by_cases hs3:s < 3
                · have:s+1=3:= by omega
                  rw [this]
                · have jaf:=ihs (by omega) (by omega)
                  have hsD:M.face^[s] d₀∈M.D:=js s;have jaJ:M.rev (M.face^[s] d₀)∈M.D:=M.rev_mem _ hsD;have jaK:M.face^[s+1] d₀∈M.D:=js (s+1);have jaL:ReflTransGen (fun z w=>z∈M'.D∧w∈M'.D ∧
                   (M'.rot z=w∨(M'.rev z=w∧col' w∈C ⟨3,by omega⟩))) (M.face^[s] d₀) (M.rev (M.face^[s] d₀)):= by
                   refine rsg ⟨(jaY' _ hsD).1,(jaY' _ jaJ).1,Or.inr ⟨(jaY' _ hsD).2.1,?_⟩⟩
                   rw [(jaY' _ jaJ).2.2,jw s];exact mi2 ⟨s+1,mem_Ico.mpr ⟨by omega,ht_lt⟩,rfl⟩
                  have jaM:=jaH _ (jaY' _ jaJ).1 _ (jaY' _ jaK).1
                   ((jaY' _ jaJ).2.2.trans ((cA some (jw s)).trans (jaY' _ jaK).2.2.symm))
                  exact rtr jaf (rtr jaL jaM)
              have jaN:∀ x y,ReflTransGen (fun z w=>z∈M'.D∧w∈M'.D ∧
               (M'.rot z=w∨(M'.rev z=w∧col' w∈C ⟨3,by omega⟩))) x y →
               col' x∈C ⟨3,by omega⟩ →
               ReflTransGen (fun z w=>z∈M'.D∧w∈M'.D ∧
                (M'.rot z=w∨(M'.rev z=w∧col' w∈C ⟨3,by omega⟩))) y x:= by
               intro x y hw hcx;induction hw with
               | refl=>exact ReflTransGen.refl
               | @tail a b hxa hab iha =>
                have hca:col' a∈C ⟨3,by omega⟩:= by
                 clear hab iha
                 induction hxa with
                 | refl=>exact hcx
                 | @tail p q _ hpq ihp =>
                  rcases hpq.2.2 with h1 | ⟨_,h2⟩
                  · have hcr':col' (M'.rot p)=col' p:=((horb' p hpq.1 (M'.rot p) (M'.rot_mem p hpq.1)).mp ⟨1,rfl⟩).symm;rw [← h1,hcr'];exact ihp
                  · exact h2
                have hba:ReflTransGen (fun z w=>z∈M'.D∧w∈M'.D ∧
                 (M'.rot z=w∨(M'.rev z=w∧col' w∈C ⟨3,by omega⟩))) b a:= by
                 rcases hab.2.2 with h1 | ⟨h2,_⟩
                 · have hcr':col' (M'.rot a)=col' a:=((horb' a hab.1 (M'.rot a) (M'.rot_mem a hab.1)).mp ⟨1,rfl⟩).symm;exact jaH b hab.2.1 a hab.1 (by rw [← h1,hcr'])
                 · exact rsg ⟨hab.2.1,hab.1,Or.inr ⟨by rw [← h2,M'.rev_inv a hab.1],hca⟩⟩
                exact rtr hba iha
              have c1:=jaH d₁ hd1 _ (jaY' _ (js t₁)).1 (hct1.symm.trans (jaY' _ (js t₁)).2.2.symm);have c2:=jaN _ _ (jaI t₁ ht1a ht1b) (by rw [(jaY' _ (js 3)).2.2];exact mi2 ⟨3,mem_Ico.mpr ⟨le_refl 3,by omega⟩,rfl⟩)
              have c3:=jaI t₂ ht2a ht2b;have c4:=jaH _ (jaY' _ (js t₂)).1 d₂ hd2 ((jaY' _ (js t₂)).2.2.trans hct2);exact rtr c1 (rtr c2 (rtr c3 c4))
            · simp only [C,mem_singleton] at hc1 hc2;exact jaH d₁ hd1 d₂ hd2 (hc1.trans hc2.symm)
          · have jaP:∀ a b:Fin 5,a.val < b.val→ ∃ d∈M'.D,col' d∈C a∧col' (M'.rev d)∈C b:= by
             rintro ⟨a,ha⟩ ⟨b,hb⟩ hab
             interval_cases a <;> interval_cases b
             · exact ⟨d₀,(jaY' d₀ hd₀).1,by rw [(jaY' d₀ hd₀).2.2];simp [C],
                by rw [(jaY' d₀ hd₀).2.1,(jaY' _ (M.rev_mem d₀ hd₀)).2.2,show col (M.rev d₀)=col (M.face^[1] d₀) from jw 0];simp [C]⟩
             · obtain ⟨d,hd,h1,h2⟩:=he02;exact ⟨d,(jaY' d hd).1,by rw [(jaY' d hd).2.2,h1,jaz];simp [C],
                by rw [(jaY' d hd).2.1,(jaY' _ (M.rev_mem d hd)).2.2,h2,jaB];simp [C]⟩
             · refine ⟨M.rev (M.face^[L - 1] d₀),(jaY' _ (M.rev_mem _ (js (L - 1)))).1,?_,?_⟩
               · rw [(jaY' _ (M.rev_mem _ (js (L - 1)))).2.2,jw (L - 1),show L - 1+1=L by omega,hL_eq];simp [C]
               · rw [(jaY' _ (M.rev_mem _ (js (L - 1)))).2.1,M.rev_inv _ (js (L - 1)),(jaY' _ (js (L - 1))).2.2];exact mi2 ⟨L - 1,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩
             · obtain ⟨dz,hdz,h1,h2⟩:=hzu0;exact ⟨M'.rev dz,M'.rev_mem dz hdz,by rw [h2,jaz];simp [C],by rw [M'.rev_inv dz hdz,h1];simp [C]⟩
             · exact ⟨M.face^[1] d₀,(jaY' _ (js 1)).1,by rw [(jaY' _ (js 1)).2.2];simp [C],
                by rw [(jaY' _ (js 1)).2.1,(jaY' _ (M.rev_mem _ (js 1))).2.2,jw 1];simp [C]⟩
             · obtain ⟨d,hd,h1,h2⟩:=he13
               refine ⟨d,(jaY' d hd).1,by rw [(jaY' d hd).2.2,h1,jaA];simp [C],?_⟩
               rw [(jaY' d hd).2.1,(jaY' _ (M.rev_mem d hd)).2.2,h2,jaC];exact mi2 ⟨3,mem_Ico.mpr ⟨le_refl 3,by omega⟩,rfl⟩
             · obtain ⟨dz,hdz,h1,h2⟩:=hzuL u1 List.mem_cons_self;exact ⟨M'.rev dz,M'.rev_mem dz hdz,by rw [h2,jaA];simp [C],by rw [M'.rev_inv dz hdz,h1];simp [C]⟩
             · refine ⟨M.face^[2] d₀,(jaY' _ (js 2)).1,by rw [(jaY' _ (js 2)).2.2];simp [C],?_⟩
               rw [(jaY' _ (js 2)).2.1,(jaY' _ (M.rev_mem _ (js 2))).2.2,jw 2];exact mi2 ⟨3,mem_Ico.mpr ⟨le_refl 3,by omega⟩,rfl⟩
             · obtain ⟨dz,hdz,h1,h2⟩:=hzuL u2 (List.mem_cons_of_mem _ List.mem_cons_self);exact ⟨M'.rev dz,M'.rev_mem dz hdz,by rw [h2,jaB];simp [C],by rw [M'.rev_inv dz hdz,h1];simp [C]⟩
             · obtain ⟨dz,hdz,h1,h2⟩:=hzuL u3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
               refine ⟨M'.rev dz,M'.rev_mem dz hdz,?_,by rw [M'.rev_inv dz hdz,h1];simp [C]⟩
               rw [h2,jaC];exact mi2 ⟨3,mem_Ico.mpr ⟨le_refl 3,by omega⟩,rfl⟩
            intro ⟨i,hi⟩ ⟨j,hj⟩ hij;have jaF:i≠j:= fun h=>hij (Fin.ext h)
            rcases lt_or_gt_of_ne jaF with hlt | hgt
            · exact jaP ⟨i,hi⟩ ⟨j,hj⟩ hlt
            · obtain ⟨d,hd,h1,h2⟩:=jaP ⟨j,hj⟩ ⟨i,hi⟩ hgt;exact ⟨M'.rev d,M'.rev_mem d hd,h2,by rwa [M'.rev_inv d hd]⟩
        · exact jd u1 u3 jaw jay jaE (fun h=> by rw [jaA,jaC] at h;exact ab (jau 1 (by omega) 3 (by omega) h) (by omega)) he13
      · exact jd u0 u2 jav jax jaD (fun h=> by rw [jaz,jaB] at h;exact ab (jau 0 (by omega) 2 (by omega) h) (by omega)) he02
  · push Not at hbig
    refine ⟨M,col,hg,hsimp,hVc,horb,hed,fun d hd=>?_⟩
    obtain ⟨L,hL_pos,hL_eq,hL_min⟩:=qI M.D M.face M.qbv hd;have jr:=qb M.D M.face M.qbv hd L hL_pos hL_eq hL_min
    have jaQ:L≤ 3:= by have:=hbig d hd;omega
    have jaR:M.face d≠d:= fun h=>hsimp.1 d hd ((qaj M.D M.rot M.qbz).2.1 _ (M.rev_mem d hd) d hd ⟨1,h⟩);have jaS:M.face (M.face d)≠d:= by
     intro h;let d':=M.face d;have hd':d'∈M.D:=M.qbv.1 d hd;have jaT:=qaj M.D M.rot M.qbz;have h1o:qaD M.rot d (M.rev d'):=jaT.2.1 _ (M.rev_mem d' hd') d hd ⟨1,h⟩;have h2o:qaD M.rot (M.rev d) (M.rev (M.rev d')):= by rw [M.rev_inv d' hd'];exact ⟨1,rfl⟩
     have heq_dd':d=M.rev d':=hsimp.2 d hd (M.rev d') (M.rev_mem d' hd') h1o h2o;have jaV:M.rot (M.rev d)=M.rev d:= by change d'=M.rev d;rw [heq_dd',M.rev_inv d' hd']
     have jaW:M.rot d=d:= by
      have:M.face (M.face d)=M.rot d:= by change M.rot (M.rev d')=M.rot d;rw [← heq_dd']
      exact this.symm.trans h
     have jaX:∀ x,M.qbG d x→ x=d∨x=M.rev d:= fun x hx=> by
      induction hx with
      | refl=>exact Or.inl rfl
      | tail _ hs ihx =>
       rcases ihx with rfl | rfl
       · rcases hs with rfl | rfl <;> [exact Or.inl jaW;exact Or.inr rfl]
       · rcases hs with rfl | rfl <;> [exact Or.inr jaV;exact Or.inl (M.rev_inv d hd)]
     have jaY:M.D⊆({d,M.rev d}:Finset (β ⊕ ℕ)):= fun x hx=> by
      simp only [mem_insert,mem_singleton];exact jaX x (hg.1.2 d hd x hx)
     have:=card_le_card jaY;have:({d,M.rev d}:Finset (β ⊕ ℕ)).card≤ 2:=Finset.card_le_two
     have:=M.card_even;omega
    have hL3:L=3:= by
     by_contra hne3
     have h12:L=1∨L=2:= by omega
     rcases h12 with rfl | rfl
     · exact jaR hL_eq
     · exact jaS hL_eq
    rw [hL3] at hL_eq jr;exact ⟨hL_eq,jr⟩
end MinorAndTriangulation
section DiskAndSphereCut
lemma qar (w a b:ℕ) (ha:a < w) (hb:b < w) :
 (a+b)%w=if a+b < w then a+b else a+b - w:= by
 split_ifs with h
 · exact nme h
 · rw [Nat.mod_eq_sub_mod (by omega:w≤ a+b)]
   exact nme (by omega)
lemma qas (w a b:ℕ) (ha:a < w) (hb:b < w) :
 (b+w - a)%w=if a≤ b then b - a else b+w - a:= by
 split_ifs with h
 · have h1:b+w - a=(b - a)+w:= by omega
   rw [h1,Nat.add_mod_right,nme (by omega)]
 · exact nme (by omega)
lemma qO (w a b:ℕ):(a%w+b)%w=(a+b)%w:= by
 rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
lemma qac (w a b:ℕ) (ha:a < w) (hb:b < w) :
 (a+(b+w - a)%w)%w=b:= by
 rw [qas w a b ha hb]
 split_ifs with h
 · have:a+(b - a)=b:= by omega
   rw [this,nme hb]
 · have:a+(b+w - a)=b+w:= by omega
   rw [this,Nat.add_mod_right,nme hb]
lemma qM (w a b:ℕ) (ha:a < w) (hb:b < w) (hne:a≠b) :
 (b+w - a)%w+(a+w - b)%w=w:= by
 rw [qas w a b ha hb,qas w b a hb ha]
 split_ifs <;> omega
lemma qs (w a t₁ t₂:ℕ) (ht1:t₁ < w) (ht2:t₂ < w)
 (h:(a+t₁)%w=(a+t₂)%w):t₁=t₂:= by
 have ha':a%w < w:=Nat.mod_lt a (by omega)
 have h1:(a%w+t₁)%w=(a%w+t₂)%w:= by rw [qO,qO];exact h
 rw [qar w (a%w) t₁ ha' ht1,qar w (a%w) t₂ ha' ht2] at h1
 split_ifs at h1 <;> omega
variable {α:Type*} [DecidableEq α]
def qaI (M:CMap α) (A:Finset (Finset α)):Finset α :=
 (A.biUnion id).filter (fun d=>M.rev d∉A.biUnion id)
open Classical in
def qaO {c:ℕ} (M:CMap α) (col:α→ Fin c) (A:Finset (Finset α)):Prop :=
 A⊆M.qbL∧A.Nonempty∧(M.qbL \ A).Nonempty ∧
 ∃ (w:ℕ) (γ:Fin w→ α),
  3≤ w ∧
  qaI M A=univ.image γ ∧
  Injective (fun i=>col (γ i)) ∧
  ∀ i:Fin w,col (M.rev (γ i))=col (γ ⟨(i.val+1)%w,nml (Nat.zero_lt_of_lt i.isLt)⟩)
open Classical in
lemma qT (M:CMap α) {A:Finset (Finset α)} (hA:A⊆M.qbL) (d:α) :
 d∈A.biUnion id↔d∈M.D∧qau M.D M.face d∈A:= by
 simp only [mem_biUnion,id_eq];constructor
 · rintro ⟨F,hFA,hdF⟩;obtain ⟨x,hx,rfl⟩:=mi1 (hA hFA);obtain ⟨hdD,hxd⟩:=mf1 hdF;have heq:=(qE M.D M.face M.qbv hx hdD).mpr hxd;exact ⟨hdD,heq ▸ hFA⟩
 · rintro ⟨hdD,hFA⟩;exact ⟨qau M.D M.face d,hFA,mf2 ⟨hdD,(qaj M.D M.face M.qbv).1 d hdD⟩⟩
open Classical in
lemma qaf (M:CMap α) {A:Finset (Finset α)} (hA:A⊆M.qbL) {d:α} (hd:d∈qaI M A) :
 d∈M.D:=((qT M hA d).mp (mf1 hd).1).1
open Classical in
lemma qh (M:CMap α) {A:Finset (Finset α)} (hA:A⊆M.qbL) :
 M.qbC A=qaI M A∪(qaI M A).image M.rev:= by
 ext d;simp only [CMap.qbC,qaI,mem_union,mem_filter,mem_image];constructor
 · rintro ⟨hdD,hne⟩
   by_cases h1:qau M.D M.face d∈A
   · have h2:qau M.D M.face (M.rev d)∉A:= fun h=>hne (propext ⟨fun _=>h,fun _=>h1⟩);exact Or.inl ⟨(qT M hA d).mpr ⟨hdD,h1⟩,fun hm=>h2 ((qT M hA _).mp hm).2⟩
   · have h2:qau M.D M.face (M.rev d)∈A:= by
      by_contra hn;exact hne (propext ⟨fun h=>ab h h1,fun h=>ab h hn⟩)
     refine Or.inr ⟨M.rev d,⟨(qT M hA _).mpr ⟨M.rev_mem d hdD,h2⟩,?_⟩,M.rev_inv d hdD⟩
     rw [M.rev_inv d hdD];exact fun hm=>h1 ((qT M hA d).mp hm).2
 · rintro (⟨hdA,hrdA⟩ | ⟨x,⟨hxA,hrxA⟩,rfl⟩)
   · obtain ⟨hdD,hFA⟩:=(qT M hA d).mp hdA
     refine ⟨hdD,fun h=>hrdA ((qT M hA _).mpr ⟨M.rev_mem d hdD,h ▸ hFA⟩)⟩
   · obtain ⟨hxD,hFA⟩:=(qT M hA x).mp hxA
     refine ⟨M.rev_mem x hxD,fun h=>hrxA ((qT M hA _).mpr ⟨M.rev_mem x hxD,?_⟩)⟩
     rw [M.rev_inv x hxD] at h;exact h.symm ▸ hFA
open Classical in
lemma qag (M:CMap α) {A:Finset (Finset α)} (hA:A⊆M.qbL) :
 qaI M (M.qbL \ A)=(qaI M A).image M.rev:= by
 ext d;simp only [qaI,mem_filter,mem_image];have hAc:M.qbL \ A⊆M.qbL:=sdiff_subset;constructor
 · rintro ⟨h1,h2⟩;obtain ⟨hdD,hFc⟩:=(qT M hAc d).mp h1;obtain ⟨_,hFnA⟩:=ms1 hFc;have ja:qau M.D M.face (M.rev d)∈A:= by
    by_contra hnot
    exact h2 ((qT M hAc _).mpr ⟨M.rev_mem d hdD,
     ms2 ⟨mi2 ⟨M.rev d,M.rev_mem d hdD,rfl⟩,hnot⟩⟩)
   refine ⟨M.rev d,⟨(qT M hA _).mpr ⟨M.rev_mem d hdD,ja⟩,?_⟩,M.rev_inv d hdD⟩
   rw [M.rev_inv d hdD];exact fun hm=>hFnA ((qT M hA d).mp hm).2
 · rintro ⟨x,⟨hx1,hx2⟩,rfl⟩;obtain ⟨hxD,hxA⟩:=(qT M hA x).mp hx1;have jb:qau M.D M.face (M.rev x)∉A:= fun h=>hx2 ((qT M hA _).mpr ⟨M.rev_mem x hxD,h⟩)
   refine ⟨(qT M hAc _).mpr ⟨M.rev_mem x hxD,
    ms2 ⟨mi2 ⟨M.rev x,M.rev_mem x hxD,rfl⟩,jb⟩⟩,?_⟩
   rw [M.rev_inv x hxD];intro hm;exact (ms1 ((qT M hAc x).mp hm).2).2 hxA
open Classical in
def qaC (M:CMap α) (A:Finset (Finset α)) (F₁ F₂:Finset α):Prop :=
 F₁∈A∧F₂∈A∧∃ d∈F₁,M.rev d∈F₂
open Classical in
lemma qj {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hconn:M.qbK)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 {A:Finset (Finset α)} (hAsub:A⊆M.qbL) (_hAne:A.Nonempty) (hAcne:(M.qbL \ A).Nonempty)
 {w:ℕ} (hw:1≤ w) (γ:Fin w→ α)
 (hbd:qaI M A=univ.image γ)
 (hinj:Injective (fun i=>col (γ i)))
 (hcyc:∀ i:Fin w,col (M.rev (γ i))=col (γ ⟨(i.val+1)%w,nml (by omega)⟩)) :
 ∀ F₁∈A,∀ F₂∈A,ReflTransGen (qaC M A) F₁ F₂:= by
 intro F₁ hF1 F₂ hF2;let K:Finset (Finset α):=A.filter (fun F=>ReflTransGen (qaC M A) F₁ F);have ja:K⊆A:=filter_subset _ _;have jb:K⊆M.qbL:=ja.trans hAsub;have jc:F₁∈K:=mf2 ⟨hF1,ReflTransGen.refl⟩;have jd:∀ d∈M.D,qau M.D M.face d∈K→ qau M.D M.face (M.rev d)∈A →
  qau M.D M.face (M.rev d)∈K:= by
  intro d hd h1 h2;have je:qaC M A (qau M.D M.face d) (qau M.D M.face (M.rev d)) :=
   ⟨ja h1,h2,d,mf2 ⟨hd,(qaj M.D M.face M.qbv).1 d hd⟩,
    mf2 ⟨M.rev_mem d hd,(qaj M.D M.face M.qbv).1 _ (M.rev_mem d hd)⟩⟩
  exact mf2 ⟨h2,rtl (mf1 h1).2 je⟩
 have jf:qaI M K⊆qaI M A:= by
  intro d hd;obtain ⟨hdK,jF⟩:=mf1 hd;obtain ⟨hdD,hFK⟩:=(qT M jb d).mp hdK
  refine mf2 ⟨(qT M hAsub d).mpr ⟨hdD,ja hFK⟩,fun hm=>?_⟩
  exact jF ((qT M jb _).mpr ⟨M.rev_mem d hdD,jd d hdD hFK ((qT M hAsub _).mp hm).2⟩)
 have jg:(qaI M K).Nonempty:= by
  obtain ⟨d1,hd1,hF1eq⟩:=mi1 (hAsub hF1);obtain ⟨Fout,hFout⟩:=hAcne;obtain ⟨d2,hd2,hF2eq⟩:=mi1 (ms1 hFout).1;have jh:=(M.qbs.mpr hconn).2 d1 hd1 d2 hd2;have ji:qau M.D M.face d1∈K:=hF1eq ▸ jc;have jj:qau M.D M.face d2∉K:= fun h=>(ms1 hFout).2 (hF2eq ▸ ja h);have hex:∃ d∈M.D,qau M.D M.face d∈K∧qau M.D M.face (M.rev d)∉K:= by
   clear hF1eq hF2eq hFout Fout hd2
   induction jh with
   | refl=>exact ab ji jj
   | @tail x y hdx hs ih =>
    have hxD:x∈M.D:=M.dual.qbt hd1 hdx
    by_cases hxK:qau M.D M.face x∈K
    · rcases hs with rfl | rfl
      · have jk:qau M.D M.face (M.face x)=qau M.D M.face x :=
         ((qE M.D M.face M.qbv hxD (M.qbv.1 x hxD)).mpr ⟨1,rfl⟩).symm
        change qau M.D M.face (M.face x)∉K at jj;rw [jk] at jj;exact ab hxK jj
      · exact ⟨x,hxD,hxK,jj⟩
    · exact ih hxK
  obtain ⟨d,hd,h1,h2⟩:=hex;exact ⟨d,mf2 ⟨(qT M jb d).mpr ⟨hd,h1⟩,fun hm=>h2 ((qT M jb _).mp hm).2⟩⟩
 have jl:∀ i:Fin w,γ i∈qaI M K→ γ ⟨(i.val+1)%w,nml (by omega)⟩∈qaI M K:= by
  intro i hi;have jm:γ i∈M.D:=qaf M jb hi;have jn:M.rev (γ i)∈M.D:=M.rev_mem _ jm;have jo:M.rot (M.rev (γ i))∈K.biUnion id:= by
   have h1:γ i∈K.biUnion id:=(mf1 hi).1;obtain ⟨_,hFK⟩:=(qT M jb (γ i)).mp h1;have jk:qau M.D M.face (M.face (γ i))=qau M.D M.face (γ i) :=
    ((qE M.D M.face M.qbv jm (M.qbv.1 _ jm)).mpr ⟨1,rfl⟩).symm
   exact (qT M jb _).mpr ⟨M.qbv.1 _ jm,jk ▸ hFK⟩
  have jp:M.rev (γ i)∉K.biUnion id:=(mf1 hi).2;obtain ⟨k,hk_pos,hk_eq,_⟩:=qI M.D M.rot M.qbz jn;have jq:∃ t:ℕ,1≤ t∧t < k∧M.rot^[t] (M.rev (γ i))∈K.biUnion id∧M.rot^[t+1] (M.rev (γ i))∉K.biUnion id:= by
   by_contra hno;push Not at hno
   have jr:∀ t:ℕ,1≤ t→ t≤ k→ M.rot^[t] (M.rev (γ i))∈K.biUnion id:= by
    intro t ht1 ht2;induction t with
    | zero=>omega
    | succ s ihs =>
     by_cases hs0:s=0
     · subst hs0;rw [iterate_one];exact jo
     · exact hno s (by omega) (by omega) (ihs (by omega) (by omega))
   have js:=jr k hk_pos (le_refl k);rw [hk_eq] at js;exact jp js
  obtain ⟨t,_,_,ht_in,ht1_out⟩:=jq;let x:=M.rot^[t] (M.rev (γ i));have hxD:x∈M.D:=qad M.D M.rot M.qbz t jn;have jt:M.rev x∉K.biUnion id:= by
   intro hm;have hFK:=((qT M jb _).mp hm).2;have jk:qau M.D M.face (M.rot x)=qau M.D M.face (M.rev x) :=
    ((qE M.D M.face M.qbv (M.rev_mem x hxD) (M.rot_mem x hxD)).mpr
     ⟨1,by rw [iterate_one];dsimp only [CMap.face];rw [M.rev_inv x hxD]⟩).symm
   have hmx:M.rot x∈K.biUnion id:=(qT M jb _).mpr ⟨M.rot_mem x hxD,jk ▸ hFK⟩;rw [its'] at ht1_out;exact ht1_out hmx
  have ju:x∈qaI M K:=mf2 ⟨ht_in,jt⟩;have jv:x∈qaI M A:=jf ju;rw [hbd] at jv;obtain ⟨j,_,hjx⟩:=mi1 jv;have hcx:col x=col (M.rev (γ i)):=((horb (M.rev (γ i)) jn x hxD).mp ⟨t,rfl⟩).symm;have jw:j=⟨(i.val+1)%w,nml (by omega)⟩ :=
   hinj (show col (γ j)=col (γ ⟨(i.val+1)%w,nml (by omega)⟩) by rw [hjx,hcx,hcyc i])
  rw [← jw,hjx];exact ju
 obtain ⟨d_start,hd_start⟩:=jg;have jx:d_start∈qaI M A:=jf hd_start;rw [hbd] at jx;obtain ⟨i₀,_,hi₀⟩:=mi1 jx;have jy:∀ i:Fin w,γ i∈qaI M K:= by
  have jz:∀ n:ℕ,γ ⟨(i₀.val+n)%w,nml (by omega)⟩∈qaI M K:= by
   intro n;induction n with
   | zero =>
    have jA:(⟨(i₀.val+0)%w,nml (by omega)⟩:Fin w)=i₀:= by ext;simp [nme i₀.isLt]
    rw [jA,hi₀];exact hd_start
   | succ s ihs =>
    have jA:(⟨((i₀.val+s)%w+1)%w,nml (by omega)⟩:Fin w) =
     ⟨(i₀.val+(s+1))%w,nml (by omega)⟩:=Fin.ext (by dsimp only;rw [qO,Nat.add_assoc])
    have jB:=jl ⟨(i₀.val+s)%w,nml (by omega)⟩ ihs
    rwa [jA] at jB
  intro i;let n:=(i.val+w - i₀.val)%w;have jA:(⟨(i₀.val+n)%w,nml (by omega)⟩:Fin w)=i :=
   Fin.ext (qac w i₀.val i.val i₀.isLt i.isLt)
  have hr:=jz n;rwa [jA] at hr
 have jC:qaI M K=qaI M A:=Finset.Subset.antisymm jf (by
  rw [hbd];intro d hd;obtain ⟨i,_,rfl⟩:=mi1 hd;exact jy i)
 have jD:A=K:= by
  by_contra hne_AK
  have jE:(A \ K).Nonempty:= by
   by_contra hem;rw [not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at hem
   exact hne_AK (Finset.Subset.antisymm hem ja)
  obtain ⟨F_rem,hFrem⟩:=jE;obtain ⟨hFremA,hFremnK⟩:=ms1 hFrem;obtain ⟨dr,hdr,hFreq⟩:=mi1 (hAsub hFremA);obtain ⟨d1,hd1,hF1eq⟩:=mi1 (hAsub hF1);have jh:=(M.qbs.mpr hconn).2 dr hdr d1 hd1;have ji:qau M.D M.face dr∈A \ K:=hFreq ▸ hFrem;have jj:qau M.D M.face d1∉A \ K:= fun h=>(ms1 h).2 (hF1eq ▸ jc);have hex:∃ d∈M.D,qau M.D M.face d∈A \ K∧qau M.D M.face (M.rev d)∉A \ K:= by
   clear hFreq hF1eq hFrem hd1
   induction jh with
   | refl=>exact ab ji jj
   | @tail x y hdx hs ih =>
    have hxD:x∈M.D:=M.dual.qbt hdr hdx
    by_cases hxR:qau M.D M.face x∈A \ K
    · rcases hs with rfl | rfl
      · have jk:qau M.D M.face (M.face x)=qau M.D M.face x :=
         ((qE M.D M.face M.qbv hxD (M.qbv.1 x hxD)).mpr ⟨1,rfl⟩).symm
        change qau M.D M.face (M.face x)∉A \ K at jj;rw [jk] at jj;exact ab hxR jj
      · exact ⟨x,hxD,hxR,jj⟩
    · exact ih hxR
  obtain ⟨d,hd,h1,h2⟩:=hex;obtain ⟨hdA,hdnK⟩:=ms1 h1
  by_cases hrdA:qau M.D M.face (M.rev d)∈A
  · have jF:qau M.D M.face (M.rev d)∈K:= by
     by_contra hn;exact h2 (ms2 ⟨hrdA,hn⟩)
    have hdK:qau M.D M.face d∈K:= by
     have je:=jd (M.rev d) (M.rev_mem d hd) jF (by rwa [M.rev_inv d hd])
     rwa [M.rev_inv d hd] at je
    exact hdnK hdK
  · have jG:d∈qaI M A :=
     mf2 ⟨(qT M hAsub d).mpr ⟨hd,hdA⟩,fun hm=>hrdA ((qT M hAsub _).mp hm).2⟩
    rw [← jC] at jG;exact hdnK ((qT M jb d).mp (mf1 jG).1).2
 rw [jD] at hF2;exact (mf1 hF2).2
open Classical in
lemma qy {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hconn:M.qbK)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 {A:Finset (Finset α)} (hdisk:qaO M col A) :
 (∀ F₁∈A,∀ F₂∈A,ReflTransGen (qaC M A) F₁ F₂) ∧
 (∀ F₁∈M.qbL \ A,∀ F₂∈M.qbL \ A,ReflTransGen (qaC M (M.qbL \ A)) F₁ F₂):= by
 obtain ⟨hAsub,hAne,hAcne,w,γ,hw3,hbd,hinj,hcyc⟩:=hdisk
 refine ⟨qj M col hconn horb hAsub hAne hAcne (by omega) γ hbd hinj hcyc,?_⟩
 let γ':Fin w→ α:= fun i=>M.rev (γ ⟨(w - 1 - i.val)%w,nml (by omega)⟩)
 have ja:M.qbL \ (M.qbL \ A)=A:=Finset.sdiff_sdiff_eq_self hAsub;have hbd':qaI M (M.qbL \ A)=univ.image γ':= by
  rw [qag M hAsub,hbd];ext d;simp only [mem_image,mem_univ,true_and,γ'];constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    refine ⟨⟨w - 1 - j.val,by omega⟩,?_⟩
    exact cA (fun k=>M.rev (γ k)) (Fin.ext (by
     dsimp only;have:=j.isLt;rw [nme (by omega)];omega))
  · rintro ⟨i,rfl⟩;exact ⟨_,⟨⟨(w - 1 - i.val)%w,nml (by omega)⟩,rfl⟩,rfl⟩
 have hcol_g':∀ i:Fin w,col (γ' i)=col (γ ⟨(w - i.val)%w,nml (by omega)⟩):= by
  intro i;dsimp only [γ'];rw [hcyc];exact cA (fun k=>col (γ k)) (Fin.ext (by
   dsimp only;have:=i.isLt;rw [nme (by omega:w - 1 - i.val < w)]
   have:w - 1 - i.val+1=w - i.val:= by omega
   rw [this]))
 have hinj':Injective (fun i=>col (γ' i)):= by
  intro i j hij;dsimp only at hij;rw [hcol_g' i,hcol_g' j] at hij;have heq:=hinj hij;have hv:=cA Fin.val heq;dsimp only at hv;have hi:=i.isLt;have hj:=j.isLt
  by_cases hi0:i.val=0 <;> by_cases hj0:j.val=0
  · exact Fin.ext (by omega)
  · rw [hi0,Nat.sub_zero,Nat.mod_self,nme (by omega)] at hv;omega
  · rw [hj0,Nat.sub_zero,Nat.mod_self,nme (by omega)] at hv;omega
  · rw [nme (by omega),nme (by omega)] at hv;exact Fin.ext (by omega)
 have hcyc':∀ i:Fin w,col (M.rev (γ' i))=col (γ' ⟨(i.val+1)%w,nml (by omega)⟩):= by
  intro i;have jf:γ ⟨(w - 1 - i.val)%w,nml (by omega)⟩∈M.D :=
   qaf M hAsub (by rw [hbd];exact mi2 ⟨_,mv _,rfl⟩)
  rw [hcol_g'];dsimp only [γ'];rw [M.rev_inv _ jf];exact cA (fun k=>col (γ k)) (Fin.ext (by
   dsimp only;have hi:=i.isLt;rw [nme (by omega:w - 1 - i.val < w)]
   by_cases hil:i.val+1 < w
   · rw [nme hil,nme (by omega)];omega
   · have jg:i.val+1=w:= by omega
     rw [jg,Nat.mod_self,Nat.sub_zero,Nat.mod_self];omega))
 exact qj M col hconn horb sdiff_subset hAcne (ja.symm ▸ hAne) (by omega) γ' hbd' hinj' hcyc'
open Classical in
lemma qp {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 {B:Finset (Finset α)} (hBsub:B⊆M.qbL) {x:Fin c}
 (h1:∃ d₁∈B.biUnion id,col d₁=x)
 (h2:∃ d₂∈(M.qbL \ B).biUnion id,col d₂=x) :
 ∃ d∈qaI M B,col d=x:= by
 obtain ⟨d₁,hd1B,hcd1⟩:=h1;obtain ⟨d₂,hd2B,hcd2⟩:=h2;obtain ⟨hd1D,hF1B⟩:=(qT M hBsub d₁).mp hd1B;obtain ⟨hd2D,hF2c⟩:=(qT M sdiff_subset d₂).mp hd2B;have ja:qau M.D M.face d₂∉B:=(ms1 hF2c).2;obtain ⟨n,hn⟩:=(horb d₁ hd1D d₂ hd2D).mpr (hcd1.trans hcd2.symm);have hex:∃ t < n,qau M.D M.face (M.rot^[t] d₁)∈B ∧
  qau M.D M.face (M.rot^[t+1] d₁)∉B:= by
  by_contra hno;push Not at hno
  have jb:∀ t≤ n,qau M.D M.face (M.rot^[t] d₁)∈B:= fun t=> by
   induction t with
   | zero=>intro _;exact hF1B
   | succ s ihs=>intro hs;exact hno s (by omega) (ihs (by omega))
  have hnn:=jb n (le_refl n);rw [hn] at hnn;exact ja hnn
 obtain ⟨t,_,ht_in,ht1_out⟩:=hex;let d:=M.rot^[t] d₁;have hdD:d∈M.D:=qad M.D M.rot M.qbz t hd1D;have jc:qau M.D M.face (M.rot d)=qau M.D M.face (M.rev d) :=
  ((qE M.D M.face M.qbv (M.rev_mem d hdD) (M.rot_mem d hdD)).mpr
   ⟨1,by rw [iterate_one];dsimp only [CMap.face];rw [M.rev_inv d hdD]⟩).symm
 have jd:qau M.D M.face (M.rev d)∉B:= by
  rw [← jc];rw [its'] at ht1_out;exact ht1_out
 refine ⟨d,mf2 ⟨(qT M hBsub d).mpr ⟨hdD,ht_in⟩,
  fun hm=>jd ((qT M hBsub _).mp hm).2⟩,?_⟩
 exact ((horb d₁ hd1D d hdD).mp ⟨t,rfl⟩).symm.trans hcd1
open Classical in
lemma qA (M:CMap α) {B:Finset (Finset α)} (hBsub:B⊆M.qbL)
 {x y:α} (hxD:x∈M.D) (hyD:y∈M.D) (hne:x≠y)
 (hpair:M.qbC B∩qau M.D M.rot x={x,y})
 (hx_bd:x∈qaI M B) :
 M.rev y∈qaI M B:= by
 have ja:y∈M.qbC B∩qau M.D M.rot x:= by rw [hpair];simp
 have jb:qaD M.rot x y:=(mf1 (mem_inter.mp ja).2).2;have jc:y∈M.qbC B:=(mem_inter.mp ja).1;obtain ⟨m,hm_pos,hm_eq,hm_min,hno_hit_x⟩:=qK M.D M.rot M.qbz hxD jb hne;have jd:∀ z∈M.D,(qau M.D M.face z∈B↔qau M.D M.face (M.rot z)∈B)↔z∉M.qbC B:= by
  intro z hz;have je:qau M.D M.face (M.rot z)=qau M.D M.face (M.rev z) :=
   ((qE M.D M.face M.qbv (M.rev_mem z hz) (M.rot_mem z hz)).mpr
    ⟨1,by rw [iterate_one];dsimp only [CMap.face];rw [M.rev_inv z hz]⟩).symm
  simp only [CMap.qbC,mem_filter,hz,true_and,not_not,je];exact ⟨fun h=>propext h,fun h=> by rw [h]⟩
 have jf:qau M.D M.face (M.rot x)∉B:= by
  have hrx:M.rev x∉B.biUnion id:=(mf1 hx_bd).2;have je:qau M.D M.face (M.rot x)=qau M.D M.face (M.rev x) :=
   ((qE M.D M.face M.qbv (M.rev_mem x hxD) (M.rot_mem x hxD)).mpr
    ⟨1,by rw [iterate_one];dsimp only [CMap.face];rw [M.rev_inv x hxD]⟩).symm
  rw [je];intro h;exact hrx ((qT M hBsub _).mpr ⟨M.rev_mem x hxD,h⟩)
 have jg:∀ t:ℕ,1≤ t→ t≤ m→ qau M.D M.face (M.rot^[t] x)∉B:= by
  intro t ht1 htm
  induction t with
  | zero=>omega
  | succ s ihs =>
   by_cases hs0:s=0
   · subst hs0;rw [iterate_one];exact jf
   · have jh:=ihs (by omega) (by omega)
     have hsD:M.rot^[s] x∈M.D:=qad M.D M.rot M.qbz s hxD;have ji:M.rot^[s] x≠x:=hno_hit_x s (by omega) (by omega)
     have jj:M.rot^[s] x≠y:=hm_min s (by omega) (by omega)
     have jk:M.rot^[s] x∉M.qbC B:= by
      intro hfb;have jl:M.rot^[s] x∈M.qbC B∩qau M.D M.rot x :=
       mem_inter.mpr ⟨hfb,mf2 ⟨hsD,⟨s,rfl⟩⟩⟩
      rw [hpair] at jl;simp only [mem_insert,mem_singleton] at jl
      rcases jl with h | h <;> [exact ji h;exact jj h]
     rw [its'];exact fun h=>jh (((jd _ hsD).mpr jk).mpr h)
 have jm:qau M.D M.face y∉B:= by rw [← hm_eq];exact jg m hm_pos (le_refl m)
 have jn:qau M.D M.face (M.rev y)∈B:= by
  have jo:=(mf1 jc).2
  by_contra hnot
  exact jo (propext ⟨fun h=>ab h jm,fun h=>ab h hnot⟩)
 refine mf2 ⟨(qT M hBsub _).mpr ⟨M.rev_mem y hyD,jn⟩,?_⟩
 rw [M.rev_inv y hyD];intro hm;exact jm ((qT M hBsub y).mp hm).2
open Classical in
lemma qW {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hg:M.qbJ)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 {A:Finset (Finset α)} (hAsub:A⊆M.qbL) (hAcne:(M.qbL \ A).Nonempty)
 {w:ℕ} (hw3:3≤ w) (γ:Fin w→ α)
 (hbd:qaI M A=univ.image γ)
 (hinj:Injective (fun i=>col (γ i)))
 (hcyc:∀ i:Fin w,col (M.rev (γ i))=col (γ ⟨(i.val+1)%w,nml (by omega)⟩))
 (a b:Fin w) (hab:a≠b)
 (P:List α) (hPne:0 < P.length)
 (hP_int:∀ p∈P,p∈A.biUnion id∧M.rev p∈A.biUnion id)
 (hP_start:col (P[0]'hPne)=col (γ a))
 (hP_end:col (M.rev (P[P.length - 1]'(by omega)))=col (γ b))
 (hP_chain:∀ t:ℕ,(ht:t+1 < P.length)→ col (M.rev (P[t]'(by omega)))=col (P[t+1]'ht))
 (hP_vinj:Injective (fun t:Fin (P.length+1) =>
  if h:t.val < P.length then col (P[t.val]'h) else col (M.rev (P[P.length - 1]'(by omega)))))
 (hP_disj:∀ t:ℕ,1≤ t→ (ht:t < P.length)→ col (P[t]'ht)∉univ.image (fun i=>col (γ i)))
 (hwL3:3≤ (b.val+w - a.val)%w+P.length)
 (hwR3:3≤ (a.val+w - b.val)%w+P.length) :
 ∃ A_L A_R:Finset (Finset α),
  A_L⊆A∧A_R⊆A∧Disjoint A_L A_R∧A_L∪A_R=A ∧
  A_L.Nonempty∧A_R.Nonempty ∧
  (let wL:=(b.val+w - a.val)%w+P.length
   ∃ γL:Fin wL→ α,
    qaI M A_L=univ.image γL ∧
    Injective (fun i=>col (γL i)) ∧
    (∀ i:Fin wL,col (M.rev (γL i))=col (γL ⟨(i.val+1)%wL,nml (by omega)⟩)) ∧
    (∀ i:Fin wL,col (γL i) ∈
     ((Finset.range ((b.val+w - a.val)%w)).image (fun t=>col (γ ⟨(a.val+t)%w,nml (by omega)⟩))) ∪
     ((Finset.range (P.length+1)).image (fun t =>
      if h:t < P.length then col (P[t]'h) else col (M.rev (P[P.length - 1]'(by omega))))))) ∧
  (let wR:=(a.val+w - b.val)%w+P.length
   ∃ γR:Fin wR→ α,
    qaI M A_R=univ.image γR ∧
    Injective (fun i=>col (γR i)) ∧
    (∀ i:Fin wR,col (M.rev (γR i))=col (γR ⟨(i.val+1)%wR,nml (by omega)⟩)) ∧
    (∀ i:Fin wR,col (γR i) ∈
     ((Finset.range ((a.val+w - b.val)%w)).image (fun t=>col (γ ⟨(b.val+t)%w,nml (by omega)⟩))) ∪
     ((Finset.range (P.length+1)).image (fun t =>
      if h:t < P.length then col (P[t]'h) else col (M.rev (P[P.length - 1]'(by omega))))))):= by
 let r:=P.length;let dL:=(b.val+w - a.val)%w;let dR:=(a.val+w - b.val)%w;have ja:1≤ dL:= by
  dsimp only [dL];rw [qas w a.val b.val a.isLt b.isLt];have hne:a.val≠b.val:= fun h=>hab (Fin.ext h);split_ifs <;> omega
 have jb:dL < w:=nml (by omega)
 have jc:1≤ dR:= by
  dsimp only [dR];rw [qas w b.val a.val b.isLt a.isLt];have hne:a.val≠b.val:= fun h=>hab (Fin.ext h);split_ifs <;> omega
 have jd:dR < w:=nml (by omega)
 have je:dL+dR=w :=
  qM w a.val b.val a.isLt b.isLt (fun h=>hab (Fin.ext h))
 let vP:Fin (r+1)→ Fin c:= fun t =>
  if h:t.val < r then col (P[t.val]'h) else col (M.rev (P[r - 1]'(by omega)))
 have jf:∀ (t:ℕ) (ht:t < r),vP ⟨t,by omega⟩=col (P[t]'ht):= fun t ht=> by
  dsimp only [vP];simp only [ht,↓reduceDIte]
 have jg:∀ (t:ℕ) (ht:t < r),col (M.rev (P[t]'ht))=vP ⟨t+1,by omega⟩:= by
  intro t ht
  by_cases hlast:t+1 < r
  · rw [jf (t+1) hlast];exact hP_chain t hlast
  · have jh:t=r - 1:= by omega
    subst jh;dsimp only [vP];have ji:¬ (r - 1+1 < r):= by omega
    simp only [ji,↓reduceDIte]
 have jj:vP ⟨0,by omega⟩=col (γ a):=(jf 0 hPne).trans hP_start
 have jk:vP ⟨r,by omega⟩=col (γ b):= by
  have:=(jg (r - 1) (by omega)).symm.trans hP_end
  have jl:(⟨r - 1+1,by omega⟩:Fin (r+1))=⟨r,by omega⟩:=Fin.ext (by dsimp only;omega)
  rwa [jl] at this
 have jm:∀ p∈P,p∈M.D:= fun p hp=>((qT M hAsub p).mp (hP_int p hp).1).1;have hγ_bd:∀ i:Fin w,γ i∈qaI M A:= fun i=> by rw [hbd];exact mi2 ⟨i,mv _,rfl⟩
 have hγ_D:∀ i:Fin w,γ i∈M.D:= fun i=>qaf M hAsub (hγ_bd i);have hγ_inA:∀ i:Fin w,γ i∈A.biUnion id:= fun i=>(mf1 (hγ_bd i)).1;have hγ_rev_nA:∀ i:Fin w,M.rev (γ i)∉A.biUnion id:= fun i=>(mf1 (hγ_bd i)).2;let arcL:Finset α:=(Finset.range dL).image (fun t=>γ ⟨(a.val+t)%w,nml (by omega)⟩)
 let arcR:Finset α:=(Finset.range dR).image (fun t=>γ ⟨(b.val+t)%w,nml (by omega)⟩)
 let pathSet:Finset α:=(Finset.range r).image (fun t=>if h:t < r then P[t]'h else γ a)
 have jn:∀ d,d∈pathSet↔∃ (t:ℕ) (ht:t < r),P[t]'ht=d:= by
  intro d;simp only [pathSet,mem_image,mem_range];constructor
  · rintro ⟨t,ht,hdt⟩;simp only [ht,↓reduceDIte] at hdt;exact ⟨t,ht,hdt⟩
  · rintro ⟨t,ht,rfl⟩;exact ⟨t,ht,by simp only [ht,↓reduceDIte]⟩
 have jo:∀ d∈pathSet,d∈A.biUnion id∧M.rev d∈A.biUnion id:= by
  intro d hd;obtain ⟨t,ht,rfl⟩:=(jn d).mp hd;exact hP_int _ (List.getElem_mem ht)
 have jp:∀ d∈pathSet,d∈M.D:= fun d hd=>((qT M hAsub d).mp (jo d hd).1).1;have jq:arcL⊆qaI M A:= by
  intro d hd;obtain ⟨t,_,rfl⟩:=mi1 hd;exact hγ_bd _
 have jr:arcR⊆qaI M A:= by
  intro d hd;obtain ⟨t,_,rfl⟩:=mi1 hd;exact hγ_bd _
 have js:Disjoint arcL arcR:= by
  rw [disjoint_left];intro d h1 h2;obtain ⟨t1,ht1,rfl⟩:=mi1 h1;obtain ⟨t2,ht2,heq⟩:=mi1 h2;have jt:col (γ ⟨(b.val+t2)%w,nml (by omega)⟩) =
   col (γ ⟨(a.val+t1)%w,nml (by omega)⟩):=cA col heq
  have ju:=cA Fin.val (hinj jt);dsimp only at ju;have ht1':=mem_range.mp ht1;have ht2':=mem_range.mp ht2;have jx:(a.val+(dL+t2))%w=(a.val+t1)%w:= by
   have h1:(a.val+dL)%w=b.val:=qac w a.val b.val a.isLt b.isLt;rw [← Nat.add_assoc,← qO,h1];exact ju
  have:=qs w a.val (dL+t2) t1 (by omega) (by omega) jx
  omega
 have jy:arcL∪arcR=qaI M A:= by
  refine Finset.Subset.antisymm (union_subset jq jr) ?_
  rw [hbd];intro d hd;obtain ⟨i,_,rfl⟩:=mi1 hd;let t:=(i.val+w - a.val)%w;have jz:t < w:=nml (by omega)
  by_cases htL:t < dL
  · refine mem_union_left _ (mi2 ⟨t,mem_range.mpr htL,?_⟩)
    exact cA γ (Fin.ext (qac w a.val i.val a.isLt i.isLt))
  · refine mem_union_right _ (mi2 ⟨t - dL,mem_range.mpr (by omega),?_⟩)
    refine cA γ (Fin.ext ?_)
    dsimp only;have h1:(a.val+dL)%w=b.val:=qac w a.val b.val a.isLt b.isLt;rw [← h1,qO,Nat.add_assoc,Nat.add_sub_of_le (by omega:dL≤ t)]
    exact qac w a.val i.val a.isLt i.isLt
 let S₁:Finset α:=(arcL∪arcL.image M.rev)∪(pathSet∪pathSet.image M.rev);have jA:S₁⊆M.D:= by
  intro d hd;simp only [S₁,mem_union,mem_image] at hd
  rcases hd with (h | ⟨x,hx,rfl⟩) | (h | ⟨x,hx,rfl⟩)
  · exact qaf M hAsub (jq h)
  · exact M.rev_mem x (qaf M hAsub (jq hx))
  · exact jp d h
  · exact M.rev_mem x (jp x hx)
 have jB:∀ d∈S₁,M.rev d∈S₁:= by
  intro d hd;simp only [S₁,mem_union,mem_image] at hd ⊢
  rcases hd with (h | ⟨x,hx,rfl⟩) | (h | ⟨x,hx,rfl⟩)
  · exact Or.inl (Or.inr ⟨d,h,rfl⟩)
  · rw [M.rev_inv x (qaf M hAsub (jq hx))];exact Or.inl (Or.inl hx)
  · exact Or.inr (Or.inr ⟨d,h,rfl⟩)
  · rw [M.rev_inv x (jp x hx)];exact Or.inr (Or.inl hx)
 have jC:Disjoint arcL (arcL.image M.rev):= by
  rw [disjoint_left];intro d h1 h2;obtain ⟨x,hx,rfl⟩:=mi1 h2;exact (mf1 (jq hx)).2 (mf1 (jq h1)).1
 have jD:Disjoint arcL pathSet:= by
  rw [disjoint_left];intro d h1 h2;exact (mf1 (jq h1)).2 (jo d h2).2
 have jE:Disjoint arcL (pathSet.image M.rev):= by
  rw [disjoint_left];intro d h1 h2;obtain ⟨x,hx,rfl⟩:=mi1 h2;have hrx:M.rev (M.rev x)=x:=M.rev_inv x (jp x hx);have hm:=(mf1 (jq h1)).2;rw [hrx] at hm;exact hm (jo x hx).1
 have jF:Disjoint (arcL.image M.rev) pathSet:= by
  rw [disjoint_left];intro d h1 h2;obtain ⟨x,hx,rfl⟩:=mi1 h1;exact (mf1 (jq hx)).2 (jo _ h2).1
 have jG:Disjoint (arcL.image M.rev) (pathSet.image M.rev):= by
  rw [disjoint_left];intro d h1 h2;obtain ⟨x,hx,rfl⟩:=mi1 h1;obtain ⟨y,hy,hyx⟩:=mi1 h2;exact (mf1 (jq hx)).2 (hyx ▸ (jo y hy).2)
 have jH:Disjoint pathSet (pathSet.image M.rev):= by
  rw [disjoint_left];intro d h1 h2;obtain ⟨s,hs,rfl⟩:=(jn d).mp h1;obtain ⟨y,hy,hyx⟩:=mi1 h2;obtain ⟨t,ht,rfl⟩:=(jn y).mp hy;have h1c:vP ⟨s,by omega⟩=vP ⟨t+1,by omega⟩:= by
   rw [jf s hs,← hyx,jg t ht]
  have h2c:vP ⟨s+1,by omega⟩=vP ⟨t,by omega⟩:= by
   rw [← jg s hs,← hyx,M.rev_inv _ (jm _ (List.getElem_mem ht)),jf t ht]
  have hs1:=cA Fin.val (hP_vinj h1c);have hs2:=cA Fin.val (hP_vinj h2c);dsimp only at hs1 hs2;omega
 have jI:∀ x:Fin c,
  let F:=S₁.filter (fun d=>col d=x)
  (x=col (γ a)→ F={γ a,P[0]'hPne}) ∧
  (∀ t:ℕ,(ht1:1≤ t)→ (htr:t < r)→ x=col (P[t]'htr) →
   F={M.rev (P[t - 1]'(by omega)),P[t]'htr}) ∧
  Even F.card:= by
  intro x;let F:=S₁.filter (fun d=>col d=x);have jJ:∀ d,d∈F↔(d∈arcL∨d∈arcL.image M.rev∨d∈pathSet∨d∈pathSet.image M.rev)∧col d=x:= by
   intro d;simp only [F,S₁,mem_filter,mem_union];tauto
  have jK:∀ d₁∈arcL,∀ d₂∈arcL,col d₁=col d₂→ d₁=d₂:= by
   intro d₁ h1 d₂ h2 hc;obtain ⟨t1,_,rfl⟩:=mi1 h1;obtain ⟨t2,_,rfl⟩:=mi1 h2;rw [hinj hc]
  have jL:∀ d₁∈arcL.image M.rev,∀ d₂∈arcL.image M.rev,col d₁=col d₂→ d₁=d₂:= by
   intro d₁ h1 d₂ h2 hc;obtain ⟨y1,hy1,rfl⟩:=mi1 h1;obtain ⟨y2,hy2,rfl⟩:=mi1 h2;obtain ⟨t1,ht1,rfl⟩:=mi1 hy1;obtain ⟨t2,ht2,rfl⟩:=mi1 hy2;rw [hcyc,hcyc] at hc;have ju:=cA Fin.val (hinj hc);dsimp only at ju;rw [qO,qO,Nat.add_assoc,Nat.add_assoc] at ju;have ht1':=mem_range.mp ht1;have ht2':=mem_range.mp ht2;have h12:t1+1=t2+1:=qs w a.val (t1+1) (t2+1) (by omega) (by omega) ju
   exact cA (fun k=>M.rev (γ ⟨(a.val+k)%w,nml (by omega)⟩)) (by omega:t1=t2)
  have jM:∀ d₁∈pathSet,∀ d₂∈pathSet,col d₁=col d₂→ d₁=d₂:= by
   intro d₁ h1 d₂ h2 hc;obtain ⟨s,hs,rfl⟩:=(jn d₁).mp h1;obtain ⟨t,ht,rfl⟩:=(jn d₂).mp h2;have hst:s=t:= by
    have:=cA Fin.val (hP_vinj (show vP ⟨s,by omega⟩=vP ⟨t,by omega⟩ by rw [jf s hs,jf t ht];exact hc))
    dsimp only at this;exact this
   subst hst;rfl
  have jN:∀ d₁∈pathSet.image M.rev,∀ d₂∈pathSet.image M.rev,col d₁=col d₂→ d₁=d₂:= by
   intro d₁ h1 d₂ h2 hc;obtain ⟨y1,hy1,rfl⟩:=mi1 h1;obtain ⟨y2,hy2,rfl⟩:=mi1 h2;obtain ⟨s,hs,rfl⟩:=(jn y1).mp hy1;obtain ⟨t,ht,rfl⟩:=(jn y2).mp hy2;have hst:s=t:= by
    have:=cA Fin.val (hP_vinj (show vP ⟨s+1,by omega⟩=vP ⟨t+1,by omega⟩ by rw [← jg s hs,← jg t ht];exact hc))
    dsimp only at this;omega
   subst hst;rfl
  have jO:(∃ d∈arcL,col d=x)↔∃ t < dL,col (γ ⟨(a.val+t)%w,nml (by omega)⟩)=x:= by
   constructor
   · rintro ⟨d,hd,hc⟩;obtain ⟨t,ht,rfl⟩:=mi1 hd;exact ⟨t,mem_range.mp ht,hc⟩
   · rintro ⟨t,ht,hc⟩;exact ⟨_,mi2 ⟨t,mem_range.mpr ht,rfl⟩,hc⟩
  have jP:(∃ d∈arcL.image M.rev,col d=x) ↔
   ∃ t < dL,col (γ ⟨(a.val+t+1)%w,nml (by omega)⟩)=x:= by
   constructor
   · rintro ⟨d,hd,hc⟩;obtain ⟨y,hy,rfl⟩:=mi1 hd;obtain ⟨t,ht,rfl⟩:=mi1 hy;rw [hcyc] at hc
     refine ⟨t,mem_range.mp ht,?_⟩
     rw [← hc];exact cA (fun k=>col (γ k)) (Fin.ext (qO w (a.val+t) 1).symm)
   · rintro ⟨t,ht,hc⟩
     refine ⟨M.rev (γ ⟨(a.val+t)%w,nml (by omega)⟩),
      mi2 ⟨_,mi2 ⟨t,mem_range.mpr ht,rfl⟩,rfl⟩,?_⟩
     rw [hcyc,← hc];exact cA (fun k=>col (γ k)) (Fin.ext (qO w (a.val+t) 1))
  have jQ:(∃ d∈pathSet,col d=x)↔∃ t:ℕ,∃ ht:t < r,vP ⟨t,by omega⟩=x:= by
   constructor
   · rintro ⟨d,hd,hc⟩;obtain ⟨t,ht,rfl⟩:=(jn d).mp hd;exact ⟨t,ht,(jf t ht).trans hc⟩
   · rintro ⟨t,ht,hc⟩;exact ⟨P[t]'ht,(jn _).mpr ⟨t,ht,rfl⟩,(jf t ht).symm.trans hc⟩
  have jR:(∃ d∈pathSet.image M.rev,col d=x)↔∃ t:ℕ,∃ ht:t < r,vP ⟨t+1,by omega⟩=x:= by
   constructor
   · rintro ⟨d,hd,hc⟩;obtain ⟨y,hy,rfl⟩:=mi1 hd;obtain ⟨t,ht,rfl⟩:=(jn y).mp hy;exact ⟨t,ht,(jg t ht).symm.trans hc⟩
   · rintro ⟨t,ht,hc⟩;exact ⟨M.rev (P[t]'ht),mi2 ⟨P[t]'ht,(jn _).mpr ⟨t,ht,rfl⟩,rfl⟩,(jg t ht).trans hc⟩
  have jS:γ a∈arcL:=mi2 ⟨0,mem_range.mpr ja,
   cA γ (Fin.ext (nme a.isLt))⟩
  have jT:P[0]'hPne∈pathSet:=(jn _).mpr ⟨0,hPne,rfl⟩;have hxa:x=col (γ a)→ F={γ a,P[0]'hPne}:= by
   intro hxeq;subst hxeq;ext d;rw [jJ];simp only [mem_insert,mem_singleton];constructor
   · rintro ⟨hd1 | hd2 | hd3 | hd4,hc⟩
     · exact Or.inl (jK d hd1 (γ a) jS hc)
     · obtain ⟨t,ht,hct⟩:=jP.mp ⟨d,hd2,hc⟩;have ju:=cA Fin.val (hinj hct);dsimp only at ju;rw [Nat.add_assoc] at ju;have h0:(a.val+(t+1))%w=(a.val+0)%w :=
        ju.trans (by rw [Nat.add_zero,nme a.isLt])
       have:=qs w a.val (t+1) 0 (by omega) (by omega) h0;omega
     · exact Or.inr (jM d hd3 (P[0]'hPne) jT (hc.trans hP_start.symm))
     · obtain ⟨t,ht,hct⟩:=jR.mp ⟨d,hd4,hc⟩
       have:=cA Fin.val (hP_vinj (hct.trans jj.symm));dsimp only at this;omega
   · rintro (rfl | rfl)
     · exact ⟨Or.inl jS,rfl⟩
     · exact ⟨Or.inr (Or.inr (Or.inl jT)),hP_start⟩
  have jU:∀ t:ℕ,(ht1:1≤ t)→ (htr:t < r)→ x=col (P[t]'htr) →
   F={M.rev (P[t - 1]'(by omega)),P[t]'htr}:= by
   intro t ht1 htr hxeq;subst hxeq;have jV:col (P[t]'htr)∉univ.image (fun i=>col (γ i)):=hP_disj t ht1 htr;have hm1:M.rev (P[t - 1]'(by omega))∈pathSet.image M.rev :=
    mi2 ⟨P[t - 1]'(by omega),(jn _).mpr ⟨t - 1,by omega,rfl⟩,rfl⟩
   have hm2:P[t]'htr∈pathSet:=(jn _).mpr ⟨t,htr,rfl⟩;have jW:col (M.rev (P[t - 1]'(by omega)))=col (P[t]'htr):= by
    have hch:=hP_chain (t - 1) (by omega)
    have jX:P[t - 1+1]'(by omega)=P[t]'htr:= by congr 1;omega
    exact hch.trans (cA col jX)
   ext d;rw [jJ];simp only [mem_insert,mem_singleton];constructor
   · rintro ⟨hd1 | hd2 | hd3 | hd4,hc⟩
     · obtain ⟨s,_,hcs⟩:=jO.mp ⟨d,hd1,hc⟩;exact ab (show col (P[t]'htr)∈univ.image (fun i=>col (γ i)) from
        mi2 ⟨⟨(a.val+s)%w,nml (by omega)⟩,mv _,hcs⟩) jV
     · obtain ⟨s,_,hcs⟩:=jP.mp ⟨d,hd2,hc⟩;exact ab (show col (P[t]'htr)∈univ.image (fun i=>col (γ i)) from
        mi2 ⟨⟨(a.val+s+1)%w,nml (by omega)⟩,mv _,hcs⟩) jV
     · exact Or.inr (jM d hd3 (P[t]'htr) hm2 hc)
     · exact Or.inl (jN d hd4 _ hm1 (hc.trans jW.symm))
   · rintro (rfl | rfl)
     · exact ⟨Or.inr (Or.inr (Or.inr hm1)),jW⟩
     · exact ⟨Or.inr (Or.inr (Or.inl hm2)),rfl⟩
  refine ⟨hxa,jU,?_⟩
  change Even F.card
  by_cases h1:x=col (γ a)
  · have jY:γ a≠P[0]'hPne:= fun heq=>disjoint_left.mp jD (heq ▸ jS) jT;rw [hxa h1,card_pair jY];exact ⟨1,rfl⟩
  · by_cases h2:x=col (γ b)
    · subst h2;let d_b1:=M.rev (γ ⟨(a.val+(dL - 1))%w,nml (by omega)⟩)
      let d_b2:=M.rev (P[r - 1]'(by omega))
      have jZ:d_b1∈arcL.image M.rev :=
       mi2 ⟨_,mi2 ⟨dL - 1,mem_range.mpr (by omega),rfl⟩,rfl⟩
      have jaa:d_b2∈pathSet.image M.rev :=
       mi2 ⟨_,(jn _).mpr ⟨r - 1,by omega,rfl⟩,rfl⟩
      have jab:col d_b1=col (γ b):= by
       dsimp only [d_b1];rw [hcyc]
       refine cA (fun k=>col (γ k)) (Fin.ext ?_)
       dsimp only;rw [qO,Nat.add_assoc,Nat.sub_add_cancel ja];exact qac w a.val b.val a.isLt b.isLt
      have hFb:F={d_b1,d_b2}:= by
       ext d;rw [jJ];simp only [mem_insert,mem_singleton];constructor
       · rintro ⟨hd1 | hd2 | hd3 | hd4,hc⟩
         · obtain ⟨t,ht,hct⟩:=jO.mp ⟨d,hd1,hc⟩;have ju:=cA Fin.val (hinj hct);dsimp only at ju;have jx:(a.val+t)%w=(a.val+dL)%w:=ju.trans (qac w a.val b.val a.isLt b.isLt).symm
           have:=qs w a.val t dL (by omega) jb jx;omega
         · exact Or.inl (jL d hd2 d_b1 jZ (hc.trans jab.symm))
         · obtain ⟨t,ht,hct⟩:=jQ.mp ⟨d,hd3,hc⟩
           have:=cA Fin.val (hP_vinj (hct.trans jk.symm));dsimp only at this;omega
         · exact Or.inr (jN d hd4 d_b2 jaa (hc.trans hP_end.symm))
       · rintro (rfl | rfl)
         · exact ⟨Or.inr (Or.inl jZ),jab⟩
         · exact ⟨Or.inr (Or.inr (Or.inr jaa)),hP_end⟩
      have jac:d_b1≠d_b2:= fun heq=>disjoint_left.mp jG (heq ▸ jZ) jaa;rw [hFb,card_pair jac];exact ⟨1,rfl⟩
    · by_cases h3:∃ t:ℕ,1≤ t∧∃ ht:t < r,x=col (P[t]'ht)
      · obtain ⟨t,ht1,htr,hxt⟩:=h3;have hm1:M.rev (P[t - 1]'(by omega))∈pathSet.image M.rev :=
         mi2 ⟨_,(jn _).mpr ⟨t - 1,by omega,rfl⟩,rfl⟩
        have hm2:P[t]'htr∈pathSet:=(jn _).mpr ⟨t,htr,rfl⟩;have jad:M.rev (P[t - 1]'(by omega))≠P[t]'htr:= fun heq=>disjoint_left.mp jH hm2 (heq ▸ hm1)
        rw [jU t ht1 htr hxt,card_pair jad];exact ⟨1,rfl⟩
      · by_cases h4:∃ t:ℕ,1≤ t∧t < dL∧x=col (γ ⟨(a.val+t)%w,nml (by omega)⟩)
        · obtain ⟨t,ht1,htdL,hxt⟩:=h4;subst hxt;let d1:=γ ⟨(a.val+t)%w,nml (by omega)⟩
          let d2:=M.rev (γ ⟨(a.val+(t - 1))%w,nml (by omega)⟩)
          have jae:d1∈arcL:=mi2 ⟨t,mem_range.mpr htdL,rfl⟩;have jaf:d2∈arcL.image M.rev :=
           mi2 ⟨_,mi2 ⟨t - 1,mem_range.mpr (by omega),rfl⟩,rfl⟩
          have jag:col d2=col d1:= by
           dsimp only [d1,d2];rw [hcyc]
           refine cA (fun k=>col (γ k)) (Fin.ext ?_)
           dsimp only;rw [qO,Nat.add_assoc,Nat.sub_add_cancel ht1]
          have hF4:F={d1,d2}:= by
           ext d;rw [jJ];simp only [mem_insert,mem_singleton];constructor
           · rintro ⟨h1' | h2' | h3' | h4',hc⟩
             · exact Or.inl (jK d h1' d1 jae hc)
             · exact Or.inr (jL d h2' d2 jaf (hc.trans jag.symm))
             · obtain ⟨s,hs,hcs⟩:=jQ.mp ⟨d,h3',hc⟩
               by_cases hs0:s=0
               · subst hs0;rw [jj] at hcs;exact ab hcs.symm h1
               · exact ab (show col (P[s]'hs)∈univ.image (fun i=>col (γ i)) from
                  mi2 ⟨⟨(a.val+t)%w,nml (by omega)⟩,mv _,(hcs.symm.trans (jf s hs))⟩)
                  (hP_disj s (by omega) hs)
             · obtain ⟨s,hs,hcs⟩:=jR.mp ⟨d,h4',hc⟩
               by_cases hsl:s+1=r
               · have jl:(⟨s+1,by omega⟩:Fin (r+1))=⟨r,by omega⟩:=Fin.ext hsl
                 rw [jl,jk] at hcs;exact ab hcs.symm h2
               · exact ab (show col (P[s+1]'(by omega))∈univ.image (fun i=>col (γ i)) from
                  mi2 ⟨⟨(a.val+t)%w,nml (by omega)⟩,mv _,(hcs.symm.trans (jf (s+1) (by omega)))⟩)
                  (hP_disj (s+1) (by omega) (by omega))
           · rintro (rfl | rfl)
             · exact ⟨Or.inl jae,rfl⟩
             · exact ⟨Or.inr (Or.inl jaf),jag⟩
          have jah:d1≠d2:= fun heq=>disjoint_left.mp jC (heq ▸ jae) jaf;rw [hF4,card_pair jah];exact ⟨1,rfl⟩
        · have hF0:F=∅:= by
           ext d;simp only [notMem_empty,iff_false];rw [jJ];rintro ⟨h1' | h2' | h3' | h4',hc⟩
           · obtain ⟨t,ht,hct⟩:=jO.mp ⟨d,h1',hc⟩
             by_cases ht0:t=0
             · subst ht0;apply h1;rw [← hct];exact cA (fun k=>col (γ k)) (Fin.ext (nme a.isLt))
             · exact h4 ⟨t,by omega,ht,hct.symm⟩
           · obtain ⟨t,ht,hct⟩:=jP.mp ⟨d,h2',hc⟩
             by_cases htl:t+1=dL
             · apply h2;rw [← hct]
               refine cA (fun k=>col (γ k)) (Fin.ext ?_)
               dsimp only;rw [Nat.add_assoc,htl];exact qac w a.val b.val a.isLt b.isLt
             · exact h4 ⟨t+1,by omega,by omega,by
                rw [← hct];exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;rw [Nat.add_assoc]))⟩
           · obtain ⟨s,hs,hcs⟩:=jQ.mp ⟨d,h3',hc⟩
             by_cases hs0:s=0
             · subst hs0;rw [jj] at hcs;exact h1 hcs.symm
             · exact h3 ⟨s,by omega,hs,(jf s hs).symm.trans hcs |>.symm⟩
           · obtain ⟨s,hs,hcs⟩:=jR.mp ⟨d,h4',hc⟩
             by_cases hsl:s+1=r
             · have jl:(⟨s+1,by omega⟩:Fin (r+1))=⟨r,by omega⟩:=Fin.ext hsl
               rw [jl,jk] at hcs;exact h2 hcs.symm
             · exact h3 ⟨s+1,by omega,by omega,(jf (s+1) (by omega)).symm.trans hcs |>.symm⟩
          rw [hF0,card_empty];exact ⟨0,rfl⟩
 have jai:S₁∈M.qbI:= by
  refine mf2 ⟨mf2 ⟨mem_powerset.mpr jA,jB⟩,fun dv hdv=>?_⟩
  have jaj:S₁∩qau M.D M.rot dv=S₁.filter (fun d=>col d=col dv):= by
   ext d;simp only [mem_inter,mem_filter,qau];constructor
   · rintro ⟨hdS,hdD,hrel⟩;exact ⟨hdS,((horb dv hdv d hdD).mp hrel).symm⟩
   · rintro ⟨hdS,hc⟩;exact ⟨hdS,jA hdS,(horb dv hdv d (jA hdS)).mpr hc.symm⟩
  rw [jaj];exact (jI (col dv)).2.2
 obtain ⟨F₀,hF₀c⟩:=hAcne;have jak:F₀∈M.qbL:=(ms1 hF₀c).1;obtain ⟨A_L,hAL_sub_er,hAL_fb⟩:=M.qbb hg F₀ jak S₁ jai;have jal:A_L⊆M.qbL:=hAL_sub_er.trans (esub _ _);have jam:F₀∉A_L:= fun h=>(me1 (hAL_sub_er h)).1 rfl;have jan:=(qy M col hg.1 horb ⟨hAsub,
  ⟨qau M.D M.face (γ a),((qT M hAsub (γ a)).mp (hγ_inA a)).2⟩,
  ⟨F₀,hF₀c⟩,w,γ,hw3,hbd,hinj,hcyc⟩).2
 have jao:A_L⊆A:= by
  intro F hF
  by_contra hFnA
  have hFc:F∈M.qbL \ A:=ms2 ⟨jal hF,hFnA⟩;have jap:=jan F₀ hF₀c F hFc;have jaq:∀ G,ReflTransGen (qaC M (M.qbL \ A)) F₀ G→ G∉A_L:= by
   intro G hw;induction hw with
   | refl=>exact jam
   | @tail G₁ G₂ _ hstep ih =>
    obtain ⟨hG1c,hG2c,d,hdG1,hrdG2⟩:=hstep;have jar:d∈(M.qbL \ A).biUnion id:=mb2 ⟨G₁,hG1c,hdG1⟩;have jas:M.rev d∈(M.qbL \ A).biUnion id:=mb2 ⟨G₂,hG2c,hrdG2⟩;obtain ⟨hdD,hFG1⟩:=(qT M sdiff_subset d).mp jar;obtain ⟨hrdD,hFG2⟩:=(qT M sdiff_subset (M.rev d)).mp jas;have jat:qau M.D M.face d=G₁:= by
     obtain ⟨x,hx,rfl⟩:=mi1 (ms1 hG1c).1;exact (qE M.D M.face M.qbv hx hdD).mpr (mf1 hdG1).2 |>.symm
    have jau:qau M.D M.face (M.rev d)=G₂:= by
     obtain ⟨x,hx,rfl⟩:=mi1 (ms1 hG2c).1;exact (qE M.D M.face M.qbv hx hrdD).mpr (mf1 hrdG2).2 |>.symm
    have jav:d∉S₁:= by
     intro hdS;simp only [S₁,mem_union,mem_image] at hdS
     rcases hdS with (h | ⟨x,hx,rfl⟩) | (h | ⟨x,hx,rfl⟩)
     · exact (ms1 hFG1).2 ((qT M hAsub d).mp (mf1 (jq h)).1).2
     · rw [M.rev_inv x (qaf M hAsub (jq hx))] at hFG2;exact (ms1 hFG2).2 ((qT M hAsub x).mp (mf1 (jq hx)).1).2
     · exact (ms1 hFG1).2 ((qT M hAsub d).mp (jo d h).1).2
     · exact (ms1 hFG1).2 ((qT M hAsub _).mp (jo x hx).2).2
    rw [← hAL_fb] at jav;simp only [CMap.qbC,mem_filter,hdD,true_and,not_not,jat,jau] at jav;intro hG2in;exact ih (jav.symm ▸ hG2in)
  exact jaq F jap hF
 let A_R:Finset (Finset α):=A \ A_L;have jaw:A_R⊆A:=sdiff_subset;have jax:A_R⊆M.qbL:=jaw.trans hAsub;have jay:Disjoint A_L A_R:=disjoint_sdiff;have jaz:A_L∪A_R=A:=Finset.union_sdiff_of_subset jao;have jaA:∀ d∈arcL,d∈qaI M A_L:= by
  intro d hd;have hdD:d∈M.D:=qaf M hAsub (jq hd);have jaB:d∈M.qbC A_L:= by rw [hAL_fb];exact mem_union_left _ (mem_union_left _ hd)
  have jaC:qau M.D M.face (M.rev d)∉A:= fun h =>
   (mf1 (jq hd)).2 ((qT M hAsub _).mpr ⟨M.rev_mem d hdD,h⟩)
  have jaD:qau M.D M.face (M.rev d)∉A_L:= fun h=>jaC (jao h);have jaE:qau M.D M.face d∈A_L:= by
   by_contra ji
   exact (mf1 jaB).2 (propext ⟨fun h=>ab h ji,fun h=>ab h jaD⟩)
  exact mf2 ⟨(qT M jal d).mpr ⟨hdD,jaE⟩,
   fun hm=>jaD ((qT M jal _).mp hm).2⟩
 have jaF:γ a∈arcL:=mi2 ⟨0,mem_range.mpr ja,by
  congr 1;ext;dsimp only;exact nme a.isLt⟩
 have jaG:γ b∈arcR:=mi2 ⟨0,mem_range.mpr jc,by
  congr 1;ext;dsimp only;exact nme b.isLt⟩
 have jaH:∀ (t:ℕ) (ht:t < r),M.rev (P[t]'ht)∈qaI M A_L:= by
  intro t
  induction t with
  | zero =>
   intro ht0;have jaI:M.qbC A_L∩qau M.D M.rot (γ a)={γ a,P[0]'hPne}:= by
    rw [hAL_fb];have jaj:S₁∩qau M.D M.rot (γ a)=S₁.filter (fun d=>col d=col (γ a)):= by
     ext d;simp only [mem_inter,mem_filter,qau];exact ⟨fun ⟨h1,h2,h3⟩=>⟨h1,((horb _ (hγ_D a) d h2).mp h3).symm⟩,
      fun ⟨h1,h2⟩=>⟨h1,jA h1,(horb _ (hγ_D a) d (jA h1)).mpr h2.symm⟩⟩
    rw [jaj];exact (jI (col (γ a))).1 rfl
   have jaJ:γ a≠P[0]'hPne:= fun h =>
    disjoint_left.mp jD jaF (h ▸ (jn _).mpr ⟨0,hPne,rfl⟩)
   exact qA M jal (hγ_D a) (jm _ (List.getElem_mem hPne)) jaJ jaI (jaA _ jaF)
  | succ s ihs =>
   intro hsr;have jaK:=ihs (by omega)
   let x:=M.rev (P[s]'(by omega))
   let y:=P[s+1]'hsr;have hxD:x∈M.D:=M.rev_mem _ (jm _ (List.getElem_mem (by omega)))
   have hyD:y∈M.D:=jm _ (List.getElem_mem hsr);have hcx:col x=col y:=hP_chain s hsr;have jaI:M.qbC A_L∩qau M.D M.rot x={x,y}:= by
    rw [hAL_fb];have jaj:S₁∩qau M.D M.rot x=S₁.filter (fun d=>col d=col y):= by
     ext d;simp only [mem_inter,mem_filter,qau];exact ⟨fun ⟨h1,h2,h3⟩=>⟨h1,((horb x hxD d h2).mp h3).symm.trans hcx⟩,
      fun ⟨h1,h2⟩=>⟨h1,jA h1,(horb x hxD d (jA h1)).mpr (hcx.trans h2.symm)⟩⟩
    rw [jaj];have jaL:=(jI (col y)).2.1 (s+1) (by omega) hsr rfl
    simpa only [Nat.add_sub_cancel] using jaL
   have jaM:x≠y:= fun h =>
    disjoint_left.mp jH ((jn y).mpr ⟨s+1,hsr,rfl⟩)
     (h ▸ mi2 ⟨_,(jn _).mpr ⟨s,by omega,rfl⟩,rfl⟩)
   exact qA M jal hxD hyD jaM jaI jaK
 have jaN:qaI M A_L=arcL∪pathSet.image M.rev:= by
  refine Finset.Subset.antisymm ?_ (union_subset jaA (by
   intro d hd;obtain ⟨y,hy,rfl⟩:=mi1 hd;obtain ⟨t,ht,rfl⟩:=(jn y).mp hy;exact jaH t ht))
  intro d hd;have jaO:d∈S₁:= by rw [← hAL_fb,qh M jal];exact mem_union_left _ hd
  simp only [S₁,mem_union,mem_image] at jaO
  rcases jaO with (h | ⟨x,hx,rfl⟩) | (h | ⟨x,hx,rfl⟩)
  · exact mem_union_left _ h
  · exfalso
    have jaP:=(mf1 (jaA x hx)).2;exact jaP (mf1 hd).1
  · exfalso
    obtain ⟨t,ht,rfl⟩:=(jn d).mp h;have jaQ:=jaH t ht;have jaR:=(mf1 jaQ).2;rw [M.rev_inv _ (jm _ (List.getElem_mem ht))] at jaR;exact jaR (mf1 hd).1
  · exact mem_union_right _ (mi2 ⟨x,hx,rfl⟩)
 have jaS:qaI M A_R=arcR∪pathSet:= by
  ext d;have jaT:∀ x,x∈A_R.biUnion id↔x∈A.biUnion id∧x∉A_L.biUnion id:= by
   intro x;rw [qT M jax,qT M hAsub,qT M jal];simp only [A_R,mem_sdiff];tauto
  constructor
  · intro hd;obtain ⟨hdR,hrdR⟩:=mf1 hd;obtain ⟨hdA,hdnL⟩:=(jaT d).mp hdR;have hdD:d∈M.D:=((qT M hAsub d).mp hdA).1
    by_cases hrdA:M.rev d∈A.biUnion id
    · have jaU:M.rev d∈A_L.biUnion id:= by
       by_contra ji;exact hrdR ((jaT _).mpr ⟨hrdA,ji⟩)
      have jaV:M.rev d∈qaI M A_L :=
       mf2 ⟨jaU,by rw [M.rev_inv d hdD];exact hdnL⟩
      rw [jaN] at jaV
      rcases mu1 jaV with h1 | h2
      · exfalso;have:=(mf1 (jq h1)).2;rw [M.rev_inv d hdD] at this;exact this hdA
      · obtain ⟨y,hy,hyr⟩:=mi1 h2;have hdy:d=y:= by
         have:=cA M.rev hyr;rw [M.rev_inv d hdD,M.rev_inv y (jp y hy)] at this;exact this.symm
        exact mem_union_right _ (hdy ▸ hy)
    · have jaW:d∈qaI M A:=mf2 ⟨hdA,hrdA⟩;rw [← jy] at jaW
      rcases mu1 jaW with h1 | h2
      · exact ab (mf1 (jaA d h1)).1 hdnL
      · exact mem_union_left _ h2
  · intro hd
    rcases mu1 hd with h1 | h2
    · have jaX:=jr h1;have jaY:d∉A_L.biUnion id:= by
       intro hL;have jaZ:d∈qaI M A_L :=
        mf2 ⟨hL,fun hm=>(mf1 jaX).2
         ((qT M hAsub _).mpr ⟨((qT M jal _).mp hm).1,
          jao ((qT M jal _).mp hm).2⟩)⟩
       rw [jaN] at jaZ
       rcases mu1 jaZ with hL1 | hL2
       · exact disjoint_left.mp js hL1 h1
       · obtain ⟨y,hy,rfl⟩:=mi1 hL2;have hm:=(mf1 jaX).2;rw [M.rev_inv y (jp y hy)] at hm;exact hm (jo y hy).1
      exact mf2 ⟨(jaT d).mpr ⟨(mf1 jaX).1,jaY⟩,
       fun hm=>(mf1 jaX).2 ((jaT _).mp hm).1⟩
    · obtain ⟨t,ht,rfl⟩:=(jn d).mp h2;have jba:=jaH t ht;have jbb:P[t]'ht∉A_L.biUnion id:= by
       have:=(mf1 jba).2
       rwa [M.rev_inv _ (jm _ (List.getElem_mem ht))] at this
      have jbc:M.rev (P[t]'ht)∈A_L.biUnion id:=(mf1 jba).1;exact mf2 ⟨(jaT _).mpr ⟨(hP_int _ (List.getElem_mem ht)).1,jbb⟩,
       fun hm=>((jaT _).mp hm).2 jbc⟩
 have jbd:A_L.Nonempty:=⟨qau M.D M.face (γ a),
  ((qT M jal (γ a)).mp (mf1 (jaA _ jaF)).1).2⟩
 have jbe:γ b∈qaI M A_R:= by rw [jaS];exact mem_union_left _ jaG
 have jbf:A_R.Nonempty:=⟨qau M.D M.face (γ b),
  ((qT M jax (γ b)).mp (mf1 jbe).1).2⟩
 let wL:=dL+r;let γL:Fin wL→ α:= fun i =>
  if h:i.val < dL then γ ⟨(a.val+i.val)%w,nml (by omega)⟩
  else M.rev (P[r - 1 - (i.val - dL)]'(by omega))
 let wR:=dR+r;let γR:Fin wR→ α:= fun i =>
  if h:i.val < dR then γ ⟨(b.val+i.val)%w,nml (by omega)⟩
  else P[i.val - dR]'(by omega)
 have hγL_bd:qaI M A_L=univ.image γL:= by
  rw [jaN];ext d;simp only [mem_union,mem_image,mem_univ,true_and];constructor
  · rintro (h1 | ⟨y,hy,rfl⟩)
    · obtain ⟨t,ht,rfl⟩:=mi1 h1;have ht':t < dL:=mem_range.mp ht
      refine ⟨⟨t,by omega⟩,?_⟩;dsimp only [γL];simp only [ht',↓reduceDIte]
    · obtain ⟨t,ht,rfl⟩:=(jn y).mp hy
      refine ⟨⟨dL+(r - 1 - t),by omega⟩,?_⟩
      dsimp only [γL];have ji:¬ (dL+(r - 1 - t) < dL):= by omega
      simp only [ji,↓reduceDIte];congr 2;omega
  · rintro ⟨i,rfl⟩;dsimp only [γL];split_ifs with hi
    · exact Or.inl (mi2 ⟨i.val,mem_range.mpr hi,rfl⟩)
    · exact Or.inr ⟨P[r - 1 - (i.val - dL)]'(by omega),(jn _).mpr ⟨r - 1 - (i.val - dL),by omega,rfl⟩,rfl⟩
 have hγL_inj:Injective (fun i=>col (γL i)):= by
  intro i j hij;dsimp only [γL] at hij
  split_ifs at hij with hi hj hj
  · have ju:=cA Fin.val (hinj hij);dsimp only at ju;exact Fin.ext (qs w a.val i.val j.val (by omega) (by omega) ju)
  · have jbg:=jg (r - 1 - (j.val - dL)) (by omega)
    rw [jbg] at hij
    by_cases hj0:j.val=dL
    · have jl:(⟨r - 1 - (j.val - dL)+1,by omega⟩:Fin (r+1))=⟨r,by omega⟩:=Fin.ext (by dsimp only;omega)
      rw [jl,jk] at hij;have ju:=cA Fin.val (hinj hij);dsimp only at ju;have h1:(a.val+i.val)%w=(a.val+dL)%w:=ju.trans (qac w a.val b.val a.isLt b.isLt).symm
      have:=qs w a.val i.val dL (by omega) jb h1;omega
    · have hlt:r - 1 - (j.val - dL)+1 < r:= by omega
      rw [jf _ hlt] at hij;exact ab (show col (P[r - 1 - (j.val - dL)+1]'hlt)∈univ.image (fun k=>col (γ k)) from
       mi2 ⟨_,mv _,hij⟩) (hP_disj _ (by omega) hlt)
  · have jbg:=jg (r - 1 - (i.val - dL)) (by omega)
    rw [jbg] at hij
    by_cases hi0:i.val=dL
    · have jl:(⟨r - 1 - (i.val - dL)+1,by omega⟩:Fin (r+1))=⟨r,by omega⟩:=Fin.ext (by dsimp only;omega)
      rw [jl,jk] at hij;have ju:=cA Fin.val (hinj hij);dsimp only at ju;have h1:(a.val+dL)%w=(a.val+j.val)%w:=(qac w a.val b.val a.isLt b.isLt).trans ju
      have:=qs w a.val dL j.val jb (by omega) h1;omega
    · have hlt:r - 1 - (i.val - dL)+1 < r:= by omega
      rw [jf _ hlt] at hij;exact ab (show col (P[r - 1 - (i.val - dL)+1]'hlt)∈univ.image (fun k=>col (γ k)) from
       mi2 ⟨_,mv _,hij.symm⟩) (hP_disj _ (by omega) hlt)
  · rw [jg _ (by omega),jg _ (by omega)] at hij
    have ju:=cA Fin.val (hP_vinj hij);dsimp only at ju;ext;omega
 have hγL_cyc:∀ i:Fin wL,col (M.rev (γL i))=col (γL ⟨(i.val+1)%wL,nml (by omega)⟩):= by
  intro i;dsimp only [γL]
  by_cases hi:i.val < dL
  · simp only [hi,↓reduceDIte,hcyc]
    by_cases hil:i.val+1 < dL
    · have hm:(i.val+1)%wL=i.val+1:=nme (by omega)
      simp only [hm,hil,↓reduceDIte]
      refine cA (fun k=>col (γ k)) (Fin.ext ?_)
      dsimp only;rw [qO,Nat.add_assoc]
    · have hi1:i.val+1=dL:= by omega
      have hm:(i.val+1)%wL=dL:= by rw [hi1];exact nme (by dsimp only [wL];omega)
      have ji:¬ (dL < dL):=Nat.lt_irrefl dL;simp only [hm,ji,↓reduceDIte,Nat.sub_self,Nat.sub_zero];rw [hP_end]
      refine cA (fun k=>col (γ k)) (Fin.ext ?_)
      dsimp only;rw [qO,Nat.add_assoc,hi1];exact qac w a.val b.val a.isLt b.isLt
  · simp only [hi,↓reduceDIte];rw [M.rev_inv _ (jm _ (List.getElem_mem (by omega)))]
    by_cases hil:i.val+1 < wL
    · have hm:(i.val+1)%wL=i.val+1:=nme hil;have ji:¬ (i.val+1 < dL):= by omega
      simp only [hm,ji,↓reduceDIte];have hch:=hP_chain (r - 1 - (i.val+1 - dL)) (by omega)
      have jX:P[r - 1 - (i.val+1 - dL)+1]'(by omega)=P[r - 1 - (i.val - dL)]'(by omega):= by congr 1;omega
      exact (cA col jX).symm.trans hch.symm
    · have hi1:i.val+1=wL:= by have:=i.isLt;omega
      have hm:(i.val+1)%wL=0:= by rw [hi1,Nat.mod_self]
      have jbh:0 < dL:=ja;simp only [hm,jbh,↓reduceDIte];have jbi:r - 1 - (i.val - dL)=0:= by omega
      have jbj:P[r - 1 - (i.val - dL)]'(by omega)=P[0]'hPne:= by congr 1
      rw [jbj,hP_start];exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;exact (nme a.isLt).symm))
 have hγL_mem:∀ i:Fin wL,col (γL i) ∈
  ((Finset.range dL).image (fun t=>col (γ ⟨(a.val+t)%w,nml (by omega)⟩))) ∪
  ((Finset.range (r+1)).image (fun t =>
   if h:t < r then col (P[t]'h) else col (M.rev (P[r - 1]'(by omega))))):= by
  intro i;dsimp only [γL];split_ifs with hi
  · exact mem_union_left _ (mi2 ⟨i.val,mem_range.mpr hi,rfl⟩)
  · refine mem_union_right _ (mi2 ⟨r - 1 - (i.val - dL)+1,mem_range.mpr (by omega),?_⟩)
    exact (jg (r - 1 - (i.val - dL)) (by omega)).symm
 have hγR_bd:qaI M A_R=univ.image γR:= by
  rw [jaS];ext d;simp only [mem_union,mem_image,mem_univ,true_and];constructor
  · rintro (h1 | h2)
    · obtain ⟨t,ht,rfl⟩:=mi1 h1;have ht':t < dR:=mem_range.mp ht
      refine ⟨⟨t,by omega⟩,?_⟩;dsimp only [γR];simp only [ht',↓reduceDIte]
    · obtain ⟨t,ht,rfl⟩:=(jn d).mp h2
      refine ⟨⟨dR+t,by omega⟩,?_⟩
      dsimp only [γR];have ji:¬ (dR+t < dR):= by omega
      simp only [ji,↓reduceDIte,Nat.add_sub_cancel_left]
  · rintro ⟨i,rfl⟩;dsimp only [γR];split_ifs with hi
    · exact Or.inl (mi2 ⟨i.val,mem_range.mpr hi,rfl⟩)
    · exact Or.inr ((jn _).mpr ⟨i.val - dR,by omega,rfl⟩)
 have hγR_inj:Injective (fun i=>col (γR i)):= by
  intro i j hij;dsimp only [γR] at hij
  split_ifs at hij with hi hj hj
  · have ju:=cA Fin.val (hinj hij);dsimp only at ju;exact Fin.ext (qs w b.val i.val j.val (by omega) (by omega) ju)
  · by_cases hj0:j.val=dR
    · have h0:col (P[j.val - dR]'(by omega))=col (γ a):= by
       have:j.val - dR=0:= by omega
       have h1:col (P[j.val - dR]'(by omega))=col (P[0]'hPne):= by congr 2
       exact h1.trans hP_start
      rw [h0] at hij;have ju:=cA Fin.val (hinj hij);dsimp only at ju;have h1:(b.val+i.val)%w=(b.val+dR)%w:=ju.trans (qac w b.val a.val b.isLt a.isLt).symm
      have:=qs w b.val i.val dR (by omega) jd h1;omega
    · exact ab (show col (P[j.val - dR]'(by omega))∈univ.image (fun k=>col (γ k)) from
       mi2 ⟨_,mv _,hij⟩) (hP_disj (j.val - dR) (by omega) (by omega))
  · by_cases hi0:i.val=dR
    · have h0:col (P[i.val - dR]'(by omega))=col (γ a):= by
       have:i.val - dR=0:= by omega
       have h1:col (P[i.val - dR]'(by omega))=col (P[0]'hPne):= by congr 2
       exact h1.trans hP_start
      rw [h0] at hij;have ju:=cA Fin.val (hinj hij);dsimp only at ju;have h1:(b.val+dR)%w=(b.val+j.val)%w:=(qac w b.val a.val b.isLt a.isLt).trans ju
      have:=qs w b.val dR j.val jd (by omega) h1;omega
    · exact ab (show col (P[i.val - dR]'(by omega))∈univ.image (fun k=>col (γ k)) from
       mi2 ⟨_,mv _,hij.symm⟩) (hP_disj (i.val - dR) (by omega) (by omega))
  · have h1:=jf (i.val - dR) (by omega);have h2:=jf (j.val - dR) (by omega)
    have ju:=cA Fin.val (hP_vinj (h1.trans (hij.trans h2.symm)));dsimp only at ju;ext;omega
 have hγR_cyc:∀ i:Fin wR,col (M.rev (γR i))=col (γR ⟨(i.val+1)%wR,nml (by omega)⟩):= by
  intro i;dsimp only [γR]
  by_cases hi:i.val < dR
  · simp only [hi,↓reduceDIte,hcyc]
    by_cases hil:i.val+1 < dR
    · have hm:(i.val+1)%wR=i.val+1:=nme (by omega)
      simp only [hm,hil,↓reduceDIte]
      refine cA (fun k=>col (γ k)) (Fin.ext ?_)
      dsimp only;rw [qO,Nat.add_assoc]
    · have hi1:i.val+1=dR:= by omega
      have hm:(i.val+1)%wR=dR:= by rw [hi1];exact nme (by dsimp only [wR];omega)
      have ji:¬ (dR < dR):=Nat.lt_irrefl dR;simp only [hm,ji,↓reduceDIte,Nat.sub_self,hP_start]
      refine cA (fun k=>col (γ k)) (Fin.ext ?_)
      dsimp only;rw [qO,Nat.add_assoc,hi1];exact qac w b.val a.val b.isLt a.isLt
  · simp only [hi,↓reduceDIte]
    by_cases hil:i.val+1 < wR
    · have hm:(i.val+1)%wR=i.val+1:=nme hil;have ji:¬ (i.val+1 < dR):= by omega
      simp only [hm,ji,↓reduceDIte];have hch:=hP_chain (i.val - dR) (by omega)
      have jX:P[i.val - dR+1]'(by omega)=P[i.val+1 - dR]'(by omega):= by congr 1;omega
      exact hch.trans (cA col jX)
    · have hi1:i.val+1=wR:= by have:=i.isLt;omega
      have hm:(i.val+1)%wR=0:= by rw [hi1,Nat.mod_self]
      have jbh:0 < dR:=jc;simp only [hm,jbh,↓reduceDIte];have jX:i.val - dR=r - 1:= by omega
      have h1:col (M.rev (P[i.val - dR]'(by omega)))=col (M.rev (P[r - 1]'(by omega))):= by congr 3
      rw [h1,hP_end];exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;exact (nme b.isLt).symm))
 have hγR_mem:∀ i:Fin wR,col (γR i) ∈
  ((Finset.range dR).image (fun t=>col (γ ⟨(b.val+t)%w,nml (by omega)⟩))) ∪
  ((Finset.range (r+1)).image (fun t =>
   if h:t < r then col (P[t]'h) else col (M.rev (P[r - 1]'(by omega))))):= by
  intro i;dsimp only [γR];split_ifs with hi
  · exact mem_union_left _ (mi2 ⟨i.val,mem_range.mpr hi,rfl⟩)
  · refine mem_union_right _ (mi2 ⟨i.val - dR,mem_range.mpr (by omega),?_⟩)
    have hlt:i.val - dR < r:= by omega
    simp only [hlt,↓reduceDIte]
 exact ⟨A_L,A_R,jao,jaw,jay,jaz,jbd,jbf,
  ⟨γL,hγL_bd,hγL_inj,hγL_cyc,hγL_mem⟩,⟨γR,hγR_bd,hγR_inj,hγR_cyc,hγR_mem⟩⟩
open Classical in
lemma qf {c:ℕ} (M:CMap α) (col:α→ Fin c)
 {X:Finset α} (hXD:∀ d∈X,d∈M.D)
 {s t:Fin c} (hst:s≠t)
 (hrel:Relation.EqvGen (fun x y=>∃ d∈X,(col d=x∧col (M.rev d)=y)∨(col d=y∧col (M.rev d)=x)) s t) :
 ∃ (P:List α) (hPne:0 < P.length),
  (∀ p∈P,p∈X∨M.rev p∈X) ∧
  (∀ p∈P,p∈M.D) ∧
  col (P[0]'hPne)=s ∧
  col (M.rev (P[P.length - 1]'(by omega)))=t ∧
  (∀ i:ℕ,(hi:i+1 < P.length)→ col (M.rev (P[i]'(by omega)))=col (P[i+1]'hi)) ∧
  Injective (fun i:Fin (P.length+1) =>
   if h:i.val < P.length then col (P[i.val]'h) else col (M.rev (P[P.length - 1]'(by omega)))):= by
 let R1:Fin c→ Fin c→ Prop:= fun x y=>∃ p∈M.D,(p∈X∨M.rev p∈X)∧col p=x∧col (M.rev p)=y;have ja:∀ x y,R1 x y→ R1 y x:= by
  rintro x y ⟨p,hpD,hpX,h1,h2⟩
  refine ⟨M.rev p,M.rev_mem p hpD,?_,h2,by rw [M.rev_inv p hpD];exact h1⟩
  rw [M.rev_inv p hpD];exact hpX.symm
 have jb:∀ x y,ReflTransGen R1 x y→ ReflTransGen R1 y x:= by
  intro x y h;induction h with
  | refl=>exact ReflTransGen.refl
  | @tail b c _ hstep ih2=>exact rtr (rsg (ja b c hstep)) ih2
 have hrt:ReflTransGen R1 s t:= by
  clear hst
  induction hrel with
  | rel x y hxy =>
   obtain ⟨d,hdX,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩:=hxy
   · exact rsg ⟨d,hXD d hdX,Or.inl hdX,rfl,rfl⟩
   · exact rsg ⟨M.rev d,M.rev_mem d (hXD d hdX),
      Or.inr (by rw [M.rev_inv d (hXD d hdX)];exact hdX),rfl,by rw [M.rev_inv d (hXD d hdX)]⟩
  | refl _=>exact ReflTransGen.refl
  | symm _ _ _ ih=>exact jb _ _ ih
  | trans _ _ _ _ _ ih1 ih2=>exact rtr ih1 ih2
 have jc:∃ (P:List α) (hPne:0 < P.length),
  (∀ p∈P,p∈X∨M.rev p∈X)∧(∀ p∈P,p∈M.D) ∧
  col (P[0]'hPne)=s∧col (M.rev (P[P.length - 1]'(by omega)))=t ∧
  (∀ i:ℕ,(hi:i+1 < P.length)→ col (M.rev (P[i]'(by omega)))=col (P[i+1]'hi)):= by
  clear hrel
  induction hrt with
  | refl=>exact ab rfl hst
  | @tail y z hsy hyz ih =>
   obtain ⟨p,hpD,hpX,hpy,hpz⟩:=hyz
   by_cases hsy_eq:s=y
   · subst hsy_eq
     refine ⟨[p],by simp,fun q hq=> by simp at hq;exact hq ▸ hpX,
      fun q hq=> by simp at hq;exact hq ▸ hpD,hpy,hpz,fun i hi=> by simp at hi⟩
   · obtain ⟨P,hPne,hPX,hPD,hP0,hPend,hPch⟩:=ih hsy_eq
     refine ⟨P ++ [p],by simp,fun q hq=> by
      rcases List.mem_append.mp hq with h1 | h2
      · exact hPX q h1
      · simp at h2;exact h2 ▸ hpX,
      fun q hq=> by
       rcases List.mem_append.mp hq with h1 | h2
       · exact hPD q h1
       · simp at h2;exact h2 ▸ hpD,?_,?_,?_⟩
     · rw [List.getElem_append_left hPne];exact hP0
     · have jd:(P ++ [p]).length - 1=P.length:= by simp
       have heq:(P ++ [p])[(P ++ [p]).length - 1]'(by simp)=p:= by
        simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel];rw [List.getElem_append_right (le_refl _)];simp
       rw [heq];exact hpz
     · intro i hi;simp only [List.length_append,List.length_singleton] at hi
       by_cases hil:i+1 < P.length
       · rw [List.getElem_append_left (by omega),List.getElem_append_left hil];exact hPch i hil
       · have je:i=P.length - 1:= by omega
         have jf:i+1=P.length:= by omega
         rw [List.getElem_append_left (by omega),List.getElem_append_right (by omega)]
         simp only [jf,Nat.sub_self,List.getElem_cons_zero];have jg:(P[i]'(by omega))=P[P.length - 1]'(by omega):= by congr 1
         rw [jg,hPend,hpy]
 have jh:∀ n:ℕ,∀ (P:List α),P.length=n→ ∀ (hPne:0 < P.length),
  (∀ p∈P,p∈X∨M.rev p∈X)→ (∀ p∈P,p∈M.D) →
  col (P[0]'hPne)=s→ col (M.rev (P[P.length - 1]'(by omega)))=t →
  (∀ i:ℕ,(hi:i+1 < P.length)→ col (M.rev (P[i]'(by omega)))=col (P[i+1]'hi)) →
  ∃ (Q:List α) (jl:0 < Q.length),
   (∀ p∈Q,p∈X∨M.rev p∈X)∧(∀ p∈Q,p∈M.D) ∧
   col (Q[0]'jl)=s∧col (M.rev (Q[Q.length - 1]'(by omega)))=t ∧
   (∀ i:ℕ,(hi:i+1 < Q.length)→ col (M.rev (Q[i]'(by omega)))=col (Q[i+1]'hi)) ∧
   Injective (fun i:Fin (Q.length+1) =>
    if h:i.val < Q.length then col (Q[i.val]'h) else col (M.rev (Q[Q.length - 1]'(by omega)))):= by
  intro n;induction n using Nat.strong_induction_on with
  | ind n ih =>
   intro P hn hPne hPX hPD hP0 hPend hPch;let vP:Fin (P.length+1)→ Fin c:= fun i =>
    if h:i.val < P.length then col (P[i.val]'h) else col (M.rev (P[P.length - 1]'(by omega)))
   by_cases hinj:Injective vP
   · exact ⟨P,hPne,hPX,hPD,hP0,hPend,hPch,hinj⟩
   · simp only [Injective] at hinj;push Not at hinj;obtain ⟨i,j,hij_eq,hij_ne⟩:=hinj;have ji:∃ a b:Fin (P.length+1),a.val < b.val∧vP a=vP b:= by
      by_cases h:i.val < j.val
      · exact ⟨i,j,h,hij_eq⟩
      · exact ⟨j,i,by have:=Fin.ext_iff.not.mp hij_ne;omega,hij_eq.symm⟩
     obtain ⟨a,b,hab,hvab⟩:=ji;let Q:=P.take a.val ++ P.drop b.val;have jj:Q.length=a.val+(P.length - b.val):= by
      dsimp only [Q];rw [List.length_append,List.length_take,List.length_drop];have:=a.isLt;have:=b.isLt;omega
     have jk:Q.length < n:= by rw [jj,← hn];omega
     have jl:0 < Q.length:= by
      by_contra h0
      have ha0:a.val=0:= by omega
      have hbl:b.val=P.length:= by have:=b.isLt;omega
      have hva:vP a=s:= by dsimp only [vP];simp only [ha0,hPne,↓reduceDIte];exact hP0
      have hvb:vP b=t:= by dsimp only [vP];simp only [hbl,lt_irrefl,↓reduceDIte];exact hPend
      exact hst (hva.symm.trans (hvab.trans hvb))
     have jm:∀ q∈Q,q∈P:= fun q hq=> by
      rcases List.mem_append.mp hq with h1 | h2
      · exact List.mem_of_mem_take h1
      · exact List.mem_of_mem_drop h2
     have jn:∀ (k:ℕ) (hk:k < Q.length),
      Q[k]'hk=if h:k < a.val then P[k]'(by omega) else P[b.val+(k - a.val)]'(by omega):= by
      intro k hk;dsimp only [Q];have jo:(P.take a.val).length=a.val:= by rw [List.length_take];omega
      split_ifs with hka
      · rw [List.getElem_append_left (by omega),List.getElem_take]
      · rw [List.getElem_append_right (by omega),List.getElem_drop];congr 1;omega
     have hQ0:col (Q[0]'jl)=s:= by
      rw [jn 0 jl];split_ifs with ha0
      · exact hP0
      · have ha0':a.val=0:= by omega
        have jq:b.val < P.length:= by omega
        simp only [Nat.zero_sub,Nat.add_zero];have hva:vP a=s:= by dsimp only [vP];simp only [ha0',hPne,↓reduceDIte];exact hP0
        have hvb:vP b=col (P[b.val]'jq):= by dsimp only [vP];simp only [jq,↓reduceDIte]
        exact hvb.symm.trans (hvab.symm.trans hva)
     have jr:col (M.rev (Q[Q.length - 1]'(by omega)))=t:= by
      rw [jn (Q.length - 1) (by omega)];split_ifs with hlt
      · have hbl:b.val=P.length:= by have:=b.isLt;omega
        have js:Q.length - 1=a.val - 1:= by omega
        have jt:0 < a.val:= by omega
        have hva:vP a=col (M.rev (P[a.val - 1]'(by omega))):= by
         have hch:=hPch (a.val - 1) (by omega)
         dsimp only [vP];have ju:a.val < P.length:= by omega
         simp only [ju,↓reduceDIte];have jg:P[a.val - 1+1]'(by omega)=P[a.val]'ju:= by congr 1;omega
         exact (cA col jg).symm.trans hch.symm
        have hvb:vP b=t:= by dsimp only [vP];simp only [hbl,lt_irrefl,↓reduceDIte];exact hPend
        have jg:P[Q.length - 1]'(by omega)=P[a.val - 1]'(by omega):= by congr 1
        rw [jg];exact hva.symm.trans (hvab.trans hvb)
      · have jd:b.val+(Q.length - 1 - a.val)=P.length - 1:= by omega
        have jg:P[b.val+(Q.length - 1 - a.val)]'(by omega)=P[P.length - 1]'(by omega):= by congr 1
        rw [jg];exact hPend
     have jv:∀ k:ℕ,(hk:k+1 < Q.length)→ col (M.rev (Q[k]'(by omega)))=col (Q[k+1]'hk):= by
      intro k hk;rw [jn k (by omega),jn (k+1) hk]
      split_ifs with h1 h2 h2
      · exact hPch k (by omega)
      · have hka:k+1=a.val:= by omega
        have jw:b.val < P.length:= by omega
        have hch:=hPch k (by omega)
        have hva:vP a=col (P[k+1]'(by omega)):= by
         dsimp only [vP];have ju:a.val < P.length:= by omega
         simp only [ju,↓reduceDIte];exact cA col (by congr 1;omega)
        have hvb:vP b=col (P[b.val+(k+1 - a.val)]'(by omega)):= by
         dsimp only [vP];simp only [jw,↓reduceDIte];exact cA col (by congr 1;omega)
        exact hch.trans (hva.symm.trans (hvab.trans hvb))
      · omega
      · have hch:=hPch (b.val+(k - a.val)) (by omega)
        have jg:P[b.val+(k - a.val)+1]'(by omega)=P[b.val+(k+1 - a.val)]'(by omega):= by congr 1;omega
        exact hch.trans (cA col jg)
     exact ih Q.length jk Q rfl jl (fun q hq=>hPX q (jm q hq)) (fun q hq=>hPD q (jm q hq)) hQ0 jr jv
 obtain ⟨P,hPne,hPX,hPD,hP0,hPend,hPch⟩:=jc;exact jh P.length P rfl hPne hPX hPD hP0 hPend hPch
open Classical in
lemma qS {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hg:M.qbJ)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 {A:Finset (Finset α)} (hAsub:A⊆M.qbL) (hAcne:(M.qbL \ A).Nonempty)
 {w:ℕ} (hw3:3≤ w) (γ:Fin w→ α)
 (hbd:qaI M A=univ.image γ)
 (hinj:Injective (fun i=>col (γ i)))
 (hcyc:∀ i:Fin w,col (M.rev (γ i))=col (γ ⟨(i.val+1)%w,nml (by omega)⟩))
 (X:Finset α) (hXsub:X⊆A.biUnion id) :
 qah w (fun i j =>
  Relation.EqvGen (fun x y=>∃ d∈X,(col d=x∧col (M.rev d)=y)∨(col d=y∧col (M.rev d)=x))
   (col (γ i)) (col (γ j))):= by
 let R:Fin c→ Fin c→ Prop :=
  Relation.EqvGen (fun x y=>∃ d∈X,(col d=x∧col (M.rev d)=y)∨(col d=y∧col (M.rev d)=x))
 have ja:Equivalence R:=Relation.EqvGen.is_equivalence _;have hXD:∀ d∈X,d∈M.D:= fun d hd=>((qT M hAsub d).mp (hXsub hd)).1;intro a b c_i d hab hbc hcd hac hbd_r
 by_contra hab_no
 have jb:¬ R (col (γ a)) (col (γ d)):= fun h=>hab_no (ja.trans h (ja.symm hbd_r));have jc:col (γ a)≠col (γ c_i):= fun h=> by
  have:=hinj h;have:=cA Fin.val this;omega
 obtain ⟨P,hPne,hPX,hPD,hP0,hPend,hPch,hPvinj⟩ :=
  qf M col hXD jc hac
 let r:=P.length;let vP:Fin (r+1)→ Fin c:= fun t =>
  if h:t.val < r then col (P[t.val]'h) else col (M.rev (P[r - 1]'(by omega)))
 have jd:∀ (t:ℕ) (ht:t < r),vP ⟨t,by omega⟩=col (P[t]'ht):= fun t ht=> by
  dsimp only [vP];simp only [ht,↓reduceDIte]
 have je:∀ (t:ℕ) (ht:t < r),col (M.rev (P[t]'ht))=vP ⟨t+1,by omega⟩:= by
  intro t ht;by_cases hlt:t+1 < r
  · rw [jd (t+1) hlt];exact hPch t hlt
  · have jf:t=r - 1:= by omega
    have jg:¬ (t+1 < r):= by omega
    dsimp only [vP];simp only [jg,↓reduceDIte];exact cA (fun x=>col (M.rev x)) (by congr 1)
 have jh:∀ t:Fin (r+1),R (col (γ a)) (vP t):= by
  intro ⟨t,ht⟩
  induction t with
  | zero=>rw [jd 0 hPne,hP0];exact ja.refl _
  | succ s ihs =>
   have ji:=ihs (by omega)
   have jj:s < r:= by omega
   have jk:R (vP ⟨s,by omega⟩) (vP ⟨s+1,ht⟩):= by
    rw [jd s jj,← je s jj]
    rcases hPX (P[s]'jj) (List.getElem_mem jj) with h1 | h2
    · exact Relation.EqvGen.rel _ _ ⟨P[s]'jj,h1,Or.inl ⟨rfl,rfl⟩⟩
    · exact Relation.EqvGen.rel _ _ ⟨M.rev (P[s]'jj),h2,Or.inr ⟨rfl,by rw [M.rev_inv _ (hPD _ (List.getElem_mem jj))]⟩⟩
   exact ja.trans ji jk
 let inArc1:Fin c→ Prop:= fun x=>∃ i:Fin w,(d.val < i.val∨i.val < b.val)∧col (γ i)=x;let inArc2:Fin c→ Prop:= fun x=>∃ i:Fin w,(b.val < i.val∧i.val < d.val)∧col (γ i)=x;let S1_idx:Finset (Fin (r+1)):=univ.filter (fun t=>inArc1 (vP t));have jl:S1_idx.Nonempty:=⟨⟨0,by omega⟩,mf2 ⟨mv _,
  ⟨a,Or.inr hab,by rw [jd 0 hPne,hP0]⟩⟩⟩
 let t1:Fin (r+1):=S1_idx.max' jl;have jm:inArc1 (vP t1):=(mf1 (max'_mem S1_idx jl)).2;have jn:∀ t:Fin (r+1),t1.val < t.val→ ¬ inArc1 (vP t):= by
  intro t ht h1;have hle:=Finset.le_max' S1_idx t (mf2 ⟨mv _,h1⟩);exact ab hle (not_le.mpr ht)
 let S2_idx:Finset (Fin (r+1)):=univ.filter (fun t=>t1.val < t.val∧inArc2 (vP t));have jo:inArc2 (vP ⟨r,by omega⟩):=⟨c_i,⟨hbc,hcd⟩,by
  have jg:¬ (r < r):= by omega
  dsimp only [vP];simp only [jg,↓reduceDIte];exact hPend.symm⟩
 have jp:t1.val < r:= by
  by_contra hge
  have heq:t1=⟨r,by omega⟩:=Fin.ext (by dsimp only;have:=t1.isLt;omega)
  rw [heq] at jm;obtain ⟨i1,hi1,hc1⟩:=jm;obtain ⟨i2,hi2,hc2⟩:=jo
  have:=cA Fin.val (hinj (hc1.trans hc2.symm));omega
 have jq:S2_idx.Nonempty:=⟨⟨r,by omega⟩,mf2 ⟨mv _,jp,jo⟩⟩
 let t2:Fin (r+1):=S2_idx.min' jq;have jr:=(mf1 (min'_mem S2_idx jq)).2;have js:t1.val < t2.val:=jr.1;have jt:inArc2 (vP t2):=jr.2;have ju:∀ t:Fin (r+1),t1.val < t.val→ t.val < t2.val→ ¬ inArc2 (vP t):= by
  intro t h1 h2 h2i;have hle:=min'_le S2_idx t (mf2 ⟨mv _,h1,h2i⟩);exact ab hle (not_le.mpr h2)
 obtain ⟨a',ha'arc,ha'eq⟩:=jm;obtain ⟨c',hc'arc,hc'eq⟩:=jt;let P':List α:=(P.drop t1.val).take (t2.val - t1.val);have jv:P'.length=t2.val - t1.val:= by
  dsimp only [P'];rw [List.length_take,List.length_drop];have:=t2.isLt;omega
 have jw:0 < P'.length:= by rw [jv];omega
 have jx:∀ (k:ℕ) (hk:k < P'.length),P'[k]'hk=P[t1.val+k]'(by have:=t2.isLt;omega):= by
  intro k hk;dsimp only [P'];rw [List.getElem_take,List.getElem_drop]
 have jy:∀ k:ℕ,1≤ k→ (hk:k < P'.length)→ col (P'[k]'hk)∉univ.image (fun i=>col (γ i)):= by
  intro k hk1 hk hm;obtain ⟨j,_,hj⟩:=mi1 hm;rw [jx k hk] at hj;have jz:vP ⟨t1.val+k,by have:=t2.isLt;omega⟩=col (γ j):=(jd _ _).trans hj.symm
  have jA:j≠b:= fun h=> by
   subst h;exact hab_no (jz ▸ jh ⟨t1.val+k,by have:=t2.isLt;omega⟩)
  have jB:j≠d:= fun h=> by
   subst h;exact jb (jz ▸ jh ⟨t1.val+k,by have:=t2.isLt;omega⟩)
  have hjb:j.val≠b.val:= fun h=>jA (Fin.ext h);have hjd:j.val≠d.val:= fun h=>jB (Fin.ext h)
  by_cases h1:d.val < j.val∨j.val < b.val
  · exact jn ⟨t1.val+k,by have:=t2.isLt;omega⟩ (by dsimp only;omega) ⟨j,h1,jz.symm⟩
  · exact ju ⟨t1.val+k,by have:=t2.isLt;omega⟩ (by dsimp only;omega) (by dsimp only;omega) ⟨j,by omega,jz.symm⟩
 have jC:∀ p∈P',p∈A.biUnion id∧M.rev p∈A.biUnion id:= by
  intro p hp;obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.mp hp;rw [jx k hk];have jD:P[t1.val+k]'(by have:=t2.isLt;omega)∈P:=List.getElem_mem _
  have hpD:P[t1.val+k]'(by have:=t2.isLt;omega)∈M.D:=hPD _ jD
  have jE:∀ q∈M.D,col q=col (P[t1.val+k]'(by have:=t2.isLt;omega)) →
   col (M.rev q)=col (M.rev (P[t1.val+k]'(by have:=t2.isLt;omega))) →
   q∉qaI M A:= by
   intro q _ hcq hcrq jau;rw [hbd] at jau;obtain ⟨j,_,rfl⟩:=mi1 jau;have jF:k=0→ False:= by
    intro hk0;subst hk0;have jG:j=a':=hinj (hcq.trans ((jd t1.val (by omega)).symm.trans ha'eq.symm))
    subst j
    by_cases hlen1:P'.length=1
    · have jH:t2.val=t1.val+1:= by omega
      have jI:(⟨t1.val+1,by omega⟩:Fin (r+1))=t2:=Fin.ext jH.symm
      have jJ:P[t1.val+0]'(by have:=t2.isLt;omega)=P[t1.val]'(by have:=t2.isLt;omega):= by congr 1
      have jK:col (M.rev (γ a'))=col (γ c'):= by
       rw [hcrq,jJ,je t1.val (by omega),jI,← hc'eq]
      rw [hcyc] at jK;have jL:=cA Fin.val (hinj jK);dsimp only at jL;rw [qar w a'.val 1 a'.isLt (by omega)] at jL
      have:=a'.isLt;have:=b.isLt;have:=c'.isLt;have:=d.isLt;split_ifs at jL <;> omega
    · have jJ:P[t1.val+0]'(by have:=t2.isLt;omega)=P[t1.val]'(by have:=t2.isLt;omega):= by congr 1
      have jK:col (M.rev (γ a'))=col (P'[1]'(by omega)):= by
       rw [hcrq,jJ,jx 1 (by omega),hPch t1.val (by omega)]
      rw [hcyc] at jK;exact jy 1 (le_refl 1) (by omega) (show col (P'[1]'(by omega))∈univ.image (fun i=>col (γ i)) from
       mi2 ⟨_,mv _,jK⟩)
   by_cases hk0:k=0
   · exact jF hk0
   · exact jy k (by omega) hk (show col (P'[k]'hk)∈univ.image (fun i=>col (γ i)) from
      mi2 ⟨j,mv _,by rw [jx k hk];exact hcq⟩)
  rcases hPX _ jD with h1 | h2
  · have jM:P[t1.val+k]'(by have:=t2.isLt;omega)∈A.biUnion id:=hXsub h1
    refine ⟨jM,?_⟩
    by_contra jg
    exact jE _ hpD rfl rfl (mf2 ⟨jM,jg⟩)
  · have jN:M.rev (P[t1.val+k]'(by have:=t2.isLt;omega))∈A.biUnion id:=hXsub h2
    refine ⟨?_,jN⟩
    by_contra jg
    have jO:M.rev (P[t1.val+k]'(by have:=t2.isLt;omega))∈qaI M A :=
     mf2 ⟨jN,by rw [M.rev_inv _ hpD];exact jg⟩
    rw [hbd] at jO;obtain ⟨j,_,hj⟩:=mi1 jO
    by_cases hk_last:k+1=P'.length
    · have jI:(⟨t1.val+k+1,by omega⟩:Fin (r+1))=t2:=Fin.ext (by dsimp only;omega)
      have hjc:col (γ j)=col (γ c'):= by rw [hj,je (t1.val+k) (by omega),jI,← hc'eq]
      have jG:j=c':=hinj hjc;subst j
      by_cases hk0:k=0
      · subst hk0;have jJ:P[t1.val+0]'(by have:=t2.isLt;omega)=P[t1.val]'(by have:=t2.isLt;omega):= by congr 1
        have jK:col (M.rev (γ c'))=col (γ a'):= by
         rw [hj,M.rev_inv _ hpD,jJ,← jd t1.val (by omega),← ha'eq]
        rw [hcyc] at jK;have jL:=cA Fin.val (hinj jK);dsimp only at jL;rw [qar w c'.val 1 c'.isLt (by omega)] at jL
        have:=a'.isLt;have:=b.isLt;have:=c'.isLt;have:=d.isLt;split_ifs at jL <;> omega
      · have jK:col (M.rev (γ c'))=col (P'[k]'(by omega)):= by
         rw [hj,M.rev_inv _ hpD,jx k hk]
        rw [hcyc] at jK;exact jy k (by omega) hk (show col (P'[k]'hk)∈univ.image (fun i=>col (γ i)) from
         mi2 ⟨_,mv _,jK⟩)
    · have jK:col (γ j)=col (P'[k+1]'(by omega)):= by
       rw [hj,jx (k+1) (by omega)]
       have hch:=hPch (t1.val+k) (by have:=t2.isLt;omega)
       have jP:P[t1.val+k+1]'(by have:=t2.isLt;omega)=P[t1.val+(k+1)]'(by have:=t2.isLt;omega):= by congr 1
       exact hch.trans (cA col jP)
      exact jy (k+1) (by omega) (by omega) (show col (P'[k+1]'(by omega))∈univ.image (fun i=>col (γ i)) from
       mi2 ⟨j,mv _,jK⟩)
 have jQ:col (P'[0]'jw)=col (γ a'):= by
  rw [jx 0 jw];have jP:P[t1.val+0]'(by have:=t2.isLt;omega)=P[t1.val]'jp:= by congr 1
  rw [jP,← jd t1.val jp,ha'eq]
 have jR:col (M.rev (P'[P'.length - 1]'(by omega)))=col (γ c'):= by
  rw [jx (P'.length - 1) (by omega),je (t1.val+(P'.length - 1)) (by omega)]
  have jI:(⟨t1.val+(P'.length - 1)+1,by omega⟩:Fin (r+1))=t2:=Fin.ext (by dsimp only;omega)
  rw [jI,← hc'eq]
 have jS:∀ k:ℕ,(hk:k+1 < P'.length)→ col (M.rev (P'[k]'(by omega)))=col (P'[k+1]'hk):= by
  intro k hk;rw [jx k (by omega),jx (k+1) hk]
  have hch:=hPch (t1.val+k) (by have:=t2.isLt;omega)
  have jP:P[t1.val+k+1]'(by have:=t2.isLt;omega)=P[t1.val+(k+1)]'(by have:=t2.isLt;omega):= by congr 1
  exact hch.trans (cA col jP)
 have jT:Injective (fun k:Fin (P'.length+1) =>
  if h:k.val < P'.length then col (P'[k.val]'h) else col (M.rev (P'[P'.length - 1]'(by omega)))):= by
  intro i j hij;dsimp only at hij;have jU:∀ k:Fin (P'.length+1),
   (if h:k.val < P'.length then col (P'[k.val]'h) else col (M.rev (P'[P'.length - 1]'(by omega)))) =
   vP ⟨t1.val+k.val,by have:=k.isLt;have:=t2.isLt;omega⟩:= by
   intro k;split_ifs with hk
   · rw [jx k.val hk,← jd (t1.val+k.val) (by omega)]
   · have jV:k.val=P'.length:= by have:=k.isLt;omega
     rw [jx (P'.length - 1) (by omega),je (t1.val+(P'.length - 1)) (by omega)]
     congr 1;ext;dsimp only;omega
  rw [jU i,jU j] at hij;have jL:=cA Fin.val (hPvinj hij);dsimp only at jL;ext;omega
 have jW:a'≠c':= fun h=> by
  have hv:=cA Fin.val h;omega
 have jX:3≤ (c'.val+w - a'.val)%w+P'.length:= by
  rw [qas w a'.val c'.val a'.isLt c'.isLt]
  have:=a'.isLt;have:=b.isLt;have:=c'.isLt;have:=d.isLt;split_ifs <;> omega
 have jY:3≤ (a'.val+w - c'.val)%w+P'.length:= by
  rw [qas w c'.val a'.val c'.isLt a'.isLt]
  have:=a'.isLt;have:=b.isLt;have:=c'.isLt;have:=d.isLt;split_ifs <;> omega
 obtain ⟨A_L,A_R,hALsub,hARsub,hALR_disj,hALR_un,_,_,
  ⟨γL,hγL_bd,_,hγL_cyc,hγL_mem⟩,⟨γR,hγR_bd,_,hγR_cyc,hγR_mem⟩⟩ :=
  qW M col hg horb hAsub hAcne hw3 γ hbd hinj hcyc a' c' jW P' jw
   jC jQ jR jS jT jy jX jY
 have jZ:A_L⊆M.qbL:=hALsub.trans hAsub;have jaa:A_R⊆M.qbL:=hARsub.trans hAsub;let vAL:Fin c→ Prop:= fun x=>∃ q∈A_L.biUnion id,col q=x;let vAR:Fin c→ Prop:= fun x=>∃ q∈A_R.biUnion id,col q=x;have jab:∀ x:Fin c,vAL x→ vAR x→ R (col (γ a)) x:= by
  intro x h1 h2;have jac:A_R⊆M.qbL \ A_L:= fun F hF =>
   ms2 ⟨jaa hF,fun h=>disjoint_left.mp hALR_disj h hF⟩
  have jad:A_L⊆M.qbL \ A_R:= fun F hF =>
   ms2 ⟨jZ hF,fun h=>disjoint_left.mp hALR_disj hF h⟩
  obtain ⟨dL1,hdL1,hcL1⟩:=qp M col horb jZ h1
   (by obtain ⟨q,hq,hcq⟩:=h2;exact ⟨q,biUnion_subset_biUnion_of_subset_left id jac hq,hcq⟩)
  obtain ⟨dR1,hdR1,hcR1⟩:=qp M col horb jaa h2
   (by obtain ⟨q,hq,hcq⟩:=h1;exact ⟨q,biUnion_subset_biUnion_of_subset_left id jad hq,hcq⟩)
  rw [hγL_bd] at hdL1;obtain ⟨iL,_,rfl⟩:=mi1 hdL1;rw [hγR_bd] at hdR1;obtain ⟨iR,_,rfl⟩:=mi1 hdR1;have hmL:=hγL_mem iL;have hmR:=hγR_mem iR;rw [hcL1] at hmL;rw [hcR1] at hmR;have jae:∀ z∈(Finset.range (P'.length+1)).image (fun t =>
   if h:t < P'.length then col (P'[t]'h) else col (M.rev (P'[P'.length - 1]'(by omega)))),
   R (col (γ a)) z:= by
   intro z hz;obtain ⟨t,ht,rfl⟩:=mi1 hz;have ht':=mem_range.mp ht
   split_ifs with hlt
   · rw [jx t hlt,← jd (t1.val+t) (by have:=t2.isLt;omega)];exact jh _
   · rw [jx (P'.length - 1) (by omega),je (t1.val+(P'.length - 1)) (by omega)]
     exact jh _
  rcases mu1 hmL with hL1 | hL2
  · rcases mu1 hmR with hR1 | hR2
    · obtain ⟨tL,htL,hcL⟩:=mi1 hL1;obtain ⟨tR,htR,hcR⟩:=mi1 hR1;have jL:=cA Fin.val (hinj (hcL.trans hcR.symm));dsimp only at jL;have htL':=mem_range.mp htL;have htR':=mem_range.mp htR;have jah:(c'.val+w - a'.val)%w+(a'.val+w - c'.val)%w=w :=
       qM w a'.val c'.val a'.isLt c'.isLt (fun h=>jW (Fin.ext h))
      have jai:(a'.val+(c'.val+w - a'.val)%w)%w=c'.val:=qac w a'.val c'.val a'.isLt c'.isLt;have h1:(a'.val+tL)%w=(a'.val+((c'.val+w - a'.val)%w+tR))%w:= by
       calc (a'.val+tL)%w=(c'.val+tR)%w:=jL
        _=((a'.val+(c'.val+w - a'.val)%w)%w+tR)%w:= by rw [jai]
        _=(a'.val+(c'.val+w - a'.val)%w+tR)%w:=qO w _ tR
        _=(a'.val+((c'.val+w - a'.val)%w+tR))%w:= by rw [Nat.add_assoc]
      have:=qs w a'.val tL ((c'.val+w - a'.val)%w+tR) (by omega) (by omega) h1
      omega
    · exact jae x hR2
  · exact jae x hL2
 have jaj:vAL (col (γ b)):= by
  have jak:γ b∈qaI M A:= by rw [hbd];exact mi2 ⟨b,mv _,rfl⟩
  have jal:γ b∈A.biUnion id:=(mf1 jak).1;rw [← hALR_un,union_biUnion] at jal
  rcases mu1 jal with hL | hR
  · exact ⟨γ b,hL,rfl⟩
  · exfalso
    have jam:γ b∈qaI M A_R:=mf2 ⟨hR,fun hm =>
     (mf1 jak).2 ((qT M hAsub _).mpr
      ⟨((qT M jaa _).mp hm).1,hARsub ((qT M jaa _).mp hm).2⟩)⟩
    rw [hγR_bd] at jam;obtain ⟨i,_,hi⟩:=mi1 jam;have hmR:=hγR_mem i;rw [hi] at hmR
    rcases mu1 hmR with hR1 | hR2
    · obtain ⟨tR,htR,hcR⟩:=mi1 hR1;have jL:=cA Fin.val (hinj hcR);dsimp only at jL;have htR':=mem_range.mp htR;rw [qas w c'.val a'.val c'.isLt a'.isLt] at htR';have h1:(c'.val+tR)%w=(c'.val+(b.val+w - c'.val)%w)%w :=
       jL.trans (qac w c'.val b.val c'.isLt b.isLt).symm
      have h2:=qs w c'.val tR ((b.val+w - c'.val)%w)
       (by have:=a'.isLt;have:=c'.isLt;split_ifs at htR' <;> omega) (nml (by omega)) h1
      rw [qas w c'.val b.val c'.isLt b.isLt] at h2
      have:=a'.isLt;have:=b.isLt;have:=c'.isLt;have:=d.isLt
      split_ifs at htR' h2 <;> omega
    · obtain ⟨t,ht,hct⟩:=mi1 hR2;have ht':=mem_range.mp ht;have jan:R (col (γ a)) (col (γ b)):= by
       rw [← hct];split_ifs with hlt
       · rw [jx t hlt,← jd (t1.val+t) (by have:=t2.isLt;omega)];exact jh _
       · rw [jx (P'.length - 1) (by omega),je (t1.val+(P'.length - 1)) (by omega)];exact jh _
      exact hab_no jan
 have jao:vAR (col (γ d)):= by
  have jap:γ d∈qaI M A:= by rw [hbd];exact mi2 ⟨d,mv _,rfl⟩
  have jaq:γ d∈A.biUnion id:=(mf1 jap).1;rw [← hALR_un,union_biUnion] at jaq
  rcases mu1 jaq with hL | hR
  · exfalso
    have jar:γ d∈qaI M A_L:=mf2 ⟨hL,fun hm =>
     (mf1 jap).2 ((qT M hAsub _).mpr
      ⟨((qT M jZ _).mp hm).1,hALsub ((qT M jZ _).mp hm).2⟩)⟩
    rw [hγL_bd] at jar;obtain ⟨i,_,hi⟩:=mi1 jar;have hmL:=hγL_mem i;rw [hi] at hmL
    rcases mu1 hmL with hL1 | hL2
    · obtain ⟨tL,htL,hcL⟩:=mi1 hL1;have jL:=cA Fin.val (hinj hcL);dsimp only at jL;have htL':=mem_range.mp htL;rw [qas w a'.val c'.val a'.isLt c'.isLt] at htL';have h1:(a'.val+tL)%w=(a'.val+(d.val+w - a'.val)%w)%w :=
       jL.trans (qac w a'.val d.val a'.isLt d.isLt).symm
      have h2:=qs w a'.val tL ((d.val+w - a'.val)%w)
       (by have:=a'.isLt;have:=c'.isLt;split_ifs at htL' <;> omega) (nml (by omega)) h1
      rw [qas w a'.val d.val a'.isLt d.isLt] at h2
      have:=a'.isLt;have:=b.isLt;have:=c'.isLt;have:=d.isLt
      split_ifs at htL' h2 <;> omega
    · obtain ⟨t,ht,hct⟩:=mi1 hL2;have ht':=mem_range.mp ht;have jas:R (col (γ a)) (col (γ d)):= by
       rw [← hct];split_ifs with hlt
       · rw [jx t hlt,← jd (t1.val+t) (by have:=t2.isLt;omega)];exact jh _
       · rw [jx (P'.length - 1) (by omega),je (t1.val+(P'.length - 1)) (by omega)];exact jh _
      exact jb jas
  · exact ⟨γ d,hR,rfl⟩
 have jat:∀ q∈A_L.biUnion id,vAL (col q)∧vAL (col (M.rev q)):= by
  intro q hq;refine ⟨⟨q,hq,rfl⟩,?_⟩
  by_cases hrq:M.rev q∈A_L.biUnion id
  · exact ⟨M.rev q,hrq,rfl⟩
  · have jau:q∈qaI M A_L:=mf2 ⟨hq,hrq⟩;rw [hγL_bd] at jau;obtain ⟨i,_,rfl⟩:=mi1 jau;rw [hγL_cyc i];have jK:γL ⟨(i.val+1)%((c'.val+w - a'.val)%w+P'.length),nml (by omega)⟩∈qaI M A_L:= by
     rw [hγL_bd];exact mi2 ⟨_,mv _,rfl⟩
    exact ⟨_,(mf1 jK).1,rfl⟩
 have jav:∀ q∈A_R.biUnion id,vAR (col q)∧vAR (col (M.rev q)):= by
  intro q hq;refine ⟨⟨q,hq,rfl⟩,?_⟩
  by_cases hrq:M.rev q∈A_R.biUnion id
  · exact ⟨M.rev q,hrq,rfl⟩
  · have jau:q∈qaI M A_R:=mf2 ⟨hq,hrq⟩;rw [hγR_bd] at jau;obtain ⟨i,_,rfl⟩:=mi1 jau;rw [hγR_cyc i];have jK:γR ⟨(i.val+1)%((a'.val+w - c'.val)%w+P'.length),nml (by omega)⟩∈qaI M A_R:= by
     rw [hγR_bd];exact mi2 ⟨_,mv _,rfl⟩
    exact ⟨_,(mf1 jK).1,rfl⟩
 have jaw:∀ x y,R (col (γ b)) x→ (∃ q∈X,(col q=x∧col (M.rev q)=y)∨(col q=y∧col (M.rev q)=x)) →
  (vAL x↔vAL y):= by
  intro x y hbx ⟨q,hqX,hxy⟩;have hqA:q∈A.biUnion id:=hXsub hqX;rw [← hALR_un,union_biUnion] at hqA
  rcases mu1 hqA with hqL | hqR
  · have jax:=jat q hqL
    rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨fun _=>jax.2,fun _=>jax.1⟩
    · exact ⟨fun _=>jax.1,fun _=>jax.2⟩
  · have jax:=jav q hqR;have hby:R (col (γ b)) y:=ja.trans hbx (Relation.EqvGen.rel x y ⟨q,hqX,hxy⟩);have hnx:¬ vAL x:= fun hxL =>
     hab_no (ja.trans (jab x hxL (by rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exact jax.1;exact jax.2)) (ja.symm hbx))
    have hny:¬ vAL y:= fun hyL =>
     hab_no (ja.trans (jab y hyL (by rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exact jax.2;exact jax.1)) (ja.symm hby))
    exact ⟨fun h=>ab h hnx,fun h=>ab h hny⟩
 have jay:∀ x y,R x y→ (R (col (γ b)) x→ (vAL x↔vAL y)):= by
  intro x y hxy;induction hxy with
  | rel u v huv=>intro hbu;exact jaw u v hbu huv
  | refl _=>intro _;exact Iff.rfl
  | symm u v huv ih=>intro hbv;exact (ih (ja.trans hbv (ja.symm huv))).symm
  | trans u v z huv hvz ih1 ih2=>intro hbu;exact (ih1 hbu).trans (ih2 (ja.trans hbu huv))
 have jaz:vAL (col (γ d)):=(jay (col (γ b)) (col (γ d)) hbd_r (ja.refl _)).mp jaj;exact jb (jab (col (γ d)) jaz jao)
open Classical in
def qan {c:ℕ} (M:CMap α) (col:α→ Fin c) (B:ℕ) (A:Finset (Finset α)):Prop :=
 A⊆M.qbL∧A.Nonempty∧(M.qbL \ A).Nonempty ∧
 ∃ (w:ℕ) (γ:Fin w→ α),
  3≤ w∧w≤ B ∧
  qaI M A=univ.image γ ∧
  Injective (fun i=>col (γ i)) ∧
  ∀ i:Fin w,col (M.rev (γ i))=col (γ ⟨(i.val+1)%w,nml (Nat.zero_lt_of_lt i.isLt)⟩)
open Classical in
lemma ql {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hsimp:M.qbD)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 {d₁ d₂:α} (hd1:d₁∈M.D) (hd2:d₂∈M.D)
 (h1:col d₁=col d₂) (h2:col (M.rev d₁)=col (M.rev d₂)) :
 d₁=d₂:= by
 have hr1:qaD M.rot d₁ d₂:=(horb d₁ hd1 d₂ hd2).mpr h1;have hr2:qaD M.rot (M.rev d₁) (M.rev d₂):=(horb _ (M.rev_mem d₁ hd1) _ (M.rev_mem d₂ hd2)).mpr h2;exact hsimp.2 d₁ hd1 d₂ hd2 hr1 hr2
open Classical in
lemma qH {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hsimp:M.qbD)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 {d:α} (hd:d∈M.D):col d≠col (M.rev d):= fun h =>
 hsimp.1 d hd ((horb d hd (M.rev d) (M.rev_mem d hd)).mpr h)
open Classical in
lemma qam {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hsimp:M.qbD)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 (htri:∀ d∈M.D,M.face (M.face (M.face d))=d∧(qau M.D M.face d).card=3)
 {d₀:α} (hd0:d₀∈M.D) :
 let d₁:=M.face d₀;let d₂:=M.face d₁
 d₁∈M.D∧d₂∈M.D∧M.face d₂=d₀ ∧
 qau M.D M.face d₀={d₀,d₁,d₂} ∧
 col d₁=col (M.rev d₀)∧col d₂=col (M.rev d₁)∧col d₀=col (M.rev d₂) ∧
 col d₀≠col d₁∧col d₁≠col d₂∧col d₂≠col d₀:= by
 intro d₁ d₂;have hd1:d₁∈M.D:=M.qbv.1 d₀ hd0;have hd2:d₂∈M.D:=M.qbv.1 d₁ hd1;have ja:M.face d₂=d₀:=(htri d₀ hd0).1;have hc1:col d₁=col (M.rev d₀):=((horb _ (M.rev_mem d₀ hd0) d₁ hd1).mp ⟨1,rfl⟩).symm;have hc2:col d₂=col (M.rev d₁):=((horb _ (M.rev_mem d₁ hd1) d₂ hd2).mp ⟨1,rfl⟩).symm;have hc0:col d₀=col (M.rev d₂):= by
  have:=((horb _ (M.rev_mem d₂ hd2) (M.face d₂) (M.qbv.1 d₂ hd2)).mp ⟨1,rfl⟩).symm
  rwa [ja] at this
 have jb:col d₀≠col d₁:= by rw [hc1];exact qH M col hsimp horb hd0
 have jc:col d₁≠col d₂:= by rw [hc2];exact qH M col hsimp horb hd1
 have jd:col d₂≠col d₀:= by rw [hc0];exact qH M col hsimp horb hd2
 have je:({d₀,d₁,d₂}:Finset α)⊆qau M.D M.face d₀:= by
  intro x hx;simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact mf2 ⟨hd0,⟨0,rfl⟩⟩
  · exact mf2 ⟨hd1,⟨1,rfl⟩⟩
  · exact mf2 ⟨hd2,⟨2,rfl⟩⟩
 have jf:({d₀,d₁,d₂}:Finset α).card=3:= by
  rw [card_insert_of_notMem,card_pair (fun h=>jc (cA col h))];simp only [mem_insert,mem_singleton,not_or];exact ⟨fun h=>jb (cA col h),fun h=>jd (cA col h).symm⟩
 have heq:qau M.D M.face d₀={d₀,d₁,d₂} :=
  (Finset.eq_of_subset_of_card_le je (by rw [(htri d₀ hd0).2,jf])).symm
 exact ⟨hd1,hd2,ja,heq,hc1,hc2,hc0,jb,jc,jd⟩
open Classical in
lemma qg {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hsimp:M.qbD)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 (htri:∀ d∈M.D,M.face (M.face (M.face d))=d∧(qau M.D M.face d).card=3)
 {B:ℕ} (hB3:3≤ B) {F:Finset α} (hFM:F∈M.qbL) (h2F:2≤ M.qbL.card) :
 qan M col B {F}:= by
 obtain ⟨d₀,hd0,rfl⟩:=mi1 hFM;have htr:=qam M col hsimp horb htri hd0;set d₁:=M.face d₀;set d₂:=M.face d₁;have ja:({qau M.D M.face d₀}:Finset (Finset α))⊆M.qbL :=
  Finset.singleton_subset_iff.mpr hFM
 have jb:(M.qbL \ {qau M.D M.face d₀}).Nonempty:= by
  have hc:(M.qbL \ {qau M.D M.face d₀}).card=M.qbL.card - 1:= by
   rw [Finset.card_sdiff_of_subset ja,card_singleton]
  exact card_pos.mp (by omega)
 have jc:∀ x∈({d₀,d₁,d₂}:Finset α),M.rev x∉({d₀,d₁,d₂}:Finset α):= by
  intro x hx hrx;simp only [mem_insert,mem_singleton] at hx hrx
  rcases hx with rfl | rfl | rfl <;> rcases hrx with h | h | h
  · exact qH M col hsimp horb hd0 (cA col h).symm
  · have h3:col (M.rev d₁)=col x:= by rw [← h,M.rev_inv x hd0]
    exact htr.2.2.2.2.2.2.2.2.2 (htr.2.2.2.2.2.1.trans h3)
  · exact htr.2.2.2.2.2.2.2.2.1 (htr.2.2.2.2.1.trans (cA col h))
  · exact htr.2.2.2.2.2.2.2.2.2 (htr.2.2.2.2.2.1.trans (cA col h))
  · exact qH M col hsimp horb htr.1 (cA col h).symm
  · have h3:col (M.rev d₂)=col d₁:= by rw [← h,M.rev_inv d₁ htr.1]
    exact htr.2.2.2.2.2.2.2.1 (htr.2.2.2.2.2.2.1.trans h3)
  · have h3:col (M.rev d₀)=col d₂:= by rw [← h,M.rev_inv d₂ htr.2.1]
    exact htr.2.2.2.2.2.2.2.2.1 (htr.2.2.2.2.1.trans h3)
  · exact htr.2.2.2.2.2.2.2.1 (htr.2.2.2.2.2.2.1.trans (cA col h))
  · exact qH M col hsimp horb htr.2.1 (cA col h).symm
 let γ:Fin 3→ α:= fun i=>if i.val=0 then d₀ else if i.val=1 then d₁ else d₂
 have hbd:qaI M {qau M.D M.face d₀}=univ.image γ:= by
  ext x;simp only [qaI,Finset.singleton_biUnion,id_eq,htr.2.2.2.1,mem_filter,mem_image,mem_univ,true_and];constructor
  · rintro ⟨hx,_⟩;simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨⟨0,by omega⟩,rfl⟩
    · exact ⟨⟨1,by omega⟩,rfl⟩
    · exact ⟨⟨2,by omega⟩,rfl⟩
  · rintro ⟨i,rfl⟩;have hm:γ i∈({d₀,d₁,d₂}:Finset α):= by
     dsimp only [γ];split_ifs <;> simp
    exact ⟨hm,jc _ hm⟩
 have jd:Injective (fun i=>col (γ i)):= by
  intro i j hij;dsimp only [γ] at hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij
  · rfl
  · exact ab hij htr.2.2.2.2.2.2.2.1
  · exact ab hij.symm htr.2.2.2.2.2.2.2.2.2
  · exact ab hij.symm htr.2.2.2.2.2.2.2.1
  · rfl
  · exact ab hij htr.2.2.2.2.2.2.2.2.1
  · exact ab hij htr.2.2.2.2.2.2.2.2.2
  · exact ab hij.symm htr.2.2.2.2.2.2.2.2.1
  · rfl
 have je:∀ i:Fin 3,col (M.rev (γ i))=col (γ ⟨(i.val+1)%3,nml (Nat.zero_lt_of_lt i.isLt)⟩):= by
  intro i;fin_cases i
  · exact htr.2.2.2.2.1.symm
  · exact htr.2.2.2.2.2.1.symm
  · exact htr.2.2.2.2.2.2.1.symm
 exact ⟨ja,Finset.singleton_nonempty _,jb,3,γ,le_refl 3,hB3,hbd,jd,je⟩
open Classical in
lemma qQ {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hg:M.qbJ) (hsimp:M.qbD)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 (htri:∀ d∈M.D,M.face (M.face (M.face d))=d∧(qau M.D M.face d).card=3)
 {B:ℕ} (hB3:3≤ B)
 {A:Finset (Finset α)} (hAsub:A⊆M.qbL) (hAcne:(M.qbL \ A).Nonempty)
 (hA2:2≤ A.card)
 {w:ℕ} (hw3:3≤ w) (hwB:w+2≤ B) (γ:Fin w→ α)
 (hbd:qaI M A=univ.image γ)
 (hinj:Injective (fun i=>col (γ i)))
 (hcyc:∀ i:Fin w,col (M.rev (γ i))=col (γ ⟨(i.val+1)%w,nml (Nat.zero_lt_of_lt i.isLt)⟩)) :
 ∃ A₁ A₂:Finset (Finset α),
  A₁⊆A∧A₂⊆A∧Disjoint A₁ A₂∧A₁∪A₂=A ∧
  A₁.Nonempty∧A₂.Nonempty ∧
  qan M col B A₁∧qan M col B A₂:= by
 have h2F:2≤ M.qbL.card:=le_trans hA2 (card_le_card hAsub);let d₀:=γ ⟨0,by omega⟩
 have ja:d₀∈qaI M A:= by rw [hbd];exact mi2 ⟨⟨0,by omega⟩,mv _,rfl⟩
 have jb:d₀∈M.D:=qaf M hAsub ja;let t:=qau M.D M.face d₀;have htA:t∈A:=((qT M hAsub d₀).mp (mf1 ja).1).2;have htM:t∈M.qbL:=hAsub htA;have htr:=qam M col hsimp horb htri jb;set d₁:=M.face d₀;set d₂:=M.face d₁;have jc:t={d₀,d₁,d₂}:=htr.2.2.2.1;have jd:qan M col B {t}:=qg M col hsimp horb htri hB3 htM h2F;let A':=A.erase t;have je:A'⊆A:=esub _ _;have jf:A'⊆M.qbL:=je.trans hAsub
 have jg:A'.Nonempty:=card_pos.mp (by rw [card_erase_of_mem htA];omega)
 have jh:(M.qbL \ A').Nonempty:= by
  obtain ⟨F₀,hF₀⟩:=hAcne;exact ⟨F₀,ms2 ⟨(ms1 hF₀).1,fun h=>(ms1 hF₀).2 (je h)⟩⟩
 have ji:{t}∪A'=A:= by rw [singleton_union];exact insert_erase htA
 have jj:Disjoint ({t}:Finset (Finset α)) A':=Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _);have jk:∀ x,x∈A'.biUnion id↔x∈A.biUnion id∧x∉t:= by
  intro x;rw [qT M jf,qT M hAsub];simp only [A',mem_erase];constructor
  · rintro ⟨hxD,hne,hxA⟩
    refine ⟨⟨hxD,hxA⟩,fun hxt=>hne ?_⟩
    exact ((qE M.D M.face M.qbv jb hxD).mpr (mf1 hxt).2).symm
  · rintro ⟨⟨hxD,hxA⟩,ju⟩
    refine ⟨hxD,fun heq=>ju ?_,hxA⟩
    rw [← heq];exact mf2 ⟨hxD,(qaj M.D M.face M.qbv).1 x hxD⟩
 have jl:∀ x∈t,M.rev x∉t:= by
  intro x hx hrx;rw [jc] at hx hrx;simp only [mem_insert,mem_singleton] at hx hrx
  rcases hx with rfl | rfl | rfl <;> rcases hrx with h | h | h
  · exact qH M col hsimp horb jb (cA col h).symm
  · have h3:col (M.rev d₁)=col d₀:= by rw [← h,M.rev_inv d₀ jb]
    exact htr.2.2.2.2.2.2.2.2.2 (htr.2.2.2.2.2.1.trans h3)
  · exact htr.2.2.2.2.2.2.2.2.1 (htr.2.2.2.2.1.trans (cA col h))
  · exact htr.2.2.2.2.2.2.2.2.2 (htr.2.2.2.2.2.1.trans (cA col h))
  · exact qH M col hsimp horb htr.1 (cA col h).symm
  · have h3:col (M.rev d₂)=col d₁:= by rw [← h,M.rev_inv d₁ htr.1]
    exact htr.2.2.2.2.2.2.2.1 (htr.2.2.2.2.2.2.1.trans h3)
  · have h3:col (M.rev d₀)=col d₂:= by rw [← h,M.rev_inv d₂ htr.2.1]
    exact htr.2.2.2.2.2.2.2.2.1 (htr.2.2.2.2.1.trans h3)
  · exact htr.2.2.2.2.2.2.2.1 (htr.2.2.2.2.2.2.1.trans (cA col h))
  · exact qH M col hsimp horb htr.2.1 (cA col h).symm
 have jm:d₁∈A.biUnion id:=(qT M hAsub d₁).mpr ⟨htr.1,
  ((qE M.D M.face M.qbv jb htr.1).mpr ⟨1,rfl⟩).symm ▸ htA⟩
 have jn:d₂∈A.biUnion id:=(qT M hAsub d₂).mpr ⟨htr.2.1,
  ((qE M.D M.face M.qbv jb htr.2.1).mpr ⟨2,rfl⟩).symm ▸ htA⟩
 have jo:d₀∈t:= by rw [jc];simp
 have jp:d₁∈t:= by rw [jc];simp
 have jq:d₂∈t:= by rw [jc];simp
 have jr:col d₁=col (γ ⟨1,by omega⟩):= by
  rw [htr.2.2.2.2.1];have:=hcyc ⟨0,by omega⟩
  dsimp only [d₀];rw [this];exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;exact nme (by omega)))
 have js:∀ x,x∈qaI M A' ↔
  (x∈qaI M A∧x∉t)∨(x∈A.biUnion id∧M.rev x∈t):= by
  intro x;simp only [qaI,mem_filter,jk];constructor
  · rintro ⟨⟨hxA,ju⟩,hrnot⟩
    by_cases hrxA:M.rev x∈A.biUnion id
    · have jt:M.rev x∈t:= by by_contra h;exact hrnot ⟨hrxA,h⟩
      exact Or.inr ⟨hxA,jt⟩
    · exact Or.inl ⟨⟨hxA,hrxA⟩,ju⟩
  · rintro (⟨⟨hxA,hrxA⟩,ju⟩ | ⟨hxA,jt⟩)
    · exact ⟨⟨hxA,ju⟩,fun h=>hrxA h.1⟩
    · have hxD:x∈M.D:=((qT M hAsub x).mp hxA).1;have ju:x∉t:= fun h=>jl x h jt;exact ⟨⟨hxA,ju⟩,fun h=>h.2 jt⟩
 have jv:d₁∈qaI M A→ d₁=γ ⟨1,by omega⟩:= by
  intro h1;rw [hbd] at h1;obtain ⟨j,_,hj⟩:=mi1 h1
  have:=hinj (show col (γ j)=col (γ ⟨1,by omega⟩) by rw [hj,jr])
  rw [← this,hj]
 have jw:d₂∈qaI M A→ d₂=γ ⟨w - 1,by omega⟩:= by
  intro h2;rw [hbd] at h2;obtain ⟨j,_,hj⟩:=mi1 h2;have jx:col (γ ⟨(j.val+1)%w,nml (Nat.zero_lt_of_lt j.isLt)⟩)=col (γ ⟨0,by omega⟩):= by
   rw [← hcyc j,hj];exact htr.2.2.2.2.2.2.1.symm
  have jy:=cA Fin.val (hinj jx);dsimp only at jy;have jz:j=⟨w - 1,by omega⟩:=Fin.ext (by
   dsimp only;have jA:=j.isLt
   by_cases h:j.val+1 < w
   · rw [nme h] at jy;omega
   · omega)
  rw [← jz,hj]
 by_cases h1bd:d₁∈qaI M A
 · have jB:d₁=γ ⟨1,by omega⟩:=jv h1bd
   by_cases h2bd:d₂∈qaI M A
   · exfalso
     have jC:d₂=γ ⟨w - 1,by omega⟩:=jw h2bd
     have jD:=(qy M col hg.1 horb ⟨hAsub,⟨t,htA⟩,hAcne,w,γ,hw3,hbd,hinj,hcyc⟩).1;obtain ⟨F2,hF2⟩:=jg;have jE:=jD t htA F2 (je hF2);have jF:∀ G,ReflTransGen (qaC M A) t G→ G=t:= by
      intro G hw;induction hw with
      | refl=>rfl
      | @tail G₁ G₂ _ hs ih =>
       rw [ih] at hs;obtain ⟨_,hG2A,q,hqt,hrqG2⟩:=hs;have jG:M.rev q∈A.biUnion id:=mb2 ⟨G₂,hG2A,hrqG2⟩;rw [jc] at hqt;simp only [mem_insert,mem_singleton] at hqt
       rcases hqt with rfl | rfl | rfl
       · exact ab jG (mf1 ja).2
       · exact ab jG (mf1 h1bd).2
       · exact ab jG (mf1 h2bd).2
     exact (me1 hF2).1 (jF F2 jE)
   · have jH:M.rev d₂∈A.biUnion id:= by
      by_contra h;exact h2bd (mf2 ⟨jn,h⟩)
     have hw4:4≤ w:= by
      by_contra hlt;have jI:w=3:= by omega
      have jJ:γ ⟨2,by omega⟩∈qaI M A:= by rw [hbd];exact mi2 ⟨⟨2,by omega⟩,mv _,rfl⟩
      have jK:γ ⟨2,by omega⟩∈M.D:=qaf M hAsub jJ
      have jL:col d₂=col (γ ⟨2,by omega⟩):= by
       rw [htr.2.2.2.2.2.1,jB,hcyc ⟨1,by omega⟩]
       exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;exact nme (by omega)))
      have jM:col (M.rev d₂)=col (M.rev (γ ⟨2,by omega⟩)):= by
       rw [← htr.2.2.2.2.2.2.1,hcyc ⟨2,by omega⟩]
       exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;rw [jI]))
      have jN:=ql M col hsimp horb htr.2.1 jK jL jM;change M.face d₁∉qaI M A at h2bd;rw [jN] at h2bd;exact h2bd jJ
     let γ':Fin (w - 1)→ α:= fun i=>if i.val=0 then M.rev d₂ else γ ⟨i.val+1,by omega⟩
     have hbd':qaI M A'=univ.image γ':= by
      ext x;rw [js];simp only [mem_image,mem_univ,true_and];constructor
      · rintro (⟨hxbd,ju⟩ | ⟨hxA,jt⟩)
        · rw [hbd] at hxbd;obtain ⟨j,_,rfl⟩:=mi1 hxbd;have hj0:j.val≠0:= fun h=>ju (by have:j=⟨0,by omega⟩:=Fin.ext h;rw [this];exact jo)
          have hj1:j.val≠1:= fun h=>ju (by have:j=⟨1,by omega⟩:=Fin.ext h;rw [this,← jB];exact jp)
          refine ⟨⟨j.val - 1,by omega⟩,?_⟩
          dsimp only [γ'];have jP:j.val - 1≠0:= by omega
          simp only [jP,↓reduceIte];exact cA γ (Fin.ext (by dsimp only;omega))
        · have hxD:x∈M.D:=((qT M hAsub x).mp hxA).1;rw [jc] at jt;simp only [mem_insert,mem_singleton] at jt
          rcases jt with h | h | h
          · exfalso;have:=(mf1 ja).2;rw [← h,M.rev_inv x hxD] at this;exact this hxA
          · exfalso;have:=(mf1 h1bd).2;rw [← h,M.rev_inv x hxD] at this;exact this hxA
          · refine ⟨⟨0,by omega⟩,?_⟩;dsimp only [γ'];simp only [↓reduceIte]
            rw [← h,M.rev_inv x hxD]
      · rintro ⟨i,rfl⟩;dsimp only [γ'];split_ifs with hi0
        · exact Or.inr ⟨jH,by rw [M.rev_inv d₂ htr.2.1];exact jq⟩
        · refine Or.inl ⟨by rw [hbd];exact mi2 ⟨_,mv _,rfl⟩,?_⟩
          intro hmem;rw [jc] at hmem;simp only [mem_insert,mem_singleton] at hmem
          rcases hmem with h | h | h
          · have:=cA Fin.val (hinj (cA col h));dsimp only at this;omega
          · rw [jB] at h;have:=cA Fin.val (hinj (cA col h));dsimp only at this;omega
          · exact h2bd (h ▸ by rw [hbd];exact mi2 ⟨_,mv _,rfl⟩)
     have hinj':Injective (fun i=>col (γ' i)):= by
      intro i j hij;dsimp only [γ'] at hij
      split_ifs at hij with hi0 hj0 hj0
      · exact Fin.ext (by omega)
      · rw [← htr.2.2.2.2.2.2.1] at hij
        have:=cA Fin.val (hinj hij);dsimp only at this;omega
      · rw [← htr.2.2.2.2.2.2.1] at hij
        have:=cA Fin.val (hinj hij);dsimp only at this;omega
      · have:=cA Fin.val (hinj hij);dsimp only at this;exact Fin.ext (by omega)
     have hcyc':∀ i:Fin (w - 1),col (M.rev (γ' i))=col (γ' ⟨(i.val+1)%(w - 1),nml (Nat.zero_lt_of_lt i.isLt)⟩):= by
      intro i;dsimp only [γ']
      by_cases hi0:i.val=0
      · simp only [hi0,↓reduceIte,M.rev_inv d₂ htr.2.1,Nat.zero_add];have hm:1%(w - 1)=1:=nme (by omega)
        have jS:(1:ℕ)≠0:= by omega
        simp only [hm,jS,↓reduceIte];rw [htr.2.2.2.2.2.1,jB,hcyc ⟨1,by omega⟩]
        exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;exact nme (by omega)))
      · simp only [hi0,↓reduceIte,hcyc]
        by_cases hil:i.val+1 < w - 1
        · have hm:(i.val+1)%(w - 1)=i.val+1:=nme hil;have jP:i.val+1≠0:= by omega
          simp only [hm,jP,↓reduceIte];exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;exact nme (by omega)))
        · have jT:i.val+1=w - 1:= by have:=i.isLt;omega
          have hm:(i.val+1)%(w - 1)=0:= by rw [jT,Nat.mod_self]
          simp only [hm,↓reduceIte];rw [← htr.2.2.2.2.2.2.1];exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;rw [show i.val+1+1=w by omega,Nat.mod_self]))
     exact ⟨{t},A',Finset.singleton_subset_iff.mpr htA,je,jj,ji,
      Finset.singleton_nonempty _,jg,jd,
      ⟨jf,jg,jh,w - 1,γ',by omega,by omega,hbd',hinj',hcyc'⟩⟩
 · have jU:M.rev d₁∈A.biUnion id:= by
    by_contra h;exact h1bd (mf2 ⟨jm,h⟩)
   by_cases h2bd:d₂∈qaI M A
   · have jC:d₂=γ ⟨w - 1,by omega⟩:=jw h2bd
     have hw4:4≤ w:= by
      by_contra hlt;have jI:w=3:= by omega
      have jV:γ ⟨1,by omega⟩∈qaI M A:= by rw [hbd];exact mi2 ⟨⟨1,by omega⟩,mv _,rfl⟩
      have jW:γ ⟨1,by omega⟩∈M.D:=qaf M hAsub jV
      have jX:col (M.rev d₁)=col (M.rev (γ ⟨1,by omega⟩)):= by
       have hc1:col (M.rev d₁)=col d₂:=htr.2.2.2.2.2.1.symm;rw [hc1,jC,hcyc ⟨1,by omega⟩]
       exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;rw [jI]))
      have jY:=ql M col hsimp horb htr.1 jW jr jX;exact h1bd (by rw [← jY] at jV;exact jV)
     let γ':Fin (w - 1)→ α:= fun i=>if i.val=0 then M.rev d₁ else γ ⟨i.val,by omega⟩
     have hbd':qaI M A'=univ.image γ':= by
      ext x;rw [js];simp only [mem_image,mem_univ,true_and];constructor
      · rintro (⟨hxbd,ju⟩ | ⟨hxA,jt⟩)
        · rw [hbd] at hxbd;obtain ⟨j,_,rfl⟩:=mi1 hxbd;have hj0:j.val≠0:= fun h=>ju (by have:j=⟨0,by omega⟩:=Fin.ext h;rw [this];exact jo)
          have hjw:j.val≠w - 1:= fun h=>ju (by have:j=⟨w - 1,by omega⟩:=Fin.ext h;rw [this,← jC];exact jq)
          refine ⟨⟨j.val,by have:=j.isLt;omega⟩,?_⟩
          dsimp only [γ'];simp only [hj0,↓reduceIte]
        · have hxD:x∈M.D:=((qT M hAsub x).mp hxA).1;rw [jc] at jt;simp only [mem_insert,mem_singleton] at jt
          rcases jt with h | h | h
          · exfalso;have:=(mf1 ja).2;rw [← h,M.rev_inv x hxD] at this;exact this hxA
          · refine ⟨⟨0,by omega⟩,?_⟩;dsimp only [γ'];simp only [↓reduceIte];rw [← h,M.rev_inv x hxD]
          · exfalso;have:=(mf1 h2bd).2;rw [← h,M.rev_inv x hxD] at this;exact this hxA
      · rintro ⟨i,rfl⟩;dsimp only [γ'];split_ifs with hi0
        · exact Or.inr ⟨jU,by rw [M.rev_inv d₁ htr.1];exact jp⟩
        · refine Or.inl ⟨by rw [hbd];exact mi2 ⟨_,mv _,rfl⟩,?_⟩
          intro hmem;rw [jc] at hmem;simp only [mem_insert,mem_singleton] at hmem
          rcases hmem with h | h | h
          · have:=cA Fin.val (hinj (cA col h));dsimp only at this;omega
          · exact h1bd (h ▸ by rw [hbd];exact mi2 ⟨_,mv _,rfl⟩)
          · rw [jC] at h;have:=cA Fin.val (hinj (cA col h));dsimp only at this;have:=i.isLt;omega
     have hinj':Injective (fun i=>col (γ' i)):= by
      intro i j hij;dsimp only [γ'] at hij
      split_ifs at hij with hi0 hj0 hj0
      · exact Fin.ext (by omega)
      · have hc1:col (M.rev d₁)=col (γ ⟨w - 1,by omega⟩):=htr.2.2.2.2.2.1.symm.trans (cA col jC)
        rw [hc1] at hij
        have:=cA Fin.val (hinj hij);dsimp only at this;have:=j.isLt;omega
      · have hc1:col (M.rev d₁)=col (γ ⟨w - 1,by omega⟩):=htr.2.2.2.2.2.1.symm.trans (cA col jC)
        rw [hc1] at hij
        have:=cA Fin.val (hinj hij);dsimp only at this;have:=i.isLt;omega
      · have:=cA Fin.val (hinj hij);dsimp only at this;exact Fin.ext this
     have hcyc':∀ i:Fin (w - 1),col (M.rev (γ' i))=col (γ' ⟨(i.val+1)%(w - 1),nml (Nat.zero_lt_of_lt i.isLt)⟩):= by
      intro i;dsimp only [γ']
      by_cases hi0:i.val=0
      · simp only [hi0,↓reduceIte,M.rev_inv d₁ htr.1,Nat.zero_add];have hm:1%(w - 1)=1:=nme (by omega)
        have jS:(1:ℕ)≠0:= by omega
        simp only [hm,jS,↓reduceIte];exact jr
      · simp only [hi0,↓reduceIte,hcyc]
        by_cases hil:i.val+1 < w - 1
        · have hm:(i.val+1)%(w - 1)=i.val+1:=nme hil;have jP:i.val+1≠0:= by omega
          simp only [hm,jP,↓reduceIte];exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;exact nme (by omega)))
        · have jT:i.val+1=w - 1:= by have:=i.isLt;omega
          have hm:(i.val+1)%(w - 1)=0:= by rw [jT,Nat.mod_self]
          simp only [hm,↓reduceIte];have hc1:col (M.rev d₁)=col (γ ⟨w - 1,by omega⟩):=htr.2.2.2.2.2.1.symm.trans (cA col jC)
          rw [hc1];exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;rw [nme (by omega),jT]))
     exact ⟨{t},A',Finset.singleton_subset_iff.mpr htA,je,jj,ji,
      Finset.singleton_nonempty _,jg,jd,
      ⟨jf,jg,jh,w - 1,γ',by omega,by omega,hbd',hinj',hcyc'⟩⟩
   · have jH:M.rev d₂∈A.biUnion id:= by
      by_contra h;exact h2bd (mf2 ⟨jn,h⟩)
     by_cases hz_bd:col d₂∈univ.image (fun i=>col (γ i))
     · obtain ⟨j,_,hj⟩:=mi1 hz_bd;have hj0:j.val≠0:= fun h=>htr.2.2.2.2.2.2.2.2.2 (by rw [← hj];exact cA (fun k=>col (γ k)) (Fin.ext h))
       have hj1:j.val≠1:= fun h=>htr.2.2.2.2.2.2.2.2.1 (by rw [jr,← hj];exact (cA (fun k=>col (γ k)) (Fin.ext h)).symm)
       have hj2:j.val≠2:= by
        intro h;have jV:γ ⟨1,by omega⟩∈qaI M A:= by rw [hbd];exact mi2 ⟨⟨1,by omega⟩,mv _,rfl⟩
        have jW:γ ⟨1,by omega⟩∈M.D:=qaf M hAsub jV
        have jZ:col (M.rev d₁)=col (M.rev (γ ⟨1,by omega⟩)):= by
         rw [← htr.2.2.2.2.2.1,← hj,hcyc ⟨1,by omega⟩]
         exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;rw [nme (by omega)];exact h))
        exact h1bd ((ql M col hsimp horb htr.1 jW jr jZ) ▸ jV)
       have hjw:j.val≠w - 1:= by
        intro h;have jaa:γ ⟨w - 1,by omega⟩∈qaI M A:= by rw [hbd];exact mi2 ⟨⟨w - 1,by omega⟩,mv _,rfl⟩
        have jab:γ ⟨w - 1,by omega⟩∈M.D:=qaf M hAsub jaa
        have hc2:col d₂=col (γ ⟨w - 1,by omega⟩):= by rw [← hj];exact cA (fun k=>col (γ k)) (Fin.ext h)
        have jac:col (M.rev d₂)=col (M.rev (γ ⟨w - 1,by omega⟩)):= by
         rw [← htr.2.2.2.2.2.2.1,hcyc ⟨w - 1,by omega⟩]
         exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;rw [Nat.sub_add_cancel (by omega),Nat.mod_self]))
        have jN:=ql M col hsimp horb htr.2.1 jab hc2 jac;change M.face d₁∉qaI M A at h2bd;rw [jN] at h2bd;exact h2bd jaa
       have jad:3≤ j.val:= by omega
       have jae:j.val≤ w - 2:= by have:=j.isLt;omega
       let a1:Fin w:=⟨1,by omega⟩
       have jaf:a1≠j:= fun h=> by have:=cA Fin.val h;dsimp only [a1] at this;omega
       have jag:∀ p∈([d₁]:List α),p∈A.biUnion id∧M.rev p∈A.biUnion id:= by
        intro p hp;simp at hp;subst hp;exact ⟨jm,jU⟩
       have jah:Injective (fun k:Fin (([d₁]:List α).length+1) =>
        if h:k.val < ([d₁]:List α).length then col (([d₁]:List α)[k.val]'h)
        else col (M.rev (([d₁]:List α)[([d₁]:List α).length - 1]'(by simp)))):= by
        intro i₁ i₂ heq;fin_cases i₁ <;> fin_cases i₂
        · rfl
        · exfalso;exact qH M col hsimp horb htr.1 heq
        · exfalso;exact qH M col hsimp horb htr.1 heq.symm
        · rfl
       have jai:(j.val+w - a1.val)%w+([d₁]:List α).length=j.val:= by
        dsimp only [a1];rw [qas w 1 j.val (by omega) j.isLt,List.length_singleton]
        split_ifs <;> omega
       have jaj:(a1.val+w - j.val)%w+([d₁]:List α).length=w - j.val+2:= by
        dsimp only [a1];rw [qas w j.val 1 j.isLt (by omega),List.length_singleton]
        split_ifs <;> omega
       obtain ⟨A_L,A_R,hALsub,hARsub,hALR_disj,hALR_un,hALne,hARne,
        ⟨γL,hγL_bd,hγL_inj,hγL_cyc,_⟩,⟨γR,hγR_bd,hγR_inj,hγR_cyc,_⟩⟩ :=
        qW M col hg horb hAsub hAcne hw3 γ hbd hinj hcyc a1 j jaf [d₁] (by simp)
         jag jr (htr.2.2.2.2.2.1.symm.trans hj.symm)
         (fun i hi=> by simp at hi) jah (fun t ht1 ht=> by simp at ht;omega)
         (by omega) (by omega)
       have jak:(M.qbL \ A_L).Nonempty:= by
        obtain ⟨F₀,hF₀⟩:=hAcne;exact ⟨F₀,ms2 ⟨(ms1 hF₀).1,fun h=>(ms1 hF₀).2 (hALsub h)⟩⟩
       have jal:(M.qbL \ A_R).Nonempty:= by
        obtain ⟨F₀,hF₀⟩:=hAcne;exact ⟨F₀,ms2 ⟨(ms1 hF₀).1,fun h=>(ms1 hF₀).2 (hARsub h)⟩⟩
       exact ⟨A_L,A_R,hALsub,hARsub,hALR_disj,hALR_un,hALne,hARne,
        ⟨hALsub.trans hAsub,hALne,jak,_,γL,by omega,by omega,hγL_bd,hγL_inj,hγL_cyc⟩,
        ⟨hARsub.trans hAsub,hARne,jal,_,γR,by omega,by omega,hγR_bd,hγR_inj,hγR_cyc⟩⟩
     · let γ':Fin (w+1)→ α:= fun i =>
        if i.val=0 then M.rev d₂ else if i.val=1 then M.rev d₁ else γ ⟨i.val - 1,by omega⟩
       have hbd':qaI M A'=univ.image γ':= by
        ext x;rw [js];simp only [mem_image,mem_univ,true_and];constructor
        · rintro (⟨hxbd,ju⟩ | ⟨hxA,jt⟩)
          · rw [hbd] at hxbd;obtain ⟨j,_,rfl⟩:=mi1 hxbd;have hj0:j.val≠0:= fun h=>ju (by have:j=⟨0,by omega⟩:=Fin.ext h;rw [this];exact jo)
            refine ⟨⟨j.val+1,by have:=j.isLt;omega⟩,?_⟩
            dsimp only [γ'];have jP:j.val+1≠0:= by omega
            have jam:j.val+1≠1:= by omega
            simp only [jP,jam,↓reduceIte,Nat.add_sub_cancel]
          · have hxD:x∈M.D:=((qT M hAsub x).mp hxA).1;rw [jc] at jt;simp only [mem_insert,mem_singleton] at jt
            rcases jt with h | h | h
            · exfalso;have:=(mf1 ja).2;rw [← h,M.rev_inv x hxD] at this;exact this hxA
            · refine ⟨⟨1,by omega⟩,?_⟩;dsimp only [γ'];simp only [show (1:ℕ)≠0 by omega,↓reduceIte];rw [← h,M.rev_inv x hxD]
            · refine ⟨⟨0,by omega⟩,?_⟩;dsimp only [γ'];simp only [↓reduceIte];rw [← h,M.rev_inv x hxD]
        · rintro ⟨i,rfl⟩;dsimp only [γ'];split_ifs with hi0 hi1
          · exact Or.inr ⟨jH,by rw [M.rev_inv d₂ htr.2.1];exact jq⟩
          · exact Or.inr ⟨jU,by rw [M.rev_inv d₁ htr.1];exact jp⟩
          · refine Or.inl ⟨by rw [hbd];exact mi2 ⟨_,mv _,rfl⟩,?_⟩
            intro hmem;rw [jc] at hmem;simp only [mem_insert,mem_singleton] at hmem
            rcases hmem with h | h | h
            · have:=cA Fin.val (hinj (cA col h));dsimp only at this;omega
            · exact h1bd (h ▸ by rw [hbd];exact mi2 ⟨_,mv _,rfl⟩)
            · exact h2bd (h ▸ by rw [hbd];exact mi2 ⟨_,mv _,rfl⟩)
       have hinj':Injective (fun i=>col (γ' i)):= by
        intro i j hij;dsimp only [γ'] at hij
        split_ifs at hij with hi0 hi1 hj0 hj1 hj0 hj1 hj0 hj1
        · exact Fin.ext (by omega)
        · exfalso;rw [← htr.2.2.2.2.2.2.1,← htr.2.2.2.2.2.1] at hij;exact htr.2.2.2.2.2.2.2.2.2 hij.symm
        · rw [← htr.2.2.2.2.2.2.1] at hij;have:=cA Fin.val (hinj hij);dsimp only at this;omega
        · exfalso;rw [← htr.2.2.2.2.2.2.1,← htr.2.2.2.2.2.1] at hij;exact htr.2.2.2.2.2.2.2.2.2 hij
        · exact Fin.ext (by omega)
        · rw [← htr.2.2.2.2.2.1] at hij;exact ab (show col d₂∈univ.image (fun k=>col (γ k)) from
           mi2 ⟨⟨j.val - 1,by omega⟩,mv _,hij.symm⟩) hz_bd
        · rw [← htr.2.2.2.2.2.2.1] at hij;have:=cA Fin.val (hinj hij);dsimp only at this;omega
        · rw [← htr.2.2.2.2.2.1] at hij;exact ab (show col d₂∈univ.image (fun k=>col (γ k)) from
           mi2 ⟨⟨i.val - 1,by omega⟩,mv _,hij⟩) hz_bd
        · have:=cA Fin.val (hinj hij);dsimp only at this;exact Fin.ext (by omega)
       have hcyc':∀ i:Fin (w+1),col (M.rev (γ' i))=col (γ' ⟨(i.val+1)%(w+1),nml (Nat.zero_lt_of_lt i.isLt)⟩):= by
        intro i;dsimp only [γ']
        by_cases hi0:i.val=0
        · simp only [hi0,↓reduceIte,M.rev_inv d₂ htr.2.1,Nat.zero_add];have hm:1%(w+1)=1:=nme (by omega)
          simp only [hm,show (1:ℕ)≠0 by omega,↓reduceIte];exact htr.2.2.2.2.2.1
        · by_cases hi1:i.val=1
          · simp only [hi1,show (1:ℕ)≠0 by omega,↓reduceIte]
            rw [M.rev_inv d₁ htr.1];have hm:(1+1)%(w+1)=2:=nme (by omega)
            simp only [hm,show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,↓reduceIte]
            exact jr
          · simp only [hi0,hi1,↓reduceIte,hcyc]
            by_cases hil:i.val+1 < w+1
            · have hm:(i.val+1)%(w+1)=i.val+1:=nme hil;simp only [hm,show i.val+1≠0 by omega,show i.val+1≠1 by omega,↓reduceIte]
              exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;rw [nme (by omega)];omega))
            · have jT:i.val+1=w+1:= by have:=i.isLt;omega
              have hm:(i.val+1)%(w+1)=0:= by rw [jT,Nat.mod_self]
              simp only [hm,↓reduceIte];rw [← htr.2.2.2.2.2.2.1];exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;rw [show i.val - 1+1=w by omega,Nat.mod_self]))
       exact ⟨{t},A',Finset.singleton_subset_iff.mpr htA,je,jj,ji,
        Finset.singleton_nonempty _,jg,jd,
        ⟨jf,jg,jh,w+1,γ',by omega,by omega,hbd',hinj',hcyc'⟩⟩
open Classical in
lemma qe {β:Type*} [DecidableEq β] (S:Finset β) (f:β→ ℕ) :
 Even (S.filter (fun x=>Odd (f x))).card↔Even (S.sum f):= by
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert a s has ih =>
  rw [Finset.filter_insert,sum_insert has]
  by_cases ho:Odd (f a)
  · simp only [ho,↓reduceIte];rw [card_insert_of_notMem (fun h=>has (mf1 h).1),
     Nat.even_add_one,Nat.even_add]
    have hna:¬ Even (f a):=Nat.not_even_iff_odd.mpr ho;exact ⟨fun h=>⟨fun ha=>ab ha hna,fun hs=>ab (ih.mpr hs) h⟩,
     fun h he=>hna (h.mpr (ih.mp he))⟩
  · simp only [ho,↓reduceIte];rw [Nat.even_add];have hea:Even (f a):=Nat.not_odd_iff_even.mp ho;exact ih.trans ⟨fun hs=>⟨fun _=>hs,fun _=>hea⟩,fun h=>h.mp hea⟩
open Classical in
lemma qC (a b:ℕ) (hab:a≤ b) (f:ℕ→ Bool)
 (ha:f a=true) (hb:f b=false) :
 Odd ((Ico a b).filter (fun i=>f i≠f (i+1))).card:= by
 suffices h:∀ n:ℕ,Odd ((Ico a (a+n)).filter (fun i=>f i≠f (i+1))).card↔f a≠f (a+n) by
  have h1:=(h (b - a)).mpr (by rw [Nat.add_sub_cancel' hab,ha,hb];decide)
  rwa [Nat.add_sub_cancel' hab] at h1
 intro n;induction n with
 | zero=>simp
 | succ m ih =>
  have ja:Ico a (a+(m+1))=insert (a+m) (Ico a (a+m)):= by
   ext x;simp only [mem_Ico,mem_insert];omega
  have jb:a+m∉Ico a (a+m):= by simp
  rw [ja,Finset.filter_insert];have jc:a+(m+1)=a+m+1:= by omega
  rw [jc]
  by_cases hfl:f (a+m)≠f (a+m+1)
  · split_ifs
    rw [card_insert_of_notMem (fun hm=>jb (mf1 hm).1)];rw [← Nat.not_even_iff_odd,Nat.even_add_one,not_not,← Nat.not_odd_iff_even,ih]
    cases hfa:f a <;> cases hfm:f (a+m) <;> cases hfm1:f (a+m+1) <;> simp_all
  · split_ifs
    rw [ih];push Not at hfl;rw [hfl]
open Classical in
lemma qv {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hg:M.qbJ)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 (hc7:7≤ c)
 {A:Finset (Finset α)} (hAsub:A⊆M.qbL) (hAcne:(M.qbL \ A).Nonempty)
 {w:ℕ} (hw_lo:8*(Nat.sqrt c+1) - 1≤ w) (hw_hi:w≤ 8*(Nat.sqrt c+1))
 (γ:Fin w→ α)
 (hbd:qaI M A=univ.image γ)
 (hinj:Injective (fun i=>col (γ i)))
 (hcyc:∀ i:Fin w,col (M.rev (γ i))=col (γ ⟨(i.val+1)%w,nml (Nat.zero_lt_of_lt i.isLt)⟩))
 (hA2_reach :
  let s:=Nat.sqrt c+1;let DA:=A.biUnion id;let adjA:Fin c→ Fin c→ Prop:= fun x y =>
   ∃ d∈DA,(col d=x∧col (M.rev d)=y)∨(col d=y∧col (M.rev d)=x)
  let reachA:ℕ→ Fin c→ Prop:=Nat.rec
   (fun x=>∃ i:Fin w,i.val < 2*s∧col (γ i)=x)
   (fun _ prev x=>prev x∨∃ y,prev y∧adjA y x)
  ∃ i:Fin w,4*s≤ i.val∧i.val < 6*s∧reachA s (col (γ i))) :
 ∃ A₁ A₂:Finset (Finset α),
  A₁⊆A∧A₂⊆A∧Disjoint A₁ A₂∧A₁∪A₂=A ∧
  A₁.Nonempty∧A₂.Nonempty ∧
  qan M col (8*(Nat.sqrt c+1)) A₁∧qan M col (8*(Nat.sqrt c+1)) A₂:= by
 classical
 let s:=Nat.sqrt c+1;have hs3:3≤ s:= by
  dsimp only [s];have h2:2≤ Nat.sqrt c:=(Nat.le_sqrt).mpr (by omega);omega
 have hw3:3≤ w:= by omega
 let DA:=A.biUnion id;have jc:∀ d∈DA,d∈M.D:= fun d hd=>((qT M hAsub d).mp hd).1;have hγ_bd:∀ i:Fin w,γ i∈qaI M A:= fun i=> by rw [hbd];exact mi2 ⟨i,mv _,rfl⟩
 have hγ_DA:∀ i:Fin w,γ i∈DA:= fun i=>(mf1 (hγ_bd i)).1;let adjA:Fin c→ Fin c→ Prop:= fun x y =>
  ∃ d∈DA,(col d=x∧col (M.rev d)=y)∨(col d=y∧col (M.rev d)=x)
 let reachA:ℕ→ Fin c→ Prop:=Nat.rec
  (fun x=>∃ i:Fin w,i.val < 2*s∧col (γ i)=x)
  (fun _ prev x=>prev x∨∃ y,prev y∧adjA y x)
 have jd:∀ x,reachA 0 x↔∃ i:Fin w,i.val < 2*s∧col (γ i)=x:= fun _=>Iff.rfl;have je:∃ k:ℕ,∃ i:Fin w,4*s≤ i.val∧i.val < 6*s∧reachA k (col (γ i)) :=
  ⟨s,hA2_reach⟩
 let:DecidablePred (fun k:ℕ=>∃ i:Fin w,4*s≤ i.val∧i.val < 6*s∧reachA k (col (γ i))) :=
  fun _=>Classical.propDecidable _
 let k₀:=Nat.find je;have jf:∃ i:Fin w,4*s≤ i.val∧i.val < 6*s∧reachA k₀ (col (γ i)):=Nat.find_spec je;have jg:k₀≤ s:=Nat.find_min' je hA2_reach;have jh:∀ k < k₀,∀ i:Fin w,4*s≤ i.val→ i.val < 6*s→ ¬ reachA k (col (γ i)):= fun k hk i h1 h2 hr =>
  Nat.find_min je hk ⟨i,h1,h2,hr⟩
 have ji:1≤ k₀:= by
  by_contra h0;have hk0:k₀=0:= by omega
  obtain ⟨i,hi1,_,hri⟩:=jf;rw [hk0,jd] at hri;obtain ⟨j,hj1,hjc⟩:=hri
  have:=cA Fin.val (hinj hjc);omega
 have jj:∀ k x,reachA k x →
  ∃ (P:List α),P.length≤ k ∧
   (∀ p∈P,p∈DA∨M.rev p∈DA)∧(∀ p∈P,p∈M.D) ∧
   (∃ i₁:Fin w,i₁.val < 2*s ∧
    (if h:0 < P.length then col (P[0]'h)=col (γ i₁)∧col (M.rev (P[P.length - 1]'(by omega)))=x
     else col (γ i₁)=x)) ∧
   (∀ t:ℕ,(ht:t+1 < P.length)→ col (M.rev (P[t]'(by omega)))=col (P[t+1]'ht)):= by
  intro k;induction k with
  | zero =>
   intro x hx;obtain ⟨i₁,hi1,hc1⟩:=hx;exact ⟨[],le_refl 0,fun _ h=> by simp at h,fun _ h=> by simp at h,
    ⟨i₁,hi1,by simp [hc1]⟩,fun _ h=> by simp at h⟩
  | succ m ih =>
   intro x hx
   rcases hx with hm | ⟨y,hy,⟨d,hdDA,⟨h1,h2⟩ | ⟨h1,h2⟩⟩⟩
   · obtain ⟨P,hPl,hPDA,hPD,hi1,hch⟩:=ih x hm;exact ⟨P,by omega,hPDA,hPD,hi1,hch⟩
   · obtain ⟨P,hPl,hPDA,hPD,⟨i₁,hi1,hPends⟩,hch⟩:=ih y hy
     refine ⟨P ++ [d],by simp;omega,fun p hp=>?_,fun p hp=>?_,⟨i₁,hi1,?_⟩,?_⟩
     · rcases List.mem_append.mp hp with h | h
       · exact hPDA p h
       · simp at h;subst h;exact Or.inl hdDA
     · rcases List.mem_append.mp hp with h | h
       · exact hPD p h
       · simp at h;subst h;exact jc p hdDA
     · simp only [List.length_append,List.length_singleton,Nat.zero_lt_succ,↓reduceDIte]
       split_ifs at hPends with jl
       · refine ⟨by rw [List.getElem_append_left jl];exact hPends.1,?_⟩
         have heq:(P ++ [d])[P.length+1 - 1]'(by simp)=d:= by
          simp only [Nat.add_sub_cancel];rw [List.getElem_append_right (le_refl _)];simp
         rw [heq];exact h2
       · have jk:P=[]:=List.eq_nil_of_length_eq_zero (by omega)
         subst jk;simp [h1,h2,hPends]
     · intro t ht;simp only [List.length_append,List.length_singleton] at ht
       by_cases hlt:t+1 < P.length
       · rw [List.getElem_append_left (by omega),List.getElem_append_left hlt];exact hch t hlt
       · have jl:0 < P.length:= by omega
         simp only [jl,↓reduceDIte] at hPends;have jm:t=P.length - 1:= by omega
         have ht1:t+1=P.length:= by omega
         rw [List.getElem_append_left (by omega),List.getElem_append_right (by omega)]
         simp only [ht1,Nat.sub_self,List.getElem_cons_zero];have jn:P[t]'(by omega)=P[P.length - 1]'(by omega):= by congr 1
         rw [jn,hPends.2,h1]
   · obtain ⟨P,hPl,hPDA,hPD,⟨i₁,hi1,hPends⟩,hch⟩:=ih y hy;let d':=M.rev d;have jo:d'∈M.D:=M.rev_mem d (jc d hdDA);have hrd':M.rev d'=d:=M.rev_inv d (jc d hdDA)
     refine ⟨P ++ [d'],by simp;omega,fun p hp=>?_,fun p hp=>?_,⟨i₁,hi1,?_⟩,?_⟩
     · rcases List.mem_append.mp hp with h | h
       · exact hPDA p h
       · simp at h;subst h;exact Or.inr (hrd' ▸ hdDA)
     · rcases List.mem_append.mp hp with h | h
       · exact hPD p h
       · simp at h;subst h;exact jo
     · simp only [List.length_append,List.length_singleton,Nat.zero_lt_succ,↓reduceDIte]
       split_ifs at hPends with jl
       · refine ⟨by rw [List.getElem_append_left jl];exact hPends.1,?_⟩
         have heq:(P ++ [d'])[P.length+1 - 1]'(by simp)=d':= by
          simp only [Nat.add_sub_cancel];rw [List.getElem_append_right (le_refl _)];simp
         rw [heq,hrd'];exact h1
       · have jk:P=[]:=List.eq_nil_of_length_eq_zero (by omega)
         subst jk;simp [d',hrd',h1,h2,hPends]
     · intro t ht;simp only [List.length_append,List.length_singleton] at ht
       by_cases hlt:t+1 < P.length
       · rw [List.getElem_append_left (by omega),List.getElem_append_left hlt];exact hch t hlt
       · have jl:0 < P.length:= by omega
         simp only [jl,↓reduceDIte] at hPends;have jm:t=P.length - 1:= by omega
         have ht1:t+1=P.length:= by omega
         rw [List.getElem_append_left (by omega),List.getElem_append_right (by omega)]
         simp only [ht1,Nat.sub_self,List.getElem_cons_zero];have jn:P[t]'(by omega)=P[P.length - 1]'(by omega):= by congr 1
         rw [jn,hPends.2,h2]
 have jq:∀ (Q:List α) (i₁:Fin w),i₁.val < 2*s →
  (∀ p∈Q,p∈DA∨M.rev p∈DA)→ (∀ p∈Q,p∈M.D) →
  (hQpos:0 < Q.length) →
  col (Q[0]'hQpos)=col (γ i₁) →
  (∀ t:ℕ,(ht:t+1 < Q.length)→ col (M.rev (Q[t]'(by omega)))=col (Q[t+1]'ht)) →
  reachA Q.length (col (M.rev (Q[Q.length - 1]'(by omega)))):= by
  intro Q i₁ hi1 hQDA hQD hQpos hQ0 hQch;have jr:∀ t:ℕ,(ht:t < Q.length)→ reachA (t+1) (col (M.rev (Q[t]'ht))):= by
   intro t;induction t with
   | zero =>
    intro h0;refine Or.inr ⟨col (γ i₁),⟨i₁,hi1,rfl⟩,?_⟩
    rcases hQDA (Q[0]'h0) (List.getElem_mem h0) with h | h
    · exact ⟨Q[0]'h0,h,Or.inl ⟨hQ0,rfl⟩⟩
    · exact ⟨M.rev (Q[0]'h0),h,Or.inr ⟨rfl,by rw [M.rev_inv _ (hQD _ (List.getElem_mem h0))];exact hQ0⟩⟩
   | succ m ihm =>
    intro hm1;have js:=ihm (by omega)
    refine Or.inr ⟨col (Q[m+1]'hm1),by rw [← hQch m hm1];exact js,?_⟩
    rcases hQDA (Q[m+1]'hm1) (List.getElem_mem hm1) with h | h
    · exact ⟨Q[m+1]'hm1,h,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨M.rev (Q[m+1]'hm1),h,Or.inr ⟨rfl,by rw [M.rev_inv _ (hQD _ (List.getElem_mem hm1))]⟩⟩
  have hr:=jr (Q.length - 1) (by omega)
  have jt:Q.length - 1+1=Q.length:= by omega
  rwa [jt] at hr
 obtain ⟨i₂,hi2_lo,hi2_hi,hreach_i2⟩:=jf;obtain ⟨P,hPlen_le,hPDA,hPD,⟨i₁,hi1_lt,hPends⟩,hPch⟩:=jj k₀ (col (γ i₂)) hreach_i2;have ju:0 < P.length:= by
  by_contra h0
  simp only [h0,↓reduceDIte] at hPends
  have:=cA Fin.val (hinj hPends);omega
 simp only [ju,↓reduceDIte] at hPends;have jv:P.length=k₀:= by
  by_contra hne
  have hlt:P.length < k₀:= by omega
  have hr:=jq P i₁ hi1_lt hPDA hPD ju hPends.1 hPch;rw [hPends.2] at hr;exact jh P.length hlt i₂ hi2_lo hi2_hi hr
 let r:=P.length;let vP:Fin (r+1)→ Fin c:= fun t =>
  if h:t.val < r then col (P[t.val]'h) else col (M.rev (P[r - 1]'(by omega)))
 have jw:∀ (t:ℕ) (ht:t < r),vP ⟨t,by omega⟩=col (P[t]'ht):= fun t ht=> by
  dsimp only [vP];simp only [ht,↓reduceDIte]
 have jx:∀ (t:ℕ) (ht:t < r),col (M.rev (P[t]'ht))=vP ⟨t+1,by omega⟩:= by
  intro t ht;by_cases hlt:t+1 < r
  · rw [jw (t+1) hlt];exact hPch t hlt
  · have jy:¬ (t+1 < r):= by omega
    dsimp only [vP];simp only [jy,↓reduceDIte];exact cA (fun x=>col (M.rev x)) (by congr 1;omega)
 have jz:vP ⟨0,by omega⟩=col (γ i₁):=(jw 0 ju).trans hPends.1
 have jA:vP ⟨r,by omega⟩=col (γ i₂):= by
  dsimp only [vP];simp only [lt_irrefl,↓reduceDIte];exact hPends.2
 have jB:∀ t:Fin (r+1),reachA t.val (vP t):= by
  intro ⟨t,ht⟩;induction t with
  | zero=>rw [jz];exact ⟨i₁,hi1_lt,rfl⟩
  | succ m ihm =>
   have js:=ihm (by omega)
   have jC:m < r:= by omega
   refine Or.inr ⟨vP ⟨m,by omega⟩,js,?_⟩
   rw [jw m jC,← jx m jC]
   rcases hPDA (P[m]'jC) (List.getElem_mem jC) with h | h
   · exact ⟨P[m]'jC,h,Or.inl ⟨rfl,rfl⟩⟩
   · exact ⟨M.rev (P[m]'jC),h,Or.inr ⟨rfl,by rw [M.rev_inv _ (hPD _ (List.getElem_mem jC))]⟩⟩
 have jD:∀ (t:Fin (r+1)) (m:ℕ),reachA m (vP t)→ reachA (m+(r - t.val)) (col (γ i₂)):= by
  intro ⟨t,ht⟩ m hm;have jE:∀ (d:ℕ) (hd:t+d≤ r),reachA (m+d) (vP ⟨t+d,by omega⟩):= by
   intro d;induction d with
   | zero=>intro _;simpa using hm
   | succ k ihk =>
    intro hle;have js:=ihk (by omega)
    have hlt:t+k < r:= by omega
    refine Or.inr ⟨vP ⟨t+k,by omega⟩,js,?_⟩
    rw [jw (t+k) hlt];have jF:(⟨t+(k+1),by omega⟩:Fin (r+1))=⟨t+k+1,by omega⟩:=Fin.ext (by dsimp only;omega)
    rw [jF,← jx (t+k) hlt]
    rcases hPDA (P[t+k]'hlt) (List.getElem_mem hlt) with h | h
    · exact ⟨P[t+k]'hlt,h,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨M.rev (P[t+k]'hlt),h,Or.inr ⟨rfl,by rw [M.rev_inv _ (hPD _ (List.getElem_mem hlt))]⟩⟩
  have jG:=jE (r - t) (by omega)
  have jF:(⟨t+(r - t),by omega⟩:Fin (r+1))=⟨r,by omega⟩:=Fin.ext (by dsimp only;omega)
  rwa [jF,jA] at jG
 have jH:Injective vP:= by
  intro u₁ u₂ heq
  by_contra hne
  have jI:∃ a b:Fin (r+1),a.val < b.val∧vP a=vP b:= by
   by_cases h:u₁.val < u₂.val
   · exact ⟨u₁,u₂,h,heq⟩
   · exact ⟨u₂,u₁,by have:=Fin.ext_iff.not.mp hne;omega,heq.symm⟩
  obtain ⟨a,b,hab,hvab⟩:=jI;have jJ:reachA a.val (vP b):=hvab ▸ jB a;have jK:=jD b a.val jJ;exact jh (a.val+(r - b.val)) (by have:=b.isLt;omega) i₂ hi2_lo hi2_hi jK
 have jL:∀ (m:ℕ) (j:Fin w) (d:ℕ),reachA m (col (γ j)) →
  reachA (m+d) (col (γ ⟨(j.val+d)%w,nml (by omega)⟩)):= by
  intro m j d;induction d with
  | zero =>
   intro hm;have jF:(⟨(j.val+0)%w,nml (by omega)⟩:Fin w)=j:=Fin.ext (by dsimp only;exact nme j.isLt)
   rw [Nat.add_zero,jF];exact hm
  | succ k ihk =>
   intro hm;have js:=ihk hm
   refine Or.inr ⟨col (γ ⟨(j.val+k)%w,nml (by omega)⟩),js,?_⟩
   refine ⟨γ ⟨(j.val+k)%w,nml (by omega)⟩,hγ_DA _,Or.inl ⟨rfl,?_⟩⟩
   rw [hcyc];exact cA (fun idx=>col (γ idx)) (Fin.ext (by dsimp only;rw [qO,Nat.add_assoc]))
 have jM:∀ (m:ℕ) (j:Fin w) (d:ℕ),reachA m (col (γ ⟨(j.val+d)%w,nml (by omega)⟩)) →
  reachA (m+d) (col (γ j)):= by
  intro m j d;induction d generalizing m with
  | zero =>
   intro hm;have jF:(⟨(j.val+0)%w,nml (by omega)⟩:Fin w)=j:=Fin.ext (by dsimp only;exact nme j.isLt)
   rw [Nat.add_zero];rwa [jF] at hm
  | succ k ihk =>
   intro hm;have h1:reachA (m+1) (col (γ ⟨(j.val+k)%w,nml (by omega)⟩)):= by
    refine Or.inr ⟨col (γ ⟨(j.val+(k+1))%w,nml (by omega)⟩),hm,?_⟩
    refine ⟨γ ⟨(j.val+k)%w,nml (by omega)⟩,hγ_DA _,Or.inr ⟨rfl,?_⟩⟩
    rw [hcyc];exact cA (fun idx=>col (γ idx)) (Fin.ext (by dsimp only;rw [qO,Nat.add_assoc]))
   have h2:=ihk (m+1) h1;have jN:m+1+k=m+(k+1):= by omega
   rwa [jN] at h2
 have jO:∀ (t₁ t₂:Fin (r+1)) (ja jb:Fin w),t₁.val < t₂.val →
  vP t₁=col (γ ja)→ vP t₂=col (γ jb) →
  t₂.val - t₁.val≤ (jb.val+w - ja.val)%w∧t₂.val - t₁.val≤ (ja.val+w - jb.val)%w:= by
  intro t₁ t₂ ja jb hlt h1 h2;constructor
  · by_contra hgt;push Not at hgt
    have jP:reachA t₁.val (col (γ ja)):=h1 ▸ jB t₁;have jQ:reachA (t₁.val+(jb.val+w - ja.val)%w) (col (γ jb)):= by
     have hr:=jL t₁.val ja ((jb.val+w - ja.val)%w) jP;have jF:(⟨(ja.val+(jb.val+w - ja.val)%w)%w,nml (by omega)⟩:Fin w)=jb :=
      Fin.ext (qac w ja.val jb.val ja.isLt jb.isLt)
     rwa [jF] at hr
    have jK:=jD t₂ (t₁.val+(jb.val+w - ja.val)%w) (h2.symm ▸ jQ);exact jh _ (by have:=t₂.isLt;omega) i₂ hi2_lo hi2_hi jK
  · by_contra hgt;push Not at hgt
    have jP:reachA t₁.val (col (γ ja)):=h1 ▸ jB t₁;have jF:(⟨(jb.val+(ja.val+w - jb.val)%w)%w,nml (by omega)⟩:Fin w)=ja :=
     Fin.ext (qac w jb.val ja.val jb.isLt ja.isLt)
    have jQ:reachA (t₁.val+(ja.val+w - jb.val)%w) (col (γ jb)) :=
     jM t₁.val jb ((ja.val+w - jb.val)%w) (jF.symm ▸ jP)
    have jK:=jD t₂ (t₁.val+(ja.val+w - jb.val)%w) (h2.symm ▸ jQ);exact jh _ (by have:=t₂.isLt;omega) i₂ hi2_lo hi2_hi jK
 have jR:∃ (t₁ t₂:Fin (r+1)) (ja jb:Fin w),
  t₁.val < t₂.val∧vP t₁=col (γ ja)∧vP t₂=col (γ jb) ∧
  (∀ u:Fin (r+1),t₁.val < u.val→ u.val < t₂.val→ vP u∉univ.image (fun i=>col (γ i))) ∧
  (t₂.val - t₁.val≥ 2∨((jb.val+w - ja.val)%w≥ 2∧(ja.val+w - jb.val)%w≥ 2)):= by
  by_cases hex_int:∃ u:Fin (r+1),vP u∉univ.image (fun i=>col (γ i))
  · obtain ⟨u,hu_out⟩:=hex_int;have jS:0 < u.val:= by
     by_contra h0;have hu0:u=⟨0,by omega⟩:=Fin.ext (by dsimp only;omega)
     rw [hu0,jz] at hu_out;exact hu_out (mi2 ⟨i₁,mv _,rfl⟩)
    have jT:u.val < r:= by
     by_contra hge;have hur:u=⟨r,by omega⟩:=Fin.ext (by dsimp only;have:=u.isLt;omega)
     rw [hur,jA] at hu_out;exact hu_out (mi2 ⟨i₂,mv _,rfl⟩)
    let S_lo:Finset (Fin (r+1)):=univ.filter (fun t=>t.val < u.val∧vP t∈univ.image (fun i=>col (γ i)));have jU:S_lo.Nonempty:=⟨⟨0,by omega⟩,mf2 ⟨mv _,jS,
     by rw [jz];exact mi2 ⟨i₁,mv _,rfl⟩⟩⟩
    let t₁:=S_lo.max' jU;have jV:=(mf1 (max'_mem S_lo jU)).2;let S_hi:Finset (Fin (r+1)):=univ.filter (fun t=>u.val < t.val∧vP t∈univ.image (fun i=>col (γ i)));have jW:S_hi.Nonempty:=⟨⟨r,by omega⟩,mf2 ⟨mv _,jT,
     by rw [jA];exact mi2 ⟨i₂,mv _,rfl⟩⟩⟩
    let t₂:=S_hi.min' jW;have jX:=(mf1 (min'_mem S_hi jW)).2;obtain ⟨ja,_,hja⟩:=mi1 jV.2;obtain ⟨jb,_,hjb⟩:=mi1 jX.2
    refine ⟨t₁,t₂,ja,jb,by omega,hja.symm,hjb.symm,fun t h1 h2 ht_in=>?_,Or.inl (by omega)⟩
    by_cases htu:t.val < u.val
    · exact not_le.mpr h1 (Finset.le_max' S_lo t (mf2 ⟨mv _,htu,ht_in⟩))
    · by_cases hte:t.val=u.val
      · have:t=u:=Fin.ext hte;rw [this] at ht_in;exact hu_out ht_in
      · exact not_le.mpr h2 (min'_le S_hi t (mf2 ⟨mv _,by omega,ht_in⟩))
  · push Not at hex_int;have jY:∀ t:Fin (r+1),∃ j:Fin w,col (γ j)=vP t:= fun t=> by
     obtain ⟨j,_,hj⟩:=mi1 (hex_int t);exact ⟨j,hj⟩
    let jOf:Fin (r+1)→ Fin w:= fun t=>Classical.choose (jY t);have jZ:∀ t,col (γ (jOf t))=vP t:= fun t=>Classical.choose_spec (jY t);have jaa:jOf ⟨0,by omega⟩=i₁:=hinj ((jZ _).trans jz)
    have jab:jOf ⟨r,by omega⟩=i₂:=hinj ((jZ _).trans jA)
    by_contra hno;push Not at hno
    have jac:∀ (t:ℕ) (ht:t < r),
     (jOf ⟨t+1,by omega⟩).val=((jOf ⟨t,by omega⟩).val+1)%w ∨
     (jOf ⟨t,by omega⟩).val=((jOf ⟨t+1,by omega⟩).val+1)%w:= by
     intro t ht;have jad:=hno ⟨t,by omega⟩ ⟨t+1,by omega⟩ (jOf ⟨t,by omega⟩) (jOf ⟨t+1,by omega⟩)
      (by dsimp only;omega) (jZ _).symm (jZ _).symm (fun u h1 h2=> by dsimp only at h1 h2;omega)
     have jae:jOf ⟨t,by omega⟩≠jOf ⟨t+1,by omega⟩:= fun h=> by
      have:=cA Fin.val (jH ((jZ _).symm.trans ((cA (fun k=>col (γ k)) h).trans (jZ _))))
      dsimp only at this;omega
     have jaf:(jOf ⟨t,by omega⟩).val≠(jOf ⟨t+1,by omega⟩).val:= fun h=>jae (Fin.ext h)
     have jag:¬ ((jOf ⟨t+1,by omega⟩).val+w - (jOf ⟨t,by omega⟩).val)%w≥ 2 ∨
      ¬ ((jOf ⟨t,by omega⟩).val+w - (jOf ⟨t+1,by omega⟩).val)%w≥ 2:= by
      by_contra hboth;push Not at hboth;have:=jad.2 hboth.1;omega
     rcases jag with h1 | h2
     · left;have hd1:((jOf ⟨t+1,by omega⟩).val+w - (jOf ⟨t,by omega⟩).val)%w=1:= by
        rw [qas w _ _ (jOf _).isLt (jOf _).isLt] at h1 ⊢;split_ifs at h1 ⊢ <;> omega
       have:=qac w (jOf ⟨t,by omega⟩).val (jOf ⟨t+1,by omega⟩).val (jOf _).isLt (jOf _).isLt
       rw [hd1] at this;exact this.symm
     · right;have hd1:((jOf ⟨t,by omega⟩).val+w - (jOf ⟨t+1,by omega⟩).val)%w=1:= by
        rw [qas w _ _ (jOf _).isLt (jOf _).isLt] at h2 ⊢;split_ifs at h2 ⊢ <;> omega
       have:=qac w (jOf ⟨t+1,by omega⟩).val (jOf ⟨t,by omega⟩).val (jOf _).isLt (jOf _).isLt
       rw [hd1] at this;exact this.symm
    have jah:∀ t:ℕ,(ht:t≤ r) →
     ((jOf ⟨t,by omega⟩).val+w - i₁.val)%w≤ t∨(i₁.val+w - (jOf ⟨t,by omega⟩).val)%w≤ t:= by
     intro t;induction t with
     | zero =>
      intro _;left;rw [jaa,qas w i₁.val i₁.val i₁.isLt i₁.isLt];simp
     | succ m ihm =>
      intro hm;have js:=ihm (by omega)
      have jai:=jac m (by omega)
      set a0:=(jOf ⟨m,by omega⟩).val
      set a1:=(jOf ⟨m+1,by omega⟩).val
      have ha0:a0 < w:=(jOf ⟨m,by omega⟩).isLt
      have ha1:a1 < w:=(jOf ⟨m+1,by omega⟩).isLt
      rw [qas w i₁.val a0 i₁.isLt ha0,qas w a0 i₁.val ha0 i₁.isLt] at js;rw [qas w i₁.val a1 i₁.isLt ha1,qas w a1 i₁.val ha1 i₁.isLt]
      rcases jai with h1 | h2
      · rw [qar w a0 1 ha0 (by omega)] at h1
        rcases js with hp | hp <;> split_ifs at h1 hp ⊢ <;> first | (left;omega) | (right;omega)
      · rw [qar w a1 1 ha1 (by omega)] at h2
        rcases js with hp | hp <;> split_ifs at h2 hp ⊢ <;> first | (left;omega) | (right;omega)
    have jG:=jah r (le_refl r);rw [jab,qas w i₁.val i₂.val i₁.isLt i₂.isLt,qas w i₂.val i₁.val i₂.isLt i₁.isLt] at jG
    rcases jG with h1 | h1 <;> split_ifs at h1 <;> omega
 obtain ⟨t₁,t₂,ja,jb,ht12,hja,hjb,hint_disj,hseg_big⟩:=jR;have jaj:=jO t₁ t₂ ja jb ht12 hja hjb;have jak:ja≠jb:= fun h=> by
  have:=cA Fin.val (jH (hja.trans ((cA (fun k=>col (γ k)) h).trans hjb.symm)))
  omega
 let P':=(P.drop t₁.val).take (t₂.val - t₁.val);have jal:P'.length=t₂.val - t₁.val:= by
  dsimp only [P'];rw [List.length_take,List.length_drop];have:=t₂.isLt;omega
 have jam:0 < P'.length:= by rw [jal];omega
 have jan:∀ (k:ℕ) (hk:k < P'.length),P'[k]'hk=P[t₁.val+k]'(by have:=t₂.isLt;omega):= by
  intro k hk;dsimp only [P'];rw [List.getElem_take,List.getElem_drop]
 have jao:∀ k:ℕ,1≤ k→ (hk:k < P'.length)→ col (P'[k]'hk)∉univ.image (fun i=>col (γ i)):= by
  intro k hk1 hk;rw [jan k hk,← jw (t₁.val+k) (by have:=t₂.isLt;omega)]
  exact hint_disj ⟨t₁.val+k,by have:=t₂.isLt;omega⟩ (by dsimp only;omega) (by dsimp only;omega)
 have jap:∀ p∈P',p∈DA∧M.rev p∈DA:= by
  intro p hp;obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.mp hp;rw [jan k hk];have hpM:P[t₁.val+k]'(by have:=t₂.isLt;omega)∈M.D:=hPD _ (List.getElem_mem _)
  have jaq:∀ q∈M.D,col q=col (P[t₁.val+k]'(by have:=t₂.isLt;omega)) →
   col (M.rev q)=col (M.rev (P[t₁.val+k]'(by have:=t₂.isLt;omega)))→ q∉qaI M A:= by
   intro q _ hcq hcrq hqbd;rw [hbd] at hqbd;obtain ⟨j,_,rfl⟩:=mi1 hqbd
   by_cases hk0:k=0
   · subst hk0;have jar:j=ja:=hinj (hcq.trans ((jw t₁.val (by have:=t₂.isLt;omega)).symm.trans hja))
     subst j
     by_cases hlen1:P'.length=1
     · have jas:t₂.val=t₁.val+1:= by omega
       have jF:(⟨t₁.val+1,by omega⟩:Fin (r+1))=t₂:=Fin.ext (by dsimp only;omega)
       have jat:col (M.rev (γ ja))=col (γ jb):= by
        have jn:P[t₁.val+0]'(by have:=t₂.isLt;omega)=P[t₁.val]'(by have:=t₂.isLt;omega):= by congr 1
        rw [hcrq,jn,jx t₁.val (by omega),jF,hjb]
       rw [hcyc] at jat;have jau:=cA Fin.val (hinj jat);dsimp only at jau
       rcases hseg_big with hge2 | ⟨hgeL,_⟩
       · omega
       · rw [qas w ja.val jb.val ja.isLt jb.isLt] at hgeL;rw [qar w ja.val 1 ja.isLt (by omega)] at jau
         split_ifs at hgeL jau <;> omega
     · have jat:col (M.rev (γ ja))=col (P'[1]'(by omega)):= by
        have jn:P[t₁.val+0]'(by have:=t₂.isLt;omega)=P[t₁.val]'(by have:=t₂.isLt;omega):= by congr 1
        rw [hcrq,jn,jan 1 (by omega),hPch t₁.val (by have:=t₂.isLt;omega)]
       rw [hcyc] at jat;exact jao 1 (le_refl 1) (by omega) (show col (P'[1]'(by omega))∈univ.image (fun i=>col (γ i)) from
        mi2 ⟨_,mv _,jat⟩)
   · exact jao k (by omega) hk (show col (P'[k]'hk)∈univ.image (fun i=>col (γ i)) from
      mi2 ⟨j,mv _,by rw [jan k hk];exact hcq⟩)
  rcases hPDA _ (List.getElem_mem _) with h1 | h2
  · refine ⟨h1,?_⟩;by_contra jy;exact jaq _ hpM rfl rfl (mf2 ⟨h1,jy⟩)
  · refine ⟨?_,h2⟩;by_contra jy
    have jav:M.rev (P[t₁.val+k]'(by have:=t₂.isLt;omega))∈qaI M A :=
     mf2 ⟨h2,by rw [M.rev_inv _ hpM];exact jy⟩
    rw [hbd] at jav;obtain ⟨j,_,hj⟩:=mi1 jav
    by_cases hkl:k+1=P'.length
    · have jF:(⟨t₁.val+k+1,by omega⟩:Fin (r+1))=t₂:=Fin.ext (by dsimp only;omega)
      have jar:j=jb:=hinj (by dsimp only;rw [hj,jx (t₁.val+k) (by omega),jF,hjb])
      subst j
      by_cases hk0:k=0
      · subst hk0;have jat:col (M.rev (γ jb))=col (γ ja):= by
         have jn:P[t₁.val+0]'(by have:=t₂.isLt;omega)=P[t₁.val]'(by have:=t₂.isLt;omega):= by congr 1
         rw [hj,M.rev_inv _ hpM,jn,← jw t₁.val (by omega),hja]
        rw [hcyc] at jat;have jau:=cA Fin.val (hinj jat);dsimp only at jau
        rcases hseg_big with hge2 | ⟨_,hgeR⟩
        · omega
        · rw [qas w jb.val ja.val jb.isLt ja.isLt] at hgeR;rw [qar w jb.val 1 jb.isLt (by omega)] at jau
          split_ifs at hgeR jau <;> omega
      · have jat:col (M.rev (γ jb))=col (P'[k]'hk):= by rw [hj,M.rev_inv _ hpM,jan k hk]
        rw [hcyc] at jat;exact jao k (by omega) hk (show col (P'[k]'hk)∈univ.image (fun i=>col (γ i)) from
         mi2 ⟨_,mv _,jat⟩)
    · have jat:col (γ j)=col (P'[k+1]'(by omega)):= by
       rw [hj,jan (k+1) (by omega)]
       have hch:=hPch (t₁.val+k) (by have:=t₂.isLt;omega)
       have jn:P[t₁.val+k+1]'(by have:=t₂.isLt;omega)=P[t₁.val+(k+1)]'(by have:=t₂.isLt;omega):= by
        congr 1
       exact hch.trans (cA col jn)
      exact jao (k+1) (by omega) (by omega) (show col (P'[k+1]'(by omega))∈univ.image (fun i=>col (γ i)) from
       mi2 ⟨j,mv _,jat⟩)
 have jaw:col (P'[0]'jam)=col (γ ja):= by
  rw [jan 0 jam];have jn:P[t₁.val+0]'(by have:=t₂.isLt;omega)=P[t₁.val]'(by have:=t₂.isLt;omega):= by congr 1
  rw [jn,← jw t₁.val (by have:=t₂.isLt;omega),hja]
 have jax:col (M.rev (P'[P'.length - 1]'(by omega)))=col (γ jb):= by
  rw [jan (P'.length - 1) (by omega),jx (t₁.val+(P'.length - 1)) (by omega)]
  have jF:(⟨t₁.val+(P'.length - 1)+1,by omega⟩:Fin (r+1))=t₂:=Fin.ext (by dsimp only;omega)
  rw [jF,hjb]
 have jay:∀ k:ℕ,(hk:k+1 < P'.length)→ col (M.rev (P'[k]'(by omega)))=col (P'[k+1]'hk):= by
  intro k hk;rw [jan k (by omega),jan (k+1) hk]
  have hch:=hPch (t₁.val+k) (by have:=t₂.isLt;omega)
  have jn:P[t₁.val+k+1]'(by have:=t₂.isLt;omega)=P[t₁.val+(k+1)]'(by have:=t₂.isLt;omega):= by
   congr 1
  exact hch.trans (cA col jn)
 have jaz:Injective (fun k:Fin (P'.length+1) =>
  if h:k.val < P'.length then col (P'[k.val]'h) else col (M.rev (P'[P'.length - 1]'(by omega)))):= by
  intro u₁ u₂ heq;dsimp only at heq;have jaA:∀ k:Fin (P'.length+1),
   (if h:k.val < P'.length then col (P'[k.val]'h) else col (M.rev (P'[P'.length - 1]'(by omega)))) =
   vP ⟨t₁.val+k.val,by have:=k.isLt;have:=t₂.isLt;omega⟩:= by
   intro k;split_ifs with hk
   · rw [jan k.val hk,← jw (t₁.val+k.val) (by omega)]
   · rw [jan (P'.length - 1) (by omega),jx (t₁.val+(P'.length - 1)) (by omega)]
     exact cA vP (Fin.ext (by dsimp only;have:=k.isLt;omega))
  rw [jaA u₁,jaA u₂] at heq;have jau:=cA Fin.val (jH heq);dsimp only at jau;ext;omega
 have jaB:(jb.val+w - ja.val)%w+(ja.val+w - jb.val)%w=w :=
  qM w ja.val jb.val ja.isLt jb.isLt (fun h=>jak (Fin.ext h))
 have jaC:1≤ (jb.val+w - ja.val)%w:= by
  rw [qas w ja.val jb.val ja.isLt jb.isLt]
  have:ja.val≠jb.val:= fun h=>jak (Fin.ext h);split_ifs <;> omega
 have jaD:1≤ (ja.val+w - jb.val)%w:= by
  rw [qas w jb.val ja.val jb.isLt ja.isLt]
  have:ja.val≠jb.val:= fun h=>jak (Fin.ext h);split_ifs <;> omega
 have jaE:3≤ (jb.val+w - ja.val)%w+P'.length:= by rcases hseg_big with h | ⟨h,_⟩ <;> omega
 have jaF:3≤ (ja.val+w - jb.val)%w+P'.length:= by rcases hseg_big with h | ⟨_,h⟩ <;> omega
 obtain ⟨A_L,A_R,hALsub,hARsub,hALR_disj,hALR_un,hALne,hARne,
  ⟨γL,hγL_bd,hγL_inj,hγL_cyc,_⟩,⟨γR,hγR_bd,hγR_inj,hγR_cyc,_⟩⟩ :=
  qW M col hg horb hAsub hAcne hw3 γ hbd hinj hcyc ja jb jak P' jam
   jap jaw jax jay jaz jao jaE jaF
 have jaG:(M.qbL \ A_L).Nonempty:= by
  obtain ⟨F₀,hF₀⟩:=hAcne;exact ⟨F₀,ms2 ⟨(ms1 hF₀).1,fun h=>(ms1 hF₀).2 (hALsub h)⟩⟩
 have jaH:(M.qbL \ A_R).Nonempty:= by
  obtain ⟨F₀,hF₀⟩:=hAcne;exact ⟨F₀,ms2 ⟨(ms1 hF₀).1,fun h=>(ms1 hF₀).2 (hARsub h)⟩⟩
 exact ⟨A_L,A_R,hALsub,hARsub,hALR_disj,hALR_un,hALne,hARne,
  ⟨hALsub.trans hAsub,hALne,jaG,_,γL,jaE,by omega,hγL_bd,hγL_inj,hγL_cyc⟩,
  ⟨hARsub.trans hAsub,hARne,jaH,_,γR,jaF,by omega,hγR_bd,hγR_inj,hγR_cyc⟩⟩
open Classical in
lemma qx {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hg:M.qbJ) (hsimp:M.qbD)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 (htri:∀ d∈M.D,M.face (M.face (M.face d))=d∧(qau M.D M.face d).card=3)
 (hc7:7≤ c)
 {A:Finset (Finset α)} (hAsub:A⊆M.qbL) (hAcne:(M.qbL \ A).Nonempty)
 {w:ℕ} (hw_lo:8*(Nat.sqrt c+1) - 1≤ w) (hw_hi:w≤ 8*(Nat.sqrt c+1))
 (γ:Fin w→ α)
 (hbd:qaI M A=univ.image γ)
 (hinj:Injective (fun i=>col (γ i)))
 (hcyc:∀ i:Fin w,col (M.rev (γ i))=col (γ ⟨(i.val+1)%w,nml (Nat.zero_lt_of_lt i.isLt)⟩))
 (hA2_reach :
  let s:=Nat.sqrt c+1;let DA:=A.biUnion id;let adjA:Fin c→ Fin c→ Prop:= fun x y =>
   ∃ d∈DA,(col d=x∧col (M.rev d)=y)∨(col d=y∧col (M.rev d)=x)
  let reachA:ℕ→ Fin c→ Prop:=Nat.rec
   (fun x=>∃ i:Fin w,i.val < 2*s∧col (γ i)=x)
   (fun _ prev x=>prev x∨∃ y,prev y∧adjA y x)
  ∀ i:Fin w,4*s≤ i.val→ i.val < 6*s→ ¬ reachA s (col (γ i))) :
 ∃ A₁ A₂:Finset (Finset α),
  A₁⊆A∧A₂⊆A∧Disjoint A₁ A₂∧A₁∪A₂=A ∧
  A₁.Nonempty∧A₂.Nonempty ∧
  qan M col (8*(Nat.sqrt c+1)) A₁∧qan M col (8*(Nat.sqrt c+1)) A₂:= by
 classical
 let s:=Nat.sqrt c+1;have hs3:3≤ s:= by
  dsimp only [s];have h2:2≤ Nat.sqrt c:=(Nat.le_sqrt).mpr (by omega);omega
 have hsq:c < s*s:= by dsimp only [s];exact Nat.lt_succ_sqrt c
 have hw3:3≤ w:= by omega
 let DA:=A.biUnion id;have ja:∀ d∈DA,d∈M.D:= fun d hd=>((qT M hAsub d).mp hd).1;have hγ_bd:∀ i:Fin w,γ i∈qaI M A:= fun i=> by rw [hbd];exact mi2 ⟨i,mv _,rfl⟩
 have hγ_DA:∀ i:Fin w,γ i∈DA:= fun i=>(mf1 (hγ_bd i)).1;have hγ_D:∀ i:Fin w,γ i∈M.D:= fun i=>ja _ (hγ_DA i);let adjA:Fin c→ Fin c→ Prop:= fun x y =>
  ∃ d∈DA,(col d=x∧col (M.rev d)=y)∨(col d=y∧col (M.rev d)=x)
 let reachA:ℕ→ Fin c→ Prop:=Nat.rec
  (fun x=>∃ i:Fin w,i.val < 2*s∧col (γ i)=x)
  (fun _ prev x=>prev x∨∃ y,prev y∧adjA y x)
 have jb:∀ k x,reachA (k+1) x↔reachA k x∨∃ y,reachA k y∧adjA y x:= fun _ _=>Iff.rfl;have jc:∀ k₁ k₂ x,k₁≤ k₂→ reachA k₁ x→ reachA k₂ x:= by
  intro k₁ k₂ x hle hx
  induction k₂ with
  | zero =>
   have hk:k₁=0:= by omega
   subst hk;exact hx
  | succ m ih =>
   by_cases h:k₁≤ m
   · exact Or.inl (ih h)
   · have hk:k₁=m+1:= by omega
     subst hk;exact hx
 let L:ℕ→ Finset (Fin c):= fun k =>
  @Finset.filter _ (fun x=>reachA k x∧¬ reachA (k - 1) x) (fun _=>Classical.propDecidable _) univ
 have jd:∀ k₁ k₂:ℕ,1≤ k₁→ 1≤ k₂→ k₁≠k₂→ Disjoint (L k₁) (L k₂):= by
  intro k₁ k₂ h1 h2 hne;rw [disjoint_left];intro x hx1 hx2;dsimp only [L] at hx1 hx2;have hx1':=((@mem_filter _ _ (fun _=>Classical.propDecidable _) univ x).mp hx1).2;have hx2':=((@mem_filter _ _ (fun _=>Classical.propDecidable _) univ x).mp hx2).2
  by_cases hlt:k₁ < k₂
  · exact hx2'.2 (jc k₁ (k₂ - 1) x (by omega) hx1'.1)
  · exact hx1'.2 (jc k₂ (k₁ - 1) x (by omega) hx2'.1)
 have jg:∃ k₀:ℕ,1≤ k₀∧k₀≤ s∧(L k₀).card < s:= by
  by_contra hno;push Not at hno
  have jh:((Icc 1 s).biUnion L).card=(Icc 1 s).sum (fun k=>(L k).card) :=
   card_biUnion (fun a ha b hb hab=>jd a b (mem_Icc.mp ha).1 (mem_Icc.mp hb).1 hab)
  have ji:s*s≤ (Icc 1 s).sum (fun k=>(L k).card):= by
   calc s*s=(Icc 1 s).card*s:= by rw [Nat.card_Icc,Nat.add_sub_cancel]
    _=(Icc 1 s).sum (fun _=>s):= by rw [sum_const,smul_eq_mul]
    _≤ (Icc 1 s).sum (fun k=>(L k).card):=sum_le_sum (fun k hk =>
       hno k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
  have jj:((Icc 1 s).biUnion L).card≤ c:= by
   calc ((Icc 1 s).biUnion L).card≤ (univ:Finset (Fin c)).card:=card_le_univ _
    _=c:=Fintype.card_fin c
  omega
 obtain ⟨k₀,hk0_lo,hk0_hi,hLk0_lt⟩:=jg;let U:Finset (Fin c):=@Finset.filter _ (fun x=>reachA (k₀ - 1) x) (fun _=>Classical.propDecidable _) univ;have jk:∀ x,x∈U↔reachA (k₀ - 1) x:= fun x=> by
  dsimp only [U];exact ⟨fun h=>((@mem_filter _ _ (fun _=>Classical.propDecidable _) univ x).mp h).2,
   fun h=>(@mem_filter _ _ (fun _=>Classical.propDecidable _) univ x).mpr ⟨mv _,h⟩⟩
 have jl:∀ x,x∈L k₀↔reachA k₀ x∧¬ reachA (k₀ - 1) x:= fun x=> by
  dsimp only [L];exact ⟨fun h=>((@mem_filter _ _ (fun _=>Classical.propDecidable _) univ x).mp h).2,
   fun h=>(@mem_filter _ _ (fun _=>Classical.propDecidable _) univ x).mpr ⟨mv _,h⟩⟩
 let A_red:Finset (Finset α):=A.filter (fun F=>∃ d∈F,col d∈U);have jm:A_red⊆A:=filter_subset _ _;have jn:A_red⊆M.qbL:=jm.trans hAsub;let H:Finset α:=(qaI M A_red).filter (fun d=>M.rev d∈DA);let S_int:Finset α:=H∪H.image M.rev;have jo:∀ d∈H,d∈M.D:= fun d hd=>qaf M jn (mf1 hd).1;have jp:∀ d∈H,d∈DA∧M.rev d∈DA:= fun d hd =>
  ⟨biUnion_subset_biUnion_of_subset_left id jm (mf1 (mf1 hd).1).1,
   (mf1 hd).2⟩
 have jq:Disjoint H (H.image M.rev):= by
  rw [disjoint_left];intro d h1 h2;obtain ⟨x,hx,rfl⟩:=mi1 h2;exact (mf1 (mf1 hx).1).2 (mf1 (mf1 h1).1).1
 have jr:∀ d∈H,col d∈L k₀∧col (M.rev d)∈L k₀:= by
  intro d hd;have js:=(mf1 hd).1;have jt:=(mf1 js).1;have ju:=(mf1 js).2;have jv:=(mf1 hd).2;obtain ⟨hdD,hFR⟩:=(qT M jn d).mp jt;obtain ⟨hrdD,hFrA⟩:=(qT M hAsub (M.rev d)).mp jv;have jw:qau M.D M.face (M.rev d)∉A_red:= fun hm =>
   ju ((qT M jn _).mpr ⟨hrdD,hm⟩)
  have jx:=qam M col hsimp horb htri hrdD;have jy:col d∉U:= by
   intro hmem;have hm1:M.face (M.rev d)∈qau M.D M.face (M.rev d):= by rw [jx.2.2.2.1];simp
   have hc1:col (M.face (M.rev d))=col d:= by rw [jx.2.2.2.2.1,M.rev_inv d hdD]
   exact jw (mf2 ⟨hFrA,M.face (M.rev d),hm1,hc1 ▸ hmem⟩)
  have jz:col (M.rev d)∉U:= by
   intro hmem;have hm0:M.rev d∈qau M.D M.face (M.rev d):= by rw [jx.2.2.2.1];simp
   exact jw (mf2 ⟨hFrA,M.rev d,hm0,hmem⟩)
  obtain ⟨q,hqF,hcqU⟩:=(mf1 hFR).2;have jA:=qam M col hsimp horb htri hdD;rw [jA.2.2.2.1] at hqF;simp only [mem_insert,mem_singleton] at hqF;have jB:q=M.face (M.face d):= by
   rcases hqF with rfl | rfl | rfl
   · exact ab hcqU jy
   · exact ab (jA.2.2.2.2.1 ▸ hcqU) jz
   · rfl
  subst jB;have jC:M.face (M.face d)∈DA:=(qT M hAsub _).mpr ⟨jA.2.1,
   ((qE M.D M.face M.qbv hdD jA.2.1).mpr ⟨2,rfl⟩).symm ▸ (mf1 hFR).1⟩
  have jD:M.face d∈DA:=(qT M hAsub _).mpr ⟨jA.1,
   ((qE M.D M.face M.qbv hdD jA.1).mpr ⟨1,rfl⟩).symm ▸ (mf1 hFR).1⟩
  have jE:reachA k₀ (col d):= by
   have jF:k₀ - 1+1=k₀:= by omega
   rw [← jF,jb];exact Or.inr ⟨col (M.face (M.face d)),(jk _).mp hcqU,
    ⟨M.face (M.face d),jC,Or.inl ⟨rfl,jA.2.2.2.2.2.2.1.symm⟩⟩⟩
  have jG:reachA k₀ (col (M.rev d)):= by
   have jF:k₀ - 1+1=k₀:= by omega
   rw [← jF,jb];exact Or.inr ⟨col (M.face (M.face d)),(jk _).mp hcqU,
    ⟨M.face d,jD,Or.inr ⟨jA.2.2.2.2.1,jA.2.2.2.2.2.1.symm⟩⟩⟩
  exact ⟨(jl _).mpr ⟨jE,fun h=>jy ((jk _).mpr h)⟩,
   (jl _).mpr ⟨jG,fun h=>jz ((jk _).mpr h)⟩⟩
 have jH:∀ d∈S_int,col d∈L k₀∧col (M.rev d)∈L k₀:= by
  intro d hd;rcases mu1 hd with h1 | h2
  · exact jr d h1
  · obtain ⟨x,hx,rfl⟩:=mi1 h2;rw [M.rev_inv x (jo x hx)];exact (jr x hx).symm
 have jI:∀ d∈S_int,d∈M.D:= by
  intro d hd;rcases mu1 hd with h1 | h2
  · exact jo d h1
  · obtain ⟨x,hx,rfl⟩:=mi1 h2;exact M.rev_mem x (jo x hx)
 have jJ:∀ d∈S_int,M.rev d∈S_int:= by
  intro d hd;rcases mu1 hd with h1 | h2
  · exact mem_union_right _ (mi2 ⟨d,h1,rfl⟩)
  · obtain ⟨x,hx,rfl⟩:=mi1 h2;rw [M.rev_inv x (jo x hx)];exact mem_union_left _ hx
 let H_ext:Finset α:=(qaI M A_red).filter (fun d=>M.rev d∉DA);let S_ext:Finset α:=H_ext∪H_ext.image M.rev;have jK:H_ext⊆qaI M A:= fun d hd=> by
  obtain ⟨h1,h2⟩:=mf1 hd;exact mf2 ⟨biUnion_subset_biUnion_of_subset_left id jm (mf1 h1).1,h2⟩
 have jL:∀ i:Fin w,γ i∈H_ext↔qau M.D M.face (γ i)∈A_red:= by
  intro i;simp only [H_ext,qaI,mem_filter];rw [qT M jn];have jM:M.rev (γ i)∉DA:=(mf1 (hγ_bd i)).2;have jN:M.rev (γ i)∉A_red.biUnion id:= fun h=>jM (biUnion_subset_biUnion_of_subset_left id jm h);exact ⟨fun h=>h.1.1.2,fun h=>⟨⟨⟨hγ_D i,h⟩,jN⟩,jM⟩⟩
 have jO:M.qbC A_red=S_int∪S_ext:= by
  rw [qh M jn];ext d;simp only [S_int,S_ext,H,H_ext,mem_union,mem_image,mem_filter];constructor
  · rintro (h | ⟨x,hx,rfl⟩)
    · by_cases hr:M.rev d∈DA
      · exact Or.inl (Or.inl ⟨h,hr⟩)
      · exact Or.inr (Or.inl ⟨h,hr⟩)
    · by_cases hr:M.rev x∈DA
      · exact Or.inl (Or.inr ⟨x,⟨hx,hr⟩,rfl⟩)
      · exact Or.inr (Or.inr ⟨x,⟨hx,hr⟩,rfl⟩)
  · rintro ((⟨h,_⟩ | ⟨x,⟨hx,_⟩,rfl⟩) | (⟨h,_⟩ | ⟨x,⟨hx,_⟩,rfl⟩))
    · exact Or.inl h
    · exact Or.inr ⟨x,hx,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨x,hx,rfl⟩
 have jP:Disjoint S_int S_ext:= by
  rw [disjoint_left];intro d h1 h2;have jQ:d∈DA∧M.rev d∈DA:= by
   rcases mu1 h1 with h | h
   · exact jp d h
   · obtain ⟨x,hx,rfl⟩:=mi1 h;rw [M.rev_inv x (jo x hx)];exact (jp x hx).symm
  rcases mu1 h2 with h | h
  · exact (mf1 h).2 jQ.2
  · obtain ⟨x,hx,rfl⟩:=mi1 h;exact (mf1 hx).2 jQ.1
 let degH:Fin c→ ℕ:= fun v=>(S_int.filter (fun d=>col d=v)).card;have jR:∀ v:Fin c,
  Even (degH v)↔Even (S_ext.filter (fun d=>col d=v)).card:= by
  intro v;have jS:Even ((M.qbC A_red).filter (fun d=>col d=v)).card:= by
   by_cases hexv:∃ dv∈M.D,col dv=v
   · obtain ⟨dv,hdv,rfl⟩:=hexv;have jT:=(mf1 (M.qaW A_red)).2 dv hdv;have heq:M.qbC A_red∩qau M.D M.rot dv=(M.qbC A_red).filter (fun d=>col d=col dv):= by
      ext d;simp only [mem_inter,mem_filter,qau];constructor
      · rintro ⟨h1,h2,h3⟩;exact ⟨h1,((horb dv hdv d h2).mp h3).symm⟩
      · rintro ⟨h1,h2⟩;have hdD:=(mf1 h1).1;exact ⟨h1,hdD,(horb dv hdv d hdD).mpr h2.symm⟩
     rwa [heq] at jT
   · have hem:(M.qbC A_red).filter (fun d=>col d=v)=∅:= by
      ext d;simp only [mem_filter,notMem_empty,iff_false,not_and];intro h1 h2;exact hexv ⟨d,(mf1 h1).1,h2⟩
     rw [hem,card_empty];exact ⟨0,rfl⟩
  rw [jO,Finset.filter_union,card_union_of_disjoint
   (Finset.disjoint_filter_filter jP),Nat.even_add] at jS
  exact jS
 have jU:∀ v:Fin c,v∉univ.image (fun i=>col (γ i)) →
  S_ext.filter (fun d=>col d=v)=∅:= by
  intro v hv;ext d;simp only [mem_filter,notMem_empty,iff_false,not_and];intro hd hcv;rcases mu1 hd with h1 | h2
  · have jV:=jK h1;rw [hbd] at jV;obtain ⟨i,_,rfl⟩:=mi1 jV;exact hv (mi2 ⟨i,mv _,hcv⟩)
  · obtain ⟨x,hx,rfl⟩:=mi1 h2;have jV:=jK hx;rw [hbd] at jV;obtain ⟨i,_,rfl⟩:=mi1 jV;rw [hcyc i] at hcv;exact hv (mi2 ⟨_,mv _,hcv⟩)
 have jW:∀ v:Fin c,v∉univ.image (fun i=>col (γ i))→ Even (degH v):= fun v hv=> by
  rw [jR v,jU v hv,card_empty];exact ⟨0,rfl⟩
 have jX:∀ i:Fin w,i.val < 2*s→ col (γ i)∉L k₀:= by
  intro i hi hmem;exact ((jl _).mp hmem).2 (jc 0 (k₀ - 1) _ (Nat.zero_le _) ⟨i,hi,rfl⟩)
 have jY:∀ i:Fin w,4*s≤ i.val→ i.val < 6*s→ col (γ i)∉L k₀:= by
  intro i h1 h2 hmem;exact hA2_reach i h1 h2 (jc k₀ s _ hk0_hi ((jl _).mp hmem).1)
 have jZ:∀ v:Fin c,v∉L k₀→ degH v=0:= by
  intro v hv;dsimp only [degH];rw [card_eq_zero];ext d;simp only [mem_filter,notMem_empty,iff_false,not_and];intro hd hcv;exact hv (hcv ▸ (jH d hd).1)
 have jaa:∀ i:Fin w,
  Odd (degH (col (γ i))) ↔
   (qau M.D M.face (γ i)∈A_red) ≠
   (qau M.D M.face (γ ⟨(i.val+w - 1)%w,nml (by omega)⟩)∈A_red):= by
  intro i;rw [← Nat.not_even_iff_odd,jR (col (γ i))];let ip:Fin w:=⟨(i.val+w - 1)%w,nml (by omega)⟩
  have jab:col (M.rev (γ ip))=col (γ i):= by
   rw [hcyc ip];refine cA (fun k=>col (γ k)) (Fin.ext ?_);dsimp only [ip];rw [qO]
   have:=i.isLt
   by_cases hi0:i.val=0
   · rw [hi0,Nat.zero_add,Nat.sub_add_cancel (by omega),Nat.mod_self]
   · have:i.val+w - 1+1=i.val+w:= by omega
     rw [this,Nat.add_mod_right,nme i.isLt]
  have jac:S_ext.filter (fun d=>col d=col (γ i)) =
   (if γ i∈H_ext then {γ i} else ∅)∪(if γ ip∈H_ext then {M.rev (γ ip)} else ∅):= by
   ext d;simp only [mem_filter,mem_union];constructor
   · rintro ⟨hd,hcd⟩
     rcases mu1 hd with h1 | h2
     · have jV:=jK h1;rw [hbd] at jV;obtain ⟨j,_,rfl⟩:=mi1 jV;have hj:j=i:=hinj hcd;subst hj;exact Or.inl (by simp [h1])
     · obtain ⟨x,hx,rfl⟩:=mi1 h2;have jV:=jK hx;rw [hbd] at jV;obtain ⟨j,_,rfl⟩:=mi1 jV;rw [hcyc j] at hcd;have jad:=cA Fin.val (hinj hcd);dsimp only at jad;have hj:j=ip:=Fin.ext (by
        dsimp only [ip];rw [qar w j.val 1 j.isLt (by omega)] at jad
        have:=j.isLt;have:=i.isLt
        by_cases hjw:j.val+1 < w
        · simp only [hjw,↓reduceIte] at jad;rw [show i.val+w - 1=j.val+w by omega,Nat.add_mod_right,nme j.isLt]
        · simp only [hjw,↓reduceIte] at jad;have jae:j.val=w - 1:= by omega
          have hi0:i.val=0:= by omega
          rw [hi0,Nat.zero_add,nme (by omega),jae])
       subst hj;exact Or.inr (by simp [hx])
   · rintro (h1 | h2)
     · split_ifs at h1 with hm
       · simp at h1;subst h1;exact ⟨mem_union_left _ hm,rfl⟩
       · simp at h1
     · split_ifs at h2 with hm
       · simp at h2;subst h2;exact ⟨mem_union_right _ (mi2 ⟨γ ip,hm,rfl⟩),jab⟩
       · simp at h2
  have jaf:γ i≠M.rev (γ ip):= fun h=>(mf1 (hγ_bd ip)).2 (h ▸ hγ_DA i);rw [jac];simp only [jL];dsimp only [ip] at jaf ⊢
  by_cases h1:qau M.D M.face (γ i)∈A_red <;> by_cases h2:qau M.D M.face (γ ⟨(i.val+w - 1)%w,nml (Nat.zero_lt_of_lt i.isLt)⟩)∈A_red
  · simp only [h1,h2,↓reduceIte,singleton_union,card_pair jaf];exact ⟨fun h=>ab ⟨1,rfl⟩ h,fun hne=>ab rfl hne⟩
  · simp only [h1,h2,↓reduceIte,union_empty,card_singleton];exact ⟨fun _=> by simp,fun _=> by decide⟩
  · simp only [h1,h2,↓reduceIte,empty_union,card_singleton];exact ⟨fun _=> by simp,fun _=> by decide⟩
  · simp only [h1,h2,↓reduceIte,union_empty,card_empty];exact ⟨fun h=>ab ⟨0,rfl⟩ h,fun hne=>ab rfl hne⟩
 have jag:qau M.D M.face (γ ⟨2*s - 1,by omega⟩)∈A_red:= by
  refine mf2 ⟨((qT M hAsub _).mp (hγ_DA _)).2,γ ⟨2*s - 1,by omega⟩,
   mf2 ⟨hγ_D _,(qaj M.D M.face M.qbv).1 _ (hγ_D _)⟩,?_⟩
  exact (jk _).mpr (jc 0 (k₀ - 1) _ (Nat.zero_le _) ⟨⟨2*s - 1,by omega⟩,by dsimp only;omega,rfl⟩)
 have jah:qau M.D M.face (γ ⟨4*s - 1,by omega⟩)∉A_red:= by
  intro hmem;obtain ⟨_,q,hqF,hqU⟩:=mf1 hmem;have htr:=qam M col hsimp horb htri (hγ_D ⟨4*s - 1,by omega⟩)
  have jai:col (M.rev (γ ⟨4*s - 1,by omega⟩))=col (γ ⟨4*s,by omega⟩):= by
   rw [hcyc];exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;rw [Nat.sub_add_cancel (by omega),nme (by omega)]))
  rw [htr.2.2.2.1] at hqF;simp only [mem_insert,mem_singleton] at hqF;have jaj:reachA s (col (γ ⟨4*s,by omega⟩)):= by
   rcases hqF with hq0 | hq1 | hq2
   · rw [hq0] at hqU
     refine jc k₀ s _ hk0_hi ?_
     rw [show k₀=k₀ - 1+1 by omega,jb]
     exact Or.inr ⟨col (γ ⟨4*s - 1,by omega⟩),(jk _).mp hqU,⟨γ ⟨4*s - 1,by omega⟩,hγ_DA _,Or.inl ⟨rfl,jai⟩⟩⟩
   · rw [hq1,htr.2.2.2.2.1,jai] at hqU;exact jc (k₀ - 1) s _ (by omega) ((jk _).mp hqU)
   · rw [hq2] at hqU
     refine jc k₀ s _ hk0_hi ?_
     rw [show k₀=k₀ - 1+1 by omega,jb]
     have jD:M.face (γ ⟨4*s - 1,by omega⟩)∈DA:=(qT M hAsub _).mpr ⟨htr.1,
      ((qE M.D M.face M.qbv (hγ_D _) htr.1).mpr ⟨1,rfl⟩).symm ▸ (mf1 hmem).1⟩
     exact Or.inr ⟨col (M.face (M.face (γ ⟨4*s - 1,by omega⟩))),(jk _).mp hqU,
      ⟨M.face (γ ⟨4*s - 1,by omega⟩),jD,Or.inr ⟨htr.2.2.2.2.1.trans jai,htr.2.2.2.2.2.1.symm⟩⟩⟩
  exact hA2_reach ⟨4*s,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) jaj
 let B1_verts:Finset (Fin c):=(Ico (2*s) (4*s)).image (fun i=>if h:i < w then col (γ ⟨i,h⟩) else col (γ ⟨0,by omega⟩))
 have jak:Odd (B1_verts.filter (fun v=>Odd (degH v))).card:= by
  let f:ℕ→ Bool:= fun i=>if h:i < w then decide (qau M.D M.face (γ ⟨i,h⟩)∈A_red) else false
  have jal:=qC (2*s - 1) (4*s - 1) (by omega) f
   (by dsimp only [f];split_ifs;exact decide_eq_true jag;omega)
   (by dsimp only [f];split_ifs;exact decide_eq_false jah;omega)
  let φ:ℕ→ Fin c:= fun i=>if h:i+1 < w then col (γ ⟨i+1,h⟩) else col (γ ⟨0,by omega⟩)
  have jam:B1_verts.filter (fun v=>Odd (degH v)) =
   ((Ico (2*s - 1) (4*s - 1)).filter (fun i=>f i≠f (i+1))).image φ:= by
   ext v;simp only [mem_filter,mem_image,B1_verts,mem_Ico];constructor
   · rintro ⟨⟨j,⟨hj1,hj2⟩,rfl⟩,hodd_v⟩;have hjw:j < w:= by omega
     simp only [hjw,↓reduceDIte] at hodd_v ⊢
     refine ⟨j - 1,⟨⟨by omega,by omega⟩,?_⟩,?_⟩
     · dsimp only [f];have h1w:j - 1 < w:= by omega
       have h2w:j - 1+1 < w:= by omega
       simp only [h1w,h2w,↓reduceDIte];have jan:=(jaa ⟨j,hjw⟩).mp hodd_v;have jao:(⟨(j+w - 1)%w,nml (by omega)⟩:Fin w)=⟨j - 1,h1w⟩ :=
        Fin.ext (by dsimp only;rw [show j+w - 1=(j - 1)+w by omega,Nat.add_mod_right,nme h1w])
       have jap:(⟨j - 1+1,h2w⟩:Fin w)=⟨j,hjw⟩:=Fin.ext (by dsimp only;omega)
       rw [jao] at jan;rw [jap];intro heq;apply jan;exact propext (decide_eq_decide.mp heq).symm
     · dsimp only [φ];have h2w:j - 1+1 < w:= by omega
       simp only [h2w,↓reduceDIte];exact cA (fun k=>col (γ k)) (Fin.ext (by dsimp only;omega))
   · rintro ⟨i,⟨⟨hi1,hi2⟩,hfl⟩,rfl⟩;have hiw:i < w:= by omega
     have jaq:i+1 < w:= by omega
     dsimp only [φ];simp only [jaq,↓reduceDIte]
     refine ⟨⟨i+1,⟨by omega,by omega⟩,by simp only [jaq,↓reduceDIte]⟩,?_⟩
     rw [jaa ⟨i+1,jaq⟩];have jao:(⟨(i+1+w - 1)%w,nml (by omega)⟩:Fin w)=⟨i,hiw⟩ :=
      Fin.ext (by dsimp only;rw [show i+1+w - 1=i+w by omega,Nat.add_mod_right,nme hiw])
     rw [jao];dsimp only [f] at hfl;simp only [hiw,jaq,↓reduceDIte] at hfl;intro heq;apply hfl;exact decide_eq_decide.mpr (by rw [heq])
  have hφ_inj:Set.InjOn φ ((Ico (2*s - 1) (4*s - 1)).filter (fun i=>f i≠f (i+1)):Set ℕ):= by
   intro a ha b hb heq;have ha':=mem_Ico.mp (mf1 (Finset.mem_coe.mp ha)).1;have hb':=mem_Ico.mp (mf1 (Finset.mem_coe.mp hb)).1;dsimp only [φ] at heq;have haw:a+1 < w:= by omega
   have hbw:b+1 < w:= by omega
   simp only [haw,hbw,↓reduceDIte] at heq
   have:=cA Fin.val (hinj heq);dsimp only at this;omega
  rw [jam,card_image_of_injOn hφ_inj];exact jal
 let R_H:Fin c→ Fin c→ Prop :=
  Relation.EqvGen (fun x y=>∃ d∈H,(col d=x∧col (M.rev d)=y)∨(col d=y∧col (M.rev d)=x))
 have jar:Equivalence R_H:=Relation.EqvGen.is_equivalence _;let C_B1:Finset (Fin c):=univ.filter (fun v=>∃ u∈B1_verts,R_H u v);have jas:∀ d∈S_int,col d∈C_B1↔col (M.rev d)∈C_B1:= by
  intro d hd;have jat:R_H (col d) (col (M.rev d)):= by
   rcases mu1 hd with h1 | h2
   · exact Relation.EqvGen.rel _ _ ⟨d,h1,Or.inl ⟨rfl,rfl⟩⟩
   · obtain ⟨x,hx,rfl⟩:=mi1 h2;exact Relation.EqvGen.rel _ _ ⟨x,hx,Or.inr ⟨by rw [M.rev_inv x (jo x hx)],rfl⟩⟩
  simp only [C_B1,mem_filter,mem_univ,true_and];exact ⟨fun ⟨u,hu,h1⟩=>⟨u,hu,jar.trans h1 jat⟩,
   fun ⟨u,hu,h1⟩=>⟨u,hu,jar.trans h1 (jar.symm jat)⟩⟩
 have jau:Even (C_B1.sum degH):= by
  have jav:C_B1.sum degH=(S_int.filter (fun d=>col d∈C_B1)).card:= by
   dsimp only [degH];rw [← card_biUnion]
   · congr 1;ext d;simp only [mem_biUnion,mem_filter]
     exact ⟨fun ⟨v,hv,hd,hcv⟩=>⟨hd,hcv ▸ hv⟩,fun ⟨hd,hcv⟩=>⟨col d,hcv,hd,rfl⟩⟩
   · intro x _ y _ hxy;change Disjoint (S_int.filter (fun d=>col d=x)) (S_int.filter (fun d=>col d=y));rw [disjoint_left];intro d h1 h2;exact hxy ((mf1 h1).2.symm.trans (mf1 h2).2)
  rw [jav];let T_int:=S_int.filter (fun d=>col d∈C_B1);have jaw:T_int=(H.filter (fun d=>col d∈C_B1))∪(H.filter (fun d=>col d∈C_B1)).image M.rev:= by
   ext d;simp only [T_int,S_int,mem_filter,mem_union,mem_image];constructor
   · rintro ⟨h1 | ⟨x,hx,rfl⟩,hc⟩
     · exact Or.inl ⟨h1,hc⟩
     · refine Or.inr ⟨x,⟨hx,(jas x (mem_union_left _ hx)).mpr hc⟩,rfl⟩
   · rintro (⟨h1,hc⟩ | ⟨x,⟨hx,hc⟩,rfl⟩)
     · exact ⟨Or.inl h1,hc⟩
     · exact ⟨Or.inr ⟨x,hx,rfl⟩,(jas x (mem_union_left _ hx)).mp hc⟩
  have jax:Disjoint (H.filter (fun d=>col d∈C_B1)) ((H.filter (fun d=>col d∈C_B1)).image M.rev) :=
   Disjoint.mono (filter_subset _ _) (Finset.image_subset_image (filter_subset _ _)) jq
  have jay:Set.InjOn M.rev (H.filter (fun d=>col d∈C_B1):Set α):= fun x hx y hy hxy=> by
   have hxD:=jo x (mf1 (Finset.mem_coe.mp hx)).1;have hyD:=jo y (mf1 (Finset.mem_coe.mp hy)).1
   have:=cA M.rev hxy;rwa [M.rev_inv x hxD,M.rev_inv y hyD] at this
  change Even T_int.card;rw [jaw,card_union_of_disjoint jax,card_image_of_injOn jay];exact ⟨_,rfl⟩
 have jaz:Even (C_B1.filter (fun v=>Odd (degH v))).card :=
  (qe C_B1 degH).mpr jau
 have jaA:∃ (b₁ b₂:Fin w),2*s≤ b₁.val∧b₁.val < 4*s∧6*s≤ b₂.val∧R_H (col (γ b₁)) (col (γ b₂)):= by
  by_contra hno;push Not at hno
  have jaB:C_B1.filter (fun v=>Odd (degH v))=B1_verts.filter (fun v=>Odd (degH v)):= by
   ext v;simp only [mem_filter];constructor
   · rintro ⟨hvC,hodd⟩
     refine ⟨?_,hodd⟩
     have jaC:v∈univ.image (fun i=>col (γ i)):= by
      by_contra jaI;exact (Nat.not_even_iff_odd.mpr hodd) (jW v jaI)
     obtain ⟨j,_,rfl⟩:=mi1 jaC
     by_cases hj1:j.val < 2*s
     · exfalso;have hz:=jZ (col (γ j)) (jX j hj1);rw [hz] at hodd;exact Nat.not_odd_zero hodd
     · by_cases hj2:j.val < 4*s
       · exact mi2 ⟨j.val,mem_Ico.mpr ⟨by omega,hj2⟩,by simp only [j.isLt,↓reduceDIte]⟩
       · by_cases hj3:j.val < 6*s
         · exfalso;have hz:=jZ (col (γ j)) (jY j (by omega) hj3);rw [hz] at hodd;exact Nat.not_odd_zero hodd
         · exfalso
           obtain ⟨u,huB1,hRuv⟩:=(mf1 hvC).2;obtain ⟨b₁v,hb1I,rfl⟩:=mi1 huB1;have hb1I':=mem_Ico.mp hb1I;have jaE:b₁v < w:= by omega
           simp only [jaE,↓reduceDIte] at hRuv;exact hno ⟨b₁v,jaE⟩ j hb1I'.1 hb1I'.2 (by omega) hRuv
   · rintro ⟨hvB,hodd⟩;exact ⟨mf2 ⟨mv _,v,hvB,jar.refl v⟩,hodd⟩
  rw [jaB] at jaz;exact (Nat.not_even_iff_odd.mpr jak) jaz
 obtain ⟨b₁,b₂,hb1_lo,hb1_hi,hb2_lo,hRb12⟩:=jaA;have jaF:col (γ b₁)≠col (γ b₂):= fun h=> by
  have:=cA Fin.val (hinj h);omega
 obtain ⟨P,hPne,hPH,hPD,hP0,hPend,hPch,hPvinj⟩ :=
  qf M col jo jaF hRb12
 let r:=P.length;let vP:Fin (r+1)→ Fin c:= fun t =>
  if h:t.val < r then col (P[t.val]'h) else col (M.rev (P[r - 1]'(by omega)))
 have jaG:∀ (t:ℕ) (ht:t < r),vP ⟨t,by omega⟩=col (P[t]'ht):= fun t ht=> by
  dsimp only [vP];simp only [ht,↓reduceDIte]
 have jaH:∀ (t:ℕ) (ht:t < r),col (M.rev (P[t]'ht))=vP ⟨t+1,by omega⟩:= by
  intro t ht;by_cases hlt:t+1 < r
  · rw [jaG (t+1) hlt];exact hPch t hlt
  · have jaI:¬ (t+1 < r):= by omega
    dsimp only [vP];simp only [jaI,↓reduceDIte];exact cA (fun x=>col (M.rev x)) (by congr 1;omega)
 have jaJ:∀ t:Fin (r+1),vP t∈L k₀:= by
  intro t;dsimp only [vP];split_ifs with ht
  · rcases hPH (P[t.val]'ht) (List.getElem_mem ht) with h1 | h2
    · exact (jr _ h1).1
    · have:=(jr _ h2).2;rwa [M.rev_inv _ (hPD _ (List.getElem_mem ht))] at this
  · rcases hPH (P[r - 1]'(by omega)) (List.getElem_mem (by omega)) with h1 | h2
    · exact (jr _ h1).2
    · exact (jr _ h2).1
 let inB1:Fin c→ Prop:= fun x=>∃ i:Fin w,2*s≤ i.val∧i.val < 4*s∧col (γ i)=x;let inB2:Fin c→ Prop:= fun x=>∃ i:Fin w,6*s≤ i.val∧col (γ i)=x;let S1_idx:Finset (Fin (r+1)):=univ.filter (fun t=>inB1 (vP t));have jaK:S1_idx.Nonempty:=⟨⟨0,by omega⟩,mf2 ⟨mv _,
  ⟨b₁,hb1_lo,hb1_hi,by rw [jaG 0 hPne,hP0]⟩⟩⟩
 let t₁:=S1_idx.max' jaK;have jaL:inB1 (vP t₁):=(mf1 (max'_mem S1_idx jaK)).2;have jaM:∀ t:Fin (r+1),t₁.val < t.val→ ¬ inB1 (vP t):= fun t ht h1 =>
  not_le.mpr ht (Finset.le_max' S1_idx t (mf2 ⟨mv _,h1⟩))
 have jaN:inB2 (vP ⟨r,by omega⟩):=⟨b₂,hb2_lo,by
  dsimp only [vP];simp only [lt_irrefl,↓reduceDIte];exact hPend.symm⟩
 have jaO:t₁.val < r:= by
  by_contra hge
  have heq:t₁=⟨r,by omega⟩:=Fin.ext (by dsimp only;have:=t₁.isLt;omega)
  rw [heq] at jaL;obtain ⟨i1,_,hi1,hc1⟩:=jaL;obtain ⟨i2,hi2,hc2⟩:=jaN
  have:=cA Fin.val (hinj (hc1.trans hc2.symm));omega
 let S2_idx:Finset (Fin (r+1)):=univ.filter (fun t=>t₁.val < t.val∧inB2 (vP t));have jaP:S2_idx.Nonempty:=⟨⟨r,by omega⟩,mf2 ⟨mv _,jaO,jaN⟩⟩
 let t₂:=S2_idx.min' jaP;have jaQ:=(mf1 (min'_mem S2_idx jaP)).2;have jaR:t₁.val < t₂.val:=jaQ.1;have jaS:∀ t:Fin (r+1),t₁.val < t.val→ t.val < t₂.val→ ¬ inB2 (vP t):= fun t h1 h2 h2i =>
  not_le.mpr h2 (min'_le S2_idx t (mf2 ⟨mv _,h1,h2i⟩))
 obtain ⟨a',ha'1,ha'2,ha'eq⟩:=jaL;obtain ⟨b',hb'1,hb'eq⟩:=jaQ.2;let P':=(P.drop t₁.val).take (t₂.val - t₁.val);have jaT:P'.length=t₂.val - t₁.val:= by
  dsimp only [P'];rw [List.length_take,List.length_drop];have:=t₂.isLt;omega
 have jaU:0 < P'.length:= by rw [jaT];omega
 have jaV:∀ (k:ℕ) (hk:k < P'.length),P'[k]'hk=P[t₁.val+k]'(by have:=t₂.isLt;omega):= by
  intro k hk;dsimp only [P'];rw [List.getElem_take,List.getElem_drop]
 have jaW:P'.length+1≤ (L k₀).card:= by
  have jaX:(univ:Finset (Fin (r+1))).image vP⊆L k₀:= by
   intro x hx;obtain ⟨t,_,rfl⟩:=mi1 hx;exact jaJ t
  have hle:=card_le_card jaX;rw [card_image_of_injective _ hPvinj,card_univ,Fintype.card_fin] at hle
  have:=t₂.isLt;omega
 have jaY:∀ p∈P',p∈DA∧M.rev p∈DA:= by
  intro p hp;obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.mp hp;rw [jaV k hk]
  rcases hPH _ (List.getElem_mem _) with h1 | h2
  · exact jp _ h1
  · have:=jp _ h2;rw [M.rev_inv _ (hPD _ (List.getElem_mem _))] at this;exact this.symm
 have jaZ:∀ k:ℕ,1≤ k→ (hk:k < P'.length)→ col (P'[k]'hk)∉univ.image (fun i=>col (γ i)):= by
  intro k hk1 hk hm;obtain ⟨j,_,hj⟩:=mi1 hm;rw [jaV k hk] at hj;have jba:vP ⟨t₁.val+k,by have:=t₂.isLt;omega⟩=col (γ j):=(jaG _ _).trans hj.symm
  have jbb:col (γ j)∈L k₀:=jba ▸ jaJ ⟨t₁.val+k,by have:=t₂.isLt;omega⟩
  by_cases hj1:j.val < 2*s
  · exact jX j hj1 jbb
  · by_cases hj2:j.val < 4*s
    · exact jaM ⟨t₁.val+k,by have:=t₂.isLt;omega⟩ (by dsimp only;omega) ⟨j,by omega,hj2,jba.symm⟩
    · by_cases hj3:j.val < 6*s
      · exact jY j (by omega) hj3 jbb
      · exact jaS ⟨t₁.val+k,by have:=t₂.isLt;omega⟩ (by dsimp only;omega) (by dsimp only;omega) ⟨j,by omega,jba.symm⟩
 have jbc:col (P'[0]'jaU)=col (γ a'):= by
  rw [jaV 0 jaU];have jaX:P[t₁.val+0]'(by have:=t₂.isLt;omega)=P[t₁.val]'jaO:= by congr 1
  rw [jaX,← jaG t₁.val jaO,ha'eq]
 have jbd:col (M.rev (P'[P'.length - 1]'(by omega)))=col (γ b'):= by
  rw [jaV (P'.length - 1) (by omega),jaH (t₁.val+(P'.length - 1)) (by omega)]
  have jbe:(⟨t₁.val+(P'.length - 1)+1,by omega⟩:Fin (r+1))=t₂:=Fin.ext (by dsimp only;omega)
  rw [jbe,← hb'eq]
 have jbf:∀ k:ℕ,(hk:k+1 < P'.length)→ col (M.rev (P'[k]'(by omega)))=col (P'[k+1]'hk):= by
  intro k hk;rw [jaV k (by omega),jaV (k+1) hk]
  have hch:=hPch (t₁.val+k) (by have:=t₂.isLt;omega)
  have jaX:P[t₁.val+k+1]'(by have:=t₂.isLt;omega)=P[t₁.val+(k+1)]'(by have:=t₂.isLt;omega):= by congr 1
  exact hch.trans (cA col jaX)
 have jbg:Injective (fun k:Fin (P'.length+1) =>
  if h:k.val < P'.length then col (P'[k.val]'h) else col (M.rev (P'[P'.length - 1]'(by omega)))):= by
  intro u₁ u₂ heq;dsimp only at heq;have jbh:∀ k:Fin (P'.length+1),
   (if h:k.val < P'.length then col (P'[k.val]'h) else col (M.rev (P'[P'.length - 1]'(by omega)))) =
   vP ⟨t₁.val+k.val,by have:=k.isLt;have:=t₂.isLt;omega⟩:= by
   intro k;split_ifs with hk
   · rw [jaV k.val hk,← jaG (t₁.val+k.val) (by omega)]
   · rw [jaV (P'.length - 1) (by omega),jaH (t₁.val+(P'.length - 1)) (by omega)]
     exact cA vP (Fin.ext (by dsimp only;have:=k.isLt;omega))
  rw [jbh u₁,jbh u₂] at heq;have jad:=cA Fin.val (hPvinj heq);dsimp only at jad;ext;omega
 have jbi:a'≠b':= fun h=> by have:=cA Fin.val h;omega
 have jbj:3≤ (b'.val+w - a'.val)%w∧(b'.val+w - a'.val)%w≤ 6*s:= by
  rw [qas w a'.val b'.val a'.isLt b'.isLt];have:=b'.isLt;split_ifs <;> omega
 have jbk:3≤ (a'.val+w - b'.val)%w∧(a'.val+w - b'.val)%w≤ 6*s:= by
  rw [qas w b'.val a'.val b'.isLt a'.isLt];have:=b'.isLt;split_ifs <;> omega
 obtain ⟨A_L,A_R,hALsub,hARsub,hALR_disj,hALR_un,hALne,hARne,
  ⟨γL,hγL_bd,hγL_inj,hγL_cyc,_⟩,⟨γR,hγR_bd,hγR_inj,hγR_cyc,_⟩⟩ :=
  qW M col hg horb hAsub hAcne hw3 γ hbd hinj hcyc a' b' jbi P' jaU
   jaY jbc jbd jbf jbg jaZ (by omega) (by omega)
 have jbl:(M.qbL \ A_L).Nonempty:= by
  obtain ⟨F₀,hF₀⟩:=hAcne;exact ⟨F₀,ms2 ⟨(ms1 hF₀).1,fun h=>(ms1 hF₀).2 (hALsub h)⟩⟩
 have jbm:(M.qbL \ A_R).Nonempty:= by
  obtain ⟨F₀,hF₀⟩:=hAcne;exact ⟨F₀,ms2 ⟨(ms1 hF₀).1,fun h=>(ms1 hF₀).2 (hARsub h)⟩⟩
 exact ⟨A_L,A_R,hALsub,hARsub,hALR_disj,hALR_un,hALne,hARne,
  ⟨hALsub.trans hAsub,hALne,jbl,_,γL,by omega,by omega,hγL_bd,hγL_inj,hγL_cyc⟩,
  ⟨hARsub.trans hAsub,hARne,jbm,_,γR,by omega,by omega,hγR_bd,hγR_inj,hγR_cyc⟩⟩
open Classical in
lemma qP {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hg:M.qbJ) (hsimp:M.qbD)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 (htri:∀ d∈M.D,M.face (M.face (M.face d))=d∧(qau M.D M.face d).card=3)
 (hc7:7≤ c)
 {A:Finset (Finset α)} (hAsub:A⊆M.qbL) (hAcne:(M.qbL \ A).Nonempty)
 {w:ℕ} (hw_lo:8*(Nat.sqrt c+1) - 1≤ w) (hw_hi:w≤ 8*(Nat.sqrt c+1))
 (γ:Fin w→ α)
 (hbd:qaI M A=univ.image γ)
 (hinj:Injective (fun i=>col (γ i)))
 (hcyc:∀ i:Fin w,col (M.rev (γ i))=col (γ ⟨(i.val+1)%w,nml (Nat.zero_lt_of_lt i.isLt)⟩)) :
 ∃ A₁ A₂:Finset (Finset α),
  A₁⊆A∧A₂⊆A∧Disjoint A₁ A₂∧A₁∪A₂=A ∧
  A₁.Nonempty∧A₂.Nonempty ∧
  qan M col (8*(Nat.sqrt c+1)) A₁∧qan M col (8*(Nat.sqrt c+1)) A₂:= by
 let s:=Nat.sqrt c+1;let DA:=A.biUnion id;let adjA:Fin c→ Fin c→ Prop:= fun x y =>
  ∃ d∈DA,(col d=x∧col (M.rev d)=y)∨(col d=y∧col (M.rev d)=x)
 let reachA:ℕ→ Fin c→ Prop:=Nat.rec
  (fun x=>∃ i:Fin w,i.val < 2*s∧col (γ i)=x)
  (fun _ prev x=>prev x∨∃ y,prev y∧adjA y x)
 rcases Classical.em (∃ i:Fin w,4*s≤ i.val∧i.val < 6*s∧reachA s (col (γ i))) with h | h
 · exact qv M col hg horb hc7 hAsub hAcne hw_lo hw_hi γ hbd hinj hcyc h
 · push Not at h;exact qx M col hg hsimp horb htri hc7 hAsub hAcne hw_lo hw_hi γ hbd hinj hcyc h
open Classical in
lemma qR {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hg:M.qbJ) (hsimp:M.qbD)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 (htri:∀ d∈M.D,M.face (M.face (M.face d))=d∧(qau M.D M.face d).card=3)
 (hc7:7≤ c) :
 ∀ n:ℕ,∀ A:Finset (Finset α),A.card=n→ qan M col (8*(Nat.sqrt c+1)) A →
  ∃ T:Finset (Finset (Finset α)),
   A∈T ∧
   (∀ X∈T,X⊆A∧X.Nonempty∧qan M col (8*(Nat.sqrt c+1)) X) ∧
   (∀ F∈A,{F}∈T) ∧
   (∀ X∈T,∀ Y∈T,X⊆Y∨Y⊆X∨Disjoint X Y) ∧
   (∀ X∈T,1 < X.card→ ∃ Y∈T,∃ Z∈T,Y.Nonempty∧Z.Nonempty∧Disjoint Y Z∧Y∪Z=X):= by
 let B:=8*(Nat.sqrt c+1);have hB3:3≤ B:= by dsimp only [B];omega
 intro n;induction n using Nat.strong_induction_on with
 | ind n ih =>
  intro A hAcard hdisk;obtain ⟨hAsub,hAne,hAcne,w,γ,hw3,hwB,hbd,hinj,hcyc⟩:=hdisk
  by_cases hA1:A.card≤ 1
  · have ja:A.card=1:=le_antisymm hA1 (card_pos.mpr hAne);obtain ⟨F,rfl⟩:=Finset.card_eq_one.mp ja
    refine ⟨{{F}},Finset.mem_singleton_self _,fun X hX=>?_,fun G hG=>?_,fun X hX Y hY=>?_,fun X hX hX1=>?_⟩
    · rw [mg1 hX];exact ⟨Finset.Subset.refl _,Finset.singleton_nonempty _,
       ⟨hAsub,hAne,hAcne,w,γ,hw3,hwB,hbd,hinj,hcyc⟩⟩
    · rw [mg1 hG];exact Finset.mem_singleton_self _
    · rw [mg1 hX,mg1 hY];exact Or.inl (Finset.Subset.refl _)
    · rw [mg1 hX,card_singleton] at hX1;omega
  · have hA2:2≤ A.card:= by omega
    have jb:∃ A₁ A₂:Finset (Finset α),
     A₁⊆A∧A₂⊆A∧Disjoint A₁ A₂∧A₁∪A₂=A ∧
     A₁.Nonempty∧A₂.Nonempty∧qan M col B A₁∧qan M col B A₂:= by
     by_cases hw_sm:w+2≤ B
     · exact qQ M col hg hsimp horb htri hB3 hAsub hAcne hA2 hw3 hw_sm γ hbd hinj hcyc
     · exact qP M col hg hsimp horb htri hc7 hAsub hAcne (by omega) hwB γ hbd hinj hcyc
    obtain ⟨A₁,A₂,h1sub,h2sub,h12disj,h12un,h1ne,h2ne,h1disk,h2disk⟩:=jb;have jc:A₁.card+A₂.card=A.card:= by rw [← card_union_of_disjoint h12disj,h12un]
    have jd:A₁.card < n:= by have:=card_pos.mpr h2ne;omega
    have je:A₂.card < n:= by have:=card_pos.mpr h1ne;omega
    obtain ⟨T₁,hA1T1,hT1prop,hT1sing,hT1lam,hT1bin⟩:=ih A₁.card jd A₁ rfl h1disk;obtain ⟨T₂,hA2T2,hT2prop,hT2sing,hT2lam,hT2bin⟩:=ih A₂.card je A₂ rfl h2disk
    refine ⟨insert A (T₁∪T₂),mem_insert_self _ _,fun X hX=>?_,fun F hF=>?_,fun X hX Y hY=>?_,fun X hX hX1=>?_⟩
    · rcases mn1 hX with rfl | h12
      · exact ⟨Finset.Subset.refl _,hAne,⟨hAsub,hAne,hAcne,w,γ,hw3,hwB,hbd,hinj,hcyc⟩⟩
      · rcases mu1 h12 with h1 | h2
        · have hp:=hT1prop X h1;exact ⟨hp.1.trans h1sub,hp.2.1,hp.2.2⟩
        · have hp:=hT2prop X h2;exact ⟨hp.1.trans h2sub,hp.2.1,hp.2.2⟩
    · rw [← h12un] at hF
      rcases mu1 hF with h1 | h2
      · exact miom (mem_union_left _ (hT1sing F h1))
      · exact miom (mem_union_right _ (hT2sing F h2))
    · rcases mn1 hX with rfl | hX12 <;> rcases mn1 hY with rfl | hY12
      · exact Or.inl (Finset.Subset.refl _)
      · rcases mu1 hY12 with h1 | h2
        · exact Or.inr (Or.inl ((hT1prop Y h1).1.trans h1sub))
        · exact Or.inr (Or.inl ((hT2prop Y h2).1.trans h2sub))
      · rcases mu1 hX12 with h1 | h2
        · exact Or.inl ((hT1prop X h1).1.trans h1sub)
        · exact Or.inl ((hT2prop X h2).1.trans h2sub)
      · rcases mu1 hX12 with hx1 | hx2 <;> rcases mu1 hY12 with hy1 | hy2
        · exact hT1lam X hx1 Y hy1
        · exact Or.inr (Or.inr (Disjoint.mono (hT1prop X hx1).1 (hT2prop Y hy2).1 h12disj))
        · exact Or.inr (Or.inr (Disjoint.mono (hT2prop X hx2).1 (hT1prop Y hy1).1 h12disj.symm))
        · exact hT2lam X hx2 Y hy2
    · rcases mn1 hX with rfl | hX12
      · exact ⟨A₁,miom (mem_union_left _ hA1T1),
         A₂,miom (mem_union_right _ hA2T2),h1ne,h2ne,h12disj,h12un⟩
      · rcases mu1 hX12 with h1 | h2
        · obtain ⟨Y,hY,Z,hZ,hrest⟩:=hT1bin X h1 hX1;exact ⟨Y,miom (mem_union_left _ hY),
           Z,miom (mem_union_left _ hZ),hrest⟩
        · obtain ⟨Y,hY,Z,hZ,hrest⟩:=hT2bin X h2 hX1;exact ⟨Y,miom (mem_union_right _ hY),
           Z,miom (mem_union_right _ hZ),hrest⟩
open Classical in
lemma qY {c:ℕ} (M:CMap α) (col:α→ Fin c)
 (hg:M.qbJ) (hsimp:M.qbD)
 (horb:∀ d₁∈M.D,∀ d₂∈M.D,qaD M.rot d₁ d₂↔col d₁=col d₂)
 (htri:∀ d∈M.D,M.face (M.face (M.face d))=d∧(qau M.D M.face d).card=3)
 (hc7:7≤ c) (h2F:2≤ M.qbL.card) :
 ∃ T:Finset (Finset (Finset α)),
  M.qbL∈T ∧
  (∀ X∈T,X⊆M.qbL∧X.Nonempty∧(X≠M.qbL→ qan M col (8*(Nat.sqrt c+1)) X)) ∧
  (∀ F∈M.qbL,{F}∈T) ∧
  (∀ X∈T,∀ Y∈T,X⊆Y∨Y⊆X∨Disjoint X Y) ∧
  (∀ X∈T,1 < X.card→ ∃ Y∈T,∃ Z∈T,Y.Nonempty∧Z.Nonempty∧Disjoint Y Z∧Y∪Z=X):= by
 let B:=8*(Nat.sqrt c+1);have hB3:3≤ B:= by dsimp only [B];omega
 obtain ⟨F₀,hF₀⟩:=card_pos.mp (by omega:0 < M.qbL.card)
 have ja:qan M col B {F₀}:=qg M col hsimp horb htri hB3 hF₀ h2F;obtain ⟨h1sub,h1ne,h1cne,w₀,γ₀,hw03,hw0B,hbd0,hinj0,hcyc0⟩:=ja;let Ac:=M.qbL \ {F₀};have jb:qan M col B Ac:= by
  let γ':Fin w₀→ α:= fun i=>M.rev (γ₀ ⟨(w₀ - 1 - i.val)%w₀,nml (by omega)⟩)
  have hbd':qaI M Ac=univ.image γ':= by
   rw [qag M h1sub,hbd0];ext d;simp only [mem_image,mem_univ,true_and,γ'];constructor
   · rintro ⟨_,⟨j,rfl⟩,rfl⟩
     refine ⟨⟨w₀ - 1 - j.val,by omega⟩,cA (fun k=>M.rev (γ₀ k)) (Fin.ext (by
      dsimp only;have:=j.isLt;rw [nme (by omega)];omega))⟩
   · rintro ⟨i,rfl⟩;exact ⟨_,⟨⟨(w₀ - 1 - i.val)%w₀,nml (by omega)⟩,rfl⟩,rfl⟩
  have hcol_g':∀ i:Fin w₀,col (γ' i)=col (γ₀ ⟨(w₀ - i.val)%w₀,nml (by omega)⟩):= by
   intro i;dsimp only [γ'];rw [hcyc0];exact cA (fun k=>col (γ₀ k)) (Fin.ext (by
    dsimp only;have:=i.isLt;rw [nme (by omega:w₀ - 1 - i.val < w₀),show w₀ - 1 - i.val+1=w₀ - i.val by omega]))
  have hinj':Injective (fun i=>col (γ' i)):= by
   intro i j hij;dsimp only at hij;rw [hcol_g' i,hcol_g' j] at hij;have hv:=cA Fin.val (hinj0 hij);dsimp only at hv;have hi:=i.isLt;have hj:=j.isLt
   by_cases hi0:i.val=0 <;> by_cases hj0:j.val=0
   · exact Fin.ext (by omega)
   · rw [hi0,Nat.sub_zero,Nat.mod_self,nme (by omega)] at hv;omega
   · rw [hj0,Nat.sub_zero,Nat.mod_self,nme (by omega)] at hv;omega
   · rw [nme (by omega),nme (by omega)] at hv;exact Fin.ext (by omega)
  have hcyc':∀ i:Fin w₀,col (M.rev (γ' i))=col (γ' ⟨(i.val+1)%w₀,nml (Nat.zero_lt_of_lt i.isLt)⟩):= by
   intro i;have jg:γ₀ ⟨(w₀ - 1 - i.val)%w₀,nml (by omega)⟩∈M.D :=
    qaf M h1sub (by rw [hbd0];exact mi2 ⟨_,mv _,rfl⟩)
   rw [hcol_g'];dsimp only [γ'];rw [M.rev_inv _ jg];exact cA (fun k=>col (γ₀ k)) (Fin.ext (by
    dsimp only;have hi:=i.isLt;rw [nme (by omega:w₀ - 1 - i.val < w₀)]
    by_cases hil:i.val+1 < w₀
    · rw [nme hil,nme (by omega)];omega
    · have jh:i.val+1=w₀:= by omega
      rw [jh,Nat.mod_self,Nat.sub_zero,Nat.mod_self];omega))
  exact ⟨sdiff_subset,h1cne,by rw [Finset.sdiff_sdiff_eq_self h1sub];exact h1ne,
   w₀,γ',hw03,hw0B,hbd',hinj',hcyc'⟩
 obtain ⟨T_c,hAcTc,hTc_prop,hTc_sing,hTc_lam,hTc_bin⟩ :=
  qR M col hg hsimp horb htri hc7 Ac.card Ac rfl jb
 have ji:Disjoint ({F₀}:Finset (Finset α)) Ac:=disjoint_sdiff;have jj:({F₀}:Finset (Finset α))∪Ac=M.qbL:=Finset.union_sdiff_of_subset h1sub
 refine ⟨insert M.qbL (insert {F₀} T_c),mem_insert_self _ _,fun X hX=>?_,fun F hF=>?_,fun X hX Y hY=>?_,fun X hX hX1=>?_⟩
 · rcases mn1 hX with rfl | h1
   · exact ⟨Finset.Subset.refl _,⟨F₀,hF₀⟩,fun h=>ab rfl h⟩
   · rcases mn1 h1 with rfl | h2
     · exact ⟨h1sub,h1ne,fun _=>⟨h1sub,h1ne,h1cne,w₀,γ₀,hw03,hw0B,hbd0,hinj0,hcyc0⟩⟩
     · have hp:=hTc_prop X h2;exact ⟨hp.1.trans sdiff_subset,hp.2.1,fun _=>hp.2.2⟩
 · by_cases hFF0:F=F₀
   · subst hFF0;exact miom (mem_insert_self _ _)
   · exact miom (miom (hTc_sing F (ms2 ⟨hF,fun h=>hFF0 (mg1 h)⟩)))
 · rcases mn1 hX with rfl | hX1 <;> rcases mn1 hY with rfl | hY1
   · exact Or.inl (Finset.Subset.refl _)
   · rcases mn1 hY1 with rfl | hY2
     · exact Or.inr (Or.inl h1sub)
     · exact Or.inr (Or.inl ((hTc_prop Y hY2).1.trans sdiff_subset))
   · rcases mn1 hX1 with rfl | hX2
     · exact Or.inl h1sub
     · exact Or.inl ((hTc_prop X hX2).1.trans sdiff_subset)
   · rcases mn1 hX1 with rfl | hX2 <;> rcases mn1 hY1 with rfl | hY2
     · exact Or.inl (Finset.Subset.refl _)
     · exact Or.inr (Or.inr (Finset.disjoint_of_subset_right (hTc_prop Y hY2).1 ji))
     · exact Or.inr (Or.inr (Finset.disjoint_of_subset_left (hTc_prop X hX2).1 ji.symm))
     · exact hTc_lam X hX2 Y hY2
 · rcases mn1 hX with rfl | hX1m
   · exact ⟨{F₀},miom (mem_insert_self _ _),
      Ac,miom (miom hAcTc),h1ne,h1cne,ji,jj⟩
   · rcases mn1 hX1m with rfl | hX2
     · rw [card_singleton] at hX1;omega
     · obtain ⟨Y,hY,Z,hZ,hrest⟩:=hTc_bin X hX2 hX1;exact ⟨Y,miom (miom hY),
        Z,miom (miom hZ),hrest⟩
end DiskAndSphereCut
section MainTheorem
open Classical in
lemma qn {k:ℕ} (S:Finset (Fin k)) (hSne:S.Nonempty) :
 ∃ T:Finset (Finset (Fin k)),
  S∈T ∧
  (∀ X∈T,X⊆S∧X.Nonempty) ∧
  (∀ e∈S,{e}∈T) ∧
  (∀ X∈T,∀ Y∈T,X⊆Y∨Y⊆X∨Disjoint X Y) ∧
  (∀ X∈T,1 < X.card→ ∃ Y∈T,∃ Z∈T,Y.Nonempty∧Z.Nonempty∧Disjoint Y Z∧Y∪Z=X):= by
 suffices h:∀ n:ℕ,∀ A:Finset (Fin k),A.card=n→ A.Nonempty →
  ∃ T:Finset (Finset (Fin k)),
   A∈T∧(∀ X∈T,X⊆A∧X.Nonempty)∧(∀ e∈A,{e}∈T) ∧
   (∀ X∈T,∀ Y∈T,X⊆Y∨Y⊆X∨Disjoint X Y) ∧
   (∀ X∈T,1 < X.card→ ∃ Y∈T,∃ Z∈T,Y.Nonempty∧Z.Nonempty∧Disjoint Y Z∧Y∪Z=X) from
  h S.card S rfl hSne
 intro n;induction n with
 | zero=>intro A hA hne;have:=card_pos.mpr hne;omega
 | succ m ih =>
  intro A hA hne
  by_cases hm0:m=0
  · subst hm0;obtain ⟨e,rfl⟩:=Finset.card_eq_one.mp hA
    refine ⟨{{e}},Finset.mem_singleton_self _,fun X hX=>?_,fun x hx=>?_,fun X hX Y hY=>?_,fun X hX hX1=>?_⟩
    · rw [mg1 hX];exact ⟨Finset.Subset.refl _,Finset.singleton_nonempty _⟩
    · rw [mg1 hx];exact Finset.mem_singleton_self _
    · rw [mg1 hX,mg1 hY];exact Or.inl (Finset.Subset.refl _)
    · rw [mg1 hX,card_singleton] at hX1;omega
  · obtain ⟨e,heA⟩:=hne;let A':=A.erase e;have ja:A'.card=m:= by rw [card_erase_of_mem heA,hA];omega
    have jb:A'.Nonempty:=card_pos.mp (by omega)
    obtain ⟨T',hA'T',hT'prop,hT'sing,hT'lam,hT'bin⟩:=ih A' ja jb;have jc:Disjoint ({e}:Finset (Fin k)) A':=Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _);have jd:({e}:Finset (Fin k))∪A'=A:= by rw [singleton_union];exact insert_erase heA
    refine ⟨insert A (insert {e} T'),mem_insert_self _ _,fun X hX=>?_,fun x hx=>?_,fun X hX Y hY=>?_,fun X hX hX1=>?_⟩
    · rcases mn1 hX with rfl | h1
      · exact ⟨Finset.Subset.refl _,⟨e,heA⟩⟩
      · rcases mn1 h1 with rfl | h2
        · exact ⟨Finset.singleton_subset_iff.mpr heA,Finset.singleton_nonempty _⟩
        · exact ⟨(hT'prop X h2).1.trans (esub _ _),(hT'prop X h2).2⟩
    · by_cases hxe:x=e
      · subst hxe;exact miom (mem_insert_self _ _)
      · exact miom (miom (hT'sing x (me2 ⟨hxe,hx⟩)))
    · rcases mn1 hX with rfl | hX1 <;> rcases mn1 hY with rfl | hY1
      · exact Or.inl (Finset.Subset.refl _)
      · rcases mn1 hY1 with rfl | hY2
        · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr heA))
        · exact Or.inr (Or.inl ((hT'prop Y hY2).1.trans (esub _ _)))
      · rcases mn1 hX1 with rfl | hX2
        · exact Or.inl (Finset.singleton_subset_iff.mpr heA)
        · exact Or.inl ((hT'prop X hX2).1.trans (esub _ _))
      · rcases mn1 hX1 with rfl | hX2 <;> rcases mn1 hY1 with rfl | hY2
        · exact Or.inl (Finset.Subset.refl _)
        · exact Or.inr (Or.inr (Finset.disjoint_of_subset_right (hT'prop Y hY2).1 jc))
        · exact Or.inr (Or.inr (Finset.disjoint_of_subset_left (hT'prop X hX2).1 jc.symm))
        · exact hT'lam X hX2 Y hY2
    · rcases mn1 hX with rfl | hX1m
      · exact ⟨{e},miom (mem_insert_self _ _),
         A',miom (miom hA'T'),
         Finset.singleton_nonempty _,jb,jc,jd⟩
      · rcases mn1 hX1m with rfl | hX2
        · rw [card_singleton] at hX1;omega
        · obtain ⟨Y,hY,Z,hZ,hrest⟩:=hT'bin X hX2 hX1;exact ⟨Y,miom (miom hY),
           Z,miom (miom hZ),hrest⟩
open Classical in
lemma qk {c k:ℕ} (u v:Fin k→ Fin c) (sign:Fin k→ Bool)
 (A:Finset (Fin k)) (V:Finset (Fin c))
 (hV:∀ e∈A,u e∈V∧v e∈V) :
 let good:= fun D:Finset (Fin k)=>∃ b:Fin c→ Bool,∀ e∈D,Bool.xor (b (u e)) (b (v e))=sign e
 (A.powerset.image (fun X=>Aᶜ.powerset.filter (fun Y=>good (X∪Y)))).card≤ 2 ^ (2 ^ V.card):= by
 intro good;let sat:Finset (Fin k)→ Finset (V→ Bool):= fun X =>
  univ.filter (fun f:V→ Bool =>
   ∀ e∈X,∃ (hu:u e∈V) (hv:v e∈V),Bool.xor (f ⟨u e,hu⟩) (f ⟨v e,hv⟩)=sign e)
 have ja:∀ X₁∈A.powerset,∀ X₂∈A.powerset,sat X₁=sat X₂ →
  Aᶜ.powerset.filter (fun Y=>good (X₁∪Y))=Aᶜ.powerset.filter (fun Y=>good (X₂∪Y)):= by
  intro X₁ hX1 X₂ hX2 hsat;have jb:X₁⊆A:=mem_powerset.mp hX1;have jc:X₂⊆A:=mem_powerset.mp hX2;ext Y;simp only [mem_filter,mem_powerset]
  refine and_congr_right (fun _=>?_)
  have jd:∀ (X₁' X₂':Finset (Fin k)),X₁'⊆A→ X₂'⊆A→ sat X₁'=sat X₂' →
   good (X₁'∪Y)→ good (X₂'∪Y):= by
   intro X₁' X₂' h1s h2s hseq ⟨b,hb⟩
   refine ⟨b,fun e he=>?_⟩
   rcases mu1 he with he2 | heY
   · let f:V→ Bool:= fun x=>b x.val;have hf1:f∈sat X₁':=mf2 ⟨mv _,fun e' he' =>
      ⟨(hV e' (h1s he')).1,(hV e' (h1s he')).2,hb e' (mem_union_left _ he')⟩⟩
     rw [hseq] at hf1;obtain ⟨_,_,hres⟩:=(mf1 hf1).2 e he2;exact hres
   · exact hb e (mem_union_right _ heY)
  exact ⟨jd X₁ X₂ jb jc hsat,jd X₂ X₁ jc jb hsat.symm⟩
 let F:Finset (Fin k)→ Finset (Finset (Fin k)):= fun X=>Aᶜ.powerset.filter (fun Y=>good (X∪Y));let Img:=A.powerset.image sat;let lift:Finset (V→ Bool)→ Finset (Finset (Fin k)):= fun S =>
  if h:∃ X∈A.powerset,sat X=S then F (Classical.choose h) else ∅
 have je:A.powerset.image F⊆Img.image lift:= by
  intro R hR;obtain ⟨X,hX,rfl⟩:=mi1 hR
  refine mi2 ⟨sat X,mi2 ⟨X,hX,rfl⟩,?_⟩
  have hex:∃ X'∈A.powerset,sat X'=sat X:=⟨X,hX,rfl⟩;dsimp only [lift];simp only [hex,↓reduceDIte];have hsp:=Classical.choose_spec hex;exact ja (Classical.choose hex) hsp.1 X hX hsp.2
 calc (A.powerset.image F).card
       ≤ (Img.image lift).card:=card_le_card je
  _≤ Img.card:=card_image_le
  _≤ (univ:Finset (Finset (V→ Bool))).card:=card_le_univ _
  _=2 ^ (2 ^ V.card):= by
     rw [card_univ,Fintype.card_finset,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
open Classical in
lemma qo {c k:ℕ} (_hc:0 < c) (u v:Fin k→ Fin c) (sign:Fin k→ Bool)
 (A:Finset (Fin k)) (hloops:∀ e∈A,u e=v e) :
 let good:= fun D:Finset (Fin k)=>∃ b:Fin c→ Bool,∀ e∈D,Bool.xor (b (u e)) (b (v e))=sign e
 (A.powerset.image (fun X=>Aᶜ.powerset.filter (fun Y=>good (X∪Y)))).card≤ 2:= by
 intro good;let G0:=Aᶜ.powerset.filter (fun Y=>good Y);have ja:A.powerset.image (fun X=>Aᶜ.powerset.filter (fun Y=>good (X∪Y)))⊆{∅,G0}:= by
  intro R hR;obtain ⟨X,hX,rfl⟩:=mi1 hR;have jb:X⊆A:=mem_powerset.mp hX
  by_cases hall:∀ e∈X,sign e=false
  · refine miom (mg2 ?_)
    ext Y;simp only [G0,mem_filter]
    refine and_congr_right (fun _=>⟨fun ⟨b,hb⟩=>⟨b,fun e he=>hb e (mem_union_right _ he)⟩,
     fun ⟨b,hb⟩=>⟨b,fun e he=>?_⟩⟩)
    rcases mu1 he with heX | heY
    · rw [hloops e (jb heX),Bool.xor_self,hall e heX]
    · exact hb e heY
  · refine mn2 (Or.inl ?_)
    ext Y;simp only [mem_filter,notMem_empty,iff_false,not_and];intro _ ⟨b,hb⟩;apply hall;intro e he;have h1:=hb e (mem_union_left _ he);rw [hloops e (jb he),Bool.xor_self] at h1;exact h1.symm
 exact (card_le_card ja).trans (Finset.card_le_two)
open Classical in
lemma qc {c k:ℕ} (u v:Fin k→ Fin c) (sign:Fin k→ Bool)
 (A:Finset (Fin k)) (hloops:∀ e∈Aᶜ,u e=v e) :
 let good:= fun D:Finset (Fin k)=>∃ b:Fin c→ Bool,∀ e∈D,Bool.xor (b (u e)) (b (v e))=sign e
 (A.powerset.image (fun X=>Aᶜ.powerset.filter (fun Y=>good (X∪Y)))).card≤ 2:= by
 intro good;let G0:=Aᶜ.powerset.filter (fun Y=>∀ e∈Y,sign e=false);have ja:A.powerset.image (fun X=>Aᶜ.powerset.filter (fun Y=>good (X∪Y)))⊆{∅,G0}:= by
  intro R hR;obtain ⟨X,_,rfl⟩:=mi1 hR
  by_cases hg:good X
  · refine miom (mg2 ?_)
    ext Y;simp only [G0,mem_filter,mem_powerset]
    refine and_congr_right (fun hYsub=>?_)
    constructor
    · intro ⟨b,hb⟩ e heY;have h1:=hb e (mem_union_right _ heY);rw [hloops e (hYsub heY),Bool.xor_self] at h1;exact h1.symm
    · intro hall;obtain ⟨b,hb⟩:=hg
      refine ⟨b,fun e he=>?_⟩
      rcases mu1 he with heX | heY
      · exact hb e heX
      · rw [hloops e (hYsub heY),Bool.xor_self,hall e heY]
  · refine mn2 (Or.inl ?_)
    ext Y;simp only [mem_filter,notMem_empty,iff_false,not_and];intro _ ⟨b,hb⟩;exact hg ⟨b,fun e he=>hb e (mem_union_left _ he)⟩
 exact (card_le_card ja).trans (Finset.card_le_two)
open Classical in
lemma main_clean (c k:ℕ) (hc:0 < c) (u v:Fin k→ Fin c) (sign:Fin k→ Bool)
 (hgrid:∃ N:ℕ,
  let W:=Fin (N+1) × Fin (N+1);let step:= fun (i j:W) =>
   (i.1.val+1=j.1.val∧i.2=j.2)∨(i.2.val+1=j.2.val∧i.1=j.1)
  let near:= fun (i j:W)=>step i j∨step j i
  ∃ loc:W→ Option (Fin c),
   (∀ color,∃ site,loc site=some color) ∧
   (∀ region p q,loc p=some region→ loc q=some region →
    ReflTransGen (fun i j=>near i j∧loc i=some region∧loc j=some region) p q) ∧
   ∀ e,u e≠v e→ ∃ p q,near p q∧loc p=some (u e)∧loc q=some (v e)) :
 let good:= fun D:Finset (Fin k) =>
  ∃ b:Fin c→ Bool,∀ e∈D,Bool.xor (b (u e)) (b (v e))=sign e
 let count:= fun A:Finset (Fin k) =>
  (A.powerset.image (fun X=>Aᶜ.powerset.filter (fun Y=>good (X∪Y)))).card
 ∃ T:Finset (Finset (Fin k)),univ∈T∧(∀ e,{e}∈T) ∧
  (∀ A∈T,∀ B∈T,A⊆B∨B⊆A∨Disjoint A B) ∧
  (∀ A∈T,1 < A.card→ ∃ B∈T,∃ C∈T,
   B.Nonempty∧C.Nonempty∧Disjoint B C∧B∪C=A) ∧
  ∀ A∈T,count A≤ 2 ^ (64*(Nat.sqrt c+1)):= by
 intro good count;let s:=Nat.sqrt c+1;have hs1:1≤ s:= by dsimp only [s];omega
 by_cases hk0:k=0
 · subst hk0
   refine ⟨{∅},by simp,fun e=>Fin.elim0 e,fun A hA B hB=>?_,fun A hA hA1=>?_,fun A hA=>?_⟩
   · rw [mg1 hA,mg1 hB];exact Or.inl (Finset.Subset.refl _)
   · rw [mg1 hA,card_empty] at hA1;omega
   · rw [mg1 hA];have h1:count ∅≤ 1:= by
      dsimp only [count];rw [Finset.powerset_empty,Finset.image_singleton,card_singleton]
     exact h1.trans (Nat.one_le_two_pow)
 · have ja:(univ:Finset (Fin k)).Nonempty:=⟨⟨0,by omega⟩,mv _⟩
   by_cases hc6:c≤ 6
   · obtain ⟨T,hTun,_,hTsing,hTlam,hTbin⟩:=qn univ ja
     refine ⟨T,hTun,fun e=>hTsing e (mv _),hTlam,hTbin,fun A _=>?_⟩
     have jb:=qk u v sign A univ (fun e _=>⟨mv _,mv _⟩);have hfc:(univ:Finset (Fin c)).card=c:=Fintype.card_fin c;rw [hfc] at jb;have h2c:2 ^ c≤ 64*s:= by
      have h64:2 ^ c≤ 2 ^ 6:=Nat.pow_le_pow_right (by omega) hc6
      have jc:64≤ 64*s:=Nat.le_mul_of_pos_right 64 (by omega)
      omega
     exact jb.trans (Nat.pow_le_pow_right (by omega) h2c)
   · have hc7:7≤ c:= by omega
     obtain ⟨N,loc,hloc_surj,hloc_conn,hloc_edge⟩:=hgrid;have hN1:1≤ N:= by
      by_contra h0;have hN0:N=0:= by omega
      subst hN0;have hle:c≤ (univ:Finset (Fin 1 × Fin 1)).card:= by
       let pick:Fin c→ Fin 1 × Fin 1:= fun a=>Classical.choose (hloc_surj a);have jd:Injective pick:= fun a b hab=> by
        dsimp only [pick] at hab;have h1:=Classical.choose_spec (hloc_surj a);have h2:=Classical.choose_spec (hloc_surj b);rw [hab] at h1;exact Option.some.inj (h1.symm.trans h2)
       calc c=(univ:Finset (Fin c)).card:=(Fintype.card_fin c).symm
        _=(univ.image pick).card:=(card_image_of_injective _ jd).symm
        _≤ (univ:Finset (Fin 1 × Fin 1)).card:=card_le_univ _
      have je:(univ:Finset (Fin 1 × Fin 1)).card=1:= by simp
      omega
     obtain ⟨loc',hloc'_eq,hloc'_surj,hloc'_conn⟩:=qaM hc loc hloc_surj hloc_conn;have jf:∀ e:Fin k,u e≠v e→ ∃ p q,qaE N p q∧loc' p=u e∧loc' q=v e:= by
      intro e he;obtain ⟨p,q,hnear,hp,hq⟩:=hloc_edge e he;exact ⟨p,q,hnear,hloc'_eq p _ hp,hloc'_eq q _ hq⟩
     obtain ⟨M₀,col₀,hg0,hs0,hV0,_,_,horb0,hed0⟩ :=
      qB hN1 hc7 u v loc' hloc'_surj hloc'_conn jf
     obtain ⟨M,col,hg,hsimp,hV,horb,hed,htri⟩ :=
      qU hc7 u v M₀ col₀ hg0 hs0 hV0 horb0 hed0
     have h2F:2≤ M.qbL.card:= by
      have jg:M.qbL.card=M.numF:=rfl;have h3F:3*M.numF=M.D.card:= by
       have jh:M.qbL.sum Finset.card=M.D.card:= by
        rw [← card_biUnion]
        · congr 1;ext d;simp only [mem_biUnion,CMap.qbL,mem_image]
          constructor
          · rintro ⟨_,⟨x,hx,rfl⟩,hd⟩;exact (mf1 hd).1
          · intro hd;exact ⟨qau M.D M.face d,⟨d,hd,rfl⟩,
             mf2 ⟨hd,(qaj M.D M.face M.qbv).1 d hd⟩⟩
        · intro F₁ h1 F₂ h2 hne;obtain ⟨x,hx,rfl⟩:=mi1 h1;obtain ⟨y,hy,rfl⟩:=mi1 h2;change Disjoint (qau M.D M.face x) (qau M.D M.face y);rw [disjoint_left];intro d hd1 hd2;have ji:=(qE M.D M.face M.qbv hx (mf1 hd1).1).mpr (mf1 hd1).2;have jj:=(qE M.D M.face M.qbv hy (mf1 hd2).1).mpr (mf1 hd2).2;exact hne (ji.trans jj.symm)
       have jk:∀ F∈M.qbL,F.card=3:= by
        intro F hF;obtain ⟨d,hd,rfl⟩:=mi1 hF;exact (htri d hd).2
       rw [← jh,sum_congr rfl jk,sum_const,smul_eq_mul,mul_comm];rfl
      have hev:=M.card_even;have jl:=hg.2;omega
     obtain ⟨T_F,hMF_TF,hTF_prop,hTF_sing,hTF_lam,hTF_bin⟩ :=
      qY M col hg hsimp horb htri hc7 h2F
     let NonLoops:Finset (Fin k):=univ.filter (fun e=>u e≠v e);let Loops:Finset (Fin k):=univ.filter (fun e=>u e=v e);have jm:Disjoint NonLoops Loops:= by
      rw [disjoint_left];intro e h1 h2;exact (mf1 h1).2 (mf1 h2).2
     have jn:NonLoops∪Loops=univ:= by
      ext e;simp only [NonLoops,Loops,mem_union,mem_filter,mem_univ,true_and];exact ⟨fun _=>trivial,fun _=>ne_or_eq _ _⟩
     obtain ⟨d_def,hd_def⟩:=hg.1.1;let dartOf:Fin k→ qaz N ⊕ ℕ:= fun e =>
      if h:u e≠v e then Classical.choose (hed e h) else d_def
     have jo:∀ e∈NonLoops,dartOf e∈M.D∧col (dartOf e)=u e∧col (M.rev (dartOf e))=v e:= by
      intro e he;have hne:u e≠v e:=(mf1 he).2;dsimp only [dartOf];split_ifs;exact Classical.choose_spec (hed e hne)
     let faceOf:Fin k→ Finset (qaz N ⊕ ℕ):= fun e=>qau M.D M.face (dartOf e);have jp:∀ e∈NonLoops,faceOf e∈M.qbL:= fun e he =>
      mi2 ⟨dartOf e,(jo e he).1,rfl⟩
     let eqsOf:Finset (Finset (qaz N ⊕ ℕ))→ Finset (Fin k):= fun A =>
      NonLoops.filter (fun e=>faceOf e∈A)
     have jq:∀ A B,A⊆B→ eqsOf A⊆eqsOf B:= fun A B hAB e he =>
      mf2 ⟨(mf1 he).1,hAB (mf1 he).2⟩
     have jr:∀ A B,Disjoint A B→ Disjoint (eqsOf A) (eqsOf B):= fun A B hAB =>
      disjoint_left.mpr fun e h1 h2 =>
       disjoint_left.mp hAB (mf1 h1).2 (mf1 h2).2
     have js:∀ A B,eqsOf (A∪B)=eqsOf A∪eqsOf B:= by
      intro A B;ext e;simp only [eqsOf,mem_filter,mem_union];tauto
     have jt:eqsOf M.qbL=NonLoops:= by
      ext e;simp only [eqsOf,mem_filter,and_iff_left_iff_imp];exact jp e
     have ju:∀ A:Finset (Finset (qaz N ⊕ ℕ)),
      qan M col (8*s) A→ count (eqsOf A)≤ 2 ^ (64*s):= by
      intro A ⟨hAsub,_,hAcne,w,γ,hw3,hwB,hbd,hinj,hcyc⟩;let σ:Fin w→ Fin c:= fun i=>col (γ i);let InA:Fin c→ Prop:= fun x=>(∃ d∈A.biUnion id,col d=x)∧x∉univ.image σ;have jv:∀ e∈eqsOf A,(u e∈univ.image σ∨InA (u e))∧(v e∈univ.image σ∨InA (v e)):= by
       intro e he;have jw:=(mf1 he).1;have hFA:=(mf1 he).2;have hsp:=jo e jw;have jx:dartOf e∈A.biUnion id:=(qT M hAsub (dartOf e)).mpr ⟨hsp.1,hFA⟩;constructor
       · by_cases h:u e∈univ.image σ
         · exact Or.inl h
         · exact Or.inr ⟨⟨dartOf e,jx,hsp.2.1⟩,h⟩
       · by_cases h:v e∈univ.image σ
         · exact Or.inl h
         · by_cases hr:M.rev (dartOf e)∈A.biUnion id
           · exact Or.inr ⟨⟨M.rev (dartOf e),hr,hsp.2.2⟩,h⟩
           · exfalso
             have jy:dartOf e∈qaI M A:=mf2 ⟨jx,hr⟩;rw [hbd] at jy;obtain ⟨i,_,hi⟩:=mi1 jy;rw [← hsp.2.2,← hi,hcyc i] at h;exact h (mi2 ⟨_,mv _,rfl⟩)
      have jz:∀ e∈(eqsOf A)ᶜ,u e≠v e →
       (u e∉univ.image σ→ ¬ InA (u e))∧(v e∉univ.image σ→ ¬ InA (v e)):= by
       intro e he hne;have jw:e∈NonLoops:=mf2 ⟨mv _,hne⟩;have jA:faceOf e∉A:= fun h=>(Finset.mem_compl.mp he) (mf2 ⟨jw,h⟩);have hFc:faceOf e∈M.qbL \ A:=ms2 ⟨jp e jw,jA⟩;have hsp:=jo e jw;have jB:dartOf e∈(M.qbL \ A).biUnion id :=
        (qT M sdiff_subset (dartOf e)).mpr ⟨hsp.1,hFc⟩
       constructor
       · intro hu_nb hIn;obtain ⟨d,hd_bd,hcd⟩:=qp M col horb hAsub hIn.1 ⟨dartOf e,jB,hsp.2.1⟩;rw [hbd] at hd_bd;obtain ⟨i,_,rfl⟩:=mi1 hd_bd;exact hu_nb (mi2 ⟨i,mv _,hcd⟩)
       · intro hv_nb hIn
         by_cases hr:M.rev (dartOf e)∈(M.qbL \ A).biUnion id
         · obtain ⟨d,hd_bd,hcd⟩:=qp M col horb hAsub hIn.1 ⟨M.rev (dartOf e),hr,hsp.2.2⟩;rw [hbd] at hd_bd;obtain ⟨i,_,rfl⟩:=mi1 hd_bd;exact hv_nb (mi2 ⟨i,mv _,hcd⟩)
         · have jy:dartOf e∈qaI M (M.qbL \ A):=mf2 ⟨jB,hr⟩;rw [qag M hAsub,hbd] at jy;obtain ⟨d',hd',hri⟩:=mi1 jy;obtain ⟨i,_,rfl⟩:=mi1 hd';have hvi:v e=col (γ i):= by
            rw [← hsp.2.2,← hri,M.rev_inv _ (qaf M hAsub (by rw [hbd];exact mi2 ⟨i,mv _,rfl⟩))]
           exact hv_nb (mi2 ⟨i,mv _,hvi.symm⟩)
      have hnc:∀ X⊆eqsOf A,qah w (fun i j =>
       Relation.EqvGen (fun x y=>∃ e∈X,(u e=x∧v e=y)∨(u e=y∧v e=x)) (σ i) (σ j)):= by
       intro X hXsub;let Xd:=X.image dartOf;have jC:Xd⊆A.biUnion id:= by
        intro d hd;obtain ⟨e,heX,rfl⟩:=mi1 hd;have heA:=hXsub heX;exact (qT M hAsub (dartOf e)).mpr ⟨(jo e (mf1 heA).1).1,(mf1 heA).2⟩
       have jD:=qS M col hg horb hAsub hAcne hw3 γ hbd hinj hcyc Xd jC;have jE:∀ x y,
        Relation.EqvGen (fun x y=>∃ e∈X,(u e=x∧v e=y)∨(u e=y∧v e=x)) x y ↔
        Relation.EqvGen (fun x y=>∃ d∈Xd,(col d=x∧col (M.rev d)=y)∨(col d=y∧col (M.rev d)=x)) x y:= by
        intro x y;constructor <;> intro hr
        · induction hr with
          | rel a b hab =>
           obtain ⟨e,heX,h1 | h2⟩:=hab
           · have hsp:=jo e (mf1 (hXsub heX)).1;exact Relation.EqvGen.rel _ _ ⟨dartOf e,mi2 ⟨e,heX,rfl⟩,Or.inl ⟨hsp.2.1.trans h1.1,hsp.2.2.trans h1.2⟩⟩
           · have hsp:=jo e (mf1 (hXsub heX)).1;exact Relation.EqvGen.rel _ _ ⟨dartOf e,mi2 ⟨e,heX,rfl⟩,Or.inr ⟨hsp.2.1.trans h2.1,hsp.2.2.trans h2.2⟩⟩
          | refl _=>exact Relation.EqvGen.refl _
          | symm _ _ _ ih=>exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2=>exact Relation.EqvGen.trans _ _ _ ih1 ih2
        · induction hr with
          | rel a b hab =>
           obtain ⟨d,hdX,hd_or⟩:=hab;obtain ⟨e,heX,rfl⟩:=mi1 hdX;have hsp:=jo e (mf1 (hXsub heX)).1
           rcases hd_or with h1 | h2
           · exact Relation.EqvGen.rel _ _ ⟨e,heX,Or.inl ⟨hsp.2.1.symm.trans h1.1,hsp.2.2.symm.trans h1.2⟩⟩
           · exact Relation.EqvGen.rel _ _ ⟨e,heX,Or.inr ⟨hsp.2.1.symm.trans h2.1,hsp.2.2.symm.trans h2.2⟩⟩
          | refl _=>exact Relation.EqvGen.refl _
          | symm _ _ _ ih=>exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2=>exact Relation.EqvGen.trans _ _ _ ih1 ih2
       intro a b c_i d hab hbc hcd hac hbd_r;exact (jE (σ a) (σ b)).mpr (jD a b c_i d hab hbc hcd ((jE _ _).mp hac) ((jE _ _).mp hbd_r))
      have jb:=qa c k u v sign (eqsOf A) w σ InA jv jz hnc;have jF:1+8 ^ w≤ 2 ^ (64*s):= by
       have h8:8 ^ w=2 ^ (3*w):= by rw [pow_mul];norm_num
       rw [h8];have jG:2 ^ (3*w)≤ 2 ^ (24*s):=Nat.pow_le_pow_right (by omega) (by omega)
       have jH:1+2 ^ (24*s)≤ 2 ^ (24*s+1):= by
        rw [pow_succ];have:1≤ 2 ^ (24*s):=Nat.one_le_two_pow;omega
       have jI:2 ^ (24*s+1)≤ 2 ^ (64*s):=Nat.pow_le_pow_right (by omega) (by omega)
       omega
      exact jb.trans jF
     have jJ:∀ F∈M.qbL,∀ S⊆eqsOf {F},count S≤ 2 ^ (64*s):= by
      intro F hFM S hSsub;obtain ⟨d₀,hd0,rfl⟩:=mi1 hFM;have htr:=qam M col hsimp horb htri hd0;let V3:Finset (Fin c):={col d₀,col (M.face d₀),col (M.face (M.face d₀))};have jK:V3.card≤ 3:= by
       dsimp only [V3]
       calc ({col d₀,col (M.face d₀),col (M.face (M.face d₀))}:Finset (Fin c)).card
             ≤ 1+({col (M.face d₀),col (M.face (M.face d₀))}:Finset (Fin c)).card:= by
               have:=card_insert_le (col d₀) {col (M.face d₀),col (M.face (M.face d₀))};omega
        _≤ 1+2:=Nat.add_le_add_left Finset.card_le_two 1
        _=3:=rfl
      have jL:∀ e∈S,u e∈V3∧v e∈V3:= by
       intro e he;have heF:=hSsub he;have jw:=(mf1 heF).1;have jM:qau M.D M.face (dartOf e)=qau M.D M.face d₀:=mg1 (mf1 heF).2;have hsp:=jo e jw;have jN:dartOf e∈({d₀,M.face d₀,M.face (M.face d₀)}:Finset _):= by
        rw [← htr.2.2.2.1,← jM];exact mf2 ⟨hsp.1,(qaj M.D M.face M.qbv).1 _ hsp.1⟩
       simp only [mem_insert,mem_singleton] at jN
       rcases jN with heq | heq | heq
       · rw [← hsp.2.1,← hsp.2.2,heq,← htr.2.2.2.2.1];simp [V3]
       · rw [← hsp.2.1,← hsp.2.2,heq,← htr.2.2.2.2.2.1];simp [V3]
       · rw [← hsp.2.1,← hsp.2.2,heq,← htr.2.2.2.2.2.2.1];simp [V3]
      have jb:=qk u v sign S V3 jL;have jO:2 ^ V3.card≤ 64*s:= by
       have:2 ^ V3.card≤ 2 ^ 3:=Nat.pow_le_pow_right (by omega) jK
       omega
      exact jb.trans (Nat.pow_le_pow_right (by omega) jO)
     have jP:NonLoops.Nonempty →
      ∃ T_NL:Finset (Finset (Fin k)),
       NonLoops∈T_NL ∧
       (∀ S∈T_NL,S⊆NonLoops∧S.Nonempty∧count S≤ 2 ^ (64*s)) ∧
       (∀ e∈NonLoops,{e}∈T_NL) ∧
       (∀ S₁∈T_NL,∀ S₂∈T_NL,S₁⊆S₂∨S₂⊆S₁∨Disjoint S₁ S₂) ∧
       (∀ S∈T_NL,1 < S.card→ ∃ B∈T_NL,∃ C∈T_NL,B.Nonempty∧C.Nonempty∧Disjoint B C∧B∪C=S):= by
      intro hNLne;let leafTree:Finset (qaz N ⊕ ℕ)→ Finset (Finset (Fin k)):= fun F =>
       if h:(eqsOf {F}).Nonempty then Classical.choose (qn (eqsOf {F}) h) else ∅
      let T_top:Finset (Finset (Fin k)):=(T_F.image eqsOf).filter Finset.Nonempty;let T_leaves:Finset (Finset (Fin k)):=M.qbL.biUnion leafTree;let T_NL:=T_top∪T_leaves;have jQ:∀ S∈T_top,S⊆NonLoops∧S.Nonempty∧count S≤ 2 ^ (64*s):= by
       intro S hS;obtain ⟨hSim,jT⟩:=mf1 hS;obtain ⟨A,jV,rfl⟩:=mi1 hSim
       refine ⟨filter_subset _ _,jT,?_⟩
       by_cases hAM:A=M.qbL
       · subst hAM;rw [jt];have jR:NonLoopsᶜ=Loops:= by
          ext e;simp only [NonLoops,Loops,Finset.mem_compl,mem_filter,mem_univ,true_and,not_not]
         have h2:=qc u v sign NonLoops (fun e he=> by rw [jR] at he;exact (mf1 he).2)
         exact h2.trans (Nat.le_trans (by omega:2≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
       · exact ju A ((hTF_prop A jV).2.2 hAM)
      have jS:∀ S∈T_leaves,∃ F∈M.qbL,S⊆eqsOf {F}∧S.Nonempty∧count S≤ 2 ^ (64*s):= by
       intro S hS;obtain ⟨F,hFM,hSF⟩:=mb1 hS;dsimp only [leafTree] at hSF
       split_ifs at hSF with hne
       · have hsp:=(Classical.choose_spec (qn (eqsOf {F}) hne)).2.1 S hSF;exact ⟨F,hFM,hsp.1,hsp.2,jJ F hFM S hsp.1⟩
       · exact ab hSF (notMem_empty _)
      refine ⟨T_NL,?_,?_,?_,?_,?_⟩
      · exact mem_union_left _ (mf2 ⟨mi2 ⟨M.qbL,hMF_TF,jt⟩,hNLne⟩)
      · intro S hS;rcases mu1 hS with h1 | h2
        · exact jQ S h1
        · obtain ⟨F,_,hsub,hne,jb⟩:=jS S h2;exact ⟨hsub.trans (filter_subset _ _),hne,jb⟩
      · intro e he;have hFM:faceOf e∈M.qbL:=jp e he;have heF:e∈eqsOf {faceOf e}:=mf2 ⟨he,Finset.mem_singleton_self _⟩
        refine mem_union_right _ (mb2 ⟨faceOf e,hFM,?_⟩)
        dsimp only [leafTree];have hne:(eqsOf {faceOf e}).Nonempty:=⟨e,heF⟩;simp only [hne,↓reduceDIte];exact (Classical.choose_spec (qn (eqsOf {faceOf e}) hne)).2.2.1 e heF
      · intro S₁ h1 S₂ h2
        rcases mu1 h1 with h1t | h1l <;> rcases mu1 h2 with h2t | h2l
        · obtain ⟨A₁,hA1,rfl⟩:=mi1 (mf1 h1t).1;obtain ⟨A₂,hA2,rfl⟩:=mi1 (mf1 h2t).1
          rcases hTF_lam A₁ hA1 A₂ hA2 with h | h | h
          · exact Or.inl (jq _ _ h)
          · exact Or.inr (Or.inl (jq _ _ h))
          · exact Or.inr (Or.inr (jr _ _ h))
        · obtain ⟨A₁,hA1,rfl⟩:=mi1 (mf1 h1t).1;obtain ⟨F₂,hF2,hS2sub,_,_⟩:=jS S₂ h2l
          by_cases hFA:F₂∈A₁
          · exact Or.inr (Or.inl (hS2sub.trans (jq {F₂} A₁ (Finset.singleton_subset_iff.mpr hFA))))
          · exact Or.inr (Or.inr (Finset.disjoint_of_subset_right hS2sub (jr A₁ {F₂} (Finset.disjoint_singleton_right.mpr hFA))))
        · obtain ⟨F₁,hF1,hS1sub,_,_⟩:=jS S₁ h1l;obtain ⟨A₂,hA2,rfl⟩:=mi1 (mf1 h2t).1
          by_cases hFA:F₁∈A₂
          · exact Or.inl (hS1sub.trans (jq {F₁} A₂ (Finset.singleton_subset_iff.mpr hFA)))
          · exact Or.inr (Or.inr (Finset.disjoint_of_subset_left hS1sub (jr {F₁} A₂ (Finset.disjoint_singleton_left.mpr hFA))))
        · obtain ⟨F₁,hF1,hSF1⟩:=mb1 h1l;obtain ⟨F₂,hF2,hSF2⟩:=mb1 h2l
          by_cases jM:F₁=F₂
          · subst jM;dsimp only [leafTree] at hSF1 hSF2
            split_ifs at hSF1 hSF2 with hne
            · exact (Classical.choose_spec (qn (eqsOf {F₁}) hne)).2.2.2.1 S₁ hSF1 S₂ hSF2
            · exact ab hSF1 (notMem_empty _)
          · dsimp only [leafTree] at hSF1 hSF2
            split_ifs at hSF1 hSF2 with jab jac
            · have h1s:=(Classical.choose_spec (qn (eqsOf {F₁}) jab)).2.1 S₁ hSF1;have h2s:=(Classical.choose_spec (qn (eqsOf {F₂}) jac)).2.1 S₂ hSF2;exact Or.inr (Or.inr (Disjoint.mono h1s.1 h2s.1 (jr {F₁} {F₂} (Finset.disjoint_singleton.mpr jM))))
            · exact ab hSF2 (notMem_empty _)
            · exact ab hSF1 (notMem_empty _)
            · exact ab hSF1 (notMem_empty _)
      · intro S hS hS1
        rcases mu1 hS with hSt | hSl
        · have jT:S.Nonempty:=(mf1 hSt).2;let Cands:=T_F.filter (fun A=>eqsOf A=S);have jU:Cands.Nonempty:= by
           obtain ⟨A,hA,hAS⟩:=mi1 (mf1 hSt).1;exact ⟨A,mf2 ⟨hA,hAS⟩⟩
          obtain ⟨A,hAC,hAmin⟩:=Finset.exists_min_image Cands Finset.card jU;have jV:A∈T_F:=(mf1 hAC).1;have hAS:eqsOf A=S:=(mf1 hAC).2
          by_cases hA1:A.card≤ 1
          · have jW:A.card=1:=le_antisymm hA1 (card_pos.mpr (hTF_prop A jV).2.1);obtain ⟨F,rfl⟩:=Finset.card_eq_one.mp jW;have hFM:F∈M.qbL:=(hTF_prop {F} jV).1 (Finset.mem_singleton_self _);have jX:(eqsOf {F}).Nonempty:=hAS ▸ jT;have hsp:=Classical.choose_spec (qn (eqsOf {F}) jX);obtain ⟨B,hB,C,hC,hrest⟩:=hsp.2.2.2.2 S (hAS ▸ hsp.1) hS1
            refine ⟨B,mem_union_right _ (mb2 ⟨F,hFM,?_⟩),
             C,mem_union_right _ (mb2 ⟨F,hFM,?_⟩),hrest⟩
            · dsimp only [leafTree];simp only [jX,↓reduceDIte];exact hB
            · dsimp only [leafTree];simp only [jX,↓reduceDIte];exact hC
          · obtain ⟨A₁,hA1T,A₂,hA2T,h1ne,h2ne,h12disj,h12un⟩:=hTF_bin A jV (by omega)
            have jY:A₁.card+A₂.card=A.card:= by rw [← card_union_of_disjoint h12disj,h12un]
            have jZ:A₁.card < A.card:= by have:=card_pos.mpr h2ne;omega
            have jaa:A₂.card < A.card:= by have:=card_pos.mpr h1ne;omega
            have jab:eqsOf A₁≠S:= fun h=> by
             have:=hAmin A₁ (mf2 ⟨hA1T,h⟩);omega
            have jac:eqsOf A₂≠S:= fun h=> by
             have:=hAmin A₂ (mf2 ⟨hA2T,h⟩);omega
            have jad:eqsOf A₁∪eqsOf A₂=S:= by rw [← js,h12un,hAS]
            have jae:(eqsOf A₁).Nonempty:= by
             by_contra hem;rw [not_nonempty_iff_eq_empty] at hem
             rw [hem,empty_union] at jad;exact jac jad
            have jaf:(eqsOf A₂).Nonempty:= by
             by_contra hem;rw [not_nonempty_iff_eq_empty] at hem
             rw [hem,union_empty] at jad;exact jab jad
            exact ⟨eqsOf A₁,mem_union_left _ (mf2 ⟨mi2 ⟨A₁,hA1T,rfl⟩,jae⟩),
             eqsOf A₂,mem_union_left _ (mf2 ⟨mi2 ⟨A₂,hA2T,rfl⟩,jaf⟩),
             jae,jaf,jr A₁ A₂ h12disj,jad⟩
        · obtain ⟨F,hFM,hSF⟩:=mb1 hSl;dsimp only [leafTree] at hSF
          split_ifs at hSF with hne
          · obtain ⟨B,hB,C,hC,hrest⟩:=(Classical.choose_spec (qn (eqsOf {F}) hne)).2.2.2.2 S hSF hS1
            refine ⟨B,mem_union_right _ (mb2 ⟨F,hFM,?_⟩),
             C,mem_union_right _ (mb2 ⟨F,hFM,?_⟩),hrest⟩
            · dsimp only [leafTree];simp only [hne,↓reduceDIte];exact hB
            · dsimp only [leafTree];simp only [hne,↓reduceDIte];exact hC
          · exact ab hSF (notMem_empty _)
     by_cases hLne:Loops.Nonempty
     · by_cases hNLne:NonLoops.Nonempty
       · obtain ⟨T_NL,hNL_in,hNL_prop,hNL_sing,hNL_lam,hNL_bin⟩:=jP hNLne;obtain ⟨T_L,hL_in,hL_prop,hL_sing,hL_lam,hL_bin⟩:=qn Loops hLne
         refine ⟨insert univ (T_NL∪T_L),mem_insert_self _ _,fun e=>?_,fun A hA B hB=>?_,fun A hA hA1=>?_,fun A hA=>?_⟩
         · by_cases hne:u e≠v e
           · exact miom (mem_union_left _ (hNL_sing e (mf2 ⟨mv _,hne⟩)))
           · push Not at hne;exact miom (mem_union_right _ (hL_sing e (mf2 ⟨mv _,hne⟩)))
         · rcases mn1 hA with rfl | hA1 <;> rcases mn1 hB with rfl | hB1
           · exact Or.inl (Finset.Subset.refl _)
           · exact Or.inr (Or.inl (Finset.subset_univ _))
           · exact Or.inl (Finset.subset_univ _)
           · rcases mu1 hA1 with ha1 | ha2 <;> rcases mu1 hB1 with hb1 | hb2
             · exact hNL_lam A ha1 B hb1
             · exact Or.inr (Or.inr (Disjoint.mono (hNL_prop A ha1).1 (hL_prop B hb2).1 jm))
             · exact Or.inr (Or.inr (Disjoint.mono (hL_prop A ha2).1 (hNL_prop B hb1).1 jm.symm))
             · exact hL_lam A ha2 B hb2
         · rcases mn1 hA with rfl | hA2
           · exact ⟨NonLoops,miom (mem_union_left _ hNL_in),
              Loops,miom (mem_union_right _ hL_in),
              hNLne,hLne,jm,jn⟩
           · rcases mu1 hA2 with h1 | h2
             · obtain ⟨B,hB,C,hC,hrest⟩:=hNL_bin A h1 hA1;exact ⟨B,miom (mem_union_left _ hB),
                C,miom (mem_union_left _ hC),hrest⟩
             · obtain ⟨B,hB,C,hC,hrest⟩:=hL_bin A h2 hA1;exact ⟨B,miom (mem_union_right _ hB),
                C,miom (mem_union_right _ hC),hrest⟩
         · rcases mn1 hA with rfl | hA2
           · have h2:=qc u v sign univ (fun e he=> by simp at he)
             exact h2.trans (Nat.le_trans (by omega:2≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
           · rcases mu1 hA2 with h1 | h2
             · exact (hNL_prop A h1).2.2
             · have h2l:=qo hc u v sign A (fun e he=>(mf1 ((hL_prop A h2).1 he)).2);exact h2l.trans (Nat.le_trans (by omega:2≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
       · rw [not_nonempty_iff_eq_empty] at hNLne;have jag:Loops=univ:= by rw [← jn,hNLne,empty_union]
         obtain ⟨T_L,hL_in,hL_prop,hL_sing,hL_lam,hL_bin⟩:=qn Loops hLne;rw [jag] at hL_in hL_sing
         refine ⟨T_L,hL_in,fun e=>hL_sing e (mv _),hL_lam,hL_bin,fun A hA=>?_⟩
         have h2l:=qo hc u v sign A (fun e he=>(mf1 ((hL_prop A hA).1 he)).2);exact h2l.trans (Nat.le_trans (by omega:2≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
     · rw [not_nonempty_iff_eq_empty] at hLne;have jah:NonLoops=univ:= by rw [← jn,hLne,union_empty]
       obtain ⟨T_NL,hNL_in,hNL_prop,hNL_sing,hNL_lam,hNL_bin⟩:=jP (jah.symm ▸ ja);rw [jah] at hNL_in hNL_sing;exact ⟨T_NL,hNL_in,fun e=>hNL_sing e (mv _),hNL_lam,hNL_bin,fun A hA=>(hNL_prop A hA).2.2⟩
end MainTheorem
end PEqualNP.Outside.L_lib_2834_aux
theorem PEqualNP.Outside.L_lib_2834 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ c k : ℕ, 0 < c → ∀ (u v : Fin k → Fin c) (sign : Fin k → Bool),
  (∃ N : ℕ,
    let W := Fin (N+1) × Fin (N+1)
    let step := fun (i j : W) =>
      (i.1.val+1 = j.1.val ∧ i.2 = j.2) ∨ (i.2.val+1 = j.2.val ∧ i.1 = j.1)
    let near := fun (i j : W) => step i j ∨ step j i
    ∃ loc : W → Option (Fin c),
      (∀ color, ∃ site, loc site = some color) ∧
      (∀ region p q, loc p = some region → loc q = some region →
        Relation.ReflTransGen (fun i j => near i j ∧ loc i = some region ∧ loc j = some region) p q) ∧
      ∀ e, u e ≠ v e → ∃ p q, near p q ∧ loc p = some (u e) ∧ loc q = some (v e)) →
  let good := fun D : Finset (Fin k) =>
    ∃ b : Fin c → Bool, ∀ e ∈ D, Bool.xor (b (u e)) (b (v e)) = sign e
  let count := fun A : Finset (Fin k) =>
    (A.powerset.image (fun X => Aᶜ.powerset.filter (fun Y => good (X ∪ Y)))).card
  ∃ T : Finset (Finset (Fin k)), Finset.univ ∈ T ∧ (∀ e, {e} ∈ T) ∧
    (∀ A ∈ T, ∀ B ∈ T, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧
    (∀ A ∈ T, 1 < A.card → ∃ B ∈ T, ∃ C ∈ T,
      B.Nonempty ∧ C.Nonempty ∧ Disjoint B C ∧ B ∪ C = A) ∧
    ∀ A ∈ T, count A ≤ 2^(64*(Nat.sqrt c+1)) := by
  intro c k hc u v sign hgrid
  obtain ⟨T, hTuniv, hTsing, hTlam, hTbin, hTcnt⟩ :=
    PEqualNP.Outside.L_lib_2834_aux.main_clean c k hc u v sign hgrid
  refine ⟨T, hTuniv, hTsing, hTlam, ?_, ?_⟩
  · intro A hA hcard
    obtain ⟨B, hB, C, hC, hBne, hCne, hdisj, hBC⟩ := hTbin A hA hcard
    refine ⟨B, hB, C, hC, hBne, hCne, hdisj, ?_⟩
    ext e; rw [← hBC]; simp only [Finset.mem_union]
  · intro A hA
    refine le_trans (le_of_eq (congrArg Finset.card ?_)) (hTcnt A hA)
    ext S; simp only [Finset.mem_image, Finset.mem_powerset]
    refine exists_congr fun X => and_congr_right fun _ => Iff.of_eq (congrArg (· = S) ?_)
    ext Y; simp only [Finset.mem_filter, Finset.mem_powerset]
    refine and_congr (by simp only [Finset.subset_iff, Finset.mem_compl]) ?_
    exact exists_congr fun b => forall_congr' fun e => imp_congr (by simp only [Finset.mem_union]) Iff.rfl

