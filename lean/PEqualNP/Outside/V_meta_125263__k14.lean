import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_125263__k14_aux
noncomputable section
open Nat (land lor xor beq ble shiftRight beq_eq ble_eq)
lemma ac:(false=true)=False:=Bool.false_eq_true
lemma ad(a b:Bool):((a||b)=true)=(a=true∨b=true):=Bool.or_eq_true a b
lemma ae{a b:Bool}:((a&&b)=true)↔(a=true∧b=true):=Bool.and_eq_true_iff
lemma af(a b:Bool):((a&&b)=true)=(a=true∧b=true):=Bool.and_eq_true a b
lemma ag:(!true)=false:=rfl
lemma ah:(!false)=true:=rfl
lemma ai(b:Bool):(true&&b)=b:=Bool.true_and b
lemma aj(b:Bool):(false&&b)=false:=Bool.false_and b
lemma ak(b:Bool):(true||b)=true:=Bool.true_or b
lemma al(b:Bool):(false||b)=b:=Bool.false_or b
lemma an(b:Bool):(b&&true)=b:=Bool.and_true b
lemma ao{α:Type*}{l1 l2:List α}{p:α->Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ap(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma aq(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma ar{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma au(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma aw(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma ax{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma ay{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma az{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b∨a∈l:=List.mem_cons
lemma bc{α:Type*}{p:α->Bool}:[].any p=false:=rfl
lemma bd{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma be{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma bf{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma bg{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b∨a∈s:=Finset.mem_insert
lemma bh{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s∧p a:=Finset.mem_filter
lemma bi{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def m0:ℕ->Finset α->Prop
 | 0,av=>goal ∈ av
 | k+1,av=>m0 k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,m0 k (insert z av)) \/
   (∃ a ∈ av,∃ z ∈ uop a,m0 k (insert z av))
def m3:ℕ->Finset α->Finset α->Prop
 | 0,av0,av=>av ⊆ av0
 | u+1,av0,av=>m3 u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,m3 u (insert z av0) av) \/
   (∃ a ∈ av0,∃ z ∈ uop a,m3 u (insert z av0) av)
def Dc (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def t1 (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A d:Finset α,Dc bop uop A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def k4:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',t1 bop uop s z s'/\k4 zs s'
variable {bop uop goal}
theorem T0 {k n:ℕ} {av:Finset α} (h:m0 bop uop goal k av) (d:k <= n) :
  m0 bop uop goal n av:=by
 induction d with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem F6 {k:ℕ} {av1 av2:Finset α} (h:m0 bop uop goal k av1) (d:av1 ⊆ av2) :
  m0 bop uop goal k av2:=by
 induction k generalizing av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,e,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip d)
  . exact Or.inr (Or.inl ⟨a,d ha,b,d hb,e,z,hz,ih tail (Finset.insert_subset_insert z d)⟩)
  . exact Or.inr (Or.inr ⟨a,d ha,z,hz,ih tail (Finset.insert_subset_insert z d)⟩)
theorem I9 {u:ℕ} {av0 av1 av2:Finset α}
  (h:m3 bop uop u av0 av1) (d:av2 ⊆ av1):m3 bop uop u av0 av2:=by
 induction u generalizing av0 with
 | zero=>exact d.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,e,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,e,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem R8 {u m:ℕ} {av0 av:Finset α}
  (hr:m3 bop uop u av0 av) (hb:m0 bop uop goal m av) :
  m0 bop uop goal (u+m) av0:=by
 induction u generalizing av0 with
 | zero=>simpa using F6 hb hr
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',d,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',d,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem Q1 {u:ℕ} {av0 av:Finset α} (h:m3 bop uop u av0 av) :
 m3 bop uop (u+1) av0 av:=Or.inl h
theorem Q6 {u:ℕ} {av0 av:Finset α} (h:m3 bop uop u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (e:a≠b) (hz:z ∈ bop a b) :
  m3 bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,e,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,d,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,d,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem Q7 {u:ℕ} {av0 av:Finset α} (h:m3 bop uop u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m3 bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,d,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,d,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem Ld {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:m3 bop uop u av0 s) (hs:t1 bop uop s z s') :
  m3 bop uop (u+1) av0 s':=by
 rcases hs with ⟨A,f,h,_,d,rfl⟩;have e:f ⊆ s:=d ▸ Finset.subset_union_right;rcases h with ⟨a,b,i,rfl,hz⟩ | ⟨a,rfl,hz⟩
 . have ha:a ∈ s:=d ▸ Finset.mem_union_left _ (by simp);have hb:b ∈ s:=d ▸ Finset.mem_union_left _ (by simp);exact I9 (Q6 hr ha hb i hz) (Finset.insert_subset_insert z e)
 . have ha:a ∈ s:=d ▸ Finset.mem_union_left _ (by simp);exact I9 (Q7 hr ha hz) (Finset.insert_subset_insert z e)
theorem R1 {k:ℕ} {av:Finset α} (h:m0 bop uop goal k av) :
  ∃ zs:List α,zs.length <= k/\∃ s ⊆ av,k4 bop uop goal zs s:=by
 induction k generalizing av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,m,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,j⟩:=ih skip;exact ⟨zs,Nat.le_succ_of_le e,s,hs,j⟩
  . obtain ⟨zs,e,t,ht,j⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,j⟩
    . have i:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let d:=t.erase z
      have l:d ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) l
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       ⟨{a,b},d,Or.inl ⟨a,b,m,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩
      simpa [d,Finset.insert_erase i] using j
  . obtain ⟨zs,e,t,ht,j⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,j⟩
    . have i:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let d:=t.erase z
      have l:d ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) l
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       ⟨{a},d,Or.inr ⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩
      simpa [d,Finset.insert_erase i] using j
theorem Kp {zs:List α} {s:Finset α} (h:k4 bop uop goal zs s) :
  m0 bop uop goal zs.length s:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,f,j,_,d,rfl⟩,i⟩;have hb:=ih i;have e:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (d ▸ Finset.subset_union_right);rcases j with ⟨a,b,l,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . exact Or.inr (Or.inl ⟨a,d ▸ Finset.mem_union_left _ (by simp),
     b,d ▸ Finset.mem_union_left _ (by simp),l,z,hz,F6 hb e⟩)
  . exact Or.inr (Or.inr ⟨a,d ▸ Finset.mem_union_left _ (by simp),z,hz,F6 hb e⟩)
theorem t6 {zs:List α} {s:Finset α} (h:k4 bop uop goal zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,d,j,e,rfl,rfl⟩,i⟩;have f:z ∉ d:=fun hm=>e (Finset.mem_union_right _ hm);have ht:=ih i;rw [Finset.card_insert_of_notMem f] at ht;have hu:=Finset.card_union_le A d;rcases j with ⟨a,b,_,rfl,_⟩ | ⟨a,rfl,_⟩
  . have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [bf];omega
  . simp only [Finset.card_singleton,bf] at hu ⊢;omega
theorem Kj (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (d:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:k4 bop uop goal zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,i,_,rfl,rfl⟩,f⟩;obtain ⟨w,hw,hD⟩:=ih f;rcases Finset.mem_insert.mp hw with rfl | hw
  . rcases i with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,hz⟩
    . rcases e a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨a,Finset.mem_union_left _ (by simp),d a w hz hD⟩
  . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem J3 (D:α->Prop) (hd:D goal)
  (j:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:k4 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,d,l,i,rfl,rfl⟩,f⟩;have e:z ∉ d:=fun hm=>i (Finset.mem_union_right _ hm);have ht:=t6 f;rw [Finset.card_insert_of_notMem e] at ht;have hu:=Finset.card_union_le A d;rcases l with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,_⟩
  . have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem e];simp only [bf] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih f hcard';rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases j a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . simp only [Finset.card_singleton,bf] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def K7 (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A d:Finset ℕ,Dc bop uop A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ d/\s'=insert z d
def q8:ℕ->List ℕ->Finset ℕ->Prop
 | _,[],s=>s={goal}
 | ls,z::zs,s=>∃ s',K7 bop uop ls s z s'/\q8 z zs s'
variable {bop uop goal}
theorem x8 {ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:q8 bop uop goal ls zs s) :
  k4 bop uop goal zs s:=by
 induction zs generalizing ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,d,f,_,hz,hs,hs'⟩,e⟩;exact ⟨s',⟨A,d,f,hz,hs,hs'⟩,ih e⟩
lemma Lp {s0 s1 l5:Finset ℕ} {z1 z2:ℕ}
  (h1:t1 bop uop s0 z1 s1) (h2:t1 bop uop s1 z2 l5)
  (v:¬ K7 bop uop z1 s1 z2 l5) :
  (∃ s' ⊆ s0,t1 bop uop s' z1 l5) \/
  (z2 < z1/\∃ sm,t1 bop uop s0 z2 sm/\t1 bop uop sm z1 l5):=by
 rcases h1 with ⟨A1,r1,t,j,hs0,hs1⟩;rcases h2 with ⟨A2,x7,s,i,hs1',u⟩;have z:z1≠z2:=fun he=>i (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,x7,s,hc,i,hs1',u⟩
 have f:z1 ∉ A2:=fun hm=>o (Or.inr (Or.inl hm))
 have z0:z2 < z1:=by
  have hle:z2 <= z1:=Nat.le_of_not_lt (fun h=>o (Or.inr (Or.inr h)));omega
 have q:z1 ∈ x7:=by
  have hm:z1 ∈ A2 ∪ x7:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _;exact (Finset.mem_union.mp hm).resolve_left f
 let Q:=x7.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 x7;have e:x7=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1 ∉ r1:=fun hm=>j (hs0 ▸ Finset.mem_union_right _ hm)
 have d:r1=A2 ∪ Q:=by
  ext x
  have y:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [<- hs1,hs1',<- e]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [n,f,r]
  . simpa [bg,hx] using y
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>i (hs1 ▸ Finset.mem_insert_of_mem hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw [hs0,d];exact Finset.union_subset_union_right Finset.subset_union_right
   . intro hm;exact j (hs0 ▸ (Finset.union_subset_union_right (d ▸ Finset.subset_union_right)) hm)
   . ext x;simp only [Finset.mem_union,bg];constructor
     . rintro (h | h)
       . exact Or.inl h
       . exact Or.inr (Or.inr h)
     . rintro (h | rfl | h)
       . exact Or.inl h
       . exact Or.inl p
       . exact Or.inr h
   . rw [u,e,Finset.insert_comm]
 . right
   refine ⟨z0,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw [hs0,d];ext x;simp only [Finset.mem_union];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact z he
     . exact j (hs0 ▸ (Finset.union_subset_union_right (d ▸ Finset.subset_union_right)) hm')
   . rw [Finset.union_insert]
   . rw [u,e,Finset.insert_comm]
def A6:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\A6 xs ys)
 | _,_=>False
lemma Ki (pfx:List ℕ) {xs ys:List ℕ} (h:A6 xs ys) :
  A6 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Lu:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ A6 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,e,hP⟩;have hx:xs=[]:=List.eq_nil_of_length_eq_zero e;subst hx;exact ⟨[],rfl,hP,fun ys i _=>by rw [List.eq_nil_of_length_eq_zero i];exact id⟩
 | succ t ih =>
  intro P n
  classical
  have d:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases n with ⟨xs,e,hP⟩
   cases xs with
   | nil=>simp at e
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj e,hP⟩
  let a0:=Nat.find d;have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec d;obtain ⟨tl0,h,j,f⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [h],j,fun ys i m l=>?_⟩
  cases ys with
  | nil=>simp at i
  | cons b yt =>
   rcases l with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min d hlt ⟨yt,Nat.succ.inj i,m⟩
   . exact f yt (Nat.succ.inj i) m hlex'
def n5 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):List ℕ->Finset ℕ->Finset ℕ->Prop
 | [],s0,s=>s=s0
 | z::zs,s0,s=>∃ sm,t1 bop uop s0 z sm/\n5 bop uop zs sm s
lemma La {p q:List ℕ} {s0 s1 l5:Finset ℕ}
  (h1:n5 bop uop p s0 s1) (h2:n5 bop uop q s1 l5) :
  n5 bop uop (p++q) s0 l5:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,d⟩;exact ⟨sm,hs,ih d⟩
lemma Lr {p:List ℕ} {s0 s1 l5:Finset ℕ} {z:ℕ}
  (h1:n5 bop uop p s0 s1) (h2:t1 bop uop s1 z l5) :
  n5 bop uop (p++[z]) s0 l5 :=
 La h1 ⟨l5,h2,rfl⟩
lemma Jz {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:n5 bop uop p s0 s1) (h2:k4 bop uop goal q s1) :
  k4 bop uop goal (p++q) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,d⟩;exact ⟨sm,hs,ih d⟩
lemma Ku {p:List ℕ} {av0 s0 s:Finset ℕ}
  (d:s0 ⊆ av0) (h:n5 bop uop p s0 s) :
  m3 bop uop p.length av0 s:=by
 have h0:m3 bop uop 0 av0 s0:=d
 have go:∀ (p:List ℕ) (u:ℕ) (s1 l5:Finset ℕ),
   m3 bop uop u av0 s1->n5 bop uop p s1 l5->m3 bop uop (u+p.length) av0 l5:=by
  intro p;induction p with
  | nil=>intro u s1 l5 hr heq;subst heq;simpa using hr
  | cons z p ih =>
   intro u s1 l5 hr ⟨sm,f,e⟩;have hr':=Ld hr f;have res:=ih (u+1) sm l5 hr' e;simpa [bf,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma Kz {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (o:∀ zs,zs.length < t->∀ s ⊆ av0,¬ k4 bop uop goal zs s)
  (n:∀ ys,ys.length=t->(∃ s' ⊆ av0,k4 bop uop goal ys s')->¬ A6 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   n5 bop uop pfx s0 s ->
   k4 bop uop goal sfx s ->
   q8 bop uop goal (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx s _ _ _ zc;exact zc
 | cons z2 sfx ih =>
  intro pfx s d j f zc;rcases zc with ⟨s_next,p,e⟩
  have zg:K7 bop uop (pfx.getLastD 0) s z2 s_next:=by
   cases z:pfx.reverse with
   | nil =>
    have hp:pfx=[]:=List.reverse_eq_nil_iff.mp z;subst hp;rcases p with ⟨A,zk,zq,hz,hs,hs'⟩;exact ⟨A,zk,zq,Or.inl rfl,hz,hs,hs'⟩
   | cons z1 prev_rev =>
    have hp:pfx=prev_rev.reverse++[z1]:=by
     have:=congrArg List.reverse z;simpa using this
    have zi:pfx.getLastD 0=z1:=by rw [hp];simp
    rw [zi]
    by_contra zn
    have x:∃ s_prev,n5 bop uop prev_rev.reverse s0 s_prev/\t1 bop uop s_prev z1 s:=by
     rw [hp] at f
     have go:∀ L s_cur,n5 bop uop (L++[z1]) s_cur s ->
       ∃ s_prev,n5 bop uop L s_cur s_prev/\t1 bop uop s_prev z1 s:=by
      intro L;induction L with
      | nil =>
       intro s_cur hr;simp only [List.nil_append] at hr;unfold n5 at hr;rcases hr with ⟨sm,hs1,zl⟩;unfold n5 at zl;subst zl;exact ⟨s_cur,rfl,hs1⟩
      | cons u us ihp =>
       intro s_cur hr;change ∃ sm,t1 bop uop s_cur u sm/\n5 bop uop (us++[z1]) sm s at hr;rcases hr with ⟨sm,zp,za⟩;obtain ⟨s_prev,zb,q⟩:=ihp sm za;exact ⟨s_prev,⟨sm,zp,zb⟩,q⟩
     exact go prev_rev.reverse s0 f
    obtain ⟨s_prev,i,q⟩:=x;rcases Lp q p zn with ⟨s',hs'sub,m⟩ | ⟨zr,sm,ze,zd⟩
    . have zf:m3 bop uop prev_rev.reverse.length av0 s' :=
       I9 (Ku hs0 i) hs'sub
      have l:k4 bop uop goal (z1::sfx) s':=⟨s_next,m,e⟩
      have zj:m0 bop uop goal (1+sfx.length) s':=by
       simpa [Nat.add_comm] using Kp l
      have y:m0 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) av0 :=
       R8 zf zj
      obtain ⟨zs',hzs'_le,s_w,zm,z0⟩:=R1 y
      have zh:zs'.length < t:=by
       rw [<- d,hp] at j;simp only [List.length_append,bf,List.length_nil] at j;omega
      exact o zs' zh s_w zm z0
    . let ys:=prev_rev.reverse++(z2::z1::sfx)
      have v:k4 bop uop goal ys s0 :=
       Jz i ⟨sm,ze,⟨s_next,zd,e⟩⟩
      have r:ys.length=t:=by
       rw [<- d,hp] at j;simp only [ys,List.length_append,bf,List.length_nil] at j ⊢;omega
      have zo:A6 ys full_zs:=by
       have zt:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [<- d,hp];simp
       rw [zt];exact Ki prev_rev.reverse (Or.inl zr)
      exact n ys r ⟨s0,hs0,v⟩ zo
  have hreach':n5 bop uop (pfx++[z2]) s0 s_next:=Lr f p;have heq':(pfx++[z2])++sfx=full_zs:=by simpa [bd] using d
  have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
  have h:=ih (pfx++[z2]) s_next heq' j hreach' e;rw [hlast'] at h;exact ⟨s_next,zg,h⟩
theorem Lv {k:ℕ} {av0:Finset ℕ} (h:m0 bop uop goal k av0) :
  ∃ zs:List ℕ,zs.length <= k/\∃ s ⊆ av0,q8 bop uop goal 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=R1 h
 have j:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,k4 bop uop goal zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t <= k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,k4 bop uop goal zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ av0,¬ k4 bop uop goal zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Lu t (fun xs=>∃ s ⊆ av0,k4 bop uop goal xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Kz hs e f zs [] s rfl d rfl n;simpa using p
end Por
section Lists
theorem y2 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem n6 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Np {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem F1 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma U1 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 d,ws=l0++(a::(l1++(b::d)))\/ws=l0++(b::(l1++(a::d))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [az] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,d,rfl⟩:=List.append_of_mem hb';exact ⟨[],l1,d,Or.inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,d,rfl⟩:=List.append_of_mem ha';exact ⟨[],l1,d,Or.inr rfl⟩
    . obtain ⟨l0,l1,d,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,d,Or.inl (by simp [h])⟩
      . exact ⟨x::l0,l1,d,Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma j9 (a b:ℕ):land a b=a&&&b:=rfl
lemma j0 (a b:ℕ):lor a b=a|||b:=rfl
lemma q9 (a b:ℕ):xor a b=a^^^b:=rfl
theorem c5 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def c4 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma F9 (x l:ℕ):c4 x l=(x/64^l) % 64:=by
 unfold c4;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma o2 (x:ℕ):c4 x 0=x % 64:=by rw [F9];simp
lemma n9 (x l:ℕ):c4 x (l+1)=c4 (x/64) l:=by
 rw [F9,F9,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma t7 (x y l:ℕ):c4 (x&&&y) l=c4 x l&&&c4 y l:=by
 unfold c4;apply ar;intro r;simp only [ap,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma p4 (x y l:ℕ):c4 (x|||y) l=c4 x l|||c4 y l:=by
 unfold c4;apply ar;intro r;simp only [ap,aq,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma J0:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c4 x l+c4 y l < 64) ->
  x+y < 64^L/\∀ l < L,c4 (x+y) l=c4 x l+c4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64+y % 64 < 64:=by simpa [o2] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,c4 (x/64) l+c4 (y/64) l < 64:=fun l hl=>by
   simpa [n9] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have i:(x+y)/64=x/64+y/64:=by omega
  have h:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [o2,o2,o2,h]
    | succ l=>rw [n9,n9,n9,i];exact f l (Nat.lt_of_succ_lt_succ hl)
lemma m7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c4 y l <= c4 x l) ->
  x - y < 64^L/\∀ l < L,c4 (x - y) l=c4 x l - c4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have n:x=0:=by simp at hx;omega
  have m:y=0:=by simp at hy;omega
  subst n m;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy i;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:y % 64 <= x % 64:=by simpa [o2] using i 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,c4 (y/64) l <= c4 (x/64) l:=fun l hl=>by
   simpa [n9] using i (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64 <= x/64:=by
   by_contra o
   have p:x/64 < y/64:=Nat.lt_of_not_le o
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c4 b l <= c4 a l)->b <= a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha);have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb);have hhd:b % 64 <= a % 64:=by simpa [o2] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n9] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt p)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [o2,o2,o2,f]
  | succ l=>rw [n9,n9,n9,j];exact e l (Nat.lt_of_succ_lt_succ hl)
def j4:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*j4 L
def t0 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*t0 K rest
lemma z7:∀ (L x:ℕ),x < 64^L ->
  (x&&&j4 L=j4 L<->∀ l < L,32 <= c4 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have i:x=0:=by simp at hx;omega
  subst i;simp [j4]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply ar;intro r;have d:(64:ℕ)=2^6:=by decide
       rw [ap,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only [hr,decide_true,ai];rw [<- ap,h]
       . simp [hr]
     . apply ar;intro r;have d:(64:ℕ)=2^6:=by decide
       rw [ap,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<- ap,h]
   . rintro ⟨hlo,hhi⟩
     apply ar;intro r
     by_cases hr:r < 6
     . have d:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw [ap,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only [hr,decide_true,ai] at h1;rw [ap];exact h1
     . have d:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw [ap,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw [hr',ap];exact h1
  rw [e];unfold j4;have hm:(32+64*j4 L) % 64=32:=by omega
  have hd:(32+64*j4 L)/64=j4 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw [f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,j⟩ l hl
    cases l with
    | zero=>rw [o2];exact h0
    | succ l=>rw [n9];exact j l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [o2] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [n9] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma Q0 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K <= 30) (h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 19+K) :
  t0 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,c4 (t0 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [t0],fun l hl=>by simp at hl⟩
 | cons p d ih =>
  have hp:=h p (by simp);obtain ⟨hlt,e⟩:=ih (fun q hq=>h q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold t0;refine ⟨?_,fun l hl=>?_⟩
  . simp only [bf,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [o2];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [n9];have f:((32+K - p.2)+64*t0 K d)/64=t0 K d:=by omega
     rw [f];simpa [List.getD_cons_succ] using e l (Nat.lt_of_succ_lt_succ hl)
lemma r8 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma M2 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma G1 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Lx {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Lc {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Lm {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Ly {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Mj {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q5 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m8:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m8 n
lemma Q9 (L:ℕ):m8 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m8;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma E8 (L l:ℕ) (hl:l < L):c4 (m8 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m8
  cases l with
  | zero=>rw [o2];omega
  | succ l =>
   rw [n9];have d:(1+64*m8 L)/64=m8 L:=by omega
   rw [d];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Jy (L:ℕ):j4 L=32*m8 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold j4 m8;rw [ih];omega
lemma Le (L:ℕ):shiftRight (j4 L) 5=m8 L:=by
 change (j4 L)>>>5=m8 L;rw [Nat.shiftRight_eq_div_pow,Jy];have d:(2:ℕ)^5=32:=by decide
 rw [d,Nat.mul_div_cancel_left _ (by decide)]
lemma F8 (x y l:ℕ):c4 (x^^^y) l=c4 x l^^^c4 y l:=by
 unfold c4;apply ar;intro r;simp only [ap,aw,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma R7 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Q4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c4 x l=c4 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64=y % 64:=by simpa [o2] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n9] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Mk {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Mv {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma C0 (a b:ℕ):a <= a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,aq]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,ap,aw,aq]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,aq,ap,aw,aq]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have d:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) d)
  (lt_of_le_of_lt (le_max_right a b) d)
 omega
lemma B9 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply ar;intro r;simp only [aq,ap]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact C0 (a&&&b) a
lemma F3 (a b:ℕ):a&&&b <= b:=by
 rw [Nat.and_comm];exact B9 b a
end BitPacked
section MaskOps
def e2 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i3 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def k6 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma T6 (M a b:ℕ):e2 M a b=e2 M b a:=by
 simp [e2,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma q1 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply ar;intro r;simp only [ap]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma q6 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply ar;intro r;simp only [ap,aq]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma C3 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only [ap,aw] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma w7 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [ap,aq] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Q2 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:k6 M' av (a&&&M')) (hb:k6 M' av (b&&&M'))
  (hz:z ∈ e2 M a b) :
  k6 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e2 M' a' b'):=by
 simp only [e2,bh,bg,bi] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [q1] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,q1];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | d
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr d)
           . exact Or.inr ⟨a&&&M',e,b&&&M',d,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [q6] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,w7 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr e)
         . rw [hb1,w7 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr d)
           . exact Or.inr ⟨a&&&M',e,b&&&M',d,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Q3 {M M':ℕ} (d:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:k6 M' av (a&&&M')) (hz:z ∈ i3 M a) :
  k6 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ i3 M' a'):=by
 simp only [i3,bh,bi] at hz;rcases hz with ⟨rfl,_⟩;rw [C3 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',e,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def h7 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma r9 (M' w:ℕ):h7 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold h7;simp
theorem Ka {M M' target:ℕ} (z2:M'&&&M=M')
  (zd:target&&&M'≠0) (zc:target&&&M'≠M') :
  ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   k4 (e2 M) (i3 M) target zs s ->
   (∀ w ∈ s,k6 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>h7 M' w=true)).card <= zs.length /\
    m0 (e2 M') (i3 M') (target&&&M') m av:=by
 intro zs;induction zs with
 | nil =>
  intro s av z0 o;change s={target} at z0;subst z0
  have zg:h7 M' target=false:=by
   cases h:h7 M' target
   . rfl
   . rcases (r9 M' target).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zh:({target}:Finset ℕ).filter (fun w=>h7 M' w=true)=∅:=by
   ext x;simp only [bh,bi,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [zg]
  refine ⟨0,by simp [zh],?_⟩;rcases o target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 zd
  . exact absurd h1 zc
  . exact hm
 | cons z zs ih =>
  intro s av z0 o;rcases z0 with ⟨s',⟨A,d,zf,ze,hs,rfl⟩,v⟩;have za:z ∉ d:=fun hm=>ze (hs ▸ Finset.mem_union_right _ hm)
  have e:∀ w ∈ d,k6 M' av (w&&&M'):=fun w hw =>
   o w (hs ▸ Finset.mem_union_right _ hw)
  rcases zf with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have r:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have z1:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have l:=o a r;have q:=o b z1
    have f:(s.filter (fun w=>h7 M' w=true)).card <=
      (d.filter (fun w=>h7 M' w=true)).card +
      (if h7 M' a=true then 1 else 0)+(if h7 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>h7 M' w=true))
      (d.filter (fun w=>h7 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>h7 M' w=true)).card <=
       (if h7 M' a=true then 1 else 0)+(if h7 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>h7 M' w=true)).card =
      (d.filter (fun w=>h7 M' w=true)).card+(if h7 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>za (Finset.mem_filter.mp hm).1)]
     . simp
    have t:h7 M' a=true->h7 M' b=true->h7 M' z=true:=by
     intro j n;rw [r9] at j n ⊢;simp only [e2,bh,bg,bi] at hz;rcases hz.1 with rfl | rfl
     . rw [q1];rcases j with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [q6];rcases j with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:h7 M' a=true\/h7 M' b=true\/h7 M' z=true
    . have i:k6 M' av (z&&&M'):=by
       rcases u with j | n | y
       . rcases (r9 M' a).mp j with h0 | h1
         . simp only [e2,bh,bg,bi] at hz;rcases hz.1 with rfl | rfl
           . rw [q1,h0];left;simp
           . rw [q6,h0,Nat.zero_or];exact q
         . simp only [e2,bh,bg,bi] at hz;rcases hz.1 with rfl | rfl
           . rw [q1,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact q
           . rw [q6,h1,Nat.or_comm,w7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r9 M' b).mp n with h0 | h1
         . simp only [e2,bh,bg,bi] at hz;rcases hz.1 with rfl | rfl
           . rw [q1,h0];left;simp
           . rw [q6,h0,Nat.or_zero];exact l
         . simp only [e2,bh,bg,bi] at hz;rcases hz.1 with rfl | rfl
           . rw [q1,h1,Nat.and_assoc,Nat.and_self];exact l
           . rw [q6,h1,w7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r9 M' z).mp y with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z d,k6 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z d) av v hinv';refine ⟨m',?_,hb'⟩;simp only [bf]
      cases j:h7 M' a <;> cases n:h7 M' b
      . simp only [j,n,ac,↓reduceIte] at f hcard_s';omega
      . simp only [j,n,ac,↓reduceIte] at f hcard_s';omega
      . simp only [j,n,ac,↓reduceIte] at f hcard_s';omega
      . have y:=t j n;simp only [j,n,y,↓reduceIte] at f hcard_s';omega
    . push Not at u
      obtain ⟨j,n,y⟩:=u;have hfa':h7 M' a=false:=Bool.eq_false_iff.mpr j;have hfb':h7 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':h7 M' z=false:=Bool.eq_false_iff.mpr y;simp only [hfa',hfb',hfz',ac,↓reduceIte,Nat.add_zero] at f hcard_s';rcases Q2 av l q hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,k6 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih (insert z d) av v hinv';exact ⟨m',by simp only [bf];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,k6 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih (insert z d) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [bf];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have r:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have l:=o a r;have zb:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have p:h7 M' z=h7 M' a:=by
     rw [zb,Bool.eq_iff_iff,r9,r9,C3 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have f:(s.filter (fun w=>h7 M' w=true)).card <=
      (d.filter (fun w=>h7 M' w=true)).card+(if h7 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if h7 M' a=true then {a} else ∅)
      (d.filter (fun w=>h7 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z d).filter (fun w=>h7 M' w=true)).card =
      (d.filter (fun w=>h7 M' w=true)).card+(if h7 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,p]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>za (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases j:h7 M' a=true
    . have i:k6 M' av (z&&&M'):=by
       rcases (r9 M' z).mp (p ▸ j) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z d,k6 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z d) av v hinv';exact ⟨m',by simp only [bf];omega,hb'⟩
    . rcases Q3 z2 av l hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,k6 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (insert z d) av v hinv';exact ⟨m',by simp only [bf];omega,hb'⟩
      . have hinv':∀ w ∈ insert z d,k6 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih (insert z d) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [bf];omega,
         Or.inr (Or.inr ⟨a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def w3:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*w3 l
theorem K8 (l:List Bool) (i:ℕ):(w3 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [w3]
 | cons b l ih =>
  cases i with
  | zero=>simp only [w3,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only [w3];cases b
   . simp
   . simp;omega
def r7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=w3 (pairs.map fun pq=>w.testBit pq.1)
def r5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=w3 (pairs.map fun pq=>w.testBit pq.2)
lemma R5 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma p3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (r7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [r7,K8,R5]
lemma q2 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (r5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [r5,K8,R5]
lemma Py (pairs:List (ℕ×ℕ)) (a b:ℕ):r7 pairs (a&&&b)=r7 pairs a&&&r7 pairs b:=by
 apply ar;intro r;rw [ap,p3,p3,p3]
 split_ifs <;> simp
lemma Wq (pairs:List (ℕ×ℕ)) (a b:ℕ):r7 pairs (a|||b)=r7 pairs a|||r7 pairs b:=by
 apply ar;intro r;rw [aq,p3,p3,p3]
 split_ifs <;> simp
lemma Pm (pairs:List (ℕ×ℕ)) (a b:ℕ):r5 pairs (a&&&b)=r5 pairs a&&&r5 pairs b:=by
 apply ar;intro r;rw [ap,q2,q2,q2]
 split_ifs <;> simp
lemma Wj (pairs:List (ℕ×ℕ)) (a b:ℕ):r5 pairs (a|||b)=r5 pairs a|||r5 pairs b:=by
 apply ar;intro r;rw [aq,q2,q2,q2]
 split_ifs <;> simp
lemma Pz {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  r7 pairs (M^^^a)=(2^pairs.length - 1)^^^r7 pairs a:=by
 apply ar;intro r;rw [aw,au,p3,p3]
 by_cases hr:r < pairs.length
 . simp [hr,aw,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Pn {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  r5 pairs (M^^^a)=(2^pairs.length - 1)^^^r5 pairs a:=by
 apply ar;intro r;rw [aw,au,q2,q2]
 by_cases hr:r < pairs.length
 . simp [hr,aw,hM _ (List.getElem_mem hr)]
 . simp [hr]
def C5 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def L7 (pq:ℕ×ℕ):Bool :=
 beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def u0 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>L7 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!L7 (p,q)).map fun q=>(p,q))
lemma J4 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ u0 M target cells<->pq ∈ C5 M target cells:=by
 simp only [u0,C5,List.mem_append,List.mem_flatMap,ax,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:L7 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma S0 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ u0 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq d;rw [J4] at d;simp only [C5,List.mem_flatMap,ax,List.mem_filter,af,Bool.not_eq_true'] at d;rcases d with ⟨p,⟨_,i,f⟩,q,⟨_,h,e⟩,rfl⟩;exact ⟨i,f,h,e⟩
end Encoding
structure E where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a0:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 nc:ℕ
 deriving DecidableEq
structure V where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
inductive e8 where
 | nil:e8
 | cons:E->ℕ->e8->e8
inductive d6 where
 | nil:d6
 | cons:E->ℕ->ℕ->d6->d6
section FastEval
def b4 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def Jq {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem b3 (n:ℕ) (f:ℕ->Bool):b4 n f=f n:=by cases n <;> rfl
theorem A9 {α:Type} (n:ℕ) (f:ℕ->α):Jq n f=f n:=by cases n <;> rfl
def c0 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem c6 (x y:Bool):c0 x y=(x||y):=by cases x <;> rfl
lemma f7 {c t:Bool} (h:Bool.rec (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma h9 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def j6 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
    true (beq b ls))
   true (beq a ls))
  true (beq ls 0)
def u3 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
   true (beq a ls))
  true (beq ls 0)
theorem Qe (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):j6 ls a b s=true:=by
 unfold j6;simp only [c5];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [beq_eq]
 . subst h;simp [beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Ob (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):u3 ls a s=true:=by
 unfold u3;simp only [c5];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem j5 (ls a b s:ℕ):j6 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold j6;simp only [c5]
 by_cases h0:beq ls 0=true
 . simp [h0,beq_eq.mp h0]
 . simp only [h0,ac,↓reduceIte];have h0':ls≠0:=fun he=>h0 (beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp [ha,beq_eq.mp ha]
   . simp only [ha,ac,↓reduceIte];have ha':a≠ls:=fun he=>ha (beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp [hb,beq_eq.mp hb]
     . simp only [hb,ac,↓reduceIte];have hb':b≠ls:=fun he=>hb (beq_eq.mpr he)
       cases d:ble s ls
       . have e:ls < s:=by
          by_contra hge
          have:ble s ls=true:=ble_eq.mpr (by omega);rw [this] at d;cases d
         simp [h0',ha',hb',e]
       . have hle:s <= ls:=ble_eq.mp d;simp [h0',ha',hb',show ¬ ls < s by omega]
def d7 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def d0 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (d7 d w) ih) ws
theorem x4 (d:Bool):d0 d []=0:=rfl
theorem n4 (d:Bool) (w:E) (ws:List E):d0 d (w::ws)=(d7 d w)|||d0 d ws:=rfl
theorem y0 (d:Bool) (l1 l2:List E):d0 d (l1++l2)=d0 d l1|||d0 d l2:=by
 induction l1 with
 | nil=>simp [x4]
 | cons x xs ih=>simp [n4,ih,Nat.or_assoc]
theorem F5 (d:Bool) (l:List E):d0 d l.reverse=d0 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [be,y0,ih,n4,n4,x4,Nat.or_zero,Nat.or_comm]
theorem q0 (d:Bool) (ws:List E) (r:ℕ) :
  (d0 d ws).testBit r=ws.any (fun w=>(d7 d w).testBit r):=by
 induction ws with
 | nil=>simp [x4]
 | cons w ws ih=>simp [n4,ih]
def Y (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b6 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
theorem p5 (ws:List E):Y ws=d0 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (Y ws)=lor w.s0 (d0 false ws);rw [ih]
theorem k5 (ws:List E):b6 ws=d0 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b6 ws)=lor w.s1 (d0 true ws);rw [ih]
def j2:List E->e8
 | []=>.nil
 | w::tl=>.cons w (Y tl) (j2 tl)
def d5:List E->d6
 | []=>.nil
 | w::tl=>.cons w (b6 tl) (Y tl) (d5 tl)
def G2 (l:e8):List E :=
 e8.rec (motive:=fun _=>List E) [] (fun w _ _ ih=>w::ih) l
def e4 (l:d6):List E :=
 d6.rec (motive:=fun _=>List E) [] (fun w _ _ _ ih=>w::ih) l
theorem F4 (ws:List E):G2 (j2 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::G2 (j2 tl)=w::tl;rw [ih]
theorem i4 (ws:List E):e4 (d5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::e4 (d5 tl)=w::tl;rw [ih]
def G7 (ws:List E) (k:ℕ->d6->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->ℕ->d6->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun d e tl =>
    b4 (lor w.s0 d) fun nsuf0 =>
    b4 (lor w.s1 e) fun nsuf1 =>
     k nsuf0 nsuf1 (.cons w e d tl))
  ws (fun d _ l2=>k d l2)
theorem U0 (ws:List E) (k:ℕ->d6->Bool) :
  G7 ws k=k (Y ws) (d5 ws):=by
 have go:∀ (l:List E) (k2:ℕ->ℕ->d6->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d6->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      b4 (lor w.s0 d) fun nsuf0 =>
      b4 (lor w.s1 e) fun nsuf1 =>
       k nsuf0 nsuf1 (.cons w e d tl))
    l k2=k2 (Y l) (b6 l) (d5 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [b3];rfl
 exact go ws (fun d _ l2=>k d l2)
def M7 (ws:List E) (k:ℕ->e8->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->e8->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>b4 (lor w.s0 d) fun ns=>k ns (.cons w d tl))
  ws k
theorem T8 (ws:List E):∀ k,M7 ws k=k (Y ws) (j2 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change M7 tl _=_;rw [ih];simp only [b3];rfl
def g6:List E->ℕ
 | []=>0
 | w::tl=>w.s1|||g6 tl
def h8:List E->ℕ
 | []=>0
 | w::tl=>(w.s1&&&g6 tl)|||h8 tl
lemma F7 (l1 l2:List E):g6 (l1++l2)=g6 l1|||g6 l2:=by
 induction l1 with
 | nil=>simp [g6]
 | cons w tl ih=>simp [g6,ih,Nat.or_assoc]
lemma K6 (l1 l2:List E):h8 (l1++l2)=(g6 l1&&&g6 l2)|||h8 l1|||h8 l2:=by
 induction l1 with
 | nil=>simp [g6,h8]
 | cons w tl ih =>
  simp only [List.cons_append,h8,g6,F7,ih];apply ar;intro r;simp only [aq,ap]
  cases w.s1.testBit r <;> cases (g6 tl).testBit r <;> cases (g6 l2).testBit r <;> cases (h8 tl).testBit r <;> cases (h8 l2).testBit r <;> rfl
lemma K0 (l:List E):g6 l.reverse=g6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [be,F7,ih];simp [g6,Nat.or_comm]
lemma S4 (l:List E):h8 l.reverse=h8 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [be,K6,K0,ih];simp only [g6,h8,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma S6 (ws:List E) (r:ℕ) :
  (g6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [g6]
 | cons w tl ih=>simp [g6,ih]
lemma F2 (ws:List E) (r:ℕ) :
  (h8 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only [h8,aq,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases List.mem_cons.mp e with rfl | hw1' <;> rcases List.mem_cons.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(g6 tl).testBit r=true:=by
     rw [S6,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(g6 tl).testBit r=true:=by
     rw [S6,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v6 (ws:List E) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma y1 (ws:List E):∀ s d k,
  v6 ws s d k=k (s|||g6 ws) (d|||(s&&&g6 ws)|||h8 ws):=by
 induction ws with
 | nil=>intro s d k;simp [v6,g6,h8]
 | cons w tl ih =>
  intro s d k;change v6 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [g6,j0,Nat.or_assoc]
  . simp only [g6,h8,j0,j9];apply ar;intro r;simp only [aq,ap]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (g6 tl).testBit r <;> cases (h8 tl).testBit r <;> rfl
def L5 (ws:d6) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 d6.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma S3 (ws:d6):∀ s d k,L5 ws s d k=v6 (e4 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def A8 (once:ℕ) (w:E):Bool :=
 beq (land once w.s0) 0||beq (land once w.a0) 0
def v8 (once:ℕ) (w:E):ℕ :=
 if beq (land once w.s0) 0 then
  (if beq (land once w.a0) 0 then w.s1 else w.a0)
 else w.s0
def m9 (once:ℕ):List E->ℕ
 | []=>0
 | w::tl=>v8 once w|||m9 once tl
lemma J5 (once:ℕ) (l1 l2:List E) :
  m9 once (l1++l2)=m9 once l1|||m9 once l2:=by
 induction l1 with
 | nil=>simp [m9]
 | cons w tl ih=>simp [m9,ih,Nat.or_assoc]
lemma Q8 (once:ℕ) (l:List E):m9 once l.reverse=m9 once l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [be,J5,ih];simp [m9,Nat.or_comm]
lemma Lq (once:ℕ) (ws:List E) (r:ℕ) :
  (m9 once ws).testBit r=ws.any (fun w=>(v8 once w).testBit r):=by
 induction ws with
 | nil=>simp [m9]
 | cons w tl ih=>simp [m9,ih]
def p6 (once:ℕ) (ws:List E) (cov:ℕ) (k:ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma K4 (once:ℕ) (ws:List E):∀ cov k,
  p6 once ws cov k=(ws.all (A8 once)&&k (cov|||m9 once ws)):=by
 induction ws with
 | nil=>intro cov k;simp [p6,m9]
 | cons w tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (p6 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (p6 once tl (lor cov w.a0) k) (p6 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [c5,ih,List.all_cons,A8,v8,m9,j0,Nat.or_assoc]
  cases beq (land once w.s0) 0 <;> cases beq (land once w.a0) 0 <;> simp
def x3 (once:ℕ) (ws:d6) (cov:ℕ) (k:ℕ->Bool):Bool :=
 d6.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma S2 (once:ℕ) (ws:d6):∀ cov k,x3 once ws cov k=p6 once (e4 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (x3 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (x3 once tl (lor cov w.a0) k) (x3 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [ih];rfl
def p7 (m60:ℕ) (ws:List E):Bool :=
 v6 ws 0 0 fun _ d =>
  b4 (xor m60 d) fun once =>
   p6 once ws 0 fun cov=>beq cov m60
lemma K5 (m60:ℕ) (ws:List E) :
  p7 m60 ws=(ws.all (A8 (m60^^^h8 ws))&&beq (m9 (m60^^^h8 ws) ws) m60):=by
 unfold p7;rw [y1,b3,K4];simp [q9]
def w5 (m60 l i j:ℕ) (d:E) (f h:List E) (e:d6):Bool :=
 v6 f (lor i d.s1) (land i d.s1) fun s1 d1 =>
 v6 h s1 d1 fun l5 d2 =>
 L5 e l5 d2 fun _ d3 =>
 b4 (xor m60 d3) fun once =>
  let go (cov0:ℕ):Bool :=
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (p6 once f (lor cov0 d.s0) fun c1 =>
      p6 once h c1 fun c2 =>
      x3 once e c2 fun c3=>beq c3 m60)
     (beq (land once d.a0) 0))
    (Bool.rec (motive:=fun _=>Bool)
     (p6 once f (lor cov0 d.a0) fun c1 =>
      p6 once h c1 fun c2 =>
      x3 once e c2 fun c3=>beq c3 m60)
     (p6 once f (lor cov0 d.s1) fun c1 =>
      p6 once h c1 fun c2 =>
      x3 once e c2 fun c3=>beq c3 m60)
     (beq (land once d.a0) 0))
    (beq (land once d.s0) 0)
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (go l) (beq (land once j) 0))
   (Bool.rec (motive:=fun _=>Bool) (go j) (go i) (beq (land once j) 0))
   (beq (land once l) 0)
def z8 (m60 h f e:ℕ) (i j:List E) (d:d6):Bool :=
 v6 i f 0 fun s1 d1 =>
 v6 j s1 d1 fun l5 d2 =>
 L5 d l5 d2 fun _ d3 =>
  b4 (xor m60 d3) fun once =>
   let go (cov0:ℕ):Bool :=
    p6 once i cov0 fun c1 =>
    p6 once j c1 fun c2 =>
    x3 once d c2 fun c3=>beq c3 m60
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (go h) (beq (land once e) 0))
    (Bool.rec (motive:=fun _=>Bool) (go e) (go f) (beq (land once e) 0))
    (beq (land once h) 0)
def u9 (m60 d e f ks0 ka0:ℕ):Bool :=
 b4 (lor d e) fun o0 =>
  c0 (beq (lor o0 ks0) m60)
  (c0 (beq (lor o0 ka0) m60)
   (b4 (lor d f) fun o1 =>
    c0 (beq (lor o1 ks0) m60)
      (beq (lor o1 ka0) m60)))
def g7 (e f d:List E):List E:=e.reverse++(f.reverse++d)
lemma v4 (m60:ℕ) (nw d:E) (f h:List E) (e:d6) :
  w5 m60 nw.s0 nw.s1 nw.a0 d f h e =
   p7 m60 (nw::d::g7 f h (e4 e)):=by
 unfold w5;rw [y1,y1,S3,y1,b3,K5]
 have i :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&g6 f)|||h8 f) |||
    ((lor nw.s1 d.s1|||g6 f)&&&g6 h)|||h8 h) |||
    (((lor nw.s1 d.s1|||g6 f)|||g6 h)&&&g6 (e4 e))|||h8 (e4 e))) =
   h8 (nw::d::g7 f h (e4 e)):=by
  simp only [g7,h8,g6,K6,F7,S4,K0,j9,j0];apply ar;intro r;simp only [aq,ap]
  cases nw.s1.testBit r <;> cases d.s1.testBit r <;> cases (g6 f).testBit r <;>
  cases (h8 f).testBit r <;> cases (g6 h).testBit r <;> cases (h8 h).testBit r <;>
  cases (g6 (e4 e)).testBit r <;> cases (h8 (e4 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^h8 (nw::d::g7 f h (e4 e)) from congrArg (m60^^^·) i]
 set once:=m60^^^h8 (nw::d::g7 f h (e4 e))
 simp only [c5,S2,K4,g7,List.all_cons,List.all_append,List.all_reverse,
  A8,v8,m9,J5,Q8,j0,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once d.s0) 0 <;> cases beq (land once d.a0) 0 <;>
 simp [Nat.or_assoc]
lemma B7 (m60:ℕ) (nw:E) (e f:List E) (d:d6) :
  z8 m60 nw.s0 nw.s1 nw.a0 e f d =
   p7 m60 (nw::g7 e f (e4 d)):=by
 unfold z8;rw [y1,y1,S3,y1,b3,K5]
 have h :
   ((((0|||(nw.s1&&&g6 e)|||h8 e) |||
    ((nw.s1|||g6 e)&&&g6 f)|||h8 f) |||
    (((nw.s1|||g6 e)|||g6 f)&&&g6 (e4 d))|||h8 (e4 d))) =
   h8 (nw::g7 e f (e4 d)):=by
  simp only [g7,h8,g6,K6,F7,S4,K0,j9,j0];apply ar;intro r;simp only [aq,ap,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (g6 e).testBit r <;> cases (h8 e).testBit r <;>
  cases (g6 f).testBit r <;> cases (h8 f).testBit r <;>
  cases (g6 (e4 d)).testBit r <;> cases (h8 (e4 d)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^h8 (nw::g7 e f (e4 d)) from congrArg (m60^^^·) h]
 set once:=m60^^^h8 (nw::g7 e f (e4 d))
 simp only [c5,S2,K4,g7,List.all_cons,List.all_append,List.all_reverse,
  A8,v8,m9,J5,Q8,j0,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
def y7 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (beq z x.tt))
  ws
theorem Wr (z:ℕ) (ws:List E):y7 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (y7 z xs) true (beq z x.tt)=_;rw [c5,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def o3 (d z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (y7 z ws))
   false (beq z d))
  false (beq z 0)
def l7 (z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (y7 z ws))
  false (beq z 0)
def l8 (d z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (y7 z ws))
  false (beq z d)
theorem R6 {d z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map E.tt) :
  o3 d z ws=true:=by
 unfold o3;simp only [c5,Wr]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=false:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map E.tt).contains z=false:=by
  cases h:(ws.map E.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,ac,↓reduceIte]
theorem Kg {d z:ℕ} {ws:List E} (h:o3 d z ws=true) :
  l7 z ws=true:=by
 unfold o3 at h;unfold l7;simp only [c5] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z d <;> cases hm:y7 z ws <;> simp_all
theorem Kn {d z:ℕ} {ws:List E} (h:o3 d z ws=true) :
  l8 d z ws=true:=by
 unfold o3 at h;unfold l8;simp only [c5] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z d <;> cases hm:y7 z ws <;> simp_all
def e0 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem k3 (xs:List E):∀ acc k,e0 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change e0 xs (x::acc) k=_;rw [ih];simp
def n0 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem T2 (target:ℕ) (ws:List E):n0 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [n0];rfl
  | cons _ _=>simp [n0]
def u2 (target d:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c0 (beq a.tt target) (beq a.tt d))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c0 (beq (land a.tt b.tt) target) (beq (lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def y6 (e target d:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c0 (beq a.tt target) (beq a.tt d))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b4 (land a.tt b.tt) fun ab =>
     b4 (lor a.tt b.tt) fun aob =>
      c0 (beq a.tt target)
      (c0 (beq b.tt target)
      (c0 (beq ab target)
      (c0 (beq aob target)
      (c0 (beq ab d)
      (c0 (beq aob d)
       (b4 (xor e a.tt) fun na =>
       b4 (xor e b.tt) fun nb =>
        c0 (beq (land na b.tt) target)
        (c0 (beq (lor na b.tt) target)
        (c0 (beq (land a.tt nb) target)
           (beq (lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (b4 (land a.tt b.tt) fun ab =>
      b4 (lor a.tt b.tt) fun aob =>
       c0 (beq a.tt target)
       (c0 (beq b.tt target)
       (c0 (beq c.tt target)
       (c0 (beq (land ab c.tt) target)
       (c0 (beq (lor aob c.tt) target)
       (c0 (beq (lor ab c.tt) target)
       (c0 (beq (land aob c.tt) target)
       (c0 (beq (lor (land a.tt c.tt) b.tt) target)
       (c0 (beq (land (lor a.tt c.tt) b.tt) target)
       (c0 (beq (lor (land b.tt c.tt) a.tt) target)
         (beq (land (lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def j8 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem y5 (ws:List E):j8 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change j8 _+1=_+1;rw [ih]
def i1 (d tt h i f e j:ℕ) (a b:E) (k:E->Bool):Bool :=
 b4 (lor a.a b.a) fun x =>
 b4 (land a.b b.b) fun y =>
 b4 (lor x y) fun zc =>
 b4 (xor d zc) fun znc =>
  k ⟨tt,h,i,f,e,j,x,y,zc,znc⟩
def i2 (d tt h i f e j:ℕ) (a b:E) (k:E->Bool):Bool :=
 b4 (land a.a b.a) fun x =>
 b4 (lor a.b b.b) fun y =>
 b4 (lor x y) fun zc =>
 b4 (xor d zc) fun znc =>
  k ⟨tt,h,i,f,e,j,x,y,zc,znc⟩
def C2 (m60 e d pz:ℕ) (p:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (t l:ℕ) (s u:List E) (o:e8) (tt:ℕ):Bool :=
 b4 (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun n =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (b4 (land a.lo b.lo) fun i =>
     b4 (land a.hi b.hi) fun j =>
     b4 (xor i j) fun f =>
     b4 (land i f) fun h =>
      Bool.rec (motive:=fun _=>Bool) false
       (b4 (xor f h) fun q =>
        i1 d tt i j h f q a b fun nw =>
         e0 u (G2 o) fun m=>e0 s m fun r=>p tt n (nw::r))
       (beq (lor (lor t l) h) m60))
    (l7 tt ws))
   (beq (land n e) e)
def C4 (q m60 e d pz:ℕ) (p:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (u l:ℕ) (t v:List E) (o:e8) (tt:ℕ):Bool :=
 b4 (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun n =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (b4 (lor a.lo b.lo) fun i =>
     b4 (lor a.hi b.hi) fun j =>
     b4 (xor i j) fun f =>
     b4 (land i f) fun h =>
      Bool.rec (motive:=fun _=>Bool) false
       (b4 (xor f h) fun s =>
        i2 d tt i j h f s a b fun nw =>
         e0 v (G2 o) fun m=>e0 t m fun r=>p tt n (nw::r))
       (beq (lor (lor u l) h) m60))
    (l8 q tt ws))
   (beq (land n e) e)
def C6 (ls:ℕ)
  (m n:E->E->ℕ->ℕ->List E->List E->e8->ℕ->Bool)
  (l1:e8):Bool :=
 let inFree (a:E) (e:List E) (o:e8) (d:ℕ):Bool :=
  e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b f h ih j i =>
    c0 (b4 (land a.tt b.tt) fun tt=>m a b i f e j h tt)
    (c0 (b4 (lor a.tt b.tt) fun tt=>n a b i f e j h tt)
     (ih (b::j) (lor i b.s0))))
   o [] d
 let inLt (a:E) (e:List E) (o:e8) (d:ℕ):Bool :=
  e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b f h ih j i =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (b4 (lor a.tt b.tt) fun tt =>
       Bool.rec (motive:=fun _=>Bool) (n a b i f e j h tt) false (ble tt ls))
      (c0 (b4 (land a.tt b.tt) fun tt=>m a b i f e j h tt)
         (b4 (lor a.tt b.tt) fun tt=>n a b i f e j h tt))
      (beq b.tt ls))
     (ih (b::j) (lor i b.s0)))
   o [] d
 let inGt (a:E) (e:List E) (o:e8) (d:ℕ):Bool :=
  e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b f h ih j i =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (b4 (land a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) (m a b i f e j h tt) false (ble tt ls))
       false (ble b.tt ls))
      (b4 (land a.tt b.tt) fun tt=>m a b i f e j h tt)
      (beq b.tt ls))
    (c0 (b4 (lor a.tt b.tt) fun tt=>n a b i f e j h tt)
     (ih (b::j) (lor i b.s0))))
   o [] d
 let inLtNE (a:E) (e:List E) (o:e8) (d:ℕ):Bool :=
  e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b f h ih j i =>
    c0
     (b4 (lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (n a b i f e j h tt) false (ble tt ls))
     (ih (b::j) (lor i b.s0)))
   o [] d
 let inGtNE (a:E) (e:List E) (o:e8) (d:ℕ):Bool :=
  e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun b f h ih j i =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (b4 (land a.tt b.tt) fun tt =>
       Bool.rec (motive:=fun _=>Bool) (m a b i f e j h tt) false (ble tt ls))
      false (ble b.tt ls))
    (c0 (b4 (lor a.tt b.tt) fun tt=>n a b i f e j h tt)
     (ih (b::j) (lor i b.s0))))
   o [] d
 Bool.rec (motive:=fun _=>Bool)
  (e8.rec (motive:=fun _=>Bool) false
   (fun a _ l _ =>
    Bool.rec (motive:=fun _=>Bool)
     (e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
      (fun a _ l ih e d =>
       c0
        (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a e l d) (inLt a e l d) (ble a.tt ls))
         (inFree a e l d)
         (beq a.tt ls))
        (ih (a::e) (lor d a.s0)))
      l1 [] 0)
     (c0 (inFree a [] l 0)
      (e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
       (fun a2 _ p ih e d =>
        c0
         (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 e p d) (inLtNE a2 e p d) (ble a2.tt ls))
         (ih (a2::e) (lor d a2.s0)))
       l [a] a.s0))
     (beq a.tt ls))
   l1)
  (e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
   (fun a _ l ih e d =>
    c0 (inFree a e l d) (ih (a::e) (lor d a.s0)))
   l1 [] 0)
  (beq ls 0)
def K3 (h m60 e d ls pz:ℕ) (f:ℕ->ℕ->List E->Bool) (ws:List E)
  (l0:e8):Bool :=
 C6 ls
  (C2 m60 e d pz f ws)
  (C4 h m60 e d pz f ws) l0
def y3 (ls:ℕ)
  (p q:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d6->ℕ->Bool)
  (l2:d6):Bool :=
 let inFree (a:E) (f:List E) (r:d6) (d e:ℕ):Bool :=
  d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b h i j ih n l m =>
    c0 (b4 (land a.tt b.tt) fun tt=>p a b l h m i f n j tt)
    (c0 (b4 (lor a.tt b.tt) fun tt=>q a b l h m i f n j tt)
     (ih (b::n) (lor l b.s1) (lor m b.s0))))
   r [] d e
 let inLt (a:E) (f:List E) (r:d6) (d e:ℕ):Bool :=
  d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b h i j ih n l m =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (b4 (lor a.tt b.tt) fun tt =>
       Bool.rec (motive:=fun _=>Bool) (q a b l h m i f n j tt) false (ble tt ls))
      (c0 (b4 (land a.tt b.tt) fun tt=>p a b l h m i f n j tt)
         (b4 (lor a.tt b.tt) fun tt=>q a b l h m i f n j tt))
      (beq b.tt ls))
     (ih (b::n) (lor l b.s1) (lor m b.s0)))
   r [] d e
 let inGt (a:E) (f:List E) (r:d6) (d e:ℕ):Bool :=
  d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b h i j ih n l m =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (b4 (land a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) (p a b l h m i f n j tt) false (ble tt ls))
       false (ble b.tt ls))
      (b4 (land a.tt b.tt) fun tt=>p a b l h m i f n j tt)
      (beq b.tt ls))
    (c0 (b4 (lor a.tt b.tt) fun tt=>q a b l h m i f n j tt)
     (ih (b::n) (lor l b.s1) (lor m b.s0))))
   r [] d e
 let inLtNE (a:E) (f:List E) (r:d6) (d e:ℕ):Bool :=
  d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b h i j ih n l m =>
    c0
     (b4 (lor a.tt b.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) (q a b l h m i f n j tt) false (ble tt ls))
     (ih (b::n) (lor l b.s1) (lor m b.s0)))
   r [] d e
 let inGtNE (a:E) (f:List E) (r:d6) (d e:ℕ):Bool :=
  d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b h i j ih n l m =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (b4 (land a.tt b.tt) fun tt =>
       Bool.rec (motive:=fun _=>Bool) (p a b l h m i f n j tt) false (ble tt ls))
      false (ble b.tt ls))
    (c0 (b4 (lor a.tt b.tt) fun tt=>q a b l h m i f n j tt)
     (ih (b::n) (lor l b.s1) (lor m b.s0))))
   r [] d e
 Bool.rec (motive:=fun _=>Bool)
  (d6.rec (motive:=fun _=>Bool) false
   (fun a _ _ o _ =>
    Bool.rec (motive:=fun _=>Bool)
     (d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ o ih f d e =>
       c0
        (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a f o d e) (inLt a f o d e) (ble a.tt ls))
         (inFree a f o d e)
         (beq a.tt ls))
        (ih (a::f) (lor d a.s1) (lor e a.s0)))
      l2 [] 0 0)
     (c0 (inFree a [] o 0 0)
      (d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ s ih f d e =>
        c0
         (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 f s d e) (inLtNE a2 f s d e) (ble a2.tt ls))
         (ih (a2::f) (lor d a2.s1) (lor e a2.s0)))
       o [a] a.s1 a.s0))
     (beq a.tt ls))
   l2)
  (d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ o ih f d e =>
    c0 (inFree a f o d e) (ih (a::f) (lor d a.s1) (lor e a.s0)))
   l2 [] 0 0)
  (beq ls 0)
def D5 (z m60 f d y ls pz:ℕ) (q:ℕ->ℕ->List E->Bool) (ws:List E) (l2:d6):Bool :=
 let bOneG (s:Bool) (a b:E) (z0 v:ℕ) (n o:List E) (e:d6) (tt t j p:ℕ):Bool :=
  b4 (xor j p) fun h =>
  b4 (lor z0 v) fun u =>
  b4 (lor u h) fun x =>
   c0
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (b4 (land j h) fun i =>
       b4 (xor h i) fun l =>
        Bool.rec (motive:=fun _=>Bool)
         (i1 d tt j p i h l a b fun nw =>
          e0 o (e4 e) fun m=>e0 n m fun r=>q tt t (nw::r))
         (i2 d tt j p i h l a b fun nw =>
          e0 o (e4 e) fun m=>e0 n m fun r=>q tt t (nw::r))
         s)
      (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 z tt ws) s))
     (beq x m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (b4 (Nat.sub t a.c) fun z2 =>
      Bool.rec (motive:=fun _=>Bool) false
       (b4 (land j h) fun i =>
        b4 (xor h i) fun l =>
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (i1 d tt j p i h l a b fun nw =>
              e0 o (e4 e) fun m=>e0 n m fun r=>q tt z2 (nw::a::r))
             (i2 d tt j p i h l a b fun nw =>
              e0 o (e4 e) fun m=>e0 n m fun r=>q tt z2 (nw::a::r))
             s)
            (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 z tt ws) s))
           (w5 m60 i h l a n o e))
          (u9 m60 u i l a.s0 a.a0))
       (beq (land z2 f) f))
     (beq (lor x a.s1) m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (b4 (Nat.sub t b.c) fun z1 =>
      Bool.rec (motive:=fun _=>Bool) false
       (b4 (land j h) fun i =>
        b4 (xor h i) fun l =>
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (i1 d tt j p i h l a b fun nw =>
              e0 o (e4 e) fun m=>e0 n m fun r=>q tt z1 (nw::b::r))
             (i2 d tt j p i h l a b fun nw =>
              e0 o (e4 e) fun m=>e0 n m fun r=>q tt z1 (nw::b::r))
             s)
            (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 z tt ws) s))
           (w5 m60 i h l b n o e))
          (u9 m60 u i l b.s0 b.a0))
       (beq (land z1 f) f))
     (beq (lor x b.s1) m60))
    (Bool.rec (motive:=fun _=>Bool) false
     (b4 (land j h) fun i =>
      Bool.rec (motive:=fun _=>Bool) false
       (b4 (Nat.sub (Nat.sub t a.c) b.c) fun pzab =>
        Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (b4 (xor h i) fun l =>
           Bool.rec (motive:=fun _=>Bool)
            (i1 d tt j p i h l a b fun nw =>
             e0 o (e4 e) fun m=>e0 n m fun r=>q tt pzab (nw::a::b::r))
            (i2 d tt j p i h l a b fun nw =>
             e0 o (e4 e) fun m=>e0 n m fun r=>q tt pzab (nw::a::b::r))
            s)
          (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 z tt ws) s))
         (beq (land pzab f) f))
       (beq (lor y i) m60))
     (beq (lor y h) m60))))
 let za (a b:E) (z0 v _ _:ℕ) (n o:List E) (e:d6) (tt:ℕ):Bool :=
  b4 (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun t =>
   Bool.rec (motive:=fun _=>Bool) false
    (b4 (land a.lo b.lo) fun j =>
     b4 (land a.hi b.hi) fun p =>
      bOneG false a b z0 v n o e tt t j p)
    (beq (land t f) f)
 let zb (a b:E) (z0 v _ _:ℕ) (n o:List E) (e:d6) (tt:ℕ):Bool :=
  b4 (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun t =>
   Bool.rec (motive:=fun _=>Bool) false
    (b4 (lor a.lo b.lo) fun j =>
     b4 (lor a.hi b.hi) fun p =>
      bOneG true a b z0 v n o e tt t j p)
    (beq (land t f) f)
 y3 ls za zb l2
def D4 (z0 m60 f d ls pz:ℕ) (s:ℕ->ℕ->List E->Bool) (ws:List E) (l2:d6):Bool :=
 let bOneG (t:Bool) (a b:E) (y v z x:ℕ) (n o:List E) (e:d6) (tt q j l:ℕ):Bool :=
  b4 (xor j l) fun h =>
  b4 (land j h) fun i =>
  b4 (lor (lor z x) i) fun base0 =>
   c0
    (b4 (lor y v) fun u =>
     Bool.rec (motive:=fun _=>Bool) false
      (b4 (xor h i) fun p =>
       Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool)
           (i1 d tt j l i h p a b fun nw =>
            e0 o (e4 e) fun m=>e0 n m fun r=>s tt q (nw::r))
           (i2 d tt j l i h p a b fun nw =>
            e0 o (e4 e) fun m=>e0 n m fun r=>s tt q (nw::r))
           t)
          (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 z0 tt ws) t))
         (z8 m60 i h p n o e))
        (c0 (beq (lor u i) m60) (beq (lor u p) m60)))
      (beq (lor u h) m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (b4 (Nat.sub q a.c) fun z2 =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (b4 (xor h i) fun p =>
         Bool.rec (motive:=fun _=>Bool)
          (i1 d tt j l i h p a b fun nw =>
           e0 o (e4 e) fun m=>e0 n m fun r=>s tt z2 (nw::a::r))
          (i2 d tt j l i h p a b fun nw =>
           e0 o (e4 e) fun m=>e0 n m fun r=>s tt z2 (nw::a::r))
          t)
        (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 z0 tt ws) t))
       (beq (land z2 f) f))
     (beq (lor base0 a.s0) m60))
    (Bool.rec (motive:=fun _=>Bool) false
     (b4 (Nat.sub q b.c) fun z1 =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (b4 (xor h i) fun p =>
         Bool.rec (motive:=fun _=>Bool)
          (i1 d tt j l i h p a b fun nw =>
           e0 o (e4 e) fun m=>e0 n m fun r=>s tt z1 (nw::b::r))
          (i2 d tt j l i h p a b fun nw =>
           e0 o (e4 e) fun m=>e0 n m fun r=>s tt z1 (nw::b::r))
          t)
        (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 z0 tt ws) t))
       (beq (land z1 f) f))
     (beq (lor base0 b.s0) m60)))
 let za (a b:E) (y v z x:ℕ) (n o:List E) (e:d6) (tt:ℕ):Bool :=
  b4 (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun q =>
   Bool.rec (motive:=fun _=>Bool) false
    (b4 (land a.lo b.lo) fun j=>b4 (land a.hi b.hi) fun l =>
     bOneG false a b y v z x n o e tt q j l)
    (beq (land q f) f)
 let zb (a b:E) (y v z x:ℕ) (n o:List E) (e:d6) (tt:ℕ):Bool :=
  b4 (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun q =>
   Bool.rec (motive:=fun _=>Bool) false
    (b4 (lor a.lo b.lo) fun j=>b4 (lor a.hi b.hi) fun l =>
     bOneG true a b y v z x n o e tt q j l)
    (beq (land q f) f)
 y3 ls za zb l2
def D6 (z2 m60 d h ls pz:ℕ) (chkS4:Bool) (l:ℕ->ℕ->List E->Bool) (ws:List E) (l2:d6):Bool :=
 let bOneG (u:Bool) (a b:E) (t j:ℕ) (p q:List E) (f:d6) (tt e i n:ℕ):Bool :=
  b4 (xor i n) fun s =>
  b4 (lor (lor t j) s) fun o =>
   let mkC (k:E->List E->Bool):Bool :=
    Bool.rec (motive:=fun _=>Bool) false
     (b4 (land i s) fun v =>
      b4 (xor s v) fun y =>
       Bool.rec (motive:=fun _=>Bool)
        (i1 h tt i n v s y a b fun nw =>
         e0 q (e4 f) fun m=>e0 p m fun r=>k nw r)
        (i2 h tt i n v s y a b fun nw =>
         e0 q (e4 f) fun m=>e0 p m fun r=>k nw r)
        u)
     (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 z2 tt ws) u)
   c0 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>l tt e (nw::r)) (beq o m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (b4 (Nat.sub e a.c) fun z0 =>
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>l tt z0 (nw::a::r)) (beq (land z0 d) d))
     (beq (lor o a.s1) m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (b4 (Nat.sub e b.c) fun z =>
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>l tt z (nw::b::r)) (beq (land z d) d))
     (beq (lor o b.s1) m60))
    (b4 (Nat.sub (Nat.sub e a.c) b.c) fun pzab =>
     Bool.rec (motive:=fun _=>Bool) false
      (mkC fun nw r =>
       Bool.rec (motive:=fun _=>Bool)
        (l tt pzab (nw::a::b::r))
        (Bool.rec (motive:=fun _=>Bool) false (l tt pzab (nw::a::b::r)) (p7 m60 (nw::a::b::r)))
        chkS4)
      (beq (land pzab d) d))))
 let x (a b:E) (t j _ _:ℕ) (p q:List E) (f:d6) (tt:ℕ):Bool :=
  b4 (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun e =>
   Bool.rec (motive:=fun _=>Bool) false
    (b4 (land a.lo b.lo) fun i=>b4 (land a.hi b.hi) fun n =>
     bOneG false a b t j p q f tt e i n)
    (beq (land e d) d)
 let z1 (a b:E) (t j _ _:ℕ) (p q:List E) (f:d6) (tt:ℕ):Bool :=
  b4 (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun e =>
   Bool.rec (motive:=fun _=>Bool) false
    (b4 (lor a.lo b.lo) fun i=>b4 (lor a.hi b.hi) fun n =>
     bOneG true a b t j p q f tt e i n)
    (beq (land e d) d)
 y3 ls x z1 l2
def B0 (h m60 e ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (p:d6) (f:List E) (d:ℕ):Bool :=
 d6.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a _ i l ih f d =>
   c0
    (Bool.rec (motive:=fun _=>Bool) false
     (b4 (xor h a.tt) fun tt =>
      Bool.rec (motive:=fun _=>Bool) false
       (b4 (Nat.sub pz a.c) fun j =>
        Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (b4 (xor m60 a.lo) fun n =>
           b4 (xor m60 a.hi) fun o =>
            e0 f (e4 l) fun r =>
             m tt j (⟨tt,n,o,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::r))
          (o3 h tt ws))
         (beq (land j e) e))
       (u3 ls a.tt tt))
     (beq (lor (lor d i) a.a0) m60))
    (ih (a::f) (lor d a.s0)))
  p f d
def B1 (m m60 e i ls pz:ℕ) (l:ℕ->ℕ->List E->Bool) (ws:List E)
  (t:d6) (h:List E) (f:ℕ):Bool :=
 d6.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a o _ j ih h f =>
   c0
    (b4 (xor m a.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) false
      (b4 (Nat.sub pz a.c) fun n =>
       Bool.rec (motive:=fun _=>Bool) false
        (let mkU (k:E->List E->Bool):Bool :=
          Bool.rec (motive:=fun _=>Bool) false
           (b4 (xor m60 a.lo) fun q =>
           b4 (xor m60 a.hi) fun s =>
            e0 h (e4 j) fun r =>
             k ⟨tt,q,s,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩ r)
           (o3 m tt ws)
         c0
          (b4 (lor f o) fun d =>
           Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool) false
             (Bool.rec (motive:=fun _=>Bool) false
              (mkU fun nw r=>l tt n (nw::r))
              (z8 m60 a.a0 a.s1 a.s0 h [] j))
             (c0 (beq (lor d a.a0) m60) (beq (lor d a.s0) m60)))
            (beq (lor d a.s1) m60))
          (Bool.rec (motive:=fun _=>Bool) false
           (b4 (Nat.sub n a.c) fun p =>
            Bool.rec (motive:=fun _=>Bool) false
             (mkU fun nw r=>l tt p (nw::a::r))
             (beq (land p e) e))
           (beq (lor i a.a0) m60)))
        (beq (land n e) e))
      (u3 ls a.tt tt))
    (ih (a::h) (lor f a.s1)))
  t h f
def B2 (j m60 d ls pz:ℕ) (chkS4:Bool) (h:ℕ->ℕ->List E->Bool) (ws:List E)
  (q:d6) (f:List E) (e:ℕ):Bool :=
 d6.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a n _ i ih f e =>
   c0
    (b4 (xor j a.tt) fun tt =>
     Bool.rec (motive:=fun _=>Bool) false
      (b4 (Nat.sub pz a.c) fun m =>
       Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) false
         (b4 (xor m60 a.lo) fun o =>
          b4 (xor m60 a.hi) fun p =>
           e0 f (e4 i) fun r =>
            let nw:E:=⟨tt,o,p,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
            c0
             (Bool.rec (motive:=fun _=>Bool) false
              (h tt m (nw::r))
              (beq (lor (lor e n) a.s1) m60))
             (b4 (Nat.sub m a.c) fun l =>
              Bool.rec (motive:=fun _=>Bool) false
               (Bool.rec (motive:=fun _=>Bool)
                (h tt l (nw::a::r))
                (Bool.rec (motive:=fun _=>Bool) false
                 (h tt l (nw::a::r))
                 (w5 m60 a.a0 a.s1 a.s0 a f [] i))
                chkS4)
               (beq (land l d) d)))
         (o3 j tt ws))
        (beq (land m d) d))
      (u3 ls a.tt tt))
    (ih (a::f) (lor e a.s1)))
  q f e
def B3 (j target m60 f e nk:ℕ)
  (i:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 b4 (j8 ws) fun sz =>
  b4 (Nat.succ nk) fun d =>
   c0 (n0 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (G7 ws fun _ l2 =>
         c0 (D6 j m60 f e ls pz (beq (Nat.succ (Nat.succ sz)) d) i ws l2)
           (B2 j m60 f ls pz (beq (Nat.succ (Nat.succ sz)) d) i ws l2 [] 0))
        (G7 ws fun h l2 =>
         c0 (D5 j m60 f e h ls pz i ws l2)
           (B1 j m60 f h ls pz i ws l2 [] 0))
        (beq (Nat.succ sz) d))
       (G7 ws fun _ l2 =>
        c0 (D4 j m60 f e ls pz i ws l2)
          (B0 j m60 f ls pz i ws l2 [] 0))
       (beq sz d))
      (M7 ws fun h l0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (K3 j m60 f e ls pz i ws l0)
        (beq h m60))
      (beq sz (Nat.succ d)))
     (ble sz (Nat.succ d)))
def a1 (h target e m60 f:ℕ):ℕ->ℕ->ℕ->List E->Bool :=
 Jq (shiftRight f 5) fun d =>
  Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
   (fun _ _ ws=>n0 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
     (fun _ _ ws=>u2 target e ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
       (fun _ _ ws=>y6 h target e ws)
       (fun k2 _=>B3 h target m60 f d (Nat.succ (Nat.succ k2)) ih)
       k1)
     k)
theorem S9 (f target e m60 d k:ℕ) (ls pz:ℕ) (ws:List E) :
  a1 f target e m60 d (k+3) ls pz ws =
   B3 f target m60 d (shiftRight d 5) (k+2)
    (a1 f target e m60 d (k+2)) ls pz ws:=by
 unfold a1;rw [A9]
def u8 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List V :=
 if chkT then (if beq (d0 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if p7 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def j1 (v m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r u:List E) (h:Bool):List V :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !j6 ls a.tt b.tt tt then [] else
 let m:=if h then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land m f) f then [] else
 if !(if h then l8 v tt ws else l7 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let l:=shiftRight f 5
 let znc:=xor l zc
 let p:=if h then lor a.lo b.lo else land a.lo b.lo
 let q:=if h then lor a.hi b.hi else land a.hi b.hi
 let n:=xor p q
 let j:=land p n
 let o:=xor n j
 let nw:E:=⟨tt,p,q,j,n,o,x,y,zc,znc⟩
 let other:=lor pmCut (d0 d u)
 let i:=lor other (if d then n else j)
 (if ble (Nat.sub sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other j) m60||beq (lor other o) m60))
  then u8 m60 false (d&&beq sz e) tt m (nw::r) else []) ++
 (let t:=Nat.sub m a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (Nat.succ sz) e)||u9 m60 other j o a.s0 a.a0)
  then u8 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=Nat.sub m b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (Nat.succ sz) e)||u9 m60 other j o b.s0 b.a0)
  then u8 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt s (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub m a.c) b.c
  if ble (Nat.succ sz) e&&beq (land pzab f) f
  then u8 m60 (d&&beq (Nat.succ sz) e) (d&&beq (Nat.succ (Nat.succ sz)) e) tt pzab (nw::a::b::r) else [])
def g9 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (j:List E) :
  List E->List E->ℕ->List V
 | [],_,_=>[]
 | b::h,l,pmCut =>
  let sb:=d7 d b
  let r:=g7 j l h
  j1 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  j1 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  g9 i m60 f d e sz ls pz ws a sa j h (b::l) (lor pmCut sb)
def f5 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List V
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=d7 d a
  g9 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  f5 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def y4 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E) (a:E) (preCut:ℕ) (r m:List E):List V :=
 let tt:=xor h a.tt
 if !u3 ls a.tt tt then [] else
 let i:=Nat.sub pz a.c
 if !beq (land i f) f then [] else
 if !o3 h tt ws then [] else
 let n:=xor m60 a.lo
 let o:=xor m60 a.hi
 let nw:E:=⟨tt,n,o,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let other:=lor preCut (d0 d m)
 let j:=lor other (if d then a.s1 else a.a0)
 (if ble sz e &&
   ((d&&beq sz e)||beq j m60) &&
   (!(d&&beq (Nat.succ sz) e)||(beq (lor other a.a0) m60||beq (lor other a.s0) m60))
  then u8 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt i (nw::r) else []) ++
 (let l:=Nat.sub i a.c
  if ble (Nat.succ sz) e&&beq (land l f) f
  then u8 m60 (d&&beq (Nat.succ sz) e) (d&&beq (Nat.succ (Nat.succ sz)) e) tt l (nw::a::r) else [])
def r3 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List V
 | [],_,_=>[]
 | a::post,i,preCut =>
  y4 h m60 f d e sz ls pz ws a preCut (i.reverse++post) post ++
  r3 h m60 f d e sz ls pz ws post (a::i) (lor preCut (d7 d a))
def n2 (f m60 e:ℕ) (nk:ℕ) (st0:V):List V :=
 let sz:=j8 st0.ws
 let d:=Nat.succ nk
 if beq sz (Nat.succ d) then
  if beq (d0 false st0.ws) m60 then f5 f m60 e false d sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  f5 f m60 e true d sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  r3 f m60 e true d sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma k7 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma k8 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E) (f:V->Bool) :
  (u8 m60 chkT chkS ls pz c).any f =
   if chkT then (beq (d0 false c) m60&&f ⟨ls,pz,c⟩)
   else if chkS then (p7 m60 c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold u8;cases chkT <;> cases chkS <;> cases beq (d0 false c) m60 <;> cases p7 m60 c <;> simp
lemma F0 (nw a b:E) (e f d:List E) :
  d0 false (nw::a::b::g7 e f d) =
   lor (Y (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only [g7,p5,n4,y0,F5,d7,c5,j0];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (d0 false e).testBit r <;> cases (d0 false f).testBit r <;> cases (d0 false d).testBit r <;> rfl
lemma w4 (nw a:E) (e f d:List E) :
  d0 false (nw::a::g7 e f d) =
   lor (lor (lor (lor (Y e) (Y f)) (Y d)) nw.s0) a.s0:=by
 simp only [g7,p5,n4,y0,F5,d7,c5,j0];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (d0 false e).testBit r <;> cases (d0 false f).testBit r <;> cases (d0 false d).testBit r <;> rfl
theorem Lb (q m60 f d ls pz:ℕ) (i:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (m:ℕ) (l n h:List E)
  (o:j6 ls a.tt b.tt (land a.tt b.tt)=true)
  (e:C2 m60 f (shiftRight f 5) pz i ws a b m (Y h) l n (j2 h) (land a.tt b.tt)=true) :
  (j1 q m60 f false d (Nat.succ d) ls pz ws a b a.s0 b.s0 m (g7 l n h) h false).any
   (fun s=>i s.ls s.pz s.ws)=true:=by
 unfold C2 i1 at e;unfold j1 g7;simp only [b3,k3,F4,p5] at e;obtain ⟨t,e⟩:=f7 e;obtain ⟨u,e⟩:=f7 e;obtain ⟨p,r⟩:=f7 e;have j:ble (Nat.sub (Nat.succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1 <= d;omega)
 simp only [o,t,u,j,p,ag,ac,↓reduceIte,
  aj,ai,ah,ak,al,an,
  ao,k7,k8,ad]
 left;left;left;exact r
theorem Lk (j m60 f d ls pz:ℕ) (i:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (n:ℕ) (m o h:List E)
  (p:j6 ls a.tt b.tt (lor a.tt b.tt)=true)
  (e:C4 j m60 f (shiftRight f 5) pz i ws a b n (Y h) m o (j2 h) (lor a.tt b.tt)=true) :
  (j1 j m60 f false d (Nat.succ d) ls pz ws a b a.s0 b.s0 n (g7 m o h) h true).any
   (fun s=>i s.ls s.pz s.ws)=true:=by
 unfold C4 i2 at e;unfold j1 g7;simp only [b3,k3,F4,p5] at e;obtain ⟨t,e⟩:=f7 e;obtain ⟨u,e⟩:=f7 e;obtain ⟨q,r⟩:=f7 e;have l:ble (Nat.sub (Nat.succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1 <= d;omega)
 simp only [p,t,u,l,q,ag,ac,↓reduceIte,
  aj,ai,ah,ak,al,an,
  ao,k7,k8,ad]
 left;left;left;exact r
theorem Kd (v m60 e d ls pz:ℕ) (j:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (m:ℕ) (t u f:List E)
  (_hloA:land a.lo m60=a.lo) (_hloB:land b.lo m60=b.lo)
  (hk:(j1 v m60 e false d (Nat.succ d) ls pz ws a b a.s0 b.s0 m (g7 t u f) f false).any
   (fun s=>j s.ls s.pz s.ws)=true) :
  j6 ls a.tt b.tt (land a.tt b.tt)=true /\
  C2 m60 e (shiftRight e 5) pz j ws a b m (Y f) t u (j2 f) (land a.tt b.tt)=true:=by
 unfold j1 g7 at hk;simp only [ac,↓reduceIte] at hk;have r:ble (Nat.sub (Nat.succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1 <= d;omega)
 have q:ble (Nat.succ d) d=false:=by
  cases h:ble (Nat.succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have p:ble (Nat.succ (Nat.succ d)) d=false:=by
  cases h:ble (Nat.succ (Nat.succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases l:j6 ls a.tt b.tt (land a.tt b.tt)
 . rw [l] at hk;simp at hk
 . refine ⟨rfl,?_⟩;simp only [l,ag,ac,↓reduceIte] at hk
   cases n:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
   . rw [n] at hk;simp at hk
   . simp only [n,ag,ac,↓reduceIte] at hk
     cases o:l7 (land a.tt b.tt) ws
     . rw [o] at hk;simp at hk
     . simp only [o,r,q,p,ag,ac,↓reduceIte,
        aj,ai,ah,ak,al,an,
        ao,bc,Bool.or_false,k7,k8] at hk
       cases i:beq (lor (lor m (d0 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60
       . rw [i] at hk;simp at hk
       . simp only [i,↓reduceIte] at hk;unfold C2 i1;simp only [b3,c5,k3,F4,p5,n,o,i,↓reduceIte];exact hk
theorem Ke (j m60 e d ls pz:ℕ) (l:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (n:ℕ) (u v f:List E)
  (hk:(j1 j m60 e false d (Nat.succ d) ls pz ws a b a.s0 b.s0 n (g7 u v f) f true).any
   (fun s=>l s.ls s.pz s.ws)=true) :
  j6 ls a.tt b.tt (lor a.tt b.tt)=true /\
  C4 j m60 e (shiftRight e 5) pz l ws a b n (Y f) u v (j2 f) (lor a.tt b.tt)=true:=by
 unfold j1 g7 at hk;simp only [ac,↓reduceIte] at hk;have t:ble (Nat.sub (Nat.succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1 <= d;omega)
 have r:ble (Nat.succ d) d=false:=by
  cases h:ble (Nat.succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have q:ble (Nat.succ (Nat.succ d)) d=false:=by
  cases h:ble (Nat.succ (Nat.succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases m:j6 ls a.tt b.tt (lor a.tt b.tt)
 . rw [m] at hk;simp at hk
 . refine ⟨rfl,?_⟩;simp only [m,ag,ac,↓reduceIte] at hk
   cases o:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
   . rw [o] at hk;simp at hk
   . simp only [o,ag,ac,↓reduceIte] at hk
     cases p:l8 j (lor a.tt b.tt) ws
     . rw [p] at hk;simp at hk
     . simp only [p,t,r,q,ag,ac,↓reduceIte,
        aj,ai,ah,ak,al,an,
        ao,bc,Bool.or_false,k7,k8] at hk
       cases i:beq (lor (lor n (d0 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60
       . rw [i] at hk;simp at hk
       . simp only [i,↓reduceIte] at hk;unfold C4 i2;simp only [b3,c5,k3,F4,p5,o,p,i,↓reduceIte];exact hk
abbrev H5 (doAnd doOr:E->E->ℕ->ℕ->List E->List E->e8->ℕ->Bool) (a:E) (pre:List E) (l:e8) (mid:List E) (pm0:ℕ):Bool :=
 e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b suf0 post ih mid pm0 =>
   c0 (b4 (land a.tt b.tt) fun tt=>doAnd a b pm0 suf0 pre mid post tt)
   (c0 (b4 (lor a.tt b.tt) fun tt=>doOr a b pm0 suf0 pre mid post tt) (ih (b::mid) (lor pm0 b.s0)))) l mid pm0
abbrev O8 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->List E->List E->e8->ℕ->Bool) (a:E) (pre:List E) (l:e8) (mid:List E) (pm0:ℕ):Bool :=
 e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b suf0 post ih mid pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (b4 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doOr a b pm0 suf0 pre mid post tt) false (ble tt ls))
    (c0 (b4 (land a.tt b.tt) fun tt=>doAnd a b pm0 suf0 pre mid post tt) (b4 (lor a.tt b.tt) fun tt=>doOr a b pm0 suf0 pre mid post tt))
    (beq b.tt ls)) (ih (b::mid) (lor pm0 b.s0))) l mid pm0
abbrev O7 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->List E->List E->e8->ℕ->Bool) (a:E) (pre:List E) (l:e8) (mid:List E) (pm0:ℕ):Bool :=
 e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b suf0 post ih mid pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (b4 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doAnd a b pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (b4 (land a.tt b.tt) fun tt=>doAnd a b pm0 suf0 pre mid post tt) (beq b.tt ls))
   (c0 (b4 (lor a.tt b.tt) fun tt=>doOr a b pm0 suf0 pre mid post tt) (ih (b::mid) (lor pm0 b.s0)))) l mid pm0
abbrev M9 (ls:ℕ) (doOr:E->E->ℕ->ℕ->List E->List E->e8->ℕ->Bool) (a:E) (pre:List E) (l:e8) (mid:List E) (pm0:ℕ):Bool :=
 e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b suf0 post ih mid pm0 =>
   c0 (b4 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doOr a b pm0 suf0 pre mid post tt) false (ble tt ls))
   (ih (b::mid) (lor pm0 b.s0))) l mid pm0
abbrev M8 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->List E->List E->e8->ℕ->Bool) (a:E) (pre:List E) (l:e8) (mid:List E) (pm0:ℕ):Bool :=
 e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b suf0 post ih mid pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool) (b4 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doAnd a b pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
   (c0 (b4 (lor a.tt b.tt) fun tt=>doOr a b pm0 suf0 pre mid post tt) (ih (b::mid) (lor pm0 b.s0)))) l mid pm0
abbrev Fz (doAnd doOr:E->E->ℕ->ℕ->List E->List E->e8->ℕ->Bool) (l:e8) (pre:List E) (pre0:ℕ):Bool :=
 e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih pre pre0=>c0 (H5 doAnd doOr a pre rest [] pre0) (ih (a::pre) (lor pre0 a.s0))) l pre pre0
abbrev Ga (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->List E->List E->e8->ℕ->Bool) (l:e8) (pre:List E) (pre0:ℕ):Bool :=
 e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih pre pre0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (O7 ls doAnd doOr a pre rest [] pre0) (O8 ls doAnd doOr a pre rest [] pre0) (ble a.tt ls))
    (H5 doAnd doOr a pre rest [] pre0) (beq a.tt ls)) (ih (a::pre) (lor pre0 a.s0))) l pre pre0
abbrev Gb (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->List E->List E->e8->ℕ->Bool) (l:e8) (pre:List E) (pre0:ℕ):Bool :=
 e8.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a2 _ rest2 ih pre pre0 =>
   c0 (Bool.rec (motive:=fun _=>Bool) (M8 ls doAnd doOr a2 pre rest2 [] pre0) (M9 ls doOr a2 pre rest2 [] pre0) (ble a2.tt ls))
   (ih (a2::pre) (lor pre0 a2.s0))) l pre pre0
theorem Me (u m60 n l sz ls pz:ℕ) (q:ℕ->ℕ->List E->Bool) (ws:List E)
  (o t:E->E->ℕ->ℕ->List E->List E->e8->ℕ->Bool)
  (z:∀ a b d e f,
   j6 ls a.tt b.tt (land a.tt b.tt)=true ->
   o a b (lor (Y d) (Y e)) (Y f) d e (j2 f) (land a.tt b.tt)=true ->
   (j1 u m60 n false l sz ls pz ws a b a.s0 b.s0 (lor (Y d) (Y e)) (g7 d e f) f false).any (fun s=>q s.ls s.pz s.ws)=true)
  (zc:∀ a b d e f,
   j6 ls a.tt b.tt (lor a.tt b.tt)=true ->
   t a b (lor (Y d) (Y e)) (Y f) d e (j2 f) (lor a.tt b.tt)=true ->
   (j1 u m60 n false l sz ls pz ws a b a.s0 b.s0 (lor (Y d) (Y e)) (g7 d e f) f true).any (fun s=>q s.ls s.pz s.ws)=true) :
  C6 ls o t (j2 ws)=true ->
   (f5 u m60 n false l sz ls pz ws ws [] 0).any (fun s=>q s.ls s.pz s.ws)=true:=by
 have r:∀ (x:E) (xs:List E),lor (Y xs) x.s0=Y (x::xs):=fun x xs=>by
  change Y xs|||x.s0=x.s0|||Y xs;exact Nat.or_comm _ _
 have p:∀ (d e:List E) (b:E),lor (lor (Y d) (Y e)) b.s0=lor (Y d) (Y (b::e)):=fun d e b=>by
  change (Y d|||Y e)|||b.s0=Y d|||(b.s0|||Y e);rw [Nat.or_assoc,Nat.or_comm (Y e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zo;have:=ble_eq.mpr (Nat.le_of_not_lt zo);rw [this] at h;cases h
 unfold C6;dsimp only
 have za:∀ a d j e,
   (ls=0\/a.tt=ls) ->
   H5 o t a d (j2 j) e (lor (Y d) (Y e))=true ->
   (g9 u m60 n false l sz ls pz ws a a.s0 d j e (lor (Y d) (Y e))).any (fun s=>q s.ls s.pz s.ws)=true:=by
  intro a d j;induction j with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e zi h
   change c0 (b4 (land a.tt b.tt) fun tt=>o a b (lor (Y d) (Y e)) (Y f) d e (j2 f) tt)
    (c0 (b4 (lor a.tt b.tt) fun tt=>t a b (lor (Y d) (Y e)) (Y f) d e (j2 f) tt) _)=true at h
   rw [c6,c6,b3,b3,ad,ad] at h;simp only [g9,d7,c5,ao,ad];rcases h with h1 | h2 | h3
   . left;left;exact z a b d e f (j5 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zc a b d e f (j5 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [p] at h3 ⊢;exact ih (b::e) zi h3
 have zp:∀ a d j e,
   O8 ls o t a d (j2 j) e (lor (Y d) (Y e))=true ->
   (g9 u m60 n false l sz ls pz ws a a.s0 d j e (lor (Y d) (Y e))).any (fun s=>q s.ls s.pz s.ws)=true:=by
  intro a d j;induction j with
  | nil=>intro _ h;cases h
  | cons b f ih =>
   intro e h;change c0 _ _=true at h;rw [c6,ad] at h;simp only [g9,d7,c5,ao,ad];rcases h with h1 | h2
   . simp only [c6,b3,c5] at h1
     by_cases z0:beq b.tt ls=true
     . simp only [z0,↓reduceIte,b3,ad] at h1;have zm:b.tt=ls:=beq_eq.mp z0;rcases h1 with ha1 | ho1
       . left;left;exact z a b d e f (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zm)))) ha1
       . left;right;exact zc a b d e f (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zm)))) ho1
     . simp only [z0,ac,↓reduceIte,b3,c5] at h1
       cases m:ble (lor a.tt b.tt) ls
       . simp only [m,ac,↓reduceIte,b3,c5] at h1;left;right;exact zc a b d e f (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ m))))) h1
       . simp only [m,↓reduceIte] at h1;cases h1
   . right;rw [p] at h2 ⊢;exact ih (b::e) h2
 have zq:∀ a d j e,
   ls < a.tt ->
   O7 ls o t a d (j2 j) e (lor (Y d) (Y e))=true ->
   (g9 u m60 n false l sz ls pz ws a a.s0 d j e (lor (Y d) (Y e))).any (fun s=>q s.ls s.pz s.ws)=true:=by
  intro a d j;induction j with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e ze h;change c0 _ (c0 _ _)=true at h;rw [c6,c6,ad,ad] at h;simp only [g9,d7,c5,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [c6,b3,c5] at h1
     by_cases z0:beq b.tt ls=true
     . simp only [z0,↓reduceIte,b3] at h1;exact z a b d e f (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (beq_eq.mp z0))))) h1
     . simp only [z0,ac,↓reduceIte,b3,c5] at h1
       cases zf:ble b.tt ls
       . simp only [zf,ac,↓reduceIte] at h1
         cases z1:ble (land a.tt b.tt) ls
         . simp only [z1,ac,↓reduceIte] at h1;exact z a b d e f (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ z1))))) h1
         . simp only [z1,↓reduceIte] at h1;cases h1
       . simp only [zf,↓reduceIte] at h1;cases h1
   . left;right;rw [b3] at h2;exact zc a b d e f (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (lt_of_lt_of_le ze (C0 a.tt b.tt)))))) h2
   . right;rw [p] at h3 ⊢;exact ih (b::e) ze h3
 have zk:∀ a d j e,
   M9 ls t a d (j2 j) e (lor (Y d) (Y e))=true ->
   (g9 u m60 n false l sz ls pz ws a a.s0 d j e (lor (Y d) (Y e))).any (fun s=>q s.ls s.pz s.ws)=true:=by
  intro a d j;induction j with
  | nil=>intro _ h;cases h
  | cons b f ih =>
   intro e h;change c0 _ _=true at h;rw [c6,ad] at h;simp only [g9,d7,c5,ao,ad];rcases h with h1 | h2
   . simp only [c6,b3,c5] at h1
     cases m:ble (lor a.tt b.tt) ls
     . simp only [m,ac,↓reduceIte,b3,c5] at h1;left;right;exact zc a b d e f (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ m))))) h1
     . simp only [m,↓reduceIte] at h1;cases h1
   . right;rw [p] at h2 ⊢;exact ih (b::e) h2
 have zl:∀ a d j e,
   ls < a.tt ->
   M8 ls o t a d (j2 j) e (lor (Y d) (Y e))=true ->
   (g9 u m60 n false l sz ls pz ws a a.s0 d j e (lor (Y d) (Y e))).any (fun s=>q s.ls s.pz s.ws)=true:=by
  intro a d j;induction j with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e ze h;change c0 _ (c0 _ _)=true at h;rw [c6,c6,ad,ad] at h;simp only [g9,d7,c5,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [c6,b3,c5] at h1
     cases zf:ble b.tt ls
     . simp only [zf,ac,↓reduceIte,b3,c5] at h1
       cases z1:ble (land a.tt b.tt) ls
       . simp only [z1,ac,↓reduceIte] at h1;exact z a b d e f (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ z1))))) h1
       . simp only [z1,↓reduceIte] at h1;cases h1
     . simp only [zf,↓reduceIte] at h1;cases h1
   . left;right;rw [b3] at h2;exact zc a b d e f (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (lt_of_lt_of_le ze (C0 a.tt b.tt)))))) h2
   . right;rw [p] at h3 ⊢;exact ih (b::e) ze h3
 have zb:∀ j d,
   ls=0 ->
   Fz o t (j2 j) d (Y d)=true ->
   (f5 u m60 n false l sz ls pz ws j d (Y d)).any (fun s=>q s.ls s.pz s.ws)=true:=by
  intro j;induction j with
  | nil=>intro _ _ h;cases h
  | cons a v ih =>
   intro d zi h;change c0 _ _=true at h;rw [c6,ad] at h;simp only [f5,d7,c5,ao,ad];rcases h with h1 | h2
   . left;have zh:Y d=lor (Y d) (Y []):=by change Y d=Y d|||0;simp
     rw [zh] at h1 ⊢;exact za a d v [] (Or.inl zi) h1
   . right;rw [r] at h2 ⊢;exact ih (a::d) zi h2
 have zg:∀ j d,
   Ga ls o t (j2 j) d (Y d)=true ->
   (f5 u m60 n false l sz ls pz ws j d (Y d)).any (fun s=>q s.ls s.pz s.ws)=true:=by
  intro j;induction j with
  | nil=>intro _ h;cases h
  | cons a v ih =>
   intro d h;change c0 _ _=true at h;rw [c6,ad] at h;simp only [f5,d7,c5,ao,ad];rcases h with h1 | h2
   . left;have zh:Y d=lor (Y d) (Y []):=by change Y d=Y d|||0;simp
     rw [zh] at h1 ⊢;rw [c5] at h1
     by_cases z2:beq a.tt ls=true
     . simp only [z2,↓reduceIte] at h1;exact za a d v [] (Or.inr (beq_eq.mp z2)) h1
     . simp only [z2,ac,↓reduceIte] at h1;rw [c5] at h1
       cases m:ble a.tt ls
       . simp only [m,ac,↓reduceIte] at h1;exact zq a d v [] (i _ _ m) h1
       . simp only [m,↓reduceIte] at h1;exact zp a d v [] h1
   . right;rw [r] at h2 ⊢;exact ih (a::d) h2
 have zj:∀ j d,
   Gb ls o t (j2 j) d (Y d)=true ->
   (f5 u m60 n false l sz ls pz ws j d (Y d)).any (fun s=>q s.ls s.pz s.ws)=true:=by
  intro j;induction j with
  | nil=>intro _ h;cases h
  | cons a2 zd ih =>
   intro d h;change c0 _ _=true at h;rw [c6,ad] at h;simp only [f5,d7,c5,ao,ad];rcases h with h1 | h2
   . left;have zh:Y d=lor (Y d) (Y []):=by change Y d=Y d|||0;simp
     rw [zh] at h1 ⊢;rw [c5] at h1
     cases m:ble a2.tt ls
     . simp only [m,ac,↓reduceIte] at h1;exact zl a2 d zd [] (i _ _ m) h1
     . simp only [m,↓reduceIte] at h1;exact zk a2 d zd [] h1
   . right;rw [r] at h2 ⊢;exact ih (a2::d) h2
 intro h;rw [c5] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zb ws [] (beq_eq.mp h0) h
 . simp only [h0,ac,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a v =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [c5] at h
    by_cases z2:beq a.tt ls=true
    . simp only [z2,↓reduceIte] at h;rw [c6,ad] at h;simp only [f5,d7,c5,ao,ad];rcases h with h1 | h2
      . left;exact za a [] v [] (Or.inr (beq_eq.mp z2)) h1
      . right;have zr:Y [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zn:lor 0 a.s0=Y [a]:=by change 0|||a.s0=a.s0|||0;simp
        rw [<- zr] at h2;rw [zn];exact zj v [a] h2
    . simp only [z2,ac,↓reduceIte] at h;exact zg (a::v) [] h
theorem Ky (z0 m60 p m sz ls pz:ℕ) (u:ℕ->ℕ->List E->Bool) (ws:List E)
  (zx:(ws.map E.tt).Nodup)
  (q z:E->E->ℕ->ℕ->List E->List E->e8->ℕ->Bool)
  (zg:∀ a b d e i,
   ws=d.reverse++a::(e.reverse++b::i) ->
   (j1 z0 m60 p false m sz ls pz ws a b a.s0 b.s0 (lor (Y d) (Y e)) (g7 d e i) i false).any (fun s=>u s.ls s.pz s.ws)=true ->
   j6 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (Y d) (Y e)) (Y i) d e (j2 i) (land a.tt b.tt)=true)
  (zq:∀ a b d e i,
   ws=d.reverse++a::(e.reverse++b::i) ->
   (j1 z0 m60 p false m sz ls pz ws a b a.s0 b.s0 (lor (Y d) (Y e)) (g7 d e i) i true).any (fun s=>u s.ls s.pz s.ws)=true ->
   j6 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z a b (lor (Y d) (Y e)) (Y i) d e (j2 i) (lor a.tt b.tt)=true) :
  (f5 z0 m60 p false m sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   C6 ls q z (j2 ws)=true:=by
 have v:∀ (x:E) (xs:List E),lor (Y xs) x.s0=Y (x::xs):=fun x xs=>by
  change Y xs|||x.s0=x.s0|||Y xs;exact Nat.or_comm _ _
 have r:∀ (d e:List E) (b:E),lor (lor (Y d) (Y e)) b.s0=lor (Y d) (Y (b::e)):=fun d e b=>by
  change (Y d|||Y e)|||b.s0=Y d|||(b.s0|||Y e);rw [Nat.or_assoc,Nat.or_comm (Y e) b.s0]
 have j:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold C6;dsimp only
 have zk:∀ a d f e,
   ws=d.reverse++a::(e.reverse++f) ->
   (g9 z0 m60 p false m sz ls pz ws a a.s0 d f e (lor (Y d) (Y e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   H5 q z a d (j2 f) e (lor (Y d) (Y e))=true:=by
  intro a d f;induction f with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro e n h;simp only [g9,d7,c5,ao,ad] at h
   change c0 (b4 (land a.tt b.tt) fun tt=>q a b (lor (Y d) (Y e)) (Y i) d e (j2 i) tt)
    (c0 (b4 (lor a.tt b.tt) fun tt=>z a b (lor (Y d) (Y e)) (Y i) d e (j2 i) tt) _)=true
   rw [c6,c6,b3,b3,ad,ad];rcases h with (h1 | h2) | h3
   . left;exact (zg a b d e i n h1).2
   . right;left;simpa only [b3] using (zq a b d e i n h2).2
   . right;right;rw [r] at h3 ⊢;exact ih (b::e) (by simpa [be,bd] using n) h3
 have zz:∀ a d f e,
   ws=d.reverse++a::(e.reverse++f) ->
   ls≠0->a.tt≠ls->a.tt <= ls ->
   (g9 z0 m60 p false m sz ls pz ws a a.s0 d f e (lor (Y d) (Y e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   O8 ls q z a d (j2 f) e (lor (Y d) (Y e))=true:=by
  intro a d f;induction f with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro e n l o zf h;simp only [g9,d7,c5,ao,ad] at h;change c0 _ _=true;rw [c6,ad];rcases h with (h1 | h2) | h3
   . left;simp only [c6,b3,c5];have ⟨z1,za⟩:=zg a b d e i n h1;have hpor':=(j5 _ _ _ _).mp z1;have zm:land a.tt b.tt <= ls:=le_trans (B9 a.tt b.tt) zf;have zy:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h o | exact h | omega
     simp only [beq_eq.mpr zy,↓reduceIte,ac,ad,b3,za,true_or,or_true]
   . left;simp only [c6,b3,c5];have ⟨z1,za⟩:=zq a b d e i n h2
     by_cases zi:beq b.tt ls=true
     . simp only [zi,↓reduceIte,ac,ad,b3,za,true_or,or_true]
     . have z2:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(j5 _ _ _ _).mp z1;have zc:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h o | exact absurd h z2 | exact h
       simp only [zi,j _ _ zc,↓reduceIte,ac,ad,b3,c5,za,true_or,or_true]
   . right;rw [r] at h3 ⊢;exact ih (b::e) (by simpa [be,bd] using n) l o zf h3
 have qz:∀ a d f e,
   ws=d.reverse++a::(e.reverse++f) ->
   ls≠0->a.tt≠ls ->
   (g9 z0 m60 p false m sz ls pz ws a a.s0 d f e (lor (Y d) (Y e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   O7 ls q z a d (j2 f) e (lor (Y d) (Y e))=true:=by
  intro a d f;induction f with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro e n l o h;simp only [g9,d7,c5,ao,ad] at h;change c0 _ (c0 _ _)=true;rw [c6,c6,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [c6,b3,c5];have ⟨z1,za⟩:=zg a b d e i n h1
     by_cases zi:beq b.tt ls=true
     . simp only [zi,↓reduceIte,ac,ad,b3,za,true_or,or_true]
     . have z2:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(j5 _ _ _ _).mp z1;have zc:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h o | exact absurd h z2 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zc (F3 a.tt b.tt);simp only [zi,j _ _ zn,j _ _ zc,↓reduceIte,ac,ad,b3,c5,za,true_or,or_true]
   . right;left;simpa only [b3] using (zq a b d e i n h2).2
   . right;right;rw [r] at h3 ⊢;exact ih (b::e) (by simpa [be,bd] using n) l o h3
 have zu:∀ a d f e,
   ws=d.reverse++a::(e.reverse++f) ->
   ls≠0->a.tt≠ls->a.tt <= ls->(∀ b ∈ f,b.tt≠ls) ->
   (g9 z0 m60 p false m sz ls pz ws a a.s0 d f e (lor (Y d) (Y e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   M9 ls z a d (j2 f) e (lor (Y d) (Y e))=true:=by
  intro a d f;induction f with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro e n l o zf ze h;have z2:b.tt≠ls:=ze b (by simp);simp only [g9,d7,c5,ao,ad] at h;change c0 _ _=true;rw [c6,ad];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(j5 _ _ _ _).mp (zg a b d e i n h1).1;have zm:land a.tt b.tt <= ls:=le_trans (B9 a.tt b.tt) zf;rcases hpor' with h | h | h | h <;> first | exact l h | exact o h | exact z2 h | omega
   . left;simp only [c6,b3,c5];have ⟨z1,za⟩:=zq a b d e i n h2;have hpor':=(j5 _ _ _ _).mp z1;have zc:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h o | exact absurd h z2 | exact h
     simp only [j _ _ zc,↓reduceIte,ac,ad,b3,c5,za,true_or,or_true]
   . right;rw [r] at h3 ⊢;exact ih (b::e) (by simpa [be,bd] using n) l o zf (fun x hx=>ze x (by simp [hx])) h3
 have zv:∀ a d f e,
   ws=d.reverse++a::(e.reverse++f) ->
   ls≠0->a.tt≠ls->(∀ b ∈ f,b.tt≠ls) ->
   (g9 z0 m60 p false m sz ls pz ws a a.s0 d f e (lor (Y d) (Y e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   M8 ls q z a d (j2 f) e (lor (Y d) (Y e))=true:=by
  intro a d f;induction f with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro e n l o ze h;have z2:b.tt≠ls:=ze b (by simp);simp only [g9,d7,c5,ao,ad] at h;change c0 _ (c0 _ _)=true;rw [c6,c6,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [c6,b3,c5];have ⟨z1,za⟩:=zg a b d e i n h1;have hpor':=(j5 _ _ _ _).mp z1;have zc:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h o | exact absurd h z2 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zc (F3 a.tt b.tt);simp only [j _ _ zn,j _ _ zc,↓reduceIte,ac,ad,b3,c5,za,true_or,or_true]
   . right;left;simpa only [b3] using (zq a b d e i n h2).2
   . right;right;rw [r] at h3 ⊢;exact ih (b::e) (by simpa [be,bd] using n) l o (fun x hx=>ze x (by simp [hx])) h3
 have zl:∀ f d,
   ws=d.reverse++f ->
   (f5 z0 m60 p false m sz ls pz ws f d (Y d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   Fz q z (j2 f) d (Y d)=true:=by
  intro f;induction f with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d n h;simp only [f5,d7,c5,ao,ad] at h;change c0 _ _=true;rw [c6,ad];rcases h with h1 | h2
   . left;have zr:Y d=lor (Y d) (Y []):=by change Y d=Y d|||0;simp
     rw [zr] at h1 ⊢;exact zk a d t [] (by simpa using n) h1
   . right;rw [v] at h2 ⊢;exact ih (a::d) (by simpa [be,bd] using n) h2
 have zp:∀ f d,
   ws=d.reverse++f ->
   ls≠0 ->
   (f5 z0 m60 p false m sz ls pz ws f d (Y d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   Ga ls q z (j2 f) d (Y d)=true:=by
  intro f;induction f with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d n l h;simp only [f5,d7,c5,ao,ad] at h;change c0 _ _=true;rw [c6,ad];rcases h with h1 | h2
   . left;have zr:Y d=lor (Y d) (Y []):=by change Y d=Y d|||0;simp
     rw [zr] at h1 ⊢;rw [c5]
     by_cases zj:beq a.tt ls=true
     . simp only [zj,↓reduceIte];exact zk a d t [] (by simpa using n) h1
     . simp only [zj,ac,↓reduceIte];have o:a.tt≠ls:=fun he=>zj (beq_eq.mpr he)
       cases zb:ble a.tt ls
       . simp only [zb,ac,↓reduceIte];exact qz a d t [] (by simpa using n) l o h1
       . simp only [zb,↓reduceIte];exact zz a d t [] (by simpa using n) l o (ble_eq.mp zb) h1
   . right;rw [v] at h2 ⊢;exact ih (a::d) (by simpa [be,bd] using n) l h2
 have zs:∀ f d,
   ws=d.reverse++f ->
   ls≠0->(∀ x ∈ f,x.tt≠ls) ->
   (f5 z0 m60 p false m sz ls pz ws f d (Y d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   Gb ls q z (j2 f) d (Y d)=true:=by
  intro f;induction f with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d n l ze h;have zo:a2.tt≠ls:=ze a2 (by simp);have zd:∀ x ∈ zh,x.tt≠ls:=fun x hx=>ze x (by simp [hx]);simp only [f5,d7,c5,ao,ad] at h;change c0 _ _=true;rw [c6,ad];rcases h with h1 | h2
   . left;have zr:Y d=lor (Y d) (Y []):=by change Y d=Y d|||0;simp
     rw [zr] at h1 ⊢
     cases zb:ble a2.tt ls
     . simp only [zb,ac,↓reduceIte];exact zv a2 d zh [] (by simpa using n) l zo zd h1
     . simp only [zb,↓reduceIte];exact zu a2 d zh [] (by simpa using n) l zo (ble_eq.mp zb) zd h1
   . right;rw [v] at h2 ⊢;exact ih (a2::d) (by simpa [be,bd] using n) l zd h2
 intro h;rw [c5]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zl ws [] rfl h
 . simp only [h0,ac,↓reduceIte];have l:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [c5]
    by_cases zj:beq a.tt ls=true
    . simp only [zj,↓reduceIte];rw [c6,ad];simp only [f5,d7,c5,ao,ad] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:Y [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zw:lor 0 a.s0=Y [a]:=by change 0|||a.s0=a.s0|||0;simp
        have zt:a.tt ∉ t.map E.tt:=(List.nodup_cons.mp zx).1
        have zd:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zt (List.mem_map.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw [zw] at h2;rw [<- xa];exact zs t [a] rfl l zd h2
    . simp only [zj,ac,↓reduceIte];exact zp (a::t) [] rfl l h
theorem Ll (h m60 e d ls pz:ℕ) (f:ℕ->ℕ->List E->Bool) (ws:List E) :
  K3 h m60 e (shiftRight e 5) ls pz f ws (j2 ws)=true ->
   (f5 h m60 e false d (Nat.succ d) ls pz ws ws [] 0).any (fun s=>f s.ls s.pz s.ws)=true:=by
 apply Me h m60 e d (Nat.succ d) ls pz f ws
 . intro a b i l j m n;exact Lb h m60 e d ls pz f ws a b (lor (Y i) (Y l)) i l j m n
 . intro a b i l j m n;exact Lk h m60 e d ls pz f ws a b (lor (Y i) (Y l)) i l j m n
theorem Kf (h m60 e d ls pz:ℕ) (f:ℕ->ℕ->List E->Bool) (ws:List E)
  (n:(ws.map E.tt).Nodup)
  (hlo:∀ w ∈ ws,land w.lo m60=w.lo) :
  (f5 h m60 e false d (Nat.succ d) ls pz ws ws [] 0).any (fun s=>f s.ls s.pz s.ws)=true ->
   K3 h m60 e (shiftRight e 5) ls pz f ws (j2 ws)=true:=by
 apply Ky h m60 e d (Nat.succ d) ls pz f ws n
 . intro a b i l j m hk;have ha:a ∈ ws:=by rw [m];simp
   have hb:b ∈ ws:=by rw [m];simp
   exact Kd h m60 e d ls pz f ws a b (lor (Y i) (Y l)) i l j (hlo a ha) (hlo b hb) hk
 . intro a b i l j _ hk;exact Ke h m60 e d ls pz f ws a b (lor (Y i) (Y l)) i l j hk
lemma Mr (nw:E) (e d:List E) :
  d0 false (nw::(e.reverse++d)) =
   lor (lor (Y e) (Y d)) nw.s0:=by
 simp only [p5,n4,y0,F5,d7,c5,j0];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases (d0 false e).testBit r <;> cases (d0 false d).testBit r <;> rfl
lemma Ms (nw a:E) (e d:List E) :
  d0 false (nw::a::(e.reverse++d)) =
   lor (Y (e.reverse++a::d)) nw.s0:=by
 simp only [p5,n4,y0,F5,d7,c5,j0];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (d0 false e).testBit r <;> cases (d0 false d).testBit r <;> rfl
theorem U2 (i m60 f d ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E) :
  ∀ n e l,
   B0 i m60 f ls pz m ws (d5 n) e (Y e) =
    (r3 i m60 f true d d ls pz ws n e l).any (fun s=>m s.ls s.pz s.ws):=by
 have q:ble d d=true:=ble_eq.mpr (le_refl _)
 have p:ble (Nat.succ d) d=false:=by
  cases h:ble (Nat.succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have t:beq d d=true:=beq_eq.mpr rfl
 have r:beq (Nat.succ d) d=false:=by
  cases h:beq (Nat.succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons a j ih =>
  intro e l
  conv_lhs=>unfold B0
  change c0 _ (B0 i m60 f ls pz m ws (d5 j) (a::e) (lor (Y e) a.s0))=_
  have o:lor (Y e) a.s0=Y (a::e):=by
   change Y e|||a.s0=a.s0|||Y e;exact Nat.or_comm _ _
  rw [c6,o,ih (a::e) (lor l a.s1)];simp only [r3,d7,ao];congr 1;unfold y4
  simp only [b3,c5,k3,i4,q,p,t,r,
   ai,aj,ak,al,ah,an]
  have hnc:=Mr ⟨xor i a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩ e j;dsimp only at hnc;simp only [q9] at hnc
  cases u3 ls a.tt (xor i a.tt)
  . cases beq (lor (lor (Y e) (Y j)) a.a0) m60 <;> simp
  . simp only [↓reduceIte,ag,ac]
    cases beq (land (Nat.sub pz a.c) f) f
    . cases beq (lor (lor (Y e) (Y j)) a.a0) m60 <;> simp
    . simp only [↓reduceIte,ag,ac]
      cases o3 i (xor i a.tt) ws
      . cases beq (lor (lor (Y e) (Y j)) a.a0) m60 <;> simp
      . simp only [↓reduceIte,ag,ac,ao,bc,Bool.or_false,
         k7,k8,q9,hnc]
        cases beq (lor (lor (Y e) (Y j)) a.a0) m60 <;> simp
theorem U3 (i m60 f d sz ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (x:Nat.succ sz=d) :
  ∀ l e,
   ws=e.reverse++l ->
   B1 i m60 f (Y ws) ls pz m ws (d5 l) e (b6 e) =
    (r3 i m60 f true d sz ls pz ws l e (b6 e)).any (fun s=>m s.ls s.pz s.ws):=by
 have p:ble sz d=true:=ble_eq.mpr (by omega);have o:ble (Nat.succ sz) d=true:=ble_eq.mpr (by omega)
 have t:beq sz d=false:=by
  cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have r:beq (Nat.succ sz) d=true:=beq_eq.mpr x
 have q:beq (Nat.succ (Nat.succ sz)) d=false:=by
  cases h:beq (Nat.succ (Nat.succ sz)) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro l;induction l with
 | nil=>intro _ _;rfl
 | cons a j ih =>
  intro e u
  conv_lhs=>unfold B1
  change c0 _ (B1 i m60 f (Y ws) ls pz m ws (d5 j) (a::e) (lor (b6 e) a.s1))=_
  have n:lor (b6 e) a.s1=b6 (a::e):=by
   change b6 e|||a.s1=a.s1|||b6 e;exact Nat.or_comm _ _
  rw [c6,n,ih (a::e) (by simpa [be,bd] using u)];simp only [r3,d7,ao,n];congr 1;unfold y4
  simp only [b3,c5,k3,c6,i4,k5,p,o,t,r,q,
   ai,aj,ak,al,ag,ah,an]
  let nw:E:=⟨xor i a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
  have v:z8 m60 a.a0 a.s1 a.s0 e [] (d5 j)=p7 m60 (nw::(e.reverse++j)):=by
   simpa [nw,g7,i4] using B7 m60 nw e [] (d5 j)
  have y:d0 false (nw::a::(e.reverse++j))=lor (Y ws) a.a0:=by
   rw [u];exact Ms nw a e j
  cases u3 ls a.tt (xor i a.tt)
  . simp
  . simp only [↓reduceIte,ag,ac]
    cases beq (land (Nat.sub pz a.c) f) f
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases o3 i (xor i a.tt) ws
      . simp [v]
      . simp only [↓reduceIte,ag,ac,ao,k7,k8,v,y,nw];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
        simp only [hd,Bool.and_assoc];congr 1
        . rw [Bool.and_left_comm]
theorem U4 (i m60 f d sz ls pz:ℕ) (l:ℕ->ℕ->List E->Bool) (ws:List E)
  (hsz:Nat.succ sz < d) :
  ∀ n e,
   B2 i m60 f ls pz (beq (Nat.succ (Nat.succ sz)) d) l ws (d5 n) e (b6 e) =
    (r3 i m60 f true d sz ls pz ws n e (b6 e)).any (fun s=>l s.ls s.pz s.ws):=by
 have p:ble sz d=true:=ble_eq.mpr (by omega);have o:ble (Nat.succ sz) d=true:=ble_eq.mpr (by omega)
 have r:beq sz d=false:=by
  cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have q:beq (Nat.succ sz) d=false:=by
  cases h:beq (Nat.succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro n;induction n with
 | nil=>intro _;rfl
 | cons a j ih =>
  intro e
  conv_lhs=>unfold B2
  change c0 _ (B2 i m60 f ls pz (beq (Nat.succ (Nat.succ sz)) d) l ws (d5 j) (a::e) (lor (b6 e) a.s1))=_
  have m:lor (b6 e) a.s1=b6 (a::e):=by
   change b6 e|||a.s1=a.s1|||b6 e;exact Nat.or_comm _ _
  rw [c6,m,ih (a::e)];simp only [r3,d7,ao,m];congr 1;unfold y4
  simp only [b3,c5,k3,c6,i4,k5,p,o,r,q,
   ai,aj,ak,al,ag,ah,an]
  let nw:E:=⟨xor i a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
  have t:w5 m60 a.a0 a.s1 a.s0 a e [] (d5 j)=p7 m60 (nw::a::(e.reverse++j)):=by
   simpa [nw,g7,i4] using v4 m60 nw a e [] (d5 j)
  cases u3 ls a.tt (xor i a.tt)
  . simp
  . simp only [↓reduceIte,ag,ac]
    cases beq (land (Nat.sub pz a.c) f) f
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases o3 i (xor i a.tt) ws
      . simp
      . simp only [↓reduceIte,ag,ac,ao,k7,k8,t,nw]
        cases beq (Nat.succ (Nat.succ sz)) d <;>
        cases beq (lor (lor (d0 true e) (d0 true j)) a.s1) m60 <;>
        cases beq (land (Nat.sub (Nat.sub pz a.c) a.c) f) f <;>
        cases p7 m60 (nw::a::(e.reverse++j)) <;> simp
abbrev H6 (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d6->ℕ->Bool) (a:E) (pre:List E) (l:d6) (mid:List E) (pm1 pm0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   c0 (b4 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)
   (c0 (b4 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)))) l mid pm1 pm0
abbrev P0 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d6->ℕ->Bool) (a:E) (pre:List E) (l:d6) (mid:List E) (pm1 pm0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (b4 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (c0 (b4 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (b4 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls)) (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0))) l mid pm1 pm0
abbrev O9 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d6->ℕ->Bool) (a:E) (pre:List E) (l:d6) (mid:List E) (pm1 pm0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (b4 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (b4 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))
   (c0 (b4 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)))) l mid pm1 pm0
abbrev N1 (ls:ℕ) (doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d6->ℕ->Bool) (a:E) (pre:List E) (l:d6) (mid:List E) (pm1 pm0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   c0 (b4 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
   (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0))) l mid pm1 pm0
abbrev N0 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d6->ℕ->Bool) (a:E) (pre:List E) (l:d6) (mid:List E) (pm1 pm0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool) (b4 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
   (c0 (b4 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)))) l mid pm1 pm0
abbrev Gc (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d6->ℕ->Bool) (l:d6) (pre:List E) (pre1 pre0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>c0 (H6 doAnd doOr a pre rest [] pre1 pre0) (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0))) l pre pre1 pre0
abbrev Gd (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d6->ℕ->Bool) (l:d6) (pre:List E) (pre1 pre0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (O9 ls doAnd doOr a pre rest [] pre1 pre0) (P0 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (H6 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls)) (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0))) l pre pre1 pre0
abbrev Ge (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d6->ℕ->Bool) (l:d6) (pre:List E) (pre1 pre0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   c0 (Bool.rec (motive:=fun _=>Bool) (N0 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (N1 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))
   (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0))) l pre pre1 pre0
theorem J9 (z0 m60 q m sz ls pz:ℕ) (u:ℕ->ℕ->List E->Bool) (ws:List E)
  (r z:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d6->ℕ->Bool)
  (za:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   j6 ls a.tt b.tt (land a.tt b.tt)=true ->
   r a b (lor (b6 d) (b6 e)) (b6 f) (lor (Y d) (Y e)) (Y f) d e (d5 f) (land a.tt b.tt)=true ->
   (j1 z0 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (b6 d) (b6 e)) (g7 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true)
  (zh:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   j6 ls a.tt b.tt (lor a.tt b.tt)=true ->
   z a b (lor (b6 d) (b6 e)) (b6 f) (lor (Y d) (Y e)) (Y f) d e (d5 f) (lor a.tt b.tt)=true ->
   (j1 z0 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (b6 d) (b6 e)) (g7 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true) :
  y3 ls r z (d5 ws)=true ->
   (f5 z0 m60 q true m sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true:=by
 have o:∀ (x:E) (xs:List E),lor (b6 xs) x.s1=b6 (x::xs):=fun x xs=>by
  change b6 xs|||x.s1=x.s1|||b6 xs;exact Nat.or_comm _ _
 have v:∀ (x:E) (xs:List E),lor (Y xs) x.s0=Y (x::xs):=fun x xs=>by
  change Y xs|||x.s0=x.s0|||Y xs;exact Nat.or_comm _ _
 have l:∀ (d e:List E) (b:E),lor (lor (b6 d) (b6 e)) b.s1=lor (b6 d) (b6 (b::e)):=fun d e b=>by
  change (b6 d|||b6 e)|||b.s1=b6 d|||(b.s1|||b6 e);rw [Nat.or_assoc,Nat.or_comm (b6 e) b.s1]
 have t:∀ (d e:List E) (b:E),lor (lor (Y d) (Y e)) b.s0=lor (Y d) (Y (b::e)):=fun d e b=>by
  change (Y d|||Y e)|||b.s0=Y d|||(b.s0|||Y e);rw [Nat.or_assoc,Nat.or_comm (Y e) b.s0]
 have j:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zt;have:=ble_eq.mpr (Nat.le_of_not_lt zt);rw [this] at h;cases h
 unfold y3;dsimp only
 have zf:∀ a d i e,
   ws=d.reverse++a::(e.reverse++i) ->
   (ls=0\/a.tt=ls) ->
   H6 r z a d (d5 i) e (lor (b6 d) (b6 e)) (lor (Y d) (Y e))=true ->
   (g9 z0 m60 q true m sz ls pz ws a a.s1 d i e (lor (b6 d) (b6 e))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a d i;induction i with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e n zn h
   change c0 (b4 (land a.tt b.tt) fun tt=>r a b (lor (b6 d) (b6 e)) (b6 f) (lor (Y d) (Y e)) (Y f) d e (d5 f) tt)
    (c0 (b4 (lor a.tt b.tt) fun tt=>z a b (lor (b6 d) (b6 e)) (b6 f) (lor (Y d) (Y e)) (Y f) d e (d5 f) tt) _)=true at h
   rw [c6,c6,b3,b3,ad,ad] at h;simp only [g9,d7,c5,ao,ad];rcases h with h1 | h2 | h3
   . left;left;exact za a b d e f n (j5 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zh a b d e f n (j5 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [l,t] at h3;rw [l];exact ih (b::e) (by simpa [be,bd] using n) zn h3
 have zu:∀ a d i e,
   ws=d.reverse++a::(e.reverse++i) ->
   P0 ls r z a d (d5 i) e (lor (b6 d) (b6 e)) (lor (Y d) (Y e))=true ->
   (g9 z0 m60 q true m sz ls pz ws a a.s1 d i e (lor (b6 d) (b6 e))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a d i;induction i with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e n h;change c0 _ _=true at h;rw [c6,ad] at h;simp only [g9,d7,c5,ao,ad];rcases h with h1 | h2
   . simp only [c6,b3,c5] at h1
     by_cases zc:beq b.tt ls=true
     . simp only [zc,↓reduceIte,b3,ad] at h1;have zr:b.tt=ls:=beq_eq.mp zc;rcases h1 with ha1 | ho1
       . left;left;exact za a b d e f n (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zr)))) ha1
       . left;right;exact zh a b d e f n (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zr)))) ho1
     . simp only [zc,ac,↓reduceIte,b3,c5] at h1
       cases p:ble (lor a.tt b.tt) ls
       . simp only [p,ac,↓reduceIte,b3,c5] at h1;left;right;exact zh a b d e f n (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ p))))) h1
       . simp only [p,↓reduceIte] at h1;cases h1
   . right;rw [l,t] at h2;rw [l];exact ih (b::e) (by simpa [be,bd] using n) h2
 have zv:∀ a d i e,
   ws=d.reverse++a::(e.reverse++i) ->
   ls < a.tt ->
   O9 ls r z a d (d5 i) e (lor (b6 d) (b6 e)) (lor (Y d) (Y e))=true ->
   (g9 z0 m60 q true m sz ls pz ws a a.s1 d i e (lor (b6 d) (b6 e))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a d i;induction i with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e n zj h;change c0 _ (c0 _ _)=true at h;rw [c6,c6,ad,ad] at h;simp only [g9,d7,c5,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [c6,b3,c5] at h1
     by_cases zc:beq b.tt ls=true
     . simp only [zc,↓reduceIte,b3] at h1;exact za a b d e f n (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (beq_eq.mp zc))))) h1
     . simp only [zc,ac,↓reduceIte,b3,c5] at h1
       cases zk:ble b.tt ls
       . simp only [zk,ac,↓reduceIte] at h1
         cases zd:ble (land a.tt b.tt) ls
         . simp only [zd,ac,↓reduceIte] at h1;exact za a b d e f n (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zd))))) h1
         . simp only [zd,↓reduceIte] at h1;cases h1
       . simp only [zk,↓reduceIte] at h1;cases h1
   . left;right;rw [b3] at h2;have z2:ls < lor a.tt b.tt:=lt_of_lt_of_le zj (C0 a.tt b.tt);exact zh a b d e f n (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z2)))) h2
   . right;rw [l,t] at h3;rw [l];exact ih (b::e) (by simpa [be,bd] using n) zj h3
 have zp:∀ a d i e,
   ws=d.reverse++a::(e.reverse++i) ->
   N1 ls z a d (d5 i) e (lor (b6 d) (b6 e)) (lor (Y d) (Y e))=true ->
   (g9 z0 m60 q true m sz ls pz ws a a.s1 d i e (lor (b6 d) (b6 e))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a d i;induction i with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e n h;change c0 _ _=true at h;rw [c6,ad] at h;simp only [g9,d7,c5,ao,ad];rcases h with h1 | h2
   . simp only [c6,b3,c5] at h1
     cases p:ble (lor a.tt b.tt) ls
     . simp only [p,ac,↓reduceIte,b3,c5] at h1;left;right;exact zh a b d e f n (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ p))))) h1
     . simp only [p,↓reduceIte] at h1;cases h1
   . right;rw [l,t] at h2;rw [l];exact ih (b::e) (by simpa [be,bd] using n) h2
 have zq:∀ a d i e,
   ws=d.reverse++a::(e.reverse++i) ->
   ls < a.tt ->
   N0 ls r z a d (d5 i) e (lor (b6 d) (b6 e)) (lor (Y d) (Y e))=true ->
   (g9 z0 m60 q true m sz ls pz ws a a.s1 d i e (lor (b6 d) (b6 e))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a d i;induction i with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e n zj h;change c0 _ (c0 _ _)=true at h;rw [c6,c6,ad,ad] at h;simp only [g9,d7,c5,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [c6,b3,c5] at h1
     cases zk:ble b.tt ls
     . simp only [zk,ac,↓reduceIte,b3,c5] at h1
       cases zd:ble (land a.tt b.tt) ls
       . simp only [zd,ac,↓reduceIte] at h1;exact za a b d e f n (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zd))))) h1
       . simp only [zd,↓reduceIte] at h1;cases h1
     . simp only [zk,↓reduceIte] at h1;cases h1
   . left;right;rw [b3] at h2;have z2:ls < lor a.tt b.tt:=lt_of_lt_of_le zj (C0 a.tt b.tt);exact zh a b d e f n (j5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z2)))) h2
   . right;rw [l,t] at h3;rw [l];exact ih (b::e) (by simpa [be,bd] using n) zj h3
 have zg:∀ i d,
   ws=d.reverse++i ->
   ls=0 ->
   Gc r z (d5 i) d (b6 d) (Y d)=true ->
   (f5 z0 m60 q true m sz ls pz ws i d (b6 d)).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro i;induction i with
  | nil=>intro _ _ _ h;cases h
  | cons a z1 ih =>
   intro d n zn h;change c0 _ _=true at h;rw [c6,ad] at h;simp only [f5,d7,c5,ao,ad];rcases h with h1 | h2
   . left;have zb:b6 d=lor (b6 d) (b6 []):=by change b6 d=b6 d|||0;simp
     have zm:Y d=lor (Y d) (Y []):=by change Y d=Y d|||0;simp
     rw [zb,zm] at h1;rw [zb];exact zf a d z1 [] (by simpa using n) (Or.inl zn) h1
   . right;rw [o,v] at h2;rw [o];exact ih (a::d) (by simpa [be,bd] using n) zn h2
 have zl:∀ i d,
   ws=d.reverse++i ->
   Gd ls r z (d5 i) d (b6 d) (Y d)=true ->
   (f5 z0 m60 q true m sz ls pz ws i d (b6 d)).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro i;induction i with
  | nil=>intro _ _ h;cases h
  | cons a z1 ih =>
   intro d n h;change c0 _ _=true at h;rw [c6,ad] at h;simp only [f5,d7,c5,ao,ad];rcases h with h1 | h2
   . left;have zb:b6 d=lor (b6 d) (b6 []):=by change b6 d=b6 d|||0;simp
     have zm:Y d=lor (Y d) (Y []):=by change Y d=Y d|||0;simp
     rw [zb,zm] at h1;rw [zb];rw [c5] at h1
     by_cases ze:beq a.tt ls=true
     . simp only [ze,↓reduceIte] at h1;exact zf a d z1 [] (by simpa using n) (Or.inr (beq_eq.mp ze)) h1
     . simp only [ze,ac,↓reduceIte] at h1;rw [c5] at h1
       cases p:ble a.tt ls
       . simp only [p,ac,↓reduceIte] at h1;exact zv a d z1 [] (by simpa using n) (j _ _ p) h1
       . simp only [p,↓reduceIte] at h1;exact zu a d z1 [] (by simpa using n) h1
   . right;rw [o,v] at h2;rw [o];exact ih (a::d) (by simpa [be,bd] using n) h2
 have zo:∀ i d,
   ws=d.reverse++i ->
   Ge ls r z (d5 i) d (b6 d) (Y d)=true ->
   (f5 z0 m60 q true m sz ls pz ws i d (b6 d)).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro i;induction i with
  | nil=>intro _ _ h;cases h
  | cons a2 zi ih =>
   intro d n h;change c0 _ _=true at h;rw [c6,ad] at h;simp only [f5,d7,c5,ao,ad];rcases h with h1 | h2
   . left;have zb:b6 d=lor (b6 d) (b6 []):=by change b6 d=b6 d|||0;simp
     have zm:Y d=lor (Y d) (Y []):=by change Y d=Y d|||0;simp
     rw [zb,zm] at h1;rw [zb];rw [c5] at h1
     cases p:ble a2.tt ls
     . simp only [p,ac,↓reduceIte] at h1;exact zq a2 d zi [] (by simpa using n) (j _ _ p) h1
     . simp only [p,↓reduceIte] at h1;exact zp a2 d zi [] (by simpa using n) h1
   . right;rw [o,v] at h2;rw [o];exact ih (a2::d) (by simpa [be,bd] using n) h2
 intro h;rw [c5] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zg ws [] rfl (beq_eq.mp h0) h
 . simp only [h0,ac,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z1 =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [c5] at h
    by_cases ze:beq a.tt ls=true
    . simp only [ze,↓reduceIte] at h;rw [c6,ad] at h;simp only [f5,d7,c5,ao,ad];rcases h with h1 | h2
      . left;exact zf a [] z1 [] rfl (Or.inr (beq_eq.mp ze)) h1
      . right;have zw:b6 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zx:Y [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zs:lor 0 a.s1=b6 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zw,<- zx] at h2;rw [zs];exact zo z1 [a] rfl h2
    . simp only [ze,ac,↓reduceIte] at h;exact zl (a::z1) [] rfl h
theorem J1 (z2 m60 r n sz ls pz:ℕ) (z:ℕ->ℕ->List E->Bool) (ws:List E)
  (qz:(ws.map E.tt).Nodup)
  (t z1:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->d6->ℕ->Bool)
  (zi:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j1 z2 m60 r true n sz ls pz ws a b a.s1 b.s1 (lor (b6 d) (b6 e)) (g7 d e f) f false).any (fun s=>z s.ls s.pz s.ws)=true ->
   j6 ls a.tt b.tt (land a.tt b.tt)=true /\
   t a b (lor (b6 d) (b6 e)) (b6 f) (lor (Y d) (Y e)) (Y f) d e (d5 f) (land a.tt b.tt)=true)
  (zt:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j1 z2 m60 r true n sz ls pz ws a b a.s1 b.s1 (lor (b6 d) (b6 e)) (g7 d e f) f true).any (fun s=>z s.ls s.pz s.ws)=true ->
   j6 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z1 a b (lor (b6 d) (b6 e)) (b6 f) (lor (Y d) (Y e)) (Y f) d e (d5 f) (lor a.tt b.tt)=true) :
  (f5 z2 m60 r true n sz ls pz ws ws [] 0).any (fun s=>z s.ls s.pz s.ws)=true ->
   y3 ls t z1 (d5 ws)=true:=by
 have p:∀ (x:E) (xs:List E),lor (b6 xs) x.s1=b6 (x::xs):=fun x xs=>by
  change b6 xs|||x.s1=x.s1|||b6 xs;exact Nat.or_comm _ _
 have z0:∀ (x:E) (xs:List E),lor (Y xs) x.s0=Y (x::xs):=fun x xs=>by
  change Y xs|||x.s0=x.s0|||Y xs;exact Nat.or_comm _ _
 have l:∀ (d e:List E) (b:E),lor (lor (b6 d) (b6 e)) b.s1=lor (b6 d) (b6 (b::e)):=fun d e b=>by
  change (b6 d|||b6 e)|||b.s1=b6 d|||(b.s1|||b6 e);rw [Nat.or_assoc,Nat.or_comm (b6 e) b.s1]
 have u:∀ (d e:List E) (b:E),lor (lor (Y d) (Y e)) b.s0=lor (Y d) (Y (b::e)):=fun d e b=>by
  change (Y d|||Y e)|||b.s0=Y d|||(b.s0|||Y e);rw [Nat.or_assoc,Nat.or_comm (Y e) b.s0]
 have j:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold y3;dsimp only
 have zn:∀ a d i e,
   ws=d.reverse++a::(e.reverse++i) ->
   (g9 z2 m60 r true n sz ls pz ws a a.s1 d i e (lor (b6 d) (b6 e))).any (fun s=>z s.ls s.pz s.ws)=true ->
   H6 t z1 a d (d5 i) e (lor (b6 d) (b6 e)) (lor (Y d) (Y e))=true:=by
  intro a d i;induction i with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e o h;simp only [g9,d7,c5,ao,ad] at h
   change c0 (b4 (land a.tt b.tt) fun tt=>t a b (lor (b6 d) (b6 e)) (b6 f) (lor (Y d) (Y e)) (Y f) d e (d5 f) tt)
    (c0 (b4 (lor a.tt b.tt) fun tt=>z1 a b (lor (b6 d) (b6 e)) (b6 f) (lor (Y d) (Y e)) (Y f) d e (d5 f) tt) _)=true
   rw [c6,c6,b3,b3,ad,ad];rcases h with (h1 | h2) | h3
   . left;exact (zi a b d e f o h1).2
   . right;left;simpa only [b3] using (zt a b d e f o h2).2
   . right;right;rw [l] at h3;rw [l,u];exact ih (b::e) (by simpa [be,bd] using o) h3
 have xb:∀ a d i e,
   ws=d.reverse++a::(e.reverse++i) ->
   ls≠0->a.tt≠ls->a.tt <= ls ->
   (g9 z2 m60 r true n sz ls pz ws a a.s1 d i e (lor (b6 d) (b6 e))).any (fun s=>z s.ls s.pz s.ws)=true ->
   P0 ls t z1 a d (d5 i) e (lor (b6 d) (b6 e)) (lor (Y d) (Y e))=true:=by
  intro a d i;induction i with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e o m q zh h;simp only [g9,d7,c5,ao,ad] at h;change c0 _ _=true;rw [c6,ad];rcases h with (h1 | h2) | h3
   . left;simp only [c6,b3,c5];have ⟨za,zc⟩:=zi a b d e f o h1;have hpor':=(j5 _ _ _ _).mp za;have zp:land a.tt b.tt <= ls:=le_trans (B9 a.tt b.tt) zh;have xa:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact h | omega
     simp only [beq_eq.mpr xa,↓reduceIte,ac,ad,b3,zc,true_or,or_true]
   . left;simp only [c6,b3,c5];have ⟨za,zc⟩:=zt a b d e f o h2
     by_cases zl:beq b.tt ls=true
     . simp only [zl,↓reduceIte,ac,ad,b3,zc,true_or,or_true]
     . have zb:b.tt≠ls:=fun he=>zl (beq_eq.mpr he);have hpor':=(j5 _ _ _ _).mp za;have ze:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
       simp only [zl,j _ _ ze,↓reduceIte,ac,ad,b3,c5,zc,true_or,or_true]
   . right;rw [l] at h3;rw [l,u];exact ih (b::e) (by simpa [be,bd] using o) m q zh h3
 have xc:∀ a d i e,
   ws=d.reverse++a::(e.reverse++i) ->
   ls≠0->a.tt≠ls ->
   (g9 z2 m60 r true n sz ls pz ws a a.s1 d i e (lor (b6 d) (b6 e))).any (fun s=>z s.ls s.pz s.ws)=true ->
   O9 ls t z1 a d (d5 i) e (lor (b6 d) (b6 e)) (lor (Y d) (Y e))=true:=by
  intro a d i;induction i with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e o m q h;simp only [g9,d7,c5,ao,ad] at h;change c0 _ (c0 _ _)=true;rw [c6,c6,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [c6,b3,c5];have ⟨za,zc⟩:=zi a b d e f o h1
     by_cases zl:beq b.tt ls=true
     . simp only [zl,↓reduceIte,ac,ad,b3,zc,true_or,or_true]
     . have zb:b.tt≠ls:=fun he=>zl (beq_eq.mpr he);have hpor':=(j5 _ _ _ _).mp za;have ze:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
       have zq:ls < b.tt:=lt_of_lt_of_le ze (F3 a.tt b.tt);simp only [zl,j _ _ zq,j _ _ ze,↓reduceIte,ac,ad,b3,c5,zc,true_or,or_true]
   . right;left;simpa only [b3] using (zt a b d e f o h2).2
   . right;right;rw [l] at h3;rw [l,u];exact ih (b::e) (by simpa [be,bd] using o) m q h3
 have zx:∀ a d i e,
   ws=d.reverse++a::(e.reverse++i) ->
   ls≠0->a.tt≠ls->a.tt <= ls->(∀ b ∈ i,b.tt≠ls) ->
   (g9 z2 m60 r true n sz ls pz ws a a.s1 d i e (lor (b6 d) (b6 e))).any (fun s=>z s.ls s.pz s.ws)=true ->
   N1 ls z1 a d (d5 i) e (lor (b6 d) (b6 e)) (lor (Y d) (Y e))=true:=by
  intro a d i;induction i with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e o m q zh zg h;have zb:b.tt≠ls:=zg b (by simp);simp only [g9,d7,c5,ao,ad] at h;change c0 _ _=true;rw [c6,ad];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(j5 _ _ _ _).mp (zi a b d e f o h1).1;have zp:land a.tt b.tt <= ls:=le_trans (B9 a.tt b.tt) zh;rcases hpor' with h | h | h | h <;> first | exact m h | exact q h | exact zb h | omega
   . left;simp only [c6,b3,c5];have ⟨za,zc⟩:=zt a b d e f o h2;have hpor':=(j5 _ _ _ _).mp za;have ze:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
     simp only [j _ _ ze,↓reduceIte,ac,ad,b3,c5,zc,true_or,or_true]
   . right;rw [l] at h3;rw [l,u];exact ih (b::e) (by simpa [be,bd] using o) m q zh (fun x hx=>zg x (by simp [hx])) h3
 have zy:∀ a d i e,
   ws=d.reverse++a::(e.reverse++i) ->
   ls≠0->a.tt≠ls->(∀ b ∈ i,b.tt≠ls) ->
   (g9 z2 m60 r true n sz ls pz ws a a.s1 d i e (lor (b6 d) (b6 e))).any (fun s=>z s.ls s.pz s.ws)=true ->
   N0 ls t z1 a d (d5 i) e (lor (b6 d) (b6 e)) (lor (Y d) (Y e))=true:=by
  intro a d i;induction i with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e o m q zg h;have zb:b.tt≠ls:=zg b (by simp);simp only [g9,d7,c5,ao,ad] at h;change c0 _ (c0 _ _)=true;rw [c6,c6,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [c6,b3,c5];have ⟨za,zc⟩:=zi a b d e f o h1;have hpor':=(j5 _ _ _ _).mp za;have ze:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
     have zq:ls < b.tt:=lt_of_lt_of_le ze (F3 a.tt b.tt);simp only [j _ _ zq,j _ _ ze,↓reduceIte,ac,ad,b3,c5,zc,true_or,or_true]
   . right;left;simpa only [b3] using (zt a b d e f o h2).2
   . right;right;rw [l] at h3;rw [l,u];exact ih (b::e) (by simpa [be,bd] using o) m q (fun x hx=>zg x (by simp [hx])) h3
 have zo:∀ i d,
   ws=d.reverse++i ->
   (f5 z2 m60 r true n sz ls pz ws i d (b6 d)).any (fun s=>z s.ls s.pz s.ws)=true ->
   Gc t z1 (d5 i) d (b6 d) (Y d)=true:=by
  intro i;induction i with
  | nil=>intro _ _ h;cases h
  | cons a v ih =>
   intro d o h;simp only [f5,d7,c5,ao,ad] at h;change c0 _ _=true;rw [c6,ad];rcases h with h1 | h2
   . left;have zj:b6 d=lor (b6 d) (b6 []):=by change b6 d=b6 d|||0;simp
     have zu:Y d=lor (Y d) (Y []):=by change Y d=Y d|||0;simp
     rw [zj] at h1;rw [zj,zu];exact zn a d v [] (by simpa using o) h1
   . right;rw [p] at h2;rw [p,z0];exact ih (a::d) (by simpa [be,bd] using o) h2
 have zs:∀ i d,
   ws=d.reverse++i ->
   ls≠0 ->
   (f5 z2 m60 r true n sz ls pz ws i d (b6 d)).any (fun s=>z s.ls s.pz s.ws)=true ->
   Gd ls t z1 (d5 i) d (b6 d) (Y d)=true:=by
  intro i;induction i with
  | nil=>intro _ _ _ h;cases h
  | cons a v ih =>
   intro d o m h;simp only [f5,d7,c5,ao,ad] at h;change c0 _ _=true;rw [c6,ad];rcases h with h1 | h2
   . left;have zj:b6 d=lor (b6 d) (b6 []):=by change b6 d=b6 d|||0;simp
     have zu:Y d=lor (Y d) (Y []):=by change Y d=Y d|||0;simp
     rw [zj] at h1;rw [zj,zu];rw [c5]
     by_cases zm:beq a.tt ls=true
     . simp only [zm,↓reduceIte];exact zn a d v [] (by simpa using o) h1
     . simp only [zm,ac,↓reduceIte];have q:a.tt≠ls:=fun he=>zm (beq_eq.mpr he)
       cases zd:ble a.tt ls
       . simp only [zd,ac,↓reduceIte];exact xc a d v [] (by simpa using o) m q h1
       . simp only [zd,↓reduceIte];exact xb a d v [] (by simpa using o) m q (ble_eq.mp zd) h1
   . right;rw [p] at h2;rw [p,z0];exact ih (a::d) (by simpa [be,bd] using o) m h2
 have zv:∀ i d,
   ws=d.reverse++i ->
   ls≠0->(∀ x ∈ i,x.tt≠ls) ->
   (f5 z2 m60 r true n sz ls pz ws i d (b6 d)).any (fun s=>z s.ls s.pz s.ws)=true ->
   Ge ls t z1 (d5 i) d (b6 d) (Y d)=true:=by
  intro i;induction i with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zk ih =>
   intro d o m zg h;have zr:a2.tt≠ls:=zg a2 (by simp);have zf:∀ x ∈ zk,x.tt≠ls:=fun x hx=>zg x (by simp [hx]);simp only [f5,d7,c5,ao,ad] at h;change c0 _ _=true;rw [c6,ad];rcases h with h1 | h2
   . left;have zj:b6 d=lor (b6 d) (b6 []):=by change b6 d=b6 d|||0;simp
     have zu:Y d=lor (Y d) (Y []):=by change Y d=Y d|||0;simp
     rw [zj] at h1;rw [zj,zu]
     cases zd:ble a2.tt ls
     . simp only [zd,ac,↓reduceIte];exact zy a2 d zk [] (by simpa using o) m zr zf h1
     . simp only [zd,↓reduceIte];exact zx a2 d zk [] (by simpa using o) m zr (ble_eq.mp zd) zf h1
   . right;rw [p] at h2;rw [p,z0];exact ih (a2::d) (by simpa [be,bd] using o) m zf h2
 intro h;rw [c5]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zo ws [] rfl h
 . simp only [h0,ac,↓reduceIte];have m:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a v =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [c5]
    by_cases zm:beq a.tt ls=true
    . simp only [zm,↓reduceIte];rw [c6,ad];simp only [f5,d7,c5,ao,ad] at h;rcases h with h1 | h2
      . left;exact zn a [] v [] rfl h1
      . right;have xd:b6 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xe:Y [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zz:lor 0 a.s1=b6 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zw:a.tt ∉ v.map E.tt:=(List.nodup_cons.mp qz).1
        have zf:∀ x ∈ v,x.tt≠ls:=fun x hx he =>
         zw (List.mem_map.mpr ⟨x,hx,he.trans (beq_eq.mp zm).symm⟩)
        rw [zz] at h2;rw [<- xd,<- xe];exact zv v [a] rfl m zf h2
    . simp only [zm,ac,↓reduceIte];exact zs (a::v) [] rfl m h
abbrev g5 (guard:ℕ) (isOr:Bool) (a b:E):E :=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (shiftRight guard 5) zc⟩
abbrev x1 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E) (isOr:Bool) (a b:E) (pre mid post:List E):Bool :=
 b4 (Nat.sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b4 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    b4 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    b4 (xor zlo zhi) fun zs1 =>
    b4 (lor (lor (b6 pre) (b6 mid)) (b6 post)) fun other1 =>
    b4 (lor other1 zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     c0 (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (b4 (land zlo zs1) fun zs0=>b4 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (i1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pz0 (nw::r)) (i2 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pz0 (nw::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 cell tt ws) isOr)) (beq baseZ m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (b4 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (b4 (land zlo zs1) fun zs0=>b4 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (i1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pza (nw::a::r)) (i2 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pza (nw::a::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 cell tt ws) isOr)) (w5 m60 zs0 zs1 za0 a pre mid (d5 post))) (u9 m60 other1 zs0 za0 a.s0 a.a0)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (b4 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (b4 (land zlo zs1) fun zs0=>b4 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (i1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pzb (nw::b::r)) (i2 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pzb (nw::b::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 cell tt ws) isOr)) (w5 m60 zs0 zs1 za0 b pre mid (d5 post))) (u9 m60 other1 zs0 za0 b.s0 b.a0)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))
      (Bool.rec (motive:=fun _=>Bool) false (b4 (land zlo zs1) fun zs0=>Bool.rec (motive:=fun _=>Bool) false (b4 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (b4 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (i1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pzab (nw::a::b::r)) (i2 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pzab (nw::a::b::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 cell tt ws) isOr)) (beq (land pzab guard) guard)) (beq (lor (Y ws) zs0) m60)) (beq (lor (Y ws) zs1) m60)))))
   (beq (land pz0 guard) guard)
abbrev x0 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E) (isOr:Bool) (a b:E) (pre mid post:List E):Bool :=
 b4 (Nat.sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b4 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    b4 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    b4 (xor zlo zhi) fun zs1 =>
    b4 (land zlo zs1) fun zs0 =>
    b4 (lor (lor (lor (Y pre) (Y mid)) (Y post)) zs0) fun base0 =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     c0 (b4 (lor (lor (b6 pre) (b6 mid)) (b6 post)) fun other1=>Bool.rec (motive:=fun _=>Bool) false (b4 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (i1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pz0 (nw::r)) (i2 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pz0 (nw::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 cell tt ws) isOr)) (z8 m60 zs0 zs1 za0 pre mid (d5 post))) (c0 (beq (lor other1 zs0) m60) (beq (lor other1 za0) m60))) (beq (lor other1 zs1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (b4 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (b4 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (i1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pza (nw::a::r)) (i2 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pza (nw::a::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 cell tt ws) isOr)) (beq (land pza guard) guard)) (beq (lor base0 a.s0) m60))
      (Bool.rec (motive:=fun _=>Bool) false (b4 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (b4 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (i1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pzb (nw::b::r)) (i2 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>next tt pzb (nw::b::r)) isOr) (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 cell tt ws) isOr)) (beq (land pzb guard) guard)) (beq (lor base0 b.s0) m60))))
   (beq (land pz0 guard) guard)
abbrev x2 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E) (isOr:Bool) (a b:E) (pre mid post:List E):Bool :=
 b4 (Nat.sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (b4 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    b4 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    b4 (xor zlo zhi) fun zs1 =>
    b4 (lor (lor (lor (b6 pre) (b6 mid)) (b6 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:E->List E->Bool):Bool :=
      Bool.rec (motive:=fun _=>Bool) false (b4 (land zlo zs1) fun zs0=>b4 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (i1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>k nw r) (i2 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (e4 (d5 post)) fun m=>e0 pre m fun r=>k nw r) isOr) (Bool.rec (motive:=fun _=>Bool) (l7 tt ws) (l8 cell tt ws) isOr)
     c0 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (b4 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (b4 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))
      (b4 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Bool.rec (motive:=fun _=>Bool) (next tt pzab (nw::a::b::r)) (Bool.rec (motive:=fun _=>Bool) false (next tt pzab (nw::a::b::r)) (p7 m60 (nw::a::b::r))) (beq (Nat.succ (Nat.succ sz)) maxNext)) (beq (land pzab guard) guard)))))
   (beq (land pz0 guard) guard)
theorem Od (o m60 e d sz ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (zc:Nat.succ sz=d) :
  D5 o m60 e (shiftRight e 5) (Y ws) ls pz m ws (d5 ws)=true ->
   (f5 o m60 e true d sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub sz 1) d=true:=ble_eq.mpr (by change sz - 1 <= d;omega);have x:ble sz d=true:=ble_eq.mpr (by omega);have v:ble (Nat.succ sz) d=true:=ble_eq.mpr (by omega);have z1:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have z0:beq (Nat.succ sz) d=true:=beq_eq.mpr zc;have z:beq (Nat.succ (Nat.succ sz)) d=false:=by cases h:beq (Nat.succ (Nat.succ sz)) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have t:∀ (n:Bool) a b i j f,
   ws=i.reverse++a::(j.reverse++b::f) ->
   j6 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   x1 o m60 e pz m ws n a b i j f=true ->
   (j1 o m60 e true d sz ls pz ws a b a.s1 b.s1 (lor (b6 i) (b6 j)) (g7 i j f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b i j f q l h
  cases n <;> (
   simp only [x1,ac,↓reduceIte] at l h;rw [b3] at h;obtain ⟨zd,h⟩:=f7 h;rw [b3,b3,b3,b3,b3,c6,c6,c6,ad,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,l,zd,ag,y,x,v,z1,z0,z,
    ah,ai,aj,ak,al,an,
    k5,ao,k7,k8,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1;simp only [k5] at hb;rw [b3,b3] at h1
     (first | unfold i1 at h1 | unfold i2 at h1)
     simp only [b3,k3,i4] at h1;simp only [hf,ag,ac,↓reduceIte,ao,k7,k8,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f7 h2;simp only [k5] at hb;rw [b3] at h2;obtain ⟨zb,h2⟩:=f7 h2;rw [b3,b3] at h2;obtain ⟨r,h2⟩:=f7 h2;simp only [k5] at r;obtain ⟨p,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2
     (first | unfold i1 at h2 | unfold i2 at h2);simp only [b3,k3,i4] at h2
     simp only [hf,ag,ac,↓reduceIte,ao,k7,k8,ad]
     first
     | (have hd:=v4 m60 (g5 e false a b) a i j (d5 f);simp only [g5,ac,↓reduceIte,i4] at hd;rw [hd] at p)
     | (have hd:=v4 m60 (g5 e true a b) a i j (d5 f);simp only [g5,ac,↓reduceIte,i4] at hd;rw [hd] at p)
     left;left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨zb,hb⟩,r⟩,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f7 h3;simp only [k5] at hb;rw [b3] at h3;obtain ⟨za,h3⟩:=f7 h3;rw [b3,b3] at h3;obtain ⟨r,h3⟩:=f7 h3;simp only [k5] at r;obtain ⟨p,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3
     (first | unfold i1 at h3 | unfold i2 at h3);simp only [b3,k3,i4] at h3
     simp only [hf,ag,ac,↓reduceIte,ao,k7,k8,ad]
     first
     | (have hd:=v4 m60 (g5 e false a b) b i j (d5 f);simp only [g5,ac,↓reduceIte,i4] at hd;rw [hd] at p)
     | (have hd:=v4 m60 (g5 e true a b) b i j (d5 f);simp only [g5,ac,↓reduceIte,i4] at hd;rw [hd] at p)
     left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨za,hb⟩,r⟩,ae.mpr ⟨p,h3⟩⟩
   . obtain ⟨_,h4⟩:=f7 h4;rw [b3] at h4;obtain ⟨z2,h4⟩:=f7 h4;rw [b3] at h4;obtain ⟨u,h4⟩:=f7 h4;obtain ⟨hf,h4⟩:=f7 h4;rw [b3] at h4;(first | unfold i1 at h4 | unfold i2 at h4);simp only [b3,k3,i4] at h4;simp only [hf,ag,ac,↓reduceIte,ao,k7,k8,ad]
     first
     | (have hc:=(F0 (g5 e false a b) a b i j f).symm;simp only [g5,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     | (have hc:=(F0 (g5 e true a b) a b i j f).symm;simp only [g5,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     right;exact ae.mpr ⟨u,ae.mpr ⟨z2,h4⟩⟩)
 unfold D5
 exact J9 o m60 e d sz ls pz m ws _ _
  (fun a b i j f q l h=>t false a b i j f q l (by simpa only [x1,ac,↓reduceIte] using h))
  (fun a b i j f q l h=>t true a b i j f q l (by simpa only [x1,↓reduceIte] using h))
theorem Oc (o m60 e d ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E) :
  D4 o m60 e (shiftRight e 5) ls pz m ws (d5 ws)=true ->
   (f5 o m60 e true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub d 1) d=true:=ble_eq.mpr (by change d - 1 <= d;omega);have x:ble d d=true:=ble_eq.mpr (le_refl _);have v:ble (Nat.succ d) d=false:=by cases h:ble (Nat.succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have z0:beq d d=true:=beq_eq.mpr rfl;have z:beq (Nat.succ d) d=false:=by cases h:beq (Nat.succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have q:∀ (n:Bool) a b i j f,
   ws=i.reverse++a::(j.reverse++b::f) ->
   j6 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   x0 o m60 e pz m ws n a b i j f=true ->
   (j1 o m60 e true d d ls pz ws a b a.s1 b.s1 (lor (b6 i) (b6 j)) (g7 i j f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b i j f _ l h
  cases n <;> (
   simp only [x0,ac,↓reduceIte] at l h;rw [b3] at h;obtain ⟨za,h⟩:=f7 h;rw [b3,b3,b3,b3,b3,c6,c6,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,l,za,ag,y,x,v,z0,z,
    ah,ai,aj,ak,al,an,
    k5,ao,bc,k7,k8,ad]
   rcases h with h1 | h2 | h3
   . rw [b3] at h1;obtain ⟨hb,h1⟩:=f7 h1;simp only [k5] at hb;rw [b3] at h1;obtain ⟨t,h1⟩:=f7 h1;simp only [k5] at t;obtain ⟨u,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1
     (first | unfold i1 at h1 | unfold i2 at h1);simp only [b3,k3,i4] at h1
     simp only [hf,ag,ac,↓reduceIte,ao,bc,k7,k8,ad,Bool.or_false]
     first
     | (have hd:=B7 m60 (g5 e false a b) i j (d5 f);simp only [g5,ac,↓reduceIte,i4] at hd;rw [hd] at u)
     | (have hd:=B7 m60 (g5 e true a b) i j (d5 f);simp only [g5,ac,↓reduceIte,i4] at hd;rw [hd] at u)
     rw [c6] at t;left;left;exact ae.mpr ⟨ae.mpr ⟨hb,t⟩,ae.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f7 h2;rw [b3] at h2;obtain ⟨z2,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2;rw [b3] at h2;(first | unfold i1 at h2 | unfold i2 at h2);simp only [b3,k3,i4] at h2;simp only [hf,ag,ac,↓reduceIte,ao,bc,k7,k8,ad,Bool.or_false]
     first
     | (have hc:=(w4 (g5 e false a b) a i j f).symm;simp only [g5,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(w4 (g5 e true a b) a i j f).symm;simp only [g5,ac,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact ae.mpr ⟨z2,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f7 h3;rw [b3] at h3;obtain ⟨z1,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3;rw [b3] at h3;(first | unfold i1 at h3 | unfold i2 at h3);simp only [b3,k3,i4] at h3;simp only [hf,ag,ac,↓reduceIte,ao,bc,k7,k8,ad,Bool.or_false]
     first
     | (have hc:=(w4 (g5 e false a b) b i j f).symm;simp only [g5,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(w4 (g5 e true a b) b i j f).symm;simp only [g5,ac,↓reduceIte] at hc;rw [hc] at p)
     right;exact ae.mpr ⟨z1,ae.mpr ⟨p,h3⟩⟩)
 unfold D4
 exact J9 o m60 e d d ls pz m ws _ _
  (fun a b i j f r l h=>q false a b i j f r l (by simpa only [x0,ac,↓reduceIte] using h))
  (fun a b i j f r l h=>q true a b i j f r l (by simpa only [x0,↓reduceIte] using h))
theorem Oe (o m60 f d sz ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (hsz:Nat.succ sz < d) :
  D6 o m60 f (shiftRight f 5) ls pz (beq (Nat.succ (Nat.succ sz)) d) m ws (d5 ws)=true ->
   (f5 o m60 f true d sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (Nat.sub sz 1) d=true:=ble_eq.mpr (by change sz - 1 <= d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (Nat.succ sz) d=true:=ble_eq.mpr (by omega);have y:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have x:beq (Nat.succ sz) d=false:=by cases h:beq (Nat.succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (n:Bool) a b j l e,
   ws=j.reverse++a::(l.reverse++b::e) ->
   j6 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   x2 o m60 f d sz pz m ws n a b j l e=true ->
   (j1 o m60 f true d sz ls pz ws a b a.s1 b.s1 (lor (b6 j) (b6 l)) (g7 j l e) e n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j l e _ i h
  cases n <;> (
   simp only [x2,ac,↓reduceIte] at i h;rw [b3] at h;obtain ⟨z1,h⟩:=f7 h;rw [b3,b3,b3,b3,c6,c6,c6,ad,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,i,z1,ag,v,u,t,y,x,
    ah,ai,aj,ak,al,an,
    k5,ao,k7,k8,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1;simp only [k5] at hb;rw [b3,b3] at h1;(first | unfold i1 at h1 | unfold i2 at h1);simp only [b3,k3,i4] at h1;simp only [hf,ag,ac,↓reduceIte,ao,k7,k8,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f7 h2;simp only [k5] at hb;rw [b3] at h2;obtain ⟨z0,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2;rw [b3,b3] at h2;(first | unfold i1 at h2 | unfold i2 at h2);simp only [b3,k3,i4] at h2;simp only [hf,ag,ac,↓reduceIte,ao,k7,k8,ad];left;left;right;exact ae.mpr ⟨ae.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f7 h3;simp only [k5] at hb;rw [b3] at h3;obtain ⟨z,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3;rw [b3,b3] at h3;(first | unfold i1 at h3 | unfold i2 at h3);simp only [b3,k3,i4] at h3;simp only [hf,ag,ac,↓reduceIte,ao,k7,k8,ad];left;right;exact ae.mpr ⟨ae.mpr ⟨z,hb⟩,h3⟩
   . rw [b3] at h4;obtain ⟨r,h4⟩:=f7 h4;obtain ⟨hf,h4⟩:=f7 h4;rw [b3,b3] at h4;(first | unfold i1 at h4 | unfold i2 at h4);simp only [b3,k3,i4] at h4;simp only [hf,ag,ac,↓reduceIte,ao,k7,k8,ad];right;rw [af];refine ⟨r,?_⟩
     cases hc:beq (Nat.succ (Nat.succ sz)) d
     . simp only [hc,ac,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f7 h4;exact ae.mpr ⟨z2,h4⟩)
 unfold D6
 exact J9 o m60 f d sz ls pz m ws _ _
  (fun a b j l e q i h=>p false a b j l e q i (by simpa only [x2,ac,↓reduceIte] using h))
  (fun a b j l e q i h=>p true a b j l e q i (by simpa only [x2,↓reduceIte] using h))
theorem Of (i target m60 e nk:ℕ) (f:ℕ->ℕ->List E->Bool) (st0:V) :
  B3 i target m60 e (shiftRight e 5) nk f st0.ls st0.pz st0.ws=true ->
   (n0 target st0.ws||(n2 i m60 e nk st0).any (fun s=>f s.ls s.pz s.ws))=true:=by
 unfold B3 n2;simp only [b3,c6,T8,U0,p5,ad];intro h;rcases h with hg | d
 . exact Or.inl hg
 . right;obtain ⟨r,d⟩:=f7 d;have hle_all:j8 st0.ws <= Nat.succ (Nat.succ nk):=ble_eq.mp r
   cases j:beq (j8 st0.ws) (Nat.succ (Nat.succ nk))
   . rw [j] at d;simp only [j,↓reduceIte,ac,ao,ad];have hneT:j8 st0.ws≠Nat.succ (Nat.succ nk):=fun he=>by rw [beq_eq.mpr he] at j;cases j
     cases m:beq (j8 st0.ws) (Nat.succ nk)
     . rw [m] at d;have hne0:j8 st0.ws≠Nat.succ nk:=fun he=>by rw [beq_eq.mpr he] at m;cases m
       cases l:beq (Nat.succ (j8 st0.ws)) (Nat.succ nk)
       . rw [l] at d;rw [ad] at d;have hne1:Nat.succ (j8 st0.ws)≠Nat.succ nk:=fun he=>by rw [beq_eq.mpr he] at l;cases l
         have p:Nat.succ (j8 st0.ws) < Nat.succ nk:=by omega
         rcases d with hb | hu
         . left;exact Oe i m60 e (Nat.succ nk) (j8 st0.ws) st0.ls st0.pz f st0.ws p hb
         . right;have hu':=U4 i m60 e (Nat.succ nk) (j8 st0.ws) st0.ls st0.pz f st0.ws p st0.ws [];change B2 i m60 e st0.ls st0.pz (beq (Nat.succ (Nat.succ (j8 st0.ws))) (Nat.succ nk)) f st0.ws (d5 st0.ws) [] (b6 [])=true at hu;rw [hu'] at hu;exact hu
       . rw [l] at d;rw [ad] at d;have n:Nat.succ (j8 st0.ws)=Nat.succ nk:=beq_eq.mp l;rcases d with hb | hu
         . left;exact Od i m60 e (Nat.succ nk) (j8 st0.ws) st0.ls st0.pz f st0.ws n (by simpa [p5] using hb)
         . right;have hu':=U3 i m60 e (Nat.succ nk) (j8 st0.ws) st0.ls st0.pz f st0.ws n st0.ws [] rfl;rw [<- p5] at hu;change B1 i m60 e (Y st0.ws) st0.ls st0.pz f st0.ws (d5 st0.ws) [] (b6 [])=true at hu;rw [hu'] at hu;exact hu
     . rw [m] at d;rw [ad] at d;have o:j8 st0.ws=Nat.succ nk:=beq_eq.mp m;rcases d with hb | hu
       . left;rw [o];exact Oc i m60 e (Nat.succ nk) st0.ls st0.pz f st0.ws hb
       . right;rw [o];have hu':=U2 i m60 e (Nat.succ nk) st0.ls st0.pz f st0.ws st0.ws [] 0;change B0 i m60 e st0.ls st0.pz f st0.ws (d5 st0.ws) [] (Y [])=true at hu;rw [hu'] at hu;exact hu
   . rw [j] at d;obtain ⟨q,d⟩:=f7 d;simp only [j,q,↓reduceIte];rw [beq_eq.mp j];exact Ll i m60 e (Nat.succ nk) st0.ls st0.pz f st0.ws d
theorem z9 (e target f m60 d k:ℕ) (L:List V)
  (h1:L.all (fun s=>!n0 target s.ws)=true)
  (h2:(L.flatMap (n2 e m60 d (k+2))).all
   (fun s=>!a1 e target f m60 d (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!a1 e target f m60 d (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true] at h1 h2 ⊢;intro s hs
 have hg:n0 target s.ws=false:=by
  have:=h1 s hs;simp at this;exact this
 have l:∀ c ∈ n2 e m60 d (k+2) s,
   a1 e target f m60 d (k+2) c.ls c.pz c.ws=false:=by
  intro c hc;have:=h2 c (List.mem_flatMap.mpr ⟨s,hs,hc⟩);simp at this;exact this
 have i:a1 e target f m60 d (k+3) s.ls s.pz s.ws=false:=by
  cases h:a1 e target f m60 d (k+3) s.ls s.pz s.ws
  . rfl
  . exfalso;rw [S9] at h;have j:=Of e target m60 d (k+2) (a1 e target f m60 d (k+2)) s h;simp only [hg,al,List.any_eq_true] at j;obtain ⟨c,hc,m⟩:=j;rw [l c hc] at m;cases m
 simp [i]
def a8 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def b5 (m60 d e k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&ble l.length (k+1) &&
 beq (land (Nat.sub e (a8 l)) d) d &&
 beq (d0 (!beq l.length (k+1)) l) m60 &&
 (if beq l.length k then p7 m60 l else true)
end FastEval
section Soundness
def D0 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,c4 x l <= 1/\(c4 x l=1->P l)
structure e3 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=r7 pairs w.tt
 hhi:w.hi=r5 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:D0 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:D0 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m8 lanes.length^^^w.c
lemma p0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:e3 M pairs lanes w) :
  D0 w.c lanes.length (fun l=>h7 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,p4];have ⟨h,f⟩:=hw.ha.2 l hl;have ⟨e,d⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=M2 h e;refine ⟨h1,fun he=>(r9 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact Or.inl (f ha)
 . exact Or.inr (d hb)
lemma n3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:e3 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,aw,p3,q2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma m6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:e3 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,aw,p3,q2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma t5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:e3 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,aw,ap,aw,p3,q2]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Uf {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:e3 M pairs lanes a) (hb:e3 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  e3 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m8 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q1,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Py]
 . rw [ha.hhi,hb.hhi,Pm]
 . refine ⟨q5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [p4];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=M2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q1];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r8 ha.hb.1,fun l hl=>?_⟩;rw [t7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=G1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q1,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma cQ {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:e3 M pairs lanes a) (hb:e3 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  e3 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m8 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Wq]
 . rw [ha.hhi,hb.hhi,Wj]
 . refine ⟨r8 ha.ha.1,fun l hl=>?_⟩;rw [t7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=G1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q6,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [p4];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=M2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q6];rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,w7 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,w7 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Ug {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (i:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (d:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:e3 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  e3 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ar;intro r;have f:=congrArg (fun n=>n.testBit r) ha.sub;simp only [ap,aw] at f ⊢;revert f;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Pz (fun pq h=>(i pq h).1)]
 . rw [ha.hhi,Pn (fun pq h=>(i pq h).2)]
 . rw [ha.hs1];apply ar;intro r;simp only [aw]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply ar;intro r;simp only [ap,aw,au,p3,q2]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply ar;intro r;simp only [aw]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have e:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [C3 (d _ e),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have e:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [C3 (d _ e),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Na {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E} {pz:ℕ}
  (z0:∀ p ∈ lanes,p.1≠0)
  (ha:e3 M pairs lanes a) (hb:e3 M pairs lanes b)
  (n:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 <= c4 pz l)
  (v:∀ l < lanes.length,c4 pz l <= 62)
  (r:Bool) :
  (if r then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have o:∀ (w:E),e3 M pairs lanes w->∀ l < lanes.length,¬(c4 w.a l=1/\c4 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ R7 (Q9 _) (p0 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ R7 (Q9 _) (p0 hb).1;have x:a.c < 64^lanes.length:=(p0 ha).1;have hbc_lt:b.c < 64^lanes.length:=(p0 hb).1
 have j:=J0 lanes.length pz (a.c&&&b.c) n (r8 x) (fun l hl=>by
  rw [t7];have:=v l hl;have:=((p0 ha).2 l hl).1;have:=((p0 hb).2 l hl).1;have:=(G1 (by omega:c4 a.c l <= 1) (by omega:c4 b.c l <= 1)).1;omega)
 cases r <;> simp only [↓reduceIte,ac,j9,j0]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^lanes.length:=q5 (r8 ha.ha.1) (r8 hb.ha.1);have m:zc < 64^lanes.length:=q5 (q5 ha.ha.1 hb.ha.1) (r8 ha.hb.1)
   have e:∀ l < lanes.length,c4 d l <= 1/\c4 d l+c4 (a.c&&&b.c) l=c4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=o a ha l hl;have h6:=o b hb l hl;have u:=Mk h1 h2 h3 h4 h5 h6
    have t:c4 a.nc l=1^^^(c4 a.a l|||c4 a.b l):=by
     rw [ha.hnc,ha.hc,F8,E8 _ _ hl,p4]
    have s:c4 b.nc l=1^^^(c4 b.a l|||c4 b.b l):=by
     rw [hb.hnc,hb.hc,F8,E8 _ _ hl,p4]
    have z:c4 a.c l=c4 a.a l|||c4 a.b l:=by rw [ha.hc,p4]
    have y:c4 b.c l=c4 b.a l|||c4 b.b l:=by rw [hb.hc,p4]
    simpa [d,zc,p4,t7,t,s,z,y] using u
   have i:=m7 lanes.length pz d n q (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=m7 lanes.length (pz+(a.c&&&b.c)) zc j.1 m (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Q4 lanes.length _ _ i.1 h.1 (fun l hl=>by
    change c4 (pz - d) l=c4 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^lanes.length:=q5 (r8 ha.hb.1) (r8 hb.hb.1);have m:zc < 64^lanes.length:=q5 (r8 ha.ha.1) (q5 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,c4 d l <= 1/\c4 d l+c4 (a.c&&&b.c) l=c4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=o a ha l hl;have h6:=o b hb l hl;have u:=Mv h1 h2 h3 h4 h5 h6
    have t:c4 a.nc l=1^^^(c4 a.a l|||c4 a.b l):=by
     rw [ha.hnc,ha.hc,F8,E8 _ _ hl,p4]
    have s:c4 b.nc l=1^^^(c4 b.a l|||c4 b.b l):=by
     rw [hb.hnc,hb.hc,F8,E8 _ _ hl,p4]
    have z:c4 a.c l=c4 a.a l|||c4 a.b l:=by rw [ha.hc,p4]
    have y:c4 b.c l=c4 b.a l|||c4 b.b l:=by rw [hb.hc,p4]
    simpa [d,zc,p4,t7,t,s,z,y] using u
   have i:=m7 lanes.length pz d n q (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=m7 lanes.length (pz+(a.c&&&b.c)) zc j.1 m (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Q4 lanes.length _ _ i.1 h.1 (fun l hl=>by
    change c4 (pz - d) l=c4 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Kl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:e3 M pairs lanes a) (hb:e3 M pairs lanes b) (d:Bool) :
  ∀ l < lanes.length,
   let za:=if d then a.a&&&b.a else a.a|||b.a
   let zb:=if d then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c4 (a.c&&&b.c) l <= c4 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases d <;> simp only [↓reduceIte,ac,t7,p4]
 . exact Lc h1 h2 h3 h4
 . exact Lm h1 h2 h3 h4
lemma Ow (M p q a b z:ℕ) (hz:z ∈ e2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e2,bh,bg,bi] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Sc (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ i3 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [i3,bh,bi] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [aw,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma C7 (M p q a b z:ℕ) (hz:z ∈ e2 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e2,bh,bg,bi] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Nq (M p q a b z:ℕ) (hz:z ∈ e2 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e2,bh,bg,bi] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma x9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (f:∀ w ∈ ws,e3 M pairs lanes w)
  (h:k4 (e2 M) (i3 M) target zs (ws.map E.tt).toFinset) :
  d0 true ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [q0,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have d:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [d.2.1,d.2.2.2]
   obtain ⟨t,ht,hd⟩:=Kj (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    i (Ow M pairs[r].1 pairs[r].2) (Sc M pairs[r].1 pairs[r].2 d.1 d.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [m6 (f w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1;change w.s1.testBit r=true at e;rw [m6 (f w hw)] at e;simp [hr] at e
lemma w6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (l:(ws.map E.tt).Nodup)
  (i:∀ w ∈ ws,e3 M pairs lanes w)
  (h:k4 (e2 M) (i3 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  d0 false ws=2^pairs.length - 1:=by
 have d:=t6 h;rw [List.toFinset_card_of_nodup l,List.length_map,hc] at d;have f:zs.length=k:=by omega
 apply ar;intro r;rw [q0,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have j:=hp _ (List.getElem_mem hr);have m:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=J3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    m (C7 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup l,List.length_map,hc,f])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [n3 (i w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at e;rw [n3 (i w hw)] at e;simp [hr] at e
theorem I8 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),k4 (e2 M) (i3 M) target zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro s zj hc;rcases zj with ⟨s',⟨A,d,zl,zi,hs,rfl⟩,z0⟩;have t:z ∉ d:=fun hm=>zi (hs ▸ Finset.mem_union_right _ hm);have z1:=t6 z0;rw [Finset.card_insert_of_notMem t] at z1;rcases zl with ⟨a,b,zm,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':s=insert a (insert b d):=by rw [hs];ext x;simp
    by_cases l:a ∈ d\/b ∈ d
    . have hrc:d.card >= zs.length:=by
       rw [hs'] at hc;simp only [bf] at hc;rcases l with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=Finset.card_insert_le b d;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc;have:=Finset.card_insert_le a d;omega
      have j:(insert z d).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem t];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have n:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=J3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨n.2.1,n.2.2.2⟩ (C7 M pairs[r].1 pairs[r].2) z0 j
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases C7 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at l;obtain ⟨i,o⟩:=l
      have zk:s.card=d.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [zm,i]),Finset.card_insert_of_notMem o]
      have j:(insert z d).card=zs.length:=by
       rw [Finset.card_insert_of_notMem t];simp only [bf] at hc;omega
      obtain ⟨R',S',hR',hS',m,q⟩:=ih (insert z d) z0 j
      have zg:R'.erase z ⊆ d:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have zf:S'.erase z ⊆ d:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases za:z ∈ R'
      . have z2:z ∉ S':=Finset.disjoint_left.mp m za;have e:S' ⊆ d:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>z2 (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b zg),
         e.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu zb;rcases Finset.mem_insert.mp hu with rfl | ze
          . exact i (e zb)
          . rcases Finset.mem_insert.mp ze with rfl | zd
            . exact o (e zb)
            . exact Finset.disjoint_left.mp m (Finset.mem_erase.mp zd).2 zb
        . rcases q r hr with ⟨w,hw,y⟩ | ⟨w,hw,v⟩
          . by_cases p:w=z
            . subst p;rcases C7 M pairs[r].1 pairs[r].2 a b w hz y with h1 | h2
              . exact Or.inl ⟨a,by simp,h1⟩
              . exact Or.inl ⟨b,by simp,h2⟩
            . exact Or.inl ⟨w,by simp [p,hw],y⟩
          . exact Or.inr ⟨w,hw,v⟩
      . by_cases z2:z ∈ S'
        . have f:R' ⊆ d:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>za (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           f.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b zf),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu zc;rcases Finset.mem_insert.mp hu with rfl | ze
            . exact i (f zc)
            . rcases Finset.mem_insert.mp ze with rfl | zd
              . exact o (f zc)
              . exact Finset.disjoint_right.mp m (Finset.mem_erase.mp zd).2 zc
          . rcases q r hr with ⟨w,hw,y⟩ | ⟨w,hw,v⟩
            . exact Or.inl ⟨w,hw,y⟩
            . by_cases p:w=z
              . subst p;rcases Nq M pairs[r].1 pairs[r].2 a b w hz v with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [p,hw],v⟩
        . have f:R' ⊆ d:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>za (he ▸ hu));have e:S' ⊆ d:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>z2 (he ▸ hu));exact ⟨R',S',f.trans (fun u hu=>hs' ▸ by simp [hu]),e.trans (fun u hu=>hs' ▸ by simp [hu]),m,q⟩
  . have hs':s=insert a d:=by rw [hs];ext x;simp
    have i:a ∉ d:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [bf] at hc;omega
    have zk:s.card=d.card+1:=by rw [hs',Finset.card_insert_of_notMem i]
    have j:(insert z d).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem t];simp only [bf] at hc;omega
    have zh:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨d,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have n:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=J3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨n.2.1,n.2.2.2⟩ (C7 M pairs[r].1 pairs[r].2) z0 j
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩;rw [zh,aw,aw,n.1,n.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma P9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List E) (f:∀ w ∈ ws,e3 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map E.tt).toFinset) (hS:S ⊆ (ws.map E.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  p7 (2^pairs.length - 1) ws=true:=by
 rw [K5,af]
 set m60:=2^pairs.length - 1
 set once:=m60^^^h8 ws
 have y:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z0:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [j9,Nat.zero_testBit,h0]
  obtain ⟨r,d⟩:=z0;rw [ap,af] at d;have l:=d.2;rw [n3 (f w hw)] at l
  split_ifs at l with hr
  rw [af,Bool.not_eq_true'] at l;have i:w.s1.testBit r=true:=by rw [m6 (f w hw)];simp [hr,l.1,l.2]
  have j:(h8 ws).testBit r=false:=by
   have ho:=d.1;simp only [once,m60,aw,au,hr,decide_true] at ho
   cases hd:(h8 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,e,h⟩ | ⟨u,hu,e,h⟩
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [m6 (f w' hw')];simp [hr,e,h]
    have p:=F2 ws r j w hw w' hw' i hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [m6 (f w' hw')];simp [hr,e,h]
    have p:=F2 ws r j w hw w' hw' i hw'_s1;rw [<- p,l.1] at e;cases e
 have x:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z0:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [j9,Nat.zero_testBit,h0]
  obtain ⟨r,d⟩:=z0;rw [ap,af] at d;have m:=d.2;rw [t5 (f w hw)] at m
  split_ifs at m with hr
  rw [af,Bool.not_eq_true'] at m;have i:w.s1.testBit r=true:=by rw [m6 (f w hw)];simp [hr,m.1,m.2]
  have j:(h8 ws).testBit r=false:=by
   have ho:=d.1;simp only [once,m60,aw,au,hr,decide_true] at ho
   cases hd:(h8 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,e,h⟩ | ⟨u,hu,e,h⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [m6 (f w' hw')];simp [hr,e,h]
    have p:=F2 ws r j w hw w' hw' i hw'_s1;rw [<- p,m.1] at e;cases e
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [m6 (f w' hw')];simp [hr,e,h]
    have p:=F2 ws r j w hw w' hw' i hw'_s1;exact p ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw;unfold A8;rw [ad]
   by_cases h1:land once w.s0=0
   . exact Or.inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp q (y w hw h1) (x w hw h2)
 . rw [beq_eq];apply ar;intro r;rw [Lq,au]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true];rcases z r hr with ⟨u,hu,e,h⟩ | ⟨u,hu,e,h⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land once w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_left.mp q hu (x w hw o))
       unfold v8;simp only [s,↓reduceIte]
       by_cases t:beq (land once w.s0) 0=true
       . simp only [t,↓reduceIte];rw [m6 (f w hw)];simp [hr,e,h]
       . simp only [t,ac,↓reduceIte];rw [n3 (f w hw)];simp [hr,e,h]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land once w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold v8;simp only [t,↓reduceIte]
       by_cases s:beq (land once w.a0) 0=true
       . simp only [s,↓reduceIte];rw [m6 (f w hw)];simp [hr,e,h]
       . simp only [s,ac,↓reduceIte];rw [t5 (f w hw)];simp [hr,e,h]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(v8 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=List.any_eq_true.mp ha;unfold v8 at n
       split_ifs at n
       . rw [m6 (f w hw)] at n;simp [hr] at n
       . rw [t5 (f w hw)] at n;simp [hr] at n
       . rw [n3 (f w hw)] at n;simp [hr] at n
lemma J2 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (j:(ws.map E.tt).Nodup)
  (i:∀ w ∈ ws,e3 M pairs lanes w)
  (h:k4 (e2 M) (i3 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  p7 (2^pairs.length - 1) ws=true:=by
 have e:=t6 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at e
 by_cases htight:zs.length+1=k
 . have m:=w6 hp j i h (Nat.le_refl _) (by omega);refine P9 ws i (ws.map E.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have f:=congrArg (fun x=>x.testBit r) m;rw [q0,au] at f;simp only [hr,decide_true,List.any_eq_true] at f;obtain ⟨w,hw,d⟩:=f;change w.s0.testBit r=true at d;rw [n3 (i w hw)] at d;simp only [hr,↓reduceDIte,af,Bool.not_eq_true'] at d;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),d.1,d.2⟩
 . have n:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,l,o⟩ :=
    I8 hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,n])
   exact P9 ws i R S hR hS l o
lemma R3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {nw:E} {r:List E} (y:((nw::r).map E.tt).Nodup)
  (p:∀ w ∈ nw::r,e3 M pairs lanes w)
  (h:k4 (e2 M) (i3 M) target zs ((nw::r).map E.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (beq (lor (d0 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (d0 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have n:=t6 h;rw [List.toFinset_card_of_nodup y,List.length_map,hc] at n
 have q:∃ R S:Finset ℕ,R ⊆ ((nw::r).map E.tt).toFinset/\S ⊆ ((nw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z0:=w6 hp y p h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map E.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have o:=congrArg (fun x=>x.testBit i) z0;rw [q0,au] at o;simp only [hi,decide_true,List.any_eq_true] at o;obtain ⟨w,hw,m⟩:=o;change w.s0.testBit i=true at m;rw [n3 (p w hw)] at m;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at m;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact I8 hp zs _ h (by rw [List.toFinset_card_of_nodup y,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,z,v⟩:=q;have d:=p nw (by simp);have f:∀ w ∈ r,e3 M pairs lanes w:=fun w hw=>p w (by simp [hw])
 have t:∀ i,pairs.length <= i->(d0 true r).testBit i=false:=fun i hi=>by
  rw [q0];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [m6 (f w hw)];simp [show ¬ i < pairs.length by omega]
 rw [ad,beq_eq,beq_eq]
 by_cases s:nw.tt ∈ R
 . left;apply ar;intro i;rw [j0,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases v i hi with ⟨u,hu,l,j⟩ | ⟨u,hu,l,j⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | e
       . right;rw [n3 d];simp [hi,l,j]
       . left;rw [q0,List.any_eq_true];refine ⟨w,e,?_⟩;change w.s1.testBit i=true;rw [m6 (f w e)];simp [hi,l,j]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | e
       . exact absurd hu (Finset.disjoint_left.mp z s)
       . left;rw [q0,List.any_eq_true];refine ⟨w,e,?_⟩;change w.s1.testBit i=true;rw [m6 (f w e)];simp [hi,l,j]
   . simp only [hi,decide_false,t i (Nat.le_of_not_lt hi),al];rw [n3 d];simp [hi]
 . right;apply ar;intro i;rw [j0,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases v i hi with ⟨u,hu,l,j⟩ | ⟨u,hu,l,j⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | e
       . exact absurd hu s
       . left;rw [q0,List.any_eq_true];refine ⟨w,e,?_⟩;change w.s1.testBit i=true;rw [m6 (f w e)];simp [hi,l,j]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | e
       . right;rw [t5 d];simp [hi,l,j]
       . left;rw [q0,List.any_eq_true];refine ⟨w,e,?_⟩;change w.s1.testBit i=true;rw [m6 (f w e)];simp [hi,l,j]
   . simp only [hi,decide_false,t i (Nat.le_of_not_lt hi),al];rw [t5 d];simp [hi]
lemma R4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {nw kw:E} {r:List E} (z0:((nw::kw::r).map E.tt).Nodup)
  (s:∀ w ∈ nw::kw::r,e3 M pairs lanes w)
  (h:k4 (e2 M) (i3 M) target zs ((nw::kw::r).map E.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  u9 (2^pairs.length - 1) (d0 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have p:=t6 h;rw [List.toFinset_card_of_nodup z0,List.length_map,hc] at p
 have v:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map E.tt).toFinset/\S ⊆ ((nw::kw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=w6 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map E.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have t:=congrArg (fun x=>x.testBit i) z1;rw [q0,au] at t;simp only [hi,decide_true,List.any_eq_true] at t;obtain ⟨w,hw,l⟩:=t;change w.s0.testBit i=true at l;rw [n3 (s w hw)] at l;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at l;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),l.1,l.2⟩
  . exact I8 hp zs _ h (by rw [List.toFinset_card_of_nodup z0,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,j,za⟩:=v;have d:=s nw (by simp);have e:=s kw (by simp);have m:∀ w ∈ r,e3 M pairs lanes w:=fun w hw=>s w (by simp [hw])
 have z2:∀ i,pairs.length <= i->(d0 true r).testBit i=false:=fun i hi=>by
  rw [q0];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [m6 (m w hw)];simp [show ¬ i < pairs.length by omega]
 have f:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (d0 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zb zc zd ze;apply ar;intro i;rw [j0,j0,aq,aq,au]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,ad];rcases za i hi with ⟨u,hu,o,n⟩ | ⟨u,hu,o,n⟩
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zc rfl)
        . left;right;simp only [↓reduceIte,ac];rw [n3 d];simp [hi,o,n]
      . rcases List.mem_cons.mp hw' with rfl | q
        . cases b2;· exact absurd hu (ze rfl)
          . right;simp only [↓reduceIte,ac];rw [n3 e];simp [hi,o,n]
        . left;left;rw [q0,List.any_eq_true];refine ⟨w,q,?_⟩;change w.s1.testBit i=true;rw [m6 (m w q)];simp [hi,o,n]
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,ac];rw [t5 d];simp [hi,o,n]
        . exact absurd hu (zb rfl)
      . rcases List.mem_cons.mp hw' with rfl | q
        . cases b2;· right;simp only [↓reduceIte,ac];rw [t5 e];simp [hi,o,n]
          . exact absurd hu (zd rfl)
        . left;left;rw [q0,List.any_eq_true];refine ⟨w,q,?_⟩;change w.s1.testBit i=true;rw [m6 (m w q)];simp [hi,o,n]
  . simp only [hi,decide_false,z2 i (Nat.le_of_not_lt hi),al]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,ac]
    . rw [t5 d,t5 e];simp [hi]
    . rw [t5 d,n3 e];simp [hi]
    . rw [n3 d,t5 e];simp [hi]
    . rw [n3 d,n3 e];simp [hi]
 unfold u9;simp only [b3,c6,ad,beq_eq]
 by_cases y:nw.tt ∈ R <;> by_cases z:kw.tt ∈ R
 . left;exact f true true (fun _=>Finset.disjoint_left.mp j y) (by simp) (fun _=>Finset.disjoint_left.mp j z) (by simp)
 . right;left;exact f true false (fun _=>Finset.disjoint_left.mp j y) (by simp) (by simp) (fun _=>z)
 . right;right;left;exact f false true (by simp) (fun _=>y) (fun _=>Finset.disjoint_left.mp j z) (by simp)
 . right;right;right;exact f false false (by simp) (fun _=>y) (by simp) (fun _=>z)
lemma Q5 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (f:(ws.map E.tt).Nodup)
  (h:k4 (e2 M) (i3 M) target zs (ws.map E.tt).toFinset) (t:zs.length <= 1) :
  u2 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=F1 f h;simp [u2,c6,ha]
 | cons z zs =>
  have o:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [bf] at t;omega);subst o;rcases h with ⟨s',⟨A,e,r,j,hs,rfl⟩,i⟩;change insert z e={target} at i;have m:z ∉ e:=fun hm=>j (hs ▸ Finset.mem_union_right _ hm)
  have q:e=∅:=by
   have hc:=congrArg Finset.card i;rw [Finset.card_insert_of_notMem m,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
  subst q;have n:z=target:=Finset.singleton_injective (by simpa using i);subst n;rcases r with ⟨a,b,v,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
    have l:ws.length=2:=by
     rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup f,hs',Finset.card_pair v]
    match ws,l,hs' with
    | [x,y],_,hs' =>
     have d:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have p:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=d ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=d ▸ by simp
      simp only [bg,bi] at hx hy;have s:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp f).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) s | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [e2,bh,bg,bi] at hz;rcases p with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [u2,c6,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [u2,c6,ad,beq_eq,j9];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [u2,c6,ad,beq_eq,j0];right;rw [h1,h2,Nat.or_comm,<- he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=F1 f hs';simp only [i3,bh,bi] at hz
    have u:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
    simp [u2,c6,hx,u]
lemma Li {M target:ℕ} {zs:List ℕ} {ws:List E}
  (xa:(ws.map E.tt).Nodup) (zo:∀ w ∈ ws,w.tt&&&M=w.tt) (zz:target≠0) (zy:target≠M)
  (h:k4 (e2 M) (i3 M) target zs (ws.map E.tt).toFinset) (hle:zs.length <= 2) :
  y6 M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,aw,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,aq,aw] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length <= 1
 . have zq:=Q5 xa h h1
   cases ws with
   | nil=>simp [u2] at zq
   | cons a t =>
    cases t with
    | nil=>simpa [y6,u2] using zq
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [u2,c6,ad,beq_eq] at zq;simp only [y6,b3,c6,ad,beq_eq];rcases zq with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [u2] at zq
 . have zt:zs.length=2:=by omega
   have za:=t6 h;rw [List.toFinset_card_of_nodup xa,List.length_map,zt] at za
   match zs,zt with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,zl,xi,hs0,rfl⟩,⟨l5,⟨A2,zf,ze,xh,hs1,rfl⟩,xg⟩⟩;change insert z2 zf={target} at xg;have xo:z2 ∉ zf:=fun hm=>xh (hs1 ▸ Finset.mem_union_right _ hm)
    have xp:zf=∅:=by
     have hc:=congrArg Finset.card xg;rw [Finset.card_insert_of_notMem xo,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xp;have hz2g:z2=target:=Finset.singleton_injective (by simpa using xg);subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have zh:z1 ∉ rest1:=fun hm=>xi (hs0 ▸ Finset.mem_union_right _ hm)
    have zx:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     rcases zl with ⟨a,_,_,rfl,_⟩ | ⟨a,rfl,_⟩ <;>
      exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,za,zx with
    | [x],_,_ =>
     have zj:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     rcases zl with ⟨a,b,zv,rfl,s⟩ | ⟨a,rfl,s⟩
     . exfalso;have ha:a ∈ ({x.tt}:Finset ℕ):=zj ▸ Finset.mem_union_left _ (by simp);have hb:b ∈ ({x.tt}:Finset ℕ):=zj ▸ Finset.mem_union_left _ (by simp);simp only [bi] at ha hb;exact zv (ha.trans hb.symm)
     . have xf:x.tt=a:=by
        have ha:a ∈ ({x.tt}:Finset ℕ):=zj ▸ Finset.mem_union_left _ (by simp);exact (Finset.mem_singleton.mp ha).symm
       have d:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp s).1
       have zp:rest1 ⊆ {a}:=by
        intro u hu;have:u ∈ ({x.tt}:Finset ℕ):=zj ▸ Finset.mem_union_right _ hu;simpa [xf] using this
       rcases ze with ⟨u,v,o,rfl,i⟩ | ⟨u,rfl,i⟩
       . exfalso;have zn:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 zp;have hu:u=z1\/u=a:=by simpa using zn (by simp)
         have hv:v=z1\/v=a:=by simpa using zn (by simp)
         have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
           first | exact absurd rfl o | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
         have z0:=j a (xf ▸ zo x (by simp));simp only [e2,bh,bg,bi] at i;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . rcases i.1 with h | h
           . exact zz (h.trans (d ▸ z0.1))
           . exact zy (h.trans (d ▸ z0.2))
         . rcases i.1 with h | h
           . exact zz (h.trans (Nat.and_comm _ _ ▸ d ▸ z0.1))
           . exact zy (h.trans (Nat.or_comm _ _ ▸ d ▸ z0.2))
       . have z:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have l:target=M^^^z1:=by
          have:=Finset.mem_singleton.mp (Finset.mem_filter.mp i).1
          rwa [<- z] at this
         have xr:x.tt=target:=by rw [l,d,<- Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,xf]
         simp [y6,c6,xr]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp xa).1
     have xe:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [y6,b3,c6,ad,beq_eq,j9,j0,q9]
     have f:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- xe] at hu;simpa only [bg,bi] using hu
     rcases zl with ⟨a,b,zv,rfl,s⟩ | ⟨a,rfl,s⟩
     . have xc:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=f a (Finset.mem_union_left _ (by simp));have hb:=f b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl zv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have zi:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [e2,bh,bg,bi] at s;rcases xc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact s.1
        . rcases s.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       rcases ze with ⟨u,v,o,rfl,i⟩ | ⟨u,rfl,i⟩
       . have zb:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
         have zc:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases zb with rfl | rfl
          . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left o.symm;exact ⟨v,f v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left o;exact ⟨u,f u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,zg⟩:=zc;simp only [e2,bh,bg,bi] at i
         have zd:target=z1&&&w\/target=z1|||w:=by
          rcases zg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact i.1
          . rcases i.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         have e:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
           (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
          refine ⟨?_,?_,?_,?_⟩ <;> (apply ar;intro r;simp only [ap,aq];cases p.testBit r <;> cases q.testBit r <;> rfl)
         rcases zi with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zd with h | h
         . right;right;left;rw [h,(e x.tt y.tt).1]
         . left;rw [h,(e x.tt y.tt).2.1]
         . right;right;left;rw [h,Nat.and_comm x.tt y.tt,(e y.tt x.tt).1,Nat.and_comm]
         . right;left;rw [h,Nat.and_comm x.tt y.tt,(e y.tt x.tt).2.1]
         . left;rw [h,(e x.tt y.tt).2.2.1]
         . right;right;right;left;rw [h,(e x.tt y.tt).2.2.2]
         . right;left;rw [h,Nat.or_comm x.tt y.tt,(e y.tt x.tt).2.2.1]
         . right;right;right;left;rw [h,Nat.or_comm x.tt y.tt,(e y.tt x.tt).2.2.2,Nat.or_comm]
       . have z:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have l:z1=M^^^target:=by
          have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp i).1;rw [<- z] at h1;have:=congrArg (M^^^·) h1;simpa [<- Nat.xor_assoc] using this.symm
         rcases zi with he | he
         . right;right;right;right;left;exact he.symm.trans l
         . right;right;right;right;right;left;exact he.symm.trans l
     . have zw:a=x.tt\/a=y.tt:=f a (Finset.mem_union_left _ (by simp));have d:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp s).1;rcases ze with ⟨u,v,o,rfl,i⟩ | ⟨u,rfl,i⟩
       . have zb:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
         have zc:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases zb with rfl | rfl
          . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left o.symm;exact ⟨v,f v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left o;exact ⟨u,f u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,zg⟩:=zc;simp only [e2,bh,bg,bi] at i
         have zd:target=z1&&&w\/target=z1|||w:=by
          rcases zg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact i.1
          . rcases i.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         rcases zw with rfl | rfl <;> rcases hw with rfl | rfl
         . exfalso;have z0:=j x.tt (zo x (by simp));rcases zd with h | h
           . exact zz (h.trans (d ▸ z0.1))
           . exact zy (h.trans (d ▸ z0.2))
         . rcases zd with h | h
           . right;right;right;right;right;right;left;exact (d ▸ h).symm
           . right;right;right;right;right;right;right;left;exact (d ▸ h).symm
         . rcases zd with h | h
           . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (d ▸ h).symm
           . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (d ▸ h).symm
         . exfalso;have z0:=j y.tt (zo y (by simp));rcases zd with h | h
           . exact zz (h.trans (d ▸ z0.1))
           . exact zy (h.trans (d ▸ z0.2))
       . have z:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have l:target=M^^^z1:=by
          have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp i).1
          rwa [<- z] at h1
         have xq:a=target:=by rw [l,d,<- Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
         rcases zw with rfl | rfl
         . left;exact xq
         . right;left;exact xq
    | [x,y,w],_,_ =>
     have zr:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp xa;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have xd:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have zm:(A1 ∪ rest1).card=3:=by
      rw [<- xd,Finset.card_insert_of_notMem (by simp [zr.1,zr.2.1]),
        Finset.card_insert_of_notMem (by simp [zr.2.2]),Finset.card_singleton]
     rcases zl with ⟨a,b,zv,rfl,s⟩ | ⟨a,rfl,_⟩
     . rcases ze with ⟨u,v,o,rfl,i⟩ | ⟨u,rfl,_⟩
       . have zk:rest1.card=1:=by
          have xk:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair o]
          rw [Finset.card_insert_of_notMem zh] at xk;omega
         obtain ⟨c,xj⟩:=Finset.card_eq_one.mp zk;subst xj
         have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
          have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
          have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
          simp only [bg,bi] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
           first | exact absurd rfl o | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
         have zu:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
          rw [xd];ext q;simp only [Finset.mem_union,bg,bi];tauto
         have xn:a≠c:=by
          intro he;subst he;have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
          rw [this] at zm;have:=Finset.card_insert_le a {b};simp at this;omega
         have xm:b≠c:=by
          intro he;subst he;have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
          rw [this] at zm;have:=Finset.card_insert_le a {b};simp at this;omega
         have qz:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
                (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
                (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
          have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zu ▸ by simp
          have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zu ▸ by simp
          have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zu ▸ by simp
          simp only [bg,bi] at ha hb hc'
          rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
           first
           | exact absurd rfl zv
           | exact absurd rfl xn
           | exact absurd rfl xm
           | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
           | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
           | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
           | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
           | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
           | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         simp only [e2,bh,bg,bi] at s i
         have zd:target=z1&&&c\/target=z1|||c:=by
          rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact i.1
          . rcases i.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [y6,b3,c6,ad,beq_eq,j9,j0]
         have xb:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
           (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
           (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
          refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
           (apply ar;intro k;simp only [ap,aq];
            cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
         rcases qz with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
          rcases s.1 with rfl | rfl <;> rcases zd with h | h
         all_goals
          try (rw [Nat.and_comm y.tt x.tt] at h)
          try (rw [Nat.or_comm y.tt x.tt] at h)
          try (rw [Nat.and_comm w.tt x.tt] at h)
          try (rw [Nat.or_comm w.tt x.tt] at h)
          try (rw [Nat.and_comm w.tt y.tt] at h)
          try (rw [Nat.or_comm w.tt y.tt] at h)
          try (rw [(xb x.tt y.tt w.tt).2.2.1] at h)
          try (rw [(xb x.tt y.tt w.tt).2.2.2.1] at h)
          try (rw [(xb x.tt y.tt w.tt).2.2.2.2.1] at h)
          try (rw [(xb x.tt y.tt w.tt).2.2.2.2.2] at h)
          simp [<- h]
       . exfalso;have xl:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem zh] at xl;have hr0:rest1.card=0:=by omega
         have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
     . exfalso
       have zk:rest1.card <= 1:=by
        rcases ze with ⟨u,v,o,rfl,_⟩ | ⟨u,rfl,_⟩
        . have xk:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair o]
          rw [Finset.card_insert_of_notMem zh] at xk;omega
        . have xl:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
          rw [Finset.card_insert_of_notMem zh] at xl;omega
       have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
    | _::_::_::_::_,hc,_=>simp only [bf] at hc;omega
def i7 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>c4 w.c l).sum
lemma Kt {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (j:(ws.map E.tt).Nodup) (h:∀ w ∈ ws,e3 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  i7 ws l <= ((ws.map E.tt).toFinset.filter (fun t=>h7 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [i7]
 | cons w d ih =>
  have hnd':=List.nodup_cons.mp j;have e:=h w (by simp);have f:∀ x ∈ d,e3 M pairs lanes x:=fun x hx=>h x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 f;have ⟨hc1,m⟩:=(p0 e).2 l hl;simp only [i7,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have i:w.tt ∉ (d.map E.tt).toFinset.filter (fun t=>h7 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:h7 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem i];unfold i7 at iht;omega
  . have n:c4 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def t4 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  c4 pz l <= 62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   m3 (e2 M_l) (i3 M_l) u (avM_fn M_l) av /\
   (∀ w ∈ ws,k6 M_l av (w.tt&&&M_l)) /\
   c4 pz l+lb_l+i7 ws l=32+u+k
lemma C1 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (q:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ m0 (e2 p.1) (i3 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (z:(ws.map E.tt).Nodup) (v:∀ w ∈ ws,e3 M pairs lanes w)
  (i:t4 avM_fn lanes k pz ws)
  (x:k4 (e2 M) (i3 M) target zs (ws.map E.tt).toFinset) (hle:zs.length <= k) :
  pz&&&j4 lanes.length=j4 lanes.length:=by
 rw [z7 lanes.length pz i.1];intro l hl
 have r:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨d,n,j,hlb1,y⟩:=q _ r;obtain ⟨_,u,av,o,f,heq⟩:=i.2 l hl
 have h:∀ t ∈ (ws.map E.tt).toFinset,k6 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact f w hw
 obtain ⟨m,hm_le,s⟩:=Ka d n j zs (ws.map E.tt).toFinset av x h;have e:=R8 o s
 have hge_lb:(lanes.getD l (0,0)).2 <= u+m:=by
  by_contra hlt
  exact y (T0 e (by omega))
 have hfc:=Kt z v hl;omega
lemma Kq {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws l:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (e:List E) (c:V),
   (c ∈ j1 j m60 i d f sz ls pz ws a b (d7 d a) (d7 d b)
      (lor accCut (d0 d l1)) (g7 l (l1.reverse++acc) e) e false \/
    c ∈ j1 j m60 i d f sz ls pz ws a b (d7 d a) (d7 d b)
      (lor accCut (d0 d l1)) (g7 l (l1.reverse++acc) e) e true) ->
   c ∈ g9 j m60 i d f sz ls pz ws a (d7 d a) l (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,g9,List.mem_append,List.reverse_nil,x4,j0,Nat.or_zero] at hc ⊢;rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,g9,List.mem_append];right;apply ih (y::acc) (lor accCut (d7 d y)) e c;simpa [be,bd,n4,j0,Nat.or_assoc] using hc
lemma Kr {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 e:List E) (c:V),
   (c ∈ j1 i m60 h d f sz ls pz ws a b (d7 d a) (d7 d b)
      (lor (lor accCut (d0 d l0)) (d0 d l1)) (g7 (l0.reverse++acc) l1.reverse e) e false \/
    c ∈ j1 i m60 h d f sz ls pz ws a b (d7 d a) (d7 d b)
      (lor (lor accCut (d0 d l0)) (d0 d l1)) (g7 (l0.reverse++acc) l1.reverse e) e true) ->
   c ∈ f5 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [List.nil_append,f5,List.mem_append,List.reverse_nil,x4,j0,Nat.or_zero] at hc ⊢;left;exact Kq l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [List.cons_append,f5,List.mem_append];right;apply ih (y::acc) (lor accCut (d7 d y)) l1 e c;simpa [be,bd,n4,j0,Nat.or_assoc] using hc
lemma Md {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (e:List E) (c:V),
   c ∈ y4 i m60 h d f sz ls pz ws a (lor accCut (d0 d l0)) ((l0.reverse++acc).reverse++e) e ->
   c ∈ r3 i m60 h d f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,r3,List.mem_append,List.reverse_nil,x4,j0,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,r3,List.mem_append];right;apply ih (y::acc) (lor accCut (d7 d y)) e c;simpa [be,bd,n4,j0,Nat.or_assoc] using hc
lemma R9 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):i7 l1 l=i7 l2 l :=
 (hp.map _).sum_eq
lemma Kh {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k pz:ℕ} {ws r:List E} {a b nw:E} (m:Bool)
  (j:e3 M pairs lanes a) (n:e3 M pairs lanes b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zc:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zn:nw.tt ∈ e2 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (zd:t4 avM_fn lanes (k+1) pz ws)
  (zj:∀ l < lanes.length,32 <= c4 pz l)
  (z1 z0:Bool) :
  let z:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z1,z0 with
   | false,false=>z
   | true,false=>z - a.c
   | false,true=>z - b.c
   | true,true=>(z - a.c) - b.c
  let cws:=match z1,z0 with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  t4 avM_fn lanes k pz' cws /\
  (z < 64^lanes.length/\∀ l < lanes.length,c4 z l <= 62 /\
   c4 z l+c4 nw.c l=c4 pz l+c4 (a.c&&&b.c) l):=by
 have f:=p0 j;have h:=p0 n;have zl:a.c&&&b.c < 64^lanes.length:=r8 f.1
 have zm:nw.c < 64^lanes.length:=by
  rw [zc];cases m <;> simp only [↓reduceIte,ac]
  . exact q5 (q5 j.ha.1 n.ha.1) (r8 j.hb.1)
  . exact q5 (r8 j.ha.1) (q5 j.hb.1 n.hb.1)
 have y:∀ l < lanes.length,c4 nw.c l <= 1:=by
  intro l hl;rw [zc];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m <;> simp only [↓reduceIte,ac,t7,p4]
  . exact Ly h1 h2 h3 h4
  . exact Mj h1 h2 h3 h4
 have zf:∀ l < lanes.length,c4 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw [t7];have h1:=(f.2 l hl).1;have h2:=(h.2 l hl).1;exact (G1 h1 h2).1
 have zk:=J0 lanes.length pz (a.c&&&b.c) zd.1 zl (fun l hl=>by
  have:=(zd.2 l hl).1;have:=zf l hl;omega)
 have o:=m7 lanes.length (pz+(a.c&&&b.c)) nw.c zk.1 zm (fun l hl=>by
  rw [zk.2 l hl];have:=zj l hl;have:=y l hl;omega)
 have zy:=Kl j n m
 have d:∀ l < lanes.length,c4 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= c4 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c4 ((pz+(a.c&&&b.c)) - nw.c) l+c4 nw.c l=c4 pz l+c4 (a.c&&&b.c) l:=by
  intro l hl;rw [o.2 l hl,zk.2 l hl];have zs:=(zd.2 l hl).1;have h32:=zj l hl;have hcz:=y l hl;have hle_cz:c4 (a.c&&&b.c) l <= c4 nw.c l:=by rw [zc];exact zy l hl
  omega
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    m3 (e2 M_l) (i3 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),k6 M_l av' (w.tt&&&M_l)) /\
    c4 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+i7 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,av,zb,e,heq⟩:=zd.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have za:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp [hx])
  have hsum_ws:i7 ws l=c4 a.c l+c4 b.c l+i7 r l:=by
   rw [R9 v l];simp only [i7,List.map_cons,List.sum_cons];omega
  have hsum_nwr:i7 (nw::r) l=c4 nw.c l+i7 r l:=by
   simp only [i7,List.map_cons,List.sum_cons]
  have ⟨_,_,zi⟩:=d l hl;have zv:=(f.2 l hl).1;have zu:=(h.2 l hl).1
  by_cases t:c4 a.c l=0/\c4 b.c l=0
  . rcases Q2 av (e a q) (e b p) zn with z2 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,Q1 zb,?_,?_⟩
      . intro w hw;simp only [az] at hw;rcases hw with rfl | hwa | hwb | zh
        . exact z2
        . rw [hwa];exact e a q
        . rw [hwb];exact e b p
        . exact e w (za w zh)
      . have zw:c4 (a.c&&&b.c) l=0:=by rw [t7,t.1,t.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,Q6 zb ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [az] at hw;rcases hw with rfl | hwa | hwb | zh
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [hwa];rcases e a q with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [hwb];rcases e b p with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases e w (za w zh) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have zw:c4 (a.c&&&b.c) l=0:=by rw [t7,t.1,t.2];rfl
        omega
  . have zp:c4 a.c l=1\/c4 b.c l=1:=by omega
    have z2:k6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zp with zr | zq
     . rcases (r9 _ _).mp ((f.2 l hl).2 zr) with h0 | h1
       . rw [s];cases m <;> simp only [↓reduceIte,ac]
         . rw [q1,h0];left;simp
         . rw [q6,h0,Nat.zero_or];exact e b p
       . rw [s];cases m <;> simp only [↓reduceIte,ac]
         . rw [q1,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact e b p
         . rw [q6,h1,Nat.or_comm,w7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (r9 _ _).mp ((h.2 l hl).2 zq) with h0 | h1
       . rw [s];cases m <;> simp only [↓reduceIte,ac]
         . rw [q1,h0];left;simp
         . rw [q6,h0,Nat.or_zero];exact e a q
       . rw [s];cases m <;> simp only [↓reduceIte,ac]
         . rw [q1,h1,Nat.and_assoc,Nat.and_self];exact e a q
         . rw [q6,h1,w7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,zb,?_,?_⟩
    . intro w hw;simp only [az] at hw;rcases hw with rfl | hwa | hwb | zh
      . exact z2
      . rw [hwa];exact e a q
      . rw [hwb];exact e b p
      . exact e w (za w zh)
    . have hrel:=(Lx zv zu).2 zp;rw [t7] at zi;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z1 <;> cases z0
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [az] at hw ⊢;tauto),heq'⟩
 . have zt:=m7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zt.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;have zs:=(d l hl).1;have zx:=(d l hl).2.1;have zq:=(h.2 l hl).1;rw [zt.2 l hl];refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [az] at hw ⊢;tauto),?_⟩
   have zg:i7 (nw::b::r) l=c4 b.c l+i7 (nw::r) l:=by
    simp only [i7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [zg];omega
 . have ze:=m7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 f.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(f.2 l hl).1;omega)
   refine ⟨ze.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;have zs:=(d l hl).1;have zx:=(d l hl).2.1;have zr:=(f.2 l hl).1;rw [ze.2 l hl];refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [az] at hw ⊢;tauto),?_⟩
   have zg:i7 (nw::a::r) l=c4 a.c l+i7 (nw::r) l:=by
    simp only [i7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [zg];omega
 . have ze:=m7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 f.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(f.2 l hl).1;omega)
   have zo:=m7 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c ze.1 h.1
    (fun l hl=>by rw [ze.2 l hl];have:=(d l hl).2.1;have:=(f.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zo.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;have zs:=(d l hl).1;have zx:=(d l hl).2.1;have zr:=(f.2 l hl).1;have zq:=(h.2 l hl).1;rw [zo.2 l hl,ze.2 l hl];refine ⟨by omega,u',av',hr',hav',?_⟩
   have zg:i7 (nw::a::b::r) l=c4 a.c l+c4 b.c l+i7 (nw::r) l:=by
    simp only [i7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [zg];omega
lemma Ko {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (v:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (za:e3 M pairs lanes a)
  (z1:nw.tt=M^^^a.tt) (zb:nw.c=a.c)
  (z0:nw.tt ∈ i3 M a.tt)
  (t:ws.Perm (a::r))
  (m:t4 avM_fn lanes (k+1) pz ws)
  (i:∀ l < lanes.length,32 <= c4 pz l)
  (n:Bool) :
  let y:=pz - a.c
  let pz':=if n then y - a.c else y
  let cws:=if n then nw::a::r else nw::r
  t4 avM_fn lanes k pz' cws /\
  (y < 64^lanes.length/\∀ l < lanes.length,c4 y l <= 62/\c4 y l=c4 pz l - c4 a.c l):=by
 have f:=p0 za
 have d:=m7 lanes.length pz a.c m.1 f.1 (fun l hl=>by
  have:=i l hl;have:=(f.2 l hl).1;omega)
 have h:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    m3 (e2 M_l) (i3 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),k6 M_l av' (w.tt&&&M_l)) /\
    c4 (pz - a.c) l+lb_l+i7 (nw::r) l=32+u'+k:=by
  intro l hl
  have z2:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,s,e,heq⟩:=m.2 l hl;have j:a ∈ ws:=t.mem_iff.mpr (by simp);have q:∀ x ∈ r,x ∈ ws:=fun x hx=>t.mem_iff.mpr (by simp [hx])
  have hsum_ws:i7 ws l=c4 a.c l+i7 r l:=by
   rw [R9 t l];simp only [i7,List.map_cons,List.sum_cons]
  have hsum_nwr:i7 (nw::r) l=c4 a.c l+i7 r l:=by
   simp only [i7,List.map_cons,List.sum_cons,zb]
  have hca1:=(f.2 l hl).1;have zd:=i l hl;rw [d.2 l hl]
  by_cases hca0:c4 a.c l=0
  . rcases Q3 (v _ z2) av (e a j) z0 with o | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,Q1 s,?_,by omega⟩;intro w hw;simp only [az] at hw;rcases hw with rfl | hwa | z
      . exact o
      . rw [hwa];exact e a j
      . exact e w (q w z)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,Q7 s ha' hz',?_,by omega⟩;intro w hw;simp only [az] at hw;rcases hw with rfl | hwa | z
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [hwa];rcases e a j with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases e w (q w z) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':c4 a.c l=1:=by omega
    have o:k6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z1,C3 (v _ z2)];rcases (r9 _ _).mp ((f.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,s,?_,by omega⟩;intro w hw;simp only [az] at hw;rcases hw with rfl | hwa | z
    . exact o
    . rw [hwa];exact e a j
    . exact e w (q w z)
 refine ⟨?_,d.1,fun l hl=>⟨by rw [d.2 l hl];have:=(m.2 l hl).1;omega,d.2 l hl⟩⟩
 cases n <;> simp only [↓reduceIte,ac]
 . refine ⟨d.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=h l hl
   exact ⟨by rw [d.2 l hl];have:=(m.2 l hl).1;omega,u',av',hr',
    fun w hw=>hav' w (by simp only [az] at hw ⊢;tauto),heq'⟩
 . have zc:=m7 lanes.length (pz - a.c) a.c d.1 f.1
    (fun l hl=>by rw [d.2 l hl];have:=i l hl;have:=(f.2 l hl).1;omega)
   refine ⟨zc.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=h l hl;have h62:=(m.2 l hl).1;have zd:=i l hl;have hca:=(f.2 l hl).1;rw [zc.2 l hl,d.2 l hl];refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:i7 (nw::a::r) l=c4 a.c l+i7 (nw::r) l:=by
    simp only [i7,List.map_cons,List.sum_cons];omega
   rw [d.2 l hl] at heq';omega
lemma R0 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List E} {d e:ℕ}
  (f:∀ w ∈ ws,e3 M pairs lanes w)
  (hlo:∀ r,pairs.length <= r->d.testBit r=false)
  (hhi:∀ r,pairs.length <= r->e.testBit r=false)
  (h:lor (Y ws) (land d (xor d e))=2^pairs.length - 1) :
  lor (Y ws) (xor d e)=2^pairs.length - 1:=by
 apply ar;intro r;rw [j0,aq,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,ad];have hb:=congrArg (fun x=>x.testBit r) h;rw [j0,j9,aq,ap,au] at hb;simp only [hr,decide_true,ad,af] at hb;rcases hb with h1 | ⟨_,h2⟩
   . exact Or.inl h1
   . exact Or.inr h2
 . simp only [hr,decide_false]
   have h1:(Y ws).testBit r=false:=by
    rw [p5,q0];simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [n3 (f w hw)];simp [hr]
   have h2:(xor d e).testBit r=false:=by
    rw [q9,aw,hlo r (Nat.le_of_not_lt hr),hhi r (Nat.le_of_not_lt hr)];rfl
   rw [h1,h2];rfl
theorem Mg {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (e d sz ls pz:ℕ)
  (o:ℕ->ℕ->List E->Bool) (ws:List E)
  (zi:(ws.map E.tt).Nodup) (z:∀ w ∈ ws,e3 M pairs lanes w) (zh:Nat.succ sz=d) :
  (f5 M (2^pairs.length - 1) e true d sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   D5 M (2^pairs.length - 1) e (shiftRight e 5) (Y ws) ls pz o ws (d5 ws)=true:=by
 have za:ble (Nat.sub sz 1) d=true:=ble_eq.mpr (by change sz - 1 <= d;omega);have z2:ble sz d=true:=ble_eq.mpr (by omega);have z1:ble (Nat.succ sz) d=true:=ble_eq.mpr (by omega);have zd:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zc:beq (Nat.succ sz) d=true:=beq_eq.mpr zh;have zb:beq (Nat.succ (Nat.succ sz)) d=false:=by cases h:beq (Nat.succ (Nat.succ sz)) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have x:∀ (p:Bool) a b j l f,
   ws=j.reverse++a::(l.reverse++b::f) ->
   (j1 M (2^pairs.length - 1) e true d sz ls pz ws a b a.s1 b.s1 (lor (b6 j) (b6 l)) (g7 j l f) f p).any (fun s=>o s.ls s.pz s.ws)=true ->
   j6 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true /\
   x1 M (2^pairs.length - 1) e pz o ws p a b j l f=true:=by
  intro p a b j l f q h;have n:e3 M pairs lanes a:=z a (q ▸ by simp)
  have m:e3 M pairs lanes b:=z b (q ▸ by simp)
  cases p <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,za,z2,z1,zd,zc,zb,
    ah,ai,aj,ak,al,an,k5] at h
   first
   | (
    cases i:j6 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ah,↓reduceIte,bc,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only [i,t,ag,ah,ac,↓reduceIte,bc] at h
    cases hf:l7 (land a.tt b.tt) ws
    . simp only [i,t,hf,ag,ah,ac,↓reduceIte,bc] at h
    simp only [i,t,hf,ag,ac,↓reduceIte,ao,k7,k8,ad] at h)
   | (
    cases i:j6 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ah,↓reduceIte,bc,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only [i,t,ag,ah,ac,↓reduceIte,bc] at h
    cases hf:l8 M (lor a.tt b.tt) ws
    . simp only [i,t,hf,ag,ah,ac,↓reduceIte,bc] at h
    simp only [i,t,hf,ag,ac,↓reduceIte,ao,k7,k8,ad] at h)
   refine ⟨i,?_⟩;simp only [x1,ac,↓reduceIte];rw [b3];apply h9 t;rw [b3,b3,b3,b3,b3,c6,c6,c6,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k5] at hb;apply h9 hb;apply h9 hf;rw [b3,b3]
     (first | unfold i1 | unfold i2);simp only [b3,k3,i4];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ae.mp h2;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zg,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k5] at hb;apply h9 hb;rw [b3];apply h9 zg;rw [b3,b3];simp only [<- k5] at v;apply h9 v
     first
     | (have hd:=v4 (2^pairs.length - 1) (g5 e false a b) a j l (d5 f);simp only [g5,ac,↓reduceIte,i4] at hd;rw [<- hd] at u)
     | (have hd:=v4 (2^pairs.length - 1) (g5 e true a b) a j l (d5 f);simp only [g5,ac,↓reduceIte,i4] at hd;rw [<- hd] at u)
     apply h9 u;apply h9 hf;(first | unfold i1 | unfold i2);simp only [b3,k3,i4];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ae.mp h3;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zf,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k5] at hb;apply h9 hb;rw [b3];apply h9 zf;rw [b3,b3];simp only [<- k5] at v;apply h9 v
     first
     | (have hd:=v4 (2^pairs.length - 1) (g5 e false a b) b j l (d5 f);simp only [g5,ac,↓reduceIte,i4] at hd;rw [<- hd] at u)
     | (have hd:=v4 (2^pairs.length - 1) (g5 e true a b) b j l (d5 f);simp only [g5,ac,↓reduceIte,i4] at hd;rw [<- hd] at u)
     apply h9 u;apply h9 hf;(first | unfold i1 | unfold i2);simp only [b3,k3,i4];exact hn
   . right;right;right;obtain ⟨z0,h2'⟩:=ae.mp h4;obtain ⟨y,hn⟩:=ae.mp h2'
     first
     | (
      have hc:=(F0 (g5 e false a b) a b j l f).symm;simp only [g5,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (Y ws) (xor (land a.lo b.lo) (land a.hi b.hi))) (2^pairs.length - 1)=true :=
       beq_eq.mpr (R0 z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [j9,ap,n.hlo,m.hlo,p3,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [j9,ap,n.hhi,m.hhi,q2,hn',↓reduceDIte];rfl)
        (beq_eq.mp y))
      apply h9 ze)
     | (
      have hc:=(F0 (g5 e true a b) a b j l f).symm;simp only [g5,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (Y ws) (xor (lor a.lo b.lo) (lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       beq_eq.mpr (R0 z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [j0,aq,n.hlo,m.hlo,p3,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [j0,aq,n.hhi,m.hhi,q2,hn',↓reduceDIte];rfl)
        (beq_eq.mp y))
      apply h9 ze)
     rw [b3];apply h9 y;rw [b3];apply h9 z0;apply h9 hf;rw [b3];(first | unfold i1 | unfold i2);simp only [b3,k3,i4];exact hn)
 unfold D5
 exact J1 M (2^pairs.length - 1) e d sz ls pz o ws zi _ _
  (fun a b j l f q h=>by
   have ⟨hp,hd⟩:=x false a b j l f q h;exact ⟨hp,by simpa only [x1,ac,↓reduceIte] using hd⟩)
  (fun a b j l f q h=>by
   have ⟨hp,hd⟩:=x true a b j l f q h;exact ⟨hp,by simpa only [x1,↓reduceIte] using hd⟩)
theorem Mf (m m60 e d ls pz:ℕ) (n:ℕ->ℕ->List E->Bool) (ws:List E)
  (zb:(ws.map E.tt).Nodup) :
  (f5 m m60 e true d d ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   D4 m m60 e (shiftRight e 5) ls pz n ws (d5 ws)=true:=by
 have z:ble (Nat.sub d 1) d=true:=ble_eq.mpr (by change d - 1 <= d;omega);have y:ble d d=true:=ble_eq.mpr (le_refl _);have x:ble (Nat.succ d) d=false:=by cases h:ble (Nat.succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have z1:beq d d=true:=beq_eq.mpr rfl;have z0:beq (Nat.succ d) d=false:=by cases h:beq (Nat.succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have r:∀ (o:Bool) a b j l f,
   ws=j.reverse++a::(l.reverse++b::f) ->
   (j1 m m60 e true d d ls pz ws a b a.s1 b.s1 (lor (b6 j) (b6 l)) (g7 j l f) f o).any (fun s=>n s.ls s.pz s.ws)=true ->
   j6 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   x0 m m60 e pz n ws o a b j l f=true:=by
  intro o a b j l f _ h
  cases o <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,z,y,x,z1,z0,
    ah,ai,aj,ak,al,an,k5] at h
   first
   | (
    cases i:j6 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ah,↓reduceIte,bc,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only [i,p,ag,ah,ac,↓reduceIte,bc] at h
    cases hf:l7 (land a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,bc] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,bc,k7,k8,ad,Bool.or_false] at h)
   | (
    cases i:j6 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ah,↓reduceIte,bc,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only [i,p,ag,ah,ac,↓reduceIte,bc] at h
    cases hf:l8 m (lor a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,bc] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,bc,k7,k8,ad,Bool.or_false] at h)
   refine ⟨i,?_⟩;simp only [x0,ac,↓reduceIte];rw [b3];apply h9 p;rw [b3,b3,b3,b3,b3,c6,c6,ad,ad];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=ae.mp h1;obtain ⟨hb,u⟩:=ae.mp h1';obtain ⟨v,hn⟩:=ae.mp h2';rw [b3];simp only [<- k5] at hb;apply h9 hb;rw [b3];simp only [<- k5] at u;rw [<- c6] at u;apply h9 u
     first
     | (have hd:=B7 m60 (g5 e false a b) j l (d5 f);simp only [g5,ac,↓reduceIte,i4] at hd;rw [<- hd] at v)
     | (have hd:=B7 m60 (g5 e true a b) j l (d5 f);simp only [g5,ac,↓reduceIte,i4] at hd;rw [<- hd] at v)
     apply h9 v;apply h9 hf;(first | unfold i1 | unfold i2);simp only [b3,k3,i4];exact hn
   . right;left;obtain ⟨za,h2'⟩:=ae.mp h2;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(w4 (g5 e false a b) a j l f).symm;simp only [g5,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(w4 (g5 e true a b) a j l f).symm;simp only [g5,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply h9 q;rw [b3];apply h9 za;apply h9 hf;rw [b3]
     (first | unfold i1 | unfold i2);simp only [b3,k3,i4];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=ae.mp h3;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(w4 (g5 e false a b) b j l f).symm;simp only [g5,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(w4 (g5 e true a b) b j l f).symm;simp only [g5,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply h9 q;rw [b3];apply h9 z2;apply h9 hf;rw [b3]
     (first | unfold i1 | unfold i2);simp only [b3,k3,i4];exact hn)
 unfold D4
 exact J1 m m60 e d d ls pz n ws zb _ _
  (fun a b j l f t h=>by
   have ⟨hp,hd⟩:=r false a b j l f t h;exact ⟨hp,by simpa only [x0,ac,↓reduceIte] using hd⟩)
  (fun a b j l f t h=>by
   have ⟨hp,hd⟩:=r true a b j l f t h;exact ⟨hp,by simpa only [x0,↓reduceIte] using hd⟩)
theorem Mh (j m60 e d sz ls pz:ℕ) (n:ℕ->ℕ->List E->Bool) (ws:List E)
  (z2:(ws.map E.tt).Nodup) (hsz:Nat.succ sz < d) :
  (f5 j m60 e true d sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   D6 j m60 e (shiftRight e 5) ls pz (beq (Nat.succ (Nat.succ sz)) d) n ws (d5 ws)=true:=by
 have x:ble (Nat.sub sz 1) d=true:=ble_eq.mpr (by change sz - 1 <= d;omega);have v:ble sz d=true:=ble_eq.mpr (by omega);have u:ble (Nat.succ sz) d=true:=ble_eq.mpr (by omega);have z:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have y:beq (Nat.succ sz) d=false:=by cases h:beq (Nat.succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have q:∀ (o:Bool) a b l m i,
   ws=l.reverse++a::(m.reverse++b::i) ->
   (j1 j m60 e true d sz ls pz ws a b a.s1 b.s1 (lor (b6 l) (b6 m)) (g7 l m i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   j6 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   x2 j m60 e d sz pz n ws o a b l m i=true:=by
  intro o a b l m i _ h
  cases o <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,x,v,u,z,y,
    ah,ai,aj,ak,al,an,k5] at h
   first
   | (
    cases f:j6 ls a.tt b.tt (land a.tt b.tt)
    . simp only [f,ah,↓reduceIte,bc,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only [f,p,ag,ah,ac,↓reduceIte,bc] at h
    cases hf:l7 (land a.tt b.tt) ws
    . simp only [f,p,hf,ag,ah,ac,↓reduceIte,bc] at h
    simp only [f,p,hf,ag,ac,↓reduceIte,ao,k7,k8,ad] at h)
   | (
    cases f:j6 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [f,ah,↓reduceIte,bc,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only [f,p,ag,ah,ac,↓reduceIte,bc] at h
    cases hf:l8 j (lor a.tt b.tt) ws
    . simp only [f,p,hf,ag,ah,ac,↓reduceIte,bc] at h
    simp only [f,p,hf,ag,ac,↓reduceIte,ao,k7,k8,ad] at h)
   refine ⟨f,?_⟩;simp only [x2,ac,↓reduceIte];rw [b3];apply h9 p;rw [b3,b3,b3,b3,c6,c6,c6,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k5] at hb;apply h9 hb;apply h9 hf;rw [b3,b3]
     (first | unfold i1 | unfold i2);simp only [b3,k3,i4];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ae.mp h2;obtain ⟨z1,hb⟩:=ae.mp h1';simp only [<- k5] at hb;apply h9 hb;rw [b3];apply h9 z1;apply h9 hf;rw [b3,b3]
     (first | unfold i1 | unfold i2);simp only [b3,k3,i4];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ae.mp h3;obtain ⟨z0,hb⟩:=ae.mp h1';simp only [<- k5] at hb;apply h9 hb;rw [b3];apply h9 z0;apply h9 hf;rw [b3,b3]
     (first | unfold i1 | unfold i2);simp only [b3,k3,i4];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=ae.mp h4;rw [b3];apply h9 t;apply h9 hf;rw [b3,b3]
     (first | unfold i1 | unfold i2);simp only [b3,k3,i4]
     cases hc:beq (Nat.succ (Nat.succ sz)) d
     . simp only [hc,ac,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=ae.mp h2';exact h9 za hn)
 unfold D6
 exact J1 j m60 e d sz ls pz n ws z2 _ _
  (fun a b l m i r h=>by
   have ⟨hp,hd⟩:=q false a b l m i r h;exact ⟨hp,by simpa only [x2,ac,↓reduceIte] using hd⟩)
  (fun a b l m i r h=>by
   have ⟨hp,hd⟩:=q true a b l m i r h;exact ⟨hp,by simpa only [x2,↓reduceIte] using hd⟩)
theorem Mi {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (nk:ℕ)
  (e:ℕ->ℕ->List E->Bool) (st0:V)
  (m:(st0.ws.map E.tt).Nodup) (p:∀ w ∈ st0.ws,e3 M pairs lanes w)
  (r:st0.ws.length <= nk+2) :
  (n0 target st0.ws||(n2 M (2^pairs.length - 1) (j4 lanes.length) nk st0).any
   (fun s=>e s.ls s.pz s.ws))=true ->
   B3 M target (2^pairs.length - 1) (j4 lanes.length) (shiftRight (j4 lanes.length) 5) nk e st0.ls st0.pz st0.ws=true:=by
 have t:ble (j8 st0.ws) (Nat.succ (Nat.succ nk))=true:=by
  rw [y5];exact ble_eq.mpr r
 unfold B3 n2;simp only [b3,c6,c5,T8,U0,p5,t,↓reduceIte,ad];intro h;rcases h with hg | d
 . exact Or.inl hg
 . right
   cases f:beq (j8 st0.ws) (Nat.succ (Nat.succ nk))
   . simp only [f,↓reduceIte,ac,ao,ad] at d ⊢;have hneT:st0.ws.length≠nk+2:=fun he=>by rw [y5,beq_eq.mpr he] at f;cases f
     cases l:beq (j8 st0.ws) (Nat.succ nk)
     . simp only [l,↓reduceIte,ac];have hne0:st0.ws.length≠nk+1:=fun he=>by rw [y5,beq_eq.mpr he] at l;cases l
       cases j:beq (Nat.succ (j8 st0.ws)) (Nat.succ nk)
       . simp only [j,↓reduceIte,ac,ad];have hne1:Nat.succ st0.ws.length≠nk+1:=fun he=>by rw [y5,beq_eq.mpr he] at j;cases j
         have q:Nat.succ (j8 st0.ws) < Nat.succ nk:=by rw [y5];omega
         rcases d with hb | hu
         . left;exact Mh M (2^pairs.length - 1) (j4 lanes.length) (Nat.succ nk) (j8 st0.ws) st0.ls st0.pz e st0.ws m q hb
         . right;have hu':=U4 M (2^pairs.length - 1) (j4 lanes.length) (Nat.succ nk) (j8 st0.ws) st0.ls st0.pz e st0.ws q st0.ws [];change B2 M (2^pairs.length - 1) (j4 lanes.length) st0.ls st0.pz (beq (Nat.succ (Nat.succ (j8 st0.ws))) (Nat.succ nk)) e st0.ws (d5 st0.ws) [] (b6 [])=true;rw [hu'];exact hu
       . simp only [j,↓reduceIte,ad];have n:Nat.succ (j8 st0.ws)=Nat.succ nk:=beq_eq.mp j;rcases d with hb | hu
         . left;rw [<- p5];exact Mg (j4 lanes.length) (Nat.succ nk) (j8 st0.ws) st0.ls st0.pz e st0.ws m p n hb
         . right;have hu':=U3 M (2^pairs.length - 1) (j4 lanes.length) (Nat.succ nk) (j8 st0.ws) st0.ls st0.pz e st0.ws n st0.ws [] rfl;rw [<- p5];change B1 M (2^pairs.length - 1) (j4 lanes.length) (Y st0.ws) st0.ls st0.pz e st0.ws (d5 st0.ws) [] (b6 [])=true;rw [hu'];exact hu
     . simp only [l,↓reduceIte,ad];have o:j8 st0.ws=Nat.succ nk:=beq_eq.mp l;rcases d with hb | hu
       . left;rw [o] at hb;exact Mf M (2^pairs.length - 1) (j4 lanes.length) (Nat.succ nk) st0.ls st0.pz e st0.ws m hb
       . right;rw [o] at hu;have hu':=U2 M (2^pairs.length - 1) (j4 lanes.length) (Nat.succ nk) st0.ls st0.pz e st0.ws st0.ws [] 0;change B0 M (2^pairs.length - 1) (j4 lanes.length) st0.ls st0.pz e st0.ws (d5 st0.ws) [] (Y [])=true;rw [hu'];exact hu
   . simp only [f,↓reduceIte] at d ⊢
     cases hc:beq (d0 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at d
     . simp only [hc,↓reduceIte,ac] at d ⊢;rw [beq_eq.mp f] at d
       have hlo:∀ w ∈ st0.ws,land w.lo (2^pairs.length - 1)=w.lo:=fun w hw=>by
        apply ar;intro i;rw [j9,Nat.testBit_and,au]
        by_cases hi:i < pairs.length
        . simp [hi]
        . simp only [hi,decide_false,Bool.and_false];rw [(p w hw).hlo,p3];simp [hi]
       exact Kf M (2^pairs.length - 1) (j4 lanes.length) (Nat.succ nk) st0.ls st0.pz e st0.ws m hlo d
lemma Nl {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (xd:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ m0 (e2 p.1) (i3 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (xw:(ws.map E.tt).Nodup) (xv:∀ w ∈ ws,e3 M pairs lanes w)
  (xm:t4 avM_fn lanes (k+3) pz ws)
  (yz:q8 (e2 M) (i3 M) target ls zs (ws.map E.tt).toFinset)
  (ut:zs.length <= k+3) (vb:ws.map E.tt≠[target]) :
  ∃ c ∈ n2 M (2^pairs.length - 1) (j4 lanes.length) (k+2) ⟨ls,pz,ws⟩,
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,e3 M pairs lanes w) /\
    t4 avM_fn lanes (k+2) c.pz c.ws /\
    q8 (e2 M) (i3 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
 have uw:=x8 yz
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=F1 xw yz;exact absurd (by simp [hx]) vb
 | cons z zs' =>
  rcases yz with ⟨s',⟨A,f,va,xq,xl,hs,rfl⟩,xg⟩;have t:=x8 xg;have xo:z ∉ f:=fun hm=>xl (hs ▸ Finset.mem_union_right _ hm);have hle':zs'.length <= k+2:=by simp only [bf] at ut;omega
  have yk:=t6 t;rw [Finset.card_insert_of_notMem xo] at yk
  have xi:∀ l < lanes.length,32 <= c4 pz l :=
   (z7 lanes.length pz xm.1).mp (C1 xd xw xv xm uw ut)
  let m60:=2^pairs.length - 1;let gd:=j4 lanes.length
  have ze:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,e3 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ u8 m60 chkT chkS cls cpz cws:=by
   intro chkT chkS cls cpz cws hnc n y hT hS;unfold u8;cases chkT
   . simp only [ac,↓reduceIte]
     cases chkS
     . simp
     . have hd:=J2 hp hnc n (y ▸ t) hle' (hS rfl);simp [hd,m60]
   . have h0:=w6 hp hnc n (y ▸ t) hle' (hT rfl);simp [h0,m60]
  rcases va with ⟨a_tt,b_tt,ul,rfl,hz⟩ | ⟨a_tt,rfl,hz⟩
  . have xt:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));have uk:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨wa,ye,rfl⟩:=List.mem_map.mp xt;obtain ⟨wb,yd,rfl⟩:=List.mem_map.mp uk;have un:wa≠wb:=fun he=>ul (congrArg E.tt he)
    have go:∀ {d:Bool} {a b:E} {l0 l1 s:List E},
      ws=l0++(a::(l1++(b::s))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ e2 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,e3 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z f->d0 d cws=m60) ->
      ∃ c ∈ f5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,e3 M pairs lanes w) /\
        t4 avM_fn lanes (k+2) c.pz c.ws /\
        q8 (e2 M) (i3 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d a b l0 l1 s xa yv hz' yy uj;let r:=l0++l1++s
     have z1:ws.Perm (a::b::r):=by
      rw [xa];have p1:(l0++(a::(l1++(b::s)))).Perm (a::(l0++(l1++(b::s)))):=List.perm_middle
      have p2:(l0++(l1++(b::s))).Perm (b::(l0++l1++s)):=by
       simpa [bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=s))
      exact p1.trans (p2.cons a)
     have qz:((a::b::r).map E.tt).Nodup:=(z1.map E.tt).nodup_iff.mp xw;have xc:a.tt ∉ r.map E.tt:=fun hm=>(List.nodup_cons.mp qz).1 (List.mem_cons_of_mem _ hm);have yb:b.tt ∉ r.map E.tt:=(List.nodup_cons.mp (List.nodup_cons.mp qz).2).1;have zx:(r.map E.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp qz).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp qz).1 (by simp [he]);have ue:ws.length=r.length+2:=by simpa using z1.length_eq
     have zd:e3 M pairs lanes a:=xv a (z1.mem_iff.mpr (by simp));have zw:e3 M pairs lanes b:=xv b (z1.mem_iff.mpr (by simp));have zv:∀ w ∈ r,e3 M pairs lanes w:=fun w hw=>xv w (z1.mem_iff.mpr (by simp [hw]));have u:=Finset.mem_filter.mp hz'
     have ui:o3 M z ws=true :=
      R6 u.2.1 u.2.2 (fun hm=>xl (List.mem_toFinset.mpr hm))
     have ug:j6 ls a.tt b.tt z=true:=Qe ls a.tt b.tt z yy
     have uq:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [bg,bi] at u;rcases u.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zp⟩:=uq;let yj:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yo:=if e then a.hi|||b.hi else a.hi&&&b.hi;let xu:=yj^^^yo;let yi:=yj&&&xu;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let up:=xu^^^yi;let znc:=m8 lanes.length^^^zc;let nw:E:=⟨z,yj,yo,yi,xu,up,za,zb,zc,znc⟩
     have zl:e3 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,ac] at zp yj yo xu yi up za zb zc znc nw ⊢
      . subst zp;exact Uf zd zw
      . subst zp;exact cQ zd zw
     have zq:∀ v,v ∈ r.map E.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have ya:(ws.map E.tt).toFinset=insert a.tt (insert b.tt (r.map E.tt).toFinset):=by
       ext x;simp [(z1.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map E.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
       rw [<- ya,<- yv]
      simp only [bg,Finset.mem_union,bi,ay] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xc (h ▸ hv);have h2:v≠b.tt:=fun h=>yb (h ▸ hv);rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let m:Bool:=decide (a.tt ∈ f);let zn:Bool:=decide (b.tt ∈ f);let z0:=(pz+(a.c&&&b.c)) - nw.c;have xx:=Kh (nw:=nw) e zd zw zp rfl hz' z1 xm xi m zn;have zf:=xx.1;have zg:=xx.2.1
     have yc:∃ cws cpz,
       cws=(match m,zn with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match m,zn with | false,false=>z0 | true,false=>z0 - a.c | false,true=>z0 - b.c | true,true=>(z0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,e3 M pairs lanes w) /\
       (cws.map E.tt).toFinset=insert z f/\cws.length <= k+3:=by
      have zu:z ∉ r.map E.tt:=fun hm=>xo (zq z |>.mp hm).1;have xp:z≠a.tt:=fun he=>xl (yv ▸ by simp [he])
      have yr:z≠b.tt:=fun he=>xl (yv ▸ by simp [he])
      cases zt:m <;> cases ym:zn
      . have ha':a.tt ∉ f:=by simpa [m] using zt
        have hb':b.tt ∉ f:=by simpa [zn] using ym
        have o:((nw::r).map E.tt).Nodup:=List.nodup_cons.mpr ⟨zu,zx⟩
        have zi:((nw::r).map E.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,bg,ay,zq,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have q:(nw::r).length <= k+3:=by
         rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup o,zi,Finset.card_insert_of_notMem xo];omega
        exact ⟨nw::r,z0,rfl,rfl,o,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zl;exact zv w hw,zi,q⟩
      . have ha':a.tt ∉ f:=by simpa [m] using zt
        have hb':b.tt ∈ f:=by simpa [zn] using ym
        have o:((nw::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,yr,zu],List.nodup_cons.mpr ⟨yb,zx⟩⟩
        have zi:((nw::b::r).map E.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,bg,ay,zq,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have q:(nw::b::r).length <= k+3:=by
         rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup o,zi,Finset.card_insert_of_notMem xo];omega
        exact ⟨nw::b::r,z0 - b.c,rfl,rfl,o,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zl;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,q⟩
      . have ha':a.tt ∈ f:=by simpa [m] using zt
        have hb':b.tt ∉ f:=by simpa [zn] using ym
        have o:((nw::a::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xp,zu],List.nodup_cons.mpr ⟨xc,zx⟩⟩
        have zi:((nw::a::r).map E.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,bg,ay,zq,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have q:(nw::a::r).length <= k+3:=by
         rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup o,zi,Finset.card_insert_of_notMem xo];omega
        exact ⟨nw::a::r,z0 - a.c,rfl,rfl,o,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zl;rcases List.mem_cons.mp hw with rfl | hw;exact zd;exact zv w hw,zi,q⟩
      . have ha':a.tt ∈ f:=by simpa [m] using zt
        have hb':b.tt ∈ f:=by simpa [zn] using ym
        have o:((nw::a::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xp,yr,zu],List.nodup_cons.mpr ⟨by simp [hab',xc],List.nodup_cons.mpr ⟨yb,zx⟩⟩⟩
        have zi:((nw::a::b::r).map E.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,bg,ay,zq,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have q:(nw::a::b::r).length <= k+3:=by
         rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup o,zi,Finset.card_insert_of_notMem xo];omega
        exact ⟨nw::a::b::r,(z0 - a.c) - b.c,rfl,rfl,o,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zl;rcases List.mem_cons.mp hw with rfl | hw;exact zd;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,q⟩
     obtain ⟨cws,cpz,zo,zj,hnc,n,y,q⟩:=yc;have hstep_inv':t4 avM_fn lanes (k+2) cpz cws:=by rw [zo,zj];exact zf
     have z2:cpz&&&gd=gd:=C1 xd hnc n hstep_inv' (y ▸ t) hle'
     have xh:z0&&&gd=gd:=by
      rw [z7 lanes.length z0 zg];intro l hl;have yh:=(z7 lanes.length cpz hstep_inv'.1).mp z2 l hl
      have hsub_le:c4 cpz l <= c4 z0 l:=by
       rw [zj];have zm:=p0 zd;have xf:=p0 zw
       have um:∀ j < lanes.length,31 <= c4 z0 j:=by
        intro j hj;have hq:c4 z0 j+c4 nw.c j=c4 pz j+c4 (a.c&&&b.c) j:=(xx.2.2 j hj).2;have:=xi j hj;have:=(p0 zl).2 j hj |>.1;omega
       cases m <;> cases zn
       . exact le_refl _
       . rw [(m7 lanes.length z0 b.c zg xf.1 (fun j hj=>by
          have:=um j hj;have:=(xf.2 j hj).1;omega)).2 l hl];omega
       . rw [(m7 lanes.length z0 a.c zg zm.1 (fun j hj=>by
          have:=um j hj;have:=(zm.2 j hj).1;omega)).2 l hl];omega
       . have yw:=m7 lanes.length z0 a.c zg zm.1 (fun j hj=>by
          have:=um j hj;have:=(zm.2 j hj).1;omega)
         have uy:=m7 lanes.length (z0 - a.c) b.c yw.1 xf.1 (fun j hj=>by
          rw [yw.2 j hj];have:=um j hj;have:=(zm.2 j hj).1;have:=(xf.2 j hj).1;omega)
         rw [uy.2 l hl,yw.2 l hl];omega
      omega
     have xn:d0 d cws=m60:=uj cws hnc n y
     have zk:lor (lor (lor 0 (d0 d l0)) (d0 d l1)) (d0 d s)=d0 d r:=by
      simp [r,y0,Nat.or_assoc]
     have uo:⟨z,cpz,cws⟩ ∈ j1 M m60 gd d (k+3) ws.length ls pz ws a b (d7 d a) (d7 d b)
       (lor (lor 0 (d0 d l0)) (d0 d l1)) r s e:=by
      unfold j1
      have hpor':j6 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,ac] at zp ⊢ <;> simpa [j9,j0,<- zp] using ug
      have hfr':(if e then l8 M z ws else l7 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,ac]
       . exact Kg ui
       . exact Kn ui
      have uv:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(xd p hp).2.1 (by rw [h0,Nat.and_zero])
      have yx:(if e then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc)))=z0:=by
       have h1:=Na uv zd zw xm.1 xi (fun l hl=>(xm.2 l hl).1) e;simpa [z0,nw,zc,za,zb] using h1
      have xy:beq (land z0 gd) gd=true:=beq_eq.mpr xh;simp only [hpor',yx,xy,ag,ac,↓reduceIte]
      have xb:lor (lor (lor (lor 0 (d0 d l0)) (d0 d l1)) (d0 d s)) (if d then xu else yi) =
        d7 d nw|||d0 d r:=by
       rw [zk,j0,Nat.or_comm];cases d <;> rfl
      have xr:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:E)=nw:=by
       have ux:gd>>>5=m8 lanes.length:=Le lanes.length
       cases e <;> simp only [↓reduceIte,ac] at zp ⊢ <;> simp [nw,zp,yj,yo,xu,yi,up,za,zb,zc,znc,ux,j9,j0,q9]
      have ur:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zp]
      have yp:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have yq:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have yn:lor (lor (lor (lor 0 (d0 d l0)) (d0 d l1)) (d0 d s))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        d7 d nw|||d0 d r:=by
       cases e <;> simpa [yj,yo,xu,yi,j9,j0,q9] using xb
      rw [xr,ur,yn,zk,yq,yp];simp only [hfr',ag,ac,↓reduceIte,List.mem_append]
      cases zt:m <;> cases ym:zn <;> simp only [zt,ym] at zo zj
      . subst zo;subst zj;left;left;left;have zh:ble (Nat.sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1 <= k+3;simp at q;omega);have zr:beq (d7 d nw|||d0 d r) m60=true:=by simpa [beq_eq,n4] using xn
        have yt:(!(d&&beq ws.length (k+3))||(beq (lor (d0 d r) nw.s0) m60||beq (lor (d0 d r) nw.a0) m60))=true:=by
         cases xz:d&&beq ws.length (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,us⟩:=ae.mp xz;have hlen0':=beq_eq.mp us;exact R3 hp hnc n (y ▸ t) hle' (by simp;omega)
        simp only [zh,zr,yt,Bool.and_self,↓reduceIte]
        exact ze false (d&&beq ws.length (k+3)) z z0 (nw::r) hnc n y (by simp)
         (fun h=>by have xj:=beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zo;subst zj;left;right;have zh:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at q;omega);have zz:beq (land (Nat.sub z0 b.c) gd) gd=true:=beq_eq.mpr z2
        have zr:beq (lor (d7 d nw|||d0 d r) (d7 d b)) m60=true:=by
         rw [beq_eq,j0,<- xn,n4,n4];apply ar;intro i;simp only [aq]
         cases (d7 d nw).testBit i <;> cases (d0 d r).testBit i <;> cases (d7 d b).testBit i <;> rfl
        have ys:(!(d&&beq (Nat.succ ws.length) (k+3))||u9 m60 (d0 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases xz:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xs⟩:=ae.mp xz;have hlen1':=beq_eq.mp xs;exact R4 hp hnc n (y ▸ t) hle' (by simp;omega)
        simp only [zh,zz,zr,ys,Bool.or_true,Bool.and_self,↓reduceIte]
        exact ze (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (z0 - b.c) (nw::b::r) hnc n y
         (fun h=>by have xj:=beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xj:=beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zo;subst zj;left;left;right;have zh:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at q;omega);have zz:beq (land (Nat.sub z0 a.c) gd) gd=true:=beq_eq.mpr z2
        have zr:beq (lor (d7 d nw|||d0 d r) (d7 d a)) m60=true:=by
         rw [beq_eq,j0,<- xn,n4,n4];apply ar;intro i;simp only [aq]
         cases (d7 d nw).testBit i <;> cases (d0 d r).testBit i <;> cases (d7 d a).testBit i <;> rfl
        have ys:(!(d&&beq (Nat.succ ws.length) (k+3))||u9 m60 (d0 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases xz:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xs⟩:=ae.mp xz;have hlen1':=beq_eq.mp xs;exact R4 hp hnc n (y ▸ t) hle' (by simp;omega)
        simp only [zh,zz,zr,ys,Bool.or_true,Bool.and_self,↓reduceIte]
        exact ze (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (z0 - a.c) (nw::a::r) hnc n y
         (fun h=>by have xj:=beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xj:=beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zo;subst zj;right;have zh:ble (Nat.succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at q;omega);have zz:beq (land (Nat.sub (Nat.sub z0 a.c) b.c) gd) gd=true:=beq_eq.mpr z2;simp only [zh,zz,Bool.and_self,↓reduceIte]
        exact ze (d&&beq (Nat.succ ws.length) (k+3)) (d&&beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((z0 - a.c) - b.c) (nw::a::b::r) hnc n y
         (fun h=>by have xj:=beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xj:=beq_eq.mp (ae.mp h).2;simp;omega)
     have yl:⟨z,cpz,cws⟩ ∈ f5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yu:⟨z,cpz,cws⟩ ∈ f5 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::s)))) [] 0:=by
       apply Kr l0 [] 0 l1 s ⟨z,cpz,cws⟩;have uz:g7 (l0.reverse++[]) l1.reverse s=r:=by simp [g7,r]
       rw [uz]
       cases e
       . exact Or.inl uo
       . exact Or.inr uo
      rwa [<- xa] at yu
     exact ⟨⟨z,cpz,cws⟩,yl,zs',hle',hnc,n,hstep_inv',y ▸ xg⟩
    unfold n2;simp only [y5]
    split_ifs with yf hcut0
    . have hlen_t:ws.length=k+4:=beq_eq.mp yf
      have xe:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,e3 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z f->d0 false cws=m60:=by
       intro cws hnc n y
       have hwr:ws.length <= f.card+2:=by
        rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup xw,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
       have uu:cws.length=k+3:=by
        rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup hnc,y,Finset.card_insert_of_notMem xo];omega
       exact w6 hp hnc n (y ▸ t) hle' uu
      have zy:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases xq with h0 | hm | ub
       . exact Or.inl h0
       . simp only [bg,bi] at hm;rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr ub))
      obtain ⟨l0,l1,s,xa | xa⟩:=U1 ye yd un
      . exact go xa hs hz zy xe
      . exact go xa (by rw [hs,Finset.pair_comm]) (T6 M wa.tt wb.tt ▸ hz) (by tauto) xe
    . exfalso;have h0:=w6 hp xw xv uw ut (beq_eq.mp yf);simp [h0] at hcut0
    . have zy:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases xq with h0 | hm | ub
       . exact Or.inl h0
       . simp only [bg,bi] at hm;rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr ub))
      obtain ⟨l0,l1,s,xa | xa⟩:=U1 ye yd un
      . obtain ⟨c,hc,rest_ex⟩:=go xa hs hz zy (fun _ _ n y=>x9 hp n (y ▸ t));exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go xa (by rw [hs,Finset.pair_comm]) (T6 M wa.tt wb.tt ▸ hz) (by tauto)
         (fun _ _ n y=>x9 hp n (y ▸ t))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
  . have xt:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨a,uc,rfl⟩:=List.mem_map.mp xt;have u:=Finset.mem_filter.mp hz;have xk:z=M^^^a.tt:=Finset.mem_singleton.mp u.1
    have ud:ws.length <= k+3:=by
     rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup xw,hs];have:=Finset.card_union_le ({a.tt}:Finset ℕ) f;rw [Finset.card_singleton] at this;omega
    have ui:o3 M z ws=true :=
     R6 u.2.1 u.2.2 (fun hm=>xl (List.mem_toFinset.mpr hm))
    have uf:u3 ls a.tt z=true:=Ob ls a.tt z (by
     rcases xq with h0 | hm | ub
     . exact Or.inl h0
     . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
     . exact Or.inr (Or.inr ub))
    obtain ⟨l0,s,xa⟩:=List.append_of_mem uc;let r:=l0++s;have z1:ws.Perm (a::r):=by rw [xa];exact List.perm_middle
    have yg:((a::r).map E.tt).Nodup:=(z1.map E.tt).nodup_iff.mp xw;have xc:a.tt ∉ r.map E.tt:=(List.nodup_cons.mp yg).1;have zx:(r.map E.tt).Nodup:=(List.nodup_cons.mp yg).2;have ue:ws.length=r.length+1:=by simpa using z1.length_eq
    have zd:e3 M pairs lanes a:=xv a uc;have zv:∀ w ∈ r,e3 M pairs lanes w:=fun w hw=>xv w (z1.mem_iff.mpr (by simp [hw]));let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
    have zl:e3 M pairs lanes nw:=by
     subst xk;exact Ug (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xd p h).1) zd
    have zq:∀ v,v ∈ r.map E.tt<->v ∈ f/\v≠a.tt:=by
     intro v
     have ya:(ws.map E.tt).toFinset=insert a.tt (r.map E.tt).toFinset:=by
      ext x;simp [(z1.map E.tt).mem_iff]
     have he:v ∈ insert a.tt (r.map E.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- ya,<- hs]
     simp only [bg,Finset.mem_union,bi,ay] at he;constructor
     . intro hv;have uh:v≠a.tt:=fun h=>xc (h ▸ hv);rcases he.mp (Or.inr hv) with h1 | hr
       . exact absurd h1 uh
       . exact ⟨hr,uh⟩
     . rintro ⟨hv,uh⟩
       rcases he.mpr (Or.inr hv) with h1 | hr
       . exact absurd h1 uh
       . exact hr
    let m:Bool:=decide (a.tt ∈ f);have xx:=Ko (nw:=nw) (fun p h=>(xd p h).1) zd xk rfl hz z1 xm xi m;have zf:=xx.1;have zg:=xx.2.1;have zu:z ∉ r.map E.tt:=fun hm=>xo (zq z |>.mp hm).1;have xp:z≠a.tt:=fun he=>xl (hs ▸ by simp [he])
    let cws:=if m then nw::a::r else nw::r;let cpz:=if m then (pz - a.c) - a.c else pz - a.c
    have o:(cws.map E.tt).Nodup:=by
     cases zt:m <;> simp only [cws,zt,↓reduceIte,ac]
     . exact List.nodup_cons.mpr ⟨zu,zx⟩
     . exact List.nodup_cons.mpr ⟨by simp [nw,xp,zu],List.nodup_cons.mpr ⟨xc,zx⟩⟩
    have n:∀ w ∈ cws,e3 M pairs lanes w:=by
     cases zt:m <;> simp only [cws,zt,↓reduceIte,ac]
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact zl;exact zv w hw
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact zl;rcases List.mem_cons.mp hw with rfl | hw;exact zd;exact zv w hw
    have y:(cws.map E.tt).toFinset=insert z f:=by
     cases zt:m <;> simp only [cws,zt,↓reduceIte,ac]
     . have ha':a.tt ∉ f:=by simpa [m] using zt
       ext v;simp only [List.map_cons,List.toFinset_cons,bg,ay,zq,nw];constructor
       . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
       . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
     . have ha':a.tt ∈ f:=by simpa [m] using zt
       ext v;simp only [List.map_cons,List.toFinset_cons,bg,ay,zq,nw];constructor
       . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
       . rintro (rfl | hv);exact Or.inl rfl
         by_cases h1:v=a.tt
         . exact Or.inr (Or.inl h1)
         . exact Or.inr (Or.inr ⟨hv,h1⟩)
    have q:cws.length <= k+3:=by
     rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup o,y,Finset.card_insert_of_notMem xo];omega
    have z2:cpz&&&gd=gd:=C1 xd o n zf (y ▸ t) hle'
    have xh:(pz - a.c)&&&gd=gd:=by
     rw [z7 lanes.length (pz - a.c) zg];intro l hl;have yh:=(z7 lanes.length cpz zf.1).mp z2 l hl
     cases zt:m <;> simp only [cpz,zt,↓reduceIte,ac] at yh
     . exact yh
     . have zm:=p0 zd
       have yw:=m7 lanes.length (pz - a.c) a.c zg zm.1
        (fun j hj=>by rw [(xx.2.2 j hj).2];have:=xi j hj;have:=(zm.2 j hj).1;omega)
       rw [yw.2 l hl] at yh;omega
    have xn:d0 true cws=m60:=x9 hp n (y ▸ t)
    have zk:lor (lor 0 (d0 true l0)) (d0 true s)=d0 true r:=by
     simp [r,y0]
    have v1:⟨z,cpz,cws⟩ ∈ y4 M m60 gd true (k+3) ws.length ls pz ws a (lor 0 (d0 true l0)) r s:=by
     unfold y4;have hpor':u3 ls a.tt (xor M a.tt)=true:=by simpa [q9,<- xk] using uf
     have hpz0':beq (land (Nat.sub pz a.c) gd) gd=true:=beq_eq.mpr xh;have hfr':o3 M (xor M a.tt) ws=true:=by simpa [q9,<- xk] using ui
     simp only [hpor',ag,ac,↓reduceIte,hpz0',hfr',List.mem_append]
     have xr:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:E)=nw:=by
      simp [nw,xk,q9]
     have xb:lor (lor (lor 0 (d0 true l0)) (d0 true s)) a.s1=d7 true nw|||d0 true r:=by
      rw [zk,j0,Nat.or_comm];rfl
     rw [xr,xb,zk,show xor M a.tt=z from xk.symm]
     cases zt:m <;> simp only [cws,cpz,zt,↓reduceIte,ac] at o n y q z2 xn ⊢
     . left;have zh:ble ws.length (k+3)=true:=ble_eq.mpr ud;have zr:beq (d7 true nw|||d0 true r) m60=true:=by simpa [beq_eq,n4] using xn
       have yt:(!(true&&beq (Nat.succ ws.length) (k+3))||(beq (lor (d0 true r) a.a0) m60||beq (lor (d0 true r) a.s0) m60))=true:=by
        cases xz:beq (Nat.succ ws.length) (k+3)
        . simp
        . simp only [ai,ag,al];have xs:=beq_eq.mp xz;simpa [nw] using R3 hp o n (y ▸ t) hle' (by simp;omega)
       simp only [zh,zr,yt,Bool.or_true,Bool.and_self,↓reduceIte]
       exact ze (true&&beq ws.length (k+3)) (true&&beq (Nat.succ ws.length) (k+3)) z (pz - a.c) (nw::r) o n y
        (fun h=>by have xj:=beq_eq.mp (ae.mp h).2;simp;omega)
        (fun h=>by have xj:=beq_eq.mp (ae.mp h).2;simp;omega)
     . right;have zh:ble (Nat.succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at q;omega);have zz:beq (land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr z2;simp only [zh,zz,Bool.and_self,↓reduceIte]
       exact ze (true&&beq (Nat.succ ws.length) (k+3)) (true&&beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz - a.c) - a.c) (nw::a::r) o n y
        (fun h=>by have xj:=beq_eq.mp (ae.mp h).2;simp;omega)
        (fun h=>by have xj:=beq_eq.mp (ae.mp h).2;simp;omega)
    have ua:⟨z,cpz,cws⟩ ∈ r3 M m60 gd true (k+3) ws.length ls pz ws ws [] 0:=by
     have yu:⟨z,cpz,cws⟩ ∈ r3 M m60 gd true (k+3) ws.length ls pz ws (l0++(a::s)) [] 0:=by
      apply Md l0 [] 0 s ⟨z,cpz,cws⟩;simpa [r] using v1
     rwa [<- xa] at yu
    unfold n2;simp only [y5]
    have u1:beq ws.length (k+4)=false:=by
     cases hb:beq ws.length (k+4)
     . rfl
     . have:=beq_eq.mp hb;omega
    simp only [u1,ac,↓reduceIte];exact ⟨⟨z,cpz,cws⟩,List.mem_append_right _ ua,zs',hle',o,n,zf,y ▸ xg⟩
theorem Lw {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (s:target≠0) (r:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (m:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ m0 (e2 p.1) (i3 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,e3 M pairs lanes w) ->
   t4 avM_fn lanes k pz ws ->
   q8 (e2 M) (i3 M) target ls zs (ws.map E.tt).toFinset ->
   zs.length <= k ->
   a1 M target (M^^^target) (2^pairs.length - 1) (j4 lanes.length) k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro ls pz zs ws e _ _ d f;have q:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst q;obtain ⟨x,rfl,hx⟩:=F1 e d;simp [a1,A9,T2,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws e _ _ d f;unfold a1;rw [A9];exact Q5 e (x8 d) f
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws e i _ d f;unfold a1;rw [A9];exact Li e (fun w hw=>(i w hw).sub) s r (x8 d) f
   | succ k =>
    intro ls pz zs ws e i o d f;rw [S9]
    have h:ws.length <= k+4:=by
     have hc:=t6 (x8 d);rw [List.toFinset_card_of_nodup e,List.length_map] at hc;omega
    apply Mi (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (k+2)
     (a1 M target (M^^^target) (2^pairs.length - 1) (j4 lanes.length) (k+2)) ⟨ls,pz,ws⟩
     e i h
    rw [ad]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [T2,hg]
    . right;rw [List.any_eq_true];obtain ⟨c,hc,zs',hle',hnc,n,l,j⟩:=Nl hp m e i o d f hg;exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc n l j hle'⟩
def u4 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*u4 tt rest
def u5 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*u5 tt rest
lemma Kv (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  D0 (u4 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [u4],fun l hl=>by simp at hl⟩
 | cons p d ih =>
  unfold u4;have e:(if beq (land tt p.1) 0 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [bf,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [o2];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*u4 tt d) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [beq_eq,j9] using he
    | succ l =>
     rw [n9]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*u4 tt d)/64 =
       u4 tt d:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Kw (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  D0 (u5 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [u5],fun l hl=>by simp at hl⟩
 | cons p d ih =>
  unfold u5;have e:(if beq (land tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [bf,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [o2];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*u5 tt d) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [beq_eq,j9] using he
    | succ l =>
     rw [n9]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*u5 tt d)/64 =
       u5 tt d:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma T4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (o:∀ w ∈ ws,e3 M pairs lanes w) (h:ws.length <= 63) :
  a8 ws < 64^lanes.length /\
  ∀ l < lanes.length,c4 (a8 ws) l=i7 ws l/\i7 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [a8,i7,F9],by simp [i7]⟩⟩
 | cons w d ih =>
  have j:=o w (by simp);have m:∀ x ∈ d,e3 M pairs lanes x:=fun x hx=>o x (List.mem_cons_of_mem _ hx);have ⟨n,f⟩:=ih m (by simp only [bf] at h;omega);have e:=p0 j
  have i:=J0 lanes.length w.c (a8 d) e.1 n (fun l hl=>by
   have:=(e.2 l hl).1;have:=(f l hl).1;have:=(f l hl).2;simp only [bf] at h;omega)
  refine ⟨i.1,fun l hl=>?_⟩
  change c4 (w.c+a8 d) l=c4 w.c l+i7 d l /\
   c4 w.c l+i7 d l <= d.length+1
  rw [i.2 l hl,(f l hl).1];have:=(e.2 l hl).1;have:=(f l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def j3:ℕ:=36
def i0:ℕ:=68719476735
def k0:ℕ:=1894317730
lemma Ns:i0=2^j3 - 1:=by decide +kernel
lemma w9 (r:ℕ):i0.testBit r=decide (r < j3):=by
 rw [Ns,au]
def V7:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def dB (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def v9:List (List Bool):=V7.map dB
def J:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def O6 (M:ℕ):Finset ℕ:=(J.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def G0 (M k:ℕ):Prop:=¬ m0 (e2 M) (i3 M) (k0&&&M) k (O6 M)
def A7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M &&
 beq w.lo (r7 pairs w.tt)&&beq w.hi (r5 pairs w.tt) &&
 beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1) &&
 beq w.a0 (xor w.s1 w.s0) &&
 beq w.a (u4 w.tt lanes)&&beq w.b (u5 w.tt lanes) &&
 beq w.c (lor w.a w.b)&&beq w.nc (xor (m8 lanes.length) w.c)
def v0 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=r7 pairs w
 let hi:=r5 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=u4 w lanes
 let b:=u5 w lanes
 let c:=lor a b
 let nc:=xor (m8 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def q7:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then q7 xs acc else q7 xs (x::acc)
lemma T1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:A7 M pairs lanes w=true):e3 M pairs lanes w:=by
 unfold A7 at h;simp only [af,Bool.not_eq_true',beq_eq,j9,j0,q9] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨d,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Kv w.tt lanes
 . rw [hb];exact Kw w.tt lanes
def n1 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g8 (E:List (List Bool)) (i:ℕ):ℕ:=w3 (E.map fun w=>w.getD i false)
theorem Mm (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem t8 (E:List (List Bool)) (i r:ℕ) :
  (g8 E i).testBit r=(E.getD r []).getD i false:=by
 rw [g8,K8,Mm]
theorem M0 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem L9 {E:List (List Bool)} {r:ℕ} (h:E.length <= r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Mo {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (n1 w g).getD i false=w.getD i false:=by
 simp only [n1,List.getD_eq_getElem?_getD];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Mn {w:List Bool} {g:Gate} :
  (n1 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [n1,List.getD_eq_getElem?_getD]
theorem S7 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>n1 w g)).getD r []=if r < E.length then n1 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem M4 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g8 (E.map (fun w=>n1 w g)) i=g8 E i:=by
 apply ar;intro r;rw [t8,t8,S7]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Mo (by rw [hl _ (M0 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [L9 (Nat.le_of_not_lt h)]
theorem Nd {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L <= i):g8 E i=0:=by
 apply ar;intro r;rw [t8,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (M0 h)];exact hi)
 . rw [L9 (Nat.le_of_not_lt h)];rfl
theorem Ov {E:List (List Bool)} (hN:E.length=j3) (i r:ℕ) (hr:j3 <= r) :
  (g8 E i).testBit r=false:=by
 rw [t8,L9 (by omega)];rfl
lemma T7 {x:ℕ} (hx:∀ r,j3 <= r->x.testBit r=false):x&&&i0=x:=by
 apply ar;intro r;rw [ap,w9]
 by_cases h:r < j3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma V9 {x:ℕ} (hx:∀ r,j3 <= r->x.testBit r=false):x|||i0=i0:=by
 apply ar;intro r;rw [aq,w9]
 by_cases h:r < j3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def M5 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
theorem v7 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=j3) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < j3->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (j3 <= r->z.testBit r=false)) :
  g8 (E.map (fun w=>n1 w g)) L=z:=by
 apply ar;intro r;rw [t8,S7]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];have:=Mn (w:=E.getD r []) (g:=g);rw [hl _ (M0 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
theorem Ni {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=j3) (av:Finset ℕ) (d:∀ i,k6 i0 av (g8 E i))
  (g:Gate) (hg:M5 g) :
  ∃ z,(k6 i0 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e2 i0 a b) \/
    (∃ a ∈ av,z ∈ i3 i0 a)) /\
   g8 (E.map (fun w=>n1 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Ov hN;have n:∀ r,j3 <= r->i0.testBit r=false:=fun r hr=>by rw [w9];simp;omega
 have hmk':∀ r,r < j3->i0.testBit r=true:=fun r hr=>by rw [w9];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨i0,Or.inl (Or.inr (Or.inl rfl)),v7 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),v7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨i0,Or.inl (Or.inr (Or.inl rfl)),v7 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨g8 E i,Or.inl (d i),v7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [t8,GateOp.eval],hi i r⟩
  . refine ⟨g8 E i,Or.inl (d i),v7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [t8,GateOp.eval],hi i r⟩
  . refine ⟨i0^^^g8 E i,?_,v7 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases f:i0^^^g8 E i=0
        . exact Or.inl (Or.inl f)
        . by_cases e:i0^^^g8 E i=i0
          . exact Or.inl (Or.inr (Or.inl e))
          . exact Or.inr (Or.inr ⟨g8 E i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [aw,hmk' r hr,t8,GateOp.eval],
       fun hr=>by simp [aw,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨g8 E i&&&g8 E j,?_,v7 hl hN _ _ ?_⟩
    . by_cases f:g8 E i&&&g8 E j=0
      . exact Or.inl (Or.inl f)
      . by_cases e:g8 E i&&&g8 E j=i0
        . exact Or.inl (Or.inr (Or.inl e))
        . rcases d i with hi0 | hi1 | q
          . simp [hi0] at f
          . left;rw [hi1,Nat.and_comm,T7 (hi j)];exact d j
          . rcases d j with hj0 | hj1 | p
            . simp [hj0] at f
            . left;rw [hj1,T7 (hi i)];exact d i
            . by_cases he:g8 E i=g8 E j
              . left;rw [he,Nat.and_self];exact d j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t8,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨g8 E i|||g8 E j,?_,v7 hl hN _ _ ?_⟩
    . by_cases f:g8 E i|||g8 E j=0
      . exact Or.inl (Or.inl f)
      . by_cases e:g8 E i|||g8 E j=i0
        . exact Or.inl (Or.inr (Or.inl e))
        . rcases d i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact d j
          . rw [hi1,Nat.or_comm,V9 (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | p
            . left;rw [hj0,Nat.or_zero];exact d i
            . rw [hj1,V9 (hi i)] at e;exact absurd rfl e
            . by_cases he:g8 E i=g8 E j
              . left;rw [he,Nat.or_self];exact d j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t8,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨i0^^^g8 E i,?_,v7 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases f:i0^^^g8 E i=0
        . exact Or.inl (Or.inl f)
        . by_cases e:i0^^^g8 E i=i0
          . exact Or.inl (Or.inr (Or.inl e))
          . exact Or.inr (Or.inr ⟨g8 E i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [aw,hmk' r hr,t8,GateOp.eval],
       fun hr=>by simp [aw,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def D3 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>n1 w g)) E
theorem Nk (gs:List Gate) :
  ∀ E,D3 gs E=E.map (fun w=>gs.foldl n1 w):=by
 induction gs with
 | nil=>intro E;simp [D3]
 | cons g gs ih=>intro E;show D3 gs (E.map (fun w=>n1 w g))=_;rw [ih,List.map_map];rfl
theorem Og (gs:List Gate) (hg:∀ g ∈ gs,M5 g)
  (j:k0≠0) (h:k0≠i0) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=j3 ->
   (∀ i,k6 i0 av (g8 E i))->∀ o,g8 (D3 gs E) o=k0 ->
   m0 (e2 i0) (i3 i0) k0 gs.length av:=by
 induction gs with
 | nil =>
  intro L E av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 j
  . exact absurd h1 h
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN d o ho;obtain ⟨z,hz,e⟩:=Ni hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>n1 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,f,rfl⟩:=List.mem_map.mp hw;simp [n1,hl w0 f]
  have hN':(E.map (fun w=>n1 w g)).length=j3:=by simp [hN]
  rw [bf];rcases hz with hin | ⟨a,ha,b,hb,l,hz⟩ | ⟨a,ha,hz⟩
  . have hinv':∀ i,k6 i0 av (g8 (E.map (fun w=>n1 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [e];exact hin
     . rw [M4 hl g hi];exact d i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho)
  . have hinv':∀ i,k6 i0 (insert z av) (g8 (E.map (fun w=>n1 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [e];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [M4 hl g hi];rcases d i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,l,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
  . have hinv':∀ i,k6 i0 (insert z av) (g8 (E.map (fun w=>n1 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [e];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [M4 hl g hi];rcases d i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma cW:v9.length=j3:=by decide +kernel
lemma Aq:∀ w ∈ v9,w.length=12:=by decide +kernel
lemma J6:k0≠0/\k0≠i0/\k0&&&i0=k0:=by decide +kernel
lemma Pl:(List.range 12).all (fun i =>
 let x:=g8 v9 i
 beq x 0||beq x i0||(J.map (fun u=>land u i0)).contains x)=true:=by decide +kernel
lemma Pk:w3 (V7.map (fun p=>(1894317730:ℕ).testBit (6*p.1.val+p.2.val)))=k0:=by decide +kernel
def w8 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Lj (i j w k:Nat) :
  (w8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j;simp [w8]
 by_cases ki:k=i
 . subst k;simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [w8,if_pos h] using h
   . simp only [w8,if_neg h,aw,aq,
      Nat.testBit_two_pow_self,ak]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k;simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [w8,if_pos h] using h.symm
   . simp only [w8,if_neg h,aw,aq,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj];unfold w8
   split
   . rfl
   . simp [aw,aq,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def m1:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>w8 i j (m1 xs w)
def J8:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (J8 xs)
theorem B8 (xs:List (Nat×Nat)) (w k:Nat) :
  (m1 xs w).testBit k=w.testBit (J8 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Lj i j _ k).trans (ih _)
theorem Lg (xs:List (Nat×Nat)):Function.Injective (m1 xs):=by
 intro x y eq;apply ar;intro k;obtain ⟨j,rfl⟩:=(J8 xs).surjective k;simpa only [B8] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Lf (xs:List (Nat×Nat)) (a b:Nat) :
  m1 xs (a&&&b)=m1 xs a&&&m1 xs b:=by
 apply ar;intro j;simp only [B8,ap]
theorem Lo (xs:List (Nat×Nat)) (a b:Nat) :
  m1 xs (a|||b)=m1 xs a|||m1 xs b:=by
 apply ar;intro j;simp only [B8,aq]
theorem Lh (xs:List (Nat×Nat)) (a b:Nat) :
  m1 xs (a^^^b)=m1 xs a^^^m1 xs b:=by
 apply ar;intro j;simp only [B8,aw]
theorem Kx (xs:List (Nat×Nat)):m1 xs 0=0:=by
 apply ar;intro j;simp [B8]
theorem Ks (xs:List (Nat×Nat)) (m g:Nat) (k:Nat) (s:Finset Nat) :
  m0 (e2 m) (i3 m) g k s ->
  m0 (e2 (m1 xs m)) (i3 (m1 xs m))
   (m1 xs g) k (s.image (m1 xs)):=by
 let f:=m1 xs;have fi:Function.Injective f:=Lg xs;have z0:f 0=0:=Kx xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing s with
 | zero =>
  intro h;exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,d⟩ | ⟨a,ha,z,hz,d⟩)
  . exact Or.inl (ih s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (Lf xs a b))
      . rcases Finset.mem_singleton.mp h with rfl;exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Lo xs a b)))
    . simpa only [Finset.image_insert] using ih _ d
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl;exact Finset.mem_singleton.mpr (Lh xs m a)
    . simpa only [Finset.image_insert] using ih _ d
def m4 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def X (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ m0 (e2 M) (i3 M) (k0&&&M) k (m4 M A)
def A0:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::A0 xs (am/2) else A0 xs (am/2)
def B (am:ℕ):List ℕ:=A0 J am
theorem b8 {M k:ℕ} (h:X M J k):G0 M k:=h
theorem No {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):m4 M A ⊆ m4 M A':=by
 intro x hx;simp only [m4,bh,ay,ax] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem P8 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':X M A' k):X M A k :=
 fun hb=>h' (F6 hb (No h))
theorem c7 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':X M A' k):X M A k :=
 P8 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem S5 (L:List ℕ):∀ (am a:ℕ),a ∈ A0 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [A0] at ha
 | cons x xs ih =>
  intro am a ha;simp only [A0] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem b9 (am:ℕ) {M k:ℕ} (h:G0 M k):X M (B am) k :=
 P8 (fun a ha=>S5 J am a ha) h
def Z (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ m4 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ q8 (e2 M) (i3 M) (k0&&&M) 0 zs S
theorem p9 {M K:ℕ} {A:List ℕ} (h:Z M A K []) :
  X M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Lv hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
theorem e1 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have f:=hS hx;simp only [m4,bh,ay,ax] at f ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [ad,beq_iff_eq,List.contains_iff_mem] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def d4 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (land r M))
def a9 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=u0 M target (List.range j3)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (q7 raw []).map (v0 pairs lanes)
def v5 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)) (d:List E)
  (A:List ℕ):Bool :=
 let pairs:=u0 M target (List.range j3)
 beq (land M i0) M &&
 beq target (land k0 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (j4 lanes.length) &&
 beq h (t0 K lanes) &&
 ble K 18 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land k0 p.1) 0&&!beq (land k0 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (13+K)) &&
 decide (d.map E.tt).Nodup &&
 d.all (A7 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map E.tt).contains y) &&
 d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
theorem R2 {M target zc m60 f d K:ℕ} {lanes:List (ℕ×ℕ)} {z:List E}
  {A req:List ℕ}
  (zv:v5 M target zc m60 f d K lanes z A=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (xc:((z.sublists.filter (fun l=>d4 M req l&&b5 m60 f d K l)).map
   (fun l=>(⟨0,Nat.sub d (a8 l),l⟩:V))).all
   (fun s=>!a1 M target zc m60 f K s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 unfold v5 at zv
 simp only [af,Bool.not_eq_true',beq_eq,ble_eq,j9,q9,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zv
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zj,m⟩,xh⟩,xg⟩,zz⟩,zr⟩,zi⟩,xa⟩,hK13⟩,zk⟩,
  zm⟩,zl⟩,zf⟩,ze⟩:=zv
 have xr:target≠0:=fun he=>by simp [he] at xh
 have xq:target≠M:=fun he=>by simp [he] at xg
 let pairs:=u0 M target (List.range j3)
 have j:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=S0 M target (List.range j3)
 have o:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ m0 (e2 p.1) (i3 p.1) (target&&&p.1) (p.2 - 1) (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xp⟩,xo⟩,xj⟩,_⟩:=zk p hp
  have z2:target&&&p.1=k0&&&p.1:=by
   rw [m,Nat.and_assoc,Nat.and_comm M p.1,zg]
  refine ⟨zg,?_,?_,xj,?_⟩
  . rw [z2];intro he;simp [he] at xp
  . rw [z2];intro he;simp [he] at xo
  . rw [z2];exact hL p hp
 have y:∀ p ∈ lanes,1 <= p.2/\p.2 <= 13+K:=by
  intro p hp;have hc:=zk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S v xb xs xd;rw [<- m] at xd;let l:=z.filter (fun w=>decide (w.tt ∈ S));have qz:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have z0:(l.map E.tt).Nodup:=by
  have xi:(l.map E.tt).Sublist (z.map E.tt):=List.Sublist.map E.tt List.filter_sublist;exact zm.sublist xi
 have i:∀ w ∈ l,e3 M pairs lanes w:=fun w hw =>
  T1 (zl w (List.mem_filter.mp hw).1)
 have zu:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,ay,ax,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,ya⟩,rfl⟩;exact ya
  . intro xn;have zn:=xb xn;simp only [m4,bh,ay,ax] at zn;rcases zn with ⟨⟨u,zd,rfl⟩,xy,xx⟩;rcases zf u zd with (h0 | h1) | t
    . exact absurd h0 xy
    . exact absurd h1 xx
    . obtain ⟨w,xe,zo⟩:=List.mem_map.mp t;exact ⟨w,⟨xe,zo.symm ▸ xn⟩,zo⟩
 have hpor':q8 (e2 M) (i3 M) target 0 zs (l.map E.tt).toFinset:=zu ▸ xd;have htr':=x8 hpor'
 have zw:l.length <= K+1:=by
  have:=t6 htr';rw [List.toFinset_card_of_nodup z0,List.length_map] at this;omega
 have xm:=Q0 K lanes (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zq:=T4 i (by omega)
 have za:=m7 lanes.length (t0 K lanes) (a8 l) xm.1 zq.1 (fun idx e=>by
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=y _ t;rw [xm.2 idx e,(zq.2 idx e).1];have:=(zq.2 idx e).2;omega)
 have zh:t4 (fun M'=>m4 M' A) lanes K (d - a8 l) l:=by
  rw [xa];refine ⟨za.1,fun idx e=>?_⟩
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have yj:=o _ t;have hlb:=y _ t;rw [za.2 idx e,xm.2 idx e,(zq.2 idx e).1];have hsl:=(zq.2 idx e).2;refine ⟨by omega,0,m4 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zp:w ∈ z:=(List.mem_filter.mp hw).1;obtain ⟨u,zd,xf⟩:=List.mem_map.mp (ze w zp)
  have xz:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- xf,Nat.and_assoc,Nat.and_comm M _,yj.1]
  rw [xz]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xl:(d - a8 l)&&&f=f:=by
  rw [zi];exact C1 (avM_fn:=fun M'=>m4 M' A) o z0 i zh htr' v
 have yi:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=x9 j i htr';rw [hl,x4] at h1
    have zy:0 < pairs.length:=by
     have xu:∃ b < j3,M.testBit b=true/\target.testBit b=true:=by
      by_contra zb;push Not at zb
      apply xr;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < j3
      . by_cases z1:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (zb b hb' z1)
        . have xk:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [m,ap,xk,Bool.and_false]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zj;rw [ap,w9] at this;simp [hb'] at this;exact this
        rw [m,ap,z1,Bool.and_false]
     have xv:∃ b < j3,M.testBit b=true/\target.testBit b=false:=by
      by_contra zb;push Not at zb
      apply xq;apply ar;intro b
      by_cases hb':b < j3
      . by_cases z1:M.testBit b=true
        . have yb:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (zb b hb' z1)
           . rfl
          rw [yb,z1]
        . have xk:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [m,ap,xk,Bool.and_false]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zj;rw [ap,w9] at this;simp [hb'] at this;exact this
        rw [m,ap,z1,Bool.and_false]
     obtain ⟨p,xj,yg,yf⟩:=xu;obtain ⟨q,ye,yd,yc⟩:=xv
     have t:(p,q) ∈ pairs:=by
      simp only [pairs,J4,C5,List.mem_flatMap,ax,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨xj,yg,yf⟩,q,⟨ye,yd,yc⟩,rfl⟩
     exact List.length_pos_of_mem t
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zy) (by decide);omega
  . rfl
 have yh:b5 m60 f d K l=true:=by
  unfold b5;simp only [yi,ah,ai,af,ble_eq,beq_eq,j9];refine ⟨⟨⟨zw,xl⟩,?_⟩,?_⟩
  . rw [zr]
    cases xw:beq l.length (K+1)
    . simp only [ah];exact x9 j i htr'
    . simp only [ag];exact w6 j z0 i htr' v (beq_eq.mp xw)
  . split_ifs with h
    . rw [zr];exact J2 j z0 i htr' v h
    . rfl
 have zx:d4 M req l=true:=by
  simp only [d4,List.all_eq_true,j9,List.contains_iff_mem];intro r hr;have xt:=xs r hr;rw [<- zu] at xt;exact List.mem_toFinset.mp xt
 have zt:l ∈ z.sublists.filter (fun l=>d4 M req l&&b5 m60 f d K l) :=
  List.mem_filter.mpr ⟨qz,by simp [zx,yh]⟩
 have h1:=Lw (avM_fn:=fun M'=>m4 M' A) xr xq j o K 0
  (d - a8 l) zs l z0 i zh hpor' v
 rw [<- zz,<- zr,<- zi] at h1;have h2:=List.all_eq_true.mp xc ⟨0,Nat.sub d (a8 l),l⟩ (List.mem_map.mpr ⟨l,zt,rfl⟩);change !a1 M target zc m60 f K 0 (d - a8 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem Nm (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (hM:m1 xs M=M')
  (hT:m1 xs (k0&&&M)=k0&&&M')
  (hA:(m4 M A).image (m1 xs)=m4 M' A')
  (h:X M' A' k):X M A k:=by
 intro hb;have hb':=Ks xs M (k0&&&M) k (m4 M A) hb;rw [hM,hT,hA] at hb';exact h hb'
def t9 (M target d m60 e f K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=u0 M target (List.range j3)
 beq (land M i0) M &&
 beq target (land k0 M)&&!beq target 0&&!beq target M &&
 beq d (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq e (j4 lanes.length) &&
 beq f (t0 K lanes) &&
 ble K 18 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land k0 p.1) 0&&!beq (land k0 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (13+K))
theorem Ls (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)) (d:List E)
  (A:List ℕ) :
  v5 M target e m60 f h K lanes d A =
   (t9 M target e m60 f h K lanes &&
   decide (d.map E.tt).Nodup &&
   d.all (A7 M (u0 M target (List.range j3)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map E.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem S1:∀ (xs acc:List ℕ) (y:ℕ),y ∈ q7 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [q7]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc;rw [q7,if_pos hc,ih,az];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [q7,if_neg hc,ih,az,az]
    tauto
theorem Lt:∀ (xs acc:List ℕ),acc.Nodup->(q7 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [q7];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [q7,if_pos hc];exact ih acc h
  . rw [q7,if_neg hc];exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Db (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(v0 pairs lanes w).tt=w:=by simp [v0,A9]
theorem Nj (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (v0 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Db]
theorem T3 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (a9 M target lanes A).map E.tt =
   q7 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Nj _ _ _
theorem Nf {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  A7 M pairs lanes (v0 pairs lanes y)=true:=by
 unfold A7 v0;simp only [A9,hy,h0,h1,ah,Nat.beq_refl,an]
theorem S8 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ a9 M target lanes A) :
  ∃ x ∈ A,w=v0 (u0 M target (List.range j3)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [a9,ax] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(S1 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,ax,af,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem J7 {M target d m60 e f K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:t9 M target d m60 e f K lanes=true) :
  v5 M target d m60 e f K lanes (a9 M target lanes A) A=true:=by
 rw [Ls,h,ai];simp only [af,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [T3];exact Lt _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=S8 hw;exact Nf (by rw [j9,j9,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((a9 M target lanes A).map E.tt).contains (land x M))=true
   rw [T3]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply List.contains_iff_mem.mpr;apply (S1 _ _ _).mpr;left;simp only [List.mem_filter,ax,af,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=S8 hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,(Db _ _ _).symm⟩)
def G4:List E->ℕ->List E
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::G4 ws (m/2) else G4 ws (m/2)
theorem T5 {α:Type} {l1 l2:List α} {p:α->Bool}
 (d:l1=l2) (h:l2.all p=true):l1.all p=true:=d ▸ h
def b7 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let d:=b7 M req ws
  if req.any (fun r=>land r M==w.tt) then
   d.map (w::·)
  else
   d++d.map (w::·)
theorem Kk {M:ℕ} {req:List ℕ} {I l:List E}
  (m:List.Sublist l I) (e:(I.map E.tt).Nodup)
  (f:∀ r ∈ req,land r M ∈ I.map E.tt->land r M ∈ l.map E.tt) :
  l ∈ b7 M req I:=by
 induction m with
 | slnil=>simp [b7]
 | @cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at e
  have j:req.any (fun r=>land r M==w.tt)=false:=by
   rw [List.any_eq_false];intro r hr p;have o:land r M=w.tt:=beq_iff_eq.mp p;have d:w.tt ∈ l.map E.tt:=o ▸ f r hr (by rw [o];exact List.mem_cons_self);exact e.1 ((hsub'.map E.tt).subset d)
  simp only [b7,j,ac,↓reduceIte];exact List.mem_append_left _ (ih e.2 (fun r hr i=>f r hr (List.mem_cons_of_mem _ i)))
 | @cons_cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at e
  have n:l ∈ b7 M req ws:=ih e.2 (fun r hr i=>by
   have q:land r M≠w.tt:=fun h=>e.1 (h ▸ i);have d:=f r hr (List.mem_cons_of_mem _ i);simp only [List.map_cons,az] at d;exact d.resolve_left q)
  simp only [b7]
  split
  . exact List.mem_map_of_mem n
  . exact List.mem_append_right _ (List.mem_map_of_mem n)
theorem d9 {M target i m60 e f K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (o:t9 M target i m60 e f K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (h:(((b7 M req (a9 M target lanes A)).filter
   (fun l=>d4 M req l&&b5 m60 e f K l)).map
   (fun l=>(⟨0,Nat.sub f (a8 l),l⟩:V))).all
   (fun s=>!a1 M target i m60 e K s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 have d:=J7 (A:=A) o;apply R2 d hL;rw [List.all_eq_true];intro s hs;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs;rw [List.mem_filter,List.mem_sublists,af] at hl;obtain ⟨m,j,q⟩:=hl
 have t:((a9 M target lanes A).map E.tt).Nodup:=by
  unfold v5 at d;simp only [af,decide_eq_true_eq] at d;exact d.1.1.1.2
 have hreq':∀ r ∈ req,land r M ∈ (a9 M target lanes A).map E.tt->land r M ∈ l.map E.tt:=by
  simp only [d4,List.all_eq_true,List.contains_iff_mem] at j;exact fun r hr _=>j r hr
 have n:l ∈ b7 M req (a9 M target lanes A):=Kk m t hreq';rw [List.all_eq_true] at h;exact h _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨n,(af _ _).mpr ⟨j,q⟩⟩))
theorem c8 {M target f m60 d e K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (i:t9 M target f m60 d e K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (h:(((b7 M [] (a9 M target lanes A)).filter
   (b5 m60 d e K)).map
   (fun l=>(⟨0,Nat.sub e (a8 l),l⟩:V))).all
   (fun s=>!a1 M target f m60 d K s.ls s.pz s.ws)=true) :
  X M A K:=by
 refine p9 (d9 (req:=[]) i hL ?_);simpa [d4] using h
theorem H {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Np ha hl
theorem Ml {M target xb m60 i j K:ℕ} {lanes:List (ℕ×ℕ)} {v:List E}
  {A req:List ℕ}
  (zp:v5 M target xb m60 i j K lanes v A=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>d4 M req l&&b5 m60 i j K l),
   ∀ zs:List ℕ,zs.length <= K->¬ q8 (e2 M) (i3 M) target 0 zs (l.map E.tt).toFinset) :
  Z M A K req:=by
 unfold v5 at zp
 simp only [af,Bool.not_eq_true',beq_eq,ble_eq,j9,q9,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,f⟩,xf⟩,xe⟩,hngoal⟩,xa⟩,zw⟩,zx⟩,hK13⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have xz:target≠0:=fun he=>by simp [he] at xf
 have xy:target≠M:=fun he=>by simp [he] at xe
 let pairs:=u0 M target (List.range j3)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=S0 M target (List.range j3)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ m0 (e2 p.1) (i3 p.1) (target&&&p.1) (p.2 - 1) (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,xn⟩,xm⟩,xh⟩,_⟩:=zg p hp
  have z0:target&&&p.1=k0&&&p.1:=by
   rw [f,Nat.and_assoc,Nat.and_comm M p.1,ze]
  refine ⟨ze,?_,?_,xh,?_⟩
  . rw [z0];intro he;simp [he] at xn
  . rw [z0];intro he;simp [he] at xm
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1 <= p.2/\p.2 <= 13+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy xo qz;rw [<- f] at qz;let l:=v.filter (fun w=>decide (w.tt ∈ S));have zu:l ∈ v.sublists:=List.mem_sublists.mpr List.filter_sublist
 have z1:(l.map E.tt).Nodup:=by
  have xg:(l.map E.tt).Sublist (v.map E.tt):=List.Sublist.map E.tt List.filter_sublist;exact zi.sublist xg
 have e:∀ w ∈ l,e3 M pairs lanes w:=fun w hw =>
  T1 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,ay,ax,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xw⟩,rfl⟩;exact xw
  . intro xl;have zj:=zy xl;simp only [m4,bh,ay,ax] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,xu,xt⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 xu
    . exact absurd h1 xt
    . obtain ⟨w,xc,zk⟩:=List.mem_map.mp m;exact ⟨w,⟨xc,zk.symm ▸ xl⟩,zk⟩
 have hpor':q8 (e2 M) (i3 M) target 0 zs (l.map E.tt).toFinset:=zo ▸ qz;have htr':=x8 hpor'
 have zq:l.length <= K+1:=by
  have:=t6 htr';rw [List.toFinset_card_of_nodup z1,List.length_map] at this;omega
 have xk:=Q0 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=T4 e (by omega)
 have z2:=m7 lanes.length (t0 K lanes) (a8 l) xk.1 zm.1 (fun idx d=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem d];exact List.getElem_mem d
  have:=t _ m;rw [xk.2 idx d,(zm.2 idx d).1];have:=(zm.2 idx d).2;omega)
 have zv:t4 (fun M'=>m4 M' A) lanes K (j - a8 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx d=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem d];exact List.getElem_mem d
  have yh:=z _ m;have hlb:=t _ m;rw [z2.2 idx d,xk.2 idx d,(zm.2 idx d).1];have hsl:=(zm.2 idx d).2;refine ⟨by omega,0,m4 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,xd⟩:=List.mem_map.mp (zc w zl)
  have xv:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- xd,Nat.and_assoc,Nat.and_comm M _,yh.1]
  rw [xv]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have xj:(j - a8 l)&&&i=i:=by
  rw [zw];exact C1 (avM_fn:=fun M'=>m4 M' A) z z1 e zv htr' o
 have yg:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=x9 s e htr';rw [hl,x4] at h1
    have zt:0 < pairs.length:=by
     have xq:∃ b < j3,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply xz;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < j3
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have xi:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [f,ap,xi,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,w9] at this;simp [hb'] at this;exact this
        rw [f,ap,y,Bool.and_false]
     have xr:∃ b < j3,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply xy;apply ar;intro b
      by_cases hb':b < j3
      . by_cases y:M.testBit b=true
        . have xx:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [xx,y]
        . have xi:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [f,ap,xi,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,w9] at this;simp [hb'] at this;exact this
        rw [f,ap,y,Bool.and_false]
     obtain ⟨p,xh,ye,yd⟩:=xq;obtain ⟨q,yc,yb,ya⟩:=xr
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,J4,C5,List.mem_flatMap,ax,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨xh,ye,yd⟩,q,⟨yc,yb,ya⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have yf:b5 m60 i j K l=true:=by
  unfold b5;simp only [yg,ah,ai,af,ble_eq,beq_eq,j9];refine ⟨⟨⟨zq,xj⟩,?_⟩,?_⟩
  . rw [xa]
    cases xs:beq l.length (K+1)
    . simp only [ah];exact x9 s e htr'
    . simp only [ag];exact w6 s z1 e htr' o (beq_eq.mp xs)
  . split_ifs with h
    . rw [xa];exact J2 s z1 e htr' o h
    . rfl
 have zr:d4 M req l=true:=by
  simp only [d4,List.all_eq_true,j9,List.contains_iff_mem];intro r hr;have xp:=xo r hr;rw [<- zo] at xp;exact List.mem_toFinset.mp xp
 have zn:l ∈ v.sublists.filter (fun l=>d4 M req l&&b5 m60 i j K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,yf]⟩
 exact zz l zn zs o hpor'
theorem U {a b:Bool} (h:(a&&b)=true):a=true:=((af _ _).mp h).1
theorem F {a b:Bool} (h:(a&&b)=true):b=true:=((af _ _).mp h).2
theorem O {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=U (U h)
theorem N {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=F (U h)
theorem T {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=U (F h)
theorem G {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=F (F h)
def G6 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
def a6 (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 beq (m1 xs M) M' &&
 beq (m1 xs (land k0 M)) (land k0 M') &&
 let L1:=(G6 M A).map (m1 xs)
 let E6:=G6 M' A'
 L1.all (fun x=>E6.contains x)&&E6.all (fun x=>L1.contains x)
theorem Jx {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ G6 M A<->x ∈ m4 M A:=by
 simp only [G6,m4,List.mem_filter,ax,bh,ay,
  af,Bool.not_eq_true',j9]
 have d:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (beq_eq.mp hb) h
 simp only [d]
theorem a7 (xs:List (ℕ×ℕ)) {M M' k:ℕ} {A A':List ℕ}
  (d:a6 xs M M' A A'=true)
  (h:X M' A' k):X M A k:=by
 unfold a6 at d;simp only [af,beq_eq,j9,List.all_eq_true,List.contains_iff_mem] at d;obtain ⟨⟨hM,hT⟩,f,e⟩:=d;apply Nm xs hM hT ?_ h;ext y;simp only [Finset.mem_image,<- Jx];constructor
 . rintro ⟨x,hx,rfl⟩
   exact f _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 . intro hy;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (e y hy);exact ⟨x,hx,rfl⟩
theorem Kc {l d:List E}
  (f:l.Sublist d) (i:(d.map E.tt).Nodup)
  (h:∀ x ∈ d,x.tt ∈ l.map E.tt):l=d:=by
 have j:d.length <= l.length:=by
  have e:(d.map E.tt).toFinset.card <= (l.map E.tt).toFinset.card :=
   Finset.card_le_card (fun y hy=>List.mem_toFinset.mpr (by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hy);exact h x hx))
  rw [List.toFinset_card_of_nodup i,List.length_map] at e;exact e.trans ((List.toFinset_card_le _).trans (by simp))
 exact List.Sublist.eq_of_length f (Nat.le_antisymm f.length_le j)
theorem E9 {M target h m60 e f K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (t:t9 M target h m60 e f K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (u:(let i:=a9 M target lanes A
       if b5 m60 e f K i then
        !a1 M target h m60 e K 0 (Nat.sub f (a8 i)) i
       else true)=true) :
  Z M A K A:=by
 have d:=J7 (A:=A) t;apply R2 d hL;rw [List.all_eq_true];intro s hs;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs;rw [List.mem_filter,List.mem_sublists,af] at hl;obtain ⟨n,j,v⟩:=hl
 have y:((a9 M target lanes A).map E.tt).Nodup:=by
  unfold v5 at d;simp only [af,decide_eq_true_eq] at d;exact d.1.1.1.2
 have m:∀ w ∈ a9 M target lanes A,w.tt ∈ A.map (fun x=>land x M):=by
  unfold v5 at d;simp only [af,List.all_eq_true,List.contains_iff_mem] at d;exact d.2
 have hreq':∀ r ∈ A,land r M ∈ l.map E.tt:=by
  simp only [d4,List.all_eq_true,List.contains_iff_mem] at j;exact j
 have q:∀ w ∈ a9 M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,z⟩:=List.mem_map.mp (m w hw);exact z ▸ hreq' r hr
 have o:l=a9 M target lanes A:=Kc n y q;subst o;simpa [v] using u
def c9 (M target d m60:ℕ):Bool :=
 let pairs:=u0 M target (List.range j3)
 beq (land M i0) M &&
 beq target (land k0 M)&&!beq target 0&&!beq target M &&
 beq d (xor M target) &&
 beq m60 (2^pairs.length - 1)
def a3 (M d e K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 beq d (j4 lanes.length) &&
 beq e (t0 K lanes) &&
 ble K 18 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land k0 p.1) 0&&!beq (land k0 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (13+K))
theorem a5 {M target d m60 e f K:ℕ} {lanes:List (ℕ×ℕ)}
  (hb:c9 M target d m60=true)
  (hl:a3 M e f K lanes=true) :
  t9 M target d m60 e f K lanes=true:=by
 unfold t9;unfold c9 at hb;unfold a3 at hl;simp only [af] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
def M1 (lanes:List (ℕ×ℕ)):List ℕ->ℕ
 | []=>0
 | tt::ts=>Nat.add (lor (u4 tt lanes) (u5 tt lanes)) (M1 lanes ts)
lemma Mu (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (xs:List ℕ) :
  a8 (xs.map (v0 pairs lanes))=M1 lanes xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih =>
  change Nat.add (v0 pairs lanes x).c (a8 (xs.map (v0 pairs lanes)))=_;rw [ih];rfl
def e5 (M:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):ℕ :=
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 M1 lanes (q7 raw [])
lemma Kb {m60 d e k:ℕ} {l:List E}
  (hf:beq (land (Nat.sub e (a8 l)) d) d=false) :
  b5 m60 d e k l=false:=by
 unfold b5;rw [hf];simp
theorem e7 {M target i m60 d e K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:t9 M target i m60 d e K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (f:!beq (land (Nat.sub e (e5 M lanes A)) d) d=true) :
  Z M A K A:=by
 apply E9 j hL
 have hf:beq (land (Nat.sub e (a8 (a9 M target lanes A))) d) d=false:=by
  unfold a9;rw [Mu]
  cases h:beq (land (Nat.sub e (e5 M lanes A)) d) d
  . exact h
  . rw [h] at f;cases f
 have l:=Kb (m60:=m60) (k:=K) hf;dsimp only;rw [l];rfl
theorem Nc (f target e m60 d k:ℕ) (st0:V)
  (h1:!n0 target st0.ws=true)
  (h2:(n2 f m60 d (k+2) st0).all
   (fun s=>!a1 f target e m60 d (k+2) s.ls s.pz s.ws)=true) :
  !a1 f target e m60 d (k+3) st0.ls st0.pz st0.ws=true:=by
 have h:=z9 f target e m60 d k [st0] (by simpa using h1) (by simpa using h2);simpa using h
theorem Jw {M target e m60 d f k:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:t9 M target e m60 d f (k+3) lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (h1:!n0 target (a9 M target lanes A)=true)
  (h2:(n2 M m60 d (k+2) ⟨0,Nat.sub f (a8 (a9 M target lanes A)),a9 M target lanes A⟩).all
   (fun s=>!a1 M target e m60 d (k+2) s.ls s.pz s.ws)=true) :
  Z M A (k+3) A:=by
 apply E9 h hL;dsimp only
 split_ifs
 . exact Nc M target e m60 d k _ h1 h2
 . rfl
theorem Jv {M target f m60 d h k:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {e:List E}
  (hI:e=a9 M target lanes A)
  (i:t9 M target f m60 d h (k+3) lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (h1:!n0 target e=true)
  (h2:(n2 M m60 d (k+2) ⟨0,Nat.sub h (a8 e),e⟩).all
   (fun s=>!a1 M target f m60 d (k+2) s.ls s.pz s.ws)=true) :
  Z M A (k+3) A:=by
 subst hI;exact Jw i hL h1 h2
abbrev Jr:List (ℕ×ℕ):=[]
abbrev qk:List E:=a9 151589 20512 Jr J
abbrev qo (k:ℕ) (s:V):Bool:=!a1 151589 20512 131077 0x1ff 0 k s.ls s.pz s.ws
abbrev qs:List V:=((b7 151589 [] qk).filter (b5 0x1ff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (a8 l),l⟩)
abbrev E6:List (ℕ×ℕ):=[(87360,4)]
abbrev ql:List E:=a9 22548665664 1073763328 E6 (B 3061)
abbrev qp (k:ℕ) (s:V):Bool:=!a1 22548665664 1073763328 21474902336 0xfffff 32 k s.ls s.pz s.ws
abbrev x7:List V:=((b7 22548665664 [] ql).filter (b5 0xfffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (a8 l),l⟩)
abbrev Js:List (ℕ×ℕ):=[]
abbrev qm:List E:=a9 20719861779 1342177282 Js (B 3039)
abbrev qq (k:ℕ) (s:V):Bool:=!a1 20719861779 1342177282 19377684497 0x3ffff 0 k s.ls s.pz s.ws
abbrev qt:List V:=((b7 20719861779 [] qm).filter (b5 0x3ffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (a8 l),l⟩)
abbrev Jt:List (ℕ×ℕ):=[(151589,4)]
abbrev qn:List E:=a9 39728599077 1073762336 Jt (B 4094)
abbrev qr (k:ℕ) (s:V):Bool:=!a1 39728599077 1073762336 38654836741 0xfffff 32 k s.ls s.pz s.ws
abbrev qu:List V:=((b7 39728599077 [] qn).filter (b5 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev Dd:List (ℕ×ℕ):=[(38168166435,8)]
abbrev fU:List E:=a9 55616471091 1879048226 Dd (B 3999)
abbrev bj:=[(64356331579,12)]
abbrev bk:=[(28,25),(25,24),(28,4),(28,10),(25,16),(24,34),(16,6),(10,12),(12,30),(10,7),(4,0),(7,13),(6,31),(4,8),(1,14),(0,32)]
abbrev bl:=[(11,5),(5,17),(17,6),(6,0),(0,29),(11,12),(12,28),(11,7),(0,1),(5,25),(7,13),(6,16),(5,9),(0,3),(3,10),(1,15),(0,4)]
abbrev bn:=[(11,17),(17,6),(6,0),(5,12),(0,29),(12,28),(11,7),(0,13),(7,27),(6,16),(5,15),(1,10),(0,9)]
abbrev bo:=[(64340868859,12)]
abbrev bp:=[(0,6),(12,29),(11,13),(6,27),(5,15),(1,9),(0,25)]
abbrev bq:=[(34,35),(31,33),(5,2),(5,0),(3,11),(3,8),(5,9),(3,6),(2,28),(2,17),(0,26),(0,15),(11,25),(9,24),(8,22),(6,20),(5,19),(3,18),(2,16),(0,13)]
abbrev br:=[(28,26),(27,15),(28,5),(27,17),(26,35),(17,14),(15,0),(15,12),(14,30),(12,10),(12,9),(10,1),(9,13),(5,31),(5,8),(1,16),(0,34),(1,3),(0,2)]
abbrev bs:=[(4,33),(33,16),(4,34),(4,32),(16,15),(15,0),(16,14),(15,12),(14,30),(12,11),(12,9),(11,1),(9,13),(4,31),(4,8),(1,17),(0,35),(1,3),(0,2)]
abbrev bt:=[(29,24),(29,11),(28,5),(27,17),(24,35),(17,6),(5,0),(11,12),(11,15),(12,30),(11,7),(5,1),(7,13),(7,9),(6,31),(5,10),(1,16),(1,3),(0,34)]
abbrev bu:=[(24,0),(24,12),(0,35),(12,33),(24,30),(24,15),(15,25),(0,11),(15,1),(12,9),(12,13),(11,29),(9,5),(1,17),(5,28),(1,6),(1,4),(1,3),(0,16)]
abbrev bv:=[(24,12),(12,35),(0,34),(6,31),(24,30),(6,27),(0,3),(12,13),(13,9),(12,15),(9,29),(3,5),(9,7),(7,11),(6,17),(5,28),(3,1),(1,10),(0,16)]
abbrev bw:=[(24,12),(12,35),(0,33),(6,31),(24,30),(6,25),(0,15),(15,1),(12,7),(12,13),(7,29),(1,9),(9,5),(7,11),(6,17),(5,28),(3,4),(1,10),(0,16)]
abbrev bx:=[(12,14),(6,8),(0,2)]
abbrev bz:=[(11,23),(10,22),(9,21),(8,20),(7,19),(6,18)]
abbrev ca:=[(29,27),(29,11),(28,5),(27,35),(5,17),(17,6),(11,0),(0,30),(5,12),(12,25),(11,16),(5,13),(6,4),(5,9),(4,3),(3,33),(0,15),(0,1)]
abbrev cb:=[(24,12),(12,28),(28,35),(12,4),(0,33),(24,16),(0,25),(16,30),(12,27),(12,13),(4,29),(1,5),(0,17),(5,15),(4,11),(1,9),(0,6)]
abbrev cc:=[(33,16),(31,17),(30,14),(17,34),(16,35),(14,32),(17,27),(16,25),(14,24),(9,7),(9,10),(7,11),(6,8),(3,1),(3,4),(1,5),(0,2)]
abbrev cd:=[(24,0),(0,12),(12,34),(12,4),(24,33),(24,16),(0,30),(16,25),(12,27),(12,13),(4,29),(1,5),(0,17),(5,15),(4,10),(1,9),(0,6)]
abbrev ce:=[(26,33),(28,1),(26,2),(26,27),(25,0),(24,4),(10,7),(7,6),(10,13),(9,14),(7,12),(6,16),(4,31),(2,32),(2,3),(1,30),(0,34)]
abbrev cf:=[(32,31),(31,33),(5,2),(2,3),(3,0),(0,14),(14,29),(0,15),(5,27),(2,25),(3,24),(0,13),(5,11),(3,8),(2,1),(1,9),(0,6)]
abbrev cg:=[(28,26),(25,4),(28,10),(26,34),(25,16),(16,6),(6,30),(10,12),(12,2),(10,7),(4,31),(7,13),(6,1),(4,8),(2,32),(1,14)]
abbrev ch:=[(28,25),(28,24),(28,14),(25,2),(24,32),(14,10),(14,7),(10,6),(10,13),(7,1),(6,31),(1,4),(4,17),(2,0),(1,5),(0,35)]
abbrev ci:=[(8,2),(2,35),(8,34),(17,6),(6,30),(6,7),(0,1),(1,16),(8,31),(7,14),(6,11),(1,9),(0,3),(3,10),(2,33),(1,5),(0,4)]
abbrev cj:=[(24,0),(0,28),(28,35),(0,4),(24,16),(0,25),(16,31),(12,1),(12,13),(4,29),(1,5),(0,17),(5,30),(4,11),(1,7),(0,6)]
abbrev ck:=[(15,12),(16,10),(16,17),(15,13),(12,9),(13,6),(12,14),(10,5),(9,1),(6,2),(5,4),(4,35),(2,31),(2,3),(1,0),(0,32)]
abbrev cl:=[(34,31),(31,25),(31,28),(28,1),(25,16),(28,30),(25,14),(24,0),(16,35),(14,29),(5,12),(1,32),(0,26),(1,4),(0,2)]
abbrev cm:=[(34,35),(31,33),(17,15),(17,11),(17,16),(16,9),(15,13),(13,5),(11,10),(10,3),(9,7),(7,0),(5,28),(3,25),(0,24)]
abbrev cn:=[(28,24),(28,5),(27,17),(24,35),(17,10),(10,0),(15,12),(12,30),(10,1),(9,13),(5,31),(5,6),(1,16),(1,3),(0,34)]
abbrev co:=[(0,3),(5,28),(5,17),(3,26),(0,12),(3,15),(12,25),(5,16),(5,11),(0,14),(3,6),(0,9),(6,13),(5,10),(3,8),(0,7)]
abbrev cp:=[(0,3),(4,16),(16,35),(3,32),(0,12),(3,15),(12,31),(4,17),(0,14),(3,13),(4,10),(4,5),(3,2),(2,6),(0,9),(0,1)]
abbrev cq:=[(29,26),(29,5),(27,17),(26,35),(17,0),(5,12),(12,30),(5,15),(12,14),(5,1),(1,13),(0,31),(5,11),(1,9),(0,8)]
abbrev cr:=[(28,26),(28,5),(26,35),(25,17),(17,16),(16,0),(0,30),(0,12),(12,14),(5,1),(1,31),(0,13),(5,10),(1,8),(0,7)]
abbrev cs:=[(28,24),(28,5),(27,17),(24,35),(17,16),(16,0),(5,12),(5,15),(12,30),(5,1),(1,13),(0,31),(5,10),(1,9),(0,6)]
abbrev ct:=[(12,29),(17,6),(17,16),(16,11),(11,5),(5,10),(12,28),(11,15),(10,1),(1,0),(1,9),(6,27),(5,13),(1,7),(0,25)]
abbrev cu:=[(0,4),(0,5),(5,12),(5,16),(4,17),(17,34),(16,6),(0,10),(12,11),(11,31),(10,30),(6,28),(5,25),(4,24),(0,13)]
abbrev cv:=[(31,35),(31,34),(31,33),(31,32),(1,4),(5,2),(4,29),(2,28),(1,27),(5,25),(5,13),(4,17),(2,16),(2,3),(1,14)]
abbrev cw:=[(6,35),(31,8),(6,10),(6,30),(8,32),(10,34),(6,29),(8,25),(10,24),(10,5),(8,1),(6,0),(5,12),(1,14),(0,16)]
abbrev cx:=[(13,12),(12,7),(12,27),(12,6),(13,9),(12,15),(7,29),(9,5),(9,1),(7,11),(6,17),(5,28),(3,0),(1,10),(0,16)]
abbrev cy:=[(11,5),(11,17),(17,6),(6,12),(5,29),(12,28),(11,7),(5,1),(1,13),(7,27),(6,15),(5,10),(0,16),(1,9),(0,3)]
abbrev cz:=[(3,4),(0,15),(3,12),(4,16),(16,35),(15,34),(12,31),(0,29),(3,28),(4,25),(3,9),(4,6),(3,5),(0,10),(0,1)]
abbrev da:=[(34,17),(17,31),(31,35),(17,14),(14,32),(5,2),(17,28),(14,25),(5,24),(5,12),(2,30),(5,10),(2,7),(0,6)]
abbrev db:=[(29,26),(29,15),(26,33),(26,27),(11,9),(15,5),(5,3),(11,2),(11,12),(9,30),(8,24),(5,13),(3,31),(2,25)]
abbrev dc:=[(12,0),(0,28),(0,17),(6,5),(5,11),(12,27),(11,25),(5,13),(5,1),(6,15),(5,9),(0,16),(0,4),(1,10),(0,3)]
abbrev dd:=[(24,0),(0,12),(12,28),(28,35),(0,4),(24,16),(0,25),(16,31),(12,1),(12,13),(1,29),(4,30),(1,5),(0,17)]
abbrev de:=[(17,13),(16,34),(13,31),(17,30),(17,12),(16,4),(13,5),(12,1),(5,28),(4,29),(1,25),(5,10),(4,7),(1,6)]
abbrev df:=[(28,24),(28,5),(25,17),(24,35),(17,16),(16,0),(5,12),(12,30),(5,1),(1,13),(0,31),(5,10),(1,7),(0,6)]
abbrev dg:=[(29,26),(29,5),(26,35),(25,17),(17,0),(0,30),(0,12),(12,14),(5,1),(1,31),(0,13),(5,11),(1,8),(0,7)]
abbrev dh:=[(29,24),(29,5),(27,17),(24,35),(17,0),(5,12),(5,15),(12,30),(5,1),(1,13),(0,31),(5,11),(1,9),(0,6)]
abbrev di:=[(24,34),(24,4),(24,16),(0,31),(16,25),(12,1),(12,13),(4,29),(1,5),(0,17),(5,30),(4,10),(1,7),(0,6)]
abbrev dj:=[(20719940819,10)]
abbrev dk:=[(26,33),(28,30),(26,32),(26,27),(25,31),(24,34),(10,6),(10,12),(9,14),(7,13),(6,16),(2,3),(0,4)]
abbrev dl:=[(12,6),(6,28),(6,17),(0,11),(0,5),(12,27),(11,25),(0,13),(0,7),(7,1),(6,16),(5,15),(1,10),(0,9)]
abbrev dm:=[(15,14),(14,11),(11,0),(15,12),(14,30),(12,8),(11,1),(9,13),(8,31),(1,17),(0,35),(1,3),(0,2)]
abbrev dn:=[(12,16),(16,17),(17,28),(16,6),(6,11),(12,27),(11,25),(10,15),(6,13),(3,0),(3,4),(0,5),(0,1)]
abbrev dp:=[(12,16),(16,17),(17,28),(16,6),(6,11),(12,26),(11,25),(10,14),(6,13),(2,0),(2,4),(0,5),(0,1)]
abbrev dq:=[(29,24),(29,5),(25,17),(24,35),(17,0),(5,12),(12,30),(5,1),(1,13),(0,31),(5,11),(1,7),(0,6)]
abbrev dr:=[(13,7),(13,27),(13,6),(12,5),(13,9),(12,15),(7,29),(9,0),(7,11),(6,17),(5,28),(1,10),(0,16)]
abbrev ds:=[(12,6),(6,28),(0,26),(12,25),(0,15),(6,8),(8,3),(6,9),(6,7),(3,16),(3,2),(2,4),(0,10),(0,1)]
abbrev dt:=[(34,35),(31,17),(17,5),(17,10),(7,6),(10,30),(7,12),(6,0),(5,4),(4,32),(0,1),(1,14),(0,2)]
abbrev du:=[(16,10),(16,9),(16,17),(15,13),(13,8),(10,5),(9,1),(8,2),(5,4),(4,35),(1,31),(2,32),(1,3)]
abbrev dv:=[(15,11),(11,9),(9,0),(15,1),(9,6),(11,5),(11,12),(9,13),(6,17),(5,30),(1,31),(1,3),(0,35)]
abbrev dw:=[(0,6),(6,33),(0,31),(12,7),(12,13),(7,30),(1,15),(7,11),(6,17),(5,9),(3,4),(1,10),(0,16)]
abbrev dx:=[(0,4),(0,5),(0,6),(4,35),(6,10),(5,11),(11,33),(10,30),(6,15),(5,12),(4,3),(3,16),(0,17)]
abbrev dy:=[(0,4),(0,5),(0,6),(4,35),(6,10),(5,11),(11,32),(10,30),(6,14),(5,12),(4,2),(2,16),(0,17)]
abbrev dz:=[(33,17),(33,16),(30,14),(17,4),(16,3),(14,0),(10,23),(9,22),(6,20),(4,35),(3,34),(0,32)]
abbrev ea:=[(31,33),(25,27),(13,15),(7,9)]
abbrev eb:=[(11,23),(10,22),(9,21),(8,20)]
abbrev ec:=[(5,3),(3,29),(0,12),(3,15),(12,26),(5,25),(0,14),(3,13),(5,11),(3,2),(2,6),(0,9),(0,1)]
abbrev ed:=[(5,3),(3,0),(0,28),(0,17),(5,25),(5,15),(3,24),(3,11),(0,16),(0,9),(5,13),(3,10),(0,7)]
abbrev ee:=[(17,3),(3,0),(15,29),(3,5),(12,28),(0,25),(5,16),(3,13),(5,9),(3,6),(3,4),(0,11),(0,1)]
abbrev ef:=[(0,3),(0,5),(0,6),(3,35),(6,9),(5,11),(11,31),(9,30),(6,13),(5,12),(3,1),(1,15),(0,17)]
abbrev eg:=[(17,35),(17,34),(17,11),(5,10),(11,6),(11,12),(10,30),(6,0),(5,14),(0,32),(0,4),(0,2)]
abbrev eh:=[(16,4),(4,17),(10,15),(4,13),(10,1),(4,7),(7,11),(4,9),(1,12),(4,0),(0,6),(1,5),(0,3)]
abbrev ei:=[(31,34),(4,25),(1,28),(0,24)]
abbrev ej:=[(15,11),(15,9),(11,0),(15,12),(9,6),(12,30),(11,1),(9,13),(6,31),(1,17),(1,3),(0,35)]
abbrev ek:=[(2,34),(8,16),(11,12),(8,14),(9,15),(8,10),(6,17),(5,30),(2,32),(3,33),(2,4),(0,35)]
abbrev el:=[(31,2),(0,5),(0,30),(2,32),(5,35),(0,29),(2,25),(5,24),(5,12),(2,1),(1,14),(0,17)]
abbrev em:=[(16,10),(16,3),(4,34),(4,15),(3,9),(10,31),(9,30),(4,13),(4,0),(3,1),(1,12),(0,6)]
abbrev en:=[(0,6),(0,12),(6,32),(12,7),(12,13),(7,31),(0,4),(7,10),(6,16),(4,30),(1,14),(0,8)]
abbrev eo:=[(4,16),(4,10),(16,32),(4,1),(1,7),(10,31),(7,30),(4,14),(4,2),(2,0),(1,12),(0,6)]
abbrev ep:=[(12,17),(12,16),(17,28),(16,6),(6,11),(12,10),(11,25),(10,24),(6,13),(1,5),(0,4)]
abbrev er:=[(32,33),(11,10),(10,8),(8,6),(6,14),(14,29),(11,28),(10,27),(8,24),(6,15),(2,3)]
abbrev es:=[(28,24),(29,12),(28,30),(24,0),(12,35),(12,16),(12,5),(5,14),(0,32),(0,4),(0,2)]
abbrev et:=[(0,3),(5,29),(3,12),(5,15),(12,26),(0,25),(3,6),(0,9),(6,14),(5,13),(3,8),(0,7)]
abbrev eu:=[(0,3),(4,34),(3,12),(4,15),(12,32),(0,31),(3,6),(0,9),(6,14),(4,13),(3,8),(0,7)]
abbrev ev:=[(5,17),(17,6),(11,12),(12,29),(11,7),(0,1),(7,13),(6,28),(5,25),(1,16),(0,10)]
abbrev ew:=[(31,32),(32,34),(31,33),(1,28),(2,27),(5,29),(2,25),(1,26),(2,4),(1,3),(0,24)]
abbrev ex:=[(28,5),(25,0),(24,2),(16,17),(13,12),(12,14),(5,4),(4,35),(2,1),(1,30),(0,32)]
abbrev ey:=[(21,20),(22,5),(21,1),(20,2),(16,17),(13,15),(5,4),(4,35),(1,31),(2,32),(1,3)]
abbrev ez:=[(0,34),(0,6),(4,10),(10,11),(11,32),(10,12),(0,16),(6,17),(5,30),(4,14),(0,8)]
abbrev fa:=[(5,4),(4,0),(17,34),(16,33),(12,30),(0,28),(0,11),(0,10),(5,27),(4,24),(0,9)]
abbrev fb:=[(5,4),(4,0),(17,34),(16,31),(12,30),(0,28),(0,11),(0,10),(5,25),(4,24),(0,7)]
abbrev fc:=[(34,35),(31,32),(5,2),(5,0),(2,28),(2,17),(0,25),(0,14),(5,24),(2,16),(0,13)]
abbrev fd:=[(6,33),(12,7),(12,1),(12,13),(0,31),(0,11),(7,5),(6,17),(5,30),(1,15),(0,9)]
abbrev fe:=[(34,31),(31,35),(10,1),(8,2),(7,5),(6,0),(5,4),(4,25),(2,26),(1,29),(0,24)]
abbrev ff:=[(31,34),(10,8),(11,5),(10,1),(8,2),(6,0),(5,29),(1,25),(2,26),(1,4),(0,24)]
abbrev fg:=[(9,3),(3,29),(15,28),(9,25),(9,13),(9,10),(7,1),(1,11),(3,17),(3,4),(1,5)]
abbrev fh:=[(33,31),(31,35),(9,1),(8,2),(7,5),(6,0),(5,3),(3,25),(2,26),(1,29),(0,24)]
abbrev fj:=[(2,0),(2,5),(0,35),(5,34),(2,30),(5,14),(2,12),(0,17),(5,11),(2,10),(0,6)]
abbrev fk:=[(12,11),(12,10),(12,9),(12,6),(12,14),(11,23),(10,22),(9,21),(6,20),(0,2)]
abbrev fl:=[(12,0),(0,28),(6,25),(12,24),(6,15),(7,9),(6,3),(0,16),(3,1),(1,10),(0,4)]
abbrev fm:=[(31,25),(1,30),(25,24),(24,0),(16,35),(13,29),(5,12),(0,34),(1,28),(0,4)]
abbrev fo:=[(29,24),(29,5),(25,17),(24,35),(17,0),(5,12),(12,30),(5,1),(1,13),(0,31)]
abbrev fp:=[(2,0),(2,5),(0,34),(5,33),(2,30),(5,14),(2,12),(0,17),(5,10),(2,9),(0,6)]
abbrev fq:=[(5,3),(3,0),(0,29),(0,15),(5,25),(3,24),(0,13),(5,11),(3,1),(1,9),(0,6)]
abbrev fr:=[(4,34),(28,1),(4,31),(4,25),(16,35),(13,29),(5,12),(4,0),(1,30),(0,24)]
abbrev fs:=[(17,35),(16,31),(12,30),(5,29),(4,25),(0,24),(5,11),(4,1),(1,10),(0,6)]
abbrev ft:=[(5,4),(4,0),(17,35),(16,33),(12,30),(0,29),(0,10),(5,27),(4,24),(0,9)]
abbrev fu:=[(5,4),(4,0),(17,35),(16,31),(12,30),(0,29),(0,10),(5,25),(4,24),(0,7)]
abbrev fv:=[(4,10),(16,35),(5,11),(11,14),(10,32),(2,8),(5,12),(4,30),(2,0),(0,6)]
abbrev fw:=[(28,5),(26,2),(25,0),(16,17),(12,13),(5,4),(4,35),(2,32),(0,30),(0,1)]
abbrev fx:=[(16,35),(11,6),(11,5),(11,12),(10,30),(6,0),(5,14),(0,32),(0,4),(0,2)]
abbrev fy:=[(16,17),(17,33),(16,31),(12,30),(9,7),(9,10),(7,11),(3,1),(3,4),(1,5)]
abbrev fz:=[(0,11),(11,5),(12,29),(11,13),(0,7),(7,1),(6,27),(5,25),(1,15),(0,9)]
abbrev f0:=[(28,26),(29,12),(28,30),(26,0),(12,35),(12,16),(5,14),(0,32),(0,4)]
abbrev f2:=[(28,25),(29,12),(28,30),(25,0),(12,35),(12,16),(5,13),(0,31),(0,4)]
abbrev f4:=[(22,20),(23,12),(22,30),(20,0),(12,35),(12,16),(5,14),(0,32),(0,4)]
abbrev f6:=[(25,17),(17,13),(16,27),(15,28),(13,29),(9,10),(7,11),(3,4),(1,5)]
abbrev ga:=[(2,34),(12,17),(17,29),(14,28),(12,24),(5,30),(2,32),(2,4),(0,35)]
abbrev gb:=[(11,29),(24,35),(11,10),(10,28),(5,0),(6,34),(5,9),(4,27),(0,33)]
abbrev gc:=[(34,35),(30,5),(17,16),(16,31),(12,1),(5,4),(4,32),(1,14),(0,2)]
abbrev gf:=[(31,33),(13,15),(7,9)]
abbrev gg:=[(12,28),(12,17),(0,27),(12,16),(0,13),(0,1),(5,15),(1,10),(0,9)]
abbrev gh:=[(0,35),(4,10),(11,12),(10,32),(0,16),(6,17),(5,30),(4,14),(0,8)]
abbrev gi:=[(5,14),(5,2),(17,34),(14,30),(2,28),(2,12),(5,24),(2,10),(0,6)]
abbrev gj:=[(5,14),(5,2),(17,34),(14,30),(2,22),(2,12),(5,18),(2,10),(0,6)]
abbrev gk:=[(2,33),(11,6),(11,12),(9,14),(6,17),(5,30),(2,32),(2,3),(0,35)]
abbrev gl:=[(5,14),(5,2),(17,31),(14,30),(2,19),(2,12),(5,18),(2,7),(0,6)]
abbrev gm:=[(34,35),(31,33),(28,29),(25,27),(16,17),(13,15),(10,11),(7,9)]
abbrev gn:=[(34,35),(31,33),(22,23),(19,21),(16,17),(13,15),(10,11),(7,9)]
abbrev gp:=[(14,2),(2,22),(2,17),(14,18),(2,5),(2,12),(5,16),(2,10),(0,6)]
abbrev gq:=[(5,3),(5,0),(3,28),(3,17),(0,27),(0,11),(5,24),(3,16),(0,10)]
abbrev gr:=[(5,2),(5,0),(2,28),(2,17),(0,25),(0,14),(5,24),(2,16),(0,13)]
abbrev gu:=[(1040445374,11)]
abbrev gv:=[(2,0),(2,5),(0,35),(5,31),(2,30),(5,14),(2,1),(1,12),(0,17)]
abbrev gw:=[(2,0),(2,16),(2,5),(5,14),(2,12),(0,17),(5,11),(2,10),(0,6)]
abbrev gx:=[(5,3),(5,0),(3,29),(3,15),(0,25),(0,9),(5,24),(3,13),(0,7)]
abbrev gy:=[(11,10),(10,6),(6,12),(12,29),(11,28),(10,27),(6,15),(0,3)]
abbrev gz:=[(13,17),(17,29),(15,28),(13,25),(9,10),(7,11),(3,4),(1,5)]
abbrev ia:=[(32,33),(31,34),(2,27),(4,25),(2,26),(2,3),(1,28),(0,24)]
abbrev ib:=[(16,35),(11,8),(11,12),(10,30),(8,0),(5,14),(0,32),(0,4)]
abbrev ic:=[(6,10),(24,34),(10,35),(6,29),(6,5),(5,7),(4,25),(0,31)]
abbrev ie:=[(31,34),(1,28),(7,10),(5,29),(1,25),(3,27),(1,4),(0,24)]
abbrev ig:=[(17,2),(2,0),(14,29),(0,5),(12,28),(5,25),(2,16),(0,13)]
abbrev ii:=[(11,9),(9,6),(6,12),(12,23),(11,21),(9,20),(6,14),(0,2)]
abbrev ij:=[(5,11),(2,8),(0,6)]
abbrev ik:=[(2,0),(2,16),(5,14),(2,12),(0,17),(5,11),(2,10),(0,8)]
abbrev il:=[(17,31),(5,30),(5,7),(7,14),(5,2),(5,6),(2,1),(1,12)]
abbrev im:=[(28,30),(25,31),(24,34),(10,12),(7,13),(6,16),(0,4)]
abbrev io:=[(16,35),(10,11),(11,30),(10,12),(5,14),(4,32),(0,8)]
abbrev ip:=[(13,12),(12,17),(17,29),(13,28),(12,25),(1,5),(0,4)]
abbrev iq:=[(34,35),(31,33),(16,17),(13,15),(5,10),(1,9),(0,6)]
abbrev ir:=[(14,12),(17,2),(14,5),(12,23),(5,22),(2,20),(0,16)]
abbrev it:=[(0,5),(11,12),(9,15),(6,17),(5,35),(3,33),(0,30)]
abbrev iu:=[(5,2),(2,0),(0,14),(14,29),(5,27),(2,24),(0,15)]
abbrev iv:=[(5,2),(2,0),(0,29),(0,14),(5,25),(2,24),(0,13)]
abbrev iw:=[(17,35),(16,34),(12,30),(11,29),(10,28),(6,24)]
abbrev ix:=[(16,17),(17,34),(16,31),(12,30),(7,11),(1,5)]
abbrev iy:=[(31,34),(5,29),(4,25),(3,27),(1,28),(0,24)]
abbrev iz:=[(17,2),(14,29),(12,5),(5,28),(2,24),(0,16)]
abbrev ja:=[(12,29),(11,13),(6,25),(5,15),(1,9),(0,27)]
abbrev jb:=[(34,35),(28,29),(5,10),(2,8),(1,7),(0,6)]
abbrev jc:=[(2,5),(14,29),(5,27),(5,12),(2,15),(0,3)]
abbrev jd:=[(17,35),(16,33),(12,30),(9,10),(3,4)]
abbrev je:=[(11,23),(10,22),(9,21),(8,20),(6,18)]
abbrev jf:=[(11,23),(10,22),(9,21),(7,19),(6,18)]
abbrev jg:=[(11,23),(10,22),(8,20),(7,19),(6,18)]
abbrev jh:=[(10,22),(9,21),(8,20),(7,19),(6,18)]
abbrev ji:=[(34,35),(16,17),(5,10),(2,8),(1,7)]
abbrev jj:=[(34,35),(16,17),(5,10),(2,8),(0,6)]
abbrev jk:=[(34,35),(16,17),(5,10),(1,7),(0,6)]
abbrev jl:=[(31,33),(13,15),(5,11),(1,9),(0,6)]
abbrev jm:=[(16,17),(13,15),(5,10),(1,9),(0,6)]
abbrev jn:=[(34,35),(28,29),(16,17),(10,11)]
abbrev jo:=[(55616471091,9)]
abbrev jp:=[(20719939603,9)]
abbrev jq:=[(11,23),(9,21),(8,20),(6,18)]
abbrev jr:=[(9,11),(5,15),(3,17),(1,13)]
abbrev js:=[(5,29),(3,27),(2,26),(0,24)]
abbrev jt:=[(24,26),(12,14),(6,8),(0,2)]
abbrev ju:=[(16,17),(5,10),(2,8),(0,6)]
abbrev jv:=[(16,17),(5,10),(1,7),(0,6)]
abbrev jw:=[(34,35),(16,17),(10,11)]
abbrev jx:=[(28,29),(16,17),(10,11)]
abbrev jy:=[(17,35),(16,34),(12,30)]
abbrev jz:=B 4094
abbrev ka:=B 4085
abbrev kb:=B 4093
abbrev kc:=B 3957
abbrev kd:=B 4021
abbrev ke:=B 2047
abbrev kf:=B 3061
abbrev kg:=B 3967
abbrev kh:=B 2037
abbrev kk:=B 3573
abbrev kl:=B 4031
abbrev km:=B 3839
abbrev kn:=B 4063
abbrev ko:=B 4079
abbrev kp:=B 3071
abbrev kq:=B 4091
abbrev kr:=B 3829
abbrev ks:=B 3583
abbrev kt:=B 3965
abbrev ku:=B 3831
abbrev kv:=B 3069
abbrev kx:=B 3582
abbrev ky:=B 3039
abbrev kz:=B 3823
abbrev la:=B 3551
abbrev lc:=B 3951
abbrev ld:=B 3567
abbrev lf:=B 3963
abbrev lg:=B 3837
abbrev lh:=B 4084
abbrev li:=B 4029
abbrev lj:=B 3935
abbrev lk:=B 3581
abbrev ll:=B 2045
abbrev lm:=B 3999
abbrev ln:=B 4087
abbrev lp:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev lq:=68719476735
abbrev lr:=0x7ffffffffffffffffffffffff
abbrev lu:=0xfffffffffffffffffffffffffffffffffffffff
abbrev lv:=34905131040
abbrev lw:=17452565520
abbrev lx:=64340868859
abbrev ly:=2181570690
abbrev lz:=8726282760
abbrev ma:=142971416741920
abbrev mb:=1090785345
abbrev mc:=0x7fffffffffffffff
abbrev md:=0xfffffffffffffffffffffffff
abbrev me:=67645734912
abbrev mf:=64340627195
abbrev mg:=0x7ffffffff
abbrev mh:=990101243
abbrev mi:=1894317730
abbrev mj:=1056964608
abbrev ml:=0xffffffffffffffff
abbrev mm:=66825159005
abbrev mn:=56908537205
abbrev mo:=63351013115
abbrev mq:=55616471091
abbrev mr:=37581107235
abbrev ms:=39728599077
abbrev mt:=0xfffffffffffffff
abbrev mu:=33286125535
abbrev mv:=46892497643
abbrev mw:=855850227
abbrev mx:=1879096994
abbrev my:=20719940819
abbrev mz:=0xffffffffffffffffffffffff
abbrev nd:=1040445374
abbrev nf:=545392672
abbrev ng:=203889
abbrev nh:=46892321515
abbrev ni:=20719940800
abbrev nj:=20719861779
abbrev nl:=8521760
abbrev nm:=956538489
abbrev nn:=133152
abbrev np:=0xfffffffff
abbrev nq:=40802344998
abbrev nr:=24696157632
abbrev nt:=22548665664
abbrev nu:=2233928386592
abbrev nv:=62461771865
abbrev nx:=151589
abbrev ny:=0xfffff
abbrev nz:=318846144
abbrev oa:=170601
abbrev ob:=20719862995
abbrev oc:=855846963
abbrev od:=0xffffffffffffff
abbrev oe:=55834791220
abbrev og:=44023585385
abbrev oh:=42530242599
abbrev oi:=258048
abbrev oj:=0xffffffff
abbrev ol:=1879051938
abbrev om:=48318569325
abbrev oo:=39728601408
abbrev oq:=145635
abbrev os:=805355170
abbrev ot:=721599211
abbrev ou:=1879048226
abbrev ov:=65498505085
abbrev ow:=64340623419
abbrev ox:=54761045235
abbrev oy:=25081937943
abbrev oz:=212211
abbrev pa:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev pb:=31138633565
abbrev pc:=20401173696
abbrev pd:=939757112
abbrev pe:=452986587
abbrev pf:=54761041971
abbrev pg:=839065650
abbrev ph:=1073790626
abbrev pi:=1073765408
abbrev pj:=104025
abbrev pk:=939757056
abbrev pl:=838864050
abbrev pm:=46171077355
abbrev pn:=16106128335
abbrev po:=805321890
abbrev pp:=453097179
abbrev ps:=55848419328
abbrev pt:=38168166435
abbrev pu:=27263080000
abbrev pv:=25082032151
abbrev pw:=20719939603
abbrev px:=20401095891
abbrev py:=585610922974906400
abbrev qz:=1610660514
abbrev ra:=141473
abbrev rb:=1073804930
abbrev rc:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev rd:=178923
abbrev re:=174762
abbrev rf:=0x3fffffffffffffffffffffffffffffffffffff
abbrev rg:=79059
abbrev rh:=44023417449
abbrev ri:=1610615458
abbrev rj:=15974460
abbrev rk:=143395
abbrev rl:=1073798688
abbrev rm:=0x7fffffffffffffffffffffffffffffffffff
abbrev rn:=587348160
abbrev ro:=0x7fffffffffffffffffffffffffffffffff
abbrev rp:=0x3ffffffffffff
abbrev rq:=0x3ffff
abbrev rr:=1342190722
abbrev rs:=68702961600
abbrev rt:=68702703615
abbrev ru:=66521915261
abbrev rv:=62461575257
abbrev rx:=61069069824
abbrev ry:=59978547255
abbrev rz:=59056029175
abbrev r0:=57982279734
abbrev r2:=318844947
abbrev r4:=23622411648
abbrev r6:=20406154432
abbrev sc:=184746073
abbrev sd:=11995754496
abbrev se:=855850176
abbrev sf:=805367458
abbrev sg:=453097152
abbrev sh:=318768339
abbrev si:=1342178434
abbrev sj:=1342177282
abbrev sk:=64424706397
abbrev sl:=64356335355
abbrev sn:=62277222489
abbrev so:=62159822457
abbrev sp:=62159822400
abbrev sq:=57982283190
abbrev sr:=56908537152
abbrev ss:=55834771797
abbrev su:=55616683251
abbrev sv:=53435433009
abbrev sw:=52613553216
abbrev sx:=51254590447
abbrev sy:=51254397935
abbrev s2:=50164067246
abbrev s3:=45801802410
abbrev s4:=44711451200
abbrev s5:=44711283264
abbrev s6:=44023585344
abbrev s7:=38168312000
abbrev s8:=29444126427
abbrev s9:=29444126400
abbrev ta:=28991141595
abbrev tb:=26843649625
abbrev tc:=25082033623
abbrev td:=25081939415
abbrev te:=24696157655
abbrev tf:=20719862976
abbrev tg:=20401173715
abbrev th:=989859579
abbrev ti:=973319866
abbrev tj:=973316154
abbrev tk:=839068850
abbrev tm:=704817834
abbrev tn:=587345955
abbrev tp:=436315802
abbrev tq:=419534400
abbrev tr:=0x7ffffffffffffffffffffff
abbrev tu:=53737422865
abbrev tv:=52613352561
abbrev tw:=45281837129
abbrev tx:=44023582761
abbrev ty:=37581109440
abbrev tz:=32212320605
abbrev ua:=31138633536
abbrev ub:=29444015835
abbrev uc:=26843649600
abbrev ud:=20719939584
abbrev ue:=20401172499
abbrev uf:=11811160779
abbrev ug:=216372
abbrev uh:=906194358
abbrev ui:=822284337
abbrev uj:=805346848
abbrev uk:=771943342
abbrev ul:=688036416
abbrev um:=637692288
abbrev un:=503441310
abbrev uo:=318846163
abbrev uq:=1073754146
abbrev ur:=160774124091683
abbrev ut:=50528337
abbrev uu:=38168168640
abbrev uv:=19377750097
abbrev uw:=596256930
abbrev ux:=596256865
abbrev uy:=536930978
abbrev uz:=436315776
abbrev va:=369190272
abbrev vb:=369188886
abbrev vc:=658807890249128033
abbrev vd:=658803283896969377
abbrev ve:=4363141380
abbrev vf:=141409
abbrev vg:=137313
abbrev vh:=1073796608
abbrev vi:=1073771648
abbrev vj:=9722126148188387
abbrev vk:=9150170671482912
abbrev vl:=536918690
abbrev vm:=268482178
abbrev vn:=268437122
abbrev vo:=235077916
abbrev vp:=220533
abbrev vq:=184549465
abbrev vr:=0x7fffffffffffff
abbrev vs:=0x7ffffff
abbrev vt:=56908320117
abbrev vu:=45281706057
abbrev vv:=27262977600
abbrev vw:=24696063447
abbrev vx:=160773050353763
abbrev vy:=156374986528865
abbrev vz:=156373896276129
abbrev wc:=156305176533088
abbrev wd:=151976940288226
abbrev we:=151907130288225
abbrev wf:=183084
abbrev wg:=2513169168546
abbrev wh:=2509931161697
abbrev wi:=2444449695843
abbrev wj:=2444415875299
abbrev wk:=2443342129249
abbrev wl:=2443325085792
abbrev wm:=939753528
abbrev wn:=872628276
abbrev wo:=839068800
abbrev wp:=838860850
abbrev wq:=822284288
abbrev wr:=637689894
abbrev wt:=587348195
abbrev wu:=503318430
abbrev wv:=436314138
abbrev ww:=419534425
abbrev wx:=369100182
abbrev wy:=151191641
abbrev wz:=249660
abbrev xd:=203840
abbrev xe:=0x3fff
abbrev gA (k:ℕ) (s:V):Bool:=!a1 mq ou tu mg 32 k s.ls s.pz s.ws
abbrev gI:List V:=((b7 mq [] fU).filter (fun l=>d4 mq [] l&&b5 mg 32 32 8 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev De:List (ℕ×ℕ):=[(nj,8)]
abbrev fV:List E:=a9 mq ou De ky
abbrev gB (k:ℕ) (s:V):Bool:=!a1 mq ou tu mg 32 k s.ls s.pz s.ws
abbrev gJ:List V:=((b7 mq [mb] fV).filter (fun l=>d4 mq [mb] l&&b5 mg 32 32 8 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Df:List (ℕ×ℕ):=[(nj,8)]
abbrev fW:List E:=a9 mq ou Df lj
abbrev gC (k:ℕ) (s:V):Bool:=!a1 mq ou tu mg 32 k s.ls s.pz s.ws
abbrev gK:List V:=((b7 mq [lw,mb] fW).filter (fun l=>d4 mq [lw,mb] l&&b5 mg 32 32 8 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Dg:List (ℕ×ℕ):=[(sv,7),(pt,7)]
abbrev fX:List E:=a9 mq ou Dg kn
abbrev gD (k:ℕ) (s:V):Bool:=!a1 mq ou tu mg 2080 k s.ls s.pz s.ws
abbrev gL:List V:=((b7 mq [ly,lw,mb] fX).filter (fun l=>d4 mq [ly,lw,mb] l&&b5 mg 2080 2145 8 l)).map (fun l=>⟨0,Nat.sub 2145 (a8 l),l⟩)
abbrev Hv:List (ℕ×ℕ):=[(167977,4)]
abbrev vQ:List E:=a9 oa 39456 Hv J
abbrev wR (k:ℕ) (s:V):Bool:=!a1 oa 39456 131145 ny 32 k s.ls s.pz s.ws
abbrev xV:List V:=((b7 oa [] vQ).filter (b5 ny 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Hw:List (ℕ×ℕ):=[(xd,4)]
abbrev vR:List E:=a9 ng 7200 Hw J
abbrev wS (k:ℕ) (s:V):Bool:=!a1 ng 7200 196689 ny 32 k s.ls s.pz s.ws
abbrev xW:List V:=((b7 ng [] vR).filter (b5 ny 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Hx:List (ℕ×ℕ):=[(pg,6),(r2,6),(tn,6),(ui,6),(587345920,4),(839065600,4),(318844928,4),(wq,4)]
abbrev vS:List E:=a9 oc 805318690 Hx J
abbrev wT (k:ℕ) (s:V):Bool:=!a1 oc 805318690 50528273 np ma k s.ls s.pz s.ws
abbrev xX:List V:=((b7 oc [] vS).filter (b5 np ma vy 7)).map (fun l=>⟨0,Nat.sub vy (a8 l),l⟩)
abbrev Hy:List (ℕ×ℕ):=[(rh,7),(s6,6),(tx,6)]
abbrev vT:List E:=a9 og 1073781280 Hy la
abbrev wU (k:ℕ) (s:V):Bool:=!a1 og 1073781280 42949804105 np nn k s.ls s.pz s.ws
abbrev xY:List V:=((b7 og [] vT).filter (b5 np nn ra 8)).map (fun l=>⟨0,Nat.sub ra (a8 l),l⟩)
abbrev Hz:List (ℕ×ℕ):=[(37580963875,4)]
abbrev vU:List E:=a9 mr uq Hz jz
abbrev wV (k:ℕ) (s:V):Bool:=!a1 mr uq 36507353089 ny 32 k s.ls s.pz s.ws
abbrev xZ:List V:=((b7 mr [] vU).filter (b5 ny 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev Ia:List (ℕ×ℕ):=[]
abbrev vV:List E:=a9 rk 12322 Ia J
abbrev wW (k:ℕ) (s:V):Bool:=!a1 rk 12322 131073 0xff 0 k s.ls s.pz s.ws
abbrev yA:List V:=((b7 rk [] vV).filter (b5 0xff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (a8 l),l⟩)
abbrev Ib:List (ℕ×ℕ):=[(172074,4)]
abbrev vW:List E:=a9 re 43682 Ib jz
abbrev wX (k:ℕ) (s:V):Bool:=!a1 re 43682 131080 xe 32 k s.ls s.pz s.ws
abbrev yB:List V:=((b7 re [] vW).filter (b5 xe 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Ic:List (ℕ×ℕ):=[(rk,4)]
abbrev vX:List E:=a9 oq 14498 Ic kq
abbrev wY (k:ℕ) (s:V):Bool:=!a1 oq 14498 131137 rq 32 k s.ls s.pz s.ws
abbrev yC:List V:=((b7 oq [] vX).filter (b5 rq 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Id:List (ℕ×ℕ):=[(oa,7),(re,6),(oq,6)]
abbrev vY:List E:=a9 rd 47778 Id kq
abbrev wZ (k:ℕ) (s:V):Bool:=!a1 rd 47778 131145 oj nn k s.ls s.pz s.ws
abbrev yD:List V:=((b7 rd [] vY).filter (b5 oj nn 137312 7)).map (fun l=>⟨0,Nat.sub 137312 (a8 l),l⟩)
abbrev Ie:List (ℕ×ℕ):=[(tm,8),(rn,7),(ul,7),(oa,7),(tn,7)]
abbrev vZ:List E:=a9 ot vl Ie ke
abbrev xA (k:ℕ) (s:V):Bool:=!a1 ot vl 184680521 mc nf k s.ls s.pz s.ws
abbrev yE:List V:=((b7 ot [] vZ).filter (b5 mc nf 579479713 9)).map (fun l=>⟨0,Nat.sub 579479713 (a8 l),l⟩)
abbrev If:List (ℕ×ℕ):=[(79040,4)]
abbrev wA:List E:=a9 rg 13442 If kb
abbrev xB (k:ℕ) (s:V):Bool:=!a1 rg 13442 65617 ny 32 k s.ls s.pz s.ws
abbrev yF:List V:=((b7 rg [] wA).filter (b5 ny 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Ig:List (ℕ×ℕ):=[(233016,6),(pk,6)]
abbrev wB:List E:=a9 pd 805342752 Ig kk
abbrev xC (k:ℕ) (s:V):Bool:=!a1 pd 805342752 134414360 mg 2080 k s.ls s.pz s.ws
abbrev yG:List V:=((b7 pd [] wB).filter (b5 mg 2080 2210 8)).map (fun l=>⟨0,Nat.sub 2210 (a8 l),l⟩)
abbrev Ih:List (ℕ×ℕ):=[(vg,4)]
abbrev wC:List E:=a9 oq 14498 Ih J
abbrev xD (k:ℕ) (s:V):Bool:=!a1 oq 14498 131137 rq 32 k s.ls s.pz s.ws
abbrev yH:List V:=((b7 oq [] wC).filter (b5 rq 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Ii:List (ℕ×ℕ):=[(rg,6),(oq,5)]
abbrev wD:List E:=a9 oz 15522 Ii kc
abbrev xE (k:ℕ) (s:V):Bool:=!a1 oz 15522 196689 mg 2080 k s.ls s.pz s.ws
abbrev yI:List V:=((b7 oz [] wD).filter (b5 mg 2080 2209 7)).map (fun l=>⟨0,Nat.sub 2209 (a8 l),l⟩)
abbrev Ij:List (ℕ×ℕ):=[(79040,4)]
abbrev wE:List E:=a9 nz 268448896 Ij kc
abbrev xF (k:ℕ) (s:V):Bool:=!a1 nz 268448896 50397248 ny 32 k s.ls s.pz s.ws
abbrev yJ:List V:=((b7 nz [] wE).filter (b5 ny 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev Ik:List (ℕ×ℕ):=[(402753024,4)]
abbrev wF:List E:=a9 pk 805342720 Ik (B 4077)
abbrev xG (k:ℕ) (s:V):Bool:=!a1 pk 805342720 134414336 rq 32 k s.ls s.pz s.ws
abbrev yK:List V:=((b7 pk [] wF).filter (b5 rq 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (a8 l),l⟩)
abbrev Il:List (ℕ×ℕ):=[(wp,4)]
abbrev wG:List E:=a9 pg 805314594 Il lc
abbrev xH (k:ℕ) (s:V):Bool:=!a1 pg 805314594 33751056 ny 32 k s.ls s.pz s.ws
abbrev yL:List V:=((b7 pg [] wG).filter (b5 ny 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (a8 l),l⟩)
abbrev Im:List (ℕ×ℕ):=[(155686,4)]
abbrev wH:List E:=a9 nq 24610 Im jz
abbrev xI (k:ℕ) (s:V):Bool:=!a1 nq 24610 40802320388 ny 32 k s.ls s.pz s.ws
abbrev yM:List V:=((b7 nq [] wH).filter (b5 ny 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev In:List (ℕ×ℕ):=[(ng,6)]
abbrev wI:List E:=a9 oz 15522 In J
abbrev xJ (k:ℕ) (s:V):Bool:=!a1 oz 15522 196689 mg 32 k s.ls s.pz s.ws
abbrev yN:List V:=((b7 oz [] wI).filter (b5 mg 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Io:List (ℕ×ℕ):=[(nz,6),(tq,6),(uz,5)]
abbrev wJ:List E:=a9 sg 268482176 Io kb
abbrev xK (k:ℕ) (s:V):Bool:=!a1 sg 268482176 184614976 mg nn k s.ls s.pz s.ws
abbrev yO:List V:=((b7 sg [] wJ).filter (b5 mg nn 137248 6)).map (fun l=>⟨0,Nat.sub 137248 (a8 l),l⟩)
abbrev Cw:List (ℕ×ℕ):=[(tk,8),(oz,8),(rn,7),(nz,7),(pl,6)]
abbrev cL:List E:=a9 mw po Cw kt
abbrev cR (k:ℕ) (s:V):Bool:=!a1 mw po ut mc nf k s.ls s.pz s.ws
abbrev dC:List V:=((b7 mw [] cL).filter (fun l=>d4 mw [] l&&b5 mc nf ux 9 l)).map (fun l=>⟨0,Nat.sub ux (a8 l),l⟩)
abbrev Cx:List (ℕ×ℕ):=[(oq,8)]
abbrev cM:List E:=a9 mw po Cx (B 1919)
abbrev cS (k:ℕ) (s:V):Bool:=!a1 mw po ut mc 32 k s.ls s.pz s.ws
abbrev dD:List V:=((b7 mw [4032] cM).filter (fun l=>d4 mw [4032] l&&b5 mc 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Cy:List (ℕ×ℕ):=[(pg,8)]
abbrev cN:List E:=a9 mw po Cy lc
abbrev cT (k:ℕ) (s:V):Bool:=!a1 mw po ut mc 32 k s.ls s.pz s.ws
abbrev dE:List V:=((b7 mw [lv,4032] cN).filter (fun l=>d4 mw [lv,4032] l&&b5 mc 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Cz:List (ℕ×ℕ):=[(oz,9)]
abbrev cO:List E:=a9 mw po Cz lf
abbrev cU (k:ℕ) (s:V):Bool:=!a1 mw po ut mc 32 k s.ls s.pz s.ws
abbrev dF:List V:=((b7 mw [mj,lv,4032] cO).filter (fun l=>d4 mw [mj,lv,4032] l&&b5 mc 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Da:List (ℕ×ℕ):=[(pg,7),(r2,6),(sh,6),(oz,7),(tn,6),(nz,6),(pl,6),(wt,7)]
abbrev cP:List E:=a9 mw po Da kg
abbrev cV (k:ℕ) (s:V):Bool:=!a1 mw po ut mc ma k s.ls s.pz s.ws
abbrev dG:List V:=((b7 mw [oi,mj,lv,4032] cP).filter (fun l=>d4 mw [oi,mj,lv,4032] l&&b5 mc ma wd 9 l)).map (fun l=>⟨0,Nat.sub wd (a8 l),l⟩)
abbrev Ip:List (ℕ×ℕ):=[(nz,7),(pc,7),(tf,6)]
abbrev wK:List E:=a9 ni 1342190720 Ip kc
abbrev xL (k:ℕ) (s:V):Bool:=!a1 ni 1342190720 19377750080 np nn k s.ls s.pz s.ws
abbrev yP:List V:=((b7 ni [] wK).filter (b5 np nn vf 8)).map (fun l=>⟨0,Nat.sub vf (a8 l),l⟩)
abbrev Iq:List (ℕ×ℕ):=[]
abbrev wL:List E:=a9 nj sj Iq jz
abbrev xM (k:ℕ) (s:V):Bool:=!a1 nj sj 19377684497 rq 0 k s.ls s.pz s.ws
abbrev yQ:List V:=((b7 nj [] wL).filter (b5 rq 0 0 5)).map (fun l=>⟨0,Nat.sub 0 (a8 l),l⟩)
abbrev Ir:List (ℕ×ℕ):=[(nj,6)]
abbrev wM:List E:=a9 oy sj Ir kl
abbrev xN (k:ℕ) (s:V):Bool:=!a1 oy sj 23739760661 vs 32 k s.ls s.pz s.ws
abbrev yR:List V:=((b7 oy [] wM).filter (b5 vs 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Is:List (ℕ×ℕ):=[(pt,6)]
abbrev wN:List E:=a9 oh 1610612770 Is jz
abbrev xO (k:ℕ) (s:V):Bool:=!a1 oh 1610612770 40919629829 oj 32 k s.ls s.pz s.ws
abbrev yS:List V:=((b7 oh [] wN).filter (b5 oj 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev It:List (ℕ×ℕ):=[(oy,7),(22900985877,7),(r2,6),(7516221447,6),(ud,6),(ue,6)]
abbrev wO:List E:=a9 pv 1342205954 It kd
abbrev xP (k:ℕ) (s:V):Bool:=!a1 pv 1342205954 23739826197 mt lv k s.ls s.pz s.ws
abbrev yT:List V:=((b7 pv [] wO).filter (b5 mt lv 37086701665 8)).map (fun l=>⟨0,Nat.sub 37086701665 (a8 l),l⟩)
abbrev Iu:List (ℕ×ℕ):=[(uu,6),(rh,6),(s5,6)]
abbrev wP:List E:=a9 nh ri Iu kh
abbrev xQ (k:ℕ) (s:V):Bool:=!a1 nh ri vu mc nn k s.ls s.pz s.ws
abbrev yU:List V:=((b7 nh [] wP).filter (b5 mc nn 141474 8)).map (fun l=>⟨0,Nat.sub 141474 (a8 l),l⟩)
abbrev Iv:List (ℕ×ℕ):=[(104000,4)]
abbrev wQ:List E:=a9 pj 38400 Iv J
abbrev xR (k:ℕ) (s:V):Bool:=!a1 pj 38400 65625 ny 32 k s.ls s.pz s.ws
abbrev yV:List V:=((b7 pj [] wQ).filter (b5 ny 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Di:List (ℕ×ℕ):=[(tf,6),(px,6),(sh,5),(18538824768,4),(3221225667,4)]
abbrev gT:List E:=a9 ob si Di kb
abbrev jV (k:ℕ) (s:V):Bool:=!a1 ob si 19377684561 mg nf k s.ls s.pz s.ws
abbrev nB:List V:=((b7 ob [] gT).filter (b5 mg nf 596519009 7)).map (fun l=>⟨0,Nat.sub 596519009 (a8 l),l⟩)
abbrev Dj:List (ℕ×ℕ):=[(mq,8)]
abbrev gU:List E:=a9 ry ou Dj ke
abbrev jW (k:ℕ) (s:V):Bool:=!a1 ry ou 58099499029 rp 32 k s.ls s.pz s.ws
abbrev nC:List V:=((b7 ry [] gU).filter (b5 rp 32 32 8)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Dk:List (ℕ×ℕ):=[(nj,6)]
abbrev gV:List E:=a9 oy sj Dk jz
abbrev jX (k:ℕ) (s:V):Bool:=!a1 oy sj 23739760661 vs 32 k s.ls s.pz s.ws
abbrev nD:List V:=((b7 oy [] gV).filter (b5 vs 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Dl:List (ℕ×ℕ):=[(nq,6)]
abbrev gW:List E:=a9 r0 24610 Dl jz
abbrev jY (k:ℕ) (s:V):Bool:=!a1 r0 24610 57982255124 oj 32 k s.ls s.pz s.ws
abbrev nE:List V:=((b7 r0 [] gW).filter (b5 oj 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Dm:List (ℕ×ℕ):=[(29444014107,7),(62159585337,7),(63250104378,7)]
abbrev gX:List E:=a9 ow ou Dm ld
abbrev jZ (k:ℕ) (s:V):Bool:=!a1 ow ou 62461575193 rp nn k s.ls s.pz s.ws
abbrev nF:List V:=((b7 ow [] gX).filter (b5 rp nn vg 8)).map (fun l=>⟨0,Nat.sub vg (a8 l),l⟩)
abbrev Dn:List (ℕ×ℕ):=[(s5,6),(uf,6),(pt,6)]
abbrev gY:List E:=a9 nh ri Dn J
abbrev kA (k:ℕ) (s:V):Bool:=!a1 nh ri vu mc nn k s.ls s.pz s.ws
abbrev nG:List V:=((b7 nh [] gY).filter (b5 mc nn vg 7)).map (fun l=>⟨0,Nat.sub vg (a8 l),l⟩)
abbrev Do:List (ℕ×ℕ):=[(sv,6),(pt,6)]
abbrev gZ:List E:=a9 mq ou Do J
abbrev kB (k:ℕ) (s:V):Bool:=!a1 mq ou tu mg 2080 k s.ls s.pz s.ws
abbrev nH:List V:=((b7 mq [] gZ).filter (b5 mg 2080 2080 6)).map (fun l=>⟨0,Nat.sub 2080 (a8 l),l⟩)
abbrev Dp:List (ℕ×ℕ):=[(sh,5)]
abbrev hB:List E:=a9 pe vn Dp J
abbrev kC (k:ℕ) (s:V):Bool:=!a1 pe vn vq mg 32 k s.ls s.pz s.ws
abbrev nI:List V:=((b7 pe [] hB).filter (b5 mg 32 32 5)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Dq:List (ℕ×ℕ):=[(pe,6)]
abbrev hC:List E:=a9 th 805310114 Dq J
abbrev kD (k:ℕ) (s:V):Bool:=!a1 th 805310114 vq od 32 k s.ls s.pz s.ws
abbrev nJ:List V:=((b7 th [] hC).filter (b5 od 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev W2:List (ℕ×ℕ):=[(ub,9)]
abbrev Sd:List E:=a9 mf ol W2 kg
abbrev Uh (k:ℕ) (s:V):Bool:=!a1 mf ol rv lr 32 k s.ls s.pz s.ws
abbrev Xb:List V:=((b7 mf [] Sd).filter (fun l=>d4 mf [] l&&b5 lr 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev W3:List (ℕ×ℕ):=[(nh,9)]
abbrev Se:List E:=a9 mf ol W3 ll
abbrev Ui (k:ℕ) (s:V):Bool:=!a1 mf ol rv lr 32 k s.ls s.pz s.ws
abbrev Xc:List V:=((b7 mf [ly] Se).filter (fun l=>d4 mf [ly] l&&b5 lr 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev W4:List (ℕ×ℕ):=[(ow,9)]
abbrev Sf:List E:=a9 mf ol W4 ke
abbrev Uj (k:ℕ) (s:V):Bool:=!a1 mf ol rv lr 32 k s.ls s.pz s.ws
abbrev Xd:List V:=((b7 mf [4032,ly] Sf).filter (fun l=>d4 mf [4032,ly] l&&b5 lr 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev W5:List (ℕ×ℕ):=[(ow,9)]
abbrev Sg:List E:=a9 mf ol W5 kx
abbrev Uk (k:ℕ) (s:V):Bool:=!a1 mf ol rv lr 32 k s.ls s.pz s.ws
abbrev Xe:List V:=((b7 mf [lv,ly] Sg).filter (fun l=>d4 mf [lv,ly] l&&b5 lr 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev W6:List (ℕ×ℕ):=[(sv,6),(px,6),(nh,8),(pl,6),(nj,6)]
abbrev Sh:List E:=a9 mf ol W6 jz
abbrev Ul (k:ℕ) (s:V):Bool:=!a1 mf ol rv lr nf k s.ls s.pz s.ws
abbrev Xf:List V:=((b7 mf [lz,lv,ly] Sh).filter (fun l=>d4 mf [lz,lv,ly] l&&b5 lr nf 596515043 9 l)).map (fun l=>⟨0,Nat.sub 596515043 (a8 l),l⟩)
abbrev W7:List (ℕ×ℕ):=[(ub,9)]
abbrev Si:List E:=a9 mf ol W7 kp
abbrev Um (k:ℕ) (s:V):Bool:=!a1 mf ol rv lr 32 k s.ls s.pz s.ws
abbrev Xg:List V:=((b7 mf [63,lv,ly] Si).filter (fun l=>d4 mf [63,lv,ly] l&&b5 lr 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev W8:List (ℕ×ℕ):=[(s5,6),(vv,6),(rh,6),(mq,7),(th,7),(54525952050,5),(uu,6)]
abbrev Sj:List E:=a9 mf ol W8 J
abbrev Un (k:ℕ) (s:V):Bool:=!a1 mf ol rv lr nu k s.ls s.pz s.ws
abbrev Xh:List V:=((b7 mf [lw,63,lv,ly] Sj).filter (fun l=>d4 mf [lw,63,lv,ly] l&&b5 lr nu wj 9 l)).map (fun l=>⟨0,Nat.sub wj (a8 l),l⟩)
abbrev Dr:List (ℕ×ℕ):=[(rn,6),(nz,6),(wo,5),(xd,4),(wq,4)]
abbrev hE:List E:=a9 se 805321856 Dr J
abbrev kE (k:ℕ) (s:V):Bool:=!a1 se 805321856 50528320 mg nf k s.ls s.pz s.ws
abbrev nK:List V:=((b7 se [] hE).filter (b5 mg nf 579475488 6)).map (fun l=>⟨0,Nat.sub 579475488 (a8 l),l⟩)
abbrev Ds:List (ℕ×ℕ):=[(oa,6),(oq,5)]
abbrev hG:List E:=a9 rd 47778 Ds J
abbrev kF (k:ℕ) (s:V):Bool:=!a1 rd 47778 131145 oj 2080 k s.ls s.pz s.ws
abbrev nL:List V:=((b7 rd [] hG).filter (b5 oj 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (a8 l),l⟩)
abbrev Dt:List (ℕ×ℕ):=[(oc,8),(se,7),(tk,7),(oz,7),(ng,6),(nz,6),(rn,6),(wo,5)]
abbrev hH:List E:=a9 mw po Dt J
abbrev kG (k:ℕ) (s:V):Bool:=!a1 mw po ut mc ma k s.ls s.pz s.ws
abbrev nM:List V:=((b7 mw [] hH).filter (b5 mc ma wc 8)).map (fun l=>⟨0,Nat.sub wc (a8 l),l⟩)
abbrev Du:List (ℕ×ℕ):=[(ng,6),(ug,6),(87360,4),(nx,4),(153920,4)]
abbrev hJ:List E:=a9 vp 23584 Du J
abbrev kH (k:ℕ) (s:V):Bool:=!a1 vp 23584 196949 mg nf k s.ls s.pz s.ws
abbrev nN:List V:=((b7 vp [] hJ).filter (b5 mg nf 579479584 6)).map (fun l=>⟨0,Nat.sub 579479584 (a8 l),l⟩)
abbrev Dv:List (ℕ×ℕ):=[(mr,6),(ue,5)]
abbrev hO:List E:=a9 pf uq Dv J
abbrev kI (k:ℕ) (s:V):Bool:=!a1 pf uq 53687287825 mg 2080 k s.ls s.pz s.ws
abbrev nO:List V:=((b7 pf [] hO).filter (b5 mg 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (a8 l),l⟩)
abbrev Dw:List (ℕ×ℕ):=[(og,8),(39728601445,7),(47244823340,7),(ms,6),(wf,6),(oo,6)]
abbrev hQ:List E:=a9 om 1073797664 Dw J
abbrev kJ (k:ℕ) (s:V):Bool:=!a1 om 1073797664 47244771661 mc lv k s.ls s.pz s.ws
abbrev nP:List V:=((b7 om [] hQ).filter (b5 mc lv 37086697568 8)).map (fun l=>⟨0,Nat.sub 37086697568 (a8 l),l⟩)
abbrev Dx:List (ℕ×ℕ):=[(pm,9),(61203521145,9)]
abbrev hU:List E:=a9 mo ph Dx J
abbrev kK (k:ℕ) (s:V):Bool:=!a1 mo ph sn md 2080 k s.ls s.pz s.ws
abbrev nQ:List V:=((b7 mo [] hU).filter (b5 md 2080 2080 9)).map (fun l=>⟨0,Nat.sub 2080 (a8 l),l⟩)
abbrev W9:List (ℕ×ℕ):=[(tq,7),(ng,6),(wm,6)]
abbrev Sk:List E:=a9 nm uj W9 kp
abbrev Uo (k:ℕ) (s:V):Bool:=!a1 nm uj wy ml nn k s.ls s.pz s.ws
abbrev Xi:List V:=((b7 nm [] Sk).filter (fun l=>d4 nm [] l&&b5 ml nn ra 8 l)).map (fun l=>⟨0,Nat.sub ra (a8 l),l⟩)
abbrev X0:List (ℕ×ℕ):=[(ui,7),(ng,7)]
abbrev Sl:List E:=a9 nm uj X0 kl
abbrev Up (k:ℕ) (s:V):Bool:=!a1 nm uj wy ml 2080 k s.ls s.pz s.ws
abbrev Xj:List V:=((b7 nm [lw] Sl).filter (fun l=>d4 nm [lw] l&&b5 ml 2080 2145 8 l)).map (fun l=>⟨0,Nat.sub 2145 (a8 l),l⟩)
abbrev X1:List (ℕ×ℕ):=[(pd,7),(oa,6),(wm,6),(ul,6),(ww,7),(ui,6),(956538432,7),(ng,6),(671252520,4),(688033792,4)]
abbrev Sm:List E:=a9 nm uj X1 J
abbrev Uq (k:ℕ) (s:V):Bool:=!a1 nm uj wy ml py k s.ls s.pz s.ws
abbrev Xk:List V:=((b7 nm [mb,lw] Sm).filter (fun l=>d4 nm [mb,lw] l&&b5 ml py vd 8 l)).map (fun l=>⟨0,Nat.sub vd (a8 l),l⟩)
abbrev Dy:List (ℕ×ℕ):=[(ug,6)]
abbrev hV:List E:=a9 oe 19488 Dy jz
abbrev kL (k:ℕ) (s:V):Bool:=!a1 oe 19488 55834771732 oj 32 k s.ls s.pz s.ws
abbrev nR:List V:=((b7 oe [] hV).filter (b5 oj 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Dz:List (ℕ×ℕ):=[(ug,7),(56908533813,7),(nt,6),(oo,6)]
abbrev hW:List E:=a9 mn pi Dz km
abbrev kM (k:ℕ) (s:V):Bool:=!a1 mn pi ss mt nl k s.ls s.pz s.ws
abbrev nS:List V:=((b7 mn [] hW).filter (b5 mt nl 9054305 8)).map (fun l=>⟨0,Nat.sub 9054305 (a8 l),l⟩)
abbrev Ea:List (ℕ×ℕ):=[(s4,8)]
abbrev hX:List E:=a9 sp 1879088640 Ea ks
abbrev kN (k:ℕ) (s:V):Bool:=!a1 sp 1879088640 60280733760 ml 32 k s.ls s.pz s.ws
abbrev nT:List V:=((b7 sp [] hX).filter (b5 ml 32 32 8)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Eb:List (ℕ×ℕ):=[(tp,7),(ww,7),(wv,6),(tq,6),(pe,6),(pj,5),(uz,5)]
abbrev hY:List E:=a9 pp vm Eb ks
abbrev kO (k:ℕ) (s:V):Bool:=!a1 pp vm 184615001 ml nu k s.ls s.pz s.ws
abbrev nU:List V:=((b7 pp [] hY).filter (b5 ml nu wk 8)).map (fun l=>⟨0,Nat.sub wk (a8 l),l⟩)
abbrev Ec:List (ℕ×ℕ):=[(tj,8),(pd,7),(tk,7),(tm,7),(tp,7),(704817792,5),(pk,5)]
abbrev hZ:List E:=a9 ti 805351074 Ec J
abbrev kP (k:ℕ) (s:V):Bool:=!a1 ti 805351074 167968792 mt nu k s.ls s.pz s.ws
abbrev nV:List V:=((b7 ti [] hZ).filter (b5 mt nu wl 8)).map (fun l=>⟨0,Nat.sub wl (a8 l),l⟩)
abbrev Ed:List (ℕ×ℕ):=[(ud,7),(r2,7),(nj,6)]
abbrev iA:List E:=a9 pw 1342189570 Ed ko
abbrev kQ (k:ℕ) (s:V):Bool:=!a1 pw 1342189570 19377750033 mg nn k s.ls s.pz s.ws
abbrev nW:List V:=((b7 pw [] iA).filter (b5 mg nn vf 8)).map (fun l=>⟨0,Nat.sub vf (a8 l),l⟩)
abbrev Ee:List (ℕ×ℕ):=[(pc,7),(7516221888,6),(r4,6)]
abbrev iB:List E:=a9 nr vi Ee kc
abbrev kR (k:ℕ) (s:V):Bool:=!a1 nr vi 23622385984 np nn k s.ls s.pz s.ws
abbrev nX:List V:=((b7 nr [] iB).filter (b5 np nn ra 8)).map (fun l=>⟨0,Nat.sub ra (a8 l),l⟩)
abbrev X2:List (ℕ×ℕ):=[(uo,9)]
abbrev Sn:List E:=a9 my rr X2 kv
abbrev Ur (k:ℕ) (s:V):Bool:=!a1 my rr uv od 32 k s.ls s.pz s.ws
abbrev Xl:List V:=((b7 my [] Sn).filter (fun l=>d4 my [] l&&b5 od 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev X3:List (ℕ×ℕ):=[(ni,9)]
abbrev So:List E:=a9 my rr X3 kt
abbrev Us (k:ℕ) (s:V):Bool:=!a1 my rr uv od 32 k s.ls s.pz s.ws
abbrev Xm:List V:=((b7 my [lw] So).filter (fun l=>d4 my [lw] l&&b5 od 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev X4:List (ℕ×ℕ):=[(pc,8)]
abbrev Sp:List E:=a9 my rr X4 li
abbrev Ut (k:ℕ) (s:V):Bool:=!a1 my rr uv od 32 k s.ls s.pz s.ws
abbrev Xn:List V:=((b7 my [ly,lw] Sp).filter (fun l=>d4 my [ly,lw] l&&b5 od 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev X5:List (ℕ×ℕ):=[(ob,8),(pc,7),(rg,6),(nz,6)]
abbrev Sq:List E:=a9 my rr X5 kb
abbrev Uu (k:ℕ) (s:V):Bool:=!a1 my rr uv od nl k s.ls s.pz s.ws
abbrev Xo:List V:=((b7 my [mb,ly,lw] Sq).filter (fun l=>d4 my [mb,ly,lw] l&&b5 od nl 9320609 9 l)).map (fun l=>⟨0,Nat.sub 9320609 (a8 l),l⟩)
abbrev Ef:List (ℕ×ℕ):=[(ni,8),(pu,8),(r2,6),(uf,6),(px,6),(wv,6)]
abbrev iC:List E:=a9 s8 1342224002 Ef J
abbrev kS (k:ℕ) (s:V):Bool:=!a1 s8 1342224002 28101902425 lr lv k s.ls s.pz s.ws
abbrev nY:List V:=((b7 s8 [] iC).filter (b5 lr lv 38177486945 9)).map (fun l=>⟨0,Nat.sub 38177486945 (a8 l),l⟩)
abbrev X6:List (ℕ×ℕ):=jo
abbrev Sr:List E:=a9 lx mx X6 ky
abbrev Uv (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Xp:List V:=((b7 lx [] Sr).filter (fun l=>d4 lx [] l&&b5 lu 32 34 11 l)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev X7:List (ℕ×ℕ):=[(s4,8)]
abbrev Ss:List E:=a9 lx mx X7 (B 4061)
abbrev Uw (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Xq:List V:=((b7 lx [lw] Ss).filter (fun l=>d4 lx [lw] l&&b5 lu 32 35 11 l)).map (fun l=>⟨0,Nat.sub 35 (a8 l),l⟩)
abbrev X8:List (ℕ×ℕ):=[(og,9)]
abbrev Su:List E:=a9 lx mx X8 la
abbrev Ux (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Xr:List V:=((b7 lx [4032,lw] Su).filter (fun l=>d4 lx [4032,lw] l&&b5 lu 32 34 11 l)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev X9:List (ℕ×ℕ):=jo
abbrev Sv:List E:=a9 lx mx X9 kn
abbrev Uy (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Xs:List V:=((b7 lx [lz,4032,lw] Sv).filter (fun l=>d4 lx [lz,4032,lw] l&&b5 lu 32 34 11 l)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev Y0:List (ℕ×ℕ):=[(ot,10)]
abbrev Sw:List E:=a9 lx mx Y0 ke
abbrev Uz (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Xt:List V:=((b7 lx [me] Sw).filter (fun l=>d4 lx [me] l&&b5 lu 32 33 11 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Y1:List (ℕ×ℕ):=[(tp,9)]
abbrev Sx:List E:=a9 lx mx Y1 kv
abbrev Va (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Xu:List V:=((b7 lx [lv,me] Sx).filter (fun l=>d4 lx [lv,me] l&&b5 lu 32 34 11 l)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev Y2:List (ℕ×ℕ):=jp
abbrev Sy:List E:=a9 lx mx Y2 kp
abbrev Vb (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Xv:List V:=((b7 lx [4032,lv,me] Sy).filter (fun l=>d4 lx [4032,lv,me] l&&b5 lu 32 34 11 l)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev U5:List (ℕ×ℕ):=[(mw,10)]
abbrev Oh:List E:=a9 lx mx U5 kg
abbrev Oy (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Qf:List V:=((b7 lx [lw,lv,me] Oh).filter (fun l=>d4 lx [lw,lv,me] l&&b5 lu 32 33 11 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev U6:List (ℕ×ℕ):=[(pu,9)]
abbrev Oi:List E:=a9 lx mx U6 lk
abbrev Oz (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Qg:List V:=((b7 lx [ly,lw,lv,me] Oi).filter (fun l=>d4 lx [ly,lw,lv,me] l&&b5 lu 32 34 11 l)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev U7:List (ℕ×ℕ):=[(tj,9)]
abbrev Oj:List E:=a9 lx mx U7 kx
abbrev Pa (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Qh:List V:=((b7 lx [4032,ly,lw,lv,me] Oj).filter (fun l=>d4 lx [4032,ly,lw,lv,me] l&&b5 lu 32 34 11 l)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev U8:List (ℕ×ℕ):=[(mf,10),(mo,10),(46892494891,9),(nm,9),(62159818809,9),(sp,9),(pp,9),(ti,9)]
abbrev Ok:List E:=a9 lx mx U8 ks
abbrev Pb (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu ma k s.ls s.pz s.ws
abbrev Qi:List V:=((b7 lx [63,4032,ly,lw,lv,me] Ok).filter (fun l=>d4 lx [63,4032,ly,lw,lv,me] l&&b5 lu ma we 11 l)).map (fun l=>⟨0,Nat.sub we (a8 l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(ng,7),(ni,8),(mq,9),(og,8)]
abbrev Ol:List E:=a9 lx mx U9 kl
abbrev Pc (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu nl k s.ls s.pz s.ws
abbrev Qj:List V:=((b7 lx [lz,ly,lw,lv,me] Ol).filter (fun l=>d4 lx [lz,ly,lw,lv,me] l&&b5 lu nl 9316580 11 l)).map (fun l=>⟨0,Nat.sub 9316580 (a8 l),l⟩)
abbrev V0:List (ℕ×ℕ):=dj
abbrev Om:List E:=a9 lx mx V0 kq
abbrev Pd (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Qk:List V:=((b7 lx [mb,lz,ly,lw,lv,me] Om).filter (fun l=>d4 lx [mb,lz,ly,lw,lv,me] l&&b5 lu 32 33 11 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(r2,7)]
abbrev On:List E:=a9 lx mx V1 (B 4078)
abbrev Pe (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Ql:List V:=((b7 lx [oi,mb,lz,ly,lw,lv,me] On).filter (fun l=>d4 lx [oi,mb,lz,ly,lw,lv,me] l&&b5 lu 32 36 11 l)).map (fun l=>⟨0,Nat.sub 36 (a8 l),l⟩)
abbrev V2:List (ℕ×ℕ):=dj
abbrev Oo:List E:=a9 lx mx V2 (B 4092)
abbrev Pf (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Qm:List V:=((b7 lx [mj,oi,mb,lz,ly,lw,lv,me] Oo).filter (fun l=>d4 lx [mj,oi,mb,lz,ly,lw,lv,me] l&&b5 lu 32 33 11 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(mr,7),(tx,7),(tj,8),(mf,10),(s8,10),(oc,8)]
abbrev Op:List E:=a9 lx mx V3 jz
abbrev Pg (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu lv k s.ls s.pz s.ws
abbrev Qn:List V:=((b7 lx [4032,mj,oi,mb,lz,ly,lw,lv,me] Op).filter (fun l=>d4 lx [4032,mj,oi,mb,lz,ly,lw,lv,me] l&&b5 lu lv 38143408420 11 l)).map (fun l=>⟨0,Nat.sub 38143408420 (a8 l),l⟩)
abbrev V4:List (ℕ×ℕ):=jp
abbrev Oq:List E:=a9 lx mx V4 ko
abbrev Ph (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Qo:List V:=((b7 lx [63,oi,mb,lz,ly,lw,lv,me] Oq).filter (fun l=>d4 lx [63,oi,mb,lz,ly,lw,lv,me] l&&b5 lu 32 34 11 l)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev V5:List (ℕ×ℕ):=dj
abbrev Os:List E:=a9 lx mx V5 kb
abbrev Pi (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev Qp:List V:=((b7 lx [mj,63,oi,mb,lz,ly,lw,lv,me] Os).filter (fun l=>d4 lx [mj,63,oi,mb,lz,ly,lw,lv,me] l&&b5 lu 32 33 11 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev V6:List (ℕ×ℕ):=[(38168309795,8),(og,8),(tj,8),(mf,10),(oc,8),(s7,8),(pu,8),(nm,9),(ox,9)]
abbrev Ot:List E:=a9 lx mx V6 J
abbrev Pj (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu vk k s.ls s.pz s.ws
abbrev Qq:List V:=((b7 lx [4032,mj,63,oi,mb,lz,ly,lw,lv,me] Ot).filter (fun l=>d4 lx [4032,mj,63,oi,mb,lz,ly,lw,lv,me] l&&b5 lu vk vj 11 l)).map (fun l=>⟨0,Nat.sub vj (a8 l),l⟩)
abbrev Eg:List (ℕ×ℕ):=[(tm,8),(um,7),(wf,7),(738380544,7)]
abbrev iD:List E:=a9 uk uy Eg kh
abbrev kT (k:ℕ) (s:V):Bool:=!a1 uk uy 235012364 mc nl k s.ls s.pz s.ws
abbrev nZ:List V:=((b7 uk [] iD).filter (b5 mc nl 9054369 9)).map (fun l=>⟨0,Nat.sub 9054369 (a8 l),l⟩)
abbrev Eh:List (ℕ×ℕ):=[(uk,10)]
abbrev iE:List E:=a9 s2 uy Eh kh
abbrev kU (k:ℕ) (s:V):Bool:=!a1 s2 uy 49627136268 lr 32 k s.ls s.pz s.ws
abbrev oA:List V:=((b7 s2 [] iE).filter (b5 lr 32 32 10)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Ei:List (ℕ×ℕ):=[(nh,9)]
abbrev iF:List E:=a9 sy ri Ei kh
abbrev kV (k:ℕ) (s:V):Bool:=!a1 sy ri 49643782477 tr 32 k s.ls s.pz s.ws
abbrev oB:List V:=((b7 sy [] iF).filter (b5 tr 32 32 9)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Ej:List (ℕ×ℕ):=[(s2,11),(sy,10),(ot,10),(oo,8)]
abbrev iG:List E:=a9 sx 1610676898 Ej kh
abbrev kW (k:ℕ) (s:V):Bool:=!a1 sx 1610676898 49643913549 rc nl k s.ls s.pz s.ws
abbrev oC:List V:=((b7 sx [] iG).filter (b5 rc nl 9578657 12)).map (fun l=>⟨0,Nat.sub 9578657 (a8 l),l⟩)
abbrev Ek:List (ℕ×ℕ):=[(uo,9),(369190294,9),(nt,8),(ob,8),(pc,7),(nz,7),(va,7)]
abbrev iH:List E:=a9 tc 1342207106 Ek kf
abbrev kX (k:ℕ) (s:V):Bool:=!a1 tc 1342207106 23739826517 mz nu k s.ls s.pz s.ws
abbrev oD:List V:=((b7 tc [] iH).filter (b5 mz nu wg 11)).map (fun l=>⟨0,Nat.sub wg (a8 l),l⟩)
abbrev El:List (ℕ×ℕ):=[]
abbrev iI:List E:=a9 s3 536873634 El kk
abbrev kY (k:ℕ) (s:V):Bool:=!a1 s3 536873634 45264928776 np 0 k s.ls s.pz s.ws
abbrev oE:List V:=((b7 s3 [] iI).filter (b5 np 0 0 6)).map (fun l=>⟨0,Nat.sub 0 (a8 l),l⟩)
abbrev Em:List (ℕ×ℕ):=[(s3,7),(s5,6),(uf,6)]
abbrev iJ:List E:=a9 nh ri Em kk
abbrev kZ (k:ℕ) (s:V):Bool:=!a1 nh ri vu mc nn k s.ls s.pz s.ws
abbrev oF:List V:=((b7 nh [] iJ).filter (b5 mc nn ra 8)).map (fun l=>⟨0,Nat.sub ra (a8 l),l⟩)
abbrev En:List (ℕ×ℕ):=[(62159588985,9),(pu,9),(og,9),(pd,9)]
abbrev iK:List E:=a9 so 1879088672 En kk
abbrev lA (k:ℕ) (s:V):Bool:=!a1 so 1879088672 60280733785 lr nl k s.ls s.pz s.ws
abbrev oG:List V:=((b7 so [] iK).filter (b5 lr nl 9054370 11)).map (fun l=>⟨0,Nat.sub 9054370 (a8 l),l⟩)
abbrev Eo:List (ℕ×ℕ):=[(wn,7),(vb,7),(um,6),(wr,6)]
abbrev iL:List E:=a9 uh 805334178 Eo kz
abbrev lB (k:ℕ) (s:V):Bool:=!a1 uh 805334178 100860180 mc nl k s.ls s.pz s.ws
abbrev oH:List V:=((b7 uh [] iL).filter (b5 mc nl 9320610 9)).map (fun l=>⟨0,Nat.sub 9320610 (a8 l),l⟩)
abbrev Ep:List (ℕ×ℕ):=[(13844532,7),(11714604,6),(7454748,6)]
abbrev iM:List E:=a9 rj 14729248 Ep ku
abbrev lC (k:ℕ) (s:V):Bool:=!a1 rj 14729248 1245212 np nn k s.ls s.pz s.ws
abbrev oI:List V:=((b7 rj [] iM).filter (b5 np nn ra 8)).map (fun l=>⟨0,Nat.sub ra (a8 l),l⟩)
abbrev Eq:List (ℕ×ℕ):=[]
abbrev iN:List E:=a9 sd 1073786880 Eq (B 4047)
abbrev lD (k:ℕ) (s:V):Bool:=!a1 sd 1073786880 10921967616 ny 0 k s.ls s.pz s.ws
abbrev oJ:List V:=((b7 sd [] iN).filter (b5 ny 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (a8 l),l⟩)
abbrev Er:List (ℕ×ℕ):=[(sh,5)]
abbrev iO:List E:=a9 pe vn Er kl
abbrev lE (k:ℕ) (s:V):Bool:=!a1 pe vn vq mg 32 k s.ls s.pz s.ws
abbrev oK:List V:=((b7 pe [] iO).filter (b5 mg 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Es:List (ℕ×ℕ):=[(wu,7),(469878556,7),(vb,6),(va,6),(wx,5)]
abbrev iP:List E:=a9 un 268494466 Es km
abbrev lF (k:ℕ) (s:V):Bool:=!a1 un 268494466 234946844 ml nf k s.ls s.pz s.ws
abbrev oL:List V:=((b7 un [] iP).filter (b5 ml nf ux 8)).map (fun l=>⟨0,Nat.sub ux (a8 l),l⟩)
abbrev Y3:List (ℕ×ℕ):=[(uh,10)]
abbrev Sz:List E:=a9 nd sf Y3 kz
abbrev Vc (k:ℕ) (s:V):Bool:=!a1 nd sf vo lr 32 k s.ls s.pz s.ws
abbrev Xw:List V:=((b7 nd [] Sz).filter (fun l=>d4 nd [] l&&b5 lr 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Y4:List (ℕ×ℕ):=[(wz,9)]
abbrev Ta:List E:=a9 nd sf Y4 lg
abbrev Vd (k:ℕ) (s:V):Bool:=!a1 nd sf vo lr 32 k s.ls s.pz s.ws
abbrev Xx:List V:=((b7 nd [mj] Ta).filter (fun l=>d4 nd [mj] l&&b5 lr 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Y5:List (ℕ×ℕ):=[(738200364,8)]
abbrev Tb:List E:=a9 nd sf Y5 (B 3327)
abbrev Ve (k:ℕ) (s:V):Bool:=!a1 nd sf vo lr 32 k s.ls s.pz s.ws
abbrev Xy:List V:=((b7 nd [4032,mj] Tb).filter (fun l=>d4 nd [4032,mj] l&&b5 lr 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev Y6:List (ℕ×ℕ):=[(wn,7),(un,9),(wr,6),(ug,7),(wf,6),(um,6),(wu,7)]
abbrev Tc:List E:=a9 nd sf Y6 km
abbrev Vf (k:ℕ) (s:V):Bool:=!a1 nd sf vo lr nu k s.ls s.pz s.ws
abbrev Xz:List V:=((b7 nd [lz,4032,mj] Tc).filter (fun l=>d4 nd [lz,4032,mj] l&&b5 lr nu wi 10 l)).map (fun l=>⟨0,Nat.sub wi (a8 l),l⟩)
abbrev Et:List (ℕ×ℕ):=[(uf,6)]
abbrev iQ:List E:=a9 pn 1073742466 Et J
abbrev lG (k:ℕ) (s:V):Bool:=!a1 pn 1073742466 15032385869 oj 32 k s.ls s.pz s.ws
abbrev oM:List V:=((b7 pn [] iQ).filter (b5 oj 32 31 5)).map (fun l=>⟨0,Nat.sub 31 (a8 l),l⟩)
abbrev Eu:List (ℕ×ℕ):=[(224694,7),(nq,5),(oe,6),(r4,5)]
abbrev iR:List E:=a9 sq 27810 Eu J
abbrev lH (k:ℕ) (s:V):Bool:=!a1 sq 27810 57982255380 mc nl k s.ls s.pz s.ws
abbrev oN:List V:=((b7 sq [] iR).filter (b5 mc nl 9050272 7)).map (fun l=>⟨0,Nat.sub 9050272 (a8 l),l⟩)
abbrev Ev:List (ℕ×ℕ):=[(ox,9),(sq,8),(ug,6),(nt,6),(ms,6),(oo,6)]
abbrev iS:List E:=a9 rz 1073773730 Ev J
abbrev lI (k:ℕ) (s:V):Bool:=!a1 rz 1073773730 57982255445 lr lv k s.ls s.pz s.ws
abbrev oO:List V:=((b7 rz [] iS).filter (b5 lr lv 38177486944 9)).map (fun l=>⟨0,Nat.sub 38177486944 (a8 l),l⟩)
abbrev Ew:List (ℕ×ℕ):=[(xd,4)]
abbrev iT:List E:=a9 sw 1073748992 Ew kd
abbrev lJ (k:ℕ) (s:V):Bool:=!a1 sw 1073748992 51539804224 ny 32 k s.ls s.pz s.ws
abbrev oP:List V:=((b7 sw [] iT).filter (b5 ny 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Ex:List (ℕ×ℕ):=[(13844480,4)]
abbrev iU:List E:=a9 ps 12599296 Ex ku
abbrev lK (k:ℕ) (s:V):Bool:=!a1 ps 12599296 55835820032 rq 32 k s.ls s.pz s.ws
abbrev oQ:List V:=((b7 ps [] iU).filter (b5 rq 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Y7:List (ℕ×ℕ):=[(oo,8)]
abbrev Td:List E:=a9 mn pi Y7 kh
abbrev Vg (k:ℕ) (s:V):Bool:=!a1 mn pi ss mt 32 k s.ls s.pz s.ws
abbrev Ya:List V:=((b7 mn [] Td).filter (fun l=>d4 mn [] l&&b5 mt 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Y8:List (ℕ×ℕ):=[(nt,8)]
abbrev Te:List E:=a9 mn pi Y8 kf
abbrev Vh (k:ℕ) (s:V):Bool:=!a1 mn pi ss mt 32 k s.ls s.pz s.ws
abbrev Yb:List V:=((b7 mn [lv] Te).filter (fun l=>d4 mn [lv] l&&b5 mt 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Y9:List (ℕ×ℕ):=[(nt,7),(oo,7),(ng,7),(tv,7),(sw,6)]
abbrev Tf:List E:=a9 mn pi Y9 kd
abbrev Vi (k:ℕ) (s:V):Bool:=!a1 mn pi ss mt nf k s.ls s.pz s.ws
abbrev Yc:List V:=((b7 mn [lw,lv] Tf).filter (fun l=>d4 mn [lw,lv] l&&b5 mt nf uw 9 l)).map (fun l=>⟨0,Nat.sub uw (a8 l),l⟩)
abbrev Z0:List (ℕ×ℕ):=[(oo,7),(ug,7),(vt,7),(nt,7),(55834791168,6)]
abbrev Tg:List E:=a9 mn pi Z0 kr
abbrev Vj (k:ℕ) (s:V):Bool:=!a1 mn pi ss mt nf k s.ls s.pz s.ws
abbrev Yd:List V:=((b7 mn [mb,lw,lv] Tg).filter (fun l=>d4 mn [mb,lw,lv] l&&b5 mt nf uw 9 l)).map (fun l=>⟨0,Nat.sub uw (a8 l),l⟩)
abbrev Z1:List (ℕ×ℕ):=[(oo,7),(ug,6),(nt,7),(ng,6),(vt,7)]
abbrev Th:List E:=a9 mn pi Z1 ka
abbrev Vk (k:ℕ) (s:V):Bool:=!a1 mn pi ss mt nf k s.ls s.pz s.ws
abbrev Ye:List V:=((b7 mn [ve,mb,lw,lv] Th).filter (fun l=>d4 mn [ve,mb,lw,lv] l&&b5 mt nf 579741922 9 l)).map (fun l=>⟨0,Nat.sub 579741922 (a8 l),l⟩)
abbrev Ey:List (ℕ×ℕ):=[(mn,10),(wz,9),(oo,7),(nt,7)]
abbrev Dh:List E:=a9 ov rl Ey kr
abbrev q3 (k:ℕ) (s:V):Bool:=!a1 ov rl sk mz nl k s.ls s.pz s.ws
abbrev Gf:List V:=((b7 ov [] Dh).filter (b5 mz nl 9586849 11)).map (fun l=>⟨0,Nat.sub 9586849 (a8 l),l⟩)
abbrev D7:List V:=[127].map (fun m=>let l:=G4 Dh m;⟨0,Nat.sub 9586849 (a8 l),l⟩)
abbrev p8:List V:=D7.flatMap (n2 ov mz nl 10)
abbrev L3:List V:=((p8.drop 4).take 1).flatMap (n2 ov mz nl 9)
abbrev Ez:List (ℕ×ℕ):=[(ov,12)]
abbrev iV:List E:=a9 ru 1879105056 Ez kr
abbrev lL (k:ℕ) (s:V):Bool:=!a1 ru 1879105056 64642810205 rf 32 k s.ls s.pz s.ws
abbrev oR:List V:=((b7 ru [] iV).filter (b5 rf 32 32 12)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Fa:List (ℕ×ℕ):=[(oz,8),(ty,7),(px,6),(pc,7)]
abbrev iW:List E:=a9 ox 1073757346 Fa kc
abbrev lM (k:ℕ) (s:V):Bool:=!a1 ox 1073757346 53687287889 ml nl k s.ls s.pz s.ws
abbrev oS:List V:=((b7 ox [] iW).filter (b5 ml nl 9058465 9)).map (fun l=>⟨0,Nat.sub 9058465 (a8 l),l⟩)
abbrev Fb:List (ℕ×ℕ):=[(ox,10),(mw,10),(s7,9),(ni,9),(ob,8),(tk,8)]
abbrev iX:List E:=a9 su 1879063714 Fb kc
abbrev lN (k:ℕ) (s:V):Bool:=!a1 su 1879063714 53737619537 md lv k s.ls s.pz s.ws
abbrev oT:List V:=((b7 su [] iX).filter (b5 md lv 38177220705 11)).map (fun l=>⟨0,Nat.sub 38177220705 (a8 l),l⟩)
abbrev Fc:List (ℕ×ℕ):=[(su,12)]
abbrev iY:List E:=a9 lx mx Fc kc
abbrev lO (k:ℕ) (s:V):Bool:=!a1 lx mx nv lu 32 k s.ls s.pz s.ws
abbrev oU:List V:=((b7 lx [] iY).filter (b5 lu 32 32 12)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Fd:List (ℕ×ℕ):=[(lx,13)]
abbrev iZ:List E:=a9 sl 1894301346 Fd kc
abbrev lP (k:ℕ) (s:V):Bool:=!a1 sl 1894301346 62462034009 pa 32 k s.ls s.pz s.ws
abbrev oV:List V:=((b7 sl [] iZ).filter (b5 pa 32 31 12)).map (fun l=>⟨0,Nat.sub 31 (a8 l),l⟩)
abbrev Fe:List (ℕ×ℕ):=[(18258068544,4),(4527168,4),(3222012096,4)]
abbrev jA:List E:=a9 r6 1078473856 Fe kd
abbrev lQ (k:ℕ) (s:V):Bool:=!a1 r6 1078473856 19327680576 mg nn k s.ls s.pz s.ws
abbrev oW:List V:=((b7 r6 [] jA).filter (b5 mg nn oq 7)).map (fun l=>⟨0,Nat.sub oq (a8 l),l⟩)
abbrev Ff:List (ℕ×ℕ):=[(tf,7),(px,7)]
abbrev jB:List E:=a9 ob si Ff kd
abbrev lR (k:ℕ) (s:V):Bool:=!a1 ob si 19377684561 mg 2080 k s.ls s.pz s.ws
abbrev oX:List V:=((b7 ob [] jB).filter (b5 mg 2080 2145 8)).map (fun l=>⟨0,Nat.sub 2145 (a8 l),l⟩)
abbrev Fg:List (ℕ×ℕ):=[(wp,4)]
abbrev jC:List E:=a9 pl 805309602 Fg (B 4069)
abbrev lS (k:ℕ) (s:V):Bool:=!a1 pl 805309602 33554448 xe 32 k s.ls s.pz s.ws
abbrev oY:List V:=((b7 pl [] jC).filter (b5 xe 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (a8 l),l⟩)
abbrev Fh:List (ℕ×ℕ):=[(79040,4)]
abbrev jD:List E:=a9 rg 13442 Fh (B 4081)
abbrev lT (k:ℕ) (s:V):Bool:=!a1 rg 13442 65617 ny 32 k s.ls s.pz s.ws
abbrev oZ:List V:=((b7 rg [] jD).filter (b5 ny 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (a8 l),l⟩)
abbrev Fi:List (ℕ×ℕ):=[]
abbrev jE:List E:=a9 rx 805309952 Fi (B 2559)
abbrev lU (k:ℕ) (s:V):Bool:=!a1 rx 805309952 60263759872 ny 0 k s.ls s.pz s.ws
abbrev pA:List V:=((b7 rx [] jE).filter (b5 ny 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (a8 l),l⟩)
abbrev Fj:List (ℕ×ℕ):=[(tp,7),(pe,6),(tq,6),(nz,6),(pj,6),(rg,6),(sh,5),(uz,5)]
abbrev jF:List E:=a9 pp vm Fj ka
abbrev lV (k:ℕ) (s:V):Bool:=!a1 pp vm 184615001 ml ma k s.ls s.pz s.ws
abbrev pB:List V:=((b7 pp [] jF).filter (b5 ml ma vz 8)).map (fun l=>⟨0,Nat.sub vz (a8 l),l⟩)
abbrev Fk:List (ℕ×ℕ):=[(tm,7),(wt,7),(rd,7),(rn,6),(tn,6),(oq,5)]
abbrev jG:List E:=a9 ot vl Fk kg
abbrev lW (k:ℕ) (s:V):Bool:=!a1 ot vl 184680521 mc lv k s.ls s.pz s.ws
abbrev pC:List V:=((b7 ot [] jG).filter (b5 mc lv 38160439393 8)).map (fun l=>⟨0,Nat.sub 38160439393 (a8 l),l⟩)
abbrev Z2:List (ℕ×ℕ):=[(uo,9)]
abbrev Ti:List E:=a9 mh os Z2 kf
abbrev Vl (k:ℕ) (s:V):Bool:=!a1 mh os sc lr 32 k s.ls s.pz s.ws
abbrev Yf:List V:=((b7 mh [] Ti).filter (fun l=>d4 mh [] l&&b5 lr 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Z3:List (ℕ×ℕ):=[(pd,9)]
abbrev Tj:List E:=a9 mh os Z3 kk
abbrev Vm (k:ℕ) (s:V):Bool:=!a1 mh os sc lr 32 k s.ls s.pz s.ws
abbrev Yg:List V:=((b7 mh [lw] Tj).filter (fun l=>d4 mh [lw] l&&b5 lr 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Z4:List (ℕ×ℕ):=[(mw,10)]
abbrev Tk:List E:=a9 mh os Z4 kc
abbrev Vn (k:ℕ) (s:V):Bool:=!a1 mh os sc lr 32 k s.ls s.pz s.ws
abbrev Yh:List V:=((b7 mh [lz,lw] Tk).filter (fun l=>d4 mh [lz,lw] l&&b5 lr 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Z5:List (ℕ×ℕ):=[(237177,9)]
abbrev Tl:List E:=a9 mh os Z5 kd
abbrev Vo (k:ℕ) (s:V):Bool:=!a1 mh os sc lr 32 k s.ls s.pz s.ws
abbrev Yi:List V:=((b7 mh [ly,lz,lw] Tl).filter (fun l=>d4 mh [ly,lz,lw] l&&b5 lr 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Z6:List (ℕ×ℕ):=[(nm,10)]
abbrev Tm:List E:=a9 mh os Z6 kh
abbrev Vp (k:ℕ) (s:V):Bool:=!a1 mh os sc lr 32 k s.ls s.pz s.ws
abbrev Yj:List V:=((b7 mh [mb,ly,lz,lw] Tm).filter (fun l=>d4 mh [mb,ly,lz,lw] l&&b5 lr 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Z7:List (ℕ×ℕ):=[(pl,8)]
abbrev Tn:List E:=a9 mh os Z7 (B 4069)
abbrev Vq (k:ℕ) (s:V):Bool:=!a1 mh os sc lr 32 k s.ls s.pz s.ws
abbrev Yk:List V:=((b7 mh [lv,mb,ly,lz,lw] Tn).filter (fun l=>d4 mh [lv,mb,ly,lz,lw] l&&b5 lr 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev Z8:List (ℕ×ℕ):=[(rg,8)]
abbrev To:List E:=a9 mh os Z8 (B 4081)
abbrev Vr (k:ℕ) (s:V):Bool:=!a1 mh os sc lr 32 k s.ls s.pz s.ws
abbrev Yl:List V:=((b7 mh [mj,lv,mb,ly,lz,lw] To).filter (fun l=>d4 mh [mj,lv,mb,ly,lz,lw] l&&b5 lr 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev Z9:List (ℕ×ℕ):=[(822086769,8)]
abbrev Tp:List E:=a9 mh os Z9 lh
abbrev Vs (k:ℕ) (s:V):Bool:=!a1 mh os sc lr 32 k s.ls s.pz s.ws
abbrev Ym:List V:=((b7 mh [oi,mj,lv,mb,ly,lz,lw] Tp).filter (fun l=>d4 mh [oi,mj,lv,mb,ly,lz,lw] l&&b5 lr 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev Aa:List (ℕ×ℕ):=[(mw,9),(pp,9),(nm,9),(ti,9),(ot,9),(ul,6),(oa,6),(th,7),(nz,6),(rg,6)]
abbrev Tq:List E:=a9 mh os Aa ka
abbrev Vt (k:ℕ) (s:V):Bool:=!a1 mh os sc lr py k s.ls s.pz s.ws
abbrev Yn:List V:=((b7 mh [63,oi,mj,lv,mb,ly,lz,lw] Tq).filter (fun l=>d4 mh [63,oi,mj,lv,mb,ly,lz,lw] l&&b5 lr py vc 10 l)).map (fun l=>⟨0,Nat.sub vc (a8 l),l⟩)
abbrev Fl:List (ℕ×ℕ):=[(ty,7),(rh,6),(s6,7),(oa,7),(re,6)]
abbrev jH:List E:=a9 pm 1073789602 Fl kh
abbrev lX (k:ℕ) (s:V):Bool:=!a1 pm 1073789602 45097287753 mc nf k s.ls s.pz s.ws
abbrev pD:List V:=((b7 pm [] jH).filter (b5 mc nf 596256994 9)).map (fun l=>⟨0,Nat.sub 596256994 (a8 l),l⟩)
abbrev Fm:List (ℕ×ℕ):=[(ug,6)]
abbrev jI:List E:=a9 oe 19488 Fm kb
abbrev lY (k:ℕ) (s:V):Bool:=!a1 oe 19488 55834771732 oj 32 k s.ls s.pz s.ws
abbrev pE:List V:=((b7 oe [] jI).filter (b5 oj 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Ab:List (ℕ×ℕ):=[(s7,9)]
abbrev Tr:List E:=a9 mv qz Ab kc
abbrev Vu (k:ℕ) (s:V):Bool:=!a1 mv qz tw md 32 k s.ls s.pz s.ws
abbrev Yo:List V:=((b7 mv [] Tr).filter (fun l=>d4 mv [] l&&b5 md 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Ac:List (ℕ×ℕ):=[(nh,8)]
abbrev Ts:List E:=a9 mv qz Ac lh
abbrev Vv (k:ℕ) (s:V):Bool:=!a1 mv qz tw md 32 k s.ls s.pz s.ws
abbrev Yp:List V:=((b7 mv [ly] Ts).filter (fun l=>d4 mv [ly] l&&b5 md 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (a8 l),l⟩)
abbrev Ad:List (ℕ×ℕ):=[(s4,9)]
abbrev Tt:List E:=a9 mv qz Ad kk
abbrev Vw (k:ℕ) (s:V):Bool:=!a1 mv qz tw md 32 k s.ls s.pz s.ws
abbrev Yq:List V:=((b7 mv [63,ly] Tt).filter (fun l=>d4 mv [63,ly] l&&b5 md 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Ae:List (ℕ×ℕ):=[(pm,10)]
abbrev Tu:List E:=a9 mv qz Ae kh
abbrev Vx (k:ℕ) (s:V):Bool:=!a1 mv qz tw md 32 k s.ls s.pz s.ws
abbrev Yr:List V:=((b7 mv [lz,63,ly] Tu).filter (fun l=>d4 mv [lz,63,ly] l&&b5 md 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Af:List (ℕ×ℕ):=[(ty,7),(ot,9),(uu,6),(s6,7),(s5,6),(11995710155,7),(11811205835,7),(rh,6)]
abbrev Tv:List E:=a9 mv qz Af ka
abbrev Vy (k:ℕ) (s:V):Bool:=!a1 mv qz tw md ma k s.ls s.pz s.ws
abbrev Ys:List V:=((b7 mv [lv,lz,63,ly] Tv).filter (fun l=>d4 mv [lv,lz,63,ly] l&&b5 md ma vx 10 l)).map (fun l=>⟨0,Nat.sub vx (a8 l),l⟩)
abbrev Fn:List (ℕ×ℕ):=[(uc,7),(sg,7),(vv,6),(uz,5),(11811205824,5),(pc,7),(26843547200,4)]
abbrev jJ:List E:=a9 s9 1342224000 Fn ka
abbrev lZ (k:ℕ) (s:V):Bool:=!a1 s9 1342224000 28101902400 ml nu k s.ls s.pz s.ws
abbrev pF:List V:=((b7 s9 [] jJ).filter (b5 ml nu wh 8)).map (fun l=>⟨0,Nat.sub wh (a8 l),l⟩)
abbrev Fo:List (ℕ×ℕ):=[(oo,7),(nt,7),(52613352512,4),(216320,4),(xd,4)]
abbrev jK:List E:=a9 sr 1073765376 Fo kb
abbrev mA (k:ℕ) (s:V):Bool:=!a1 sr 1073765376 55834771776 mg nf k s.ls s.pz s.ws
abbrev pG:List V:=((b7 sr [] jK).filter (b5 mg nf 596523040 7)).map (fun l=>⟨0,Nat.sub 596523040 (a8 l),l⟩)
abbrev Fp:List (ℕ×ℕ):=[(s9,9),(sr,8)]
abbrev jL:List E:=a9 rs 1879113344 Fp ka
abbrev mB (k:ℕ) (s:V):Bool:=!a1 rs 1879113344 66823848256 rm 2080 k s.ls s.pz s.ws
abbrev pH:List V:=((b7 rs [] jL).filter (b5 rm 2080 2209 10)).map (fun l=>⟨0,Nat.sub 2209 (a8 l),l⟩)
abbrev Fq:List (ℕ×ℕ):=[(ob,8),(25081939392,7),(vw,7),(wx,5)]
abbrev jM:List E:=a9 td si Fq ka
abbrev mC (k:ℕ) (s:V):Bool:=!a1 td si 23739760981 vr nl k s.ls s.pz s.ws
abbrev pI:List V:=((b7 td [] jM).filter (b5 vr nl 9312352 8)).map (fun l=>⟨0,Nat.sub 9312352 (a8 l),l⟩)
abbrev Fr:List (ℕ×ℕ):=[(mf,10),(td,9)]
abbrev jN:List E:=a9 rt ol Fr ka
abbrev mD (k:ℕ) (s:V):Bool:=!a1 rt ol 66823651677 ro 2080 k s.ls s.pz s.ws
abbrev pJ:List V:=((b7 rt [] jN).filter (b5 ro 2080 2144 10)).map (fun l=>⟨0,Nat.sub 2144 (a8 l),l⟩)
abbrev Fs:List (ℕ×ℕ):=[(pc,7),(rg,6),(px,6)]
abbrev jO:List E:=a9 tg 1073755266 Fs kf
abbrev mE (k:ℕ) (s:V):Bool:=!a1 tg 1073755266 19327418449 np nn k s.ls s.pz s.ws
abbrev pK:List V:=((b7 tg [] jO).filter (b5 np nn ra 8)).map (fun l=>⟨0,Nat.sub ra (a8 l),l⟩)
abbrev Ft:List (ℕ×ℕ):=[(tg,9)]
abbrev jP:List E:=a9 ta 1073788546 Ft kf
abbrev mF (k:ℕ) (s:V):Bool:=!a1 ta 1073788546 27917353049 ml 32 k s.ls s.pz s.ws
abbrev pL:List V:=((b7 ta [] jP).filter (b5 ml 32 32 9)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Ag:List (ℕ×ℕ):=[(pm,10)]
abbrev Tw:List E:=a9 mo ph Ag kh
abbrev Vz (k:ℕ) (s:V):Bool:=!a1 mo ph sn md 32 k s.ls s.pz s.ws
abbrev Yt:List V:=((b7 mo [] Tw).filter (fun l=>d4 mo [] l&&b5 md 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Ah:List (ℕ×ℕ):=[(og,9)]
abbrev Tx:List E:=a9 mo ph Ah kk
abbrev Wa (k:ℕ) (s:V):Bool:=!a1 mo ph sn md 32 k s.ls s.pz s.ws
abbrev Yu:List V:=((b7 mo [lv] Tx).filter (fun l=>d4 mo [lv] l&&b5 md 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Ai:List (ℕ×ℕ):=[(ox,10)]
abbrev Ty:List E:=a9 mo ph Ai kc
abbrev Wb (k:ℕ) (s:V):Bool:=!a1 mo ph sn md 32 k s.ls s.pz s.ws
abbrev Yv:List V:=((b7 mo [lz,lv] Ty).filter (fun l=>d4 mo [lz,lv] l&&b5 md 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Aj:List (ℕ×ℕ):=[(ta,10)]
abbrev Tz:List E:=a9 mo ph Aj kf
abbrev Wc (k:ℕ) (s:V):Bool:=!a1 mo ph sn md 32 k s.ls s.pz s.ws
abbrev Yw:List V:=((b7 mo [ly,lz,lv] Tz).filter (fun l=>d4 mo [ly,lz,lv] l&&b5 md 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Ak:List (ℕ×ℕ):=[(pj,6),(tv,6),(uc,7),(ty,7)]
abbrev Ua:List E:=a9 mo ph Ak ka
abbrev Wd (k:ℕ) (s:V):Bool:=!a1 mo ph sn md nl k s.ls s.pz s.ws
abbrev Yx:List V:=((b7 mo [lw,ly,lz,lv] Ua).filter (fun l=>d4 mo [lw,ly,lz,lv] l&&b5 md nl 9320740 10 l)).map (fun l=>⟨0,Nat.sub 9320740 (a8 l),l⟩)
abbrev Fu:List (ℕ×ℕ):=[(nr,9)]
abbrev jQ:List E:=a9 te 1073771650 Fu kc
abbrev mG (k:ℕ) (s:V):Bool:=!a1 te 1073771650 23622386005 mc 32 k s.ls s.pz s.ws
abbrev pM:List V:=((b7 te [] jQ).filter (b5 mc 32 32 9)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Fv:List (ℕ×ℕ):=[(nt,7),(pc,7),(r4,6)]
abbrev jR:List E:=a9 nr vi Fv kf
abbrev mH (k:ℕ) (s:V):Bool:=!a1 nr vi 23622385984 np nn k s.ls s.pz s.ws
abbrev pN:List V:=((b7 nr [] jR).filter (b5 np nn vf 8)).map (fun l=>⟨0,Nat.sub vf (a8 l),l⟩)
abbrev Fw:List (ℕ×ℕ):=[(ua,9)]
abbrev jS:List E:=a9 pb vh Fw kf
abbrev mI (k:ℕ) (s:V):Bool:=!a1 pb vh 30064836957 mt 32 k s.ls s.pz s.ws
abbrev pO:List V:=((b7 pb [] jS).filter (b5 mt 32 32 9)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Fx:List (ℕ×ℕ):=[(uc,7),(26843547225,6),(pj,6)]
abbrev jT:List E:=a9 tb 1073780224 Fx kd
abbrev mJ (k:ℕ) (s:V):Bool:=!a1 tb 1073780224 25769869401 mg nn k s.ls s.pz s.ws
abbrev pP:List V:=((b7 tb [] jT).filter (b5 mg nn ra 8)).map (fun l=>⟨0,Nat.sub ra (a8 l),l⟩)
abbrev Fy:List (ℕ×ℕ):=[(tb,9)]
abbrev jU:List E:=a9 pb vh Fy kd
abbrev mK (k:ℕ) (s:V):Bool:=!a1 pb vh 30064836957 mt 32 k s.ls s.pz s.ws
abbrev pQ:List V:=((b7 pb [] jU).filter (b5 mt 32 32 9)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Al:List (ℕ×ℕ):=[(ua,9)]
abbrev Ub:List E:=a9 mu rb Al kk
abbrev We (k:ℕ) (s:V):Bool:=!a1 mu rb tz lr 32 k s.ls s.pz s.ws
abbrev Yy:List V:=((b7 mu [] Ub).filter (fun l=>d4 mu [] l&&b5 lr 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (a8 l),l⟩)
abbrev Am:List (ℕ×ℕ):=[(te,10)]
abbrev Uc:List E:=a9 mu rb Am kc
abbrev Wf (k:ℕ) (s:V):Bool:=!a1 mu rb tz lr 32 k s.ls s.pz s.ws
abbrev Yz:List V:=((b7 mu [lz] Uc).filter (fun l=>d4 mu [lz] l&&b5 lr 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev An:List (ℕ×ℕ):=[(pb,10)]
abbrev Ud:List E:=a9 mu rb An kf
abbrev Wg (k:ℕ) (s:V):Bool:=!a1 mu rb tz lr 32 k s.ls s.pz s.ws
abbrev Za:List V:=((b7 mu [ly,lz] Ud).filter (fun l=>d4 mu [ly,lz] l&&b5 lr 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Ao:List (ℕ×ℕ):=[(pb,10)]
abbrev Ue:List E:=a9 mu rb Ao kd
abbrev Wh (k:ℕ) (s:V):Bool:=!a1 mu rb tz lr 32 k s.ls s.pz s.ws
abbrev Zb:List V:=((b7 mu [lw,ly,lz] Ue).filter (fun l=>d4 mu [lw,ly,lz] l&&b5 lr 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (a8 l),l⟩)
abbrev Ap:List (ℕ×ℕ):=[(nt,7),(116508,6),(vw,7),(uc,7),(r4,6),(91542,6),(pn,7),(rg,6)]
abbrev W1:List E:=a9 mu rb Ap ka
abbrev D1 (k:ℕ) (s:V):Bool:=!a1 mu rb tz lr ma k s.ls s.pz s.ws
abbrev Ar:List V:=((b7 mu [mb,lw,ly,lz] W1).filter (fun l=>d4 mu [mb,lw,ly,lz] l&&b5 lr ma ur 10 l)).map (fun l=>⟨0,Nat.sub ur (a8 l),l⟩)
abbrev D2:List V:=[223,255].map (fun m=>let l:=G4 W1 m;⟨0,Nat.sub ur (a8 l),l⟩)
abbrev As:List (ℕ×ℕ):=jo
abbrev At:List (ℕ×ℕ):=bo
abbrev Au:List (ℕ×ℕ):=[(sx,13)]
abbrev Av:List (ℕ×ℕ):=bj
abbrev Aw:List (ℕ×ℕ):=bj
abbrev Ax:List (ℕ×ℕ):=bo
abbrev Ay:List (ℕ×ℕ):=bo
abbrev Az:List (ℕ×ℕ):=bj
abbrev Ba:List (ℕ×ℕ):=bj
abbrev Bb:List (ℕ×ℕ):=bj
abbrev Bc:List (ℕ×ℕ):=[(tc,12)]
abbrev Bd:List (ℕ×ℕ):=bj
abbrev Be:List (ℕ×ℕ):=jp
abbrev Bf:List (ℕ×ℕ):=dj
abbrev Bg:List (ℕ×ℕ):=bj
abbrev Bh:List (ℕ×ℕ):=bj
abbrev Bi:List (ℕ×ℕ):=bo
abbrev Bj:List (ℕ×ℕ):=bo
abbrev Bk:List (ℕ×ℕ):=[(so,12)]
abbrev Bl:List (ℕ×ℕ):=bj
abbrev Bm:List (ℕ×ℕ):=bo
abbrev Bn:List (ℕ×ℕ):=bo
abbrev Bo:List (ℕ×ℕ):=bo
abbrev Bp:List (ℕ×ℕ):=bo
abbrev Bq:List (ℕ×ℕ):=[(nd,11),(48330362925,9),(25088061440,9),(49073544000,9),(mq,9),(59070443575,10)]
abbrev cJ:List E:=a9 lq mi Bq (B 3807)
abbrev Br:List (ℕ×ℕ):=gu
abbrev Bs:List (ℕ×ℕ):=[(66537902141,13)]
abbrev Bt:List (ℕ×ℕ):=[(rj,9)]
abbrev Bu:List (ℕ×ℕ):=gu
abbrev Bv:List (ℕ×ℕ):=gu
abbrev Bw:List (ℕ×ℕ):=gu
abbrev Bx:List (ℕ×ℕ):=gu
abbrev By:List (ℕ×ℕ):=bj
abbrev Bz:List (ℕ×ℕ):=bj
abbrev Ca:List (ℕ×ℕ):=[(sl,13)]
abbrev Cb:List (ℕ×ℕ):=bj
abbrev Cc:List (ℕ×ℕ):=dj
abbrev Cd:List (ℕ×ℕ):=dj
abbrev Ce:List (ℕ×ℕ):=bj
abbrev Cf:List (ℕ×ℕ):=bj
abbrev Cg:List (ℕ×ℕ):=bj
abbrev Ch:List (ℕ×ℕ):=bj
abbrev Ci:List (ℕ×ℕ):=[(44034333248,8),(20724842515,9),(237177,9)]
abbrev cK:List E:=a9 lq mi Ci kd
abbrev Cj:List (ℕ×ℕ):=bj
abbrev Ck:List (ℕ×ℕ):=dj
abbrev Cl:List (ℕ×ℕ):=bo
abbrev Cm:List (ℕ×ℕ):=bo
abbrev Cn:List (ℕ×ℕ):=bj
abbrev Co:List (ℕ×ℕ):=bj
abbrev Cp:List (ℕ×ℕ):=bj
abbrev Cq:List (ℕ×ℕ):=[(mn,10),(mh,11),(nd,11),(mv,11),(68719472640,11),(68719214655,11),(mo,11),(33294250015,11)]
def G5:List E:=[⟨63,0x3ffffff00000000000000000000fff,0xe00f007001e003800e003c007007001e007001e003800e003c000000008004021008100402103cf,0x3ffffff00000000000000000000c30,0xe00f007001e003800e003c007007001e007001e003800e003fffffff00800402100810040210c30,0xe00f007001e003800e003c007007001e007001e003800e003c00000000800402100810040210000,0x1000000,0,0x1000000,0x41040041041⟩,⟨0x3f000,0x3fffffffffffff0000000000000000000000000000000fffffc0000000,0x60040020008001000c0030000000000000000020004003000c000800c000208440030c3311000400,0x3fffffffffffff0000000000000000000000000000000cf3ccc0000000,0x60040020008001000c00303fffffffffffff0020004003000c000800c0002084400cf3ccd1000400,0x60040020008001000c0030000000000000000020004003000c000800c00020844000000011000400,0x40000000,0,0x40000000,0x41001041041⟩,⟨0x3f000000,0x1ffffff0000000000000000000000000000000000000000000000000007ffc00000000000000000,0x7000000000f001e007001c003800e00e000e00f001e007001c003c01c0043cf000844204800084010,0x1ffffff000000000000000000000000000000000000000000000000000430c00000000000000000,0x701ffffff0f001e007001c003800e00e000e00f001e007001c003c01c004430c00844204800084010,0x7000000000f001e007001c003800e00e000e00f001e007001c003c01c004000000844204800084010,0x41000000001,0,0x41000000001,0x41041040⟩,⟨0xfc0000000,0x7fe0000000000000000000000000000000000000000000000000000000ff800000000000000000000,0x1e00f00f001e007801e003c00f00f001f00f001e007801e003c01e00f8410221088408022108820,0x7fe000000000000000000000000000000000000000000000000000000007800000000000000000000,0x7ffe00f00f001e007801e003c00f00f001f00f001e007801e003c01e0007c10221088408022108820,0x1e00f00f001e007801e003c00f00f001f00f001e007801e003c01e0000410221088408022108820,4160,0,4160,0x41041040001⟩,⟨0x41041041,0x7fe0000000000000000000000000000001fff000000000000000000000ff800000000000fc0000000,0x910490122024811204440a903902a200001420288142050405205107841088210000cc4421041,0x7fe0000000000000000000000000000001fff000000000000000000000f8000000000000300000000,0x7fe0910490122024811204440a903902a3fff014202881420504052051f8041088210000304421041,0x910490122024811204440a903902a200001420288142050405205100041088210000004421041,4096,0,4096,0x41041040041⟩,⟨0x82082082,0x1fffc000000fffe00000000000001fffc001fff000000000f000f00000f03f,0x10020010012002400a000000500140000012012002400a000000480000080820000c000c00000c030,0x1fffc000000fffe00000000000001fffc001fff0000000003000300000300f,0x10020010012002400a01fffc500140fffe12012002400a01fffc481fff0808200003000300000300f,0x10020010012002400a000000500140000012012002400a00000048000008082000000000000000000,1,0,1,0x41041041040⟩,⟨0x104104104,0xfff0000000000000000000000000000000000000007f0000000000,0x292522292244448914242888a520001544259248449114842a089242a210104110420730008842082,0xfff0000000000000000000000000000000000000000c0000000000,0x292522292244448914242888a52fff1544259248449114842a089242a2101041104200c0008842082,0x292522292244448914242888a520001544259248449114842a089242a210104110420000008842082,0x1000040040,0,0x1000040040,0x40041001001⟩,⟨0x208208208,0x7ffe0003fff000000000000000007ffe000000000000000001f0f8000001f0000,0x40480440448089020000501000028228084824808902000050112005002020800190c800000190104,0x7ffe0003fff000000000000000007ffe000000000000000000603000000060000,0x40480440448089027ffe5013fff282280848248089027ffe501120050020208000603000000060104,0x404804404480890200005010000282280848248089020000501120050020208000000000000000104,1,0,1,0x41041041040⟩,⟨0x410410410,0xfff0001fff8000000000000000000000001fff800000000000000001fc3e000000003e00000,0x29048000809000020488121004404401080480300002018806200880440010c26001041103200208,0xfff0001fff8000000000000000000000001fff800000000000000000f018000000000c00000,0x29048fff8091fffa048812100440440108048031fffa01880620088044000f018001041100c00208,0x29048000809000020488121004404401080480300002018806200880440000000001041100000208,0x40000,0,0x40000,0x41041001041⟩,⟨0x820820820,0x1fff000fffe000000000000000000000000fffe00000000003ffe000007e03c000000003c000fc0,0x40000820000101040810202000800800100000010044021008000100880420240002082230000c00,0x1fff000fffe000000000000000000000000fffe00000000003ffe000003c018000000000c0003c0,0x41fff820ffff010408102020008008001000ffff00440210083fff008803c018000208220c0003c0,0x40000820000101040810202000800800100000010044021008000100880000000002082200000000,0x40000000000,0,0x40000000000,0x1041041041⟩]
abbrev i8:List V:=n2 lq lp ma 12 ⟨0,Nat.sub 151907130288291 (a8 G5),G5⟩
abbrev K9:List V:=((i8.drop 17).take 1).flatMap (n2 lq lp ma 11)
abbrev K1:List V:=((i8.drop 18).take 1).flatMap (n2 lq lp ma 11)
abbrev K2:List V:=((i8.drop 25).take 1).flatMap (n2 lq lp ma 11)
abbrev Cr:List (ℕ×ℕ):=bj
abbrev Cs:List (ℕ×ℕ):=bj
abbrev Ct:List (ℕ×ℕ):=bo
abbrev Cu:List (ℕ×ℕ):=bo
abbrev Cv:List (ℕ×ℕ):=bj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l9:((((c9 nx 20512 131077 0x1ff&&c9 nt 1073763328 21474902336 ny)&&(c9 nj sj 19377684497 rq&&c9 ms 1073762336 38654836741 ny))&&((c9 mq ou tu mg&&c9 oa 39456 131145 ny)&&(c9 ng 7200 196689 ny&&c9 oc 805318690 50528273 np)))&&(((c9 og 1073781280 42949804105 np&&c9 mr uq 36507353089 ny)&&(c9 rk 12322 131073 0xff&&c9 re 43682 131080 xe))&&((c9 oq 14498 131137 rq&&c9 rd 47778 131145 oj)&&(c9 ot vl 184680521 mc&&c9 rg 13442 65617 ny))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l6:((((c9 pd 805342752 134414360 mg&&c9 oz 15522 196689 mg)&&(c9 nz 268448896 50397248 ny&&c9 pk 805342720 134414336 rq))&&((c9 pg 805314594 33751056 ny&&c9 nq 24610 40802320388 ny)&&(c9 sg 268482176 184614976 mg&&c9 mw po ut mc)))&&(((c9 ni 1342190720 19377750080 np&&c9 oy sj 23739760661 vs)&&(c9 oh 1610612770 40919629829 oj&&c9 pv 1342205954 23739826197 mt))&&((c9 nh ri vu mc&&c9 pj 38400 65625 ny)&&(c9 ob si 19377684561 mg&&c9 ry ou 58099499029 rp))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i9:((((c9 r0 24610 57982255124 oj&&c9 ow ou 62461575193 rp)&&(c9 pe vn vq mg&&c9 th 805310114 vq od))&&((c9 mf ol rv lr&&c9 se 805321856 50528320 mg)&&(c9 vp 23584 196949 mg&&c9 pf uq 53687287825 mg)))&&(((c9 om 1073797664 47244771661 mc&&c9 mo ph sn md)&&(c9 nm uj wy ml&&c9 oe 19488 55834771732 oj))&&((c9 mn pi ss mt&&c9 sp 1879088640 60280733760 ml)&&(c9 pp vm 184615001 ml&&c9 ti 805351074 167968792 mt))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i5:((((c9 pw 1342189570 19377750033 mg&&c9 nr vi 23622385984 np)&&(c9 my rr uv od&&c9 s8 1342224002 28101902425 lr))&&((c9 lx mx nv lu&&c9 uk uy 235012364 mc)&&(c9 s2 uy 49627136268 lr&&c9 sy ri 49643782477 tr)))&&(((c9 sx 1610676898 49643913549 rc&&c9 tc 1342207106 23739826517 mz)&&(c9 s3 536873634 45264928776 np&&c9 so 1879088672 60280733785 lr))&&((c9 uh 805334178 100860180 mc&&c9 rj 14729248 1245212 np)&&(c9 sd 1073786880 10921967616 ny&&c9 un 268494466 234946844 ml))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k9:((((c9 nd sf vo lr&&c9 pn 1073742466 15032385869 oj)&&(c9 sq 27810 57982255380 mc&&c9 rz 1073773730 57982255445 lr))&&((c9 sw 1073748992 51539804224 ny&&c9 ps 12599296 55835820032 rq)&&(c9 ov rl sk mz&&c9 ru 1879105056 64642810205 rf)))&&(((c9 ox 1073757346 53687287889 ml&&c9 su 1879063714 53737619537 md)&&(c9 sl 1894301346 62462034009 pa&&c9 r6 1078473856 19327680576 mg))&&((c9 pl 805309602 33554448 xe&&c9 rx 805309952 60263759872 ny)&&(c9 mh os sc lr&&c9 pm 1073789602 45097287753 mc))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d8:(((c9 mv qz tw md&&(c9 s9 1342224000 28101902400 ml&&c9 sr 1073765376 55834771776 mg))&&(c9 rs 1879113344 66823848256 rm&&(c9 td si 23739760981 vr&&c9 rt ol 66823651677 ro)))&&((c9 tg 1073755266 19327418449 np&&(c9 ta 1073788546 27917353049 ml&&c9 te 1073771650 23622386005 mc))&&((c9 pb vh 30064836957 mt&&c9 tb 1073780224 25769869401 mg)&&(c9 mu rb tz lr&&c9 lq mi mm lp))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f8:(((((a3 nx 0 0 3 Jr&&(a3 nt 32 35 7 E6&&a3 nj 0 0 7 Js))&&(a3 ms 32 34 6 Jt&&(a3 mq 32 32 8 Dd&&a3 mq 32 32 8 De)))&&((a3 mq 32 32 8 Df&&(a3 mq 2080 2145 8 Dg&&a3 oa 32 33 5 Hv))&&(a3 ng 32 33 5 Hw&&(a3 oc ma vy 7 Hx&&a3 og nn ra 8 Hy))))&&(((a3 mr 32 34 6 Hz&&(a3 rk 0 0 3 Ia&&a3 re 32 33 5 Ib))&&(a3 oq 32 33 5 Ic&&(a3 rd nn 137312 7 Id&&a3 ot nf 579479713 9 Ie)))&&((a3 rg 32 33 5 If&&(a3 pd 2080 2210 8 Ig&&a3 oq 32 32 4 Ih))&&(a3 oz 2080 2209 7 Ii&&(a3 nz 32 34 6 Ij&&a3 pk 32 35 7 Ik)))))&&((((a3 pg 32 35 7 Il&&(a3 nq 32 33 5 Im&&a3 oz 32 32 6 In))&&(a3 sg nn 137248 6 Io&&(a3 mw nf ux 9 Cw&&a3 mw 32 33 9 Cx)))&&((a3 mw 32 33 9 Cy&&(a3 mw 32 32 9 Cz&&a3 mw ma wd 9 Da))&&(a3 ni nn vf 8 Ip&&(a3 nj 0 0 5 Iq&&a3 oy 32 32 6 Ir))))&&(((a3 oh 32 32 6 Is&&(a3 pv lv 37086701665 8 It&&a3 nh nn 141474 8 Iu))&&(a3 pj 32 32 4 Iv&&(a3 ob nf 596519009 7 Di&&a3 ry 32 32 8 Dj)))&&((a3 oy 32 32 6 Dk&&(a3 r0 32 32 6 Dl&&a3 ow nn vg 8 Dm))&&(a3 nh nn vg 7 Dn&&(a3 mq 2080 2080 6 Do&&a3 pe 32 32 5 Dp))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f9:(((((a3 th 32 32 6 Dq&&(a3 mf 32 32 9 W2&&a3 mf 32 32 9 W3))&&(a3 mf 32 32 9 W4&&(a3 mf 32 32 9 W5&&a3 mf nf 596515043 9 W6)))&&((a3 mf 32 32 9 W7&&(a3 mf nu wj 9 W8&&a3 se nf 579475488 6 Dr))&&(a3 rd 2080 2144 6 Ds&&(a3 mw ma wc 8 Dt&&a3 vp nf 579479584 6 Du))))&&(((a3 pf 2080 2144 6 Dv&&(a3 om lv 37086697568 8 Dw&&a3 mo 2080 2080 9 Dx))&&(a3 nm nn ra 8 W9&&(a3 nm 2080 2145 8 X0&&a3 nm py vd 8 X1)))&&((a3 oe 32 32 6 Dy&&(a3 mn nl 9054305 8 Dz&&a3 sp 32 32 8 Ea))&&(a3 pp nu wk 8 Eb&&(a3 ti nu wl 8 Ec&&a3 pw nn vf 8 Ed)))))&&((((a3 nr nn ra 8 Ee&&(a3 my 32 32 9 X2&&a3 my 32 32 9 X3))&&(a3 my 32 33 9 X4&&(a3 my nl 9320609 9 X5&&a3 s8 lv 38177486945 9 Ef)))&&((a3 lx 32 34 11 X6&&(a3 lx 32 35 11 X7&&a3 lx 32 34 11 X8))&&(a3 lx 32 34 11 X9&&(a3 lx 32 33 11 Y0&&a3 lx 32 34 11 Y1))))&&(((a3 lx 32 34 11 Y2&&(a3 lx 32 33 11 U5&&a3 lx 32 34 11 U6))&&(a3 lx 32 34 11 U7&&(a3 lx ma we 11 U8&&a3 lx nl 9316580 11 U9)))&&((a3 lx 32 33 11 V0&&(a3 lx 32 36 11 V1&&a3 lx 32 33 11 V2))&&(a3 lx lv 38143408420 11 V3&&(a3 lx 32 34 11 V4&&a3 lx 32 33 11 V5))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g0:(((((a3 lx vk vj 11 V6&&(a3 uk nl 9054369 9 Eg&&a3 s2 32 32 10 Eh))&&(a3 sy 32 32 9 Ei&&(a3 sx nl 9578657 12 Ej&&a3 tc nu wg 11 Ek)))&&((a3 s3 0 0 6 El&&(a3 nh nn ra 8 Em&&a3 so nl 9054370 11 En))&&(a3 uh nl 9320610 9 Eo&&(a3 rj nn ra 8 Ep&&a3 sd 0 0 7 Eq))))&&(((a3 pe 32 33 6 Er&&(a3 un nf ux 8 Es&&a3 nd 32 32 10 Y3))&&(a3 nd 32 33 10 Y4&&(a3 nd 32 34 10 Y5&&a3 nd nu wi 10 Y6)))&&((a3 pn 32 31 5 Et&&(a3 sq nl 9050272 7 Eu&&a3 rz lv 38177486944 9 Ev))&&(a3 sw 32 33 5 Ew&&(a3 ps 32 33 5 Ex&&a3 mn 32 33 9 Y7)))))&&((((a3 mn 32 33 9 Y8&&(a3 mn nf uw 9 Y9&&a3 mn nf uw 9 Z0))&&(a3 mn nf 579741922 9 Z1&&(a3 ov nl 9586849 11 Ey&&a3 ru 32 32 12 Ez)))&&((a3 ox nl 9058465 9 Fa&&(a3 su lv 38177220705 11 Fb&&a3 lx 32 32 12 Fc))&&(a3 sl 32 31 12 Fd&&(a3 r6 nn oq 7 Fe&&a3 ob 2080 2145 8 Ff))))&&(((a3 pl 32 35 7 Fg&&(a3 rg 32 35 7 Fh&&a3 rx 0 0 7 Fi))&&(a3 pp ma vz 8 Fj&&(a3 ot lv 38160439393 8 Fk&&a3 mh 32 33 10 Z2)))&&((a3 mh 32 33 10 Z3&&(a3 mh 32 32 10 Z4&&a3 mh 32 33 10 Z5))&&(a3 mh 32 32 10 Z6&&(a3 mh 32 34 10 Z7&&a3 mh 32 34 10 Z8))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g1:(((((a3 mh 32 34 10 Z9&&(a3 mh py vc 10 Aa&&a3 pm nf 596256994 9 Fl))&&(a3 oe 32 32 6 Fm&&(a3 mv 32 33 10 Ab&&a3 mv 32 34 10 Ac)))&&((a3 mv 32 33 10 Ad&&(a3 mv 32 32 10 Ae&&a3 mv ma vx 10 Af))&&(a3 s9 nu wh 8 Fn&&(a3 sr nf 596523040 7 Fo&&a3 rs 2080 2209 10 Fp))))&&(((a3 td nl 9312352 8 Fq&&(a3 rt 2080 2144 10 Fr&&a3 tg nn ra 8 Fs))&&(a3 ta 32 32 9 Ft&&(a3 mo 32 32 10 Ag&&a3 mo 32 33 10 Ah)))&&((a3 mo 32 32 10 Ai&&(a3 mo 32 32 10 Aj&&a3 mo nl 9320740 10 Ak))&&(a3 te 32 32 9 Fu&&(a3 nr nn vf 8 Fv&&a3 pb 32 32 9 Fw)))))&&((((a3 tb nn ra 8 Fx&&(a3 pb 32 32 9 Fy&&a3 mu 32 33 10 Al))&&(a3 mu 32 32 10 Am&&(a3 mu 32 32 10 An&&a3 mu 32 32 10 Ao)))&&((a3 mu ma ur 10 Ap&&(a3 lq 32 36 13 As&&a3 lq 32 33 13 At))&&(a3 lq 32 32 13 Au&&(a3 lq 32 33 13 Av&&a3 lq 32 33 13 Aw))))&&(((a3 lq 32 33 13 Ax&&(a3 lq 32 33 13 Ay&&a3 lq 32 33 13 Az))&&(a3 lq 32 33 13 Ba&&(a3 lq 32 33 13 Bb&&a3 lq 32 33 13 Bc)))&&((a3 lq 32 33 13 Bd&&(a3 lq 32 36 13 Be&&a3 lq 32 35 13 Bf))&&(a3 lq 32 33 13 Bg&&(a3 lq 32 33 13 Bh&&a3 lq 32 33 13 Bi))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i6:(((((a3 lq 32 33 13 Bj&&a3 lq 32 33 13 Bk)&&(a3 lq 32 33 13 Bl&&a3 lq 32 33 13 Bm))&&((a3 lq 32 33 13 Bn&&a3 lq 32 33 13 Bo)&&(a3 lq 32 33 13 Bp&&(a3 lq lv 38194530594 13 Bq&&a3 lq 32 34 13 Br))))&&(((a3 lq 32 32 13 Bs&&a3 lq 32 36 13 Bt)&&(a3 lq 32 34 13 Bu&&(a3 lq 32 34 13 Bv&&a3 lq 32 34 13 Bw)))&&((a3 lq 32 34 13 Bx&&a3 lq 32 33 13 By)&&(a3 lq 32 33 13 Bz&&(a3 lq 32 32 13 Ca&&a3 lq 32 33 13 Cb)))))&&((((a3 lq 32 35 13 Cc&&a3 lq 32 35 13 Cd)&&(a3 lq 32 33 13 Ce&&(a3 lq 32 33 13 Cf&&a3 lq 32 33 13 Cg)))&&((a3 lq 32 33 13 Ch&&a3 lq nn 149797 13 Ci)&&(a3 lq 32 33 13 Cj&&(a3 lq 32 35 13 Ck&&a3 lq 32 33 13 Cl))))&&(((a3 lq 32 33 13 Cm&&a3 lq 32 33 13 Cn)&&(a3 lq 32 33 13 Co&&(a3 lq 32 33 13 Cp&&a3 lq ma 151907130288291 13 Cq)))&&((a3 lq 32 33 13 Cr&&a3 lq 32 33 13 Cs)&&(a3 lq 32 33 13 Ct&&(a3 lq 32 33 13 Cu&&a3 lq 32 33 13 Cv))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g2:(((((a6 ju 87360 nx J J&&(a6 cw pt nt lm kf&&a6 ei nj nj lj ky))&&(a6 ga sv ms kn jz&&(a6 el pt ms kn jz&&(kn).all (fun a=>a==ly||(lj).contains a))))&&(((kn).all (fun a=>a==lw||(ky).contains a)&&((kn).all (fun a=>a==mb||(lm).contains a)&&a6 [(14,15),(2,3)] 167977 nx J J))&&(a6 ee pg oa J J&&(a6 gw xd nx J J&&a6 ep r2 ng J J))))&&(((a6 fq tn oa J J&&(a6 [(11,29),(10,28),(6,24)] ui ng J J&&a6 iv 587345920 nx J J))&&(a6 ig 839065600 nx J J&&(a6 gr 318844928 nx J J&&a6 iz wq nx J J)))&&((a6 cb s4 oc J J&&(a6 gk rh ms kn jz&&a6 it s6 oa J J))&&(a6 dx tx ng J J&&((la).all (fun a=>(kn).contains a)&&a6 gv 37580963875 nx J J)))))&&((((a6 dv oa mr kq jz&&(a6 [(12,15),(0,3)] 172074 rk J J&&a6 jr re re kq jz))&&(a6 bp tm rd ke kq&&(a6 dq rn mr ke jz&&a6 dh ul mr ke jz)))&&((a6 ej oa mr ke jz&&(a6 fo tn mr ke jz&&a6 jv 79040 rk J J))&&(a6 eh 233016 rg ks kb&&(a6 bn pk oq ks kq&&(kk).all (fun a=>(ks).contains a)))))&&((((kk).all (fun a=>(ks).contains a)&&(a6 f6 tp pd kv kk&&a6 fm pw mq kp kn))&&(a6 bl tk rd kg kq&&(a6 [(11,14),(5,12),(2,6)] vg nx J J&&(kc).all (fun a=>(kb).contains a))))&&((a6 [] oz oz kt kc&&(a6 jx rn nz kt kc&&a6 [] nz nz kt kc))&&(a6 fg pl re kg jz&&(a6 gg 402753024 rk J J&&a6 dr oq pk (B 1919) (B 4077)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f1:(((((a6 ip wp rk J J&&(a6 cx oz pd lf kk&&a6 f2 pg mr kg jz))&&(a6 [(12,14),(0,2)] 155686 rk J J&&(a6 ch sh nq kg jz&&a6 ed nz oa J J)))&&((a6 gq tq oa J J&&(a6 dl uz oq J J&&a6 ct wt sg kg kb))&&((kt).all (fun a=>(kg).contains a)&&((kt).all (fun a=>(kg).contains a)&&(kg).all (fun a=>a==oi||(lf).contains a)))))&&((((kg).all (fun a=>a==mj||(lc).contains a)&&((kg).all (fun a=>a==lv||((B 1919)).contains a)&&(kg).all (fun a=>a==4032||(kt).contains a)))&&(a6 jk pc mr kb jz&&(a6 fb tf ng J J&&(kc).all (fun a=>(kb).contains a))))&&((a6 ea pu ni lk kc&&(a6 ca tj og kx la&&a6 [(25,34),(4,24),(1,30)] nj nj kl jz))&&(a6 fs pt ng J J&&(a6 cl 22900985877 oh kd jz&&a6 eo 7516221447 rg kl kb)))))&&((((a6 cu ud ng J J&&(a6 gc ue nq kl jz&&(kd).all (fun a=>(kl).contains a)))&&((kd).all (fun a=>(kl).contains a)&&((kd).all (fun a=>(kl).contains a)&&a6 ce ub pv kg kd)))&&((a6 fu uu ng J J&&(a6 jd rh ng J J&&a6 ft s5 ng J J))&&(a6 [] nh nh ll kh&&(a6 ix px ng J J&&a6 jm 104000 rk J J))))&&(((a6 fl sh pj J J&&(a6 gi 18538824768 nx J J&&a6 il 3221225667 nx J J))&&(a6 ic mq ob ke kb&&(a6 [(32,33),(26,27),(2,3)] ow ry ke ke&&a6 ia 29444014107 oy ko jz)))&&((a6 ew 62159585337 oh ko jz&&(a6 cv 63250104378 r0 ko jz&&(ld).all (fun a=>(ko).contains a)))&&((ld).all (fun a=>(ko).contains a)&&((ld).all (fun a=>(ko).contains a)&&a6 iy ow ow kx ld))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g3:(((((a6 iw sv ng J J&&(a6 fy uf ng J J&&a6 gz pl re jz jz))&&(a6 dk ub pv kp kd&&(a6 fa vv ng J J&&a6 cz 54525952050 pj J J)))&&(((ke).all (fun a=>a==4032||(ll).contains a)&&((jz).all (fun a=>a==lz||(kx).contains a)&&(J).all (fun a=>a==lw||(kp).contains a)))&&((J).all (fun a=>a==63||(jz).contains a)&&((J).all (fun a=>a==lv||(ke).contains a)&&(J).all (fun a=>a==ly||(kg).contains a)))))&&(((a6 gx rn oa J J&&(a6 ev wo oq J J&&a6 bl tk rd J J))&&(a6 bw pm mw J J&&(a6 bu og oc J J&&a6 bx ug ng J J)))&&((a6 ij 153920 nx J J&&(a6 fv 39728601445 vp J J&&a6 ef mr oa J J))&&(a6 em ue pj J J&&(a6 bs 47244823340 pf J J&&a6 dy ms ng J J)))))&&((((a6 bx wf oa J J&&(a6 gh oo ng J J&&a6 ek 61203521145 om J J))&&(a6 cf 46892494891 om J J&&(a6 cs tq mr kp jz&&a6 gy wm ng J J)))&&((a6 es ui ms kl jz&&(a6 fx ng ms kl jz&&a6 cy pd oz J J))&&(a6 [(5,29),(3,27),(0,24)] ul oa J J&&(a6 cn ww pf J J&&a6 [(25,27),(13,15),(7,9)] 956538432 se J J))))&&(((a6 jc 671252520 nx J J&&(a6 iu 688033792 nx J J&&(J).all (fun a=>a==mb||(kl).contains a)))&&((J).all (fun a=>a==lw||(kp).contains a)&&(a6 ib ug ms km jz&&a6 io 56908533813 oe km jz)))&&((a6 ez nt ng J J&&(a6 er 62159818809 mn ks km&&a6 dc tp oz J J))&&(a6 dn wv ng J J&&(a6 [(24,27),(12,15),(0,3)] tj oc J J&&a6 bp tm rd J J))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g4:(((((a6 fz 704817792 oq J J&&(a6 bn pk oq J J&&a6 di ni oc J J))&&(a6 fc ud ms ko jz&&(a6 ex r2 ms ko jz&&a6 ei nj nj ko jz)))&&((a6 fr mq pw kl ko&&(a6 en 7516221888 rg kg kb&&a6 ji r4 nq kb jz))&&((kc).all (fun a=>(kg).contains a)&&((kc).all (fun a=>(kb).contains a)&&a6 bk uo nr kv kc))))&&(((a6 [] ni ni kt kc&&(a6 de pc pg li lc&&(kb).all (fun a=>a==mb||(li).contains a)))&&((kb).all (fun a=>a==ly||(kt).contains a)&&((kb).all (fun a=>a==lw||(kv).contains a)&&a6 im my my kq kb)))&&((a6 [(32,33),(14,15),(2,3)] tx ms jz jz&&(a6 cd pu oc J J&&a6 dd 38168309795 oc J J))&&(a6 cj s7 oc J J&&(a6 bv ox nm J J&&(ky).all (fun a=>(kn).contains a))))))&&(((((kn).all (fun a=>a==lz||(la).contains a)&&((kn).all (fun a=>a==4032||((B 4061)).contains a)&&(kn).all (fun a=>a==lw||(ky).contains a)))&&((kp).all (fun a=>a==4032||(kv).contains a)&&((ks).all (fun a=>a==63||(kx).contains a)&&(ks).all (fun a=>a==4032||(lk).contains a))))&&((((B 4078)).all (fun a=>(ko).contains a)&&(((B 4092)).all (fun a=>(kb).contains a)&&(jz).all (fun a=>a==4032||((B 4092)).contains a)))&&((jz).all (fun a=>a==mj||((B 4078)).contains a)&&((J).all (fun a=>a==4032||(kb).contains a)&&(J).all (fun a=>a==mj||(ko).contains a)))))&&((((J).all (fun a=>a==63||(jz).contains a)&&((J).all (fun a=>a==oi||(kq).contains a)&&(J).all (fun a=>a==mb||(kl).contains a)))&&((J).all (fun a=>a==lz||(ks).contains a)&&((J).all (fun a=>a==ly||(kg).contains a)&&(J).all (fun a=>a==lw||(kp).contains a))))&&(((J).all (fun a=>a==lv||(ke).contains a)&&((J).all (fun a=>a==me||(kn).contains a)&&a6 dg um mr ke jz))&&(a6 dm wf mr ke jz&&(a6 cq 738380544 mr ke jz&&(kh).all (fun a=>(ke).contains a)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3:((((((kh).all (fun a=>(ke).contains a)&&((kh).all (fun a=>(ke).contains a)&&(kh).all (fun a=>(ke).contains a)))&&(a6 jw oo nt kh kf&&((kh).all (fun a=>(ke).contains a)&&a6 jf 64356331579 lx J J)))&&((a6 bk uo nr kf kc&&(a6 cg 369190294 nr kf kc&&a6 df nz mr kp jz))&&(a6 cr va mr kp jz&&((kf).all (fun a=>(kb).contains a)&&(kf).all (fun a=>(kb).contains a)))))&&((((kf).all (fun a=>(kp).contains a)&&((kf).all (fun a=>(kp).contains a)&&a6 ie 62159588985 nh kk kk))&&(a6 ea pu ni kk kc&&(a6 cm og ni kk kc&&a6 f0 wn ms km jz)))&&((a6 fw vb ms ko jz&&(a6 et um oa J J&&a6 ec wr oa J J))&&((kz).all (fun a=>(km).contains a)&&((kz).all (fun a=>(ko).contains a)&&a6 f4 13844532 ms km jz)))))&&((((a6 ii 11714604 oa J J&&(a6 ey 7454748 nq ln jz&&(ku).all (fun a=>(km).contains a)))&&((ku).all (fun a=>(ln).contains a)&&(a6 eb wz rj lg ku&&a6 db 738200364 sd (B 3327) (B 4047))))&&((a6 [(24,26),(6,8),(0,2)] wu pe km kl&&(a6 br 469878556 pf J J&&a6 dp vb ng J J))&&(a6 co va oa J J&&(a6 ds wx pj J J&&(km).all (fun a=>a==lz||((B 3327)).contains a)))))&&((((km).all (fun a=>a==4032||(lg).contains a)&&((km).all (fun a=>a==mj||(kz).contains a)&&a6 jq 48330362925 om J J))&&(a6 bq 25088061440 om J J&&(a6 js 49073544000 om J J&&a6 bx 224694 oz J J)))&&((a6 cp nq pj J J&&(a6 ci oe pn J J&&a6 eu r4 pj J J))&&(a6 jg 59070443575 rz J J&&(a6 jj nt ms kb jz&&a6 ij oo ms kb jz))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e6:(((((a6 eg tv ms kl jz&&(a6 ff vt oh kb jz&&a6 ir 13844480 nx J J))&&(a6 [(11,23),(10,22),(8,20)] 55834791168 ps kr ku&&((kd).all (fun a=>(kb).contains a)&&(kd).all (fun a=>(kb).contains a))))&&(((kd).all (fun a=>(kl).contains a)&&((kd).all (fun a=>(kl).contains a)&&(kr).all (fun a=>(kb).contains a)))&&((kr).all (fun a=>(km).contains a)&&((kr).all (fun a=>(kb).contains a)&&(kr).all (fun a=>(kb).contains a)))))&&((((ka).all (fun a=>(kb).contains a)&&((ka).all (fun a=>(kb).contains a)&&(ka).all (fun a=>(kb).contains a)))&&((ka).all (fun a=>a==ve||(kr).contains a)&&((ka).all (fun a=>a==mb||(kd).contains a)&&(ka).all (fun a=>a==lw||(kf).contains a))))&&(((ka).all (fun a=>a==lv||(kh).contains a)&&(a6 eb wz rj kr ku&&(kr).all (fun a=>(ka).contains a)))&&(a6 je 66537902141 ru kr kr&&(a6 [(5,11),(1,7),(0,6)] ty mr kb jz&&(kc).all (fun a=>(kb).contains a))))))&&((((a6 jn s7 ni kc kc&&((kc).all (fun a=>(kg).contains a)&&(kc).all (fun a=>(kb).contains a)))&&((kc).all (fun a=>(kg).contains a)&&(a6 gj 18258068544 nx J J&&a6 gp 4527168 nx J J)))&&((a6 gl 3222012096 nx J J&&(a6 gn 44034333248 r6 kd kd&&a6 da tf ms kl jz))&&(a6 dt px ms kl jz&&((kd).all (fun a=>(kl).contains a)&&(kd).all (fun a=>(kl).contains a)))))&&(((a6 [(10,22),(7,19),(6,18)] 20724842515 ob kd kd&&(a6 fk 237177 rj kd ku&&a6 bt nm ox kh kc))&&(a6 gb 822086769 rx lh (B 2559)&&(a6 ck pj nq kb jz&&(ka).all (fun a=>(kb).contains a))))&&(((ka).all (fun a=>(kb).contains a)&&(a6 ja ot ot ka kg&&(ka).all (fun a=>a==63||(lh).contains a)))&&((ka).all (fun a=>a==oi||((B 4081)).contains a)&&((ka).all (fun a=>a==mj||((B 4069)).contains a)&&(ka).all (fun a=>a==lv||(kh).contains a)))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e9:((((((ka).all (fun a=>a==mb||(kd).contains a)&&((ka).all (fun a=>a==ly||(kc).contains a)&&(ka).all (fun a=>a==lz||(kk).contains a)))&&((ka).all (fun a=>a==lw||(kf).contains a)&&(a6 jt nd mh ka ka&&a6 gm s4 ni kk kc)))&&((a6 jl s6 mr kb jz&&(a6 [(9,13),(3,17),(1,11)] re re ke jz&&(kh).all (fun a=>(kb).contains a)))&&((kh).all (fun a=>(kb).contains a)&&((kh).all (fun a=>(ke).contains a)&&(kh).all (fun a=>(ke).contains a)))))&&(((a6 cc 11995710155 oe kb kb&&(a6 dw 11811205835 oz J J&&(ka).all (fun a=>(kb).contains a)))&&((ka).all (fun a=>(kb).contains a)&&((ka).all (fun a=>(kb).contains a)&&(ka).all (fun a=>a==lv||(kh).contains a))))&&(((ka).all (fun a=>a==lz||(kk).contains a)&&((ka).all (fun a=>a==63||(lh).contains a)&&(ka).all (fun a=>a==ly||(kc).contains a)))&&(a6 iq uc mr kb jz&&(a6 fd 11811205824 oq J J&&a6 fp 26843547200 nx J J)))))&&(((((ka).all (fun a=>(kb).contains a)&&((ka).all (fun a=>(kb).contains a)&&(ka).all (fun a=>(kb).contains a)))&&(a6 fj 52613352512 nx J J&&(a6 ik 216320 nx J J&&(ka).all (fun a=>(kb).contains a))))&&((a6 bz 68719472640 rs ka ka&&(a6 jb 25081939392 oh kb jz&&a6 fe vw oh kb jz))&&((ka).all (fun a=>(kb).contains a)&&((ka).all (fun a=>(kb).contains a)&&(ka).all (fun a=>(kb).contains a)))))&&(((a6 bz 68719214655 rt ka ka&&((kf).all (fun a=>(kb).contains a)&&a6 jy tv ng J J))&&((ka).all (fun a=>a==lw||(kf).contains a)&&((ka).all (fun a=>a==ly||(kc).contains a)&&(ka).all (fun a=>a==lz||(kk).contains a))))&&(((ka).all (fun a=>a==lv||(kh).contains a)&&(a6 gf ua nr kk kc&&(kf).all (fun a=>(kb).contains a)))&&((kf).all (fun a=>(kb).contains a)&&(a6 gf ua nr kf kf&&a6 dz 26843547225 ps kd ku))))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l3:(((((kd).all (fun a=>(kb).contains a)&&((kd).all (fun a=>(kb).contains a)&&a6 du 116508 nq kb jz))&&(a6 bx 91542 rg kb kb&&(a6 fh pn oh kb jz&&(ka).all (fun a=>(kb).contains a))))&&(((ka).all (fun a=>(kb).contains a)&&((ka).all (fun a=>(kb).contains a)&&(ka).all (fun a=>(kb).contains a)))&&(((ka).all (fun a=>a==mb||(kd).contains a)&&(ka).all (fun a=>a==lw||(kf).contains a))&&((ka).all (fun a=>a==ly||(kc).contains a)&&(ka).all (fun a=>a==lz||(kk).contains a)))))&&(((a6 jh 33294250015 mu ka ka&&(((B 2015)).all (fun a=>(kn).contains a)&&((B 3067)).all (fun a=>(kp).contains a)))&&(((kv).all (fun a=>(kb).contains a)&&((B 3807)).all (fun a=>(km).contains a))&&(((B 3807)).all (fun a=>(kn).contains a)&&(kz).all (fun a=>(km).contains a))))&&((((B 3835)).all (fun a=>(km).contains a)&&((lg).all (fun a=>(km).contains a)&&((B 3838)).all (fun a=>(km).contains a)))&&(((lf).all (fun a=>(kq).contains a)&&(kt).all (fun a=>(kb).contains a))&&(((B 4027)).all (fun a=>(kq).contains a)&&!n0 mi G5)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j7:(((((!Nat.beq (Nat.land (Nat.sub 36 (e5 lq As (B 2015))) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq At (B 2031))) 32) 32)&&(!Nat.beq (Nat.land (Nat.sub 32 (e5 lq Au kh)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Av (B 2039))) 32) 32))&&((!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Aw (B 2043))) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Ax ll)) 32) 32)&&(!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Ay (B 2046))) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Az ke)) 32) 32)))&&(((!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Ba ky)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bb (B 3055))) 32) 32)&&(!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bc kf)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bd (B 3063))) 32) 32))&&((!Nat.beq (Nat.land (Nat.sub 36 (e5 lq Be (B 3067))) 32) 32&&!Nat.beq (Nat.land (Nat.sub 35 (e5 lq Bf kv)) 32) 32)&&(!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bg (B 3070))) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bh kp)) 32) 32))))&&((((!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bi la)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bj ld)) 32) 32)&&(!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bk kk)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bl (B 3575))) 32) 32))&&((!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bm (B 3579))) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bn lk)) 32) 32)&&(!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bo kx)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bp ks)) 32) 32)))&&(((!Nat.beq (Nat.land (Nat.sub 34 (e5 lq Br kz)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 32 (e5 lq Bs kr)) 32) 32)&&(!Nat.beq (Nat.land (Nat.sub 36 (e5 lq Bt ku)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 34 (e5 lq Bu (B 3835))) 32) 32))&&((!Nat.beq (Nat.land (Nat.sub 34 (e5 lq Bv lg)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 34 (e5 lq Bw (B 3838))) 32) 32)&&(!Nat.beq (Nat.land (Nat.sub 34 (e5 lq Bx km)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq By lj)) 32) 32)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m5:((((!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Bz lc)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 32 (e5 lq Ca kc)) 32) 32)&&(!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Cb (B 3959))) 32) 32&&(!Nat.beq (Nat.land (Nat.sub 35 (e5 lq Cc lf)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 35 (e5 lq Cd kt)) 32) 32)))&&((!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Ce (B 3966))) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Cf kg)) 32) 32)&&(!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Cg lm)) 32) 32&&(!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Ch (B 4015))) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Cj (B 4023))) 32) 32))))&&(((!Nat.beq (Nat.land (Nat.sub 35 (e5 lq Ck (B 4027))) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Cl li)) 32) 32)&&(!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Cm (B 4030))) 32) 32&&(!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Cn kl)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Co kn)) 32) 32)))&&((!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Cp ko)) 32) 32&&(!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Cr ln)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Cs kq)) 32) 32))&&(!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Ct kb)) 32) 32&&(!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Cu jz)) 32) 32&&!Nat.beq (Nat.land (Nat.sub 33 (e5 lq Cv (B 4095))) 32) 32)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o4:((((gI.all (gA 8)&&gJ.all (gB 8))&&(gK.all (gC 8)&&yA.all (wW 3)))&&((yK.all (xG 7)&&dD.all (cS 9))&&(dE.all (cT 9)&&dF.all (cU 9))))&&(((yR.all (xN 6)&&nC.all (jW 8))&&(nG.all (kA 7)&&nH.all (kB 6)))&&((Xb.all (Uh 9)&&Xc.all (Ui 9))&&(Xd.all (Uj 9)&&Xe.all (Uk 9)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:((((Xg.all (Um 9)&&nQ.all (kK 9))&&(Xj.all (Up 8)&&nR.all (kL 6)))&&((nT.all (kN 8)&&Xl.all (Ur 9))&&(Xm.all (Us 9)&&Xn.all (Ut 9))))&&(((Xp.all (Uv 11)&&Xq.all (Uw 11))&&(Xr.all (Ux 11)&&Xs.all (Uy 11)))&&((Xt.all (Uz 11)&&Xu.all (Va 11))&&(Xv.all (Vb 11)&&Qf.all (Oy 11)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o6:((((Qg.all (Oz 11)&&Qh.all (Pa 11))&&(Qk.all (Pd 11)&&Ql.all (Pe 11)))&&((Qm.all (Pf 11)&&Qo.all (Ph 11))&&(Qp.all (Pi 11)&&oA.all (kU 10))))&&(((oB.all (kV 9)&&oJ.all (lD 7))&&(Xw.all (Vc 10)&&Xx.all (Vd 10)))&&((Xy.all (Ve 10)&&oM.all (lG 5))&&(Ya.all (Vg 9)&&Yb.all (Vh 9)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7:((((oR.all (lL 12)&&oU.all (lO 12))&&(oV.all (lP 12)&&oY.all (lS 7)))&&((oZ.all (lT 7)&&pA.all (lU 7))&&(Yf.all (Vl 10)&&Yg.all (Vm 10))))&&(((Yh.all (Vn 10)&&Yi.all (Vo 10))&&(Yj.all (Vp 10)&&Yk.all (Vq 10)))&&((Yl.all (Vr 10)&&Ym.all (Vs 10))&&(pE.all (lY 6)&&Yo.all (Vu 10)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8:((((Yp.all (Vv 10)&&Yq.all (Vw 10))&&(Yr.all (Vx 10)&&pH.all (mB 10)))&&((pJ.all (mD 10)&&pL.all (mF 9))&&(Yt.all (Vz 10)&&Yu.all (Wa 10))))&&(((Yv.all (Wb 10)&&Yw.all (Wc 10))&&(pM.all (mG 9)&&pO.all (mI 9)))&&((pQ.all (mK 9)&&Yy.all (We 10))&&(Yz.all (Wf 10)&&Za.all (Wg 10)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qd:Zb.all (Wh 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma A3:((qs.all (qo 3)&&(x7.all (qp 7)&&qt.all (qq 7)))&&(qu.all (qr 6)&&(xV.all (wR 5)&&xW.all (wS 5))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C8:((xX.all (wT 7)&&xZ.all (wV 6))&&(yB.all (wX 5)&&(yC.all (wY 5)&&yD.all (wZ 7))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma A4:((yE.all (xA 9)&&(yF.all (xB 5)&&yH.all (xD 4)))&&(yI.all (xE 7)&&(yJ.all (xF 6)&&yL.all (xH 7))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u6:(((yM.all (xI 5)&&yN.all (xJ 6))&&(yO.all (xK 6)&&(dC.all (cR 9)&&yQ.all (xM 5))))&&((yS.all (xO 6)&&yT.all (xP 8))&&(yU.all (xQ 8)&&(yV.all (xR 4)&&nB.all (jV 7)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u7:(((nD.all (jX 6)&&nE.all (jY 6))&&(nF.all (jZ 8)&&(nI.all (kC 5)&&nJ.all (kD 6))))&&((Xf.all (Ul 9)&&nK.all (kE 6))&&(nL.all (kF 6)&&(nM.all (kG 8)&&nN.all (kH 6)))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C9:((nO.all (kI 6)&&Xi.all (Uo 8))&&(nS.all (kM 8)&&(nY.all (kS 9)&&Qj.all (Pc 11))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G3:((Qn.all (Pg 11)&&nZ.all (kT 9))&&(oE.all (kY 6)&&oF.all (kZ 8)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma W0:(oH.all (lB 9)&&oK.all (lE 6))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma A5:((oL.all (lF 8)&&(oN.all (lH 7)&&oP.all (lJ 5)))&&(oQ.all (lK 5)&&(Yc.all (Vi 9)&&Yd.all (Vj 9))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M3:(oS.all (lM 9)&&(oW.all (lQ 7)&&oX.all (lR 8)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L8:(pD.all (lX 9)&&(pF.all (lZ 8)&&pG.all (mA 7)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma T9:(pI.all (mC 8)&&pN.all (mH 8))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:pP.all (mJ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gG:gL.all (gD 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xS:xY.all (wU 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xT:yG.all (xC 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dA:dG.all (cV 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xU:yP.all (xL 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ws:Xh.all (Un 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mM:nP.all (kJ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wt:Xk.all (Uq 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mN:nU.all (kO 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mO:nV.all (kP 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mP:nW.all (kQ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mQ:nX.all (kR 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wu:Xo.all (Uu 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qa:Qi.all (Pb 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qb:Qq.all (Pj 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mR:oC.all (kW 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mS:oD.all (kX 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mT:oG.all (lA 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mU:oI.all (lC 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wv:Xz.all (Vf 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mV:oO.all (lI 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ww:Ye.all (Vk 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fZ:Gf=D7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mL:D7.all (fun s=>!n0 rl s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wk:(p8.take 4).all (q3 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nr:((p8.drop 4).take 1).all (fun s=>!n0 rl s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:(L3.take 22).all (fun s=>!a1 ov rl sk mz nl 9 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:(L3.drop 22).all (fun s=>!a1 ov rl sk mz nl 9 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Wl:((p8.drop 4).take 1).all (q3 10)=true:=z9 ov rl sk mz nl 7 ((p8.drop 4).take 1) Nr (y2 L3 (fun s=>!a1 ov rl sk mz nl 9 s.ls s.pz s.ws) 22 My Mz)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wm:((p8.drop 5).take 5).all (q3 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wn:((p8.drop 10).take 1).all (q3 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wo:((p8.drop 11).take 5).all (q3 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wp:(p8.drop 16).all (q3 10)=true:=by decide +kernel
lemma gF:p8.all (q3 10)=true:=y2 p8 (q3 10) 4 Wk (n6 p8 (q3 10) 4 1 Wl (n6 p8 (q3 10) 5 5 Wm (n6 p8 (q3 10) 10 1 Wn (n6 p8 (q3 10) 11 5 Wo Wp))))
lemma gH:D7.all (q3 11)=true:=z9 ov rl sk mz nl 8 D7 mL gF
lemma mW:Gf.all (q3 11)=true:=T5 fZ gH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mX:oT.all (lN 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mY:pB.all (lV 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mZ:pC.all (lW 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wx:Yn.all (Vt 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wy:Ys.all (Vy 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nA:pK.all (mE 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wz:Yx.all (Wd 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:Ar=D2:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ny:(D2.take 1).all (D1 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:(D2.drop 1).all (D1 10)=true:=by decide +kernel
lemma Qc:D2.all (D1 10)=true:=y2 D2 (D1 10) 1 Ny Nz
lemma Xa:Ar.all (D1 10)=true:=T5 Ox Qc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cX:(let inpw:=cJ;if b5 lp lv 38194530594 13 inpw then !a1 lq mi mm lp lv 13 0 (Nat.sub 38194530594 (a8 inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cY:(let inpw:=cK;if b5 lp nn 149797 13 inpw then !a1 lq mi mm lp nn 13 0 (Nat.sub 149797 (a8 inpw)) inpw else true)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wi:G5=a9 lq mi Cq ka:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:(i8.take 2).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:((i8.drop 2).take 1).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pq:((i8.drop 3).take 2).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pr:((i8.drop 5).take 1).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ps:((i8.drop 6).take 1).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pt:((i8.drop 7).take 2).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pu:((i8.drop 9).take 1).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pv:((i8.drop 10).take 2).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pw:((i8.drop 12).take 5).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:((i8.drop 17).take 1).all (fun s=>!n0 mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:(K9.take 22).all (fun s=>!a1 lq mi mm lp ma 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:(K9.drop 22).all (fun s=>!a1 lq mi mm lp ma 11 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Px:((i8.drop 17).take 1).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=z9 lq mi mm lp ma 9 ((i8.drop 17).take 1) Nh (y2 K9 (fun s=>!a1 lq mi mm lp ma 11 s.ls s.pz s.ws) 22 Mp Mq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:((i8.drop 18).take 1).all (fun s=>!n0 mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:(K1.take 22).all (fun s=>!a1 lq mi mm lp ma 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:(K1.drop 22).all (fun s=>!a1 lq mi mm lp ma 11 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Nt:((i8.drop 18).take 1).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=z9 lq mi mm lp ma 9 ((i8.drop 18).take 1) Mw (y2 K1 (fun s=>!a1 lq mi mm lp ma 11 s.ls s.pz s.ws) 22 Lz Ma)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nu:((i8.drop 19).take 2).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nv:((i8.drop 21).take 4).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:((i8.drop 25).take 1).all (fun s=>!n0 mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:(K2.take 22).all (fun s=>!a1 lq mi mm lp ma 11 s.ls s.pz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mc:(K2.drop 22).all (fun s=>!a1 lq mi mm lp ma 11 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Nw:((i8.drop 25).take 1).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=z9 lq mi mm lp ma 9 ((i8.drop 25).take 1) Mx (y2 K2 (fun s=>!a1 lq mi mm lp ma 11 s.ls s.pz s.ws) 22 Mb Mc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nx:(i8.drop 26).all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma cZ:i8.all (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws)=true:=y2 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 2 Po (n6 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 2 1 Pp (n6 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 3 2 Pq (n6 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 5 1 Pr (n6 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 6 1 Ps (n6 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 7 2 Pt (n6 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 9 1 Pu (n6 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 10 2 Pv (n6 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 12 5 Pw (n6 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 17 1 Px (n6 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 18 1 Nt (n6 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 19 2 Nu (n6 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 21 4 Nv (n6 i8 (fun s=>!a1 lq mi mm lp ma 12 s.ls s.pz s.ws) 25 1 Nw Nx)))))))))))))
lemma s0:X nx J 3:=c8 (a5 (O (O l9)) (U (O (O f8)))) a4 (O A3)
lemma s1:X 87360 J 3:=a7 (M':=nx) (A':=J) ju (U (O (O g2))) s0
lemma l5:X nt kf 7:=c8 (a5 (N (O l9)) (U (F (O (O f8))))) (H (b9 3061 (b8 s1)) a4) (U (N A3))
lemma qv:X pt lm 7:=a7 (M':=nt) (A':=kf) cw (U (F (O (O g2)))) l5
lemma Ju:X nj ky 7:=c8 (a5 (T (O l9)) (F (F (O (O f8))))) a4 (F (N A3))
lemma qw:X nj lj 7:=a7 (M':=nj) (A':=ky) ei (F (F (O (O g2)))) Ju
lemma n8:X ms jz 6:=c8 (a5 (G (O l9)) (U (N (O f8)))) (H (b9 4094 (b8 s0)) a4) (T A3)
lemma qx:X sv kn 6:=a7 (M':=ms) (A':=jz) ga (U (N (O g2))) n8
lemma qy:X pt kn 6:=a7 (M':=ms) (A':=jz) el (U (F (N (O g2)))) n8
lemma gM:Z mq lm 8 []:=d9 (a5 (O (N l9)) (U (F (N (O f8))))) (H qv a4) (O (O o4))
lemma gN:Z mq ky 8 [mb]:=d9 (a5 (O (N l9)) (F (F (N (O f8))))) (H Ju a4) (N (O o4))
lemma gO:Z mq lj 8 [lw,mb]:=d9 (a5 (O (N l9)) (U (T (O f8)))) (H qw a4) (T (O o4))
lemma gP:Z mq kn 8 [ly,lw,mb]:=d9 (a5 (O (N l9)) (U (F (T (O f8))))) (H qx (H qy a4)) gG
lemma gQ:Z mq kn 8 [lw,mb]:=e1 ly (F (F (N (O g2)))) gO gP
lemma gR:Z mq kn 8 [mb]:=e1 lw (U (T (O g2))) gN gQ
lemma gS:Z mq kn 8 []:=e1 mb (U (F (T (O g2)))) gM gR
lemma E7:X mq kn 8:=p9 gS
lemma yW:X 167977 J 3:=a7 (M':=nx) (A':=J) [(14,15),(2,3)] (F (F (T (O g2)))) s0
lemma o9:X oa J 5:=c8 (a5 (N (N l9)) (F (F (T (O f8))))) (H yW a4) (U (G A3))
lemma yX:X pg J 5:=a7 (M':=oa) (A':=J) ee (U (G (O g2))) o9
lemma H7:X xd J 3:=a7 (M':=nx) (A':=J) gw (U (F (G (O g2)))) s0
lemma l4:X ng J 5:=c8 (a5 (T (N l9)) (U (G (O f8)))) (H H7 a4) (F (G A3))
lemma H8:X r2 J 5:=a7 (M':=ng) (A':=J) ep (F (F (G (O g2)))) l4
lemma P1:X tn J 5:=a7 (M':=oa) (A':=J) fq (U (O (N g2))) o9
lemma Iw:X ui J 5:=a7 (M':=ng) (A':=J) [(11,29),(10,28),(6,24)] (U (F (O (N g2)))) l4
lemma yY:X 587345920 J 3:=a7 (M':=nx) (A':=J) iv (F (F (O (N g2)))) s0
lemma yZ:X 839065600 J 3:=a7 (M':=nx) (A':=J) ig (U (N (N g2))) s0
lemma zA:X 318844928 J 3:=a7 (M':=nx) (A':=J) gr (U (F (N (N g2)))) s0
lemma Ix:X wq J 3:=a7 (M':=nx) (A':=J) iz (F (F (N (N g2)))) s0
lemma v2:X oc J 7:=c8 (a5 (G (N l9)) (U (F (G (O f8))))) (H yX (H H8 (H P1 (H Iw (H yY (H yZ (H zA (H Ix a4)))))))) (O C8)
lemma Iy:X s4 J 7:=a7 (M':=oc) (A':=J) cb (U (T (N g2))) v2
lemma zB:X rh kn 6:=a7 (M':=ms) (A':=jz) gk (U (F (T (N g2)))) n8
lemma zC:X s6 J 5:=a7 (M':=oa) (A':=J) it (F (F (T (N g2)))) o9
lemma zD:X tx J 5:=a7 (M':=ng) (A':=J) dx (U (G (N g2))) l4
lemma Iz:X og la 8:=c8 (a5 (O (T l9)) (F (F (G (O f8))))) (H (c7 (U (F (G (N g2)))) zB) (H (b9 3551 (b8 zC)) (H (b9 3551 (b8 zD)) a4))) xS
lemma zE:X 37580963875 J 3:=a7 (M':=nx) (A':=J) gv (F (F (G (N g2)))) s0
lemma n7:X mr jz 6:=c8 (a5 (N (T l9)) (U (O (N f8)))) (H (b9 4094 (b8 zE)) a4) (N C8)
lemma zF:X oa kq 6:=a7 (M':=mr) (A':=jz) dv (U (O (T g2))) n7
lemma y9:X rk J 3:=c8 (a5 (T (T l9)) (U (F (O (N f8))))) a4 (G (O o4))
lemma zG:X 172074 J 3:=a7 (M':=rk) (A':=J) [(12,15),(0,3)] (U (F (O (T g2)))) y9
lemma H9:X re jz 5:=c8 (a5 (G (T l9)) (F (F (O (N f8))))) (H (b9 4094 (b8 zG)) a4) (T C8)
lemma zH:X re kq 5:=a7 (M':=re) (A':=jz) jr (F (F (O (T g2)))) H9
lemma Ja:X oq kq 5:=c8 (a5 (O (G l9)) (U (N (N f8)))) (H (b9 4091 (b8 y9)) a4) (U (G C8))
lemma Jb:X rd kq 7:=c8 (a5 (N (G l9)) (U (F (N (N f8))))) (H zF (H zH (H Ja a4))) (F (G C8))
lemma Jc:X tm ke 7:=a7 (M':=rd) (A':=kq) bp (U (N (T g2))) Jb
lemma zI:X rn ke 6:=a7 (M':=mr) (A':=jz) dq (U (F (N (T g2)))) n7
lemma zJ:X ul ke 6:=a7 (M':=mr) (A':=jz) dh (F (F (N (T g2)))) n7
lemma Jd:X oa ke 6:=a7 (M':=mr) (A':=jz) ej (U (T (T g2))) n7
lemma zK:X tn ke 6:=a7 (M':=mr) (A':=jz) fo (U (F (T (T g2)))) n7
lemma Je:X ot ke 9:=c8 (a5 (T (G l9)) (F (F (N (N f8))))) (H Jc (H zI (H zJ (H Jd (H zK a4))))) (O A4)
lemma P2:X 79040 J 3:=a7 (M':=rk) (A':=J) jv (F (F (T (T g2)))) y9
lemma v3:X rg kb 5:=c8 (a5 (G (G l9)) (U (T (N f8)))) (H (b9 4093 (b8 P2)) a4) (U (N A4))
lemma zL:X 233016 ks 5:=a7 (M':=rg) (A':=kb) eh (U (G (T g2))) v3
lemma zM:X pk ks 5:=a7 (M':=oq) (A':=kq) bn (U (F (G (T g2)))) Ja
lemma I1:X pd kk 8:=c8 (a5 (O (O l6)) (U (F (T (N f8))))) (H (c7 (F (F (G (T g2)))) zL) (H (c7 (U (O (G g2))) zM) a4)) xT
lemma zN:X tp kv 8:=a7 (M':=pd) (A':=kk) f6 (U (F (O (G g2)))) I1
lemma Jf:X pw kp 8:=a7 (M':=mq) (A':=kn) fm (F (F (O (G g2)))) E7
lemma Jg:X tk kg 7:=a7 (M':=rd) (A':=kq) bl (U (N (G g2))) Jb
lemma zO:X vg J 3:=a7 (M':=nx) (A':=J) [(11,14),(5,12),(2,6)] (U (F (N (G g2)))) s0
lemma x5:X oq J 4:=c8 (a5 (O (G l9)) (F (F (T (N f8))))) (H zO a4) (F (N A4))
lemma Jh:X oz kc 7:=c8 (a5 (N (O l6)) (U (G (N f8)))) (H (c7 (F (F (N (G g2)))) v3) (H (b9 3957 (b8 x5)) a4)) (T A4)
lemma zP:X oz kt 7:=a7 (M':=oz) (A':=kc) [] (U (T (G g2))) Jh
lemma P3:X nz kc 6:=c8 (a5 (T (O l6)) (U (F (G (N f8))))) (H (b9 3957 (b8 P2)) a4) (U (G A4))
lemma zQ:X rn kt 6:=a7 (M':=nz) (A':=kc) jx (U (F (T (G g2)))) P3
lemma zR:X nz kt 6:=a7 (M':=nz) (A':=kc) [] (F (F (T (G g2)))) P3
lemma Ji:X pl kg 5:=a7 (M':=re) (A':=jz) fg (U (G (G g2))) H9
lemma zS:X 402753024 J 3:=a7 (M':=rk) (A':=J) gg (U (F (G (G g2)))) y9
lemma zT:X pk (B 4077) 7:=c8 (a5 (G (O l6)) (F (F (G (N f8))))) (H (b9 4077 (b8 zS)) a4) (O (N o4))
lemma zU:X oq (B 1919) 7:=a7 (M':=pk) (A':=(B 4077)) dr (F (F (G (G g2)))) zT
lemma Jj:X wp J 3:=a7 (M':=rk) (A':=J) ip (U (O (O f1))) y9
lemma Jk:X pg lc 7:=c8 (a5 (O (N l6)) (U (O (T f8)))) (H (b9 3951 (b8 Jj)) a4) (F (G A4))
lemma zV:X oz lf 8:=a7 (M':=pd) (A':=kk) cx (U (F (O (O f1)))) I1
lemma zW:X pg kg 6:=a7 (M':=mr) (A':=jz) f2 (F (F (O (O f1)))) n7
lemma zX:X 155686 J 3:=a7 (M':=rk) (A':=J) [(12,14),(0,2)] (U (N (O f1))) y9
lemma z3:X nq jz 5:=c8 (a5 (N (N l6)) (U (F (O (T f8))))) (H (b9 4094 (b8 zX)) a4) (U (O u6))
lemma zY:X sh kg 5:=a7 (M':=nq) (A':=jz) ch (U (F (N (O f1)))) z3
lemma B5:X oz J 6:=c8 (a5 (N (O l6)) (F (F (O (T f8))))) (H l4 a4) (F (O u6))
lemma z4:X nz J 5:=a7 (M':=oa) (A':=J) ed (F (F (N (O f1)))) o9
lemma P4:X tq J 5:=a7 (M':=oa) (A':=J) gq (U (T (O f1))) o9
lemma I3:X uz J 4:=a7 (M':=oq) (A':=J) dl (U (F (T (O f1)))) x5
lemma Jl:X sg kb 6:=c8 (a5 (T (N l6)) (U (N (T f8)))) (H (b9 4093 (b8 z4)) (H (b9 4093 (b8 P4)) (H (b9 4093 (b8 I3)) a4))) (U (N u6))
lemma Jm:X wt kg 6:=a7 (M':=sg) (A':=kb) ct (F (F (T (O f1)))) Jl
lemma fL:Z mw kt 9 []:=d9 (a5 (G (N l6)) (U (F (N (T f8))))) (H (c7 (U (G (O f1))) Jg) (H zP (H zQ (H zR (H (c7 (U (F (G (O f1)))) Ji) a4))))) (U (F (N u6)))
lemma fM:Z mw (B 1919) 9 [4032]:=d9 (a5 (G (N l6)) (F (F (N (T f8))))) (H zU a4) (N (N o4))
lemma fN:Z mw lc 9 [lv,4032]:=d9 (a5 (G (N l6)) (U (T (T f8)))) (H Jk a4) (T (N o4))
lemma fO:Z mw lf 9 [mj,lv,4032]:=d9 (a5 (G (N l6)) (U (F (T (T f8))))) (H zV a4) (G (N o4))
lemma fP:Z mw kg 9 [oi,mj,lv,4032]:=d9 (a5 (G (N l6)) (F (F (T (T f8))))) (H zW (H (b9 3967 (b8 H8)) (H zY (H (b9 3967 (b8 B5)) (H (b9 3967 (b8 P1)) (H (b9 3967 (b8 z4)) (H Ji (H Jm a4)))))))) dA
lemma fQ:Z mw kg 9 [mj,lv,4032]:=e1 oi (F (F (G (O f1)))) fO fP
lemma fR:Z mw kg 9 [lv,4032]:=e1 mj (U (O (N f1))) fN fQ
lemma fS:Z mw kg 9 [4032]:=e1 lv (U (F (O (N f1)))) fM fR
lemma fT:Z mw kg 9 []:=e1 4032 (F (F (O (N f1)))) fL fS
lemma P5:X mw kg 9:=p9 fT
lemma x6:X pc kb 6:=a7 (M':=mr) (A':=jz) jk (U (N (N f1))) n7
lemma Jn:X tf J 5:=a7 (M':=ng) (A':=J) fb (U (F (N (N f1)))) l4
lemma z5:X ni kc 8:=c8 (a5 (O (T l6)) (U (G (T f8)))) (H P3 (H (c7 (F (F (N (N f1)))) x6) (H (b9 3957 (b8 Jn)) a4))) xU
lemma zZ:X pu lk 8:=a7 (M':=ni) (A':=kc) ea (U (T (N f1))) z5
lemma qa:X tj kx 8:=a7 (M':=og) (A':=la) ca (U (F (T (N f1)))) Iz
lemma I5:X nj jz 5:=c8 (a5 (T (O l9)) (U (F (G (T f8))))) a4 (F (F (N u6)))
lemma qb:X nj kl 5:=a7 (M':=nj) (A':=jz) [(25,34),(4,24),(1,30)] (F (F (T (N f1)))) I5
lemma qc:X oy kl 6:=c8 (a5 (N (T l6)) (F (F (G (T f8))))) (H qb a4) (O (T o4))
lemma P6:X pt J 5:=a7 (M':=ng) (A':=J) fs (U (G (N f1))) l4
lemma B6:X oh jz 6:=c8 (a5 (T (T l6)) (U (O (G f8)))) (H (b9 4094 (b8 P6)) a4) (U (T u6))
lemma qd:X 22900985877 kd 6:=a7 (M':=oh) (A':=jz) cl (U (F (G (N f1)))) B6
lemma qe:X 7516221447 kl 5:=a7 (M':=rg) (A':=kb) eo (F (F (G (N f1)))) v3
lemma qf:X ud J 5:=a7 (M':=ng) (A':=J) cu (U (O (T f1))) l4
lemma qg:X ue kl 5:=a7 (M':=nq) (A':=jz) gc (U (F (O (T f1)))) z3
lemma Jo:X pv kd 8:=c8 (a5 (G (T l6)) (U (F (O (G f8))))) (H (c7 (F (F (O (T f1)))) qc) (H qd (H (b9 4021 (b8 H8)) (H (c7 (U (N (T f1))) qe) (H (b9 4021 (b8 qf)) (H (c7 (U (F (N (T f1)))) qg) a4)))))) (F (T u6))
lemma qh:X ub kg 8:=a7 (M':=pv) (A':=kd) ce (F (F (N (T f1)))) Jo
lemma P7:X uu J 5:=a7 (M':=ng) (A':=J) fu (U (T (T f1))) l4
lemma I7:X rh J 5:=a7 (M':=ng) (A':=J) jd (U (F (T (T f1)))) l4
lemma E4:X s5 J 5:=a7 (M':=ng) (A':=J) ft (F (F (T (T f1)))) l4
lemma Jp:X nh kh 8:=c8 (a5 (O (G l6)) (F (F (O (G f8))))) (H (b9 2037 (b8 P7)) (H (b9 2037 (b8 I7)) (H (b9 2037 (b8 E4)) a4))) (U (G u6))
lemma qi:X nh ll 8:=a7 (M':=nh) (A':=kh) [] (U (G (T f1))) Jp
lemma E5:X px J 5:=a7 (M':=ng) (A':=J) ix (U (F (G (T f1)))) l4
lemma qj:X 104000 J 3:=a7 (M':=rk) (A':=J) jm (F (F (G (T f1)))) y9
lemma z6:X pj J 4:=c8 (a5 (N (G l6)) (U (N (G f8)))) (H qj a4) (U (F (G u6)))
lemma G8:X sh J 4:=a7 (M':=pj) (A':=J) fl (U (O (G f1))) z6
lemma pR:X 18538824768 J 3:=a7 (M':=nx) (A':=J) gi (U (F (O (G f1)))) s0
lemma pS:X 3221225667 J 3:=a7 (M':=nx) (A':=J) il (F (F (O (G f1)))) s0
lemma D8:X ob kb 7:=c8 (a5 (T (G l6)) (U (F (N (G f8))))) (H (b9 4093 (b8 Jn)) (H (b9 4093 (b8 E5)) (H (b9 4093 (b8 G8)) (H (b9 4093 (b8 pR)) (H (b9 4093 (b8 pS)) a4))))) (F (F (G u6)))
lemma pT:X mq ke 7:=a7 (M':=ob) (A':=kb) ic (U (N (G f1))) D8
lemma pU:X ry ke 8:=c8 (a5 (G (G l6)) (F (F (N (G f8))))) (H pT a4) (N (T o4))
lemma pV:X ow ke 8:=a7 (M':=ry) (A':=ke) [(32,33),(26,27),(2,3)] (U (F (N (G f1)))) pU
lemma pW:X oy jz 6:=c8 (a5 (N (T l6)) (U (T (G f8)))) (H I5 a4) (U (O u7))
lemma pX:X 29444014107 ko 6:=a7 (M':=oy) (A':=jz) ia (F (F (N (G f1)))) pW
lemma pY:X 62159585337 ko 6:=a7 (M':=oh) (A':=jz) ew (U (T (G f1))) B6
lemma pZ:X r0 jz 6:=c8 (a5 (O (O i9)) (U (F (T (G f8))))) (H z3 a4) (F (O u7))
lemma qA:X 63250104378 ko 6:=a7 (M':=r0) (A':=jz) cv (U (F (T (G f1)))) pZ
lemma qB:X ow ld 8:=c8 (a5 (N (O i9)) (F (F (T (G f8))))) (H (c7 (F (F (T (G f1)))) pX) (H (c7 (U (G (G f1))) pY) (H (c7 (U (F (G (G f1)))) qA) a4))) (U (N u7))
lemma qC:X ow kx 8:=a7 (M':=ow) (A':=ld) iy (F (F (G (G f1)))) qB
lemma Gg:X sv J 5:=a7 (M':=ng) (A':=J) iw (U (O (O g3))) l4
lemma G9:X uf J 5:=a7 (M':=ng) (A':=J) fy (U (F (O (O g3)))) l4
lemma Gh:X nh J 7:=c8 (a5 (O (G l6)) (U (G (G f8)))) (H E4 (H G9 (H P6 a4))) (T (T o4))
lemma qD:X pl jz 5:=a7 (M':=re) (A':=jz) gz (F (F (O (O g3)))) H9
lemma qE:X ub kp 8:=a7 (M':=pv) (A':=kd) dk (U (N (O g3))) Jo
lemma Gi:X vv J 5:=a7 (M':=ng) (A':=J) fa (U (F (N (O g3)))) l4
lemma qF:X mq J 6:=c8 (a5 (O (N l9)) (U (F (G (G f8))))) (H Gg (H P6 a4)) (G (T o4))
lemma N2:X pe J 5:=c8 (a5 (T (O i9)) (F (F (G (G f8))))) (H G8 a4) (U (F (N u7)))
lemma Gj:X th J 6:=c8 (a5 (G (O i9)) (U (O (O f9)))) (H N2 a4) (F (F (N u7)))
lemma qG:X 54525952050 J 4:=a7 (M':=pj) (A':=J) cz (F (F (N (O g3)))) z6
lemma Zc:Z mf kg 9 []:=d9 (a5 (O (N i9)) (U (F (O (O f9))))) (H qh a4) (O (G o4))
lemma Zd:Z mf ll 9 [ly]:=d9 (a5 (O (N i9)) (F (F (O (O f9))))) (H qi a4) (N (G o4))
lemma Ze:Z mf ke 9 [4032,ly]:=d9 (a5 (O (N i9)) (U (N (O f9)))) (H pV a4) (T (G o4))
lemma Zf:Z mf ke 9 [ly]:=e1 4032 (U (T (O g3))) Zd Ze
lemma Zg:Z mf kx 9 [lv,ly]:=d9 (a5 (O (N i9)) (U (F (N (O f9))))) (H qC a4) (G (G o4))
lemma Zh:Z mf jz 9 [lz,lv,ly]:=d9 (a5 (O (N i9)) (F (F (N (O f9))))) (H (b9 4094 (b8 Gg)) (H (b9 4094 (b8 E5)) (H (b9 4094 (b8 Gh)) (H qD (H I5 a4))))) (U (T u7))
lemma Zi:Z mf jz 9 [lv,ly]:=e1 lz (U (F (T (O g3)))) Zg Zh
lemma Zj:Z mf kp 9 [63,lv,ly]:=d9 (a5 (O (N i9)) (U (T (O f9)))) (H qE a4) (O (O o5))
lemma Zk:Z mf J 9 [lw,63,lv,ly]:=d9 (a5 (O (N i9)) (U (F (T (O f9))))) (H E4 (H Gi (H I7 (H qF (H Gj (H qG (H P7 a4))))))) Ws
lemma Zl:Z mf J 9 [63,lv,ly]:=e1 lw (F (F (T (O g3)))) Zj Zk
lemma Qr:Z mf J 9 [lv,ly]:=e1 63 (U (G (O g3))) Zi Zl
lemma Qs:Z mf J 9 [ly]:=e1 lv (U (F (G (O g3)))) Zf Qr
lemma Qt:Z mf J 9 []:=e1 ly (F (F (G (O g3)))) Zc Qs
lemma H0:X mf J 9:=p9 Qt
lemma N3:X rn J 5:=a7 (M':=oa) (A':=J) gx (U (O (N g3))) o9
lemma Gk:X wo J 4:=a7 (M':=oq) (A':=J) ev (U (F (O (N g3)))) x5
lemma Gl:X se J 6:=c8 (a5 (N (N i9)) (F (F (T (O f9))))) (H N3 (H z4 (H Gk (H H7 (H Ix a4))))) (F (T u7))
lemma N4:X rd J 6:=c8 (a5 (N (G l9)) (U (G (O f9)))) (H o9 (H x5 a4)) (U (G u7))
lemma Gm:X tk J 6:=a7 (M':=rd) (A':=J) bl (F (F (O (N g3)))) N4
lemma Gn:X mw J 8:=c8 (a5 (G (N l6)) (U (F (G (O f9))))) (H v2 (H Gl (H Gm (H B5 (H l4 (H z4 (H N3 (H Gk a4)))))))) (U (F (G u7)))
lemma qH:X pm J 8:=a7 (M':=mw) (A':=J) bw (U (N (N g3))) Gn
lemma N5:X og J 7:=a7 (M':=oc) (A':=J) bu (U (F (N (N g3)))) v2
lemma D9:X ug J 5:=a7 (M':=ng) (A':=J) bx (F (F (N (N g3)))) l4
lemma qI:X 153920 J 3:=a7 (M':=nx) (A':=J) ij (U (T (N g3))) s0
lemma qJ:X vp J 6:=c8 (a5 (T (N i9)) (F (F (G (O f9))))) (H l4 (H D9 (H s1 (H s0 (H qI a4))))) (F (F (G u7)))
lemma qK:X 39728601445 J 6:=a7 (M':=vp) (A':=J) fv (U (F (T (N g3)))) qJ
lemma qL:X mr J 5:=a7 (M':=oa) (A':=J) ef (F (F (T (N g3)))) o9
lemma qM:X ue J 4:=a7 (M':=pj) (A':=J) em (U (G (N g3))) z6
lemma N6:X pf J 6:=c8 (a5 (G (N i9)) (U (O (N f9)))) (H qL (H qM a4)) (O C9)
lemma qN:X 47244823340 J 6:=a7 (M':=pf) (A':=J) bs (U (F (G (N g3)))) N6
lemma Go:X ms J 5:=a7 (M':=ng) (A':=J) dy (F (F (G (N g3)))) l4
lemma Gp:X wf J 5:=a7 (M':=oa) (A':=J) bx (U (O (T g3))) o9
lemma N7:X oo J 5:=a7 (M':=ng) (A':=J) gh (U (F (O (T g3)))) l4
lemma E0:X om J 8:=c8 (a5 (O (T i9)) (U (F (O (N f9))))) (H N5 (H qK (H qN (H Go (H Gp (H N7 a4)))))) mM
lemma qO:X 61203521145 J 8:=a7 (M':=om) (A':=J) ek (F (F (O (T g3)))) E0
lemma qP:X mo J 9:=c8 (a5 (N (T i9)) (F (F (O (N f9))))) (H qH (H qO a4)) (N (O o5))
lemma qQ:X 46892494891 J 8:=a7 (M':=om) (A':=J) cf (U (N (T g3))) E0
lemma qR:X tq kp 6:=a7 (M':=mr) (A':=jz) cs (U (F (N (T g3)))) n7
lemma Gq:X wm J 5:=a7 (M':=ng) (A':=J) gy (F (F (N (T g3)))) l4
lemma qS:X ui kl 6:=a7 (M':=ms) (A':=jz) es (U (T (T g3))) n8
lemma N8:X ng kl 6:=a7 (M':=ms) (A':=jz) fx (U (F (T (T g3)))) n8
lemma Gr:X pd J 6:=a7 (M':=oz) (A':=J) cy (F (F (T (T g3)))) B5
lemma Gs:X ul J 5:=a7 (M':=oa) (A':=J) [(5,29),(3,27),(0,24)] (U (G (T g3))) o9
lemma Gt:X ww J 6:=a7 (M':=pf) (A':=J) cn (U (F (G (T g3)))) N6
lemma qT:X 956538432 J 6:=a7 (M':=se) (A':=J) [(25,27),(13,15),(7,9)] (F (F (G (T g3)))) Gl
lemma qU:X 671252520 J 3:=a7 (M':=nx) (A':=J) jc (U (O (G g3))) s0
lemma qV:X 688033792 J 3:=a7 (M':=nx) (A':=J) iu (U (F (O (G g3)))) s0
lemma Zm:Z nm kp 8 []:=d9 (a5 (T (T i9)) (U (N (N f9)))) (H qR (H (b9 3071 (b8 l4)) (H (b9 3071 (b8 Gq)) a4))) (N C9)
lemma Zn:Z nm kl 8 [lw]:=d9 (a5 (T (T i9)) (U (F (N (N f9))))) (H qS (H N8 a4)) (T (O o5))
lemma Zo:Z nm J 8 [mb,lw]:=d9 (a5 (T (T i9)) (F (F (N (N f9))))) (H Gr (H o9 (H Gq (H Gs (H Gt (H Iw (H qT (H l4 (H qU (H qV a4)))))))))) Wt
lemma Zp:Z nm J 8 [lw]:=e1 mb (F (F (O (G g3)))) Zn Zo
lemma Zq:Z nm J 8 []:=e1 lw (U (N (G g3))) Zm Zp
lemma H1:X nm J 8:=p9 Zq
lemma N9:X ug km 6:=a7 (M':=ms) (A':=jz) ib (U (F (N (G g3)))) n8
lemma qW:X oe jz 6:=c8 (a5 (G (T i9)) (U (T (N f9)))) (H (b9 4094 (b8 D9)) a4) (G (O o5))
lemma qX:X 56908533813 km 6:=a7 (M':=oe) (A':=jz) io (F (F (N (G g3)))) qW
lemma Gu:X nt J 5:=a7 (M':=ng) (A':=J) ez (U (T (G g3))) l4
lemma qY:X mn km 8:=c8 (a5 (O (G i9)) (U (F (T (N f9))))) (H N9 (H qX (H (b9 3839 (b8 Gu)) (H (b9 3839 (b8 N7)) a4)))) (T C9)
lemma qZ:X 62159818809 ks 8:=a7 (M':=mn) (A':=km) er (U (F (T (G g3)))) qY
lemma rA:X sp ks 8:=c8 (a5 (N (G i9)) (F (F (T (N f9))))) (H (b9 3583 (b8 Iy)) a4) (O (N o5))
lemma O0:X tp J 6:=a7 (M':=oz) (A':=J) dc (F (F (T (G g3)))) B5
lemma Gv:X wv J 5:=a7 (M':=ng) (A':=J) dn (U (G (G g3))) l4
lemma rB:X pp ks 8:=c8 (a5 (T (G i9)) (U (G (N f9)))) (H (b9 3583 (b8 O0)) (H (b9 3583 (b8 Gt)) (H (b9 3583 (b8 Gv)) (H (b9 3583 (b8 P4)) (H (b9 3583 (b8 N2)) (H (b9 3583 (b8 z6)) (H (b9 3583 (b8 I3)) a4))))))) mN
lemma O1:X tj J 7:=a7 (M':=oc) (A':=J) [(24,27),(12,15),(0,3)] (U (F (G (G g3)))) v2
lemma Gw:X tm J 6:=a7 (M':=rd) (A':=J) bp (F (F (G (G g3)))) N4
lemma rC:X 704817792 J 4:=a7 (M':=oq) (A':=J) fz (U (O (O g4))) x5
lemma rD:X pk J 4:=a7 (M':=oq) (A':=J) bn (U (F (O (O g4)))) x5
lemma Gx:X ti J 8:=c8 (a5 (G (G i9)) (U (F (G (N f9))))) (H O1 (H Gr (H Gm (H Gw (H O0 (H rC (H rD a4))))))) mO
lemma Gy:X ni J 7:=a7 (M':=oc) (A':=J) di (F (F (O (O g4)))) v2
lemma rE:X ud ko 6:=a7 (M':=ms) (A':=jz) fc (U (N (O g4))) n8
lemma Gz:X r2 ko 6:=a7 (M':=ms) (A':=jz) ex (U (F (N (O g4)))) n8
lemma rF:X nj ko 5:=a7 (M':=nj) (A':=jz) ei (F (F (N (O g4)))) I5
lemma Ha:X pw ko 8:=c8 (a5 (O (O i5)) (F (F (G (N f9))))) (H rE (H Gz (H rF a4))) mP
lemma rG:X mq kl 8:=a7 (M':=pw) (A':=ko) fr (U (T (O g4))) Ha
lemma rH:X 7516221888 kg 5:=a7 (M':=rg) (A':=kb) en (U (F (T (O g4)))) v3
lemma O2:X r4 kb 5:=a7 (M':=nq) (A':=jz) ji (F (F (T (O g4)))) z3
lemma E1:X nr kc 8:=c8 (a5 (N (O i5)) (U (O (T f9)))) (H (c7 (F (F (N (N f1)))) x6) (H (c7 (U (G (O g4))) rH) (H (c7 (U (F (G (O g4)))) O2) a4))) mQ
lemma rI:X uo kv 8:=a7 (M':=nr) (A':=kc) bk (F (F (G (O g4)))) E1
lemma rJ:X ni kt 8:=a7 (M':=ni) (A':=kc) [] (U (O (N g4))) z5
lemma rK:X pc li 7:=a7 (M':=pg) (A':=lc) de (U (F (O (N g4)))) Jk
lemma Zr:Z my kv 9 []:=d9 (a5 (T (O i5)) (U (F (O (T f9))))) (H rI a4) (N (N o5))
lemma Zs:Z my kt 9 [lw]:=d9 (a5 (T (O i5)) (F (F (O (T f9))))) (H rJ a4) (T (N o5))
lemma Zt:Z my li 9 [ly,lw]:=d9 (a5 (T (O i5)) (U (N (T f9)))) (H rK a4) (G (N o5))
lemma Zu:Z my kb 9 [mb,ly,lw]:=d9 (a5 (T (O i5)) (U (F (N (T f9))))) (H D8 (H x6 (H v3 (H (b9 4093 (b8 z4)) a4)))) Wu
lemma Zv:Z my kb 9 [ly,lw]:=e1 mb (F (F (O (N g4)))) Zt Zu
lemma Zw:Z my kb 9 [lw]:=e1 ly (U (N (N g4))) Zs Zv
lemma Zx:Z my kb 9 []:=e1 lw (U (F (N (N g4)))) Zr Zw
lemma E2:X my kb 9:=p9 Zx
lemma O3:X my kq 9:=a7 (M':=my) (A':=kb) im (F (F (N (N g4)))) E2
lemma rL:X tx jz 6:=a7 (M':=ms) (A':=jz) [(32,33),(14,15),(2,3)] (U (T (N g4))) n8
lemma Hb:X pu J 7:=a7 (M':=oc) (A':=J) cd (U (F (T (N g4)))) v2
lemma rM:X s8 J 9:=c8 (a5 (G (O i5)) (F (F (N (T f9))))) (H Gy (H Hb (H H8 (H G9 (H E5 (H Gv a4)))))) (U (G C9))
lemma rN:X 38168309795 J 7:=a7 (M':=oc) (A':=J) dd (F (F (T (N g4)))) v2
lemma rO:X s7 J 7:=a7 (M':=oc) (A':=J) cj (U (G (N g4))) v2
lemma Hc:X ox J 8:=a7 (M':=nm) (A':=J) bv (U (F (G (N g4)))) H1
lemma Zy:Z lx ky 11 []:=d9 (a5 (O (N i5)) (U (T (T f9)))) (H (c7 (F (F (G (N g4)))) E7) a4) (O (T o5))
lemma Zz:Z lx (B 4061) 11 [lw]:=d9 (a5 (O (N i5)) (U (F (T (T f9))))) (H (b9 4061 (b8 Iy)) a4) (N (T o5))
lemma aA:Z lx la 11 [4032,lw]:=d9 (a5 (O (N i5)) (F (F (T (T f9))))) (H Iz a4) (T (T o5))
lemma aB:Z lx kn 11 [lz,4032,lw]:=d9 (a5 (O (N i5)) (U (G (T f9)))) (H E7 a4) (G (T o5))
lemma aC:Z lx kn 11 [4032,lw]:=e1 lz (U (O (T g4))) aA aB
lemma aD:Z lx kn 11 [lw]:=e1 4032 (U (F (O (T g4)))) Zz aC
lemma aE:Z lx kn 11 []:=e1 lw (F (F (O (T g4)))) Zy aD
lemma aF:Z lx ke 11 [me]:=d9 (a5 (O (N i5)) (U (F (G (T f9))))) (H Je a4) (O (G o5))
lemma aG:Z lx kv 11 [lv,me]:=d9 (a5 (O (N i5)) (F (F (G (T f9))))) (H zN a4) (N (G o5))
lemma aH:Z lx kp 11 [4032,lv,me]:=d9 (a5 (O (N i5)) (U (O (G f9)))) (H Jf a4) (T (G o5))
lemma Qu:Z lx kp 11 [lv,me]:=e1 4032 (U (N (T g4))) aG aH
lemma Qv:Z lx kg 11 [lw,lv,me]:=d9 (a5 (O (N i5)) (U (F (O (G f9))))) (H P5 a4) (G (G o5))
lemma Qw:Z lx lk 11 [ly,lw,lv,me]:=d9 (a5 (O (N i5)) (F (F (O (G f9))))) (H zZ a4) (O (O o6))
lemma Qx:Z lx kx 11 [4032,ly,lw,lv,me]:=d9 (a5 (O (N i5)) (U (N (G f9)))) (H qa a4) (N (O o6))
lemma Qy:Z lx ks 11 [63,4032,ly,lw,lv,me]:=d9 (a5 (O (N i5)) (U (F (N (G f9))))) (H (b9 3583 (b8 H0)) (H (b9 3583 (b8 qP)) (H (b9 3583 (b8 qQ)) (H (b9 3583 (b8 H1)) (H qZ (H rA (H rB (H (b9 3583 (b8 Gx)) a4)))))))) Qa
lemma Qz:Z lx ks 11 [4032,ly,lw,lv,me]:=e1 63 (U (F (N (T g4)))) Qx Qy
lemma Ra:Z lx ks 11 [ly,lw,lv,me]:=e1 4032 (F (F (N (T g4)))) Qw Qz
lemma Rb:Z lx kl 11 [lz,ly,lw,lv,me]:=d9 (a5 (O (N i5)) (F (F (N (G f9))))) (H N8 (H (b9 4031 (b8 Gy)) (H rG (H (b9 4031 (b8 N5)) a4)))) (F (G C9))
lemma Rc:Z lx kq 11 [mb,lz,ly,lw,lv,me]:=d9 (a5 (O (N i5)) (U (T (G f9)))) (H O3 a4) (T (O o6))
lemma Rd:Z lx (B 4078) 11 [oi,mb,lz,ly,lw,lv,me]:=d9 (a5 (O (N i5)) (U (F (T (G f9))))) (H (c7 (U (T (T g4))) Gz) a4) (G (O o6))
lemma Re:Z lx (B 4092) 11 [mj,oi,mb,lz,ly,lw,lv,me]:=d9 (a5 (O (N i5)) (F (F (T (G f9))))) (H (c7 (U (F (T (T g4)))) E2) a4) (O (N o6))
lemma Rf:Z lx jz 11 [4032,mj,oi,mb,lz,ly,lw,lv,me]:=d9 (a5 (O (N i5)) (U (G (G f9)))) (H n7 (H rL (H (b9 4094 (b8 O1)) (H (b9 4094 (b8 H0)) (H (b9 4094 (b8 rM)) (H (b9 4094 (b8 v2)) a4)))))) (O G3)
lemma Rg:Z lx jz 11 [mj,oi,mb,lz,ly,lw,lv,me]:=e1 4032 (F (F (T (T g4)))) Re Rf
lemma Rh:Z lx jz 11 [oi,mb,lz,ly,lw,lv,me]:=e1 mj (U (G (T g4))) Rd Rg
lemma Ri:Z lx ko 11 [63,oi,mb,lz,ly,lw,lv,me]:=d9 (a5 (O (N i5)) (U (F (G (G f9))))) (H Ha a4) (N (N o6))
lemma Rj:Z lx kb 11 [mj,63,oi,mb,lz,ly,lw,lv,me]:=d9 (a5 (O (N i5)) (F (F (G (G f9))))) (H E2 a4) (T (N o6))
lemma Rk:Z lx J 11 [4032,mj,63,oi,mb,lz,ly,lw,lv,me]:=d9 (a5 (O (N i5)) (U (O (O g0)))) (H rN (H N5 (H O1 (H H0 (H v2 (H rO (H Hb (H H1 (H Hc a4))))))))) Qb
lemma Rl:Z lx J 11 [mj,63,oi,mb,lz,ly,lw,lv,me]:=e1 4032 (U (F (G (T g4)))) Rj Rk
lemma Rm:Z lx J 11 [63,oi,mb,lz,ly,lw,lv,me]:=e1 mj (F (F (G (T g4)))) Ri Rl
lemma Rn:Z lx J 11 [oi,mb,lz,ly,lw,lv,me]:=e1 63 (U (O (G g4))) Rh Rm
lemma Ro:Z lx J 11 [mb,lz,ly,lw,lv,me]:=e1 oi (U (F (O (G g4)))) Rc Rn
lemma Rp:Z lx J 11 [lz,ly,lw,lv,me]:=e1 mb (F (F (O (G g4)))) Rb Ro
lemma Rq:Z lx J 11 [ly,lw,lv,me]:=e1 lz (U (N (G g4))) Ra Rp
lemma Rr:Z lx J 11 [lw,lv,me]:=e1 ly (U (F (N (G g4)))) Qv Rq
lemma Rs:Z lx J 11 [lv,me]:=e1 lw (F (F (N (G g4)))) Qu Rr
lemma Rt:Z lx J 11 [me]:=e1 lv (U (T (G g4))) aF Rs
lemma Ru:Z lx J 11 []:=e1 me (U (F (T (G g4)))) aE Rt
lemma q4:X lx J 11:=p9 Ru
lemma rP:X um ke 6:=a7 (M':=mr) (A':=jz) dg (F (F (T (G g4)))) n7
lemma rQ:X wf ke 6:=a7 (M':=mr) (A':=jz) dm (U (G (G g4))) n7
lemma rR:X 738380544 ke 6:=a7 (M':=mr) (A':=jz) cq (U (F (G (G g4)))) n7
lemma rS:X uk kh 9:=c8 (a5 (N (N i5)) (U (F (O (O g0))))) (H (c7 (F (F (G (G g4)))) Jc) (H (c7 (U (O (O f3))) rP) (H (c7 (U (F (O (O f3)))) rQ) (H (c7 (F (F (O (O f3)))) rR) a4)))) (N G3)
lemma rT:X s2 kh 10:=c8 (a5 (T (N i5)) (F (F (O (O g0))))) (H rS a4) (G (N o6))
lemma rU:X sy kh 9:=c8 (a5 (G (N i5)) (U (N (O g0)))) (H Jp a4) (O (T o6))
lemma Hd:X oo kh 7:=a7 (M':=nt) (A':=kf) jw (U (N (O f3))) l5
lemma rV:X sx kh 12:=c8 (a5 (O (T i5)) (U (F (N (O g0))))) (H rT (H rU (H (c7 (U (F (N (O f3)))) Je) (H Hd a4)))) mR
lemma m2:X 64356331579 J 11:=a7 (M':=lx) (A':=J) jf (F (F (N (O f3)))) q4
lemma He:X uo kf 8:=a7 (M':=nr) (A':=kc) bk (U (T (O f3))) E1
lemma rW:X 369190294 kf 8:=a7 (M':=nr) (A':=kc) cg (U (F (T (O f3)))) E1
lemma rX:X nz kp 6:=a7 (M':=mr) (A':=jz) df (F (F (T (O f3)))) n7
lemma rY:X va kp 6:=a7 (M':=mr) (A':=jz) cr (U (G (O f3))) n7
lemma rZ:X tc kf 11:=c8 (a5 (N (T i5)) (F (F (N (O g0))))) (H He (H rW (H l5 (H (c7 (U (F (G (O f3)))) D8) (H (c7 (F (F (G (O f3)))) x6) (H (c7 (U (O (N f3))) rX) (H (c7 (U (F (O (N f3)))) rY) a4))))))) mS
lemma sA:X s3 kk 6:=c8 (a5 (T (T i5)) (U (T (O g0)))) a4 (T G3)
lemma sB:X nh kk 8:=c8 (a5 (O (G l6)) (U (F (T (O g0))))) (H sA (H (b9 3573 (b8 E4)) (H (b9 3573 (b8 G9)) a4))) (G G3)
lemma sC:X 62159588985 kk 8:=a7 (M':=nh) (A':=kk) ie (F (F (O (N f3)))) sB
lemma sD:X pu kk 8:=a7 (M':=ni) (A':=kc) ea (U (N (N f3))) z5
lemma Hf:X og kk 8:=a7 (M':=ni) (A':=kc) cm (U (F (N (N f3)))) z5
lemma sE:X so kk 11:=c8 (a5 (G (T i5)) (F (F (T (O g0))))) (H sC (H sD (H Hf (H I1 a4)))) mT
lemma Hg:X wn km 6:=a7 (M':=ms) (A':=jz) f0 (F (F (N (N f3)))) n8
lemma sF:X vb ko 6:=a7 (M':=ms) (A':=jz) fw (U (T (N f3))) n8
lemma Hh:X um J 5:=a7 (M':=oa) (A':=J) et (U (F (T (N f3)))) o9
lemma Hi:X wr J 5:=a7 (M':=oa) (A':=J) ec (F (F (T (N f3)))) o9
lemma sG:X uh kz 9:=c8 (a5 (O (G i5)) (U (G (O g0)))) (H (c7 (U (G (N f3))) Hg) (H (c7 (U (F (G (N f3)))) sF) (H (b9 3823 (b8 Hh)) (H (b9 3823 (b8 Hi)) a4)))) (U W0)
lemma sH:X 13844532 km 6:=a7 (M':=ms) (A':=jz) f4 (F (F (G (N f3)))) n8
lemma sI:X 11714604 J 5:=a7 (M':=oa) (A':=J) ii (U (O (T f3))) o9
lemma sJ:X 7454748 ln 5:=a7 (M':=nq) (A':=jz) ey (U (F (O (T f3)))) z3
lemma H2:X rj ku 8:=c8 (a5 (N (G i5)) (U (F (G (O g0))))) (H (c7 (F (F (O (T f3)))) sH) (H (b9 3831 (b8 sI)) (H (c7 (U (N (T f3))) sJ) a4))) mU
lemma sK:X wz lg 8:=a7 (M':=rj) (A':=ku) eb (U (F (N (T f3)))) H2
lemma sL:X sd (B 4047) 7:=c8 (a5 (T (G i5)) (F (F (G (O g0))))) a4 (N (T o6))
lemma sM:X 738200364 (B 3327) 7:=a7 (M':=sd) (A':=(B 4047)) db (F (F (N (T f3)))) sL
lemma sN:X pe kl 6:=c8 (a5 (T (O i9)) (U (O (N g0)))) (H (b9 4031 (b8 G8)) a4) (F W0)
lemma Hj:X wu km 6:=a7 (M':=pe) (A':=kl) [(24,26),(6,8),(0,2)] (U (T (T f3))) sN
lemma sO:X 469878556 J 6:=a7 (M':=pf) (A':=J) br (U (F (T (T f3)))) N6
lemma sP:X vb J 5:=a7 (M':=ng) (A':=J) dp (F (F (T (T f3)))) l4
lemma sQ:X va J 5:=a7 (M':=oa) (A':=J) co (U (G (T f3))) o9
lemma Hk:X wx J 4:=a7 (M':=pj) (A':=J) ds (U (F (G (T f3)))) z6
lemma sR:X un km 8:=c8 (a5 (G (G i5)) (U (F (O (N g0))))) (H Hj (H (b9 3839 (b8 sO)) (H (b9 3839 (b8 sP)) (H (b9 3839 (b8 sQ)) (H (b9 3839 (b8 Hk)) a4))))) (O A5)
lemma aI:Z nd kz 10 []:=d9 (a5 (O (O k9)) (F (F (O (N g0))))) (H sG a4) (T (T o6))
lemma aJ:Z nd lg 10 [mj]:=d9 (a5 (O (O k9)) (U (N (N g0)))) (H sK a4) (G (T o6))
lemma aK:Z nd (B 3327) 10 [4032,mj]:=d9 (a5 (O (O k9)) (U (F (N (N g0))))) (H sM a4) (O (G o6))
lemma aL:Z nd km 10 [lz,4032,mj]:=d9 (a5 (O (O k9)) (F (F (N (N g0))))) (H Hg (H sR (H (b9 3839 (b8 Hi)) (H N9 (H (b9 3839 (b8 Gp)) (H (b9 3839 (b8 Hh)) (H Hj a4))))))) Wv
lemma aM:Z nd km 10 [4032,mj]:=e1 lz (F (F (G (T f3)))) aK aL
lemma aN:Z nd km 10 [mj]:=e1 4032 (U (O (G f3))) aJ aM
lemma aO:Z nd km 10 []:=e1 mj (U (F (O (G f3)))) aI aN
lemma B4:X nd km 10:=p9 aO
lemma sS:X 48330362925 J 8:=a7 (M':=om) (A':=J) jq (F (F (O (G f3)))) E0
lemma sT:X 25088061440 J 8:=a7 (M':=om) (A':=J) bq (U (N (G f3))) E0
lemma sU:X 49073544000 J 8:=a7 (M':=om) (A':=J) js (U (F (N (G f3)))) E0
lemma sV:X 224694 J 6:=a7 (M':=oz) (A':=J) bx (F (F (N (G f3)))) B5
lemma sW:X nq J 4:=a7 (M':=pj) (A':=J) cp (U (T (G f3))) z6
lemma sX:X pn J 5:=c8 (a5 (N (O k9)) (U (T (N g0)))) (H G9 a4) (N (G o6))
lemma sY:X oe J 5:=a7 (M':=pn) (A':=J) ci (U (F (T (G f3)))) sX
lemma sZ:X r4 J 4:=a7 (M':=pj) (A':=J) eu (F (F (T (G f3)))) z6
lemma tA:X sq J 7:=c8 (a5 (T (O k9)) (U (F (T (N g0))))) (H sV (H sW (H sY (H sZ a4)))) (U (N A5))
lemma tB:X rz J 9:=c8 (a5 (G (O k9)) (F (F (T (N g0))))) (H Hc (H tA (H D9 (H Gu (H Go (H N7 a4)))))) mV
lemma tC:X 59070443575 J 9:=a7 (M':=rz) (A':=J) jg (U (G (G f3))) tB
lemma y8:X nt kb 6:=a7 (M':=ms) (A':=jz) jj (U (F (G (G f3)))) n8
lemma E3:X oo kb 6:=a7 (M':=ms) (A':=jz) ij (F (F (G (G f3)))) n8
lemma tD:X tv kl 6:=a7 (M':=ms) (A':=jz) eg (U (O (O e6))) n8
lemma tE:X sw kd 5:=c8 (a5 (O (N k9)) (U (G (N g0)))) (H (b9 4021 (b8 H7)) a4) (F (N A5))
lemma Hl:X vt kb 6:=a7 (M':=oh) (A':=jz) ff (U (F (O (O e6)))) B6
lemma tF:X 13844480 J 3:=a7 (M':=nx) (A':=J) ir (F (F (O (O e6)))) s0
lemma Hm:X ps ku 5:=c8 (a5 (N (N k9)) (U (F (G (N g0))))) (H (b9 3831 (b8 tF)) a4) (T A5)
lemma tG:X 55834791168 kr 5:=a7 (M':=ps) (A':=ku) [(11,23),(10,22),(8,20)] (U (N (O e6))) Hm
lemma aP:Z mn kh 9 []:=d9 (a5 (O (G i9)) (F (F (G (N g0))))) (H Hd a4) (T (G o6))
lemma aQ:Z mn kf 9 [lv]:=d9 (a5 (O (G i9)) (U (O (T g0)))) (H l5 a4) (G (G o6))
lemma aR:Z mn kd 9 [lw,lv]:=d9 (a5 (O (G i9)) (U (F (O (T g0))))) (H (c7 (U (F (N (O e6)))) y8) (H (c7 (F (F (N (O e6)))) E3) (H (c7 (U (T (O e6))) N8) (H (c7 (U (F (T (O e6)))) tD) (H tE a4))))) (U (G A5))
lemma aS:Z mn kr 9 [mb,lw,lv]:=d9 (a5 (O (G i9)) (F (F (O (T g0))))) (H (c7 (F (F (T (O e6)))) E3) (H (c7 (U (G (O e6))) N9) (H (c7 (U (F (G (O e6)))) Hl) (H (c7 (F (F (G (O e6)))) y8) (H tG a4))))) (F (G A5))
lemma aT:Z mn ka 9 [ve,mb,lw,lv]:=d9 (a5 (O (G i9)) (U (N (T g0)))) (H (c7 (U (O (N e6))) E3) (H (b9 4085 (b8 D9)) (H (c7 (U (F (O (N e6)))) y8) (H (b9 4085 (b8 l4)) (H (c7 (F (F (O (N e6)))) Hl) a4))))) Ww
lemma aU:Z mn ka 9 [mb,lw,lv]:=e1 ve (U (N (N e6))) aS aT
lemma aV:Z mn ka 9 [lw,lv]:=e1 mb (U (F (N (N e6)))) aR aU
lemma aW:Z mn ka 9 [lv]:=e1 lw (F (F (N (N e6)))) aQ aV
lemma aX:Z mn ka 9 []:=e1 lv (U (T (N e6))) aP aW
lemma Hn:X mn ka 9:=p9 aX
lemma tH:X wz kr 8:=a7 (M':=rj) (A':=ku) eb (U (F (T (N e6)))) H2
lemma tI:X ov kr 11:=c8 (a5 (T (N k9)) (U (F (N (T g0))))) (H (c7 (F (F (T (N e6)))) Hn) (H tH (H (c7 (F (F (T (O e6)))) E3) (H (c7 (F (F (G (O e6)))) y8) a4)))) mW
lemma tJ:X ru kr 12:=c8 (a5 (G (N k9)) (F (F (N (T g0))))) (H tI a4) (O (O o7))
lemma tK:X 66537902141 kr 12:=a7 (M':=ru) (A':=kr) je (U (G (N e6))) tJ
lemma H3:X ty kb 6:=a7 (M':=mr) (A':=jz) [(5,11),(1,7),(0,6)] (U (F (G (N e6)))) n7
lemma O4:X ox kc 9:=c8 (a5 (O (T k9)) (U (T (T g0)))) (H Jh (H (c7 (F (F (G (N e6)))) H3) (H (b9 3957 (b8 E5)) (H (c7 (F (F (N (N f1)))) x6) a4)))) (U M3)
lemma Ho:X s7 kc 8:=a7 (M':=ni) (A':=kc) jn (U (O (T e6))) z5
lemma tL:X su kc 11:=c8 (a5 (N (T k9)) (U (F (T (T g0))))) (H O4 (H (c7 (U (F (O (T e6)))) P5) (H Ho (H z5 (H (c7 (F (F (O (T e6)))) D8) (H (c7 (U (N (T e6))) Jg) a4)))))) mX
lemma tM:X lx kc 12:=c8 (a5 (O (N i5)) (F (F (T (T g0))))) (H tL a4) (N (O o7))
lemma tN:X sl kc 12:=c8 (a5 (T (T k9)) (U (G (T g0)))) (H tM a4) (T (O o7))
lemma tO:X 18258068544 J 3:=a7 (M':=nx) (A':=J) gj (U (F (N (T e6)))) s0
lemma tP:X 4527168 J 3:=a7 (M':=nx) (A':=J) gp (F (F (N (T e6)))) s0
lemma tQ:X 3222012096 J 3:=a7 (M':=nx) (A':=J) gl (U (T (T e6))) s0
lemma tR:X r6 kd 7:=c8 (a5 (G (T k9)) (U (F (G (T g0))))) (H (b9 4021 (b8 tO)) (H (b9 4021 (b8 tP)) (H (b9 4021 (b8 tQ)) a4))) (U (F M3))
lemma tS:X 44034333248 kd 7:=a7 (M':=r6) (A':=kd) gn (U (F (T (T e6)))) tR
lemma tT:X tf kl 6:=a7 (M':=ms) (A':=jz) da (F (F (T (T e6)))) n8
lemma tU:X px kl 6:=a7 (M':=ms) (A':=jz) dt (U (G (T e6))) n8
lemma tV:X ob kd 8:=c8 (a5 (T (G l6)) (F (F (G (T g0))))) (H (c7 (U (F (G (T e6)))) tT) (H (c7 (F (F (G (T e6)))) tU) a4)) (F (F M3))
lemma tW:X 20724842515 kd 8:=a7 (M':=ob) (A':=kd) [(10,22),(7,19),(6,18)] (U (O (G e6))) tV
lemma Hp:X 237177 kd 8:=a7 (M':=rj) (A':=ku) fk (U (F (O (G e6)))) H2
lemma tX:X nm kh 9:=a7 (M':=ox) (A':=kc) bt (F (F (O (G e6)))) O4
lemma tY:X pl (B 4069) 7:=c8 (a5 (O (G k9)) (U (O (G g0)))) (H (b9 4069 (b8 Jj)) a4) (G (O o7))
lemma tZ:X rg (B 4081) 7:=c8 (a5 (G (G l9)) (U (F (O (G g0))))) (H (b9 4081 (b8 P2)) a4) (O (N o7))
lemma uA:X rx (B 2559) 7:=c8 (a5 (N (G k9)) (F (F (O (G g0))))) a4 (N (N o7))
lemma uB:X 822086769 lh 7:=a7 (M':=rx) (A':=(B 2559)) gb (U (N (G e6))) uA
lemma O5:X pj kb 5:=a7 (M':=nq) (A':=jz) ck (U (F (N (G e6)))) z3
lemma uC:X pp ka 8:=c8 (a5 (T (G i9)) (U (N (G g0)))) (H (b9 4085 (b8 O0)) (H (b9 4085 (b8 N2)) (H (b9 4085 (b8 P4)) (H (b9 4085 (b8 z4)) (H (c7 (F (F (N (G e6)))) O5) (H (c7 (U (T (G e6))) v3) (H (b9 4085 (b8 G8)) (H (b9 4085 (b8 I3)) a4)))))))) mY
lemma uD:X ot kg 8:=c8 (a5 (T (G l9)) (U (F (N (G g0))))) (H (b9 3967 (b8 Gw)) (H Jm (H (b9 3967 (b8 N4)) (H (b9 3967 (b8 N3)) (H (b9 3967 (b8 P1)) (H (b9 3967 (b8 x5)) a4)))))) mZ
lemma Hq:X ot ka 8:=a7 (M':=ot) (A':=kg) ja (U (F (T (G e6)))) uD
lemma aY:Z mh kf 10 []:=d9 (a5 (T (G k9)) (F (F (N (G g0))))) (H He a4) (T (N o7))
lemma aZ:Z mh kk 10 [lw]:=d9 (a5 (T (G k9)) (U (T (G g0)))) (H I1 a4) (G (N o7))
lemma bA:Z mh kc 10 [lz,lw]:=d9 (a5 (T (G k9)) (U (F (T (G g0))))) (H (c7 (U (F (O (T e6)))) P5) a4) (O (T o7))
lemma bB:Z mh kd 10 [ly,lz,lw]:=d9 (a5 (T (G k9)) (F (F (T (G g0))))) (H Hp a4) (N (T o7))
lemma bC:Z mh kh 10 [mb,ly,lz,lw]:=d9 (a5 (T (G k9)) (U (G (G g0)))) (H tX a4) (T (T o7))
lemma bD:Z mh (B 4069) 10 [lv,mb,ly,lz,lw]:=d9 (a5 (T (G k9)) (U (F (G (G g0))))) (H tY a4) (G (T o7))
lemma bE:Z mh (B 4081) 10 [mj,lv,mb,ly,lz,lw]:=d9 (a5 (T (G k9)) (F (F (G (G g0))))) (H tZ a4) (O (G o7))
lemma bF:Z mh lh 10 [oi,mj,lv,mb,ly,lz,lw]:=d9 (a5 (T (G k9)) (U (O (O g1)))) (H uB a4) (N (G o7))
lemma bG:Z mh ka 10 [63,oi,mj,lv,mb,ly,lz,lw]:=d9 (a5 (T (G k9)) (U (F (O (O g1))))) (H (b9 4085 (b8 Gn)) (H uC (H (b9 4085 (b8 H1)) (H (b9 4085 (b8 Gx)) (H Hq (H (b9 4085 (b8 Gs)) (H (b9 4085 (b8 o9)) (H (b9 4085 (b8 Gj)) (H (b9 4085 (b8 z4)) (H (c7 (U (T (G e6))) v3) a4)))))))))) Wx
lemma bH:Z mh ka 10 [oi,mj,lv,mb,ly,lz,lw]:=e1 63 (F (F (T (G e6)))) bF bG
lemma Rv:Z mh ka 10 [mj,lv,mb,ly,lz,lw]:=e1 oi (U (G (G e6))) bE bH
lemma Rw:Z mh ka 10 [lv,mb,ly,lz,lw]:=e1 mj (U (F (G (G e6)))) bD Rv
lemma Rx:Z mh ka 10 [mb,ly,lz,lw]:=e1 lv (F (F (G (G e6)))) bC Rw
lemma Ry:Z mh ka 10 [ly,lz,lw]:=e1 mb (U (O (O e9))) bB Rx
lemma Rz:Z mh ka 10 [lz,lw]:=e1 ly (U (F (O (O e9)))) bA Ry
lemma Sa:Z mh ka 10 [lw]:=e1 lz (F (F (O (O e9)))) aZ Rz
lemma Sb:Z mh ka 10 []:=e1 lw (U (N (O e9))) aY Sa
lemma Hr:X mh ka 10:=p9 Sb
lemma uE:X nd ka 10:=a7 (M':=mh) (A':=ka) jt (U (F (N (O e9)))) Hr
lemma uF:X s4 kk 8:=a7 (M':=ni) (A':=kc) gm (F (F (N (O e9)))) z5
lemma Hs:X s6 kb 6:=a7 (M':=mr) (A':=jz) jl (U (T (O e9))) n7
lemma uG:X re ke 5:=a7 (M':=re) (A':=jz) [(9,13),(3,17),(1,11)] (U (F (T (O e9)))) H9
lemma Ht:X pm kh 9:=c8 (a5 (G (G k9)) (F (F (O (O g1))))) (H (c7 (F (F (T (O e9)))) H3) (H (b9 2037 (b8 I7)) (H (c7 (U (G (O e9))) Hs) (H (c7 (U (F (G (O e9)))) Jd) (H (c7 (F (F (G (O e9)))) uG) a4))))) (U L8)
lemma uH:X oe kb 6:=c8 (a5 (G (T i9)) (U (N (O g1)))) (H (b9 4093 (b8 D9)) a4) (T (G o7))
lemma uI:X 11995710155 kb 6:=a7 (M':=oe) (A':=kb) cc (U (O (N e9))) uH
lemma uJ:X 11811205835 J 6:=a7 (M':=oz) (A':=J) dw (U (F (O (N e9)))) B5
lemma bI:Z mv kc 10 []:=d9 (a5 (U (O d8)) (U (F (N (O g1))))) (H Ho a4) (G (G o7))
lemma bJ:Z mv lh 10 [ly]:=d9 (a5 (U (O d8)) (F (F (N (O g1))))) (H (b9 4084 (b8 Gh)) a4) (O (O o8))
lemma bK:Z mv kk 10 [63,ly]:=d9 (a5 (U (O d8)) (U (T (O g1)))) (H uF a4) (N (O o8))
lemma bL:Z mv kh 10 [lz,63,ly]:=d9 (a5 (U (O d8)) (U (F (T (O g1))))) (H Ht a4) (T (O o8))
lemma bM:Z mv ka 10 [lv,lz,63,ly]:=d9 (a5 (U (O d8)) (F (F (T (O g1))))) (H (c7 (F (F (O (N e9)))) H3) (H Hq (H (b9 4085 (b8 P7)) (H (c7 (U (N (N e9))) Hs) (H (b9 4085 (b8 E4)) (H (c7 (U (F (N (N e9)))) uI) (H (b9 4085 (b8 uJ)) (H (b9 4085 (b8 I7)) a4)))))))) Wy
lemma bN:Z mv ka 10 [lz,63,ly]:=e1 lv (F (F (N (N e9)))) bL bM
lemma bO:Z mv ka 10 [63,ly]:=e1 lz (U (T (N e9))) bK bN
lemma bP:Z mv ka 10 [ly]:=e1 63 (U (F (T (N e9)))) bJ bO
lemma bQ:Z mv ka 10 []:=e1 ly (F (F (T (N e9)))) bI bP
lemma uK:X mv ka 10:=p9 bQ
lemma H4:X uc kb 6:=a7 (M':=mr) (A':=jz) iq (U (G (N e9))) n7
lemma uL:X 11811205824 J 4:=a7 (M':=oq) (A':=J) fd (U (F (G (N e9)))) x5
lemma uM:X 26843547200 J 3:=a7 (M':=nx) (A':=J) fp (F (F (G (N e9)))) s0
lemma uN:X s9 ka 8:=c8 (a5 (U (F (O d8))) (U (G (O g1)))) (H (c7 (U (O (T e9))) H4) (H (c7 (U (F (O (T e9)))) Jl) (H (b9 4085 (b8 Gi)) (H (b9 4085 (b8 I3)) (H (b9 4085 (b8 uL)) (H (c7 (F (F (O (T e9)))) x6) (H (b9 4085 (b8 uM)) a4))))))) (U (F L8))
lemma uO:X 52613352512 J 3:=a7 (M':=nx) (A':=J) fj (U (N (T e9))) s0
lemma uQ:X 216320 J 3:=a7 (M':=nx) (A':=J) ik (U (F (N (T e9)))) s0
lemma uR:X sr kb 7:=c8 (a5 (F (F (O d8))) (U (F (G (O g1))))) (H E3 (H y8 (H (b9 4093 (b8 uO)) (H (b9 4093 (b8 uQ)) (H (b9 4093 (b8 H7)) a4))))) (F (F L8))
lemma uS:X rs ka 10:=c8 (a5 (U (N d8)) (F (F (G (O g1))))) (H uN (H (c7 (F (F (N (T e9)))) uR) a4)) (G (O o8))
lemma uT:X 68719472640 ka 10:=a7 (M':=rs) (A':=ka) bz (U (T (T e9))) uS
lemma uU:X 25081939392 kb 6:=a7 (M':=oh) (A':=jz) jb (U (F (T (T e9)))) B6
lemma Hu:X vw kb 6:=a7 (M':=oh) (A':=jz) fe (F (F (T (T e9)))) B6
lemma uV:X td ka 8:=c8 (a5 (U (F (N d8))) (U (O (N g1)))) (H (c7 (U (G (T e9))) D8) (H (c7 (U (F (G (T e9)))) uU) (H (c7 (F (F (G (T e9)))) Hu) (H (b9 4085 (b8 Hk)) a4)))) (U T9)
lemma uW:X rt ka 10:=c8 (a5 (F (F (N d8))) (U (F (O (N g1))))) (H (b9 4085 (b8 H0)) (H uV a4)) (O (N o8))
lemma uX:X 68719214655 ka 10:=a7 (M':=rt) (A':=ka) bz (U (O (G e9))) uW
lemma uY:X tg kf 8:=c8 (a5 (U (T d8)) (F (F (O (N g1))))) (H (c7 (F (F (G (O f3)))) x6) (H (c7 (U (F (O (G e9)))) v3) (H (b9 3061 (b8 E5)) a4))) nA
lemma uZ:X ta kf 9:=c8 (a5 (U (F (T d8))) (U (N (N g1)))) (H uY a4) (N (N o8))
lemma vA:X tv J 5:=a7 (M':=ng) (A':=J) jy (F (F (O (G e9)))) l4
lemma bR:Z mo kh 10 []:=d9 (a5 (N (T i9)) (U (F (N (N g1))))) (H Ht a4) (T (N o8))
lemma bS:Z mo kk 10 [lv]:=d9 (a5 (N (T i9)) (F (F (N (N g1))))) (H Hf a4) (G (N o8))
lemma bT:Z mo kc 10 [lz,lv]:=d9 (a5 (N (T i9)) (U (T (N g1)))) (H O4 a4) (O (T o8))
lemma bU:Z mo kf 10 [ly,lz,lv]:=d9 (a5 (N (T i9)) (U (F (T (N g1))))) (H uZ a4) (N (T o8))
lemma bV:Z mo ka 10 [lw,ly,lz,lv]:=d9 (a5 (N (T i9)) (F (F (T (N g1))))) (H (c7 (F (F (N (G e6)))) O5) (H (b9 4085 (b8 vA)) (H (c7 (U (O (T e9))) H4) (H (c7 (F (F (O (N e9)))) H3) a4)))) Wz
lemma bW:Z mo ka 10 [ly,lz,lv]:=e1 lw (U (N (G e9))) bU bV
lemma bX:Z mo ka 10 [lz,lv]:=e1 ly (U (F (N (G e9)))) bT bW
lemma bY:Z mo ka 10 [lv]:=e1 lz (F (F (N (G e9)))) bS bX
lemma bZ:Z mo ka 10 []:=e1 lv (U (T (G e9))) bR bY
lemma vB:X mo ka 10:=p9 bZ
lemma vC:X ua kk 8:=a7 (M':=nr) (A':=kc) gf (U (F (T (G e9)))) E1
lemma vD:X te kc 9:=c8 (a5 (F (F (T d8))) (U (G (N g1)))) (H E1 a4) (T (T o8))
lemma vE:X nr kf 8:=c8 (a5 (N (O i5)) (U (F (G (N g1))))) (H (c7 (F (F (T (G e9)))) y8) (H (c7 (F (F (G (O f3)))) x6) (H (c7 (U (G (G e9))) O2) a4))) (F T9)
lemma vF:X ua kf 8:=a7 (M':=nr) (A':=kf) gf (U (F (G (G e9)))) vE
lemma vG:X pb kf 9:=c8 (a5 (O (G d8)) (F (F (G (N g1))))) (H vF a4) (G (T o8))
lemma vH:X 26843547225 kd 5:=a7 (M':=ps) (A':=ku) dz (F (F (G (G e9)))) Hm
lemma vI:X tb kd 8:=c8 (a5 (N (G d8)) (U (O (T g1)))) (H (c7 (O (O l3)) H4) (H vH (H (c7 (U (N (O l3))) O5) a4))) Oa
lemma vJ:X pb kd 9:=c8 (a5 (O (G d8)) (U (F (O (T g1))))) (H vI a4) (O (G o8))
lemma vK:X 116508 kb 5:=a7 (M':=nq) (A':=jz) du (F (N (O l3))) z3
lemma vL:X 91542 kb 5:=a7 (M':=rg) (A':=kb) bx (T (O l3)) v3
lemma vM:X pn kb 6:=a7 (M':=oh) (A':=jz) fh (U (G (O l3))) B6
lemma cA:Z mu kk 10 []:=d9 (a5 (T (G d8)) (F (F (O (T g1))))) (H vC a4) (N (G o8))
lemma cB:Z mu kc 10 [lz]:=d9 (a5 (T (G d8)) (U (N (T g1)))) (H vD a4) (T (G o8))
lemma cC:Z mu kf 10 [ly,lz]:=d9 (a5 (T (G d8)) (U (F (N (T g1))))) (H vG a4) (G (G o8))
lemma cD:Z mu kd 10 [lw,ly,lz]:=d9 (a5 (T (G d8)) (F (F (N (T g1))))) (H vJ a4) Qd
lemma cE:Z mu ka 10 [mb,lw,ly,lz]:=d9 (a5 (T (G d8)) (U (T (T g1)))) (H (c7 (U (F (O (N e6)))) y8) (H (c7 (F (G (O l3))) vK) (H (c7 (F (F (G (T e9)))) Hu) (H (c7 (U (O (T e9))) H4) (H (c7 (O (N l3)) O2) (H (c7 (U (N (N l3))) vL) (H (c7 (F (N (N l3))) vM) (H (c7 (U (T (G e6))) v3) a4)))))))) Xa
lemma cF:Z mu ka 10 [lw,ly,lz]:=e1 mb (U (T (N l3))) cD cE
lemma cG:Z mu ka 10 [ly,lz]:=e1 lw (F (T (N l3))) cC cF
lemma cH:Z mu ka 10 [lz]:=e1 ly (U (G (N l3))) cB cG
lemma cI:Z mu ka 10 []:=e1 lz (F (G (N l3))) cA cH
lemma vN:X mu ka 10:=p9 cI
lemma vO:X 33294250015 ka 10:=a7 (M':=mu) (A':=ka) jh (O (T l3)) vN
lemma dH:Z lq (B 2015) 13 (B 2015):=e7 (a5 (G (G d8)) (U (F (T (T g1))))) (H (c7 (U (N (T l3))) E7) a4) (U (O (O j7)))
lemma dI:Z lq (B 2031) 13 (B 2031):=e7 (a5 (G (G d8)) (F (F (T (T g1))))) (H (b9 2031 (b8 q4)) a4) (F (O (O j7)))
lemma dJ:Z lq kh 13 kh:=e7 (a5 (G (G d8)) (U (G (T g1)))) (H rV a4) (U (N (O j7)))
lemma dK:Z lq (B 2039) 13 (B 2039):=e7 (a5 (G (G d8)) (U (F (G (T g1))))) (H (b9 2039 (b8 m2)) a4) (F (N (O j7)))
lemma dL:Z lq (B 2043) 13 (B 2043):=e7 (a5 (G (G d8)) (F (F (G (T g1))))) (H (b9 2043 (b8 m2)) a4) (U (T (O j7)))
lemma dM:Z lq ll 13 ll:=e7 (a5 (G (G d8)) (U (O (G g1)))) (H (b9 2045 (b8 q4)) a4) (F (T (O j7)))
lemma dN:Z lq (B 2046) 13 (B 2046):=e7 (a5 (G (G d8)) (U (F (O (G g1))))) (H (b9 2046 (b8 q4)) a4) (U (G (O j7)))
lemma dO:Z lq ke 13 ke:=e7 (a5 (G (G d8)) (F (F (O (G g1))))) (H (b9 2047 (b8 m2)) a4) (F (G (O j7)))
lemma dP:Z lq ky 13 ky:=e7 (a5 (G (G d8)) (U (N (G g1)))) (H (b9 3039 (b8 m2)) a4) (U (O (N j7)))
lemma dQ:Z lq (B 3055) 13 (B 3055):=e7 (a5 (G (G d8)) (U (F (N (G g1))))) (H (b9 3055 (b8 m2)) a4) (F (O (N j7)))
lemma dR:Z lq kf 13 kf:=e7 (a5 (G (G d8)) (F (F (N (G g1))))) (H rZ a4) (U (N (N j7)))
lemma dS:Z lq (B 3063) 13 (B 3063):=e7 (a5 (G (G d8)) (U (T (G g1)))) (H (b9 3063 (b8 m2)) a4) (F (N (N j7)))
lemma dT:Z lq (B 3067) 13 (B 3067):=e7 (a5 (G (G d8)) (U (F (T (G g1))))) (H (c7 (F (N (T l3))) Jf) a4) (U (T (N j7)))
lemma dU:Z lq kv 13 kv:=e7 (a5 (G (G d8)) (F (F (T (G g1))))) (H (c7 (U (T (T l3))) E2) a4) (F (T (N j7)))
lemma dV:Z lq (B 3070) 13 (B 3070):=e7 (a5 (G (G d8)) (U (G (G g1)))) (H (b9 3070 (b8 m2)) a4) (U (G (N j7)))
lemma dW:Z lq kp 13 kp:=e7 (a5 (G (G d8)) (U (F (G (G g1))))) (H (b9 3071 (b8 m2)) a4) (F (G (N j7)))
lemma dX:Z lq la 13 la:=e7 (a5 (G (G d8)) (F (F (G (G g1))))) (H (b9 3551 (b8 q4)) a4) (U (O (T j7)))
lemma dY:Z lq ld 13 ld:=e7 (a5 (G (G d8)) (U (O (O i6)))) (H (b9 3567 (b8 q4)) a4) (F (O (T j7)))
lemma dZ:Z lq kk 13 kk:=e7 (a5 (G (G d8)) (F (O (O i6)))) (H sE a4) (U (N (T j7)))
lemma eA:Z lq (B 3575) 13 (B 3575):=e7 (a5 (G (G d8)) (U (N (O i6)))) (H (b9 3575 (b8 m2)) a4) (F (N (T j7)))
lemma eB:Z lq (B 3579) 13 (B 3579):=e7 (a5 (G (G d8)) (F (N (O i6)))) (H (b9 3579 (b8 q4)) a4) (U (T (T j7)))
lemma eC:Z lq lk 13 lk:=e7 (a5 (G (G d8)) (U (T (O i6)))) (H (b9 3581 (b8 q4)) a4) (F (T (T j7)))
lemma eD:Z lq kx 13 kx:=e7 (a5 (G (G d8)) (F (T (O i6)))) (H (b9 3582 (b8 q4)) a4) (U (G (T j7)))
lemma eE:Z lq ks 13 ks:=e7 (a5 (G (G d8)) (U (G (O i6)))) (H (b9 3583 (b8 q4)) a4) (F (G (T j7)))
lemma eF:Z lq (B 3807) 13 (B 3807):=E9 (a5 (G (G d8)) (U (F (G (O i6))))) (H (c7 (F (T (T l3))) B4) (H (b9 3807 (b8 sS)) (H (b9 3807 (b8 sT)) (H (b9 3807 (b8 sU)) (H (c7 (U (G (T l3))) E7) (H (b9 3807 (b8 tC)) a4)))))) cX
lemma eG:Z lq kz 13 kz:=e7 (a5 (G (G d8)) (F (F (G (O i6))))) (H (c7 (F (G (T l3))) B4) a4) (U (O (G j7)))
lemma eH:Z lq kr 13 kr:=e7 (a5 (G (G d8)) (U (O (N i6)))) (H tK a4) (F (O (G j7)))
lemma eI:Z lq ku 13 ku:=e7 (a5 (G (G d8)) (F (O (N i6)))) (H H2 a4) (U (N (G j7)))
lemma eJ:Z lq (B 3835) 13 (B 3835):=e7 (a5 (G (G d8)) (U (N (N i6)))) (H (c7 (O (G l3)) B4) a4) (F (N (G j7)))
lemma eK:Z lq lg 13 lg:=e7 (a5 (G (G d8)) (U (F (N (N i6))))) (H (c7 (U (N (G l3))) B4) a4) (U (T (G j7)))
lemma eL:Z lq (B 3838) 13 (B 3838):=e7 (a5 (G (G d8)) (F (F (N (N i6))))) (H (c7 (F (N (G l3))) B4) a4) (F (T (G j7)))
lemma eM:Z lq km 13 km:=e7 (a5 (G (G d8)) (U (T (N i6)))) (H B4 a4) (U (G (G j7)))
lemma eN:Z lq lj 13 lj:=e7 (a5 (G (G d8)) (F (T (N i6)))) (H (b9 3935 (b8 m2)) a4) (F (G (G j7)))
lemma eO:Z lq lc 13 lc:=e7 (a5 (G (G d8)) (U (G (N i6)))) (H (b9 3951 (b8 m2)) a4) (O (O m5))
lemma eP:Z lq kc 13 kc:=e7 (a5 (G (G d8)) (U (F (G (N i6))))) (H tN a4) (N (O m5))
lemma eQ:Z lq (B 3959) 13 (B 3959):=e7 (a5 (G (G d8)) (F (F (G (N i6))))) (H (b9 3959 (b8 m2)) a4) (T (O m5))
lemma eR:Z lq lf 13 lf:=e7 (a5 (G (G d8)) (U (O (T i6)))) (H (c7 (U (T (G l3))) O3) a4) (U (G (O m5)))
lemma eS:Z lq kt 13 kt:=e7 (a5 (G (G d8)) (F (O (T i6)))) (H (c7 (F (T (G l3))) E2) a4) (F (G (O m5)))
lemma eT:Z lq (B 3966) 13 (B 3966):=e7 (a5 (G (G d8)) (U (N (T i6)))) (H (b9 3966 (b8 m2)) a4) (O (N m5))
lemma eU:Z lq kg 13 kg:=e7 (a5 (G (G d8)) (U (F (N (T i6))))) (H (b9 3967 (b8 m2)) a4) (N (N m5))
lemma eV:Z lq lm 13 lm:=e7 (a5 (G (G d8)) (F (F (N (T i6))))) (H (b9 3999 (b8 m2)) a4) (T (N m5))
lemma eW:Z lq (B 4015) 13 (B 4015):=e7 (a5 (G (G d8)) (U (T (T i6)))) (H (b9 4015 (b8 m2)) a4) (U (G (N m5)))
lemma eX:Z lq kd 13 kd:=E9 (a5 (G (G d8)) (F (T (T i6)))) (H tS (H tW (H Hp a4))) cY
lemma eY:Z lq (B 4023) 13 (B 4023):=e7 (a5 (G (G d8)) (U (G (T i6)))) (H (b9 4023 (b8 m2)) a4) (F (G (N m5)))
lemma eZ:Z lq (B 4027) 13 (B 4027):=e7 (a5 (G (G d8)) (U (F (G (T i6))))) (H (c7 (U (G (G l3))) O3) a4) (O (T m5))
lemma fA:Z lq li 13 li:=e7 (a5 (G (G d8)) (F (F (G (T i6))))) (H (b9 4029 (b8 q4)) a4) (N (T m5))
lemma fB:Z lq (B 4030) 13 (B 4030):=e7 (a5 (G (G d8)) (U (O (G i6)))) (H (b9 4030 (b8 q4)) a4) (T (T m5))
lemma fC:Z lq kl 13 kl:=e7 (a5 (G (G d8)) (F (O (G i6)))) (H (b9 4031 (b8 m2)) a4) (U (G (T m5)))
lemma fD:Z lq kn 13 kn:=e7 (a5 (G (G d8)) (U (N (G i6)))) (H (b9 4063 (b8 m2)) a4) (F (G (T m5)))
lemma fE:Z lq ko 13 ko:=e7 (a5 (G (G d8)) (U (F (N (G i6))))) (H (b9 4079 (b8 m2)) a4) (O (G m5))
lemma fF:Z lq ka 13 ka:=Jv (k:=10) Wi (a5 (G (G d8)) (F (F (N (G i6))))) (H Hn (H Hr (H uE (H uK (H uT (H uX (H vB (H vO a4)))))))) (F (G (G l3))) cZ
lemma fG:Z lq ln 13 ln:=e7 (a5 (G (G d8)) (U (T (G i6)))) (H (b9 4087 (b8 m2)) a4) (U (N (G m5)))
lemma fH:Z lq kq 13 kq:=e7 (a5 (G (G d8)) (F (T (G i6)))) (H (b9 4091 (b8 m2)) a4) (F (N (G m5)))
lemma fI:Z lq kb 13 kb:=e7 (a5 (G (G d8)) (U (G (G i6)))) (H (b9 4093 (b8 q4)) a4) (T (G m5))
lemma fJ:Z lq jz 13 jz:=e7 (a5 (G (G d8)) (U (F (G (G i6))))) (H (b9 4094 (b8 q4)) a4) (U (G (G m5)))
lemma fK:Z lq (B 4095) 13 (B 4095):=e7 (a5 (G (G d8)) (F (F (G (G i6))))) (H m2 a4) (F (G (G m5)))
abbrev V8:List ℕ:=[2015,2031,2037,2039,2043,2045,2046,2047,3039,3055,3061,3063,3067,3069,3070,3071,3551,3567,3573,3575,3579,3581,3582,3583,3807,3823,3829,3831,3835,3837,3838,3839,3935,3951,3957,3959,3963,3965,3966,3967,3999,4015,4021,4023,4027,4029,4030,4031,4063,4079,4085,4087,4091,4093,4094,4095]
abbrev Ou:List E:=a9 lq mi [] J
abbrev Nn:List (List E):=Ou.sublists.filter (fun l=>d4 lq [] l&&b5 lp 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:Nn.all (fun l=>V8.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ln:J.all (fun x=>(Nat.land x lq==x)&&(x != 0)&&(x != lq))=true:=by decide +kernel
theorem Km {m:ℕ} (h:Z lq (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length ≤ 13) :
  ¬q8 (e2 lq) (i3 lq) mi 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&lq=x/\x≠0/\x≠lq:=by
  have hp:=List.all_eq_true.mp Ln x (S5 J m x hx)
  simpa [Bool.and_eq_true,j9,and_assoc] using hp
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Ng
  (every:∀ m ∈ V8,Z lq (B m) 13 (B m)):G0 lq 13:=by
 apply b8
 apply p9
 have chk:t9 lq mi mm lp 0 0 13 []=true:=by decide +kernel
 apply Ml (J7 (A:=J) chk) a4
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Mt l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Km (every m hm) zs hz hp
lemma Nb:G0 lq 13:=Ng (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dH (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dI (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dJ (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dK (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dL (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dM (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dN (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dO (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dP (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dQ (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dR (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dS (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dT (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dU (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dV (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dW (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dX (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dY (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) dZ (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eA (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eB (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eC (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eD (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eE (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eF (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eG (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eH (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eI (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eJ (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eK (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eL (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eM (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eN (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eO (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eP (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eQ (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eR (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eS (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eT (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eU (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eV (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eW (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eX (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eY (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) eZ (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) fA (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) fB (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) fC (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) fD (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) fE (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) fF (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) fG (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) fH (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) fI (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) fJ (H (P:=fun m:ℕ=>Z lq (B m) 13 (B m)) fK a4))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,M5 g) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(1894317730:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,k6 i0 (O6 i0) (g8 v9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Pl i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g8 v9 i=0
      . exact Or.inl hx0
      . by_cases hx1:g8 v9 i=i0
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Nd Aq (Nat.le_of_not_lt h))
 have hfin:g8 (D3 C.gates v9) C.output=k0:=by
  rw [← Pk,g8,Nk,List.map_map]
  congr 1;unfold v9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=T0 (Og C.gates hF J6.1 J6.2.1 12 v9 (O6 i0) Aq cW hinv C.output hfin) hs
 rw [← J6.2.2] at hb
 exact Nb hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem gE (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (1894317730:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125263__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
def M6:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[10,11]⟩,⟨.or,[0,5]⟩,⟨.or,[5,9]⟩,⟨.or,[7,14]⟩,⟨.or,[10,14]⟩,⟨.or,[4,12]⟩,⟨.and,[13,16]⟩,⟨.or,[2,15]⟩,⟨.and,[17,19]⟩,⟨.or,[18,20]⟩,⟨.or,[12,19]⟩,⟨.not,[21]⟩,⟨.or,[6,23]⟩,⟨.and,[22,24]⟩],25⟩
theorem fY:PEqualNP.MetaComplexity.FanInTwo M6:=by
 intro g hg
 simp only [M6,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125263__k14_aux
open PEqualNP.Outside.V_meta_125263__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125263__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1894317730 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1894317730 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨M6, fY, ?_, ?_, ?_⟩, fun C hb hrb hr => gE C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
