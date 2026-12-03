import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645),Apache-2.0,
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT3).
-/
namespace PEqualNP.Outside.V_meta_124981__k14_aux
open Nat (land lor xor beq ble shiftRight)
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
lemma ao{α:Type*}{l1 l2:List α}{p:α→Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ap(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma aq(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma ar{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma au(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j0:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j0 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j0 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j0 k (nu - 1) (insert z av))
def k7:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>k7 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,k7 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,k7 u (un - 1) (insert z av0) av)
def W1 (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def o3 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A e:Finset α,W1 bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def g8:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (o3 bop uop false s z s'/\g8 nu zs s') \/
   (0 < nu/\o3 bop uop true s z s'/\g8 (nu - 1) zs s')
variable {bop uop goal}
theorem x5 {k nu1 nu2:ℕ} {av:Finset α} (h:j0 bop uop goal k nu1 av) (e:nu1 <= nu2) :
  j0 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem E8 {k n nu1 nu2:ℕ} {av:Finset α} (h:j0 bop uop goal k nu1 av)
  (f:k <= n) (e:nu1 <= nu2):j0 bop uop goal n nu2 av:=by
 have h1:j0 bop uop goal k nu2 av:=x5 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem y7 {k nu:ℕ} {av1 av2:Finset α} (h:j0 bop uop goal k nu av1) (e:av1 ⊆ av2) :
  j0 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,i,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨f,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem J0 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:k7 bop uop u un av0 av1) (e:av2 ⊆ av1):k7 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,a,ha,z,hz,ih tail⟩)
theorem T5 {u un m mn:ℕ} {av0 av:Finset α}
  (hr:k7 bop uop u un av0 av) (hb:j0 bop uop goal m mn av) :
  j0 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using x5 (y7 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem S0 {u un:ℕ} {av0 av:Finset α} (h:k7 bop uop u un av0 av) :
 k7 bop uop (u+1) un av0 av:=Or.inl h
theorem S3 {u un:ℕ} {av0 av:Finset α} (h:k7 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  k7 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,i,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨e,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨e,x,hx,w,hw,ih tail⟩)
theorem S4 {u un:ℕ} {av0 av:Finset α} (h:k7 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  k7 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,e,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,e,w,hw,ih tail⟩)
  . have f:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [f] using ih tail⟩)
theorem R8 {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:k7 bop uop u un av0 s) (hs:o3 bop uop isU s z s') :
  k7 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp);have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp);simpa using J0 (S3 hr ha hb j hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp);simpa using J0 (S4 hr ha hz) (Finset.insert_subset_insert z f)
theorem R9 {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:g8 bop uop goal nu1 zs s) (i:nu1 <= nu2) :
  g8 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',Or.inl ⟨f,ih e i⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,f,ih e (by omega)⟩⟩
theorem T2 {k nu:ℕ} {av:Finset α} (h:j0 bop uop goal k nu av) :
  ∃ zs:List α,zs.length <= k/\∃ s ⊆ av,g8 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,o,z,hz,tail⟩ | ⟨n,a,ha,z,hz,tail⟩
  . obtain ⟨zs,f,s,hs,l⟩:=ih skip;exact ⟨zs,Nat.le_succ_of_le f,s,hs,l⟩
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,l⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ e;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       Or.inl ⟨⟨{a,b},e,⟨a,b,o,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,Finset.insert_erase j] using l
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,R9 l (by omega)⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ e;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       Or.inr ⟨n,⟨{a},e,⟨a,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,Finset.insert_erase j] using l
theorem R5 {nu:ℕ} {zs:List α} {s:Finset α} (h:g8 bop uop goal nu zs s) :
  j0 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,b,m,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),m,z,hz,y7 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,rfl,hz⟩;exact Or.inr (Or.inr ⟨l,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,y7 hb i⟩)
theorem m2 {nu:ℕ} {zs:List α} {s:Finset α} (h:g8 bop uop goal nu zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=ih j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [List.length_cons];omega
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=ih j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem Hi (D:α->Prop) (hd:D goal)
  (j:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (i:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:g8 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,e⟩ |
            ⟨_,⟨A,f,⟨a,rfl,hz⟩,_,rfl,rfl⟩,e⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases j a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . exact ⟨a,Finset.mem_union_left _ (by simp),i a w hz hD⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem Hj (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:g8 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i;rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
theorem J5 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:g8 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=m2 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard';rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=m2 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def B5 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A e:Finset ℕ,W1 bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ e/\s'=insert z e
def l5:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (B5 bop uop false ls s z s'/\l5 nu z zs s') \/
   (0 < nu/\B5 bop uop true ls s z s'/\l5 (nu - 1) z zs s')
variable {bop uop goal}
theorem m1 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l5 bop uop goal nu ls zs s) :
  g8 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',Or.inr ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
theorem Hp {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l5 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l5 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,k,l,f,hs,rfl⟩,j⟩ | ⟨_,⟨A,e,k,_,f,hs,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ Finset.mem_union_right _ hm);have ht:=m2 (m1 j);rw [Finset.card_insert_of_notMem i] at ht;rcases k with ⟨a,b,m,rfl,hz⟩;have hu:=Finset.card_union_le ({a,b}:Finset ℕ) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z e,Or.inl ⟨⟨{a,b},e,⟨a,b,m,rfl,hz⟩,l,f,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ Finset.mem_union_right _ hm);have ht:=m2 (m1 j);rw [Finset.card_insert_of_notMem i] at ht;rcases k with ⟨a,rfl,_⟩;have hu:=Finset.card_union_le ({a}:Finset ℕ) e;rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Io {isU1 isU2:Bool} {s0 s1 g6:Finset ℕ} {z1 z2:ℕ}
  (h1:o3 bop uop isU1 s0 z1 s1) (h2:o3 bop uop isU2 s1 z2 g6)
  (v:¬ B5 bop uop isU2 z1 s1 z2 g6) :
  (∃ s' ⊆ s0,o3 bop uop isU1 s' z1 g6) \/
  (z2 < z1/\∃ sm,o3 bop uop isU2 s0 z2 sm/\o3 bop uop isU1 sm z1 g6):=by
 rcases h1 with ⟨A1,r1,t,k,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,j,hs1',u⟩;have z:z1≠z2:=fun he=>j (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,j,hs1',u⟩
 have i:z1 ∉ A2:=fun hm=>o (Or.inr (Or.inl hm))
 have z0:z2 < z1:=by
  have hle:z2 <= z1:=Nat.le_of_not_lt (fun h=>o (Or.inr (Or.inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _;exact (Finset.mem_union.mp hm).resolve_left i
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1 ∉ r1:=fun hm=>k (hs0 ▸ Finset.mem_union_right _ hm)
 have e:r1=A2 ∪ Q:=by
  ext x
  have y:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [<- hs1,hs1',<- f]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [n,i,r]
  . simpa [Finset.mem_insert,hx] using y
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>j (hs1 ▸ Finset.mem_insert_of_mem hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw [hs0,e];exact Finset.union_subset_union_right Finset.subset_union_right
   . intro hm;exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm)
   . ext x;simp only [Finset.mem_union,Finset.mem_insert];constructor
     . rintro (h | h)
       . exact Or.inl h
       . exact Or.inr (Or.inr h)
     . rintro (h | rfl | h)
       . exact Or.inl h
       . exact Or.inl p
       . exact Or.inr h
   . rw [u,f,Finset.insert_comm]
 . right
   refine ⟨z0,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw [hs0,e];ext x;simp only [Finset.mem_union];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact z he
     . exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm')
   . rw [Finset.union_insert]
   . rw [u,f,Finset.insert_comm]
def z6:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\z6 xs ys)
 | _,_=>False
lemma Ho (pfx:List ℕ) {xs ys:List ℕ} (h:z6 xs ys) :
  z6 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Ja:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ z6 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,f,hP⟩;have hx:xs=[]:=List.eq_nil_of_length_eq_zero f;subst hx;exact ⟨[],rfl,hP,fun ys j _=>by rw [List.eq_nil_of_length_eq_zero j];exact id⟩
 | succ t ih =>
  intro P n
  classical
  have e:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases n with ⟨xs,f,hP⟩
   cases xs with
   | nil=>simp at f
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj f,hP⟩
  let a0:=Nat.find e;have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,k,h⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [i],k,fun ys j m l=>?_⟩
  cases ys with
  | nil=>simp at j
  | cons b yt =>
   rcases l with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min e hlt ⟨yt,Nat.succ.inj j,m⟩
   . exact h yt (Nat.succ.inj j) m hlex'
def p6 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (o3 bop uop false s0 z sm/\p6 bop uop un zs sm s) \/
   (0 < un/\o3 bop uop true s0 z sm/\p6 bop uop (un - 1) zs sm s)
lemma Ia {u1 u2:ℕ} {p q:List ℕ} {s0 s1 g6:Finset ℕ}
  (h1:p6 bop uop u1 p s0 s1) (h2:p6 bop uop u2 q s1 g6) :
  p6 bop uop (u1+u2) (p++q) s0 g6:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Ip {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 g6:Finset ℕ} {z:ℕ}
  (h1:p6 bop uop un p s0 s1) (h2:o3 bop uop isU s1 z g6) :
  p6 bop uop (un+isU.toNat) (p++[z]) s0 g6:=by
 apply Ia h1
 cases isU with
 | false=>exact ⟨g6,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g6,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Hb {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:p6 bop uop u1 p s0 s1) (h2:g8 bop uop goal u2 q s1) :
  g8 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Hl {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (j:s0 ⊆ av0) (h:p6 bop uop un p s0 s) :
  k7 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 g6:Finset ℕ),
   k7 bop uop u un0 av0 s1->p6 bop uop un1 p s1 g6 ->
   k7 bop uop (u+p.length) (un0+un1) av0 g6:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g6 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g6 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=R8 hr i;have res:=ih (u+1) un0 un1 sm g6 (by simpa using hr') f;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=R8 hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm g6 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma Hd:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  p6 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\p6 bop uop u_prev L s_cur s_prev/\o3 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr;simp only [List.nil_append] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨k,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr;rcases hr with ⟨sm,⟨j,e⟩ | ⟨k,j,e⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp un z1 sm s e;exact ⟨isU1,u_prev,s_prev,h,⟨sm,Or.inl ⟨j,f⟩⟩,i⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp (un - 1) z1 sm s e;exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,Or.inr ⟨Nat.zero_lt_succ _,j,by simpa using f⟩⟩,i⟩
lemma Hy {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (q:∀ zs,zs.length < t->∀ s ⊆ av0,¬ g8 bop uop goal nu_tot zs s)
  (p:∀ ys,ys.length=t->(∃ s' ⊆ av0,g8 bop uop goal nu_tot ys s')->¬ z6 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx <= nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   p6 bop uop un_pfx pfx s0 s ->
   g8 bop uop goal nu_sfx sfx s ->
   l5 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ zb;exact zb
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum f l n zb
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl <= nu_sfx ->
    o3 bop uop isU2 s z2 s_next ->
    g8 bop uop goal nu_tl sfx s_next ->
    B5 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    l5 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 i e
   have zd:B5 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
    cases z0:pfx.reverse with
    | nil =>
     have hp:pfx=[]:=List.reverse_eq_nil_iff.mp z0;subst hp;rcases i with ⟨A,zi,zo,hz,hs,hs'⟩;exact ⟨A,zi,zo,Or.inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:pfx=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse z0;simpa using this
     have zg:pfx.getLastD 0=z1:=by rw [hp];simp
     rw [zg]
     by_contra zm
     obtain ⟨isU1,u_prev,s_prev,hu_eq,k,zj⟩ :=
      Hd prev_rev.reverse un_pfx z1 s0 s (hp ▸ n)
     rcases Io zj i zm with ⟨s',hs'sub,h⟩ | ⟨zp,sm,v,u⟩
     . have zc:k7 bop uop prev_rev.reverse.length u_prev av0 s' :=
        J0 (Hl hs0 k) hs'sub
       have m:g8 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨h,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,h,by simpa using e⟩⟩
       have zh:j0 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using R5 m
       have z:j0 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        x5 (T5 zc zh) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zk,za⟩:=T2 z
       have zf:zs'.length < t:=by
        rw [<- f,hp] at l;simp only [List.length_append,List.length_cons,List.length_nil] at l;omega
       exact q zs' zf s_w zk za
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have o:g8 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:g8 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨u,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,u,by simpa using e⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨v,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,v,by simpa using h1⟩⟩
       have y:g8 bop uop goal nu_tot ys s0 :=
        R9 (Hb k o) (by omega)
       have x:ys.length=t:=by
        rw [<- f,hp] at l;simp only [ys,List.length_append,List.length_cons,List.length_nil] at l ⊢;omega
       have zn:z6 ys full_zs:=by
        have zq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [<- f,hp];simp
        rw [zq];exact Ho prev_rev.reverse (Or.inl zp)
       exact p ys x ⟨s0,hs0,y⟩ zn
   have hreach':p6 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Ip n i;have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using f
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have j:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' l hreach' e;rw [hlast'] at j;exact ⟨zd,j⟩
  rcases zb with ⟨s_next,⟨i,e⟩ | ⟨zl,i,e⟩⟩
  . obtain ⟨ze,r⟩:=mk_step false nu_sfx s_next (by simp) i e;exact ⟨s_next,Or.inl ⟨ze,r⟩⟩
  . obtain ⟨ze,r⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) i e;exact ⟨s_next,Or.inr ⟨zl,ze,r⟩⟩
theorem Is {k nu:ℕ} {av0:Finset ℕ} (h:j0 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length <= k/\∃ s ⊆ av0,l5 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,q,s0,hs0,m⟩:=T2 h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,g8 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,m⟩
 let t:=Nat.find l;have o:t <= k:=le_trans (Nat.find_min' l ⟨zs0,rfl,s0,hs0,m⟩) q;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,g8 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ g8 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min l r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,e,⟨s,hs,n⟩,i⟩ :=
  Ja t (fun xs=>∃ s ⊆ av0,g8 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ o,s,hs,?_⟩;have p:=Hy hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
theorem Lh {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Lw {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem m4 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Lh L f c h1 h2
theorem i1 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Lw L f s c h1 h2
theorem a7 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Lj {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem D9 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma V6 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) :
  ∃ l0 l1 e,ws=l0++(a::(l1++(b::e)))\/ws=l0++(b::(l1++(a::e))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [List.mem_cons] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl f
    . obtain ⟨l1,e,rfl⟩:=List.append_of_mem hb';exact ⟨[],l1,e,Or.inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,e,rfl⟩:=List.append_of_mem ha';exact ⟨[],l1,e,Or.inr rfl⟩
    . obtain ⟨l0,l1,e,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,e,Or.inl (by simp [h])⟩
      . exact ⟨x::l0,l1,e,Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma g9 (a b:ℕ):land a b=a&&&b:=rfl
lemma g4 (a b:ℕ):lor a b=a|||b:=rfl
lemma p7 (a b:ℕ):xor a b=a^^^b:=rfl
theorem c0 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a8 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma F3 (x l:ℕ):a8 x l=(x/64^l) % 64:=by
 unfold a8;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma m6 (x:ℕ):a8 x 0=x % 64:=by rw [F3];simp
lemma m5 (x l:ℕ):a8 x (l+1)=a8 (x/64) l:=by
 rw [F3,F3,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma r4 (x y l:ℕ):a8 (x&&&y) l=a8 x l&&&a8 y l:=by
 unfold a8;apply ar;intro r;simp only [ap,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma o2 (x y l:ℕ):a8 (x|||y) l=a8 x l|||a8 y l:=by
 unfold a8;apply ar;intro r;simp only [ap,aq,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma J1:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a8 x l+a8 y l < 64) ->
  x+y < 64^L/\∀ l < L,a8 (x+y) l=a8 x l+a8 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64+y % 64 < 64:=by simpa [m6] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,a8 (x/64) l+a8 (y/64) l < 64:=fun l hl=>by
   simpa [m5] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [m6,m6,m6,i]
    | succ l=>rw [m5,m5,m5,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k3:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a8 y l <= a8 x l) ->
  x - y < 64^L/\∀ l < L,a8 (x - y) l=a8 x l - a8 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:y % 64 <= x % 64:=by simpa [m6] using j 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,a8 (y/64) l <= a8 (x/64) l:=fun l hl=>by
   simpa [m5] using j (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e
  have hge_div:y/64 <= x/64:=by
   by_contra p
   have q:x/64 < y/64:=Nat.lt_of_not_le p
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a8 b l <= a8 a l)->b <= a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha);have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb);have hhd:b % 64 <= a % 64:=by simpa [m6] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [m5] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have m:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [m6,m6,m6,i]
  | succ l=>rw [m5,m5,m5,m];exact f l (Nat.lt_of_succ_lt_succ hl)
def f7:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f7 L
def j7 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j7 K rest
lemma v6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f7 L=f7 L<->∀ l < L,32 <= a8 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [f7]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have f:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply ar;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [ap,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only [hr,decide_true,ai];rw [<- ap,h]
       . simp [hr]
     . apply ar;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [ap,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<- ap,h]
   . rintro ⟨hlo,hhi⟩
     apply ar;intro r
     by_cases hr:r < 6
     . have e:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw [ap,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only [hr,decide_true,ai] at h1;rw [ap];exact h1
     . have e:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw [ap,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw [hr',ap];exact h1
  rw [f];unfold f7;have hm:(32+64*f7 L) % 64=32:=by omega
  have hd:(32+64*f7 L)/64=f7 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [m6];exact h0
    | succ l=>rw [m5];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [m6] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [m5] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma E2 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K <= 30) (i:∀ p ∈ lanes,1 <= p.2/\p.2 <= 19+K) :
  j7 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a8 (j7 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j7;refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [m6];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [m5];have h:((32+K - p.2)+64*j7 K e)/64=j7 K e:=by omega
     rw [h];simpa [List.getD_cons_succ] using f l (Nat.lt_of_succ_lt_succ hl)
lemma q3 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma M5 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma F5 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Je {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ih {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Ir {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Jf {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Jk {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma p8 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def l8:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*l8 n
lemma T4 (L:ℕ):l8 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold l8;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma D7 (L l:ℕ) (hl:l < L):a8 (l8 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold l8
  cases l with
  | zero=>rw [m6];omega
  | succ l =>
   rw [m5];have e:(1+64*l8 L)/64=l8 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Hc (L:ℕ):f7 L=32*l8 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f7 l8;rw [ih];omega
lemma Ij (L:ℕ):shiftRight (f7 L) 5=l8 L:=by
 change (f7 L)>>>5=l8 L;rw [Nat.shiftRight_eq_div_pow,Hc];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma F0 (x y l:ℕ):a8 (x^^^y) l=a8 x l^^^a8 y l:=by
 unfold a8;apply ar;intro r;simp only [ap,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma U1 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma S7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a8 x l=a8 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64=y % 64:=by simpa [m6] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [m5] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Jl {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Jq {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma K3 (a b:ℕ):a <= a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,aq]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,ap,Nat.testBit_xor,aq]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,aq,ap,Nat.testBit_xor,aq]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have e:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) e)
  (lt_of_le_of_lt (le_max_right a b) e)
 omega
lemma K0 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply ar;intro r;simp only [aq,ap]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact K3 (a&&&b) a
lemma S8 (a b:ℕ):a&&&b <= b:=by
 rw [Nat.and_comm];exact K0 b a
end BitPacked
section MaskOps
def c9 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e9 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i6 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma V3 (M a b:ℕ):c9 M a b=c9 M b a:=by
 simp [c9,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma p5 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply ar;intro r;simp only [ap]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma p9 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply ar;intro r;simp only [ap,aq]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma B6 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [ap,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma v8 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [ap,aq] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma S5 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:i6 M' av (a&&&M')) (hb:i6 M' av (b&&&M'))
  (hz:z ∈ c9 M a b) :
  i6 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ c9 M' a' b'):=by
 simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [p5] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,p5];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | e
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [p9] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,v8 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [hb1,v8 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma S6 {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:i6 M' av (a&&&M')) (hz:z ∈ e9 M a) :
  i6 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ e9 M' a'):=by
 simp only [e9,Finset.mem_filter,Finset.mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;rw [B6 e];rcases ha with ha0 | ha1 | f
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def e7 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma q5 (M' w:ℕ):e7 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold e7;simp
theorem R4 {M M' target:ℕ} (za:M'&&&M=M')
  (ze:target&&&M'≠0) (zd:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   g8 (c9 M) (e9 M) target nu zs s ->
   (∀ w ∈ s,i6 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>e7 M' w=true)).card <= zs.length /\
    j0 (c9 M') (e9 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z1 o;change s={target} at z1;subst z1
  have zg:e7 M' target=false:=by
   cases h:e7 M' target
   . rfl
   . rcases (q5 M' target).mp h with h0 | h1
     . exact absurd h0 ze
     . exact absurd h1 zd
  have zh:({target}:Finset ℕ).filter (fun w=>e7 M' w=true)=∅:=by
   ext x;simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [zg]
  refine ⟨0,by simp [zh],?_⟩;rcases o target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ze
  . exact absurd h1 zd
  . exact hm
 | cons z zs ih =>
  intro nu s av z1 o
  rcases z1 with ⟨s',⟨⟨A,e,⟨a,b,hab,rfl,hz⟩,y,hs,rfl⟩,v⟩ |
            ⟨zf,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,v⟩⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ e,i6 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ Finset.mem_union_right _ hw)
    have r:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have z2:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have l:=o a r;have q:=o b z2
    have i:(s.filter (fun w=>e7 M' w=true)).card <=
      (e.filter (fun w=>e7 M' w=true)).card +
      (if e7 M' a=true then 1 else 0)+(if e7 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>e7 M' w=true))
      (e.filter (fun w=>e7 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>e7 M' w=true)).card <=
       (if e7 M' a=true then 1 else 0)+(if e7 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z e).filter (fun w=>e7 M' w=true)).card =
      (e.filter (fun w=>e7 M' w=true)).card+(if e7 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    have t:e7 M' a=true->e7 M' b=true->e7 M' z=true:=by
     intro k n;rw [q5] at k n ⊢;simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
     . rw [p5];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [p9];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:e7 M' a=true\/e7 M' b=true\/e7 M' z=true
    . have j:i6 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (q5 M' a).mp k with h0 | h1
         . simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [p5,h0];left;simp
           . rw [p9,h0,Nat.zero_or];exact q
         . simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [p5,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact q
           . rw [p9,h1,Nat.or_comm,v8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (q5 M' b).mp n with h0 | h1
         . simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [p5,h0];left;simp
           . rw [p9,h0,Nat.or_zero];exact l
         . simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [p5,h1,Nat.and_assoc,Nat.and_self];exact l
           . rw [p9,h1,v8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (q5 M' z).mp z0 with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,i6 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z e) av v hinv';refine ⟨m',?_,hb'⟩;simp only [List.length_cons]
      cases k:e7 M' a <;> cases n:e7 M' b
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . have z0:=t k n;simp only [k,n,z0,↓reduceIte] at i hcard_s';omega
    . push Not at u
      obtain ⟨k,n,z0⟩:=u;have hfa':e7 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':e7 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':e7 M' z=false:=Bool.eq_false_iff.mpr z0;simp only [hfa',hfb',hfz',ac,↓reduceIte,Nat.add_zero] at i hcard_s';rcases S5 av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z e,i6 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z e,i6 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ e,i6 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ Finset.mem_union_right _ hw)
    have r:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have l:=o a r;have zc:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have p:e7 M' z=e7 M' a:=by
     rw [zc,Bool.eq_iff_iff,q5,q5,B6 za];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have i:(s.filter (fun w=>e7 M' w=true)).card <=
      (e.filter (fun w=>e7 M' w=true)).card+(if e7 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if e7 M' a=true then {a} else ∅)
      (e.filter (fun w=>e7 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z e).filter (fun w=>e7 M' w=true)).card =
      (e.filter (fun w=>e7 M' w=true)).card+(if e7 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,p]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:e7 M' a=true
    . have j:i6 M' av (z&&&M'):=by
       rcases (q5 M' z).mp (p ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,i6 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,x5 hb' (by omega)⟩
    . rcases S6 za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,i6 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,x5 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z e,i6 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨zf,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def r9:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*r9 l
theorem L7 (l:List Bool) (i:ℕ):(r9 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [r9]
 | cons b l ih =>
  cases i with
  | zero=>simp only [r9,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only [r9];cases b
   . simp
   . simp;omega
lemma G6 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ah,beq_iff_eq];apply ar;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ag,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def p4 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def p3 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma Pn (pairs:List (ℕ×ℕ)) (w:ℕ):p4 pairs w=r9 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (p4 tl w))) (Nat.mul 2 (p4 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [G6,ih,List.map_cons,r9];cases w.testBit pq.1 <;> simp
lemma Pm (pairs:List (ℕ×ℕ)) (w:ℕ):p3 pairs w=r9 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (p3 tl w))) (Nat.mul 2 (p3 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [G6,ih,List.map_cons,r9];cases w.testBit pq.2 <;> simp
lemma T9 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma n9 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p4 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Pn,L7,T9]
lemma n8 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p3 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Pm,L7,T9]
lemma Me (pairs:List (ℕ×ℕ)) (a b:ℕ):p4 pairs (a&&&b)=p4 pairs a&&&p4 pairs b:=by
 apply ar;intro r;rw [ap,n9,n9,n9]
 split_ifs <;> simp
lemma Mv (pairs:List (ℕ×ℕ)) (a b:ℕ):p4 pairs (a|||b)=p4 pairs a|||p4 pairs b:=by
 apply ar;intro r;rw [aq,n9,n9,n9]
 split_ifs <;> simp
lemma Mc (pairs:List (ℕ×ℕ)) (a b:ℕ):p3 pairs (a&&&b)=p3 pairs a&&&p3 pairs b:=by
 apply ar;intro r;rw [ap,n8,n8,n8]
 split_ifs <;> simp
lemma Mk (pairs:List (ℕ×ℕ)) (a b:ℕ):p3 pairs (a|||b)=p3 pairs a|||p3 pairs b:=by
 apply ar;intro r;rw [aq,n8,n8,n8]
 split_ifs <;> simp
lemma Mf {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  p4 pairs (M^^^a)=(2^pairs.length - 1)^^^p4 pairs a:=by
 apply ar;intro r;rw [Nat.testBit_xor,au,n9,n9]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Md {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  p3 pairs (M^^^a)=(2^pairs.length - 1)^^^p3 pairs a:=by
 apply ar;intro r;rw [Nat.testBit_xor,au,n8,n8]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def B9 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def M0 (pq:ℕ×ℕ):Bool :=
 beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def q8 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>M0 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!M0 (p,q)).map fun q=>(p,q))
lemma J9 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ q8 M target cells<->pq ∈ B9 M target cells:=by
 simp only [q8,B9,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:M0 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma K9 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ q8 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [J9] at e;simp only [B9,List.mem_flatMap,List.mem_map,List.mem_filter,af,Bool.not_eq_true'] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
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
structure h9 where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
inductive l7 where
 | nil:l7
 | cons:E->ℕ->l7->l7
inductive c5 where
 | nil:c5
 | cons:E->ℕ->ℕ->c5->c5
section FastEval
def c6 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def D6 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem Y (n:ℕ) (f:ℕ->Bool):c6 n f=f n:=rfl
theorem x2 {α:Type} (n:ℕ) (f:ℕ->α):D6 n f=f n:=rfl
def b6 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem b9 (x y:Bool):b6 x y=(x||y):=by cases x <;> rfl
lemma f3 {c t:Bool} (h:Bool.rec (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g3 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def g5 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
    true (beq b ls))
   true (beq a ls))
  true (beq ls 0)
def x1 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
   true (beq a ls))
  true (beq ls 0)
theorem Mg (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):g5 ls a b s=true:=by
 unfold g5;simp only [c0];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Lr (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):x1 ls a s=true:=by
 unfold x1;simp only [c0];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m3 (ls a b s:ℕ):g5 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold g5;simp only [c0]
 by_cases h0:beq ls 0=true
 . simp [h0,Nat.beq_eq.mp h0]
 . simp only [h0,ac,↓reduceIte];have h0':ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp [ha,Nat.beq_eq.mp ha]
   . simp only [ha,ac,↓reduceIte];have ha':a≠ls:=fun he=>ha (Nat.beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp [hb,Nat.beq_eq.mp hb]
     . simp only [hb,ac,↓reduceIte];have hb':b≠ls:=fun he=>hb (Nat.beq_eq.mpr he)
       cases e:ble s ls
       . have f:ls < s:=by
          by_contra hge
          have:ble s ls=true:=Nat.ble_eq.mpr (by omega);rw [this] at e;cases e
         simp [h0',ha',hb',f]
       . have hle:s <= ls:=Nat.ble_eq.mp e;simp [h0',ha',hb',show ¬ ls < s by omega]
def c7 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a9 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (c7 d w) ih) ws
theorem w8 (d:Bool):a9 d []=0:=rfl
theorem l9 (d:Bool) (w:E) (ws:List E):a9 d (w::ws)=(c7 d w)|||a9 d ws:=rfl
theorem v9 (d:Bool) (l1 l2:List E):a9 d (l1++l2)=a9 d l1|||a9 d l2:=by
 induction l1 with
 | nil=>simp [w8]
 | cons x xs ih=>simp [l9,ih,Nat.or_assoc]
theorem K5 (d:Bool) (l:List E):a9 d l.reverse=a9 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,v9,ih,l9,l9,w8,Nat.or_zero,Nat.or_comm]
theorem k4 (d:Bool) (ws:List E) (r:ℕ) :
  (a9 d ws).testBit r=ws.any (fun w=>(c7 d w).testBit r):=by
 induction ws with
 | nil=>simp [w8]
 | cons w ws ih=>simp [l9,ih]
def a4 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def Z (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def z9 (d:Bool):List E->List ℕ
 | []=>[]
 | _::tl =>
  let e:=z9 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g6::_=>lor (c7 d w2) g6::e
  | _,[]=>[0]
theorem Kb (d:Bool):∀ ws:List E,
  z9 d ws=match ws with | []=>[] | _::tl=>a9 d tl::z9 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold z9
   simp only [ih];rfl
theorem l4 (ws:List E):a4 ws=a9 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a4 ws)=lor w.s0 (a9 false ws);rw [ih]
theorem j8 (ws:List E):Z ws=a9 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (Z ws)=lor w.s1 (a9 true ws);rw [ih]
def p0:List E->l7
 | []=>.nil
 | w::tl=>.cons w (a4 tl) (p0 tl)
def c8:List E->c5
 | []=>.nil
 | w::tl=>.cons w (Z tl) (a4 tl) (c8 tl)
noncomputable def z5 (l:l7):List E :=
 l7.rec (motive:=fun _=>List E) [] (fun w _ _ ih=>w::ih) l
noncomputable def e4 (l:c5):List E :=
 c5.rec (motive:=fun _=>List E) [] (fun w _ _ _ ih=>w::ih) l
theorem J8 (ws:List E):z5 (p0 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::z5 (p0 tl)=w::tl;rw [ih]
theorem i2 (ws:List E):e4 (c8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::e4 (c8 tl)=w::tl;rw [ih]
def G1 (ws:List E) (k:ℕ->c5->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->ℕ->c5->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=lor w.s0 suf0;
    let nsuf1:=lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem V5 (ws:List E) (k:ℕ->c5->Bool) :
  G1 ws k=k (a4 ws) (c8 ws):=by
 have go:∀ (l:List E) (k2:ℕ->ℕ->c5->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->c5->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let nsuf0:=lor w.s0 suf0;
      let nsuf1:=lor w.s1 suf1;
       k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
    l k2=k2 (a4 l) (Z l) (c8 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [Y];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def G0 (ws:List E) (k:ℕ->l7->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->l7->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem F7 (ws:List E):∀ k,G0 ws k=k (a4 ws) (p0 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change G0 tl _=_;rw [ih];simp only [Y];rfl
def f1:List E->ℕ
 | []=>0
 | w::tl=>w.s1|||f1 tl
def f4:List E->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f1 tl)|||f4 tl
lemma E9 (l1 l2:List E):f1 (l1++l2)=f1 l1|||f1 l2:=by
 induction l1 with
 | nil=>simp [f1]
 | cons w tl ih=>simp [f1,ih,Nat.or_assoc]
lemma L5 (l1 l2:List E):f4 (l1++l2)=(f1 l1&&&f1 l2)|||f4 l1|||f4 l2:=by
 induction l1 with
 | nil=>simp [f1,f4]
 | cons w tl ih =>
  simp only [List.cons_append,f4,f1,E9,ih];apply ar;intro r;simp only [aq,ap]
  cases w.s1.testBit r <;> cases (f1 tl).testBit r <;> cases (f1 l2).testBit r <;> cases (f4 tl).testBit r <;> cases (f4 l2).testBit r <;> rfl
lemma L1 (l:List E):f1 l.reverse=f1 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,E9,ih];simp [f1,Nat.or_comm]
lemma U7 (l:List E):f4 l.reverse=f4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,L5,L1,ih];simp only [f1,f4,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma U8 (ws:List E) (r:ℕ) :
  (f1 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f1]
 | cons w tl ih=>simp [f1,ih]
lemma E0 (ws:List E) (r:ℕ) :
  (f4 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f4,aq,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases List.mem_cons.mp f with rfl | hw1' <;> rcases List.mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f1 tl).testBit r=true:=by
     rw [U8,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f1 tl).testBit r=true:=by
     rw [U8,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def u5 (ws:List E) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma x6 (ws:List E):∀ s d k,
  u5 ws s d k=k (s|||f1 ws) (d|||(s&&&f1 ws)|||f4 ws):=by
 induction ws with
 | nil=>intro s d k;simp [u5,f1,f4]
 | cons w tl ih =>
  intro s d k;change u5 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f1,g4,Nat.or_assoc]
  . simp only [f1,f4,g4,g9];apply ar;intro r;simp only [aq,ap]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f1 tl).testBit r <;> cases (f4 tl).testBit r <;> rfl
noncomputable def L8 (ws:c5) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 c5.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma U6 (ws:c5):∀ s d k,L8 ws s d k=u5 (e4 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z8 (once:ℕ) (w:E):Bool :=
 beq (land once w.s0) 0||beq (land once w.a0) 0
def u7 (once:ℕ) (w:E):ℕ :=
 if beq (land once w.s0) 0 then
  (if beq (land once w.a0) 0 then w.s1 else w.a0)
 else w.s0
def m0 (once:ℕ):List E->ℕ
 | []=>0
 | w::tl=>u7 once w|||m0 once tl
lemma K1 (once:ℕ) (l1 l2:List E) :
  m0 once (l1++l2)=m0 once l1|||m0 once l2:=by
 induction l1 with
 | nil=>simp [m0]
 | cons w tl ih=>simp [m0,ih,Nat.or_assoc]
lemma T1 (once:ℕ) (l:List E):m0 once l.reverse=m0 once l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,K1,ih];simp [m0,Nat.or_comm]
lemma Iv (once:ℕ) (ws:List E) (r:ℕ) :
  (m0 once ws).testBit r=ws.any (fun w=>(u7 once w).testBit r):=by
 induction ws with
 | nil=>simp [m0]
 | cons w tl ih=>simp [m0,ih]
def o7 (once:ℕ) (ws:List E) (cov:ℕ) (k:ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma L2 (once:ℕ) (ws:List E):∀ cov k,
  o7 once ws cov k=(ws.all (z8 once)&&k (cov|||m0 once ws)):=by
 induction ws with
 | nil=>intro cov k;simp [o7,m0]
 | cons w tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (o7 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (o7 once tl (lor cov w.a0) k) (o7 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [c0,ih,List.all_cons,z8,u7,m0,g4,Nat.or_assoc]
  cases beq (land once w.s0) 0 <;> cases beq (land once w.a0) 0 <;> simp
noncomputable def w7 (once:ℕ) (ws:c5) (cov:ℕ) (k:ℕ->Bool):Bool :=
 c5.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma U5 (once:ℕ) (ws:c5):∀ cov k,w7 once ws cov k=o7 once (e4 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (w7 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (w7 once tl (lor cov w.a0) k) (w7 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [ih];rfl
def o8 (m60:ℕ) (ws:List E):Bool :=
 u5 ws 0 0 fun _ d =>
  let once:=xor m60 d;
   o7 once ws 0 fun cov=>beq cov m60
lemma L3 (m60:ℕ) (ws:List E) :
  o8 m60 ws=(ws.all (z8 (m60^^^f4 ws))&&beq (m0 (m60^^^f4 ws) ws) m60):=by
 unfold o8;rw [x6,L2];simp [p7]
noncomputable def y6 (m60 zs0 zs1 za0:ℕ) (e:E) (h i:List E) (f:c5):Bool :=
 u5 h (lor zs1 e.s1) (land zs1 e.s1) fun s1 d1 =>
 u5 i s1 d1 fun g6 d2 =>
 L8 f g6 d2 fun _ d3 =>
 let once:=xor m60 d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (o7 once h (lor cov0 e.s0) fun c1 =>
      o7 once i c1 fun c2 =>
      w7 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (Bool.rec (motive:=fun _=>Bool)
     (o7 once h (lor cov0 e.a0) fun c1 =>
      o7 once i c1 fun c2 =>
      w7 once f c2 fun c3=>beq c3 m60)
     (o7 once h (lor cov0 e.s1) fun c1 =>
      o7 once i c1 fun c2 =>
      w7 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
   (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
   (beq (land once zs0) 0)
noncomputable def E5 (m60 zs0 zs1 za0:ℕ) (f h:List E) (e:c5):Bool :=
 u5 f zs1 0 fun s1 d1 =>
 u5 h s1 d1 fun g6 d2 =>
 L8 e g6 d2 fun _ d3 =>
  let once:=xor m60 d3;
   let go (cov0:ℕ):Bool :=
    o7 once f cov0 fun c1 =>
    o7 once h c1 fun c2 =>
    w7 once e c2 fun c3=>beq c3 m60
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
    (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
    (beq (land once zs0) 0)
def t7 (m60 e zs0 za0 ks0 ka0:ℕ):Bool :=
 let I5:=lor e zs0;
  b6 (beq (lor I5 ks0) m60)
  (b6 (beq (lor I5 ka0) m60)
   (let o1:=lor e za0;
    b6 (beq (lor o1 ks0) m60)
      (beq (lor o1 ka0) m60)))
def f9 (f h e:List E):List E:=f.reverse++(h.reverse++e)
lemma v5 (m60:ℕ) (nw e:E) (h i:List E) (f:c5) :
  y6 m60 nw.s0 nw.s1 nw.a0 e h i f =
   o8 m60 (nw::e::f9 h i (e4 f)):=by
 unfold y6;rw [x6,x6,U6,x6,L3]
 have j :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f1 h)|||f4 h) |||
    ((lor nw.s1 e.s1|||f1 h)&&&f1 i)|||f4 i) |||
    (((lor nw.s1 e.s1|||f1 h)|||f1 i)&&&f1 (e4 f))|||f4 (e4 f))) =
   f4 (nw::e::f9 h i (e4 f)):=by
  simp only [f9,f4,f1,L5,E9,U7,L1,g9,g4];apply ar;intro r;simp only [aq,ap]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f1 h).testBit r <;>
  cases (f4 h).testBit r <;> cases (f1 i).testBit r <;> cases (f4 i).testBit r <;>
  cases (f1 (e4 f)).testBit r <;> cases (f4 (e4 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f4 (nw::e::f9 h i (e4 f)) from congrArg (m60^^^·) j]
 set once:=m60^^^f4 (nw::e::f9 h i (e4 f))
 simp only [c0,U5,L2,f9,List.all_cons,List.all_append,List.all_reverse,
  z8,u7,m0,K1,T1,g4,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [Nat.or_assoc]
lemma E1 (m60:ℕ) (nw:E) (f h:List E) (e:c5) :
  E5 m60 nw.s0 nw.s1 nw.a0 f h e =
   o8 m60 (nw::f9 f h (e4 e)):=by
 unfold E5;rw [x6,x6,U6,x6,L3]
 have i :
   ((((0|||(nw.s1&&&f1 f)|||f4 f) |||
    ((nw.s1|||f1 f)&&&f1 h)|||f4 h) |||
    (((nw.s1|||f1 f)|||f1 h)&&&f1 (e4 e))|||f4 (e4 e))) =
   f4 (nw::f9 f h (e4 e)):=by
  simp only [f9,f4,f1,L5,E9,U7,L1,g9,g4];apply ar;intro r;simp only [aq,ap,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f1 f).testBit r <;> cases (f4 f).testBit r <;>
  cases (f1 h).testBit r <;> cases (f4 h).testBit r <;>
  cases (f1 (e4 e)).testBit r <;> cases (f4 (e4 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f4 (nw::f9 f h (e4 e)) from congrArg (m60^^^·) i]
 set once:=m60^^^f4 (nw::f9 f h (e4 e))
 simp only [c0,U5,L2,f9,List.all_cons,List.all_append,List.all_reverse,
  z8,u7,m0,K1,T1,g4,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
def y1 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (beq z x.tt))
  ws
theorem Mw (z:ℕ) (ws:List E):y1 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (y1 z xs) true (beq z x.tt)=_;rw [c0,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def q0 (e z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (y1 z ws))
   false (beq z e))
  false (beq z 0)
def j2 (z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (y1 z ws))
  false (beq z 0)
def j3 (e z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (y1 z ws))
  false (beq z e)
theorem U0 {e z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map E.tt) :
  q0 e z ws=true:=by
 unfold q0;simp only [c0,Mw]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map E.tt).contains z=false:=by
  cases h:(ws.map E.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,ac,↓reduceIte]
theorem Hm {e z:ℕ} {ws:List E} (h:q0 e z ws=true) :
  j2 z ws=true:=by
 unfold q0 at h;unfold j2;simp only [c0] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:y1 z ws <;> simp_all
theorem Hu {e z:ℕ} {ws:List E} (h:q0 e z ws=true) :
  j3 e z ws=true:=by
 unfold q0 at h;unfold j3;simp only [c0] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:y1 z ws <;> simp_all
def c4 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem j1 (xs:List E):∀ acc k,c4 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change c4 xs (x::acc) k=_;rw [ih];simp
def q7 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem V1 (target:ℕ) (ws:List E):q7 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [q7];rfl
  | cons _ _=>simp [q7]
def q9 (nb:Bool) (target e:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (b6 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b6 (beq (land a.tt b.tt) target) (beq (lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def u9 (nb:Bool) (f target e:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (b6 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (let ab:=land a.tt b.tt;
     let aob:=lor a.tt b.tt;
      b6 (beq a.tt target)
      (b6 (beq b.tt target)
      (b6 (beq ab target)
      (b6 (beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (b6 (beq ab e)
        (b6 (beq aob e)
         (let na:=xor f a.tt;
         let nbw:=xor f b.tt;
          b6 (beq (land na b.tt) target)
          (b6 (beq (lor na b.tt) target)
          (b6 (beq (land a.tt nbw) target)
             (beq (lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (let ab:=land a.tt b.tt;
      let aob:=lor a.tt b.tt;
       b6 (beq a.tt target)
       (b6 (beq b.tt target)
       (b6 (beq c.tt target)
       (b6 (beq (land ab c.tt) target)
       (b6 (beq (lor aob c.tt) target)
       (b6 (beq (lor ab c.tt) target)
       (b6 (beq (land aob c.tt) target)
       (b6 (beq (lor (land a.tt c.tt) b.tt) target)
       (b6 (beq (land (lor a.tt c.tt) b.tt) target)
       (b6 (beq (lor (land b.tt c.tt) a.tt) target)
         (beq (land (lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def f5 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem r8 (ws:List E):f5 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change f5 _+1=_+1;rw [ih]
def g1 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:E) (k:E->Bool):Bool :=
 let x:=lor a.a b.a;
 let y:=land a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def g2 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:E) (k:E->Bool):Bool :=
 let x:=land a.a b.a;
 let y:=lor a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def x8 (k m60 e i ls pz:ℕ) (allowKeep:Bool) (h:ℕ->ℕ->List E->Bool) (ws:List E) :
  List E->List E->Bool :=
 fun rem f =>
  List.rec (motive:=fun _=>List E->Bool) (fun _=>false)
   (fun a j ih f =>
    b6
     (Bool.rec (motive:=fun _=>Bool) false
      (let tt:=xor k a.tt;
       Bool.rec (motive:=fun _=>Bool) false
        (let pz0:=Nat.sub pz a.c;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (let baseZ0:=lor (lor (a4 f) (a4 j)) a.a0;
            let zlo:=xor m60 a.lo;
            let zhi:=xor m60 a.hi;
             c4 f j fun r =>
              let nw:E:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              b6
               (Bool.rec (motive:=fun _=>Bool) false (h tt pz0 (nw::r)) (beq baseZ0 m60))
               (Bool.rec (motive:=fun _=>Bool) false
                (let pza:=Nat.sub pz0 a.c;
                 Bool.rec (motive:=fun _=>Bool) false
                  (Bool.rec (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (beq (lor baseZ0 a.s0) m60))
                  (beq (land pza e) e))
                allowKeep))
           (q0 k tt ws))
          (beq (land pz0 e) e))
        (x1 ls a.tt tt))
      (beq (lor i a.s1) m60))
     (ih (a::f)))
   rem f
noncomputable def B4 (m60 f e pz:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pm0 suf0:ℕ) (j k:List E) (h:l7) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=land a.lo b.lo;
    let zhi:=land a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         c4 k (z5 h) fun m=>c4 j m fun r=>i tt pz0 (nw::r))
       (j2 tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def B7 (j m60 f e pz:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pm0 suf0:ℕ) (k l:List E) (h:l7) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=lor a.lo b.lo;
    let zhi:=lor a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         c4 l (z5 h) fun m=>c4 k m fun r=>i tt pz0 (nw::r))
       (j3 j tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def B8 (m m60 h e ls pz:ℕ) (j:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem:l7) (f:List E) (pre0:ℕ):Bool :=
 l7.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a _ l ih f pre0 =>
   b6
    (l7.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 i ih2 k pm0 =>
      b6 (let tt:=land a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (B4 m60 h e pz j ws a b pm0 suf0 f k i tt) (g5 ls a.tt b.tt tt))
      (b6 (let tt:=lor a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (B7 m m60 h e pz j ws a b pm0 suf0 f k i tt) (g5 ls a.tt b.tt tt))
       (ih2 (b::k) (lor pm0 b.s0))))
     l [] pre0)
    (ih (a::f) (lor pre0 a.s0)))
  rem f pre0
noncomputable def z3 (q m60 e f j sz pz:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E)
  (n:Bool) (a b:E) (pm0 suf0:ℕ) (o p:List E) (l:l7) (tt pz0 zlo zhi:ℕ):Bool :=
 let zs1:=xor zlo zhi;
 let zs0:=land zlo zs1;
 let h:=lor (lor pm0 suf0) zs0;
  let mkC (k:E->List E->Bool):Bool :=
   Bool.rec (motive:=fun _=>Bool) false
    (let za0:=xor zs1 zs0;
     Bool.rec (motive:=fun _=>Bool)
      (g1 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       c4 p (z5 l) fun m=>c4 o m fun r=>k nw r)
      (g2 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       c4 p (z5 l) fun m=>c4 o m fun r=>k nw r)
      n)
    (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 q tt ws) n)
  b6 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq h m60))
  (b6
   (Bool.rec (motive:=fun _=>Bool) false
    (let pza:=Nat.sub pz0 a.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
    (beq (lor h a.s0) m60))
  (b6
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzb:=Nat.sub pz0 b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
    (beq (lor h b.s0) m60))
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzab (nw::a::b::r)) (beq (land pzab e) e))
    (ble (Nat.succ sz) j))))
noncomputable def F1 (l m60 e f h sz ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem:l7) (i:List E) (pre0:ℕ):Bool :=
 l7.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a _ n ih i pre0 =>
   b6
    (l7.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 j ih2 m pm0 =>
      b6
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
            z3 l m60 e f h sz pz k ws false a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g5 ls a.tt b.tt tt))
      (b6
       (let tt:=lor a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
            z3 l m60 e f h sz pz k ws true a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g5 ls a.tt b.tt tt))
       (ih2 (b::m) (lor pm0 b.s0))))
     n [] pre0)
    (ih (a::i) (lor pre0 a.s0)))
  rem i pre0
noncomputable def x7 (ls:ℕ)
  (j k:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c5->ℕ->Bool)
  (l2:c5):Bool :=
 let inFree (a:E) (e:List E) (rem:c5) (pre1 pre0:ℕ):Bool :=
  c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b6 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
    (b6 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:E) (e:List E) (rem:c5) (pre1 pre0:ℕ):Bool :=
  c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b6
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      (b6 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
         (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt))
      (beq b.tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGt (a:E) (e:List E) (rem:c5) (pre1 pre0:ℕ):Bool :=
  c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b6
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
       false (ble b.tt ls))
      (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
      (beq b.tt ls))
    (b6 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLtNE (a:E) (e:List E) (rem:c5) (pre1 pre0:ℕ):Bool :=
  c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b6
     (let tt:=lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:E) (e:List E) (rem:c5) (pre1 pre0:ℕ):Bool :=
  c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b6
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      false (ble b.tt ls))
    (b6 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 Bool.rec (motive:=fun _=>Bool)
  (c5.rec (motive:=fun _=>Bool) false
   (fun a _ _ i _ =>
    Bool.rec (motive:=fun _=>Bool)
     (c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ i ih e pre1 pre0 =>
       b6
        (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a e i pre1 pre0) (inLt a e i pre1 pre0) (ble a.tt ls))
         (inFree a e i pre1 pre0)
         (beq a.tt ls))
        (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
      l2 [] 0 0)
     (b6 (inFree a [] i 0 0)
      (c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ l ih e pre1 pre0 =>
        b6
         (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 e l pre1 pre0) (inLtNE a2 e l pre1 pre0) (ble a2.tt ls))
         (ih (a2::e) (lor pre1 a2.s1) (lor pre0 a2.s0)))
       i [a] a.s1 a.s0))
     (beq a.tt ls))
   l2)
  (c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ i ih e pre1 pre0 =>
    b6 (inFree a e i pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def C5 (q m60 h e p ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E) (l2:c5):Bool :=
 let bOneG (l:Bool) (a b:E) (pm1 suf1:ℕ) (i j:List E) (f:c5) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let n:=lor pm1 suf1;
  let o:=lor n zs1;
   b6
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (let zs0:=land zlo zs1;
       let za0:=xor zs1 zs0;
        Bool.rec (motive:=fun _=>Bool)
         (g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          c4 j (e4 f) fun m=>c4 i m fun r=>k tt pz0 (nw::r))
         (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          c4 j (e4 f) fun m=>c4 i m fun r=>k tt pz0 (nw::r))
         l)
      (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 q tt ws) l))
     (beq o m60))
   (b6
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              c4 j (e4 f) fun m=>c4 i m fun r=>k tt pza (nw::a::r))
             (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              c4 j (e4 f) fun m=>c4 i m fun r=>k tt pza (nw::a::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 q tt ws) l))
           (y6 m60 zs0 zs1 za0 a i j f))
          (t7 m60 n zs0 za0 a.s0 a.a0))
       (beq (land pza h) h))
     (beq (lor o a.s1) m60))
   (b6
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              c4 j (e4 f) fun m=>c4 i m fun r=>k tt pzb (nw::b::r))
             (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              c4 j (e4 f) fun m=>c4 i m fun r=>k tt pzb (nw::b::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 q tt ws) l))
           (y6 m60 zs0 zs1 za0 b i j f))
          (t7 m60 n zs0 za0 b.s0 b.a0))
       (beq (land pzb h) h))
     (beq (lor o b.s1) m60))
    (Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      Bool.rec (motive:=fun _=>Bool) false
       (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
        Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (let za0:=xor zs1 zs0;
           Bool.rec (motive:=fun _=>Bool)
            (g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             c4 j (e4 f) fun m=>c4 i m fun r=>k tt pzab (nw::a::b::r))
            (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             c4 j (e4 f) fun m=>c4 i m fun r=>k tt pzab (nw::a::b::r))
            l)
          (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 q tt ws) l))
         (beq (land pzab h) h))
       (beq (lor p zs0) m60))
     (beq (lor p zs1) m60))))
 let s (a b:E) (pm1 suf1 _ _:ℕ) (i j:List E) (f:c5) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;
     let zhi:=land a.hi b.hi;
      bOneG false a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let t (a b:E) (pm1 suf1 _ _:ℕ) (i j:List E) (f:c5) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;
     let zhi:=lor a.hi b.hi;
      bOneG true a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 x7 ls s t l2
noncomputable def C4 (o m60 h e ls pz:ℕ) (k:ℕ->ℕ->List E->Bool) (ws:List E) (l2:c5):Bool :=
 let bOneG (l:Bool) (a b:E) (pm1 suf1 pm0 suf0:ℕ) (i j:List E) (f:c5) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let zs0:=land zlo zs1;
  let base0:=lor (lor pm0 suf0) zs0;
   b6
    (let n:=lor pm1 suf1;
     Bool.rec (motive:=fun _=>Bool) false
      (let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool)
           (g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            c4 j (e4 f) fun m=>c4 i m fun r=>k tt pz0 (nw::r))
           (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            c4 j (e4 f) fun m=>c4 i m fun r=>k tt pz0 (nw::r))
           l)
          (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 o tt ws) l))
         (E5 m60 zs0 zs1 za0 i j f))
        (b6 (beq (lor n zs0) m60) (beq (lor n za0) m60)))
      (beq (lor n zs1) m60))
   (b6
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           c4 j (e4 f) fun m=>c4 i m fun r=>k tt pza (nw::a::r))
          (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           c4 j (e4 f) fun m=>c4 i m fun r=>k tt pza (nw::a::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 o tt ws) l))
       (beq (land pza h) h))
     (beq (lor base0 a.s0) m60))
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           c4 j (e4 f) fun m=>c4 i m fun r=>k tt pzb (nw::b::r))
          (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           c4 j (e4 f) fun m=>c4 i m fun r=>k tt pzb (nw::b::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 o tt ws) l))
       (beq (land pzb h) h))
     (beq (lor base0 b.s0) m60)))
 let p (a b:E) (pm1 suf1 pm0 suf0:ℕ) (i j:List E) (f:c5) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let q (a b:E) (pm1 suf1 pm0 suf0:ℕ) (i j:List E) (f:c5) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 x7 ls p q l2
noncomputable def C6 (s m60 e h ls pz:ℕ) (chkS4:Bool) (i:ℕ->ℕ->List E->Bool) (ws:List E) (l2:c5):Bool :=
 let bOneG (o:Bool) (a b:E) (pm1 suf1:ℕ) (l n:List E) (f:c5) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let j:=lor (lor pm1 suf1) zs1;
   let mkC (k:E->List E->Bool):Bool :=
    Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool)
        (g1 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         c4 n (e4 f) fun m=>c4 l m fun r=>k nw r)
        (g2 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         c4 n (e4 f) fun m=>c4 l m fun r=>k nw r)
        o)
     (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 s tt ws) o)
   b6 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq j m60))
   (b6
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
     (beq (lor j a.s1) m60))
   (b6
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
     (beq (lor j b.s1) m60))
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false
      (mkC fun nw r =>
       Bool.rec (motive:=fun _=>Bool)
        (i tt pzab (nw::a::b::r))
        (Bool.rec (motive:=fun _=>Bool) false (i tt pzab (nw::a::b::r)) (o8 m60 (nw::a::b::r)))
        chkS4)
      (beq (land pzab e) e))))
 let p (a b:E) (pm1 suf1 _ _:ℕ) (l n:List E) (f:c5) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let q (a b:E) (pm1 suf1 _ _:ℕ) (l n:List E) (f:c5) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 x7 ls p q l2
noncomputable def F4 (k target m60 i f nk:ℕ)
  (h:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 let sz:=f5 ws;
  let e:=Nat.succ nk;
   b6 (q7 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (G0 ws fun j l0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool)
        (F1 k m60 i f e sz ls pz h ws l0 [] 0)
        (B8 k m60 i f ls pz h ws l0 [] 0)
        (beq sz (Nat.succ e)))
       (beq j m60))
     (ble sz (Nat.succ e)))
noncomputable def F8 (j target m60 i h nk:ℕ)
  (k next1:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 let sz:=f5 ws;
  let f:=Nat.succ nk;
   b6 (q7 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (G1 ws fun e l2 =>
         b6 (C6 j m60 i h ls pz (beq (Nat.succ (Nat.succ sz)) f) next1 ws l2)
           (x8 j m60 i e ls pz true k ws ws []))
        (G1 ws fun e l2 =>
         b6 (C5 j m60 i h e ls pz next1 ws l2)
           (x8 j m60 i e ls pz true k ws ws []))
        (beq (Nat.succ sz) f))
       (G1 ws fun e l2 =>
        b6 (C4 j m60 i h ls pz next1 ws l2)
          (x8 j m60 i e ls pz false k ws ws []))
       (beq sz f))
      (G0 ws fun e l0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (B8 j m60 i h ls pz k ws l0 [] 0)
        (beq e m60))
      (beq sz (Nat.succ f)))
     (ble sz (Nat.succ f)))
noncomputable def r6 (i target f m60 h:ℕ) :
  ℕ->(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool) :=
 let e:=shiftRight h 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
   (fun _ _ ws=>q7 target ws,fun _ _ ws=>q7 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
     (fun _ _ ws=>q9 false target f ws,fun _ _ ws=>q9 true target f ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
       (fun _ _ ws=>u9 false i target f ws,fun _ _ ws=>u9 true i target f ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List E->Bool)×(ℕ->ℕ->List E->Bool))
         (fun ih0 ih1 =>
          (F4 i target m60 h e (Nat.succ (Nat.succ k2)) ih0,
           F8 i target m60 h e (Nat.succ (Nat.succ k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i4 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List E):Bool :=
 if nb then (r6 h target e m60 f k).2 ls pz ws
 else (r6 h target e m60 f k).1 ls pz ws
theorem E3 (f target h m60 e k:ℕ) :
  r6 f target h m60 e (k+3) =
   (F4 f target m60 e (shiftRight e 5) (k+2)
    (r6 f target h m60 e (k+2)).1,
    F8 f target m60 e (shiftRight e 5) (k+2)
    (r6 f target h m60 e (k+2)).1
    (r6 f target h m60 e (k+2)).2):=by
 rfl
def x0 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List h9 :=
 if chkT then (if beq (a9 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if o8 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def i7 (l m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r k:List E) (h:Bool):List h9 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !g5 ls a.tt b.tt tt then [] else
 let pz0:=if h then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then j3 l tt ws else j2 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let j:=shiftRight f 5
 let znc:=xor j zc
 let zlo:=if h then lor a.lo b.lo else land a.lo b.lo
 let zhi:=if h then lor a.hi b.hi else land a.hi b.hi
 let zs1:=xor zlo zhi
 let zs0:=land zlo zs1
 let za0:=xor zs1 zs0
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=lor pmCut (a9 d k)
 let i:=lor other (if d then zs1 else zs0)
 (if ble (Nat.sub sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other zs0) m60||beq (lor other za0) m60))
  then x0 m60 false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (Nat.succ sz) e)||t7 m60 other zs0 za0 a.s0 a.a0)
  then x0 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (Nat.succ sz) e)||t7 m60 other zs0 za0 b.s0 b.a0)
  then x0 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if ble (Nat.succ sz) e&&beq (land pzab f) f
  then x0 m60 (d&&beq (Nat.succ sz) e) (d&&beq (Nat.succ (Nat.succ sz)) e) tt pzab (nw::a::b::r) else [])
def i8 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (j:List E) :
  List E->List E->ℕ->List h9
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=c7 d b
  let r:=f9 j k h
  i7 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  i7 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  i8 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def g7 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List h9
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=c7 d a
  i8 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  g7 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def y9 (i m60 e:ℕ) (f sz ls pz:ℕ) (ws:List E) (a:E) (h:ℕ) (r j:List E):List h9 :=
 let tt:=xor i a.tt
 if !x1 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !beq (land pz0 e) e then [] else
 if !q0 i tt ws then [] else
 let zlo:=xor m60 a.lo
 let zhi:=xor m60 a.hi
 let nw:E:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (a9 false j)) a.a0
 (if ble sz f&&beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble (Nat.succ sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def r0 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List h9
 | [],_,_=>[]
 | a::post,j,e =>
  y9 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  r0 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def j9 (h m60 f nk:ℕ) (p:Bool×h9):List (Bool×h9) :=
 let sz:=f5 p.2.ws
 let e:=Nat.succ nk
 if !p.1||beq sz (Nat.succ e) then
  if beq (a9 false p.2.ws) m60 then
   (g7 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g7 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (r0 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j5 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma j6 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E) (f:h9->Bool) :
  (x0 m60 chkT chkS ls pz c).any f =
   if chkT then (beq (a9 false c) m60&&f ⟨ls,pz,c⟩)
   else if chkS then (o8 m60 c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold x0;cases chkT <;> cases chkS <;> cases beq (a9 false c) m60 <;> cases o8 m60 c <;> simp
lemma D8 (nw a b:E) (f h e:List E) :
  a9 false (nw::a::b::f9 f h e) =
   lor (a4 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [f9,l4,l9,v9,K5,c7,c0,g4];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (a9 false f).testBit r <;> cases (a9 false h).testBit r <;> cases (a9 false e).testBit r <;> rfl
lemma v7 (nw a:E) (f h e:List E) :
  a9 false (nw::a::f9 f h e) =
   lor (lor (lor (lor (a4 f) (a4 h)) (a4 e)) nw.s0) a.s0:=by
 simp only [f9,l4,l9,v9,K5,c7,c0,g4];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (a9 false f).testBit r <;> cases (a9 false h).testBit r <;> cases (a9 false e).testBit r <;> rfl
theorem Iq (p m60 f e ls pz:ℕ) (m:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pm0:ℕ) (n o i:List E) :
  (Bool.rec (motive:=fun _=>Bool) false
   (B4 m60 f (shiftRight f 5) pz m ws a b pm0 (a4 i) n o (p0 i) (land a.tt b.tt))
   (g5 ls a.tt b.tt (land a.tt b.tt))) =
  (i7 p m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (f9 n o i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold B4 g1 i7 f9;simp only [Y,c0,j1,J8,l4,j6,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (Nat.succ e) e=false:=by
  cases h:ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases g5 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j2 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j5,j6]
       cases beq (lor (lor pm0 (a9 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
theorem Ix (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pm0:ℕ) (o p i:List E) :
  (Bool.rec (motive:=fun _=>Bool) false
   (B7 m m60 f (shiftRight f 5) pz n ws a b pm0 (a4 i) o p (p0 i) (lor a.tt b.tt))
   (g5 ls a.tt b.tt (lor a.tt b.tt))) =
  (i7 m m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (f9 o p i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold B7 g2 i7 f9;simp only [Y,c0,j1,J8,l4,j6,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (Nat.succ e) e=false:=by
  cases h:ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases g5 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j3 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j5,j6]
       cases beq (lor (lor pm0 (a9 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
theorem E4 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) :
  ∀ rem i pre0,
   B8 k m60 e (shiftRight e 5) ls pz h ws (p0 rem) i pre0 =
    (g7 k m60 e false f (Nat.succ f) ls pz ws rem i pre0).any (fun s=>h s.ls s.pz s.ws):=by
 have m:∀ a i rem l pm0,
   l7.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 j ih2 l pm0 =>
     b6 (c6 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (B4 m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (g5 ls a.tt b.tt tt))
     (b6 (c6 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (B7 k m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (g5 ls a.tt b.tt tt))
      (ih2 (b::l) (lor pm0 b.s0))))
    (p0 rem) l pm0 =
   (i8 k m60 e false f (Nat.succ f) ls pz ws a a.s0 i rem l pm0).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i rem;induction rem with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro l pm0
   change b6 (c6 (land a.tt b.tt) fun tt=>Bool.rec false (B4 m60 e (shiftRight e 5) pz h ws a b pm0 (a4 j) i l (p0 j) tt) (g5 ls a.tt b.tt tt))
    (b6 (c6 (lor a.tt b.tt) fun tt=>Bool.rec false (B7 k m60 e (shiftRight e 5) pz h ws a b pm0 (a4 j) i l (p0 j) tt) (g5 ls a.tt b.tt tt))
     _)=_
   rw [b9,b9,ih];simp only [i8,c7,ao];rw [Bool.or_assoc];congr 1
   . rw [Y];simpa only [f9,List.append_assoc] using Iq k m60 e f ls pz h ws a b pm0 i l j
   . congr 1;rw [Y];simpa only [f9,List.append_assoc] using Ix k m60 e f ls pz h ws a b pm0 i l j
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro i pre0
  conv_lhs=>unfold B8
  change b6 _ (B8 k m60 e (shiftRight e 5) ls pz h ws (p0 n) (a::i) (lor pre0 a.s0))=_;rw [b9,ih];simp only [g7,c7,ao];congr 1;exact m a i n [] pre0
theorem T8 (j m60 e f sz ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (r:sz <= f) :
  ∀ rem k pre0,
   F1 j m60 e (shiftRight e 5) f sz ls pz m ws (p0 rem) k pre0 =
    (g7 j m60 e false f sz ls pz ws rem k pre0).any (fun s=>m s.ls s.pz s.ws):=by
 have q:ble (Nat.sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1 <= f;omega);have p:ble sz f=true:=Nat.ble_eq.mpr r
 have o:∀ (i:Bool) (a b:E) (pm0:ℕ) (k l h:List E),
   (Bool.rec (motive:=fun _=>Bool) false
    (c6 (Nat.sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (c6 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       c6 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        z3 j m60 e (shiftRight e 5) f sz pz m ws i a b pm0 (a4 h) k l (p0 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (g5 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (i7 j m60 e false f sz ls pz ws a b a.s0 b.s0 pm0 (f9 k l h) h i).any (fun s=>m s.ls s.pz s.ws):=by
  intro i a b pm0 k l h;unfold z3 g1 g2 i7 f9
  simp only [Y,c0,j1,b9,J8,l4,q,p,
   aj,ai,ah,ak,al,an]
  cases i <;> simp only [↓reduceIte,ac]
  . cases g5 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j2 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j5,j6,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases g5 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j3 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j5,j6,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro k pre0
  conv_lhs=>unfold F1
  change b6 _ (F1 j m60 e (shiftRight e 5) f sz ls pz m ws (p0 n) (a::k) (lor pre0 a.s0))=_;rw [b9,ih];simp only [g7,c7,ao];congr 1;clear ih
  have t:∀ rem2 l pm0,
    l7.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 l pm0 =>
      b6
       (c6 (land a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (c6 (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (c6 (land a.lo b.lo) fun zlo=>c6 (land a.hi b.hi) fun zhi =>
            z3 j m60 e (shiftRight e 5) f sz pz m ws false a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g5 ls a.tt b.tt tt))
      (b6
       (c6 (lor a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (c6 (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (c6 (lor a.lo b.lo) fun zlo=>c6 (lor a.hi b.hi) fun zhi =>
            z3 j m60 e (shiftRight e 5) f sz pz m ws true a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g5 ls a.tt b.tt tt))
       (ih2 (b::l) (lor pm0 b.s0))))
     (p0 rem2) l pm0 =
    (i8 j m60 e false f sz ls pz ws a a.s0 k rem2 l pm0).any (fun s=>m s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro l pm0;change b6 (c6 (land a.tt b.tt) _) (b6 (c6 (lor a.tt b.tt) _) _)=_;rw [b9,b9,ih2];simp only [i8,c7,ao,List.append_assoc];congr 1
    . rw [Y];have hF:=o false a b pm0 k l h;simp only [ac,↓reduceIte,f9,List.append_assoc] at hF;exact hF
    . congr 1;rw [Y];have hT:=o true a b pm0 k l h;simp only [ac,↓reduceIte,f9,List.append_assoc] at hT;exact hT
  exact t n [] pre0
theorem K8 (j m60 e k f sz ls pz:ℕ) (allowKeep:Bool)
  (l:ℕ->ℕ->List E->Bool) (ws:List E)
  (r:sz <= f) (t:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem i,
   x8 j m60 e k ls pz allowKeep l ws rem i=true ->
    (r0 j m60 e f sz ls pz ws rem i (a4 i)).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have o:ble sz f=true:=Nat.ble_eq.mpr r;intro rem;induction rem with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro i h;change b6 _ (x8 j m60 e k ls pz allowKeep l ws m (a::i))=true at h;rw [b9,ad] at h;simp only [r0,ao,ad];rcases h with h1 | h2
  . left;unfold y9;simp only [Y,c0,j1,b9,l4] at h1
    by_cases hw:beq (lor k a.s1) m60=true
    . simp only [hw,↓reduceIte,Y,c0] at h1
      by_cases hp:x1 ls a.tt (xor j a.tt)=true
      . simp only [hp,↓reduceIte,Y,c0] at h1
        by_cases hg:beq (land (Nat.sub pz a.c) e) e=true
        . simp only [hg,↓reduceIte,Y,c0] at h1
          by_cases hf:q0 j (xor j a.tt) ws=true
          . simp only [hf,↓reduceIte,Y,c0,j1,b9,l4,ad] at h1
            simp only [hp,hg,hf,ag,ac,↓reduceIte,ao,
             j5,List.any_cons,List.any_nil,Bool.or_false,o,ai,
             <- t,l4,ad]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (a9 false i) (a9 false m)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact ae.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:allowKeep=true
              . simp only [ha,↓reduceIte,Y,c0] at hk
                by_cases n:beq (land (Nat.sub (Nat.sub pz a.c) a.c) e) e=true
                . simp only [n,↓reduceIte,Y,c0] at hk
                  by_cases p:beq (lor (lor (lor (a9 false i) (a9 false m)) a.a0) a.s0) m60=true
                  . simp only [p,↓reduceIte] at hk;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨ha,n⟩,p⟩,hk⟩
                  . simp only [p,↓reduceIte] at hk;cases hk
                . simp only [n,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have q:a4 (a::i)=lor (a4 i) a.s0:=by
     change a.s0|||a4 i=a4 i|||a.s0;exact Nat.or_comm _ _
    rw [<- q];exact ih (a::i) h2
noncomputable abbrev H8 (h j:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c5->ℕ->Bool) (a:E) (i:List E) (l:c5) (e:List E) (pm1 pm0:ℕ):Bool :=
 c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b6 (c6 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt)
   (b6 (c6 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Q2 (ls:ℕ) (j h:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c5->ℕ->Bool) (a:E) (i:List E) (l:c5) (e:List E) (pm1 pm0:ℕ):Bool :=
 c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b6 (Bool.rec (motive:=fun _=>Bool)
    (c6 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
    (b6 (c6 (land a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (c6 (lor a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt))
    (beq b.tt ls)) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev Q1 (ls:ℕ) (h j:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c5->ℕ->Bool) (a:E) (i:List E) (l:c5) (e:List E) (pm1 pm0:ℕ):Bool :=
 c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b6 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (c6 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
    (c6 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt) (beq b.tt ls))
   (b6 (c6 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev O1 (ls:ℕ) (h:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c5->ℕ->Bool) (a:E) (i:List E) (l:c5) (e:List E) (pm1 pm0:ℕ):Bool :=
 c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b6 (c6 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
   (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev O0 (ls:ℕ) (h j:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c5->ℕ->Bool) (a:E) (i:List E) (l:c5) (e:List E) (pm1 pm0:ℕ):Bool :=
 c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b6 (Bool.rec (motive:=fun _=>Bool) (c6 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
   (b6 (c6 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Cq (f i:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c5->ℕ->Bool) (l:c5) (e:List E) (pre1 pre0:ℕ):Bool :=
 c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih e pre1 pre0=>b6 (H8 f i a e h [] pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0))) l e pre1 pre0
noncomputable abbrev Cr (ls:ℕ) (e i:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c5->ℕ->Bool) (l:c5) (f:List E) (pre1 pre0:ℕ):Bool :=
 c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih f pre1 pre0 =>
   b6 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (Q1 ls e i a f h [] pre1 pre0) (Q2 ls e i a f h [] pre1 pre0) (ble a.tt ls))
    (H8 e i a f h [] pre1 pre0) (beq a.tt ls)) (ih (a::f) (lor pre1 a.s1) (lor pre0 a.s0))) l f pre1 pre0
noncomputable abbrev Cs (ls:ℕ) (i h:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c5->ℕ->Bool) (l:c5) (f:List E) (pre1 pre0:ℕ):Bool :=
 c5.rec (motive:=fun _=>List E->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ e ih f pre1 pre0 =>
   b6 (Bool.rec (motive:=fun _=>Bool) (O0 ls i h a2 f e [] pre1 pre0) (O1 ls h a2 f e [] pre1 pre0) (ble a2.tt ls))
   (ih (a2::f) (lor pre1 a2.s1) (lor pre0 a2.s0))) l f pre1 pre0
theorem K7 (z m60 p l sz ls pz:ℕ) (t:ℕ->ℕ->List E->Bool) (ws:List E)
  (q v:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c5->ℕ->Bool)
  (z2:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   g5 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (Z e) (Z f)) (Z i) (lor (a4 e) (a4 f)) (a4 i) e f (c8 i) (land a.tt b.tt)=true ->
   (i7 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (Z e) (Z f)) (f9 e f i) i false).any (fun s=>t s.ls s.pz s.ws)=true)
  (zg:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   g5 ls a.tt b.tt (lor a.tt b.tt)=true ->
   v a b (lor (Z e) (Z f)) (Z i) (lor (a4 e) (a4 f)) (a4 i) e f (c8 i) (lor a.tt b.tt)=true ->
   (i7 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (Z e) (Z f)) (f9 e f i) i true).any (fun s=>t s.ls s.pz s.ws)=true) :
  x7 ls q v (c8 ws)=true ->
   (g7 z m60 p true l sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have n:∀ (x:E) (xs:List E),lor (Z xs) x.s1=Z (x::xs):=fun x xs=>by
  change Z xs|||x.s1=x.s1|||Z xs;exact Nat.or_comm _ _
 have u:∀ (x:E) (xs:List E),lor (a4 xs) x.s0=a4 (x::xs):=fun x xs=>by
  change a4 xs|||x.s0=x.s0|||a4 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List E) (b:E),lor (lor (Z e) (Z f)) b.s1=lor (Z e) (Z (b::f)):=fun e f b=>by
  change (Z e|||Z f)|||b.s1=Z e|||(b.s1|||Z f);rw [Nat.or_assoc,Nat.or_comm (Z f) b.s1]
 have r:∀ (e f:List E) (b:E),lor (lor (a4 e) (a4 f)) b.s0=lor (a4 e) (a4 (b::f)):=fun e f b=>by
  change (a4 e|||a4 f)|||b.s0=a4 e|||(b.s0|||a4 f);rw [Nat.or_assoc,Nat.or_comm (a4 f) b.s0]
 have j:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zs;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt zs);rw [this] at h;cases h
 unfold x7;dsimp only
 have ze:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (ls=0\/a.tt=ls) ->
   H8 q v a e (c8 rem) f (lor (Z e) (Z f)) (lor (a4 e) (a4 f))=true ->
   (i8 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (Z e) (Z f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zm h
   change b6 (c6 (land a.tt b.tt) fun tt=>q a b (lor (Z e) (Z f)) (Z i) (lor (a4 e) (a4 f)) (a4 i) e f (c8 i) tt)
    (b6 (c6 (lor a.tt b.tt) fun tt=>v a b (lor (Z e) (Z f)) (Z i) (lor (a4 e) (a4 f)) (a4 i) e f (c8 i) tt) _)=true at h
   rw [b9,b9,Y,Y,ad,ad] at h;simp only [i8,c7,c0,ao,ad];rcases h with h1 | h2 | h3
   . left;left;exact z2 a b e f i m (m3 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zg a b e f i m (m3 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zm h3
 have zt:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   Q2 ls q v a e (c8 rem) f (lor (Z e) (Z f)) (lor (a4 e) (a4 f))=true ->
   (i8 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (Z e) (Z f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change b6 _ _=true at h;rw [b9,ad] at h;simp only [i8,c7,c0,ao,ad];rcases h with h1 | h2
   . simp only [b9,Y,c0] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,Y,ad] at h1;have zq:b.tt=ls:=Nat.beq_eq.mp zb;rcases h1 with ha1 | ho1
       . left;left;exact z2 a b e f i m (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ha1
       . left;right;exact zg a b e f i m (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ho1
     . simp only [zb,ac,↓reduceIte,Y,c0] at h1
       cases o:ble (lor a.tt b.tt) ls
       . simp only [o,ac,↓reduceIte,Y,c0] at h1;left;right;exact zg a b e f i m (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
       . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zu:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   Q1 ls q v a e (c8 rem) f (lor (Z e) (Z f)) (lor (a4 e) (a4 f))=true ->
   (i8 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (Z e) (Z f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change b6 _ (b6 _ _)=true at h;rw [b9,b9,ad,ad] at h;simp only [i8,c7,c0,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [b9,Y,c0] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,Y] at h1;exact z2 a b e f i m (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp zb))))) h1
     . simp only [zb,ac,↓reduceIte,Y,c0] at h1
       cases zj:ble b.tt ls
       . simp only [zj,ac,↓reduceIte] at h1
         cases zc:ble (land a.tt b.tt) ls
         . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
         . simp only [zc,↓reduceIte] at h1;cases h1
       . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [Y] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (K3 a.tt b.tt);exact zg a b e f i m (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zi h3
 have zo:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   O1 ls v a e (c8 rem) f (lor (Z e) (Z f)) (lor (a4 e) (a4 f))=true ->
   (i8 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (Z e) (Z f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change b6 _ _=true at h;rw [b9,ad] at h;simp only [i8,c7,c0,ao,ad];rcases h with h1 | h2
   . simp only [b9,Y,c0] at h1
     cases o:ble (lor a.tt b.tt) ls
     . simp only [o,ac,↓reduceIte,Y,c0] at h1;left;right;exact zg a b e f i m (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
     . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zp:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   O0 ls q v a e (c8 rem) f (lor (Z e) (Z f)) (lor (a4 e) (a4 f))=true ->
   (i8 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (Z e) (Z f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change b6 _ (b6 _ _)=true at h;rw [b9,b9,ad,ad] at h;simp only [i8,c7,c0,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [b9,Y,c0] at h1
     cases zj:ble b.tt ls
     . simp only [zj,ac,↓reduceIte,Y,c0] at h1
       cases zc:ble (land a.tt b.tt) ls
       . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
       . simp only [zc,↓reduceIte] at h1;cases h1
     . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [Y] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (K3 a.tt b.tt);exact zg a b e f i m (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zi h3
 have zf:∀ rem e,
   ws=e.reverse++rem ->
   ls=0 ->
   Cq q v (c8 rem) e (Z e) (a4 e)=true ->
   (g7 z m60 p true l sz ls pz ws rem e (Z e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a z0 ih =>
   intro e m zm h;change b6 _ _=true at h;rw [b9,ad] at h;simp only [g7,c7,c0,ao,ad];rcases h with h1 | h2
   . left;have za:Z e=lor (Z e) (Z []):=by change Z e=Z e|||0;simp
     have zl:a4 e=lor (a4 e) (a4 []):=by change a4 e=a4 e|||0;simp
     rw [za,zl] at h1;rw [za];exact ze a e z0 [] (by simpa using m) (Or.inl zm) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using m) zm h2
 have zk:∀ rem e,
   ws=e.reverse++rem ->
   Cr ls q v (c8 rem) e (Z e) (a4 e)=true ->
   (g7 z m60 p true l sz ls pz ws rem e (Z e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a z0 ih =>
   intro e m h;change b6 _ _=true at h;rw [b9,ad] at h;simp only [g7,c7,c0,ao,ad];rcases h with h1 | h2
   . left;have za:Z e=lor (Z e) (Z []):=by change Z e=Z e|||0;simp
     have zl:a4 e=lor (a4 e) (a4 []):=by change a4 e=a4 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [c0] at h1
     by_cases zd:beq a.tt ls=true
     . simp only [zd,↓reduceIte] at h1;exact ze a e z0 [] (by simpa using m) (Or.inr (Nat.beq_eq.mp zd)) h1
     . simp only [zd,ac,↓reduceIte] at h1;rw [c0] at h1
       cases o:ble a.tt ls
       . simp only [o,ac,↓reduceIte] at h1;exact zu a e z0 [] (by simpa using m) (j _ _ o) h1
       . simp only [o,↓reduceIte] at h1;exact zt a e z0 [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   Cs ls q v (c8 rem) e (Z e) (a4 e)=true ->
   (g7 z m60 p true l sz ls pz ws rem e (Z e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a2 zh ih =>
   intro e m h;change b6 _ _=true at h;rw [b9,ad] at h;simp only [g7,c7,c0,ao,ad];rcases h with h1 | h2
   . left;have za:Z e=lor (Z e) (Z []):=by change Z e=Z e|||0;simp
     have zl:a4 e=lor (a4 e) (a4 []):=by change a4 e=a4 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [c0] at h1
     cases o:ble a2.tt ls
     . simp only [o,ac,↓reduceIte] at h1;exact zp a2 e zh [] (by simpa using m) (j _ _ o) h1
     . simp only [o,↓reduceIte] at h1;exact zo a2 e zh [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 intro h;rw [c0] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zf ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,ac,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z0 =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [c0] at h
    by_cases zd:beq a.tt ls=true
    . simp only [zd,↓reduceIte] at h;rw [b9,ad] at h;simp only [g7,c7,c0,ao,ad];rcases h with h1 | h2
      . left;exact ze a [] z0 [] rfl (Or.inr (Nat.beq_eq.mp zd)) h1
      . right;have zv:Z [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zw:a4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zr:lor 0 a.s1=Z [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zv,<- zw] at h2;rw [zr];exact zn z0 [a] rfl h2
    . simp only [zd,ac,↓reduceIte] at h;exact zk (a::z0) [] rfl h
theorem J3 (z1 m60 q m sz ls pz:ℕ) (v:ℕ->ℕ->List E->Bool) (ws:List E)
  (zz:(ws.map E.tt).Nodup)
  (r z0:E->E->ℕ->ℕ->ℕ->ℕ->List E->List E->c5->ℕ->Bool)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (i7 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (Z e) (Z f)) (f9 e f i) i false).any (fun s=>v s.ls s.pz s.ws)=true ->
   g5 ls a.tt b.tt (land a.tt b.tt)=true /\
   r a b (lor (Z e) (Z f)) (Z i) (lor (a4 e) (a4 f)) (a4 i) e f (c8 i) (land a.tt b.tt)=true)
  (zs:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (i7 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (Z e) (Z f)) (f9 e f i) i true).any (fun s=>v s.ls s.pz s.ws)=true ->
   g5 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z0 a b (lor (Z e) (Z f)) (Z i) (lor (a4 e) (a4 f)) (a4 i) e f (c8 i) (lor a.tt b.tt)=true) :
  (g7 z1 m60 q true m sz ls pz ws ws [] 0).any (fun s=>v s.ls s.pz s.ws)=true ->
   x7 ls r z0 (c8 ws)=true:=by
 have o:∀ (x:E) (xs:List E),lor (Z xs) x.s1=Z (x::xs):=fun x xs=>by
  change Z xs|||x.s1=x.s1|||Z xs;exact Nat.or_comm _ _
 have z:∀ (x:E) (xs:List E),lor (a4 xs) x.s0=a4 (x::xs):=fun x xs=>by
  change a4 xs|||x.s0=x.s0|||a4 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List E) (b:E),lor (lor (Z e) (Z f)) b.s1=lor (Z e) (Z (b::f)):=fun e f b=>by
  change (Z e|||Z f)|||b.s1=Z e|||(b.s1|||Z f);rw [Nat.or_assoc,Nat.or_comm (Z f) b.s1]
 have t:∀ (e f:List E) (b:E),lor (lor (a4 e) (a4 f)) b.s0=lor (a4 e) (a4 (b::f)):=fun e f b=>by
  change (a4 e|||a4 f)|||b.s0=a4 e|||(b.s0|||a4 f);rw [Nat.or_assoc,Nat.or_comm (a4 f) b.s0]
 have j:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold x7;dsimp only
 have zm:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (i8 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (Z e) (Z f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   H8 r z0 a e (c8 rem) f (lor (Z e) (Z f)) (lor (a4 e) (a4 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;simp only [i8,c7,c0,ao,ad] at h
   change b6 (c6 (land a.tt b.tt) fun tt=>r a b (lor (Z e) (Z f)) (Z i) (lor (a4 e) (a4 f)) (a4 i) e f (c8 i) tt)
    (b6 (c6 (lor a.tt b.tt) fun tt=>z0 a b (lor (Z e) (Z f)) (Z i) (lor (a4 e) (a4 f)) (a4 i) e f (c8 i) tt) _)=true
   rw [b9,b9,Y,Y,ad,ad];rcases h with (h1 | h2) | h3
   . left;exact (zh a b e f i n h1).2
   . right;left;simpa only [Y] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) h3
 have qb:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls ->
   (i8 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (Z e) (Z f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Q2 ls r z0 a e (c8 rem) f (lor (Z e) (Z f)) (lor (a4 e) (a4 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg h;simp only [i8,c7,c0,ao,ad] at h;change b6 _ _=true;rw [b9,ad];rcases h with (h1 | h2) | h3
   . left;simp only [b9,Y,c0];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m3 _ _ _ _).mp z2;have zo:land a.tt b.tt <= ls:=le_trans (K0 a.tt b.tt) zg;have qa:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact h | omega
     simp only [Nat.beq_eq.mpr qa,↓reduceIte,ac,ad,Y,zb,true_or,or_true]
   . left;simp only [b9,Y,c0];have ⟨z2,zb⟩:=zs a b e f i n h2
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,Y,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m3 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       simp only [zk,j _ _ zd,↓reduceIte,ac,ad,Y,c0,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p zg h3
 have qc:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls ->
   (i8 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (Z e) (Z f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Q1 ls r z0 a e (c8 rem) f (lor (Z e) (Z f)) (lor (a4 e) (a4 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p h;simp only [i8,c7,c0,ao,ad] at h;change b6 _ (b6 _ _)=true;rw [b9,b9,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [b9,Y,c0];have ⟨z2,zb⟩:=zh a b e f i n h1
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,Y,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m3 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       have zp:ls < b.tt:=lt_of_lt_of_le zd (S8 a.tt b.tt);simp only [zk,j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,Y,c0,zb,true_or,or_true]
   . right;left;simpa only [Y] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p h3
 have zw:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls->(∀ b ∈ rem,b.tt≠ls) ->
   (i8 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (Z e) (Z f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   O1 ls z0 a e (c8 rem) f (lor (Z e) (Z f)) (lor (a4 e) (a4 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg zf h;have za:b.tt≠ls:=zf b (by simp);simp only [i8,c7,c0,ao,ad] at h;change b6 _ _=true;rw [b9,ad];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(m3 _ _ _ _).mp (zh a b e f i n h1).1;have zo:land a.tt b.tt <= ls:=le_trans (K0 a.tt b.tt) zg;rcases hpor' with h | h | h | h <;> first | exact l h | exact p h | exact za h | omega
   . left;simp only [b9,Y,c0];have ⟨z2,zb⟩:=zs a b e f i n h2;have hpor':=(m3 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     simp only [j _ _ zd,↓reduceIte,ac,ad,Y,c0,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p zg (fun x hx=>zf x (by simp [hx])) h3
 have zx:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->(∀ b ∈ rem,b.tt≠ls) ->
   (i8 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (Z e) (Z f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   O0 ls r z0 a e (c8 rem) f (lor (Z e) (Z f)) (lor (a4 e) (a4 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zf h;have za:b.tt≠ls:=zf b (by simp);simp only [i8,c7,c0,ao,ad] at h;change b6 _ (b6 _ _)=true;rw [b9,b9,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [b9,Y,c0];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m3 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     have zp:ls < b.tt:=lt_of_lt_of_le zd (S8 a.tt b.tt);simp only [j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,Y,c0,zb,true_or,or_true]
   . right;left;simpa only [Y] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p (fun x hx=>zf x (by simp [hx])) h3
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   (g7 z1 m60 q true m sz ls pz ws rem e (Z e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Cq r z0 (c8 rem) e (Z e) (a4 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a u ih =>
   intro e n h;simp only [g7,c7,c0,ao,ad] at h;change b6 _ _=true;rw [b9,ad];rcases h with h1 | h2
   . left;have zi:Z e=lor (Z e) (Z []):=by change Z e=Z e|||0;simp
     have zt:a4 e=lor (a4 e) (a4 []):=by change a4 e=a4 e|||0;simp
     rw [zi] at h1;rw [zi,zt];exact zm a e u [] (by simpa using n) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using n) h2
 have zr:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0 ->
   (g7 z1 m60 q true m sz ls pz ws rem e (Z e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Cr ls r z0 (c8 rem) e (Z e) (a4 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a u ih =>
   intro e n l h;simp only [g7,c7,c0,ao,ad] at h;change b6 _ _=true;rw [b9,ad];rcases h with h1 | h2
   . left;have zi:Z e=lor (Z e) (Z []):=by change Z e=Z e|||0;simp
     have zt:a4 e=lor (a4 e) (a4 []):=by change a4 e=a4 e|||0;simp
     rw [zi] at h1;rw [zi,zt];rw [c0]
     by_cases zl:beq a.tt ls=true
     . simp only [zl,↓reduceIte];exact zm a e u [] (by simpa using n) h1
     . simp only [zl,ac,↓reduceIte];have p:a.tt≠ls:=fun he=>zl (Nat.beq_eq.mpr he)
       cases zc:ble a.tt ls
       . simp only [zc,ac,↓reduceIte];exact qc a e u [] (by simpa using n) l p h1
       . simp only [zc,↓reduceIte];exact qb a e u [] (by simpa using n) l p (Nat.ble_eq.mp zc) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using n) l h2
 have zu:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0->(∀ x ∈ rem,x.tt≠ls) ->
   (g7 z1 m60 q true m sz ls pz ws rem e (Z e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Cs ls r z0 (c8 rem) e (Z e) (a4 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zj ih =>
   intro e n l zf h;have zq:a2.tt≠ls:=zf a2 (by simp);have ze:∀ x ∈ zj,x.tt≠ls:=fun x hx=>zf x (by simp [hx]);simp only [g7,c7,c0,ao,ad] at h;change b6 _ _=true;rw [b9,ad];rcases h with h1 | h2
   . left;have zi:Z e=lor (Z e) (Z []):=by change Z e=Z e|||0;simp
     have zt:a4 e=lor (a4 e) (a4 []):=by change a4 e=a4 e|||0;simp
     rw [zi] at h1;rw [zi,zt]
     cases zc:ble a2.tt ls
     . simp only [zc,ac,↓reduceIte];exact zx a2 e zj [] (by simpa using n) l zq ze h1
     . simp only [zc,↓reduceIte];exact zw a2 e zj [] (by simpa using n) l zq (Nat.ble_eq.mp zc) ze h1
   . right;rw [o] at h2;rw [o,z];exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using n) l ze h2
 intro h;rw [c0]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zn ws [] rfl h
 . simp only [h0,ac,↓reduceIte];have l:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a u =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [c0]
    by_cases zl:beq a.tt ls=true
    . simp only [zl,↓reduceIte];rw [b9,ad];simp only [g7,c7,c0,ao,ad] at h;rcases h with h1 | h2
      . left;exact zm a [] u [] rfl h1
      . right;have qd:Z [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have qe:a4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zy:lor 0 a.s1=Z [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zv:a.tt ∉ u.map E.tt:=(List.nodup_cons.mp zz).1
        have ze:∀ x ∈ u,x.tt≠ls:=fun x hx he =>
         zv (List.mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp zl).symm⟩)
        rw [zy] at h2;rw [<- qd,<- qe];exact zu u [a] rfl l ze h2
    . simp only [zl,ac,↓reduceIte];exact zr (a::u) [] rfl l h
abbrev f0 (guard:ℕ) (isOr:Bool) (a b:E):E :=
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
noncomputable abbrev w5 (o m60 e pz:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E) (f:Bool) (a b:E) (j k h:List E):Bool :=
 c6 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (c6 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    c6 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    c6 (xor zlo zhi) fun zs1 =>
    c6 (lor (lor (Z j) (Z k)) (Z h)) fun l =>
    c6 (lor l zs1) fun n =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     b6 (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (c6 (land zlo zs1) fun zs0=>c6 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 k (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pz0 (nw::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 k (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 o tt ws) f)) (beq n m60))
     (b6 (Bool.rec (motive:=fun _=>Bool) false (c6 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (c6 (land zlo zs1) fun zs0=>c6 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 k (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pza (nw::a::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 k (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 o tt ws) f)) (y6 m60 zs0 zs1 za0 a j k (c8 h))) (t7 m60 l zs0 za0 a.s0 a.a0)) (beq (land pza e) e)) (beq (lor n a.s1) m60))
     (b6 (Bool.rec (motive:=fun _=>Bool) false (c6 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (c6 (land zlo zs1) fun zs0=>c6 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 k (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pzb (nw::b::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 k (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 o tt ws) f)) (y6 m60 zs0 zs1 za0 b j k (c8 h))) (t7 m60 l zs0 za0 b.s0 b.a0)) (beq (land pzb e) e)) (beq (lor n b.s1) m60))
      (Bool.rec (motive:=fun _=>Bool) false (c6 (land zlo zs1) fun zs0=>Bool.rec (motive:=fun _=>Bool) false (c6 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (c6 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 k (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pzab (nw::a::b::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 k (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pzab (nw::a::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 o tt ws) f)) (beq (land pzab e) e)) (beq (lor (a4 ws) zs0) m60)) (beq (lor (a4 ws) zs1) m60)))))
   (beq (land pz0 e) e)
noncomputable abbrev w4 (n m60 e pz:ℕ) (i:ℕ->ℕ->List E->Bool) (ws:List E) (f:Bool) (a b:E) (j l h:List E):Bool :=
 c6 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (c6 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    c6 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    c6 (xor zlo zhi) fun zs1 =>
    c6 (land zlo zs1) fun zs0 =>
    c6 (lor (lor (lor (a4 j) (a4 l)) (a4 h)) zs0) fun base0 =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     b6 (c6 (lor (lor (Z j) (Z l)) (Z h)) fun k=>Bool.rec (motive:=fun _=>Bool) false (c6 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 l (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pz0 (nw::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 l (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 n tt ws) f)) (E5 m60 zs0 zs1 za0 j l (c8 h))) (b6 (beq (lor k zs0) m60) (beq (lor k za0) m60))) (beq (lor k zs1) m60))
     (b6 (Bool.rec (motive:=fun _=>Bool) false (c6 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (c6 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 l (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pza (nw::a::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 l (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 n tt ws) f)) (beq (land pza e) e)) (beq (lor base0 a.s0) m60))
      (Bool.rec (motive:=fun _=>Bool) false (c6 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (c6 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 l (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pzb (nw::b::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 l (e4 (c8 h)) fun m=>c4 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 n tt ws) f)) (beq (land pzb e) e)) (beq (lor base0 b.s0) m60))))
   (beq (land pz0 e) e)
noncomputable abbrev w6 (p m60 e l sz pz:ℕ) (h:ℕ->ℕ->List E->Bool) (ws:List E) (f:Bool) (a b:E) (n o j:List E):Bool :=
 c6 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (c6 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    c6 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    c6 (xor zlo zhi) fun zs1 =>
    c6 (lor (lor (lor (Z n) (Z o)) (Z j)) zs1) fun i =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:E->List E->Bool):Bool :=
      Bool.rec (motive:=fun _=>Bool) false (c6 (land zlo zs1) fun zs0=>c6 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 o (e4 (c8 j)) fun m=>c4 n m fun r=>k nw r) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>c4 o (e4 (c8 j)) fun m=>c4 n m fun r=>k nw r) f) (Bool.rec (motive:=fun _=>Bool) (j2 tt ws) (j3 p tt ws) f)
     b6 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (beq i m60))
     (b6 (Bool.rec (motive:=fun _=>Bool) false (c6 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e)) (beq (lor i a.s1) m60))
     (b6 (Bool.rec (motive:=fun _=>Bool) false (c6 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e)) (beq (lor i b.s1) m60))
      (c6 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Bool.rec (motive:=fun _=>Bool) (h tt pzab (nw::a::b::r)) (Bool.rec (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (o8 m60 (nw::a::b::r))) (beq (Nat.succ (Nat.succ sz)) l)) (beq (land pzab e) e)))))
   (beq (land pz0 e) e)
theorem Lt (o m60 f e sz ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (zc:Nat.succ sz=e) :
  C5 o m60 f (shiftRight f 5) (a4 ws) ls pz m ws (c8 ws)=true ->
   (g7 o m60 f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have x:ble sz e=true:=Nat.ble_eq.mpr (by omega);have v:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z1:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have z0:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zc;have z:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have t:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g5 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   w5 o m60 f pz m ws n a b j k i=true ->
   (i7 o m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (Z j) (Z k)) (f9 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i q l h
  cases n <;> (
   simp only [w5,ac,↓reduceIte] at l h;rw [Y] at h;obtain ⟨zd,h⟩:=f3 h;rw [Y,Y,Y,Y,Y,b9,b9,b9,ad,ad,ad] at h;unfold i7
   simp only [ac,↓reduceIte,l,zd,ag,y,x,v,z1,z0,z,
    ah,ai,aj,ak,al,an,
    j8,ao,j5,j6,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f3 h1;obtain ⟨hf,h1⟩:=f3 h1;simp only [j8] at hb;rw [Y,Y] at h1
     (first | unfold g1 at h1 | unfold g2 at h1)
     simp only [Y,j1,i2] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j5,j6,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f3 h2;simp only [j8] at hb;rw [Y] at h2;obtain ⟨zb,h2⟩:=f3 h2;rw [Y,Y] at h2;obtain ⟨r,h2⟩:=f3 h2;simp only [j8] at r;obtain ⟨p,h2⟩:=f3 h2;obtain ⟨hf,h2⟩:=f3 h2
     (first | unfold g1 at h2 | unfold g2 at h2);simp only [Y,j1,i2] at h2
     simp only [hf,ag,ac,↓reduceIte,ao,j5,j6,ad]
     first
     | (have hd:=v5 m60 (f0 f false a b) a j k (c8 i);simp only [f0,ac,↓reduceIte,i2] at hd;rw [hd] at p)
     | (have hd:=v5 m60 (f0 f true a b) a j k (c8 i);simp only [f0,ac,↓reduceIte,i2] at hd;rw [hd] at p)
     left;left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨zb,hb⟩,r⟩,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f3 h3;simp only [j8] at hb;rw [Y] at h3;obtain ⟨za,h3⟩:=f3 h3;rw [Y,Y] at h3;obtain ⟨r,h3⟩:=f3 h3;simp only [j8] at r;obtain ⟨p,h3⟩:=f3 h3;obtain ⟨hf,h3⟩:=f3 h3
     (first | unfold g1 at h3 | unfold g2 at h3);simp only [Y,j1,i2] at h3
     simp only [hf,ag,ac,↓reduceIte,ao,j5,j6,ad]
     first
     | (have hd:=v5 m60 (f0 f false a b) b j k (c8 i);simp only [f0,ac,↓reduceIte,i2] at hd;rw [hd] at p)
     | (have hd:=v5 m60 (f0 f true a b) b j k (c8 i);simp only [f0,ac,↓reduceIte,i2] at hd;rw [hd] at p)
     left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨za,hb⟩,r⟩,ae.mpr ⟨p,h3⟩⟩
   . obtain ⟨_,h4⟩:=f3 h4;rw [Y] at h4;obtain ⟨z2,h4⟩:=f3 h4;rw [Y] at h4;obtain ⟨u,h4⟩:=f3 h4;obtain ⟨hf,h4⟩:=f3 h4;rw [Y] at h4;(first | unfold g1 at h4 | unfold g2 at h4);simp only [Y,j1,i2] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j5,j6,ad]
     first
     | (have hc:=(D8 (f0 f false a b) a b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     | (have hc:=(D8 (f0 f true a b) a b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     right;exact ae.mpr ⟨u,ae.mpr ⟨z2,h4⟩⟩)
 unfold C5
 exact K7 o m60 f e sz ls pz m ws _ _
  (fun a b j k i q l h=>t false a b j k i q l (by simpa only [w5,Y,ac,↓reduceIte] using h))
  (fun a b j k i q l h=>t true a b j k i q l (by simpa only [w5,Y,↓reduceIte] using h))
theorem Ls (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E) :
  C4 o m60 f (shiftRight f 5) ls pz m ws (c8 ws)=true ->
   (g7 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have x:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have v:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z0:beq e e=true:=Nat.beq_eq.mpr rfl;have z:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g5 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   w4 o m60 f pz m ws n a b j k i=true ->
   (i7 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (Z j) (Z k)) (f9 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [w4,ac,↓reduceIte] at l h;rw [Y] at h;obtain ⟨za,h⟩:=f3 h;rw [Y,Y,Y,Y,Y,b9,b9,ad,ad] at h;unfold i7
   simp only [ac,↓reduceIte,l,za,ag,y,x,v,z0,z,
    ah,ai,aj,ak,al,an,
    j8,ao,List.any_nil,j5,j6,ad]
   rcases h with h1 | h2 | h3
   . rw [Y] at h1;obtain ⟨hb,h1⟩:=f3 h1;simp only [j8] at hb;rw [Y] at h1;obtain ⟨t,h1⟩:=f3 h1;simp only [j8] at t;obtain ⟨u,h1⟩:=f3 h1;obtain ⟨hf,h1⟩:=f3 h1
     (first | unfold g1 at h1 | unfold g2 at h1);simp only [Y,j1,i2] at h1
     simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j5,j6,ad,Bool.or_false]
     first
     | (have hd:=E1 m60 (f0 f false a b) j k (c8 i);simp only [f0,ac,↓reduceIte,i2] at hd;rw [hd] at u)
     | (have hd:=E1 m60 (f0 f true a b) j k (c8 i);simp only [f0,ac,↓reduceIte,i2] at hd;rw [hd] at u)
     rw [b9] at t;left;left;exact ae.mpr ⟨ae.mpr ⟨hb,t⟩,ae.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f3 h2;rw [Y] at h2;obtain ⟨z2,h2⟩:=f3 h2;obtain ⟨hf,h2⟩:=f3 h2;rw [Y] at h2;(first | unfold g1 at h2 | unfold g2 at h2);simp only [Y,j1,i2] at h2;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j5,j6,ad,Bool.or_false]
     first
     | (have hc:=(v7 (f0 f false a b) a j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(v7 (f0 f true a b) a j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact ae.mpr ⟨z2,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f3 h3;rw [Y] at h3;obtain ⟨z1,h3⟩:=f3 h3;obtain ⟨hf,h3⟩:=f3 h3;rw [Y] at h3;(first | unfold g1 at h3 | unfold g2 at h3);simp only [Y,j1,i2] at h3;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j5,j6,ad,Bool.or_false]
     first
     | (have hc:=(v7 (f0 f false a b) b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(v7 (f0 f true a b) b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     right;exact ae.mpr ⟨z1,ae.mpr ⟨p,h3⟩⟩)
 unfold C4
 exact K7 o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [w4,Y,ac,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [w4,Y,↓reduceIte] using h))
theorem Lu (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List E->Bool) (ws:List E)
  (hsz:Nat.succ sz < e) :
  C6 o m60 i (shiftRight i 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) m ws (c8 ws)=true ->
   (g7 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have u:ble sz e=true:=Nat.ble_eq.mpr (by omega);have t:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   g5 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   w6 o m60 i e sz pz m ws n a b k l f=true ->
   (i7 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (Z k) (Z l)) (f9 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [w6,ac,↓reduceIte] at j h;rw [Y] at h;obtain ⟨z1,h⟩:=f3 h;rw [Y,Y,Y,Y,b9,b9,b9,ad,ad,ad] at h;unfold i7
   simp only [ac,↓reduceIte,j,z1,ag,v,u,t,y,x,
    ah,ai,aj,ak,al,an,
    j8,ao,j5,j6,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f3 h1;obtain ⟨hf,h1⟩:=f3 h1;simp only [j8] at hb;rw [Y,Y] at h1;(first | unfold g1 at h1 | unfold g2 at h1);simp only [Y,j1,i2] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j5,j6,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f3 h2;simp only [j8] at hb;rw [Y] at h2;obtain ⟨z0,h2⟩:=f3 h2;obtain ⟨hf,h2⟩:=f3 h2;rw [Y,Y] at h2;(first | unfold g1 at h2 | unfold g2 at h2);simp only [Y,j1,i2] at h2;simp only [hf,ag,ac,↓reduceIte,ao,j5,j6,ad];left;left;right;exact ae.mpr ⟨ae.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f3 h3;simp only [j8] at hb;rw [Y] at h3;obtain ⟨z,h3⟩:=f3 h3;obtain ⟨hf,h3⟩:=f3 h3;rw [Y,Y] at h3;(first | unfold g1 at h3 | unfold g2 at h3);simp only [Y,j1,i2] at h3;simp only [hf,ag,ac,↓reduceIte,ao,j5,j6,ad];left;right;exact ae.mpr ⟨ae.mpr ⟨z,hb⟩,h3⟩
   . rw [Y] at h4;obtain ⟨r,h4⟩:=f3 h4;obtain ⟨hf,h4⟩:=f3 h4;rw [Y,Y] at h4;(first | unfold g1 at h4 | unfold g2 at h4);simp only [Y,j1,i2] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j5,j6,ad];right;rw [af];refine ⟨r,?_⟩
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f3 h4;exact ae.mpr ⟨z2,h4⟩)
 unfold C6
 exact K7 o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [w6,Y,ac,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [w6,Y,↓reduceIte] using h))
theorem Ld (i target m m60 f k2:ℕ) (p:Bool×h9) :
  i4 i target m m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (q7 target p.2.ws||(j9 i m60 f (Nat.succ (Nat.succ k2)) p).any
    (fun q=>i4 i target m m60 f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold i4 j9;simp only [s,ac,↓reduceIte,ah,ak,E3];unfold F4;simp only [Y,b9,F7,l4,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f3 e;obtain ⟨o,e⟩:=f3 e;simp only [o,↓reduceIte,List.any_map,Function.comp_def]
     cases n:beq (f5 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [n] at e
       have x:f5 p.2.ws <= Nat.succ (Nat.succ (Nat.succ k2)):=by
        have h1:=Nat.ble_eq.mp r
        have hne:f5 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at n;cases n
        omega
       rw [T8 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f5 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [Nat.beq_eq.mp n];rw [E4 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i4 j9;simp only [s,↓reduceIte,ag,al,E3];unfold F8;simp only [Y,b9,F7,V5,l4,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f3 e;have hle_all:f5 p.2.ws <= Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=Nat.ble_eq.mp r
     cases j:beq (f5 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [j] at e;simp only [j,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad]
       have hneT:f5 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at j;cases j
       cases l:beq (f5 p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2)))
       . rw [l] at e
         have hne0:f5 p.2.ws≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at l;cases l
         cases k:beq (Nat.succ (f5 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2)))
         . rw [k] at e;rw [ad] at e
           have hne1:Nat.succ (f5 p.2.ws)≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at k;cases k
           have v:Nat.succ (f5 p.2.ws) < Nat.succ (Nat.succ (Nat.succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Lu i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f5 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact K8 i m60 f (a9 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f5 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [ad] at e;have t:Nat.succ (f5 p.2.ws)=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp k;rcases e with hb | hu
           . left;exact Lt i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f5 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [l4] using hb)
           . right;exact K8 i m60 f (a9 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f5 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [ad] at e;have u:f5 p.2.ws=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp l;rcases e with hb | hu
         . left;rw [u];exact Ls i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (Nat.succ (f5 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))):=by
            cases y:ble (Nat.succ (f5 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp y;omega
           exact K8 i m60 f (a9 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f5 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=f3 e;simp only [j,o,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp j];rw [E4 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem t9 (f target i m60 e k2:ℕ) (ps:List (Bool×h9))
  (k:ps.all (fun p=>!q7 target p.2.ws)=true)
  (j:(ps.flatMap (j9 f m60 e (Nat.succ (Nat.succ k2)))).all
   (fun q=>!i4 f target i m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i4 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:q7 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:i4 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Ld f target i m60 e k2 p h;rw [hg,al,List.any_eq_true] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (j9 f m60 e (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
theorem v4 (h target f m60 e k2:ℕ) (rs:List h9)
  (j:rs.all (fun s=>!q7 target s.ws)=true)
  (i:(rs.flatMap (fun s=>j9 h m60 e (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!i4 h target f m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i4 h target f m60 e (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=t9 h target f m60 e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def e8 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def t6 (m60 e f k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&ble l.length (k+1) &&
 beq (land (Nat.sub f (e8 l)) e) e &&
 beq (a9 (!beq l.length (k+1)) l) m60 &&
 (if beq l.length k then o8 m60 l else true)
end FastEval
section Soundness
def C1 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a8 x l <= 1/\(a8 x l=1->P l)
structure b8 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=p4 pairs w.tt
 hhi:w.hi=p3 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:C1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:C1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=l8 lanes.length^^^w.c
lemma n7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w) :
  C1 w.c lanes.length (fun l=>e7 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ p8 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,o2];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=M5 i f;refine ⟨h1,fun he=>(q5 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma k9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,Nat.testBit_xor,n9,n8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,n9,n8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma r3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,ap,Nat.testBit_xor,n9,n8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Jj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply ar;intro r;simp only [aq,Nat.testBit_xor,ap]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Mi {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b8 M pairs lanes a) (hb:b8 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  b8 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l8 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [p5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Me]
 . rw [ha.hhi,hb.hhi,Mc]
 . refine ⟨p8 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [o2];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=M5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p5];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨q3 ha.hb.1,fun l hl=>?_⟩;rw [r4];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=F5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p5,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Mx {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b8 M pairs lanes a) (hb:b8 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  b8 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l8 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [p9,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Mv]
 . rw [ha.hhi,hb.hhi,Mk]
 . refine ⟨q3 ha.ha.1,fun l hl=>?_⟩;rw [r4];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=F5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p9,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨p8 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [o2];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=M5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p9];rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,v8 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,v8 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Mj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:b8 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  b8 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ar;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [ap,Nat.testBit_xor] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Mf (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,Md (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply ar;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply ar;intro r;simp only [ap,Nat.testBit_xor,au,n9,n8]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply ar;intro r;simp only [Nat.testBit_xor]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [B6 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [B6 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Jz {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E} {pz:ℕ}
  (z:∀ p ∈ lanes,p.1≠0)
  (ha:b8 M pairs lanes a) (hb:b8 M pairs lanes b)
  (m:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 <= a8 pz l)
  (u:∀ l < lanes.length,a8 pz l <= 62)
  (q:Bool) :
  (if q then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if q then a.a&&&b.a else a.a|||b.a)|||(if q then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:E),b8 M pairs lanes w->∀ l < lanes.length,¬(a8 w.a l=1/\a8 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z0:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z _ z0 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ U1 (T4 _) (n7 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ U1 (T4 _) (n7 hb).1;have v:a.c < 64^lanes.length:=(n7 ha).1;have hbc_lt:b.c < 64^lanes.length:=(n7 hb).1
 have j:=J1 lanes.length pz (a.c&&&b.c) m (q3 v) (fun l hl=>by
  rw [r4];have:=u l hl;have:=((n7 ha).2 l hl).1;have:=((n7 hb).2 l hl).1;have:=(F5 (by omega:a8 a.c l <= 1) (by omega:a8 b.c l <= 1)).1;omega)
 cases q <;> simp only [↓reduceIte,ac,g9,g4]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=p8 (q3 ha.ha.1) (q3 hb.ha.1);have k:zc < 64^lanes.length:=p8 (p8 ha.ha.1 hb.ha.1) (q3 ha.hb.1)
   have e:∀ l < lanes.length,a8 d l <= 1/\a8 d l+a8 (a.c&&&b.c) l=a8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Jl h1 h2 h3 h4 h5 h6
    have s:a8 a.nc l=1^^^(a8 a.a l|||a8 a.b l):=by
     rw [ha.hnc,ha.hc,F0,D7 _ _ hl,o2]
    have r:a8 b.nc l=1^^^(a8 b.a l|||a8 b.b l):=by
     rw [hb.hnc,hb.hc,F0,D7 _ _ hl,o2]
    have y:a8 a.c l=a8 a.a l|||a8 a.b l:=by rw [ha.hc,o2]
    have x:a8 b.c l=a8 b.a l|||a8 b.b l:=by rw [hb.hc,o2]
    simpa [d,zc,o2,r4,s,r,y,x] using t
   have i:=k3 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k3 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact S7 lanes.length _ _ i.1 h.1 (fun l hl=>by
    change a8 (pz - d) l=a8 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=p8 (q3 ha.hb.1) (q3 hb.hb.1);have k:zc < 64^lanes.length:=p8 (q3 ha.ha.1) (p8 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,a8 d l <= 1/\a8 d l+a8 (a.c&&&b.c) l=a8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Jq h1 h2 h3 h4 h5 h6
    have s:a8 a.nc l=1^^^(a8 a.a l|||a8 a.b l):=by
     rw [ha.hnc,ha.hc,F0,D7 _ _ hl,o2]
    have r:a8 b.nc l=1^^^(a8 b.a l|||a8 b.b l):=by
     rw [hb.hnc,hb.hc,F0,D7 _ _ hl,o2]
    have y:a8 a.c l=a8 a.a l|||a8 a.b l:=by rw [ha.hc,o2]
    have x:a8 b.c l=a8 b.a l|||a8 b.b l:=by rw [hb.hc,o2]
    simpa [d,zc,o2,r4,s,r,y,x] using t
   have i:=k3 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k3 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact S7 lanes.length _ _ i.1 h.1 (fun l hl=>by
    change a8 (pz - d) l=a8 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Hs {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b8 M pairs lanes a) (hb:b8 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a8 (a.c&&&b.c) l <= a8 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,ac,r4,o2]
 . exact Ih h1 h2 h3 h4
 . exact Ir h1 h2 h3 h4
lemma Ly (M p q a b z:ℕ) (hz:z ∈ c9 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Mh (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ e9 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [e9,Finset.mem_filter,Finset.mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma z4 (M p q a b z:ℕ) (hz:z ∈ c9 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Lk (M p q a b z:ℕ) (hz:z ∈ c9 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma y5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List E} (i:∀ w ∈ ws,b8 M pairs lanes w)
  (h:g8 (c9 M) (e9 M) target nu zs (ws.map E.tt).toFinset) :
  a9 true ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k4,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have e:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=Hi (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (Ly M pairs[r].1 pairs[r].2) (Mh M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l3 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s1.testBit r=true at f;rw [l3 (i w hw)] at f;simp [hr] at f
lemma J6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (f:∀ w ∈ ws,b8 M pairs lanes w)
  (h:g8 (c9 M) (e9 M) target 0 zs (ws.map E.tt).toFinset) :
  a9 false ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k4,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have i:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Hj (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (z4 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [k9 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at e;rw [k9 (f w hw)] at e;simp [hr] at e
lemma x4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (m:(ws.map E.tt).Nodup)
  (j:∀ w ∈ ws,b8 M pairs lanes w)
  (h:g8 (c9 M) (e9 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  a9 false ws=2^pairs.length - 1:=by
 have e:=m2 h;rw [List.toFinset_card_of_nodup m,List.length_map,hc] at e;have i:zs.length=k:=by omega
 apply ar;intro r;rw [k4,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have l:=hp _ (List.getElem_mem hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=J5 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (z4 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup m,List.length_map,hc,i])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [k9 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at f;rw [k9 (j w hw)] at f;simp [hr] at f
theorem I8 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),g8 (c9 M) (e9 M) target nu zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm);have l:=m2 t;rw [Finset.card_insert_of_notMem q] at l;have hs':s=insert a (insert b e):=by rw [hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw [hs'] at hc;simp only [List.length_cons] at hc;rcases m with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=Finset.card_insert_le b e;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc;have:=Finset.card_insert_le a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem q];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=J5 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (z4 M pairs[r].1 pairs[r].2) t k
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases z4 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at m;obtain ⟨j,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [zl,j]),Finset.card_insert_of_notMem p]
      have k:(insert z e).card=zs.length:=by
       rw [Finset.card_insert_of_notMem q];simp only [List.length_cons] at hc;omega
      obtain ⟨R',S',hR',hS',n,z0⟩:=ih nu (insert z e) t k
      have zh:R'.erase z ⊆ e:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have zg:S'.erase z ⊆ e:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases zb:z ∈ R'
      . have za:z ∉ S':=Finset.disjoint_left.mp n zb;have f:S' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b zh),
         f.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu zc;rcases Finset.mem_insert.mp hu with rfl | zf
          . exact j (f zc)
          . rcases Finset.mem_insert.mp zf with rfl | ze
            . exact p (f zc)
            . exact Finset.disjoint_left.mp n (Finset.mem_erase.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases z4 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
              . exact Or.inl ⟨a,by simp,h1⟩
              . exact Or.inl ⟨b,by simp,h2⟩
            . exact Or.inl ⟨w,by simp [v,hw],z2⟩
          . exact Or.inr ⟨w,hw,z1⟩
      . by_cases za:z ∈ S'
        . have i:R' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           i.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b zg),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu zd;rcases Finset.mem_insert.mp hu with rfl | zf
            . exact j (i zd)
            . rcases Finset.mem_insert.mp zf with rfl | ze
              . exact p (i zd)
              . exact Finset.disjoint_right.mp n (Finset.mem_erase.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact Or.inl ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases Lk M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [v,hw],z1⟩
        . have i:R' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',i.trans (fun u hu=>hs' ▸ by simp [hu]),f.trans (fun u hu=>hs' ▸ by simp [hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm);have l:=m2 t;rw [Finset.card_insert_of_notMem q] at l;have hs':s=insert a e:=by rw [hs];ext x;simp
    have j:a ∉ e:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have zk:s.card=e.card+1:=by rw [hs',Finset.card_insert_of_notMem j]
    have k:(insert z e).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem q];simp only [List.length_cons] at hc;omega
    have zi:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have o:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=J5 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (z4 M pairs[r].1 pairs[r].2) t k
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩;rw [zi,Nat.testBit_xor,Nat.testBit_xor,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma S1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List E) (h:∀ w ∈ ws,b8 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map E.tt).toFinset) (hS:S ⊆ (ws.map E.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  o8 (2^pairs.length - 1) ws=true:=by
 rw [L3,af]
 set m60:=2^pairs.length - 1
 set once:=m60^^^f4 ws
 have y:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z0:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [g9,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have l:=e.2;rw [k9 (h w hw)] at l
  split_ifs at l with hr
  rw [af,Bool.not_eq_true'] at l;have j:w.s1.testBit r=true:=by rw [l3 (h w hw)];simp [hr,l.1,l.2]
  have k:(f4 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,au,hr,decide_true] at ho
   cases hd:(f4 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l3 (h w' hw')];simp [hr,f,i]
    have p:=E0 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l3 (h w' hw')];simp [hr,f,i]
    have p:=E0 ws r k w hw w' hw' j hw'_s1;rw [<- p,l.1] at f;cases f
 have x:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z0:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [g9,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have m:=e.2;rw [r3 (h w hw)] at m
  split_ifs at m with hr
  rw [af,Bool.not_eq_true'] at m;have j:w.s1.testBit r=true:=by rw [l3 (h w hw)];simp [hr,m.1,m.2]
  have k:(f4 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,au,hr,decide_true] at ho
   cases hd:(f4 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l3 (h w' hw')];simp [hr,f,i]
    have p:=E0 ws r k w hw w' hw' j hw'_s1;rw [<- p,m.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l3 (h w' hw')];simp [hr,f,i]
    have p:=E0 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw;unfold z8;rw [ad]
   by_cases h1:land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp q (y w hw h1) (x w hw h2)
 . rw [Nat.beq_eq];apply ar;intro r;rw [Iv,au]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true];rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_left.mp q hu (x w hw o))
       unfold u7;simp only [s,↓reduceIte]
       by_cases t:beq (land once w.s0) 0=true
       . simp only [t,↓reduceIte];rw [l3 (h w hw)];simp [hr,f,i]
       . simp only [t,ac,↓reduceIte];rw [k9 (h w hw)];simp [hr,f,i]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold u7;simp only [t,↓reduceIte]
       by_cases s:beq (land once w.a0) 0=true
       . simp only [s,↓reduceIte];rw [l3 (h w hw)];simp [hr,f,i]
       . simp only [s,ac,↓reduceIte];rw [r3 (h w hw)];simp [hr,f,i]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(u7 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=List.any_eq_true.mp ha;unfold u7 at n
       split_ifs at n
       . rw [l3 (h w hw)] at n;simp [hr] at n
       . rw [r3 (h w hw)] at n;simp [hr] at n
       . rw [k9 (h w hw)] at n;simp [hr] at n
lemma J2 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List E} (l:(ws.map E.tt).Nodup)
  (j:∀ w ∈ ws,b8 M pairs lanes w)
  (h:g8 (c9 M) (e9 M) target nu zs (ws.map E.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  o8 (2^pairs.length - 1) ws=true:=by
 have f:=m2 h;rw [List.toFinset_card_of_nodup l,List.length_map,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=x4 hp l j h (Nat.le_refl _) (by omega);refine S1 ws j (ws.map E.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [k4,au] at i;simp only [hr,decide_true,List.any_eq_true] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [k9 (j w hw)] at e;simp only [hr,↓reduceDIte,af,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    I8 hp zs nu (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup l,List.length_map,hc,o])
   exact S1 ws j R S hR hS m p
lemma Iw {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:E} {r:List E} (z:((nw::r).map E.tt).Nodup)
  (q:∀ w ∈ nw::r,b8 M pairs lanes w)
  (h:g8 (c9 M) (e9 M) target nu zs ((nw::r).map E.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (beq (lor (a9 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (a9 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=m2 h;rw [List.toFinset_card_of_nodup z,List.length_map,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map E.tt).toFinset/\S ⊆ ((nw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=x4 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map E.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [k4,au] at p;simp only [hi,decide_true,List.any_eq_true] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [k9 (q w hw)] at n;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at n;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact I8 hp zs nu _ h (by rw [List.toFinset_card_of_nodup z,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,b8 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length <= i->(a9 true r).testBit i=false:=fun i hi=>by
  rw [k4];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l3 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [ad,Nat.beq_eq,Nat.beq_eq]
 by_cases t:nw.tt ∈ R
 . left;apply ar;intro i;rw [g4,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [k9 e];simp [hi,m,l]
       . left;rw [k4,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l3 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp z0 t)
       . left;rw [k4,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l3 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [k9 e];simp [hi]
 . right;apply ar;intro i;rw [g4,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [k4,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l3 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [r3 e];simp [hi,m,l]
       . left;rw [k4,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l3 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [r3 e];simp [hi]
lemma T6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:E} {r:List E} (z1:((nw::kw::r).map E.tt).Nodup)
  (t:∀ w ∈ nw::kw::r,b8 M pairs lanes w)
  (h:g8 (c9 M) (e9 M) target nu zs ((nw::kw::r).map E.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  t7 (2^pairs.length - 1) (a9 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=m2 h;rw [List.toFinset_card_of_nodup z1,List.length_map,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map E.tt).toFinset/\S ⊆ ((nw::kw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=x4 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map E.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [k4,au] at v;simp only [hi,decide_true,List.any_eq_true] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [k9 (t w hw)] at m;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at m;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact I8 hp zs nu _ h (by rw [List.toFinset_card_of_nodup z1,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,b8 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length <= i->(a9 true r).testBit i=false:=fun i hi=>by
  rw [k4];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l3 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (a9 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply ar;intro i;rw [g4,g4,aq,aq,au]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,ad];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte,ac];rw [k9 e];simp [hi,p,o]
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte,ac];rw [k9 f];simp [hi,p,o]
        . left;left;rw [k4,List.any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l3 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,ac];rw [r3 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,ac];rw [r3 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [k4,List.any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l3 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (Nat.le_of_not_lt hi),al]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,ac]
    . rw [r3 e,r3 f];simp [hi]
    . rw [r3 e,k9 f];simp [hi]
    . rw [k9 e,r3 f];simp [hi]
    . rw [k9 e,k9 f];simp [hi]
 unfold t7;simp only [Y,b9,ad,Nat.beq_eq]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>Finset.disjoint_left.mp l z) (by simp) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>Finset.disjoint_left.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma J7 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (k:(ws.map E.tt).Nodup)
  (h:g8 (c9 M) (e9 M) target nb.toNat zs (ws.map E.tt).toFinset) (t:zs.length <= 1) :
  q9 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=D9 k h;simp [q9,b9,ha]
 | cons z zs =>
  have q:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at t;omega);subst q
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,v,rfl,hz⟩,j,hs,rfl⟩,f⟩ |
            ⟨o,⟨A,e,⟨a,rfl,hz⟩,j,hs,rfl⟩,f⟩⟩
  . change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ Finset.mem_union_right _ hm)
    have n:e=∅:=by
     have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
    have p:ws.length=2:=by
     rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup k,hs',Finset.card_pair v]
    match ws,p,hs' with
    | [x,y],_,hs' =>
     have i:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have r:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy;have s:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp k).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) s | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases r with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [q9,b9,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [q9,b9,ad,Nat.beq_eq,g9];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [q9,b9,ad,Nat.beq_eq,g4];right;rw [h1,h2,Nat.or_comm,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ Finset.mem_union_right _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=D9 k hs';simp only [e9,Finset.mem_filter,Finset.mem_singleton] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [q9,b9,hx,u]
lemma S9 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (qd:(ws.map E.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (qb:target≠0) (qa:target≠M)
  (h:g8 (c9 M) (e9 M) target nb.toNat zs (ws.map E.tt).toFinset) (hle:zs.length <= 2) :
  u9 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,aq,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length <= 1
 . have zu:=J7 qd h h1
   cases ws with
   | nil=>simp [q9] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [u9,q9] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [q9,b9,ad,Nat.beq_eq] at zu;simp only [u9,Y,b9,ad,Nat.beq_eq];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [q9] at zu
 . have zw:zs.length=2:=by omega
   have zc:=m2 h;rw [List.toFinset_card_of_nodup qd,List.length_map,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have qv:∃ isU1 isU2 s1 g6,
      isU1.toNat+isU2.toNat <= nb.toNat /\
      o3 (c9 M) (e9 M) isU1 (ws.map E.tt).toFinset z1 s1 /\
      o3 (c9 M) (e9 M) isU2 s1 z2 g6/\g6={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨g6,⟨zh,zb⟩ | ⟨qu,zh,zb⟩⟩⟩ | ⟨qw,hs1,⟨g6,⟨zh,zb⟩ | ⟨qu,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,g6,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,g6,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,g6,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,g6,by cases nb <;> simp at qw qu,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,g6,zf,⟨A1,rest1,s,qk,hs0,rfl⟩,⟨A2,zp,o,qj,hs1,rfl⟩,zb⟩:=qv;have qr:z2 ∉ zp:=fun hm=>qj (hs1 ▸ Finset.mem_union_right _ hm)
    have qt:zp=∅:=by
     have hc:=congrArg Finset.card zb;rw [Finset.card_insert_of_notMem qr,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst qt;have hz2g:z2=target:=Finset.singleton_injective (by simpa using zb);subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have zj:z1 ∉ rest1:=fun hm=>qk (hs0 ▸ Finset.mem_union_right _ hm)
    have zz:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
     . rcases s with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,zc,zz with
    | [x],_,_ =>
     have zm:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,zy,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=zm ▸ Finset.mem_union_left _ (by simp);have hb:b ∈ ({x.tt}:Finset ℕ):=zm ▸ Finset.mem_union_left _ (by simp);simp only [Finset.mem_singleton] at ha hb;exact zy (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,za⟩;have qs:x.tt=a:=(Finset.mem_singleton.mp (zm ▸ Finset.mem_union_left _ (by simp))).symm;have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
      have zt:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=zm ▸ Finset.mem_union_right _ hu;simpa [qs] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,z,rfl,l⟩;have zq:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 zt;have hu:u=z1\/u=a:=by simpa using zq (by simp)
       have hv:v=z1\/v=a:=by simpa using zq (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have z0:=j a (qs ▸ zr x (by simp));simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact qb (h.trans (e ▸ z0.1))
         . exact qa (h.trans (e ▸ z0.2))
       . rcases l.1 with h | h
         . exact qb (h.trans (Nat.and_comm _ _ ▸ e ▸ z0.1))
         . exact qa (h.trans (Nat.or_comm _ _ ▸ e ▸ z0.2))
      | true =>
       cases nb <;> simp at zf
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp qd).1
     have qh:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- qh] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      have qf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (Finset.mem_union_left _ (by simp));have hb:=i b (Finset.mem_union_left _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl zy | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have zl:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at za;rcases qf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact za.1
       . rcases za.1 with h | h
         . left;rw [h,Nat.and_comm]
         . right;rw [h,Nat.or_comm]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zd:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
       have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zd with rfl | rfl
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zi⟩:=ze;simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l
       have zg:target=z1&&&w\/target=z1|||w:=by
        rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply ar;intro r;simp only [ap,aq];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [u9,Y,b9,ad,Nat.beq_eq,g9,g4];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
       . right;right;left;rw [h,(f x.tt y.tt).1]
       . left;rw [h,(f x.tt y.tt).2.1]
       . right;right;left;rw [h,Nat.and_comm x.tt y.tt,(f y.tt x.tt).1,Nat.and_comm]
       . right;left;rw [h,Nat.and_comm x.tt y.tt,(f y.tt x.tt).2.1]
       . left;rw [h,(f x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(f x.tt y.tt).2.2.2]
       . right;left;rw [h,Nat.or_comm x.tt y.tt,(f y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,Nat.or_comm x.tt y.tt,(f y.tt x.tt).2.2.2,Nat.or_comm]
      | true =>
       cases nb with
       | false=>simp at zf
       | true =>
        rcases o with ⟨u,rfl,l⟩;have qi:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
        have zk:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp l).1;rw [<- qi] at h1;have:=congrArg (M^^^·) h1;simpa [<- Nat.xor_assoc] using this.symm
        simp only [u9,Y,b9,ad,Nat.beq_eq,g9,g4,p7];rcases zl with he | he
        . right;right;right;right;left;exact he.symm.trans zk
        . right;right;right;right;right;left;exact he.symm.trans zk
     | true =>
      cases nb with
      | false=>simp at zf
      | true =>
       cases isU2 with
       | true=>simp at zf
       | false =>
        rcases s with ⟨a,rfl,za⟩;rcases o with ⟨u,v,z,rfl,l⟩;have qp:a=x.tt\/a=y.tt:=i a (Finset.mem_union_left _ (by simp));have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
        have zd:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
        have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zd with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zi⟩:=ze;simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l
        have zg:target=z1&&&w\/target=z1|||w:=by
         rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [u9,Y,b9,ad,Nat.beq_eq,g9,g4,p7];rcases qp with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso;have z0:=j x.tt (zr x (by simp));rcases zg with h | h
          . exact qb (h.trans (e ▸ z0.1))
          . exact qa (h.trans (e ▸ z0.2))
        . rcases zg with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases zg with h | h
          . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (e ▸ h).symm
        . exfalso;have z0:=j y.tt (zr y (by simp));rcases zg with h | h
          . exact qb (h.trans (e ▸ z0.1))
          . exact qa (h.trans (e ▸ z0.2))
    | [x,y,w],_,_ =>
     have zv:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp qd;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have qg:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have zo:(A1 ∪ rest1).card=3:=by
      rw [<- qg,Finset.card_insert_of_notMem (by simp [zv.1,zv.2.1]),
        Finset.card_insert_of_notMem (by simp [zv.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩
      have zn:rest1.card <= 1:=by
       cases isU2
       . rcases o with ⟨u,v,z,rfl,_⟩;have qm:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
         rw [Finset.card_insert_of_notMem zj] at qm;omega
       . rcases o with ⟨u,rfl,_⟩;have qn:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem zj] at qn;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have qn:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [Finset.card_insert_of_notMem zj] at qn;have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zn:rest1.card=1:=by
        have qm:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
        rw [Finset.card_insert_of_notMem zj] at qm;omega
       obtain ⟨c,ql⟩:=Finset.card_eq_one.mp zn;subst ql
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have zx:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [qg];ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
       have qq:a≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at zo;have:=Finset.card_insert_le a {b};simp at this;omega
       have qo:b≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at zo;have:=Finset.card_insert_le a {b};simp at this;omega
       have qc:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl zy
         | exact absurd rfl qq
         | exact absurd rfl qo
         | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
         | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
         | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
       simp only [c9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at za l
       have zg:target=z1&&&c\/target=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [u9,Y,b9,ad,Nat.beq_eq,g9,g4]
       have qe:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply ar;intro k;simp only [ap,aq];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases qc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases za.1 with rfl | rfl <;> rcases zg with h | h
       all_goals
        try (rw [Nat.and_comm y.tt x.tt] at h)
        try (rw [Nat.or_comm y.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt x.tt] at h)
        try (rw [Nat.or_comm w.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt y.tt] at h)
        try (rw [Nat.or_comm w.tt y.tt] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [<- h]
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def f8 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a8 w.c l).sum
lemma Hz {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (k:(ws.map E.tt).Nodup) (i:∀ w ∈ ws,b8 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  f8 ws l <= ((ws.map E.tt).toFinset.filter (fun t=>e7 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [f8]
 | cons w e ih =>
  have hnd':=List.nodup_cons.mp k;have f:=i w (by simp);have h:∀ x ∈ e,b8 M pairs lanes x:=fun x hx=>i x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n7 f).2 l hl;simp only [f8,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (e.map E.tt).toFinset.filter (fun t=>e7 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:e7 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem j];unfold f8 at iht;omega
  . have n:a8 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def o5 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a8 pz l <= 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu <= 1 /\
   k7 (c9 M_l) (e9 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,i6 M_l av (w.tt&&&M_l)) /\
   a8 pz l+lb_l+f8 ws l=32+u+k
lemma Ii {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List E}
  (h:o5 avM_fn lanes k nu2 pz ws) (hle:nu1 <= nu2) :
  o5 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma B3 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j0 (c9 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List E}
  (z1:(ws.map E.tt).Nodup) (x:∀ w ∈ ws,b8 M pairs lanes w)
  (j:o5 avM_fn lanes k nu pz ws)
  (z:g8 (c9 M) (e9 M) target nu zs (ws.map E.tt).toFinset) (hle:zs.length <= k) :
  pz&&&f7 lanes.length=f7 lanes.length:=by
 rw [v6 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map E.tt).toFinset,i6 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=R4 e o n zs nu (ws.map E.tt).toFinset av z i;have f:=T5 q v
 have hge_lb:(lanes.getD l (0,0)).2 <= u+m:=by
  by_contra hlt
  exact z0 (E8 f (by omega) y)
 have hfc:=Hz z1 x hl;omega
lemma Hv {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (e:List E) (c:h9),
   (c ∈ i7 j m60 i d f sz ls pz ws a b (c7 d a) (c7 d b)
      (lor accCut (a9 d l1)) (f9 k (l1.reverse++acc) e) e false \/
    c ∈ i7 j m60 i d f sz ls pz ws a b (c7 d a) (c7 d b)
      (lor accCut (a9 d l1)) (f9 k (l1.reverse++acc) e) e true) ->
   c ∈ i8 j m60 i d f sz ls pz ws a (c7 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,i8,List.mem_append,List.reverse_nil,w8,g4,Nat.or_zero] at hc ⊢;rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,i8,List.mem_append];right;apply ih (y::acc) (lor accCut (c7 d y)) e c;simpa [List.reverse_cons,List.append_assoc,l9,g4,Nat.or_assoc] using hc
lemma Hw {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 e:List E) (c:h9),
   (c ∈ i7 i m60 h d f sz ls pz ws a b (c7 d a) (c7 d b)
      (lor (lor accCut (a9 d l0)) (a9 d l1)) (f9 (l0.reverse++acc) l1.reverse e) e false \/
    c ∈ i7 i m60 h d f sz ls pz ws a b (c7 d a) (c7 d b)
      (lor (lor accCut (a9 d l0)) (a9 d l1)) (f9 (l0.reverse++acc) l1.reverse e) e true) ->
   c ∈ g7 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [List.nil_append,g7,List.mem_append,List.reverse_nil,w8,g4,Nat.or_zero] at hc ⊢;left;exact Hv l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [List.cons_append,g7,List.mem_append];right;apply ih (y::acc) (lor accCut (c7 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,l9,g4,Nat.or_assoc] using hc
lemma Jb {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (e:List E) (c:h9),
   c ∈ y9 i m60 h f sz ls pz ws a (lor accCut (a9 false l0)) ((l0.reverse++acc).reverse++e) e ->
   c ∈ r0 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,r0,List.mem_append,List.reverse_nil,w8,g4,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,r0,List.mem_append];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [List.reverse_cons,List.append_assoc,l9,c7,g4,Nat.or_assoc] using hc
lemma U2 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):f8 l1 l=f8 l2 l :=
 (hp.map _).sum_eq
lemma Hh {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List E} {a b nw:E} (n:Bool)
  (m:b8 M pairs lanes a) (o:b8 M pairs lanes b)
  (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt)
  (za:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b))
  (zl:nw.tt ∈ c9 M a.tt b.tt)
  (y:ws.Perm (a::b::r))
  (zb:o5 avM_fn lanes (k+1) nu pz ws)
  (zh:∀ l < lanes.length,32 <= a8 pz l)
  (keepA keepB:Bool) :
  let pz0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match keepA,keepB with
   | false,false=>pz0
   | true,false=>pz0 - a.c
   | false,true=>pz0 - b.c
   | true,true=>(pz0 - a.c) - b.c
  let cws:=match keepA,keepB with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  o5 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a8 pz0 l <= 62 /\
   a8 pz0 l+a8 nw.c l=a8 pz l+a8 (a.c&&&b.c) l):=by
 have h:=n7 m;have i:=n7 o;have zj:a.c&&&b.c < 64^lanes.length:=q3 h.1
 have zk:nw.c < 64^lanes.length:=by
  rw [za];cases n <;> simp only [↓reduceIte,ac]
  . exact p8 (p8 m.ha.1 o.ha.1) (q3 m.hb.1)
  . exact p8 (q3 m.ha.1) (p8 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,a8 nw.c l <= 1:=by
  intro l hl;rw [za];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,ac,r4,o2]
  . exact Jf h1 h2 h3 h4
  . exact Jk h1 h2 h3 h4
 have zd:∀ l < lanes.length,a8 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw [r4];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (F5 h1 h2).1
 have zi:=J1 lanes.length pz (a.c&&&b.c) zb.1 zj (fun l hl=>by
  have:=(zb.2 l hl).1;have:=zd l hl;omega)
 have p:=k3 lanes.length (pz+(a.c&&&b.c)) nw.c zi.1 zk (fun l hl=>by
  rw [zi.2 l hl];have:=zh l hl;have:=z l hl;omega)
 have zx:=Hs m o n
 have e:∀ l < lanes.length,a8 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= a8 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a8 ((pz+(a.c&&&b.c)) - nw.c) l+a8 nw.c l=a8 pz l+a8 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zi.2 l hl];have zr:=(zb.2 l hl).1;have h32:=zh l hl;have hcz:=z l hl;have hle_cz:a8 (a.c&&&b.c) l <= a8 nw.c l:=by rw [za];exact zx l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu <= 1 /\
    k7 (c9 M_l) (e9 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),i6 M_l av' (w.tt&&&M_l)) /\
    a8 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+f8 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zo,z2,f,heq⟩:=zb.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have z1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:f8 ws l=a8 a.c l+a8 b.c l+f8 r l:=by
   rw [U2 y l];simp only [f8,List.map_cons,List.sum_cons];omega
  have hsum_nwr:f8 (nw::r) l=a8 nw.c l+f8 r l:=by
   simp only [f8,List.map_cons,List.sum_cons]
  have ⟨_,_,zg⟩:=e l hl;have zu:=(h.2 l hl).1;have zt:=(i.2 l hl).1
  by_cases v:a8 a.c l=0/\a8 b.c l=0
  . rcases S5 av (f a s) (f b q) zl with z0 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zo,S0 z2,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact z0
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (z1 w zf)
      . have zv:a8 (a.c&&&b.c) l=0:=by rw [r4,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zo,S3 z2 ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [hwa];rcases f a s with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [hwb];rcases f b q with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases f w (z1 w zf) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have zv:a8 (a.c&&&b.c) l=0:=by rw [r4,v.1,v.2];rfl
        omega
  . have zn:a8 a.c l=1\/a8 b.c l=1:=by omega
    have z0:i6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zn with zq | zp
     . rcases (q5 _ _).mp ((h.2 l hl).2 zq) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [p5,h0];left;simp
         . rw [p9,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [p5,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b q
         . rw [p9,h1,Nat.or_comm,v8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (q5 _ _).mp ((i.2 l hl).2 zp) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [p5,h0];left;simp
         . rw [p9,h0,Nat.or_zero];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [p5,h1,Nat.and_assoc,Nat.and_self];exact f a s
         . rw [p9,h1,v8 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,zo,z2,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
      . exact z0
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (z1 w zf)
    . have hrel:=(Je zu zt).2 zn;rw [r4] at zg;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have zs:=k3 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zs.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zp:=(i.2 l hl).1;rw [zs.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ze:f8 (nw::b::r) l=a8 b.c l+f8 (nw::r) l:=by
    simp only [f8,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k3 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zc.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;rw [zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ze:f8 (nw::a::r) l=a8 a.c l+f8 (nw::r) l:=by
    simp only [f8,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k3 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zm:=k3 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zc.1 i.1
    (fun l hl=>by rw [zc.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zm.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;have zp:=(i.2 l hl).1;rw [zm.2 l hl,zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ze:f8 (nw::a::b::r) l=a8 a.c l+a8 b.c l+f8 (nw::r) l:=by
    simp only [f8,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
lemma Hn {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (v:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (z2:b8 M pairs lanes a)
  (z0:nw.tt=M^^^a.tt) (za:nw.c=a.c)
  (z:nw.tt ∈ e9 M a.tt)
  (t:ws.Perm (a::r))
  (n:o5 avM_fn lanes (k+1) 1 pz ws)
  (j:∀ l < lanes.length,32 <= a8 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  o5 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a8 pz0 l <= 62/\a8 pz0 l=a8 pz l - a8 a.c l):=by
 have h:=n7 z2
 have e:=k3 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 <= 1 /\
    k7 (c9 M_l) (e9 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),i6 M_l av' (w.tt&&&M_l)) /\
    a8 (pz - a.c) l+lb_l+f8 (nw::r) l=32+u'+k:=by
  intro l hl
  have z1:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,s,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=t.mem_iff.mpr (by simp);have q:∀ x ∈ r,x ∈ ws:=fun x hx=>t.mem_iff.mpr (by simp [hx])
  have hsum_ws:f8 ws l=a8 a.c l+f8 r l:=by
   rw [U2 t l];simp only [f8,List.map_cons,List.sum_cons]
  have hsum_nwr:f8 (nw::r) l=a8 a.c l+f8 r l:=by
   simp only [f8,List.map_cons,List.sum_cons,za]
  have hca1:=(h.2 l hl).1;have zc:=j l hl;rw [e.2 l hl]
  by_cases hca0:a8 a.c l=0
  . rcases S6 (v _ z1) av (f a m) z with o | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,S0 s,?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact o
      . rw [hwa];exact f a m
      . exact f w (q w y)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,S4 s ha' hz',?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [hwa];rcases f a m with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases f w (q w y) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':a8 a.c l=1:=by omega
    have o:i6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z0,B6 (v _ z1)];rcases (q5 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,s,?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
    . exact o
    . rw [hwa];exact f a m
    . exact f w (q w y)
 refine ⟨?_,e.1,fun l hl=>⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte,ac]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl
   exact ⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have zb:=k3 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have zc:=j l hl;have hca:=(h.2 l hl).1;rw [zb.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:f8 (nw::a::r) l=a8 a.c l+f8 (nw::r) l:=by
    simp only [f8,List.map_cons,List.sum_cons];omega
   rw [e.2 l hl] at heq';omega
lemma T7 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List E} {zlo zhi:ℕ}
  (e:∀ w ∈ ws,b8 M pairs lanes w)
  (hlo:∀ r,pairs.length <= r->zlo.testBit r=false)
  (hhi:∀ r,pairs.length <= r->zhi.testBit r=false)
  (h:lor (a4 ws) (land zlo (xor zlo zhi))=2^pairs.length - 1) :
  lor (a4 ws) (xor zlo zhi)=2^pairs.length - 1:=by
 apply ar;intro r;rw [g4,aq,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,ad];have hb:=congrArg (fun x=>x.testBit r) h;rw [g4,g9,aq,ap,au] at hb;simp only [hr,decide_true,ad,af] at hb;rcases hb with h1 | ⟨_,h2⟩
   . exact Or.inl h1
   . exact Or.inr h2
 . simp only [hr,decide_false]
   have h1:(a4 ws).testBit r=false:=by
    rw [l4,k4];simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [k9 (e w hw)];simp [hr]
   have h2:(xor zlo zhi).testBit r=false:=by
    rw [p7,Nat.testBit_xor,hlo r (Nat.le_of_not_lt hr),hhi r (Nat.le_of_not_lt hr)];rfl
   rw [h1,h2];rfl
theorem J4 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (allowKeep:Bool) (l:ℕ->ℕ->List E->Bool) (ws:List E)
  (z:∀ w ∈ ws,b8 M pairs lanes w)
  (z2:sz <= f) (zc:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem e,
   ws=e.reverse++rem ->
   (r0 M (2^pairs.length - 1) i f sz ls pz ws rem e (a4 e)).any (fun s=>l s.ls s.pz s.ws)=true ->
    x8 M (2^pairs.length - 1) i (a4 ws) ls pz allowKeep l ws rem e=true:=by
 have v:ble sz f=true:=Nat.ble_eq.mpr z2;intro rem;induction rem with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro e u h;simp only [r0,ao,ad] at h;change b6 _ (x8 M (2^pairs.length - 1) i (a4 ws) ls pz allowKeep l ws m (a::e))=true;rw [b9,ad];rcases h with h1 | h2
  . left;unfold y9 at h1
    cases hp':x1 ls a.tt (xor M a.tt)
    . simp only [hp',ah,↓reduceIte,List.any_nil,ac] at h1
    cases hg':beq (land (Nat.sub pz a.c) i) i
    . simp only [hp',hg',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    cases hf':q0 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    simp only [hp',hg',hf',ag,ac,↓reduceIte,ao,j5,List.any_cons,List.any_nil,Bool.or_false,v,ai,<- zc,l4,ad] at h1;simp only [Y,c0,j1,b9,l4]
    have o:beq (lor (a9 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have y:a ∈ ws:=u ▸ by simp
     have n:=z a y
     have za:∀ r,pairs.length <= r->(a9 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [aq,k4,l3 n]
      have h1:ws.any (fun w=>(c7 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [k9 (z w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (a9 false e) (a9 false m)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (a9 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx t;apply ar;intro r;rw [g4,au]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases t with rfl | t
         . rw [aq,au];simp [hr]
         . rw [<- g4,t,au];simp [hr]
        rw [<- hx] at q
        have p:a9 false ws|||a.s1=((a9 false e|||a9 false m)|||a.a0)|||a.s0:=by
         rw [u,v9,K5,l9,<- Jj n];apply ar;intro j;simp only [aq,c7,c0]
         cases (a9 false e).testBit j <;> cases (a9 false m).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [p];exact q
      . simp only [hr,decide_false];exact za r (Nat.le_of_not_lt hr)
     apply Nat.beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ae.mp hd).1;exact k _ rfl (Or.inl (Nat.beq_eq.mp hb))
     . have hb:=(ae.mp (ae.mp hk).1).2;exact k _ rfl (Or.inr (Nat.beq_eq.mp hb))
    simp only [o,hp',hg',hf',↓reduceIte];rw [ad];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ae.mp hd;simp only [hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ae.mp hk;obtain ⟨h2',zb⟩:=ae.mp h1';obtain ⟨ha,z0⟩:=ae.mp h2';simp only [ha,z0,zb,hn,↓reduceIte]
  . right
    have z1:a4 (a::e)=lor (a4 e) a.s0:=by
     change a.s0|||a4 e=a4 e|||a.s0;exact Nat.or_comm _ _
    rw [<- z1] at h2;exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
theorem Jh {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List E->Bool) (ws:List E)
  (zi:(ws.map E.tt).Nodup) (z:∀ w ∈ ws,b8 M pairs lanes w) (zh:Nat.succ sz=e) :
  (g7 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   C5 M (2^pairs.length - 1) f (shiftRight f 5) (a4 ws) ls pz o ws (c8 ws)=true:=by
 have za:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have z2:ble sz e=true:=Nat.ble_eq.mpr (by omega);have z1:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have zd:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have zc:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zh;have zb:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i7 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (lor (Z k) (Z l)) (f9 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   g5 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true /\
   w5 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:b8 M pairs lanes a:=z a (q ▸ by simp)
  have m:b8 M pairs lanes b:=z b (q ▸ by simp)
  cases p <;> (
   unfold i7 at h
   simp only [ac,↓reduceIte,za,z2,z1,zd,zc,zb,
    ah,ai,aj,ak,al,an,j8] at h
   first
   | (
    cases j:g5 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j2 (land a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j5,j6,ad] at h)
   | (
    cases j:g5 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j3 M (lor a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j5,j6,ad] at h)
   refine ⟨j,?_⟩;simp only [w5,ac,↓reduceIte];rw [Y];apply g3 t;rw [Y,Y,Y,Y,Y,b9,b9,b9,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- j8] at hb;apply g3 hb;apply g3 hf;rw [Y,Y]
     (first | unfold g1 | unfold g2);simp only [Y,j1,i2];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ae.mp h2;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zg,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- j8] at hb;apply g3 hb;rw [Y];apply g3 zg;rw [Y,Y];simp only [<- j8] at v;apply g3 v
     first
     | (have hd:=v5 (2^pairs.length - 1) (f0 f false a b) a k l (c8 i);simp only [f0,ac,↓reduceIte,i2] at hd;rw [<- hd] at u)
     | (have hd:=v5 (2^pairs.length - 1) (f0 f true a b) a k l (c8 i);simp only [f0,ac,↓reduceIte,i2] at hd;rw [<- hd] at u)
     apply g3 u;apply g3 hf;(first | unfold g1 | unfold g2);simp only [Y,j1,i2];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ae.mp h3;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zf,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- j8] at hb;apply g3 hb;rw [Y];apply g3 zf;rw [Y,Y];simp only [<- j8] at v;apply g3 v
     first
     | (have hd:=v5 (2^pairs.length - 1) (f0 f false a b) b k l (c8 i);simp only [f0,ac,↓reduceIte,i2] at hd;rw [<- hd] at u)
     | (have hd:=v5 (2^pairs.length - 1) (f0 f true a b) b k l (c8 i);simp only [f0,ac,↓reduceIte,i2] at hd;rw [<- hd] at u)
     apply g3 u;apply g3 hf;(first | unfold g1 | unfold g2);simp only [Y,j1,i2];exact hn
   . right;right;right;obtain ⟨z0,h2'⟩:=ae.mp h4;obtain ⟨y,hn⟩:=ae.mp h2'
     first
     | (
      have hc:=(D8 (f0 f false a b) a b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (a4 ws) (xor (land a.lo b.lo) (land a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (T7 z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,ap,n.hlo,m.hlo,n9,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,ap,n.hhi,m.hhi,n8,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g3 ze)
     | (
      have hc:=(D8 (f0 f true a b) a b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (a4 ws) (xor (lor a.lo b.lo) (lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (T7 z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g4,aq,n.hlo,m.hlo,n9,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g4,aq,n.hhi,m.hhi,n8,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g3 ze)
     rw [Y];apply g3 y;rw [Y];apply g3 z0;apply g3 hf;rw [Y];(first | unfold g1 | unfold g2);simp only [Y,j1,i2];exact hn)
 unfold C5
 exact J3 M (2^pairs.length - 1) f e sz ls pz o ws zi _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x false a b k l i q h;exact ⟨hp,by simpa only [w5,Y,ac,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x true a b k l i q h;exact ⟨hp,by simpa only [w5,Y,↓reduceIte] using hd⟩)
theorem Jg (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List E->Bool) (ws:List E)
  (zb:(ws.map E.tt).Nodup) :
  (g7 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   C4 m m60 f (shiftRight f 5) ls pz n ws (c8 ws)=true:=by
 have z:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have y:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have x:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z1:beq e e=true:=Nat.beq_eq.mpr rfl;have z0:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i7 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (Z k) (Z l)) (f9 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g5 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   w4 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold i7 at h
   simp only [ac,↓reduceIte,z,y,x,z1,z0,
    ah,ai,aj,ak,al,an,j8] at h
   first
   | (
    cases j:g5 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j2 (land a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j5,j6,ad,Bool.or_false] at h)
   | (
    cases j:g5 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j3 m (lor a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j5,j6,ad,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [w4,ac,↓reduceIte];rw [Y];apply g3 p;rw [Y,Y,Y,Y,Y,b9,b9,ad,ad];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=ae.mp h1;obtain ⟨hb,u⟩:=ae.mp h1';obtain ⟨v,hn⟩:=ae.mp h2';rw [Y];simp only [<- j8] at hb;apply g3 hb;rw [Y];simp only [<- j8] at u;rw [<- b9] at u;apply g3 u
     first
     | (have hd:=E1 m60 (f0 f false a b) k l (c8 i);simp only [f0,ac,↓reduceIte,i2] at hd;rw [<- hd] at v)
     | (have hd:=E1 m60 (f0 f true a b) k l (c8 i);simp only [f0,ac,↓reduceIte,i2] at hd;rw [<- hd] at v)
     apply g3 v;apply g3 hf;(first | unfold g1 | unfold g2);simp only [Y,j1,i2];exact hn
   . right;left;obtain ⟨za,h2'⟩:=ae.mp h2;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(v7 (f0 f false a b) a k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(v7 (f0 f true a b) a k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g3 q;rw [Y];apply g3 za;apply g3 hf;rw [Y]
     (first | unfold g1 | unfold g2);simp only [Y,j1,i2];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=ae.mp h3;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(v7 (f0 f false a b) b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(v7 (f0 f true a b) b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g3 q;rw [Y];apply g3 z2;apply g3 hf;rw [Y]
     (first | unfold g1 | unfold g2);simp only [Y,j1,i2];exact hn)
 unfold C4
 exact J3 m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [w4,Y,ac,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [w4,Y,↓reduceIte] using hd⟩)
theorem Ji (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List E->Bool) (ws:List E)
  (z2:(ws.map E.tt).Nodup) (hsz:Nat.succ sz < e) :
  (g7 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   C6 k m60 f (shiftRight f 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) n ws (c8 ws)=true:=by
 have x:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have v:ble sz e=true:=Nat.ble_eq.mpr (by omega);have u:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (i7 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (Z l) (Z m)) (f9 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g5 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   w6 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold i7 at h
   simp only [ac,↓reduceIte,x,v,u,z,y,
    ah,ai,aj,ak,al,an,j8] at h
   first
   | (
    cases i:g5 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j2 (land a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j5,j6,ad] at h)
   | (
    cases i:g5 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j3 k (lor a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j5,j6,ad] at h)
   refine ⟨i,?_⟩;simp only [w6,ac,↓reduceIte];rw [Y];apply g3 p;rw [Y,Y,Y,Y,b9,b9,b9,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- j8] at hb;apply g3 hb;apply g3 hf;rw [Y,Y]
     (first | unfold g1 | unfold g2);simp only [Y,j1,i2];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ae.mp h2;obtain ⟨z1,hb⟩:=ae.mp h1';simp only [<- j8] at hb;apply g3 hb;rw [Y];apply g3 z1;apply g3 hf;rw [Y,Y]
     (first | unfold g1 | unfold g2);simp only [Y,j1,i2];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ae.mp h3;obtain ⟨z0,hb⟩:=ae.mp h1';simp only [<- j8] at hb;apply g3 hb;rw [Y];apply g3 z0;apply g3 hf;rw [Y,Y]
     (first | unfold g1 | unfold g2);simp only [Y,j1,i2];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=ae.mp h4;rw [Y];apply g3 t;apply g3 hf;rw [Y,Y]
     (first | unfold g1 | unfold g2);simp only [Y,j1,i2]
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=ae.mp h2';exact g3 za hn)
 unfold C6
 exact J3 k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [w6,Y,ac,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [w6,Y,↓reduceIte] using hd⟩)
theorem Jd {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (m k:ℕ) (nb:Bool) (st0:h9)
  (p:(st0.ws.map E.tt).Nodup) (n:∀ w ∈ st0.ws,b8 M pairs lanes w)
  (s:st0.ws.length <= k+4) :
  (q7 target st0.ws||(j9 M (2^pairs.length - 1) (f7 lanes.length) (k+2) (nb,st0)).any
   (fun q=>i4 M target m (2^pairs.length - 1) (f7 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i4 M target m (2^pairs.length - 1) (f7 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (f5 st0.ws) (Nat.succ (Nat.succ (k+2)))=true:=by
  rw [r8];exact Nat.ble_eq.mpr s
 cases nb
 . unfold i4 j9;simp only [ac,↓reduceIte,ah,ak,E3];unfold F4;simp only [Y,b9,c0,F7,l4,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases hc:beq (a9 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢
       cases l:beq (f5 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [l,↓reduceIte,ac]
         have x:f5 st0.ws <= Nat.succ (k+2):=by
          rw [r8] at l ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at l;cases l
          omega
         rw [T8 M (2^pairs.length - 1) (f7 lanes.length) (Nat.succ (k+2)) (f5 st0.ws) st0.ls st0.pz _ st0.ws x];exact e
       . simp only [l,↓reduceIte];rw [Nat.beq_eq.mp l] at e;rw [E4 M (2^pairs.length - 1) (f7 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold i4 j9;simp only [↓reduceIte,ag,al,E3];unfold F8;simp only [Y,b9,c0,F7,V5,l4,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases f:beq (f5 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [f,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad] at e ⊢;have r:f5 st0.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at f;cases f
       rw [r8] at r
       cases j:beq (f5 st0.ws) (Nat.succ (k+2))
       . simp only [j,↓reduceIte,ac];have hne0:st0.ws.length≠k+3:=fun he=>by rw [r8,Nat.beq_eq.mpr he] at j;cases j
         cases i:beq (Nat.succ (f5 st0.ws)) (Nat.succ (k+2))
         . simp only [i,↓reduceIte,ac,ad];have hne1:Nat.succ st0.ws.length≠k+3:=fun he=>by rw [r8,Nat.beq_eq.mpr he] at i;cases i
           have v:Nat.succ (f5 st0.ws) < Nat.succ (k+2):=by rw [r8];omega
           rcases e with hb | hu
           . left;exact Ji M (2^pairs.length - 1) (f7 lanes.length) (Nat.succ (k+2)) (f5 st0.ws) st0.ls st0.pz _ st0.ws p v hb
           . right;rw [<- l4];exact J4 (f7 lanes.length) (Nat.succ (k+2)) (f5 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [r8];omega) (Nat.ble_eq.mpr (by rw [r8];omega)).symm st0.ws [] rfl hu
         . simp only [i,↓reduceIte,ad];have t:Nat.succ (f5 st0.ws)=Nat.succ (k+2):=Nat.beq_eq.mp i;rcases e with hb | hu
           . left;rw [<- l4];exact Jh (f7 lanes.length) (Nat.succ (k+2)) (f5 st0.ws) st0.ls st0.pz _ st0.ws p n t hb
           . right;rw [<- l4];exact J4 (f7 lanes.length) (Nat.succ (k+2)) (f5 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [r8];omega) (Nat.ble_eq.mpr (by rw [r8];omega)).symm st0.ws [] rfl hu
       . simp only [j,↓reduceIte,ad];have u:f5 st0.ws=Nat.succ (k+2):=Nat.beq_eq.mp j;rcases e with hb | hu
         . left;rw [u] at hb;exact Jg M (2^pairs.length - 1) (f7 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws p hb
         . right
           have z:false=ble (Nat.succ (f5 st0.ws)) (Nat.succ (k+2)):=by
            cases y:ble (Nat.succ (f5 st0.ws)) (Nat.succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp y;omega
           rw [<- l4];exact J4 (f7 lanes.length) (Nat.succ (k+2)) (f5 st0.ws) st0.ls st0.pz false _ st0.ws n (by omega) z st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (a9 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢;rw [Nat.beq_eq.mp f] at e;rw [E4 M (2^pairs.length - 1) (f7 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma Kc {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (qg:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j0 (c9 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List E}
  (qz:(ws.map E.tt).Nodup) (qw:∀ w ∈ ws,b8 M pairs lanes w)
  (qq:o5 avM_fn lanes (k+3) nb.toNat pz ws)
  (xy:l5 (c9 M) (e9 M) target nb.toNat ls zs (ws.map E.tt).toFinset)
  (yw:zs.length <= k+3) (ue:ws.map E.tt≠[target]) :
  ∃ (c:h9) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     a9 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ g7 M (2^pairs.length - 1) (f7 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g7 M (2^pairs.length - 1) (f7 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ r0 M (2^pairs.length - 1) (f7 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b8 M pairs lanes w) /\
    o5 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l5 (c9 M) (e9 M) target nb'.toNat c.ls zs' (c.ws.map E.tt).toFinset:=by
 have yt:=m1 xy
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=D9 qz xy;exact absurd (by simp [hx]) ue
 | cons z zs' =>
  let m60:=2^pairs.length - 1;let gd:=f7 lanes.length
  have qo:∀ l < lanes.length,32 <= a8 pz l :=
   (v6 lanes.length pz qq.1).mp (B3 qg qz qw qq yt yw)
  have hle':zs'.length <= k+2:=by simp only [List.length_cons] at yw;omega
  have zt:∀ (nu_c:ℕ) (f:Finset ℕ) (zo:g8 (c9 M) (e9 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ x0 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zo chkT chkS cls cpz cws hnc q z1 hT hS;unfold x0;cases chkT
   . simp only [ac,↓reduceIte]
     cases chkS
     . simp
     . have hd:=J2 hp hnc q (z1 ▸ zo) hle' (hS rfl);simp [hd,m60]
   . have h0:=x4 hp hnc q (z1 ▸ zo) hle' (hT rfl);simp [h0,m60]
  rcases xy with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,yn,rfl,hz⟩,qt,qh,hs,rfl⟩,ze⟩ |
            ⟨ub,⟨A,f,⟨a_tt,rfl,hz⟩,qt,qh,hs,rfl⟩,ze⟩⟩
  . have zo:=m1 ze;have qk:z ∉ f:=fun hm=>qh (hs ▸ Finset.mem_union_right _ hm);have qc:=m2 zo;rw [Finset.card_insert_of_notMem qk] at qc;have qv:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));have ym:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨wa,xi,rfl⟩:=List.mem_map.mp qv;obtain ⟨wb,xh,rfl⟩:=List.mem_map.mp ym;have yp:wa≠wb:=fun he=>yn (congrArg E.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:E} {l0 l1 o:List E},
      nu_out <= nb.toNat ->
      ws=l0++(a::(l1++(b::o))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ c9 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l5 (c9 M) (e9 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z f->a9 d cws=m60) ->
      ∃ c ∈ g7 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b8 M pairs lanes w) /\
        o5 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l5 (c9 M) (e9 M) target nu_out c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d nu_out a b l0 l1 o yi qb xu hz' xx zz yl;have m:=m1 zz;let r:=l0++l1++o
     have u:ws.Perm (a::b::r):=by
      rw [qb];have p1:(l0++(a::(l1++(b::o)))).Perm (a::(l0++(l1++(b::o)))):=List.perm_middle
      have p2:(l0++(l1++(b::o))).Perm (b::(l0++l1++o)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=o))
      exact p1.trans (p2.cons a)
     have qa:((a::b::r).map E.tt).Nodup:=(u.map E.tt).nodup_iff.mp qz;have qf:a.tt ∉ r.map E.tt:=fun hm=>(List.nodup_cons.mp qa).1 (List.mem_cons_of_mem _ hm);have xf:b.tt ∉ r.map E.tt:=(List.nodup_cons.mp (List.nodup_cons.mp qa).2).1;have zx:(r.map E.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp qa).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp qa).1 (by simp [he]);have yf:ws.length=r.length+2:=by simpa using u.length_eq
     have z0:b8 M pairs lanes a:=qw a (u.mem_iff.mpr (by simp));have zw:b8 M pairs lanes b:=qw b (u.mem_iff.mpr (by simp));have zv:∀ w ∈ r,b8 M pairs lanes w:=fun w hw=>qw w (u.mem_iff.mpr (by simp [hw]));have t:=Finset.mem_filter.mp hz'
     have yk:q0 M z ws=true :=
      U0 t.2.1 t.2.2 (fun hm=>qh (List.mem_toFinset.mpr hm))
     have yh:g5 ls a.tt b.tt z=true:=Mg ls a.tt b.tt z xx
     have yr:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at t;rcases t.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zn⟩:=yr;let zlo:=if e then a.lo|||b.lo else a.lo&&&b.lo;let zhi:=if e then a.hi|||b.hi else a.hi&&&b.hi;let zs1:=zlo^^^zhi;let zs0:=zlo&&&zs1;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let za0:=zs1^^^zs0;let znc:=l8 lanes.length^^^zc;let nw:E:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have zk:b8 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,ac] at zn zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst zn;exact Mi z0 zw
      . subst zn;exact Mx z0 zw
     have zp:∀ v,v ∈ r.map E.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have xe:(ws.map E.tt).toFinset=insert a.tt (insert b.tt (r.map E.tt).toFinset):=by
       ext x;simp [(u.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map E.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
       rw [<- xe,<- xu]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>qf (h ▸ hv);have h2:v≠b.tt:=fun h=>xf (h ▸ hv);rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);let keepB:Bool:=decide (b.tt ∈ f);let pz0:=(pz+(a.c&&&b.c)) - nw.c;have xa:=Hh (nw:=nw) e z0 zw zn rfl hz' u (Ii qq yi) qo keepA keepB;have zf:=xa.1;have zg:=xa.2.1
     have xg:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,b8 M pairs lanes w) /\
       (cws.map E.tt).toFinset=insert z f/\cws.length <= k+3:=by
      have zu:z ∉ r.map E.tt:=fun hm=>qk (zp z |>.mp hm).1;have qr:z≠a.tt:=fun he=>qh (xu ▸ by simp [he])
      have xr:z≠b.tt:=fun he=>qh (xu ▸ by simp [he])
      cases zr:keepA <;> cases xm:keepB
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using xm
        have s:((nw::r).map E.tt).Nodup:=List.nodup_cons.mpr ⟨zu,zx⟩
        have zi:((nw::r).map E.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have n:(nw::r).length <= k+3:=by
         rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem qk];omega
        exact ⟨nw::r,pz0,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;exact zv w hw,zi,n⟩
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using xm
        have s:((nw::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xr,zu],List.nodup_cons.mpr ⟨xf,zx⟩⟩
        have zi:((nw::b::r).map E.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have n:(nw::b::r).length <= k+3:=by
         rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem qk];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using xm
        have s:((nw::a::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,qr,zu],List.nodup_cons.mpr ⟨qf,zx⟩⟩
        have zi:((nw::a::r).map E.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have n:(nw::a::r).length <= k+3:=by
         rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem qk];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using xm
        have s:((nw::a::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,qr,xr,zu],List.nodup_cons.mpr ⟨by simp [hab',qf],List.nodup_cons.mpr ⟨xf,zx⟩⟩⟩
        have zi:((nw::a::b::r).map E.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have n:(nw::a::b::r).length <= k+3:=by
         rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem qk];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
     obtain ⟨cws,cpz,zm,zj,hnc,q,z1,n⟩:=xg;have hstep_inv':o5 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zm,zj];exact zf
     have y:cpz&&&gd=gd:=B3 qg hnc q hstep_inv' (z1 ▸ m) hle'
     have qm:pz0&&&gd=gd:=by
      rw [v6 lanes.length pz0 zg];intro l hl;have xk:=(v6 lanes.length cpz hstep_inv'.1).mp y l hl
      have hsub_le:a8 cpz l <= a8 pz0 l:=by
       rw [zj];have zl:=n7 z0;have qj:=n7 zw
       have yo:∀ j < lanes.length,31 <= a8 pz0 j:=by
        intro j hj;have hq:a8 pz0 j+a8 nw.c j=a8 pz j+a8 (a.c&&&b.c) j:=(xa.2.2 j hj).2;have:=qo j hj;have:=(n7 zk).2 j hj |>.1;omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(k3 lanes.length pz0 b.c zg qj.1 (fun j hj=>by
          have:=yo j hj;have:=(qj.2 j hj).1;omega)).2 l hl];omega
       . rw [(k3 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=yo j hj;have:=(zl.2 j hj).1;omega)).2 l hl];omega
       . have xv:=k3 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=yo j hj;have:=(zl.2 j hj).1;omega)
         have u2:=k3 lanes.length (pz0 - a.c) b.c xv.1 qj.1 (fun j hj=>by
          rw [xv.2 j hj];have:=yo j hj;have:=(zl.2 j hj).1;have:=(qj.2 j hj).1;omega)
         rw [u2.2 l hl,xv.2 l hl];omega
      omega
     have yb:a9 d cws=m60:=yl cws hnc q z1
     have zq:lor (lor (lor 0 (a9 d l0)) (a9 d l1)) (a9 d o)=a9 d r:=by
      simp [r,v9,Nat.or_assoc]
     have yq:⟨z,cpz,cws⟩ ∈ i7 M m60 gd d (k+3) ws.length ls pz ws a b (c7 d a) (c7 d b)
       (lor (lor 0 (a9 d l0)) (a9 d l1)) r o e:=by
      unfold i7
      have hpor':g5 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simpa [g9,g4,<- zn] using yh
      have hfr':(if e then j3 M z ws else j2 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,ac]
       . exact Hm yk
       . exact Hu yk
      have yy:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(qg p hp).2.1 (by rw [h0,Nat.and_zero])
      have xw:(if e then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Jz yy z0 zw qq.1 qo (fun l hl=>(qq.2 l hl).1) e;simpa [pz0,nw,zc,za,zb] using h1
      have xd:beq (land pz0 gd) gd=true:=Nat.beq_eq.mpr qm;simp only [hpor',xw,xd,ag,ac,↓reduceIte]
      have qe:lor (lor (lor (lor 0 (a9 d l0)) (a9 d l1)) (a9 d o)) (if d then zs1 else zs0) =
        c7 d nw|||a9 d r:=by
       rw [zq,g4,Nat.or_comm];cases d <;> rfl
      have qu:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:E)=nw:=by
       have u1:gd>>>5=l8 lanes.length:=Ij lanes.length
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simp [nw,zn,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,u1,g9,g4,p7]
      have ys:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zn]
      have xp:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have xq:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have xo:lor (lor (lor (lor 0 (a9 d l0)) (a9 d l1)) (a9 d o))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        c7 d nw|||a9 d r:=by
       cases e <;> simpa [zlo,zhi,zs1,zs0,g9,g4,p7] using qe
      rw [qu,ys,xo,zq,xq,xp];simp only [hfr',ag,ac,↓reduceIte,List.mem_append]
      cases zr:keepA <;> cases xm:keepB <;> simp only [zr,xm] at zm zj
      . subst zm;subst zj;left;left;left;have zh:ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 <= k+3;simp at n;omega);have z2:beq (c7 d nw|||a9 d r) m60=true:=by simpa [Nat.beq_eq,l9] using yb
        have yz:(!(d&&beq ws.length (k+3))||(beq (lor (a9 d r) nw.s0) m60||beq (lor (a9 d r) nw.a0) m60))=true:=by
         cases yc:d&&beq ws.length (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yv⟩:=ae.mp yc;have hlen0':=Nat.beq_eq.mp yv;exact Iw hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,z2,yz,Bool.and_self,↓reduceIte]
        exact zt nu_out f m false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc q z1 (by simp)
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (c7 d nw|||a9 d r) (c7 d b)) m60=true:=by
         rw [Nat.beq_eq,g4,<- yb,l9,l9];apply ar;intro i;simp only [aq]
         cases (c7 d nw).testBit i <;> cases (a9 d r).testBit i <;> cases (c7 d b).testBit i <;> rfl
        have xs:(!(d&&beq (Nat.succ ws.length) (k+3))||t7 m60 (a9 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yc:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xb⟩:=ae.mp yc;have hlen1':=Nat.beq_eq.mp xb;exact T6 hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,xs,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc q z1
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (c7 d nw|||a9 d r) (c7 d a)) m60=true:=by
         rw [Nat.beq_eq,g4,<- yb,l9,l9];apply ar;intro i;simp only [aq]
         cases (c7 d nw).testBit i <;> cases (a9 d r).testBit i <;> cases (c7 d a).testBit i <;> rfl
        have xs:(!(d&&beq (Nat.succ ws.length) (k+3))||t7 m60 (a9 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases yc:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xb⟩:=ae.mp yc;have hlen1':=Nat.beq_eq.mp xb;exact T6 hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,xs,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc q z1
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr y;simp only [zh,zy,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq (Nat.succ ws.length) (k+3)) (d&&beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc q z1
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
     have xl:⟨z,cpz,cws⟩ ∈ g7 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have xt:⟨z,cpz,cws⟩ ∈ g7 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::o)))) [] 0:=by
       apply Hw l0 [] 0 l1 o ⟨z,cpz,cws⟩;have ua:f9 (l0.reverse++[]) l1.reverse o=r:=by simp [f9,r]
       rw [ua]
       cases e
       . exact Or.inl yq
       . exact Or.inr yq
      rwa [<- qb] at xt
     exact ⟨⟨z,cpz,cws⟩,xl,zs',hle',hnc,q,hstep_inv',z1 ▸ zz⟩
    have qn:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases qt with h0 | hm | yu
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr yu))
    by_cases qd:(!nb||beq ws.length (k+4))=true
    . have qy:a9 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp qd with hnb0 | qs
       . cases nb with
         | false=>exact J6 hp qw yt
         | true=>simp at hnb0
       . exact x4 hp qz qw yt yw (Nat.beq_eq.mp qs)
      have zd:l5 (c9 M) (e9 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp qd with hnb0 | qs
       . cases nb with
         | false=>simpa using ze
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp qs
         have hwr:ws.length <= f.card+2:=by
          rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup qz,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have yx:(insert z f).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem qk];omega
         exact Hp ze yx
      have qi:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b8 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z f->a9 false cws=m60:=fun cws _ q z1 =>
       J6 hp q (z1 ▸ m1 zd)
      obtain ⟨l0,l1,o,qb | qb⟩:=V6 xi xh yp
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qb hs hz qn zd qi;exact ⟨c,false,by simp [qd,qy,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qb (by rw [hs,Finset.pair_comm]) (V3 M wa.tt wb.tt ▸ hz) (by tauto) zd qi;exact ⟨c,false,by simp [qd,qy,hc,m60,gd],rest_ex⟩
    . have uc:nb=true:=by
       cases nb with
       | false=>simp at qd
       | true=>rfl
      subst uc
      have qx:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact qd (by simp [hb])
      obtain ⟨l0,l1,o,qb | qb⟩:=V6 xi xh yp
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qb hs hz qn ze (fun _ _ q z1=>y5 hp q (z1 ▸ zo));exact ⟨c,true,by simp [qx,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qb (by rw [hs,Finset.pair_comm]) (V3 M wa.tt wb.tt ▸ hz) (by tauto) ze (fun _ _ q z1=>y5 hp q (z1 ▸ zo));exact ⟨c,true,by simp [qx,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at ub
    | true =>
     have zd:l5 (c9 M) (e9 M) target 0 z zs' (insert z f):=by simpa using ze
     have ql:=m1 zd;have qk:z ∉ f:=fun hm=>qh (hs ▸ Finset.mem_union_right _ hm);have qc:=m2 ql;rw [Finset.card_insert_of_notMem qk] at qc;have qv:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨a,yd,rfl⟩:=List.mem_map.mp qv;have t:=Finset.mem_filter.mp hz;have qp:z=M^^^a.tt:=Finset.mem_singleton.mp t.1
     have ye:ws.length <= k+3:=by
      rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup qz,hs];have:=Finset.card_union_le ({a.tt}:Finset ℕ) f;rw [Finset.card_singleton] at this;omega
     have yk:q0 M z ws=true :=
      U0 t.2.1 t.2.2 (fun hm=>qh (List.mem_toFinset.mpr hm))
     have yg:x1 ls a.tt z=true:=Lr ls a.tt z (by
      rcases qt with h0 | hm | yu
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr yu))
     obtain ⟨l0,o,qb⟩:=List.append_of_mem yd;let r:=l0++o;have u:ws.Perm (a::r):=by rw [qb];exact List.perm_middle
     have xj:((a::r).map E.tt).Nodup:=(u.map E.tt).nodup_iff.mp qz;have qf:a.tt ∉ r.map E.tt:=(List.nodup_cons.mp xj).1;have zx:(r.map E.tt).Nodup:=(List.nodup_cons.mp xj).2;have yf:ws.length=r.length+1:=by simpa using u.length_eq
     have z0:b8 M pairs lanes a:=qw a yd;have zv:∀ w ∈ r,b8 M pairs lanes w:=fun w hw=>qw w (u.mem_iff.mpr (by simp [hw]));let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zk:b8 M pairs lanes nw:=by
      subst qp;exact Mj (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qg p h).1) z0
     have zp:∀ v,v ∈ r.map E.tt<->v ∈ f/\v≠a.tt:=by
      intro v
      have xe:(ws.map E.tt).toFinset=insert a.tt (r.map E.tt).toFinset:=by
       ext x;simp [(u.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map E.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- xe,<- hs]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have yj:v≠a.tt:=fun h=>qf (h ▸ hv);rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 yj
        . exact ⟨hr,yj⟩
      . rintro ⟨hv,yj⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 yj
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);have xa:=Hn (nw:=nw) (fun p h=>(qg p h).1) z0 qp rfl hz u qq qo keepA;have zf:=xa.1;have zg:=xa.2.1;have zu:z ∉ r.map E.tt:=fun hm=>qk (zp z |>.mp hm).1;have qr:z≠a.tt:=fun he=>qh (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r;let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have s:(cws.map E.tt).Nodup:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . exact List.nodup_cons.mpr ⟨zu,zx⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,qr,zu],List.nodup_cons.mpr ⟨qf,zx⟩⟩
     have q:∀ w ∈ cws,b8 M pairs lanes w:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact zk;exact zv w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;exact zv w hw
     have z1:(cws.map E.tt).toFinset=insert z f:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl
          by_cases h1:v=a.tt
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr ⟨hv,h1⟩)
     have n:cws.length <= k+3:=by
      rw [<- List.length_map E.tt,<- List.toFinset_card_of_nodup s,z1,Finset.card_insert_of_notMem qk];omega
     have y:cpz&&&gd=gd:=B3 qg s q zf (z1 ▸ ql) hle'
     have qm:(pz - a.c)&&&gd=gd:=by
      rw [v6 lanes.length (pz - a.c) zg];intro l hl;have xk:=(v6 lanes.length cpz zf.1).mp y l hl
      cases zr:keepA <;> simp only [cpz,zr,↓reduceIte,ac] at xk
      . exact xk
      . have zl:=n7 z0
        have xv:=k3 lanes.length (pz - a.c) a.c zg zl.1
         (fun j hj=>by rw [(xa.2.2 j hj).2];have:=qo j hj;have:=(zl.2 j hj).1;omega)
        rw [xv.2 l hl] at xk;omega
     have xc:a9 false cws=m60:=J6 hp q (z1 ▸ ql)
     have zq:lor (lor 0 (a9 false l0)) (a9 false o)=a9 false r:=by
      simp [r,v9]
     have ud:⟨z,cpz,cws⟩ ∈ y9 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (a9 false l0)) r o:=by
      unfold y9;have hpor':x1 ls a.tt (xor M a.tt)=true:=by simpa [p7,<- qp] using yg
      have hpz0':beq (land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr qm;have hfr':q0 M (xor M a.tt) ws=true:=by simpa [p7,<- qp] using yk
      simp only [hpor',ag,ac,↓reduceIte,hpz0',hfr',List.mem_append]
      have qu:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:E)=nw:=by
       simp [nw,qp,p7]
      have qe:lor (lor (lor 0 (a9 false l0)) (a9 false o)) a.a0 =
        c7 false nw|||a9 false r:=by
       rw [zq,g4,Nat.or_comm];rfl
      rw [qu,qe,show xor M a.tt=z from qp.symm]
      cases zr:keepA <;> simp only [cws,cpz,zr,↓reduceIte,ac] at s q z1 n y xc ⊢
      . left;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr ye;have z2:beq (c7 false nw|||a9 false r) m60=true:=by simpa [Nat.beq_eq,l9] using xc
        simp [zh,z2]
      . right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (c7 false nw|||a9 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,g4,<- xc,l9,l9];apply ar;intro i;simp only [aq]
         change ((c7 false nw).testBit i||(a9 false r).testBit i||(c7 false a).testBit i) =
             ((c7 false nw).testBit i||((c7 false a).testBit i||(a9 false r).testBit i))
         cases (c7 false nw).testBit i <;> cases (a9 false r).testBit i <;> cases (c7 false a).testBit i <;> rfl
        simp only [zh,zy,z2,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have ya:⟨z,cpz,cws⟩ ∈ r0 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have xt:⟨z,cpz,cws⟩ ∈ r0 M m60 gd (k+3) ws.length ls pz ws (l0++(a::o)) [] 0:=by
       apply Jb l0 [] 0 o ⟨z,cpz,cws⟩;simpa [r] using ud
      rwa [<- qb] at xt
     have xz:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [xz,ya,m60,gd],zs',hle',s,q,zf,z1 ▸ zd⟩
theorem T3 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (y:target≠0) (v:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (u:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j0 (c9 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,b8 M pairs lanes w) ->
   o5 avM_fn lanes k nb.toNat pz ws ->
   l5 (c9 M) (e9 M) target nb.toNat ls zs (ws.map E.tt).toFinset ->
   zs.length <= k ->
   i4 M target (M^^^target) (2^pairs.length - 1) (f7 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=D9 f e
  cases nb <;> simp [i4,r6,x2,V1,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold i4 r6;simp only [x2,ac,↓reduceIte];exact J7 f (m1 e) h
   . unfold i4 r6;simp only [x2,↓reduceIte];exact J7 f (m1 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold i4 r6;simp only [x2,ac,↓reduceIte];exact S9 f (fun w hw=>(o w hw).sub) y v (m1 e) h
    . unfold i4 r6;simp only [x2,↓reduceIte];exact S9 f (fun w hw=>(o w hw).sub) y v (m1 e) h
   | succ k =>
    intro nb ls pz zs ws f o z e h
    have m:ws.length <= k+4:=by
     have hc:=m2 (m1 e);rw [List.toFinset_card_of_nodup f,List.length_map] at hc;omega
    apply Jd (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o m
    rw [ad]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [V1,hg]
    . right;obtain ⟨c,nb',l,zs',hle',hnc,n,j,i⟩:=Kc hp u f o z e h hg;unfold j9;simp only [r8]
      by_cases q:(!nb||beq ws.length (k+4))=true
      . simp only [q,↓reduceIte] at l ⊢;obtain ⟨r,rfl,t⟩:=l;have s:beq (a9 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [s,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,t,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
      . simp only [q,ac,↓reduceIte,ao,List.any_map,Function.comp_def,ad,List.any_eq_true] at l ⊢;rcases l with ⟨rfl,t⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,t,ih true c.ls c.pz zs' c.ws hnc n j i hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
def u3 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*u3 tt rest
def u4 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*u4 tt rest
lemma Ic (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  C1 (u3 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [u3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold u3;have f:(if beq (land tt p.1) 0 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m6];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*u3 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [Nat.beq_eq,g9] using he
    | succ l =>
     rw [m5]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*u3 tt e)/64 =
       u3 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Id (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  C1 (u4 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [u4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold u4;have f:(if beq (land tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m6];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*u4 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [Nat.beq_eq,g9] using he
    | succ l =>
     rw [m5]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*u4 tt e)/64 =
       u4 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma C0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (o:∀ w ∈ ws,b8 M pairs lanes w) (i:ws.length <= 63) :
  e8 ws < 64^lanes.length /\
  ∀ l < lanes.length,a8 (e8 ws) l=f8 ws l/\f8 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e8,f8,F3],by simp [f8]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,b8 M pairs lanes x:=fun x hx=>o x (List.mem_cons_of_mem _ hx);have ⟨n,h⟩:=ih m (by simp only [List.length_cons] at i;omega);have f:=n7 k
  have j:=J1 lanes.length w.c (e8 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [List.length_cons] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change a8 (w.c+e8 e) l=a8 w.c l+f8 e l /\
   a8 w.c l+f8 e l <= e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def h8:ℕ:=36
def a1:ℕ:=68719476735
def f6:ℕ:=9810208166
lemma Ll:a1=2^h8 - 1:=by decide +kernel
lemma w3 (r:ℕ):a1.testBit r=decide (r < h8):=by
 rw [Ll,au]
def V7:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Oj (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def v0:List (List Bool):=V7.map Oj
def a6:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Q0 (M:ℕ):Finset ℕ:=(a6.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d4 (M k:ℕ):Prop:=¬ j0 (c9 M) (e9 M) (f6&&&M) k 1 (Q0 M)
def z7 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M &&
 beq w.lo (p4 pairs w.tt)&&beq w.hi (p3 pairs w.tt) &&
 beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1) &&
 beq w.a0 (xor w.s1 w.s0) &&
 beq w.a (u3 w.tt lanes)&&beq w.b (u4 w.tt lanes) &&
 beq w.c (lor w.a w.b)&&beq w.nc (xor (l8 lanes.length) w.c)
def A7 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=p4 pairs w
 let hi:=p3 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=u3 w lanes
 let b:=u4 w lanes
 let c:=lor a b
 let nc:=xor (l8 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def q6:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then q6 xs acc else q6 xs (x::acc)
lemma F2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:z7 M pairs lanes w=true):b8 M pairs lanes w:=by
 unfold z7 at h;simp only [af,Bool.not_eq_true',Nat.beq_eq,g9,g4,p7] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Ic w.tt lanes
 . rw [hb];exact Id w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f2 (E:List (List Bool)) (i:ℕ):ℕ:=r9 (E.map fun w=>w.getD i false)
theorem Jm (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem r5 (E:List (List Bool)) (i r:ℕ) :
  (f2 E i).testBit r=(E.getD r []).getD i false:=by
 rw [f2,L7,Jm]
theorem M4 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem M3 {E:List (List Bool)} {r:ℕ} (h:E.length <= r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Jo {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Jn {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem U9 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>step w g)).getD r []=if r < E.length then step (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem M9 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f2 (E.map (fun w=>step w g)) i=f2 E i:=by
 apply ar;intro r;rw [r5,r5,U9]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Jo (by rw [hl _ (M4 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [M3 (Nat.le_of_not_lt h)]
theorem Ke {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L <= i):f2 E i=0:=by
 apply ar;intro r;rw [r5,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (M4 h)];exact hi)
 . rw [M3 (Nat.le_of_not_lt h)];rfl
theorem Lx {E:List (List Bool)} (hN:E.length=h8) (i r:ℕ) (hr:h8 <= r) :
  (f2 E i).testBit r=false:=by
 rw [r5,M3 (by omega)];rfl
lemma V4 {x:ℕ} (hx:∀ r,h8 <= r->x.testBit r=false):x&&&a1=x:=by
 apply ar;intro r;rw [ap,w3]
 by_cases h:r < h8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma V8 {x:ℕ} (hx:∀ r,h8 <= r->x.testBit r=false):x|||a1=a1:=by
 apply ar;intro r;rw [aq,w3]
 by_cases h:r < h8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def N0 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
theorem u6 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=h8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < h8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (h8 <= r->z.testBit r=false)) :
  f2 (E.map (fun w=>step w g)) L=z:=by
 apply ar;intro r;rw [r5,U9]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];have:=Jn (w:=E.getD r []) (g:=g);rw [hl _ (M4 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def W0:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def r7 (gs:List Gate):ℕ :=
 (gs.filter fun g=>W0 g.op).length
lemma He (C:Circuit):r7 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold r7 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Kg {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=h8) (av:Finset ℕ) (e:∀ i,i6 a1 av (f2 E i))
  (g:Gate) (hg:N0 g) :
  ∃ z,(i6 a1 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ c9 a1 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ e9 a1 a)) /\
   f2 (E.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Lx hN;have n:∀ r,h8 <= r->a1.testBit r=false:=fun r hr=>by rw [w3];simp;omega
 have hmk':∀ r,r < h8->a1.testBit r=true:=fun r hr=>by rw [w3];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨a1,Or.inl (Or.inr (Or.inl rfl)),u6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),u6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a1,Or.inl (Or.inr (Or.inl rfl)),u6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f2 E i,Or.inl (e i),u6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [r5,GateOp.eval],hi i r⟩
  . refine ⟨f2 E i,Or.inl (e i),u6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [r5,GateOp.eval],hi i r⟩
  . refine ⟨a1^^^f2 E i,?_,u6 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a1^^^f2 E i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a1^^^f2 E i=a1
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f2 E i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,r5,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f2 E i&&&f2 E j,?_,u6 hl hN _ _ ?_⟩
    . by_cases k:f2 E i&&&f2 E j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f2 E i&&&f2 E j=a1
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,Nat.and_comm,V4 (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,V4 (hi i)];exact e i
            . by_cases he:f2 E i=f2 E j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [r5,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f2 E i|||f2 E j,?_,u6 hl hN _ _ ?_⟩
    . by_cases k:f2 E i|||f2 E j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f2 E i|||f2 E j=a1
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,Nat.or_comm,V8 (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,Nat.or_zero];exact e i
            . rw [hj1,V8 (hi i)] at f;exact absurd rfl f
            . by_cases he:f2 E i=f2 E j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [r5,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a1^^^f2 E i,?_,u6 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a1^^^f2 E i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a1^^^f2 E i=a1
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f2 E i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,r5,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def C2 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>step w g)) E
theorem Le (gs:List Gate) :
  ∀ E,C2 gs E=E.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro E;simp [C2]
 | cons g gs ih=>intro E;show C2 gs (E.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Lf (gs:List Gate) (hg:∀ g ∈ gs,N0 g)
  (n:f6≠0) (m:f6≠a1) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=h8 ->
   (∀ i,i6 a1 av (f2 E i))->∀ o,f2 (C2 gs E) o=f6 ->
   j0 (c9 a1) (e9 a1) f6 gs.length (r7 gs) av:=by
 induction gs with
 | nil =>
  intro L E av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN e o ho;obtain ⟨z,hz,h⟩:=Kg hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 l]
  have hN':(E.map (fun w=>step w g)).length=h8:=by simp [hN]
  have f:r7 gs <= r7 (g::gs):=by
   unfold r7;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,i6 a1 av (f2 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [M9 hl g hi];exact e i
    exact Or.inl (x5 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,i6 a1 (insert z av) (f2 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [M9 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,p,z,hz,
     x5 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,i6 a1 (insert z av) (f2 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [M9 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:r7 (g::gs)=r7 gs+1:=by
     unfold r7;rw [List.filter_cons,if_pos (by simp [W0,k])];simp
    have j:r7 (g::gs) - 1=r7 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma My:v0.length=h8:=by decide +kernel
lemma V9:∀ w ∈ v0,w.length=12:=by decide +kernel
lemma B2:f6≠0/\f6≠a1/\f6&&&a1=f6:=by decide +kernel
lemma Mb:(List.range 12).all (fun i =>
 let x:=f2 v0 i
 beq x 0||beq x a1||(a6.map (fun u=>land u a1)).contains x)=true:=by decide +kernel
lemma Ma:r9 (V7.map (fun p=>(9810208166:ℕ).testBit (6*p.1.val+p.2.val)))=f6:=by decide +kernel
def E7 (i j w:Nat):Nat :=
 D6 (Nat.pow 2 i) fun pi=>D6 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma eZ (i j w:Nat):E7 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold E7;rw [x2,x2,G6,G6];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem In (i j w k:Nat) :
  (E7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [eZ]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h
   . simp only [if_neg h,Nat.testBit_xor,aq,Nat.testBit_two_pow_self,ak]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k;simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h.symm
   . simp only [if_neg h,Nat.testBit_xor,aq,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp [Nat.testBit_xor,aq,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def k5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>E7 i j (k5 xs w)
def K6:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (K6 xs)
theorem B0 (xs:List (Nat×Nat)) (w k:Nat) :
  (k5 xs w).testBit k=w.testBit (K6 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (In i j _ k).trans (ih _)
theorem Il (xs:List (Nat×Nat)):Function.Injective (k5 xs):=by
 intro x y eq;apply ar;intro k;obtain ⟨j,rfl⟩:=(K6 xs).surjective k;simpa only [B0] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Ik (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a&&&b)=k5 xs a&&&k5 xs b:=by
 apply ar;intro j;simp only [B0,ap]
theorem It (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a|||b)=k5 xs a|||k5 xs b:=by
 apply ar;intro j;simp only [B0,aq]
theorem Im (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a^^^b)=k5 xs a^^^k5 xs b:=by
 apply ar;intro j;simp only [B0,Nat.testBit_xor]
theorem Ie (xs:List (Nat×Nat)):k5 xs 0=0:=by
 apply ar;intro j;simp [B0]
theorem Hq (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j0 (c9 m) (e9 m) g k nu s ->
  j0 (c9 (k5 xs m)) (e9 (k5 xs m))
   (k5 xs g) k nu (s.image (k5 xs)):=by
 let f:=k5 xs;have fi:Function.Injective f:=Il xs;have z0:f 0=0:=Ie xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,i⟩ | ⟨j,a,ha,z,hz,i⟩)
  . exact Or.inl (ih nu s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (Ik xs a b))
      . rcases Finset.mem_singleton.mp h with rfl;exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (It xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ i
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl;exact Finset.mem_singleton.mpr (Im xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ i
def j4 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def N (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j0 (c9 M) (e9 M) (f6&&&M) k 1 (j4 M A)
def w9:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::w9 xs (am/2) else w9 xs (am/2)
def B (am:ℕ):List ℕ:=w9 a6 am
theorem Ig {M k:ℕ} (h:d4 M k):N M a6 k:=h
theorem T0 {M k:ℕ} (h:N M a6 k):d4 M k:=h
theorem Li {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j4 M A ⊆ j4 M A':=by
 intro x hx;simp only [j4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem R7 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':N M A' k):N M A k :=
 fun hb=>h' (y7 hb (Li h))
theorem Hx {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':N M A' k):N M A k :=
 R7 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem E6 (L:List ℕ):∀ (am a:ℕ),a ∈ w9 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [w9] at ha
 | cons x xs ih =>
  intro am a ha;simp only [w9] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Hg (am:ℕ) {M k:ℕ} (h:d4 M k):N M (B am) k :=
 R7 (fun a ha=>E6 a6 am a ha) h
def X (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j4 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l5 (c9 M) (e9 M) (f6&&&M) 1 0 zs S
theorem I7 {M K:ℕ} {A:List ℕ} (h:X M A K []) :
  N M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Is hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Jc (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:X M A' K req) (h2:X M A K (w::req)):X M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f;intro r hr;rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f;intro x hx;have h:=hS hx;simp only [j4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at h ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=h;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [ad,beq_iff_eq,List.contains_iff_mem] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def C3 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (land r M))
def i9 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=q8 M target (List.range h8)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (q6 raw []).map (A7 pairs lanes)
def u0 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List E)
  (A:List ℕ):Bool :=
 let pairs:=q8 M target (List.range h8)
 beq (land M a1) M &&
 beq target (land f6 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (f7 lanes.length) &&
 beq i (j7 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f6 p.1) 0&&!beq (land f6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map E.tt).Nodup &&
 e.all (z7 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map E.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def a3 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=q8 M target (List.range h8)
 beq (land M a1) M &&
 beq target (land f6 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (f7 lanes.length) &&
 beq h (j7 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f6 p.1) 0&&!beq (land f6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem Iy (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List E)
  (A:List ℕ) :
  u0 M target f m60 h i K lanes e A =
   (a3 M target f m60 h i K lanes &&
   decide (e.map E.tt).Nodup &&
   e.all (z7 M (q8 M target (List.range h8)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map E.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem U4:∀ (xs acc:List ℕ) (y:ℕ),y ∈ q6 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [q6]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc;rw [q6,if_pos hc,ih,List.mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [q6,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Iz:∀ (xs acc:List ℕ),acc.Nodup->(q6 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [q6];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [q6,if_pos hc];exact ih acc h
  . rw [q6,if_neg hc];exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Oi (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(A7 pairs lanes w).tt=w:=rfl
theorem Lc (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (A7 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Oi]
theorem V2 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (i9 M target lanes A).map E.tt =
   q6 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Lc _ _ _
theorem Kf {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  z7 M pairs lanes (A7 pairs lanes y)=true:=by
 unfold z7 A7;simp only [hy,h0,h1,ah,Nat.beq_refl,an]
theorem V0 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ i9 M target lanes A) :
  ∃ x ∈ A,w=A7 (q8 M target (List.range h8)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [i9,List.mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(U4 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,af,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem K4 {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a3 M target e m60 f i K lanes=true) :
  u0 M target e m60 f i K lanes (i9 M target lanes A) A=true:=by
 rw [Iy,h,ai];simp only [af,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [V2];exact Iz _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=V0 hw;exact Kf (by rw [g9,g9,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((i9 M target lanes A).map E.tt).contains (land x M))=true
   rw [V2]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply List.contains_iff_mem.mpr;apply (U4 _ _ _).mpr;left;simp only [List.mem_filter,List.mem_map,af,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=V0 hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Lj ha hl
theorem If {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:X M A K req'):X M A K req :=
 fun zs S j hS f i =>
  h zs S j hS (fun r hr=>f r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) i
theorem Ha {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K) :
  X M A K req:=by
 intro zs S f hS _ e;exact h (y7 (E8 (R5 (m1 e)) f (le_refl 1)) hS)
theorem U3 {M target qc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List E}
  {A req:List ℕ}
  (zp:u0 M target qc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>C3 M req l&&t6 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l5 (c9 M) (e9 M) target 1 0 zs (l.map E.tt).toFinset) :
  X M A K req:=by
 unfold u0 at zp
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g9,p7,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,qg⟩,qf⟩,hngoal⟩,qb⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have xa:target≠0:=fun he=>by simp [he] at qg
 have qz:target≠M:=fun he=>by simp [he] at qf
 let pairs:=q8 M target (List.range h8)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=K9 M target (List.range h8)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j0 (c9 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,qo⟩,qn⟩,qi⟩,_⟩:=zg p hp
  have z0:target&&&p.1=f6&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,ze]
  refine ⟨ze,?_,?_,qi,?_⟩
  . rw [z0];intro he;simp [he] at qo
  . rw [z0];intro he;simp [he] at qn
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy qp qa;rw [<- i] at qa;let l:=v.filter (fun w=>decide (w.tt ∈ S));have zu:l ∈ v.sublists:=List.mem_sublists.mpr List.filter_sublist
 have z1:(l.map E.tt).Nodup:=by
  have qh:(l.map E.tt).Sublist (v.map E.tt):=List.Sublist.map E.tt List.filter_sublist;exact zi.sublist qh
 have f:∀ w ∈ l,b8 M pairs lanes w:=fun w hw =>
  F2 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qx⟩,rfl⟩;exact qx
  . intro qm;have zj:=zy qm;simp only [j4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,qv,qu⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 qv
    . exact absurd h1 qu
    . obtain ⟨w,qd,zk⟩:=List.mem_map.mp m;exact ⟨w,⟨qd,zk.symm ▸ qm⟩,zk⟩
 have hpor':l5 (c9 M) (e9 M) target 1 0 zs (l.map E.tt).toFinset:=zo ▸ qa;have htr':=m1 hpor'
 have zq:l.length <= K+1:=by
  have:=m2 htr';rw [List.toFinset_card_of_nodup z1,List.length_map] at this;omega
 have ql:=E2 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=C0 f (by omega)
 have z2:=k3 lanes.length (j7 K lanes) (e8 l) ql.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=t _ m;rw [ql.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:o5 (fun M'=>j4 M' A) lanes K 1 (k - e8 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have xi:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,ql.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j4 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,qe⟩:=List.mem_map.mp (zc w zl)
  have qw:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- qe,Nat.and_assoc,Nat.and_comm M _,xi.1]
  rw [qw]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have qk:(k - e8 l)&&&j=j:=by
  rw [zw];exact B3 (avM_fn:=fun M'=>j4 M' A) z z1 f zv htr' o
 have xh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=y5 s f htr';rw [hl,w8] at h1
    have zt:0 < pairs.length:=by
     have qr:∃ b < h8,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply xa;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < h8
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have qj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,qj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,w3] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     have qs:∃ b < h8,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply qz;apply ar;intro b
      by_cases hb':b < h8
      . by_cases y:M.testBit b=true
        . have qy:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [qy,y]
        . have qj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,qj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,w3] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     obtain ⟨p,qi,xf,xe⟩:=qr;obtain ⟨q,xd,xc,xb⟩:=qs
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,J9,B9,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨qi,xf,xe⟩,q,⟨xd,xc,xb⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xg:t6 m60 j k K l=true:=by
  unfold t6;simp only [xh,ah,ai,af,Nat.ble_eq,Nat.beq_eq,g9];refine ⟨⟨⟨zq,qk⟩,?_⟩,?_⟩
  . rw [qb]
    cases qt:beq l.length (K+1)
    . simp only [ah];exact y5 s f htr'
    . simp only [ag];exact x4 s z1 f htr' o (Nat.beq_eq.mp qt)
  . split_ifs with h
    . rw [qb];exact J2 s z1 f htr' o h
    . rfl
 have zr:C3 M req l=true:=by
  simp only [C3,List.all_eq_true,g9,List.contains_iff_mem];intro r hr;have qq:=qp r hr;rw [<- zo] at qq;exact List.mem_toFinset.mp qq
 have zn:l ∈ v.sublists.filter (fun l=>C3 M req l&&t6 m60 j k K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,xg]⟩
 exact zz l zn zs o hpor'
theorem Hr {M target zc m60 m j K:ℕ} {lanes:List (ℕ×ℕ)} {e:List E}
  {A:List ℕ}
  (zp:u0 M target zc m60 m j K lanes e A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (zr:t6 m60 m j K e=true ->
   !i4 M target zc m60 m K true 0 (Nat.sub j (e8 e)) e=true) :
  X M A K A:=by
 unfold u0 at zp
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g9,p7,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zi,r⟩,qa⟩,zz⟩,zu⟩,zo⟩,zh⟩,zv⟩,hK15⟩,zj⟩,
  f⟩,zk⟩,ze⟩,z0⟩:=zp
 have ql:target≠0:=fun he=>by simp [he] at qa
 have qk:target≠M:=fun he=>by simp [he] at zz
 let pairs:=q8 M target (List.range h8)
 have o:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=K9 M target (List.range h8)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j0 (c9 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zf,qj⟩,qi⟩,qb⟩,_⟩:=zj p hp
  have z2:target&&&p.1=f6&&&p.1:=by
   rw [r,Nat.and_assoc,Nat.and_comm M p.1,zf]
  refine ⟨zf,?_,?_,qb,?_⟩
  . rw [z2];intro he;simp [he] at qj
  . rw [z2];intro he;simp [he] at qi
  . rw [z2];exact hL p hp
 have y:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zj p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S v zw qn zx;rw [<- r] at zx;let l:=e.filter (fun w=>decide (w.tt ∈ S))
 have qe:l=e:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z,zd⟩:=List.mem_map.mp (z0 w hw);have qm:=qn u z;rw [zd] at qm;exact decide_eq_true qm
 have k:∀ w ∈ e,b8 M pairs lanes w:=fun w hw=>F2 (zk w hw)
 have qd:(e.map E.tt).toFinset=S:=by
  rw [<- qe];ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qu⟩,rfl⟩;exact qu
  . intro qh;have zl:=zw qh;simp only [j4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at zl;rcases zl with ⟨⟨u,z,rfl⟩,qs,qr⟩;rcases ze u z with (h0 | h1) | t
    . exact absurd h0 qs
    . exact absurd h1 qr
    . obtain ⟨w,zy,zm⟩:=List.mem_map.mp t;exact ⟨w,⟨zy,zm.symm ▸ qh⟩,zm⟩
 have hpor':l5 (c9 M) (e9 M) target 1 0 zs (e.map E.tt).toFinset:=qd ▸ zx;have htr':=m1 hpor'
 have zq:e.length <= K+1:=by
  have:=m2 htr';rw [List.toFinset_card_of_nodup f,List.length_map] at this;omega
 have qg:=E2 K lanes (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zn:=C0 k (by omega)
 have za:=k3 lanes.length (j7 K lanes) (e8 e) qg.1 zn.1 (fun idx i=>by
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have:=y _ t;rw [qg.2 idx i,(zn.2 idx i).1];have:=(zn.2 idx i).2;omega)
 have zg:o5 (fun M'=>j4 M' A) lanes K 1 (j - e8 e) e:=by
  rw [zv];refine ⟨za.1,fun idx i=>?_⟩
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have xd:=s _ t;have hlb:=y _ t;rw [za.2 idx i,qg.2 idx i,(zn.2 idx i).1];have hsl:=(zn.2 idx i).2;refine ⟨by omega,0,0,j4 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,z,zd⟩:=List.mem_map.mp (z0 w hw)
  have qt:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zd,Nat.and_assoc,Nat.and_comm M _,xd.1]
  rw [qt]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have qf:(j - e8 e)&&&m=m:=by
  rw [zh];exact B3 (avM_fn:=fun M'=>j4 M' A) s f k zg htr' v
 have xc:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=y5 o k htr';rw [hl,w8] at h1
    have zt:0 < pairs.length:=by
     have qo:∃ b < h8,M.testBit b=true/\target.testBit b=true:=by
      by_contra zb;push Not at zb
      apply ql;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < h8
      . by_cases z1:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (zb b hb' z1)
        . have qc:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,ap,qc,Bool.and_false]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,w3] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,Bool.and_false]
     have qp:∃ b < h8,M.testBit b=true/\target.testBit b=false:=by
      by_contra zb;push Not at zb
      apply qk;apply ar;intro b
      by_cases hb':b < h8
      . by_cases z1:M.testBit b=true
        . have qv:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (zb b hb' z1)
           . rfl
          rw [qv,z1]
        . have qc:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,ap,qc,Bool.and_false]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,w3] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,Bool.and_false]
     obtain ⟨p,qb,xa,qz⟩:=qo;obtain ⟨q,qy,qx,qw⟩:=qp
     have t:(p,q) ∈ pairs:=by
      simp only [pairs,J9,B9,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨qb,xa,qz⟩,q,⟨qy,qx,qw⟩,rfl⟩
     exact List.length_pos_of_mem t
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xb:t6 m60 m j K e=true:=by
  unfold t6;simp only [xc,ah,ai,af,Nat.ble_eq,Nat.beq_eq,g9];refine ⟨⟨⟨zq,qf⟩,?_⟩,?_⟩
  . rw [zo]
    cases qq:beq e.length (K+1)
    . simp only [ah];exact y5 o k htr'
    . simp only [ag];exact x4 o f k htr' v (Nat.beq_eq.mp qq)
  . split_ifs with h
    . rw [zo];exact J2 o f k htr' v h
    . rfl
 have h1:=T3 (avM_fn:=fun M'=>j4 M' A) ql qk o s K true 0
  (j - e8 e) zs e f k zg hpor' v
 rw [<- zu,<- zo,<- zh] at h1;have h2:=zr xb;change !i4 M target zc m60 m K true 0 (j - e8 e) e=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem Hk {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a3 M target e m60 f h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:([⟨0,Nat.sub h (e8 (i9 M target lanes A)),i9 M target lanes A⟩]:List h9).all
   (fun s=>!i4 M target e m60 f K true s.ls s.pz s.ws)=true) :
  X M A K A :=
 Hr (K4 j) hL (fun _=>by simpa using i)
theorem Ht {K m:ℕ}
  (e:a6.all (fun x=>(land x a1==x)&&(x != 0)&&(x != a1))=true)
  (h:X a1 (B m) K (B m)) (zs:List ℕ) (hk:zs.length <= K) :
  ¬ l5 (c9 a1) (e9 a1) f6 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a1=x/\x≠0/\x≠a1:=by
  have hp:=List.all_eq_true.mp e x (E6 a6 m x hx);simpa [af,g9,and_assoc] using hp
 have ht:f6&&&a1=f6:=B2.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=List.mem_toFinset.mp hx;have hp:=valid hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact List.mem_toFinset.mpr hx
theorem a5 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':N M A' k):N M A k:=Hx h h'
theorem i0 (am:ℕ) {M k:ℕ} (h:d4 M k):N M (B am) k:=Hg am h
theorem d9 {M k:ℕ} (h:d4 M k):N M a6 k:=h
theorem g0 {M k:ℕ} (h:N M a6 k):d4 M k:=h
theorem e6 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:X M A' K req) (h2:X M A K (w::req)):X M A K req:=Jc w hA h1 h2
theorem e5 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:X M A K req'):X M A K req:=If e h
theorem Ct {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K):X M A K req:=Ha req h
theorem t1 {M K:ℕ} {A:List ℕ} (h:X M A K []):N M A K:=I7 h
theorem n5 {a b:Bool} (h:(a&&b)=true):a=true:=(af a b ▸ h).1
theorem n6 {a b:Bool} (h:(a&&b)=true):b=true:=(af a b ▸ h).2
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=n5 (n5 (n5 h))
theorem J {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=n6 (n5 (n5 h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=n6 (n5 h)
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=n6 h
def F9 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma R3 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ F9 M A<->x ∈ j4 M A:=by
 simp only [F9,j4,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  af,Bool.not_eq_true',Nat.beq_eq,g9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def U (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::U (n/4096)
def O (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 beq (k5 xs M) M' &&
 beq (k5 xs (land f6 M)) (land f6 M') &&
 (F9 M A).all (fun x=>(F9 M' A').contains (k5 xs x))
theorem V {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:O xs M M' A A'=true)
  (h:N M' A' k):N M A k:=by
 unfold O at e;simp only [af,Nat.beq_eq,g9,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=Hq xs M (f6&&&M) k 1 (j4 M A) hb;rw [hM,hT] at hb';apply h;apply y7 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact R3.mp (f x (R3.mpr hx))
lemma K2:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(w9 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e
  unfold w9
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (E6 xs (m/2) x f),K2 xs (m/2) e.2⟩
  . exact K2 xs (m/2) e.2
def e0 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 beq (land M_sub a1) M_sub &&
 !beq (land f6 M_sub) 0 &&
 !beq (land f6 M_sub) M_sub &&
 ble K ((A.filter (fun u=>e7 M_sub u)).length+K_sub)
theorem e2 {M_sub K_sub K m:ℕ}
  (r:a6.all (fun x=>(land x a1==x)&&(x != 0)&&(x != a1))=true)
  (za:a6.Nodup)
  (e:e0 M_sub K_sub K (B m)=true)
  (hL:N M_sub (B m) K_sub) :
  X a1 (B m) K (B m):=by
 unfold e0 at e;simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g9] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:f6&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:f6&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:f6&&&a1=f6:=B2.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a1=x/\x≠0/\x≠a1:=by
  have hp:=List.all_eq_true.mp r x (E6 a6 m x hx);simpa [af,g9,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [j4,Finset.mem_filter,List.mem_toFinset,List.mem_map] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx;have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=m1 n
 have j:∀ t ∈ (B m).toFinset,i6 M_sub (j4 M_sub (B m)) (t&&&M_sub):=by
  intro t o;have hu:=List.mem_toFinset.mp o
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=R4 l z2 z1 zs 1 (B m).toFinset (j4 M_sub (B m)) z0 j;have s:(B m).Nodup:=K2 a6 m za
 have i:((B m).toFinset.filter (fun w=>e7 M_sub w=true)) =
   ((B m).filter (fun w=>e7 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>e7 M_sub w=true)).card =
   ((B m).filter (fun w=>e7 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc <= K_sub:=by omega
 exact hL (E8 zb f (le_refl 1))
def y8 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List E->List ℕ->ℕ->ℕ->ℕ->List E->List h9
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List h9) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List h9) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (o8 m60 l) (beq len K))
       (beq (a9 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List h9) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List h9)
       (Bool.rec (motive:=fun _=>List h9) []
        (y8 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List h9) []
       (D6 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List h9) []
         (D6 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List h9) []
           (y8 m60 e K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def k6 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List E):List h9 :=
 y8 m60 f K req M e (z9 true e) 0 h 0 []
lemma Kd (l1 l2:List E):e8 (l1++l2)=e8 l1+e8 l2:=by
 induction l1 with
 | nil=>simp [e8]
 | cons w ws ih=>change w.c+e8 (ws++l2)=(w.c+e8 ws)+e8 l2;omega
lemma Lg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b8 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,n9,n8];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma I9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List E} (e:∀ w ∈ ws,b8 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r) :
  (a9 d ws).testBit r=false:=by
 rw [k4];simp only [List.any_eq_false];intro w hw;have h1:=Lg (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,ap,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma R6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (f:∀ w ∈ ws,b8 M pairs lanes w) (h:a9 false ws=2^pairs.length - 1) :
  a9 true ws=2^pairs.length - 1:=by
 apply ar;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k4,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k4,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,ap,af] at e;exact e.2
 . have i:pairs.length <= r:=by omega
   rw [I9 f r i,au];simp [hr]
lemma R1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List E} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,b8 M pairs lanes w) (f:∀ w ∈ ws,b8 M pairs lanes w)
  (e:a9 true (l1++l2)=2^pairs.length - 1) :
  lor (a9 true l1) (a9 true ws)=2^pairs.length - 1:=by
 apply ar;intro r;change ((a9 true l1)|||(a9 true ws)).testBit r=_;rw [aq]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,v9,aq,ad] at hf;rcases hf with h1 | h2
   . rw [h1,ak]
   . rw [k4,List.any_eq_true] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(a9 true ws).testBit r=true:=by
      rw [k4,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length <= r:=by omega
   rw [I9 h r j,I9 f r j,au];simp [hr]
lemma Ib {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K <= 15) (h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K)
  {p q:List E} (l:∀ w ∈ p,b8 M pairs lanes w) (n:∀ w ∈ q,b8 M pairs lanes w)
  (s:(p++q).length <= K+1)
  (hg:(j7 K lanes - e8 (p++q))&&&f7 lanes.length=f7 lanes.length) :
  (j7 K lanes - e8 p)&&&f7 lanes.length=f7 lanes.length:=by
 have t:=E2 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,b8 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=C0 m (by omega);have j:=C0 l (by simp at s;omega)
 have i:=k3 lanes.length (j7 K lanes) (e8 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=k3 lanes.length (j7 K lanes) (e8 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [v6 lanes.length _ i.1] at hg;rw [v6 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:f8 p idx <= f8 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [f8]
  | cons w ws ih=>simp only [List.cons_append,f8];exact Nat.add_le_add_left ih _
 omega
lemma R2 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (zt:K <= 15) (zi:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K) :
  ∀ (ws acc l2:List E),
   l2.Sublist ws ->
   ((acc.reverse++ws).map E.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,b8 M pairs lanes w) ->
   C3 M req (acc.reverse++l2)=true ->
   t6 (2^pairs.length - 1) (f7 lanes.length) (j7 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j7 K lanes - e8 (acc.reverse++l2),acc.reverse++l2⟩:h9) ∈
    y8 (2^pairs.length - 1) (f7 lanes.length) K req M ws (z9 true ws)
     acc.length (j7 K lanes - e8 acc.reverse) (a9 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold t6 at q;simp only [af,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,g9] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:a9 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact R6 o hnc
  unfold y8
  have zh:(!acc.isEmpty&&beq (a9 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (o8 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (a9 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [c0,ac,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [c0,↓reduceIte];have zs:acc.length=K:=Nat.beq_eq.mp h2;simp [zs] at zr;exact zr
   . simp only [c0,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [zh]
  change (⟨0,j7 K lanes - e8 acc.reverse,acc.reverse⟩:h9) ∈
   Bool.rec (motive:=fun _=>List h9) [] [⟨0,j7 K lanes - e8 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (o8 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (a9 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,b8 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:b8 M pairs lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,b8 M pairs lanes x:=fun x hx=>o x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have zl:∀ x ∈ acc.reverse++l2,b8 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold t6 at i;simp only [af,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,g9] at i
  have l:a9 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact R6 zl hnc
  rw [Kb true (w::ws)];unfold y8;simp only [List.mem_append]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=List.any_eq_true.mp zd;have f:=List.all_eq_true.mp z1 r zm;rw [List.contains_iff_mem] at f;have zb:land r M=w.tt:=Nat.beq_eq.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [List.map_cons,List.nodup_cons] at zj;rw [List.map_append,List.mem_append] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((List.Sublist.map E.tt hsub').subset za)
   have k:lor (a9 true acc.reverse) (a9 true ws)=2^pairs.length - 1 :=
    R1 hsub' h j l
   simp only [v,k,Nat.beq_refl,c0,ac,↓reduceIte]
   have hnd':((acc.reverse++ws).map E.tt).Nodup:=by
    have u:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zf.sublist (u.map E.tt)
   have hwf':∀ x ∈ acc.reverse++ws,b8 M pairs lanes x:=fun x hx=>by
    rcases List.mem_append.mp hx with ha | zu
    . exact h x ha
    . exact j x zu
   exact ih acc l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (Nat.succ acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr;have hl:=i.1.1.1.2;simp only [List.length_append,List.length_reverse,List.length_cons] at hl;omega
   have n:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have zc:e8 (w::acc).reverse=e8 acc.reverse+w.c:=by
    rw [List.reverse_cons,Kd];change e8 acc.reverse+(w.c+0)=_;omega
   have ze:Nat.sub (j7 K lanes - e8 acc.reverse) w.c =
     j7 K lanes - e8 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,b8 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',b8 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(j7 K lanes - e8 (w::acc).reverse)&&&f7 lanes.length =
     f7 lanes.length:=by
    apply Ib zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (a9 true acc.reverse) w.s1=a9 true (w::acc).reverse:=by
    rw [List.reverse_cons,v9];change (a9 true acc.reverse)|||w.s1=(a9 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (a9 true (w::acc).reverse) (a9 true ws)=2^pairs.length - 1:=by
    apply R1 hsub' m j;rw [n];exact l
   simp only [s,c0,↓reduceIte,x2,ze,g9,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map E.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,b8 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
theorem Iu {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List E}
  {A req:List ℕ}
  (za:u0 M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (zn:(k6 m60 j f K req M k).all
   (fun s=>!i4 M target z m60 j K true s.ls s.pz s.ws)=true) :
  X M A K req:=by
 have zv:=za;unfold u0 at za
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g9,p7,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have qc:target≠0:=fun he=>by simp [he] at zt
 have qb:target≠M:=fun he=>by simp [he] at zr
 let pairs:=q8 M target (List.range h8)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=K9 M target (List.range h8)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j0 (c9 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,qd⟩,_⟩:=t p hp
  have o:target&&&p.1=f6&&&p.1:=by
   rw [zq,Nat.and_assoc,Nat.and_comm M p.1,z1]
  refine ⟨z1,?_,?_,qd,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,b8 M pairs lanes w:=fun w hw=>F2 (zb w hw);apply U3 zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
 have zc:(⟨0,f - e8 l,l⟩:h9) ∈ k6 m60 j f K req M k:=by
  unfold k6;rw [zf,q,r]
  have h1:=R2 zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [e8,a9] using h1
 have zd:∀ w ∈ l,b8 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map E.tt).Nodup:=m.sublist (i.map E.tt);have htr':=m1 hpor'
 have hcard_l:l.length <= K+1:=by
  have:=m2 htr';rw [List.toFinset_card_of_nodup zg,List.length_map] at this;omega
 have zw:=E2 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=C0 zd (by omega)
 have x:=k3 lanes.length (j7 K lanes) (e8 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:o5 (fun M'=>j4 M' A) lanes K 1 (f - e8 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have qe:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j4 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=List.mem_map.mp (z0 w (i.subset hw))
  have qa:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,Nat.and_assoc,Nat.and_comm M _,qe.1]
  rw [qa]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=T3 (avM_fn:=fun M'=>j4 M' A) qc qb zk n K true 0
  (f - e8 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=List.all_eq_true.mp zn ⟨0,f - e8 l,l⟩ zc;change !i4 M target z m60 j K true 0 (f - e8 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem d8 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:(k6 m60 e h K req M (i9 M target lanes A)).all
   (fun s=>!i4 M target f m60 e K true s.ls s.pz s.ws)=true) :
  X M A K req :=
 Iu (K4 j) hL i
theorem d7 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:(k6 m60 e h K [] M (i9 M target lanes A)).all
   (fun s=>!i4 M target f m60 e K true s.ls s.pz s.ws)=true) :
  N M A K :=
 I7 (d8 j hL i)
theorem q4 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)}
  (j:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,d4 p.1 (p.2 - 1))
  (i:(k6 m60 e h K [] M (i9 M target lanes a6)).all
   (fun s=>!i4 M target f m60 e K true s.ls s.pz s.ws)=true) :
  d4 M K :=
 T0 (d7 j (fun p hp=>Ig (hL p hp)) i)
theorem Hf {M target e m60 h i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List E}
  (hI:f=i9 M target lanes A)
  (k:a3 M target e m60 h i K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (j:([⟨0,Nat.sub i (e8 f),f⟩]:List h9).all
   (fun s=>!i4 M target e m60 h K true s.ls s.pz s.ws)=true) :
  X M A K A:=by
 subst hI;exact Hk k hL j
theorem S2 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ} {j:List E}
  (hI:j=i9 M target lanes A)
  (k:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:(k6 m60 e h K req M j).all
   (fun s=>!i4 M target f m60 e K true s.ls s.pz s.ws)=true) :
  X M A K req:=by
 subst hI;exact d8 k hL i
theorem B1 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {j:List E}
  (hI:j=i9 M target lanes A)
  (k:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:(k6 m60 e h K [] M j).all
   (fun s=>!i4 M target f m60 e K true s.ls s.pz s.ws)=true) :
  N M A K:=by
 subst hI;exact d7 k hL i
noncomputable abbrev t5 (h target e m60 f k:ℕ) (s:h9):Bool :=
 !i4 h target e m60 f k true s.ls s.pz s.ws
noncomputable abbrev u8 (h target e m60 f k:ℕ) (q:Bool×h9):Bool :=
 !i4 h target e m60 f k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev b3 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (k6 M60 GD BI K req M (i9 M T L A)).all (t5 M T NG M60 GD K)
theorem Jr {K m60 u:ℕ} {masks:List ℕ}
  (z1:a3 a1 f6 u m60 0 0 K []=true)
  (v:a6.all (fun x=>(land x a1==x)&&(x != 0)&&(x != a1))=true)
  (z0:(k6 m60 0 0 K [] a1 (i9 a1 f6 [] a6)).all
   (fun s=>masks.any (fun m=>s.ws.map E.tt==B m))=true)
  (every:∀ m ∈ masks,X a1 (B m) K (B m)) :
  d4 a1 K:=by
 have f:=K4 (A:=a6) z1;have z:=f;unfold u0 at f
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,g9,p7,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,t⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=q8 a1 f6 (List.range h8)
 have o:∀ w ∈ i9 a1 f6 [] a6,b8 a1 pairs [] w :=
  fun w hw=>F2 (j w hw)
 apply T0;apply I7;apply U3 z a7;intro l hl zs hz hp;obtain ⟨i,p⟩:=List.mem_filter.mp hl;have r:l.Sublist (i9 a1 f6 [] a6):=List.mem_sublists.mp i;obtain ⟨q,y⟩:=af _ _ ▸ p
 have n:(⟨0,0 - e8 l,l⟩:h9) ∈
   k6 m60 0 0 K [] a1 (i9 a1 f6 [] a6):=by
  unfold k6
  have h1:=R2 (lanes:=[]) z2 (fun _ h=>by cases h)
   (i9 a1 f6 [] a6) [] l r
   (by simpa using k) (by simpa using o)
   (by simpa using q) (by simpa [t,f7,j7] using y)
  rw [t];simpa [e8,a9,f7,j7] using h1
 have h:=List.all_eq_true.mp z0 ⟨0,0 - e8 l,l⟩ n;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Ht v (every m hm) zs hz hp
abbrev aw:=[(60129775160,9)]
abbrev ax:=[(60129545784,8)]
abbrev ay:=[(11995709451,8)]
abbrev az:=B 4094
abbrev aF:=B 3967
abbrev aN:=B 4091
abbrev bc:=B 4093
abbrev bd:=B 3966
abbrev be:=B 3071
abbrev bf:=B 4087
abbrev bg:=B 3965
abbrev bh:=B 3951
abbrev bi:=B 3959
abbrev bj:=B 3963
abbrev bk:=B 4063
abbrev bl:=B 4031
abbrev bn:=B 3839
abbrev bo:=B 3935
abbrev bp:=B 3583
abbrev bq:=B 2045
abbrev br:=B 4079
abbrev bs:=B 3069
abbrev bt:=B 2047
abbrev bu:=B 4029
abbrev bv:=B 3581
abbrev bw:=B 3067
abbrev bx:=B 2043
abbrev bz:=B 3823
abbrev bL:=B 4030
abbrev bR:=B 3582
abbrev ca:=B 3579
abbrev cb:=B 3070
abbrev cc:=B 2046
abbrev cd:=B 4015
abbrev ce:=B 3711
abbrev cf:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cg:=34905131040
abbrev ch:=0xfffffffffffffffffffffffff
abbrev ci:=67645734912
abbrev cj:=0x20820820820820820820
abbrev ck:=17452565520
abbrev cl:=0x7fffffffffffffff
abbrev cm:=8726282760
abbrev cn:=61203521145
abbrev co:=0xfffffffffffffffffffffffffffffffffffffff
abbrev cp:=0x7ffffffffffffffffffffffff
abbrev cq:=63351013115
abbrev cr:=1090785345
abbrev cs:=16515072
abbrev ct:=258048
abbrev cu:=2181570690
abbrev cv:=1056964608
abbrev cw:=11995709451
abbrev cx:=0x1801c12022432c42854505d675c8e2
abbrev cy:=53687097945
abbrev cz:=51539614297
abbrev da:=46892321515
abbrev db:=0x7ffffffff
abbrev dc:=9663915170
abbrev dd:=1005567739
abbrev de:=671091240
abbrev df:=0x820820820820
abbrev dg:=9663906848
abbrev dh:=28998219483
abbrev di:=0xffffffffffffffffffffffff
abbrev dj:=443025024
abbrev dk:=63366237888
abbrev dl:=0xfffffffffffffff
abbrev dm:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev dn:=0x2005013828033846851c64c73487c950a64b50c58d40e88f7117d25538948558166d78587d989a79b81c85d7de8e1
abbrev dp:=0x403414c27c31c46451c640758888970b4cc38d50e80f5906917d28135548558966d78588197da79b89c85d81e8e1
abbrev dq:=0xffffffffffffff
abbrev dr:=29451202587
abbrev ds:=28998108891
abbrev dt:=28991141595
abbrev du:=61218229824
abbrev dv:=11811205131
abbrev dw:=0xfffffffff
abbrev dx:=0x811421037868078c888984a7cb38d44e40f7928d37d48558968177987d981a89b85c8dd81f8e0
abbrev dy:=60129775160
abbrev dz:=0x20820820
abbrev ea:=0xffffffffffffffff
abbrev eb:=0x820820820820820820
abbrev ec:=145466530
abbrev ed:=20401095891
abbrev ee:=11811205824
abbrev ef:=58909268569
abbrev eg:=52613352561
abbrev eh:=0xfffff
abbrev ei:=0x7ffffffffffffffffffffff
abbrev ej:=0x20820820820820820820820
abbrev ek:=52613553265
abbrev el:=14683704
abbrev em:=9810208166
abbrev en:=0x1802012822c32441c57868078888c984a7cb48c50d58e5cf5504d17928538d48157d68977987d981a85b89c8dd81f8a08e18e2
abbrev eo:=46903593707
abbrev ep:=27924104832
abbrev er:=19331813977
abbrev es:=10905190410
abbrev et:=0x2003815028035046851c63474c87c938a64b38c40d58e88f5107117d28935548558166d78588197da79b89c85d81e89f8e1
abbrev eu:=0x2002412822c31841c58068478888c978a7cb78c7cd80e84f8908d15125535945d581885989a8db79c7dd89e8df8a08e1
abbrev ev:=0x1c04c13427c36444c52465473c88496ca7cb84c48d84e78f6105517925138548156967976d86996da89b89d7de8e1
abbrev ew:=0x1c03414c26437c43452463c75486c984a64b6cc6cd48e60f79061155255369581669785879981a71b89c7dd85f8e2
abbrev ex:=0x803815028032046853863474c87c934a64b4cc40d58e88f7118128935548557d66d785889981a79b7dc85d81e8e1
abbrev ey:=988286592
abbrev ez:=860101209
abbrev fa:=26843649600
abbrev fb:=0x820820
abbrev fc:=0x2002412822c31841c58068478888c978a7cb78c7cd80e84f8908d18128538948d57967d78988d979a7db81c85d
abbrev fd:=0x1c02012422c31842857c68078488c978a88b84c8cd88e78f8107d18d28937947d58568178987997da81b8dc85d
abbrev fe:=0x811021431447868078888c984a7cb38d40e44f4507928938547d58d68177988598da81b7dc89d8df8e08a18e2
abbrev ff:=9666405506
abbrev fg:=0x401c14c26437c43451c648860978a30b64c60d54e6cf8506d14d26958166977d879981a71b89c85d7de8e2
abbrev fh:=14913080
abbrev fj:=0x2002412821c31842c58068478887c978a8cb50c54d58e4cf4905d159259479885981a7db89c8dd81e8a0
abbrev fk:=0x1802012822c32441c56066877087496ca64b48c50d58e5cf5504d16126d375469565671781f8a08e18e2
abbrev fl:=0x1801c12022c32442857867c78088c984a88b44f4507927d38148558968d77987d981a8db85c89d8a18e2
abbrev fm:=0x1801c12022432c428548c4cd50e54f5d059175c8e2
abbrev fo:=0x400810c21037c680784888978a8cb80c84d88e78f7d08d18528937947d58168d78987997da81b85c8dd
abbrev fp:=62277029562
abbrev fq:=54760836339
abbrev fr:=53691550272
abbrev fs:=37094427209
abbrev ft:=29444126427
abbrev fu:=20401172499
abbrev fv:=19650580505
abbrev fw:=19331809881
abbrev fx:=10737459210
abbrev fy:=9674687616
abbrev fz:=12586032
abbrev ga:=0x6a691a992549945529274b25a591090a2884211
abbrev gb:=721423083
abbrev gc:=0x400c11037c684780888978a8cb4cc54d50e58f4905d155259385889981a79b7dc8dd89e89f8a1
abbrev gf:=0x20820820820
abbrev gg:=199728
abbrev gh:=0x8804015827032858c64475c87497cc4ce64f7927d37946158968d78187d979a79b89c8dd85e
abbrev gi:=0x6401c13427c34c41c570628740888958a4cb68c40d80f5105117528d55d671979b75c89f8e2
abbrev gj:=9800622082
abbrev gk:=9797894306
abbrev gl:=9666299010
abbrev gm:=64340868859
abbrev gn:=64340627195
abbrev gp:=46171077355
abbrev gq:=44711283305
abbrev gr:=27917395610
abbrev gu:=25769903616
abbrev gv:=0x820820820
abbrev gw:=0x7987d981a85b89c8dd
abbrev gx:=0x800c11028068478887c978a8cb50c54d58e4cf4905d15925948987d979a85b81c8dd85f
abbrev gy:=973082298
abbrev gz:=0x20820
abbrev ia:=954207800
abbrev ib:=29444014107
abbrev ic:=28991139867
abbrev ie:=27917289114
abbrev ig:=26850100800
abbrev ii:=19327357529
abbrev ij:=136840320
abbrev ik:=11814043659
abbrev il:=0x5804017028832855c64477488c948c48d60e78f5905d14d26547d565881b7de
abbrev im:=233016
abbrev io:=0x1802811c22432042c520728840d40e6127136546d569675769971a89f8a0
abbrev ip:=988524218
abbrev iq:=9663784066
abbrev ir:=838864050
abbrev it:=460064448
abbrev iu:=436314138
abbrev iv:=170393610
abbrev iw:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ix:=0xffffffff
abbrev iy:=65514245952
abbrev iz:=60129545784
abbrev iP:=52613553216
abbrev iQ:=52613550129
abbrev iR:=29444015835
abbrev iS:=26843649625
abbrev iT:=26843648000
abbrev iU:=11998593035
abbrev iV:=11811205120
abbrev iW:=11811160075
abbrev iX:=10740040320
abbrev iY:=0x1411421442c72c82ca44d44e4505d35d45d675975a75c8df8e08e2
abbrev iZ:=0x1000040000
abbrev ja:=170434570
abbrev jb:=60129545728
abbrev jc:=52626197568
abbrev jd:=51544066624
abbrev je:=44711280681
abbrev jf:=42949836840
abbrev jg:=37580966115
abbrev jh:=20406076608
abbrev ji:=11995710144
abbrev jj:=11814044352
abbrev jk:=11814043648
abbrev jl:=0x3ffff
abbrev jm:=203889
abbrev jn:=167813130
abbrev jo:=0x20820820820820
abbrev jp:=0x1801c12022432c42854506126536946d57567178e2
abbrev jq:=9797894146
abbrev jr:=9674163200
abbrev js:=6817434
abbrev jt:=0x3fffffffffffffffffffffffffffffffffffff
abbrev ju:=54774205632
abbrev jv:=31625054045
abbrev jw:=28998108864
abbrev jx:=20401094675
abbrev jy:=13110450
abbrev jz:=13110400
abbrev jA:=11995754507
abbrev jB:=11811160768
abbrev jC:=0x7fffffffffffffffffffffffffffffffffff
abbrev jD:=0x4804c15025435845c548c4cd50e54f5905d1
abbrev jE:=843057688
abbrev jF:=306184704
abbrev jG:=184594443
abbrev jH:=167813760
abbrev jI:=9798132898
abbrev jJ:=9798001794
abbrev jK:=9797895330
abbrev jL:=3271557123
abbrev jM:=10716192
abbrev jN:=990101243
abbrev jO:=443025050
abbrev jP:=436209306
abbrev jQ:=170394240
abbrev jR:=66537656189
abbrev jS:=64356093632
abbrev jT:=61203521088
abbrev jU:=54542735961
abbrev jV:=54542731865
abbrev jW:=51539610136
abbrev jX:=46182173376
abbrev jY:=45097159296
abbrev jZ:=44023582761
abbrev ka:=37581109440
abbrev kb:=37580966080
abbrev kc:=35433617472
abbrev kd:=29451204315
abbrev ke:=29451091995
abbrev kf:=29444124699
abbrev kg:=28998107163
abbrev kh:=27917393946
abbrev kk:=27917287450
abbrev kl:=25769805336
abbrev km:=20406075392
abbrev kn:=19646124633
abbrev ko:=18253680657
abbrev kp:=16106188815
abbrev kq:=0xec0000000
abbrev kr:=6817408
abbrev ks:=4196888
abbrev kt:=8590165024
abbrev ku:=3221225667
abbrev kv:=2197815305
abbrev kx:=1073741823
abbrev ky:=1005326075
abbrev kz:=0x26a289249619239e79e79e7
abbrev kA:=0x1041041040001001000041
abbrev kB:=0x1041000040040040041001
abbrev kC:=0x1001041000040041040040
abbrev kD:=0x1001040000000040000040
abbrev kE:=988286650
abbrev kF:=973319866
abbrev kG:=971247225
abbrev kH:=954207744
abbrev kI:=939757112
abbrev kJ:=843057664
abbrev kK:=838862864
abbrev kL:=460175067
abbrev kM:=460173339
abbrev kN:=460173312
abbrev kO:=453095451
abbrev kP:=452986587
abbrev kQ:=443131546
abbrev kR:=443129882
abbrev kS:=443023386
abbrev kT:=436315802
abbrev kU:=436207642
abbrev kV:=323224128
abbrev kW:=318768339
abbrev kX:=306184728
abbrev kY:=184549387
abbrev kZ:=145228962
abbrev la:=145228928
abbrev lc:=144704544
abbrev ld:=136946818
abbrev lf:=136945666
abbrev lg:=134456482
abbrev lh:=108186
abbrev li:=0x41000040041041041001
abbrev lj:=0x40000040041041041001
abbrev lk:=0x40000001000000001040
abbrev ll:=0x269a28a68638e69a5965
abbrev lm:=0x269649249258648658e1
abbrev ln:=0x258628a38e39659669a6
abbrev lp:=0x248e48618a49259a6922
abbrev lq:=0x238628a28628a4924922
abbrev lr:=0x1041041000001001000
abbrev lu:=0x1041001000000000000
abbrev lv:=0x1040040001040041000
abbrev lw:=0x1001000040001000000
abbrev lx:=0x1000040001041001041
abbrev ly:=0x1000040000001001041
abbrev lz:=0x1000001041041040041
abbrev lA:=0x1000001040001041000
abbrev lB:=0x1000001040000000001
abbrev lC:=0x1000000041000040000
abbrev lD:=0x1000000001000001000
abbrev lE:=0x1000000000040000000
abbrev lF:=0x1000000000000000001
lemma e1:a6.all (fun x=>(Nat.land x a1==x)&&(x != 0)&&(x != a1))=true:=by decide +kernel
lemma e3:a6.Nodup:=by decide +kernel
abbrev Gu:List (ℕ×ℕ):=[]
abbrev Gv:List (ℕ×ℕ):=[]
abbrev Gw:List (ℕ×ℕ):=[]
abbrev Gx:=[(35433615393,4),(kc,5),(ko,5)]
abbrev Er:List (ℕ×ℕ):=[]
abbrev Es:=[(km,5),(jj,7),(ep,7)]
abbrev Et:=[(jw,9)]
abbrev Eu:List (ℕ×ℕ):=[]
abbrev Ev:List (ℕ×ℕ):=[]
abbrev Ew:List (ℕ×ℕ):=[]
abbrev Ex:=[(fx,5),(jx,5),(kk,5),(iW,5),(77843,4)]
abbrev Ey:=[(jX,9)]
abbrev Ez:List (ℕ×ℕ):=[]
abbrev Fa:List (ℕ×ℕ):=[]
abbrev Fb:=[(gg,4)]
abbrev Fc:=[(ju,8),(jj,7),(jB,5),(kb,5),(jk,5),(jY,5),(iX,5),(53700201600,5)]
abbrev Fd:=[(iW,5),(es,5)]
abbrev Fe:=ay
abbrev Ff:=[(gq,9)]
abbrev Fg:=[(es,5),(jL,5)]
abbrev Fh:=[(es,5),(je,7),(cw,7),(704645802,7)]
abbrev Fi:=[(cw,7),(jL,5),(je,7),(jg,7)]
abbrev Fj:=ay
abbrev Fk:=[(de,5)]
abbrev Fl:=[(cw,7),(je,7),(de,5),(43620761640,5),(42949675560,5),(35987128353,5),(35433482337,5),(gb,7)]
abbrev Fm:=[(jw,9)]
abbrev Fn:=[(iW,5),(fx,5)]
abbrev Fo:=[(ik,8)]
abbrev Fp:=[(kg,9)]
abbrev Fq:=[(fz,4)]
abbrev Fr:=[(gg,4)]
abbrev Fs:=[(14913024,5),(im,6)]
abbrev Ft:=[(ee,7),(dv,7),(gr,8)]
abbrev Fu:=[(dt,10)]
abbrev Fv:=[(ig,8)]
abbrev Fw:=[(fz,4)]
abbrev Fx:=[(jj,7),(jB,5),(ep,7),(ed,6)]
abbrev Fy:=[(je,7)]
abbrev Fz:=[(26850100825,8),(ed,7),(jh,7)]
abbrev Ga:=[(ep,8)]
abbrev W9:=[(ed,6),(ep,7),(kr,5),(iX,5),(18258068544,5),(kl,5),(ig,7)]
abbrev X0:=[(ds,10)]
abbrev X1:=[(ic,9)]
abbrev X2:=[(ik,7),(iX,5),(jx,5),(ee,7),(js,6)]
abbrev X3:=[(3250,5)]
abbrev X4:=[(kr,5)]
abbrev X5:=[(iv,5)]
abbrev X6:=[(dj,7),(kH,7)]
abbrev X7:List (ℕ×ℕ):=[]
abbrev X8:=[(323825664,5)]
abbrev X9:=[(ja,6),(kS,6),(iu,6),(kN,6)]
abbrev Y0:=[(kS,6),(iu,6),(ib,8),(ja,6),(20724920320,7),(iU,8),(kM,9),(jG,6)]
abbrev Y1:=[(dj,7),(kr,5),(704645760,5),(jz,5)]
abbrev Y2:=[(iU,9)]
abbrev Y3:=[(ke,10)]
abbrev Y4:=[(jA,9)]
abbrev Y5:=ay
abbrev Y6:=[(ik,7),(jG,6),(fx,5),(jx,5),(km,5),(ib,8),(iV,5)]
abbrev Y7:=[(kU,5),(jQ,5),(iv,5),(167772810,5)]
abbrev Y8:=[(jO,9)]
abbrev Y9:=[(kQ,10)]
abbrev Z0:=[(dj,7),(iv,5),(jz,5),(15208122,8),(715655850,8)]
abbrev Z1:=[(kE,10)]
abbrev Z2:=[(ky,11)]
abbrev Z3:List (ℕ×ℕ):=[]
abbrev Z4:=[(iu,6)]
abbrev Z5:=[(fh,8),(lh,5),(jH,5),(jn,5),(704817834,8),(kT,8),(kR,8),(174762,5)]
abbrev Z6:=[(ip,11)]
abbrev Z7:=[(ey,9)]
abbrev Z8:=[(kU,5),(jn,5),(77843,4)]
abbrev Z9:=[(77843,4),(3250,5),(45067,4)]
abbrev Aa:=[(3250,5),(jn,5),(77843,4),(kO,8),(245499,9),(gy,8),(kY,5)]
abbrev Ab:=[(jN,11)]
abbrev Ac:=[(jQ,5),(iv,5),(jH,5),(jn,5),(js,6)]
abbrev Ad:=[(15208122,8),(js,6),(jG,6),(jH,5),(iv,5),(gy,8),(jQ,5),(kL,10)]
abbrev Ae:=[(dd,12)]
abbrev Af:=[(13962052416,7),(ik,7),(ee,7),(1006636860,8),(64424513340,8),(ju,8),(iy,10),(49073359725,10),(jv,10),(dh,11),(dr,11),(kx,12),(56908320117,8)]
abbrev Ag:=[(fa,7),(dv,7),(ee,7),(ed,7),(fu,7),(ie,7)]
abbrev Ah:=[(dt,10),(gp,10)]
abbrev Ai:List (ℕ×ℕ):=[]
abbrev Aj:=ax
abbrev Ak:=aw
abbrev Al:=[(jT,9)]
abbrev Am:=ax
abbrev An:=[(46171077312,9)]
abbrev Ao:=[(eg,8)]
abbrev Ap:=[(el,6)]
abbrev Aq:=[(408946176,4)]
abbrev Ar:=[(dj,6),(187433664,5)]
abbrev As:List (ℕ×ℕ):=[]
abbrev At:=[(104025,4)]
abbrev Au:=[(ed,6),(ku,4),(3221237952,4),(10737418890,4),(18253681728,4),(fu,6),(ie,6),(gr,7),(fa,6),(ee,6),(dv,6),(iS,7),(112347,5)]
abbrev Av:=[(dj,7)]
abbrev Aw:=[(44023585385,8)]
abbrev Ax:=[(iS,7),(jb,5),(gu,5),(jf,5),(60129542200,5)]
abbrev Ay:=[(iQ,7),(iP,7)]
abbrev Az:=[(fa,7)]
abbrev Ba:=[(ek,8)]
abbrev Bb:=[(iS,8)]
abbrev Bc:=[(jm,5),(fa,6),(iQ,6),(iP,6),(jZ,6)]
abbrev Bd:=[(kl,5),(3250,5),(18253612113,5),(gu,5),(dt,9),(gp,9),(cn,9)]
abbrev Be:=[(jf,5),(gg,5)]
abbrev Bf:=aw
abbrev Bg:=aw
abbrev Bh:=aw
abbrev Bi:=[(im,6),(939757056,6),(939753528,6)]
abbrev Bj:=[(ek,8),(im,6),(kc,5),(ko,5),(44023582720,5),(iT,5),(60129775104,6),(60129771576,6),(dy,8)]
abbrev Bk:=[(fu,6),(gr,8),(gp,9),(iV,5),(kh,6),(45097331328,6),(ka,6),(cn,10)]
abbrev Bl:=[(jT,9)]
abbrev Bm:=ax
abbrev Bn:=[(iQ,6),(iP,6),(gu,5),(jb,5),(52613352512,5),(iT,5),(gg,5),(26843547200,5),(fa,7)]
abbrev Bo:=[(cn,10)]
abbrev Bp:=[(cn,10)]
abbrev Bq:=[(kH,7),(817892352,5),(805309488,5),(402654744,5),(6293016,5),(el,7)]
abbrev Br:=[(fp,9)]
abbrev Bs:=[(ed,6),(dv,7),(ee,7),(iW,5),(fp,8),(fq,8)]
abbrev Bt:=[(fq,9)]
abbrev Bu:=[(gp,9),(gr,7),(112347,5),(cn,9),(ed,6),(dt,9),(jm,5),(jZ,6),(ka,6),(ie,6),(fu,6),(53687094450,5),(170601,4)]
abbrev Bv:=[(iV,5),(iT,5),(kh,6),(fu,6),(iu,6)]
abbrev Bw:=[(im,6),(jm,5)]
abbrev Bx:=[(fh,8),(jm,5),(13048896,5),(237177,7)]
abbrev By:=[(dv,6),(7516192775,4),(7516221440,4),(13958696973,6),(15032442894,5)]
abbrev Bz:=[(44034162688,5),(35995779072,5),(jk,5),(3272343552,5),(45108169344,6),(45108169386,8),(715653162,5),(45108166698,5),(37590141120,6),(46903593664,9),(732695275,9),(46182170667,7)]
abbrev Ca:=[(jc,8)]
abbrev Cb:=[(jc,8)]
abbrev Cc:=[(ig,7),(60144225792,7)]
abbrev Cd:=[(gy,9)]
abbrev Ce:=[(ed,7),(jP,7),(cw,6),(ji,6),(27262977600,6)]
abbrev Cf:=[(fx,5),(3250,5),(jn,5),(es,5),(kk,5),(jL,5),(ic,9),(cw,8),(jN,11),(dv,7),(fp,8),(fq,8),(ku,4),(45067,4),(jg,6)]
abbrev Cg:=[(jX,9),(kr,5),(jz,5),(kb,5),(jY,5),(jB,5),(ep,7),(jj,7),(ju,8),(62292233856,9),(3222012096,4),(jh,6)]
abbrev Ch:=[(dk,11)]
abbrev Ci:=[(fu,6),(iu,6),(jG,6),(lh,5),(fx,5),(kT,8),(gr,8),(dt,10),(jH,5),(jA,9),(11995755200,9),(10737459840,5),(3271569408,5)]
abbrev Cj:=[(ft,12)]
abbrev Ck:=[(3250,4)]
abbrev Cl:=[(ia,8),(971247168,7),(14945913,7),(698613801,5)]
abbrev Cm:=[(jP,7)]
abbrev Cn:=[(gy,9),(jP,7),(kY,5),(184550080,5),(ir,6),(cw,7),(ji,7),(55616474355,9),(iR,10),(da,10),(20719862995,7),(gb,8),(38168168675,7)]
abbrev Co:=[(66521665405,12)]
abbrev Cp:=[(dv,8),(fx,5),(iW,5),(ed,7),(ie,7),(ee,8)]
lemma b4:((((((((((O (U 0x404c13427c31c464534650738880938a68b50c58d40e88f7117d25538948558166d78587d989a79b81c85d7de8e1) 13962052416 dj bn bc)&&(O (U dn) ik dj aF bc))&&(O (U ex) ee dj aF bc))&&(O (U fo) 35433615393 fz a6 a6))&&((((O (U 0x3403813c23034044451c620724838c3cd4d25135547d881985a79b89c8dd81e85f) kc de aN az)&&(O (U 0x3403813c23034444053863c730834940a44b3cc3cd3ce4504d25135545d67d881985a79b8dc89d81e85f) ko de aN az))&&(O (U 0x7004015828832857464475c88c968c38d50e80f5905d16126936147957167576587db7de81f) 1006636860 ek bn aN))&&(O (U 0x8804015827032858c64475c874980c38d50e68f5905d17928137946158968d77d879981a79b89c8dd85e81f) 64424513340 ek bn aN)))&&((((O (U 0x8801014027035842858c62874487495ca7cc58d58e64f4d05d181259469585871971a89f8a0) ju ek aF aN)&&(O (U 0x401c13427c36444c564628740888970a58b34c40d80f6905117d28938148556d685771879b7dd89e89f8e1) km de aF az))&&(O (U 0x805013828032046855064c73487c94ca64b34c58d40e88f4d07118125538948557d66d78588197da79b89c85d7de8a08e1) jj dj aF bc))&&(O (U gw) ep dj bi bi)))&&((((bi.all (fun a=>aF.contains a))&&(O (U fe) fx gg az az))&&(O (U 0x1c03414c27c364434528640758888970a64b58c38d50e80f6904d18928135548556d67d77186d989a79b89d81f8e1) jx de aF az))&&(O (U 0x1c03414c27c364434528640758888970a64b70c70d48e78f61061159259381569669789879981a85b85c7dd89f8e1) kk de aF az)))&&(((((((O (U 0x1c03427c34c464520634738880950a68b50c4cd40e88f5907116926537148d55d675775871a79b81e8a08e2) iW es aF az)&&(O (U 0x3063473883c940a44b) 77843 1235 bd bd))&&(bd.all (fun a=>az.contains a)))&&(bd.all (fun a=>aF.contains a)))&&((((O (U fm) jX ic bg bd)&&(O (U 0x401c13427c34c464534620738880950a68b4cc50d40e88f5907116526937148d55d675775871979b7de81f8a08e2) jB es aF az))&&(O (U 0x403414c27c36441c51c64475c88c974a4cc38d50e80f6905d17d28135548556d68d78588197da79b85c8dd81e8a1) kb de aF az))&&(O (U 0x401c13426437c44c51c630860978a48b64c60d3ce6cf8505516126536d46958166d77d879985a71b89c81d8608e2) jk gg aF az)))&&((((O (U 0x403414c27c36441c51c64475c88c974a34c48e78f6104d28156967d879981a85b85c8dd8a1) jY de aF az)&&(O (U 0x404c13426437c41c56465473c86c984a6cb4cc48d4ce60f7906515136958166177d881979a71b89c85d8e2) iX 3250 aF az))&&(O (U il) gg 3250 a6 a6))&&(O (U 0x8801014027035842858c62874487495ca7cc58d58e64f4d05d17928937d46157968d781889979a79b7dc8dd85e8a0) 53700201600 jm a6 a6)))&&((((aF.all (fun a=>a==4032||bg.contains a))&&([4032,cs].all (fun r=>(4032::[cs]).contains r)))&&(aF.all (fun a=>a==cs||bi.contains a)))&&([cs].all (fun r=>(cs::[]).contains r)))))&&(((((((O (U 0x8120738d51369981f) iy dk bn aF)&&(O (U 0x7401414428c32c45c56465c73487c95ca4cb68c44d80f4505117128955d675979b75c8df8e2) gq ib cc bd))&&(O (U 0x800c11021031446866c770860974a64b70c60d74e68f6506d17526936547156d661781885989a79b8dc7dd85e8df8608e18e2) jL de az az))&&(O (U iY) je cw az az))&&((((O (U 0x2406c13c254484560730848a78b68d51081171389779875981a85b89c8dd8df) 704645802 cw bp az)&&(bR.all (fun a=>az.contains a)))&&(bR.all (fun a=>bp.contains a)))&&(O (U 0x18078130218348460520680738830950a68b84d3ce5506d15128935547176988d96da81e860) jg cw bl az)))&&((((bL.all (fun a=>az.contains a))&&(bL.all (fun a=>bl.contains a)))&&(O (U iY) 43620761640 es az az))&&(O (U gw) 42949675560 de az az)))&&((((O (U 0x400810c26466876c860970a74b68c6cd60e64f7107516d26136546957167577d881985a79b89c8dd7de81f860) 35987128353 de az az)&&(O (U 0x400810c21c620724834c38d3ce4d25135547d881985a79b89c8dd81e85f) 35433482337 de az az))&&(az.all (fun a=>a==cu||bd.contains a)))&&([cr,cu,cm,cg].all (fun r=>(cu::[cr,cm,cg]).contains r)))))&&(((((((az.all (fun a=>a==cr||bL.contains a))&&([cr,cm,cg].all (fun r=>(cr::[cm,cg]).contains r)))&&(az.all (fun a=>a==cm||bR.contains a)))&&([cm,cg].all (fun r=>(cm::[cg]).contains r)))&&((((az.all (fun a=>a==cg||cc.contains a))&&([cg].all (fun r=>(cg::[]).contains r)))&&(O (U 0x6800813828035042057462074488c95ca64c38d7cf4d071251389569979b81f) 49073359725 da bn az))&&(O (U 0x68020138280350438570628740888958a50b64c58d58e7cf4d04d17525138d55d671971a79b75c89f8a08e2) jv da bn az)))&&((((O (U ew) fx 3250 aF az)&&(bo.all (fun a=>aF.contains a)))&&(O (U 0x48c4cd50e54f5905d1) ik dv bo bo))&&(O (U et) dv dj aF bc)))&&((((O (U 0xc03c16c284324454524640770888958b84c84d60e78f8904915525537548d579885985a7db89c8dd7de860) 14913024 jy a6 a6)&&(O (U dx) gr fh aN aN))&&(bj.all (fun a=>aF.contains a)))&&(bj.all (fun a=>aN.contains a)))))=true:=by decide +kernel
lemma b5:((((((((((O (U io) ig cw bs bd)&&(O (U gw) ep dj bc bc))&&(O (U 0x800c11421031448068478c888978a7cb38c3cd44e40f4508d28937d47958168577d879985a81b8dc89d85e81f8a08e1) ed el a6 a6))&&(bg.all (fun a=>aF.contains a)))&&((((bg.all (fun a=>bc.contains a))&&(O (U jp) 26850100825 gq bc az))&&(O (U 0x78130218348460530680738838950a68b84d3ce5506d16128d36d46955d675789975c8608e2) ed cw bl az))&&(O (U 0x48078148218330460550680748848938a68b54c84d50e48f4906d15d28d36146956d67576d889975c8de8e08e18e2) jh cw bl az)))&&((((bu.all (fun a=>bc.contains a))&&(bu.all (fun a=>bl.contains a)))&&(O (U 0x8808417827c38048c58067c788884978a8cb58c54d48e4cf5105d15125947186d971a85f) ep dv bv bo))&&(O (U 0x1801c12022c32442854864c75085c954a58b48c4cd50e54f5905d15d55d675b75c8e18e2) kr 3250 bc az)))&&((((O (U en) iX gg bc az)&&(O (U 0x1c02012421832c42854c65075484895ca58b54c48d4ce50f5d05917d881985a79b8dc89d81e85f) 18258068544 de bc az))&&(O (U 0x1801c12022432c42854505d67987d981a85b8dc89d) kl de bc az))&&(O (U io) ig cw bc az)))&&(((((((bc.all (fun a=>a==cm||bv.contains a))&&([cr,cu,cm,ck].all (fun r=>(cm::[cr,cu,ck]).contains r)))&&(bc.all (fun a=>a==cr||bu.contains a)))&&([cr,cu,ck].all (fun r=>(cr::[cu,ck]).contains r)))&&((((bc.all (fun a=>a==cu||bg.contains a))&&([cu,ck].all (fun r=>(cu::[ck]).contains r)))&&(bc.all (fun a=>a==ck||bs.contains a)))&&([ck].all (fun r=>(ck::[]).contains r))))&&((((O (U 0x3c06c184224454540670788858b34c64d7ce6cf7104d16526137946d57166577d869981a85b89c79d7de8e0) js im aF aN)&&(aF.all (fun a=>a==63||bd.contains a)))&&([63,4032,ct,cs,ci].all (fun r=>(63::[4032,ct,cs,ci]).contains r)))&&([4032,ct,cs,ci].all (fun r=>(4032::[ct,cs,ci]).contains r))))&&((((aF.all (fun a=>a==ct||bj.contains a))&&([ct,cs,ci].all (fun r=>(ct::[cs,ci]).contains r)))&&(aF.all (fun a=>a==ci||bo.contains a)))&&([cs,ci].all (fun r=>(ci::[cs]).contains r)))))&&(((((((O (U ev) kS ir aF az)&&(O (U 0x2804015827038851c63474c864940a7cb34c48e60f7916526135546d57168576da81d7de860) iu js aF bc))&&(O (U gi) ib gq aF az))&&(O (U 0x811021431446066877087496ca64b48c50d58e5cf5504d16127136d465575669775975a71b75c81f8a08e18e2) iv gg az az))&&((((O (U 0x6006c16826437047452473cd55385f) ja ja br az)&&(O (U 0x6403413427c31c44c570640740888958b68c38d80f5116d28137d485589685769979b79d8e1) 20724920320 gb aF az))&&(O (U 0x2c02811822431c42052062c844c40d44e8d28937948557d681775871975a81e8e0) kH cw bc az))&&(O (U dn) iU ey aF bc)))&&((((O (U 0x4804c15025435845c53063473883c940a44b48c4cd50e54f5905d1) 323825664 kW bh bh)&&(bh.all (fun a=>br.contains a)))&&(bh.all (fun a=>aF.contains a)))&&(O (U 0x1c03414c27c36443452463c75488496ca7cb54c38d50e80f6904d16d26935948957166578588996da79b85c81d7de8a08e1) jG ir aF az)))&&((((O (U 0x403414c26437c41c51c64475c87498ca34c48e60f7904d269581665885c7de) 704645760 de aF az)&&(O (U 0x1801c12022432c42854864c75085495ca58b48c4cd50e54f5d059175c8e2) jz 3250 bc az))&&(O (U dn) iU ey bi bg))&&(O (U et) jA ey bj bg))))&&(((((((O (U fg) iV gg aF az)&&([63,ct,cs,cv].all (fun r=>(63::[ct,cs,cv]).contains r)))&&([ct,cs,cv].all (fun r=>(ct::[cs,cv]).contains r)))&&([cs,cv].all (fun r=>(cs::[cv]).contains r)))&&((((aF.all (fun a=>a==cv||bh.contains a))&&([cv].all (fun r=>(cv::[]).contains r)))&&(O (U 0x1c03414c26437c434528640758870988a7cb88c88d48e60f79079159259369581681771871985c85d7de8e2) kU de aF az))&&(O (U 0x404c13427c36441c57c65473c88496ca84b4cc48d4ce78f6107d151381569679765869989b89d81e81f8e1) jQ 3250 aF az)))&&((((O (U ev) iv 3250 aF az)&&(O (U 0x6006c16826437047453063c738834940a44b48c54d50e4cf5905d17928538147d58968d7) 167772810 es br az))&&(O (U jD) jz 3250 bf az))&&(O (U 0x3c06c184224454540670788858b34c64d7ce6cf7104d14d27538d465879a7de) 15208122 fh aF aN)))&&((((O (U fk) 715655850 fh bf aN)&&(bi.all (fun a=>bf.contains a)))&&(O (U 0x403414c27c36441c57c63c75488496ca84b34c48e78f6107d14d281569681765889b89d8e1) jH 3250 aF az))&&(O (U 0x1c03414c27c36443452463c75488496ca7cb84c84d48e78f6107915525538156968176d86d989b89d7de8e1) jn 3250 aF az))))=true:=by decide +kernel
lemma b7:((((((((((O (U 0x1802012822c32441c56066877087496ca64b38d40e44f4506126d375469565671775975a71b75c81f8a08e18e2) 704817834 fh aN aN)&&(O (U 0x811421036066877487096ca64b38d44e40f6127536546d571669771b81f8e08a1) kT fh aN aN))&&(O (U 0x6006817427036446c56067476c864968a70b38d44e40f4506126d371469575665771971a75b75c81f8e08a18e2) iu im aN aN))&&(O (U cx) 174762 lh bj bj))&&((((O (U 0x1033063473884093ca44b59571b8a1) 45067 1235 bd bd)&&(O (U 0x7004015828832857464475c88c964c4ce7cf61265361479571675769881b81e) gy ek aF aN))&&(O (U 0x1c03414c26437c434530748860978a30b48c38d50e68f8104d17928135947158967d769971a85c85d81f8e2) kY de aF az))&&([63,4032,ct,cs,cv].all (fun r=>(63::[4032,ct,cs,cv]).contains r))))&&(((([4032,ct,cs,cv].all (fun r=>(4032::[ct,cs,cv]).contains r))&&(ce.all (fun a=>aF.contains a)))&&(O (U 0x8804015827032858c64475c874980c38d50e68f5905d17d251365585869981f) 56908320117 ek bn aN))&&(ce.all (fun a=>bn.contains a))))&&((((O (U gc) fa dj bk bc)&&(O (U fj) dv dj bk bc))&&(O (U gx) ee dj bk bc))&&(O (U 0x8807818027c38448c54063073883493ca44b58c48d50e4cf5505d17126136946556d675785889981a79b7dc8dd85e89f) ed cw bk az)))&&(((((((O (U 0x8807818027c38448c528628728958c48d50e4cf5505d17126136946556d675785889981a79b7dc8dd89e89f8a1) fu cw bk az)&&(O (U 0x8808417827c38048c54063c730834938a44b58c54d48e4cf5105d17126d36146556967578187d989a85b79c8dd) ie cw bk az))&&(O (U cx) gp dt bk bk))&&(O (U 0xc00c10c22462472483cc3cd3ce5525535546d86d96da85e85f860) iz eg bq bq))&&((((O (U 0x1802811c22432c42052c728840d40e4505935945d671971a75c89f8a08e2) jT ic bs bd)&&(O (U 0x8c07817c28038848452c62c72c82c944c44d44e44f5d25d35d45d575875975a75b85e8df8608e1) iz eg bv bq))&&(O (U cx) 46171077312 ic bg bd))&&(O (U 0x8c07c18028438847852c644c5d2758) eg eg bu bq)))&&((((O (U cx) 3250 3250 bc az)&&(O (U 0x1c02012421832c428520624734c38d3ce4504d25135545d67d881985a79b8dc89d81e85f) 18253612113 de bc az))&&(O (U fl) gu gg bc az))&&(O (U 0x800c11021438068478888c978a7cb38c3cd40e44f8928d37947d58168577987d981a85b89c8dd81e85f8a08e1) ku fz a6 a6)))&&((((O (U fc) 3221237952 fz a6 a6)&&(O (U fe) 10737418890 fz a6 a6))&&(O (U fd) 18253681728 fz a6 a6))&&(O (U 0x800c11421031448068478c888978a7cb8cc88d7ce78f8108517d27938548158d689785881989a8db7dc79d89e8df8a08e18e2) fu el a6 a6))))&&(((((((O (U dx) ie el a6 a6)&&(O (U dx) gr fh a6 a6))&&(O (U 0x4804c15025c35845452c948c4cd50e54f5905d16126536947557166d78e1) 408946176 fz a6 a6))&&(O (U gc) fa dj a6 a6))&&((((O (U gx) ee dj a6 a6)&&(O (U fj) dv dj a6 a6))&&(O (U 0x6006817027436446c52072882c948c50d58e5cf4d05516127136546d569675769971a81f8a08e1) 187433664 jm a6 a6))&&(O (U dp) iS it a6 a6)))&&((((O (U cx) gp dt a6 a6)&&(O (U 0x1c03414c27c33446452c64475c88c964a74b5cc38d50e80f4d06918d28135548557d66d77586d98da79b8dc81f8a1) 44023585385 it bt bc))&&(O (U 0xc03c15422436c48458464475c82c974a8cb8cc8cd48e84f6107918528d38d47956567d76d86d96da75b89d85f8e0) jb de bp az))&&(O (U 0xc03c15426c324484524640758870988b6cc6cd48e60f7107916126d36d46557167d76586da81d85e85f860) gu 3250 bp az)))&&((((O (U 0x2403c15426c36c48452c64475c874984a8cb8cc8cd48e60f7507917928d38d46556167d77d87998da8db79c81d85e81f8e2) jf 3250 bp az)&&(O (U 0x2403c15426c48452864075886c970a88b70c70d48e6cf6107916127137146d56567d78987997da85b75c8dd89f8e0) 60129542200 de bp az))&&(O (U 0x7811823034846057867c77c83494ca64b78c80d7ce7cf5106917928538147d57d66d779889985a81b7dc7dd8df8a0) iQ cw bl az))&&(O (U 0x1807811823034846051c67c77883494ca64b78c80d7ce7cf5106918128537947d57d66d76588d98da8db8dc85e89f) iP cw bl az))))&&(((((((O (U dp) iS it be bc)&&(O (U fo) iQ el a6 a6))&&(O (U fd) iP el a6 a6))&&(O (U 0x1c02412022c31842857c68478088c978a88b4cc54d50e5cf4905915525d35955d68d889981a79b85c7dd89e89f8a18e2) jZ dj a6 a6))&&((((a6.all (fun a=>a==ck||be.contains a))&&([ct,ci,cr,cm,ck,cg].all (fun r=>(ck::[ct,ci,cr,cm,cg]).contains r)))&&(a6.all (fun a=>a==ct||aN.contains a)))&&([ct,ci,cr,cm,cg].all (fun r=>(ct::[ci,cr,cm,cg]).contains r))))&&((((a6.all (fun a=>a==ci||bk.contains a))&&([ci,cr,cm,cg].all (fun r=>(ci::[cr,cm,cg]).contains r)))&&(a6.all (fun a=>a==cr||bl.contains a)))&&(a6.all (fun a=>a==cm||bp.contains a))))&&((((a6.all (fun a=>a==cg||bt.contains a))&&([ci,cr,cu,cm,ck,cg].all (fun r=>(cr::[ci,cu,cm,ck,cg]).contains r)))&&([ci,cu,cm,ck,cg].all (fun r=>(cu::[ci,cm,ck,cg]).contains r)))&&([ci,cm,ck,cg].all (fun r=>(cm::[ci,ck,cg]).contains r)))))=true:=by decide +kernel
lemma d0:(((((((((([ci,ck,cg].all (fun r=>(ck::[ci,cg]).contains r))&&(bc.all (fun a=>a==cg||bq.contains a)))&&([ci,cg].all (fun r=>(cg::[ci]).contains r)))&&(O (U 0x3803c14024433043458068478888c978a7cb40c44d40e44f8928d37947d58168577987d981a85b89c8dd81e85f8a08e1) iV 3250 aN az))&&((((O (U 0x7808018c28837c48457868c78487c980a88b38d44e40f4507928538948158d67d77988997da8db85c81d) kh im aN aN)&&(O (U 0x7808018828c37c48452072882c938d40e44f7928937d48558168d77987d981a8db89c85d81f8a0) 45097331328 im aN aN))&&(O (U fc) ka el a6 a6))&&(O (U 0x2c04415c27438c42463c75486c984a74b6cc6cd48e60f7907516126d36d46557d67576586da81c85e85f860) jf 3250 bt az)))&&((((O (U 0x5c04417428c32c458640770888948c48d60e78f5905d14d26547d565881b7de) gg 3250 bt az)&&(bx.all (fun a=>bt.contains a)))&&(O (U cx) dy dy bw bx))&&(O (U 0x7807c18028838c48457867c78088c984a88b40f4505955d671b75c) dy dy ca bx)))&&((((O (U 0x3403c13824033044457c684780888978a8cb3cc40d8528938147957d68d789879981a7db85c8dd) 44023582720 3250 aN az)&&(O (U 0x3403c13824433044057c68478088c978a88b3cc44d40f4508528d38148957d67978d889981a79b85c7dd89e89f8a18e2) iT 3250 aN az))&&(O (U fl) 60129775104 im aN aN))&&(O (U 0x1037867c780888984a8cb40f7927d38148558968d77987d981a89b85c8dd) 60129771576 im aN aN)))&&(((((((O (U 0x1801c12022c32442856066476887496ca70b44f4506126536946d571675775b75c8e18e2) 939757056 im aN aN)&&(O (U 0x1036066476887096ca74b40f6126536946d571675771b8a1) 939753528 im aN aN))&&(O (U gw) dy kI aN aN))&&(aN.all (fun a=>a==cm||ca.contains a)))&&(((([cm,ck,cg].all (fun r=>(cm::[ck,cg]).contains r))&&(aN.all (fun a=>a==ck||bw.contains a)))&&([ck,cg].all (fun r=>(ck::[cg]).contains r)))&&(aN.all (fun a=>a==cg||bx.contains a))))&&((((bw.all (fun a=>aN.contains a))&&(O (U 0x2401811c22032c42852062473cc3cd3ce4505525535545d66d86d96da75c85e85f8608e2) iz eg cb bq))&&(O (U 0x1004015827038842857063c75486c984a6cb88c88d48e60f7907117928938946557d66177d879989a89b81c79d85e81f8e2) gu 3250 be az))&&(O (U 0x1004015828837042852864475c88c974a70c70d48e78f6107516127137147d56567578987997da85b85c8dd89f860) jb de be az)))&&((((O (U 0x1004015828837042852864475c88c974a40c4ce7cf65059281569671879b89e) 52613352512 de be az)&&(O (U 0x10028158270388440588688748860978a30b70c60d54e6cf8506d17928938946557d66177d879989a89b81c79d85e81f8e2) iT gg be az))&&(O (U il) gg 3250 be az))&&(O (U 0x1002814028835847052863487c94ca64b40c80f5106917126536948d55d675775879b89e8e2) 26843547200 es be az))))&&(((((((O (U dp) fa dj be bc)&&(be.all (fun a=>a==63||cb.contains a)))&&([63,4032,ct].all (fun r=>(63::[4032,ct]).contains r)))&&(be.all (fun a=>a==4032||bs.contains a)))&&(((([4032,ct].all (fun r=>(4032::[ct]).contains r))&&(be.all (fun a=>a==ct||bw.contains a)))&&([ct].all (fun r=>(ct::[]).contains r)))&&(O (U cx) cn cn bt be)))&&((((O (U 0x1801c12022c32442856066476887496ca70b60c64d68e6cf7107516126536947556d671771b75c8e18e2) 817892352 de bc az)&&(O (U 0x1801c12022c32442856066476887496ca70b44f4505d55d68e18e2) 805309488 de bc az))&&(O (U cx) 402654744 de bc az))&&(O (U jp) 6293016 de bc az)))&&((((O (U 0x2402811822c31c42053c640730844934a38b6cc70d60e74f6506918528937948d57d68178de860) el cw bc az)&&(O (U 0x4005817021038842853c65476c888984a88b48d60e40f7907916545957d67d77987d975a85b8dc89d8a08e1) fp ia bp bc))&&(O (U gh) fp ek aF aN))&&(O (U 0x8804015827032858c64475c87497cc4ce64f812695858) fq ek aF aN))))&&(((((((O (U 0x40058170210388428530648760840978a30b38c50d68e70f8106115126545957d665775a79b8dc8de8e08a1) fq ia bl bc)&&(O (U gh) 53687094450 jm a6 a6))&&(O (U cx) 170601 104025 a6 a6))&&([4032,ct,ci,cr,cu,cm,ck,cg].all (fun r=>(cr::[4032,ct,ci,cu,cm,ck,cg]).contains r)))&&((((a6.all (fun a=>a==cu||aF.contains a))&&([4032,ct,ci,cu,cm,ck,cg].all (fun r=>(cu::[4032,ct,ci,cm,ck,cg]).contains r)))&&([4032,ct,ci,cm,ck,cg].all (fun r=>(cm::[4032,ct,ci,ck,cg]).contains r)))&&([4032,ct,ci,ck,cg].all (fun r=>(ck::[4032,ct,ci,cg]).contains r))))&&(((([4032,ct,ci,cg].all (fun r=>(cg::[4032,ct,ci]).contains r))&&([4032,ct,ci].all (fun r=>(ct::[4032,ci]).contains r)))&&(a6.all (fun a=>a==4032||bc.contains a)))&&([4032,ci].all (fun r=>(4032::[ci]).contains r))))&&(((([ci].all (fun r=>(ci::[]).contains r))&&(e0 cq 10 13 (B 4095)))&&(e0 da 9 13 az))&&(e0 ia 8 13 bc))))=true:=by decide +kernel
lemma d5:((((((((((e0 cn 9 13 aN)&&(O (U 0x4c05415025834845c57c684780888978a8cb54c58d50e48f4d05d18528938147957d68d77d885981a89b79c8dd85e89f) 44034162688 3250 bf az))&&(O (U 0x4c05015424835845c56466876c860970a74b50c54d48e4cf5905d16926d36146557167577d881985a79b89c8dd81e85f) 35995779072 de bf az))&&(O (U 0x5005415825c34844c58068478888c978a7cb58c5cd48e4cf5105518928d37947d58168578988d979a7db81c85d) jk 3250 bf az))&&((((O (U 0x5005415824835c44c56866c770860974a64b58c48d5ce50f4d05517126137546956566d781885989a79b8dc7dd) 3272343552 de bf az)&&(O (U 0x7808018828c37c48452072882c948c50d58e5cf4d05517928937d48558168d779881989a85b7dc8dd89f8a08e1) 45108169344 im bf aN))&&(O (U en) 45108169386 fh bf aN))&&(O (U 0x1c04c13427c36444c52465473c88496ca7cb84c48d84e78f6105517d25d35548d57567988d985a81b85c7dd81e8a1) 715653162 jy a6 a6)))&&((((O (U 0x1c04c13426437c44c52465473c86c984a64b6cc48d6ce60f7905516525d35547558d67596da81c85e8df860) 45108166698 jy a6 a6)&&(O (U eu) 37590141120 el a6 a6))&&(O (U fm) 46903593664 kf bf aN))&&(O (U 0x4804c15025435845c5) 13048896 jm a6 a6)))&&((((O (U fk) 732695275 15179385 bf aN)&&(O (U 0x1c03414c26437c434530748860978a30b60c3cd54e6cf85065155369581669779885981a71b89c7dd85f8e2) 7516192775 fz a6 a6))&&(O (U fg) 7516221440 fz a6 a6))&&(O (U 0x1c02412822031842c57c684788880978a8cb4cc54d58e50f4905d15525135545958188997da79b85c8dd89e89f8608a1) 13958696973 dj a6 a6)))&&(((((((O (U ew) 15032442894 jy a6 a6)&&(O (U 0x1421442c82ca48c4cd5ce54f5105915945d675a75c8e08e2) 46182170667 kp a6 a6))&&(e0 eo 10 13 bf))&&(O (U 0x30160248318478540770858988b64e4cf7d16d48577987d975a85b89c8dd8e0) du ia be bc))&&((((bs.all (fun a=>be.contains a))&&(O (U jD) jc eg bq bq))&&(O (U 0x8c07c18028438847852c678c7cd80e84f8908d18d27d3814855896797758) jc eg bu bq))&&(O (U 0x2c02811822431c42052062c844c40d44e7527136146d56566978d889979a85b7dc81d89f) 60144225792 cw bc az)))&&(((([cr,ck,cg].all (fun r=>(cr::[ck,cg]).contains r))&&([ck,cg].all (fun r=>(cg::[ck]).contains r)))&&(O (U 0x4003013823433c44457066076886496ca74b58c48d50e4cf5505d14d255359589879981a7db85c8dd7de85f8a1) gy du br bc))&&(e0 kF 9 13 br)))&&((((e0 dt 9 13 bk)&&(e0 fq 8 13 bl))&&(e0 dk 9 13 aF))&&(e0 iy 9 13 bn))))&&(((((((e0 fp 8 13 bp)&&(e0 du 8 13 be))&&(e0 cn 9 13 bt))&&(e0 fq 8 13 bL))&&((((e0 eg 7 13 bu)&&(e0 cn 9 13 (B 4027)))&&((B 4027).all (fun a=>aN.contains a)))&&(e0 eo 10 13 (B 4023))))&&(((((B 4023).all (fun a=>bf.contains a))&&(O (U 0x7006c16026436847454063c730834938a44b58c54d48e4cf5105d18928537947d58168d769871a89e8a0) jP cw br az))&&(O (U 0x6807017426036446c57466476c868970a60b6cc70d60e74f6506918128938d47957d68578de860) cw el a6 a6))&&(O (U 0x6807017426036446c52062872c82c974c64d6ce68f7106118128938d47957d68576d87196da75b8de860) ji el a6 a6)))&&((((O (U 0x6406817426037046c51c62072c82c968c74d6ce64f7106117d28138d47958968577586d975a75b81e8df8608e1) 27262977600 el a6 a6)&&(cd.all (fun a=>bl.contains a)))&&(cd.all (fun a=>br.contains a)))&&(e0 iR 9 13 cd))))&&(((((((e0 fq 8 13 (B 3999))&&((B 3999).all (fun a=>bl.contains a)))&&(e0 cw 7 13 bd))&&(e0 ey 8 13 bg))&&((((e0 jA 8 13 bj)&&(e0 iU 8 13 bi))&&(e0 jO 8 13 bh))&&(e0 dv 7 13 bo)))&&((((e0 jv 9 13 (B 3838))&&((B 3838).all (fun a=>bn.contains a)))&&(e0 iy 9 13 (B 3837)))&&((B 3837).all (fun a=>bn.contains a))))&&((((O (U 0x1c03414c27c33446452063875088094ca68b4cc40d58e88f7118128935548557d66d785889981a79b7dc85d81e8e1) 14176800781 ey (B 3835) bg)&&(e0 14176800781 8 13 (B 3835)))&&(e0 iy 9 13 (B 3831)))&&((B 3831).all (fun a=>bn.contains a)))))=true:=by decide +kernel
lemma d6:((((((((((e0 jv 9 13 bz)&&(bz.all (fun a=>bn.contains a)))&&(e0 iy 9 13 (B 3807)))&&((B 3807).all (fun a=>bn.contains a)))&&((((e0 fp 8 13 bR)&&(e0 ep 7 13 bv))&&(e0 dy 8 13 ca))&&(e0 eo 10 13 (B 3575))))&&(((((B 3575).all (fun a=>bf.contains a))&&(e0 gy 8 13 (B 3567)))&&((B 3567).all (fun a=>br.contains a)))&&(e0 fp 8 13 (B 3551))))&&(((((B 3551).all (fun a=>bp.contains a))&&(e0 iz 7 13 cb))&&(e0 ig 7 13 bs))&&(e0 dy 8 13 bw)))&&(((((((e0 du 8 13 (B 3063))&&((B 3063).all (fun a=>be.contains a)))&&(e0 gy 8 13 (B 3055)))&&((B 3055).all (fun a=>br.contains a)))&&((((e0 du 8 13 (B 3039))&&((B 3039).all (fun a=>be.contains a)))&&(e0 gq 8 13 cc))&&(e0 eg 7 13 bq)))&&((((e0 dy 8 13 bx)&&(e0 eo 10 13 (B 2039)))&&((B 2039).all (fun a=>bf.contains a)))&&(e0 gy 8 13 (B 2031))))&&(((((B 2031).all (fun a=>br.contains a))&&(e0 gp 9 13 (B 2015)))&&((B 2015).all (fun a=>bk.contains a)))&&(O (U 0x2002412822c31841c58068478888c978a7cb38c3cd40e44f7927d38148558968d781885989a8db79c7dd89e8df8a08e1) jg el a6 a6))))&&(((((((e0 gm 12 13 (B 3710))&&((B 3710).all (fun a=>bd.contains a)))&&(O (U gw) 62292233856 ey bg bg))&&(O (U eu) 3222012096 fz a6 a6))&&((((O (U 0x5005415c25834844c58068478c888978a7cb5cc58d4ce48f5105518d28937d47958168578988d979a7db85c81d) jh el a6 a6)&&(e0 jS 11 13 (B 3709)))&&((B 3709).all (fun a=>bg.contains a)))&&(O (U ex) 11995755200 ey bj bg)))&&((((O (U 0x403414c26437c41c56463c75486c984a6cb34c48e60f7906514d26958166977d879981a71b89c85d7de8e2) 10737459840 3250 aF az)&&(O (U 0x3803c14023034443456866c770860974a64b40c40d44e44f7126137546956566d781885989a79b8dc7dd7de89f8608e1) 3271569408 de aN az))&&(e0 kd 12 13 (B 3707)))&&((B 3707).all (fun a=>bj.contains a))))&&((((O (U fm) eo ft bi bj)&&(e0 eo 11 13 (B 3703)))&&((B 3703).all (fun a=>bi.contains a)))&&(O (U 0x403414c26437c41c534630748860978a34b4cc38d50e68f8104917d281359471589679765869971a85c85d81e8e2) 184550080 de aF az))))&&(((((((O (U 0x6401c27c33444c568680938a50b70c88f5917528d579b) cw cw aF az)&&(O (U 0x6401c11c27c33444c568620780938a50b70c38d88f5917525138d569979b81f) ji cw aF az))&&(O (U 0x1001011021037066076486896ca74b58c48d4ce50f5505d15525935545958987997da81b85c8dd81e85f8a08a1) ia ek bf aN))&&(O (U 0x4805414c25835045c56066c764870968a74b48c58d54e50f4d05d15135945957196da85f8608a1) 971247168 gb bf az))&&((((O (U 0x4805c14c25835045454865475c85094ca58b44d44e40f4506127536547156966d769971a75b75c8df8e08a18e2) 14945913 gb bf az)&&(O (U 0x1036066476887096ca74b48c4cd50e58f5505d16126536946d57167578a1) 698613801 jm a6 a6))&&(O (U 0x70040158210388428560630748870978a60b68c38d50e58f8104916525138157d669775879b8dc8a1) 55616474355 kG aF bf))&&(O (U gi) iR da aF az)))&&((((O (U 0x6403427c34c41c57464488c95ca68c80f51071289579b) da da aF az)&&(O (U 0x6401c13427c34c41c570628740888958a4cb68c40d80f5105116d28938148558567d771979b79c79d89f8e1) 20719862995 gb aF az))&&(O (U cx) gb kP bh bh))&&(O (U 0x6403427c34c41c57464488c95ca68c80f5106d27d38148558568d779b79c8a1) 38168168675 gb aF az)))&&((((O (U 0x8120738d51369981f) 66521665405 gn bz bh)&&(e0 jR 12 13 (B 3695)))&&((B 3695).all (fun a=>bz.contains a)))&&(O (U 0x1801c12022432842c5) ee dv bo bo))))=true:=by decide +kernel
lemma H7:((bo.all (fun a=>bk.contains a))&&((e0 dt 10 13 (B 3679))&&((B 3679).all (fun a=>bo.contains a))))=true:=by decide +kernel
lemma m7:(((((((a3 dj ij jF eh 0 0 6 Gu)&&(a3 fz 8389664 4196368 511 0 0 3 Gv))&&(a3 de 134217760 536873480 255 0 0 4 Gw))&&(a3 ek 1073939488 51539613777 db gz 0x228a3 7 Gx))&&((((a3 dj ij jF eh 0 0 6 Er)&&(a3 jw 9666299008 19331809856 dw gz 0x21863 8 Es))&&(a3 dk fy fr dq 32 32 9 Et))&&(a3 gg 197664 2064 255 0 0 4 Eu)))&&((((a3 es 8724152322 2181038088 511 0 0 4 Ev)&&(a3 1235 1154 81 511 0 0 3 Ew))&&(a3 ic 9663782914 19327356953 dw dz 0x248e38e3 8 Ex))&&(a3 dk fy fr dq 32 32 9 Ey)))&&((((a3 3250 1186 2064 255 0 0 4 Ez)&&(a3 3250 1186 2064 255 0 0 3 Fa))&&(a3 jm 197664 6225 eh 32 32 4 Fb))&&(a3 dk fy fr dq df 0x9249249248a1 9 Fc)))=true:=by decide +kernel
lemma m8:(((((((a3 cw jq kv eh 2080 2210 7 Fd)&&(a3 ib jq 19646119961 ix 32 32 8 Fe))&&(a3 da gk fs dl 32 32 9 Ff))&&(a3 cw jq kv eh 2080 2145 6 Fg))&&((((a3 da gk fs dl fb 0x8a28a4 9 Fh)&&(a3 da gk fs dl fb 0x8a2922 9 Fi))&&(a3 da gk fs dl 32 33 9 Fj))&&(a3 gb 134217890 587205193 ix 32 33 6 Fk)))&&((((a3 da gk fs dl df 0x8a49249248a2 9 Fl)&&(a3 dh ff er ch 32 33 10 Fm))&&(a3 dv 9663717378 2147487753 eh 2080 2210 7 Fn))&&(a3 kg 9666297858 19331809305 db 32 32 8 Fo)))&&((((a3 dh ff er ch 32 33 10 Fp)&&(a3 jy 8914082 4196368 jl 32 32 4 Fq))&&(a3 im 230432 2584 eh 32 33 5 Fr))&&(a3 fh jM ks db 2080 2146 7 Fs)))=true:=by decide +kernel
lemma m9:(((((((a3 dt iq ii ea gz 0x218a2 9 Ft)&&(a3 dh ff er ch 32 32 10 Fu))&&(a3 ds gl fw cl 32 33 9 Fv))&&(a3 el 10486816 ks eh 32 33 5 Fw))&&((((a3 ds gl fw cl fb 0x8e2922 9 Fx)&&(a3 gq 9797894176 34913389129 ix 32 32 7 Fy))&&(a3 ds gl fw cl gz 0x228a1 9 Fz))&&(a3 ds gl fw cl 32 33 9 Ga)))&&((((a3 ds gl fw cl gf 0x229249248a3 9 W9)&&(a3 dh ff er ch 32 32 10 X0))&&(a3 dh ff er ch 32 33 10 X1))&&(a3 dh ff er ch dz 0x248e5963 10 X2)))&&((((a3 ir 1186 kK eh 32 32 5 X3)&&(a3 js 2622594 4194840 eh 32 32 5 X4))&&(a3 ja 136880130 33554440 4095 32 32 5 X5))&&(a3 ey la kJ dw 2080 2080 7 X6)))=true:=by decide +kernel
lemma n0:(((((((a3 kW 1154 318767185 jl 0 0 4 X7)&&(a3 kN 136945664 323227648 dw 32 32 5 X8))&&(a3 kM lf 323227673 cl fb 0x8a28a2 8 X9))&&(a3 dr gj fv cp df 0x9218a3922924 10 Y0))&&((((a3 ey la kJ dw fb 0x8e38e1 8 Y1)&&(a3 ke 9800515586 19650576409 dl 32 32 9 Y2))&&(a3 dr gj fv cp 32 32 10 Y3))&&(a3 dr gj fv cp 32 33 10 Y4)))&&((((a3 dr gj fv cp 32 34 10 Y5)&&(a3 dr gj fv cp gf 0x258a5965923 10 Y6))&&(a3 jO 136840322 kX dw fb 0x8e38e3 8 Y7))&&(a3 kQ ld kX 0x3fffffffffffff 32 32 9 Y8)))&&((((a3 dd ec ez co 32 33 11 Y9)&&(a3 kE kZ jE ea dz 0x21864922 9 Z0))&&(a3 ky kZ 860097113 di 32 32 10 Z1))&&(a3 dd ec ez co 32 32 11 Z2)))=true:=by decide +kernel
lemma n1:(((((((a3 lh 107650 536 jl 0 0 4 Z3)&&(a3 kR lf 306184216 db 32 33 7 Z4))&&(a3 ip ec jE di df 0x9628a2965962 10 Z5))&&(a3 dd ec ez co 32 32 11 Z6))&&((((a3 dd ec ez co 32 34 11 Z7)&&(a3 kO 134324226 318771225 db gz 0x238a2 7 Z8))&&(a3 245499 238754 6745 dq gz 0x248e4 8 Z9))&&(a3 jN lg 855644761 cp gf 0x258a18a6965 10 Aa)))&&((((a3 dd ec ez co 32 32 11 Ab)&&(a3 kL ld 323228249 cp dz 0x23924924 9 Ac))&&(a3 dd ec ez co df 0x8668e69a5963 11 Ad))&&(a3 kx 146531750 927210073 iw 32 31 11 Ae)))&&((((a3 a1 em ef cf cj ln 13 Af)&&(a3 dt iq ii ea gv 0x8a28a28a2 9 Ag))&&(a3 cq dc cy ch 2080 2080 10 Ah))&&(a3 eg 1073742880 51539609681 jl 0 0 7 Ai)))=true:=by decide +kernel
lemma n2:(((((((a3 dy kt jW dw 32 32 8 Aj)&&(a3 cq dc cy ch 32 33 10 Ak))&&(a3 cq dc cy ch 32 33 10 Al))&&(a3 cq dc cy ch 32 34 10 Am))&&((((a3 cq dc cy ch 32 33 10 An)&&(a3 cq dc cy ch 32 34 10 Ao))&&(a3 fh jM ks db 32 32 6 Ap))&&(a3 dj ij jF eh 32 33 5 Aq)))&&((((a3 it ij kV db 2080 2144 6 Ar)&&(a3 104025 99328 4697 jl 0 0 3 As))&&(a3 112347 107650 4697 dw 32 32 4 At))&&(a3 dt iq ii ea cj lq 8 Au)))&&((((a3 it ij kV db 32 32 7 Av)&&(a3 cn dg cz cl 32 32 8 Aw))&&(a3 cn dg cz cl dz 0x238e38e1 8 Ax))&&(a3 cn dg cz cl 2080 2145 8 Ay)))=true:=by decide +kernel
lemma n3:(((((((a3 cn dg cz cl 32 33 8 Az)&&(a3 cn dg cz cl 32 32 8 Ba))&&(a3 cn dg cz cl 32 32 8 Bb))&&(a3 cn dg cz cl dz 0x228a28a3 8 Bc))&&((((a3 cq dc cy ch gf 0x21861965965 10 Bd)&&(a3 dy kt jW dw 2080 2275 8 Be))&&(a3 cn dg cz cl 32 32 9 Bf))&&(a3 cn dg cz cl 32 32 9 Bg)))&&((((a3 cn dg cz cl 32 32 9 Bh)&&(a3 kI 134448160 805308952 dw gz 0x21861 7 Bi))&&(a3 cn dg cz cl jo 0x218e39249248e1 9 Bj))&&(a3 cq dc cy ch df 0x8249249618a4 10 Bk)))&&((((a3 cn dg cz cl 32 32 9 Bl)&&(a3 cn dg cz cl 32 33 9 Bm))&&(a3 cn dg cz cl jo 0x229249249248e3 9 Bn))&&(a3 cq dc cy ch 32 32 10 Bo)))=true:=by decide +kernel
lemma n4:(((((((a3 cq dc cy ch 32 32 10 Bp)&&(a3 ia lc 809503256 db gv 0x8638e38e1 8 Bq))&&(a3 cq dc cy ch 32 33 10 Br))&&(a3 cq dc cy ch gv 0x8a29638e4 10 Bs))&&((((a3 cq dc cy ch 32 33 10 Bt)&&(a3 cq dc cy ch cj lm 10 Bu))&&(a3 kf 9798000642 19646124057 cl dz 0x228a28e3 8 Bv))&&(a3 237177 230432 6745 db 2080 2144 6 Bw)))&&((((a3 15179385 jM 4463193 cl fb 0x8638e0 8 Bx)&&(a3 kp 9663733766 6442455049 db dz 0x218228a0 6 By))&&(a3 eo 9808904354 37094689353 cp eb 0x8e18649658a4965965 10 Bz))&&(a3 du jr jd db 32 32 8 Ca)))&&((((a3 du jr jd db 32 32 8 Cb)&&(a3 du jr jd db 2080 2145 8 Cc))&&(a3 kF lg 838863384 cl 32 32 9 Cd))&&(a3 iR 9797895298 19646120537 dl dz 0x238e38a2 9 Ce)))=true:=by decide +kernel
lemma t0:(((((a3 gm jI jU dm ej kz 12 Cf)&&(a3 dk fy fr dq eb 0x9268628e3965965961 10 Cg))&&((a3 jS 9808905344 54547188288 di 32 32 11 Ch)&&((a3 ft jJ kn cp cj ll 11 Ci)&&(a3 kd 9800623234 19650581081 jC 32 32 12 Cj))))&&((a3 ir 1186 kK eh 32 33 5 Ck)&&((a3 kG lc 826542681 0x7fffffffffffff fb 0x8e1860 8 Cl)&&(a3 kP 134218882 318767705 ix 32 32 7 Cm))))&&((a3 gn jK jV ei cj lp 11 Cn)&&((a3 jR 9809429796 56728226393 jt 32 32 12 Co)&&(a3 dt iq ii ea gv 0x8a38e5962 10 Cp))))=true:=by decide +kernel
lemma I5:b3 dj ij jF eh 0 0 6 [] Gu bc=true:=by decide +kernel
lemma s0:N dj bc 6:=d7 (I (I m7)) a7 I5
lemma s1:N 13962052416 bn 6:=V (I (I (I b4))) s0
lemma g6:N ik aF 6:=V (J (I (I b4))) s0
lemma I6:N ee aF 6:=V (F (I (I b4))) s0
lemma iL:b3 fz 8389664 4196368 511 0 0 3 [] Gv a6=true:=by decide +kernel
lemma t4:d4 fz 3:=q4 (J (I m7)) a7 iL
lemma iO:d4 35433615393 3:=g0 (V (H (I (I b4))) (d9 t4))
lemma iM:b3 de 134217760 536873480 255 0 0 4 [] Gw az=true:=by decide +kernel
lemma i5:N de az 4:=d7 (F (I m7)) a7 iM
lemma Gy:N kc aN 4:=V (I (J (I b4))) i5
lemma Gz:N ko aN 4:=V (J (J (I b4))) i5
lemma iN:b3 ek 1073939488 51539613777 db gz 0x228a3 7 [] Gx aN=true:=by decide +kernel
lemma t8:N ek aN 7:=d7 (H (I m7)) (G (i0 4091 iO) (G Gy (G Gz a7))) iN
lemma gK:N 1006636860 bn 7:=V (F (J (I b4))) t8
lemma gL:N 64424513340 bn 7:=V (H (J (I b4))) t8
lemma Q3:N ju aF 7:=V (I (F (I b4))) t8
lemma Gb:N km aF 4:=V (J (F (I b4))) i5
lemma H9:N jj aF 6:=V (F (F (I b4))) s0
lemma fA:b3 dj ij jF eh 0 0 6 [] Er bi=true:=by decide +kernel
lemma Gc:N dj bi 6:=d7 (I (J m7)) a7 fA
lemma gM:N ep bi 6:=V (H (F (I b4))) Gc
lemma fB:b3 jw 9666299008 19331809856 dw gz 0x21863 8 [] Es bi=true:=by decide +kernel
lemma Gd:N jw bi 8:=d7 (J (J m7)) (G (a5 (I (H (I b4))) Gb) (G (a5 (I (H (I b4))) H9) (G gM a7))) fB
lemma fC:b3 dk fy fr dq 32 32 9 [] Et bi=true:=by decide +kernel
lemma gN:X dk bi 9 []:=d8 (F (J m7)) (G Gd a7) fC
lemma fD:b3 gg 197664 2064 255 0 0 4 [] Eu az=true:=by decide +kernel
lemma y4:N gg az 4:=d7 (H (J m7)) a7 fD
lemma Ge:N fx az 4:=V (J (H (I b4))) y4
lemma Q4:N jx aF 4:=V (F (H (I b4))) i5
lemma Gf:N kk aF 4:=V (H (H (I b4))) i5
lemma fE:b3 es 8724152322 2181038088 511 0 0 4 [] Ev az=true:=by decide +kernel
lemma v2:N es az 4:=d7 (I (F m7)) a7 fE
lemma D0:N iW aF 4:=V (I (I (J b4))) v2
lemma fF:b3 1235 1154 81 511 0 0 3 [] Ew bd=true:=by decide +kernel
lemma Gg:N 1235 bd 3:=d7 (J (F m7)) a7 fF
lemma I0:N 77843 bd 3:=V (J (I (J b4))) Gg
lemma fG:b3 ic 9663782914 19327356953 dw dz 0x248e38e3 8 [] Ex bd=true:=by decide +kernel
lemma D1:N ic bd 8:=d7 (F (F m7)) (G (a5 (F (I (J b4))) Ge) (G (a5 (H (I (J b4))) Q4) (G (a5 (H (I (J b4))) Gf) (G (a5 (H (I (J b4))) D0) (G I0 a7))))) fG
lemma Gh:N jX bg 8:=V (I (J (J b4))) D1
lemma fH:b3 dk fy fr dq 32 32 9 [cs] Ey bg=true:=by decide +kernel
lemma gO:X dk bg 9 [cs]:=d8 (H (F m7)) (G Gh a7) fH
lemma Q5:N jB aF 4:=V (J (J (J b4))) v2
lemma Gi:N kb aF 4:=V (F (J (J b4))) i5
lemma gP:N jk aF 4:=V (H (J (J b4))) y4
lemma Gj:N jY aF 4:=V (I (F (J b4))) i5
lemma fI:b3 3250 1186 2064 255 0 0 4 [] Ez az=true:=by decide +kernel
lemma k0:N 3250 az 4:=d7 (I (H m7)) a7 fI
lemma Gk:N iX aF 4:=V (J (F (J b4))) k0
lemma fJ:b3 3250 1186 2064 255 0 0 3 [] Fa a6=true:=by decide +kernel
lemma Gl:d4 3250 3:=q4 (J (H m7)) a7 fJ
lemma Gm:d4 gg 3:=g0 (V (F (F (J b4))) (d9 Gl))
lemma fK:b3 jm 197664 6225 eh 32 32 4 [] Fb a6=true:=by decide +kernel
lemma v3:d4 jm 4:=q4 (F (H m7)) (G Gm a7) fK
lemma gQ:d4 53700201600 4:=g0 (V (H (F (J b4))) (d9 v3))
set_option maxHeartbeats 0 in
lemma fL:b3 dk fy fr dq df 0x9249249248a1 9 [4032,cs] Fc aF=true:=by decide +kernel
lemma gR:X dk aF 9 [4032,cs]:=d8 (H (H m7)) (G Q3 (G H9 (G Q5 (G Gi (G gP (G Gj (G Gk (G (i0 3967 gQ) a7)))))))) fL
lemma gS:X dk aF 9 [cs]:=e6 4032 (I (H (J b4))) gO (e5 (J (H (J b4))) gR)
lemma gT:X dk aF 9 []:=e6 cs (F (H (J b4))) gN (e5 (H (H (J b4))) gS)
lemma Gn:N dk aF 9:=t1 gT
lemma D2:N iy bn 9:=V (I (I (F b4))) Gn
lemma fM:b3 cw jq kv eh 2080 2210 7 [] Fd bd=true:=by decide +kernel
lemma A8:N cw bd 7:=d7 (I (I m8)) (G (a5 (H (I (J b4))) D0) (G (a5 (F (I (J b4))) v2) a7)) fM
lemma fN:b3 ib jq 19646119961 ix 32 32 8 [] Fe bd=true:=by decide +kernel
lemma gU:N ib bd 8:=d7 (J (I m8)) (G A8 a7) fN
lemma Go:N gq cc 8:=V (J (I (F b4))) gU
lemma fO:b3 da gk fs dl 32 32 9 [] Ff cc=true:=by decide +kernel
lemma gV:X da cc 9 []:=d8 (F (I m8)) (G Go a7) fO
lemma Q6:N jL az 4:=V (F (I (F b4))) i5
lemma fP:b3 cw jq kv eh 2080 2145 6 [] Fg az=true:=by decide +kernel
lemma l6:N cw az 6:=d7 (H (I m8)) (G v2 (G Q6 a7)) fP
lemma I1:N je az 6:=V (H (I (F b4))) l6
lemma gW:N 704645802 bp 6:=V (I (J (F b4))) l6
lemma fQ:b3 da gk fs dl fb 0x8a28a4 9 [cg] Fh bR=true:=by decide +kernel
lemma gX:X da bR 9 [cg]:=d8 (I (J m8)) (G (a5 (J (J (F b4))) v2) (G (a5 (J (J (F b4))) I1) (G (a5 (J (J (F b4))) l6) (G (a5 (F (J (F b4))) gW) a7)))) fQ
lemma gY:N jg bl 6:=V (H (J (F b4))) l6
lemma fR:b3 da gk fs dl fb 0x8a2922 9 [cm,cg] Fi bL=true:=by decide +kernel
lemma gZ:X da bL 9 [cm,cg]:=d8 (J (J m8)) (G (a5 (I (F (F b4))) l6) (G (a5 (I (F (F b4))) Q6) (G (a5 (I (F (F b4))) I1) (G (a5 (J (F (F b4))) gY) a7)))) fR
lemma fS:b3 da gk fs dl 32 33 9 [cr,cm,cg] Fj bd=true:=by decide +kernel
lemma hB:X da bd 9 [cr,cm,cg]:=d8 (F (J m8)) (G A8 a7) fS
lemma hC:N 43620761640 az 4:=V (F (F (F b4))) v2
lemma hE:N 42949675560 az 4:=V (H (F (F b4))) i5
lemma hG:N 35987128353 az 4:=V (I (H (F b4))) i5
lemma hH:N 35433482337 az 4:=V (J (H (F b4))) i5
lemma fT:b3 gb 134217890 587205193 ix 32 33 6 [] Fk az=true:=by decide +kernel
lemma A9:N gb az 6:=d7 (H (J m8)) (G i5 a7) fT
lemma fU:b3 da gk fs dl df 0x8a49249248a2 9 [cr,cu,cm,cg] Fl az=true:=by decide +kernel
lemma hJ:X da az 9 [cr,cu,cm,cg]:=d8 (I (F m8)) (G l6 (G I1 (G i5 (G hC (G hE (G hG (G hH (G A9 a7)))))))) fU
lemma hO:X da az 9 [cr,cm,cg]:=e6 cu (F (H (F b4))) hB (e5 (H (H (F b4))) hJ)
lemma hQ:X da az 9 [cm,cg]:=e6 cr (I (I (H b4))) gZ (e5 (J (I (H b4))) hO)
lemma hU:X da az 9 [cg]:=e6 cm (F (I (H b4))) gX (e5 (H (I (H b4))) hQ)
lemma hV:X da az 9 []:=e6 cg (I (J (H b4))) gV (e5 (J (J (H b4))) hU)
lemma D3:N da az 9:=t1 hV
lemma hW:N 49073359725 bn 9:=V (F (J (H b4))) D3
lemma Q7:N jv bn 9:=V (H (J (H b4))) D3
lemma fV:b3 dh ff er ch 32 33 10 [] Fm bi=true:=by decide +kernel
lemma hX:X dh bi 10 []:=d8 (J (F m8)) (G Gd a7) fV
lemma I2:N fx aF 4:=V (I (F (H b4))) k0
lemma fW:b3 dv 9663717378 2147487753 eh 2080 2210 7 [] Fn bo=true:=by decide +kernel
lemma D4:N dv bo 7:=d7 (F (F m8)) (G (a5 (J (F (H b4))) D0) (G (a5 (J (F (H b4))) I2) a7)) fW
lemma hY:N ik bo 7:=V (F (F (H b4))) D4
lemma fX:b3 kg 9666297858 19331809305 db 32 32 8 [] Fo bo=true:=by decide +kernel
lemma hZ:N kg bo 8:=d7 (H (F m8)) (G hY a7) fX
lemma fY:b3 dh ff er ch 32 33 10 [cs] Fp bo=true:=by decide +kernel
lemma iA:X dh bo 10 [cs]:=d8 (I (H m8)) (G hZ a7) fY
lemma Q8:N dv aF 6:=V (H (F (H b4))) s0
lemma fZ:b3 jy 8914082 4196368 jl 32 32 4 [] Fq a6=true:=by decide +kernel
lemma I3:d4 jy 4:=q4 (J (H m8)) (G t4 a7) fZ
lemma iB:d4 14913024 4:=g0 (V (I (H (H b4))) (d9 I3))
lemma gA:b3 im 230432 2584 eh 32 33 5 [] Fr aN=true:=by decide +kernel
lemma q1:N im aN 5:=d7 (F (H m8)) (G (i0 4091 Gm) a7) gA
lemma gB:b3 fh jM ks db 2080 2146 7 [] Fs aN=true:=by decide +kernel
lemma x3:N fh aN 7:=d7 (H (H m8)) (G (i0 4091 iB) (G q1 a7)) gB
lemma Q9:N gr aN 7:=V (J (H (H b4))) x3
lemma gC:b3 dt iq ii ea gz 0x218a2 9 [] Ft bj=true:=by decide +kernel
lemma Gp:N dt bj 9:=d7 (I (I m9)) (G (a5 (F (H (H b4))) I6) (G (a5 (F (H (H b4))) Q8) (G (a5 (H (H (H b4))) Q9) a7))) gC
lemma gD:b3 dh ff er ch 32 32 10 [cs,ci] Fu bj=true:=by decide +kernel
lemma iC:X dh bj 10 [cs,ci]:=d8 (J (I m9)) (G Gp a7) gD
lemma Gq:N ig bs 7:=V (I (I (I b5))) A8
lemma gE:b3 ds gl fw cl 32 33 9 [] Fv bs=true:=by decide +kernel
lemma iD:X ds bs 9 []:=d8 (F (I m9)) (G Gq a7) gE
lemma R0:N ep bc 6:=V (J (I (I b5))) s0
lemma gF:b3 el 10486816 ks eh 32 33 5 [] Fw a6=true:=by decide +kernel
lemma q2:d4 el 5:=q4 (H (I m9)) (G t4 a7) gF
lemma D5:d4 ed 5:=g0 (V (F (I (I b5))) (d9 q2))
lemma gG:b3 ds gl fw cl fb 0x8e2922 9 [ck] Fx bg=true:=by decide +kernel
lemma iE:X ds bg 9 [ck]:=d8 (I (J m9)) (G (a5 (H (I (I b5))) H9) (G (a5 (H (I (I b5))) Q5) (G (a5 (I (J (I b5))) R0) (G (i0 3965 D5) a7)))) gG
lemma gH:b3 gq 9797894176 34913389129 ix 32 32 7 [] Fy az=true:=by decide +kernel
lemma Gr:N gq az 7:=d7 (J (J m9)) (G I1 a7) gH
lemma iF:N 26850100825 bc 7:=V (J (J (I b5))) Gr
lemma Gs:N ed bl 6:=V (F (J (I b5))) l6
lemma iG:N jh bl 6:=V (H (J (I b5))) l6
lemma gI:b3 ds gl fw cl gz 0x228a1 9 [cu,ck] Fz bu=true:=by decide +kernel
lemma iH:X ds bu 9 [cu,ck]:=d8 (F (J m9)) (G (a5 (I (F (I b5))) iF) (G (a5 (J (F (I b5))) Gs) (G (a5 (J (F (I b5))) iG) a7))) gI
lemma Gt:N ep bv 7:=V (F (F (I b5))) D4
lemma gJ:b3 ds gl fw cl 32 33 9 [cr,cu,ck] Ga bv=true:=by decide +kernel
lemma iI:X ds bv 9 [cr,cu,ck]:=d8 (H (J m9)) (G Gt a7) gJ
lemma I4:N kr bc 4:=V (H (F (I b5))) k0
lemma iJ:N iX bc 4:=V (I (H (I b5))) y4
lemma iK:N 18258068544 bc 4:=V (J (H (I b5))) i5
lemma Cu:N kl bc 4:=V (F (H (I b5))) i5
lemma Cv:N ig bc 6:=V (H (H (I b5))) l6
lemma Po:b3 ds gl fw cl gf 0x229249248a3 9 [cr,cu,cm,ck] W9 bc=true:=by decide +kernel
lemma Tk:X ds bc 9 [cr,cu,cm,ck]:=d8 (I (F m9)) (G (i0 4093 D5) (G R0 (G I4 (G iJ (G iK (G Cu (G Cv a7))))))) Po
lemma Tl:X ds bc 9 [cr,cu,ck]:=e6 cm (I (I (J b5))) iI (e5 (J (I (J b5))) Tk)
lemma Tm:X ds bc 9 [cu,ck]:=e6 cr (F (I (J b5))) iH (e5 (H (I (J b5))) Tl)
lemma Tn:X ds bc 9 [ck]:=e6 cu (I (J (J b5))) iE (e5 (J (J (J b5))) Tm)
lemma To:X ds bc 9 []:=e6 ck (F (J (J b5))) iD (e5 (H (J (J b5))) Tn)
lemma Tp:N ds bc 9:=t1 To
lemma Pp:b3 dh ff er ch 32 32 10 [ct,cs,ci] X0 bg=true:=by decide +kernel
lemma Tq:X dh bg 10 [ct,cs,ci]:=d8 (J (F m9)) (G (a5 (I (J (I b5))) Tp) a7) Pp
lemma Pq:b3 dh ff er ch 32 33 10 [4032,ct,cs,ci] X1 bd=true:=by decide +kernel
lemma Tr:X dh bd 10 [4032,ct,cs,ci]:=d8 (F (F m9)) (G D1 a7) Pq
lemma P1:N js aF 5:=V (I (F (J b5))) q1
lemma Pr:b3 dh ff er ch dz 0x248e5963 10 [63,4032,ct,cs,ci] X2 aF=true:=by decide +kernel
lemma Ts:X dh aF 10 [63,4032,ct,cs,ci]:=d8 (H (F m9)) (G g6 (G Gk (G Q4 (G I6 (G P1 a7))))) Pr
lemma Tt:X dh aF 10 [4032,ct,cs,ci]:=e6 63 (J (F (J b5))) Tr (e5 (F (F (J b5))) Ts)
lemma Tu:X dh aF 10 [ct,cs,ci]:=e6 4032 (I (H (J b4))) Tq (e5 (H (F (J b5))) Tt)
lemma Tv:X dh aF 10 [cs,ci]:=e6 ct (I (H (J b5))) iC (e5 (J (H (J b5))) Tu)
lemma Tw:X dh aF 10 [cs]:=e6 ci (F (H (J b5))) iA (e5 (H (H (J b5))) Tv)
lemma Tx:X dh aF 10 []:=e6 cs (F (H (J b4))) hX (e5 (H (H (J b4))) Tw)
lemma Ty:N dh aF 10:=t1 Tx
lemma Ps:b3 ir 1186 kK eh 32 32 5 [] X3 az=true:=by decide +kernel
lemma Cw:N ir az 5:=d7 (I (H m9)) (G k0 a7) Ps
lemma Cx:N kS aF 5:=V (I (I (F b5))) Cw
lemma Pt:b3 js 2622594 4194840 eh 32 32 5 [] X4 bc=true:=by decide +kernel
lemma Tz:N js bc 5:=d7 (J (H m9)) (G I4 a7) Pt
lemma P2:N iu aF 5:=V (J (I (F b5))) Tz
lemma Cy:N ib aF 7:=V (F (I (F b5))) Gr
lemma Ua:N iv az 4:=V (H (I (F b5))) y4
lemma Pu:b3 ja 136880130 33554440 4095 32 32 5 [] X5 az=true:=by decide +kernel
lemma Ub:N ja az 5:=d7 (F (H m9)) (G Ua a7) Pu
lemma Cz:N ja br 5:=V (I (J (F b5))) Ub
lemma Uc:N 20724920320 aF 6:=V (J (J (F b5))) A9
lemma Da:N kH bc 6:=V (F (J (F b5))) l6
lemma Pv:b3 ey la kJ dw 2080 2080 7 [] X6 bc=true:=by decide +kernel
lemma Ud:N ey bc 7:=d7 (H (H m9)) (G s0 (G Da a7)) Pv
lemma Ue:N iU aF 7:=V (H (J (F b5))) Ud
lemma Pw:b3 kW 1154 318767185 jl 0 0 4 [] X7 bh=true:=by decide +kernel
lemma Uf:N kW bh 4:=d7 (I (I n0)) a7 Pw
lemma Ug:N 323825664 bh 4:=V (I (F (F b5))) Uf
lemma Px:b3 kN 136945664 323227648 dw 32 32 5 [] X8 bh=true:=by decide +kernel
lemma Uh:N kN bh 5:=d7 (J (I n0)) (G Ug a7) Px
lemma Py:b3 kM lf 323227673 cl fb 0x8a28a2 8 [] X9 bh=true:=by decide +kernel
lemma Ui:N kM bh 8:=d7 (F (I n0)) (G (a5 (J (F (F b5))) Cz) (G (a5 (F (F (F b5))) Cx) (G (a5 (F (F (F b5))) P2) (G Uh a7)))) Py
lemma G7:N jG aF 5:=V (H (F (F b5))) Cw
set_option maxHeartbeats 0 in
lemma Pz:b3 dr gj fv cp df 0x9218a3922924 10 [] Y0 bh=true:=by decide +kernel
lemma Uj:X dr bh 10 []:=d8 (H (I n0)) (G (a5 (F (F (F b5))) Cx) (G (a5 (F (F (F b5))) P2) (G (a5 (F (F (F b5))) Cy) (G (a5 (J (F (F b5))) Cz) (G (a5 (F (F (F b5))) Uc) (G (a5 (F (F (F b5))) Ue) (G Ui (G (a5 (F (F (F b5))) G7) a7)))))))) Pz
lemma Uk:N 704645760 aF 4:=V (I (H (F b5))) i5
lemma Db:N jz bc 4:=V (J (H (F b5))) k0
lemma Qa:b3 ey la kJ dw fb 0x8e38e1 8 [] Y1 bg=true:=by decide +kernel
lemma y2:N ey bg 8:=d7 (I (J n0)) (G (a5 (I (J (I b5))) s0) (G (a5 (I (J (I b5))) I4) (G (a5 (H (I (I b5))) Uk) (G (a5 (I (J (I b5))) Db) a7)))) Qa
lemma Dc:N iU bi 8:=V (F (H (F b5))) y2
lemma Qb:b3 ke 9800515586 19650576409 dl 32 32 9 [] Y2 bi=true:=by decide +kernel
lemma Ul:N ke bi 9:=d7 (J (J n0)) (G Dc a7) Qb
lemma Qc:b3 dr gj fv cp 32 32 10 [cv] Y3 bi=true:=by decide +kernel
lemma Um:X dr bi 10 [cv]:=d8 (F (J n0)) (G Ul a7) Qc
lemma P3:N jA bj 8:=V (H (H (F b5))) y2
lemma Qd:b3 dr gj fv cp 32 33 10 [cs,cv] Y4 bj=true:=by decide +kernel
lemma Un:X dr bj 10 [cs,cv]:=d8 (H (J n0)) (G P3 a7) Qd
lemma Qe:b3 dr gj fv cp 32 34 10 [ct,cs,cv] Y5 bd=true:=by decide +kernel
lemma Uo:X dr bd 10 [ct,cs,cv]:=d8 (I (F n0)) (G A8 a7) Qe
lemma Up:N iV aF 4:=V (I (I (H b5))) y4
set_option maxHeartbeats 0 in
lemma Qf:b3 dr gj fv cp gf 0x258a5965923 10 [63,ct,cs,cv] Y6 aF=true:=by decide +kernel
lemma Uq:X dr aF 10 [63,ct,cs,cv]:=d8 (J (F n0)) (G g6 (G G7 (G I2 (G Q4 (G Gb (G Cy (G Up a7))))))) Qf
lemma Ur:X dr aF 10 [ct,cs,cv]:=e6 63 (J (F (J b5))) Uo (e5 (J (I (H b5))) Uq)
lemma Us:X dr aF 10 [cs,cv]:=e6 ct (I (H (J b5))) Un (e5 (F (I (H b5))) Ur)
lemma Ut:X dr aF 10 [cv]:=e6 cs (F (H (J b4))) Um (e5 (H (I (H b5))) Us)
lemma Uu:X dr aF 10 []:=e6 cv (I (J (H b5))) Uj (e5 (J (J (H b5))) Ut)
lemma Uv:N dr aF 10:=t1 Uu
lemma Dd:N kU aF 4:=V (F (J (H b5))) i5
lemma P4:N jQ aF 4:=V (H (J (H b5))) k0
lemma G8:N iv aF 4:=V (I (F (H b5))) k0
lemma Uw:N 167772810 br 4:=V (J (F (H b5))) v2
lemma Qg:b3 jO 136840322 kX dw fb 0x8e38e3 8 [] Y7 bh=true:=by decide +kernel
lemma De:N jO bh 8:=d7 (F (F n0)) (G (a5 (F (F (F b5))) Dd) (G (a5 (F (F (F b5))) P4) (G (a5 (F (F (F b5))) G8) (G (a5 (J (F (F b5))) Uw) a7)))) Qg
lemma Qh:b3 kQ ld kX 0x3fffffffffffff 32 32 9 [] Y8 bh=true:=by decide +kernel
lemma Ux:N kQ bh 9:=d7 (H (F n0)) (G De a7) Qh
lemma Qi:b3 dd ec ez co 32 33 11 [] Y9 bh=true:=by decide +kernel
lemma Uy:X dd bh 11 []:=d8 (I (H n0)) (G Ux a7) Qi
lemma Uz:N jz bf 4:=V (F (F (H b5))) k0
lemma Df:N 15208122 aF 7:=V (H (F (H b5))) x3
lemma Va:N 715655850 bf 7:=V (I (H (H b5))) x3
lemma Qj:b3 kE kZ jE ea dz 0x21864922 9 [] Z0 bi=true:=by decide +kernel
lemma Vb:N kE bi 9:=d7 (J (H n0)) (G Gc (G (a5 (I (H (I b4))) G8) (G (a5 (J (H (H b5))) Uz) (G (a5 (I (H (I b4))) Df) (G (a5 (J (H (H b5))) Va) a7))))) Qj
lemma Qk:b3 ky kZ 860097113 di 32 32 10 [] Z1 bi=true:=by decide +kernel
lemma Vc:N ky bi 10:=d7 (F (H n0)) (G Vb a7) Qk
lemma Ql:b3 dd ec ez co 32 32 11 [cv] Z2 bi=true:=by decide +kernel
lemma Vd:X dd bi 11 [cv]:=d8 (H (H n0)) (G Vc a7) Ql
lemma Qm:b3 lh 107650 536 jl 0 0 4 [] Z3 bj=true:=by decide +kernel
lemma P5:N lh bj 4:=d7 (I (I n1)) a7 Qm
lemma G9:N jH aF 4:=V (F (H (H b5))) k0
lemma C7:N jn aF 4:=V (H (H (H b5))) k0
lemma Ve:N 704817834 aN 7:=V (I (I (I b7))) x3
lemma Dg:N kT aN 7:=V (J (I (I b7))) x3
lemma Dh:N iu aN 5:=V (F (I (I b7))) q1
set_option maxHeartbeats 0 in
lemma Qn:b3 kR lf 306184216 db 32 33 7 [] Z4 aN=true:=by decide +kernel
lemma Vf:N kR aN 7:=d7 (J (I n1)) (G Dh a7) Qn
lemma Vg:N 174762 bj 4:=V (H (I (I b7))) P5
def W2:List E:=[⟨58,0x1ff00000007f,0x23086184106460008205041b,0x1ff000000064,0x2308618410647ff082050464,0x230861841064600082050400,4096,0,4096,0x41041040041⟩,⟨3712,0x1fe00000007f80,0x4411821821800231142219a0,0x1fe00000006600,0x44118218219fe23114226620,0x441182182180023114220020,iZ,0,iZ,0x40041001041⟩,⟨0xe80000,0x1fffe000000000007f800000,0x800004004200844028882000,0x1fffe0000000000057000000,0x9fffe4004200844057082000,0x800004004200844000082000,0x40041041040,0,0x40041041040,0x1000000001⟩,⟨0x3a000000,0xe00000000000000f80000000,0x18e618638c1b198e4150c244,0xe00000000000000180000000,0xf8e618638c1b1981c150c244,0x18e618638c1b19804150c244,0x40000000041,0,0x40000000041,0x1041041000⟩,⟨0x8208208,0xe0f80003f000000f8e030000,0x500a28c00a4221186030889,0xe0f80003f000000e08000000,0xe5f8a28ff0a4221e08000889,0x500a28c00a4221000000889,0,0,0,0x41041041041⟩,⟨0x10410410,0x7c001c0000001c7c00,0xb24a55015641d4c4289c6412,0x7c001c000000001800,0xb24a557d565dd4c428801812,0xb24a55015641d4c428800012,0x40001041000,0,0x40001041000,0x1040000041⟩,⟨dz,0x1f001f8000001e0070600078,0x409500522912012850601160,0x1f001f8000001e0020000018,0x5f951fd229121f2820001118,0x409500522912012800001100,0x1040041040,0,0x1040041040,0x40001000001⟩]
set_option maxHeartbeats 0 in
lemma Ol:W2=i9 ip ec Z5 bj:=by rfl
noncomputable abbrev Pe:=t5 ip ec jE di df
abbrev O2:=k6 di df 0x9628a2965962 10 [] ip W2
abbrev N7:=O2.flatMap (fun s=>j9 ip di df 9 (true,s))
noncomputable abbrev N2:=u8 ip ec jE di df 9
set_option maxHeartbeats 0 in
lemma Mz:(N7.take 11).all (N2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Na:(N7.drop 11).all (N2)=true:=by decide +kernel
lemma Ov:N7.all (N2)=true:=m4 Mz Na
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:O2.all (Pe 10)=true:=v4 ip ec jE di df 7 O2 (by decide +kernel) Ov
lemma Vh:N ip bj 10:=B1 Ol (F (I n1)) (G (a5 (H (H (H b4))) x3) (G P5 (G (a5 (F (H (H b4))) G9) (G (a5 (F (H (H b4))) C7) (G (a5 (H (H (H b4))) Ve) (G (a5 (H (H (H b4))) Dg) (G (a5 (H (H (H b4))) Vf) (G Vg a7)))))))) Qo
lemma Qp:b3 dd ec ez co 32 32 11 [cs,cv] Z6 bj=true:=by decide +kernel
lemma Vi:X dd bj 11 [cs,cv]:=d8 (H (I n1)) (G Vh a7) Qp
lemma Qq:b3 dd ec ez co 32 34 11 [ct,cs,cv] Z7 bg=true:=by decide +kernel
lemma Vj:X dd bg 11 [ct,cs,cv]:=d8 (I (J n1)) (G y2 a7) Qq
lemma Qr:b3 kO 134324226 318771225 db gz 0x238a2 7 [] Z8 bd=true:=by decide +kernel
lemma Vk:N kO bd 7:=d7 (J (J n1)) (G (a5 (H (I (J b4))) Dd) (G (a5 (H (I (J b4))) C7) (G I0 a7))) Qr
lemma Di:N 45067 bd 3:=V (I (J (I b7))) Gg
lemma Qs:b3 245499 238754 6745 dq gz 0x248e4 8 [] Z9 bd=true:=by decide +kernel
lemma Vl:N 245499 bd 8:=d7 (F (J n1)) (G I0 (G (a5 (F (I (J b4))) k0) (G Di a7))) Qs
lemma Dj:N gy aF 7:=V (J (J (I b7))) t8
lemma Dk:N kY aF 4:=V (F (J (I b7))) i5
set_option maxHeartbeats 0 in
lemma Qt:b3 jN lg 855644761 cp gf 0x258a18a6965 10 [] Aa bd=true:=by decide +kernel
lemma Dl:N jN bd 10:=d7 (H (J n1)) (G (a5 (F (I (J b4))) k0) (G (a5 (H (I (J b4))) C7) (G I0 (G Vk (G Vl (G (a5 (H (I (J b4))) Dj) (G (a5 (H (I (J b4))) Dk) a7))))))) Qt
lemma Qu:b3 dd ec ez co 32 32 11 [4032,ct,cs,cv] Ab bd=true:=by decide +kernel
lemma Vm:X dd bd 11 [4032,ct,cs,cv]:=d8 (I (F n1)) (G Dl a7) Qu
set_option maxHeartbeats 0 in
lemma Qv:b3 kL ld 323228249 cp dz 0x23924924 9 [] Ac aF=true:=by decide +kernel
lemma Vn:N kL aF 9:=d7 (J (F n1)) (G P4 (G G8 (G G9 (G C7 (G P1 a7))))) Qv
def W3:List E:=[⟨59,0x1ffff0000000001ff,0x6070180e0380c0300e0c0e0000040401202077,0x1ffff000000000188,0x6070180e0380c0300e0c0fffff040401202188,0x6070180e0380c0300e0c0e0000040401202000,iZ,0,iZ,0x40041001041⟩,⟨3776,0x1fffe000000000007fe00,0x1818060700c0700c0700000060708481041ce80,0x1fffe0000000000063000,0x1818060700c0700c071fffe0607084810463080,0x1818060700c0700c07000000607084810400080,0x1001000,0,0x1001000,0x41040040041⟩,⟨0x3b000,0x1fffffffffe0000000000007ff80000,0x202008080000000000010100808000022880000,0x1fffffffffe0000000000005d700000,0x202008081fffffffffe1010080800005d700000,0x202008080000000000010100808000000000000,0x1041000041,0,0x1041000041,0x40000041000⟩,⟨0xec0000,0x1ffffffe00000000000000000003ff80000000,0xc0000000030080301802060303001b184020000,0x1ffffffe000000000000000000024e00000000,0xc1ffffffe300803018020603030024e04020000,0xc00000000300803018020603030000004020000,0x40041000,0,0x40041000,0x41001000041⟩,⟨0x3b000000,0xfe0000000000000000000000000fc0000000000,0x1c0f0701c0703c0e01c381c1c0f20248141108,0xfe00000000000000000000000000c0000000000,0xffc0f0701c0703c0e01c381c1c00e0248141108,0x1c0f0701c0703c0e01c381c1c0020248141108,65,0,65,0x41041041000⟩,⟨0x1041041,0,ga,0,ga,ga,0x1041040041,0,0x1041040041,0x40000001000⟩,⟨0x8208208,0xfe00ff80000003ff00000000000fc3c00e00000,0x12000240902800024080404020c0c00608422,0xfe00ff80000003ff00000000000f03000800000,0xfe12ff8240902bff02408040402f03000808422,0x1200024090280002408040402000000008422,0,0,0,0x41041041041⟩,⟨0x10410410,0x7fc00001fc00000000000f07e000,0x8504412092200122508014920a041210d062044,0x7fc00001fc00000000000201c000,0x850441209227fd22509fd4920a041210201c044,0x8504412092200122508014920a0412100000044,0x1001041000,0,0x1001041000,0x40040000041⟩,⟨dz,0x1ff00001ff800000000001fe0003c0700001f0,0x100084440004420884102000104824050010980,0x1ff00001ff800000000001fe00018020000070,0x11ff84441ffc42088410201ff04818020010870,0x100084440004420884102000104800000010800,0x41001041040,0,0x41001041040,0x40000001⟩]
set_option maxHeartbeats 0 in
lemma Om:W3=i9 dd ec Ad aF:=by rfl
noncomputable abbrev Pf:=t5 dd ec ez co df
abbrev O3:=k6 co df 0x8668e69a5963 11 [63,4032,ct,cs,cv] dd W3
abbrev G4:=O3.flatMap (fun s=>j9 dd co df 10 (true,s))
noncomputable abbrev G2:=u8 dd ec ez co df 10
set_option maxHeartbeats 0 in
lemma Nb:(G4.take 21).all (G2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nc:((G4.drop 21).take 13).all (G2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nd:(G4.drop 34).all (G2)=true:=by decide +kernel
lemma Ow:G4.all (G2)=true:=m4 Nb (i1 Nc Nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qw:O3.all (Pf 11)=true:=v4 dd ec ez co df 8 O3 (by decide +kernel) Ow
lemma Vo:X dd aF 11 [63,4032,ct,cs,cv]:=S2 Om (F (F n1)) (G Df (G P1 (G G7 (G G9 (G G8 (G Dj (G P4 (G Vn a7)))))))) Qw
lemma Vp:X dd aF 11 [4032,ct,cs,cv]:=e6 63 (J (F (J b5))) Vm (e5 (H (J (I b7))) Vo)
lemma Vq:X dd aF 11 [ct,cs,cv]:=e6 4032 (I (H (J b4))) Vj (e5 (I (F (I b7))) Vp)
lemma Vr:X dd aF 11 [cs,cv]:=e6 ct (I (H (J b5))) Vi (e5 (F (I (H b5))) Vq)
lemma Vs:X dd aF 11 [cv]:=e6 cs (F (H (J b4))) Vd (e5 (H (I (H b5))) Vr)
lemma Vt:X dd aF 11 []:=e6 cv (I (J (H b5))) Uy (e5 (J (J (H b5))) Vs)
lemma Vu:N dd aF 11:=t1 Vt
lemma Qx:b3 kx 146531750 927210073 iw 32 31 11 [] Ae ce=true:=by decide +kernel
lemma Vv:N kx ce 11:=d7 (H (F n1)) (G (a5 (J (F (I b7))) Vu) a7) Qx
lemma Vw:N 56908320117 bn 7:=V (F (F (I b7))) t8
def N5:List E:=[⟨63,0xfffffffffc000000000000000000ffff,0x3018030038006003800e003800c0018007000e00c00e00700000000001008100800048004001ce7,0xfffffffffc000000000000000000e318,0x3018030038006003800e003800c0018007000e00c00e007fffffffffc100810080004800400e318,0x3018030038006003800e003800c0018007000e00c00e00700000000001008100800048004000000,0x1040001001,0,0x1040001001,0x1041041040001040040⟩,⟨4032,0x1fffffffff000000000000000000000001ffff0000,0xc0600c00c001801c007000c007000600380070000000000003003801c2010209000810038e72000,0x1fffffffff000000000000000000000001c7180000,0xc0600c00c001801c007000c007000600380071fffffffff003003801c20102090008101c7182000,0xc0600c00c001801c007000c007000600380070000000000003003801c2010209000810000002000,0x1000000000000040,0,0x1000000000000040,0x1040041041041041001⟩,⟨0x3f000,0x1fffffffffffffffffe00000000000000000000000000007fffe00000000,0x100001001000200200080000000000000000000010010008004004002000200000010a1200000000,0x1fffffffffffffffffe00000000000000000000000000006f5ec00000000,0x100001001000200200081fffffffffffffffffe01001000800400400200020000006f5ec00000000,0x10000100100020020008000000000000000000001001000800400400200020000000000000000000,lz,0,lz,0x41040000000001000⟩,⟨0xfc0000,0xfffffffffffffe000000000000000000000000000000000000000000ffff8000000000000,0x600806000000000000000030008001800c0018002006003001801800c00040036198100040000000,0xfffffffffffffe000000000000000000000000000000000000000000c9e60000000000000,0x6008060fffffffffffffe030008001800c0018002006003001801800c000400c9e60100040000000,0x600806000000000000000030008001800c0018002006003001801800c00040000000100040000000,lA,0,lA,0x41040001040000041⟩,⟨0x3f000000,0x7ff0000000000000000000000000000000000000000000000000000007f00000000000000000,0xf80f00001e007c03c00f003c00f003e00f001e003c07803c01e01e00f000087c40222202481084108,0x7ff0000000000000000000000000000000000000000000000000000000300000000000000000,0xf80f07ff1e007c03c00f003c00f003e00f001e003c07803c01e01e00f000080340222202481084108,0xf80f00001e007c03c00f003c00f003e00f001e003c07803c01e01e00f000080040222202481084108,lx,0,lx,0x41001040000040000⟩,⟨0xfc0000000,0xfffff800000000000000000000000000000000000000000000000000003fff8000000000000000000,0x780e007801c007001c007003c007000e001c03801c00e00e007003cf00080444404902108210,0xfffff80000000000000000000000000000000000000000000000000000030f8000000000000000000,0xffffff80e007801c007001c007003c007000e001c03801c00e00e00700030f8080444404902108210,0x780e007801c007001c007003c007000e001c03801c00e00e0070000000080444404902108210,0x40000000000040000,0,0x40000000000040000,0x1001041041041001041⟩,⟨0x41041041,0xff8000000000000000000000000000000000000000000000000000000ff8000000000000000000,0xb500035034806a0648192054819402a814902920740b205902d02c816400f84120890a1208210421,0xff8000000000000000000000000000000000000000000000000000000f00000000000000000000,0xb5ff835034806a0648192054819402a814902920740b205902d02c81640f004120890a1208210421,0xb500035034806a0648192054819402a814902920740b205902d02c816400004120890a1208210421,0x1040000,0,0x1040000,0x1041041041040001041⟩,⟨0x208208208,0xfff007ff0007ffe00000000000003fff800000000000000000000000003f007f07800038000000000,0x28000090000009002400900280000012002400800400200200100083000301800018010420842,0xfff007ff0007ffe00000000000003fff800000000000000000000000003c007c06000020000000000,0xfff02fff0097ffe0090024009002bfff80120024008004002002001000bc007c06000020010420842,0x28000090000009002400900280000012002400800400200200100080000000000000010420842,lE,0,lE,0x41041041001041041⟩,⟨0x410410410,0x7ffc00000000001ffc000000000000000000000000007c01fc000000,0x4424924290222049022409222000111124844908001248924910490248104020241107401c4001084,0x7ffc00000000001ffc00000000000000000000000000080038000000,0x44249242902220490224092227ffd11124844909ffd24892491049024810402024110080038001084,0x442492429022204902240922200011112484490800124892491049024810402024110000000001084,0x40000001041,0,0x40000001041,0x1041041001041040000⟩,⟨gv,0xfff80000000001fff800000000000000000000000fff000000000000f800780000000fc00,0x8088440800044112104840000484220448209041202401200000902481208040c800680002084e000,0xfff80000000001fff800000000000000000000000fff00000000000030001000000001c00,0x80884408fffc4112104841fffc84220448209041202401200fff90248120804030001000020841c00,0x808844080004411210484000048422044820904120240120000090248120804000000000020840000,0x1041000000001041,0,0x1041000000001041,0x1040000041041040000⟩]
set_option maxHeartbeats 0 in
lemma On:N5=i9 a1 em Af ce:=by rfl
noncomputable abbrev Pg:=t5 a1 em ef cf cj
abbrev O4:List h9:=[⟨0,Nat.sub ln (e8 N5),N5⟩]
abbrev h7:=O4.flatMap (fun s=>j9 a1 cf cj 12 (true,s))
noncomputable abbrev k8:=u8 a1 em ef cf cj 12
noncomputable abbrev i3:=u8 a1 em ef cf cj 11
abbrev x9:=(h7.take 1).flatMap (j9 a1 cf cj 11)
set_option maxHeartbeats 0 in
lemma Kh:(x9.take 3).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ki:((x9.drop 3).take 2).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kj:((x9.drop 5).take 5).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kk:((x9.drop 10).take 8).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kl:((x9.drop 18).take 11).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Km:(x9.drop 29).all (i3)=true:=by decide +kernel
lemma Lm:x9.all (i3)=true:=m4 Kh (i1 Ki (i1 Kj (i1 Kk (i1 Kl Km))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nf:(h7.take 1).all (k8)=true:=t9 a1 em ef cf cj 9 (h7.take 1) (by decide +kernel) Lm
set_option maxHeartbeats 0 in
lemma Ng:((h7.drop 1).take 2).all (k8)=true:=by decide +kernel
abbrev y0:=((h7.drop 3).take 1).flatMap (j9 a1 cf cj 11)
set_option maxHeartbeats 0 in
lemma Kq:(y0.take 4).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kr:((y0.drop 4).take 5).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ks:((y0.drop 9).take 4).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kt:((y0.drop 13).take 5).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ku:((y0.drop 18).take 9).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kv:(y0.drop 27).all (i3)=true:=by decide +kernel
lemma Ln:y0.all (i3)=true:=m4 Kq (i1 Kr (i1 Ks (i1 Kt (i1 Ku Kv))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:((h7.drop 3).take 1).all (k8)=true:=t9 a1 em ef cf cj 9 ((h7.drop 3).take 1) (by decide +kernel) Ln
set_option maxHeartbeats 0 in
lemma Ni:((h7.drop 4).take 1).all (k8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nj:((h7.drop 5).take 1).all (k8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nk:((h7.drop 6).take 1).all (k8)=true:=by decide +kernel
abbrev M6:=((h7.drop 7).take 1).flatMap (j9 a1 cf cj 11)
set_option maxHeartbeats 0 in
lemma Kw:(M6.take 9).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kx:(M6.drop 9).all (i3)=true:=by decide +kernel
lemma Lo:M6.all (i3)=true:=m4 Kw Kx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nl:((h7.drop 7).take 1).all (k8)=true:=t9 a1 em ef cf cj 9 ((h7.drop 7).take 1) (by decide +kernel) Lo
abbrev M7:=((h7.drop 8).take 1).flatMap (j9 a1 cf cj 11)
set_option maxHeartbeats 0 in
lemma Ky:(M7.take 13).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kz:(M7.drop 13).all (i3)=true:=by decide +kernel
lemma Lp:M7.all (i3)=true:=m4 Ky Kz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nm:((h7.drop 8).take 1).all (k8)=true:=t9 a1 em ef cf cj 9 ((h7.drop 8).take 1) (by decide +kernel) Lp
set_option maxHeartbeats 0 in
lemma Nn:((h7.drop 9).take 2).all (k8)=true:=by decide +kernel
abbrev M8:=((h7.drop 11).take 1).flatMap (j9 a1 cf cj 11)
set_option maxHeartbeats 0 in
lemma La:(M8.take 17).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Lb:(M8.drop 17).all (i3)=true:=by decide +kernel
lemma Lq:M8.all (i3)=true:=m4 La Lb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma No:((h7.drop 11).take 1).all (k8)=true:=t9 a1 em ef cf cj 9 ((h7.drop 11).take 1) (by decide +kernel) Lq
set_option maxHeartbeats 0 in
lemma Ml:((h7.drop 12).take 1).all (k8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mm:((h7.drop 13).take 2).all (k8)=true:=by decide +kernel
abbrev F6:=((h7.drop 15).take 1).flatMap (j9 a1 cf cj 11)
set_option maxHeartbeats 0 in
lemma Js:(F6.take 5).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jt:((F6.drop 5).take 7).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ju:(F6.drop 12).all (i3)=true:=by decide +kernel
lemma Kn:F6.all (i3)=true:=m4 Js (i1 Jt Ju)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:((h7.drop 15).take 1).all (k8)=true:=t9 a1 em ef cf cj 9 ((h7.drop 15).take 1) (by decide +kernel) Kn
abbrev M1:=((h7.drop 16).take 1).flatMap (j9 a1 cf cj 11)
set_option maxHeartbeats 0 in
lemma Jv:(M1.take 14).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jw:(M1.drop 14).all (i3)=true:=by decide +kernel
lemma Ko:M1.all (i3)=true:=m4 Jv Jw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mo:((h7.drop 16).take 1).all (k8)=true:=t9 a1 em ef cf cj 9 ((h7.drop 16).take 1) (by decide +kernel) Ko
set_option maxHeartbeats 0 in
lemma Mp:((h7.drop 17).take 1).all (k8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mq:((h7.drop 18).take 6).all (k8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mr:((h7.drop 24).take 1).all (k8)=true:=by decide +kernel
abbrev M2:=((h7.drop 25).take 1).flatMap (j9 a1 cf cj 11)
set_option maxHeartbeats 0 in
lemma Jx:(M2.take 13).all (i3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jy:(M2.drop 13).all (i3)=true:=by decide +kernel
lemma Kp:M2.all (i3)=true:=m4 Jx Jy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ms:((h7.drop 25).take 1).all (k8)=true:=t9 a1 em ef cf cj 9 ((h7.drop 25).take 1) (by decide +kernel) Kp
set_option maxHeartbeats 0 in
lemma Mt:((h7.drop 26).take 1).all (k8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Mu:(h7.drop 27).all (k8)=true:=by decide +kernel
lemma Ox:h7.all (k8)=true:=m4 Nf (i1 Ng (i1 Nh (i1 Ni (i1 Nj (i1 Nk (i1 Nl (i1 Nm (i1 Nn (i1 No (i1 Ml (i1 Mm (i1 Mn (i1 Mo (i1 Mp (i1 Mq (i1 Mr (i1 Ms (i1 Mt Mu))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qy:O4.all (Pg 13)=true:=v4 a1 em ef cf cj 10 O4 (by decide +kernel) Ox
lemma Vx:X a1 ce 13 ce:=Hf On (I (H n1)) (G (a5 (H (F (I b7))) s1) (G (a5 (J (F (I b7))) g6) (G (a5 (J (F (I b7))) I6) (G (a5 (H (F (I b7))) gK) (G (a5 (H (F (I b7))) gL) (G (a5 (J (F (I b7))) Q3) (G (a5 (H (F (I b7))) D2) (G (a5 (H (F (I b7))) hW) (G (a5 (H (F (I b7))) Q7) (G (a5 (J (F (I b7))) Ty) (G (a5 (J (F (I b7))) Uv) (G Vv (G (a5 (H (F (I b7))) Vw) a7))))))))))))) Qy
lemma Dm:N fa bk 6:=V (I (H (I b7))) s0
lemma Vy:N dv bk 6:=V (J (H (I b7))) s0
lemma Vz:N ee bk 6:=V (F (H (I b7))) s0
lemma Dn:N ed bk 6:=V (H (H (I b7))) l6
lemma Wa:N fu bk 6:=V (I (I (J b7))) l6
lemma Do:N ie bk 6:=V (J (I (J b7))) l6
lemma Qz:b3 dt iq ii ea gv 0x8a28a28a2 9 [] Ag bk=true:=by decide +kernel
lemma P6:N dt bk 9:=d7 (J (H n1)) (G Dm (G Vy (G Vz (G Dn (G Wa (G Do a7)))))) Qz
lemma Dp:N gp bk 9:=V (F (I (J b7))) P6
lemma Ra:b3 cq dc cy ch 2080 2080 10 [] Ah bk=true:=by decide +kernel
lemma Wb:X cq bk 10 []:=d8 (F (H n1)) (G P6 (G Dp a7)) Ra
lemma Rb:b3 eg 1073742880 51539609681 jl 0 0 7 [] Ai bq=true:=by decide +kernel
lemma y3:N eg bq 7:=d7 (H (H n1)) a7 Rb
lemma Wc:N iz bq 7:=V (H (I (J b7))) y3
lemma Rc:b3 dy kt jW dw 32 32 8 [] Aj bq=true:=by decide +kernel
lemma Wd:N dy bq 8:=d7 (I (I n2)) (G Wc a7) Rc
lemma Rd:b3 cq dc cy ch 32 33 10 [ci] Ak bq=true:=by decide +kernel
lemma We:X cq bq 10 [ci]:=d8 (J (I n2)) (G Wd a7) Rd
lemma Dq:N jT bs 8:=V (I (J (J b7))) D1
lemma Re:b3 cq dc cy ch 32 33 10 [ci,cg] Al bs=true:=by decide +kernel
lemma Wf:X cq bs 10 [ci,cg]:=d8 (F (I n2)) (G Dq a7) Re
lemma Wg:N iz bv 7:=V (J (J (J b7))) y3
lemma Rf:b3 cq dc cy ch 32 34 10 [ci,ck,cg] Am bv=true:=by decide +kernel
lemma Wh:X cq bv 10 [ci,ck,cg]:=d8 (H (I n2)) (G Wg a7) Rf
lemma Wi:N 46171077312 bg 8:=V (F (J (J b7))) D1
lemma Rg:b3 cq dc cy ch 32 33 10 [ci,cm,ck,cg] An bg=true:=by decide +kernel
lemma Wj:X cq bg 10 [ci,cm,ck,cg]:=d8 (I (J n2)) (G Wi a7) Rg
lemma Dr:N eg bu 7:=V (H (J (J b7))) y3
lemma Rh:b3 cq dc cy ch 32 34 10 [ci,cu,cm,ck,cg] Ao bu=true:=by decide +kernel
lemma Wk:X cq bu 10 [ci,cu,cm,ck,cg]:=d8 (J (J n2)) (G Dr a7) Rh
lemma Wl:N 3250 bc 4:=V (I (F (J b7))) k0
lemma Wm:N 18253612113 bc 4:=V (J (F (J b7))) i5
lemma Wn:N gu bc 4:=V (F (F (J b7))) y4
lemma Ds:d4 ku 3:=g0 (V (H (F (J b7))) (d9 t4))
lemma Wo:d4 3221237952 3:=g0 (V (I (H (J b7))) (d9 t4))
lemma Wp:d4 10737418890 3:=g0 (V (J (H (J b7))) (d9 t4))
lemma Wq:d4 18253681728 3:=g0 (V (F (H (J b7))) (d9 t4))
lemma C8:d4 fu 5:=g0 (V (H (H (J b7))) (d9 q2))
lemma Dt:d4 ie 5:=g0 (V (I (I (F b7))) (d9 q2))
lemma Ri:b3 fh jM ks db 32 32 6 [] Ap a6=true:=by decide +kernel
lemma Wr:d4 fh 6:=q4 (F (J n2)) (G q2 a7) Ri
lemma Du:d4 gr 6:=g0 (V (J (I (F b7))) (d9 Wr))
lemma Ws:d4 408946176 3:=g0 (V (F (I (F b7))) (d9 t4))
lemma Rj:b3 dj ij jF eh 32 33 5 [] Aq a6=true:=by decide +kernel
lemma A6:d4 dj 5:=q4 (H (J n2)) (G Ws a7) Rj
lemma Dv:d4 fa 5:=g0 (V (H (I (F b7))) (d9 A6))
lemma Wt:d4 ee 5:=g0 (V (I (J (F b7))) (d9 A6))
lemma Dw:d4 dv 5:=g0 (V (J (J (F b7))) (d9 A6))
lemma Wu:d4 187433664 4:=g0 (V (F (J (F b7))) (d9 v3))
lemma Rk:b3 it ij kV db 2080 2144 6 [] Ar a6=true:=by decide +kernel
lemma Wv:d4 it 6:=q4 (I (F n2)) (G A6 (G Wu a7)) Rk
lemma Dx:d4 iS 6:=g0 (V (H (J (F b7))) (d9 Wv))
lemma Rl:b3 104025 99328 4697 jl 0 0 3 [] As a6=true:=by decide +kernel
lemma Dy:d4 104025 3:=q4 (J (F n2)) a7 Rl
lemma Rm:b3 112347 107650 4697 dw 32 32 4 [] At a6=true:=by decide +kernel
lemma Dz:d4 112347 4:=q4 (F (F n2)) (G Dy a7) Rm
set_option maxHeartbeats 0 in
lemma Rn:b3 dt iq ii ea cj lq 8 [] Au a6=true:=by decide +kernel
lemma P7:d4 dt 8:=q4 (H (F n2)) (G D5 (G Ds (G Wo (G Wp (G Wq (G C8 (G Dt (G Du (G Dv (G Wt (G Dw (G Dx (G Dz a7))))))))))))) Rn
lemma P8:d4 gp 8:=g0 (V (I (F (F b7))) (d9 P7))
lemma Ro:b3 it ij kV db 32 32 7 [] Av bc=true:=by decide +kernel
lemma Ea:N it bc 7:=d7 (I (H n2)) (G s0 a7) Ro
lemma Ww:N 44023585385 bt 7:=V (J (F (F b7))) Ea
lemma Rp:b3 cn dg cz cl 32 32 8 [] Aw bt=true:=by decide +kernel
lemma Wx:X cn bt 8 []:=d8 (J (H n2)) (G Ww a7) Rp
lemma Wy:N jb bp 4:=V (F (F (F b7))) i5
lemma Wz:N gu bp 4:=V (H (F (F b7))) k0
lemma Xa:N jf bp 4:=V (I (H (F b7))) k0
lemma Xb:N 60129542200 bp 4:=V (J (H (F b7))) i5
lemma Rq:b3 cn dg cz cl dz 0x238e38e1 8 [cg] Ax bp=true:=by decide +kernel
lemma Xc:X cn bp 8 [cg]:=d8 (F (H n2)) (G (i0 3583 Dx) (G Wy (G Wz (G Xa (G Xb a7))))) Rq
lemma Xd:N iQ bl 6:=V (F (H (F b7))) l6
lemma Xe:N iP bl 6:=V (H (H (F b7))) l6
lemma Rr:b3 cn dg cz cl 2080 2145 8 [cm,cg] Ay bl=true:=by decide +kernel
lemma Xf:X cn bl 8 [cm,cg]:=d8 (H (H n2)) (G Xd (G Xe a7)) Rr
lemma Rs:b3 cn dg cz cl 32 33 8 [cr,cm,cg] Az bk=true:=by decide +kernel
lemma Xg:X cn bk 8 [cr,cm,cg]:=d8 (I (I n3)) (G Dm a7) Rs
lemma Rt:b3 cn dg cz cl 32 32 8 [ci,cr,cm,cg] Ba aN=true:=by decide +kernel
lemma Xh:X cn aN 8 [ci,cr,cm,cg]:=d8 (J (I n3)) (G t8 a7) Rt
lemma Xi:N iS be 7:=V (I (I (H b7))) Ea
lemma Ru:b3 cn dg cz cl 32 32 8 [ct,ci,cr,cm,cg] Bb be=true:=by decide +kernel
lemma Xj:X cn be 8 [ct,ci,cr,cm,cg]:=d8 (F (I n3)) (G Xi a7) Ru
lemma Eb:d4 iQ 5:=g0 (V (J (I (H b7))) (d9 q2))
lemma Ec:d4 iP 5:=g0 (V (F (I (H b7))) (d9 q2))
lemma Ed:d4 jZ 5:=g0 (V (H (I (H b7))) (d9 A6))
lemma Rv:b3 cn dg cz cl dz 0x228a28a3 8 [ct,ci,cr,cm,ck,cg] Bc a6=true:=by decide +kernel
lemma Xk:X cn a6 8 [ct,ci,cr,cm,ck,cg]:=d8 (H (I n3)) (G (d9 v3) (G (d9 Dv) (G (d9 Eb) (G (d9 Ec) (G (d9 Ed) a7))))) Rv
lemma Xl:X cn a6 8 [ct,ci,cr,cm,cg]:=e6 ck (I (J (H b7))) Xj (e5 (J (J (H b7))) Xk)
lemma Xm:X cn a6 8 [ci,cr,cm,cg]:=e6 ct (F (J (H b7))) Xh (e5 (H (J (H b7))) Xl)
lemma Xn:X cn a6 8 [cr,cm,cg]:=e6 ci (I (F (H b7))) Xg (e5 (J (F (H b7))) Xm)
lemma Xo:X cn a6 8 [cm,cg]:=e6 cr (F (F (H b7))) Xf (e5 (J (I (H b4))) Xn)
lemma Xp:X cn a6 8 [cg]:=e6 cm (H (F (H b7))) Xc (e5 (H (I (H b4))) Xo)
lemma Xq:X cn a6 8 []:=e6 cg (I (H (H b7))) Wx (e5 (J (J (H b4))) Xp)
lemma Ee:d4 cn 8:=g0 (t1 Xq)
set_option maxHeartbeats 0 in
lemma Rw:b3 cq dc cy ch gf 0x21861965965 10 [ci,cr,cu,cm,ck,cg] Bd bc=true:=by decide +kernel
lemma Xr:X cq bc 10 [ci,cr,cu,cm,ck,cg]:=d8 (I (J n3)) (G Cu (G Wl (G Wm (G Wn (G (i0 4093 P7) (G (i0 4093 P8) (G (i0 4093 Ee) a7))))))) Rw
lemma Xs:X cq bc 10 [ci,cu,cm,ck,cg]:=e6 cr (F (I (J b5))) Wk (e5 (J (H (H b7))) Xr)
lemma Xt:X cq bc 10 [ci,cm,ck,cg]:=e6 cu (I (J (J b5))) Wj (e5 (F (H (H b7))) Xs)
lemma Xu:X cq bc 10 [ci,ck,cg]:=e6 cm (I (I (J b5))) Wh (e5 (H (H (H b7))) Xt)
lemma Xv:X cq bc 10 [ci,cg]:=e6 ck (F (J (J b5))) Wf (e5 (I (I (I d0))) Xu)
lemma Xw:X cq bc 10 [ci]:=e6 cg (J (I (I d0))) We (e5 (F (I (I d0))) Xv)
lemma Ef:N iV aN 4:=V (H (I (I d0))) k0
lemma Eg:N kh aN 5:=V (I (J (I d0))) q1
lemma Xx:N 45097331328 aN 5:=V (J (J (I d0))) q1
lemma Eh:d4 ka 5:=g0 (V (F (J (I d0))) (d9 q2))
lemma Xy:N jf bt 4:=V (H (J (I d0))) k0
lemma Xz:N gg bt 4:=V (I (F (I d0))) k0
lemma Rx:b3 dy kt jW dw 2080 2275 8 [] Be bx=true:=by decide +kernel
lemma H0:N dy bx 8:=d7 (J (J n3)) (G (a5 (J (F (I d0))) Xy) (G (a5 (J (F (I d0))) Xz) a7)) Rx
lemma Ry:b3 cn dg cz cl 32 32 9 [] Bf bx=true:=by decide +kernel
lemma Ya:X cn bx 9 []:=d8 (F (J n3)) (G H0 a7) Ry
lemma Ei:N dy bw 8:=V (F (F (I d0))) H0
lemma Rz:b3 cn dg cz cl 32 32 9 [cg] Bg bw=true:=by decide +kernel
lemma Yb:X cn bw 9 [cg]:=d8 (H (J n3)) (G Ei a7) Rz
lemma Ej:N dy ca 8:=V (H (F (I d0))) H0
lemma Sa:b3 cn dg cz cl 32 32 9 [ck,cg] Bh ca=true:=by decide +kernel
lemma Yc:X cn ca 9 [ck,cg]:=d8 (I (F n3)) (G Ej a7) Sa
lemma Yd:N 44023582720 aN 4:=V (I (H (I d0))) k0
lemma Ek:N iT aN 4:=V (J (H (I d0))) k0
lemma Ye:N 60129775104 aN 5:=V (F (H (I d0))) q1
lemma Yf:N 60129771576 aN 5:=V (H (H (I d0))) q1
lemma Yg:N 939757056 aN 5:=V (I (I (J d0))) q1
lemma Yh:N 939753528 aN 5:=V (J (I (J d0))) q1
lemma Sb:b3 kI 134448160 805308952 dw gz 0x21861 7 [] Bi aN=true:=by decide +kernel
lemma Yi:N kI aN 7:=d7 (J (F n3)) (G q1 (G Yg (G Yh a7))) Sb
lemma Yj:N dy aN 7:=V (F (I (J d0))) Yi
set_option maxHeartbeats 0 in
lemma Sc:b3 cn dg cz cl jo 0x218e39249248e1 9 [cm,ck,cg] Bj aN=true:=by decide +kernel
lemma Yk:X cn aN 9 [cm,ck,cg]:=d8 (F (F n3)) (G t8 (G q1 (G Gy (G Gz (G Yd (G Ek (G Ye (G Yf (G Yj a7))))))))) Sc
lemma Yl:X cn aN 9 [ck,cg]:=e6 cm (H (I (J d0))) Yc (e5 (I (J (J d0))) Yk)
lemma Ym:X cn aN 9 [cg]:=e6 ck (J (J (J d0))) Yb (e5 (F (J (J d0))) Yl)
lemma Yn:X cn aN 9 []:=e6 cg (H (J (J d0))) Ya (e5 (J (J (H b4))) Ym)
lemma H1:N cn aN 9:=t1 Yn
set_option maxHeartbeats 0 in
lemma Sd:b3 cq dc cy ch df 0x8249249618a4 10 [4032,ci] Bk aN=true:=by decide +kernel
lemma Yo:X cq aN 10 [4032,ci]:=d8 (H (F n3)) (G (i0 4091 C8) (G Q9 (G (i0 4091 P8) (G Ef (G Eg (G Xx (G (i0 4091 Eh) (G H1 a7)))))))) Sd
lemma Yp:X cn bw 9 []:=Ct [] (a5 (I (F (J d0))) H1)
lemma Se:b3 cn dg cz cl 32 32 9 [ct] Bl bs=true:=by decide +kernel
lemma Yq:X cn bs 9 [ct]:=d8 (I (H n3)) (G Dq a7) Se
lemma El:N iz cb 7:=V (J (F (J d0))) y3
lemma Sf:b3 cn dg cz cl 32 33 9 [4032,ct] Bm cb=true:=by decide +kernel
lemma Yr:X cn cb 9 [4032,ct]:=d8 (J (H n3)) (G El a7) Sf
lemma Ys:N gu be 4:=V (F (F (J d0))) k0
lemma Yt:N jb be 4:=V (H (F (J d0))) i5
lemma Yu:N 52613352512 be 4:=V (I (H (J d0))) i5
lemma Yv:N iT be 4:=V (J (H (J d0))) y4
lemma Yw:N gg be 4:=V (F (H (J d0))) k0
lemma Yx:N 26843547200 be 4:=V (H (H (J d0))) v2
lemma Yy:N fa be 6:=V (I (I (F d0))) s0
set_option maxHeartbeats 0 in
lemma Sg:b3 cn dg cz cl jo 0x229249249248e3 9 [63,4032,ct] Bn be=true:=by decide +kernel
lemma Yz:X cn be 9 [63,4032,ct]:=d8 (F (H n3)) (G (i0 3071 Eb) (G (i0 3071 Ec) (G Ys (G Yt (G Yu (G Yv (G Yw (G Yx (G Yy a7))))))))) Sg
lemma Za:X cn be 9 [4032,ct]:=e6 63 (J (I (F d0))) Yr (e5 (F (I (F d0))) Yz)
lemma Zb:X cn be 9 [ct]:=e6 4032 (H (I (F d0))) Yq (e5 (I (J (F d0))) Za)
lemma Zc:X cn be 9 []:=e6 ct (J (J (F d0))) Yp (e5 (F (J (F d0))) Zb)
lemma Em:N cn be 9:=t1 Zc
lemma En:N cn bt 9:=V (H (J (F d0))) Em
lemma Sh:b3 cq dc cy ch 32 32 10 [4032,ct,ci] Bo bt=true:=by decide +kernel
lemma Zd:X cq bt 10 [4032,ct,ci]:=d8 (H (H n3)) (G En a7) Sh
lemma Si:b3 cq dc cy ch 32 32 10 [4032,ct,ci,cg] Bp be=true:=by decide +kernel
lemma Ze:X cq be 10 [4032,ct,ci,cg]:=d8 (I (I n4)) (G Em a7) Si
lemma Zf:N 817892352 bc 4:=V (I (F (F d0))) i5
lemma Zg:N 805309488 bc 4:=V (J (F (F d0))) i5
lemma Zh:N 402654744 bc 4:=V (F (F (F d0))) i5
lemma Zi:N 6293016 bc 4:=V (H (F (F d0))) i5
lemma Zj:N el bc 6:=V (I (H (F d0))) l6
lemma Sj:b3 ia lc 809503256 db gv 0x8638e38e1 8 [] Bq bc=true:=by decide +kernel
lemma H2:N ia bc 8:=d7 (J (I n4)) (G Da (G Zf (G Zg (G Zh (G Zi (G Zj a7)))))) Sj
lemma H3:N fp bp 8:=V (J (H (F d0))) H2
lemma Sk:b3 cq dc cy ch 32 33 10 [4032,ct,ci,ck,cg] Br bp=true:=by decide +kernel
lemma Zk:X cq bp 10 [4032,ct,ci,ck,cg]:=d8 (F (I n4)) (G H3 a7) Sk
lemma Eo:N fp aF 7:=V (F (H (F d0))) t8
lemma Ep:N fq aF 7:=V (H (H (F d0))) t8
lemma Sl:b3 cq dc cy ch gv 0x8a29638e4 10 [4032,ct,ci,cm,ck,cg] Bs aF=true:=by decide +kernel
lemma Zl:X cq aF 10 [4032,ct,ci,cm,ck,cg]:=d8 (H (I n4)) (G (i0 3967 D5) (G Q8 (G I6 (G D0 (G Eo (G Ep a7)))))) Sl
lemma H4:N fq bl 8:=V (I (I (H d0))) H2
lemma Sm:b3 cq dc cy ch 32 33 10 [4032,ct,ci,cu,cm,ck,cg] Bt bl=true:=by decide +kernel
lemma Zm:X cq bl 10 [4032,ct,ci,cu,cm,ck,cg]:=d8 (I (J n4)) (G H4 a7) Sm
lemma Zn:d4 53687094450 4:=g0 (V (J (I (H d0))) (d9 v3))
lemma Zo:d4 170601 3:=g0 (V (F (I (H d0))) (d9 Dy))
def W4:List E:=[⟨59,0x7ff00000001ff,0x1987060c1c638000820902077,0x7ff0000000188,0x1987060c1c63fff0820902188,0x1987060c1c638000820902000,0x1000000000000,0,0x1000000000000,0x1041040041041041041⟩,⟨3776,0x3ff800000003fe00,0x66183830e0000c7104421ce80,0x3ff8000000023000,0x66183830e3ff8c71044223080,0x66183830e0000c71044200080,0x1000040000000000,0,0x1000040000000000,0x1040041001041041041⟩,⟨0x3b000,0x7ffffffc00000001ffc0000,0x8000000000841080089440000,0x7ffffffc000000016b80000,0x807ffffffc841080096b80000,0x8000000000841080080000000,0x40040000001000000,0,0x40040000001000000,0x1001001041040041041⟩,⟨kq,0xff8000000000000ffe0000000,0x60c1c30318630e7120a1108,0xff800000000000018e0000000,0xffe0c1c3031863018f20a1108,0x60c1c3031863000120a1108,lD,0,lD,0x41041040041040041⟩,⟨0x40001041,0x7800000000000007e0000000,0xa8090a1424a494900e9444211,0x780000000000000700000000,0xaf890a1424a49490709444211,0xa8090a1424a49490009444211,0x40040000000000040,0,0x40040000000000040,0x1001001041041041001⟩,⟨0x80002082,0x3fc1f83f00000c1e0f,0x20404001002002100081008,0x3fc1f83f0000040e07,0x204043fd1fa3f2100040e07,0x20404001002002100000000,lC,0,lC,0x41041000041001041⟩,⟨0x200008208,0xf80001fc0000000f800700000,0x292140048410821800308422,0xf80001fc0000000e000400000,0xfa9215fc4841082e000408422,0x292140048410820000008422,0x41001001001000000,0,0x41001001001000000,0x1000040040040041041⟩,⟨0x400010410,0xfe0003e0000000383e000,0x11440089100a4104202822044,0xfe0003e0000000101c000,0x1144fe8913ea410420101c044,0x11440089100a4104200000044,lB,0,lB,0x41040001041041040⟩,⟨0x800020820,0x7f000000007c0001c0001f0,0x4400a12282100248414010980,0x7f000000007c00008000070,0x447fa12282107e48408010870,0x4400a12282100248400010800,0x1040000041001040,0,0x1040000041001040,0x1040001041000040001⟩]
set_option maxHeartbeats 0 in
lemma Oo:W4=i9 cq dc Bu a6:=by rfl
noncomputable abbrev Ph:=t5 cq dc cy ch cj
abbrev O5:=k6 ch cj lm 10 [4032,ct,ci,cr,cu,cm,ck,cg] cq W4
abbrev A4:=O5.flatMap (fun s=>j9 cq ch cj 9 (true,s))
noncomputable abbrev A0:=u8 cq dc cy ch cj 9
set_option maxHeartbeats 0 in
lemma Np:(A4.take 48).all (A0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nq:((A4.drop 48).take 16).all (A0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nr:((A4.drop 64).take 19).all (A0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ns:((A4.drop 83).take 29).all (A0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nt:(A4.drop 112).all (A0)=true:=by decide +kernel
lemma Oy:A4.all (A0)=true:=m4 Np (i1 Nq (i1 Nr (i1 Ns Nt)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sn:O5.all (Ph 10)=true:=v4 cq dc cy ch cj 7 O5 (by decide +kernel) Oy
lemma Zp:X cq a6 10 [4032,ct,ci,cr,cu,cm,ck,cg]:=S2 Oo (J (J n4)) (G (d9 P8) (G (d9 Du) (G (d9 Dz) (G (d9 Ee) (G (d9 D5) (G (d9 P7) (G (d9 v3) (G (d9 Ed) (G (d9 Eh) (G (d9 Dt) (G (d9 C8) (G (d9 Zn) (G (d9 Zo) a7))))))))))))) Sn
lemma Zq:X cq a6 10 [4032,ct,ci,cu,cm,ck,cg]:=e6 cr (F (F (H b7))) Zm (e5 (H (I (H d0))) Zp)
lemma Zr:X cq a6 10 [4032,ct,ci,cm,ck,cg]:=e6 cu (I (J (H d0))) Zl (e5 (J (J (H d0))) Zq)
lemma Zs:X cq a6 10 [4032,ct,ci,ck,cg]:=e6 cm (H (F (H b7))) Zk (e5 (F (J (H d0))) Zr)
lemma Zt:X cq a6 10 [4032,ct,ci,cg]:=e6 ck (I (J (H b7))) Ze (e5 (H (J (H d0))) Zs)
lemma Zu:X cq a6 10 [4032,ct,ci]:=e6 cg (I (H (H b7))) Zd (e5 (I (F (H d0))) Zt)
lemma Zv:X cq a6 10 [4032,ci]:=e6 ct (F (J (H b7))) Yo (e5 (J (F (H d0))) Zu)
lemma Zw:X cq a6 10 [ci]:=e6 4032 (F (F (H d0))) Xw (e5 (H (F (H d0))) Zv)
lemma Zx:X cq a6 10 []:=e6 ci (I (F (H b7))) Wb (e5 (I (H (H d0))) Zw)
lemma Zy:d4 cq 10:=g0 (t1 Zx)
lemma Zz:X a1 (B 4095) 13 (B 4095):=e2 e1 e3 (J (H (H d0))) (i0 4095 Zy)
lemma aA:X a1 az 13 az:=e2 e1 e3 (F (H (H d0))) D3
lemma aB:X a1 bc 13 bc:=e2 e1 e3 (H (H (H d0))) H2
lemma aC:X a1 aN 13 aN:=e2 e1 e3 (I (I (I d5))) H1
lemma aD:N 44034162688 bf 4:=V (J (I (I d5))) k0
lemma aE:N 35995779072 bf 4:=V (F (I (I d5))) i5
lemma aG:N jk bf 4:=V (H (I (I d5))) k0
lemma aH:N 3272343552 bf 4:=V (I (J (I d5))) i5
lemma aI:N 45108169344 bf 5:=V (J (J (I d5))) q1
lemma aJ:N 45108169386 bf 7:=V (F (J (I d5))) x3
lemma aK:d4 715653162 4:=g0 (V (H (J (I d5))) (d9 I3))
lemma aL:d4 45108166698 4:=g0 (V (I (F (I d5))) (d9 I3))
lemma aM:d4 37590141120 5:=g0 (V (J (F (I d5))) (d9 q2))
lemma So:b3 kf 9798000642 19646124057 cl dz 0x228a28e3 8 [] Bv aN=true:=by decide +kernel
lemma aO:N kf aN 8:=d7 (F (J n4)) (G Ef (G Ek (G Eg (G (i0 4091 C8) (G Dh a7))))) So
lemma aP:N 46903593664 bf 8:=V (F (F (I d5))) aO
lemma aQ:d4 13048896 4:=g0 (V (H (F (I d5))) (d9 v3))
lemma Sp:b3 237177 230432 6745 db 2080 2144 6 [] Bw aN=true:=by decide +kernel
lemma aR:N 237177 aN 6:=d7 (H (J n4)) (G q1 (G (i0 4091 v3) a7)) Sp
lemma Sq:b3 15179385 jM 4463193 cl fb 0x8638e0 8 [] Bx aN=true:=by decide +kernel
lemma aS:N 15179385 aN 8:=d7 (I (F n4)) (G x3 (G (i0 4091 v3) (G (i0 4091 aQ) (G aR a7)))) Sq
lemma aT:N 732695275 bf 8:=V (I (H (I d5))) aS
lemma aU:d4 7516192775 3:=g0 (V (J (H (I d5))) (d9 t4))
lemma aV:d4 7516221440 3:=g0 (V (F (H (I d5))) (d9 t4))
lemma aW:d4 13958696973 5:=g0 (V (H (H (I d5))) (d9 A6))
lemma aX:d4 15032442894 4:=g0 (V (I (I (J d5))) (d9 I3))
lemma Sr:b3 kp 9663733766 6442455049 db dz 0x218228a0 6 [] By a6=true:=by decide +kernel
lemma aY:d4 kp 6:=q4 (J (F n4)) (G Dw (G aU (G aV (G aW (G aX a7))))) Sr
lemma aZ:d4 46182170667 6:=g0 (V (J (I (J d5))) (d9 aY))
abbrev Pd:=i9 eo 9808904354 Bz bf
noncomputable abbrev N6:=t5 eo 9808904354 37094689353 cp eb
abbrev O6:=k6 cp eb 0x8e18649658a4965965 10 [] eo Pd
set_option maxHeartbeats 0 in
lemma Nu:(O6.take 4).all (N6 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nv:(O6.drop 4).all (N6 10)=true:=by decide +kernel
lemma Ss:O6.all (N6 10)=true:=m4 Nu Nv
lemma H5:N eo bf 10:=d7 (F (F n4)) (G aD (G aE (G aG (G aH (G aI (G aJ (G (i0 4087 aK) (G (i0 4087 aL) (G (i0 4087 aM) (G aP (G aT (G (i0 4087 aZ) a7)))))))))))) Ss
lemma bA:X a1 bf 13 bf:=e2 e1 e3 (F (I (J d5))) H5
lemma H6:N du be 8:=V (H (I (J d5))) H2
lemma bB:X du bs 8 []:=Ct [] (a5 (I (J (J d5))) H6)
lemma bC:N jc bq 7:=V (J (J (J d5))) y3
lemma Su:b3 du jr jd db 32 32 8 [ck] Ca bq=true:=by decide +kernel
lemma bD:X du bq 8 [ck]:=d8 (H (F n4)) (G bC a7) Su
lemma bE:N jc bu 7:=V (F (J (J d5))) y3
lemma Sv:b3 du jr jd db 32 32 8 [ck,cg] Cb bu=true:=by decide +kernel
lemma bF:X du bu 8 [ck,cg]:=d8 (I (H n4)) (G bE a7) Sv
lemma bG:N 60144225792 bc 6:=V (H (J (J d5))) l6
lemma Sw:b3 du jr jd db 2080 2145 8 [cr,ck,cg] Cc bc=true:=by decide +kernel
lemma bH:X du bc 8 [cr,ck,cg]:=d8 (J (H n4)) (G Cv (G bG a7)) Sw
lemma bI:X du bc 8 [ck,cg]:=e6 cr (F (I (J b5))) bF (e5 (I (F (J d5))) bH)
lemma bJ:X du bc 8 [ck]:=e6 cg (J (I (I d0))) bD (e5 (J (F (J d5))) bI)
lemma bK:X du bc 8 []:=e6 ck (F (J (J b5))) bB (e5 (H (J (J b5))) bJ)
lemma bM:N du bc 8:=t1 bK
lemma C9:N gy br 8:=V (F (F (J d5))) bM
lemma Sx:b3 kF lg 838863384 cl 32 32 9 [] Cd br=true:=by decide +kernel
lemma bN:N kF br 9:=d7 (F (H n4)) (G C9 a7) Sx
lemma bO:X a1 br 13 br:=e2 e1 e3 (H (F (J d5))) bN
lemma bP:X a1 bk 13 bk:=e2 e1 e3 (I (H (J d5))) P6
lemma bQ:X a1 bl 13 bl:=e2 e1 e3 (J (H (J d5))) H4
lemma bS:X a1 aF 13 aF:=e2 e1 e3 (F (H (J d5))) Gn
lemma bT:X a1 bn 13 bn:=e2 e1 e3 (H (H (J d5))) D2
lemma bU:X a1 bp 13 bp:=e2 e1 e3 (I (I (F d5))) H3
lemma bV:X a1 be 13 be:=e2 e1 e3 (J (I (F d5))) H6
lemma bW:X a1 bt 13 bt:=e2 e1 e3 (F (I (F d5))) En
lemma bX:X a1 bL 13 bL:=e2 e1 e3 (H (I (F d5))) (a5 (J (F (F b4))) H4)
lemma bY:X a1 bu 13 bu:=e2 e1 e3 (I (J (F d5))) Dr
lemma bZ:X a1 (B 4027) 13 (B 4027):=e2 e1 e3 (J (J (F d5))) (a5 (F (J (F d5))) H1)
lemma cA:X a1 (B 4023) 13 (B 4023):=e2 e1 e3 (H (J (F d5))) (a5 (I (F (F d5))) H5)
lemma P9:N jP br 6:=V (J (F (F d5))) l6
lemma cB:d4 cw 5:=g0 (V (F (F (F d5))) (d9 q2))
lemma cC:d4 ji 5:=g0 (V (H (F (F d5))) (d9 q2))
lemma cD:d4 27262977600 5:=g0 (V (I (H (F d5))) (d9 q2))
set_option maxHeartbeats 0 in
lemma Sy:b3 iR 9797895298 19646120537 dl dz 0x238e38a2 9 [] Ce cd=true:=by decide +kernel
lemma cE:N iR cd 9:=d7 (H (H n4)) (G (a5 (J (H (F d5))) Gs) (G (a5 (F (H (F d5))) P9) (G (i0 4015 cB) (G (i0 4015 cC) (G (i0 4015 cD) a7))))) Sy
lemma cF:X a1 cd 13 cd:=e2 e1 e3 (H (H (F d5))) cE
lemma cG:X a1 (B 3999) 13 (B 3999):=e2 e1 e3 (I (I (H d5))) (a5 (J (I (H d5))) H4)
lemma cH:X a1 bd 13 bd:=e2 e1 e3 (F (I (H d5))) A8
lemma cI:X a1 bg 13 bg:=e2 e1 e3 (H (I (H d5))) y2
lemma cJ:X a1 bj 13 bj:=e2 e1 e3 (I (J (H d5))) P3
lemma cK:X a1 bi 13 bi:=e2 e1 e3 (J (J (H d5))) Dc
lemma cL:X a1 bh 13 bh:=e2 e1 e3 (F (J (H d5))) De
lemma cM:X a1 bo 13 bo:=e2 e1 e3 (H (J (H d5))) D4
lemma cN:X a1 (B 3838) 13 (B 3838):=e2 e1 e3 (I (F (H d5))) (a5 (J (F (H d5))) Q7)
lemma cO:X a1 (B 3837) 13 (B 3837):=e2 e1 e3 (F (F (H d5))) (a5 (H (F (H d5))) D2)
lemma cP:N 14176800781 (B 3835) 8:=V (I (H (H d5))) y2
lemma cQ:X a1 (B 3835) 13 (B 3835):=e2 e1 e3 (J (H (H d5))) cP
lemma cR:X a1 (B 3831) 13 (B 3831):=e2 e1 e3 (F (H (H d5))) (a5 (H (H (H d5))) D2)
lemma cS:X a1 bz 13 bz:=e2 e1 e3 (I (I (I d6))) (a5 (J (I (I d6))) Q7)
lemma cT:X a1 (B 3807) 13 (B 3807):=e2 e1 e3 (F (I (I d6))) (a5 (H (I (I d6))) D2)
lemma cU:X a1 bR 13 bR:=e2 e1 e3 (I (J (I d6))) (a5 (F (J (F b4))) H3)
lemma cV:X a1 bv 13 bv:=e2 e1 e3 (J (J (I d6))) Gt
lemma cW:X a1 ca 13 ca:=e2 e1 e3 (F (J (I d6))) Ej
lemma cX:X a1 (B 3575) 13 (B 3575):=e2 e1 e3 (H (J (I d6))) (a5 (I (F (I d6))) H5)
lemma cY:X a1 (B 3567) 13 (B 3567):=e2 e1 e3 (J (F (I d6))) (a5 (F (F (I d6))) C9)
lemma cZ:X a1 (B 3551) 13 (B 3551):=e2 e1 e3 (H (F (I d6))) (a5 (I (H (I d6))) H3)
lemma dA:X a1 cb 13 cb:=e2 e1 e3 (J (H (I d6))) El
lemma dB:X a1 bs 13 bs:=e2 e1 e3 (F (H (I d6))) Gq
lemma dC:X a1 bw 13 bw:=e2 e1 e3 (H (H (I d6))) Ei
lemma dD:X a1 (B 3063) 13 (B 3063):=e2 e1 e3 (I (I (J d6))) (a5 (J (I (J d6))) H6)
lemma dE:X a1 (B 3055) 13 (B 3055):=e2 e1 e3 (F (I (J d6))) (a5 (H (I (J d6))) C9)
lemma dF:X a1 (B 3039) 13 (B 3039):=e2 e1 e3 (I (J (J d6))) (a5 (J (J (J d6))) H6)
lemma dG:X a1 cc 13 cc:=e2 e1 e3 (F (J (J d6))) Go
lemma dH:X a1 bq 13 bq:=e2 e1 e3 (H (J (J d6))) y3
lemma dI:X a1 bx 13 bx:=e2 e1 e3 (I (F (J d6))) H0
lemma dJ:X a1 (B 2039) 13 (B 2039):=e2 e1 e3 (J (F (J d6))) (a5 (F (F (J d6))) H5)
lemma dK:X a1 (B 2031) 13 (B 2031):=e2 e1 e3 (H (F (J d6))) (a5 (I (H (J d6))) C9)
lemma dL:X a1 (B 2015) 13 (B 2015):=e2 e1 e3 (J (H (J d6))) (a5 (F (H (J d6))) Dp)
lemma dM:d4 jg 5:=g0 (V (H (H (J d6))) (d9 q2))
def W5:List E:=[⟨3776,0xffff8000000000003ff800,0x183030180700603800000181c40821040e3900,0xffff80000000000031c000,0x1830301807006038ffff8181c408210431c100,0x183030180700603800000181c4082104000100,lj,0,lj,0x1001041001000000000040⟩,⟨0x3b000,0x3ffffffffff0000000000000fffc00000,0x20004000000000000404020200100228400000,0x3ffffffffff0000000000000dd7800000,0x200043ffffffffff0404020200100dd7800000,0x20004000000000000404020200100000000000,kC,0,kC,0x40000041001000001001⟩,⟨0x3b000000,0x3fc0000000000000000000003f000000000,0x3c1c000e0380781c038381c1c0023c440904208,0x3fc00000000000000000000003000000000,0x3c1c3fce0380781c038381c1c00203440904208,0x3c1c000e0380781c038381c1c00200440904208,kA,0,kA,0x1040040041000⟩,⟨kq,0x3fffc000000000000000000003ffc0000000000,0x38300c0380600c0c0606039c00881208410,0x3fffc00000000000000000000063c0000000000,0x3ffff8300c0380600c0c06060063c0881208410,0x38300c0380600c0c0606000000881208410,lk,0,lk,0x1001041040041041040001⟩,⟨0x41001041,0x1fc0000000000000000000001fc0000000000,0x6a0054290940a8490d0c8686403c4228420821,0x1fc0000000000000000000001c00000000000,0x6bfc54290940a8490d0c868641c04228420821,0x6a0054290940a8490d0c868640004228420821,0x1000000001041041,0,0x1000000001041041,0x1041040041041040000000⟩,⟨0x208008208,0x3fe03fc00003ff800000000003e03f00e000000,0x140012028000120201010086003006041042,0x3fe03fc00003ff800000000003803c008000000,0x3fe17fc1202bff81202010100b803c008041042,0x140012028000120201010080000000041042,kD,0,kD,0x40001041041001041001⟩,⟨0x410010410,0xffc00000ff000000000000f03f0000,0x104890a840012128400525028108100d0310084,0xffc00000ff000000000000200e0000,0x104890a84ffd21284ff525028108100200e0084,0x104890a84001212840052502810810000000084,kB,0,kB,0x41001001001000040⟩,⟨0x820020820,0x3ff0000000000007f8000000f000007e0,0x211222000a4244520a0a0005121020d00082700,0x3ff0000000000007f80000002000000e0,0x2112223ffa4244520a0a07fd1210202000820e0,0x211222000a4244520a0a0005121020000082000,li,0,li,0x1000041001000000000040⟩]
set_option maxHeartbeats 0 in
lemma Op:W5=i9 gm jI Cf bd:=by rfl
noncomputable abbrev Pi:=t5 gm jI jU dm ej
abbrev O7:=k6 dm ej kz 12 [] gm W5
abbrev G5:=O7.flatMap (fun s=>j9 gm dm ej 11 (true,s))
noncomputable abbrev G3:=u8 gm jI jU dm ej 11
set_option maxHeartbeats 0 in
lemma Nw:(G5.take 2).all (G3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nx:((G5.drop 2).take 10).all (G3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ny:(G5.drop 12).all (G3)=true:=by decide +kernel
lemma Oz:G5.all (G3)=true:=m4 Nw (i1 Nx Ny)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sz:O7.all (Pi 12)=true:=v4 gm jI jU dm ej 9 O7 (by decide +kernel) Oz
lemma dN:N gm bd 12:=B1 Op (n5 (I t0)) (G (a5 (F (I (J b4))) Ge) (G (a5 (F (I (J b4))) k0) (G (a5 (H (I (J b4))) C7) (G (a5 (F (I (J b4))) v2) (G (a5 (H (I (J b4))) Gf) (G (a5 (F (I (J b4))) Q6) (G D1 (G A8 (G Dl (G (a5 (H (I (J b4))) Q8) (G (a5 (H (I (J b4))) Eo) (G (a5 (H (I (J b4))) Ep) (G (i0 3966 Ds) (G Di (G (i0 3966 dM) a7))))))))))))))) Sz
lemma dO:X a1 (B 3710) 13 (B 3710):=e2 e1 e3 (I (I (F d6))) (a5 (J (I (F d6))) dN)
lemma dP:N 62292233856 bg 8:=V (F (I (F d6))) y2
lemma dQ:d4 3222012096 3:=g0 (V (H (I (F d6))) (d9 t4))
lemma dR:d4 jh 5:=g0 (V (I (J (F d6))) (d9 q2))
def W6:List E:=[⟨0xec0000,0x1fff80007fe00,0xc8000130136680,0x1fff800049800,0xc9fff930149880,0xc8000130100080,0x41040000,0,0x41040000,0x41041041000001041⟩,⟨kq,0xfe00000ff80000,0x19cc6cee40908,0xfe000001180000,0xff9cc6c11c0908,0x19cc6c0040908,4160,0,4160,0x41041041041040001⟩,⟨0x40040040,0xe000000f80000,0x50210910192211,0xe000000e00000,0x5e210910e12211,0x50210910012211,0x40001001001040,0,0x40001001001040,0x41001040040040001⟩,⟨0x200200200,0xf01f000f007000,0x2401001001022,0xf01f000e006000,0xf25f100e006022,0x2401000000022,0x41001000000041000,0,0x41001000000041000,0x40041041000041⟩,⟨0x400400400,0x7000001f0,0x89084064424580,0x700000070,0x89084764424470,0x89084064424400,0x1000040041040001,0,0x1000040041040001,0x40041001000001040⟩,⟨0x800800800,0x1e00000078000,0x2412a488848044,0x1e00000030000,0x25f2a488830044,0x2412a488800044,0x41000041040000040,0,0x41000041040000040,0x41000001041001⟩]
set_option maxHeartbeats 0 in
lemma Oq:W6=i9 dk fy Cg bg:=by rfl
noncomputable abbrev Pj:=t5 dk fy fr dq eb
abbrev O8:=k6 dq eb 0x9268628e3965965961 10 [] dk W6
abbrev N8:=O8.flatMap (fun s=>j9 dk dq eb 9 (true,s))
noncomputable abbrev N3:=u8 dk fy fr dq eb 9
set_option maxHeartbeats 0 in
lemma Nz:(N8.take 19).all (N3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oa:(N8.drop 19).all (N3)=true:=by decide +kernel
lemma Pa:N8.all (N3)=true:=m4 Nz Oa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ta:O8.all (Pj 10)=true:=v4 dk fy fr dq eb 7 O8 (by decide +kernel) Pa
lemma dS:N dk bg 10:=B1 Oq (n6 (I t0)) (G Gh (G (a5 (I (J (I b5))) I4) (G (a5 (I (J (I b5))) Db) (G (a5 (H (I (I b5))) Gi) (G (a5 (H (I (I b5))) Gj) (G (a5 (H (I (I b5))) Q5) (G (a5 (I (J (I b5))) R0) (G (a5 (H (I (I b5))) H9) (G (a5 (H (I (I b5))) Q3) (G dP (G (i0 3965 dQ) (G (i0 3965 dR) a7)))))))))))) Ta
lemma Tb:b3 jS 9808905344 54547188288 di 32 32 11 [] Ch bg=true:=by decide +kernel
lemma dT:N jS bg 11:=d7 (n5 (J t0)) (G dS a7) Tb
lemma dU:X a1 (B 3709) 13 (B 3709):=e2 e1 e3 (J (J (F d6))) (a5 (F (J (F d6))) dT)
lemma dV:N 11995755200 bj 8:=V (H (J (F d6))) y2
lemma dW:N 10737459840 aF 4:=V (I (F (F d6))) k0
lemma dX:N 3271569408 aN 4:=V (J (F (F d6))) i5
def W7:List E:=[⟨27,0x1f800000001f,0x31860c0c1c30e00821120207,0x1f8000000018,0x31860c0c1c30ff8821120218,0x31860c0c1c30e00821120200,lu,0,lu,0x40041041041041⟩,⟨1728,0x3ffe00000003fe0,0x420830106000019042040c60,0x3ffe00000003380,0x4208301063ffe19042043380,0x420830106000019042040000,ly,0,ly,0x41001041040040000⟩,⟨0x1b000000,0x7e0000000000001f000000,0x70c00c0e181860c011c409088,0x7e00000000000003000000,0x70c7ec0e181860c0103409088,0x70c00c0e181860c0100409088,0x40000041001040001,0,0x40000041001040001,0x1001041000040001040⟩,⟨0x6c0000000,0x7ff8000000000007fe0000000,0x6103020208106600812110,0x7ff80000000000019e0000000,0x7ffe1030202081019e0812110,0x6103020208100000812110,0x1000040041040,0,0x1000040041040,0x1041040041001000001⟩,⟨0x41001041,0xf80000000000007e0000000,0x1d01a5434a4d32681e4284421,0xf8000000000000600000000,0x1df9a5434a4d3268604284421,0x1d01a5434a4d3268004284421,0x40001001041040040,0,0x40001001041040040,0x1001040040000001001⟩,⟨0x208008208,0x7f07e03fc000000781f0e0000,0x28028004820411803060842,0x7f07e03fc000000601c080000,0x7f2fe2bfc482041601c080842,0x28028004820410000000842,lF,0,lF,0x41041041041041040⟩,⟨0x410010410,0x1fc0003f0000000f03e00,0x42944028b100c984410d03204,0x1fc0003f0000000200c00,0x42945fe8b13fc984410200c04,0x42944028b100c984410000004,lr,0,lr,0x41040040041⟩]
set_option maxHeartbeats 0 in
lemma Os:W7=i9 ft jJ Ci bj:=by rfl
noncomputable abbrev Pk:=t5 ft jJ kn cp cj
abbrev O9:=k6 cp cj ll 11 [] ft W7
abbrev A5:=O9.flatMap (fun s=>j9 ft cp cj 10 (true,s))
noncomputable abbrev A3:=u8 ft jJ kn cp cj 10
set_option maxHeartbeats 0 in
lemma Ob:(A5.take 6).all (A3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oc:((A5.drop 6).take 2).all (A3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Od:((A5.drop 8).take 5).all (A3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oe:((A5.drop 13).take 3).all (A3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Of:(A5.drop 16).all (A3)=true:=by decide +kernel
lemma Pb:A5.all (A3)=true:=m4 Ob (i1 Oc (i1 Od (i1 Oe Of)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tc:O9.all (Pk 11)=true:=v4 ft jJ kn cp cj 8 O9 (by decide +kernel) Pb
lemma Eq:N ft bj 11:=B1 Os (n5 (n6 (J t0))) (G (i0 3963 C8) (G (a5 (F (H (H b4))) P2) (G (a5 (F (H (H b4))) G7) (G P5 (G (a5 (F (H (H b4))) I2) (G (a5 (H (H (H b4))) Dg) (G (a5 (H (H (H b4))) Q9) (G Gp (G (a5 (F (H (H b4))) G9) (G P3 (G dV (G (a5 (F (H (H b4))) dW) (G (a5 (H (H (H b4))) dX) a7))))))))))))) Tc
lemma Td:b3 kd 9800623234 19650581081 jC 32 32 12 [] Cj bj=true:=by decide +kernel
lemma dY:N kd bj 12:=d7 (n6 (n6 (J t0))) (G Eq a7) Td
lemma dZ:X a1 (B 3707) 13 (B 3707):=e2 e1 e3 (F (F (F d6))) (a5 (H (F (F d6))) dY)
lemma eA:N eo bi 11:=V (I (H (F d6))) Eq
lemma eB:X a1 (B 3703) 13 (B 3703):=e2 e1 e3 (J (H (F d6))) (a5 (F (H (F d6))) eA)
lemma eC:N 184550080 aF 4:=V (H (H (F d6))) i5
lemma Te:b3 ir 1186 kK eh 32 33 5 [] Ck bh=true:=by decide +kernel
lemma eD:N ir bh 5:=d7 (n5 (F t0)) (G (i0 3951 Gl) a7) Te
lemma eE:N cw aF 6:=V (I (I (H d6))) l6
lemma eF:N ji aF 6:=V (J (I (H d6))) l6
lemma eG:N ia bf 7:=V (F (I (H d6))) t8
lemma eH:N 971247168 bf 6:=V (H (I (H d6))) A9
lemma eI:N 14945913 bf 6:=V (I (J (H d6))) A9
lemma eJ:d4 698613801 4:=g0 (V (J (J (H d6))) (d9 v3))
lemma Tf:b3 kG lc 826542681 0x7fffffffffffff fb 0x8e1860 8 [] Cl bf=true:=by decide +kernel
lemma eK:N kG bf 8:=d7 (n5 (n6 (F t0))) (G eG (G eH (G eI (G (i0 4087 eJ) a7)))) Tf
lemma eL:N 55616474355 aF 8:=V (F (J (H d6))) eK
lemma eM:N iR aF 9:=V (H (J (H d6))) D3
lemma eN:N da aF 9:=V (I (F (H d6))) D3
lemma eO:N 20719862995 aF 6:=V (J (F (H d6))) A9
lemma Tg:b3 kP 134218882 318767705 ix 32 32 7 [] Cm bh=true:=by decide +kernel
lemma eP:N kP bh 7:=d7 (n6 (n6 (F t0))) (G (a5 (J (F (F b5))) P9) a7) Tg
lemma eQ:N gb bh 7:=V (F (F (H d6))) eP
lemma eR:N 38168168675 aF 6:=V (H (F (H d6))) A9
def W8:List E:=[⟨59,0x3fff80000007ff,0x183060c1c00004104100e7,0x3fff8000000718,0x183060c1ffff8410410718,0x183060c1c0000410410000,iZ,0,iZ,0x1041041040041001041⟩,⟨3776,0x1fffc00000003ff800,0x60c18000018388208e3900,0x1fffc000000031c000,0x60c19fffc1838820b1c100,0x60c1800001838820800100,0x40001000,0,0x40001000,0x1041041041001040041⟩,⟨kq,0x7fff0000000007ff0000000,0xe183030607380208410,0x7fff0000000000c70000000,0x7fffe183030600c70208410,0xe183030600000208410,0x40000000001041041,0,0x40000000001041041,0x1001041041040000000⟩,⟨0x41000041,0x7f00000000003f0000000,0xa800a14242848071020821,0x7f0000000000380000000,0xaff0a14242848381020821,0xa800a14242848001020821,0x1000041,0,0x1000041,0x1041041041040041000⟩,⟨0x208000208,0x7f80fe00000007c0fc00000,0x50008081010c00c41042,0x7f80fe0000000700f000000,0x7f85fe0808101700f041042,0x50008081010000041042,lw,0,lw,0x40041001040041041⟩,⟨0x410000410,0x1fc0000000003f0000,0x21224401528282104310084,0x1fc0000000000e0000,0x212245fd5282821040e0084,0x21224401528282104000084,lv,0,lv,0x1001040001000041⟩,⟨0x820000820,0x3f8000000007e0,0x44489142800524208082700,0x3f8000000000e0,0x4448914283fd242080820e0,0x44489142800524208082000,0x1001001040041040,0,0x1001001040041040,0x1040040040001000001⟩]
set_option maxHeartbeats 0 in
lemma Ot:W8=i9 gn jK Cn bh:=by rfl
noncomputable abbrev Pl:=t5 gn jK jV ei cj
abbrev P0:=k6 ei cj lp 11 [] gn W8
abbrev N9:=P0.flatMap (fun s=>j9 gn ei cj 10 (true,s))
noncomputable abbrev N4:=u8 gn jK jV ei cj 10
set_option maxHeartbeats 0 in
lemma Og:(N9.take 7).all (N4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oh:(N9.drop 7).all (N4)=true:=by decide +kernel
lemma Pc:N9.all (N4)=true:=m4 Og Oh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Th:P0.all (Pl 11)=true:=v4 gn jK jV ei cj 8 P0 (by decide +kernel) Pc
lemma eS:N gn bh 11:=B1 Ot (n5 (H t0)) (G (a5 (J (F (F b5))) C9) (G (a5 (J (F (F b5))) P9) (G (a5 (F (F (F b5))) Dk) (G (a5 (F (F (F b5))) eC) (G eD (G (a5 (F (F (F b5))) eE) (G (a5 (F (F (F b5))) eF) (G (a5 (F (F (F b5))) eL) (G (a5 (F (F (F b5))) eM) (G (a5 (F (F (F b5))) eN) (G (a5 (F (F (F b5))) eO) (G eQ (G (a5 (F (F (F b5))) eR) a7))))))))))))) Th
lemma eT:N 66521665405 bz 11:=V (I (H (H d6))) eS
lemma Ti:b3 jR 9809429796 56728226393 jt 32 32 12 [] Co bz=true:=by decide +kernel
lemma eU:N jR bz 12:=d7 (n5 (n6 (H t0))) (G eT a7) Ti
lemma eV:X a1 (B 3695) 13 (B 3695):=e2 e1 e3 (J (H (H d6))) (a5 (F (H (H d6))) eU)
lemma eW:N ee bo 7:=V (H (H (H d6))) D4
lemma Tj:b3 dt iq ii ea gv 0x8a38e5962 10 [] Cp bo=true:=by decide +kernel
lemma eX:N dt bo 10:=d7 (n6 (n6 (H t0))) (G D4 (G (a5 (J (F (H b4))) I2) (G (a5 (J (F (H b4))) D0) (G (a5 (n5 H7) Dn) (G (a5 (n5 H7) Do) (G eW a7)))))) Tj
lemma eY:X a1 (B 3679) 13 (B 3679):=e2 e1 e3 (n5 (n6 H7)) (a5 (n6 (n6 H7)) eX)
abbrev Lv:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3679,3695,3703,3707,3709,3710,3711,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:a3 a1 f6 ef cf 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jp:(k6 cf 0 0 13 [] a1 (i9 a1 f6 [] a6)).all (fun s=>Lv.any (fun m=>s.ws.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ka:d4 a1 13:=Jr Lz e1 Jp (G dL (G dK (G dJ (G dI (G dH (G dG (G bW (G dF (G dE (G dD (G dC (G dB (G dA (G bV (G cZ (G cY (G cX (G cW (G cV (G cU (G bU (G eY (G eV (G eB (G dZ (G dU (G dO (G Vx (G cT (G cS (G cR (G cQ (G cO (G cN (G bT (G cM (G cL (G cK (G cJ (G cI (G cH (G bS (G cG (G cF (G cA (G bZ (G bY (G bX (G bQ (G bP (G bO (G bA (G aC (G aB (G aA (G Zz a7))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,N0 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(9810208166:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i6 a1 (Q0 a1) (f2 v0 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Mb i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f2 v0 i=0
      . exact Or.inl hx0
      . by_cases hx1:f2 v0 i=a1
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Ke V9 (Nat.le_of_not_lt h))
 have hfin:f2 (C2 C.gates v0) C.output=f6:=by
  rw [← Ma,f2,Le,List.map_map]
  congr 1;unfold v0;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=E8 (nu2:=1) (Lf C.gates hF B2.1 B2.2.1 12 v0 (Q0 a1) V9 My hinv C.output hfin) hs (by rw [He];exact hN)
 rw [← B2.2.2] at hb
 exact Ka hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Ou (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (9810208166:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124981__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def N1:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.and,[0,9]⟩,⟨.or,[1,2]⟩,⟨.or,[3,9]⟩,⟨.or,[0,14]⟩,⟨.or,[6,15]⟩,⟨.or,[1,12]⟩,⟨.or,[10,17]⟩,⟨.or,[11,16]⟩,⟨.or,[6,18]⟩,⟨.or,[13,16]⟩,⟨.and,[19,20]⟩,⟨.not,[22]⟩,⟨.or,[5,23]⟩,⟨.and,[21,24]⟩],25⟩
theorem Ok:PEqualNP.MetaComplexity.FanInTwo N1:=by
 intro g hg
 simp only [N1,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124981__k14_aux
open PEqualNP.Outside.V_meta_124981__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124981__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9810208166 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9810208166 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨N1, Ok, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Ou C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
