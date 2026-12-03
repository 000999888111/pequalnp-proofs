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
namespace PEqualNP.Outside.V_meta_125022__k15_aux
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
def j3:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j3 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j3 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j3 k (nu - 1) (insert z av))
def k8:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>k8 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,k8 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,k8 u (un - 1) (insert z av0) av)
def Cj (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def p9 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A e:Finset α,Cj bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def i1:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (p9 bop uop false s z s'/\i1 nu zs s') \/
   (0 < nu/\p9 bop uop true s z s'/\i1 (nu - 1) zs s')
variable {bop uop goal}
theorem A0 {k nu1 nu2:ℕ} {av:Finset α} (h:j3 bop uop goal k nu1 av) (e:nu1 <= nu2) :
  j3 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem J3 {k n nu1 nu2:ℕ} {av:Finset α} (h:j3 bop uop goal k nu1 av)
  (f:k <= n) (e:nu1 <= nu2):j3 bop uop goal n nu2 av:=by
 have h1:j3 bop uop goal k nu2 av:=A0 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem B6 {k nu:ℕ} {av1 av2:Finset α} (h:j3 bop uop goal k nu av1) (e:av1 ⊆ av2) :
  j3 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,i,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨f,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem P3 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:k8 bop uop u un av0 av1) (e:av2 ⊆ av1):k8 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,a,ha,z,hz,ih tail⟩)
theorem Bh {u un m mn:ℕ} {av0 av:Finset α}
  (hr:k8 bop uop u un av0 av) (hb:j3 bop uop goal m mn av) :
  j3 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using A0 (B6 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem At {u un:ℕ} {av0 av:Finset α} (h:k8 bop uop u un av0 av) :
 k8 bop uop (u+1) un av0 av:=Or.inl h
theorem Av {u un:ℕ} {av0 av:Finset α} (h:k8 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  k8 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,i,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨e,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨e,x,hx,w,hw,ih tail⟩)
theorem Aw {u un:ℕ} {av0 av:Finset α} (h:k8 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  k8 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,e,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,e,w,hw,ih tail⟩)
  . have f:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [f] using ih tail⟩)
theorem Ar {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:k8 bop uop u un av0 s) (hs:p9 bop uop isU s z s') :
  k8 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp);have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp);simpa using P3 (Av hr ha hb j hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp);simpa using P3 (Aw hr ha hz) (Finset.insert_subset_insert z f)
theorem As {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i1 bop uop goal nu1 zs s) (i:nu1 <= nu2) :
  i1 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',Or.inl ⟨f,ih e i⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,f,ih e (by omega)⟩⟩
theorem Be {k nu:ℕ} {av:Finset α} (h:j3 bop uop goal k nu av) :
  ∃ zs:List α,zs.length <= k/\∃ s ⊆ av,i1 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,As l (by omega)⟩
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
theorem Am {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  j3 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,b,m,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),m,z,hz,B6 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,rfl,hz⟩;exact Or.inr (Or.inr ⟨l,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,B6 hb i⟩)
theorem m8 {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=ih j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [List.length_cons];omega
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=ih j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem Qs (D:α->Prop) (hd:D goal)
  (j:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (i:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem Qt (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i1 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem P8 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=m8 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard';rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=m8 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def E8 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A e:Finset ℕ,Cj bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ e/\s'=insert z e
def l8:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (E8 bop uop false ls s z s'/\l8 nu z zs s') \/
   (0 < nu/\E8 bop uop true ls s z s'/\l8 (nu - 1) z zs s')
variable {bop uop goal}
theorem m7 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l8 bop uop goal nu ls zs s) :
  i1 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',Or.inr ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
theorem Qy {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l8 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l8 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,k,l,f,hs,rfl⟩,j⟩ | ⟨_,⟨A,e,k,_,f,hs,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ Finset.mem_union_right _ hm);have ht:=m8 (m7 j);rw [Finset.card_insert_of_notMem i] at ht;rcases k with ⟨a,b,m,rfl,hz⟩;have hu:=Finset.card_union_le ({a,b}:Finset ℕ) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z e,Or.inl ⟨⟨{a,b},e,⟨a,b,m,rfl,hz⟩,l,f,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ Finset.mem_union_right _ hm);have ht:=m8 (m7 j);rw [Finset.card_insert_of_notMem i] at ht;rcases k with ⟨a,rfl,_⟩;have hu:=Finset.card_union_le ({a}:Finset ℕ) e;rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Rw {isU1 isU2:Bool} {s0 s1 g8:Finset ℕ} {z1 z2:ℕ}
  (h1:p9 bop uop isU1 s0 z1 s1) (h2:p9 bop uop isU2 s1 z2 g8)
  (v:¬ E8 bop uop isU2 z1 s1 z2 g8) :
  (∃ s' ⊆ s0,p9 bop uop isU1 s' z1 g8) \/
  (z2 < z1/\∃ sm,p9 bop uop isU2 s0 z2 sm/\p9 bop uop isU1 sm z1 g8):=by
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
def C2:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\C2 xs ys)
 | _,_=>False
lemma Qx (pfx:List ℕ) {xs ys:List ℕ} (h:C2 xs ys) :
  C2 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Si:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ C2 ys xs:=by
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
def q7 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (p9 bop uop false s0 z sm/\q7 bop uop un zs sm s) \/
   (0 < un/\p9 bop uop true s0 z sm/\q7 bop uop (un - 1) zs sm s)
lemma Ri {u1 u2:ℕ} {p q:List ℕ} {s0 s1 g8:Finset ℕ}
  (h1:q7 bop uop u1 p s0 s1) (h2:q7 bop uop u2 q s1 g8) :
  q7 bop uop (u1+u2) (p++q) s0 g8:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Rx {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 g8:Finset ℕ} {z:ℕ}
  (h1:q7 bop uop un p s0 s1) (h2:p9 bop uop isU s1 z g8) :
  q7 bop uop (un+isU.toNat) (p++[z]) s0 g8:=by
 apply Ri h1
 cases isU with
 | false=>exact ⟨g8,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g8,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Qm {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:q7 bop uop u1 p s0 s1) (h2:i1 bop uop goal u2 q s1) :
  i1 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Qu {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (j:s0 ⊆ av0) (h:q7 bop uop un p s0 s) :
  k8 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 g8:Finset ℕ),
   k8 bop uop u un0 av0 s1->q7 bop uop un1 p s1 g8 ->
   k8 bop uop (u+p.length) (un0+un1) av0 g8:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g8 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g8 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=Ar hr i;have res:=ih (u+1) un0 un1 sm g8 (by simpa using hr') f;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Ar hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm g8 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma Qo:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  q7 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\q7 bop uop u_prev L s_cur s_prev/\p9 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr;simp only [List.nil_append] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨k,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr;rcases hr with ⟨sm,⟨j,e⟩ | ⟨k,j,e⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp un z1 sm s e;exact ⟨isU1,u_prev,s_prev,h,⟨sm,Or.inl ⟨j,f⟩⟩,i⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp (un - 1) z1 sm s e;exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,Or.inr ⟨Nat.zero_lt_succ _,j,by simpa using f⟩⟩,i⟩
lemma Rg {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (q:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu_tot zs s)
  (p:∀ ys,ys.length=t->(∃ s' ⊆ av0,i1 bop uop goal nu_tot ys s')->¬ C2 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx <= nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   q7 bop uop un_pfx pfx s0 s ->
   i1 bop uop goal nu_sfx sfx s ->
   l8 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ zb;exact zb
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum f l n zb
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl <= nu_sfx ->
    p9 bop uop isU2 s z2 s_next ->
    i1 bop uop goal nu_tl sfx s_next ->
    E8 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    l8 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 i e
   have zd:E8 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Qo prev_rev.reverse un_pfx z1 s0 s (hp ▸ n)
     rcases Rw zj i zm with ⟨s',hs'sub,h⟩ | ⟨zp,sm,v,u⟩
     . have zc:k8 bop uop prev_rev.reverse.length u_prev av0 s' :=
        P3 (Qu hs0 k) hs'sub
       have m:i1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨h,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,h,by simpa using e⟩⟩
       have zh:j3 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Am m
       have z:j3 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        A0 (Bh zc zh) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zk,za⟩:=Be z
       have zf:zs'.length < t:=by
        rw [<- f,hp] at l;simp only [List.length_append,List.length_cons,List.length_nil] at l;omega
       exact q zs' zf s_w zk za
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have o:i1 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:i1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨u,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,u,by simpa using e⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨v,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,v,by simpa using h1⟩⟩
       have y:i1 bop uop goal nu_tot ys s0 :=
        As (Qm k o) (by omega)
       have x:ys.length=t:=by
        rw [<- f,hp] at l;simp only [ys,List.length_append,List.length_cons,List.length_nil] at l ⊢;omega
       have zn:C2 ys full_zs:=by
        have zq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [<- f,hp];simp
        rw [zq];exact Qx prev_rev.reverse (Or.inl zp)
       exact p ys x ⟨s0,hs0,y⟩ zn
   have hreach':q7 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Rx n i;have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using f
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have j:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' l hreach' e;rw [hlast'] at j;exact ⟨zd,j⟩
  rcases zb with ⟨s_next,⟨i,e⟩ | ⟨zl,i,e⟩⟩
  . obtain ⟨ze,r⟩:=mk_step false nu_sfx s_next (by simp) i e;exact ⟨s_next,Or.inl ⟨ze,r⟩⟩
  . obtain ⟨ze,r⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) i e;exact ⟨s_next,Or.inr ⟨zl,ze,r⟩⟩
theorem Sa {k nu:ℕ} {av0:Finset ℕ} (h:j3 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length <= k/\∃ s ⊆ av0,l8 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,q,s0,hs0,m⟩:=Be h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,m⟩
 let t:=Nat.find l;have o:t <= k:=le_trans (Nat.find_min' l ⟨zs0,rfl,s0,hs0,m⟩) q;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min l r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,e,⟨s,hs,n⟩,i⟩ :=
  Si t (fun xs=>∃ s ⊆ av0,i1 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ o,s,hs,?_⟩;have p:=Rg hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
theorem Tv {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Uf {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem x3 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Tv L f c h1 h2
theorem l4 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Uf L f s c h1 h2
theorem a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Tx {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem I4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ce {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) :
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
lemma i2 (a b:ℕ):land a b=a&&&b:=rfl
lemma g9 (a b:ℕ):lor a b=a|||b:=rfl
lemma q8 (a b:ℕ):xor a b=a^^^b:=rfl
theorem d6 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b6 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma J8 (x l:ℕ):b6 x l=(x/64^l) % 64:=by
 unfold b6;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n1 (x:ℕ):b6 x 0=x % 64:=by rw [J8];simp
lemma n0 (x l:ℕ):b6 x (l+1)=b6 (x/64) l:=by
 rw [J8,J8,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma u0 (x y l:ℕ):b6 (x&&&y) l=b6 x l&&&b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma p8 (x y l:ℕ):b6 (x|||y) l=b6 x l|||b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,aq,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma P4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l+b6 y l < 64) ->
  x+y < 64^L/\∀ l < L,b6 (x+y) l=b6 x l+b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64+y % 64 < 64:=by simpa [n1] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,b6 (x/64) l+b6 (y/64) l < 64:=fun l hl=>by
   simpa [n0] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [n1,n1,n1,i]
    | succ l=>rw [n0,n0,n0,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 y l <= b6 x l) ->
  x - y < 64^L/\∀ l < L,b6 (x - y) l=b6 x l - b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:y % 64 <= x % 64:=by simpa [n1] using j 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b6 (y/64) l <= b6 (x/64) l:=fun l hl=>by
   simpa [n0] using j (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e
  have hge_div:y/64 <= x/64:=by
   by_contra p
   have q:x/64 < y/64:=Nat.lt_of_not_le p
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b6 b l <= b6 a l)->b <= a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha);have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb);have hhd:b % 64 <= a % 64:=by simpa [n1] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n0] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have m:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n1,n1,n1,i]
  | succ l=>rw [n0,n0,n0,m];exact f l (Nat.lt_of_succ_lt_succ hl)
def g1:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g1 L
def k3 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k3 K rest
lemma x6:∀ (L x:ℕ),x < 64^L ->
  (x&&&g1 L=g1 L<->∀ l < L,32 <= b6 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [g1]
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
  rw [f];unfold g1;have hm:(32+64*g1 L) % 64=32:=by omega
  have hd:(32+64*g1 L)/64=g1 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n1];exact h0
    | succ l=>rw [n0];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [n1] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [n0] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma I7 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K <= 30) (i:∀ p ∈ lanes,1 <= p.2/\p.2 <= 19+K) :
  k3 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b6 (k3 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [k3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold k3;refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [n1];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [n0];have h:((32+K - p.2)+64*k3 K e)/64=k3 K e:=by omega
     rw [h];simpa [List.getD_cons_succ] using f l (Nat.lt_of_succ_lt_succ hl)
lemma r7 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma S3 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma K0 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Sn {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Rp {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Rz {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma So {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Su {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma r3 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m2:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m2 n
lemma Bg (L:ℕ):m2 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m2;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma I2 (L l:ℕ) (hl:l < L):b6 (m2 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m2
  cases l with
  | zero=>rw [n1];omega
  | succ l =>
   rw [n0];have e:(1+64*m2 L)/64=m2 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Qn (L:ℕ):g1 L=32*m2 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold g1 m2;rw [ih];omega
lemma Rr (L:ℕ):shiftRight (g1 L) 5=m2 L:=by
 change (g1 L)>>>5=m2 L;rw [Nat.shiftRight_eq_div_pow,Qn];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma J5 (x y l:ℕ):b6 (x^^^y) l=b6 x l^^^b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Bp {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Az:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l=b6 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64=y % 64:=by simpa [n1] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n0] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Sv {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Tc {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Q6 (a b:ℕ):a <= a|||b:=by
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
lemma Q3 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply ar;intro r;simp only [aq,ap]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact Q6 (a&&&b) a
lemma Ba (a b:ℕ):a&&&b <= b:=by
 rw [Nat.and_comm];exact Q3 b a
end BitPacked
section MaskOps
def e3 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e9 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def j0 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Cb (M a b:ℕ):e3 M a b=e3 M b a:=by
 simp [e3,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma q6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply ar;intro r;simp only [ap]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma r4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply ar;intro r;simp only [ap,aq]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma E9 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [ap,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma x9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [ap,aq] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Ax {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:j0 M' av (a&&&M')) (hb:j0 M' av (b&&&M'))
  (hz:z ∈ e3 M a b) :
  j0 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e3 M' a' b'):=by
 simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [q6] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,q6];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | e
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [r4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [hb1,x9 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Ay {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:j0 M' av (a&&&M')) (hz:z ∈ e9 M a) :
  j0 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ e9 M' a'):=by
 simp only [e9,Finset.mem_filter,Finset.mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;rw [E9 e];rcases ha with ha0 | ha1 | f
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def e8 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma r8 (M' w:ℕ):e8 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold e8;simp
theorem Ak {M M' target:ℕ} (za:M'&&&M=M')
  (ze:target&&&M'≠0) (zd:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i1 (e3 M) (e9 M) target nu zs s ->
   (∀ w ∈ s,j0 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>e8 M' w=true)).card <= zs.length /\
    j3 (e3 M') (e9 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z1 o;change s={target} at z1;subst z1
  have zg:e8 M' target=false:=by
   cases h:e8 M' target
   . rfl
   . rcases (r8 M' target).mp h with h0 | h1
     . exact absurd h0 ze
     . exact absurd h1 zd
  have zh:({target}:Finset ℕ).filter (fun w=>e8 M' w=true)=∅:=by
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
    have f:∀ w ∈ e,j0 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ Finset.mem_union_right _ hw)
    have r:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have z2:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have l:=o a r;have q:=o b z2
    have i:(s.filter (fun w=>e8 M' w=true)).card <=
      (e.filter (fun w=>e8 M' w=true)).card +
      (if e8 M' a=true then 1 else 0)+(if e8 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>e8 M' w=true))
      (e.filter (fun w=>e8 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>e8 M' w=true)).card <=
       (if e8 M' a=true then 1 else 0)+(if e8 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z e).filter (fun w=>e8 M' w=true)).card =
      (e.filter (fun w=>e8 M' w=true)).card+(if e8 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    have t:e8 M' a=true->e8 M' b=true->e8 M' z=true:=by
     intro k n;rw [r8] at k n ⊢;simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
     . rw [q6];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [r4];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:e8 M' a=true\/e8 M' b=true\/e8 M' z=true
    . have j:j0 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (r8 M' a).mp k with h0 | h1
         . simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h0];left;simp
           . rw [r4,h0,Nat.zero_or];exact q
         . simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact q
           . rw [r4,h1,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r8 M' b).mp n with h0 | h1
         . simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h0];left;simp
           . rw [r4,h0,Nat.or_zero];exact l
         . simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h1,Nat.and_assoc,Nat.and_self];exact l
           . rw [r4,h1,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r8 M' z).mp z0 with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z e) av v hinv';refine ⟨m',?_,hb'⟩;simp only [List.length_cons]
      cases k:e8 M' a <;> cases n:e8 M' b
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . have z0:=t k n;simp only [k,n,z0,↓reduceIte] at i hcard_s';omega
    . push Not at u
      obtain ⟨k,n,z0⟩:=u;have hfa':e8 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':e8 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':e8 M' z=false:=Bool.eq_false_iff.mpr z0;simp only [hfa',hfb',hfz',ac,↓reduceIte,Nat.add_zero] at i hcard_s';rcases Ax av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z e,j0 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have f:∀ w ∈ e,j0 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ Finset.mem_union_right _ hw)
    have r:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have l:=o a r;have zc:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have p:e8 M' z=e8 M' a:=by
     rw [zc,Bool.eq_iff_iff,r8,r8,E9 za];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have i:(s.filter (fun w=>e8 M' w=true)).card <=
      (e.filter (fun w=>e8 M' w=true)).card+(if e8 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if e8 M' a=true then {a} else ∅)
      (e.filter (fun w=>e8 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z e).filter (fun w=>e8 M' w=true)).card =
      (e.filter (fun w=>e8 M' w=true)).card+(if e8 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,p]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:e8 M' a=true
    . have j:j0 M' av (z&&&M'):=by
       rcases (r8 M' z).mp (p ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,A0 hb' (by omega)⟩
    . rcases Ay za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,A0 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z e,j0 M' (insert (z&&&M') av) (w&&&M'):=by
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
def u8:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*u8 l
theorem R7 (l:List Bool) (i:ℕ):(u8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [u8]
 | cons b l ih =>
  cases i with
  | zero=>simp only [u8,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only [u8];cases b
   . simp
   . simp;omega
lemma L1 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ah,beq_iff_eq];apply ar;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ag,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def q5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def q4 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma kC (pairs:List (ℕ×ℕ)) (w:ℕ):q5 pairs w=u8 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (q5 tl w))) (Nat.mul 2 (q5 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [L1,ih,List.map_cons,u8];cases w.testBit pq.1 <;> simp
lemma kB (pairs:List (ℕ×ℕ)) (w:ℕ):q4 pairs w=u8 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (q4 tl w))) (Nat.mul 2 (q4 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [L1,ih,List.map_cons,u8];cases w.testBit pq.2 <;> simp
lemma Bn {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma p7 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [kC,R7,Bn]
lemma p6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q4 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [kB,R7,Bn]
lemma Ut (pairs:List (ℕ×ℕ)) (a b:ℕ):q5 pairs (a&&&b)=q5 pairs a&&&q5 pairs b:=by
 apply ar;intro r;rw [ap,p7,p7,p7]
 split_ifs <;> simp
lemma Vw (pairs:List (ℕ×ℕ)) (a b:ℕ):q5 pairs (a|||b)=q5 pairs a|||q5 pairs b:=by
 apply ar;intro r;rw [aq,p7,p7,p7]
 split_ifs <;> simp
lemma Uk (pairs:List (ℕ×ℕ)) (a b:ℕ):q4 pairs (a&&&b)=q4 pairs a&&&q4 pairs b:=by
 apply ar;intro r;rw [ap,p6,p6,p6]
 split_ifs <;> simp
lemma Uz (pairs:List (ℕ×ℕ)) (a b:ℕ):q4 pairs (a|||b)=q4 pairs a|||q4 pairs b:=by
 apply ar;intro r;rw [aq,p6,p6,p6]
 split_ifs <;> simp
lemma Uu {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  q5 pairs (M^^^a)=(2^pairs.length - 1)^^^q5 pairs a:=by
 apply ar;intro r;rw [Nat.testBit_xor,au,p7,p7]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Ul {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  q4 pairs (M^^^a)=(2^pairs.length - 1)^^^q4 pairs a:=by
 apply ar;intro r;rw [Nat.testBit_xor,au,p6,p6]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def F2 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def R9 (pq:ℕ×ℕ):Bool :=
 beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t0 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>R9 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!R9 (p,q)).map fun q=>(p,q))
lemma Q2 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ t0 M target cells<->pq ∈ F2 M target cells:=by
 simp only [t0,F2,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:R9 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma R2 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ t0 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [Q2] at e;simp only [F2,List.mem_flatMap,List.mem_map,List.mem_filter,af,Bool.not_eq_true'] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
end Encoding
structure J where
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
structure g6 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
inductive m1 where
 | nil:m1
 | cons:J->ℕ->m1->m1
inductive d8 where
 | nil:d8
 | cons:J->ℕ->ℕ->d8->d8
section FastEval
def d9 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def I1 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem a6 (n:ℕ) (f:ℕ->Bool):d9 n f=f n:=rfl
theorem z3 {α:Type} (n:ℕ) (f:ℕ->α):I1 n f=f n:=rfl
def c0 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem d4 (x y:Bool):c0 x y=(x||y):=by cases x <;> rfl
lemma f6 {c t:Bool} (h:Bool.rec (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g7 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def h7 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
    true (beq b ls))
   true (beq a ls))
  true (beq ls 0)
def y9 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
   true (beq a ls))
  true (beq ls 0)
theorem Uv (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h7 ls a b s=true:=by
 unfold h7;simp only [d6];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Ua (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):y9 ls a s=true:=by
 unfold y9;simp only [d6];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m9 (ls a b s:ℕ):h7 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold h7;simp only [d6]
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
def e1 (d:Bool) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b8 (d:Bool) (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e1 d w) ih) ws
theorem y6 (d:Bool):b8 d []=0:=rfl
theorem m3 (d:Bool) (w:J) (ws:List J):b8 d (w::ws)=(e1 d w)|||b8 d ws:=rfl
theorem y0 (d:Bool) (l1 l2:List J):b8 d (l1++l2)=b8 d l1|||b8 d l2:=by
 induction l1 with
 | nil=>simp [y6]
 | cons x xs ih=>simp [m3,ih,Nat.or_assoc]
theorem Q8 (d:Bool) (l:List J):b8 d l.reverse=b8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,y0,ih,m3,m3,y6,Nat.or_zero,Nat.or_comm]
theorem k7 (d:Bool) (ws:List J) (r:ℕ) :
  (b8 d ws).testBit r=ws.any (fun w=>(e1 d w).testBit r):=by
 induction ws with
 | nil=>simp [y6]
 | cons w ws ih=>simp [m3,ih]
def b5 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a7 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def C6 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let e:=C6 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g8::_=>lor (e1 d w2) g8::e
  | _,[]=>[0]
theorem Ti (d:Bool):∀ ws:List J,
  C6 d ws=match ws with | []=>[] | _::tl=>b8 d tl::C6 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold C6
   simp only [ih];rfl
theorem l7 (ws:List J):b5 ws=b8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b5 ws)=lor w.s0 (b8 false ws);rw [ih]
theorem k4 (ws:List J):a7 ws=b8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a7 ws)=lor w.s1 (b8 true ws);rw [ih]
def q3:List J->m1
 | []=>.nil
 | w::tl=>.cons w (b5 tl) (q3 tl)
def e2:List J->d8
 | []=>.nil
 | w::tl=>.cons w (a7 tl) (b5 tl) (e2 tl)
noncomputable def C1 (l:m1):List J :=
 m1.rec (motive:=fun _=>List J) [] (fun w _ _ ih=>w::ih) l
noncomputable def e7 (l:d8):List J :=
 d8.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
theorem Q1 (ws:List J):C1 (q3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::C1 (q3 tl)=w::tl;rw [ih]
theorem i6 (ws:List J):e7 (e2 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::e7 (e2 tl)=w::tl;rw [ih]
def K7 (ws:List J) (k:ℕ->d8->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->ℕ->d8->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=lor w.s0 suf0;
    let nsuf1:=lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem Cd (ws:List J) (k:ℕ->d8->Bool) :
  K7 ws k=k (b5 ws) (e2 ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->d8->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d8->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let nsuf0:=lor w.s0 suf0;
      let nsuf1:=lor w.s1 suf1;
       k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
    l k2=k2 (b5 l) (a7 l) (e2 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [a6];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def K6 (ws:List J) (k:ℕ->m1->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->m1->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem K1 (ws:List J):∀ k,K6 ws k=k (b5 ws) (q3 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change K6 tl _=_;rw [ih];simp only [a6];rfl
def f1:List J->ℕ
 | []=>0
 | w::tl=>w.s1|||f1 tl
def f7:List J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f1 tl)|||f7 tl
lemma J4 (l1 l2:List J):f1 (l1++l2)=f1 l1|||f1 l2:=by
 induction l1 with
 | nil=>simp [f1]
 | cons w tl ih=>simp [f1,ih,Nat.or_assoc]
lemma R6 (l1 l2:List J):f7 (l1++l2)=(f1 l1&&&f1 l2)|||f7 l1|||f7 l2:=by
 induction l1 with
 | nil=>simp [f1,f7]
 | cons w tl ih =>
  simp only [List.cons_append,f7,f1,J4,ih];apply ar;intro r;simp only [aq,ap]
  cases w.s1.testBit r <;> cases (f1 tl).testBit r <;> cases (f1 l2).testBit r <;> cases (f7 tl).testBit r <;> cases (f7 l2).testBit r <;> rfl
lemma R3 (l:List J):f1 l.reverse=f1 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,J4,ih];simp [f1,Nat.or_comm]
lemma Bv (l:List J):f7 l.reverse=f7 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,R6,R3,ih];simp only [f1,f7,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Bw (ws:List J) (r:ℕ) :
  (f1 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f1]
 | cons w tl ih=>simp [f1,ih]
lemma I5 (ws:List J) (r:ℕ) :
  (f7 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f7,aq,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases List.mem_cons.mp f with rfl | hw1' <;> rcases List.mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f1 tl).testBit r=true:=by
     rw [Bw,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f1 tl).testBit r=true:=by
     rw [Bw,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v9 (ws:List J) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma A3 (ws:List J):∀ s d k,
  v9 ws s d k=k (s|||f1 ws) (d|||(s&&&f1 ws)|||f7 ws):=by
 induction ws with
 | nil=>intro s d k;simp [v9,f1,f7]
 | cons w tl ih =>
  intro s d k;change v9 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f1,g9,Nat.or_assoc]
  . simp only [f1,f7,g9,i2];apply ar;intro r;simp only [aq,ap]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f1 tl).testBit r <;> cases (f7 tl).testBit r <;> rfl
noncomputable def R8 (ws:d8) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 d8.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma Bu (ws:d8):∀ s d k,R8 ws s d k=v9 (e7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def C4 (once:ℕ) (w:J):Bool :=
 beq (land once w.s0) 0||beq (land once w.a0) 0
def w4 (once:ℕ) (w:J):ℕ :=
 if beq (land once w.s0) 0 then
  (if beq (land once w.a0) 0 then w.s1 else w.a0)
 else w.s0
def m5 (once:ℕ):List J->ℕ
 | []=>0
 | w::tl=>w4 once w|||m5 once tl
lemma Q4 (once:ℕ) (l1 l2:List J) :
  m5 once (l1++l2)=m5 once l1|||m5 once l2:=by
 induction l1 with
 | nil=>simp [m5]
 | cons w tl ih=>simp [m5,ih,Nat.or_assoc]
lemma Bd (once:ℕ) (l:List J):m5 once l.reverse=m5 once l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,Q4,ih];simp [m5,Nat.or_comm]
lemma Sd (once:ℕ) (ws:List J) (r:ℕ) :
  (m5 once ws).testBit r=ws.any (fun w=>(w4 once w).testBit r):=by
 induction ws with
 | nil=>simp [m5]
 | cons w tl ih=>simp [m5,ih]
def q1 (once:ℕ) (ws:List J) (cov:ℕ) (k:ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma R4 (once:ℕ) (ws:List J):∀ cov k,
  q1 once ws cov k=(ws.all (C4 once)&&k (cov|||m5 once ws)):=by
 induction ws with
 | nil=>intro cov k;simp [q1,m5]
 | cons w tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (q1 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (q1 once tl (lor cov w.a0) k) (q1 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [d6,ih,List.all_cons,C4,w4,m5,g9,Nat.or_assoc]
  cases beq (land once w.s0) 0 <;> cases beq (land once w.a0) 0 <;> simp
noncomputable def y5 (once:ℕ) (ws:d8) (cov:ℕ) (k:ℕ->Bool):Bool :=
 d8.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma Bt (once:ℕ) (ws:d8):∀ cov k,y5 once ws cov k=q1 once (e7 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (y5 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (y5 once tl (lor cov w.a0) k) (y5 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [ih];rfl
def q2 (m60:ℕ) (ws:List J):Bool :=
 v9 ws 0 0 fun _ d =>
  let once:=xor m60 d;
   q1 once ws 0 fun cov=>beq cov m60
lemma R5 (m60:ℕ) (ws:List J) :
  q2 m60 ws=(ws.all (C4 (m60^^^f7 ws))&&beq (m5 (m60^^^f7 ws) ws) m60):=by
 unfold q2;rw [A3,R4];simp [q8]
noncomputable def B5 (m60 zs0 zs1 za0:ℕ) (e:J) (h i:List J) (f:d8):Bool :=
 v9 h (lor zs1 e.s1) (land zs1 e.s1) fun s1 d1 =>
 v9 i s1 d1 fun g8 d2 =>
 R8 f g8 d2 fun _ d3 =>
 let once:=xor m60 d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (q1 once h (lor cov0 e.s0) fun c1 =>
      q1 once i c1 fun c2 =>
      y5 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (Bool.rec (motive:=fun _=>Bool)
     (q1 once h (lor cov0 e.a0) fun c1 =>
      q1 once i c1 fun c2 =>
      y5 once f c2 fun c3=>beq c3 m60)
     (q1 once h (lor cov0 e.s1) fun c1 =>
      q1 once i c1 fun c2 =>
      y5 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
   (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
   (beq (land once zs0) 0)
noncomputable def J0 (m60 zs0 zs1 za0:ℕ) (f h:List J) (e:d8):Bool :=
 v9 f zs1 0 fun s1 d1 =>
 v9 h s1 d1 fun g8 d2 =>
 R8 e g8 d2 fun _ d3 =>
  let once:=xor m60 d3;
   let go (cov0:ℕ):Bool :=
    q1 once f cov0 fun c1 =>
    q1 once h c1 fun c2 =>
    y5 once e c2 fun c3=>beq c3 m60
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
    (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
    (beq (land once zs0) 0)
def v0 (m60 e zs0 za0 ks0 ka0:ℕ):Bool :=
 let O9:=lor e zs0;
  c0 (beq (lor O9 ks0) m60)
  (c0 (beq (lor O9 ka0) m60)
   (let o1:=lor e za0;
    c0 (beq (lor o1 ks0) m60)
      (beq (lor o1 ka0) m60)))
def g3 (f h e:List J):List J:=f.reverse++(h.reverse++e)
lemma x5 (m60:ℕ) (nw e:J) (h i:List J) (f:d8) :
  B5 m60 nw.s0 nw.s1 nw.a0 e h i f =
   q2 m60 (nw::e::g3 h i (e7 f)):=by
 unfold B5;rw [A3,A3,Bu,A3,R5]
 have j :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f1 h)|||f7 h) |||
    ((lor nw.s1 e.s1|||f1 h)&&&f1 i)|||f7 i) |||
    (((lor nw.s1 e.s1|||f1 h)|||f1 i)&&&f1 (e7 f))|||f7 (e7 f))) =
   f7 (nw::e::g3 h i (e7 f)):=by
  simp only [g3,f7,f1,R6,J4,Bv,R3,i2,g9];apply ar;intro r;simp only [aq,ap]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f1 h).testBit r <;>
  cases (f7 h).testBit r <;> cases (f1 i).testBit r <;> cases (f7 i).testBit r <;>
  cases (f1 (e7 f)).testBit r <;> cases (f7 (e7 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f7 (nw::e::g3 h i (e7 f)) from congrArg (m60^^^·) j]
 set once:=m60^^^f7 (nw::e::g3 h i (e7 f))
 simp only [d6,Bt,R4,g3,List.all_cons,List.all_append,List.all_reverse,
  C4,w4,m5,Q4,Bd,g9,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [Nat.or_assoc]
lemma I6 (m60:ℕ) (nw:J) (f h:List J) (e:d8) :
  J0 m60 nw.s0 nw.s1 nw.a0 f h e =
   q2 m60 (nw::g3 f h (e7 e)):=by
 unfold J0;rw [A3,A3,Bu,A3,R5]
 have i :
   ((((0|||(nw.s1&&&f1 f)|||f7 f) |||
    ((nw.s1|||f1 f)&&&f1 h)|||f7 h) |||
    (((nw.s1|||f1 f)|||f1 h)&&&f1 (e7 e))|||f7 (e7 e))) =
   f7 (nw::g3 f h (e7 e)):=by
  simp only [g3,f7,f1,R6,J4,Bv,R3,i2,g9];apply ar;intro r;simp only [aq,ap,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f1 f).testBit r <;> cases (f7 f).testBit r <;>
  cases (f1 h).testBit r <;> cases (f7 h).testBit r <;>
  cases (f1 (e7 e)).testBit r <;> cases (f7 (e7 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f7 (nw::g3 f h (e7 e)) from congrArg (m60^^^·) i]
 set once:=m60^^^f7 (nw::g3 f h (e7 e))
 simp only [d6,Bt,R4,g3,List.all_cons,List.all_append,List.all_reverse,
  C4,w4,m5,Q4,Bd,g9,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
def A7 (z:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (beq z x.tt))
  ws
theorem Vx (z:ℕ) (ws:List J):A7 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (A7 z xs) true (beq z x.tt)=_;rw [d6,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def r5 (e z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (A7 z ws))
   false (beq z e))
  false (beq z 0)
def j6 (z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (A7 z ws))
  false (beq z 0)
def j7 (e z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (A7 z ws))
  false (beq z e)
theorem Bo {e z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map J.tt) :
  r5 e z ws=true:=by
 unfold r5;simp only [d6,Vx]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,ac,↓reduceIte]
theorem Qv {e z:ℕ} {ws:List J} (h:r5 e z ws=true) :
  j6 z ws=true:=by
 unfold r5 at h;unfold j6;simp only [d6] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:A7 z ws <;> simp_all
theorem Rc {e z:ℕ} {ws:List J} (h:r5 e z ws=true) :
  j7 e z ws=true:=by
 unfold r5 at h;unfold j7;simp only [d6] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:A7 z ws <;> simp_all
def d7 (xs acc:List J) (k:List J->Bool):Bool :=
 List.rec (motive:=fun _=>List J->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem j5 (xs:List J):∀ acc k,d7 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change d7 xs (x::acc) k=_;rw [ih];simp
def s5 (target:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Bz (target:ℕ) (ws:List J):s5 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [s5];rfl
  | cons _ _=>simp [s5]
def t1 (nb:Bool) (target e:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c0 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c0 (beq (land a.tt b.tt) target) (beq (lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def w6 (nb:Bool) (f target e:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c0 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (let ab:=land a.tt b.tt;
     let aob:=lor a.tt b.tt;
      c0 (beq a.tt target)
      (c0 (beq b.tt target)
      (c0 (beq ab target)
      (c0 (beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (c0 (beq ab e)
        (c0 (beq aob e)
         (let na:=xor f a.tt;
         let nbw:=xor f b.tt;
          c0 (beq (land na b.tt) target)
          (c0 (beq (lor na b.tt) target)
          (c0 (beq (land a.tt nbw) target)
             (beq (lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (let ab:=land a.tt b.tt;
      let aob:=lor a.tt b.tt;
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
def f8 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem u6 (ws:List J):f8 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change f8 _+1=_+1;rw [ih]
def g4 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=lor a.a b.a;
 let y:=land a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def g5 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=land a.a b.a;
 let y:=lor a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def A5 (k m60 e i ls pz:ℕ) (allowKeep:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  List J->List J->Bool :=
 fun rem f =>
  List.rec (motive:=fun _=>List J->Bool) (fun _=>false)
   (fun a j ih f =>
    c0
     (Bool.rec (motive:=fun _=>Bool) false
      (let tt:=xor k a.tt;
       Bool.rec (motive:=fun _=>Bool) false
        (let pz0:=Nat.sub pz a.c;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (let baseZ0:=lor (lor (b5 f) (b5 j)) a.a0;
            let zlo:=xor m60 a.lo;
            let zhi:=xor m60 a.hi;
             d7 f j fun r =>
              let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              c0
               (Bool.rec (motive:=fun _=>Bool) false (h tt pz0 (nw::r)) (beq baseZ0 m60))
               (Bool.rec (motive:=fun _=>Bool) false
                (let pza:=Nat.sub pz0 a.c;
                 Bool.rec (motive:=fun _=>Bool) false
                  (Bool.rec (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (beq (lor baseZ0 a.s0) m60))
                  (beq (land pza e) e))
                allowKeep))
           (r5 k tt ws))
          (beq (land pz0 e) e))
        (y9 ls a.tt tt))
      (beq (lor i a.s1) m60))
     (ih (a::f)))
   rem f
noncomputable def E7 (m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (j k:List J) (h:m1) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=land a.lo b.lo;
    let zhi:=land a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 k (C1 h) fun m=>d7 j m fun r=>i tt pz0 (nw::r))
       (j6 tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def F0 (j m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (k l:List J) (h:m1) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=lor a.lo b.lo;
    let zhi:=lor a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 l (C1 h) fun m=>d7 k m fun r=>i tt pz0 (nw::r))
       (j7 j tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def F1 (m m60 h e ls pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:m1) (f:List J) (pre0:ℕ):Bool :=
 m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ l ih f pre0 =>
   c0
    (m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 i ih2 k pm0 =>
      c0 (let tt:=land a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (E7 m60 h e pz j ws a b pm0 suf0 f k i tt) (h7 ls a.tt b.tt tt))
      (c0 (let tt:=lor a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (F0 m m60 h e pz j ws a b pm0 suf0 f k i tt) (h7 ls a.tt b.tt tt))
       (ih2 (b::k) (lor pm0 b.s0))))
     l [] pre0)
    (ih (a::f) (lor pre0 a.s0)))
  rem f pre0
noncomputable def B9 (q m60 e f j sz pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (n:Bool) (a b:J) (pm0 suf0:ℕ) (o p:List J) (l:m1) (tt pz0 zlo zhi:ℕ):Bool :=
 let zs1:=xor zlo zhi;
 let zs0:=land zlo zs1;
 let h:=lor (lor pm0 suf0) zs0;
  let mkC (k:J->List J->Bool):Bool :=
   Bool.rec (motive:=fun _=>Bool) false
    (let za0:=xor zs1 zs0;
     Bool.rec (motive:=fun _=>Bool)
      (g4 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d7 p (C1 l) fun m=>d7 o m fun r=>k nw r)
      (g5 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d7 p (C1 l) fun m=>d7 o m fun r=>k nw r)
      n)
    (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) n)
  c0 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq h m60))
  (c0
   (Bool.rec (motive:=fun _=>Bool) false
    (let pza:=Nat.sub pz0 a.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
    (beq (lor h a.s0) m60))
  (c0
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzb:=Nat.sub pz0 b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
    (beq (lor h b.s0) m60))
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzab (nw::a::b::r)) (beq (land pzab e) e))
    (ble (Nat.succ sz) j))))
noncomputable def J6 (l m60 e f h sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:m1) (i:List J) (pre0:ℕ):Bool :=
 m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ n ih i pre0 =>
   c0
    (m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 j ih2 m pm0 =>
      c0
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
            B9 l m60 e f h sz pz k ws false a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (c0
       (let tt:=lor a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
            B9 l m60 e f h sz pz k ws true a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::m) (lor pm0 b.s0))))
     n [] pre0)
    (ih (a::i) (lor pre0 a.s0)))
  rem i pre0
noncomputable def A4 (ls:ℕ)
  (j k:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool)
  (l2:d8):Bool :=
 let inFree (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
    (c0 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      (c0 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
         (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt))
      (beq b.tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGt (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
       false (ble b.tt ls))
      (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
      (beq b.tt ls))
    (c0 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLtNE (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0
     (let tt:=lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:J) (e:List J) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      false (ble b.tt ls))
    (c0 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 Bool.rec (motive:=fun _=>Bool)
  (d8.rec (motive:=fun _=>Bool) false
   (fun a _ _ i _ =>
    Bool.rec (motive:=fun _=>Bool)
     (d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ i ih e pre1 pre0 =>
       c0
        (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a e i pre1 pre0) (inLt a e i pre1 pre0) (ble a.tt ls))
         (inFree a e i pre1 pre0)
         (beq a.tt ls))
        (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
      l2 [] 0 0)
     (c0 (inFree a [] i 0 0)
      (d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ l ih e pre1 pre0 =>
        c0
         (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 e l pre1 pre0) (inLtNE a2 e l pre1 pre0) (ble a2.tt ls))
         (ih (a2::e) (lor pre1 a2.s1) (lor pre0 a2.s0)))
       i [a] a.s1 a.s0))
     (beq a.tt ls))
   l2)
  (d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ i ih e pre1 pre0 =>
    c0 (inFree a e i pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def F9 (q m60 h e p ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d8):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1:ℕ) (i j:List J) (f:d8) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let n:=lor pm1 suf1;
  let o:=lor n zs1;
   c0
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (let zs0:=land zlo zs1;
       let za0:=xor zs1 zs0;
        Bool.rec (motive:=fun _=>Bool)
         (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d7 j (e7 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
         (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d7 j (e7 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
         l)
      (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) l))
     (beq o m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e7 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
             (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e7 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) l))
           (B5 m60 zs0 zs1 za0 a i j f))
          (v0 m60 n zs0 za0 a.s0 a.a0))
       (beq (land pza h) h))
     (beq (lor o a.s1) m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (Bool.rec (motive:=fun _=>Bool) false
            (Bool.rec (motive:=fun _=>Bool)
             (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
             (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) l))
           (B5 m60 zs0 zs1 za0 b i j f))
          (v0 m60 n zs0 za0 b.s0 b.a0))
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
            (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzab (nw::a::b::r))
            (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzab (nw::a::b::r))
            l)
          (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 q tt ws) l))
         (beq (land pzab h) h))
       (beq (lor p zs0) m60))
     (beq (lor p zs1) m60))))
 let s (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;
     let zhi:=land a.hi b.hi;
      bOneG false a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let t (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;
     let zhi:=lor a.hi b.hi;
      bOneG true a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 A4 ls s t l2
noncomputable def F8 (o m60 h e ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d8):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d8) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let zs0:=land zlo zs1;
  let base0:=lor (lor pm0 suf0) zs0;
   c0
    (let n:=lor pm1 suf1;
     Bool.rec (motive:=fun _=>Bool) false
      (let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool)
           (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d7 j (e7 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
           (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d7 j (e7 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
           l)
          (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) l))
         (J0 m60 zs0 zs1 za0 i j f))
        (c0 (beq (lor n zs0) m60) (beq (lor n za0) m60)))
      (beq (lor n zs1) m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e7 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
          (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e7 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) l))
       (beq (land pza h) h))
     (beq (lor base0 a.s0) m60))
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
          (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e7 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) l))
       (beq (land pzb h) h))
     (beq (lor base0 b.s0) m60)))
 let p (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let q (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 A4 ls p q l2
noncomputable def G0 (s m60 e h ls pz:ℕ) (chkS4:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d8):Bool :=
 let bOneG (o:Bool) (a b:J) (pm1 suf1:ℕ) (l n:List J) (f:d8) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let j:=lor (lor pm1 suf1) zs1;
   let mkC (k:J->List J->Bool):Bool :=
    Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool)
        (g4 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 n (e7 f) fun m=>d7 l m fun r=>k nw r)
        (g5 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 n (e7 f) fun m=>d7 l m fun r=>k nw r)
        o)
     (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 s tt ws) o)
   c0 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq j m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
     (beq (lor j a.s1) m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
     (beq (lor j b.s1) m60))
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false
      (mkC fun nw r =>
       Bool.rec (motive:=fun _=>Bool)
        (i tt pzab (nw::a::b::r))
        (Bool.rec (motive:=fun _=>Bool) false (i tt pzab (nw::a::b::r)) (q2 m60 (nw::a::b::r)))
        chkS4)
      (beq (land pzab e) e))))
 let p (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let q (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 A4 ls p q l2
noncomputable def J9 (k target m60 i f nk:ℕ)
  (h:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=f8 ws;
  let e:=Nat.succ nk;
   c0 (s5 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (K6 ws fun j l0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool)
        (J6 k m60 i f e sz ls pz h ws l0 [] 0)
        (F1 k m60 i f ls pz h ws l0 [] 0)
        (beq sz (Nat.succ e)))
       (beq j m60))
     (ble sz (Nat.succ e)))
noncomputable def K2 (j target m60 i h nk:ℕ)
  (k next1:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=f8 ws;
  let f:=Nat.succ nk;
   c0 (s5 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (K7 ws fun e l2 =>
         c0 (G0 j m60 i h ls pz (beq (Nat.succ (Nat.succ sz)) f) next1 ws l2)
           (A5 j m60 i e ls pz true k ws ws []))
        (K7 ws fun e l2 =>
         c0 (F9 j m60 i h e ls pz next1 ws l2)
           (A5 j m60 i e ls pz true k ws ws []))
        (beq (Nat.succ sz) f))
       (K7 ws fun e l2 =>
        c0 (F8 j m60 i h ls pz next1 ws l2)
          (A5 j m60 i e ls pz false k ws ws []))
       (beq sz f))
      (K6 ws fun e l0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (F1 j m60 i h ls pz k ws l0 [] 0)
        (beq e m60))
      (beq sz (Nat.succ f)))
     (ble sz (Nat.succ f)))
noncomputable def u4 (i target f m60 h:ℕ) :
  ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool) :=
 let e:=shiftRight h 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
   (fun _ _ ws=>s5 target ws,fun _ _ ws=>s5 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
     (fun _ _ ws=>t1 false target f ws,fun _ _ ws=>t1 true target f ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
       (fun _ _ ws=>w6 false i target f ws,fun _ _ ws=>w6 true i target f ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
         (fun ih0 ih1 =>
          (J9 i target m60 h e (Nat.succ (Nat.succ k2)) ih0,
           K2 i target m60 h e (Nat.succ (Nat.succ k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i9 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool :=
 if nb then (u4 h target e m60 f k).2 ls pz ws
 else (u4 h target e m60 f k).1 ls pz ws
theorem I8 (f target h m60 e k:ℕ) :
  u4 f target h m60 e (k+3) =
   (J9 f target m60 e (shiftRight e 5) (k+2)
    (u4 f target h m60 e (k+2)).1,
    K2 f target m60 e (shiftRight e 5) (k+2)
    (u4 f target h m60 e (k+2)).1
    (u4 f target h m60 e (k+2)).2):=by
 rfl
def y8 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List g6 :=
 if chkT then (if beq (b8 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if q2 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def j1 (l m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r k:List J) (h:Bool):List g6 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !h7 ls a.tt b.tt tt then [] else
 let pz0:=if h then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then j7 l tt ws else j6 tt ws) then [] else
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
 let nw:J:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=lor pmCut (b8 d k)
 let i:=lor other (if d then zs1 else zs0)
 (if ble (Nat.sub sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other zs0) m60||beq (lor other za0) m60))
  then y8 m60 false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (Nat.succ sz) e)||v0 m60 other zs0 za0 a.s0 a.a0)
  then y8 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (Nat.succ sz) e)||v0 m60 other zs0 za0 b.s0 b.a0)
  then y8 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if ble (Nat.succ sz) e&&beq (land pzab f) f
  then y8 m60 (d&&beq (Nat.succ sz) e) (d&&beq (Nat.succ (Nat.succ sz)) e) tt pzab (nw::a::b::r) else [])
def j2 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (j:List J) :
  List J->List J->ℕ->List g6
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=e1 d b
  let r:=g3 j k h
  j1 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  j1 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  j2 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def i0 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List g6
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=e1 d a
  j2 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  i0 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def B8 (i m60 e:ℕ) (f sz ls pz:ℕ) (ws:List J) (a:J) (h:ℕ) (r j:List J):List g6 :=
 let tt:=xor i a.tt
 if !y9 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !beq (land pz0 e) e then [] else
 if !r5 i tt ws then [] else
 let zlo:=xor m60 a.lo
 let zhi:=xor m60 a.hi
 let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (b8 false j)) a.a0
 (if ble sz f&&beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble (Nat.succ sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def t4 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List g6
 | [],_,_=>[]
 | a::post,j,e =>
  B8 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  t4 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def m0 (h m60 f nk:ℕ) (p:Bool×g6):List (Bool×g6) :=
 let sz:=f8 p.2.ws
 let e:=Nat.succ nk
 if !p.1||beq sz (Nat.succ e) then
  if beq (b8 false p.2.ws) m60 then
   (i0 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i0 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (t4 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j9 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma k0 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J) (f:g6->Bool) :
  (y8 m60 chkT chkS ls pz c).any f =
   if chkT then (beq (b8 false c) m60&&f ⟨ls,pz,c⟩)
   else if chkS then (q2 m60 c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold y8;cases chkT <;> cases chkS <;> cases beq (b8 false c) m60 <;> cases q2 m60 c <;> simp
lemma I3 (nw a b:J) (f h e:List J) :
  b8 false (nw::a::b::g3 f h e) =
   lor (b5 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g3,l7,m3,y0,Q8,e1,d6,g9];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (b8 false f).testBit r <;> cases (b8 false h).testBit r <;> cases (b8 false e).testBit r <;> rfl
lemma x7 (nw a:J) (f h e:List J) :
  b8 false (nw::a::g3 f h e) =
   lor (lor (lor (lor (b5 f) (b5 h)) (b5 e)) nw.s0) a.s0:=by
 simp only [g3,l7,m3,y0,Q8,e1,d6,g9];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (b8 false f).testBit r <;> cases (b8 false h).testBit r <;> cases (b8 false e).testBit r <;> rfl
theorem Ry (p m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (n o i:List J) :
  (Bool.rec (motive:=fun _=>Bool) false
   (E7 m60 f (shiftRight f 5) pz m ws a b pm0 (b5 i) n o (q3 i) (land a.tt b.tt))
   (h7 ls a.tt b.tt (land a.tt b.tt))) =
  (j1 p m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g3 n o i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold E7 g4 j1 g3;simp only [a6,d6,j5,Q1,l7,k0,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (Nat.succ e) e=false:=by
  cases h:ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases h7 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j6 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j9,k0]
       cases beq (lor (lor pm0 (b8 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
theorem Sf (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (o p i:List J) :
  (Bool.rec (motive:=fun _=>Bool) false
   (F0 m m60 f (shiftRight f 5) pz n ws a b pm0 (b5 i) o p (q3 i) (lor a.tt b.tt))
   (h7 ls a.tt b.tt (lor a.tt b.tt))) =
  (j1 m m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g3 o p i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold F0 g5 j1 g3;simp only [a6,d6,j5,Q1,l7,k0,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (Nat.succ e) e=false:=by
  cases h:ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases h7 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j7 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j9,k0]
       cases beq (lor (lor pm0 (b8 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
theorem I9 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem i pre0,
   F1 k m60 e (shiftRight e 5) ls pz h ws (q3 rem) i pre0 =
    (i0 k m60 e false f (Nat.succ f) ls pz ws rem i pre0).any (fun s=>h s.ls s.pz s.ws):=by
 have m:∀ a i rem l pm0,
   m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 j ih2 l pm0 =>
     c0 (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (E7 m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h7 ls a.tt b.tt tt))
     (c0 (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (F0 k m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h7 ls a.tt b.tt tt))
      (ih2 (b::l) (lor pm0 b.s0))))
    (q3 rem) l pm0 =
   (j2 k m60 e false f (Nat.succ f) ls pz ws a a.s0 i rem l pm0).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i rem;induction rem with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro l pm0
   change c0 (d9 (land a.tt b.tt) fun tt=>Bool.rec false (E7 m60 e (shiftRight e 5) pz h ws a b pm0 (b5 j) i l (q3 j) tt) (h7 ls a.tt b.tt tt))
    (c0 (d9 (lor a.tt b.tt) fun tt=>Bool.rec false (F0 k m60 e (shiftRight e 5) pz h ws a b pm0 (b5 j) i l (q3 j) tt) (h7 ls a.tt b.tt tt))
     _)=_
   rw [d4,d4,ih];simp only [j2,e1,ao];rw [Bool.or_assoc];congr 1
   . rw [a6];simpa only [g3,List.append_assoc] using Ry k m60 e f ls pz h ws a b pm0 i l j
   . congr 1;rw [a6];simpa only [g3,List.append_assoc] using Sf k m60 e f ls pz h ws a b pm0 i l j
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro i pre0
  conv_lhs=>unfold F1
  change c0 _ (F1 k m60 e (shiftRight e 5) ls pz h ws (q3 n) (a::i) (lor pre0 a.s0))=_;rw [d4,ih];simp only [i0,e1,ao];congr 1;exact m a i n [] pre0
theorem Bm (j m60 e f sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) :
  ∀ rem k pre0,
   J6 j m60 e (shiftRight e 5) f sz ls pz m ws (q3 rem) k pre0 =
    (i0 j m60 e false f sz ls pz ws rem k pre0).any (fun s=>m s.ls s.pz s.ws):=by
 have q:ble (Nat.sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1 <= f;omega);have p:ble sz f=true:=Nat.ble_eq.mpr r
 have o:∀ (i:Bool) (a b:J) (pm0:ℕ) (k l h:List J),
   (Bool.rec (motive:=fun _=>Bool) false
    (d9 (Nat.sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (d9 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       d9 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        B9 j m60 e (shiftRight e 5) f sz pz m ws i a b pm0 (b5 h) k l (q3 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (h7 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (j1 j m60 e false f sz ls pz ws a b a.s0 b.s0 pm0 (g3 k l h) h i).any (fun s=>m s.ls s.pz s.ws):=by
  intro i a b pm0 k l h;unfold B9 g4 g5 j1 g3
  simp only [a6,d6,j5,d4,Q1,l7,q,p,
   aj,ai,ah,ak,al,an]
  cases i <;> simp only [↓reduceIte,ac]
  . cases h7 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j6 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j9,k0,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j7 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j9,k0,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro k pre0
  conv_lhs=>unfold J6
  change c0 _ (J6 j m60 e (shiftRight e 5) f sz ls pz m ws (q3 n) (a::k) (lor pre0 a.s0))=_;rw [d4,ih];simp only [i0,e1,ao];congr 1;clear ih
  have t:∀ rem2 l pm0,
    m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 l pm0 =>
      c0
       (d9 (land a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d9 (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d9 (land a.lo b.lo) fun zlo=>d9 (land a.hi b.hi) fun zhi =>
            B9 j m60 e (shiftRight e 5) f sz pz m ws false a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (c0
       (d9 (lor a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d9 (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d9 (lor a.lo b.lo) fun zlo=>d9 (lor a.hi b.hi) fun zhi =>
            B9 j m60 e (shiftRight e 5) f sz pz m ws true a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::l) (lor pm0 b.s0))))
     (q3 rem2) l pm0 =
    (j2 j m60 e false f sz ls pz ws a a.s0 k rem2 l pm0).any (fun s=>m s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro l pm0;change c0 (d9 (land a.tt b.tt) _) (c0 (d9 (lor a.tt b.tt) _) _)=_;rw [d4,d4,ih2];simp only [j2,e1,ao,List.append_assoc];congr 1
    . rw [a6];have hF:=o false a b pm0 k l h;simp only [ac,↓reduceIte,g3,List.append_assoc] at hF;exact hF
    . congr 1;rw [a6];have hT:=o true a b pm0 k l h;simp only [ac,↓reduceIte,g3,List.append_assoc] at hT;exact hT
  exact t n [] pre0
theorem R1 (j m60 e k f sz ls pz:ℕ) (allowKeep:Bool)
  (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) (t:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem i,
   A5 j m60 e k ls pz allowKeep l ws rem i=true ->
    (t4 j m60 e f sz ls pz ws rem i (b5 i)).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have o:ble sz f=true:=Nat.ble_eq.mpr r;intro rem;induction rem with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro i h;change c0 _ (A5 j m60 e k ls pz allowKeep l ws m (a::i))=true at h;rw [d4,ad] at h;simp only [t4,ao,ad];rcases h with h1 | h2
  . left;unfold B8;simp only [a6,d6,j5,d4,l7] at h1
    by_cases hw:beq (lor k a.s1) m60=true
    . simp only [hw,↓reduceIte,a6,d6] at h1
      by_cases hp:y9 ls a.tt (xor j a.tt)=true
      . simp only [hp,↓reduceIte,a6,d6] at h1
        by_cases hg:beq (land (Nat.sub pz a.c) e) e=true
        . simp only [hg,↓reduceIte,a6,d6] at h1
          by_cases hf:r5 j (xor j a.tt) ws=true
          . simp only [hf,↓reduceIte,a6,d6,j5,d4,l7,ad] at h1
            simp only [hp,hg,hf,ag,ac,↓reduceIte,ao,
             j9,List.any_cons,List.any_nil,Bool.or_false,o,ai,
             <- t,l7,ad]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (b8 false i) (b8 false m)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact ae.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:allowKeep=true
              . simp only [ha,↓reduceIte,a6,d6] at hk
                by_cases n:beq (land (Nat.sub (Nat.sub pz a.c) a.c) e) e=true
                . simp only [n,↓reduceIte,a6,d6] at hk
                  by_cases p:beq (lor (lor (lor (b8 false i) (b8 false m)) a.a0) a.s0) m60=true
                  . simp only [p,↓reduceIte] at hk;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨ha,n⟩,p⟩,hk⟩
                  . simp only [p,↓reduceIte] at hk;cases hk
                . simp only [n,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have q:b5 (a::i)=lor (b5 i) a.s0:=by
     change a.s0|||b5 i=b5 i|||a.s0;exact Nat.or_comm _ _
    rw [<- q];exact ih (a::i) h2
noncomputable abbrev O6 (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (d9 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt)
   (c0 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Z8 (ls:ℕ) (j h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
    (c0 (d9 (land a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (d9 (lor a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt))
    (beq b.tt ls)) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev Z7 (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
    (d9 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt) (beq b.tt ls))
   (c0 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev V0 (ls:ℕ) (h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
   (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev U9 (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (a:J) (i:List J) (l:d8) (e:List J) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool) (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
   (c0 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Mp (f i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (l:d8) (e:List J) (pre1 pre0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih e pre1 pre0=>c0 (O6 f i a e h [] pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0))) l e pre1 pre0
noncomputable abbrev Mq (ls:ℕ) (e i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (l:d8) (f:List J) (pre1 pre0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih f pre1 pre0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (Z7 ls e i a f h [] pre1 pre0) (Z8 ls e i a f h [] pre1 pre0) (ble a.tt ls))
    (O6 e i a f h [] pre1 pre0) (beq a.tt ls)) (ih (a::f) (lor pre1 a.s1) (lor pre0 a.s0))) l f pre1 pre0
noncomputable abbrev Mr (ls:ℕ) (i h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (l:d8) (f:List J) (pre1 pre0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ e ih f pre1 pre0 =>
   c0 (Bool.rec (motive:=fun _=>Bool) (U9 ls i h a2 f e [] pre1 pre0) (V0 ls h a2 f e [] pre1 pre0) (ble a2.tt ls))
   (ih (a2::f) (lor pre1 a2.s1) (lor pre0 a2.s0))) l f pre1 pre0
theorem R0 (z m60 p l sz ls pz:ℕ) (t:ℕ->ℕ->List J->Bool) (ws:List J)
  (q v:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool)
  (z2:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) (land a.tt b.tt)=true ->
   (j1 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g3 e f i) i false).any (fun s=>t s.ls s.pz s.ws)=true)
  (zg:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true ->
   v a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) (lor a.tt b.tt)=true ->
   (j1 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g3 e f i) i true).any (fun s=>t s.ls s.pz s.ws)=true) :
  A4 ls q v (e2 ws)=true ->
   (i0 z m60 p true l sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have n:∀ (x:J) (xs:List J),lor (a7 xs) x.s1=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s1=x.s1|||a7 xs;exact Nat.or_comm _ _
 have u:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a7 e) (a7 f)) b.s1=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s1=a7 e|||(b.s1|||a7 f);rw [Nat.or_assoc,Nat.or_comm (a7 f) b.s1]
 have r:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [Nat.or_assoc,Nat.or_comm (b5 f) b.s0]
 have j:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zs;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt zs);rw [this] at h;cases h
 unfold A4;dsimp only
 have ze:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (ls=0\/a.tt=ls) ->
   O6 q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zm h
   change c0 (d9 (land a.tt b.tt) fun tt=>q a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) tt)
    (c0 (d9 (lor a.tt b.tt) fun tt=>v a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) tt) _)=true at h
   rw [d4,d4,a6,a6,ad,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2 | h3
   . left;left;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zm h3
 have zt:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   Z8 ls q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2
   . simp only [d4,a6,d6] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a6,ad] at h1;have zq:b.tt=ls:=Nat.beq_eq.mp zb;rcases h1 with ha1 | ho1
       . left;left;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ha1
       . left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ho1
     . simp only [zb,ac,↓reduceIte,a6,d6] at h1
       cases o:ble (lor a.tt b.tt) ls
       . simp only [o,ac,↓reduceIte,a6,d6] at h1;left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
       . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zu:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   Z7 ls q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change c0 _ (c0 _ _)=true at h;rw [d4,d4,ad,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d4,a6,d6] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a6] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp zb))))) h1
     . simp only [zb,ac,↓reduceIte,a6,d6] at h1
       cases zj:ble b.tt ls
       . simp only [zj,ac,↓reduceIte] at h1
         cases zc:ble (land a.tt b.tt) ls
         . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
         . simp only [zc,↓reduceIte] at h1;cases h1
       . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a6] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (Q6 a.tt b.tt);exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zi h3
 have zo:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   V0 ls v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2
   . simp only [d4,a6,d6] at h1
     cases o:ble (lor a.tt b.tt) ls
     . simp only [o,ac,↓reduceIte,a6,d6] at h1;left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
     . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zp:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   U9 ls q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true ->
   (j2 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change c0 _ (c0 _ _)=true at h;rw [d4,d4,ad,ad] at h;simp only [j2,e1,d6,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d4,a6,d6] at h1
     cases zj:ble b.tt ls
     . simp only [zj,ac,↓reduceIte,a6,d6] at h1
       cases zc:ble (land a.tt b.tt) ls
       . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
       . simp only [zc,↓reduceIte] at h1;cases h1
     . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a6] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (Q6 a.tt b.tt);exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zi h3
 have zf:∀ rem e,
   ws=e.reverse++rem ->
   ls=0 ->
   Mp q v (e2 rem) e (a7 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a z0 ih =>
   intro e m zm h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [i0,e1,d6,ao,ad];rcases h with h1 | h2
   . left;have za:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];exact ze a e z0 [] (by simpa using m) (Or.inl zm) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using m) zm h2
 have zk:∀ rem e,
   ws=e.reverse++rem ->
   Mq ls q v (e2 rem) e (a7 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a z0 ih =>
   intro e m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [i0,e1,d6,ao,ad];rcases h with h1 | h2
   . left;have za:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d6] at h1
     by_cases zd:beq a.tt ls=true
     . simp only [zd,↓reduceIte] at h1;exact ze a e z0 [] (by simpa using m) (Or.inr (Nat.beq_eq.mp zd)) h1
     . simp only [zd,ac,↓reduceIte] at h1;rw [d6] at h1
       cases o:ble a.tt ls
       . simp only [o,ac,↓reduceIte] at h1;exact zu a e z0 [] (by simpa using m) (j _ _ o) h1
       . simp only [o,↓reduceIte] at h1;exact zt a e z0 [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   Mr ls q v (e2 rem) e (a7 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a2 zh ih =>
   intro e m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [i0,e1,d6,ao,ad];rcases h with h1 | h2
   . left;have za:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d6] at h1
     cases o:ble a2.tt ls
     . simp only [o,ac,↓reduceIte] at h1;exact zp a2 e zh [] (by simpa using m) (j _ _ o) h1
     . simp only [o,↓reduceIte] at h1;exact zo a2 e zh [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 intro h;rw [d6] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zf ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,ac,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z0 =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [d6] at h
    by_cases zd:beq a.tt ls=true
    . simp only [zd,↓reduceIte] at h;rw [d4,ad] at h;simp only [i0,e1,d6,ao,ad];rcases h with h1 | h2
      . left;exact ze a [] z0 [] rfl (Or.inr (Nat.beq_eq.mp zd)) h1
      . right;have zv:a7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zw:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zr:lor 0 a.s1=a7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zv,<- zw] at h2;rw [zr];exact zn z0 [a] rfl h2
    . simp only [zd,ac,↓reduceIte] at h;exact zk (a::z0) [] rfl h
theorem P6 (z1 m60 q m sz ls pz:ℕ) (v:ℕ->ℕ->List J->Bool) (ws:List J)
  (zz:(ws.map J.tt).Nodup)
  (r z0:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d8->ℕ->Bool)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j1 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g3 e f i) i false).any (fun s=>v s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true /\
   r a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) (land a.tt b.tt)=true)
  (zs:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j1 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g3 e f i) i true).any (fun s=>v s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z0 a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) (lor a.tt b.tt)=true) :
  (i0 z1 m60 q true m sz ls pz ws ws [] 0).any (fun s=>v s.ls s.pz s.ws)=true ->
   A4 ls r z0 (e2 ws)=true:=by
 have o:∀ (x:J) (xs:List J),lor (a7 xs) x.s1=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s1=x.s1|||a7 xs;exact Nat.or_comm _ _
 have z:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a7 e) (a7 f)) b.s1=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s1=a7 e|||(b.s1|||a7 f);rw [Nat.or_assoc,Nat.or_comm (a7 f) b.s1]
 have t:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [Nat.or_assoc,Nat.or_comm (b5 f) b.s0]
 have j:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold A4;dsimp only
 have zm:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   O6 r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;simp only [j2,e1,d6,ao,ad] at h
   change c0 (d9 (land a.tt b.tt) fun tt=>r a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) tt)
    (c0 (d9 (lor a.tt b.tt) fun tt=>z0 a b (lor (a7 e) (a7 f)) (a7 i) (lor (b5 e) (b5 f)) (b5 i) e f (e2 i) tt) _)=true
   rw [d4,d4,a6,a6,ad,ad];rcases h with (h1 | h2) | h3
   . left;exact (zh a b e f i n h1).2
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) h3
 have xb:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Z8 ls r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg h;simp only [j2,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m9 _ _ _ _).mp z2;have zo:land a.tt b.tt <= ls:=le_trans (Q3 a.tt b.tt) zg;have xa:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact h | omega
     simp only [Nat.beq_eq.mpr xa,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zs a b e f i n h2
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       simp only [zk,j _ _ zd,↓reduceIte,ac,ad,a6,d6,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p zg h3
 have xc:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Z7 ls r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p h;simp only [j2,e1,d6,ao,ad] at h;change c0 _ (c0 _ _)=true;rw [d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zh a b e f i n h1
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       have zp:ls < b.tt:=lt_of_lt_of_le zd (Ba a.tt b.tt);simp only [zk,j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a6,d6,zb,true_or,or_true]
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p h3
 have zw:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   V0 ls z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j2,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(m9 _ _ _ _).mp (zh a b e f i n h1).1;have zo:land a.tt b.tt <= ls:=le_trans (Q3 a.tt b.tt) zg;rcases hpor' with h | h | h | h <;> first | exact l h | exact p h | exact za h | omega
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zs a b e f i n h2;have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     simp only [j _ _ zd,↓reduceIte,ac,ad,a6,d6,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p zg (fun x hx=>zf x (by simp [hx])) h3
 have zx:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j2 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   U9 ls r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j2,e1,d6,ao,ad] at h;change c0 _ (c0 _ _)=true;rw [d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a6,d6];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     have zp:ls < b.tt:=lt_of_lt_of_le zd (Ba a.tt b.tt);simp only [j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a6,d6,zb,true_or,or_true]
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p (fun x hx=>zf x (by simp [hx])) h3
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a7 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mp r z0 (e2 rem) e (a7 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a u ih =>
   intro e n h;simp only [i0,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt];exact zm a e u [] (by simpa using n) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using n) h2
 have zr:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0 ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a7 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mq ls r z0 (e2 rem) e (a7 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a u ih =>
   intro e n l h;simp only [i0,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt];rw [d6]
     by_cases zl:beq a.tt ls=true
     . simp only [zl,↓reduceIte];exact zm a e u [] (by simpa using n) h1
     . simp only [zl,ac,↓reduceIte];have p:a.tt≠ls:=fun he=>zl (Nat.beq_eq.mpr he)
       cases zc:ble a.tt ls
       . simp only [zc,ac,↓reduceIte];exact xc a e u [] (by simpa using n) l p h1
       . simp only [zc,↓reduceIte];exact xb a e u [] (by simpa using n) l p (Nat.ble_eq.mp zc) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using n) l h2
 have zu:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0->(∀ x ∈ rem,x.tt≠ls) ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a7 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mr ls r z0 (e2 rem) e (a7 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zj ih =>
   intro e n l zf h;have zq:a2.tt≠ls:=zf a2 (by simp);have ze:∀ x ∈ zj,x.tt≠ls:=fun x hx=>zf x (by simp [hx]);simp only [i0,e1,d6,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt]
     cases zc:ble a2.tt ls
     . simp only [zc,ac,↓reduceIte];exact zx a2 e zj [] (by simpa using n) l zq ze h1
     . simp only [zc,↓reduceIte];exact zw a2 e zj [] (by simpa using n) l zq (Nat.ble_eq.mp zc) ze h1
   . right;rw [o] at h2;rw [o,z];exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using n) l ze h2
 intro h;rw [d6]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zn ws [] rfl h
 . simp only [h0,ac,↓reduceIte];have l:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a u =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [d6]
    by_cases zl:beq a.tt ls=true
    . simp only [zl,↓reduceIte];rw [d4,ad];simp only [i0,e1,d6,ao,ad] at h;rcases h with h1 | h2
      . left;exact zm a [] u [] rfl h1
      . right;have xd:a7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xe:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zy:lor 0 a.s1=a7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zv:a.tt ∉ u.map J.tt:=(List.nodup_cons.mp zz).1
        have ze:∀ x ∈ u,x.tt≠ls:=fun x hx he =>
         zv (List.mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp zl).symm⟩)
        rw [zy] at h2;rw [<- xd,<- xe];exact zu u [a] rfl l ze h2
    . simp only [zl,ac,↓reduceIte];exact zr (a::u) [] rfl l h
abbrev f0 (guard:ℕ) (isOr:Bool) (a b:J):J :=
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
noncomputable abbrev y3 (o m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j k h:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (lor (lor (a7 j) (a7 k)) (a7 h)) fun l =>
    d9 (lor l zs1) fun n =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     c0 (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) f)) (beq n m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) f)) (B5 m60 zs0 zs1 za0 a j k (e2 h))) (v0 m60 l zs0 za0 a.s0 a.a0)) (beq (land pza e) e)) (beq (lor n a.s1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) f)) (B5 m60 zs0 zs1 za0 b j k (e2 h))) (v0 m60 l zs0 za0 b.s0 b.a0)) (beq (land pzb e) e)) (beq (lor n b.s1) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzab (nw::a::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzab (nw::a::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 o tt ws) f)) (beq (land pzab e) e)) (beq (lor (b5 ws) zs0) m60)) (beq (lor (b5 ws) zs1) m60)))))
   (beq (land pz0 e) e)
noncomputable abbrev y2 (n m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j l h:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (land zlo zs1) fun zs0 =>
    d9 (lor (lor (lor (b5 j) (b5 l)) (b5 h)) zs0) fun base0 =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     c0 (d9 (lor (lor (a7 j) (a7 l)) (a7 h)) fun k=>Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 n tt ws) f)) (J0 m60 zs0 zs1 za0 j l (e2 h))) (c0 (beq (lor k zs0) m60) (beq (lor k za0) m60))) (beq (lor k zs1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 n tt ws) f)) (beq (land pza e) e)) (beq (lor base0 a.s0) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e7 (e2 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 n tt ws) f)) (beq (land pzb e) e)) (beq (lor base0 b.s0) m60))))
   (beq (land pz0 e) e)
noncomputable abbrev y4 (p m60 e l sz pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (n o j:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (lor (lor (lor (a7 n) (a7 o)) (a7 j)) zs1) fun i =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->List J->Bool):Bool :=
      Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 o (e7 (e2 j)) fun m=>d7 n m fun r=>k nw r) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 o (e7 (e2 j)) fun m=>d7 n m fun r=>k nw r) f) (Bool.rec (motive:=fun _=>Bool) (j6 tt ws) (j7 p tt ws) f)
     c0 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (beq i m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e)) (beq (lor i a.s1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e)) (beq (lor i b.s1) m60))
      (d9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Bool.rec (motive:=fun _=>Bool) (h tt pzab (nw::a::b::r)) (Bool.rec (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (q2 m60 (nw::a::b::r))) (beq (Nat.succ (Nat.succ sz)) l)) (beq (land pzab e) e)))))
   (beq (land pz0 e) e)
theorem Uc (o m60 f e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (zc:Nat.succ sz=e) :
  F9 o m60 f (shiftRight f 5) (b5 ws) ls pz m ws (e2 ws)=true ->
   (i0 o m60 f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have x:ble sz e=true:=Nat.ble_eq.mpr (by omega);have v:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z1:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have z0:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zc;have z:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have t:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y3 o m60 f pz m ws n a b j k i=true ->
   (j1 o m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a7 j) (a7 k)) (g3 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i q l h
  cases n <;> (
   simp only [y3,ac,↓reduceIte] at l h;rw [a6] at h;obtain ⟨zd,h⟩:=f6 h;rw [a6,a6,a6,a6,a6,d4,d4,d4,ad,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,l,zd,ag,y,x,v,z1,z0,z,
    ah,ai,aj,ak,al,an,
    k4,ao,j9,k0,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1;simp only [k4] at hb;rw [a6,a6] at h1
     (first | unfold g4 at h1 | unfold g5 at h1)
     simp only [a6,j5,i6] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f6 h2;simp only [k4] at hb;rw [a6] at h2;obtain ⟨zb,h2⟩:=f6 h2;rw [a6,a6] at h2;obtain ⟨r,h2⟩:=f6 h2;simp only [k4] at r;obtain ⟨p,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
     (first | unfold g4 at h2 | unfold g5 at h2);simp only [a6,j5,i6] at h2
     simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad]
     first
     | (have hd:=x5 m60 (f0 f false a b) a j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at p)
     | (have hd:=x5 m60 (f0 f true a b) a j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at p)
     left;left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨zb,hb⟩,r⟩,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f6 h3;simp only [k4] at hb;rw [a6] at h3;obtain ⟨za,h3⟩:=f6 h3;rw [a6,a6] at h3;obtain ⟨r,h3⟩:=f6 h3;simp only [k4] at r;obtain ⟨p,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
     (first | unfold g4 at h3 | unfold g5 at h3);simp only [a6,j5,i6] at h3
     simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad]
     first
     | (have hd:=x5 m60 (f0 f false a b) b j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at p)
     | (have hd:=x5 m60 (f0 f true a b) b j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at p)
     left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨za,hb⟩,r⟩,ae.mpr ⟨p,h3⟩⟩
   . obtain ⟨_,h4⟩:=f6 h4;rw [a6] at h4;obtain ⟨z2,h4⟩:=f6 h4;rw [a6] at h4;obtain ⟨u,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4;rw [a6] at h4;(first | unfold g4 at h4 | unfold g5 at h4);simp only [a6,j5,i6] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad]
     first
     | (have hc:=(I3 (f0 f false a b) a b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     | (have hc:=(I3 (f0 f true a b) a b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     right;exact ae.mpr ⟨u,ae.mpr ⟨z2,h4⟩⟩)
 unfold F9
 exact R0 o m60 f e sz ls pz m ws _ _
  (fun a b j k i q l h=>t false a b j k i q l (by simpa only [y3,a6,ac,↓reduceIte] using h))
  (fun a b j k i q l h=>t true a b j k i q l (by simpa only [y3,a6,↓reduceIte] using h))
theorem Ub (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) :
  F8 o m60 f (shiftRight f 5) ls pz m ws (e2 ws)=true ->
   (i0 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have x:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have v:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z0:beq e e=true:=Nat.beq_eq.mpr rfl;have z:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y2 o m60 f pz m ws n a b j k i=true ->
   (j1 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a7 j) (a7 k)) (g3 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [y2,ac,↓reduceIte] at l h;rw [a6] at h;obtain ⟨za,h⟩:=f6 h;rw [a6,a6,a6,a6,a6,d4,d4,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,l,za,ag,y,x,v,z0,z,
    ah,ai,aj,ak,al,an,
    k4,ao,List.any_nil,j9,k0,ad]
   rcases h with h1 | h2 | h3
   . rw [a6] at h1;obtain ⟨hb,h1⟩:=f6 h1;simp only [k4] at hb;rw [a6] at h1;obtain ⟨t,h1⟩:=f6 h1;simp only [k4] at t;obtain ⟨u,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1
     (first | unfold g4 at h1 | unfold g5 at h1);simp only [a6,j5,i6] at h1
     simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false]
     first
     | (have hd:=I6 m60 (f0 f false a b) j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at u)
     | (have hd:=I6 m60 (f0 f true a b) j k (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [hd] at u)
     rw [d4] at t;left;left;exact ae.mpr ⟨ae.mpr ⟨hb,t⟩,ae.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f6 h2;rw [a6] at h2;obtain ⟨z2,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2;rw [a6] at h2;(first | unfold g4 at h2 | unfold g5 at h2);simp only [a6,j5,i6] at h2;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false]
     first
     | (have hc:=(x7 (f0 f false a b) a j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x7 (f0 f true a b) a j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact ae.mpr ⟨z2,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f6 h3;rw [a6] at h3;obtain ⟨z1,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3;rw [a6] at h3;(first | unfold g4 at h3 | unfold g5 at h3);simp only [a6,j5,i6] at h3;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false]
     first
     | (have hc:=(x7 (f0 f false a b) b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x7 (f0 f true a b) b j k i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [hc] at p)
     right;exact ae.mpr ⟨z1,ae.mpr ⟨p,h3⟩⟩)
 unfold F8
 exact R0 o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [y2,a6,ac,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [y2,a6,↓reduceIte] using h))
theorem Ud (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (hsz:Nat.succ sz < e) :
  G0 o m60 i (shiftRight i 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) m ws (e2 ws)=true ->
   (i0 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have u:ble sz e=true:=Nat.ble_eq.mpr (by omega);have t:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y4 o m60 i e sz pz m ws n a b k l f=true ->
   (j1 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (a7 k) (a7 l)) (g3 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [y4,ac,↓reduceIte] at j h;rw [a6] at h;obtain ⟨z1,h⟩:=f6 h;rw [a6,a6,a6,a6,d4,d4,d4,ad,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,j,z1,ag,v,u,t,y,x,
    ah,ai,aj,ak,al,an,
    k4,ao,j9,k0,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1;simp only [k4] at hb;rw [a6,a6] at h1;(first | unfold g4 at h1 | unfold g5 at h1);simp only [a6,j5,i6] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f6 h2;simp only [k4] at hb;rw [a6] at h2;obtain ⟨z0,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2;rw [a6,a6] at h2;(first | unfold g4 at h2 | unfold g5 at h2);simp only [a6,j5,i6] at h2;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];left;left;right;exact ae.mpr ⟨ae.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f6 h3;simp only [k4] at hb;rw [a6] at h3;obtain ⟨z,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3;rw [a6,a6] at h3;(first | unfold g4 at h3 | unfold g5 at h3);simp only [a6,j5,i6] at h3;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];left;right;exact ae.mpr ⟨ae.mpr ⟨z,hb⟩,h3⟩
   . rw [a6] at h4;obtain ⟨r,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4;rw [a6,a6] at h4;(first | unfold g4 at h4 | unfold g5 at h4);simp only [a6,j5,i6] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j9,k0,ad];right;rw [af];refine ⟨r,?_⟩
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f6 h4;exact ae.mpr ⟨z2,h4⟩)
 unfold G0
 exact R0 o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [y4,a6,ac,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [y4,a6,↓reduceIte] using h))
theorem Tr (i target m m60 f k2:ℕ) (p:Bool×g6) :
  i9 i target m m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (s5 target p.2.ws||(m0 i m60 f (Nat.succ (Nat.succ k2)) p).any
    (fun q=>i9 i target m m60 f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold i9 m0;simp only [s,ac,↓reduceIte,ah,ak,I8];unfold J9;simp only [a6,d4,K1,l7,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f6 e;obtain ⟨o,e⟩:=f6 e;simp only [o,↓reduceIte,List.any_map,Function.comp_def]
     cases n:beq (f8 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [n] at e
       have x:f8 p.2.ws <= Nat.succ (Nat.succ (Nat.succ k2)):=by
        have h1:=Nat.ble_eq.mp r
        have hne:f8 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at n;cases n
        omega
       rw [Bm i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [Nat.beq_eq.mp n];rw [I9 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i9 m0;simp only [s,↓reduceIte,ag,al,I8];unfold K2;simp only [a6,d4,K1,Cd,l7,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f6 e;have hle_all:f8 p.2.ws <= Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=Nat.ble_eq.mp r
     cases j:beq (f8 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [j] at e;simp only [j,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad]
       have hneT:f8 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at j;cases j
       cases l:beq (f8 p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2)))
       . rw [l] at e
         have hne0:f8 p.2.ws≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at l;cases l
         cases k:beq (Nat.succ (f8 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2)))
         . rw [k] at e;rw [ad] at e
           have hne1:Nat.succ (f8 p.2.ws)≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at k;cases k
           have v:Nat.succ (f8 p.2.ws) < Nat.succ (Nat.succ (Nat.succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Ud i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact R1 i m60 f (b8 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [ad] at e;have t:Nat.succ (f8 p.2.ws)=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp k;rcases e with hb | hu
           . left;exact Uc i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [l7] using hb)
           . right;exact R1 i m60 f (b8 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [ad] at e;have u:f8 p.2.ws=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp l;rcases e with hb | hu
         . left;rw [u];exact Ub i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (Nat.succ (f8 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))):=by
            cases y:ble (Nat.succ (f8 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp y;omega
           exact R1 i m60 f (b8 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=f6 e;simp only [j,o,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp j];rw [I9 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem Ao (f target i m60 e k2:ℕ) (ps:List (Bool×g6))
  (k:ps.all (fun p=>!s5 target p.2.ws)=true)
  (j:(ps.flatMap (m0 f m60 e (Nat.succ (Nat.succ k2)))).all
   (fun q=>!i9 f target i m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i9 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:s5 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:i9 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Tr f target i m60 e k2 p h;rw [hg,al,List.any_eq_true] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (m0 f m60 e (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
theorem x4 (h target f m60 e k2:ℕ) (rs:List g6)
  (j:rs.all (fun s=>!s5 target s.ws)=true)
  (i:(rs.flatMap (fun s=>m0 h m60 e (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!i9 h target f m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i9 h target f m60 e (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Ao h target f m60 e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def e6 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def u9 (m60 e f k:ℕ) (l:List J):Bool :=
 !l.isEmpty&&ble l.length (k+1) &&
 beq (land (Nat.sub f (e6 l)) e) e &&
 beq (b8 (!beq l.length (k+1)) l) m60 &&
 (if beq l.length k then q2 m60 l else true)
end FastEval
section Soundness
def F4 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b6 x l <= 1/\(b6 x l=1->P l)
structure d0 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q5 pairs w.tt
 hhi:w.hi=q4 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:F4 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:F4 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m2 lanes.length^^^w.c
lemma p5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) :
  F4 w.c lanes.length (fun l=>e8 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r3 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,p8];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=S3 i f;refine ⟨h1,fun he=>(r8 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma l5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,Nat.testBit_xor,p7,p6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,p7,p6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma t8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,ap,Nat.testBit_xor,p7,p6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Ss {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply ar;intro r;simp only [aq,Nat.testBit_xor,ap]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Ux {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d0 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m2 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Ut]
 . rw [ha.hhi,hb.hhi,Uk]
 . refine ⟨r3 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [p8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=S3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q6];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r7 ha.hb.1,fun l hl=>?_⟩;rw [u0];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=K0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q6,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Vy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d0 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m2 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [r4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Vw]
 . rw [ha.hhi,hb.hhi,Uz]
 . refine ⟨r7 ha.ha.1,fun l hl=>?_⟩;rw [u0];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=K0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r3 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [p8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=S3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r4];rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,x9 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Uy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d0 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d0 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ar;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [ap,Nat.testBit_xor] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Uu (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,Ul (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply ar;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply ar;intro r;simp only [ap,Nat.testBit_xor,au,p7,p6]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply ar;intro r;simp only [Nat.testBit_xor]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E9 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E9 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Tg {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z:∀ p ∈ lanes,p.1≠0)
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b)
  (m:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 <= b6 pz l)
  (u:∀ l < lanes.length,b6 pz l <= 62)
  (q:Bool) :
  (if q then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if q then a.a&&&b.a else a.a|||b.a)|||(if q then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d0 M pairs lanes w->∀ l < lanes.length,¬(b6 w.a l=1/\b6 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z0:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z _ z0 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Bp (Bg _) (p5 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Bp (Bg _) (p5 hb).1;have v:a.c < 64^lanes.length:=(p5 ha).1;have hbc_lt:b.c < 64^lanes.length:=(p5 hb).1
 have j:=P4 lanes.length pz (a.c&&&b.c) m (r7 v) (fun l hl=>by
  rw [u0];have:=u l hl;have:=((p5 ha).2 l hl).1;have:=((p5 hb).2 l hl).1;have:=(K0 (by omega:b6 a.c l <= 1) (by omega:b6 b.c l <= 1)).1;omega)
 cases q <;> simp only [↓reduceIte,ac,i2,g9]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=r3 (r7 ha.ha.1) (r7 hb.ha.1);have k:zc < 64^lanes.length:=r3 (r3 ha.ha.1 hb.ha.1) (r7 ha.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Sv h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,J5,I2 _ _ hl,p8]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,J5,I2 _ _ hl,p8]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,p8]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,p8]
    simpa [d,zc,p8,u0,s,r,y,x] using t
   have i:=k6 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k6 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Az lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=r3 (r7 ha.hb.1) (r7 hb.hb.1);have k:zc < 64^lanes.length:=r3 (r7 ha.ha.1) (r3 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Tc h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,J5,I2 _ _ hl,p8]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,J5,I2 _ _ hl,p8]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,p8]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,p8]
    simpa [d,zc,p8,u0,s,r,y,x] using t
   have i:=k6 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k6 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Az lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Ra {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b6 (a.c&&&b.c) l <= b6 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,ac,u0,p8]
 . exact Rp h1 h2 h3 h4
 . exact Rz h1 h2 h3 h4
lemma Uh (M p q a b z:ℕ) (hz:z ∈ e3 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Uw (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ e9 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [e9,Finset.mem_filter,Finset.mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma C0 (M p q a b z:ℕ) (hz:z ∈ e3 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ty (M p q a b z:ℕ) (hz:z ∈ e3 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma B4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (i:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs (ws.map J.tt).toFinset) :
  b8 true ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k7,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have e:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=Qs (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (Uh M pairs[r].1 pairs[r].2) (Uw M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l6 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e1 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s1.testBit r=true at f;rw [l6 (i w hw)] at f;simp [hr] at f
lemma P9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target 0 zs (ws.map J.tt).toFinset) :
  b8 false ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k7,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have i:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Qt (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (C0 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l5 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at e;rw [l5 (f w hw)] at e;simp [hr] at e
lemma z9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  b8 false ws=2^pairs.length - 1:=by
 have e:=m8 h;rw [List.toFinset_card_of_nodup m,List.length_map,hc] at e;have i:zs.length=k:=by omega
 apply ar;intro r;rw [k7,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have l:=hp _ (List.getElem_mem hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=P8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (C0 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup m,List.length_map,hc,i])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l5 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at f;rw [l5 (j w hw)] at f;simp [hr] at f
theorem P1 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i1 (e3 M) (e9 M) target nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm);have l:=m8 t;rw [Finset.card_insert_of_notMem q] at l;have hs':s=insert a (insert b e):=by rw [hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw [hs'] at hc;simp only [List.length_cons] at hc;rcases m with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=Finset.card_insert_le b e;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc;have:=Finset.card_insert_le a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem q];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=P8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (C0 M pairs[r].1 pairs[r].2) t k
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases C0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases C0 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases Ty M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [v,hw],z1⟩
        . have i:R' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',i.trans (fun u hu=>hs' ▸ by simp [hu]),f.trans (fun u hu=>hs' ▸ by simp [hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ Finset.mem_union_right _ hm);have l:=m8 t;rw [Finset.card_insert_of_notMem q] at l;have hs':s=insert a e:=by rw [hs];ext x;simp
    have j:a ∉ e:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have zk:s.card=e.card+1:=by rw [hs',Finset.card_insert_of_notMem j]
    have k:(insert z e).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem q];simp only [List.length_cons] at hc;omega
    have zi:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have o:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=P8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (C0 M pairs[r].1 pairs[r].2) t k
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩;rw [zi,Nat.testBit_xor,Nat.testBit_xor,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma Au {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List J) (h:∀ w ∈ ws,d0 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  q2 (2^pairs.length - 1) ws=true:=by
 rw [R5,af]
 set m60:=2^pairs.length - 1
 set once:=m60^^^f7 ws
 have y:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z0:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have l:=e.2;rw [l5 (h w hw)] at l
  split_ifs at l with hr
  rw [af,Bool.not_eq_true'] at l;have j:w.s1.testBit r=true:=by rw [l6 (h w hw)];simp [hr,l.1,l.2]
  have k:(f7 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,au,hr,decide_true] at ho
   cases hd:(f7 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=I5 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=I5 ws r k w hw w' hw' j hw'_s1;rw [<- p,l.1] at f;cases f
 have x:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z0:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have m:=e.2;rw [t8 (h w hw)] at m
  split_ifs at m with hr
  rw [af,Bool.not_eq_true'] at m;have j:w.s1.testBit r=true:=by rw [l6 (h w hw)];simp [hr,m.1,m.2]
  have k:(f7 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,au,hr,decide_true] at ho
   cases hd:(f7 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=I5 ws r k w hw w' hw' j hw'_s1;rw [<- p,m.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=I5 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw;unfold C4;rw [ad]
   by_cases h1:land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp q (y w hw h1) (x w hw h2)
 . rw [Nat.beq_eq];apply ar;intro r;rw [Sd,au]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true];rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_left.mp q hu (x w hw o))
       unfold w4;simp only [s,↓reduceIte]
       by_cases t:beq (land once w.s0) 0=true
       . simp only [t,↓reduceIte];rw [l6 (h w hw)];simp [hr,f,i]
       . simp only [t,ac,↓reduceIte];rw [l5 (h w hw)];simp [hr,f,i]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w4;simp only [t,↓reduceIte]
       by_cases s:beq (land once w.a0) 0=true
       . simp only [s,↓reduceIte];rw [l6 (h w hw)];simp [hr,f,i]
       . simp only [s,ac,↓reduceIte];rw [t8 (h w hw)];simp [hr,f,i]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(w4 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=List.any_eq_true.mp ha;unfold w4 at n
       split_ifs at n
       . rw [l6 (h w hw)] at n;simp [hr] at n
       . rw [t8 (h w hw)] at n;simp [hr] at n
       . rw [l5 (h w hw)] at n;simp [hr] at n
lemma P5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (l:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  q2 (2^pairs.length - 1) ws=true:=by
 have f:=m8 h;rw [List.toFinset_card_of_nodup l,List.length_map,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=z9 hp l j h (Nat.le_refl _) (by omega);refine Au ws j (ws.map J.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [k7,au] at i;simp only [hr,decide_true,List.any_eq_true] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [l5 (j w hw)] at e;simp only [hr,↓reduceDIte,af,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    P1 hp zs nu (ws.map J.tt).toFinset h (by rw [List.toFinset_card_of_nodup l,List.length_map,hc,o])
   exact Au ws j R S hR hS m p
lemma Se {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:J} {r:List J} (z:((nw::r).map J.tt).Nodup)
  (q:∀ w ∈ nw::r,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (beq (lor (b8 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (b8 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=m8 h;rw [List.toFinset_card_of_nodup z,List.length_map,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=z9 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [k7,au] at p;simp only [hi,decide_true,List.any_eq_true] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [l5 (q w hw)] at n;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at n;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact P1 hp zs nu _ h (by rw [List.toFinset_card_of_nodup z,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length <= i->(b8 true r).testBit i=false:=fun i hi=>by
  rw [k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l6 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [ad,Nat.beq_eq,Nat.beq_eq]
 by_cases t:nw.tt ∈ R
 . left;apply ar;intro i;rw [g9,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [l5 e];simp [hi,m,l]
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp z0 t)
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [l5 e];simp [hi]
 . right;apply ar;intro i;rw [g9,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [t8 e];simp [hi,m,l]
       . left;rw [k7,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [t8 e];simp [hi]
lemma Bi {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:J} {r:List J} (z1:((nw::kw::r).map J.tt).Nodup)
  (t:∀ w ∈ nw::kw::r,d0 M pairs lanes w)
  (h:i1 (e3 M) (e9 M) target nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  v0 (2^pairs.length - 1) (b8 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=m8 h;rw [List.toFinset_card_of_nodup z1,List.length_map,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=z9 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [k7,au] at v;simp only [hi,decide_true,List.any_eq_true] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [l5 (t w hw)] at m;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at m;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact P1 hp zs nu _ h (by rw [List.toFinset_card_of_nodup z1,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length <= i->(b8 true r).testBit i=false:=fun i hi=>by
  rw [k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l6 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (b8 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply ar;intro i;rw [g9,g9,aq,aq,au]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,ad];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte,ac];rw [l5 e];simp [hi,p,o]
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte,ac];rw [l5 f];simp [hi,p,o]
        . left;left;rw [k7,List.any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l6 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,ac];rw [t8 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,ac];rw [t8 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [k7,List.any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l6 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (Nat.le_of_not_lt hi),al]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,ac]
    . rw [t8 e,t8 f];simp [hi]
    . rw [t8 e,l5 f];simp [hi]
    . rw [l5 e,t8 f];simp [hi]
    . rw [l5 e,l5 f];simp [hi]
 unfold v0;simp only [a6,d4,ad,Nat.beq_eq]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>Finset.disjoint_left.mp l z) (by simp) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>Finset.disjoint_left.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma Q0 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (k:(ws.map J.tt).Nodup)
  (h:i1 (e3 M) (e9 M) target nb.toNat zs (ws.map J.tt).toFinset) (t:zs.length <= 1) :
  t1 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=I4 k h;simp [t1,d4,ha]
 | cons z zs =>
  have q:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at t;omega);subst q
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,v,rfl,hz⟩,j,hs,rfl⟩,f⟩ |
            ⟨o,⟨A,e,⟨a,rfl,hz⟩,j,hs,rfl⟩,f⟩⟩
  . change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ Finset.mem_union_right _ hm)
    have n:e=∅:=by
     have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have p:ws.length=2:=by
     rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup k,hs',Finset.card_pair v]
    match ws,p,hs' with
    | [x,y],_,hs' =>
     have i:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have r:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy;have s:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp k).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) s | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases r with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [t1,d4,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [t1,d4,ad,Nat.beq_eq,i2];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [t1,d4,ad,Nat.beq_eq,g9];right;rw [h1,h2,Nat.or_comm,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ Finset.mem_union_right _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=I4 k hs';simp only [e9,Finset.mem_filter,Finset.mem_singleton] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [t1,d4,hx,u]
lemma Bb {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (xd:(ws.map J.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:target≠0) (xa:target≠M)
  (h:i1 (e3 M) (e9 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length <= 2) :
  w6 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,aq,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length <= 1
 . have zu:=Q0 xd h h1
   cases ws with
   | nil=>simp [t1] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [w6,t1] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [t1,d4,ad,Nat.beq_eq] at zu;simp only [w6,a6,d4,ad,Nat.beq_eq];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [t1] at zu
 . have zw:zs.length=2:=by omega
   have zc:=m8 h;rw [List.toFinset_card_of_nodup xd,List.length_map,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have xv:∃ isU1 isU2 s1 g8,
      isU1.toNat+isU2.toNat <= nb.toNat /\
      p9 (e3 M) (e9 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      p9 (e3 M) (e9 M) isU2 s1 z2 g8/\g8={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨g8,⟨zh,zb⟩ | ⟨xu,zh,zb⟩⟩⟩ | ⟨xw,hs1,⟨g8,⟨zh,zb⟩ | ⟨xu,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,g8,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,g8,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,g8,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,g8,by cases nb <;> simp at xw xu,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,g8,zf,⟨A1,rest1,s,xk,hs0,rfl⟩,⟨A2,zp,o,xj,hs1,rfl⟩,zb⟩:=xv;have xr:z2 ∉ zp:=fun hm=>xj (hs1 ▸ Finset.mem_union_right _ hm)
    have xt:zp=∅:=by
     have hc:=congrArg Finset.card zb;rw [Finset.card_insert_of_notMem xr,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xt;have hz2g:z2=target:=Finset.singleton_injective (by simpa using zb);subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have zj:z1 ∉ rest1:=fun hm=>xk (hs0 ▸ Finset.mem_union_right _ hm)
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
      rcases s with ⟨a,rfl,za⟩;have xs:x.tt=a:=(Finset.mem_singleton.mp (zm ▸ Finset.mem_union_left _ (by simp))).symm;have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
      have zt:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=zm ▸ Finset.mem_union_right _ hu;simpa [xs] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,z,rfl,l⟩;have zq:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 zt;have hu:u=z1\/u=a:=by simpa using zq (by simp)
       have hv:v=z1\/v=a:=by simpa using zq (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have z0:=j a (xs ▸ zr x (by simp));simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact xb (h.trans (e ▸ z0.1))
         . exact xa (h.trans (e ▸ z0.2))
       . rcases l.1 with h | h
         . exact xb (h.trans (Nat.and_comm _ _ ▸ e ▸ z0.1))
         . exact xa (h.trans (Nat.or_comm _ _ ▸ e ▸ z0.2))
      | true =>
       cases nb <;> simp at zf
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp xd).1
     have xh:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- xh] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      have xf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (Finset.mem_union_left _ (by simp));have hb:=i b (Finset.mem_union_left _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl zy | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have zl:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at za;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       obtain ⟨w,hw,zi⟩:=ze;simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l
       have zg:target=z1&&&w\/target=z1|||w:=by
        rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply ar;intro r;simp only [ap,aq];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [w6,a6,d4,ad,Nat.beq_eq,i2,g9];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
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
        rcases o with ⟨u,rfl,l⟩;have xi:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
        have zk:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp l).1;rw [<- xi] at h1;have:=congrArg (M^^^·) h1;simpa [<- Nat.xor_assoc] using this.symm
        simp only [w6,a6,d4,ad,Nat.beq_eq,i2,g9,q8];rcases zl with he | he
        . right;right;right;right;left;exact he.symm.trans zk
        . right;right;right;right;right;left;exact he.symm.trans zk
     | true =>
      cases nb with
      | false=>simp at zf
      | true =>
       cases isU2 with
       | true=>simp at zf
       | false =>
        rcases s with ⟨a,rfl,za⟩;rcases o with ⟨u,v,z,rfl,l⟩;have xp:a=x.tt\/a=y.tt:=i a (Finset.mem_union_left _ (by simp));have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
        have zd:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
        have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zd with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zi⟩:=ze;simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l
        have zg:target=z1&&&w\/target=z1|||w:=by
         rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [w6,a6,d4,ad,Nat.beq_eq,i2,g9,q8];rcases xp with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso;have z0:=j x.tt (zr x (by simp));rcases zg with h | h
          . exact xb (h.trans (e ▸ z0.1))
          . exact xa (h.trans (e ▸ z0.2))
        . rcases zg with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases zg with h | h
          . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (e ▸ h).symm
        . exfalso;have z0:=j y.tt (zr y (by simp));rcases zg with h | h
          . exact xb (h.trans (e ▸ z0.1))
          . exact xa (h.trans (e ▸ z0.2))
    | [x,y,w],_,_ =>
     have zv:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp xd;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have xg:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have zo:(A1 ∪ rest1).card=3:=by
      rw [<- xg,Finset.card_insert_of_notMem (by simp [zv.1,zv.2.1]),
        Finset.card_insert_of_notMem (by simp [zv.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩
      have zn:rest1.card <= 1:=by
       cases isU2
       . rcases o with ⟨u,v,z,rfl,_⟩;have xm:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
         rw [Finset.card_insert_of_notMem zj] at xm;omega
       . rcases o with ⟨u,rfl,_⟩;have xn:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem zj] at xn;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have xn:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [Finset.card_insert_of_notMem zj] at xn;have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zn:rest1.card=1:=by
        have xm:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
        rw [Finset.card_insert_of_notMem zj] at xm;omega
       obtain ⟨c,xl⟩:=Finset.card_eq_one.mp zn;subst xl
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have zx:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [xg];ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
       have xq:a≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at zo;have:=Finset.card_insert_le a {b};simp at this;omega
       have xo:b≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at zo;have:=Finset.card_insert_le a {b};simp at this;omega
       have xc:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl zy
         | exact absurd rfl xq
         | exact absurd rfl xo
         | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
         | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
         | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
       simp only [e3,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at za l
       have zg:target=z1&&&c\/target=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [w6,a6,d4,ad,Nat.beq_eq,i2,g9]
       have xe:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply ar;intro k;simp only [ap,aq];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases xc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases za.1 with rfl | rfl <;> rcases zg with h | h
       all_goals
        try (rw [Nat.and_comm y.tt x.tt] at h)
        try (rw [Nat.or_comm y.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt x.tt] at h)
        try (rw [Nat.or_comm w.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt y.tt] at h)
        try (rw [Nat.or_comm w.tt y.tt] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [<- h]
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def g2 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>b6 w.c l).sum
lemma Rh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d0 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g2 ws l <= ((ws.map J.tt).toFinset.filter (fun t=>e8 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g2]
 | cons w e ih =>
  have hnd':=List.nodup_cons.mp k;have f:=i w (by simp);have h:∀ x ∈ e,d0 M pairs lanes x:=fun x hx=>i x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(p5 f).2 l hl;simp only [g2,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>e8 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:e8 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem j];unfold g2 at iht;omega
  . have n:b6 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def q0 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b6 pz l <= 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu <= 1 /\
   k8 (e3 M_l) (e9 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,j0 M_l av (w.tt&&&M_l)) /\
   b6 pz l+lb_l+g2 ws l=32+u+k
lemma Rq {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J}
  (h:q0 avM_fn lanes k nu2 pz ws) (hle:nu1 <= nu2) :
  q0 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma E6 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (z1:(ws.map J.tt).Nodup) (x:∀ w ∈ ws,d0 M pairs lanes w)
  (j:q0 avM_fn lanes k nu pz ws)
  (z:i1 (e3 M) (e9 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length <= k) :
  pz&&&g1 lanes.length=g1 lanes.length:=by
 rw [x6 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j0 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=Ak e o n zs nu (ws.map J.tt).toFinset av z i;have f:=Bh q v
 have hge_lb:(lanes.getD l (0,0)).2 <= u+m:=by
  by_contra hlt
  exact z0 (J3 f (by omega) y)
 have hfc:=Rh z1 x hl;omega
lemma Rd {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List J} {a b:J} :
  ∀ (l1 acc:List J) (accCut:ℕ) (e:List J) (c:g6),
   (c ∈ j1 j m60 i d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor accCut (b8 d l1)) (g3 k (l1.reverse++acc) e) e false \/
    c ∈ j1 j m60 i d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor accCut (b8 d l1)) (g3 k (l1.reverse++acc) e) e true) ->
   c ∈ j2 j m60 i d f sz ls pz ws a (e1 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,j2,List.mem_append,List.reverse_nil,y6,g9,Nat.or_zero] at hc ⊢;rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,j2,List.mem_append];right;apply ih (y::acc) (lor accCut (e1 d y)) e c;simpa [List.reverse_cons,List.append_assoc,m3,g9,Nat.or_assoc] using hc
lemma Re {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (l1 e:List J) (c:g6),
   (c ∈ j1 i m60 h d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor (lor accCut (b8 d l0)) (b8 d l1)) (g3 (l0.reverse++acc) l1.reverse e) e false \/
    c ∈ j1 i m60 h d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor (lor accCut (b8 d l0)) (b8 d l1)) (g3 (l0.reverse++acc) l1.reverse e) e true) ->
   c ∈ i0 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [List.nil_append,i0,List.mem_append,List.reverse_nil,y6,g9,Nat.or_zero] at hc ⊢;left;exact Rd l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [List.cons_append,i0,List.mem_append];right;apply ih (y::acc) (lor accCut (e1 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,m3,g9,Nat.or_assoc] using hc
lemma Sj {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (e:List J) (c:g6),
   c ∈ B8 i m60 h f sz ls pz ws a (lor accCut (b8 false l0)) ((l0.reverse++acc).reverse++e) e ->
   c ∈ t4 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,t4,List.mem_append,List.reverse_nil,y6,g9,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,t4,List.mem_append];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [List.reverse_cons,List.append_assoc,m3,e1,g9,Nat.or_assoc] using hc
lemma Bq {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):g2 l1 l=g2 l2 l :=
 (hp.map _).sum_eq
lemma Qr {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (n:Bool)
  (m:d0 M pairs lanes a) (o:d0 M pairs lanes b)
  (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt)
  (za:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b))
  (zl:nw.tt ∈ e3 M a.tt b.tt)
  (y:ws.Perm (a::b::r))
  (zb:q0 avM_fn lanes (k+1) nu pz ws)
  (zh:∀ l < lanes.length,32 <= b6 pz l)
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
  q0 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b6 pz0 l <= 62 /\
   b6 pz0 l+b6 nw.c l=b6 pz l+b6 (a.c&&&b.c) l):=by
 have h:=p5 m;have i:=p5 o;have zj:a.c&&&b.c < 64^lanes.length:=r7 h.1
 have zk:nw.c < 64^lanes.length:=by
  rw [za];cases n <;> simp only [↓reduceIte,ac]
  . exact r3 (r3 m.ha.1 o.ha.1) (r7 m.hb.1)
  . exact r3 (r7 m.ha.1) (r3 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,b6 nw.c l <= 1:=by
  intro l hl;rw [za];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,ac,u0,p8]
  . exact So h1 h2 h3 h4
  . exact Su h1 h2 h3 h4
 have zd:∀ l < lanes.length,b6 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw [u0];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (K0 h1 h2).1
 have zi:=P4 lanes.length pz (a.c&&&b.c) zb.1 zj (fun l hl=>by
  have:=(zb.2 l hl).1;have:=zd l hl;omega)
 have p:=k6 lanes.length (pz+(a.c&&&b.c)) nw.c zi.1 zk (fun l hl=>by
  rw [zi.2 l hl];have:=zh l hl;have:=z l hl;omega)
 have zx:=Ra m o n
 have e:∀ l < lanes.length,b6 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= b6 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b6 ((pz+(a.c&&&b.c)) - nw.c) l+b6 nw.c l=b6 pz l+b6 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zi.2 l hl];have zr:=(zb.2 l hl).1;have h32:=zh l hl;have hcz:=z l hl;have hle_cz:b6 (a.c&&&b.c) l <= b6 nw.c l:=by rw [za];exact zx l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu <= 1 /\
    k8 (e3 M_l) (e9 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),j0 M_l av' (w.tt&&&M_l)) /\
    b6 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g2 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zo,z2,f,heq⟩:=zb.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have z1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:g2 ws l=b6 a.c l+b6 b.c l+g2 r l:=by
   rw [Bq y l];simp only [g2,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g2 (nw::r) l=b6 nw.c l+g2 r l:=by
   simp only [g2,List.map_cons,List.sum_cons]
  have ⟨_,_,zg⟩:=e l hl;have zu:=(h.2 l hl).1;have zt:=(i.2 l hl).1
  by_cases v:b6 a.c l=0/\b6 b.c l=0
  . rcases Ax av (f a s) (f b q) zl with z0 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zo,At z2,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact z0
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (z1 w zf)
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [u0,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zo,Av z2 ha' hb' hab' hz',?_,?_⟩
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
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [u0,v.1,v.2];rfl
        omega
  . have zn:b6 a.c l=1\/b6 b.c l=1:=by omega
    have z0:j0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zn with zq | zp
     . rcases (r8 _ _).mp ((h.2 l hl).2 zq) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h0];left;simp
         . rw [r4,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b q
         . rw [r4,h1,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (r8 _ _).mp ((i.2 l hl).2 zp) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h0];left;simp
         . rw [r4,h0,Nat.or_zero];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h1,Nat.and_assoc,Nat.and_self];exact f a s
         . rw [r4,h1,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,zo,z2,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
      . exact z0
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (z1 w zf)
    . have hrel:=(Sn zu zt).2 zn;rw [u0] at zg;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have zs:=k6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zs.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zp:=(i.2 l hl).1;rw [zs.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ze:g2 (nw::b::r) l=b6 b.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zc.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;rw [zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ze:g2 (nw::a::r) l=b6 a.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zm:=k6 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zc.1 i.1
    (fun l hl=>by rw [zc.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zm.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;have zp:=(i.2 l hl).1;rw [zm.2 l hl,zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ze:g2 (nw::a::b::r) l=b6 a.c l+b6 b.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
lemma Qw {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (v:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (z2:d0 M pairs lanes a)
  (z0:nw.tt=M^^^a.tt) (za:nw.c=a.c)
  (z:nw.tt ∈ e9 M a.tt)
  (t:ws.Perm (a::r))
  (n:q0 avM_fn lanes (k+1) 1 pz ws)
  (j:∀ l < lanes.length,32 <= b6 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  q0 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b6 pz0 l <= 62/\b6 pz0 l=b6 pz l - b6 a.c l):=by
 have h:=p5 z2
 have e:=k6 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 <= 1 /\
    k8 (e3 M_l) (e9 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),j0 M_l av' (w.tt&&&M_l)) /\
    b6 (pz - a.c) l+lb_l+g2 (nw::r) l=32+u'+k:=by
  intro l hl
  have z1:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,s,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=t.mem_iff.mpr (by simp);have q:∀ x ∈ r,x ∈ ws:=fun x hx=>t.mem_iff.mpr (by simp [hx])
  have hsum_ws:g2 ws l=b6 a.c l+g2 r l:=by
   rw [Bq t l];simp only [g2,List.map_cons,List.sum_cons]
  have hsum_nwr:g2 (nw::r) l=b6 a.c l+g2 r l:=by
   simp only [g2,List.map_cons,List.sum_cons,za]
  have hca1:=(h.2 l hl).1;have zc:=j l hl;rw [e.2 l hl]
  by_cases hca0:b6 a.c l=0
  . rcases Ay (v _ z1) av (f a m) z with o | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,At s,?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact o
      . rw [hwa];exact f a m
      . exact f w (q w y)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Aw s ha' hz',?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [hwa];rcases f a m with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases f w (q w y) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':b6 a.c l=1:=by omega
    have o:j0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z0,E9 (v _ z1)];rcases (r8 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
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
 . have zb:=k6 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have zc:=j l hl;have hca:=(h.2 l hl).1;rw [zb.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g2 (nw::a::r) l=b6 a.c l+g2 (nw::r) l:=by
    simp only [g2,List.map_cons,List.sum_cons];omega
   rw [e.2 l hl] at heq';omega
lemma Bj {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List J} {zlo zhi:ℕ}
  (e:∀ w ∈ ws,d0 M pairs lanes w)
  (hlo:∀ r,pairs.length <= r->zlo.testBit r=false)
  (hhi:∀ r,pairs.length <= r->zhi.testBit r=false)
  (h:lor (b5 ws) (land zlo (xor zlo zhi))=2^pairs.length - 1) :
  lor (b5 ws) (xor zlo zhi)=2^pairs.length - 1:=by
 apply ar;intro r;rw [g9,aq,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,ad];have hb:=congrArg (fun x=>x.testBit r) h;rw [g9,i2,aq,ap,au] at hb;simp only [hr,decide_true,ad,af] at hb;rcases hb with h1 | ⟨_,h2⟩
   . exact Or.inl h1
   . exact Or.inr h2
 . simp only [hr,decide_false]
   have h1:(b5 ws).testBit r=false:=by
    rw [l7,k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l5 (e w hw)];simp [hr]
   have h2:(xor zlo zhi).testBit r=false:=by
    rw [q8,Nat.testBit_xor,hlo r (Nat.le_of_not_lt hr),hhi r (Nat.le_of_not_lt hr)];rfl
   rw [h1,h2];rfl
theorem P7 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (allowKeep:Bool) (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (z:∀ w ∈ ws,d0 M pairs lanes w)
  (z2:sz <= f) (zc:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem e,
   ws=e.reverse++rem ->
   (t4 M (2^pairs.length - 1) i f sz ls pz ws rem e (b5 e)).any (fun s=>l s.ls s.pz s.ws)=true ->
    A5 M (2^pairs.length - 1) i (b5 ws) ls pz allowKeep l ws rem e=true:=by
 have v:ble sz f=true:=Nat.ble_eq.mpr z2;intro rem;induction rem with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro e u h;simp only [t4,ao,ad] at h;change c0 _ (A5 M (2^pairs.length - 1) i (b5 ws) ls pz allowKeep l ws m (a::e))=true;rw [d4,ad];rcases h with h1 | h2
  . left;unfold B8 at h1
    cases hp':y9 ls a.tt (xor M a.tt)
    . simp only [hp',ah,↓reduceIte,List.any_nil,ac] at h1
    cases hg':beq (land (Nat.sub pz a.c) i) i
    . simp only [hp',hg',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    cases hf':r5 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    simp only [hp',hg',hf',ag,ac,↓reduceIte,ao,j9,List.any_cons,List.any_nil,Bool.or_false,v,ai,<- zc,l7,ad] at h1;simp only [a6,d6,j5,d4,l7]
    have o:beq (lor (b8 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have y:a ∈ ws:=u ▸ by simp
     have n:=z a y
     have za:∀ r,pairs.length <= r->(b8 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [aq,k7,l6 n]
      have h1:ws.any (fun w=>(e1 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l5 (z w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (b8 false e) (b8 false m)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (b8 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx t;apply ar;intro r;rw [g9,au]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases t with rfl | t
         . rw [aq,au];simp [hr]
         . rw [<- g9,t,au];simp [hr]
        rw [<- hx] at q
        have p:b8 false ws|||a.s1=((b8 false e|||b8 false m)|||a.a0)|||a.s0:=by
         rw [u,y0,Q8,m3,<- Ss n];apply ar;intro j;simp only [aq,e1,d6]
         cases (b8 false e).testBit j <;> cases (b8 false m).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [p];exact q
      . simp only [hr,decide_false];exact za r (Nat.le_of_not_lt hr)
     apply Nat.beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ae.mp hd).1;exact k _ rfl (Or.inl (Nat.beq_eq.mp hb))
     . have hb:=(ae.mp (ae.mp hk).1).2;exact k _ rfl (Or.inr (Nat.beq_eq.mp hb))
    simp only [o,hp',hg',hf',↓reduceIte];rw [ad];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ae.mp hd;simp only [hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ae.mp hk;obtain ⟨h2',zb⟩:=ae.mp h1';obtain ⟨ha,z0⟩:=ae.mp h2';simp only [ha,z0,zb,hn,↓reduceIte]
  . right
    have z1:b5 (a::e)=lor (b5 e) a.s0:=by
     change a.s0|||b5 e=b5 e|||a.s0;exact Nat.or_comm _ _
    rw [<- z1] at h2;exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
theorem Sq {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List J->Bool) (ws:List J)
  (zi:(ws.map J.tt).Nodup) (z:∀ w ∈ ws,d0 M pairs lanes w) (zh:Nat.succ sz=e) :
  (i0 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   F9 M (2^pairs.length - 1) f (shiftRight f 5) (b5 ws) ls pz o ws (e2 ws)=true:=by
 have za:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have z2:ble sz e=true:=Nat.ble_eq.mpr (by omega);have z1:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have zd:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have zc:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zh;have zb:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j1 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (lor (a7 k) (a7 l)) (g3 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true /\
   y3 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:d0 M pairs lanes a:=z a (q ▸ by simp)
  have m:d0 M pairs lanes b:=z b (q ▸ by simp)
  cases p <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,za,z2,z1,zd,zc,zb,
    ah,ai,aj,ak,al,an,k4] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j6 (land a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j9,k0,ad] at h)
   | (
    cases j:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j7 M (lor a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j9,k0,ad] at h)
   refine ⟨j,?_⟩;simp only [y3,ac,↓reduceIte];rw [a6];apply g7 t;rw [a6,a6,a6,a6,a6,d4,d4,d4,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k4] at hb;apply g7 hb;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ae.mp h2;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zg,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k4] at hb;apply g7 hb;rw [a6];apply g7 zg;rw [a6,a6];simp only [<- k4] at v;apply g7 v
     first
     | (have hd:=x5 (2^pairs.length - 1) (f0 f false a b) a k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at u)
     | (have hd:=x5 (2^pairs.length - 1) (f0 f true a b) a k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at u)
     apply g7 u;apply g7 hf;(first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ae.mp h3;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zf,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k4] at hb;apply g7 hb;rw [a6];apply g7 zf;rw [a6,a6];simp only [<- k4] at v;apply g7 v
     first
     | (have hd:=x5 (2^pairs.length - 1) (f0 f false a b) b k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at u)
     | (have hd:=x5 (2^pairs.length - 1) (f0 f true a b) b k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at u)
     apply g7 u;apply g7 hf;(first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;right;obtain ⟨z0,h2'⟩:=ae.mp h4;obtain ⟨y,hn⟩:=ae.mp h2'
     first
     | (
      have hc:=(I3 (f0 f false a b) a b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b5 ws) (xor (land a.lo b.lo) (land a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Bj z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hlo,m.hlo,p7,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hhi,m.hhi,p6,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g7 ze)
     | (
      have hc:=(I3 (f0 f true a b) a b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b5 ws) (xor (lor a.lo b.lo) (lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Bj z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,aq,n.hlo,m.hlo,p7,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,aq,n.hhi,m.hhi,p6,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g7 ze)
     rw [a6];apply g7 y;rw [a6];apply g7 z0;apply g7 hf;rw [a6];(first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn)
 unfold F9
 exact P6 M (2^pairs.length - 1) f e sz ls pz o ws zi _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x false a b k l i q h;exact ⟨hp,by simpa only [y3,a6,ac,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x true a b k l i q h;exact ⟨hp,by simpa only [y3,a6,↓reduceIte] using hd⟩)
theorem Sp (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (zb:(ws.map J.tt).Nodup) :
  (i0 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   F8 m m60 f (shiftRight f 5) ls pz n ws (e2 ws)=true:=by
 have z:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have y:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have x:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z1:beq e e=true:=Nat.beq_eq.mpr rfl;have z0:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j1 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a7 k) (a7 l)) (g3 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   y2 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,z,y,x,z1,z0,
    ah,ai,aj,ak,al,an,k4] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j6 (land a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false] at h)
   | (
    cases j:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j7 m (lor a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j9,k0,ad,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [y2,ac,↓reduceIte];rw [a6];apply g7 p;rw [a6,a6,a6,a6,a6,d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=ae.mp h1;obtain ⟨hb,u⟩:=ae.mp h1';obtain ⟨v,hn⟩:=ae.mp h2';rw [a6];simp only [<- k4] at hb;apply g7 hb;rw [a6];simp only [<- k4] at u;rw [<- d4] at u;apply g7 u
     first
     | (have hd:=I6 m60 (f0 f false a b) k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at v)
     | (have hd:=I6 m60 (f0 f true a b) k l (e2 i);simp only [f0,ac,↓reduceIte,i6] at hd;rw [<- hd] at v)
     apply g7 v;apply g7 hf;(first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;left;obtain ⟨za,h2'⟩:=ae.mp h2;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x7 (f0 f false a b) a k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x7 (f0 f true a b) a k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g7 q;rw [a6];apply g7 za;apply g7 hf;rw [a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=ae.mp h3;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x7 (f0 f false a b) b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x7 (f0 f true a b) b k l i).symm;simp only [f0,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g7 q;rw [a6];apply g7 z2;apply g7 hf;rw [a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn)
 unfold F8
 exact P6 m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [y2,a6,ac,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [y2,a6,↓reduceIte] using hd⟩)
theorem Sr (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (z2:(ws.map J.tt).Nodup) (hsz:Nat.succ sz < e) :
  (i0 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   G0 k m60 f (shiftRight f 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) n ws (e2 ws)=true:=by
 have x:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have v:ble sz e=true:=Nat.ble_eq.mpr (by omega);have u:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (j1 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a7 l) (a7 m)) (g3 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   y4 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,x,v,u,z,y,
    ah,ai,aj,ak,al,an,k4] at h
   first
   | (
    cases i:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j6 (land a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j9,k0,ad] at h)
   | (
    cases i:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j7 k (lor a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j9,k0,ad] at h)
   refine ⟨i,?_⟩;simp only [y4,ac,↓reduceIte];rw [a6];apply g7 p;rw [a6,a6,a6,a6,d4,d4,d4,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k4] at hb;apply g7 hb;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ae.mp h2;obtain ⟨z1,hb⟩:=ae.mp h1';simp only [<- k4] at hb;apply g7 hb;rw [a6];apply g7 z1;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ae.mp h3;obtain ⟨z0,hb⟩:=ae.mp h1';simp only [<- k4] at hb;apply g7 hb;rw [a6];apply g7 z0;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=ae.mp h4;rw [a6];apply g7 t;apply g7 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,j5,i6]
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=ae.mp h2';exact g7 za hn)
 unfold G0
 exact P6 k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [y4,a6,ac,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [y4,a6,↓reduceIte] using hd⟩)
theorem Sm {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (m k:ℕ) (nb:Bool) (st0:g6)
  (p:(st0.ws.map J.tt).Nodup) (n:∀ w ∈ st0.ws,d0 M pairs lanes w)
  (s:st0.ws.length <= k+4) :
  (s5 target st0.ws||(m0 M (2^pairs.length - 1) (g1 lanes.length) (k+2) (nb,st0)).any
   (fun q=>i9 M target m (2^pairs.length - 1) (g1 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i9 M target m (2^pairs.length - 1) (g1 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))=true:=by
  rw [u6];exact Nat.ble_eq.mpr s
 cases nb
 . unfold i9 m0;simp only [ac,↓reduceIte,ah,ak,I8];unfold J9;simp only [a6,d4,d6,K1,l7,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases hc:beq (b8 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢
       cases l:beq (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [l,↓reduceIte,ac]
         have x:f8 st0.ws <= Nat.succ (k+2):=by
          rw [u6] at l ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at l;cases l
          omega
         rw [Bm M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws x];exact e
       . simp only [l,↓reduceIte];rw [Nat.beq_eq.mp l] at e;rw [I9 M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold i9 m0;simp only [↓reduceIte,ag,al,I8];unfold K2;simp only [a6,d4,d6,K1,Cd,l7,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases f:beq (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [f,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad] at e ⊢;have r:f8 st0.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at f;cases f
       rw [u6] at r
       cases j:beq (f8 st0.ws) (Nat.succ (k+2))
       . simp only [j,↓reduceIte,ac];have hne0:st0.ws.length≠k+3:=fun he=>by rw [u6,Nat.beq_eq.mpr he] at j;cases j
         cases i:beq (Nat.succ (f8 st0.ws)) (Nat.succ (k+2))
         . simp only [i,↓reduceIte,ac,ad];have hne1:Nat.succ st0.ws.length≠k+3:=fun he=>by rw [u6,Nat.beq_eq.mpr he] at i;cases i
           have v:Nat.succ (f8 st0.ws) < Nat.succ (k+2):=by rw [u6];omega
           rcases e with hb | hu
           . left;exact Sr M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws p v hb
           . right;rw [<- l7];exact P7 (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u6];omega) (Nat.ble_eq.mpr (by rw [u6];omega)).symm st0.ws [] rfl hu
         . simp only [i,↓reduceIte,ad];have t:Nat.succ (f8 st0.ws)=Nat.succ (k+2):=Nat.beq_eq.mp i;rcases e with hb | hu
           . left;rw [<- l7];exact Sq (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws p n t hb
           . right;rw [<- l7];exact P7 (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u6];omega) (Nat.ble_eq.mpr (by rw [u6];omega)).symm st0.ws [] rfl hu
       . simp only [j,↓reduceIte,ad];have u:f8 st0.ws=Nat.succ (k+2):=Nat.beq_eq.mp j;rcases e with hb | hu
         . left;rw [u] at hb;exact Sp M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws p hb
         . right
           have z:false=ble (Nat.succ (f8 st0.ws)) (Nat.succ (k+2)):=by
            cases y:ble (Nat.succ (f8 st0.ws)) (Nat.succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp y;omega
           rw [<- l7];exact P7 (g1 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz false _ st0.ws n (by omega) z st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (b8 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢;rw [Nat.beq_eq.mp f] at e;rw [I9 M (2^pairs.length - 1) (g1 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma Tj {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (xg:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (xz:(ws.map J.tt).Nodup) (xw:∀ w ∈ ws,d0 M pairs lanes w)
  (xq:q0 avM_fn lanes (k+3) nb.toNat pz ws)
  (yy:l8 (e3 M) (e9 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (uu:zs.length <= k+3) (vd:ws.map J.tt≠[target]) :
  ∃ (c:g6) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     b8 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ i0 M (2^pairs.length - 1) (g1 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i0 M (2^pairs.length - 1) (g1 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ t4 M (2^pairs.length - 1) (g1 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d0 M pairs lanes w) /\
    q0 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l8 (e3 M) (e9 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have ur:=m7 yy
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=I4 xz yy;exact absurd (by simp [hx]) vd
 | cons z zs' =>
  let m60:=2^pairs.length - 1;let gd:=g1 lanes.length
  have xo:∀ l < lanes.length,32 <= b6 pz l :=
   (x6 lanes.length pz xq.1).mp (E6 xg xz xw xq ur uu)
  have hle':zs'.length <= k+2:=by simp only [List.length_cons] at uu;omega
  have zt:∀ (nu_c:ℕ) (f:Finset ℕ) (zo:i1 (e3 M) (e9 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ y8 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zo chkT chkS cls cpz cws hnc q z1 hT hS;unfold y8;cases chkT
   . simp only [ac,↓reduceIte]
     cases chkS
     . simp
     . have hd:=P5 hp hnc q (z1 ▸ zo) hle' (hS rfl);simp [hd,m60]
   . have h0:=z9 hp hnc q (z1 ▸ zo) hle' (hT rfl);simp [h0,m60]
  rcases yy with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,ul,rfl,hz⟩,xt,xh,hs,rfl⟩,ze⟩ |
            ⟨va,⟨A,f,⟨a_tt,rfl,hz⟩,xt,xh,hs,rfl⟩,ze⟩⟩
  . have zo:=m7 ze;have xk:z ∉ f:=fun hm=>xh (hs ▸ Finset.mem_union_right _ hm);have xc:=m8 zo;rw [Finset.card_insert_of_notMem xk] at xc;have xv:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));have uk:b_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨wa,yi,rfl⟩:=List.mem_map.mp xv;obtain ⟨wb,yh,rfl⟩:=List.mem_map.mp uk;have un:wa≠wb:=fun he=>ul (congrArg J.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 o:List J},
      nu_out <= nb.toNat ->
      ws=l0++(a::(l1++(b::o))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ e3 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l8 (e3 M) (e9 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z f->b8 d cws=m60) ->
      ∃ c ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d0 M pairs lanes w) /\
        q0 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l8 (e3 M) (e9 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 o ug xb yu hz' yx zz uj;have m:=m7 zz;let r:=l0++l1++o
     have u:ws.Perm (a::b::r):=by
      rw [xb];have p1:(l0++(a::(l1++(b::o)))).Perm (a::(l0++(l1++(b::o)))):=List.perm_middle
      have p2:(l0++(l1++(b::o))).Perm (b::(l0++l1++o)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=o))
      exact p1.trans (p2.cons a)
     have xa:((a::b::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp xz;have xf:a.tt ∉ r.map J.tt:=fun hm=>(List.nodup_cons.mp xa).1 (List.mem_cons_of_mem _ hm);have yf:b.tt ∉ r.map J.tt:=(List.nodup_cons.mp (List.nodup_cons.mp xa).2).1;have zx:(r.map J.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp xa).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp xa).1 (by simp [he]);have ud:ws.length=r.length+2:=by simpa using u.length_eq
     have z0:d0 M pairs lanes a:=xw a (u.mem_iff.mpr (by simp));have zw:d0 M pairs lanes b:=xw b (u.mem_iff.mpr (by simp));have zv:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>xw w (u.mem_iff.mpr (by simp [hw]));have t:=Finset.mem_filter.mp hz'
     have ui:r5 M z ws=true :=
      Bo t.2.1 t.2.2 (fun hm=>xh (List.mem_toFinset.mpr hm))
     have uf:h7 ls a.tt b.tt z=true:=Uv ls a.tt b.tt z yx
     have up:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at t;rcases t.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zn⟩:=up;let zlo:=if e then a.lo|||b.lo else a.lo&&&b.lo;let zhi:=if e then a.hi|||b.hi else a.hi&&&b.hi;let zs1:=zlo^^^zhi;let zs0:=zlo&&&zs1;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let za0:=zs1^^^zs0;let znc:=m2 lanes.length^^^zc;let nw:J:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have zk:d0 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,ac] at zn zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst zn;exact Ux z0 zw
      . subst zn;exact Vy z0 zw
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
       rw [<- ye,<- yu]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xf (h ▸ hv);have h2:v≠b.tt:=fun h=>yf (h ▸ hv);rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);let keepB:Bool:=decide (b.tt ∈ f);let pz0:=(pz+(a.c&&&b.c)) - nw.c;have ya:=Qr (nw:=nw) e z0 zw zn rfl hz' u (Rq xq ug) xo keepA keepB;have zf:=ya.1;have zg:=ya.2.1
     have yg:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,d0 M pairs lanes w) /\
       (cws.map J.tt).toFinset=insert z f/\cws.length <= k+3:=by
      have zu:z ∉ r.map J.tt:=fun hm=>xk (zp z |>.mp hm).1;have xr:z≠a.tt:=fun he=>xh (yu ▸ by simp [he])
      have yr:z≠b.tt:=fun he=>xh (yu ▸ by simp [he])
      cases zr:keepA <;> cases ym:keepB
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using ym
        have s:((nw::r).map J.tt).Nodup:=List.nodup_cons.mpr ⟨zu,zx⟩
        have zi:((nw::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have n:(nw::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem xk];omega
        exact ⟨nw::r,pz0,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;exact zv w hw,zi,n⟩
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using ym
        have s:((nw::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,yr,zu],List.nodup_cons.mpr ⟨yf,zx⟩⟩
        have zi:((nw::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have n:(nw::b::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem xk];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using ym
        have s:((nw::a::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xr,zu],List.nodup_cons.mpr ⟨xf,zx⟩⟩
        have zi:((nw::a::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have n:(nw::a::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem xk];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using ym
        have s:((nw::a::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xr,yr,zu],List.nodup_cons.mpr ⟨by simp [hab',xf],List.nodup_cons.mpr ⟨yf,zx⟩⟩⟩
        have zi:((nw::a::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have n:(nw::a::b::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem xk];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
     obtain ⟨cws,cpz,zm,zj,hnc,q,z1,n⟩:=yg;have hstep_inv':q0 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zm,zj];exact zf
     have y:cpz&&&gd=gd:=E6 xg hnc q hstep_inv' (z1 ▸ m) hle'
     have xm:pz0&&&gd=gd:=by
      rw [x6 lanes.length pz0 zg];intro l hl;have yk:=(x6 lanes.length cpz hstep_inv'.1).mp y l hl
      have hsub_le:b6 cpz l <= b6 pz0 l:=by
       rw [zj];have zl:=p5 z0;have xj:=p5 zw
       have um:∀ j < lanes.length,31 <= b6 pz0 j:=by
        intro j hj;have hq:b6 pz0 j+b6 nw.c j=b6 pz j+b6 (a.c&&&b.c) j:=(ya.2.2 j hj).2;have:=xo j hj;have:=(p5 zk).2 j hj |>.1;omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(k6 lanes.length pz0 b.c zg xj.1 (fun j hj=>by
          have:=um j hj;have:=(xj.2 j hj).1;omega)).2 l hl];omega
       . rw [(k6 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=um j hj;have:=(zl.2 j hj).1;omega)).2 l hl];omega
       . have yv:=k6 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=um j hj;have:=(zl.2 j hj).1;omega)
         have uz:=k6 lanes.length (pz0 - a.c) b.c yv.1 xj.1 (fun j hj=>by
          rw [yv.2 j hj];have:=um j hj;have:=(zl.2 j hj).1;have:=(xj.2 j hj).1;omega)
         rw [uz.2 l hl,yv.2 l hl];omega
      omega
     have u2:b8 d cws=m60:=uj cws hnc q z1
     have zq:lor (lor (lor 0 (b8 d l0)) (b8 d l1)) (b8 d o)=b8 d r:=by
      simp [r,y0,Nat.or_assoc]
     have uo:⟨z,cpz,cws⟩ ∈ j1 M m60 gd d (k+3) ws.length ls pz ws a b (e1 d a) (e1 d b)
       (lor (lor 0 (b8 d l0)) (b8 d l1)) r o e:=by
      unfold j1
      have hpor':h7 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simpa [i2,g9,<- zn] using uf
      have hfr':(if e then j7 M z ws else j6 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,ac]
       . exact Qv ui
       . exact Rc ui
      have uw:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(xg p hp).2.1 (by rw [h0,Nat.and_zero])
      have yw:(if e then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Tg uw z0 zw xq.1 xo (fun l hl=>(xq.2 l hl).1) e;simpa [pz0,nw,zc,za,zb] using h1
      have yd:beq (land pz0 gd) gd=true:=Nat.beq_eq.mpr xm;simp only [hpor',yw,yd,ag,ac,↓reduceIte]
      have xe:lor (lor (lor (lor 0 (b8 d l0)) (b8 d l1)) (b8 d o)) (if d then zs1 else zs0) =
        e1 d nw|||b8 d r:=by
       rw [zq,g9,Nat.or_comm];cases d <;> rfl
      have xu:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have uy:gd>>>5=m2 lanes.length:=Rr lanes.length
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simp [nw,zn,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,uy,i2,g9,q8]
      have uq:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zn]
      have yp:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have yq:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have yo:lor (lor (lor (lor 0 (b8 d l0)) (b8 d l1)) (b8 d o))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e1 d nw|||b8 d r:=by
       cases e <;> simpa [zlo,zhi,zs1,zs0,i2,g9,q8] using xe
      rw [xu,uq,yo,zq,yq,yp];simp only [hfr',ag,ac,↓reduceIte,List.mem_append]
      cases zr:keepA <;> cases ym:keepB <;> simp only [zr,ym] at zm zj
      . subst zm;subst zj;left;left;left;have zh:ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 <= k+3;simp at n;omega);have z2:beq (e1 d nw|||b8 d r) m60=true:=by simpa [Nat.beq_eq,m3] using u2
        have ux:(!(d&&beq ws.length (k+3))||(beq (lor (b8 d r) nw.s0) m60||beq (lor (b8 d r) nw.a0) m60))=true:=by
         cases ua:d&&beq ws.length (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,ut⟩:=ae.mp ua;have hlen0':=Nat.beq_eq.mp ut;exact Se hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,z2,ux,Bool.and_self,↓reduceIte]
        exact zt nu_out f m false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc q z1 (by simp)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e1 d nw|||b8 d r) (e1 d b)) m60=true:=by
         rw [Nat.beq_eq,g9,<- u2,m3,m3];apply ar;intro i;simp only [aq]
         cases (e1 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (e1 d b).testBit i <;> rfl
        have ys:(!(d&&beq (Nat.succ ws.length) (k+3))||v0 m60 (b8 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ua:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yb⟩:=ae.mp ua;have hlen1':=Nat.beq_eq.mp yb;exact Bi hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,ys,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc q z1
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e1 d nw|||b8 d r) (e1 d a)) m60=true:=by
         rw [Nat.beq_eq,g9,<- u2,m3,m3];apply ar;intro i;simp only [aq]
         cases (e1 d nw).testBit i <;> cases (b8 d r).testBit i <;> cases (e1 d a).testBit i <;> rfl
        have ys:(!(d&&beq (Nat.succ ws.length) (k+3))||v0 m60 (b8 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ua:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yb⟩:=ae.mp ua;have hlen1':=Nat.beq_eq.mp yb;exact Bi hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,ys,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc q z1
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr y;simp only [zh,zy,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq (Nat.succ ws.length) (k+3)) (d&&beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc q z1
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
     have yl:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yt:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::o)))) [] 0:=by
       apply Re l0 [] 0 l1 o ⟨z,cpz,cws⟩;have v1:g3 (l0.reverse++[]) l1.reverse o=r:=by simp [g3,r]
       rw [v1]
       cases e
       . exact Or.inl uo
       . exact Or.inr uo
      rwa [<- xb] at yt
     exact ⟨⟨z,cpz,cws⟩,yl,zs',hle',hnc,q,hstep_inv',z1 ▸ zz⟩
    have xn:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases xt with h0 | hm | us
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm;rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr us))
    by_cases xd:(!nb||beq ws.length (k+4))=true
    . have xy:b8 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp xd with hnb0 | xs
       . cases nb with
         | false=>exact P9 hp xw ur
         | true=>simp at hnb0
       . exact z9 hp xz xw ur uu (Nat.beq_eq.mp xs)
      have zd:l8 (e3 M) (e9 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp xd with hnb0 | xs
       . cases nb with
         | false=>simpa using ze
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp xs
         have hwr:ws.length <= f.card+2:=by
          rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup xz,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have uv:(insert z f).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem xk];omega
         exact Qy ze uv
      have xi:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z f->b8 false cws=m60:=fun cws _ q z1 =>
       P9 hp q (z1 ▸ m7 zd)
      obtain ⟨l0,l1,o,xb | xb⟩:=Ce yi yh un
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xb hs hz xn zd xi;exact ⟨c,false,by simp [xd,xy,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xb (by rw [hs,Finset.pair_comm]) (Cb M wa.tt wb.tt ▸ hz) (by tauto) zd xi;exact ⟨c,false,by simp [xd,xy,hc,m60,gd],rest_ex⟩
    . have vb:nb=true:=by
       cases nb with
       | false=>simp at xd
       | true=>rfl
      subst vb
      have xx:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xd (by simp [hb])
      obtain ⟨l0,l1,o,xb | xb⟩:=Ce yi yh un
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xb hs hz xn ze (fun _ _ q z1=>B4 hp q (z1 ▸ zo));exact ⟨c,true,by simp [xx,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xb (by rw [hs,Finset.pair_comm]) (Cb M wa.tt wb.tt ▸ hz) (by tauto) ze (fun _ _ q z1=>B4 hp q (z1 ▸ zo));exact ⟨c,true,by simp [xx,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at va
    | true =>
     have zd:l8 (e3 M) (e9 M) target 0 z zs' (insert z f):=by simpa using ze
     have xl:=m7 zd;have xk:z ∉ f:=fun hm=>xh (hs ▸ Finset.mem_union_right _ hm);have xc:=m8 xl;rw [Finset.card_insert_of_notMem xk] at xc;have xv:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨a,ub,rfl⟩:=List.mem_map.mp xv;have t:=Finset.mem_filter.mp hz;have xp:z=M^^^a.tt:=Finset.mem_singleton.mp t.1
     have uc:ws.length <= k+3:=by
      rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup xz,hs];have:=Finset.card_union_le ({a.tt}:Finset ℕ) f;rw [Finset.card_singleton] at this;omega
     have ui:r5 M z ws=true :=
      Bo t.2.1 t.2.2 (fun hm=>xh (List.mem_toFinset.mpr hm))
     have ue:y9 ls a.tt z=true:=Ua ls a.tt z (by
      rcases xt with h0 | hm | us
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr us))
     obtain ⟨l0,o,xb⟩:=List.append_of_mem ub;let r:=l0++o;have u:ws.Perm (a::r):=by rw [xb];exact List.perm_middle
     have yj:((a::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp xz;have xf:a.tt ∉ r.map J.tt:=(List.nodup_cons.mp yj).1;have zx:(r.map J.tt).Nodup:=(List.nodup_cons.mp yj).2;have ud:ws.length=r.length+1:=by simpa using u.length_eq
     have z0:d0 M pairs lanes a:=xw a ub;have zv:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>xw w (u.mem_iff.mpr (by simp [hw]));let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zk:d0 M pairs lanes nw:=by
      subst xp;exact Uy (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xg p h).1) z0
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- ye,<- hs]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have uh:v≠a.tt:=fun h=>xf (h ▸ hv);rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 uh
        . exact ⟨hr,uh⟩
      . rintro ⟨hv,uh⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 uh
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);have ya:=Qw (nw:=nw) (fun p h=>(xg p h).1) z0 xp rfl hz u xq xo keepA;have zf:=ya.1;have zg:=ya.2.1;have zu:z ∉ r.map J.tt:=fun hm=>xk (zp z |>.mp hm).1;have xr:z≠a.tt:=fun he=>xh (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r;let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have s:(cws.map J.tt).Nodup:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . exact List.nodup_cons.mpr ⟨zu,zx⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,xr,zu],List.nodup_cons.mpr ⟨xf,zx⟩⟩
     have q:∀ w ∈ cws,d0 M pairs lanes w:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact zk;exact zv w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;exact zv w hw
     have z1:(cws.map J.tt).toFinset=insert z f:=by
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
      rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup s,z1,Finset.card_insert_of_notMem xk];omega
     have y:cpz&&&gd=gd:=E6 xg s q zf (z1 ▸ xl) hle'
     have xm:(pz - a.c)&&&gd=gd:=by
      rw [x6 lanes.length (pz - a.c) zg];intro l hl;have yk:=(x6 lanes.length cpz zf.1).mp y l hl
      cases zr:keepA <;> simp only [cpz,zr,↓reduceIte,ac] at yk
      . exact yk
      . have zl:=p5 z0
        have yv:=k6 lanes.length (pz - a.c) a.c zg zl.1
         (fun j hj=>by rw [(ya.2.2 j hj).2];have:=xo j hj;have:=(zl.2 j hj).1;omega)
        rw [yv.2 l hl] at yk;omega
     have yc:b8 false cws=m60:=P9 hp q (z1 ▸ xl)
     have zq:lor (lor 0 (b8 false l0)) (b8 false o)=b8 false r:=by
      simp [r,y0]
     have vc:⟨z,cpz,cws⟩ ∈ B8 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (b8 false l0)) r o:=by
      unfold B8;have hpor':y9 ls a.tt (xor M a.tt)=true:=by simpa [q8,<- xp] using ue
      have hpz0':beq (land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr xm;have hfr':r5 M (xor M a.tt) ws=true:=by simpa [q8,<- xp] using ui
      simp only [hpor',ag,ac,↓reduceIte,hpz0',hfr',List.mem_append]
      have xu:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp [nw,xp,q8]
      have xe:lor (lor (lor 0 (b8 false l0)) (b8 false o)) a.a0 =
        e1 false nw|||b8 false r:=by
       rw [zq,g9,Nat.or_comm];rfl
      rw [xu,xe,show xor M a.tt=z from xp.symm]
      cases zr:keepA <;> simp only [cws,cpz,zr,↓reduceIte,ac] at s q z1 n y yc ⊢
      . left;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr uc;have z2:beq (e1 false nw|||b8 false r) m60=true:=by simpa [Nat.beq_eq,m3] using yc
        simp [zh,z2]
      . right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e1 false nw|||b8 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,g9,<- yc,m3,m3];apply ar;intro i;simp only [aq]
         change ((e1 false nw).testBit i||(b8 false r).testBit i||(e1 false a).testBit i) =
             ((e1 false nw).testBit i||((e1 false a).testBit i||(b8 false r).testBit i))
         cases (e1 false nw).testBit i <;> cases (b8 false r).testBit i <;> cases (e1 false a).testBit i <;> rfl
        simp only [zh,zy,z2,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have u1:⟨z,cpz,cws⟩ ∈ t4 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have yt:⟨z,cpz,cws⟩ ∈ t4 M m60 gd (k+3) ws.length ls pz ws (l0++(a::o)) [] 0:=by
       apply Sj l0 [] 0 o ⟨z,cpz,cws⟩;simpa [r] using vc
      rwa [<- xb] at yt
     have yz:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [yz,u1,m60,gd],zs',hle',s,q,zf,z1 ▸ zd⟩
theorem Bf {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (y:target≠0) (v:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (u:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d0 M pairs lanes w) ->
   q0 avM_fn lanes k nb.toNat pz ws ->
   l8 (e3 M) (e9 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length <= k ->
   i9 M target (M^^^target) (2^pairs.length - 1) (g1 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=I4 f e
  cases nb <;> simp [i9,u4,z3,Bz,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold i9 u4;simp only [z3,ac,↓reduceIte];exact Q0 f (m7 e) h
   . unfold i9 u4;simp only [z3,↓reduceIte];exact Q0 f (m7 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold i9 u4;simp only [z3,ac,↓reduceIte];exact Bb f (fun w hw=>(o w hw).sub) y v (m7 e) h
    . unfold i9 u4;simp only [z3,↓reduceIte];exact Bb f (fun w hw=>(o w hw).sub) y v (m7 e) h
   | succ k =>
    intro nb ls pz zs ws f o z e h
    have m:ws.length <= k+4:=by
     have hc:=m8 (m7 e);rw [List.toFinset_card_of_nodup f,List.length_map] at hc;omega
    apply Sm (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o m
    rw [ad]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Bz,hg]
    . right;obtain ⟨c,nb',l,zs',hle',hnc,n,j,i⟩:=Tj hp u f o z e h hg;unfold m0;simp only [u6]
      by_cases q:(!nb||beq ws.length (k+4))=true
      . simp only [q,↓reduceIte] at l ⊢;obtain ⟨r,rfl,t⟩:=l;have s:beq (b8 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [s,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,t,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
      . simp only [q,ac,↓reduceIte,ao,List.any_map,Function.comp_def,ad,List.any_eq_true] at l ⊢;rcases l with ⟨rfl,t⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,t,ih true c.ls c.pz zs' c.ws hnc n j i hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
def v7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*v7 tt rest
def v8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*v8 tt rest
lemma Rk (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F4 (v7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [v7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v7;have f:(if beq (land tt p.1) 0 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n1];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*v7 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [Nat.beq_eq,i2] using he
    | succ l =>
     rw [n0]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*v7 tt e)/64 =
       v7 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Rl (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F4 (v8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [v8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v8;have f:(if beq (land tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n1];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*v8 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [Nat.beq_eq,i2] using he
    | succ l =>
     rw [n0]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*v8 tt e)/64 =
       v8 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma F3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (o:∀ w ∈ ws,d0 M pairs lanes w) (i:ws.length <= 63) :
  e6 ws < 64^lanes.length /\
  ∀ l < lanes.length,b6 (e6 ws) l=g2 ws l/\g2 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e6,g2,J8],by simp [g2]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d0 M pairs lanes x:=fun x hx=>o x (List.mem_cons_of_mem _ hx);have ⟨n,h⟩:=ih m (by simp only [List.length_cons] at i;omega);have f:=p5 k
  have j:=P4 lanes.length w.c (e6 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [List.length_cons] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b6 (w.c+e6 e) l=b6 w.c l+g2 e l /\
   b6 w.c l+g2 e l <= e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i3:ℕ:=36
def a9:ℕ:=68719476735
def h9:ℕ:=41546824396
lemma Tz:a9=2^i3 - 1:=by decide +kernel
lemma y1 (r:ℕ):a9.testBit r=decide (r < i3):=by
 rw [Tz,au]
def Cf:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Wt (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def w7:List (List Bool):=Cf.map Wt
def Y:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def D6 (M:ℕ):Finset ℕ:=(Y.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def b9 (M k:ℕ):Prop:=¬ j3 (e3 M) (e9 M) (h9&&&M) k 1 (D6 M)
def C3 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool :=
 beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M &&
 beq w.lo (q5 pairs w.tt)&&beq w.hi (q4 pairs w.tt) &&
 beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1) &&
 beq w.a0 (xor w.s1 w.s0) &&
 beq w.a (v7 w.tt lanes)&&beq w.b (v8 w.tt lanes) &&
 beq w.c (lor w.a w.b)&&beq w.nc (xor (m2 lanes.length) w.c)
def D7 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=q5 pairs w
 let hi:=q4 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=v7 w lanes
 let b:=v8 w lanes
 let c:=lor a b
 let nc:=xor (m2 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r9:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r9 xs acc else r9 xs (x::acc)
lemma J7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:C3 M pairs lanes w=true):d0 M pairs lanes w:=by
 unfold C3 at h;simp only [af,Bool.not_eq_true',Nat.beq_eq,i2,g9,q8] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Rk w.tt lanes
 . rw [hb];exact Rl w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f2 (J:List (List Bool)) (i:ℕ):ℕ:=u8 (J.map fun w=>w.getD i false)
theorem Sw (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
theorem u3 (J:List (List Bool)) (i r:ℕ) :
  (f2 J i).testBit r=(J.getD r []).getD i false:=by
 rw [f2,R7,Sw]
theorem S2 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem S1 {J:List (List Bool)} {r:ℕ} (h:J.length <= r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Sy {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Sx {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Bx (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem S5 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f2 (J.map (fun w=>step w g)) i=f2 J i:=by
 apply ar;intro r;rw [u3,u3,Bx]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Sy (by rw [hl _ (S2 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [S1 (Nat.le_of_not_lt h)]
theorem Tl {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L <= i):f2 J i=0:=by
 apply ar;intro r;rw [u3,Nat.zero_testBit]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (S2 h)];exact hi)
 . rw [S1 (Nat.le_of_not_lt h)];rfl
theorem Ug {J:List (List Bool)} (hN:J.length=i3) (i r:ℕ) (hr:i3 <= r) :
  (f2 J i).testBit r=false:=by
 rw [u3,S1 (by omega)];rfl
lemma Cc {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x&&&a9=x:=by
 apply ar;intro r;rw [ap,y1]
 by_cases h:r < i3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Cg {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x|||a9=a9:=by
 apply ar;intro r;rw [aq,y1]
 by_cases h:r < i3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def S6 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
theorem w3 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i3->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i3 <= r->z.testBit r=false)) :
  f2 (J.map (fun w=>step w g)) L=z:=by
 apply ar;intro r;rw [u3,Bx]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];have:=Sx (w:=J.getD r []) (g:=g);rw [hl _ (S2 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Ci:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def u5 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Ci g.op).length
lemma Qp (C:Circuit):u5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold u5 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Tn {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (av:Finset ℕ) (e:∀ i,j0 a9 av (f2 J i))
  (g:Gate) (hg:S6 g) :
  ∃ z,(j0 a9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e3 a9 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ e9 a9 a)) /\
   f2 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Ug hN;have n:∀ r,i3 <= r->a9.testBit r=false:=fun r hr=>by rw [y1];simp;omega
 have hmk':∀ r,r < i3->a9.testBit r=true:=fun r hr=>by rw [y1];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a9,Or.inl (Or.inr (Or.inl rfl)),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f2 J i,Or.inl (e i),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],hi i r⟩
  . refine ⟨f2 J i,Or.inl (e i),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],hi i r⟩
  . refine ⟨a9^^^f2 J i,?_,w3 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a9^^^f2 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a9^^^f2 J i=a9
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f2 J i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,u3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f2 J i&&&f2 J j,?_,w3 hl hN _ _ ?_⟩
    . by_cases k:f2 J i&&&f2 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f2 J i&&&f2 J j=a9
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,Nat.and_comm,Cc (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,Cc (hi i)];exact e i
            . by_cases he:f2 J i=f2 J j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f2 J i|||f2 J j,?_,w3 hl hN _ _ ?_⟩
    . by_cases k:f2 J i|||f2 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f2 J i|||f2 J j=a9
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,Nat.or_comm,Cg (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,Nat.or_zero];exact e i
            . rw [hj1,Cg (hi i)] at f;exact absurd rfl f
            . by_cases he:f2 J i=f2 J j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u3,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a9^^^f2 J i,?_,w3 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a9^^^f2 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a9^^^f2 J i=a9
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f2 J i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,u3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def F5 (gs:List Gate) (J:List (List Bool)):List (List Bool) :=
 gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Ts (gs:List Gate) :
  ∀ J,F5 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [F5]
 | cons g gs ih=>intro J;show F5 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Tt (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,S6 g)
  (n:tgt≠0) (m:tgt≠a9) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=i3 ->
   (∀ i,j0 a9 av (f2 J i))->∀ o,f2 (F5 gs J) o=tgt ->
   j3 (e3 a9) (e9 a9) tgt gs.length (u5 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN e o ho;obtain ⟨z,hz,h⟩:=Tn hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 l]
  have hN':(J.map (fun w=>step w g)).length=i3:=by simp [hN]
  have f:u5 gs <= u5 (g::gs):=by
   unfold u5;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,j0 a9 av (f2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [S5 hl g hi];exact e i
    exact Or.inl (A0 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,j0 a9 (insert z av) (f2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [S5 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,p,z,hz,
     A0 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,j0 a9 (insert z av) (f2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [S5 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:u5 (g::gs)=u5 gs+1:=by
     unfold u5;rw [List.filter_cons,if_pos (by simp [Ci,k])];simp
    have j:u5 (g::gs) - 1=u5 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma We:w7.length=i3:=by decide +kernel
lemma Ch:∀ w ∈ w7,w.length=12:=by decide +kernel
lemma Bk:h9≠0/\h9≠a9/\h9&&&a9=h9:=by decide +kernel
lemma Uj:(List.range 12).all (fun i =>
 let x:=f2 w7 i
 beq x 0||beq x a9||(Y.map (fun u=>land u a9)).contains x)=true:=by decide +kernel
def J2 (i j w:Nat):Nat :=
 I1 (Nat.pow 2 i) fun pi=>I1 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q1x (i j w:Nat):J2 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold J2;rw [z3,z3,L1,L1];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Rv (i j w k:Nat) :
  (J2 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [q1x]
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
 | (i,j)::xs,w=>J2 i j (k5 xs w)
def Q9:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Q9 xs)
theorem E5 (xs:List (Nat×Nat)) (w k:Nat) :
  (k5 xs w).testBit k=w.testBit (Q9 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Rv i j _ k).trans (ih _)
theorem Rt (xs:List (Nat×Nat)):Function.Injective (k5 xs):=by
 intro x y eq;apply ar;intro k;obtain ⟨j,rfl⟩:=(Q9 xs).surjective k;simpa only [E5] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Rs (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a&&&b)=k5 xs a&&&k5 xs b:=by
 apply ar;intro j;simp only [E5,ap]
theorem Sb (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a|||b)=k5 xs a|||k5 xs b:=by
 apply ar;intro j;simp only [E5,aq]
theorem Ru (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a^^^b)=k5 xs a^^^k5 xs b:=by
 apply ar;intro j;simp only [E5,Nat.testBit_xor]
theorem Rm (xs:List (Nat×Nat)):k5 xs 0=0:=by
 apply ar;intro j;simp [E5]
theorem Ap (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j3 (e3 m) (e9 m) g k nu s ->
  j3 (e3 (k5 xs m)) (e9 (k5 xs m))
   (k5 xs g) k nu (s.image (k5 xs)):=by
 let f:=k5 xs;have fi:Function.Injective f:=Rt xs;have z0:f 0=0:=Rm xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Rs xs a b))
      . rcases Finset.mem_singleton.mp h with rfl;exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Sb xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ i
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl;exact Finset.mem_singleton.mpr (Ru xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ i
def j8 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def O (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j3 (e3 M) (e9 M) (h9&&&M) k 1 (j8 M A)
def y7:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::y7 xs (am/2) else y7 xs (am/2)
def B (am:ℕ):List ℕ:=y7 Y am
theorem Ro {M k:ℕ} (h:b9 M k):O M Y k:=h
theorem Bc {M k:ℕ} (h:O M Y k):b9 M k:=h
theorem Tw {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j8 M A ⊆ j8 M A':=by
 intro x hx;simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Aq {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':O M A' k):O M A k :=
 fun hb=>h' (B6 hb (Tw h))
theorem Rf {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':O M A' k):O M A k :=
 Aq (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem J1 (L:List ℕ):∀ (am a:ℕ),a ∈ y7 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [y7] at ha
 | cons x xs ih =>
  intro am a ha;simp only [y7] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Qq (am:ℕ) {M k:ℕ} (h:b9 M k):O M (B am) k :=
 Aq (fun a ha=>J1 Y am a ha) h
def N (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j8 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l8 (e3 M) (e9 M) (h9&&&M) 1 0 zs S
theorem P0 {M K:ℕ} {A:List ℕ} (h:N M A K []) :
  O M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Sa hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Sl (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:N M A' K req) (h2:N M A K (w::req)):N M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f;intro r hr;rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f;intro x hx;have h:=hS hx;simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at h ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=h;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [ad,beq_iff_eq,List.contains_iff_mem] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def F7 (M:ℕ) (req:List ℕ) (l:List J):Bool :=
 req.all (fun r=>(l.map J.tt).contains (land r M))
def i8 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=t0 M target (List.range i3)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r9 raw []).map (D7 pairs lanes)
def v6 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=t0 M target (List.range i3)
 beq (land M a9) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (g1 lanes.length) &&
 beq i (k3 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (C3 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def a1 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=t0 M target (List.range i3)
 beq (land M a9) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (g1 lanes.length) &&
 beq h (k3 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem Sg (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  v6 M target f m60 h i K lanes e A =
   (a1 M target f m60 h i K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (C3 M (t0 M target (List.range i3)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Bs:∀ (xs acc:List ℕ) (y:ℕ),y ∈ r9 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [r9]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc;rw [r9,if_pos hc,ih,List.mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [r9,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Sh:∀ (xs acc:List ℕ),acc.Nodup->(r9 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [r9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [r9,if_pos hc];exact ih acc h
  . rw [r9,if_neg hc];exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Wn (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(D7 pairs lanes w).tt=w:=rfl
theorem Tp (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (D7 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Wn]
theorem Ca (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (i8 M target lanes A).map J.tt =
   r9 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Tp _ _ _
theorem Tm {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  C3 M pairs lanes (D7 pairs lanes y)=true:=by
 unfold C3 D7;simp only [hy,h0,h1,ah,Nat.beq_refl,an]
theorem By {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ i8 M target lanes A) :
  ∃ x ∈ A,w=D7 (t0 M target (List.range i3)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [i8,List.mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Bs _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,af,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem Q7 {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a1 M target e m60 f i K lanes=true) :
  v6 M target e m60 f i K lanes (i8 M target lanes A) A=true:=by
 rw [Sg,h,ai];simp only [af,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Ca];exact Sh _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=By hw;exact Tm (by rw [i2,i2,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((i8 M target lanes A).map J.tt).contains (land x M))=true
   rw [Ca]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply List.contains_iff_mem.mpr;apply (Bs _ _ _).mpr;left;simp only [List.mem_filter,List.mem_map,af,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=By hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Tx ha hl
theorem Rn {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:N M A K req'):N M A K req :=
 fun zs S j hS f i =>
  h zs S j hS (fun r hr=>f r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) i
theorem Ql {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:O M A K) :
  N M A K req:=by
 intro zs S f hS _ e;exact h (B6 (J3 (Am (m7 e)) f (le_refl 1)) hS)
theorem Br {M target xc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J}
  {A req:List ℕ}
  (zp:v6 M target xc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>F7 M req l&&u9 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l8 (e3 M) (e9 M) target 1 0 zs (l.map J.tt).toFinset) :
  N M A K req:=by
 unfold v6 at zp
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,xg⟩,xf⟩,hngoal⟩,xb⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have ya:target≠0:=fun he=>by simp [he] at xg
 have xz:target≠M:=fun he=>by simp [he] at xf
 let pairs:=t0 M target (List.range i3)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range i3)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,xo⟩,xn⟩,xi⟩,_⟩:=zg p hp
  have z0:target&&&p.1=h9&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,ze]
  refine ⟨ze,?_,?_,xi,?_⟩
  . rw [z0];intro he;simp [he] at xo
  . rw [z0];intro he;simp [he] at xn
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy xp xa;rw [<- i] at xa;let l:=v.filter (fun w=>decide (w.tt ∈ S));have zu:l ∈ v.sublists:=List.mem_sublists.mpr List.filter_sublist
 have z1:(l.map J.tt).Nodup:=by
  have xh:(l.map J.tt).Sublist (v.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zi.sublist xh
 have f:∀ w ∈ l,d0 M pairs lanes w:=fun w hw =>
  J7 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xx⟩,rfl⟩;exact xx
  . intro xm;have zj:=zy xm;simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,xv,xu⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 xv
    . exact absurd h1 xu
    . obtain ⟨w,xd,zk⟩:=List.mem_map.mp m;exact ⟨w,⟨xd,zk.symm ▸ xm⟩,zk⟩
 have hpor':l8 (e3 M) (e9 M) target 1 0 zs (l.map J.tt).toFinset:=zo ▸ xa;have htr':=m7 hpor'
 have zq:l.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup z1,List.length_map] at this;omega
 have xl:=I7 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=F3 f (by omega)
 have z2:=k6 lanes.length (k3 K lanes) (e6 l) xl.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=t _ m;rw [xl.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:q0 (fun M'=>j8 M' A) lanes K 1 (k - e6 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have yi:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,xl.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,xe⟩:=List.mem_map.mp (zc w zl)
  have xw:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- xe,Nat.and_assoc,Nat.and_comm M _,yi.1]
  rw [xw]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have xk:(k - e6 l)&&&j=j:=by
  rw [zw];exact E6 (avM_fn:=fun M'=>j8 M' A) z z1 f zv htr' o
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=B4 s f htr';rw [hl,y6] at h1
    have zt:0 < pairs.length:=by
     have xr:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply ya;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have xj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,xj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,y1] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     have xs:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply xz;apply ar;intro b
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . have xy:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [xy,y]
        . have xj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,xj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,y1] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     obtain ⟨p,xi,yf,ye⟩:=xr;obtain ⟨q,yd,yc,yb⟩:=xs
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,Q2,F2,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨xi,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have yg:u9 m60 j k K l=true:=by
  unfold u9;simp only [yh,ah,ai,af,Nat.ble_eq,Nat.beq_eq,i2];refine ⟨⟨⟨zq,xk⟩,?_⟩,?_⟩
  . rw [xb]
    cases xt:beq l.length (K+1)
    . simp only [ah];exact B4 s f htr'
    . simp only [ag];exact z9 s z1 f htr' o (Nat.beq_eq.mp xt)
  . split_ifs with h
    . rw [xb];exact P5 s z1 f htr' o h
    . rfl
 have zr:F7 M req l=true:=by
  simp only [F7,List.all_eq_true,i2,List.contains_iff_mem];intro r hr;have xq:=xp r hr;rw [<- zo] at xq;exact List.mem_toFinset.mp xq
 have zn:l ∈ v.sublists.filter (fun l=>F7 M req l&&u9 m60 j k K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,yg]⟩
 exact zz l zn zs o hpor'
theorem Qz {M target zc m60 m j K:ℕ} {lanes:List (ℕ×ℕ)} {e:List J}
  {A:List ℕ}
  (zp:v6 M target zc m60 m j K lanes e A=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (zr:u9 m60 m j K e=true ->
   !i9 M target zc m60 m K true 0 (Nat.sub j (e6 e)) e=true) :
  N M A K A:=by
 unfold v6 at zp
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zi,r⟩,xa⟩,zz⟩,zu⟩,zo⟩,zh⟩,zv⟩,hK15⟩,zj⟩,
  f⟩,zk⟩,ze⟩,z0⟩:=zp
 have xl:target≠0:=fun he=>by simp [he] at xa
 have xk:target≠M:=fun he=>by simp [he] at zz
 let pairs:=t0 M target (List.range i3)
 have o:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range i3)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zf,xj⟩,xi⟩,xb⟩,_⟩:=zj p hp
  have z2:target&&&p.1=h9&&&p.1:=by
   rw [r,Nat.and_assoc,Nat.and_comm M p.1,zf]
  refine ⟨zf,?_,?_,xb,?_⟩
  . rw [z2];intro he;simp [he] at xj
  . rw [z2];intro he;simp [he] at xi
  . rw [z2];exact hL p hp
 have y:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zj p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S v zw xn zx;rw [<- r] at zx;let l:=e.filter (fun w=>decide (w.tt ∈ S))
 have xe:l=e:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z,zd⟩:=List.mem_map.mp (z0 w hw);have xm:=xn u z;rw [zd] at xm;exact decide_eq_true xm
 have k:∀ w ∈ e,d0 M pairs lanes w:=fun w hw=>J7 (zk w hw)
 have xd:(e.map J.tt).toFinset=S:=by
  rw [<- xe];ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xu⟩,rfl⟩;exact xu
  . intro xh;have zl:=zw xh;simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at zl;rcases zl with ⟨⟨u,z,rfl⟩,xs,xr⟩;rcases ze u z with (h0 | h1) | t
    . exact absurd h0 xs
    . exact absurd h1 xr
    . obtain ⟨w,zy,zm⟩:=List.mem_map.mp t;exact ⟨w,⟨zy,zm.symm ▸ xh⟩,zm⟩
 have hpor':l8 (e3 M) (e9 M) target 1 0 zs (e.map J.tt).toFinset:=xd ▸ zx;have htr':=m7 hpor'
 have zq:e.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup f,List.length_map] at this;omega
 have xg:=I7 K lanes (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zn:=F3 k (by omega)
 have za:=k6 lanes.length (k3 K lanes) (e6 e) xg.1 zn.1 (fun idx i=>by
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have:=y _ t;rw [xg.2 idx i,(zn.2 idx i).1];have:=(zn.2 idx i).2;omega)
 have zg:q0 (fun M'=>j8 M' A) lanes K 1 (j - e6 e) e:=by
  rw [zv];refine ⟨za.1,fun idx i=>?_⟩
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have yd:=s _ t;have hlb:=y _ t;rw [za.2 idx i,xg.2 idx i,(zn.2 idx i).1];have hsl:=(zn.2 idx i).2;refine ⟨by omega,0,0,j8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,z,zd⟩:=List.mem_map.mp (z0 w hw)
  have xt:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zd,Nat.and_assoc,Nat.and_comm M _,yd.1]
  rw [xt]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have xf:(j - e6 e)&&&m=m:=by
  rw [zh];exact E6 (avM_fn:=fun M'=>j8 M' A) s f k zg htr' v
 have yc:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=B4 o k htr';rw [hl,y6] at h1
    have zt:0 < pairs.length:=by
     have xo:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra zb;push Not at zb
      apply xl;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i3
      . by_cases z1:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (zb b hb' z1)
        . have xc:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,ap,xc,Bool.and_false]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,y1] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,Bool.and_false]
     have xp:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra zb;push Not at zb
      apply xk;apply ar;intro b
      by_cases hb':b < i3
      . by_cases z1:M.testBit b=true
        . have xv:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (zb b hb' z1)
           . rfl
          rw [xv,z1]
        . have xc:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,ap,xc,Bool.and_false]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,y1] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,Bool.and_false]
     obtain ⟨p,xb,ya,xz⟩:=xo;obtain ⟨q,xy,xx,xw⟩:=xp
     have t:(p,q) ∈ pairs:=by
      simp only [pairs,Q2,F2,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨xb,ya,xz⟩,q,⟨xy,xx,xw⟩,rfl⟩
     exact List.length_pos_of_mem t
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have yb:u9 m60 m j K e=true:=by
  unfold u9;simp only [yc,ah,ai,af,Nat.ble_eq,Nat.beq_eq,i2];refine ⟨⟨⟨zq,xf⟩,?_⟩,?_⟩
  . rw [zo]
    cases xq:beq e.length (K+1)
    . simp only [ah];exact B4 o k htr'
    . simp only [ag];exact z9 o f k htr' v (Nat.beq_eq.mp xq)
  . split_ifs with h
    . rw [zo];exact P5 o f k htr' v h
    . rfl
 have h1:=Bf (avM_fn:=fun M'=>j8 M' A) xl xk o s K true 0
  (j - e6 e) zs e f k zg hpor' v
 rw [<- zu,<- zo,<- zh] at h1;have h2:=zr yb;change !i9 M target zc m60 m K true 0 (j - e6 e) e=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem E4 {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a1 M target e m60 f h K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (i:([⟨0,Nat.sub h (e6 (i8 M target lanes A)),i8 M target lanes A⟩]:List g6).all
   (fun s=>!i9 M target e m60 f K true s.ls s.pz s.ws)=true) :
  N M A K A :=
 Qz (Q7 j) hL (fun _=>by simpa using i)
theorem Rb {K m:ℕ}
  (e:Y.all (fun x=>(land x a9==x)&&(x != 0)&&(x != a9))=true)
  (h:N a9 (B m) K (B m)) (zs:List ℕ) (hk:zs.length <= K) :
  ¬ l8 (e3 a9) (e9 a9) h9 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp e x (J1 Y m x hx);simpa [af,i2,and_assoc] using hp
 have ht:h9&&&a9=h9:=Bk.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=List.mem_toFinset.mp hx;have hp:=valid hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact List.mem_toFinset.mpr hx
theorem c5 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':O M A' k):O M A k:=Rf h h'
theorem Z (am:ℕ) {M k:ℕ} (h:b9 M k):O M (B am) k:=Qq am h
theorem a5 {M k:ℕ} (h:b9 M k):O M Y k:=h
theorem c7 {M k:ℕ} (h:O M Y k):b9 M k:=h
theorem b4 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:N M A' K req) (h2:N M A K (w::req)):N M A K req:=Sl w hA h1 h2
theorem b3 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:N M A K req'):N M A K req:=Rn e h
theorem k9 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:O M A K):N M A K req:=Ql req h
theorem i7 {M K:ℕ} {A:List ℕ} (h:N M A K []):O M A K:=P0 h
theorem i4 {a b:Bool} (h:(a&&b)=true):a=true:=(af a b ▸ h).1
theorem f4 {a b:Bool} (h:(a&&b)=true):b=true:=(af a b ▸ h).2
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=i4 (i4 (i4 h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=f4 (i4 (i4 h))
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=f4 (i4 h)
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=f4 h
def K4 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Aj {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ K4 M A<->x ∈ j8 M A:=by
 simp only [K4,j8,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  af,Bool.not_eq_true',Nat.beq_eq,i2]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def V (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::V (n/4096)
def U (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 beq (k5 xs M) M' &&
 beq (k5 xs (land h9 M)) (land h9 M') &&
 (K4 M A).all (fun x=>(K4 M' A').contains (k5 xs x))
theorem X {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:U xs M M' A A'=true)
  (h:O M' A' k):O M A k:=by
 unfold U at e;simp only [af,Nat.beq_eq,i2,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=Ap xs M (h9&&&M) k 1 (j8 M A) hb;rw [hM,hT] at hb';apply h;apply B6 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Aj.mp (f x (Aj.mpr hx))
lemma Q5:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(y7 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e
  unfold y7
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (J1 xs (m/2) x f),Q5 xs (m/2) e.2⟩
  . exact Q5 xs (m/2) e.2
def f3 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 beq (land M_sub a9) M_sub &&
 !beq (land h9 M_sub) 0 &&
 !beq (land h9 M_sub) M_sub &&
 ble K ((A.filter (fun u=>e8 M_sub u)).length+K_sub)
theorem f9 {M_sub K_sub K m:ℕ}
  (r:Y.all (fun x=>(land x a9==x)&&(x != 0)&&(x != a9))=true)
  (za:Y.Nodup)
  (e:f3 M_sub K_sub K (B m)=true)
  (hL:O M_sub (B m) K_sub) :
  N a9 (B m) K (B m):=by
 unfold f3 at e;simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:h9&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:h9&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:h9&&&a9=h9:=Bk.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a9=x/\x≠0/\x≠a9:=by
  have hp:=List.all_eq_true.mp r x (J1 Y m x hx);simpa [af,i2,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [j8,Finset.mem_filter,List.mem_toFinset,List.mem_map] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx;have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=m7 n
 have j:∀ t ∈ (B m).toFinset,j0 M_sub (j8 M_sub (B m)) (t&&&M_sub):=by
  intro t o;have hu:=List.mem_toFinset.mp o
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=Ak l z2 z1 zs 1 (B m).toFinset (j8 M_sub (B m)) z0 j;have s:(B m).Nodup:=Q5 Y m za
 have i:((B m).toFinset.filter (fun w=>e8 M_sub w=true)) =
   ((B m).filter (fun w=>e8 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>e8 M_sub w=true)).card =
   ((B m).filter (fun w=>e8 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc <= K_sub:=by omega
 exact hL (J3 zb f (le_refl 1))
def B7 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List g6
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List g6) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List g6) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (q2 m60 l) (beq len K))
       (beq (b8 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List g6) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List g6)
       (Bool.rec (motive:=fun _=>List g6) []
        (B7 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List g6) []
       (I1 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List g6) []
         (I1 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List g6) []
           (B7 m60 e K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def m4 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List J):List g6 :=
 B7 m60 f K req M e (C6 true e) 0 h 0 []
lemma Tk (l1 l2:List J):e6 (l1++l2)=e6 l1+e6 l2:=by
 induction l1 with
 | nil=>simp [e6]
 | cons w ws ih=>change w.c+e6 (ws++l2)=(w.c+e6 ws)+e6 l2;omega
lemma Tu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,p7,p6];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma P2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (e:∀ w ∈ ws,d0 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r) :
  (b8 d ws).testBit r=false:=by
 rw [k7];simp only [List.any_eq_false];intro w hw;have h1:=Tu (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,ap,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma An {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:∀ w ∈ ws,d0 M pairs lanes w) (h:b8 false ws=2^pairs.length - 1) :
  b8 true ws=2^pairs.length - 1:=by
 apply ar;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k7,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k7,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,ap,af] at e;exact e.2
 . have i:pairs.length <= r:=by omega
   rw [P2 f r i,au];simp [hr]
lemma Ah {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d0 M pairs lanes w) (f:∀ w ∈ ws,d0 M pairs lanes w)
  (e:b8 true (l1++l2)=2^pairs.length - 1) :
  lor (b8 true l1) (b8 true ws)=2^pairs.length - 1:=by
 apply ar;intro r;change ((b8 true l1)|||(b8 true ws)).testBit r=_;rw [aq]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,y0,aq,ad] at hf;rcases hf with h1 | h2
   . rw [h1,ak]
   . rw [k7,List.any_eq_true] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(b8 true ws).testBit r=true:=by
      rw [k7,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length <= r:=by omega
   rw [P2 h r j,P2 f r j,au];simp [hr]
lemma Rj {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K <= 15) (h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K)
  {p q:List J} (l:∀ w ∈ p,d0 M pairs lanes w) (n:∀ w ∈ q,d0 M pairs lanes w)
  (s:(p++q).length <= K+1)
  (hg:(k3 K lanes - e6 (p++q))&&&g1 lanes.length=g1 lanes.length) :
  (k3 K lanes - e6 p)&&&g1 lanes.length=g1 lanes.length:=by
 have t:=I7 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,d0 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=F3 m (by omega);have j:=F3 l (by simp at s;omega)
 have i:=k6 lanes.length (k3 K lanes) (e6 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=k6 lanes.length (k3 K lanes) (e6 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [x6 lanes.length _ i.1] at hg;rw [x6 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:g2 p idx <= g2 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [g2]
  | cons w ws ih=>simp only [List.cons_append,g2];exact Nat.add_le_add_left ih _
 omega
lemma Ai {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (zt:K <= 15) (zi:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d0 M pairs lanes w) ->
   F7 M req (acc.reverse++l2)=true ->
   u9 (2^pairs.length - 1) (g1 lanes.length) (k3 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,k3 K lanes - e6 (acc.reverse++l2),acc.reverse++l2⟩:g6) ∈
    B7 (2^pairs.length - 1) (g1 lanes.length) K req M ws (C6 true ws)
     acc.length (k3 K lanes - e6 acc.reverse) (b8 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold u9 at q;simp only [af,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,i2] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:b8 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact An o hnc
  unfold B7
  have zh:(!acc.isEmpty&&beq (b8 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (q2 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (b8 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d6,ac,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d6,↓reduceIte];have zs:acc.length=K:=Nat.beq_eq.mp h2;simp [zs] at zr;exact zr
   . simp only [d6,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [zh]
  change (⟨0,k3 K lanes - e6 acc.reverse,acc.reverse⟩:g6) ∈
   Bool.rec (motive:=fun _=>List g6) [] [⟨0,k3 K lanes - e6 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (q2 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (b8 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,d0 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:d0 M pairs lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d0 M pairs lanes x:=fun x hx=>o x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have zl:∀ x ∈ acc.reverse++l2,d0 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold u9 at i;simp only [af,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,i2] at i
  have l:b8 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact An zl hnc
  rw [Ti true (w::ws)];unfold B7;simp only [List.mem_append]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=List.any_eq_true.mp zd;have f:=List.all_eq_true.mp z1 r zm;rw [List.contains_iff_mem] at f;have zb:land r M=w.tt:=Nat.beq_eq.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [List.map_cons,List.nodup_cons] at zj;rw [List.map_append,List.mem_append] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (b8 true acc.reverse) (b8 true ws)=2^pairs.length - 1 :=
    Ah hsub' h j l
   simp only [v,k,Nat.beq_refl,d6,ac,↓reduceIte]
   have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have u:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zf.sublist (u.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,d0 M pairs lanes x:=fun x hx=>by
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
   have zc:e6 (w::acc).reverse=e6 acc.reverse+w.c:=by
    rw [List.reverse_cons,Tk];change e6 acc.reverse+(w.c+0)=_;omega
   have ze:Nat.sub (k3 K lanes - e6 acc.reverse) w.c =
     k3 K lanes - e6 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,d0 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',d0 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k3 K lanes - e6 (w::acc).reverse)&&&g1 lanes.length =
     g1 lanes.length:=by
    apply Rj zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (b8 true acc.reverse) w.s1=b8 true (w::acc).reverse:=by
    rw [List.reverse_cons,y0];change (b8 true acc.reverse)|||w.s1=(b8 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (b8 true (w::acc).reverse) (b8 true ws)=2^pairs.length - 1:=by
    apply Ah hsub' m j;rw [n];exact l
   simp only [s,d6,↓reduceIte,z3,ze,i2,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,d0 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
theorem Sc {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J}
  {A req:List ℕ}
  (za:v6 M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (zn:(m4 m60 j f K req M k).all
   (fun s=>!i9 M target z m60 j K true s.ls s.pz s.ws)=true) :
  N M A K req:=by
 have zv:=za;unfold v6 at za
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have xc:target≠0:=fun he=>by simp [he] at zt
 have xb:target≠M:=fun he=>by simp [he] at zr
 let pairs:=t0 M target (List.range i3)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R2 M target (List.range i3)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j3 (e3 p.1) (e9 p.1) (target&&&p.1) (p.2 - 1) 1 (j8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,xd⟩,_⟩:=t p hp
  have o:target&&&p.1=h9&&&p.1:=by
   rw [zq,Nat.and_assoc,Nat.and_comm M p.1,z1]
  refine ⟨z1,?_,?_,xd,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,d0 M pairs lanes w:=fun w hw=>J7 (zb w hw);apply Br zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
 have zc:(⟨0,f - e6 l,l⟩:g6) ∈ m4 m60 j f K req M k:=by
  unfold m4;rw [zf,q,r]
  have h1:=Ai zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [e6,b8] using h1
 have zd:∀ w ∈ l,d0 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map J.tt).Nodup:=m.sublist (i.map J.tt);have htr':=m7 hpor'
 have hcard_l:l.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup zg,List.length_map] at this;omega
 have zw:=I7 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=F3 zd (by omega)
 have x:=k6 lanes.length (k3 K lanes) (e6 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:q0 (fun M'=>j8 M' A) lanes K 1 (f - e6 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have xe:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j8 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=List.mem_map.mp (z0 w (i.subset hw))
  have xa:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,Nat.and_assoc,Nat.and_comm M _,xe.1]
  rw [xa]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Bf (avM_fn:=fun M'=>j8 M' A) xc xb zk n K true 0
  (f - e6 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=List.all_eq_true.mp zn ⟨0,f - e6 l,l⟩ zc;change !i9 M target z m60 j K true 0 (f - e6 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem a8 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (i:(m4 m60 e h K req M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  N M A K req :=
 Sc (Q7 j) hL i
theorem e4 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (i:(m4 m60 e h K [] M (i8 M target lanes A)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  O M A K :=
 P0 (a8 j hL i)
theorem t9 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)}
  (j:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,b9 p.1 (p.2 - 1))
  (i:(m4 m60 e h K [] M (i8 M target lanes Y)).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  b9 M K :=
 Bc (e4 j (fun p hp=>Ro (hL p hp)) i)
theorem Al {M target e m60 h i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List J}
  (hI:f=i8 M target lanes A)
  (k:a1 M target e m60 h i K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (j:([⟨0,Nat.sub i (e6 f),f⟩]:List g6).all
   (fun s=>!i9 M target e m60 h K true s.ls s.pz s.ws)=true) :
  N M A K A:=by
 subst hI;exact E4 k hL j
theorem B3 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ} {j:List J}
  (hI:j=i8 M target lanes A)
  (k:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (i:(m4 m60 e h K req M j).all
   (fun s=>!i9 M target f m60 e K true s.ls s.pz s.ws)=true) :
  N M A K req:=by
 subst hI;exact a8 k hL i
noncomputable abbrev r6 (h target e m60 f k:ℕ) (s:g6):Bool :=
 !i9 h target e m60 f k true s.ls s.pz s.ws
noncomputable abbrev w5 (h target e m60 f k:ℕ) (q:Bool×g6):Bool :=
 !i9 h target e m60 f k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev a4 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (m4 M60 GD BI K req M (i8 M T L A)).all (r6 M T NG M60 GD K)
theorem Td {K m60 u:ℕ} {masks:List ℕ}
  (z1:a1 a9 h9 u m60 0 0 K []=true)
  (v:Y.all (fun x=>(land x a9==x)&&(x != 0)&&(x != a9))=true)
  (z0:(m4 m60 0 0 K [] a9 (i8 a9 h9 [] Y)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,N a9 (B m) K (B m)) :
  b9 a9 K:=by
 have f:=Q7 (A:=Y) z1;have z:=f;unfold v6 at f
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i2,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,t⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=t0 a9 h9 (List.range i3)
 have o:∀ w ∈ i8 a9 h9 [] Y,d0 a9 pairs [] w :=
  fun w hw=>J7 (j w hw)
 apply Bc;apply P0;apply Br z a3;intro l hl zs hz hp;obtain ⟨i,p⟩:=List.mem_filter.mp hl;have r:l.Sublist (i8 a9 h9 [] Y):=List.mem_sublists.mp i;obtain ⟨q,y⟩:=af _ _ ▸ p
 have n:(⟨0,0 - e6 l,l⟩:g6) ∈
   m4 m60 0 0 K [] a9 (i8 a9 h9 [] Y):=by
  unfold m4
  have h1:=Ai (lanes:=[]) z2 (fun _ h=>by cases h)
   (i8 a9 h9 [] Y) [] l r
   (by simpa using k) (by simpa using o)
   (by simpa using q) (by simpa [t,g1,k3] using y)
  rw [t];simpa [e6,b8,g1,k3] using h1
 have h:=List.all_eq_true.mp z0 ⟨0,0 - e6 l,l⟩ n;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Rb v (every m hm) zs hz hp
abbrev aw:=[(3461133,6),(688033833,6),(620908581,6),(698781696,6),(151031817,4),(2396169,4),(83906565,4),(11714604,6),(221564928,6),(749912108,7),(630607909,7)]
abbrev ax:=[(20805,4),(4527168,4),(1365,5),(6657600,7),(7720989,9),(54093,6)]
abbrev ay:=[(5506389,8)]
abbrev az:=[(46903767040,11)]
abbrev aF:=[(42540468711,11)]
abbrev aN:=[(23628088726,9)]
abbrev bc:=[(755161965,10)]
abbrev bd:=[(903089472,9)]
abbrev be:=[(6656025,7),(3461133,7)]
abbrev bf:=B 4094
abbrev bg:=B 4091
abbrev bh:=B 4093
abbrev bi:=B 3583
abbrev bj:=B 4063
abbrev bk:=B 2047
abbrev bl:=B 4031
abbrev bn:=B 3967
abbrev bo:=B 4087
abbrev bp:=B 4079
abbrev bq:=B 3839
abbrev br:=B 3071
abbrev bs:=B 3582
abbrev bt:=B 2031
abbrev bu:=B 3807
abbrev bv:=B 3838
abbrev bw:=B 3069
abbrev bx:=B 3063
abbrev bz:=B 3067
abbrev bL:=B 2043
abbrev bR:=B 3966
abbrev ca:=B 4030
abbrev cb:=B 3951
abbrev cc:=B 3831
abbrev cd:=B 3579
abbrev ce:=B 2015
abbrev cf:=B 4027
abbrev cg:=B 2045
abbrev ch:=B 3935
abbrev ci:=B 2046
abbrev cj:=B 4029
abbrev ck:=B 3965
abbrev cl:=B 3567
abbrev cm:=B 3070
abbrev cn:=B 2039
abbrev co:=B 3999
abbrev cp:=B 3837
abbrev cq:=B 3823
abbrev cr:=B 3551
abbrev cs:=B 3963
abbrev ct:=B 3959
abbrev cu:=B 3835
abbrev cv:=B 3581
abbrev cw:=B 4015
abbrev cx:=B 4023
abbrev cy:=B 3575
abbrev cz:=B 3039
abbrev da:=34905131040
abbrev db:=8726282760
abbrev dc:=4363141380
abbrev dd:=0x3fffffffffffffffffffffffffffffffffffff
abbrev de:=67645734912
abbrev df:=0x7fffffffffffffff
abbrev dg:=17452565520
abbrev dh:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev di:=1090785345
abbrev dj:=1056964608
abbrev dk:=0xffffffffffffffffffffffff
abbrev dl:=2181570690
abbrev dm:=16515072
abbrev dn:=59992968695
abbrev dp:=0x7ffffffffffffffffffffffff
abbrev dq:=0xfffffffffffffffffffffffffffffffffffffff
abbrev dr:=32220120990
abbrev ds:=0xffffffffffffffff
abbrev dt:=0xfffffffffffffff
abbrev du:=0xfffffffffffffffffffffffff
abbrev dv:=41410365636
abbrev dw:=18582603059
abbrev dx:=755161965
abbrev dy:=16106189775
abbrev dz:=50176122880
abbrev ea:=49073544045
abbrev eb:=1039654781
abbrev ec:=33294250015
abbrev ed:=0x7ffffffff
abbrev ee:=258048
abbrev ef:=0x820820820
abbrev eg:=0x820820820820820820820820820820820820820820820
abbrev eh:=903089525
abbrev ei:=13962104845
abbrev ej:=7722845
abbrev ek:=0x20820820820820
abbrev el:=32220241950
abbrev em:=0x20820820820
abbrev en:=51254397935
abbrev eo:=25771377938
abbrev ep:=16110120975
abbrev er:=49073541165
abbrev es:=6448743052
abbrev et:=766955565
abbrev eu:=32220243870
abbrev ev:=0x3802018035046854462c76888c95ca74b44d78f4906116127536947d575665789b75c8df8e2
abbrev ew:=62174764608
abbrev ex:=33294125023
abbrev ey:=31146116957
abbrev ez:=3461133
abbrev fa:=41546824396
abbrev fb:=49073359725
abbrev fc:=11811205131
abbrev fd:=0x820820
abbrev fe:=54093
abbrev ff:=51266908160
abbrev fg:=42530245095
abbrev fh:=62174760960
abbrev fj:=23628087318
abbrev fk:=0x20820820820820820820
abbrev fl:=0x2002411821c32842c58068477887c988a8cb80c84d78e7cf8908d17927d38148558968d781885979a7db89c8dd
abbrev fm:=0x2001c11822c32442856866476087496ca70b68c64d60e6cf7107516126536947556d671769871b75c81e8e18e2
abbrev fo:=0x2001c11822432842c580c7cd78e84f8908d15127987d981a85b89c8dd81e
abbrev fp:=39393040972
abbrev fq:=27172652339
abbrev fr:=15036112910
abbrev fs:=7720989
abbrev ft:=0x820820820820
abbrev fu:=26845495315
abbrev fv:=15036056462
abbrev fw:=0xfffffffff
abbrev fx:=9680503073
abbrev fy:=0x820820820820820820820820820820
abbrev fz:=744626764
abbrev ga:=295028017
abbrev gb:=0x20820
abbrev gc:=15032442894
abbrev gf:=15032385550
abbrev gg:=13958696973
abbrev gh:=971476992
abbrev gi:=9663725827
abbrev gj:=6448754700
abbrev gk:=6442463948
abbrev gl:=41542623232
abbrev gm:=0x820820820820820820820820820
abbrev gn:=0x820820820820820
abbrev gp:=620759397
abbrev gq:=46903767040
abbrev gr:=41540389580
abbrev gu:=30072111132
abbrev gv:=16106128335
abbrev gw:=15032443790
abbrev gx:=0x4c07c23431c46455067c780838980a68b54c84e8506d17947966178da8dc8a0
abbrev gy:=0x1c07c23434c46452864c788840958a70b40c84e5506d15927946177188da89e
abbrev gz:=0x3f8000000000000001fe00000
abbrev ia:=8633499648
abbrev ib:=0x820820820820820820820820
abbrev ic:=754977645
abbrev ie:=738335308
abbrev ig:=0x20820820820820820
abbrev ii:=15032386446
abbrev ij:=620908581
abbrev ik:=48318569325
abbrev il:=0x1401411442c62c72ca44c44d4505d25d35d675875975c8de8df8e2
abbrev im:=294913329
abbrev io:=9714008355
abbrev ip:=16826657
abbrev iq:=0x401c634c4d26587de
abbrev ir:=120669
abbrev it:=48318385005
abbrev iu:=35037256256
abbrev iv:=32220120960
abbrev iw:=27137508352
abbrev ix:=26845381907
abbrev iy:=25771492626
abbrev iz:=25087968704
abbrev ja:=13958644557
abbrev jb:=688033833
abbrev jc:=0x8020180268350438550628788870958a40b80c50d78e60f4908116927138546d56d66177986998da75b79c81d89e81f8e1
abbrev jd:=6448751244
abbrev je:=0x2001811c22c32442856866076487496ca70b60c64d68e6cf7107516926136547556d671765869971b75c81e81f8e18e2
abbrev jf:=6296140
abbrev jg:=1426705
abbrev jh:=0x5c01417422c34448c54865c760848930a78b58c44d70e58f8914d28d36545d58967d77d87996da8db89c85d85f8e0
abbrev ji:=0x403416424c37c41c564638768850980a68b34c60e48f7906517d27937145958968177987d96da89b85c85d8608e2
abbrev jj:=740429836
abbrev jk:=608176196
abbrev jl:=65447116800
abbrev jm:=32220119070
abbrev jn:=27924103194
abbrev jo:=16106188815
abbrev jp:=0x60118230348478568738950a80b6cd5508517138977dd
abbrev jq:=0x4c07c23431c464558688840970b54c84e6d17946178da
abbrev jr:=0x3c03413024433844056c664760874968a70b54c4cd48e5cf5105915925d45d55d67586da71b75c85e8608e18e2
abbrev js:=0x3c03413024433844056c664760874968a70b44c3ce40f4507526536d471561669771875a75b75c85e8608e18e2
abbrev jt:=0x1802011c22432842c538d51369981f
abbrev ju:=9665560579
abbrev jv:=6448743116
abbrev jw:=6444560396
abbrev jx:=6442451334
abbrev jy:=0x20820820
abbrev jz:=0x5c01417422c34448c54c68c76488c934a7cb58c44d70e44f8915d36145d57977987d96da8db89c85d85f8e0
abbrev ka:=0x2003816835048052c64478087495ca8cb8cc8cd80e60f4907917928d38146558d67d775875975c85d7de8e2
abbrev kb:=5857302
abbrev kc:=0xfffff
abbrev kd:=0x218628a49248a28a2
abbrev ke:=698781696
abbrev kf:=0x8807817c28038448c54063073483893ca44b58c48d4ce50f5505d18528937947d58168d771871971a71b
abbrev kg:=0x7808418027c38848c524748c54d50e4cf5905d16d9
abbrev kh:=0x2001c11822c328424568664760874970a6cb68c64d60e74f7106d16126536946d571675769875b81e8e1
abbrev kk:=0x400c27c678784880988a8cb78c7cd80e84f8908d17d27938548158968d77987d981a85b89c8dd7de860
abbrev kl:=50175934510
abbrev km:=41542627328
abbrev kn:=39392905804
abbrev ko:=35037253632
abbrev kp:=27137507328
abbrev kq:=25771491346
abbrev kr:=23628088726
abbrev ks:=16357786560
abbrev kt:=15036055566
abbrev ku:=13958697805
abbrev kv:=0x7ffffffffff001800700300c007001c00c00e0018003800c006003800638e08010080004008041000
abbrev kx:=0x7fffffffff80000000000000000000000000000000000000000000003fffe00000000000000000000
abbrev ky:=0x7fffffffff80000000000000000000000000000000000000000000000638e00000000000000000000
abbrev kz:=0x7001c00c007fffffffffcc03800e003003001c0070006003001c007000008388e8000102000820000
abbrev la:=0x7001c00c0000000000000c03800e003003001c0070006003001c007000009c7708000102000820000
abbrev lc:=0x7001c00c0000000000000c03800e003003001c0070006003001c00700000800008000102000820000
abbrev ld:=0x412905484941290524153ffa524829212a1290494092422a11502a416104104407801040842208204
abbrev lf:=0x41290548494129052415000a524829212a1290494092422a11502a416104104418701040842208204
abbrev lg:=0x41290548494129052415000a524829212a1290494092422a11502a416104104400001040842208204
abbrev lh:=0x2404902fff84041010408821010485fff1210904220bfff1208880240007082201010070000300102
abbrev li:=0x240490200004041010408821010484000121090422080001208880240000e82201010188000c80102
abbrev lj:=0x240490200004041010408821010484000121090422080001208880240000082201010000000000102
abbrev lk:=0x120248148092028809205414809242521fff24829104a41fffa440920841041100808000e0000c081
abbrev ll:=0x12024814809202880920541480924252100024829104a410002440920841041100808007100072081
abbrev lm:=0x12024814809202880920541480924252100024829104a410002440920841041100808000000000081
abbrev ln:=0xe003803800e007800e03fffff81c00e00e003800f001c00e003c00e0420420098786081080410040
abbrev lp:=0xe003803800e007800e000000001c00e00e003800f001c00e003c00e042042008787a081080410040
abbrev lq:=0xe003803800e007800e000000001c00e00e003800f001c00e003c00e0420420080002081080410040
abbrev lr:=0x851fff11408502287ffc180280110048048021004400880440117ffc1c000070202041022110400f
abbrev lu:=0x850000114085022800001802801100480480210044008804401140000380000e2020410221104070
abbrev lv:=0x85000011408502280000180280110048048021004400880440114000000000002020410221104000
abbrev lw:=0x1c006007001c00600180300607fffffffff007000c003801c003001801000084040638f104000820
abbrev lx:=0x1c006007001c00600180300600000000000007000c003801c0030018010000840405c70e04000820
abbrev ly:=0x1c006007001c00600180300600000000000007000c003801c0030018010000840404000004000820
abbrev lz:=0x800200202081fffa08220fffa0008004004021fffd0104087ffd009082007000078820403000780
abbrev ma:=0x800200202080000208220000200080040040200001010408000100908200880008482040c001800
abbrev mb:=0x8002002020800002082200002000800400402000010104080001009082000000000820400000000
abbrev md:=0x3001000c00300180040080180030018018ffffffffffffff800c00400800002020000009ccf2010
abbrev me:=0x3001000c0030018004008018003001801800000000000000000c00400800002020000006330c010
abbrev mf:=0x3001000c0030018004008018003001801800000000000000000c004008000020200000000000010
abbrev mg:=26525729
abbrev mh:=0xe00f003800e007803c07007800e007007000e003c007003ffffffc200210000100208110083870
abbrev mi:=0xe00f003800e007803c07007800e007007000e003c007003800000020021000010020811008278f
abbrev mj:=0xe00f003800e007803c07007800e007007000e003c0070038000000200210000100208110082000
abbrev ml:=0x1fff00000000007ffc000000000000000000000000000000003ffc1f80007e000000000000007f
abbrev mm:=0x1fff00000000007ffc000000000000000000000000000000003ffc1c000070000000000000000f
abbrev mo:=688036457
abbrev mq:=494262080
abbrev mr:=0x3ffffffff00c020600c0201803338010000800
abbrev ms:=0x3fffffffc0000000000000000fff8000000000
abbrev mt:=0x3fffffffc00000000000000003338000000000
abbrev mu:=0x3ff888213ff22027ff0904808c0070040c0008
abbrev mv:=0x3ff800003ff00007ff0000000f007c001e0000
abbrev mw:=0x3ff800003ff00007ff0000000c0070000c0000
abbrev mx:=0x380700c03ffffd81c030180700020c68010400
abbrev my:=0x380700c000000181c030180700027388010400
abbrev mz:=0x380700c000000181c030180700020008010400
abbrev nd:=0x20a41484a14853fd04a0b05418884207884104
abbrev nf:=0x20a41484a148500504a0b05418884218684104
abbrev ng:=0x20a41484a148500504a0b05418884200084104
abbrev nh:=0x5c01418c22c34447454c67477c874934a64b58c44d88e44f7115d37945d561785a75b8df8e1
abbrev ni:=0x3802016835048054462c78087495ca8cb44d60f4907917928d38146558d67d775975c85d8e2
abbrev nj:=0x3802016828036845053466487c964a4cb60e78f61049161265371489569669775a8db8e08e2
abbrev nl:=0xfff80000000000000000001fff00000000003fff0000000000007e000000001f8000f80000
abbrev nm:=0xfff80000000000000000001fff00000000003fff0000000000007000000000070000300000
abbrev nn:=0x700e0380e0383f8380e0700e2210858708220
abbrev np:=0x700e0380e038000380e0700e2210847908220
abbrev nq:=0x700e0380e038000380e0700e2210840108220
abbrev nr:=0x447ff12088ffc402004021ff0c0038204208f
abbrev nt:=0x44000120880004020040200003000620420b0
abbrev nv:=0x4400012088000402004020000000002042080
abbrev nx:=9724280832
abbrev ny:=9680453921
abbrev nz:=7516193223
abbrev oa:=6448750604
abbrev ob:=54539059200
abbrev oc:=46892494891
abbrev od:=24702092759
abbrev oe:=15036113806
abbrev og:=0xc0100601804047ffffffe010100020539e50
abbrev oh:=0xc010060180404000000000101000204c6190
abbrev oi:=0xc01006018040400000000010100020400010
abbrev oj:=0x6006416826c370474560c64d68e6cf710751
abbrev ol:=0x6006416826c37047456066476886c970a74b
abbrev oo:=0x380f01c0703c380701c0fff1008400221070
abbrev oq:=0x380f01c0703c380701c0e00100840022104f
abbrev os:=0x380f01c0703c380701c0e001008400221040
abbrev ot:=0x3803413024433c44056866476087496ca70b40f4506126536947157566d769881e8e18e2
abbrev ou:=0x2801c11822c320424520628858c4cd48e5cf5105517126536147556966d775b89e8a08e1
abbrev ov:=0x2001c11822432842c580c7cd78e84f8908d17927d38148558968d78187d979a85b89c8dd
abbrev ow:=0x7fffffffffc0000000000000000000000000000000000000001fffe0000000000000000
abbrev ox:=0x7fffffffffc0000000000000000000000000000000000000000388e0000000000000000
abbrev oy:=0x7001800700300c007001c00c00e0018003800c0060038039c7008010080004008041000
abbrev oz:=0x7001800700300c007001c00c00e0018003800c006003800000008010080004008041000
abbrev o0:=0x7ff00000ffc000000001ff0f003e000003f
abbrev o3:=0x7ff00000ffc000000001ff0c0038000000f
abbrev o6:=0x8821000220200009048083000c04120008
abbrev pa:=0x8821000220200009048080000004000008
abbrev pb:=0x1fff800000fff80000000000001fffc0000007ffc00000000f8000fc00000f001f80
abbrev pc:=0x1fff800000fff80000000000001fffc0000007ffc000000007000078000003000780
abbrev pd:=15978300
abbrev pe:=0x400c27c678784880988a8cb34c3ce7927d38148558968d77d879985a81b89c8dd
abbrev pf:=183084
abbrev pg:=903089472
abbrev ph:=889195893
abbrev pk:=834931776
abbrev pl:=749912108
abbrev pm:=637536678
abbrev pn:=630458725
abbrev po:=56922213749
abbrev pp:=52626395136
abbrev pt:=49085337600
abbrev pu:=42530245056
abbrev pv:=41406171332
abbrev pw:=39393038348
abbrev px:=27924104832
abbrev py:=26844857617
abbrev ra:=11811205835
abbrev rb:=0x3407c21c34c46453c684854a6cb40c4cd88e54f5907115927946177188da89e
abbrev rc:=0x3fffff800000000000000000000000000000000000001fffc000000000000
abbrev rd:=0x3fffff8000000000000000000000000000000000000018784000000000000
abbrev re:=0x3ff000000000000000000000000000000000000000001ff00000000000000
abbrev rf:=0x3ff0000000000000000000000000000000000000000007800000000000000
abbrev rg:=7340060
abbrev rh:=0x3ffffc000000000000007fe0000000
abbrev ri:=0x3ffffc000000000000000c60000000
abbrev rj:=0x300c020600c020180ccc0010000800
abbrev rk:=0x300c020600c0201800000010000800
abbrev rl:=0x401c67cc78d80e84f8908d17927d38148558968d77d879981a85b89c8dd
abbrev rm:=9680502817
abbrev rn:=903303221
abbrev ro:=4301259340
abbrev rp:=6656025
abbrev rq:=0x7fffffffff000000000000000000000000000000003ffff00000000
abbrev rr:=0x7fffffffff00000000000000000000000000000000238f100000000
abbrev rt:=55629843648
abbrev ru:=45812809728
abbrev rv:=39728449893
abbrev rx:=32212256670
abbrev ry:=23997187456
abbrev rz:=20406076608
abbrev sc:=16110120960
abbrev sd:=14913024
abbrev se:=11814088704
abbrev sf:=11811160779
abbrev sg:=1311045
abbrev sh:=0x3f80000000000000018600000
abbrev si:=0x3f80000000000000007800000
abbrev sj:=954433536
abbrev sk:=835129344
abbrev sl:=511305600
abbrev sn:=218157888
abbrev so:=9663713289
abbrev sp:=11714604
abbrev sq:=0xfff00000000000fff8000000000000000000007f0007e000
abbrev sr:=0xfff00000000000fff8000000000000000000000e0000c000
abbrev ss:=0x8808418027c37848c528624758c54d50e4cf4905d17186d9
abbrev su:=0x7ffffffe0000000001fffc0
abbrev sv:=0x7ffffffe000000000139e40
abbrev sw:=7604061
abbrev sx:=63265308672
abbrev sy:=6295564
abbrev s2:=59993190455
abbrev s3:=59992968640
abbrev s4:=56922213696
abbrev s6:=55848419328
abbrev s7:=52626197568
abbrev s8:=50164064302
abbrev s9:=47244823340
abbrev ta:=44711283305
abbrev tb:=3727374
abbrev tc:=31632773120
abbrev td:=30541874944
abbrev te:=30541873152
abbrev tf:=30072112896
abbrev tg:=24702185472
abbrev th:=24702092736
abbrev ti:=22554084672
abbrev tj:=15270993920
abbrev tk:=15267323904
abbrev tm:=1425425
abbrev tn:=14180208640
abbrev tp:=10737418890
abbrev tq:=0xffffffffffffff80000000000000000000000ffffe000
abbrev tr:=0xffffffffffffff800000000000000000000009ccf2000
abbrev ts:=0xa28a279e59a59e59e28a29248e38a59649659669a69a6
abbrev tu:=0x4c07c21c33446455468483ca6cb58c88e7117946178da
abbrev tv:=0x20050180338468548778930a60b58d88f7117d56578db
abbrev tw:=0x41001040040040040000000040000001040040041001
abbrev tx:=0x41001000040000000000000040000000040040040001
abbrev ty:=0x41000001041040000000001001001000001000001001
abbrev tz:=0x41000001041001000000040001001000001000041000
abbrev ua:=0x40041040000040000000000000000000041001000040
abbrev ub:=0x40040040000001000040000001001000040001001041
abbrev uc:=0x1000041000000040001041000000041000000000040
abbrev ud:=0x1000000000000000000041000040040000040001040
abbrev ue:=920128896
abbrev uf:=0xffffffffffffff
abbrev ug:=0x4c04815825435045c51c628834c40e65871a7de8a0
abbrev uh:=0x238e28a49218a2
abbrev ui:=0x41000041040041000001040000001000001040001
abbrev uj:=0x41000001000041000000000040040000041000000
abbrev uk:=0x40040000041000000040000000000001001040040
abbrev ul:=0x40001000001040041000000001040000000000000
abbrev um:=9665036289
abbrev uo:=6442475526
abbrev uq:=6442451596
abbrev ur:=4297068556
abbrev ut:=0x121242ffc421091092ffc922400c2101006002
abbrev uu:=0x1212420004210910920009224003a101019002
abbrev uv:=0x12124200042109109200092240002101000002
abbrev uw:=0x90921485214868a49527fe924441080800181
abbrev ux:=0x90921485214868a4952400924441080800e41
abbrev uy:=0x90921485214868a4952400924441080800001
abbrev uz:=64440241980
abbrev va:=59978550775
abbrev vb:=49085337645
abbrev vc:=49073541120
abbrev vd:=49073359680
abbrev ve:=48318569280
abbrev vf:=48318566445
abbrev vg:=47256354816
abbrev vh:=44711280681
abbrev vi:=42540468711
abbrev vj:=39738149221
abbrev vk:=32723560320
abbrev vl:=30064772892
abbrev vm:=27917289114
abbrev vn:=20805
abbrev vo:=15267266560
abbrev vp:=13962052416
abbrev vq:=10740040320
abbrev vr:=0x6006416826c3704745
abbrev vs:=0x3063473883c940a44b
abbrev vt:=0x1401412c62c744c44d5d25d37587598de8df
abbrev vu:=971480640
abbrev vv:=889409589
abbrev vw:=783998976
abbrev vx:=715825152
abbrev vy:=6657600
abbrev vz:=620759360
abbrev wc:=357827904
abbrev wd:=221564928
abbrev we:=9666072576
abbrev wf:=7516193216
abbrev wg:=0xffc000000000ffc000000f800001f000
abbrev wh:=0xffc000000000ffc000000c0000006000
abbrev wi:=0x40000000
abbrev wj:=0x1ff000000000003f
abbrev wk:=0x1ff0000000000030
abbrev wl:=0x7fffffc000000000000000000001fff
abbrev wm:=0x7fffffc000000000000000000001870
abbrev wn:=7454748
abbrev wo:=5768598
abbrev wp:=1597446
abbrev wq:=0x8a49249659659649659259628a28a4
abbrev wr:=0x4804c15825435045c528840e71a8a0
abbrev wt:=0x1001041041
abbrev wu:=0x1000040040
abbrev wv:=0x1000000001
abbrev ww:=0x40041000041000000000000000040
abbrev wx:=0x40001001040001000001001000000
abbrev wy:=0x228a28a49249659659648a28a28e4
abbrev wz:=0x20820820820820820820820820820
abbrev xd:=920128950
abbrev xe:=886050048
abbrev xf:=851971200
abbrev xg:=151031817
abbrev xh:=104025
abbrev xi:=0x1040040040041000000000000001
abbrev xj:=0x1000041001000041000040001000
abbrev xk:=0x1000040000040041040000041000
abbrev xl:=65498505024
abbrev xm:=64356331520
abbrev xn:=61083746304
abbrev xo:=58902187446
abbrev xp:=51266718703
abbrev xq:=49085156205
abbrev xr:=47994552320
abbrev xt:=46892494848
abbrev xu:=46892321515
abbrev xv:=41542483980
abbrev xw:=39728599077
abbrev xx:=39728599040
abbrev xy:=39399325696
abbrev xz:=38654843456
abbrev ya:=30072112924
abbrev yc:=28998219456
abbrev yd:=26047791104
abbrev ye:=25081939392
abbrev yf:=24702185495
abbrev yg:=16361779200
abbrev yh:=14176801600
abbrev yi:=13958697792
abbrev yj:=12888096768
abbrev yk:=0x8e08a4965
abbrev yl:=0x8a28a49249659659648a28a28e4
abbrev ym:=0x8a28a49249659659648628a28e4
abbrev yn:=0x8a28a48e49659659648a18a28e4
abbrev yo:=0x40000001000041001040000041
abbrev yp:=0x1041040001000
abbrev yq:=6923930
abbrev yr:=6922266
abbrev yu:=5324820
abbrev yv:=4527168
abbrev yw:=0x41000
abbrev yx:=0x3ffff
abbrev yy:=0x1040040040000040000000001
abbrev yz:=9663709187
abbrev zd:=8633450530
abbrev ze:=8589984002
abbrev zf:=8589934850
abbrev zg:=7516221447
abbrev zh:=6442459788
abbrev zi:=1124073763
abbrev zj:=1039404925
abbrev zk:=1022607420
abbrev zl:=0xffffffff
abbrev zm:=0x9619659a69a69a69248a1865
abbrev zn:=0x41001041040000040000000
abbrev zo:=0x40041001040040001000041
abbrev zp:=0x40000041001041041040001
abbrev zq:=0x1001000000000040000000
abbrev zr:=0x1000041001041001040000
abbrev zt:=766958445
abbrev zu:=647498150
abbrev zv:=630607909
abbrev zw:=494260224
abbrev zx:=374867328
abbrev zy:=37449
abbrev zz:=0x1040001
abbrev L0:=7987230
abbrev L3:=6817408
abbrev L6:=2396169
abbrev St:=0x40040001001000001001
abbrev aa0:=0x40001041040000000000
abbrev aa1:=0x249249218e49238e3863
abbrev aa2:=0x228a69a38e49249618a6
abbrev aa3:=0x218a49249249248628a4
abbrev aa4:=0x1000040000001040040
abbrev aa5:=0x1000001000000000001
abbrev aa6:=0x1000000001000000000
abbrev aa7:=(gf,5)
abbrev aa8:=(fe,6)
abbrev aa9:=(ez,6)
abbrev ab0:=(dr,10)
abbrev ab1:=(845,5)
abbrev ab2:=(ic,7)
abbrev ab3:=(fj,6)
abbrev ab4:=(910,5)
abbrev ab5:=(rg,5)
abbrev ab6:=(gp,6)
abbrev ab7:=(pk,6)
abbrev ab8:=(pf,6)
abbrev ab9:=(jx,5)
abbrev ac0:=(jb,6)
abbrev ac1:=(ir,7)
abbrev ac2:=(gp,7)
abbrev ac3:=(gc,7)
abbrev ac4:=(eh,9)
lemma f5:Y.all (fun x=>(Nat.land x a9==x)&&(x != 0)&&(x != a9))=true:=by decide +kernel
lemma g0:Y.Nodup:=by decide +kernel
abbrev Qi:List (ℕ×ℕ):=[]
abbrev Qj:List (ℕ×ℕ):=[]
abbrev Qk:=[(sj,6),(ke,6),(sk,6)]
abbrev Pj:List (ℕ×ℕ):=[]
abbrev Pk:=[ac0]
abbrev Pl:=[aa8,ac0,(ij,6),ab6,(sn,6),ab8,(vn,4),(xg,4),(mo,7),ab2]
abbrev Pm:=[(sp,6)]
abbrev Ps:List (ℕ×ℕ):=[]
abbrev Pn:=[aa8,(xh,5)]
abbrev Ex:=aw
abbrev Ht:List (ℕ×ℕ):=[]
abbrev Hu:=[(sf,6)]
abbrev Fr:=[aa9,ac0,(ij,6),(ke,6),(xg,4),(L6,4),(83906565,4),(sp,6),(wd,6),(pl,8),(zv,7)]
abbrev Ga:=aw
abbrev Gb:=aw
abbrev Po:List (ℕ×ℕ):=[]
abbrev Pp:=[ab6,(vd,7)]
abbrev Pq:=[ab2]
abbrev Pr:List (ℕ×ℕ):=[]
abbrev Qc:=[ab1]
abbrev Ig:List (ℕ×ℕ):=[]
abbrev Kb:=[ac3,aa7,(uo,5),(tp,5),ab9,ab4,(58254,7)]
abbrev Ff:=[ab6,ab2,(rv,6),(ja,6),(vd,7),(vh,5),(it,9)]
abbrev Fg:=[ab6,ab2,(rv,6),(ja,6),(vd,7),(vh,5)]
abbrev Pt:=[(vp,6),(48330178605,7),(vj,7),(pn,7),(fb,9)]
abbrev Pu:List (ℕ×ℕ):=[]
abbrev Pv:=[aa9,(L6,4),(so,5),(gg,6)]
abbrev Pw:=[(pg,8)]
abbrev Px:=[(so,5)]
abbrev Py:List (ℕ×ℕ):=[]
abbrev Pz:=[(pn,7),(1365,5),ab7]
abbrev Qa:List (ℕ×ℕ):=[]
abbrev Qb:List (ℕ×ℕ):=[]
abbrev Hg:List (ℕ×ℕ):=[]
abbrev Hh:=[ab7,ab6,(pn,7),(xe,6)]
abbrev If:=[(fe,7)]
abbrev Ew:=[aa9,aa8,(ir,8),(vn,4),(yv,4),(vy,6),(rp,6),(wn,5)]
abbrev Fq:=[aa9,aa8,ac1,(vn,4),(yv,4),(vy,6),(rp,6),(wn,5),ab1]
abbrev Fw:=[aa9,aa8,ac1,(vn,4),(yv,4),(vy,6),(rp,6),(wn,5),ab5]
abbrev Fx:=[aa9,aa8,ac1,(vn,4),(yv,4),(vy,6),(rp,6),(wn,5)]
abbrev Hi:List (ℕ×ℕ):=[]
abbrev Hj:=[(yj,5),ac3]
abbrev Hk:=[(fr,9)]
abbrev Hl:=[ab5]
abbrev Hm:=[(gc,8)]
abbrev Hn:=be
abbrev Ho:List (ℕ×ℕ):=[]
abbrev Hp:List (ℕ×ℕ):=[]
abbrev Hq:List (ℕ×ℕ):=[]
abbrev Jv:List (ℕ×ℕ):=[]
abbrev Fj:=[(ez,7),(rp,8),(wn,5),(L6,4)]
abbrev Fk:=be
abbrev Hr:=[(ei,9)]
abbrev Fd:=[(fc,7),(ei,8),(so,5),aa9,aa7,(wp,5),ac3,(tb,6),(kt,7)]
abbrev Fe:=[(fc,7),(ei,8),(so,5),aa9,aa7,(wp,5),ac3,(tb,6)]
abbrev Hs:=[ac2,(2860,5),ab1]
abbrev Hv:=[(ru,7),(xr,8)]
abbrev Hw:=[(tj,9)]
abbrev Hx:=[(tk,8)]
abbrev Hy:List (ℕ×ℕ):=[]
abbrev Hz:=[(xr,8),(vo,5),(tk,7)]
abbrev Ia:=[(xx,5)]
abbrev Fn:=[(ez,7),(we,5),(gg,8)]
abbrev Fo:=[(ez,7),(we,5),(gg,7)]
abbrev Ib:=[(xx,5),(ke,7),(vg,6),(vc,8),(tn,9)]
abbrev Ic:=[(ei,9),(zg,7),(tb,7),(se,6)]
abbrev Id:=[(jm,9)]
abbrev Ie:=[(fr,9)]
abbrev Fb:=[ac3,aa7,(wp,5),ab5,(yu,5),(yr,6),(jm,8),(uo,5),(tb,6),(L0,9)]
abbrev Fc:=[ac3,aa7,(wp,5),ab5,(yu,5),(yr,6),(jm,8),(uo,5),(tb,6)]
abbrev Fu:=ax
abbrev Fv:=ax
abbrev Ih:=[(zk,10),(pd,10)]
abbrev Ii:List (ℕ×ℕ):=[]
abbrev Ij:List (ℕ×ℕ):=[]
abbrev Ik:=[(sf,6),(ta,8)]
abbrev Il:=[ab2,(1022361660,8),(971247168,8),(494143296,8),(sw,8),(766774125,9)]
abbrev Im:=[(vu,10),(zj,11)]
abbrev In:=[(pf,8)]
abbrev Io:=[(fe,7),ab2,ac0]
abbrev Ip:=[(fe,8)]
abbrev Ey:=[(fe,7),(vn,5),ac0,(ij,7),ab6,(pf,7)]
abbrev Ez:=[(fe,7),(vn,5),ac0,(ij,6),ab6,(pf,7)]
abbrev Iq:=[(sp,6),aa9,(wd,6),(pn,8),(dx,10),(zv,7)]
abbrev Ir:=[(zt,11)]
abbrev Is:=[(ej,10),(zw,9)]
abbrev It:=ay
abbrev Iu:=[ab5,ab1]
abbrev Iv:=[(sw,9)]
abbrev Iw:=[(L3,5)]
abbrev Ix:=[(3461965,9)]
abbrev Iy:=[(fe,7),(yu,5),(vn,5),ab1,(rp,6),aa9]
abbrev Iz:=[(mq,10)]
abbrev Ja:=bd
abbrev Jb:=[(fs,9)]
abbrev Kj:=[ac2,(vz,5),ab8]
abbrev Kk:=[(ic,8),aa8,(sn,6),ab8]
abbrev Kl:=[(ic,8),(vz,5),(2860,5),ab1,ac2]
abbrev Ev:=[ac1,(gh,8),ac4,(et,9),(dx,10),(ej,9),(mo,7),ab7,(sn,6),(sd,6),ab8,aa8,ab2,(ph,8),(vv,7),(rn,9),(mq,9),(pd,9)]
abbrev Fp:=[ac1,(gh,8),ac4,(et,9),(dx,9),(ej,10),(mo,7),ab7,(sn,6),(sd,6),ab8,aa8,ab2,(ph,7),(vv,7),(rn,9),(mq,9),(pd,9)]
abbrev Fy:=[ac1,(gh,8),ac4,(et,9),(dx,9),(ej,9),(mo,7),ab7,(sn,6),(sd,6),ab8,aa8,ab2,(ph,7),(vv,7),(rn,9),(mq,9),(pd,9),(pg,9)]
abbrev Fz:=[ac1,(gh,8),ac4,(et,9),(dx,9),(ej,9),(mo,7),ab7,(sn,6),(sd,6),ab8,aa8,ab2,(ph,7),(vv,7),(rn,9),(mq,9),(pd,9)]
abbrev Jc:=[(el,10),(ep,10)]
abbrev Jd:=[(tg,9),(sc,9)]
abbrev Je:=[(fs,9),(ep,10)]
abbrev Jf:=[(ep,10),(el,10)]
abbrev Jg:=[(tg,9)]
abbrev Jh:=[(sc,9)]
abbrev Ji:=[(L0,9)]
abbrev Jj:=[(fs,9)]
abbrev Jk:=[(se,6),(fr,8),(jm,8),(yf,9),aa9,(yr,6),(kt,6),(gg,6),ab3,(fc,6),(jn,6),(jo,8),(31146233885,9)]
abbrev Jl:=[ab1,(sf,6),(15032386432,5),ab4,(ja,7),(nz,7)]
abbrev Jm:=[(gv,9)]
abbrev Jn:=[(er,10),(ik,10)]
abbrev Jo:=[(jo,9)]
abbrev Jp:=[(L3,5),(tf,6)]
abbrev Jq:=[(ku,9)]
abbrev Jr:=[(jo,9)]
abbrev Di:=[aa7]
abbrev Dj:=[aa7,(tp,5),ab4,(kt,7),(ii,8)]
abbrev Fh:=[(jo,8),(ja,6),(gg,6),(wf,5),aa7,(yi,7),(gw,10)]
abbrev Fi:=[(jo,8),(ja,6),(gg,6),(wf,5),aa7,(yi,7)]
abbrev Js:=[(13089374208,5)]
abbrev Jt:=[(vw,9)]
abbrev Ju:=[(gg,7),(vc,8),(vf,8),(ij,7),(jb,7),(xg,4)]
abbrev Jw:List (ℕ×ℕ):=[]
abbrev Jx:=[(vw,9)]
abbrev Jy:=[(tj,9)]
abbrev Jz:=[(vg,6),(238608384,7),(vx,7)]
abbrev Ka:=[(ik,10),(er,10)]
abbrev Kc:=[(dx,10),(it,9)]
abbrev Kd:=[(ku,9)]
abbrev Ke:=[(gg,8)]
abbrev Kf:List (ℕ×ℕ):=[]
abbrev Kg:=[(gg,7),aa8,(zg,7),(gw,8)]
abbrev Kh:=[(ik,10),(dx,10)]
abbrev Ki:=[(ik,10)]
abbrev Km:=bc
abbrev Kn:=bc
abbrev Ko:=[(er,10)]
abbrev Kp:=bc
abbrev Kq:=[(yh,8),(vh,5),(fb,9),(dx,9),(rv,6),ac0,(ij,6),ab8,(vf,8),(ku,8)]
abbrev Kr:=aN
abbrev Ks:=[(fv,9)]
abbrev Kt:=[(px,8)]
abbrev Ku:=[(27924104858,9)]
abbrev Fa:=[ab3,(vq,5),ab9,(1430,5),(px,7),(jn,7),(wo,8),aa7,ab4,(tp,5)]
abbrev Fs:=[ab3,(vq,5),ab9,(1430,5),(px,7),(jn,7),(fv,9),aa7]
abbrev Ft:=[ab3,(vq,5),ab9,(1430,5),(px,7),(jn,7)]
abbrev Kv:=[(fv,9),(kr,8),(jn,6)]
abbrev Kw:=[ab5,(kr,9)]
abbrev Kx:=[aa7,ab9,ab5,ab4,ab3,(jm,8)]
abbrev Er:=[ab3,(jm,8),(ii,6),(kt,6),(jn,6),(vl,5),(vm,5),(tf,6),(iv,8),aa7,ab5,ab9,ab4]
abbrev Es:=[ab3,(jm,8),(ii,6),(kt,6),(jn,6),(vl,5),(vm,5),(tf,6),(iv,8)]
abbrev Ky:=[(61218229824,9)]
abbrev Kz:=[(gh,9)]
abbrev La:=[(gh,8),(sj,6),(pp,7),(sk,6)]
abbrev Lb:=[(ke,7),(sk,6),(pp,6),(sj,6)]
abbrev Lc:=[(ke,8)]
abbrev Ld:=[(426086400,8)]
abbrev Le:=[(ke,7),(we,5),(pp,6),(sk,6)]
abbrev Lf:=[(fh,10)]
abbrev Lg:=[(xn,8)]
abbrev Lh:=[(jb,7),(xt,8)]
abbrev Li:=[(61218463296,10)]
abbrev Lj:=[(pp,6),(sd,7)]
abbrev Lk:=[(gg,6),(83906565,4),(ij,7),(xw,7)]
abbrev Ll:=[(ij,6),(gg,6)]
abbrev Lm:=[(44023582761,7),(so,5),(ij,6)]
abbrev Ln:=[(tn,8),(14176800768,6),(wd,6),(te,7)]
abbrev Lo:=[(po,10)]
abbrev Lp:=[(eh,10)]
abbrev Lq:=bd
abbrev Lr:=[(nz,7),ac2,(pm,7),(pu,8),(rv,6)]
abbrev Ls:=[(fg,10)]
abbrev Lt:=aF
abbrev Lu:=[(13634868,8)]
abbrev Fl:=[(vo,5),(ru,7)]
abbrev Fm:=[(vo,5)]
abbrev Lv:=[(s7,6),(pg,8),ab7,(s4,8),(ue,8),(fg,9),(pu,7)]
abbrev Lw:=[(zx,8)]
abbrev Lx:=[(od,10)]
abbrev Ly:=[(wo,8)]
abbrev Lz:=[(fg,10)]
abbrev Ma:=aN
abbrev Mb:=[ab9,(1430,5),(ob,6),ab3,(xd,9),(6543114624,5),(th,8),(xf,6),(iz,9)]
abbrev Mc:=[(ti,8)]
abbrev Md:=[(wc,8)]
abbrev Me:=bd
abbrev Mf:=aF
abbrev Mg:=ay
abbrev Mh:=[ac4,(s7,6),ab6,(vj,7),(pn,7),(iz,9),(po,9)]
abbrev Mi:=[(fg,10),(ph,8),(ye,8)]
abbrev Mj:=aF
abbrev Mk:=[(kr,9),(ue,9)]
abbrev Ml:=[(kr,8),(wf,5),ab3,(po,9),(ry,8),(fg,9)]
abbrev Mm:=[(va,11)]
abbrev Mn:=aN
abbrev Mo:=[(pu,7),(iz,9),(xd,9),ac4,(po,9),(ob,6),(s7,6),(ph,7),(xe,6),(xf,6),(vj,7),ab6,(23997186048,6),(nz,6),(55848206388,6),(pm,6),(24696063447,7),(7635468736,7),(zu,7),(od,9)]
abbrev Cr:=[(vf,8),(sx,8),(fr,8),(yh,8),(gh,8),(771943342,9),(yc,9),(oc,9),(xq,10),(xd,9),(yf,9),(1056698302,12),(ec,11),(ea,11),(uz,10),(32723437440,10),(dn,12),(s2,12),(eb,12),(pn,7),(25088061440,9),(44034333248,7),(ej,9),(ku,8),(od,9),(46903590912,7),(mo,7),(sk,6),(ii,6),(fc,6)]
abbrev Cs:=[(gu,8),(kb,8),(fr,8)]
abbrev Ct:=[(yg,11)]
abbrev Cu:=[(jb,7),(ij,7),(sp,8),(766955520,9)]
abbrev Cv:=az
abbrev Cw:=[(s6,8),(886259712,8),(te,7)]
abbrev Cx:=az
abbrev Cy:=[(xn,8),(sj,8),(s6,7),(vg,6)]
abbrev Cz:=az
abbrev Da:=[(ke,7),(jb,7),(ij,7),(ez,7),(wd,6),(sp,6)]
abbrev Db:=[(sc,9),(dz,10),(pt,10),(704815104,5),(ru,7),(se,7),(vx,7),(gq,10)]
abbrev Dc:=[ab0,(eb,12),(ea,11),(7633661952,7),(xw,7),(ks,9),(s8,10),(fg,10),(ej,9),(nz,6)]
abbrev Dd:=[(rz,7),(ob,7),(s7,6),(xf,6),ab7]
abbrev De:=[(ue,9),(55848209664,7),(ry,9),(pg,9),(s4,9),(rt,10),(ob,6)]
abbrev Df:List (ℕ×ℕ):=[]
abbrev Dg:=[(iv,9),(L3,5),(tf,6),(wo,8),(rx,9),(vm,5)]
abbrev Dh:=[(dr,11)]
abbrev Dk:=[(fv,10)]
abbrev Dl:=[(dr,11)]
abbrev Dm:=[(ii,8),(yj,5),(fr,9),(15036113792,9)]
abbrev Dn:=[(oe,11)]
abbrev Do:=[(el,11)]
abbrev Dp:=[(kt,6),(el,10),ab0,(gw,9),ac3,(58254,7),(tp,5),(uo,5),ab9,(yu,5),(wp,5),ab4,(yr,6),ab3,(7989150,10),(tb,6)]
abbrev Dq:=[(it,10)]
abbrev Dr:=[(ks,10)]
abbrev Ds:=[(pm,8),(7633633728,8),ac2,(nz,7)]
abbrev Dt:=[(fg,11)]
abbrev Du:=[(gv,10)]
abbrev Dv:=[(ja,7),ac2,(ta,8),(vz,5),ab1,(14176748352,7),(it,9),(rv,6)]
abbrev Dw:=[(fb,11)]
abbrev Dx:=[(vz,5),(gv,9),(fg,10),(sf,6),(nz,7),(pm,7),ac2,(ta,8),(pu,8),ab4,(2860,5),(it,9),(ks,9)]
abbrev Dy:=[(en,12)]
abbrev Dz:=[(fv,9),(13962105664,9),(dn,12),(ec,11),(uz,10),(63265312384,10),(s8,10),(yc,9)]
abbrev Ea:=[ab0,(31146116928,9)]
abbrev Eb:=[ab0,(th,9)]
abbrev Ec:=[ab0,(gv,9)]
abbrev Ed:=ay
abbrev Ee:=[(sw,9)]
abbrev Ef:=ay
abbrev Eg:=[ab5,(sg,5),ab1,(vl,5)]
abbrev Eh:=[ab0,(ey,10)]
abbrev Et:=[(rz,6),(vp,6),(ja,6),ab0,(od,9),(ey,9),(1365,5)]
abbrev Eu:=[(rz,6),(vp,6),(ja,6),ab0,(od,9),(ey,9)]
abbrev Ei:=[(zw,9),(ik,10),(vu,10),(dx,10),ac4,(oc,9),(s2,12),(16357848000,10),(33814218688,11)]
abbrev Ej:=[(s2,12),(oc,9),(L0,9),ab0,(dy,10),(15267324800,9),(988524160,10)]
abbrev Ek:=[(xt,8),(uz,10),(zk,10),(sd,7),(ew,11),(s2,12),(s9,9)]
abbrev El:=[(zx,8),(374956032,8),(234939264,8)]
abbrev Em:=[(ry,9),(ye,8),(ti,8),(wc,8)]
abbrev En:List (ℕ×ℕ):=[]
abbrev Eo:=[(ve,9)]
abbrev Ep:=[(pl,9)]
abbrev Eq:=[(sk,6),(gh,9),(ob,6),(sx,9),(64340865024,10),(gq,10)]
lemma c4:((((((((((U (V 0x5c04815825434c45057466077086c964a68b44c44d40e4505125d35d45d669875975a75c8de8df8a08e2) sj fe Y Y)&&(U (V jr) ke fe Y Y))&&(U (V 0x4003413024433843c53863474083c930a44b58c4cd48e5cf5105517126536147556966d769871a75b89e8a08e1) sk ez Y Y))&&(U (V 0x1801c12822032442c54864c758850954a5cb40e40f7987d989a81b85c8dd8608a1) vf gh Y Y))&&((((U (V 0x401c67cc78d80e84f8908d14d2658) sx gh Y Y)&&(U (V 0x30018160230348478540628770848958a88b34c58d64e40f4d07d14d26d459585765871971b81d7de89f8a1) fr gh Y Y))&&(U (V 0x3404c26437c41c54067c758870988a88b48e60f79079169581681785c85d8e2) yh gh Y Y))&&(U (V js) jb fe Y Y)))&&((((U (V ot) ij fe Y Y)&&(U (V fm) gp fe Y Y))&&(U (V 0x6006416826c37047456126536946d5716757) sn fe Y Y))&&(U (V il) pf fe Y Y)))&&((((U (V 0x20038150368480530748960a78b4cf6507d16d685789d) vn 455 Y Y)&&(U (V 0x6013021834847856c73c854a84b60c64d64e6cf4d07d16126936546d565681771989d89f8a0) xg 455 Y Y))&&(U (V 0x3014821837846053c754884a6cb48c38d50e54f8106915137d66576998dc81f) ic mo Y Y))&&(U (V iq) 771943342 dx Y Y)))&&(((((((U (V 0x4813021836047855473c86ca84b48c4cd4ce54f6507d151369681769989d81f) L6 455 Y Y)&&(U (V 0x60130218348478530668738838950a80b60c64d64e68f4d07d16126d36946556568577196da89d89f8a08a1) 83906565 455 Y Y))&&(U (V il) sp ez Y Y))&&(U (V ol) wd ez Y Y))&&((((U (V ni) zv ir Y Y)&&(U (V 0x3803c13024433444056866c760874964a70b44d40f6127536947156d665781885979a8db7dc89d) pl ra bp bh))&&(Y.all (fun a=>a==di||bl.contains a)))&&([dj,di,dc].all (fun r=>(di::[dj,dc]).contains r))))&&((((Y.all (fun a=>a==dj||bp.contains a))&&([dj,dc].all (fun r=>(dj::[dc]).contains r)))&&(Y.all (fun a=>a==dc||bq.contains a)))&&([dc].all (fun r=>(dc::[]).contains r))))&&((((U (V 0x4003813023434443c54463074083893ca34b58c50d48e4cf5d05518928137947d58d68578188597da8db79c89d) yc et Y Y)&&(U (V 0x401c17c23434c46457c620780838950a68b34c38d84e5506d18127d37948558166176586998da8dc7de8a0) oc et Y Y))&&(U (V fo) vp ez Y Y))&&(U (V 0x8407c18c28037848858067c78888c984a78b54c4cd5ce50f4905918d27d37948958168577987d981a85b89c8dd85e8e08e18e2) 48330178605 ir Y Y))))&&(((((((U (V 0x2003818035046852c64476888c95ca74b74c74d68e78f4906116127536947d57566578d879981a85b7dc85d8df8a1) vj ir Y Y)&&(U (V ka) pn ir Y Y))&&(U (V 0x7807813021834846058c66074482c95ca74b80c80d44f5106917d27938146157966578588d975b85c89e8e1) vd mo Y Y))&&(U (V 0x2001c11822c32442858067c77888c984a88b80c7cd78e84f8908d17927d38148d58568978187d979a89b8dc85d) rv fe Y Y))&&((((U (V ov) ja fe Y Y)&&(U (V 0x8407c18028c37848856c664768874960a70b8cc7cd80e88f8507917526536947156d66178987d981a79b8dc85d8de8a1) vh xh Y Y))&&(U (V pe) gc fe bf bf))&&(U (V kk) gf 845 bf bf)))&&((((U (V pe) uo zy bf bf)&&(U (V rl) tp zy bf bf))&&(U (V kk) jx zy bf bf))&&(U (V iq) 910 845 bf bf)))&&((((U (V iq) 58254 fe bf bf)&&(U (V 0x3802018028035046853c624784880954a6cb3cd78e78f4906117928137d485581665779885989a7db81c81d8e08a1) it gw bq bf))&&([dc,db,da].all (fun r=>(dc::[db,da]).contains r)))&&(Y.all (fun a=>a==db||bi.contains a)))))&&((((((([db,da].all (fun r=>(db::[da]).contains r))&&(Y.all (fun a=>a==da||bk.contains a)))&&([da].all (fun r=>(da::[]).contains r)))&&(U (V 0xc23063473c838940a44b7927d38548158968d77987d981a85b89c8dd860) so sg bf bf))&&((((U (V 0xc22483ce7927d38548158968d77987d981a85b89c8dd860) gg ez Y Y)&&(U (V jz) pg ei bk bf))&&(U (V 0x4003c134230338444528624724828958c54d4ce48f5105d17126d36546156967578988597da79b81c8dd) rp fc bg bf))&&(U (V 0x30118248360478538750968a80b4cf6507d161265369459571689771b85d8a1) 1365 sg bl bf)))&&((((U (V ou) pk ez Y Y)&&(U (V fm) gp fe bh bf))&&(U (V 0x7006016827436446c56467076886c960a74b58c48d50e5cf4d05516126536947557166d765871975b89e89f8e1) xe ez Y Y))&&([dm,dj,di,dc,dg,da].all (fun r=>(dc::[dm,dj,di,dg,da]).contains r))))&&((((Y.all (fun a=>a==dm||bo.contains a))&&([dm,dj,di,dg,da].all (fun r=>(dm::[dj,di,dg,da]).contains r)))&&([dj,di,dg,da].all (fun r=>(dj::[di,dg,da]).contains r)))&&([di,dg,da].all (fun r=>(di::[dg,da]).contains r)))))=true:=by decide +kernel
lemma b7:((((((((((Y.all (fun a=>a==dg||br.contains a))&&([dg,da].all (fun r=>(dg::[da]).contains r)))&&(U (V iq) xd eh Y Y))&&(U (V 0xc11433063c738844940a34b44d44f5535d579885981a8db89c7dd8df8e1) yf eh Y Y))&&((((U (V 0x28040158210370488530748828960a78b4ce40f6507d159569681771b85d8a1) yv 455 Y Y)&&(U (V wr) vy fe Y Y))&&(U (V wr) rp ez Y Y))&&(U (V 0x5002016826833848055462476c86893ca84b58c3cd70e70f8915536146157976997dd85f860) wn xh Y Y)))&&((((U (V 0x2001c11822432842c538c51269881e) 845 845 bh bf)&&(U (V 0x5004815825434c45c55865074c854948a5cb4cc58d48e54f5105d169869971a81e81f8a0) rg 845 bo bf))&&([63,4032,dm].all (fun r=>(dm::[63,4032]).contains r)))&&(Y.all (fun a=>a==4032||bh.contains a))))&&(((([63,4032].all (fun r=>(4032::[63]).contains r))&&(Y.all (fun a=>a==63||bf.contains a)))&&([63].all (fun r=>(63::[]).contains r)))&&(U (V 0x8407818027c38848c55464875084c958a5cb7cc84d80e78f8908d17927d38148558968d77d885981a79b89c8dd) yj sg bj bf)))&&(((((((bu.all (fun a=>bj.contains a))&&(U (V kg) fr fr bv bu))&&(cc.all (fun a=>bo.contains a)))&&(U (V 0x7808817c28038448c528728828948c58d4ce50f5505d17928538947d58168d771971a71b) gc gu bR cc))&&((((U (V 0x3803c134230340444520624724834c3ce6926d36546157167578188597da79b89c8dd85e81f860) ez fc bg bf)&&(cd.all (fun a=>bg.contains a)))&&(U (V 0x401010c21c628724864c70d6ce68f6107517126136946d56567577d889985a81b79c8dd7de89f) rp fj cf bx))&&(cf.all (fun a=>bg.contains a))))&&((((bg.all (fun a=>a==di||cf.contains a))&&([di,dc,db,dg].all (fun r=>(di::[dc,db,dg]).contains r)))&&(bg.all (fun a=>a==dc||cu.contains a)))&&([dc,db,dg].all (fun r=>(dc::[db,dg]).contains r))))&&((((bg.all (fun a=>a==dg||bz.contains a))&&([db,dg].all (fun r=>(dg::[db]).contains r)))&&(bg.all (fun a=>a==db||cd.contains a)))&&([db].all (fun r=>(db::[]).contains r)))))&&(((((((U (V 0x3802018028035046853467c87c94ca64b78e78f4906117927d38548158166d77987d989a85b81c81d8e08a1) ei fs bl bg)&&(ca.all (fun a=>bl.contains a)))&&(U (V 0x403463073883c940a44b4d26587de) wp sg bf bf))&&(U (V 0x9a0dd15905c11b0180a01230df16206101e50854b5c74ca5894863943d74533564153120451010c435140d3d0) tb xe Y Y))&&((((U (V 0x8402415423c46c580620750854938a68b7cc50d4ce54f5106517928137948557d66178988197da85b79c79d8de8a0) kt fe bi bf)&&(bs.all (fun a=>bf.contains a)))&&(bs.all (fun a=>bi.contains a)))&&(bf.all (fun a=>a==db||bs.contains a))))&&(((([di,dl,dc,db].all (fun r=>(db::[di,dl,dc]).contains r))&&(bf.all (fun a=>a==di||ca.contains a)))&&([di,dl,dc].all (fun r=>(di::[dl,dc]).contains r)))&&(bf.all (fun a=>a==dl||bR.contains a))))&&(((([dl,dc].all (fun r=>(dl::[dc]).contains r))&&(bf.all (fun a=>a==dc||bv.contains a)))&&(U (V 0x7808418c27c38048857867c78888498ca80b48c54d5ce4cf5105917928538147d58968d779885989a7db8dc81d) ru gc bt bu))&&(U (V 0x2001812c22431c42852c62072882ca38c38d44e4505125135d45d669869975a75c81e81f8e08e2) 2860 845 bh bf))))&&(((((((U (V 0x5005c14825434c45856867476086c964a70b80c8cd78e84f7d08915935d671975c89f8e2) xr ra bp bh)&&(bt.all (fun a=>bp.contains a)))&&(U (V 0x7808418027c38848c57867c780884988a8cb48c54d50e4cf5905d179885981a7db89c8dd) tj fr cq bu))&&(U (V 0x7808817c28038448c57868478887c980a8cb78c80d84e88f7d08d16127136546956d67576d971a) tk gu cb cc))&&((((U (V 0x6406016c26837047457c678784880988a8cb60c64d68e6cf7107517927d38148558968d76586da7de860) vo 845 bp bf)&&(U (V 0x6406016c26837047457c678784880988a8cb34c3ce6126536946d57167577987d981a85b89c8dd7de860) tk fe bp bf))&&(bp.all (fun a=>a==dl||cb.contains a)))&&([dl,dc,da].all (fun r=>(dl::[dc,da]).contains r))))&&((((bp.all (fun a=>a==dc||cq.contains a))&&([dc,da].all (fun r=>(dc::[da]).contains r)))&&(bp.all (fun a=>a==da||bt.contains a)))&&(U (V gy) er dz bk bp)))&&((((U (V 0x3803413024433c44058067c77888c984a88b40f4507927d38148958d68578187d979a85b89c8dd8e18e2) xx 845 bg bf)&&(U (V jr) ke fe bg bf))&&(U (V 0x8407818028c37c48858c684780888978a7cb54c48d50e5cf4d05915d25535955d68988d981a7db85c79d7de89f8a18e2) vg ez Y Y))&&(U (V 0x3c03413023834044455464c748850958a5cb38c3ce8527d37948158968d77987d981a85b89c8dd85e860) we sg bg bf))))=true:=by decide +kernel
lemma c6:((((((((((U (V 0x3c03813423034044452462075525136d869985e81f) gg fc bg bf)&&(U (V 0x7c08418028837848c51c62472894cc54d50e58f4905d15525936586d971b85e89f) gg fj cf bx))&&([di].all (fun r=>(di::[]).contains r)))&&(U (V ol) tn ei bg bg))&&((((U (V jq) pt pt bi bg)&&(U (V 0x3803c13023434044458068477887c988a8cb7927d38148558968d781885979a7db89c8dd) zg fe bg bf))&&(U (V 0x3803c13023434044452062476926d361465571675781885979a7db89c8dd81e85f) tb fc bg bf))&&(U (V 0x3c03813023434044453463073c838940a44b54c50d48e4cf5905d18528137947d58968d785881979a7db89c8dd7de860) se ez Y Y)))&&((((U (V tv) jm fr bs bu)&&(U (V 0x1001015864875085494ca5cb4cc58d50e54f4905d171871989e89f) rg 845 bf bf))&&(U (V 0x1001011035864875084c954a5cb54c58d50e48f4d05d14d255359571871971b89e89f8a1) yu sg bf bf))&&(U (V ug) yr ez Y Y)))&&((((U (V 0x1c01812c22432842053463074483c940a38b7cc78d8ce84f8908114d25d47987d981a85b89c8dd7de8e0) jm gh Y Y)&&(U (V 0x3c02415426c48453063074883c960a78b34c4ce6507d14d26968177d879981a85b75c8dd8e2) L0 ei bn bg))&&(bR.all (fun a=>bf.contains a)))&&(bR.all (fun a=>bn.contains a))))&&((((((([dl,dc,db].all (fun r=>(dl::[dc,db]).contains r))&&([dc,db].all (fun r=>(dc::[db]).contains r)))&&(U (V 0x5000818026832043855466878486c96ca3cb48c50d78e60f5504914d28137d46556967d769885989a71b85d7de8e0) 13089374208 845 bq bf))&&(U (V ol) tn ei bp bf))&&((((U (V 0x5c04815825434c45052c62c72882ca44c44d40e4505125d35d45d675875971a75c8de8df8a08e2) sd fe Y Y)&&(U (V 0x6006416c26837047456066476886c970a74b3ce7927d38548158968d76da) 14176800768 ez Y Y))&&(U (V 0x3001813024837846053463484c97ca64b44c64d60e5cf8d07518d27d37945958967177187d98da89b85c89d85e8a0) zk pt bk bg))&&(U (V 0x4804813021836047855465473c86ca84b58c60d40e6cf7108914d26146567d771a81d7de8a0) vy fe bl bf)))&&((((U (V 0x3c02415426c48453464c864a7cb48e6107916968177987d981a85b75c8dd8e2) fs ei bl bg)&&(cj.all (fun a=>bl.contains a)))&&(bl.all (fun a=>a==4032||cj.contains a)))&&([4032].all (fun r=>(4032::[]).contains r))))&&((((U (V vt) pd ej bk bl)&&(U (V ji) vu dz bi bp))&&(U (V 0x1007012825834048855866c72485493ca84b3cc68d54e50f5508115526135947977186da71b7dd89e8608a1) 1022361660 ra bi bh))&&(U (V 0x7002811025834048856c62475885493ca84b74c84d88e5cf4508d16525535d48567d76988598da7db89c81d8de8a0) 971247168 ra bi bh))))&&(((((((U (V oj) 494143296 sw bi bi)&&(U (V 0x4804813021837846055465473c884a6cb4cc48d48e54f7d06515927937d485589671771871971a8dc7de8a0) 766774125 xu bi bh))&&(U (V ka) pn ir bq bf))&&(U (V 0x1801c12c22432042854864c75c854950a58b60c64d74e6cf6907117987d98da85b81c89d) pf gu ci cc))&&((((U (V il) pf fe bf bf)&&(U (V 0x1c02811822432042c54c658748854950a5cb64c70d60e6cf6907515125135947d889979a85b81c8dd81e81f8a0) fe gu ca cc))&&(U (V ni) ij fe bq bf))&&(bv.all (fun a=>bf.contains a))))&&((((bv.all (fun a=>bq.contains a))&&([di,dc,db,da].all (fun r=>(dc::[di,db,da]).contains r)))&&([di,db,da].all (fun r=>(di::[db,da]).contains r)))&&(bf.all (fun a=>a==da||ci.contains a))))&&((((U (V 0x3805016838042054465c77498ca48d60f7906557d685c) dx dx bq bf)&&(U (V 0x3c00c15426c32448453466c74c86496ca7cb3cd48e60f61079155369569681779885981a75b7dc8dd85f8e2) zw ei bl bg))&&(U (V 0x1c02011822432842c53463873083c940a44b4d25136586997de81f) 5506389 kb cm bz))&&(U (V 0x2801014025837048852465873c85496ca84b58c70d70e4cf6507d15526d35946167976d871a81d85e89f8a0) L3 zy br bf))))&&(((((((bx.all (fun a=>br.contains a))&&(U (V ug) 3461965 yq bv bx))&&([di,dc,db,dg].all (fun r=>(dc::[di,db,dg]).contains r)))&&([di,db,dg].all (fun r=>(di::[db,dg]).contains r)))&&(((([db,dg].all (fun r=>(db::[dg]).contains r))&&(bf.all (fun a=>a==dg||cm.contains a)))&&([dg].all (fun r=>(dg::[]).contains r)))&&(U (V vr) mq ej bp bf)))&&((((U (V ou) pg fs bo bg)&&(U (V kh) ph ir Y Y))&&(U (V 0x3803413024434043c568664760874970a6cb6126536946d571675769875b81e8e1) vv ir Y Y))&&(U (V vs) rn eh Y Y)))&&((((U (V vr) mq ej Y Y)&&(U (V vt) pd ej Y Y))&&(U (V fm) vz 845 bh bf))&&(cg.all (fun a=>bh.contains a)))))=true:=by decide +kernel
lemma c8:((((((((((cv.all (fun a=>bh.contains a))&&(cp.all (fun a=>bq.contains a)))&&(U (V 0x4813021837846055473c884a6cb50d8106917d66578dc) dx dx bl bf))&&(bh.all (fun a=>a==di||cj.contains a)))&&(((([di,dc,db,da].all (fun r=>(di::[dc,db,da]).contains r))&&(bh.all (fun a=>a==dc||cp.contains a)))&&(bh.all (fun a=>a==db||cv.contains a)))&&(bh.all (fun a=>a==da||cg.contains a))))&&((((U (V kh) ph ir bh bf)&&(U (V jz) pg ei br bg))&&([63,4032,ee,dm,dj,di,dc,db,dg,da].all (fun r=>(dg::[63,4032,ee,dm,dj,di,dc,db,da]).contains r)))&&([63,4032,ee,dm,dj,di,dc,db,da].all (fun r=>(63::[4032,ee,dm,dj,di,dc,db,da]).contains r))))&&(((([4032,ee,dm,dj,di,dc,db,da].all (fun r=>(4032::[ee,dm,dj,di,dc,db,da]).contains r))&&(Y.all (fun a=>a==ee||bg.contains a)))&&([ee,dm,dj,di,dc,db,da].all (fun r=>(ee::[dm,dj,di,dc,db,da]).contains r)))&&([dm,dj,di,dc,db,da].all (fun r=>(dm::[dj,di,dc,db,da]).contains r))))&&((((((([dj,di,dc,db,da].all (fun r=>(dj::[di,dc,db,da]).contains r))&&(U (V iq) 1056698302 eb Y Y))&&(U (V ss) el ep bj bf))&&(U (V ss) ep el bj bf))&&((((U (V 0x4003c13023433844453863474083c930a44b58c54d48e4cf5105d18928537947d58168d781885989a7db79c8dd) tg fs bo bg)&&(U (V 0x3c04013023433844453463873c840930a44b54c58d48e4cf5105d18528937947d58168d77987d981a85b89c8dd85e89f8608a1) sc fs bo bg))&&(U (V 0x4c07c23431c46455463478483c93ca6cb58c88e40f7117945956178da71b8a1) tg ei br bg))&&(U (V jq) sc ei bi bg)))&&((((U (V 0x8407817c28038848c58068477887c988a8cb54c48d4ce50f5905d17d28138547958968d78587997da81b89c8dd81e85f) kt fe Y Y)&&(U (V 0x8807817c28038448c528628728828958c48d4ce50f5505d18528937947d58168d77d881985a89b79c8dd) fj ez Y Y))&&(U (V 0x3c038130234340444524620724834c3ce8528137947d58968d77d879985a81b89c8dd81e85f860) fc ez Y Y))&&(U (V 0x4c04815825435045c51c62887cc78d88e84f8108d17987d981a85b89c8dd7de8a0) jn ez Y Y)))&&((((U (V 0x1802812c22032441c54865875c850954a4cb40d44e44f4505135945955d67988998da81b85c7dd85f8608e18e2) jo gh Y Y)&&(U (V 0x8807c18028c37848455864c75085c948a54b48c4cd50e54f5905d15925d57987d981a85b89c8dd89e8e1) 31146233885 eh Y Y))&&([63,ee,dm,de,di,dl,db,dg].all (fun r=>(di::[63,ee,dm,de,dl,db,dg]).contains r)))&&(Y.all (fun a=>a==dl||bn.contains a)))))&&((((((([63,ee,dm,de,dl,db,dg].all (fun r=>(dl::[63,ee,dm,de,db,dg]).contains r))&&([63,ee,dm,de,db,dg].all (fun r=>(db::[63,ee,dm,de,dg]).contains r)))&&([63,ee,dm,de,dg].all (fun r=>(dg::[63,ee,dm,de]).contains r)))&&([63,ee,dm,de].all (fun r=>(63::[ee,dm,de]).contains r)))&&(((([ee,dm,de].all (fun r=>(ee::[dm,de]).contains r))&&([dm,de].all (fun r=>(dm::[de]).contains r)))&&(Y.all (fun a=>a==de||bj.contains a)))&&([de].all (fun r=>(de::[]).contains r))))&&((((U (V 0x2001812421c32842c58067878487c988a8cb7cc84d78e80f8908d17927d38148558968d781879985a7db89c8dd85e81f) 15032386432 845 bh bf)&&(U (V 0x2001811c22432842c51c620738c38d51251369869981e81f) 910 845 bh bf))&&(U (V ov) ja fe bh bf))&&(U (V fl) nz fe bh bf)))&&((((U (V ev) ik dy bk bh)&&(U (V gy) jo fr bu bu))&&(U (V 0x5004815825434c45c55865074c854948a5cb80c78d88e84f7d08d14d25935948988197da85b79c8dd7de89f8a0) tf ez Y Y))&&(bw.all (fun a=>br.contains a)))))&&(((((((U (V 0x4c01c13421c37c46455462473c884a6cb58c84d40e7cf8907115127d38948558166976986d971a8dc89e85f) ku iv cr bw)&&(U (V 0x2802012421c31842c58868078487c978a8cb58c50d54e4cf4905d15535547186996da89e) jo iv co bw))&&(U (V 0x7808418027c38848c524778c7cd80e84f8908d17928538147d58968d77987d981a85b89c8dd85f) wf 845 bj bf))&&(U (V 0x8407817c28038848c58068477887c988a8cb7cc80d84e78f8908d17927d38148558968d78587997da81b89c8dd81e85f) gf 845 bj bf))&&((((U (V 0x8407817c28038848c58068477887c988a8cb7cc80d84e78f8908d15525535546d86d96da) yi fc bj bf)&&(U (V 0x1802012421c32842c57868078487c988a8cb38d3ce5135546996da) ii ii bs bu))&&(U (V kg) gw fv ch bs))&&(ch.all (fun a=>bj.contains a))))&&((((bj.all (fun a=>a==dl||ch.contains a))&&([di,dl,dc,db].all (fun r=>(dl::[di,dc,db]).contains r)))&&(bj.all (fun a=>a==di||co.contains a)))&&([di,dc,db].all (fun r=>(di::[dc,db]).contains r))))&&((((bj.all (fun a=>a==db||cr.contains a))&&([dc,db].all (fun r=>(db::[dc]).contains r)))&&(bj.all (fun a=>a==dc||bu.contains a)))&&(U (V ev) ik dy bi bj))))=true:=by decide +kernel
lemma d5:((((((((((cq.all (fun a=>bq.contains a))&&(U (V 0x18130260348478530620738868950a80b48c50d40e70f5908916126937146d56d685779881989a75b85c8dd8df860) vw td bL cq))&&(U (V ot) ij fe bg bf))&&(U (V js) jb fe bg bf))&&((((U (V 0x4c07c23431c46454864c778830948a60b54c84e5506d15928947177188da89e) dz er bi bg)&&(cd.all (fun a=>bi.contains a)))&&(U (V 0x1402c14427435c48c544620738868950a80b8cc44d8ce60f4907917526936146d56d685785885975a71b89d81e8df) vw ya cs bu))&&(U (V 0x60148278330418548668750880938a50b70d58e88f5916126536547d57166977598db8df8e0) tj iv cu bw)))&&((((U (V 0x3803c13023434044453063473883c940a44b68c6cd60e64f7107516126536946d571675781885979a7db89c8dd) 238608384 fc bg bf)&&(U (V 0x3c03013424433844056c660764874968a70b54c48d4ce5cf5105915925d35547586d975a71b85e85f8608e18e2) vx fe bg bf))&&([dl,dc,db,da].all (fun r=>(dc::[dl,db,da]).contains r)))&&(bg.all (fun a=>a==dl||cs.contains a))))&&(((([dl,db,da].all (fun r=>(dl::[db,da]).contains r))&&(bg.all (fun a=>a==da||bL.contains a)))&&(U (V gy) er dz bi bg))&&(U (V tu) ku iv cd bw)))&&(((((((U (V 0x3802018035046853467c94ca64b78f4906118957178db) dy dy bn bh)&&(cs.all (fun a=>bn.contains a)))&&([di,dl,db].all (fun r=>(di::[dl,db]).contains r)))&&([dl,db].all (fun r=>(dl::[db]).contains r)))&&((((U (V ev) ik dy bl bg)&&(U (V 0x1411442c72ca44d4505d35d675975c8df8e2) ik dy bj bj))&&(U (V 0x3803413024434043c568664760874970a6cb5125d581e8e1) dx dx bp bh))&&(U (V 0x3404c16424c37c41c54065877087c988a88b48d60e48f7907916125136946558167176da85c7dd85f8608e2) ku gh Y Y)))&&(((([63,4032,ee,dj,de,di,dc,db,da].all (fun r=>(63::[4032,ee,dj,de,di,dc,db,da]).contains r))&&([4032,ee,dj,de,di,dc,db,da].all (fun r=>(ee::[4032,dj,de,di,dc,db,da]).contains r)))&&([4032,dj,de,di,dc,db,da].all (fun r=>(4032::[dj,de,di,dc,db,da]).contains r)))&&([dj,de,di,dc,db,da].all (fun r=>(dj::[de,di,dc,db,da]).contains r))))&&(((([de,di,dc,db,da].all (fun r=>(de::[di,dc,db,da]).contains r))&&(U (V 0x4c03411c27c33446454863074887894ca60b58c40d4ce88f71151281569781889979a85b7dc85d8e1) kr fs br bg))&&(U (V 0x4c07c21c33446455468483ca6cb48c4cd78e54f4906115928947177188da89e) fv gv bi bh))&&(U (V jt) px gu ct cc))))&&(((((((U (V 0x3003813423c34044453063473883c940a44b60c68d64e6cf71075151381f) 27924104858 td ck cq)&&(U (V 0x4c07c21c33446455468483ca6cb48c4cd78e54f4906115127d38148557966977987d989a85b81c81d89e8e0) vq 845 bn bf))&&(U (V 0x403411c27c34c46451c638780950a68b34c78f4906117d27938148558566d77987d981a89b85c85d7de8e1) jx 845 bn bf))&&(U (V 0x403411c24c36447c51c638750968a80b34c48f61079165261369459571689771b85d7de8a1) 1430 sg bn bf))&&((((U (V 0x4c07c21c33446455468483ca6cb58c88e7117946177987d981a85b89c81d8e0) px fe bn bf)&&(U (V 0x404c11c27c33446454c64874c878930a60b7cc54d78e84f8506d15138157966976586998db8dc81e81f8a1) jn fc bn bf))&&(U (V 0x4805015825434c45c53063874083c934a44b48c58d4ce54f5105d151359469971a81f8a0) wo kb bR bz))&&(U (V 0x7808417c28038848c57868078487c988a8cb48c54d4ce50f5905d15135546d96da) fv gw bj bf)))&&((((ch.all (fun a=>bn.contains a))&&(bn.all (fun a=>a==de||ch.contains a)))&&([63,4032,dm,de].all (fun r=>(de::[63,4032,dm]).contains r)))&&(bn.all (fun a=>a==63||bR.contains a))))&&(((([63,4032,dm].all (fun r=>(63::[4032,dm]).contains r))&&(bn.all (fun a=>a==4032||ck.contains a)))&&([4032,dm].all (fun r=>(4032::[dm]).contains r)))&&(bn.all (fun a=>a==dm||ct.contains a)))))&&((((((([dm].all (fun r=>(dm::[]).contains r))&&(U (V jt) dr dr bq bn))&&(U (V kf) kr ei bj bf))&&(U (V kf) kr ei bo bg))&&((((cm.all (fun a=>br.contains a))&&([dl,dc,db,dg].all (fun r=>(dl::[dc,db,dg]).contains r)))&&(U (V jt) dr dr bh bf))&&(U (V 0x2001811c22432842c51c620780c78d7ce84f8908d17d28137948558968d77987d981a85b89c8dd81e81f) vl xh Y Y)))&&((((U (V rl) vm xh Y Y)&&(U (V 0x10010114210314440630744834938a3cb58c48d5ce4cf5105518927938d47d58168578588d979a81b7dc89d7de85f8a08e18e2) iv gh Y Y))&&([63,4032,dm,de,dl,dc,db,dg].all (fun r=>(63::[4032,dm,de,dl,dc,db,dg]).contains r)))&&([4032,dm,de,dl,dc,db,dg].all (fun r=>(4032::[dm,de,dl,dc,db,dg]).contains r))))&&(((([dm,de,dl,dc,db,dg].all (fun r=>(dm::[de,dl,dc,db,dg]).contains r))&&([de,dl,dc,db,dg].all (fun r=>(de::[dl,dc,db,dg]).contains r)))&&(U (V 0x1802012c22432841c52c72c838d44e5135d469975a81f8e0) uz dr Y Y))&&(U (V oj) 32723437440 dr Y Y))))=true:=by decide +kernel
lemma c9:((((((((((U (V 0x2001c11822432842c580c7cd78e84f8908d1512698) 13962105664 ei bj bg)&&(U (V 0x3403813024434043c53863073483c940a44b4cc50d48e5cf5905517d28137948d58968578187997da8db89c85d) 44034333248 pl Y Y))&&(U (V 0x4813021837846055473c884a6cb78c58d40e84f8907116125d37146d58d67577598da7dc8a0) 61218229824 yq ce bx))&&(U (V 0xc03c16c25432448453c63476484c934a7cb54c54d60e48f4907914d27145958976d86d971b81d85e85f8a1) gh fr bt bu))&&((((U (V 0x8804011025832847057c63474084c934a64b8cc44d70e5cf65075181271375475565669785869975b8df8a08a18e2) pp fc br bf)&&(bz.all (fun a=>br.contains a)))&&(U (V 0x4003413024433843c53863474083c930a44b58c4cd48e5cf5105518927d37948d58168578187d989a8db79c85d) pp ez Y Y))&&(bL.all (fun a=>bg.contains a))))&&((((U (V 0x6406816c27436047056866c774870964a60b6cc74d70e60f6906517527136146556d66977d881985a8db79c89d) ke gu cd cc)&&(U (V 0x6407016c26836047457066076886c964a74b60c64d6ce68f7107516527136946d56167577d889985a81b79c8dd) 426086400 fj cf bx))&&([di,db,dg,da].all (fun r=>(di::[db,dg,da]).contains r)))&&([db,dg,da].all (fun r=>(db::[dg,da]).contains r))))&&(((([dg,da].all (fun r=>(da::[dg]).contains r))&&(U (V 0x6006417426c37046856066476886c970a74b60c64d74e6cf7106915d48e0) xn gu cn cc))&&(U (V 0x8403c10c26c32445458c64475487492ca5cb7cc3ce64f4504d18126536d46956966d789875a71b8608a18e2) xt ra bk bh))&&(bL.all (fun a=>bk.contains a))))&&(((((((U (V 0x8804011025837042857c63474084c964a34b8cc44d64e5cf75081265371471569675785875971b8df8a08a1) 61218463296 oc cg bL)&&(U (V 0x5c01414422c37448c55462c73c86ca84b58c74d40e6cf7108915d35946167977988d975a85b8dc7dd89f8e0) sd fe bk bf))&&(bk.all (fun a=>a==4032||cg.contains a)))&&([4032,ee,dm,dj,de].all (fun r=>(4032::[ee,dm,dj,de]).contains r)))&&((((bk.all (fun a=>a==dm||cn.contains a))&&([ee,dm,dj,de].all (fun r=>(dm::[ee,dj,de]).contains r)))&&(bk.all (fun a=>a==ee||bL.contains a)))&&([ee,dj,de].all (fun r=>(ee::[dj,de]).contains r))))&&((((bk.all (fun a=>a==dj||bt.contains a))&&([dj,de].all (fun r=>(dj::[de]).contains r)))&&(bk.all (fun a=>a==de||ce.contains a)))&&(U (V 0x1411421442c72c82ca44d44e4505d35d45d675975a75c8df8e08e2) 44023582761 fc bf bf)))&&((((U (V ji) vu dz bl bg)&&(U (V 0x2801c11822c320424520628858c4cd48e5cf5105518927d37948d58168577987d981a8db89c85d89e8a0) s7 ez Y Y))&&(ci.all (fun a=>bk.contains a)))&&(U (V 0x3802018035046854462c76888c95ca74b44d78f4906116127536947d57566577988d981a85b7dc85d8df8a1) xw fe bq bf))))&&(((((((U (V 0x8807818c27c38048458068878487898ca7cb58c48d5ce4cf5105515125935545d68d88197da89b85c79d85e8df8608e2) 63265312384 er bj bf)&&(U (V 0x2802011821c32442c524624728828958c50d48e4cf5505d18928137947d58568d77d889985a79b81c8dd81e85f8608a1) rz ez Y Y))&&(U (V 0x8807817c28c38048458068877888497ca8cb58c48d4ce5cf5105517126136547556966d77d881989a8db79c85d81e89f) ob ez Y Y))&&(U (V 0x4805015425834c45c54865475884c950a5cb78c80d84e88f7d08d159359459579885989a7db81c8dd89f8a08a1) te gc cl bu))&&((((cl.all (fun a=>bp.contains a))&&(U (V 0x4003413824433043c570664768874960a6cb58c4cd50e5cf4905516126536946d57167578987d981a8db79c85d) po tc ce cl))&&(U (V 0x4003413824433043c58867c78088c978a84b58c4cd50e5cf4905517927d38148558968d771875b89e8e1) eh tc bt cl))&&(cn.all (fun a=>bo.contains a))))&&((((U (V je) pm fe bh bf)&&(U (V 0x6006c16827437046452472c960c74d68e64f7106d16126536946d571675779885981a8db89c7dd8df8e1) pu ic bh bh))&&(U (V 0x4805015824c35c454530638740834944a3cb48c58d5ce50f5504d15535545d55d669971a71b75c81f8a08a18e2) 13634868 kb ci bz))&&(U (V nh) s4 ei bk bf)))&&((((U (V jh) ue ei bk bf)&&(U (V rb) fg kl bk bp))&&(U (V 0x6006013021834847857467874482c95ca8cb68c68d44f5108116d27538148d58d685765879b75c7dd7de8e2) pu mo Y Y))&&(bk.all (fun a=>a==63||ci.contains a)))))&&((((((([63,4032,dm,dj,de].all (fun r=>(63::[4032,dm,dj,de]).contains r))&&([4032,dm,dj,de].all (fun r=>(4032::[dm,dj,de]).contains r)))&&([dm,dj,de].all (fun r=>(dm::[dj,de]).contains r)))&&(U (V 0x4805015825434c45c54865874c854950a5cb60c68d70e6cf65075171971a81f8a0) zx kb cb bz))&&((((U (V 0x4003c13823433044457066c768864960a74b58c54d50e4cf4905d16126536946d571675789885981a7db79c8dd) od tc ch cl)&&(ck.all (fun a=>bh.contains a)))&&(ct.all (fun a=>bo.contains a)))&&(U (V 0x6401c27c33444c568680938a50b60c64d68e78f6104916d27d381485579685771889b79d8e1) 6543114624 845 bn bf)))&&((((U (V tu) th ei bn bf)&&(U (V 0x2801811c22c320424520628758c48d4ce5cf5105517126136547556966d765869971a75b89e89f8a08e1) xf ez Y Y))&&(U (V 0x6006c16827437046452472c960c74d68e64f7106d15535d579885981a8db89c7dd85f8e1) iz eh Y Y))&&([63,4032,dm,dj,de,da].all (fun r=>(dm::[63,4032,dj,de,da]).contains r))))&&(((([63,4032,dj,de,da].all (fun r=>(4032::[63,dj,de,da]).contains r))&&([63,dj,de,da].all (fun r=>(63::[dj,de,da]).contains r)))&&([dj,de,da].all (fun r=>(de::[dj,da]).contains r)))&&(bn.all (fun a=>a==dj||cb.contains a)))))=true:=by decide +kernel
lemma e0:(((((((((([dj,da].all (fun r=>(dj::[da]).contains r))&&(U (V 0x4c05015825434845c55065874885494ca5cb7cc80d88e84f7908d159259359481889979a85b7dc8dd89e89f8a0) ti kb co bz))&&(U (V 0x4c05015825434845c55065874885494ca5cb64c68d70e6cf6107515925935946987197de81f8a0) wc kb cw bz))&&(cx.all (fun a=>bo.contains a)))&&((((cj.all (fun a=>bh.contains a))&&(U (V 0x4c05015825434845c53463874083c930a44b50c58d48e54f4d05d165869971a7de81f8a0) 5506389 kb ca bz))&&(U (V 0x7987d981a85b89c8dd) po eh Y Y))&&(bl.all (fun a=>a==63||ca.contains a))))&&((((bl.all (fun a=>a==dm||cx.contains a))&&(bl.all (fun a=>a==dj||cw.contains a)))&&(bl.all (fun a=>a==de||co.contains a)))&&(U (V 0x2002411821c32842c58068477887c988a8cb68c6cd60e64f7107518128537947d58968d7) ye ir bh bf)))&&((((U (V jp) vi va bq bh)&&(U (V jh) ue ei br bg))&&(U (V 0x8807817c28038448c58468877887c980a8cb58c48d4ce50f5505d17126136546956d67576986d971a71b81e85f8a08a1) ry ei bj bf))&&(U (V 0x6c06017426837046453c630744838940a34b54c48d5ce50f5904d16926d36547557166178587998da81b89c7dd85e85f8e08e1) fg kl bj bp)))&&(((((((U (V 0x8807817c28038448c58468877887c980a8cb58c48d4ce50f5505d17126136546956d675781885989a79b7dc8dd89e89f8a08a1) 23997186048 ez Y Y)&&(U (V fl) nz fe Y Y))&&(U (V 0x8807818c28037c48452862872c82c958c48d5ce50f4d05517d28938548d57968178987998da81b7dc85d7de89f8608e1) 55848206388 ez Y Y))&&(U (V je) pm fe Y Y))&&((((U (V fl) 24696063447 ir Y Y)&&(U (V 0x2000816828035043851c66876487c94ca34b68c64d60e78f4906917d28136d48558567978186d971a89b85c7dd89e81f8e1) 7635468736 ir Y Y))&&(U (V 0x2003816835048052c64478087495ca8cb44c64f4d07d18d27d38146158d679775875c85d8e2) zu ir Y Y))&&(U (V 0xc11432472c93cd44f5535d579885981a8db89c7dd8df8e1) od eh Y Y)))&&(((([4032,dm,de,di,dl,dc,dg,da].all (fun r=>(dm::[4032,de,di,dl,dc,dg,da]).contains r))&&([4032,de,di,dl,dc,dg,da].all (fun r=>(4032::[de,di,dl,dc,dg,da]).contains r)))&&([de,di,dl,dc,dg,da].all (fun r=>(de::[di,dl,dc,dg,da]).contains r)))&&([di,dl,dc,dg,da].all (fun r=>(dg::[di,dl,dc,da]).contains r))))&&(((([di,dl,dc,da].all (fun r=>(dc::[di,dl,da]).contains r))&&([di,dl,da].all (fun r=>(di::[dl,da]).contains r)))&&([dl,da].all (fun r=>(dl::[da]).contains r)))&&(U (V vs) s2 dn Y Y))))&&(((((((U (V 0x44b3473063c940a388) 25088061440 iz Y Y)&&(U (V 0x19520f2db1c32a128879480e8da7c28a018749378d5d948159f6178d1605723316890784012) 46903590912 zu Y Y))&&(U (V 0x3004013423c338444528728848c58d4ce54f5105d171971a89f8a0) kb kb cc bz))&&(U (V 0x8038180268350420550640788870958a58b80c80d78e60f4905116926138546d56d67178988598da75b81f) yg el cr cc))&&((((U (V 0x4805015424c35c45852072482ca60c68d6ce64f7507116126d365469571675779881985a7db8dc89d85f8608e2) sp fj bL bx)&&(U (V 0x401c13426434c47c534620738868950a80b4cc50d40e70f5908916526937146d56d68577d881989a75b85c8dd8de85f8a0) 766955520 td bL cq))&&(U (V gx) gq et cl bL))&&(U (V 0x3003814423434043c53064473c838940a34b3cd3ce44f5135d45d569975a75b81f8e08e1) s6 fj bx bx)))&&((((U (V 0x3003814423434043c53064473c838940a34b3cd3ce44f5135d45d57988198da7db89c85d8df860) 886259712 fj bx bx)&&(U (V 0x5004815825434c45c56866077086c964a74b80c78d88e84f7d08d159251371869989e81f) te fe bo bf))&&(bx.all (fun a=>bo.contains a)))&&(U (V jc) gq jl cy bx)))&&((((U (V 0x6006417426c37046856066476886c970a74b60c64d74e6cf7106915d47987d98da85b89c81d8e0) sj gu cn cc)&&(U (V 0x5005c14825834c45454865475084c95ca58b80c8cd78e88f7d08515125935d55d669875971b75c85f8e2) s6 fc bo bf))&&(U (V jc) gq jl cd cn))&&(U (V 0x3c00c12426c35448454468472c87495ca8cb34c6cd84e64f4d07d16d26537d46156d67978587598da8db7dc81d81e85f8e2) 704815104 zy bi bf))))&&(((((((U (V 0x8400c15426c32443c58c63c75c87492ca44b7cc6cd4ce64f6506d17928537946158d67d781881979a79b7dc85d89e85f8e0) ru fe bi bf)&&(U (V 0x8403c10c25432446c580638754850954a68b7cc3ce4cf4d06518925957178d86da71b8608a1) se fc bi bf))&&(U (V 0x3c00c15426c32448454468475c87492ca8cb34c6cd4ce64f8507d16d26536d46157d67976586da79c81d85e81f8e2) vx fe bi bf))&&(U (V gx) gq et bi bg))&&((((bi.all (fun a=>a==ee||cd.contains a))&&([ee,dm,dj,de].all (fun r=>(ee::[dm,dj,de]).contains r)))&&(bi.all (fun a=>a==dm||cy.contains a)))&&(bi.all (fun a=>a==dj||cl.contains a))))&&((((bi.all (fun a=>a==de||cr.contains a))&&(U (V jq) vb ff bg bi))&&(f3 vb 11 14 bg))&&(U (V 0x3800816828032045053466876487c968a4cb38d60e78f6104917928136d48557d685771a89b7dd89f8a08e1) 7633661952 fe bq bf)))&&((((U (V 0x802016828033845052066487c934a4cb68c64d60e78f69049161265371489569669771875a8db81e8e08e2) ks gw bq bf)&&(U (V 0x401c13427c34c464534620738880950a68b7cc80d3ce84f5506d18528137d47958566176586996da8db8dc81e8a1) s8 dx bq bh))&&(U (V jp) fg fg bq bh))&&(U (V 0x28088110258340470578728848930a60b60c8cd70e5cf4507517927d38947d58d66577988598da7db85c7dd81f8a1) 55848209664 fc br bf))))=true:=by decide +kernel
lemma e5:((((((((((U (V 0x4c01c27c36443454864c748878960a30b58c64d60e88f7107115128156966178187d979a85b85c89d81e8e1) ry fs br bg)&&(U (V nh) s4 ei br bg))&&(U (V 0x4804c15025835445c54864c750854958a5cb48c4cd50e58f5505d171b8a1) rz fc bo bf))&&(U (V 0x4c05c14825835045455c65474c850948a58b7cc8cd78e88f8108515525935d48d88597da81b79c89d85e89f8e0) ob fc bo bf))&&((((U (V 0x6808013835042057468c74495ca6cc84d550712893799) rt rt br bo)&&(f3 s3 11 14 br))&&(U (V jp) xo s3 bo br))&&(f3 xo 11 14 bo)))&&((((f3 ff 11 14 bi)&&(U (V vs) wo kb bw bz))&&(U (V 0xc27867c784880988a8cb3ce5546da) rx rx bw cz))&&(U (V jt) dr dr cm bw)))&&((((U (V 0x3003c140234338444524728848c54d58e4cf5105d17928538947d58168d77987d981a85b89c8dd85f8a0) 15036113792 yq bu bx)&&(U (V kg) oe oe bv bu))&&(U (V tv) el el bR cc))&&(U (V iq) 7989150 ej bf bf)))&&(((((((f3 eu 11 14 bf)&&(U (V 0x4401418c22c35c47453c62c784854a6cb34c74d7ce6cf4d06517526537946d575661765889a75c7de8df8e2) it fv cg bs))&&(U (V 0xc08416c22433c45458467c76487c934a4cb3cc88d70e88f5917d27936148558967d78588d975a79b89c7dd81f8e1) ks fv cv bs))&&(U (V 0x6006c16827436447053063c738844934a40b48c54d50e5cf4d05915935955d679885981a8db7dc89d89f8a18e2) pm gu cp cc))&&((((U (V 0x8408818027c37848c57c678780888984a8cb3cc40d40f8928538147957d68d77987d981a85b89c8dd85e89f8a1) 7633633728 gu cp cc)&&(cp.all (fun a=>bh.contains a)))&&(U (V rb) gv fv ck bs))&&(U (V 0x2001c11822432842c56866476086c970a74b80c7cd78e84f8908d16926536146d57167577987d981a85b89c8dd) 14176748352 fe bh bf)))&&((((U (V 0x7808418028c37c48852472c92ca3cd44f4505535d55d66d975b75c8df8a1) it gv bh bh)&&(U (V 0x6006416826c370474560c64d68e6cf7107516126536946d5716757) ks gv bh bh))&&([di,dl,dc,db,da].all (fun r=>(di::[dl,dc,db,da]).contains r)))&&(bh.all (fun a=>a==dl||ck.contains a))))&&(((([dl,dc,db,da].all (fun r=>(dl::[dc,db,da]).contains r))&&(f3 xp 12 14 bh))&&(U (V vr) vk eu bp bf))&&(f3 vk 11 14 bp))))&&(((((((U (V 0x400c27c678784880988a8cb34c3ce7927d38148558968d76586da7de860) s8 dx bj bh)&&(U (V nj) 16357848000 dy bl bg))&&(U (V fo) 31146116928 fs bj bg))&&(U (V 0x2802411821c32042c520628858c54d48e4cf5105d18928537947d58168d779885981a7db89c8dd89e8a0) th fs bo bg))&&((((U (V fo) ey ej bq bl)&&([dc,db,dg].all (fun r=>(db::[dc,dg]).contains r)))&&([dc,dg].all (fun r=>(dc::[dg]).contains r)))&&(U (V fo) ey ej Y Y)))&&(((([63,4032,dm,de,di].all (fun r=>(di::[63,4032,dm,de]).contains r))&&([63,4032,dm,de].all (fun r=>(63::[4032,dm,de]).contains r)))&&([4032,dm,de].all (fun r=>(4032::[dm,de]).contains r)))&&(U (V oj) 33814218688 ex Y Y)))&&((((U (V nj) 15267324800 gv bn bh)&&(U (V 0x30160248378418560638768850980a68b64e4cf7d06517927d37145958968177987d96da89b85c85d8608e2) 988524160 dz bn bg))&&(U (V ev) s9 gv bk bh))&&(U (V 0x4805015825434c45c54865874c854950a5cb60c68d70e6cf6507516127136546d569675771971a81f8a0) 374956032 kb cb bz))))&&(((((((U (V 0x1802811c22432042c520728848c58d4ce54f5105d16127136546d56967577988997da85b81c8dd89f8a0) 234939264 gu cb cc)&&(U (V 0x6406016826c37047451c634c4d27de) ej sl ca cb))&&(f3 ej 10 14 ca))&&(f3 fb 10 14 cj))&&((((f3 vb 11 14 cf)&&(U (V 0x6406017026c36847451c628834c40e6126536946d571675765871a7de8a0) ej sl cx cb))&&(f3 ej 10 14 cx))&&(U (V iq) mq sl cw cb)))&&((((f3 mq 10 14 cw)&&(U (V 0x7c07818028438848c57867c780884988a8cb7cc78d80e84f8908d14d27987d981a85b89c8dd7de) ti kb bw bz))&&(U (V 0x6406016826c37047456066476886c970a74b64c60d68e6cf7107514d27de) wc kb bw bz))&&(bw.all (fun a=>bh.contains a))))&&((((U (V 0x3401c14c21c37c464530630748834978a60b44c60d5ce64f8d07515d25d35d58166978d879981a7db89c89d8df8a1) 31146235712 iz co bw)&&(f3 31146235712 10 14 co))&&(f3 el 10 14 bR))&&(f3 gv 9 14 ck))))=true:=by decide +kernel
lemma h8:((((((((U (V 0x1802812022c31c42457868878088c97ca84b48c58d50e5cf4d055171975b89f8e1) 783999022 jl cs bx)&&(f3 783999022 10 14 cs))&&((f3 xo 11 14 ct)&&((f3 sl 10 14 cb)&&(f3 gw 9 14 ch))))&&((f3 oe 10 14 bv)&&(f3 fg 10 14 cp)))&&((f3 vb 11 14 cu)&&((cu.all (fun a=>bg.contains a))&&(f3 el 10 14 cc))))&&(((((f3 vk 11 14 cq)&&(cq.all (fun a=>bp.contains a)))&&((f3 oe 10 14 bu)&&((f3 fv 9 14 bs)&&(f3 ks 9 14 cv))))&&((f3 gq 10 14 cd)&&(f3 gq 10 14 cy)))&&((f3 gq 10 14 cl)&&((f3 yg 10 14 cr)&&(f3 dr 10 14 cm)))))&&(((((f3 iz 10 14 bw)&&(U (V 0x1802c12021c328424530644738834940a3cb78c8cd80e7cf8908515d35d57988d981a7db89c85d85f8e1) rn iz bz bw))&&((f3 rn 10 14 bz)&&((f3 jl 10 14 bx)&&(f3 vk 11 14 (B 3055)))))&&(((B 3055).all (fun a=>bp.contains a))&&(f3 s3 11 14 cz)))&&((cz.all (fun a=>br.contains a))&&((U (V 0x6007416826c37046452c744d5d38df) pd sl ci cb)&&(f3 pd 10 14 ci)))))&&(((((f3 it 9 14 cg)&&(f3 et 10 14 bL))&&((f3 jl 10 14 cn)&&((U (V 0xc08416c25432443c554678760848954a30b84c7cd64e4cf7907d18937145957976d881971b81d89e8df8a1) sx fr bt bu)&&(U (V 0x400810c23463873c830940a44b7cc80d84e78f8908d18527937d48158968d77987d981a85b89c8dd7de81f860) 64340865024 xl bt ce))))&&((U (V 0x1813024837846054862473c854984a6cb3cd50f8106915537d665779885981a7db89c89d8e2) pl ve bt ce)&&(U (V gx) gq et bt bt)))&&((f3 xm 11 14 bt)&&((U (V 0x7808418028c37c48852472c92ca48c54d50e5cf4d05915d35956d975b75c8df8a1) s9 fv ce bs)&&(f3 s9 9 14 ce)))))=true:=by decide +kernel
lemma n7:(((((((a1 fe 4684 49409 kc 0 0 5 Qi)&&(a1 ez 2101260 1359873 kc 0 0 5 Qj))&&(a1 gh 677515264 293961728 fw gb 0x21861 7 Qk))&&(a1 455 196 259 511 0 0 3 Pj))&&((((a1 mo 671226440 16810017 zl 32 32 6 Pk)&&(a1 dx ie ip dt gn 0x8619248a28a28a2 8 Pl))&&(a1 pl 740425740 9486368 ed 32 32 6 Pm))&&(a1 xh 4680 99345 kc 0 0 4 Ps)))&&((((a1 ir 4684 115985 ed 2080 2144 6 Pn)&&(a1 et jj mg ds ig kd 8 Ex))&&(a1 sf 2147484360 9663676419 kc 0 0 5 Ht))&&(a1 ra 2147496648 yz ed 32 33 7 Hu)))&&((((a1 et jj mg ds ig 0x218228a49248a28a2 8 Fr)&&(a1 et jj mg ds ig kd 8 Ga))&&(a1 et jj mg ds ig kd 8 Gb))&&(a1 845 588 257 255 0 0 4 Po)))=true:=by decide +kernel
lemma n8:(((((((a1 fb kn ny dt 2080 2146 8 Pp)&&(a1 fb kn ny dt 32 33 8 Pq))&&(a1 ii uq zf yx 0 0 5 Pr))&&(a1 fe 4684 49409 kc 32 33 6 Qc))&&((((a1 zy 4680 32769 255 0 0 4 Ig)&&(a1 gw zh ze ed em 0x218e38e38e1 8 Kb))&&(a1 fb kn ny dt em 0x1f8e18a2862 8 Ff))&&(a1 fb kn ny dt ef 0x8e18a2862 8 Fg)))&&((((a1 xq 39395002956 9690153249 dp jy 0x208a28a3 9 Pt)&&(a1 sg 68 1310977 255 0 0 4 Pu))&&(a1 ei ur um ed fd 0x8628e1 7 Pv))&&(a1 eh jk im dt 32 32 8 Pw)))&&((((a1 fc 2147495944 yz kc 32 33 6 Px)&&(a1 eh jk im dt 0 0 8 Py))&&(a1 eh jk im dt gb 0x228e1 8 Pz))&&(a1 eh jk im dt 0 0 8 Qa)))=true:=by decide +kernel
lemma n9:(((((((a1 eh jk im dt 0 0 8 Qb)&&(a1 eh jk im dt 0 0 8 Hg))&&(a1 eh jk im dt fd 0x8a18a2 8 Hh))&&(a1 ir 4684 115985 ed 32 32 7 If))&&((((a1 ej jf jg df ft 0x8e28a49208a2 8 Ew)&&(a1 ej jf jg df ek uh 8 Fq))&&(a1 ej jf jg df ek uh 8 Fw))&&(a1 ej jf jg df ft 0x8e28a49218a2 8 Fx)))&&((((a1 gc 6442459148 8589983746 kc 0 0 6 Hi)&&(a1 fr 6444556300 8591556610 fw 2080 2147 8 Hj))&&(a1 ep jw ju df 32 32 9 Hk))&&(a1 gu 4301258764 25770852368 kc 32 34 7 Hl)))&&((((a1 ep jw ju df 32 33 9 Hm)&&(a1 fs sy tm ed 2080 2145 8 Hn))&&(a1 kb 4202500 1654802 yx 0 0 7 Ho))&&(a1 fs sy tm ed 0 0 8 Hp)))=true:=by decide +kernel
lemma o2:(((((((a1 fs sy tm ed 0 0 8 Hq)&&(a1 fj 6446645252 17181442066 kc 0 0 7 Jv))&&(a1 fs sy tm ed fd 0x923821 8 Fj))&&(a1 fs sy tm ed 2080 2145 8 Fk))&&((((a1 ep jw ju df 32 32 9 Hr)&&(a1 ep jw ju df ek 0x228e29248e4862 9 Fd))&&(a1 ep jw ju df ft 0x8e29248e4862 9 Fe))&&(a1 ic 738200140 16777505 zl gb 0x228a0 7 Hs)))&&((((a1 dz gl ia df 2080 2146 9 Hv)&&(a1 dz gl ia df 32 32 9 Hw))&&(a1 dz gl ia df 32 33 9 Hx))&&(a1 vn 4164 16641 511 0 0 4 Hy)))&&((((a1 dz gl ia df gb 0x22921 9 Hz)&&(a1 vc 39393038336 9680502784 ed 32 34 7 Ia))&&(a1 ei ur um ed gb 0x208e1 8 Fn))&&(a1 ei ur um ed gb 0x218e1 8 Fo)))=true:=by decide +kernel
lemma o4:(((((((a1 pt 39395135488 9690202112 ds jy 0x208638a4 9 Ib)&&(a1 ep jw ju df fd 0x8e28a0 9 Ic))&&(a1 el oa kq df 32 32 9 Id))&&(a1 el oa kq df 32 32 9 Ie))&&((((a1 el oa kq df gn 0x8239218e4924922 9 Fb)&&(a1 el oa kq df ek 0x239218e4924922 9 Fc))&&(a1 ej jf jg df ef yk 9 Fu))&&(a1 ej jf jg df ef yk 9 Fv)))&&((((a1 eb fz ga dq 2080 2145 11 Ih)&&(a1 sw 6292044 1312017 fw 0 0 7 Ii))&&(a1 ta 35030829640 9680453665 ed 0 0 7 Ij))&&(a1 xu 37178313416 9714008099 df 2080 2082 8 Ik)))&&((((a1 zj 744491596 im du ef 0x8628a28a3 10 Il)&&(a1 eb fz ga dq 2080 2081 11 Im))&&(a1 dx ie ip dt 32 33 9 In))&&(a1 dx ie ip dt gb 0x238a2 9 Io)))=true:=by decide +kernel
lemma o5:(((((((a1 dx ie ip dt 32 33 9 Ip)&&(a1 dx ie ip dt ef 0x8a38a3922 9 Ey))&&(a1 dx ie ip dt ef 0x8a38e3922 9 Ez))&&(a1 zt 740432460 26525985 dp ef 0x8e08a4924 10 Iq))&&((((a1 eb fz ga dq 32 32 11 Ir)&&(a1 eb fz ga dq 2080 2209 11 Is))&&(a1 ej jf jg df 32 33 9 It))&&(a1 sw 6292044 1312017 fw 2080 2275 8 Iu)))&&((((a1 ej jf jg df 32 32 9 Iv)&&(a1 yq 6300296 623634 fw 32 35 8 Iw))&&(a1 ej jf jg df 32 32 9 Ix))&&(a1 ej jf jg df ef 0x8e3924922 9 Iy)))&&((((a1 eb fz ga dq 32 33 11 Iz)&&(a1 eb fz ga dq 32 34 11 Ja))&&(a1 eb fz ga dq 32 34 11 Jb))&&(a1 dx ie ip dt gb 0x23922 9 Kj)))=true:=by decide +kernel
lemma o7:(((((((a1 dx ie ip dt fd 0x8e38e1 9 Kk)&&(a1 dx ie ip dt jy 0x22924921 9 Kl))&&(a1 eb fz ga dq gm yn 11 Ev))&&(a1 eb fz ga dq gm ym 11 Fp))&&((((a1 eb fz ga dq wz wy 11 Fy)&&(a1 eb fz ga dq gm yl 11 Fz))&&(a1 ec gj fu dk 2080 2080 10 Jc))&&(a1 ec gj fu dk 2080 2145 10 Jd)))&&((((a1 ec gj fu dk 2080 2081 10 Je)&&(a1 ec gj fu dk 2080 2080 10 Jf))&&(a1 ec gj fu dk 32 33 10 Jg))&&(a1 ec gj fu dk 32 33 10 Jh)))&&((((a1 ec gj fu dk 32 33 10 Ji)&&(a1 ec gj fu dk 32 33 10 Jj))&&(a1 ec gj fu dk fk aa3 10 Jk))&&(a1 gv 6442451660 9663676675 ed ef 0x8618e38a3 8 Jl)))=true:=by decide +kernel
lemma o8:(((((((a1 dy gk gi df 32 32 9 Jm)&&(a1 ea fp fx dk 2080 2080 10 Jn))&&(a1 dy gk gi df 32 32 9 Jo))&&(a1 iv 6448743040 25771377920 fw 2080 2211 8 Jp))&&((((a1 dy gk gi df 32 32 9 Jq)&&(a1 dy gk gi df 32 32 9 Jr))&&(a1 ii uq zf yx 32 34 7 Di))&&(a1 fv 6444548748 8591507714 ed jy 0x218a4924 9 Dj)))&&((((a1 dy gk gi df em 0x1f8a49238e1 9 Fh)&&(a1 dy gk gi df ef 0x8a49238e1 9 Fi))&&(a1 td 4502585856 26039289088 fw 32 35 8 Js))&&(a1 dz gl ia df 32 32 9 Jt)))&&((((a1 er pw rm df ef 0x9628a1862 9 Ju)&&(a1 ya 4301259276 25770853648 fw 0 0 8 Jw))&&(a1 dz gl ia df 32 32 9 Jx))&&(a1 dz gl ia df 32 32 9 Jy)))=true:=by decide +kernel
lemma o9:(((((((a1 dz gl ia df gb 0x228a3 9 Jz)&&(a1 ea fp fx dk 2080 2080 10 Ka))&&(a1 ea fp fx dk 2080 2144 10 Kc))&&(a1 dy gk gi df 32 32 9 Kd))&&((((a1 dy gk gi df 32 33 9 Ke)&&(a1 gw zh ze ed 0 0 7 Kf))&&(a1 dy gk gi df fd 0x8628e2 9 Kg))&&(a1 ea fp fx dk 2080 2080 10 Kh)))&&((((a1 ea fp fx dk 32 32 10 Ki)&&(a1 ea fp fx dk 32 32 10 Km))&&(a1 ea fp fx dk 32 32 10 Kn))&&(a1 ea fp fx dk 32 32 10 Ko)))&&((((a1 ea fp fx dk 32 32 10 Kp)&&(a1 ea fp fx dk gn 0x8a2924924861962 10 Kq))&&(a1 dr es eo ds 32 32 9 Kr))&&(a1 dr es eo ds 32 32 9 Ks)))=true:=by decide +kernel
lemma p0:(((((((a1 dr es eo ds 32 33 9 Kt)&&(a1 dr es eo ds 32 32 9 Ku))&&(a1 dr es eo ds gn 0x9249218a2924923 9 Fa))&&(a1 dr es eo ds ft 0x9208a2924923 9 Fs))&&((((a1 dr es eo ds ef 0x8a2924923 9 Ft)&&(a1 dr es eo ds gb 0x23860 9 Kv))&&(a1 dr es eo ds 2080 2084 9 Kw))&&(a1 dr es eo ds ef 0x863924924 9 Kx)))&&((((a1 dr es eo ds fk aa1 9 Er)&&(a1 dr es eo ds ek 0x218e49238e3863 9 Es))&&(a1 ew iu iw du 32 33 10 Ky))&&(a1 ew iu iw du 32 33 10 Kz)))&&((((a1 fh ko kp df fd 0x8e28e1 9 La)&&(a1 fh ko kp df fd 0x8e38e2 9 Lb))&&(a1 fh ko kp df 32 33 9 Lc))&&(a1 fh ko kp df 32 33 9 Ld)))=true:=by decide +kernel
lemma n2:(((((((a1 fh ko kp df fd 0x8e3922 9 Le)&&(a1 ew iu iw du 32 32 10 Lf))&&(a1 ew iu iw du 32 34 10 Lg))&&(a1 oc 37178454024 9714040867 ds 2080 2146 9 Lh))&&((((a1 ew iu iw du 32 32 10 Li)&&(a1 ew iu iw du 2080 2276 10 Lj))&&(a1 er pw rm df fd 0x8a2963 9 Lk))&&(a1 er pw rm df 2080 2275 9 Ll)))&&((((a1 er pw rm df gb 0x23922 9 Lm)&&(a1 tc 4502589440 27130183680 dt fd 0x8a38e1 9 Ln))&&(a1 dn dv dw dd 32 33 11 Lo))&&(a1 dn dv dw dd 32 33 11 Lp)))&&((((a1 dn dv dw dd 32 34 11 Lq)&&(a1 fg pv zi df jy 0x238628a2 9 Lr))&&(a1 vi pv 1134297379 dp 32 32 10 Ls))&&(a1 dn dv dw dd 32 32 11 Lt)))=true:=by decide +kernel
lemma n3:(((((((a1 dn dv dw dd 32 35 11 Lu)&&(a1 kl xv zd df 2080 2147 8 Fl))&&(a1 kl xv zd df 32 35 8 Fm))&&(a1 dn dv dw dd em 0x248a38e58e5 11 Lv))&&((((a1 dn dv dw dd 32 35 11 Lw)&&(a1 dn dv dw dd 32 33 11 Lx))&&(a1 dn dv dw dd 32 35 11 Ly))&&(a1 dn dv dw dd 32 33 11 Lz)))&&((((a1 dn dv dw dd 32 34 11 Ma)&&(a1 dn dv dw dd ek 0x229639a29659a6 11 Mb))&&(a1 dn dv dw dd 32 35 11 Mc))&&(a1 dn dv dw dd 32 35 11 Md)))&&((((a1 dn dv dw dd 32 34 11 Me)&&(a1 dn dv dw dd 32 32 11 Mf))&&(a1 dn dv dw dd 32 35 11 Mg))&&(a1 dn dv dw dd em 0x228a4925962 11 Mh)))=true:=by decide +kernel
lemma n4:(((((((a1 va pv 18572379443 dp gb 0x228a0 10 Mi)&&(a1 dn dv dw dd 32 32 11 Mj))&&(a1 dn dv dw dd 2080 2210 11 Mk))&&(a1 dn dv dw dd ef 0x8a38a59a3 11 Ml))&&((((a1 dn dv dw dd 32 32 11 Mm)&&(a1 dn dv dw dd 32 34 11 Mn))&&(a1 dn dv dw dd fy wq 11 Mo))&&(a1 a9 fa fq dh eg ts 14 Cr)))&&((((a1 el oa kq df gb 0x228a2 10 Cs)&&(a1 ff km nx du 32 32 11 Ct))&&(a1 et jj mg ds fd 0x8628e3 10 Cu))&&(a1 ff km nx du 32 32 11 Cv)))&&((((a1 jl xy yd ds gb 0x238a2 10 Cw)&&(a1 ff km nx du 32 32 11 Cx))&&(a1 jl xy yd ds fd 0x9238a2 10 Cy))&&(a1 ff km nx du 32 32 11 Cz)))=true:=by decide +kernel
lemma n5:(((((((a1 et jj mg ds ef 0x8e38a28a2 9 Da)&&(a1 ff km nx du ft 0x8649249a1862 11 Db))&&(a1 a9 fa fq dh gn 0xa259249679e38a4 14 Dc))&&(a1 rt 37048289472 18581554176 df jy 0x238e38a2 9 Dd))&&((((a1 s3 41410365632 18582603008 dp em 0x258628a2922 11 De)&&(a1 rx uq 25769805074 fw 0 0 8 Df))&&(a1 dr es eo ds ef 0x9618a4961 10 Dg))&&(a1 eu jd iy dp 32 32 11 Dh)))&&((((a1 dr es eo ds 32 32 10 Dk)&&(a1 eu jd iy dp 32 32 11 Dl))&&(a1 oe 6444556940 8591556866 uf fd 0x861962 10 Dm))&&(a1 eu jd iy dp 32 32 11 Dn)))&&((((a1 eu jd iy dp 32 32 11 Do)&&(a1 eu jd iy dp ib zm 11 Dp))&&(a1 en gr io dk 32 33 11 Dq))&&(a1 en gr io dk 32 33 11 Dr)))=true:=by decide +kernel
lemma n6:(((((((a1 fg pv zi df fd 0x8e38a2 10 Ds)&&(a1 en gr io dk 32 32 11 Dt))&&(a1 en gr io dk 32 33 11 Du))&&(a1 fb kn ny dt ft 0x9218e59628e3 10 Dv))&&((((a1 en gr io dk 32 32 11 Dw)&&(a1 en gr io dk fk aa2 11 Dx))&&(a1 xp 41542486732 9724231971 dq 32 32 12 Dy))&&(a1 a9 fa fq dh ft 0x9649248e2965 14 Dz)))&&((((a1 ex jv ix dp 2080 2144 10 Ea)&&(a1 ex jv ix dp 2080 2144 10 Eb))&&(a1 ex jv ix dp 2080 2144 10 Ec))&&(a1 ey ro py df 32 33 9 Ed)))&&((((a1 ey ro py df 32 32 9 Ee)&&(a1 ey ro py df 32 33 9 Ef))&&(a1 ey ro py df fd 0x924924 9 Eg))&&(a1 ex jv ix dp 2080 2080 10 Eh)))=true:=by decide +kernel
lemma u7:(((((a1 ex jv ix dp em 0x25861824924 10 Et)&&(a1 ex jv ix dp ef 0x861824924 10 Eu))&&((a1 a9 fa fq dh ek 0x23922965924925 14 Ei)&&((a1 a9 fa fq dh em 0x24964925962 14 Ej)&&(a1 a9 fa fq dh em 0x258a39e4926 14 Ek))))&&((a1 sl 207626880 303678720 df gb 0x228a2 10 El)&&((a1 iz 6513754304 18574214400 dt fd 0x8a28a1 10 Em)&&(a1 ve xz 9663725824 ed 0 0 8 En))))&&((a1 xl xz 26843661568 uf 32 32 9 Eo)&&((a1 et jj mg ds 32 32 9 Ep)&&(a1 xm 37184745472 27171586048 dp ef 0x8618a58a5 11 Eq))))=true:=by decide +kernel
lemma O9:a4 fe 4684 49409 kc 0 0 5 [] Qi Y=true:=by decide +kernel
lemma s0:b9 fe 5:=t9 (I (I n7)) a3 O9
lemma s1:b9 sj 5:=c7 (X (I (I (I c4))) (a5 s0))
lemma g8:b9 ke 5:=c7 (X (F (I (I c4))) (a5 s0))
lemma q25:a4 ez 2101260 1359873 kc 0 0 5 [] Qj Y=true:=by decide +kernel
lemma i5:b9 ez 5:=t9 (F (I n7)) a3 q25
lemma E3:b9 sk 5:=c7 (X (G (I (I c4))) (a5 i5))
lemma q26:a4 gh 677515264 293961728 fw gb 0x21861 7 [] Qk Y=true:=by decide +kernel
lemma r0:b9 gh 7:=t9 (G (I n7)) (E s1 (E g8 (E E3 a3))) q26
lemma Af:b9 vf 7:=c7 (X (H (I (I c4))) (a5 r0))
lemma q27:b9 sx 7:=c7 (X (I (F (I c4))) (a5 r0))
lemma Ag:b9 fr 7:=c7 (X (F (F (I c4))) (a5 r0))
lemma Qd:b9 yh 7:=c7 (X (G (F (I c4))) (a5 r0))
lemma v4:b9 jb 5:=c7 (X (H (F (I c4))) (a5 s0))
lemma w9:b9 ij 5:=c7 (X (I (G (I c4))) (a5 s0))
lemma x0:b9 gp 5:=c7 (X (F (G (I c4))) (a5 s0))
lemma D8:b9 sn 5:=c7 (X (G (G (I c4))) (a5 s0))
lemma z6:b9 pf 5:=c7 (X (H (G (I c4))) (a5 s0))
lemma q1y:a4 455 196 259 511 0 0 3 [] Pj Y=true:=by decide +kernel
lemma H3:b9 455 3:=t9 (H (I n7)) a3 q1y
lemma B0:b9 vn 3:=c7 (X (I (H (I c4))) (a5 H3))
lemma D9:b9 xg 3:=c7 (X (F (H (I c4))) (a5 H3))
lemma q1z:a4 mo 671226440 16810017 zl 32 32 6 [] Pk Y=true:=by decide +kernel
lemma x1:b9 mo 6:=t9 (I (F n7)) (E v4 a3) q1z
lemma v5:b9 ic 6:=c7 (X (G (H (I c4))) (a5 x1))
lemma q1A:a4 dx ie ip dt gn 0x8619248a28a28a2 8 [] Pl Y=true:=by decide +kernel
lemma H4:b9 dx 8:=t9 (F (F n7)) (E s0 (E v4 (E w9 (E x0 (E D8 (E z6 (E B0 (E D9 (E x1 (E v5 a3)))))))))) q1A
lemma q1S:b9 771943342 8:=c7 (X (H (H (I c4))) (a5 H4))
lemma E0:b9 L6 3:=c7 (X (I (I (F c4))) (a5 H3))
lemma H5:b9 83906565 3:=c7 (X (F (I (F c4))) (a5 H3))
lemma B1:b9 sp 5:=c7 (X (G (I (F c4))) (a5 i5))
lemma B2:b9 wd 5:=c7 (X (H (I (F c4))) (a5 i5))
lemma q1B:a4 pl 740425740 9486368 ed 32 32 6 [] Pm Y=true:=by decide +kernel
lemma O7:b9 pl 6:=t9 (G (F n7)) (E B1 a3) q1B
lemma q1H:a4 xh 4680 99345 kc 0 0 4 [] Ps Y=true:=by decide +kernel
lemma H9:b9 xh 4:=t9 (H (F n7)) a3 q1H
lemma q1C:a4 ir 4684 115985 ed 2080 2144 6 [] Pn Y=true:=by decide +kernel
lemma p3:b9 ir 6:=t9 (I (G n7)) (E s0 (E H9 a3)) q1C
lemma H6:b9 zv 6:=c7 (X (I (F (F c4))) (a5 p3))
lemma Zo:a4 et jj mg ds ig kd 8 [] Ex bq=true:=by decide +kernel
lemma iK:N et bq 8 []:=a8 (F (G n7)) (E (Z 3839 i5) (E (Z 3839 v4) (E (Z 3839 w9) (E (Z 3839 g8) (E (Z 3839 D9) (E (Z 3839 E0) (E (Z 3839 H5) (E (Z 3839 B1) (E (Z 3839 B2) (E (Z 3839 O7) (E (Z 3839 H6) a3))))))))))) Zo
lemma kQ:a4 sf 2147484360 9663676419 kc 0 0 5 [] Ht bh=true:=by decide +kernel
lemma L4:O sf bh 5:=e4 (G (G n7)) a3 kQ
lemma kR:a4 ra 2147496648 yz ed 32 33 7 [] Hu bh=true:=by decide +kernel
lemma G8:O ra bh 7:=e4 (H (G n7)) (E L4 a3) kR
lemma rF:O pl bp 7:=X (F (F (F c4))) G8
lemma aJ:a4 et jj mg ds ig 0x218228a49248a28a2 8 [dc] Fr bp=true:=by decide +kernel
lemma jL:N et bp 8 [dc]:=a8 (I (H n7)) (E (Z 4079 i5) (E (Z 4079 v4) (E (Z 4079 w9) (E (Z 4079 g8) (E (Z 4079 D9) (E (Z 4079 E0) (E (Z 4079 H5) (E (Z 4079 B1) (E (Z 4079 B2) (E rF (E (Z 4079 H6) a3))))))))))) aJ
lemma aT:a4 et jj mg ds ig kd 8 [dj,dc] Ga bl=true:=by decide +kernel
lemma jW:N et bl 8 [dj,dc]:=a8 (F (H n7)) (E (Z 4031 i5) (E (Z 4031 v4) (E (Z 4031 w9) (E (Z 4031 g8) (E (Z 4031 D9) (E (Z 4031 E0) (E (Z 4031 H5) (E (Z 4031 B1) (E (Z 4031 B2) (E (Z 4031 O7) (E (Z 4031 H6) a3))))))))))) aT
lemma aU:a4 et jj mg ds ig kd 8 [dj,di,dc] Gb Y=true:=by decide +kernel
lemma jX:N et Y 8 [dj,di,dc]:=a8 (G (H n7)) (E (a5 i5) (E (a5 v4) (E (a5 w9) (E (a5 g8) (E (a5 D9) (E (a5 E0) (E (a5 H5) (E (a5 B1) (E (a5 B2) (E (a5 O7) (E (a5 H6) a3))))))))))) aU
lemma jM:N et Y 8 [dj,dc]:=b4 di (G (F (F c4))) jW (b3 (H (F (F c4))) jX)
lemma iL:N et Y 8 [dc]:=b4 dj (I (G (F c4))) jL (b3 (F (G (F c4))) jM)
lemma iM:N et Y 8 []:=b4 dc (G (G (F c4))) iK (b3 (H (G (F c4))) iL)
lemma E1:b9 et 8:=c7 (i7 iM)
lemma Qe:b9 yc 8:=c7 (X (I (H (F c4))) (a5 E1))
lemma Z9:b9 oc 8:=c7 (X (F (H (F c4))) (a5 E1))
lemma Aa:b9 vp 5:=c7 (X (G (H (F c4))) (a5 i5))
lemma q1T:b9 48330178605 6:=c7 (X (H (H (F c4))) (a5 p3))
lemma Ab:b9 vj 6:=c7 (X (I (I (G c4))) (a5 p3))
lemma H7:b9 pn 6:=c7 (X (F (I (G c4))) (a5 p3))
lemma q1D:a4 845 588 257 255 0 0 4 [] Po bf=true:=by decide +kernel
lemma l3:O 845 bf 4:=e4 (H (H n7)) a3 q1D
lemma Ac:b9 vd 6:=c7 (X (G (I (G c4))) (a5 x1))
lemma q1E:a4 fb kn ny dt 2080 2146 8 [] Pp bk=true:=by decide +kernel
lemma q1U:N fb bk 8 []:=a8 (I (I n8)) (E (Z 2047 x0) (E (Z 2047 Ac) a3)) q1E
set_option maxHeartbeats 0 in
lemma q1F:a4 fb kn ny dt 32 33 8 [da] Pq bi=true:=by decide +kernel
lemma q1V:N fb bi 8 [da]:=a8 (F (I n8)) (E (Z 3583 v5) a3) q1F
lemma H8:b9 rv 5:=c7 (X (H (I (G c4))) (a5 s0))
lemma E2:b9 ja 5:=c7 (X (I (F (G c4))) (a5 s0))
lemma q1G:a4 ii uq zf yx 0 0 5 [] Pr Y=true:=by decide +kernel
lemma Ad:b9 ii 5:=t9 (G (I n8)) a3 q1G
lemma Ae:b9 vh 4:=c7 (X (F (F (G c4))) (a5 H9))
lemma q1R:a4 fe 4684 49409 kc 32 33 6 [] Qc bf=true:=by decide +kernel
lemma j4:O fe bf 6:=e4 (H (I n8)) (E l3 a3) q1R
lemma D0:O gc bf 6:=X (G (F (G c4))) j4
lemma w8:O gf bf 4:=X (H (F (G c4))) l3
lemma lD:a4 zy 4680 32769 255 0 0 4 [] Ig bf=true:=by decide +kernel
lemma G9:O zy bf 4:=e4 (I (F n8)) a3 lD
lemma M0:O uo bf 4:=X (I (G (G c4))) G9
lemma N3:O tp bf 4:=X (F (G (G c4))) G9
lemma N4:O jx bf 4:=X (G (G (G c4))) G9
lemma D5:O 910 bf 4:=X (H (G (G c4))) l3
lemma Ny:O 58254 bf 6:=X (I (H (G c4))) j4
lemma mY:a4 gw zh ze ed em 0x218e38e38e1 8 [] Kb bf=true:=by decide +kernel
lemma N5:O gw bf 8:=e4 (F (F n8)) (E D0 (E w8 (E M0 (E N3 (E N4 (E D5 (E Ny a3))))))) mY
lemma Nz:O it bq 8:=X (F (H (G c4))) N5
lemma Zw:a4 fb kn ny dt em 0x1f8e18a2862 8 [db,da] Ff bq=true:=by decide +kernel
lemma iV:N fb bq 8 [db,da]:=a8 (G (F n8)) (E (Z 3839 x0) (E (Z 3839 v5) (E (Z 3839 H8) (E (Z 3839 E2) (E (Z 3839 Ac) (E (Z 3839 Ae) (E Nz a3))))))) Zw
lemma Zx:a4 fb kn ny dt ef 0x8e18a2862 8 [dc,db,da] Fg Y=true:=by decide +kernel
lemma iW:N fb Y 8 [dc,db,da]:=a8 (H (F n8)) (E (a5 x0) (E (a5 v5) (E (a5 H8) (E (a5 E2) (E (a5 Ac) (E (a5 Ae) a3)))))) Zx
lemma q1W:N fb Y 8 [db,da]:=b4 dc (G (G (F c4))) iV (b3 (G (H (G c4))) iW)
lemma q1X:N fb Y 8 [da]:=b4 db (H (H (G c4))) q1V (b3 (I (I (H c4))) q1W)
lemma q1Y:N fb Y 8 []:=b4 da (F (I (H c4))) q1U (b3 (G (I (H c4))) q1X)
lemma Qf:b9 fb 8:=c7 (i7 q1Y)
lemma q1I:a4 xq 39395002956 9690153249 dp jy 0x208a28a3 9 [] Pt Y=true:=by decide +kernel
lemma q1Z:b9 xq 9:=t9 (I (G n8)) (E Aa (E q1T (E Ab (E H7 (E Qf a3))))) q1I
lemma q1J:a4 sg 68 1310977 255 0 0 4 [] Pu bf=true:=by decide +kernel
lemma z7:O sg bf 4:=e4 (F (G n8)) a3 q1J
lemma I0:O so bf 4:=X (H (I (H c4))) z7
lemma D3:b9 gg 5:=c7 (X (I (F (H c4))) (a5 i5))
lemma q1K:a4 ei ur um ed fd 0x8628e1 7 [] Pv bf=true:=by decide +kernel
lemma x2:O ei bf 7:=e4 (G (G n8)) (E (Z 4094 i5) (E (Z 4094 E0) (E I0 (E (Z 4094 D3) a3)))) q1K
lemma Qg:O pg bk 7:=X (F (F (H c4))) x2
lemma q1L:a4 eh jk im dt 32 32 8 [] Pw bk=true:=by decide +kernel
lemma q20:N eh bk 8 []:=a8 (H (G n8)) (E Qg a3) q1L
lemma q1M:a4 fc 2147495944 yz kc 32 33 6 [] Px bf=true:=by decide +kernel
lemma p4:O fc bf 6:=e4 (I (H n8)) (E I0 a3) q1M
lemma Qh:O rp bg 6:=X (G (F (H c4))) p4
lemma q1N:a4 eh jk im dt 0 0 8 [da] Py br=true:=by decide +kernel
lemma q21:N eh br 8 [da]:=a8 (F (H n8)) a3 q1N
lemma O8:O 1365 bl 4:=X (H (F (H c4))) z7
lemma z8:b9 pk 5:=c7 (X (I (G (H c4))) (a5 i5))
lemma q1O:a4 eh jk im dt gb 0x228e1 8 [dg,da] Pz bl=true:=by decide +kernel
lemma q22:N eh bl 8 [dg,da]:=a8 (G (H n8)) (E (Z 4031 H7) (E O8 (E (Z 4031 z8) a3))) q1O
lemma q1P:a4 eh jk im dt 0 0 8 [di,dg,da] Qa bp=true:=by decide +kernel
lemma q23:N eh bp 8 [di,dg,da]:=a8 (H (H n8)) a3 q1P
lemma q1Q:a4 eh jk im dt 0 0 8 [dj,di,dg,da] Qb bo=true:=by decide +kernel
lemma q24:N eh bo 8 [dj,di,dg,da]:=a8 (I (I n9)) a3 q1Q
lemma A8:O gp bh 6:=X (F (G (H c4))) j4
lemma kD:a4 eh jk im dt 0 0 8 [dm,dj,di,dg,da] Hg bq=true:=by decide +kernel
lemma pM:N eh bq 8 [dm,dj,di,dg,da]:=a8 (F (I n9)) a3 kD
lemma V4:b9 xe 5:=c7 (X (G (G (H c4))) (a5 i5))
lemma kE:a4 eh jk im dt fd 0x8a18a2 8 [dm,dj,di,dc,dg,da] Hh Y=true:=by decide +kernel
lemma pN:N eh Y 8 [dm,dj,di,dc,dg,da]:=a8 (G (I n9)) (E (a5 z8) (E (a5 x0) (E (a5 H7) (E (a5 V4) a3)))) kE
lemma pO:N eh Y 8 [dm,dj,di,dg,da]:=b4 dc (G (G (F c4))) pM (b3 (H (G (H c4))) pN)
lemma pP:N eh Y 8 [dj,di,dg,da]:=b4 dm (I (H (H c4))) q24 (b3 (F (H (H c4))) pO)
lemma pQ:N eh Y 8 [di,dg,da]:=b4 dj (I (G (F c4))) q23 (b3 (G (H (H c4))) pP)
lemma pR:N eh Y 8 [dg,da]:=b4 di (G (F (F c4))) q22 (b3 (H (H (H c4))) pQ)
lemma pS:N eh Y 8 [da]:=b4 dg (I (I (I b7))) q21 (b3 (F (I (I b7))) pR)
lemma pT:N eh Y 8 []:=b4 da (F (I (H c4))) q20 (b3 (G (I (H c4))) pS)
lemma q9:b9 eh 8:=c7 (i7 pT)
lemma V5:b9 xd 8:=c7 (X (G (I (I b7))) (a5 q9))
lemma Ms:b9 yf 8:=c7 (X (H (I (I b7))) (a5 q9))
lemma C8:b9 yv 3:=c7 (X (I (F (I b7))) (a5 H3))
lemma L2:b9 vy 5:=c7 (X (F (F (I b7))) (a5 s0))
lemma G4:b9 rp 5:=c7 (X (G (F (I b7))) (a5 i5))
lemma G5:b9 wn 4:=c7 (X (H (F (I b7))) (a5 H9))
lemma lC:a4 ir 4684 115985 ed 32 32 7 [] If bf=true:=by decide +kernel
lemma L9:O ir bf 7:=e4 (H (I n9)) (E j4 a3) lC
lemma Zn:a4 ej jf jg df ft 0x8e28a49208a2 8 [] Ew bf=true:=by decide +kernel
lemma iH:N ej bf 8 []:=a8 (I (F n9)) (E (Z 4094 i5) (E (Z 4094 s0) (E L9 (E (Z 4094 B0) (E (Z 4094 C8) (E (Z 4094 L2) (E (Z 4094 G4) (E (Z 4094 G5) a3)))))))) Zn
lemma G7:O 845 bh 4:=X (I (G (I b7))) l3
lemma aI:a4 ej jf jg df ek uh 8 [63] Fq bh=true:=by decide +kernel
lemma jJ:N ej bh 8 [63]:=a8 (F (F n9)) (E (Z 4093 i5) (E (Z 4093 s0) (E (Z 4093 p3) (E (Z 4093 B0) (E (Z 4093 C8) (E (Z 4093 L2) (E (Z 4093 G4) (E (Z 4093 G5) (E G7 a3))))))))) aI
lemma V7:O rg bo 4:=X (F (G (I b7))) l3
lemma aP:a4 ej jf jg df ek uh 8 [63,4032] Fw bo=true:=by decide +kernel
lemma jS:N ej bo 8 [63,4032]:=a8 (G (F n9)) (E (Z 4087 i5) (E (Z 4087 s0) (E (Z 4087 p3) (E (Z 4087 B0) (E (Z 4087 C8) (E (Z 4087 L2) (E (Z 4087 G4) (E (Z 4087 G5) (E V7 a3))))))))) aP
lemma aQ:a4 ej jf jg df ft 0x8e28a49218a2 8 [63,4032,dm] Fx Y=true:=by decide +kernel
lemma jT:N ej Y 8 [63,4032,dm]:=a8 (H (F n9)) (E (a5 i5) (E (a5 s0) (E (a5 p3) (E (a5 B0) (E (a5 C8) (E (a5 L2) (E (a5 G4) (E (a5 G5) a3)))))))) aQ
lemma jK:N ej Y 8 [63,4032]:=b4 dm (I (H (H c4))) jS (b3 (G (G (I b7))) jT)
lemma iI:N ej Y 8 [63]:=b4 4032 (H (G (I b7))) jJ (b3 (I (H (I b7))) jK)
lemma iJ:N ej Y 8 []:=b4 63 (F (H (I b7))) iH (b3 (G (H (I b7))) iI)
lemma z4:b9 ej 8:=c7 (i7 iJ)
lemma Mt:O yj bj 4:=X (H (H (I b7))) z7
lemma kF:a4 gc 6442459148 8589983746 kc 0 0 6 [] Hi bu=true:=by decide +kernel
lemma V6:O gc bu 6:=e4 (I (G n9)) a3 kF
lemma kG:a4 fr 6444556300 8591556610 fw 2080 2147 8 [] Hj bu=true:=by decide +kernel
lemma A9:O fr bu 8:=e4 (F (G n9)) (E (c5 (I (I (F b7))) Mt) (E V6 a3)) kG
lemma Mu:O fr bv 8:=X (F (I (F b7))) A9
lemma kH:a4 ep jw ju df 32 32 9 [] Hk bv=true:=by decide +kernel
lemma pU:N ep bv 9 []:=a8 (G (G n9)) (E Mu a3) kH
lemma kI:a4 gu 4301258764 25770852368 kc 32 34 7 [] Hl cc=true:=by decide +kernel
lemma t5:O gu cc 7:=e4 (H (G n9)) (E (c5 (G (I (F b7))) V7) a3) kI
lemma pV:O gc bR 7:=X (H (I (F b7))) t5
lemma kJ:a4 ep jw ju df 32 33 9 [dc] Hm bR=true:=by decide +kernel
lemma pW:N ep bR 9 [dc]:=a8 (I (H n9)) (E pV a3) kJ
lemma C9:O ez bg 6:=X (I (F (F b7))) p4
lemma kK:a4 fs sy tm ed 2080 2145 8 [] Hn cd=true:=by decide +kernel
lemma pX:N fs cd 8 []:=a8 (F (H n9)) (E (c5 (F (F (F b7))) Qh) (E (c5 (F (F (F b7))) C9) a3)) kK
lemma kL:a4 kb 4202500 1654802 yx 0 0 7 [] Ho bz=true:=by decide +kernel
lemma t6:O kb bz 7:=e4 (G (H n9)) a3 kL
lemma kM:a4 fs sy tm ed 0 0 8 [db] Hp bz=true:=by decide +kernel
lemma pY:N fs bz 8 [db]:=a8 (H (H n9)) a3 kM
lemma kN:a4 fs sy tm ed 0 0 8 [db,dg] Hq cu=true:=by decide +kernel
lemma pZ:N fs cu 8 [db,dg]:=a8 (I (I o2)) a3 kN
lemma mS:a4 fj 6446645252 17181442066 kc 0 0 7 [] Jv bx=true:=by decide +kernel
lemma D4:O fj bx 7:=e4 (F (I o2)) a3 mS
lemma fI:O rp cf 7:=X (G (F (F b7))) D4
lemma aA:a4 fs sy tm ed fd 0x923821 8 [dc,db,dg] Fj cf=true:=by decide +kernel
lemma iZ:N fs cf 8 [dc,db,dg]:=a8 (G (I o2)) (E (c5 (H (F (F b7))) C9) (E fI (E (Z 4027 G5) (E (Z 4027 E0) a3)))) aA
lemma aB:a4 fs sy tm ed 2080 2145 8 [di,dc,db,dg] Fk bg=true:=by decide +kernel
lemma jA:N fs bg 8 [di,dc,db,dg]:=a8 (H (I o2)) (E Qh (E C9 a3)) aB
lemma qA:N fs bg 8 [dc,db,dg]:=b4 di (I (G (F b7))) iZ (b3 (F (G (F b7))) jA)
lemma qB:N fs bg 8 [db,dg]:=b4 dc (G (G (F b7))) pZ (b3 (H (G (F b7))) qA)
lemma qC:N fs bg 8 [db]:=b4 dg (I (H (F b7))) pY (b3 (F (H (F b7))) qB)
lemma qD:N fs bg 8 []:=b4 db (G (H (F b7))) pX (b3 (H (H (F b7))) qC)
lemma v2:O fs bg 8:=i7 qD
lemma qE:O ei bl 8:=X (I (I (G b7))) v2
lemma kO:a4 ep jw ju df 32 32 9 [dl,dc] Hr ca=true:=by decide +kernel
lemma qF:N ep ca 9 [dl,dc]:=a8 (I (F o2)) (E (c5 (F (I (G b7))) qE) a3) kO
lemma G6:O wp bf 4:=X (G (I (G b7))) z7
lemma G2:b9 tb 5:=c7 (X (H (I (G b7))) (a5 V4))
lemma Go:O kt bi 6:=X (I (F (G b7))) j4
lemma Zu:a4 ep jw ju df ek 0x228e29248e4862 9 [di,dl,dc] Fd bs=true:=by decide +kernel
lemma iT:N ep bs 9 [di,dl,dc]:=a8 (F (F o2)) (E (c5 (F (F (G b7))) p4) (E (c5 (F (F (G b7))) x2) (E (c5 (F (F (G b7))) I0) (E (Z 3582 i5) (E (c5 (F (F (G b7))) w8) (E (c5 (F (F (G b7))) G6) (E (c5 (F (F (G b7))) D0) (E (Z 3582 G2) (E (c5 (G (F (G b7))) Go) a3))))))))) Zu
lemma Zv:a4 ep jw ju df ft 0x8e29248e4862 9 [di,dl,dc,db] Fe bf=true:=by decide +kernel
lemma iU:N ep bf 9 [di,dl,dc,db]:=a8 (G (F o2)) (E p4 (E x2 (E I0 (E (Z 4094 i5) (E w8 (E G6 (E D0 (E (Z 4094 G2) a3)))))))) Zv
lemma qG:N ep bf 9 [di,dl,dc]:=b4 db (H (F (G b7))) iT (b3 (I (G (G b7))) iU)
lemma qH:N ep bf 9 [dl,dc]:=b4 di (F (G (G b7))) qF (b3 (G (G (G b7))) qG)
lemma qI:N ep bf 9 [dc]:=b4 dl (H (G (G b7))) pW (b3 (I (H (G b7))) qH)
lemma qJ:N ep bf 9 []:=b4 dc (F (H (G b7))) pU (b3 (H (G (F c4))) qI)
lemma Mv:O ep bf 9:=i7 qJ
lemma Mw:O ru bt 6:=X (G (H (G b7))) V6
lemma V8:O 2860 bh 4:=X (H (H (G b7))) l3
lemma kP:a4 ic 738200140 16777505 zl gb 0x228a0 7 [] Hs bh=true:=by decide +kernel
lemma V9:O ic bh 7:=e4 (H (F o2)) (E A8 (E V8 (E G7 a3))) kP
lemma Mx:O xr bp 7:=X (I (I (H b7))) G8
set_option maxHeartbeats 0 in
lemma kS:a4 dz gl ia df 2080 2146 9 [] Hv bt=true:=by decide +kernel
lemma qK:N dz bt 9 []:=a8 (I (G o2)) (E Mw (E (c5 (F (I (H b7))) Mx) a3)) kS
lemma qL:O tj cq 8:=X (G (I (H b7))) A9
lemma kT:a4 dz gl ia df 32 32 9 [da] Hw cq=true:=by decide +kernel
lemma qM:N dz cq 9 [da]:=a8 (F (G o2)) (E qL a3) kT
lemma qN:O tk cb 7:=X (H (I (H b7))) t5
lemma kU:a4 dz gl ia df 32 33 9 [dc,da] Hx cb=true:=by decide +kernel
lemma qO:N dz cb 9 [dc,da]:=a8 (G (G o2)) (E qN a3) kU
lemma W0:O vo bp 4:=X (I (F (H b7))) l3
lemma qP:O tk bp 6:=X (F (F (H b7))) j4
lemma kV:a4 vn 4164 16641 511 0 0 4 [] Hy bf=true:=by decide +kernel
lemma W1:O vn bf 4:=e4 (H (G o2)) a3 kV
set_option maxHeartbeats 0 in
lemma kW:a4 dz gl ia df gb 0x22921 9 [dl,dc,da] Hz bp=true:=by decide +kernel
lemma qQ:N dz bp 9 [dl,dc,da]:=a8 (I (H o2)) (E Mx (E W0 (E qP a3))) kW
lemma qR:N dz bp 9 [dc,da]:=b4 dl (G (F (H b7))) qO (b3 (H (F (H b7))) qQ)
lemma qS:N dz bp 9 [da]:=b4 dc (I (G (H b7))) qM (b3 (F (G (H b7))) qR)
lemma qT:N dz bp 9 []:=b4 da (G (G (H b7))) qK (b3 (G (I (H c4))) qS)
lemma My:O dz bp 9:=i7 qT
lemma Mz:O er bk 9:=X (H (G (H b7))) My
lemma Na:O xx bg 4:=X (I (H (H b7))) l3
lemma L5:O ke bg 6:=X (F (H (H b7))) j4
lemma W2:b9 vg 5:=c7 (X (G (H (H b7))) (a5 i5))
lemma kX:a4 vc 39393038336 9680502784 ed 32 34 7 [] Ia bg=true:=by decide +kernel
lemma Nb:O vc bg 7:=e4 (F (H o2)) (E Na a3) kX
lemma W3:O we bg 4:=X (H (H (H b7))) z7
lemma W4:O gg bg 6:=X (I (I (I c6))) p4
lemma Ob:O gg cf 7:=X (F (I (I c6))) D4
lemma aE:a4 ei ur um ed gb 0x208e1 8 [] Fn cf=true:=by decide +kernel
lemma jE:N ei cf 8 []:=a8 (G (H o2)) (E (c5 (H (F (F b7))) C9) (E (c5 (H (F (F b7))) W3) (E Ob a3))) aE
lemma aG:a4 ei ur um ed gb 0x218e1 8 [di] Fo bg=true:=by decide +kernel
lemma jF:N ei bg 8 [di]:=a8 (H (H o2)) (E C9 (E W3 (E W4 a3))) aG
lemma jG:N ei bg 8 []:=b4 di (I (G (F b7))) jE (b3 (G (I (I c6))) jF)
lemma t7:O ei bg 8:=i7 jG
lemma qU:O tn bg 8:=X (H (I (I c6))) t7
lemma kY:a4 pt 39395135488 9690202112 ds jy 0x208638a4 9 [] Ib bg=true:=by decide +kernel
lemma Nc:O pt bg 9:=e4 (I (I o4)) (E Na (E L5 (E (Z 4091 W2) (E Nb (E qU a3))))) kY
lemma qV:O pt bi 9:=X (I (F (I c6))) Nc
lemma Nd:O zg bg 6:=X (F (F (I c6))) j4
lemma qW:O tb bg 6:=X (G (F (I c6))) p4
lemma Nf:b9 se 5:=c7 (X (H (F (I c6))) (a5 i5))
lemma kZ:a4 ep jw ju df fd 0x8e28a0 9 [] Ic bg=true:=by decide +kernel
lemma qX:O ep bg 9:=e4 (F (I o4)) (E t7 (E Nd (E qW (E (Z 4091 Nf) a3)))) kZ
lemma qY:O jm bs 8:=X (I (G (I c6))) A9
lemma lA:a4 el oa kq df 32 32 9 [] Id bs=true:=by decide +kernel
lemma qZ:N el bs 9 []:=a8 (G (I o4)) (E qY a3) lA
lemma lB:a4 el oa kq df 32 32 9 [db] Ie bv=true:=by decide +kernel
lemma rA:N el bv 9 [db]:=a8 (H (I o4)) (E Mu a3) lB
lemma D1:O rg bf 4:=X (F (G (I c6))) l3
lemma L7:O yu bf 4:=X (G (G (I c6))) z7
lemma L8:b9 yr 5:=c7 (X (H (G (I c6))) (a5 i5))
lemma D2:b9 jm 7:=c7 (X (I (H (I c6))) (a5 r0))
lemma X5:O L0 bn 8:=X (F (H (I c6))) t7
lemma Zs:a4 el oa kq df gn 0x8239218e4924922 9 [dc,db] Fb bR=true:=by decide +kernel
lemma iR:N el bR 9 [dc,db]:=a8 (I (F o4)) (E (c5 (G (H (I c6))) D0) (E (c5 (G (H (I c6))) w8) (E (c5 (G (H (I c6))) G6) (E (c5 (G (H (I c6))) D1) (E (c5 (G (H (I c6))) L7) (E (Z 3966 L8) (E (Z 3966 D2) (E (c5 (G (H (I c6))) M0) (E (Z 3966 G2) (E (c5 (H (H (I c6))) X5) a3)))))))))) Zs
set_option maxHeartbeats 0 in
lemma Zt:a4 el oa kq df ek 0x239218e4924922 9 [dl,dc,db] Fc bf=true:=by decide +kernel
lemma iS:N el bf 9 [dl,dc,db]:=a8 (F (F o4)) (E D0 (E w8 (E G6 (E D1 (E L7 (E (Z 4094 L8) (E (Z 4094 D2) (E M0 (E (Z 4094 G2) a3))))))))) Zt
lemma rB:N el bf 9 [dc,db]:=b4 dl (H (G (G b7))) iR (b3 (I (I (F c6))) iS)
lemma rC:N el bf 9 [db]:=b4 dc (F (H (G b7))) rA (b3 (F (I (F c6))) rB)
lemma rD:N el bf 9 []:=b4 db (H (F (G b7))) qZ (b3 (H (H (F b7))) rC)
lemma W5:O el bf 9:=i7 rD
lemma rE:O 13089374208 bq 4:=X (G (I (F c6))) l3
lemma rG:O tn bp 7:=X (H (I (F c6))) x2
lemma M1:b9 sd 5:=c7 (X (I (F (F c6))) (a5 s0))
lemma rH:b9 14176800768 5:=c7 (X (F (F (F c6))) (a5 i5))
lemma Ng:O zk bk 9:=X (G (F (F c6))) Nc
lemma Nh:O vy bl 6:=X (H (F (F c6))) j4
lemma W6:O fs bl 8:=X (I (G (F c6))) t7
set_option maxHeartbeats 0 in
lemma aM:a4 ej jf jg df ef yk 9 [] Fu cj=true:=by decide +kernel
lemma jP:N ej cj 9 []:=a8 (G (F o4)) (E (Z 4029 B0) (E (Z 4029 C8) (E (c5 (F (G (F c6))) O8) (E (c5 (F (G (F c6))) Nh) (E (c5 (F (G (F c6))) W6) (E (Z 4029 s0) a3)))))) aM
lemma aO:a4 ej jf jg df ef yk 9 [4032] Fv bl=true:=by decide +kernel
lemma jQ:N ej bl 9 [4032]:=a8 (H (F o4)) (E (Z 4031 B0) (E (Z 4031 C8) (E O8 (E Nh (E W6 (E (Z 4031 s0) a3)))))) aO
lemma jR:N ej bl 9 []:=b4 4032 (G (G (F c6))) jP (b3 (H (G (F c6))) jQ)
lemma M2:O ej bl 9:=i7 jR
lemma rI:O pd bk 9:=X (I (H (F c6))) M2
lemma lE:a4 eb fz ga dq 2080 2145 11 [] Ih bk=true:=by decide +kernel
lemma rJ:N eb bk 11 []:=a8 (I (G o4)) (E Ng (E rI a3)) lE
lemma rK:O vu bi 9:=X (F (H (F c6))) My
lemma rL:O 1022361660 bi 7:=X (G (H (F c6))) G8
lemma rM:O 971247168 bi 7:=X (H (H (F c6))) G8
lemma lF:a4 sw 6292044 1312017 fw 0 0 7 [] Ii bi=true:=by decide +kernel
lemma Ni:O sw bi 7:=e4 (F (G o4)) a3 lF
lemma rN:O 494143296 bi 7:=X (I (I (G c6))) Ni
set_option maxHeartbeats 0 in
lemma lG:a4 ta 35030829640 9680453665 ed 0 0 7 [] Ij bh=true:=by decide +kernel
lemma W7:O ta bh 7:=e4 (G (G o4)) a3 lG
lemma lH:a4 xu 37178313416 9714008099 df 2080 2082 8 [] Ik bh=true:=by decide +kernel
lemma rO:O xu bh 8:=e4 (H (G o4)) (E L4 (E W7 a3)) lH
lemma rP:O 766774125 bi 8:=X (F (I (G c6))) rO
lemma lI:a4 zj 744491596 im du ef 0x8628a28a3 10 [] Il bi=true:=by decide +kernel
lemma rQ:O zj bi 10:=e4 (I (H o4)) (E (Z 3583 v5) (E rL (E rM (E rN (E Ni (E rP a3)))))) lI
lemma lJ:a4 eb fz ga dq 2080 2081 11 [da] Im bi=true:=by decide +kernel
lemma rR:N eb bi 11 [da]:=a8 (F (H o4)) (E rK (E rQ a3)) lJ
lemma rS:O pn bq 7:=X (G (I (G c6))) L9
lemma rT:O pf ci 7:=X (H (I (G c6))) t5
lemma lK:a4 dx ie ip dt 32 33 9 [] In ci=true:=by decide +kernel
lemma rU:N dx ci 9 []:=a8 (G (H o4)) (E rT a3) lK
lemma Nj:O pf bf 6:=X (I (F (G c6))) j4
set_option maxHeartbeats 0 in
lemma lL:a4 dx ie ip dt gb 0x238a2 9 [da] Io bs=true:=by decide +kernel
lemma rV:N dx bs 9 [da]:=a8 (H (H o4)) (E (c5 (F (F (G b7))) j4) (E (Z 3582 v5) (E (Z 3582 v4) a3))) lL
lemma rW:O fe ca 7:=X (F (F (G c6))) t5
lemma lM:a4 dx ie ip dt 32 33 9 [db,da] Ip ca=true:=by decide +kernel
lemma rX:N dx ca 9 [db,da]:=a8 (I (I o5)) (E rW a3) lM
lemma Ot:O ij bq 6:=X (G (F (G c6))) j4
lemma Zp:a4 dx ie ip dt ef 0x8a38a3922 9 [di,db,da] Ey bv=true:=by decide +kernel
lemma iN:N dx bv 9 [di,db,da]:=a8 (F (I o5)) (E (c5 (H (F (G c6))) j4) (E (c5 (H (F (G c6))) W1) (E (Z 3838 v4) (E (c5 (I (G (G c6))) Ot) (E (Z 3838 x0) (E (c5 (H (F (G c6))) Nj) a3)))))) Zp
lemma Zq:a4 dx ie ip dt ef 0x8a38e3922 9 [di,dc,db,da] Ez bf=true:=by decide +kernel
lemma iO:N dx bf 9 [di,dc,db,da]:=a8 (G (I o5)) (E j4 (E W1 (E (Z 4094 v4) (E (Z 4094 w9) (E (Z 4094 x0) (E Nj a3)))))) Zq
lemma rY:N dx bf 9 [di,db,da]:=b4 dc (F (H (G b7))) iN (b3 (F (G (G c6))) iO)
lemma rZ:N dx bf 9 [db,da]:=b4 di (F (G (G b7))) rX (b3 (G (G (G c6))) rY)
lemma sA:N dx bf 9 [da]:=b4 db (H (F (G b7))) rV (b3 (I (I (H c4))) rZ)
lemma sB:N dx bf 9 []:=b4 da (H (G (G c6))) rU (b3 (G (I (H c4))) sA)
lemma W8:O dx bf 9:=i7 sB
lemma W9:O dx bq 9:=X (I (H (G c6))) W8
set_option maxHeartbeats 0 in
lemma lN:a4 zt 740432460 26525985 dp ef 0x8e08a4924 10 [] Iq bq=true:=by decide +kernel
lemma sC:O zt bq 10:=e4 (H (I o5)) (E (Z 3839 B1) (E (Z 3839 i5) (E (Z 3839 B2) (E rS (E W9 (E (Z 3839 H6) a3)))))) lN
lemma lO:a4 eb fz ga dq 32 32 11 [db,da] Ir bq=true:=by decide +kernel
lemma sD:N eb bq 11 [db,da]:=a8 (I (F o5)) (E sC a3) lO
lemma Nk:O zw bl 8:=X (F (H (G c6))) t7
lemma lP:a4 eb fz ga dq 2080 2209 11 [dc,db,da] Is bl=true:=by decide +kernel
lemma sE:N eb bl 11 [dc,db,da]:=a8 (F (F o5)) (E M2 (E Nk a3)) lP
lemma Nl:O 5506389 cm 7:=X (G (H (G c6))) t6
lemma lQ:a4 ej jf jg df 32 33 9 [] It cm=true:=by decide +kernel
lemma sF:N ej cm 9 []:=a8 (G (F o5)) (E Nl a3) lQ
lemma lR:a4 sw 6292044 1312017 fw 2080 2275 8 [] Iu bs=true:=by decide +kernel
lemma Nm:O sw bs 8:=e4 (H (F o5)) (E (c5 (F (F (G b7))) D1) (E (c5 (F (F (G b7))) l3) a3)) lR
lemma lS:a4 ej jf jg df 32 32 9 [dg] Iv bs=true:=by decide +kernel
lemma sG:N ej bs 9 [dg]:=a8 (I (G o5)) (E Nm a3) lS
lemma sH:N ej ca 9 [db,dg]:=k9 [db,dg] (c5 (F (I (G b7))) M2)
lemma X0:O L3 br 4:=X (H (H (G c6))) G9
lemma lT:a4 yq 6300296 623634 fw 32 35 8 [] Iw bx=true:=by decide +kernel
lemma X1:O yq bx 8:=e4 (F (G o5)) (E (c5 (I (I (H c6))) X0) a3) lT
lemma sI:O 3461965 bv 8:=X (F (I (H c6))) X1
lemma lU:a4 ej jf jg df 32 32 9 [di,db,dg] Ix bv=true:=by decide +kernel
lemma sJ:N ej bv 9 [di,db,dg]:=a8 (G (G o5)) (E sI a3) lU
set_option maxHeartbeats 0 in
lemma lV:a4 ej jf jg df ef 0x8e3924922 9 [di,dc,db,dg] Iy bf=true:=by decide +kernel
lemma sK:N ej bf 9 [di,dc,db,dg]:=a8 (H (G o5)) (E j4 (E L7 (E W1 (E l3 (E (Z 4094 G4) (E (Z 4094 i5) a3)))))) lV
lemma sL:N ej bf 9 [di,db,dg]:=b4 dc (F (H (G b7))) sJ (b3 (G (I (H c6))) sK)
lemma sM:N ej bf 9 [db,dg]:=b4 di (F (G (G b7))) sH (b3 (H (I (H c6))) sL)
lemma sN:N ej bf 9 [dg]:=b4 db (H (F (G b7))) sG (b3 (I (F (H c6))) sM)
lemma sO:N ej bf 9 []:=b4 dg (F (F (H c6))) sF (b3 (G (F (H c6))) sN)
lemma X2:O ej bf 9:=i7 sO
lemma sP:O mq bp 9:=X (H (F (H c6))) X2
lemma lW:a4 eb fz ga dq 32 33 11 [di,dc,db,da] Iz bp=true:=by decide +kernel
lemma sQ:N eb bp 11 [di,dc,db,da]:=a8 (I (H o5)) (E sP a3) lW
lemma X3:O pg bo 8:=X (I (G (H c6))) v2
lemma lX:a4 eb fz ga dq 32 34 11 [dj,di,dc,db,da] Ja bo=true:=by decide +kernel
lemma sR:N eb bo 11 [dj,di,dc,db,da]:=a8 (F (H o5)) (E X3 a3) lX
lemma lY:a4 eb fz ga dq 32 34 11 [dm,dj,di,dc,db,da] Jb bg=true:=by decide +kernel
lemma sS:N eb bg 11 [dm,dj,di,dc,db,da]:=a8 (G (H o5)) (E v2 a3) lY
lemma M3:b9 ph 6:=c7 (X (F (G (H c6))) (a5 p3))
lemma M4:b9 vv 6:=c7 (X (G (G (H c6))) (a5 p3))
lemma M5:b9 rn 8:=c7 (X (H (G (H c6))) (a5 q9))
lemma M6:b9 mq 8:=c7 (X (I (H (H c6))) (a5 z4))
lemma M7:b9 pd 8:=c7 (X (F (H (H c6))) (a5 z4))
lemma N6:O vz bh 4:=X (G (H (H c6))) l3
set_option maxHeartbeats 0 in
lemma nG:a4 dx ie ip dt gb 0x23922 9 [] Kj cg=true:=by decide +kernel
lemma vS:N dx cg 9 []:=a8 (H (H o5)) (E (c5 (H (H (H c6))) A8) (E (c5 (H (H (H c6))) N6) (E (Z 2045 z6) a3))) nG
set_option maxHeartbeats 0 in
lemma nH:a4 dx ie ip dt fd 0x8e38e1 9 [da] Kk cv=true:=by decide +kernel
lemma vT:N dx cv 9 [da]:=a8 (I (I o7)) (E (c5 (I (I (I c8))) V9) (E (Z 3581 s0) (E (Z 3581 D8) (E (Z 3581 z6) a3)))) nH
lemma vU:N dx cp 9 [db,da]:=k9 [db,da] (c5 (F (I (I c8))) W9)
lemma Y1:O dx bl 9:=X (G (I (I c8))) W8
lemma vV:N dx cj 9 [dc,db,da]:=k9 [dc,db,da] (c5 (F (G (F c6))) Y1)
set_option maxHeartbeats 0 in
lemma nI:a4 dx ie ip dt jy 0x22924921 9 [di,dc,db,da] Kl bh=true:=by decide +kernel
lemma vW:N dx bh 9 [di,dc,db,da]:=a8 (F (I o7)) (E V9 (E N6 (E V8 (E G7 (E A8 a3))))) nI
lemma vX:N dx bh 9 [dc,db,da]:=b4 di (H (I (I c8))) vV (b3 (I (F (I c8))) vW)
lemma vY:N dx bh 9 [db,da]:=b4 dc (F (F (I c8))) vU (b3 (G (H (G c4))) vX)
lemma vZ:N dx bh 9 [da]:=b4 db (G (F (I c8))) vT (b3 (I (I (H c4))) vY)
lemma wA:N dx bh 9 []:=b4 da (H (F (I c8))) vS (b3 (G (I (H c4))) vZ)
lemma H1:O dx bh 9:=i7 wA
lemma Pd:O ph bh 7:=X (I (G (I c8))) L9
lemma Zm:a4 eb fz ga dq gm yn 11 [ee,dm,dj,di,dc,db,da] Ev bh=true:=by decide +kernel
lemma iF:N eb bh 11 [ee,dm,dj,di,dc,db,da]:=a8 (G (I o7)) (E (Z 4093 p3) (E (Z 4093 r0) (E (Z 4093 q9) (E (Z 4093 E1) (E H1 (E (Z 4093 z4) (E (Z 4093 x1) (E (Z 4093 z8) (E (Z 4093 D8) (E (Z 4093 M1) (E (Z 4093 z6) (E (Z 4093 s0) (E (Z 4093 v5) (E Pd (E (Z 4093 M4) (E (Z 4093 M5) (E (Z 4093 M6) (E (Z 4093 M7) a3)))))))))))))))))) Zm
lemma aH:a4 eb fz ga dq gm ym 11 [4032,ee,dm,dj,di,dc,db,da] Fp bf=true:=by decide +kernel
lemma jH:N eb bf 11 [4032,ee,dm,dj,di,dc,db,da]:=a8 (H (I o7)) (E (Z 4094 p3) (E (Z 4094 r0) (E (Z 4094 q9) (E (Z 4094 E1) (E (Z 4094 H4) (E X2 (E (Z 4094 x1) (E (Z 4094 z8) (E (Z 4094 D8) (E (Z 4094 M1) (E (Z 4094 z6) (E (Z 4094 s0) (E (Z 4094 v5) (E (Z 4094 M3) (E (Z 4094 M4) (E (Z 4094 M5) (E (Z 4094 M6) (E (Z 4094 M7) a3)))))))))))))))))) aH
lemma Gl:O pg br 8:=X (F (G (I c8))) t7
lemma aR:a4 eb fz ga dq wz wy 11 [63,4032,ee,dm,dj,di,dc,db,da] Fy br=true:=by decide +kernel
lemma jU:N eb br 11 [63,4032,ee,dm,dj,di,dc,db,da]:=a8 (I (F o7)) (E (Z 3071 p3) (E (Z 3071 r0) (E (Z 3071 q9) (E (Z 3071 E1) (E (Z 3071 H4) (E (Z 3071 z4) (E (Z 3071 x1) (E (Z 3071 z8) (E (Z 3071 D8) (E (Z 3071 M1) (E (Z 3071 z6) (E (Z 3071 s0) (E (Z 3071 v5) (E (Z 3071 M3) (E (Z 3071 M4) (E (Z 3071 M5) (E (Z 3071 M6) (E (Z 3071 M7) (E Gl a3))))))))))))))))))) aR
set_option maxHeartbeats 0 in
lemma aS:a4 eb fz ga dq gm yl 11 [63,4032,ee,dm,dj,di,dc,db,dg,da] Fz Y=true:=by decide +kernel
lemma jV:N eb Y 11 [63,4032,ee,dm,dj,di,dc,db,dg,da]:=a8 (F (F o7)) (E (a5 p3) (E (a5 r0) (E (a5 q9) (E (a5 E1) (E (a5 H4) (E (a5 z4) (E (a5 x1) (E (a5 z8) (E (a5 D8) (E (a5 M1) (E (a5 z6) (E (a5 s0) (E (a5 v5) (E (a5 M3) (E (a5 M4) (E (a5 M5) (E (a5 M6) (E (a5 M7) a3)))))))))))))))))) aS
lemma jI:N eb Y 11 [63,4032,ee,dm,dj,di,dc,db,da]:=b4 dg (I (I (I b7))) jU (b3 (G (G (I c8))) jV)
lemma iG:N eb Y 11 [4032,ee,dm,dj,di,dc,db,da]:=b4 63 (F (H (I b7))) jH (b3 (H (G (I c8))) jI)
lemma sT:N eb Y 11 [ee,dm,dj,di,dc,db,da]:=b4 4032 (H (G (I b7))) iF (b3 (I (H (I c8))) iG)
lemma sU:N eb Y 11 [dm,dj,di,dc,db,da]:=b4 ee (F (H (I c8))) sS (b3 (G (H (I c8))) sT)
lemma sV:N eb Y 11 [dj,di,dc,db,da]:=b4 dm (I (H (H c4))) sR (b3 (H (H (I c8))) sU)
lemma sW:N eb Y 11 [di,dc,db,da]:=b4 dj (I (G (F c4))) sQ (b3 (I (I (F c8))) sV)
lemma sX:N eb Y 11 [dc,db,da]:=b4 di (G (F (F c4))) sE (b3 (I (F (I c8))) sW)
lemma sY:N eb Y 11 [db,da]:=b4 dc (G (G (F c4))) sD (b3 (G (H (G c4))) sX)
lemma sZ:N eb Y 11 [da]:=b4 db (H (H (G c4))) rR (b3 (I (I (H c4))) sY)
lemma tA:N eb Y 11 []:=b4 da (F (I (H c4))) rJ (b3 (G (I (H c4))) sZ)
lemma X4:b9 eb 11:=c7 (i7 tA)
lemma tB:b9 1056698302 11:=c7 (X (F (I (F c8))) (a5 X4))
lemma tC:O el bj 9:=X (G (I (F c8))) Mv
lemma tD:O ep bj 9:=X (H (I (F c8))) W5
lemma lZ:a4 ec gj fu dk 2080 2080 10 [] Jc bj=true:=by decide +kernel
lemma tE:N ec bj 10 []:=a8 (G (F o7)) (E tC (E tD a3)) lZ
lemma tF:O tg bo 8:=X (I (F (F c8))) v2
lemma tG:O sc bo 8:=X (F (F (F c8))) v2
lemma mA:a4 ec gj fu dk 2080 2145 10 [de] Jd bo=true:=by decide +kernel
lemma tH:N ec bo 10 [de]:=a8 (H (F o7)) (E tF (E tG a3)) mA
lemma mB:a4 ec gj fu dk 2080 2081 10 [dm,de] Je bg=true:=by decide +kernel
lemma tI:N ec bg 10 [dm,de]:=a8 (I (G o7)) (E v2 (E qX a3)) mB
lemma mC:a4 ec gj fu dk 2080 2080 10 [ee,dm,de] Jf bf=true:=by decide +kernel
lemma tJ:N ec bf 10 [ee,dm,de]:=a8 (F (G o7)) (E Mv (E W5 a3)) mC
lemma tK:O tg br 8:=X (G (F (F c8))) t7
lemma mD:a4 ec gj fu dk 32 33 10 [63,ee,dm,de] Jg br=true:=by decide +kernel
lemma tL:N ec br 10 [63,ee,dm,de]:=a8 (G (G o7)) (E tK a3) mD
lemma Nn:O sc bi 8:=X (H (F (F c8))) t7
lemma mE:a4 ec gj fu dk 32 33 10 [63,ee,dm,de,dg] Jh bi=true:=by decide +kernel
lemma tM:N ec bi 10 [63,ee,dm,de,dg]:=a8 (H (G o7)) (E Nn a3) mE
lemma mF:a4 ec gj fu dk 32 33 10 [63,ee,dm,de,db,dg] Ji bn=true:=by decide +kernel
lemma tN:N ec bn 10 [63,ee,dm,de,db,dg]:=a8 (I (H o7)) (E X5 a3) mF
lemma mG:a4 ec gj fu dk 32 33 10 [63,ee,dm,de,dl,db,dg] Jj bl=true:=by decide +kernel
lemma tO:N ec bl 10 [63,ee,dm,de,dl,db,dg]:=a8 (F (H o7)) (E W6 a3) mG
lemma M8:b9 kt 5:=c7 (X (I (G (F c8))) (a5 s0))
lemma v3:b9 fj 5:=c7 (X (F (G (F c8))) (a5 i5))
lemma No:b9 fc 5:=c7 (X (G (G (F c8))) (a5 i5))
lemma M9:b9 jn 5:=c7 (X (H (G (F c8))) (a5 i5))
lemma X6:b9 jo 7:=c7 (X (I (H (F c8))) (a5 r0))
lemma tP:b9 31146233885 8:=c7 (X (F (H (F c8))) (a5 q9))
set_option maxHeartbeats 0 in
lemma mH:a4 ec gj fu dk fk aa3 10 [63,ee,dm,de,di,dl,db,dg] Jk Y=true:=by decide +kernel
lemma tQ:N ec Y 10 [63,ee,dm,de,di,dl,db,dg]:=a8 (G (H o7)) (E (a5 Nf) (E (a5 Ag) (E (a5 D2) (E (a5 Ms) (E (a5 i5) (E (a5 L8) (E (a5 M8) (E (a5 D3) (E (a5 v3) (E (a5 No) (E (a5 M9) (E (a5 X6) (E (a5 tP) a3))))))))))))) mH
lemma tR:N ec Y 10 [63,ee,dm,de,dl,db,dg]:=b4 di (G (F (F c4))) tO (b3 (G (H (F c8))) tQ)
lemma tS:N ec Y 10 [63,ee,dm,de,db,dg]:=b4 dl (H (H (F c8))) tN (b3 (I (I (G c8))) tR)
lemma tT:N ec Y 10 [63,ee,dm,de,dg]:=b4 db (H (H (G c4))) tM (b3 (F (I (G c8))) tS)
lemma tU:N ec Y 10 [63,ee,dm,de]:=b4 dg (I (I (I b7))) tL (b3 (G (I (G c8))) tT)
lemma tV:N ec Y 10 [ee,dm,de]:=b4 63 (F (H (I b7))) tJ (b3 (H (I (G c8))) tU)
lemma tW:N ec Y 10 [dm,de]:=b4 ee (F (H (I c8))) tI (b3 (I (F (G c8))) tV)
lemma tX:N ec Y 10 [de]:=b4 dm (I (H (H c4))) tH (b3 (F (F (G c8))) tW)
lemma tY:N ec Y 10 []:=b4 de (G (F (G c8))) tE (b3 (H (F (G c8))) tX)
lemma Np:b9 ec 10:=c7 (i7 tY)
lemma tZ:O 15032386432 bh 4:=X (I (G (G c8))) l3
lemma Nq:O 910 bh 4:=X (F (G (G c8))) l3
lemma Nr:O ja bh 6:=X (G (G (G c8))) j4
lemma N0:O nz bh 6:=X (H (G (G c8))) j4
set_option maxHeartbeats 0 in
lemma mI:a4 gv 6442451660 9663676675 ed ef 0x8618e38a3 8 [] Jl bh=true:=by decide +kernel
lemma z5:O gv bh 8:=e4 (H (H o7)) (E G7 (E L4 (E tZ (E Nq (E Nr (E N0 a3)))))) mI
lemma mJ:a4 dy gk gi df 32 32 9 [] Jm bh=true:=by decide +kernel
lemma Ns:O dy bh 9:=e4 (I (I o8)) (E z5 a3) mJ
lemma uA:O ik bk 9:=X (I (H (G c8))) Ns
lemma mK:a4 ea fp fx dk 2080 2080 10 [] Jn bk=true:=by decide +kernel
lemma uB:N ea bk 10 []:=a8 (F (I o8)) (E Mz (E uA a3)) mK
lemma uC:O jo bu 8:=X (F (H (G c8))) A9
lemma mL:a4 dy gk gi df 32 32 9 [] Jo bu=true:=by decide +kernel
lemma uD:N dy bu 9 []:=a8 (G (I o8)) (E uC a3) mL
lemma O0:b9 tf 5:=c7 (X (G (H (G c8))) (a5 i5))
lemma mM:a4 iv 6448743040 25771377920 fw 2080 2211 8 [] Jp bw=true:=by decide +kernel
lemma H0:O iv bw 8:=e4 (H (I o8)) (E (c5 (H (H (G c8))) X0) (E (Z 3069 O0) a3)) mM
lemma uE:O ku cr 8:=X (I (I (H c8))) H0
lemma mN:a4 dy gk gi df 32 32 9 [dc] Jq cr=true:=by decide +kernel
lemma uF:N dy cr 9 [dc]:=a8 (I (F o8)) (E uE a3) mN
lemma uG:O jo co 8:=X (F (I (H c8))) H0
lemma mO:a4 dy gk gi df 32 32 9 [dc,db] Jr co=true:=by decide +kernel
lemma uH:N dy co 9 [dc,db]:=a8 (F (F o8)) (E uG a3) mO
lemma X7:O wf bj 4:=X (G (I (H c8))) l3
lemma N1:O gf bj 4:=X (H (I (H c8))) l3
lemma Nt:O yi bj 6:=X (I (F (H c8))) p4
lemma Xz:a4 ii uq zf yx 32 34 7 [] Di bu=true:=by decide +kernel
lemma Gp:O ii bu 7:=e4 (G (F o8)) (E (c5 (I (I (F b7))) N1) a3) Xz
lemma cW:O ii bs 7:=X (F (F (H c8))) Gp
set_option maxHeartbeats 0 in
lemma Ya:a4 fv 6444548748 8591507714 ed jy 0x218a4924 9 [] Dj bs=true:=by decide +kernel
lemma A6:O fv bs 9:=e4 (H (F o8)) (E (c5 (F (F (G b7))) w8) (E (c5 (F (F (G b7))) N3) (E (c5 (F (F (G b7))) D5) (E (c5 (G (F (G b7))) Go) (E cW a3))))) Ya
lemma Hb:O gw ch 9:=X (G (F (H c8))) A6
lemma Zy:a4 dy gk gi df em 0x1f8a49238e1 9 [di,dc,db] Fh ch=true:=by decide +kernel
lemma iX:N dy ch 9 [di,dc,db]:=a8 (I (G o8)) (E (Z 3935 X6) (E (Z 3935 E2) (E (Z 3935 D3) (E (c5 (H (F (H c8))) X7) (E (c5 (H (F (H c8))) N1) (E (c5 (H (F (H c8))) Nt) (E Hb a3))))))) Zy
lemma Zz:a4 dy gk gi df ef 0x8a49238e1 9 [di,dl,dc,db] Fi bj=true:=by decide +kernel
lemma iY:N dy bj 9 [di,dl,dc,db]:=a8 (F (G o8)) (E (Z 4063 X6) (E (Z 4063 E2) (E (Z 4063 D3) (E X7 (E N1 (E Nt a3)))))) Zz
lemma uI:N dy bj 9 [di,dc,db]:=b4 dl (I (G (H c8))) iX (b3 (F (G (H c8))) iY)
lemma uJ:N dy bj 9 [dc,db]:=b4 di (G (G (H c8))) uH (b3 (H (G (H c8))) uI)
lemma uK:N dy bj 9 [dc]:=b4 db (I (H (H c8))) uF (b3 (F (H (H c8))) uJ)
lemma uL:N dy bj 9 []:=b4 dc (G (H (H c8))) uD (b3 (H (G (F c4))) uK)
lemma Nu:O dy bj 9:=i7 uL
lemma uM:O ik bi 9:=X (H (H (H c8))) Nu
set_option maxHeartbeats 0 in
lemma mP:a4 td 4502585856 26039289088 fw 32 35 8 [] Js cq=true:=by decide +kernel
lemma X8:O td cq 8:=e4 (G (G o8)) (E (c5 (I (I (I d5))) rE) a3) mP
lemma uN:O vw bL 8:=X (F (I (I d5))) X8
lemma mQ:a4 dz gl ia df 32 32 9 [] Jt bL=true:=by decide +kernel
lemma uO:N dz bL 9 []:=a8 (H (G o8)) (E uN a3) mQ
lemma X9:O ij bg 6:=X (G (I (I d5))) j4
lemma N2:O jb bg 6:=X (H (I (I d5))) j4
lemma mR:a4 er pw rm df ef 0x9628a1862 9 [] Ju bg=true:=by decide +kernel
lemma Nv:O er bg 9:=e4 (I (H o8)) (E W4 (E Nb (E (Z 4091 Af) (E X9 (E N2 (E (Z 4091 D9) a3)))))) mR
lemma Nw:O dz bi 9:=X (I (F (I d5))) Nv
lemma uQ:N dz cd 9 [da]:=k9 [da] (c5 (F (F (I d5))) Nw)
set_option maxHeartbeats 0 in
lemma mT:a4 ya 4301259276 25770853648 fw 0 0 8 [] Jw bu=true:=by decide +kernel
lemma uR:O ya bu 8:=e4 (F (H o8)) a3 mT
lemma uS:O vw cs 8:=X (G (F (I d5))) uR
lemma mU:a4 dz gl ia df 32 32 9 [db,da] Jx cs=true:=by decide +kernel
lemma uT:N dz cs 9 [db,da]:=a8 (G (H o8)) (E uS a3) mU
lemma uU:O tj cu 8:=X (H (F (I d5))) H0
lemma mV:a4 dz gl ia df 32 32 9 [dl,db,da] Jy cu=true:=by decide +kernel
lemma uV:N dz cu 9 [dl,db,da]:=a8 (H (H o8)) (E uU a3) mV
lemma uW:O 238608384 bg 6:=X (I (G (I d5))) p4
lemma uX:O vx bg 6:=X (F (G (I d5))) j4
set_option maxHeartbeats 0 in
lemma mW:a4 dz gl ia df gb 0x228a3 9 [dl,dc,db,da] Jz bg=true:=by decide +kernel
lemma uY:N dz bg 9 [dl,dc,db,da]:=a8 (I (I o9)) (E (Z 4091 W2) (E uW (E uX a3))) mW
lemma uZ:N dz bg 9 [dl,db,da]:=b4 dc (G (G (F b7))) uV (b3 (G (G (I d5))) uY)
lemma vA:N dz bg 9 [db,da]:=b4 dl (H (G (I d5))) uT (b3 (I (H (I d5))) uZ)
lemma vB:N dz bg 9 [da]:=b4 db (G (H (F b7))) uQ (b3 (I (I (H c4))) vA)
lemma vC:N dz bg 9 []:=b4 da (F (H (I d5))) uO (b3 (G (I (H c4))) vB)
lemma Y0:O dz bg 9:=i7 vC
lemma Nx:O er bi 9:=X (G (H (I d5))) Y0
lemma mX:a4 ea fp fx dk 2080 2080 10 [da] Ka bi=true:=by decide +kernel
lemma vD:N ea bi 10 [da]:=a8 (F (I o9)) (E uM (E Nx a3)) mX
lemma mZ:a4 ea fp fx dk 2080 2144 10 [db,da] Kc bq=true:=by decide +kernel
lemma vE:N ea bq 10 [db,da]:=a8 (G (I o9)) (E W9 (E Nz a3)) mZ
lemma vF:O ku cd 8:=X (H (H (I d5))) H0
lemma nA:a4 dy gk gi df 32 32 9 [] Kd cd=true:=by decide +kernel
lemma vG:N dy cd 9 []:=a8 (H (I o9)) (E vF a3) nA
lemma Oa:O dy bn 9:=X (I (I (F d5))) Ns
lemma vH:N dy cs 9 [db]:=k9 [db] (c5 (F (I (F d5))) Oa)
lemma nB:a4 dy gk gi df 32 33 9 [dl,db] Ke cf=true:=by decide +kernel
lemma vI:N dy cf 9 [dl,db]:=a8 (I (F o9)) (E Ob a3) nB
lemma nC:a4 gw zh ze ed 0 0 7 [] Kf bg=true:=by decide +kernel
lemma vJ:O gw bg 7:=e4 (F (F o9)) a3 nC
set_option maxHeartbeats 0 in
lemma nD:a4 dy gk gi df fd 0x8628e2 9 [di,dl,db] Kg bg=true:=by decide +kernel
lemma vK:N dy bg 9 [di,dl,db]:=a8 (G (F o9)) (E W4 (E (Z 4091 s0) (E Nd (E vJ a3)))) nD
lemma vL:N dy bg 9 [dl,db]:=b4 di (I (G (F b7))) vI (b3 (G (I (F d5))) vK)
lemma vM:N dy bg 9 [db]:=b4 dl (H (G (I d5))) vH (b3 (H (I (F d5))) vL)
lemma vN:N dy bg 9 []:=b4 db (G (H (F b7))) vG (b3 (H (H (F b7))) vM)
lemma Oc:O dy bg 9:=i7 vN
lemma Od:O ik bl 9:=X (I (F (F d5))) Oc
lemma nE:a4 ea fp fx dk 2080 2080 10 [dc,db,da] Kh bl=true:=by decide +kernel
lemma vO:N ea bl 10 [dc,db,da]:=a8 (H (F o9)) (E Od (E Y1 a3)) nE
lemma vQ:O ik bj 9:=X (F (F (F d5))) Nu
lemma nF:a4 ea fp fx dk 32 32 10 [di,dc,db,da] Ki bj=true:=by decide +kernel
lemma vR:N ea bj 10 [di,dc,db,da]:=a8 (I (G o9)) (E vQ a3) nF
lemma wB:O dx bp 9:=X (G (F (F d5))) H1
lemma nJ:a4 ea fp fx dk 32 32 10 [de,di,dc,db,da] Km bp=true:=by decide +kernel
lemma wC:N ea bp 10 [de,di,dc,db,da]:=a8 (F (G o9)) (E wB a3) nJ
lemma nK:a4 ea fp fx dk 32 32 10 [dj,de,di,dc,db,da] Kn bh=true:=by decide +kernel
lemma wD:N ea bh 10 [dj,de,di,dc,db,da]:=a8 (G (G o9)) (E H1 a3) nK
lemma nL:a4 ea fp fx dk 32 32 10 [4032,dj,de,di,dc,db,da] Ko bg=true:=by decide +kernel
lemma wE:N ea bg 10 [4032,dj,de,di,dc,db,da]:=a8 (H (G o9)) (E Nv a3) nL
lemma nM:a4 ea fp fx dk 32 32 10 [4032,ee,dj,de,di,dc,db,da] Kp bf=true:=by decide +kernel
lemma wF:N ea bf 10 [4032,ee,dj,de,di,dc,db,da]:=a8 (I (H o9)) (E W8 a3) nM
lemma Oe:b9 ku 7:=c7 (X (H (F (F d5))) (a5 r0))
set_option maxHeartbeats 0 in
lemma nN:a4 ea fp fx dk gn 0x8a2924924861962 10 [63,4032,ee,dj,de,di,dc,db,da] Kq Y=true:=by decide +kernel
lemma wG:N ea Y 10 [63,4032,ee,dj,de,di,dc,db,da]:=a8 (F (H o9)) (E (a5 Qd) (E (a5 Ae) (E (a5 Qf) (E (a5 H4) (E (a5 H8) (E (a5 v4) (E (a5 w9) (E (a5 z6) (E (a5 Af) (E (a5 Oe) a3)))))))))) nN
lemma wH:N ea Y 10 [4032,ee,dj,de,di,dc,db,da]:=b4 63 (F (H (I b7))) wF (b3 (I (G (F d5))) wG)
lemma wI:N ea Y 10 [4032,dj,de,di,dc,db,da]:=b4 ee (F (H (I c8))) wE (b3 (F (G (F d5))) wH)
lemma wJ:N ea Y 10 [dj,de,di,dc,db,da]:=b4 4032 (H (G (I b7))) wD (b3 (G (G (F d5))) wI)
lemma wK:N ea Y 10 [de,di,dc,db,da]:=b4 dj (I (G (F c4))) wC (b3 (H (G (F d5))) wJ)
lemma wL:N ea Y 10 [di,dc,db,da]:=b4 de (G (F (G c8))) vR (b3 (I (H (F d5))) wK)
lemma wM:N ea Y 10 [dc,db,da]:=b4 di (G (F (F c4))) vO (b3 (I (F (I c8))) wL)
lemma wN:N ea Y 10 [db,da]:=b4 dc (G (G (F c4))) vE (b3 (G (H (G c4))) wM)
lemma wO:N ea Y 10 [da]:=b4 db (H (H (G c4))) vD (b3 (I (I (H c4))) wN)
lemma wP:N ea Y 10 []:=b4 da (F (I (H c4))) uB (b3 (G (I (H c4))) wO)
lemma Of:b9 ea 10:=c7 (i7 wP)
lemma Og:O kr br 8:=X (F (H (F d5))) v2
lemma nO:a4 dr es eo ds 32 32 9 [] Kr br=true:=by decide +kernel
lemma Oh:O dr br 9:=e4 (G (H o9)) (E Og a3) nO
lemma wQ:N dr br 9 []:=k9 [] Oh
lemma wR:O fv bi 8:=X (G (H (F d5))) z5
lemma nP:a4 dr es eo ds 32 32 9 [] Ks bi=true:=by decide +kernel
lemma Oi:O dr bi 9:=e4 (H (H o9)) (E wR a3) nP
lemma wS:N dr bi 9 [dg]:=k9 [dg] Oi
lemma wT:O px ct 7:=X (H (H (F d5))) t5
lemma nQ:a4 dr es eo ds 32 33 9 [] Kt ct=true:=by decide +kernel
lemma wU:N dr ct 9 []:=a8 (I (I p0)) (E wT a3) nQ
lemma wV:O 27924104858 ck 8:=X (I (I (G d5))) X8
lemma nR:a4 dr es eo ds 32 32 9 [dm] Ku ck=true:=by decide +kernel
lemma wW:N dr ck 9 [dm]:=a8 (F (I p0)) (E wV a3) nR
lemma Y2:O vq bn 4:=X (F (I (G d5))) l3
lemma N7:O jx bn 4:=X (G (I (G d5))) l3
lemma N8:O 1430 bn 4:=X (H (I (G d5))) z7
lemma Y3:O px bn 6:=X (I (F (G d5))) j4
lemma Y4:O jn bn 6:=X (F (F (G d5))) p4
lemma Pb:O wo bR 7:=X (G (F (G d5))) t6
lemma Zr:a4 dr es eo ds gn 0x9249218a2924923 9 [4032,dm] Fa bR=true:=by decide +kernel
lemma iP:N dr bR 9 [4032,dm]:=a8 (G (I p0)) (E (Z 3966 v3) (E (c5 (H (H (I c6))) Y2) (E (c5 (H (H (I c6))) N7) (E (c5 (H (H (I c6))) N8) (E (c5 (H (H (I c6))) Y3) (E (c5 (H (H (I c6))) Y4) (E Pb (E (c5 (G (H (I c6))) w8) (E (c5 (G (H (I c6))) D5) (E (c5 (G (H (I c6))) N3) a3)))))))))) Zr
lemma Y6:O fv bj 8:=X (H (F (G d5))) N5
lemma aK:a4 dr es eo ds ft 0x9208a2924923 9 [63,4032,dm] Fs ch=true:=by decide +kernel
lemma jN:N dr ch 9 [63,4032,dm]:=a8 (H (I p0)) (E (Z 3935 v3) (E (c5 (I (G (G d5))) Y2) (E (c5 (I (G (G d5))) N7) (E (c5 (I (G (G d5))) N8) (E (c5 (I (G (G d5))) Y3) (E (c5 (I (G (G d5))) Y4) (E (c5 (H (F (H c8))) Y6) (E (c5 (H (F (H c8))) N1) a3)))))))) aK
lemma aL:a4 dr es eo ds ef 0x8a2924923 9 [63,4032,dm,de] Ft bn=true:=by decide +kernel
lemma jO:N dr bn 9 [63,4032,dm,de]:=a8 (I (F p0)) (E (Z 3967 v3) (E Y2 (E N7 (E N8 (E Y3 (E Y4 a3)))))) aL
lemma iQ:N dr bn 9 [63,4032,dm]:=b4 de (F (G (G d5))) jN (b3 (G (G (G d5))) jO)
lemma wX:N dr bn 9 [4032,dm]:=b4 63 (H (G (G d5))) iP (b3 (I (H (G d5))) iQ)
lemma wY:N dr bn 9 [dm]:=b4 4032 (F (H (G d5))) wW (b3 (G (H (G d5))) wX)
lemma wZ:N dr bn 9 []:=b4 dm (H (H (G d5))) wU (b3 (I (I (H d5))) wY)
lemma N9:O dr bn 9:=i7 wZ
lemma Y5:O dr bq 9:=X (F (I (H d5))) N9
lemma xA:N dr bq 9 [db,dg]:=k9 [db,dg] Y5
lemma xB:N dr bn 9 [dc,db,dg]:=k9 [dc,db,dg] N9
lemma Oj:O kr bj 7:=X (G (I (H d5))) x2
lemma nS:a4 dr es eo ds gb 0x23860 9 [] Kv bj=true:=by decide +kernel
lemma Ok:O dr bj 9:=e4 (F (F p0)) (E Y6 (E Oj (E (Z 4063 M9) a3))) nS
lemma xC:N dr bj 9 [dl,dc,db,dg]:=k9 [dl,dc,db,dg] Ok
lemma Y7:O kr bo 8:=X (H (I (H d5))) t7
lemma nT:a4 dr es eo ds 2080 2084 9 [] Kw bo=true:=by decide +kernel
lemma Ol:O dr bo 9:=e4 (G (F p0)) (E V7 (E Y7 a3)) nT
lemma xD:N dr bo 9 [de,dl,dc,db,dg]:=k9 [de,dl,dc,db,dg] Ol
lemma xE:N dr cm 9 []:=k9 [] (c5 (I (F (H d5))) Oh)
lemma xF:N dr bs 9 [dg]:=k9 [dg] (c5 (G (F (G b7))) Oi)
lemma xG:N dr bv 9 [db,dg]:=k9 [db,dg] (c5 (I (G (G c6))) Y5)
lemma xH:N dr bR 9 [dc,db,dg]:=k9 [dc,db,dg] (c5 (H (H (I c6))) N9)
set_option maxHeartbeats 0 in
lemma nU:a4 dr es eo ds ef 0x863924924 9 [dl,dc,db,dg] Kx bf=true:=by decide +kernel
lemma xI:N dr bf 9 [dl,dc,db,dg]:=a8 (H (F p0)) (E w8 (E N4 (E D1 (E D5 (E (Z 4094 v3) (E (Z 4094 D2) a3)))))) nU
lemma xJ:N dr bf 9 [dc,db,dg]:=b4 dl (H (G (G b7))) xH (b3 (F (F (H d5))) xI)
lemma xK:N dr bf 9 [db,dg]:=b4 dc (F (H (G b7))) xG (b3 (H (G (F b7))) xJ)
lemma xL:N dr bf 9 [dg]:=b4 db (H (F (G b7))) xF (b3 (I (F (H c6))) xK)
lemma xM:N dr bf 9 []:=b4 dg (F (F (H c6))) xE (b3 (G (F (H c6))) xL)
lemma Y8:O dr bf 9:=i7 xM
lemma Om:O dr bh 9:=X (G (F (H d5))) Y8
lemma xN:N dr bh 9 [dm,de,dl,dc,db,dg]:=k9 [dm,de,dl,dc,db,dg] Om
lemma Y9:b9 vl 4:=c7 (X (H (F (H d5))) (a5 H9))
lemma Z0:b9 vm 4:=c7 (X (I (G (H d5))) (a5 H9))
lemma On:b9 iv 7:=c7 (X (F (G (H d5))) (a5 r0))
set_option maxHeartbeats 0 in
lemma Zi:a4 dr es eo ds fk aa1 9 [4032,dm,de,dl,dc,db,dg] Er bf=true:=by decide +kernel
lemma iB:N dr bf 9 [4032,dm,de,dl,dc,db,dg]:=a8 (I (G p0)) (E (Z 4094 v3) (E (Z 4094 D2) (E (Z 4094 Ad) (E (Z 4094 M8) (E (Z 4094 M9) (E (Z 4094 Y9) (E (Z 4094 Z0) (E (Z 4094 O0) (E (Z 4094 On) (E w8 (E D1 (E N4 (E D5 a3))))))))))))) Zi
def Cq:List J:=[⟨30,0x7fc000007f,0x31231880004200b3,0x7fc000004c,0x312318ffc04200cc,0x3123188000420080,0x1040000000000,0,0x1040000000000,0x1041041041⟩,⟨1920,0xff8000003f80,0x464c000c44041b04,0xff8000002480,0x464cff8c44042484,0x464c000c44040004,0x1040041,0,0x1040041,yp⟩,⟨0x780000,0xff0000003fc000,0x880061308898c408,0xff000000270000,0x88ff613088a70408,0x8800613088800408,0x1040001000,0,0x1040001000,0x1040001040041⟩,⟨0x780000000,0xff0000003fc00000,0x90864333212040,0xff0000000cc00000,0xff9086430ce12040,0x90864300212040,0,0,0,0x1041041041041⟩,⟨0x80080082,0xf00078003c00780,0x9021281080c84491,0xf00078003000300,0x9f212f9083084311,0x9021281080084011,0x40040000000,0,0x40040000000,0x1001001041041⟩,⟨0x100100104,0xf0000003fc00000f,0xa4441240c10890c,0xf0000003f0000003,0xfa444127f0108903,0xa44412400108900,0x1001000000,0,0x1001000000,0x1040040041041⟩,⟨0x200200208,0x1ff87c0001f870,0x80020111012040,0x1ff87c0000d830,0x9ffa7d1100d830,0x80020111000000,1,0,1,0x1041041041040⟩,⟨0x400400410,0xe00000003e0000,0x651a94ca62261222,0xe0000000180000,0x65fa94ca62181222,0x651a94ca62001222,yw,0,yw,0x1041041000041⟩]
set_option maxHeartbeats 0 in
lemma Wd:Cq=i8 dr es Es Y:=by rfl
noncomputable abbrev Xd:=r6 dr es eo ds ek
abbrev U0:=m4 ds ek 0x218e49238e3863 9 [63,4032,dm,de,dl,dc,db,dg] dr Cq
abbrev T5:=U0.flatMap (fun s=>m0 dr ds ek 8 (true,s))
noncomputable abbrev S9:=w5 dr es eo ds ek 8
set_option maxHeartbeats 0 in
lemma Vu:(T5.take 33).all (S9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vv:(T5.drop 33).all (S9)=true:=by decide +kernel
lemma Ws:T5.all (S9)=true:=x3 Vu Vv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zj:U0.all (Xd 9)=true:=x4 dr es eo ds ek 6 U0 (by decide +kernel) Ws
lemma iC:N dr Y 9 [63,4032,dm,de,dl,dc,db,dg]:=B3 Wd (F (G p0)) (E (a5 v3) (E (a5 D2) (E (a5 Ad) (E (a5 M8) (E (a5 M9) (E (a5 Y9) (E (a5 Z0) (E (a5 O0) (E (a5 On) a3))))))))) Zj
lemma xO:N dr Y 9 [4032,dm,de,dl,dc,db,dg]:=b4 63 (F (H (I b7))) iB (b3 (G (G (H d5))) iC)
lemma xP:N dr Y 9 [dm,de,dl,dc,db,dg]:=b4 4032 (H (G (I b7))) xN (b3 (H (G (H d5))) xO)
lemma xQ:N dr Y 9 [de,dl,dc,db,dg]:=b4 dm (I (H (H c4))) xD (b3 (I (H (H d5))) xP)
lemma xR:N dr Y 9 [dl,dc,db,dg]:=b4 de (G (F (G c8))) xC (b3 (F (H (H d5))) xQ)
lemma xS:N dr Y 9 [dc,db,dg]:=b4 dl (H (H (F c8))) xB (b3 (F (F (H d5))) xR)
lemma xT:N dr Y 9 [db,dg]:=b4 dc (G (G (F c4))) xA (b3 (H (G (F b7))) xS)
lemma xU:N dr Y 9 [dg]:=b4 db (H (H (G c4))) wS (b3 (I (F (H c6))) xT)
lemma xV:N dr Y 9 []:=b4 dg (I (I (I b7))) wQ (b3 (G (F (H c6))) xU)
lemma O1:b9 dr 9:=c7 (i7 xV)
lemma Z1:b9 uz 9:=c7 (X (G (H (H d5))) (a5 O1))
lemma xW:b9 32723437440 9:=c7 (X (H (H (H d5))) (a5 O1))
lemma xX:O 13962105664 bj 8:=X (I (I (I c9))) t7
lemma xY:b9 44034333248 6:=c7 (X (F (I (I c9))) (a5 O7))
lemma xZ:O 61218229824 ce 8:=X (G (I (I c9))) X1
lemma nV:a4 ew iu iw du 32 33 10 [] Ky ce=true:=by decide +kernel
lemma yA:N ew ce 10 []:=a8 (G (G p0)) (E xZ a3) nV
lemma Oo:O gh bt 8:=X (H (I (I c9))) A9
lemma nW:a4 ew iu iw du 32 33 10 [de] Kz bt=true:=by decide +kernel
lemma yB:N ew bt 10 [de]:=a8 (H (G p0)) (E Oo a3) nW
lemma yC:O pp br 6:=X (I (F (I c9))) p4
lemma nX:a4 fh ko kp df fd 0x8e28e1 9 [] La bz=true:=by decide +kernel
lemma yD:N fh bz 9 []:=a8 (I (H p0)) (E (Z 3067 r0) (E (Z 3067 s1) (E (c5 (F (F (I c9))) yC) (E (Z 3067 E3) a3)))) nX
lemma Z2:b9 pp 5:=c7 (X (G (F (I c9))) (a5 i5))
lemma nY:a4 fh ko kp df fd 0x8e38e2 9 [dg] Lb bL=true:=by decide +kernel
lemma yE:N fh bL 9 [dg]:=a8 (F (H p0)) (E (c5 (H (F (I c9))) L5) (E (Z 2043 E3) (E (Z 2043 Z2) (E (Z 2043 s1) a3)))) nY
lemma yF:O ke cd 7:=X (I (G (I c9))) t5
lemma nZ:a4 fh ko kp df 32 33 9 [dg,da] Lc cd=true:=by decide +kernel
lemma yG:N fh cd 9 [dg,da]:=a8 (G (H p0)) (E yF a3) nZ
lemma yH:O 426086400 cf 7:=X (F (G (I c9))) D4
lemma oA:a4 fh ko kp df 32 33 9 [db,dg,da] Ld cf=true:=by decide +kernel
lemma yI:N fh cf 9 [db,dg,da]:=a8 (H (H p0)) (E yH a3) oA
set_option maxHeartbeats 0 in
lemma oB:a4 fh ko kp df fd 0x8e3922 9 [di,db,dg,da] Le bg=true:=by decide +kernel
lemma yJ:N fh bg 9 [di,db,dg,da]:=a8 (I (I n2)) (E L5 (E W3 (E (Z 4091 Z2) (E (Z 4091 E3) a3)))) oB
lemma yK:N fh bg 9 [db,dg,da]:=b4 di (I (G (F b7))) yI (b3 (G (G (I c9))) yJ)
lemma yL:N fh bg 9 [dg,da]:=b4 db (G (H (F b7))) yG (b3 (H (G (I c9))) yK)
lemma yM:N fh bg 9 [dg]:=b4 da (F (H (I d5))) yE (b3 (I (H (I c9))) yL)
lemma yN:N fh bg 9 []:=b4 dg (I (H (F b7))) yD (b3 (G (F (H c6))) yM)
lemma yO:O fh bg 9:=i7 yN
lemma oC:a4 ew iu iw du 32 32 10 [dj,de] Lf bL=true:=by decide +kernel
lemma yP:N ew bL 10 [dj,de]:=a8 (F (I n2)) (E (c5 (H (F (I c9))) yO) a3) oC
lemma Op:O xn cn 7:=X (F (H (I c9))) t5
lemma oD:a4 ew iu iw du 32 34 10 [ee,dj,de] Lg cn=true:=by decide +kernel
lemma yQ:N ew cn 10 [ee,dj,de]:=a8 (G (I n2)) (E Op a3) oD
lemma Oq:O xt bk 7:=X (G (H (I c9))) G8
lemma oE:a4 oc 37178454024 9714040867 ds 2080 2146 9 [] Lh bL=true:=by decide +kernel
lemma yR:O oc bL 9:=e4 (H (I n2)) (E (c5 (H (F (I c9))) N2) (E (c5 (H (H (I c9))) Oq) a3)) oE
lemma yS:O 61218463296 cg 9:=X (I (I (F c9))) yR
lemma oF:a4 ew iu iw du 32 32 10 [ee,dm,dj,de] Li cg=true:=by decide +kernel
lemma yT:N ew cg 10 [ee,dm,dj,de]:=a8 (I (F n2)) (E yS a3) oF
lemma Os:O sd bk 6:=X (F (I (F c9))) j4
set_option maxHeartbeats 0 in
lemma oG:a4 ew iu iw du 2080 2276 10 [4032,ee,dm,dj,de] Lj bk=true:=by decide +kernel
lemma yU:N ew bk 10 [4032,ee,dm,dj,de]:=a8 (F (F n2)) (E (Z 2047 Z2) (E Os a3)) oG
lemma yV:N ew bk 10 [ee,dm,dj,de]:=b4 4032 (G (I (F c9))) yT (b3 (H (I (F c9))) yU)
lemma yW:N ew bk 10 [ee,dj,de]:=b4 dm (I (F (F c9))) yQ (b3 (F (F (F c9))) yV)
lemma yX:N ew bk 10 [dj,de]:=b4 ee (G (F (F c9))) yP (b3 (H (F (F c9))) yW)
lemma yY:N ew bk 10 [de]:=b4 dj (I (G (F c9))) yB (b3 (F (G (F c9))) yX)
lemma yZ:N ew bk 10 []:=b4 de (G (G (F c9))) yA (b3 (H (F (G c8))) yY)
lemma zA:O ew bk 10:=i7 yZ
lemma zB:O 44023582761 bf 6:=X (H (G (F c9))) p4
lemma zC:O vu bl 9:=X (I (H (F c9))) Y0
lemma O2:b9 s7 5:=c7 (X (F (H (F c9))) (a5 i5))
lemma zD:N er ci 9 []:=k9 [] (c5 (G (H (F c9))) Mz)
lemma zE:N er bs 9 [da]:=k9 [da] (c5 (G (F (G b7))) Nx)
lemma Gj:O xw bq 6:=X (H (H (F c9))) j4
lemma oH:a4 er pw rm df fd 0x8a2963 9 [db,da] Lk bv=true:=by decide +kernel
lemma zF:N er bv 9 [db,da]:=a8 (G (F n2)) (E (Z 3838 D3) (E (Z 3838 H5) (E (c5 (I (G (G c6))) Ot) (E (c5 (I (G (G c6))) Gj) a3)))) oH
set_option maxHeartbeats 0 in
lemma oI:a4 er pw rm df 2080 2275 9 [dc,db,da] Ll ca=true:=by decide +kernel
lemma zG:N er ca 9 [dc,db,da]:=a8 (H (F n2)) (E (Z 4030 w9) (E (Z 4030 D3) a3)) oI
set_option maxHeartbeats 0 in
lemma oJ:a4 er pw rm df gb 0x23922 9 [di,dc,db,da] Lm bf=true:=by decide +kernel
lemma zH:N er bf 9 [di,dc,db,da]:=a8 (I (G n2)) (E zB (E I0 (E (Z 4094 w9) a3))) oJ
lemma zI:N er bf 9 [dc,db,da]:=b4 di (F (G (G b7))) zG (b3 (I (F (I c8))) zH)
lemma zJ:N er bf 9 [db,da]:=b4 dc (F (H (G b7))) zF (b3 (G (H (G c4))) zI)
lemma zK:N er bf 9 [da]:=b4 db (H (F (G b7))) zE (b3 (I (I (H c4))) zJ)
lemma zL:N er bf 9 []:=b4 da (H (G (G c6))) zD (b3 (G (I (H c4))) zK)
lemma zM:O er bf 9:=i7 zL
lemma zN:O 63265312384 bj 9:=X (I (I (G c9))) zM
lemma Ou:b9 rz 5:=c7 (X (F (I (G c9))) (a5 i5))
lemma O3:b9 ob 5:=c7 (X (G (I (G c9))) (a5 i5))
lemma zO:O te cl 6:=X (H (I (G c9))) V6
set_option maxHeartbeats 0 in
lemma oK:a4 tc 4502589440 27130183680 dt fd 0x8a38e1 9 [] Ln cl=true:=by decide +kernel
lemma Z3:O tc cl 9:=e4 (F (G n2)) (E (c5 (I (F (G c9))) rG) (E (Z 3567 rH) (E (Z 3567 B2) (E zO a3)))) oK
lemma zP:O po ce 9:=X (F (F (G c9))) Z3
lemma oL:a4 dn dv dw dd 32 33 11 [] Lo ce=true:=by decide +kernel
lemma zQ:N dn ce 11 []:=a8 (G (G n2)) (E zP a3) oL
lemma zR:O eh bt 9:=X (G (F (G c9))) Z3
lemma oM:a4 dn dv dw dd 32 33 11 [de] Lp bt=true:=by decide +kernel
lemma zS:N dn bt 11 [de]:=a8 (H (G n2)) (E zR a3) oM
lemma oN:a4 dn dv dw dd 32 34 11 [dj,de] Lq cn=true:=by decide +kernel
lemma zT:N dn cn 11 [dj,de]:=a8 (I (H n2)) (E (c5 (H (F (G c9))) X3) a3) oN
lemma Ov:O pm bh 6:=X (I (G (G c9))) j4
lemma Ow:O pu bh 7:=X (F (G (G c9))) V9
lemma oO:a4 fg pv zi df jy 0x238628a2 9 [] Lr bh=true:=by decide +kernel
lemma H2:O fg bh 9:=e4 (F (H n2)) (E N0 (E A8 (E Ov (E Ow (E (Z 4093 H8) a3))))) oO
lemma oP:a4 vi pv 1134297379 dp 32 32 10 [] Ls bh=true:=by decide +kernel
lemma Ox:O vi bh 10:=e4 (G (H n2)) (E H2 a3) oP
lemma oQ:a4 dn dv dw dd 32 32 11 [dm,dj,de] Lt cg=true:=by decide +kernel
lemma zU:N dn cg 11 [dm,dj,de]:=a8 (H (H n2)) (E (c5 (H (H (H c6))) Ox) a3) oQ
lemma zV:O 13634868 ci 7:=X (G (G (G c9))) t6
lemma oR:a4 dn dv dw dd 32 35 11 [4032,dm,dj,de] Lu ci=true:=by decide +kernel
lemma zW:N dn ci 11 [4032,dm,dj,de]:=a8 (I (I n3)) (E zV a3) oR
lemma zX:O s4 bk 7:=X (H (G (G c9))) x2
lemma zY:O ue bk 7:=X (I (H (G c9))) x2
lemma aC:a4 kl xv zd df 2080 2147 8 [] Fl bt=true:=by decide +kernel
lemma jB:N kl bt 8 []:=a8 (F (I n3)) (E (c5 (F (I (H b7))) W0) (E Mw a3)) aC
set_option maxHeartbeats 0 in
lemma aD:a4 kl xv zd df 32 35 8 [da] Fm bp=true:=by decide +kernel
lemma jC:N kl bp 8 [da]:=a8 (G (I n3)) (E W0 a3) aD
lemma jD:N kl bp 8 []:=b4 da (G (G (H b7))) jB (b3 (G (I (H c4))) jC)
lemma Oy:O kl bp 8:=i7 jD
lemma zZ:O fg bk 8:=X (F (H (G c9))) Oy
lemma Oz:b9 pu 6:=c7 (X (G (H (G c9))) (a5 x1))
set_option maxHeartbeats 0 in
lemma oS:a4 dn dv dw dd em 0x248a38e58e5 11 [63,4032,dm,dj,de] Lv bk=true:=by decide +kernel
lemma qa:N dn bk 11 [63,4032,dm,dj,de]:=a8 (H (I n3)) (E (Z 2047 O2) (E Qg (E (Z 2047 z8) (E zX (E zY (E zZ (E (Z 2047 Oz) a3))))))) oS
lemma qb:N dn bk 11 [4032,dm,dj,de]:=b4 63 (H (H (G c9))) zW (b3 (I (I (H c9))) qa)
lemma qc:N dn bk 11 [dm,dj,de]:=b4 4032 (G (I (F c9))) zU (b3 (F (I (H c9))) qb)
lemma qd:N dn bk 11 [dj,de]:=b4 dm (I (F (F c9))) zT (b3 (G (I (H c9))) qc)
lemma qe:N dn bk 11 [de]:=b4 dj (I (G (F c9))) zS (b3 (F (G (F c9))) qd)
lemma qf:N dn bk 11 []:=b4 de (G (G (F c9))) zQ (b3 (H (F (G c8))) qe)
lemma qg:O dn bk 11:=i7 qf
lemma qh:N dn bk 11 []:=k9 [] qg
lemma Pa:O zx cb 7:=X (H (I (H c9))) t6
lemma oT:a4 dn dv dw dd 32 35 11 [da] Lw cb=true:=by decide +kernel
lemma qi:N dn cb 11 [da]:=a8 (I (F n3)) (E Pa a3) oT
lemma qj:O od ch 9:=X (I (F (H c9))) Z3
lemma oU:a4 dn dv dw dd 32 33 11 [dj,da] Lx ch=true:=by decide +kernel
lemma qk:N dn ch 11 [dj,da]:=a8 (F (F n3)) (E qj a3) oU
lemma oV:a4 dn dv dw dd 32 35 11 [dj,de,da] Ly bR=true:=by decide +kernel
lemma ql:N dn bR 11 [dj,de,da]:=a8 (G (F n3)) (E Pb a3) oV
lemma oW:a4 dn dv dw dd 32 33 11 [63,dj,de,da] Lz ck=true:=by decide +kernel
lemma qm:N dn ck 11 [63,dj,de,da]:=a8 (H (F n3)) (E (c5 (F (F (H c9))) H2) a3) oW
lemma oX:a4 dn dv dw dd 32 34 11 [63,4032,dj,de,da] Ma ct=true:=by decide +kernel
lemma qn:N dn ct 11 [63,4032,dj,de,da]:=a8 (I (G n3)) (E (c5 (G (F (H c9))) Y7) a3) oX
lemma qo:O 6543114624 bn 4:=X (H (F (H c9))) l3
lemma qp:O th bn 7:=X (I (G (H c9))) x2
lemma Z4:b9 xf 5:=c7 (X (F (G (H c9))) (a5 i5))
lemma O4:b9 iz 8:=c7 (X (G (G (H c9))) (a5 q9))
def Hd:List J:=[⟨55,wj,oq,wk,oo,os,yp,0,yp,0x1040041⟩,⟨3520,su,oh,sv,og,oi,yw,0,yw,0x1041041000041⟩,⟨0xdc0000,gz,np,sh,nn,nq,0x40000041,0,0x40000041,0x1041001041000⟩,⟨0x37000000,rh,my,ri,mx,mz,0x1000040041,0,0x1000040041,0x1040041001000⟩,⟨0xdc0000000,ms,rj,mt,mr,rk,0x40001000040,0,0x40001000040,0x1001040041001⟩,⟨0x41040041,0x3fe000000000000fc0,ux,0x3fe000000000000180,uw,uy,0x40041041041,0,0x40041041041,0x1001000000000⟩,⟨0x104100104,o0,nt,o3,nr,nv,0x40000001000,0,0x40000001000,0x1001041040041⟩,⟨0x410400410,gz,nf,si,nd,ng,0x40000001,0,0x40000001,0x1041001041040⟩,⟨0x820800820,mv,o6,mw,mu,pa,0x1001040040041,0,0x1001040040041,0x40001001000⟩]
set_option maxHeartbeats 0 in
lemma Xe:Hd=i8 dn dv Mb bn:=by rfl
noncomputable abbrev jY:=r6 dn dv dw dd ek
abbrev V1:=m4 dd ek 0x229639a29659a6 11 [63,4032,dm,dj,de,da] dn Hd
abbrev U7:=V1.flatMap (fun s=>m0 dn dd ek 10 (true,s))
noncomputable abbrev T2:=w5 dn dv dw dd ek 10
set_option maxHeartbeats 0 in
lemma Wf:(U7.take 30).all (T2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wg:(U7.drop 30).all (T2)=true:=by decide +kernel
lemma aV:U7.all (T2)=true:=x3 Wf Wg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oY:V1.all (jY 11)=true:=x4 dn dv dw dd ek 8 V1 (by decide +kernel) aV
lemma qq:N dn bn 11 [63,4032,dm,dj,de,da]:=B3 Xe (F (G n3)) (E N7 (E N8 (E (Z 3967 O3) (E (Z 3967 v3) (E (Z 3967 V5) (E qo (E qp (E (Z 3967 Z4) (E (Z 3967 O4) a3))))))))) oY
lemma qr:N dn bn 11 [63,4032,dj,de,da]:=b4 dm (H (H (G d5))) qn (b3 (H (G (H c9))) qq)
lemma qs:N dn bn 11 [63,dj,de,da]:=b4 4032 (F (H (G d5))) qm (b3 (I (H (H c9))) qr)
lemma qt:N dn bn 11 [dj,de,da]:=b4 63 (H (G (G d5))) ql (b3 (F (H (H c9))) qs)
lemma qu:N dn bn 11 [dj,da]:=b4 de (F (G (G d5))) qk (b3 (G (H (H c9))) qt)
lemma qv:N dn bn 11 [da]:=b4 dj (H (H (H c9))) qi (b3 (I (I (I e0))) qu)
lemma qw:O ti co 7:=X (F (I (I e0))) t6
lemma oZ:a4 dn dv dw dd 32 35 11 [] Mc co=true:=by decide +kernel
lemma qx:N dn co 11 []:=a8 (G (G n3)) (E qw a3) oZ
lemma qy:O wc cw 7:=X (G (I (I e0))) t6
lemma pA:a4 dn dv dw dd 32 35 11 [de] Md cw=true:=by decide +kernel
lemma qz:N dn cw 11 [de]:=a8 (H (G n3)) (E qy a3) pA
lemma pB:a4 dn dv dw dd 32 34 11 [dj,de] Me cx=true:=by decide +kernel
lemma q10:N dn cx 11 [dj,de]:=a8 (I (H n3)) (E (c5 (H (I (I e0))) X3) a3) pB
lemma pC:a4 dn dv dw dd 32 32 11 [dm,dj,de] Mf cj=true:=by decide +kernel
lemma q11:N dn cj 11 [dm,dj,de]:=a8 (F (H n3)) (E (c5 (I (F (I e0))) Ox) a3) pC
lemma Pc:O 5506389 ca 7:=X (F (F (I e0))) t6
lemma pD:a4 dn dv dw dd 32 35 11 [4032,dm,dj,de] Mg ca=true:=by decide +kernel
lemma q12:N dn ca 11 [4032,dm,dj,de]:=a8 (G (H n3)) (E Pc a3) pD
lemma Z5:b9 po 8:=c7 (X (G (F (I e0))) (a5 q9))
def He:List J:=[⟨55,wj,oq,wk,oo,os,0x40000040,0,0x40000040,0x1001041001⟩,⟨3520,su,oh,sv,og,oi,0,0,0,0x1041041041⟩,⟨0xdc0000,gz,np,sh,nn,nq,4096,0,4096,0x1041040041⟩,⟨0x37000000,rh,my,ri,mx,mz,wu,0,wu,0x41001001⟩,⟨0xdc0000000,ms,rj,mt,mr,rk,0x1001001,0,0x1001001,0x1040040040⟩,⟨0x82080082,wg,uu,wh,ut,uv,wt,0,wt,wi⟩,⟨0x104100104,o0,nt,o3,nr,nv,64,0,64,0x1041041001⟩,⟨0x410400410,gz,nf,si,nd,ng,0x1041000,0,0x1041000,0x1040000041⟩,⟨0x820800820,mv,o6,mw,mu,pa,wi,0,wi,wt⟩]
set_option maxHeartbeats 0 in
lemma Xf:He=i8 dn dv Mh bl:=by rfl
noncomputable abbrev jZ:=r6 dn dv dw dd em
abbrev V2:=m4 dd em 0x228a4925962 11 [63,4032,dm,dj,de] dn He
abbrev U8:=V2.flatMap (fun s=>m0 dn dd em 10 (true,s))
noncomputable abbrev T3:=w5 dn dv dw dd em 10
set_option maxHeartbeats 0 in
lemma Wh:(U8.take 38).all (T3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wi:(U8.drop 38).all (T3)=true:=by decide +kernel
lemma aW:U8.all (T3)=true:=x3 Wh Wi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pE:V2.all (jZ 11)=true:=x4 dn dv dw dd em 8 V2 (by decide +kernel) aW
lemma q13:N dn bl 11 [63,4032,dm,dj,de]:=B3 Xf (H (H n3)) (E (Z 4031 q9) (E (Z 4031 O2) (E (Z 4031 x0) (E (Z 4031 Ab) (E (Z 4031 H7) (E (Z 4031 O4) (E (Z 4031 Z5) a3))))))) pE
lemma q14:N dn bl 11 [4032,dm,dj,de]:=b4 63 (H (F (I e0))) q12 (b3 (I (I (H c9))) q13)
lemma q15:N dn bl 11 [dm,dj,de]:=b4 4032 (G (G (F c6))) q11 (b3 (F (I (H c9))) q14)
lemma q16:N dn bl 11 [dj,de]:=b4 dm (I (G (I e0))) q10 (b3 (G (I (H c9))) q15)
lemma q17:N dn bl 11 [de]:=b4 dj (F (G (I e0))) qz (b3 (F (G (F c9))) q16)
lemma q18:N dn bl 11 []:=b4 de (G (G (I e0))) qx (b3 (H (F (G c8))) q17)
lemma q19:O dn bl 11:=i7 q18
lemma q1a:N dn bl 11 [dl,da]:=k9 [dl,da] q19
lemma Pe:O ye bh 7:=X (H (G (I e0))) L9
lemma pF:a4 va pv 18572379443 dp gb 0x228a0 10 [] Mi bh=true:=by decide +kernel
lemma Pf:O va bh 10:=e4 (I (I n4)) (E H2 (E Pd (E Pe a3))) pF
lemma q1b:O vi bq 10:=X (I (H (I e0))) Pf
lemma pG:a4 dn dv dw dd 32 32 11 [di,dl,da] Mj bq=true:=by decide +kernel
lemma q1c:N dn bq 11 [di,dl,da]:=a8 (F (I n4)) (E q1b a3) pG
lemma Pg:O ue br 8:=X (F (H (I e0))) t7
lemma pH:a4 dn dv dw dd 2080 2210 11 [di,dl,dc,da] Mk br=true:=by decide +kernel
lemma q1d:N dn br 11 [di,dl,dc,da]:=a8 (G (I n4)) (E Og (E Pg a3)) pH
lemma q1e:O ry bj 7:=X (G (H (I e0))) x2
lemma q1f:O fg bj 8:=X (H (H (I e0))) Oy
set_option maxHeartbeats 0 in
lemma pI:a4 dn dv dw dd ef 0x8a38a59a3 11 [di,dl,dc,dg,da] Ml bj=true:=by decide +kernel
lemma q1g:N dn bj 11 [di,dl,dc,dg,da]:=a8 (H (I n4)) (E Oj (E X7 (E (Z 4063 v3) (E (Z 4063 Z5) (E q1e (E q1f a3)))))) pI
lemma pJ:a4 dn dv dw dd 32 32 11 [de,di,dl,dc,dg,da] Mm bh=true:=by decide +kernel
lemma q1h:N dn bh 11 [de,di,dl,dc,dg,da]:=a8 (I (F n4)) (E Pf a3) pJ
lemma pK:a4 dn dv dw dd 32 34 11 [4032,de,di,dl,dc,dg,da] Mn bo=true:=by decide +kernel
lemma q1i:N dn bo 11 [4032,de,di,dl,dc,dg,da]:=a8 (F (F n4)) (E Y7 a3) pK
lemma q1j:b9 23997186048 5:=c7 (X (I (I (F e0))) (a5 i5))
lemma Ph:b9 nz 5:=c7 (X (F (I (F e0))) (a5 s0))
lemma q1k:b9 55848206388 5:=c7 (X (G (I (F e0))) (a5 i5))
lemma q1l:b9 pm 5:=c7 (X (H (I (F e0))) (a5 s0))
lemma q1m:b9 24696063447 6:=c7 (X (I (F (F e0))) (a5 p3))
lemma q1n:b9 7635468736 6:=c7 (X (F (F (F e0))) (a5 p3))
lemma Pi:b9 zu 6:=c7 (X (G (F (F e0))) (a5 p3))
lemma O5:b9 od 8:=c7 (X (H (F (F e0))) (a5 q9))
def Hf:List J:=[⟨55,wj,oq,wk,oo,os,yo,0,yo,0x41001041040041000040001041000⟩,⟨3520,su,oh,sv,og,oi,zq,0,zq,0x41041040040041041041001041041⟩,⟨0xdc0000,gz,np,sh,nn,nq,yy,0,yy,0x41040001001001041001041041040⟩,⟨0x37000000,rh,my,ri,mx,mz,wx,0,wx,0x1040040001040041040040041041⟩,⟨0xdc0000000,ms,rj,mt,mr,rk,xk,0,xk,0x40041001041001000001041000041⟩,⟨0x41040041,0x3fe000000000000fc0,ux,0x3fe000000000000180,uw,uy,xj,0,xj,0x40041000040041000041001040041⟩,⟨0x82080082,wg,uu,wh,ut,uv,zr,0,zr,0x41041040041000040000040001041⟩,⟨0x104100104,o0,nt,o3,nr,nv,0x40001040000000,0,0x40001040000000,0x41041041041041001040001041041⟩,⟨0x410400410,gz,nf,si,nd,ng,xi,0,xi,0x40001001001000041041041041040⟩,⟨0x820800820,mv,o6,mw,mu,pa,ww,0,ww,0x1000041000041041041041041001⟩]
set_option maxHeartbeats 0 in
lemma Xg:Hf=i8 dn dv Mo Y:=by rfl
noncomputable abbrev kA:=r6 dn dv dw dd fy
abbrev V3:=m4 dd fy wq 11 [4032,dm,de,di,dl,dc,dg,da] dn Hf
abbrev G3:=V3.flatMap (fun s=>m0 dn dd fy 10 (true,s))
noncomputable abbrev F6:=w5 dn dv dw dd fy 10
set_option maxHeartbeats 0 in
lemma Wj:(G3.take 41).all (F6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wk:((G3.drop 41).take 25).all (F6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wl:((G3.drop 66).take 41).all (F6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wm:(G3.drop 107).all (F6)=true:=by decide +kernel
lemma aX:G3.all (F6)=true:=x3 Wj (l4 Wk (l4 Wl Wm))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL:V3.all (kA 11)=true:=x4 dn dv dw dd fy 8 V3 (by decide +kernel) aX
lemma q1o:N dn Y 11 [4032,dm,de,di,dl,dc,dg,da]:=B3 Xg (G (F n4)) (E (a5 Oz) (E (a5 O4) (E (a5 V5) (E (a5 q9) (E (a5 Z5) (E (a5 O3) (E (a5 O2) (E (a5 M3) (E (a5 V4) (E (a5 Z4) (E (a5 Ab) (E (a5 x0) (E (a5 q1j) (E (a5 Ph) (E (a5 q1k) (E (a5 q1l) (E (a5 q1m) (E (a5 q1n) (E (a5 Pi) (E (a5 O5) a3)))))))))))))))))))) pL
lemma q1p:N dn Y 11 [4032,de,di,dl,dc,dg,da]:=b4 dm (I (H (H c4))) q1i (b3 (I (G (F e0))) q1o)
lemma q1q:N dn Y 11 [de,di,dl,dc,dg,da]:=b4 4032 (H (G (I b7))) q1h (b3 (F (G (F e0))) q1p)
lemma q1r:N dn Y 11 [di,dl,dc,dg,da]:=b4 de (G (F (G c8))) q1g (b3 (G (G (F e0))) q1q)
lemma q1s:N dn Y 11 [di,dl,dc,da]:=b4 dg (I (I (I b7))) q1d (b3 (H (G (F e0))) q1r)
lemma q1t:N dn Y 11 [di,dl,da]:=b4 dc (G (G (F c4))) q1c (b3 (I (H (F e0))) q1s)
lemma q1u:N dn Y 11 [dl,da]:=b4 di (G (F (F c4))) q1a (b3 (F (H (F e0))) q1t)
lemma q1v:N dn Y 11 [da]:=b4 dl (H (H (F c8))) qv (b3 (G (H (F e0))) q1u)
lemma q1w:N dn Y 11 []:=b4 da (F (I (H c4))) qh (b3 (G (I (H c4))) q1v)
lemma Z6:b9 dn 11:=c7 (i7 q1w)
lemma K9:b9 s2 11:=c7 (X (H (H (F e0))) (a5 Z6))
lemma hZ:b9 25088061440 8:=c7 (X (I (I (G e0))) (a5 O4))
lemma iA:b9 46903590912 6:=c7 (X (F (I (G e0))) (a5 Pi))
def T0:List J:=[⟨63,wl,mi,wm,mh,mj,uk,0,uk,0x41001001041000041041001041041041040040001001⟩,⟨4032,tq,me,tr,md,mf,ub,0,ub,0x1001001041040041001041040040041001040040000⟩,⟨0x3f000,rq,lx,rr,lw,ly,uc,0,uc,0x40041000041041001040000041041000041041041001⟩,⟨0xfc0000,rc,lp,rd,ln,lq,tx,0,tx,0x40041001041041041041001041041001001001040⟩,⟨0x3f000000,ow,la,ox,kz,lc,ty,0,ty,0x41040000001041041040040040041040041040040⟩,⟨0xfc0000000,kx,oy,ky,kv,oz,uj,0,uj,0x41000041040041000041041041001001041000041041⟩,⟨0x41041041,sq,ll,sr,lk,lm,ud,0,ud,0x40041041041041041041000041001001041001040001⟩,⟨0x82082082,nl,li,nm,lh,lj,ui,0,ui,0x41000041000001000041040001041040041040001040⟩,⟨0x104104104,ml,lu,mm,lr,lv,ua,0,ua,0x1000001041001041041041041041041000040041001⟩,⟨0x208208208,pb,ma,pc,lz,mb,ul,0,ul,0x41001040041040001000041041040001041041041041⟩,⟨0x410410410,re,lf,rf,ld,lg,tw,0,tw,0x40001001001001041041001041040001001000040⟩,⟨ef,0x7ffe0000007ffe0000000000007ffe000000fffe00000000000000003e001f0000003e000f0000000,0x20820200004040820040040000084084000008201040820200080600030004042200090000408,0x7ffe0000007ffe0000000000007ffe000000fffe000000000000000038001c0000001c00060000000,0x7ffe2082027ffe4040820040047ffe084084fffe082010408202000838001c0004041c00060000408,0x20820200004040820040040000084084000008201040820200080000000004040000000000408,tz,0,tz,0x41040000040041041001040040041040041000041⟩]
set_option maxHeartbeats 0 in
lemma Vz:T0=i8 a9 fa Cr (B 4095):=by rfl
noncomputable abbrev Wv:=r6 a9 fa fq dh eg
abbrev T6:List g6:=[⟨0,Nat.sub ts (e6 T0),T0⟩]
abbrev l9:=T6.flatMap (fun s=>m0 a9 dh eg 13 (true,s))
noncomputable abbrev m6:=w5 a9 fa fq dh eg 13
noncomputable abbrev S4:=w5 a9 fa fq dh eg 12
set_option maxHeartbeats 0 in
lemma Va:(l9.take 1).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vb:((l9.drop 1).take 1).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vc:((l9.drop 2).take 5).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vd:((l9.drop 7).take 1).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ve:((l9.drop 8).take 1).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vf:((l9.drop 9).take 5).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vg:((l9.drop 14).take 1).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vh:((l9.drop 15).take 1).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vi:((l9.drop 16).take 5).all (m6)=true:=by decide +kernel
abbrev S0:=((l9.drop 21).take 1).flatMap (m0 a9 dh eg 12)
set_option maxHeartbeats 0 in
lemma Te:(S0.take 17).all (S4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tf:(S0.drop 17).all (S4)=true:=by decide +kernel
lemma To:S0.all (S4)=true:=x3 Te Tf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vj:((l9.drop 21).take 1).all (m6)=true:=Ao a9 fa fq dh eg 10 ((l9.drop 21).take 1) (by decide +kernel) To
set_option maxHeartbeats 0 in
lemma Um:((l9.drop 22).take 2).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Un:((l9.drop 24).take 2).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uo:((l9.drop 26).take 3).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Up:((l9.drop 29).take 1).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uq:((l9.drop 30).take 3).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ur:((l9.drop 33).take 11).all (m6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Us:(l9.drop 44).all (m6)=true:=by decide +kernel
lemma Wo:l9.all (m6)=true:=x3 Va (l4 Vb (l4 Vc (l4 Vd (l4 Ve (l4 Vf (l4 Vg (l4 Vh (l4 Vi (l4 Vj (l4 Um (l4 Un (l4 Uo (l4 Up (l4 Uq (l4 Ur Us)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xi:T6.all (Wv 14)=true:=x4 a9 fa fq dh eg 11 T6 (by decide +kernel) Wo
lemma bC:N a9 (B 4095) 14 (B 4095):=Al Vz (H (F n4)) (E (Z 4095 Af) (E (Z 4095 q27) (E (Z 4095 Ag) (E (Z 4095 Qd) (E (Z 4095 r0) (E (Z 4095 q1S) (E (Z 4095 Qe) (E (Z 4095 Z9) (E (Z 4095 q1Z) (E (Z 4095 V5) (E (Z 4095 Ms) (E (Z 4095 tB) (E (Z 4095 Np) (E (Z 4095 Of) (E (Z 4095 Z1) (E (Z 4095 xW) (E (Z 4095 Z6) (E (Z 4095 K9) (E (Z 4095 X4) (E (Z 4095 H7) (E (Z 4095 hZ) (E (Z 4095 xY) (E (Z 4095 z4) (E (Z 4095 Oe) (E (Z 4095 O5) (E (Z 4095 iA) (E (Z 4095 x1) (E (Z 4095 E3) (E (Z 4095 Ad) (E (Z 4095 No) a3)))))))))))))))))))))))))))))) Xi
lemma bD:O kb cc 7:=X (G (I (G e0))) t6
lemma Xj:a4 el oa kq df gb 0x228a2 10 [] Cs cc=true:=by decide +kernel
lemma U1:O el cc 10:=e4 (I (G n4)) (E t5 (E bD (E (Z 3831 Ag) a3))) Xj
lemma Gc:O yg cr 10:=X (H (I (G e0))) U1
lemma Xk:a4 ff km nx du 32 32 11 [] Ct cr=true:=by decide +kernel
lemma bE:N ff cr 11 []:=a8 (F (G n4)) (E Gc a3) Xk
lemma bF:O sp bL 7:=X (I (F (G e0))) D4
lemma bG:O 766955520 bL 8:=X (F (F (G e0))) X8
lemma Xl:a4 et jj mg ds fd 0x8628e3 10 [] Cu bL=true:=by decide +kernel
lemma Gd:O et bL 10:=e4 (G (G n4)) (E (c5 (H (F (I c9))) N2) (E (c5 (H (F (I c9))) X9) (E bF (E bG a3)))) Xl
lemma Ge:O gq cl 10:=X (G (F (G e0))) Gd
lemma Xm:a4 ff km nx du 32 32 11 [de] Cv cl=true:=by decide +kernel
lemma bH:N ff cl 11 [de]:=a8 (H (G n4)) (E Ge a3) Xm
lemma bI:O s6 bx 7:=X (H (F (G e0))) D4
lemma bJ:O 886259712 bx 7:=X (I (G (G e0))) D4
lemma bK:O te bo 6:=X (F (G (G e0))) j4
lemma Xn:a4 jl xy yd ds gb 0x238a2 10 [] Cw bx=true:=by decide +kernel
lemma U2:O jl bx 10:=e4 (I (H n4)) (E bI (E bJ (E (c5 (G (G (G e0))) bK) a3))) Xn
lemma Gf:O gq cy 10:=X (H (G (G e0))) U2
lemma Xo:a4 ff km nx du 32 32 11 [dj,de] Cx cy=true:=by decide +kernel
lemma bM:N ff cy 11 [dj,de]:=a8 (F (H n4)) (E Gf a3) Xo
lemma bN:O sj cn 7:=X (I (H (G e0))) t5
lemma bO:O s6 bo 6:=X (F (H (G e0))) p4
lemma Xp:a4 jl xy yd ds fd 0x9238a2 10 [] Cy cn=true:=by decide +kernel
lemma Gg:O jl cn 10:=e4 (G (H n4)) (E Op (E bN (E (c5 (H (F (G c9))) bO) (E (Z 2039 W2) a3)))) Xp
lemma Gh:O gq cd 10:=X (G (H (G e0))) Gg
lemma Xq:a4 ff km nx du 32 32 11 [dm,dj,de] Cz cd=true:=by decide +kernel
lemma bP:N ff cd 11 [dm,dj,de]:=a8 (H (H n4)) (E Gh a3) Xq
lemma bQ:O 704815104 bi 4:=X (H (H (G e0))) G9
lemma bS:O ru bi 6:=X (I (I (H e0))) j4
lemma bT:O se bi 6:=X (F (I (H e0))) p4
lemma bU:O vx bi 6:=X (G (I (H e0))) j4
lemma Xr:a4 et jj mg ds ef 0x8e38a28a2 9 [] Da bg=true:=by decide +kernel
lemma bV:O et bg 9:=e4 (I (I n5)) (E L5 (E N2 (E X9 (E C9 (E (Z 4091 B2) (E (Z 4091 B1) a3)))))) Xr
lemma bW:O gq bi 9:=X (H (I (H e0))) bV
set_option maxHeartbeats 0 in
lemma Xs:a4 ff km nx du ft 0x8649249a1862 11 [ee,dm,dj,de] Db bi=true:=by decide +kernel
lemma bX:N ff bi 11 [ee,dm,dj,de]:=a8 (F (I n5)) (E Nn (E Nw (E qV (E bQ (E bS (E bT (E bU (E bW a3)))))))) Xs
lemma bY:N ff bi 11 [dm,dj,de]:=b4 ee (I (F (H e0))) bP (b3 (F (F (H e0))) bX)
lemma bZ:N ff bi 11 [dj,de]:=b4 dm (G (F (H e0))) bM (b3 (G (I (H c9))) bY)
lemma cA:N ff bi 11 [de]:=b4 dj (H (F (H e0))) bH (b3 (F (G (F c9))) bZ)
lemma cB:N ff bi 11 []:=b4 de (I (G (H e0))) bE (b3 (H (F (G c8))) cA)
lemma Gi:O ff bi 11:=i7 cB
lemma U3:O vb bg 11:=X (F (G (H e0))) Gi
lemma cC:N a9 bg 14 bg:=f9 f5 g0 (G (G (H e0))) U3
lemma cD:O 7633661952 bq 6:=X (H (G (H e0))) j4
lemma cE:O ks bq 8:=X (I (H (H e0))) N5
lemma cF:O s8 bq 9:=X (F (H (H e0))) H1
lemma cG:O fg bq 9:=X (G (H (H e0))) H2
abbrev Ck:=i8 a9 fa Dc bq
noncomputable abbrev Ww:=r6 a9 fa fq dh gn
abbrev aY:List g6:=[⟨0,Nat.sub 0xa259249679e38a4 (e6 Ck),Ck⟩]
lemma Xt:aY.all (Ww 14)=true:=by decide +kernel
lemma cH:N a9 bq 14 bq:=E4 (G (I n5)) (E Y5 (E (Z 3839 X4) (E (Z 3839 Of) (E cD (E Gj (E cE (E cF (E cG (E (Z 3839 z4) (E (Z 3839 Ph) a3)))))))))) Xt
lemma cI:O 55848209664 br 6:=X (H (H (H e0))) p4
lemma Gk:O ry br 8:=X (I (I (I e5))) v2
lemma cJ:O s4 br 8:=X (F (I (I e5))) t7
lemma cK:O rz bo 6:=X (G (I (I e5))) p4
lemma cL:O ob bo 6:=X (H (I (I e5))) p4
set_option maxHeartbeats 0 in
lemma Xu:a4 rt 37048289472 18581554176 df jy 0x238e38a2 9 [] Dd bo=true:=by decide +kernel
lemma cM:O rt bo 9:=e4 (H (I n5)) (E cK (E cL (E (Z 4087 O2) (E (Z 4087 Z4) (E (Z 4087 z8) a3))))) Xu
lemma cN:O rt br 9:=X (I (F (I e5))) cM
set_option maxHeartbeats 0 in
lemma Xv:a4 s3 41410365632 18582603008 dp em 0x258628a2922 11 [] De br=true:=by decide +kernel
lemma U4:O s3 br 11:=e4 (I (F n5)) (E Pg (E cI (E Gk (E Gl (E cJ (E cN (E (Z 3071 O3) a3))))))) Xv
lemma cO:N a9 br 14 br:=f9 f5 g0 (F (F (I e5))) U4
lemma Gm:O xo bo 11:=X (G (F (I e5))) U4
lemma cP:N a9 bo 14 bo:=f9 f5 g0 (H (F (I e5))) Gm
lemma cQ:N a9 bi 14 bi:=f9 f5 g0 (I (G (I e5))) Gi
lemma cR:O wo bw 7:=X (F (G (I e5))) t6
set_option maxHeartbeats 0 in
lemma Xw:a4 rx uq 25769805074 fw 0 0 8 [] Df cz=true:=by decide +kernel
lemma cS:O rx cz 8:=e4 (F (F n5)) a3 Xw
lemma cT:O rx bw 8:=X (G (G (I e5))) cS
set_option maxHeartbeats 0 in
lemma Xx:a4 dr es eo ds ef 0x9618a4961 10 [] Dg bw=true:=by decide +kernel
lemma cU:O dr bw 10:=e4 (G (F n5)) (E H0 (E (c5 (H (H (G c8))) X0) (E (Z 3069 O0) (E cR (E cT (E (Z 3069 Z0) a3)))))) Xx
lemma Gn:O dr cm 10:=X (H (G (I e5))) cU
lemma Xy:a4 eu jd iy dp 32 32 11 [] Dh cm=true:=by decide +kernel
lemma cV:N eu cm 11 []:=a8 (H (F n5)) (E Gn a3) Xy
lemma Yb:a4 dr es eo ds 32 32 10 [] Dk bs=true:=by decide +kernel
lemma cX:O dr bs 10:=e4 (I (G n5)) (E A6 a3) Yb
lemma Yc:a4 eu jd iy dp 32 32 11 [dg] Dl bs=true:=by decide +kernel
lemma cY:N eu bs 11 [dg]:=a8 (F (G n5)) (E cX a3) Yc
lemma cZ:O 15036113792 bu 8:=X (I (H (I e5))) X1
lemma Yd:a4 oe 6444556940 8591556866 uf fd 0x861962 10 [] Dm bu=true:=by decide +kernel
lemma Gq:O oe bu 10:=e4 (G (G n5)) (E Gp (E (c5 (I (I (F b7))) Mt) (E A9 (E cZ a3)))) Yd
lemma Gr:O oe bv 10:=X (F (H (I e5))) Gq
lemma Ye:a4 eu jd iy dp 32 32 11 [db,dg] Dn bv=true:=by decide +kernel
lemma dA:N eu bv 11 [db,dg]:=a8 (H (G n5)) (E Gr a3) Ye
lemma Gs:O el bR 10:=X (G (H (I e5))) U1
lemma Yf:a4 eu jd iy dp 32 32 11 [dc,db,dg] Do bR=true:=by decide +kernel
lemma dB:N eu bR 11 [dc,db,dg]:=a8 (I (H n5)) (E Gs a3) Yf
lemma dC:O 7989150 bf 9:=X (H (H (I e5))) X2
def Cl:List J:=[⟨1920,0xfffc000000001fe00,0x818430600001821008006c04,0xfffc0000000019200,0x8184306fffc1821008019204,0x818430600001821008000004,zo,0,zo,0x1000040001001040041000⟩,⟨0x1e000,0x3f000000000003e0000,0x30e18c00183860c20105c8088,0x3f00000000000220000,0x30e18c3f183860c2010628088,0x30e18c00183860c2010408088,St,0,St,0x41001001040040041040040⟩,⟨0x780000,0x3ffc0000000000ffc00000,0x4100000860418104261a01010,0x3ffc00000000009e400000,0x4103ffc86041810429e601010,0x4100000860418104200201010,0x40001041041040000,0,0x40001041041040000,0x41041001040000000001041⟩,⟨0x780000000,0x7ffc00000000001ff00000000,0x2103081820618c82010100,0x7ffc000000000007300000000,0x7ffe103081820607382010100,0x2103081820600082010100,zn,0,zn,0x40000001041001041041⟩,⟨0x80082082,0x1fc003f01fc0000f003e1e00,0x4200204022008100320a21221,0x1fc003f01fc0000c001c0c00,0x43fc207f23fc8100c209c0c21,0x4200204022008100020800021,0x40000000000000,0,0x40000000000000,0x41041041001041041041041⟩,⟨0x100104104,0x7e000000000007ff00000001f,0x128c50a4849280704104241c,0x7e000000000007f8000000003,0x7f28c50a48492ff8041042403,0x128c50a48492800041042400,aa6,0,aa6,0x41040041041040041041041⟩,⟨0x200208208,0x1fc0fe03f800003c1e1e0,0x1043001000900248402498180,0x1fc0fe03f800001806060,0x10431fd0fe93fa48401886060,0x1043001000900248400080000,aa0,0,aa0,0x41001040000001041041041⟩,⟨0x400410410,0x3e000000000000fc000000,0x2c941aa5952654b089c104842,0x3e00000000000060000000,0x2c97faa5952654b0860104842,0x2c941aa5952654b0800104842,zp,0,zp,0x1041000040000000001040⟩]
set_option maxHeartbeats 0 in
lemma Wa:Cl=i8 eu jd Dp bf:=by rfl
noncomputable abbrev Wx:=r6 eu jd iy dp ib
abbrev T7:=m4 dp ib zm 11 [dl,dc,db,dg] eu Cl
abbrev C7:=T7.flatMap (fun s=>m0 eu dp ib 10 (true,s))
noncomputable abbrev C5:=w5 eu jd iy dp ib 10
set_option maxHeartbeats 0 in
lemma Vk:(C7.take 3).all (C5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vl:((C7.drop 3).take 1).all (C5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vm:((C7.drop 4).take 1).all (C5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vn:((C7.drop 5).take 6).all (C5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vo:(C7.drop 11).all (C5)=true:=by decide +kernel
lemma Wp:C7.all (C5)=true:=x3 Vk (l4 Vl (l4 Vm (l4 Vn Vo)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yg:T7.all (Wx 11)=true:=x4 eu jd iy dp ib 8 T7 (by decide +kernel) Wp
lemma dD:N eu bf 11 [dl,dc,db,dg]:=B3 Wa (F (H n5)) (E (Z 4094 M8) (E W5 (E Y8 (E N5 (E D0 (E Ny (E N3 (E M0 (E N4 (E L7 (E G6 (E D5 (E (Z 4094 L8) (E (Z 4094 v3) (E dC (E (Z 4094 G2) a3)))))))))))))))) Yg
lemma dE:N eu bf 11 [dc,db,dg]:=b4 dl (H (G (G b7))) dB (b3 (F (F (H d5))) dD)
lemma dF:N eu bf 11 [db,dg]:=b4 dc (F (H (G b7))) dA (b3 (H (G (F b7))) dE)
lemma dG:N eu bf 11 [dg]:=b4 db (H (F (G b7))) cY (b3 (I (F (H c6))) dF)
lemma dH:N eu bf 11 []:=b4 dg (F (F (H c6))) cV (b3 (G (F (H c6))) dG)
lemma Gt:O eu bf 11:=i7 dH
lemma dI:N a9 bf 14 bf:=f9 f5 g0 (I (I (F e5))) Gt
lemma Gu:O it cg 9:=X (F (I (F e5))) A6
lemma Yh:a4 en gr io dk 32 33 11 [] Dq cg=true:=by decide +kernel
lemma dJ:N en cg 11 []:=a8 (G (H n5)) (E Gu a3) Yh
lemma Gv:O ks cv 9:=X (G (I (F e5))) A6
lemma Yi:a4 en gr io dk 32 33 11 [da] Dr cv=true:=by decide +kernel
lemma dK:N en cv 11 [da]:=a8 (H (H n5)) (E Gv a3) Yi
lemma dL:O pm cp 7:=X (H (I (F e5))) t5
lemma dM:O 7633633728 cp 7:=X (I (F (F e5))) t5
lemma Yj:a4 fg pv zi df fd 0x8e38a2 10 [] Ds cp=true:=by decide +kernel
lemma Gw:O fg cp 10:=e4 (I (I n6)) (E dL (E dM (E (c5 (F (F (F e5))) A8) (E (c5 (F (F (F e5))) N0) a3)))) Yj
lemma Yk:a4 en gr io dk 32 32 11 [db,da] Dt cp=true:=by decide +kernel
lemma dN:N en cp 11 [db,da]:=a8 (F (I n6)) (E Gw a3) Yk
lemma Gx:O gv ck 9:=X (G (F (F e5))) A6
lemma Yl:a4 en gr io dk 32 33 11 [dc,db,da] Du ck=true:=by decide +kernel
lemma dO:N en ck 11 [dc,db,da]:=a8 (G (I n6)) (E Gx a3) Yl
lemma dP:O 14176748352 bh 6:=X (H (F (F e5))) j4
lemma Gy:O it bh 8:=X (I (G (F e5))) z5
set_option maxHeartbeats 0 in
lemma Ym:a4 fb kn ny dt ft 0x9218e59628e3 10 [] Dv cj=true:=by decide +kernel
lemma Gz:O fb cj 10:=e4 (H (I n6)) (E (c5 (I (F (I e0))) Nr) (E (c5 (I (F (I e0))) A8) (E (c5 (I (F (I e0))) W7) (E (c5 (I (F (I e0))) N6) (E (c5 (I (F (I e0))) G7) (E (c5 (I (F (I e0))) dP) (E (c5 (I (F (I e0))) Gy) (E (Z 4029 H8) a3)))))))) Ym
lemma Yn:a4 en gr io dk 32 32 11 [dl,dc,db,da] Dw cj=true:=by decide +kernel
lemma dQ:N en cj 11 [dl,dc,db,da]:=a8 (I (F n6)) (E Gz a3) Yn
lemma dR:O ks bh 8:=X (F (G (F e5))) z5
def Cm:List J:=[⟨47,0x3fc0000000ff,0x19cc6738638cc00812021177,0x3fc000000088,0x19cc6738638cffc812021188,0x19cc6738638cc00812021100,aa5,0,aa5,0x41040041041041040⟩,⟨0x2f000000,0x3fff8000000000ff80000,0xc62000018c1118c02cf04400,0x3fff80000000003080000,0xc623fff98c1118c023084400,0xc62000018c1118c020004400,0x41040000001040040,0,0x41040000001040040,0x1000001041040001001⟩,⟨0xbc0000000,0xfffc00000000003ff0000000,0x310c610622336c1010880,0xfffc00000000000930000000,0xffff10c61062230931010880,0x310c61062230001010880,0x1040001040000001,0,0x1040001040000001,0x1040001040001041040⟩,⟨0x41000041,0x3c00000000f00,0x4a65314ab4b4295244500d11,0x3c00000000200,0x4a65314ab4b7e95244500211,0x4a65314ab4b4295244500011,0x1040000040000000,0,0x1040000040000000,0x1040001041001041041⟩,⟨0x82000082,0x3c0000007c0000f0007000,0x948042114901508038a05022,0x3c0000007c0000c0002000,0x94bc4211497d5080c8a02022,0x948042114901508008a00022,0x41000041000000001,0,0x41000041000000001,0x1000041000041041040⟩,⟨0x104000104,0x7c000f8000003c70038000f,0x2010880000000401000ca208,0x7c000f8000003c600300007,0x27d088f8000007c60034a207,0x20108800000004000004a200,0x40000040000,0,0x40000040000,0x1041041001041001041⟩,⟨0x208000208,0x1f001f803c0001c180f0,0x200840042022481010080,0x1f001f803c0000c08070,0x21f841fc23e2480c08070,0x200840042022480000000,0x1001041001001,0,0x1001041001001,0x1041040040000040040⟩,⟨0x820000820,0xf803e007e00000380e060000,0x10804200208800802020044,0xf803e007e00000300c040000,0xf90be427e20880300c040044,0x10804200208800000000044,aa4,0,aa4,0x41001041040001001⟩]
set_option maxHeartbeats 0 in
lemma Wb:Cm=i8 en gr Dx bh:=by rfl
noncomputable abbrev Wy:=r6 en gr io dk fk
abbrev T8:=m4 dk fk aa2 11 [di,dl,dc,db,da] en Cm
abbrev T4:=T8.flatMap (fun s=>m0 en dk fk 10 (true,s))
noncomputable abbrev S8:=w5 en gr io dk fk 10
set_option maxHeartbeats 0 in
lemma Vp:(T4.take 18).all (S8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vq:(T4.drop 18).all (S8)=true:=by decide +kernel
lemma Wq:T4.all (S8)=true:=x3 Vp Vq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yo:T8.all (Wy 11)=true:=x4 en gr io dk fk 8 T8 (by decide +kernel) Wq
lemma dS:N en bh 11 [di,dl,dc,db,da]:=B3 Wb (F (F n6)) (E N6 (E z5 (E H2 (E L4 (E N0 (E Ov (E A8 (E W7 (E Ow (E Nq (E V8 (E Gy (E dR a3))))))))))))) Yo
lemma dT:N en bh 11 [dl,dc,db,da]:=b4 di (H (I (I c8))) dQ (b3 (G (G (F e5))) dS)
lemma dU:N en bh 11 [dc,db,da]:=b4 dl (H (G (F e5))) dO (b3 (I (H (F e5))) dT)
lemma dV:N en bh 11 [db,da]:=b4 dc (F (F (I c8))) dN (b3 (G (H (G c4))) dU)
lemma dW:N en bh 11 [da]:=b4 db (G (F (I c8))) dK (b3 (I (I (H c4))) dV)
lemma dX:N en bh 11 []:=b4 da (H (F (I c8))) dJ (b3 (G (I (H c4))) dW)
lemma dY:O en bh 11:=i7 dX
lemma Yp:a4 xp 41542486732 9724231971 dq 32 32 12 [] Dy bh=true:=by decide +kernel
lemma dZ:O xp bh 12:=e4 (G (F n6)) (E dY a3) Yp
lemma eA:N a9 bh 14 bh:=f9 f5 g0 (F (H (F e5))) dZ
lemma U5:O vk bp 11:=X (G (H (F e5))) Gt
lemma eB:N a9 bp 14 bp:=f9 f5 g0 (H (H (F e5))) U5
lemma eC:O s8 bj 9:=X (I (I (G e5))) H1
abbrev Cn:=i8 a9 fa Dz bj
noncomputable abbrev Wz:=r6 a9 fa fq dh ft
abbrev aZ:List g6:=[⟨0,Nat.sub 0x9649248e2965 (e6 Cn),Cn⟩]
set_option maxHeartbeats 0 in
lemma Yq:aZ.all (Wz 14)=true:=by decide +kernel
lemma eD:N a9 bj 14 bj:=E4 (H (F n6)) (E Y6 (E xX (E (Z 4063 Z6) (E (Z 4063 Np) (E (Z 4063 Z1) (E zN (E eC (E (Z 4063 Qe) a3)))))))) Yq
lemma eE:O 16357848000 bl 9:=X (F (I (G e5))) Oc
lemma eF:O 31146116928 bj 8:=X (G (I (G e5))) v2
lemma Yr:a4 ex jv ix dp 2080 2144 10 [] Ea bj=true:=by decide +kernel
lemma eG:N ex bj 10 []:=a8 (I (G n6)) (E Ok (E eF a3)) Yr
lemma eH:O th bo 8:=X (H (I (G e5))) v2
lemma Ys:a4 ex jv ix dp 2080 2144 10 [de] Eb bo=true:=by decide +kernel
lemma eI:N ex bo 10 [de]:=a8 (F (G n6)) (E Ol (E eH a3)) Ys
lemma Yt:a4 ex jv ix dp 2080 2144 10 [dm,de] Ec bh=true:=by decide +kernel
lemma eJ:N ex bh 10 [dm,de]:=a8 (G (G n6)) (E Om (E z5 a3)) Yt
lemma Yu:a4 ey ro py df 32 33 9 [] Ed cm=true:=by decide +kernel
lemma eK:N ey cm 9 []:=a8 (H (G n6)) (E Nl a3) Yu
lemma eL:O ey bq 9:=X (I (F (G e5))) M2
lemma eM:N ey bv 9 [dg]:=k9 [dg] (c5 (I (G (G c6))) eL)
lemma Yv:a4 ey ro py df 32 32 9 [dc,dg] Ee bs=true:=by decide +kernel
lemma eN:N ey bs 9 [dc,dg]:=a8 (I (H n6)) (E Nm a3) Yv
lemma Yw:a4 ey ro py df 32 33 9 [dc,db,dg] Ef ca=true:=by decide +kernel
lemma eO:N ey ca 9 [dc,db,dg]:=a8 (F (H n6)) (E Pc a3) Yw
set_option maxHeartbeats 0 in
lemma Yx:a4 ey ro py df fd 0x924924 9 [di,dc,db,dg] Eg bf=true:=by decide +kernel
lemma eP:N ey bf 9 [di,dc,db,dg]:=a8 (G (H n6)) (E D1 (E z7 (E l3 (E (Z 4094 Y9) a3)))) Yx
lemma eQ:N ey bf 9 [dc,db,dg]:=b4 di (F (G (G b7))) eO (b3 (F (G (F b7))) eP)
lemma eR:N ey bf 9 [dc,dg]:=b4 db (H (F (G b7))) eN (b3 (F (F (G e5))) eQ)
lemma eS:N ey bf 9 [dg]:=b4 dc (F (H (G b7))) eM (b3 (G (F (G e5))) eR)
lemma eT:N ey bf 9 []:=b4 dg (F (F (H c6))) eK (b3 (G (F (H c6))) eS)
lemma eU:O ey bf 9:=i7 eT
lemma Yy:a4 ex jv ix dp 2080 2080 10 [4032,dm,de] Eh bf=true:=by decide +kernel
lemma eV:N ex bf 10 [4032,dm,de]:=a8 (H (H n6)) (E Y8 (E eU a3)) Yy
lemma Ha:b9 ey 8:=c7 (X (H (F (G e5))) (a5 z4))
set_option maxHeartbeats 0 in
lemma Zk:a4 ex jv ix dp em 0x25861824924 10 [63,4032,dm,de] Et bl=true:=by decide +kernel
lemma iD:N ex bl 10 [63,4032,dm,de]:=a8 (i4 (I u7)) (E (Z 4031 Ou) (E (Z 4031 Aa) (E (Z 4031 E2) (E (Z 4031 O1) (E (Z 4031 O5) (E (Z 4031 Ha) (E O8 a3))))))) Zk
lemma Zl:a4 ex jv ix dp ef 0x861824924 10 [63,4032,dm,de,di] Eu Y=true:=by decide +kernel
lemma iE:N ex Y 10 [63,4032,dm,de,di]:=a8 (f4 (I u7)) (E (a5 Ou) (E (a5 Aa) (E (a5 E2) (E (a5 O1) (E (a5 O5) (E (a5 Ha) a3)))))) Zl
lemma eW:N ex Y 10 [63,4032,dm,de]:=b4 di (G (F (F c4))) iD (b3 (I (G (G e5))) iE)
lemma eX:N ex Y 10 [4032,dm,de]:=b4 63 (F (H (I b7))) eV (b3 (F (G (G e5))) eW)
lemma eY:N ex Y 10 [dm,de]:=b4 4032 (H (G (I b7))) eJ (b3 (G (G (G e5))) eX)
lemma eZ:N ex Y 10 [de]:=b4 dm (I (H (H c4))) eI (b3 (F (F (G c8))) eY)
lemma fA:N ex Y 10 []:=b4 de (G (F (G c8))) eG (b3 (H (F (G c8))) eZ)
lemma fB:b9 ex 10:=c7 (i7 fA)
lemma fC:b9 33814218688 10:=c7 (X (H (G (G e5))) (a5 fB))
abbrev Co:=i8 a9 fa Ei bl
noncomputable abbrev Xa:=r6 a9 fa fq dh ek
abbrev bA:List g6:=[⟨0,Nat.sub 0x23922965924925 (e6 Co),Co⟩]
set_option maxHeartbeats 0 in
lemma Yz:bA.all (Xa 14)=true:=by decide +kernel
lemma fD:N a9 bl 14 bl:=E4 (i4 (F u7)) (E Nk (E Od (E zC (E Y1 (E (Z 4031 q9) (E (Z 4031 Z9) (E (Z 4031 K9) (E eE (E (Z 4031 fC) a3))))))))) Yz
lemma fE:O 15267324800 bn 8:=X (I (H (G e5))) z5
lemma fF:O 988524160 bn 9:=X (F (H (G e5))) Y0
abbrev Cp:=i8 a9 fa Ej bn
noncomputable abbrev Xb:=r6 a9 fa fq dh em
abbrev bB:List g6:=[⟨0,Nat.sub 0x24964925962 (e6 Cp),Cp⟩]
set_option maxHeartbeats 0 in
lemma Za:bB.all (Xb 14)=true:=by decide +kernel
lemma fG:N a9 bn 14 bn:=E4 (i4 (f4 (F u7))) (E (Z 3967 K9) (E (Z 3967 Z9) (E X5 (E N9 (E Oa (E fE (E fF a3))))))) Za
lemma fH:O s9 bk 8:=X (G (H (G e5))) z5
def T1:List J:=[⟨63,wl,mi,wm,mh,mj,zz,0,zz,0x1040001040⟩,⟨4032,tq,me,tr,md,mf,0x40001001,0,0x40001001,0x1001040040⟩,⟨0x3f000,rq,lx,rr,lw,ly,64,0,64,0x1041041001⟩,⟨0xfc0000,rc,lp,rd,ln,lq,wv,0,wv,0x41041040⟩,⟨0x3f000000,ow,la,ox,kz,lc,wu,0,wu,0x41001001⟩,⟨0xfc0000000,kx,oy,ky,kv,oz,yw,0,yw,0x1041000041⟩,⟨0x41041041,sq,ll,sr,lk,lm,0x1000041040,0,0x1000041040,0x41000001⟩,⟨0x82082082,nl,li,nm,lh,lj,0x1001041040,0,0x1001041040,0x40000001⟩,⟨0x104104104,ml,lu,mm,lr,lv,zz,0,zz,0x1040001040⟩,⟨0x208208208,pb,ma,pc,lz,mb,wi,0,wi,wt⟩,⟨0x410410410,re,lf,rf,ld,lg,wv,0,wv,0x41041040⟩]
set_option maxHeartbeats 0 in
lemma Wc:T1=i8 a9 fa Ek bk:=by rfl
noncomputable abbrev Xc:=r6 a9 fa fq dh em
abbrev T9:List g6:=[⟨0,Nat.sub 0x258a39e4926 (e6 T1),T1⟩]
abbrev K8:=T9.flatMap (fun s=>m0 a9 dh em 13 (true,s))
noncomputable abbrev K5:=w5 a9 fa fq dh em 13
set_option maxHeartbeats 0 in
lemma Vr:(K8.take 6).all (K5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vs:((K8.drop 6).take 6).all (K5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vt:(K8.drop 12).all (K5)=true:=by decide +kernel
lemma Wr:K8.all (K5)=true:=x3 Vr (l4 Vs Vt)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zb:T9.all (Xc 14)=true:=x4 a9 fa fq dh em 11 T9 (by decide +kernel) Wr
lemma fJ:N a9 bk 14 bk:=Al Wc (f4 (f4 (F u7))) (E Oq (E (Z 2047 Z1) (E Ng (E Os (E zA (E (Z 2047 K9) (E fH a3))))))) Zb
lemma fK:O 374956032 cb 7:=X (H (H (G e5))) t6
lemma fL:O 234939264 cb 7:=X (I (I (H e5))) t5
lemma Zc:a4 sl 207626880 303678720 df gb 0x228a2 10 [] El cb=true:=by decide +kernel
lemma G1:O sl cb 10:=e4 (i4 (G u7)) (E Pa (E fK (E fL a3))) Zc
lemma fM:O ej ca 10:=X (F (I (H e5))) G1
lemma fN:N a9 ca 14 ca:=f9 f5 g0 (G (I (H e5))) fM
lemma fO:N a9 cj 14 cj:=f9 f5 g0 (H (I (H e5))) Gz
lemma fP:N a9 cf 14 cf:=f9 f5 g0 (I (F (H e5))) (c5 (H (F (F b7))) U3)
lemma fQ:O ej cx 10:=X (F (F (H e5))) G1
lemma fR:N a9 cx 14 cx:=f9 f5 g0 (G (F (H e5))) fQ
lemma fS:O mq cw 10:=X (H (F (H e5))) G1
lemma fT:N a9 cw 14 cw:=f9 f5 g0 (I (G (H e5))) fS
lemma fU:O ti bw 7:=X (F (G (H e5))) t6
lemma fV:O wc bw 7:=X (G (G (H e5))) t6
lemma Zd:a4 iz 6513754304 18574214400 dt fd 0x8a28a1 10 [] Em bw=true:=by decide +kernel
lemma U6:O iz bw 10:=e4 (i4 (f4 (G u7))) (E (c5 (H (H (G c8))) Gk) (E (c5 (H (G (H e5))) Pe) (E fU (E fV a3)))) Zd
lemma fW:O 31146235712 co 10:=X (I (H (H e5))) U6
lemma fX:N a9 co 14 co:=f9 f5 g0 (F (H (H e5))) fW
lemma fY:N a9 bR 14 bR:=f9 f5 g0 (G (H (H e5))) Gs
lemma fZ:N a9 ck 14 ck:=f9 f5 g0 (H (H (H e5))) Gx
lemma gA:O 783999022 cs 10:=X (i4 (I (I h8))) U2
lemma gB:N a9 cs 14 cs:=f9 f5 g0 (f4 (I (I h8))) gA
lemma gC:N a9 ct 14 ct:=f9 f5 g0 (i4 (F (I h8))) (c5 (G (F (H c9))) Gm)
lemma gD:N a9 cb 14 cb:=f9 f5 g0 (i4 (f4 (F (I h8)))) G1
lemma gE:N a9 ch 14 ch:=f9 f5 g0 (f4 (f4 (F (I h8)))) Hb
lemma gF:N a9 bv 14 bv:=f9 f5 g0 (i4 (G (I h8))) Gr
lemma gG:N a9 cp 14 cp:=f9 f5 g0 (f4 (G (I h8))) Gw
lemma gH:N a9 cu 14 cu:=f9 f5 g0 (i4 (H (I h8))) (c5 (i4 (f4 (H (I h8)))) U3)
lemma gI:N a9 cc 14 cc:=f9 f5 g0 (f4 (f4 (H (I h8)))) U1
lemma gJ:N a9 cq 14 cq:=f9 f5 g0 (i4 (I (F h8))) (c5 (f4 (I (F h8))) U5)
lemma gK:N a9 bu 14 bu:=f9 f5 g0 (i4 (F (F h8))) Gq
lemma gL:N a9 bs 14 bs:=f9 f5 g0 (i4 (f4 (F (F h8)))) A6
lemma gM:N a9 cv 14 cv:=f9 f5 g0 (f4 (f4 (F (F h8)))) Gv
lemma gN:N a9 cd 14 cd:=f9 f5 g0 (i4 (G (F h8))) Gh
lemma gO:N a9 cy 14 cy:=f9 f5 g0 (f4 (G (F h8))) Gf
lemma gP:N a9 cl 14 cl:=f9 f5 g0 (i4 (H (F h8))) Ge
lemma gQ:N a9 cr 14 cr:=f9 f5 g0 (i4 (f4 (H (F h8)))) Gc
lemma gR:N a9 cm 14 cm:=f9 f5 g0 (f4 (f4 (H (F h8)))) Gn
lemma gS:N a9 bw 14 bw:=f9 f5 g0 (i4 (I (G h8))) U6
lemma gT:O rn bz 10:=X (f4 (I (G h8))) U6
lemma gU:N a9 bz 14 bz:=f9 f5 g0 (i4 (F (G h8))) gT
lemma gV:N a9 bx 14 bx:=f9 f5 g0 (i4 (f4 (F (G h8)))) U2
lemma gW:N a9 (B 3055) 14 (B 3055):=f9 f5 g0 (f4 (f4 (F (G h8)))) (c5 (i4 (G (G h8))) U5)
lemma gX:N a9 cz 14 cz:=f9 f5 g0 (f4 (G (G h8))) (c5 (i4 (H (G h8))) U4)
lemma gY:O pd ci 10:=X (i4 (f4 (H (G h8)))) G1
lemma gZ:N a9 ci 14 ci:=f9 f5 g0 (f4 (f4 (H (G h8)))) gY
lemma hB:N a9 cg 14 cg:=f9 f5 g0 (i4 (I (H h8))) Gu
lemma hC:N a9 bL 14 bL:=f9 f5 g0 (f4 (I (H h8))) Gd
lemma hE:N a9 cn 14 cn:=f9 f5 g0 (i4 (F (H h8))) Gg
lemma hG:O sx bt 8:=X (i4 (f4 (F (H h8)))) A9
set_option maxHeartbeats 0 in
lemma Ze:a4 ve xz 9663725824 ed 0 0 8 [] En ce=true:=by decide +kernel
lemma Hc:O ve ce 8:=e4 (f4 (f4 (G u7))) a3 Ze
lemma Zf:a4 xl xz 26843661568 uf 32 32 9 [] Eo ce=true:=by decide +kernel
lemma hH:O xl ce 9:=e4 (i4 (H u7)) (E Hc a3) Zf
lemma hJ:O 64340865024 bt 9:=X (f4 (f4 (F (H h8)))) hH
lemma hO:O pl bt 8:=X (i4 (G (H h8))) Hc
lemma Zg:a4 et jj mg ds 32 32 9 [] Ep bt=true:=by decide +kernel
lemma hQ:O et bt 9:=e4 (i4 (f4 (H u7))) (E hO a3) Zg
lemma hU:O gq bt 9:=X (f4 (G (H h8))) hQ
set_option maxHeartbeats 0 in
lemma Zh:a4 xm 37184745472 27171586048 dp ef 0x8618a58a5 11 [] Eq bt=true:=by decide +kernel
lemma hV:O xm bt 11:=e4 (f4 (f4 (H u7))) (E (Z 2031 E3) (E Oo (E (Z 2031 O3) (E hG (E hJ (E hU a3)))))) Zh
lemma hW:N a9 bt 14 bt:=f9 f5 g0 (i4 (H (H h8))) hV
lemma hX:O s9 ce 9:=X (i4 (f4 (H (H h8)))) A6
lemma hY:N a9 ce 14 ce:=f9 f5 g0 (f4 (f4 (H (H h8)))) hX
abbrev Ue:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ui:a1 a9 h9 fq dh 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tb:(m4 dh 0 0 14 [] a9 (i8 a9 h9 [] Y)).all (fun s=>Ue.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Th:b9 a9 14:=Td Ui f5 Tb (E hY (E hW (E hE (E hC (E hB (E gZ (E fJ (E gX (E gW (E gV (E gU (E gS (E gR (E cO (E gQ (E gP (E gO (E gN (E gM (E gL (E cQ (E gK (E gJ (E gI (E gH (E gG (E gF (E cH (E gE (E gD (E gC (E gB (E fZ (E fY (E fG (E fX (E fT (E fR (E fP (E fO (E fN (E fD (E eD (E eB (E cP (E cC (E eA (E dI (E bC a3)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev K3:List (Nat×Nat):=[(10,4),(22,34),(10,16),(28,18),(6,0),(18,30),(0,12),(16,8),(22,20),(10,2),(20,32),(4,14),(18,26),(16,23),(14,35),(11,17),(12,29),(11,9),(10,21),(9,3),(8,33),(5,15),(6,27),(5,7),(4,19),(3,1),(2,31),(1,13),(0,25)]
abbrev x8:Nat:=17753865830
lemma Bl:x8≠0/\x8≠a9:=by decide +kernel
lemma Sk:u8 (Cf.map (fun p=>(x8:ℕ).testBit (6*p.1.val+p.2.val)))=x8:=by decide +kernel
lemma Tq:k5 K3 a9=a9:=by decide +kernel
lemma Ta:k5 K3 x8=h9&&&a9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sz:(D6 a9).image (k5 K3)=D6 a9:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,S6 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(17753865830:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j0 a9 (D6 a9) (f2 w7 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Uj i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f2 w7 i=0
      . exact Or.inl hx0
      . by_cases hx1:f2 w7 i=a9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Tl Ch (Nat.le_of_not_lt h))
 have hfin:f2 (F5 C.gates w7) C.output=x8:=by
  rw [← Sk,f2,Ts,List.map_map]
  congr 1;unfold w7;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=J3 (nu2:=1) (Tt x8 C.gates hF Bl.1 Bl.2 12 w7 (D6 a9) Ch We hinv C.output hfin) hs (by rw [Qp];exact hN)
 have moved:=Ap K3 a9 x8 14 1 (D6 a9) hb
 rw [Tq,Ta,Sz] at moved
 exact Th moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Xh (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (17753865830:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125022__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def S7:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,10]⟩,⟨.or,[5,6]⟩,⟨.or,[1,8]⟩,⟨.or,[11,12]⟩,⟨.and,[2,6]⟩,⟨.or,[4,15]⟩,⟨.or,[1,12]⟩,⟨.and,[14,17]⟩,⟨.or,[16,18]⟩,⟨.or,[9,13]⟩,⟨.or,[19,21]⟩,⟨.and,[20,22]⟩,⟨.or,[20,22]⟩,⟨.not,[24]⟩,⟨.or,[23,25]⟩],26⟩
theorem Wu:PEqualNP.MetaComplexity.FanInTwo S7:=by
 intro g hg
 simp only [S7,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125022__k15_aux
open PEqualNP.Outside.V_meta_125022__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125022__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17753865830 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17753865830 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨S7, Wu, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Xh C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
