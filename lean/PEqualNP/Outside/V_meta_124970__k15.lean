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
namespace PEqualNP.Outside.V_meta_124970__k15_aux
open Nat (land lor xor beq ble shiftRight beq_eq ble_eq testBit_xor mul_comm)
open Finset (mem_insert card_insert_of_notMem mem_filter mem_singleton mem_union_right mem_union_left mem_union)
open List (mem_toFinset toFinset_card_of_nodup mem_map mem_cons reverse_cons append_assoc length_cons any_eq_true mem_append all_eq_true)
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
def j1:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j1 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j1 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j1 k (nu - 1) (insert z av))
def l4:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>l4 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,l4 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,l4 u (un - 1) (insert z av0) av)
def Cx (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def p9 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A e:Finset α,Cx bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def i1:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (p9 bop uop false s z s'/\i1 nu zs s') \/
   (0 < nu/\p9 bop uop true s z s'/\i1 (nu - 1) zs s')
variable {bop uop goal}
theorem A8 {k nu1 nu2:ℕ} {av:Finset α} (h:j1 bop uop goal k nu1 av) (e:nu1 <= nu2) :
  j1 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem F7 {k n nu1 nu2:ℕ} {av:Finset α} (h:j1 bop uop goal k nu1 av)
  (f:k <= n) (e:nu1 <= nu2):j1 bop uop goal n nu2 av:=by
 have h1:j1 bop uop goal k nu2 av:=A8 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem C6 {k nu:ℕ} {av1 av2:Finset α} (h:j1 bop uop goal k nu av1) (e:av1 ⊆ av2) :
  j1 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,i,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨f,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem P6 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:l4 bop uop u un av0 av1) (e:av2 ⊆ av1):l4 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,a,ha,z,hz,ih tail⟩)
theorem Bv {u un m mn:ℕ} {av0 av:Finset α}
  (hr:l4 bop uop u un av0 av) (hb:j1 bop uop goal m mn av) :
  j1 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using A8 (C6 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem Bg {u un:ℕ} {av0 av:Finset α} (h:l4 bop uop u un av0 av) :
 l4 bop uop (u+1) un av0 av:=Or.inl h
theorem Bi {u un:ℕ} {av0 av:Finset α} (h:l4 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  l4 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,i,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨e,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨e,x,hx,w,hw,ih tail⟩)
theorem Bj {u un:ℕ} {av0 av:Finset α} (h:l4 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  l4 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,e,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,e,w,hw,ih tail⟩)
  . have f:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [f] using ih tail⟩)
theorem Be {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:l4 bop uop u un av0 s) (hs:p9 bop uop isU s z s') :
  l4 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ mem_union_left _ (by simp);have hb:b ∈ s:=e ▸ mem_union_left _ (by simp);simpa using P6 (Bi hr ha hb j hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ mem_union_left _ (by simp);simpa using P6 (Bj hr ha hz) (Finset.insert_subset_insert z f)
theorem Bf {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i1 bop uop goal nu1 zs s) (i:nu1 <= nu2) :
  i1 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',Or.inl ⟨f,ih e i⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,f,ih e (by omega)⟩⟩
theorem Bs {k nu:ℕ} {av:Finset α} (h:j1 bop uop goal k nu av) :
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
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,Bf l (by omega)⟩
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
theorem Az {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  j1 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,b,m,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ mem_union_left _ (by simp),
     b,e ▸ mem_union_left _ (by simp),m,z,hz,C6 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,rfl,hz⟩;exact Or.inr (Or.inr ⟨l,a,e ▸ mem_union_left _ (by simp),z,hz,C6 hb i⟩)
theorem m8 {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (mem_union_right _ hm);have ht:=ih j;rw [card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [length_cons];omega
  . have i:z ∉ e:=fun hm=>f (mem_union_right _ hm);have ht:=ih j;rw [card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,length_cons] at hu ⊢;omega
theorem Rt (D:α->Prop) (hd:D goal)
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
      . exact ⟨a,mem_union_left _ (by simp),ha⟩
      . exact ⟨b,mem_union_left _ (by simp),hb⟩
    . exact ⟨w,mem_union_right _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . exact ⟨a,mem_union_left _ (by simp),i a w hz hD⟩
    . exact ⟨w,mem_union_right _ hw,hD⟩
theorem Ru (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i1 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i;rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,mem_union_left _ (by simp),ha⟩
      . exact ⟨b,mem_union_left _ (by simp),hb⟩
    . exact ⟨w,mem_union_right _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
theorem Q2 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (mem_union_right _ hm);have ht:=m8 j;rw [card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [card_insert_of_notMem i];simp only [length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard';rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,mem_union_left _ (by simp),ha⟩
      . exact ⟨b,mem_union_left _ (by simp),hb⟩
    . exact ⟨w,mem_union_right _ hw,hD⟩
  . have i:z ∉ e:=fun hm=>f (mem_union_right _ hm);have ht:=m8 j;rw [card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def F3 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A e:Finset ℕ,Cx bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ e/\s'=insert z e
def l8:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (F3 bop uop false ls s z s'/\l8 nu z zs s') \/
   (0 < nu/\F3 bop uop true ls s z s'/\l8 (nu - 1) z zs s')
variable {bop uop goal}
theorem m7 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l8 bop uop goal nu ls zs s) :
  i1 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',Or.inr ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
theorem Sb {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l8 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l8 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,k,l,f,hs,rfl⟩,j⟩ | ⟨_,⟨A,e,k,_,f,hs,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ mem_union_right _ hm);have ht:=m8 (m7 j);rw [card_insert_of_notMem i] at ht;rcases k with ⟨a,b,m,rfl,hz⟩;have hu:=Finset.card_union_le ({a,b}:Finset ℕ) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [card_insert_of_notMem i];rw [hs] at hc;simp only [length_cons] at hc;omega
    exact ⟨insert z e,Or.inl ⟨⟨{a,b},e,⟨a,b,m,rfl,hz⟩,l,f,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ mem_union_right _ hm);have ht:=m8 (m7 j);rw [card_insert_of_notMem i] at ht;rcases k with ⟨a,rfl,_⟩;have hu:=Finset.card_union_le ({a}:Finset ℕ) e;rw [hs] at hc;simp only [Finset.card_singleton,length_cons] at hu hc;omega
lemma Sz {isU1 isU2:Bool} {s0 s1 e6:Finset ℕ} {z1 z2:ℕ}
  (h1:p9 bop uop isU1 s0 z1 s1) (h2:p9 bop uop isU2 s1 z2 e6)
  (v:¬ F3 bop uop isU2 z1 s1 z2 e6) :
  (∃ s' ⊆ s0,p9 bop uop isU1 s' z1 e6) \/
  (z2 < z1/\∃ sm,p9 bop uop isU2 s0 z2 sm/\p9 bop uop isU1 sm z1 e6):=by
 rcases h1 with ⟨A1,r1,t,k,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,j,hs1',u⟩;have z:z1≠z2:=fun he=>j (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,j,hs1',u⟩
 have i:z1 ∉ A2:=fun hm=>o (Or.inr (Or.inl hm))
 have z0:z2 < z1:=by
  have hle:z2 <= z1:=Nat.le_of_not_lt (fun h=>o (Or.inr (Or.inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _;exact (Finset.mem_union.mp hm).resolve_left i
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1 ∉ r1:=fun hm=>k (hs0 ▸ mem_union_right _ hm)
 have e:r1=A2 ∪ Q:=by
  ext x
  have y:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [<- hs1,hs1',<- f]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [n,i,r]
  . simpa [mem_insert,hx] using y
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>j (hs1 ▸ Finset.mem_insert_of_mem hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw [hs0,e];exact Finset.union_subset_union_right Finset.subset_union_right
   . intro hm;exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm)
   . ext x;simp only [mem_union,mem_insert];constructor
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
   . rw [hs0,e];ext x;simp only [mem_union];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact z he
     . exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm')
   . rw [Finset.union_insert]
   . rw [u,f,Finset.insert_comm]
def D3:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\D3 xs ys)
 | _,_=>False
lemma Sa (pfx:List ℕ) {xs ys:List ℕ} (h:D3 xs ys) :
  D3 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Tl:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ D3 ys xs:=by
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
lemma Sk {u1 u2:ℕ} {p q:List ℕ} {s0 s1 e6:Finset ℕ}
  (h1:q7 bop uop u1 p s0 s1) (h2:q7 bop uop u2 q s1 e6) :
  q7 bop uop (u1+u2) (p++q) s0 e6:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Ta {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 e6:Finset ℕ} {z:ℕ}
  (h1:q7 bop uop un p s0 s1) (h2:p9 bop uop isU s1 z e6) :
  q7 bop uop (un+isU.toNat) (p++[z]) s0 e6:=by
 apply Sk h1
 cases isU with
 | false=>exact ⟨e6,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨e6,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Rn {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:q7 bop uop u1 p s0 s1) (h2:i1 bop uop goal u2 q s1) :
  i1 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Rx {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (j:s0 ⊆ av0) (h:q7 bop uop un p s0 s) :
  l4 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 e6:Finset ℕ),
   l4 bop uop u un0 av0 s1->q7 bop uop un1 p s1 e6 ->
   l4 bop uop (u+p.length) (un0+un1) av0 e6:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 e6 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 e6 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=Be hr i;have res:=ih (u+1) un0 un1 sm e6 (by simpa using hr') f;simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Be hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm e6 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma Rp:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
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
lemma Si {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (q:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu_tot zs s)
  (p:∀ ys,ys.length=t->(∃ s' ⊆ av0,i1 bop uop goal nu_tot ys s')->¬ D3 ys full_zs) :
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
    F3 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    l8 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 i e
   have zd:F3 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Rp prev_rev.reverse un_pfx z1 s0 s (hp ▸ n)
     rcases Sz zj i zm with ⟨s',hs'sub,h⟩ | ⟨zp,sm,v,u⟩
     . have zc:l4 bop uop prev_rev.reverse.length u_prev av0 s' :=
        P6 (Rx hs0 k) hs'sub
       have m:i1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨h,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,h,by simpa using e⟩⟩
       have zh:j1 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Az m
       have z:j1 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        A8 (Bv zc zh) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zk,za⟩:=Bs z
       have zf:zs'.length < t:=by
        rw [<- f,hp] at l;simp only [List.length_append,length_cons,List.length_nil] at l;omega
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
        Bf (Rn k o) (by omega)
       have x:ys.length=t:=by
        rw [<- f,hp] at l;simp only [ys,List.length_append,length_cons,List.length_nil] at l ⊢;omega
       have zn:D3 ys full_zs:=by
        have zq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [<- f,hp];simp
        rw [zq];exact Sa prev_rev.reverse (Or.inl zp)
       exact p ys x ⟨s0,hs0,y⟩ zn
   have hreach':q7 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Ta n i;have heq':(pfx++[z2])++sfx=full_zs:=by simpa [append_assoc] using f
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have j:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' l hreach' e;rw [hlast'] at j;exact ⟨zd,j⟩
  rcases zb with ⟨s_next,⟨i,e⟩ | ⟨zl,i,e⟩⟩
  . obtain ⟨ze,r⟩:=mk_step false nu_sfx s_next (by simp) i e;exact ⟨s_next,Or.inl ⟨ze,r⟩⟩
  . obtain ⟨ze,r⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) i e;exact ⟨s_next,Or.inr ⟨zl,ze,r⟩⟩
theorem Td {k nu:ℕ} {av0:Finset ℕ} (h:j1 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length <= k/\∃ s ⊆ av0,l8 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,q,s0,hs0,m⟩:=Bs h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,m⟩
 let t:=Nat.find l;have o:t <= k:=le_trans (Nat.find_min' l ⟨zs0,rfl,s0,hs0,m⟩) q;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min l r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,e,⟨s,hs,n⟩,i⟩ :=
  Tl t (fun xs=>∃ s ⊆ av0,i1 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ o,s,hs,?_⟩;have p:=Si hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
theorem Uz {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Vk {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem r6 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Uz L f c h1 h2
theorem k3 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Vk L f s c h1 h2
theorem a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Vb {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem I9 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Cs {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) :
  ∃ l0 l1 e,ws=l0++(a::(l1++(b::e)))\/ws=l0++(b::(l1++(a::e))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [mem_cons] at ha hb;rcases ha with rfl | ha'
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
lemma g7 (a b:ℕ):lor a b=a|||b:=rfl
lemma q8 (a b:ℕ):xor a b=a^^^b:=rfl
theorem d5 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b6 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma K3 (x l:ℕ):b6 x l=(x/64^l) % 64:=by
 unfold b6;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n2 (x:ℕ):b6 x 0=x % 64:=by rw [K3];simp
lemma n1 (x l:ℕ):b6 x (l+1)=b6 (x/64) l:=by
 rw [K3,K3,Nat.div_div_eq_div_mul,Nat.pow_succ,mul_comm]
lemma t9 (x y l:ℕ):b6 (x&&&y) l=b6 x l&&&b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma p8 (x y l:ℕ):b6 (x|||y) l=b6 x l|||b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,aq,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma P8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l+b6 y l < 64) ->
  x+y < 64^L/\∀ l < L,b6 (x+y) l=b6 x l+b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hy);have h0:x % 64+y % 64 < 64:=by simpa [n2] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,b6 (x/64) l+b6 (y/64) l < 64:=fun l hl=>by
   simpa [n1] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,mul_comm]
    omega
  . cases l with
    | zero=>rw [n2,n2,n2,i]
    | succ l=>rw [n1,n1,n1,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 y l <= b6 x l) ->
  x - y < 64^L/\∀ l < L,b6 (x - y) l=b6 x l - b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hy);have h0:y % 64 <= x % 64:=by simpa [n2] using j 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b6 (y/64) l <= b6 (x/64) l:=fun l hl=>by
   simpa [n1] using j (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e
  have hge_div:y/64 <= x/64:=by
   by_contra p
   have q:x/64 < y/64:=Nat.lt_of_not_le p
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b6 b l <= b6 a l)->b <= a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using ha);have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hb);have hhd:b % 64 <= a % 64:=by simpa [n2] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n1] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have m:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n2,n2,n2,i]
  | succ l=>rw [n1,n1,n1,m];exact f l (Nat.lt_of_succ_lt_succ hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f8 L
def j9 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j9 K rest
lemma x8:∀ (L x:ℕ),x < 64^L ->
  (x&&&f8 L=f8 L<->∀ l < L,32 <= b6 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [f8]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hx)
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
  rw [f];unfold f8;have hm:(32+64*f8 L) % 64=32:=by omega
  have hd:(32+64*f8 L)/64=f8 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n2];exact h0
    | succ l=>rw [n1];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [n2] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [n1] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma J2 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K <= 30) (i:∀ p ∈ lanes,1 <= p.2/\p.2 <= 19+K) :
  j9 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b6 (j9 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j9;refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,mul_comm];omega
  . cases l with
    | zero=>rw [n2];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [n1];have h:((32+K - p.2)+64*j9 K e)/64=j9 K e:=by omega
     rw [h];simpa [List.getD_cons_succ] using f l (Nat.lt_of_succ_lt_succ hl)
lemma r7 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma S6 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma K5 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Tq {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Sr {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Tc {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Tr {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Tw {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q9 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m4:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m4 n
lemma Bu (L:ℕ):m4 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m4;rw [Nat.pow_succ,mul_comm];omega
lemma I7 (L l:ℕ) (hl:l < L):b6 (m4 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m4
  cases l with
  | zero=>rw [n2];omega
  | succ l =>
   rw [n1];have e:(1+64*m4 L)/64=m4 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Ro (L:ℕ):f8 L=32*m4 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f8 m4;rw [ih];omega
lemma Su (L:ℕ):shiftRight (f8 L) 5=m4 L:=by
 change (f8 L)>>>5=m4 L;rw [Nat.shiftRight_eq_div_pow,Ro];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma K0 (x y l:ℕ):b6 (x^^^y) l=b6 x l^^^b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Cd {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Bm:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l=b6 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hy);have h0:x % 64=y % 64:=by simpa [n2] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n1] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Tx {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Ue {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma R0 (a b:ℕ):a <= a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hx);have hy':y/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,aq]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,ap,testBit_xor,aq]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,aq,ap,testBit_xor,aq]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have e:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) e)
  (lt_of_le_of_lt (le_max_right a b) e)
 omega
lemma Q7 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply ar;intro r;simp only [aq,ap]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact R0 (a&&&b) a
lemma Bn (a b:ℕ):a&&&b <= b:=by
 rw [Nat.and_comm];exact Q7 b a
end BitPacked
section MaskOps
def e4 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f0 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i7 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Cp (M a b:ℕ):e4 M a b=e4 M b a:=by
 simp [e4,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma q6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply ar;intro r;simp only [ap]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma r0 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply ar;intro r;simp only [ap,aq]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma F4 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [ap,testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma y1 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [ap,aq] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Bk {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:i7 M' av (a&&&M')) (hb:i7 M' av (b&&&M'))
  (hz:z ∈ e4 M a b) :
  i7 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e4 M' a' b'):=by
 simp only [e4,mem_filter,mem_insert,mem_singleton] at hz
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
     . rw [r0] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,y1 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [hb1,y1 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Bl {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:i7 M' av (a&&&M')) (hz:z ∈ f0 M a) :
  i7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f0 M' a'):=by
 simp only [f0,mem_filter,mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;rw [F4 e];rcases ha with ha0 | ha1 | f
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def e9 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma r8 (M' w:ℕ):e9 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold e9;simp
theorem Ax {M M' target:ℕ} (za:M'&&&M=M')
  (ze:target&&&M'≠0) (zd:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i1 (e4 M) (f0 M) target nu zs s ->
   (∀ w ∈ s,i7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>e9 M' w=true)).card <= zs.length /\
    j1 (e4 M') (f0 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z1 o;change s={target} at z1;subst z1
  have zg:e9 M' target=false:=by
   cases h:e9 M' target
   . rfl
   . rcases (r8 M' target).mp h with h0 | h1
     . exact absurd h0 ze
     . exact absurd h1 zd
  have zh:({target}:Finset ℕ).filter (fun w=>e9 M' w=true)=∅:=by
   ext x;simp only [mem_filter,mem_singleton,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [zg]
  refine ⟨0,by simp [zh],?_⟩;rcases o target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ze
  . exact absurd h1 zd
  . exact hm
 | cons z zs ih =>
  intro nu s av z1 o
  rcases z1 with ⟨s',⟨⟨A,e,⟨a,b,hab,rfl,hz⟩,y,hs,rfl⟩,v⟩ |
            ⟨zf,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,v⟩⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ mem_union_right _ hm)
    have f:∀ w ∈ e,i7 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ mem_union_right _ hw)
    have r:a ∈ s:=hs ▸ mem_union_left _ (by simp);have z2:b ∈ s:=hs ▸ mem_union_left _ (by simp);have l:=o a r;have q:=o b z2
    have i:(s.filter (fun w=>e9 M' w=true)).card <=
      (e.filter (fun w=>e9 M' w=true)).card +
      (if e9 M' a=true then 1 else 0)+(if e9 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>e9 M' w=true))
      (e.filter (fun w=>e9 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>e9 M' w=true)).card <=
       (if e9 M' a=true then 1 else 0)+(if e9 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z e).filter (fun w=>e9 M' w=true)).card =
      (e.filter (fun w=>e9 M' w=true)).card+(if e9 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [card_insert_of_notMem (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    have t:e9 M' a=true->e9 M' b=true->e9 M' z=true:=by
     intro k n;rw [r8] at k n ⊢;simp only [e4,mem_filter,mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
     . rw [q6];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [r0];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:e9 M' a=true\/e9 M' b=true\/e9 M' z=true
    . have j:i7 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (r8 M' a).mp k with h0 | h1
         . simp only [e4,mem_filter,mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h0];left;simp
           . rw [r0,h0,Nat.zero_or];exact q
         . simp only [e4,mem_filter,mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact q
           . rw [r0,h1,Nat.or_comm,y1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r8 M' b).mp n with h0 | h1
         . simp only [e4,mem_filter,mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h0];left;simp
           . rw [r0,h0,Nat.or_zero];exact l
         . simp only [e4,mem_filter,mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q6,h1,Nat.and_assoc,Nat.and_self];exact l
           . rw [r0,h1,y1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r8 M' z).mp z0 with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,i7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z e) av v hinv';refine ⟨m',?_,hb'⟩;simp only [length_cons]
      cases k:e9 M' a <;> cases n:e9 M' b
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . have z0:=t k n;simp only [k,n,z0,↓reduceIte] at i hcard_s';omega
    . push Not at u
      obtain ⟨k,n,z0⟩:=u;have hfa':e9 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':e9 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':e9 M' z=false:=Bool.eq_false_iff.mpr z0;simp only [hfa',hfb',hfz',ac,↓reduceIte,Nat.add_zero] at i hcard_s';rcases Bk av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z e,i7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) av v hinv';exact ⟨m',by simp only [length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z e,i7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ mem_union_right _ hm)
    have f:∀ w ∈ e,i7 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ mem_union_right _ hw)
    have r:a ∈ s:=hs ▸ mem_union_left _ (by simp);have l:=o a r;have zc:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have p:e9 M' z=e9 M' a:=by
     rw [zc,Bool.eq_iff_iff,r8,r8,F4 za];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have i:(s.filter (fun w=>e9 M' w=true)).card <=
      (e.filter (fun w=>e9 M' w=true)).card+(if e9 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if e9 M' a=true then {a} else ∅)
      (e.filter (fun w=>e9 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z e).filter (fun w=>e9 M' w=true)).card =
      (e.filter (fun w=>e9 M' w=true)).card+(if e9 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,p]
     split_ifs with hf
     . rw [card_insert_of_notMem (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:e9 M' a=true
    . have j:i7 M' av (z&&&M'):=by
       rcases (r8 M' z).mp (p ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,i7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [length_cons];omega,A8 hb' (by omega)⟩
    . rcases Bl za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,i7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [length_cons];omega,A8 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z e,i7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [length_cons];omega,
         Or.inr (Or.inr ⟨zf,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def u8:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*u8 l
theorem S0 (l:List Bool) (i:ℕ):(u8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [u8]
 | cons b l ih =>
  cases i with
  | zero=>simp only [u8,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only [u8];cases b
   . simp
   . simp;omega
lemma L7 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ah,beq_iff_eq];apply ar;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ag,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def q5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def q4 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma fW (pairs:List (ℕ×ℕ)) (w:ℕ):q5 pairs w=u8 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (q5 tl w))) (Nat.mul 2 (q5 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [L7,ih,List.map_cons,u8];cases w.testBit pq.1 <;> simp
lemma fV (pairs:List (ℕ×ℕ)) (w:ℕ):q4 pairs w=u8 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (q4 tl w))) (Nat.mul 2 (q4 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [L7,ih,List.map_cons,u8];cases w.testBit pq.2 <;> simp
lemma Cb {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma p7 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [fW,S0,Cb]
lemma p6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q4 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [fV,S0,Cb]
lemma Vr (pairs:List (ℕ×ℕ)) (a b:ℕ):q5 pairs (a&&&b)=q5 pairs a&&&q5 pairs b:=by
 apply ar;intro r;rw [ap,p7,p7,p7]
 split_ifs <;> simp
lemma Wn (pairs:List (ℕ×ℕ)) (a b:ℕ):q5 pairs (a|||b)=q5 pairs a|||q5 pairs b:=by
 apply ar;intro r;rw [aq,p7,p7,p7]
 split_ifs <;> simp
lemma Vp (pairs:List (ℕ×ℕ)) (a b:ℕ):q4 pairs (a&&&b)=q4 pairs a&&&q4 pairs b:=by
 apply ar;intro r;rw [ap,p6,p6,p6]
 split_ifs <;> simp
lemma Vx (pairs:List (ℕ×ℕ)) (a b:ℕ):q4 pairs (a|||b)=q4 pairs a|||q4 pairs b:=by
 apply ar;intro r;rw [aq,p6,p6,p6]
 split_ifs <;> simp
lemma Vs {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  q5 pairs (M^^^a)=(2^pairs.length - 1)^^^q5 pairs a:=by
 apply ar;intro r;rw [testBit_xor,au,p7,p7]
 by_cases hr:r < pairs.length
 . simp [hr,testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Vq {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  q4 pairs (M^^^a)=(2^pairs.length - 1)^^^q4 pairs a:=by
 apply ar;intro r;rw [testBit_xor,au,p6,p6]
 by_cases hr:r < pairs.length
 . simp [hr,testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def F8 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def S2 (pq:ℕ×ℕ):Bool :=
 beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t0 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>S2 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!S2 (p,q)).map fun q=>(p,q))
lemma Q6 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ t0 M target cells<->pq ∈ F8 M target cells:=by
 simp only [t0,F8,mem_append,List.mem_flatMap,mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:S2 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma R5 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ t0 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [Q6] at e;simp only [F8,List.mem_flatMap,mem_map,List.mem_filter,af,Bool.not_eq_true'] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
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
structure f4 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
inductive m3 where
 | nil:m3
 | cons:J->ℕ->m3->m3
inductive d7 where
 | nil:d7
 | cons:J->ℕ->ℕ->d7->d7
section FastEval
def d9 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def I6 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem a6 (n:ℕ) (f:ℕ->Bool):d9 n f=f n:=rfl
theorem z5 {α:Type} (n:ℕ) (f:ℕ->α):I6 n f=f n:=rfl
def c0 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem d4 (x y:Bool):c0 x y=(x||y):=by cases x <;> rfl
lemma f5 {c t:Bool} (h:Bool.rec (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g4 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def g8 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
    true (beq b ls))
   true (beq a ls))
  true (beq ls 0)
def z4 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
   true (beq a ls))
  true (beq ls 0)
theorem Vt (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):g8 ls a b s=true:=by
 unfold g8;simp only [d5];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [beq_eq]
 . subst h;simp [beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Vf (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):z4 ls a s=true:=by
 unfold z4;simp only [d5];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m9 (ls a b s:ℕ):g8 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold g8;simp only [d5]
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
def b7 (d:Bool) (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e1 d w) ih) ws
theorem y8 (d:Bool):b7 d []=0:=rfl
theorem m5 (d:Bool) (w:J) (ws:List J):b7 d (w::ws)=(e1 d w)|||b7 d ws:=rfl
theorem y2 (d:Bool) (l1 l2:List J):b7 d (l1++l2)=b7 d l1|||b7 d l2:=by
 induction l1 with
 | nil=>simp [y8]
 | cons x xs ih=>simp [m5,ih,Nat.or_assoc]
theorem R1 (d:Bool) (l:List J):b7 d l.reverse=b7 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [reverse_cons,y2,ih,m5,m5,y8,Nat.or_zero,Nat.or_comm]
theorem l3 (d:Bool) (ws:List J) (r:ℕ) :
  (b7 d ws).testBit r=ws.any (fun w=>(e1 d w).testBit r):=by
 induction ws with
 | nil=>simp [y8]
 | cons w ws ih=>simp [m5,ih]
def b3 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a8 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def D6 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let e:=D6 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,e6::_=>lor (e1 d w2) e6::e
  | _,[]=>[0]
theorem Uk (d:Bool):∀ ws:List J,
  D6 d ws=match ws with | []=>[] | _::tl=>b7 d tl::D6 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold D6
   simp only [ih];rfl
theorem l7 (ws:List J):b3 ws=b7 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b3 ws)=lor w.s0 (b7 false ws);rw [ih]
theorem k0 (ws:List J):a8 ws=b7 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a8 ws)=lor w.s1 (b7 true ws);rw [ih]
def q3:List J->m3
 | []=>.nil
 | w::tl=>.cons w (b3 tl) (q3 tl)
def e3:List J->d7
 | []=>.nil
 | w::tl=>.cons w (a8 tl) (b3 tl) (e3 tl)
noncomputable def D1 (l:m3):List J :=
 m3.rec (motive:=fun _=>List J) [] (fun w _ _ ih=>w::ih) l
noncomputable def e8 (l:d7):List J :=
 d7.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
theorem Q5 (ws:List J):D1 (q3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::D1 (q3 tl)=w::tl;rw [ih]
theorem i4 (ws:List J):e8 (e3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::e8 (e3 tl)=w::tl;rw [ih]
def L3 (ws:List J) (k:ℕ->d7->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->ℕ->d7->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=lor w.s0 suf0;
    let nsuf1:=lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem Cr (ws:List J) (k:ℕ->d7->Bool) :
  L3 ws k=k (b3 ws) (e3 ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->d7->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d7->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let nsuf0:=lor w.s0 suf0;
      let nsuf1:=lor w.s1 suf1;
       k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
    l k2=k2 (b3 l) (a8 l) (e3 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [a6];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def L1 (ws:List J) (k:ℕ->m3->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->m3->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem K6 (ws:List J):∀ k,L1 ws k=k (b3 ws) (q3 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change L1 tl _=_;rw [ih];simp only [a6];rfl
def f2:List J->ℕ
 | []=>0
 | w::tl=>w.s1|||f2 tl
def f6:List J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f2 tl)|||f6 tl
lemma J9 (l1 l2:List J):f2 (l1++l2)=f2 l1|||f2 l2:=by
 induction l1 with
 | nil=>simp [f2]
 | cons w tl ih=>simp [f2,ih,Nat.or_assoc]
lemma R9 (l1 l2:List J):f6 (l1++l2)=(f2 l1&&&f2 l2)|||f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp [f2,f6]
 | cons w tl ih =>
  simp only [List.cons_append,f6,f2,J9,ih];apply ar;intro r;simp only [aq,ap]
  cases w.s1.testBit r <;> cases (f2 tl).testBit r <;> cases (f2 l2).testBit r <;> cases (f6 tl).testBit r <;> cases (f6 l2).testBit r <;> rfl
lemma R6 (l:List J):f2 l.reverse=f2 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [reverse_cons,J9,ih];simp [f2,Nat.or_comm]
lemma Cj (l:List J):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [reverse_cons,R9,R6,ih];simp only [f2,f6,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Ck (ws:List J) (r:ℕ) :
  (f2 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f2]
 | cons w tl ih=>simp [f2,ih]
lemma J0 (ws:List J) (r:ℕ) :
  (f6 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f6,aq,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases List.mem_cons.mp f with rfl | hw1' <;> rcases List.mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f2 tl).testBit r=true:=by
     rw [Ck,any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f2 tl).testBit r=true:=by
     rw [Ck,any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def w4 (ws:List J) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma A9 (ws:List J):∀ s d k,
  w4 ws s d k=k (s|||f2 ws) (d|||(s&&&f2 ws)|||f6 ws):=by
 induction ws with
 | nil=>intro s d k;simp [w4,f2,f6]
 | cons w tl ih =>
  intro s d k;change w4 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f2,g7,Nat.or_assoc]
  . simp only [f2,f6,g7,i2];apply ar;intro r;simp only [aq,ap]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f2 tl).testBit r <;> cases (f6 tl).testBit r <;> rfl
noncomputable def S1 (ws:d7) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 d7.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma Ci (ws:d7):∀ s d k,S1 ws s d k=w4 (e8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def D5 (once:ℕ) (w:J):Bool :=
 beq (land once w.s0) 0||beq (land once w.a0) 0
def w6 (once:ℕ) (w:J):ℕ :=
 if beq (land once w.s0) 0 then
  (if beq (land once w.a0) 0 then w.s1 else w.a0)
 else w.s0
def m6 (once:ℕ):List J->ℕ
 | []=>0
 | w::tl=>w6 once w|||m6 once tl
lemma Q8 (once:ℕ) (l1 l2:List J) :
  m6 once (l1++l2)=m6 once l1|||m6 once l2:=by
 induction l1 with
 | nil=>simp [m6]
 | cons w tl ih=>simp [m6,ih,Nat.or_assoc]
lemma Br (once:ℕ) (l:List J):m6 once l.reverse=m6 once l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [reverse_cons,Q8,ih];simp [m6,Nat.or_comm]
lemma Tg (once:ℕ) (ws:List J) (r:ℕ) :
  (m6 once ws).testBit r=ws.any (fun w=>(w6 once w).testBit r):=by
 induction ws with
 | nil=>simp [m6]
 | cons w tl ih=>simp [m6,ih]
def q1 (once:ℕ) (ws:List J) (cov:ℕ) (k:ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma R7 (once:ℕ) (ws:List J):∀ cov k,
  q1 once ws cov k=(ws.all (D5 once)&&k (cov|||m6 once ws)):=by
 induction ws with
 | nil=>intro cov k;simp [q1,m6]
 | cons w tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (q1 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (q1 once tl (lor cov w.a0) k) (q1 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [d5,ih,List.all_cons,D5,w6,m6,g7,Nat.or_assoc]
  cases beq (land once w.s0) 0 <;> cases beq (land once w.a0) 0 <;> simp
noncomputable def y7 (once:ℕ) (ws:d7) (cov:ℕ) (k:ℕ->Bool):Bool :=
 d7.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma Ch (once:ℕ) (ws:d7):∀ cov k,y7 once ws cov k=q1 once (e8 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (y7 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (y7 once tl (lor cov w.a0) k) (y7 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [ih];rfl
def q2 (m60:ℕ) (ws:List J):Bool :=
 w4 ws 0 0 fun _ d =>
  let once:=xor m60 d;
   q1 once ws 0 fun cov=>beq cov m60
lemma R8 (m60:ℕ) (ws:List J) :
  q2 m60 ws=(ws.all (D5 (m60^^^f6 ws))&&beq (m6 (m60^^^f6 ws) ws) m60):=by
 unfold q2;rw [A9,R7];simp [q8]
noncomputable def C5 (m60 zs0 zs1 za0:ℕ) (e:J) (h i:List J) (f:d7):Bool :=
 w4 h (lor zs1 e.s1) (land zs1 e.s1) fun s1 d1 =>
 w4 i s1 d1 fun e6 d2 =>
 S1 f e6 d2 fun _ d3 =>
 let once:=xor m60 d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (q1 once h (lor cov0 e.s0) fun c1 =>
      q1 once i c1 fun c2 =>
      y7 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (Bool.rec (motive:=fun _=>Bool)
     (q1 once h (lor cov0 e.a0) fun c1 =>
      q1 once i c1 fun c2 =>
      y7 once f c2 fun c3=>beq c3 m60)
     (q1 once h (lor cov0 e.s1) fun c1 =>
      q1 once i c1 fun c2 =>
      y7 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
   (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
   (beq (land once zs0) 0)
noncomputable def J5 (m60 zs0 zs1 za0:ℕ) (f h:List J) (e:d7):Bool :=
 w4 f zs1 0 fun s1 d1 =>
 w4 h s1 d1 fun e6 d2 =>
 S1 e e6 d2 fun _ d3 =>
  let once:=xor m60 d3;
   let go (cov0:ℕ):Bool :=
    q1 once f cov0 fun c1 =>
    q1 once h c1 fun c2 =>
    y7 once e c2 fun c3=>beq c3 m60
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
    (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
    (beq (land once zs0) 0)
def v4 (m60 e zs0 za0 ks0 ka0:ℕ):Bool :=
 let P2:=lor e zs0;
  c0 (beq (lor P2 ks0) m60)
  (c0 (beq (lor P2 ka0) m60)
   (let o1:=lor e za0;
    c0 (beq (lor o1 ks0) m60)
      (beq (lor o1 ka0) m60)))
def g0 (f h e:List J):List J:=f.reverse++(h.reverse++e)
lemma x7 (m60:ℕ) (nw e:J) (h i:List J) (f:d7) :
  C5 m60 nw.s0 nw.s1 nw.a0 e h i f =
   q2 m60 (nw::e::g0 h i (e8 f)):=by
 unfold C5;rw [A9,A9,Ci,A9,R8]
 have j :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f2 h)|||f6 h) |||
    ((lor nw.s1 e.s1|||f2 h)&&&f2 i)|||f6 i) |||
    (((lor nw.s1 e.s1|||f2 h)|||f2 i)&&&f2 (e8 f))|||f6 (e8 f))) =
   f6 (nw::e::g0 h i (e8 f)):=by
  simp only [g0,f6,f2,R9,J9,Cj,R6,i2,g7];apply ar;intro r;simp only [aq,ap]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f2 h).testBit r <;>
  cases (f6 h).testBit r <;> cases (f2 i).testBit r <;> cases (f6 i).testBit r <;>
  cases (f2 (e8 f)).testBit r <;> cases (f6 (e8 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f6 (nw::e::g0 h i (e8 f)) from congrArg (m60^^^·) j]
 set once:=m60^^^f6 (nw::e::g0 h i (e8 f))
 simp only [d5,Ch,R7,g0,List.all_cons,List.all_append,List.all_reverse,
  D5,w6,m6,Q8,Br,g7,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [Nat.or_assoc]
lemma J1 (m60:ℕ) (nw:J) (f h:List J) (e:d7) :
  J5 m60 nw.s0 nw.s1 nw.a0 f h e =
   q2 m60 (nw::g0 f h (e8 e)):=by
 unfold J5;rw [A9,A9,Ci,A9,R8]
 have i :
   ((((0|||(nw.s1&&&f2 f)|||f6 f) |||
    ((nw.s1|||f2 f)&&&f2 h)|||f6 h) |||
    (((nw.s1|||f2 f)|||f2 h)&&&f2 (e8 e))|||f6 (e8 e))) =
   f6 (nw::g0 f h (e8 e)):=by
  simp only [g0,f6,f2,R9,J9,Cj,R6,i2,g7];apply ar;intro r;simp only [aq,ap,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f2 f).testBit r <;> cases (f6 f).testBit r <;>
  cases (f2 h).testBit r <;> cases (f6 h).testBit r <;>
  cases (f2 (e8 e)).testBit r <;> cases (f6 (e8 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f6 (nw::g0 f h (e8 e)) from congrArg (m60^^^·) i]
 set once:=m60^^^f6 (nw::g0 f h (e8 e))
 simp only [d5,Ch,R7,g0,List.all_cons,List.all_append,List.all_reverse,
  D5,w6,m6,Q8,Br,g7,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
def B4 (z:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (beq z x.tt))
  ws
theorem Wo (z:ℕ) (ws:List J):B4 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (B4 z xs) true (beq z x.tt)=_;rw [d5,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def r3 (e z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (B4 z ws))
   false (beq z e))
  false (beq z 0)
def j4 (z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (B4 z ws))
  false (beq z 0)
def j5 (e z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (B4 z ws))
  false (beq z e)
theorem Cc {e z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map J.tt) :
  r3 e z ws=true:=by
 unfold r3;simp only [d5,Wo]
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
theorem Ry {e z:ℕ} {ws:List J} (h:r3 e z ws=true) :
  j4 z ws=true:=by
 unfold r3 at h;unfold j4;simp only [d5] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B4 z ws <;> simp_all
theorem Se {e z:ℕ} {ws:List J} (h:r3 e z ws=true) :
  j5 e z ws=true:=by
 unfold r3 at h;unfold j5;simp only [d5] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B4 z ws <;> simp_all
def d6 (xs acc:List J) (k:List J->Bool):Bool :=
 List.rec (motive:=fun _=>List J->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem j2 (xs:List J):∀ acc k,d6 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change d6 xs (x::acc) k=_;rw [ih];simp
def s7 (target:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Cn (target:ℕ) (ws:List J):s7 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [s7];rfl
  | cons _ _=>simp [s7]
def t4 (nb:Bool) (target e:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c0 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c0 (beq (land a.tt b.tt) target) (beq (lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def w7 (nb:Bool) (f target e:ℕ) (ws:List J):Bool :=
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
def f7 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem u5 (ws:List J):f7 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change f7 _+1=_+1;rw [ih]
def g1 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=lor a.a b.a;
 let y:=land a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def g2 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=land a.a b.a;
 let y:=lor a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def B1 (k m60 e i ls pz:ℕ) (allowKeep:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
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
           (let baseZ0:=lor (lor (b3 f) (b3 j)) a.a0;
            let zlo:=xor m60 a.lo;
            let zhi:=xor m60 a.hi;
             d6 f j fun r =>
              let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              c0
               (Bool.rec (motive:=fun _=>Bool) false (h tt pz0 (nw::r)) (beq baseZ0 m60))
               (Bool.rec (motive:=fun _=>Bool) false
                (let pza:=Nat.sub pz0 a.c;
                 Bool.rec (motive:=fun _=>Bool) false
                  (Bool.rec (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (beq (lor baseZ0 a.s0) m60))
                  (beq (land pza e) e))
                allowKeep))
           (r3 k tt ws))
          (beq (land pz0 e) e))
        (z4 ls a.tt tt))
      (beq (lor i a.s1) m60))
     (ih (a::f)))
   rem f
noncomputable def F2 (m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (j k:List J) (h:m3) (tt:ℕ):Bool :=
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
         d6 k (D1 h) fun m=>d6 j m fun r=>i tt pz0 (nw::r))
       (j4 tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def F5 (j m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (k l:List J) (h:m3) (tt:ℕ):Bool :=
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
         d6 l (D1 h) fun m=>d6 k m fun r=>i tt pz0 (nw::r))
       (j5 j tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def F6 (m m60 h e ls pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:m3) (f:List J) (pre0:ℕ):Bool :=
 m3.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ l ih f pre0 =>
   c0
    (m3.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 i ih2 k pm0 =>
      c0 (let tt:=land a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (F2 m60 h e pz j ws a b pm0 suf0 f k i tt) (g8 ls a.tt b.tt tt))
      (c0 (let tt:=lor a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (F5 m m60 h e pz j ws a b pm0 suf0 f k i tt) (g8 ls a.tt b.tt tt))
       (ih2 (b::k) (lor pm0 b.s0))))
     l [] pre0)
    (ih (a::f) (lor pre0 a.s0)))
  rem f pre0
noncomputable def C9 (q m60 e f j sz pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (n:Bool) (a b:J) (pm0 suf0:ℕ) (o p:List J) (l:m3) (tt pz0 zlo zhi:ℕ):Bool :=
 let zs1:=xor zlo zhi;
 let zs0:=land zlo zs1;
 let h:=lor (lor pm0 suf0) zs0;
  let mkC (k:J->List J->Bool):Bool :=
   Bool.rec (motive:=fun _=>Bool) false
    (let za0:=xor zs1 zs0;
     Bool.rec (motive:=fun _=>Bool)
      (g1 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d6 p (D1 l) fun m=>d6 o m fun r=>k nw r)
      (g2 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d6 p (D1 l) fun m=>d6 o m fun r=>k nw r)
      n)
    (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) n)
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
noncomputable def K1 (l m60 e f h sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:m3) (i:List J) (pre0:ℕ):Bool :=
 m3.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ n ih i pre0 =>
   c0
    (m3.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 j ih2 m pm0 =>
      c0
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
            C9 l m60 e f h sz pz k ws false a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g8 ls a.tt b.tt tt))
      (c0
       (let tt:=lor a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
            C9 l m60 e f h sz pz k ws true a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g8 ls a.tt b.tt tt))
       (ih2 (b::m) (lor pm0 b.s0))))
     n [] pre0)
    (ih (a::i) (lor pre0 a.s0)))
  rem i pre0
noncomputable def B0 (ls:ℕ)
  (j k:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d7->ℕ->Bool)
  (l2:d7):Bool :=
 let inFree (a:J) (e:List J) (rem:d7) (pre1 pre0:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
    (c0 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:J) (e:List J) (rem:d7) (pre1 pre0:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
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
 let inGt (a:J) (e:List J) (rem:d7) (pre1 pre0:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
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
 let inLtNE (a:J) (e:List J) (rem:d7) (pre1 pre0:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c0
     (let tt:=lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:J) (e:List J) (rem:d7) (pre1 pre0:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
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
  (d7.rec (motive:=fun _=>Bool) false
   (fun a _ _ i _ =>
    Bool.rec (motive:=fun _=>Bool)
     (d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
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
      (d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ l ih e pre1 pre0 =>
        c0
         (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 e l pre1 pre0) (inLtNE a2 e l pre1 pre0) (ble a2.tt ls))
         (ih (a2::e) (lor pre1 a2.s1) (lor pre0 a2.s0)))
       i [a] a.s1 a.s0))
     (beq a.tt ls))
   l2)
  (d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ i ih e pre1 pre0 =>
    c0 (inFree a e i pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def G4 (q m60 h e p ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d7):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1:ℕ) (i j:List J) (f:d7) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let n:=lor pm1 suf1;
  let o:=lor n zs1;
   c0
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (let zs0:=land zlo zs1;
       let za0:=xor zs1 zs0;
        Bool.rec (motive:=fun _=>Bool)
         (g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d6 j (e8 f) fun m=>d6 i m fun r=>k tt pz0 (nw::r))
         (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d6 j (e8 f) fun m=>d6 i m fun r=>k tt pz0 (nw::r))
         l)
      (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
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
             (g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d6 j (e8 f) fun m=>d6 i m fun r=>k tt pza (nw::a::r))
             (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d6 j (e8 f) fun m=>d6 i m fun r=>k tt pza (nw::a::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
           (C5 m60 zs0 zs1 za0 a i j f))
          (v4 m60 n zs0 za0 a.s0 a.a0))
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
             (g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d6 j (e8 f) fun m=>d6 i m fun r=>k tt pzb (nw::b::r))
             (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d6 j (e8 f) fun m=>d6 i m fun r=>k tt pzb (nw::b::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
           (C5 m60 zs0 zs1 za0 b i j f))
          (v4 m60 n zs0 za0 b.s0 b.a0))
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
             d6 j (e8 f) fun m=>d6 i m fun r=>k tt pzab (nw::a::b::r))
            (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d6 j (e8 f) fun m=>d6 i m fun r=>k tt pzab (nw::a::b::r))
            l)
          (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
         (beq (land pzab h) h))
       (beq (lor p zs0) m60))
     (beq (lor p zs1) m60))))
 let s (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d7) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;
     let zhi:=land a.hi b.hi;
      bOneG false a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let t (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d7) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;
     let zhi:=lor a.hi b.hi;
      bOneG true a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 B0 ls s t l2
noncomputable def G3 (o m60 h e ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d7):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d7) (tt pz0 zlo zhi:ℕ):Bool :=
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
           (g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d6 j (e8 f) fun m=>d6 i m fun r=>k tt pz0 (nw::r))
           (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d6 j (e8 f) fun m=>d6 i m fun r=>k tt pz0 (nw::r))
           l)
          (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) l))
         (J5 m60 zs0 zs1 za0 i j f))
        (c0 (beq (lor n zs0) m60) (beq (lor n za0) m60)))
      (beq (lor n zs1) m60))
   (c0
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d6 j (e8 f) fun m=>d6 i m fun r=>k tt pza (nw::a::r))
          (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d6 j (e8 f) fun m=>d6 i m fun r=>k tt pza (nw::a::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) l))
       (beq (land pza h) h))
     (beq (lor base0 a.s0) m60))
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g1 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d6 j (e8 f) fun m=>d6 i m fun r=>k tt pzb (nw::b::r))
          (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d6 j (e8 f) fun m=>d6 i m fun r=>k tt pzb (nw::b::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) l))
       (beq (land pzb h) h))
     (beq (lor base0 b.s0) m60)))
 let p (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d7) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let q (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d7) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 B0 ls p q l2
noncomputable def G5 (s m60 e h ls pz:ℕ) (chkS4:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d7):Bool :=
 let bOneG (o:Bool) (a b:J) (pm1 suf1:ℕ) (l n:List J) (f:d7) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let j:=lor (lor pm1 suf1) zs1;
   let mkC (k:J->List J->Bool):Bool :=
    Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool)
        (g1 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d6 n (e8 f) fun m=>d6 l m fun r=>k nw r)
        (g2 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d6 n (e8 f) fun m=>d6 l m fun r=>k nw r)
        o)
     (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 s tt ws) o)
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
 let p (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d7) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let q (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d7) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 B0 ls p q l2
noncomputable def K4 (k target m60 i f nk:ℕ)
  (h:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=f7 ws;
  let e:=Nat.succ nk;
   c0 (s7 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (L1 ws fun j l0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool)
        (K1 k m60 i f e sz ls pz h ws l0 [] 0)
        (F6 k m60 i f ls pz h ws l0 [] 0)
        (beq sz (Nat.succ e)))
       (beq j m60))
     (ble sz (Nat.succ e)))
noncomputable def K7 (j target m60 i h nk:ℕ)
  (k next1:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=f7 ws;
  let f:=Nat.succ nk;
   c0 (s7 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (L3 ws fun e l2 =>
         c0 (G5 j m60 i h ls pz (beq (Nat.succ (Nat.succ sz)) f) next1 ws l2)
           (B1 j m60 i e ls pz true k ws ws []))
        (L3 ws fun e l2 =>
         c0 (G4 j m60 i h e ls pz next1 ws l2)
           (B1 j m60 i e ls pz true k ws ws []))
        (beq (Nat.succ sz) f))
       (L3 ws fun e l2 =>
        c0 (G3 j m60 i h ls pz next1 ws l2)
          (B1 j m60 i e ls pz false k ws ws []))
       (beq sz f))
      (L1 ws fun e l0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (F6 j m60 i h ls pz k ws l0 [] 0)
        (beq e m60))
      (beq sz (Nat.succ f)))
     (ble sz (Nat.succ f)))
noncomputable def u3 (i target f m60 h:ℕ) :
  ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool) :=
 let e:=shiftRight h 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
   (fun _ _ ws=>s7 target ws,fun _ _ ws=>s7 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
     (fun _ _ ws=>t4 false target f ws,fun _ _ ws=>t4 true target f ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
       (fun _ _ ws=>w7 false i target f ws,fun _ _ ws=>w7 true i target f ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
         (fun ih0 ih1 =>
          (K4 i target m60 h e (Nat.succ (Nat.succ k2)) ih0,
           K7 i target m60 h e (Nat.succ (Nat.succ k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i5 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool :=
 if nb then (u3 h target e m60 f k).2 ls pz ws
 else (u3 h target e m60 f k).1 ls pz ws
theorem J3 (f target h m60 e k:ℕ) :
  u3 f target h m60 e (k+3) =
   (K4 f target m60 e (shiftRight e 5) (k+2)
    (u3 f target h m60 e (k+2)).1,
    K7 f target m60 e (shiftRight e 5) (k+2)
    (u3 f target h m60 e (k+2)).1
    (u3 f target h m60 e (k+2)).2):=by
 rfl
def z3 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List f4 :=
 if chkT then (if beq (b7 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if q2 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def i8 (l m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r k:List J) (h:Bool):List f4 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !g8 ls a.tt b.tt tt then [] else
 let pz0:=if h then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then j5 l tt ws else j4 tt ws) then [] else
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
 let other:=lor pmCut (b7 d k)
 let i:=lor other (if d then zs1 else zs0)
 (if ble (Nat.sub sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other zs0) m60||beq (lor other za0) m60))
  then z3 m60 false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (Nat.succ sz) e)||v4 m60 other zs0 za0 a.s0 a.a0)
  then z3 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (Nat.succ sz) e)||v4 m60 other zs0 za0 b.s0 b.a0)
  then z3 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if ble (Nat.succ sz) e&&beq (land pzab f) f
  then z3 m60 (d&&beq (Nat.succ sz) e) (d&&beq (Nat.succ (Nat.succ sz)) e) tt pzab (nw::a::b::r) else [])
def j0 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (j:List J) :
  List J->List J->ℕ->List f4
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=e1 d b
  let r:=g0 j k h
  i8 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  i8 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  j0 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def i0 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List f4
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=e1 d a
  j0 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  i0 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def C8 (i m60 e:ℕ) (f sz ls pz:ℕ) (ws:List J) (a:J) (h:ℕ) (r j:List J):List f4 :=
 let tt:=xor i a.tt
 if !z4 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !beq (land pz0 e) e then [] else
 if !r3 i tt ws then [] else
 let zlo:=xor m60 a.lo
 let zhi:=xor m60 a.hi
 let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (b7 false j)) a.a0
 (if ble sz f&&beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble (Nat.succ sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def t5 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List f4
 | [],_,_=>[]
 | a::post,j,e =>
  C8 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  t5 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def k7 (h m60 f nk:ℕ) (p:Bool×f4):List (Bool×f4) :=
 let sz:=f7 p.2.ws
 let e:=Nat.succ nk
 if !p.1||beq sz (Nat.succ e) then
  if beq (b7 false p.2.ws) m60 then
   (i0 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i0 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (t5 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j7 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma j8 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J) (f:f4->Bool) :
  (z3 m60 chkT chkS ls pz c).any f =
   if chkT then (beq (b7 false c) m60&&f ⟨ls,pz,c⟩)
   else if chkS then (q2 m60 c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold z3;cases chkT <;> cases chkS <;> cases beq (b7 false c) m60 <;> cases q2 m60 c <;> simp
lemma I8 (nw a b:J) (f h e:List J) :
  b7 false (nw::a::b::g0 f h e) =
   lor (b3 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g0,l7,m5,y2,R1,e1,d5,g7];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (b7 false f).testBit r <;> cases (b7 false h).testBit r <;> cases (b7 false e).testBit r <;> rfl
lemma x9 (nw a:J) (f h e:List J) :
  b7 false (nw::a::g0 f h e) =
   lor (lor (lor (lor (b3 f) (b3 h)) (b3 e)) nw.s0) a.s0:=by
 simp only [g0,l7,m5,y2,R1,e1,d5,g7];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (b7 false f).testBit r <;> cases (b7 false h).testBit r <;> cases (b7 false e).testBit r <;> rfl
theorem Tb (p m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (n o i:List J) :
  (Bool.rec (motive:=fun _=>Bool) false
   (F2 m60 f (shiftRight f 5) pz m ws a b pm0 (b3 i) n o (q3 i) (land a.tt b.tt))
   (g8 ls a.tt b.tt (land a.tt b.tt))) =
  (i8 p m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g0 n o i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold F2 g1 i8 g0;simp only [a6,d5,j2,Q5,l7,j8,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (Nat.succ e) e=false:=by
  cases h:ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases g8 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j4 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j7,j8]
       cases beq (lor (lor pm0 (b7 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
theorem Ti (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (o p i:List J) :
  (Bool.rec (motive:=fun _=>Bool) false
   (F5 m m60 f (shiftRight f 5) pz n ws a b pm0 (b3 i) o p (q3 i) (lor a.tt b.tt))
   (g8 ls a.tt b.tt (lor a.tt b.tt))) =
  (i8 m m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g0 o p i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold F5 g2 i8 g0;simp only [a6,d5,j2,Q5,l7,j8,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (Nat.succ e) e=false:=by
  cases h:ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases g8 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j5 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j7,j8]
       cases beq (lor (lor pm0 (b7 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
theorem J4 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem i pre0,
   F6 k m60 e (shiftRight e 5) ls pz h ws (q3 rem) i pre0 =
    (i0 k m60 e false f (Nat.succ f) ls pz ws rem i pre0).any (fun s=>h s.ls s.pz s.ws):=by
 have m:∀ a i rem l pm0,
   m3.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 j ih2 l pm0 =>
     c0 (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (F2 m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (g8 ls a.tt b.tt tt))
     (c0 (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (F5 k m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (g8 ls a.tt b.tt tt))
      (ih2 (b::l) (lor pm0 b.s0))))
    (q3 rem) l pm0 =
   (j0 k m60 e false f (Nat.succ f) ls pz ws a a.s0 i rem l pm0).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i rem;induction rem with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro l pm0
   change c0 (d9 (land a.tt b.tt) fun tt=>Bool.rec false (F2 m60 e (shiftRight e 5) pz h ws a b pm0 (b3 j) i l (q3 j) tt) (g8 ls a.tt b.tt tt))
    (c0 (d9 (lor a.tt b.tt) fun tt=>Bool.rec false (F5 k m60 e (shiftRight e 5) pz h ws a b pm0 (b3 j) i l (q3 j) tt) (g8 ls a.tt b.tt tt))
     _)=_
   rw [d4,d4,ih];simp only [j0,e1,ao];rw [Bool.or_assoc];congr 1
   . rw [a6];simpa only [g0,append_assoc] using Tb k m60 e f ls pz h ws a b pm0 i l j
   . congr 1;rw [a6];simpa only [g0,append_assoc] using Ti k m60 e f ls pz h ws a b pm0 i l j
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro i pre0
  conv_lhs=>unfold F6
  change c0 _ (F6 k m60 e (shiftRight e 5) ls pz h ws (q3 n) (a::i) (lor pre0 a.s0))=_;rw [d4,ih];simp only [i0,e1,ao];congr 1;exact m a i n [] pre0
theorem Ca (j m60 e f sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) :
  ∀ rem k pre0,
   K1 j m60 e (shiftRight e 5) f sz ls pz m ws (q3 rem) k pre0 =
    (i0 j m60 e false f sz ls pz ws rem k pre0).any (fun s=>m s.ls s.pz s.ws):=by
 have q:ble (Nat.sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1 <= f;omega);have p:ble sz f=true:=Nat.ble_eq.mpr r
 have o:∀ (i:Bool) (a b:J) (pm0:ℕ) (k l h:List J),
   (Bool.rec (motive:=fun _=>Bool) false
    (d9 (Nat.sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (d9 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       d9 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        C9 j m60 e (shiftRight e 5) f sz pz m ws i a b pm0 (b3 h) k l (q3 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (g8 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (i8 j m60 e false f sz ls pz ws a b a.s0 b.s0 pm0 (g0 k l h) h i).any (fun s=>m s.ls s.pz s.ws):=by
  intro i a b pm0 k l h;unfold C9 g1 g2 i8 g0
  simp only [a6,d5,j2,d4,Q5,l7,q,p,
   aj,ai,ah,ak,al,an]
  cases i <;> simp only [↓reduceIte,ac]
  . cases g8 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j4 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j7,j8,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases g8 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j5 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j7,j8,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro k pre0
  conv_lhs=>unfold K1
  change c0 _ (K1 j m60 e (shiftRight e 5) f sz ls pz m ws (q3 n) (a::k) (lor pre0 a.s0))=_;rw [d4,ih];simp only [i0,e1,ao];congr 1;clear ih
  have t:∀ rem2 l pm0,
    m3.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 l pm0 =>
      c0
       (d9 (land a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d9 (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d9 (land a.lo b.lo) fun zlo=>d9 (land a.hi b.hi) fun zhi =>
            C9 j m60 e (shiftRight e 5) f sz pz m ws false a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g8 ls a.tt b.tt tt))
      (c0
       (d9 (lor a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d9 (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d9 (lor a.lo b.lo) fun zlo=>d9 (lor a.hi b.hi) fun zhi =>
            C9 j m60 e (shiftRight e 5) f sz pz m ws true a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g8 ls a.tt b.tt tt))
       (ih2 (b::l) (lor pm0 b.s0))))
     (q3 rem2) l pm0 =
    (j0 j m60 e false f sz ls pz ws a a.s0 k rem2 l pm0).any (fun s=>m s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro l pm0;change c0 (d9 (land a.tt b.tt) _) (c0 (d9 (lor a.tt b.tt) _) _)=_;rw [d4,d4,ih2];simp only [j0,e1,ao,append_assoc];congr 1
    . rw [a6];have hF:=o false a b pm0 k l h;simp only [ac,↓reduceIte,g0,append_assoc] at hF;exact hF
    . congr 1;rw [a6];have hT:=o true a b pm0 k l h;simp only [ac,↓reduceIte,g0,append_assoc] at hT;exact hT
  exact t n [] pre0
theorem R4 (j m60 e k f sz ls pz:ℕ) (allowKeep:Bool)
  (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) (t:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem i,
   B1 j m60 e k ls pz allowKeep l ws rem i=true ->
    (t5 j m60 e f sz ls pz ws rem i (b3 i)).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have o:ble sz f=true:=Nat.ble_eq.mpr r;intro rem;induction rem with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro i h;change c0 _ (B1 j m60 e k ls pz allowKeep l ws m (a::i))=true at h;rw [d4,ad] at h;simp only [t5,ao,ad];rcases h with h1 | h2
  . left;unfold C8;simp only [a6,d5,j2,d4,l7] at h1
    by_cases hw:beq (lor k a.s1) m60=true
    . simp only [hw,↓reduceIte,a6,d5] at h1
      by_cases hp:z4 ls a.tt (xor j a.tt)=true
      . simp only [hp,↓reduceIte,a6,d5] at h1
        by_cases hg:beq (land (Nat.sub pz a.c) e) e=true
        . simp only [hg,↓reduceIte,a6,d5] at h1
          by_cases hf:r3 j (xor j a.tt) ws=true
          . simp only [hf,↓reduceIte,a6,d5,j2,d4,l7,ad] at h1
            simp only [hp,hg,hf,ag,ac,↓reduceIte,ao,
             j7,List.any_cons,List.any_nil,Bool.or_false,o,ai,
             <- t,l7,ad]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (b7 false i) (b7 false m)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact ae.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:allowKeep=true
              . simp only [ha,↓reduceIte,a6,d5] at hk
                by_cases n:beq (land (Nat.sub (Nat.sub pz a.c) a.c) e) e=true
                . simp only [n,↓reduceIte,a6,d5] at hk
                  by_cases p:beq (lor (lor (lor (b7 false i) (b7 false m)) a.a0) a.s0) m60=true
                  . simp only [p,↓reduceIte] at hk;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨ha,n⟩,p⟩,hk⟩
                  . simp only [p,↓reduceIte] at hk;cases hk
                . simp only [n,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have q:b3 (a::i)=lor (b3 i) a.s0:=by
     change a.s0|||b3 i=b3 i|||a.s0;exact Nat.or_comm _ _
    rw [<- q];exact ih (a::i) h2
noncomputable abbrev O6 (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d7->ℕ->Bool) (a:J) (i:List J) (l:d7) (e:List J) (pm1 pm0:ℕ):Bool :=
 d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (d9 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt)
   (c0 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev An (ls:ℕ) (j h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d7->ℕ->Bool) (a:J) (i:List J) (l:d7) (e:List J) (pm1 pm0:ℕ):Bool :=
 d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
    (c0 (d9 (land a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (d9 (lor a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt))
    (beq b.tt ls)) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev Am (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d7->ℕ->Bool) (a:J) (i:List J) (l:d7) (e:List J) (pm1 pm0:ℕ):Bool :=
 d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
    (d9 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt) (beq b.tt ls))
   (c0 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev V1 (ls:ℕ) (h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d7->ℕ->Bool) (a:J) (i:List J) (l:d7) (e:List J) (pm1 pm0:ℕ):Bool :=
 d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
   (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev V0 (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d7->ℕ->Bool) (a:J) (i:List J) (l:d7) (e:List J) (pm1 pm0:ℕ):Bool :=
 d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c0 (Bool.rec (motive:=fun _=>Bool) (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
   (c0 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Mh (f i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d7->ℕ->Bool) (l:d7) (e:List J) (pre1 pre0:ℕ):Bool :=
 d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih e pre1 pre0=>c0 (O6 f i a e h [] pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0))) l e pre1 pre0
noncomputable abbrev Mi (ls:ℕ) (e i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d7->ℕ->Bool) (l:d7) (f:List J) (pre1 pre0:ℕ):Bool :=
 d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih f pre1 pre0 =>
   c0 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (Am ls e i a f h [] pre1 pre0) (An ls e i a f h [] pre1 pre0) (ble a.tt ls))
    (O6 e i a f h [] pre1 pre0) (beq a.tt ls)) (ih (a::f) (lor pre1 a.s1) (lor pre0 a.s0))) l f pre1 pre0
noncomputable abbrev Mj (ls:ℕ) (i h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d7->ℕ->Bool) (l:d7) (f:List J) (pre1 pre0:ℕ):Bool :=
 d7.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ e ih f pre1 pre0 =>
   c0 (Bool.rec (motive:=fun _=>Bool) (V0 ls i h a2 f e [] pre1 pre0) (V1 ls h a2 f e [] pre1 pre0) (ble a2.tt ls))
   (ih (a2::f) (lor pre1 a2.s1) (lor pre0 a2.s0))) l f pre1 pre0
theorem R3 (z m60 p l sz ls pz:ℕ) (t:ℕ->ℕ->List J->Bool) (ws:List J)
  (q v:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d7->ℕ->Bool)
  (z2:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   g8 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (a8 e) (a8 f)) (a8 i) (lor (b3 e) (b3 f)) (b3 i) e f (e3 i) (land a.tt b.tt)=true ->
   (i8 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a8 e) (a8 f)) (g0 e f i) i false).any (fun s=>t s.ls s.pz s.ws)=true)
  (zg:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   g8 ls a.tt b.tt (lor a.tt b.tt)=true ->
   v a b (lor (a8 e) (a8 f)) (a8 i) (lor (b3 e) (b3 f)) (b3 i) e f (e3 i) (lor a.tt b.tt)=true ->
   (i8 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a8 e) (a8 f)) (g0 e f i) i true).any (fun s=>t s.ls s.pz s.ws)=true) :
  B0 ls q v (e3 ws)=true ->
   (i0 z m60 p true l sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have n:∀ (x:J) (xs:List J),lor (a8 xs) x.s1=a8 (x::xs):=fun x xs=>by
  change a8 xs|||x.s1=x.s1|||a8 xs;exact Nat.or_comm _ _
 have u:∀ (x:J) (xs:List J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a8 e) (a8 f)) b.s1=lor (a8 e) (a8 (b::f)):=fun e f b=>by
  change (a8 e|||a8 f)|||b.s1=a8 e|||(b.s1|||a8 f);rw [Nat.or_assoc,Nat.or_comm (a8 f) b.s1]
 have r:∀ (e f:List J) (b:J),lor (lor (b3 e) (b3 f)) b.s0=lor (b3 e) (b3 (b::f)):=fun e f b=>by
  change (b3 e|||b3 f)|||b.s0=b3 e|||(b.s0|||b3 f);rw [Nat.or_assoc,Nat.or_comm (b3 f) b.s0]
 have j:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zs;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt zs);rw [this] at h;cases h
 unfold B0;dsimp only
 have ze:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (ls=0\/a.tt=ls) ->
   O6 q v a e (e3 rem) f (lor (a8 e) (a8 f)) (lor (b3 e) (b3 f))=true ->
   (j0 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a8 e) (a8 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zm h
   change c0 (d9 (land a.tt b.tt) fun tt=>q a b (lor (a8 e) (a8 f)) (a8 i) (lor (b3 e) (b3 f)) (b3 i) e f (e3 i) tt)
    (c0 (d9 (lor a.tt b.tt) fun tt=>v a b (lor (a8 e) (a8 f)) (a8 i) (lor (b3 e) (b3 f)) (b3 i) e f (e3 i) tt) _)=true at h
   rw [d4,d4,a6,a6,ad,ad] at h;simp only [j0,e1,d5,ao,ad];rcases h with h1 | h2 | h3
   . left;left;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using m) zm h3
 have zt:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   An ls q v a e (e3 rem) f (lor (a8 e) (a8 f)) (lor (b3 e) (b3 f))=true ->
   (j0 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a8 e) (a8 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [j0,e1,d5,ao,ad];rcases h with h1 | h2
   . simp only [d4,a6,d5] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a6,ad] at h1;have zq:b.tt=ls:=Nat.beq_eq.mp zb;rcases h1 with ha1 | ho1
       . left;left;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ha1
       . left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ho1
     . simp only [zb,ac,↓reduceIte,a6,d5] at h1
       cases o:ble (lor a.tt b.tt) ls
       . simp only [o,ac,↓reduceIte,a6,d5] at h1;left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
       . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using m) h2
 have zu:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   Am ls q v a e (e3 rem) f (lor (a8 e) (a8 f)) (lor (b3 e) (b3 f))=true ->
   (j0 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a8 e) (a8 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change c0 _ (c0 _ _)=true at h;rw [d4,d4,ad,ad] at h;simp only [j0,e1,d5,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d4,a6,d5] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a6] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp zb))))) h1
     . simp only [zb,ac,↓reduceIte,a6,d5] at h1
       cases zj:ble b.tt ls
       . simp only [zj,ac,↓reduceIte] at h1
         cases zc:ble (land a.tt b.tt) ls
         . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
         . simp only [zc,↓reduceIte] at h1;cases h1
       . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a6] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (R0 a.tt b.tt);exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using m) zi h3
 have zo:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   V1 ls v a e (e3 rem) f (lor (a8 e) (a8 f)) (lor (b3 e) (b3 f))=true ->
   (j0 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a8 e) (a8 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [j0,e1,d5,ao,ad];rcases h with h1 | h2
   . simp only [d4,a6,d5] at h1
     cases o:ble (lor a.tt b.tt) ls
     . simp only [o,ac,↓reduceIte,a6,d5] at h1;left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
     . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using m) h2
 have zp:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   V0 ls q v a e (e3 rem) f (lor (a8 e) (a8 f)) (lor (b3 e) (b3 f))=true ->
   (j0 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a8 e) (a8 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change c0 _ (c0 _ _)=true at h;rw [d4,d4,ad,ad] at h;simp only [j0,e1,d5,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d4,a6,d5] at h1
     cases zj:ble b.tt ls
     . simp only [zj,ac,↓reduceIte,a6,d5] at h1
       cases zc:ble (land a.tt b.tt) ls
       . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
       . simp only [zc,↓reduceIte] at h1;cases h1
     . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a6] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (R0 a.tt b.tt);exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using m) zi h3
 have zf:∀ rem e,
   ws=e.reverse++rem ->
   ls=0 ->
   Mh q v (e3 rem) e (a8 e) (b3 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a8 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a z0 ih =>
   intro e m zm h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [i0,e1,d5,ao,ad];rcases h with h1 | h2
   . left;have za:a8 e=lor (a8 e) (a8 []):=by change a8 e=a8 e|||0;simp
     have zl:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [za,zl] at h1;rw [za];exact ze a e z0 [] (by simpa using m) (Or.inl zm) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [reverse_cons,append_assoc] using m) zm h2
 have zk:∀ rem e,
   ws=e.reverse++rem ->
   Mi ls q v (e3 rem) e (a8 e) (b3 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a8 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a z0 ih =>
   intro e m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [i0,e1,d5,ao,ad];rcases h with h1 | h2
   . left;have za:a8 e=lor (a8 e) (a8 []):=by change a8 e=a8 e|||0;simp
     have zl:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d5] at h1
     by_cases zd:beq a.tt ls=true
     . simp only [zd,↓reduceIte] at h1;exact ze a e z0 [] (by simpa using m) (Or.inr (Nat.beq_eq.mp zd)) h1
     . simp only [zd,ac,↓reduceIte] at h1;rw [d5] at h1
       cases o:ble a.tt ls
       . simp only [o,ac,↓reduceIte] at h1;exact zu a e z0 [] (by simpa using m) (j _ _ o) h1
       . simp only [o,↓reduceIte] at h1;exact zt a e z0 [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [reverse_cons,append_assoc] using m) h2
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   Mj ls q v (e3 rem) e (a8 e) (b3 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a8 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a2 zh ih =>
   intro e m h;change c0 _ _=true at h;rw [d4,ad] at h;simp only [i0,e1,d5,ao,ad];rcases h with h1 | h2
   . left;have za:a8 e=lor (a8 e) (a8 []):=by change a8 e=a8 e|||0;simp
     have zl:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d5] at h1
     cases o:ble a2.tt ls
     . simp only [o,ac,↓reduceIte] at h1;exact zp a2 e zh [] (by simpa using m) (j _ _ o) h1
     . simp only [o,↓reduceIte] at h1;exact zo a2 e zh [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a2::e) (by simpa [reverse_cons,append_assoc] using m) h2
 intro h;rw [d5] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zf ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,ac,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z0 =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [d5] at h
    by_cases zd:beq a.tt ls=true
    . simp only [zd,↓reduceIte] at h;rw [d4,ad] at h;simp only [i0,e1,d5,ao,ad];rcases h with h1 | h2
      . left;exact ze a [] z0 [] rfl (Or.inr (Nat.beq_eq.mp zd)) h1
      . right;have zv:a8 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zw:b3 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zr:lor 0 a.s1=a8 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zv,<- zw] at h2;rw [zr];exact zn z0 [a] rfl h2
    . simp only [zd,ac,↓reduceIte] at h;exact zk (a::z0) [] rfl h
theorem Q0 (z1 m60 q m sz ls pz:ℕ) (v:ℕ->ℕ->List J->Bool) (ws:List J)
  (zz:(ws.map J.tt).Nodup)
  (r z0:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d7->ℕ->Bool)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (i8 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a8 e) (a8 f)) (g0 e f i) i false).any (fun s=>v s.ls s.pz s.ws)=true ->
   g8 ls a.tt b.tt (land a.tt b.tt)=true /\
   r a b (lor (a8 e) (a8 f)) (a8 i) (lor (b3 e) (b3 f)) (b3 i) e f (e3 i) (land a.tt b.tt)=true)
  (zs:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (i8 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a8 e) (a8 f)) (g0 e f i) i true).any (fun s=>v s.ls s.pz s.ws)=true ->
   g8 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z0 a b (lor (a8 e) (a8 f)) (a8 i) (lor (b3 e) (b3 f)) (b3 i) e f (e3 i) (lor a.tt b.tt)=true) :
  (i0 z1 m60 q true m sz ls pz ws ws [] 0).any (fun s=>v s.ls s.pz s.ws)=true ->
   B0 ls r z0 (e3 ws)=true:=by
 have o:∀ (x:J) (xs:List J),lor (a8 xs) x.s1=a8 (x::xs):=fun x xs=>by
  change a8 xs|||x.s1=x.s1|||a8 xs;exact Nat.or_comm _ _
 have z:∀ (x:J) (xs:List J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a8 e) (a8 f)) b.s1=lor (a8 e) (a8 (b::f)):=fun e f b=>by
  change (a8 e|||a8 f)|||b.s1=a8 e|||(b.s1|||a8 f);rw [Nat.or_assoc,Nat.or_comm (a8 f) b.s1]
 have t:∀ (e f:List J) (b:J),lor (lor (b3 e) (b3 f)) b.s0=lor (b3 e) (b3 (b::f)):=fun e f b=>by
  change (b3 e|||b3 f)|||b.s0=b3 e|||(b.s0|||b3 f);rw [Nat.or_assoc,Nat.or_comm (b3 f) b.s0]
 have j:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold B0;dsimp only
 have zm:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (j0 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a8 e) (a8 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   O6 r z0 a e (e3 rem) f (lor (a8 e) (a8 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;simp only [j0,e1,d5,ao,ad] at h
   change c0 (d9 (land a.tt b.tt) fun tt=>r a b (lor (a8 e) (a8 f)) (a8 i) (lor (b3 e) (b3 f)) (b3 i) e f (e3 i) tt)
    (c0 (d9 (lor a.tt b.tt) fun tt=>z0 a b (lor (a8 e) (a8 f)) (a8 i) (lor (b3 e) (b3 f)) (b3 i) e f (e3 i) tt) _)=true
   rw [d4,d4,a6,a6,ad,ad];rcases h with (h1 | h2) | h3
   . left;exact (zh a b e f i n h1).2
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using n) h3
 have xb:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls ->
   (j0 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a8 e) (a8 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   An ls r z0 a e (e3 rem) f (lor (a8 e) (a8 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg h;simp only [j0,e1,d5,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a6,d5];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m9 _ _ _ _).mp z2;have zo:land a.tt b.tt <= ls:=le_trans (Q7 a.tt b.tt) zg;have xa:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact h | omega
     simp only [Nat.beq_eq.mpr xa,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
   . left;simp only [d4,a6,d5];have ⟨z2,zb⟩:=zs a b e f i n h2
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       simp only [zk,j _ _ zd,↓reduceIte,ac,ad,a6,d5,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using n) l p zg h3
 have xc:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls ->
   (j0 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a8 e) (a8 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Am ls r z0 a e (e3 rem) f (lor (a8 e) (a8 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p h;simp only [j0,e1,d5,ao,ad] at h;change c0 _ (c0 _ _)=true;rw [d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a6,d5];have ⟨z2,zb⟩:=zh a b e f i n h1
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       have zp:ls < b.tt:=lt_of_lt_of_le zd (Bn a.tt b.tt);simp only [zk,j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a6,d5,zb,true_or,or_true]
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using n) l p h3
 have zw:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j0 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a8 e) (a8 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   V1 ls z0 a e (e3 rem) f (lor (a8 e) (a8 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j0,e1,d5,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(m9 _ _ _ _).mp (zh a b e f i n h1).1;have zo:land a.tt b.tt <= ls:=le_trans (Q7 a.tt b.tt) zg;rcases hpor' with h | h | h | h <;> first | exact l h | exact p h | exact za h | omega
   . left;simp only [d4,a6,d5];have ⟨z2,zb⟩:=zs a b e f i n h2;have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     simp only [j _ _ zd,↓reduceIte,ac,ad,a6,d5,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using n) l p zg (fun x hx=>zf x (by simp [hx])) h3
 have zx:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j0 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a8 e) (a8 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   V0 ls r z0 a e (e3 rem) f (lor (a8 e) (a8 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j0,e1,d5,ao,ad] at h;change c0 _ (c0 _ _)=true;rw [d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a6,d5];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     have zp:ls < b.tt:=lt_of_lt_of_le zd (Bn a.tt b.tt);simp only [j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a6,d5,zb,true_or,or_true]
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using n) l p (fun x hx=>zf x (by simp [hx])) h3
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a8 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mh r z0 (e3 rem) e (a8 e) (b3 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a u ih =>
   intro e n h;simp only [i0,e1,d5,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a8 e=lor (a8 e) (a8 []):=by change a8 e=a8 e|||0;simp
     have zt:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [zi] at h1;rw [zi,zt];exact zm a e u [] (by simpa using n) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [reverse_cons,append_assoc] using n) h2
 have zr:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0 ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a8 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mi ls r z0 (e3 rem) e (a8 e) (b3 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a u ih =>
   intro e n l h;simp only [i0,e1,d5,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a8 e=lor (a8 e) (a8 []):=by change a8 e=a8 e|||0;simp
     have zt:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [zi] at h1;rw [zi,zt];rw [d5]
     by_cases zl:beq a.tt ls=true
     . simp only [zl,↓reduceIte];exact zm a e u [] (by simpa using n) h1
     . simp only [zl,ac,↓reduceIte];have p:a.tt≠ls:=fun he=>zl (Nat.beq_eq.mpr he)
       cases zc:ble a.tt ls
       . simp only [zc,ac,↓reduceIte];exact xc a e u [] (by simpa using n) l p h1
       . simp only [zc,↓reduceIte];exact xb a e u [] (by simpa using n) l p (Nat.ble_eq.mp zc) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [reverse_cons,append_assoc] using n) l h2
 have zu:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0->(∀ x ∈ rem,x.tt≠ls) ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a8 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mj ls r z0 (e3 rem) e (a8 e) (b3 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zj ih =>
   intro e n l zf h;have zq:a2.tt≠ls:=zf a2 (by simp);have ze:∀ x ∈ zj,x.tt≠ls:=fun x hx=>zf x (by simp [hx]);simp only [i0,e1,d5,ao,ad] at h;change c0 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a8 e=lor (a8 e) (a8 []):=by change a8 e=a8 e|||0;simp
     have zt:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [zi] at h1;rw [zi,zt]
     cases zc:ble a2.tt ls
     . simp only [zc,ac,↓reduceIte];exact zx a2 e zj [] (by simpa using n) l zq ze h1
     . simp only [zc,↓reduceIte];exact zw a2 e zj [] (by simpa using n) l zq (Nat.ble_eq.mp zc) ze h1
   . right;rw [o] at h2;rw [o,z];exact ih (a2::e) (by simpa [reverse_cons,append_assoc] using n) l ze h2
 intro h;rw [d5]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zn ws [] rfl h
 . simp only [h0,ac,↓reduceIte];have l:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a u =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [d5]
    by_cases zl:beq a.tt ls=true
    . simp only [zl,↓reduceIte];rw [d4,ad];simp only [i0,e1,d5,ao,ad] at h;rcases h with h1 | h2
      . left;exact zm a [] u [] rfl h1
      . right;have xd:a8 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xe:b3 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zy:lor 0 a.s1=a8 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zv:a.tt ∉ u.map J.tt:=(List.nodup_cons.mp zz).1
        have ze:∀ x ∈ u,x.tt≠ls:=fun x hx he =>
         zv (List.mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp zl).symm⟩)
        rw [zy] at h2;rw [<- xd,<- xe];exact zu u [a] rfl l ze h2
    . simp only [zl,ac,↓reduceIte];exact zr (a::u) [] rfl l h
abbrev f1 (guard:ℕ) (isOr:Bool) (a b:J):J :=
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
noncomputable abbrev y5 (o m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j k h:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (lor (lor (a8 j) (a8 k)) (a8 h)) fun l =>
    d9 (lor l zs1) fun n =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     c0 (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 k (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pz0 (nw::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 k (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (beq n m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 k (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pza (nw::a::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 k (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (C5 m60 zs0 zs1 za0 a j k (e3 h))) (v4 m60 l zs0 za0 a.s0 a.a0)) (beq (land pza e) e)) (beq (lor n a.s1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 k (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pzb (nw::b::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 k (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (C5 m60 zs0 zs1 za0 b j k (e3 h))) (v4 m60 l zs0 za0 b.s0 b.a0)) (beq (land pzb e) e)) (beq (lor n b.s1) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 k (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pzab (nw::a::b::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 k (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pzab (nw::a::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (beq (land pzab e) e)) (beq (lor (b3 ws) zs0) m60)) (beq (lor (b3 ws) zs1) m60)))))
   (beq (land pz0 e) e)
noncomputable abbrev y4 (n m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j l h:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (land zlo zs1) fun zs0 =>
    d9 (lor (lor (lor (b3 j) (b3 l)) (b3 h)) zs0) fun base0 =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     c0 (d9 (lor (lor (a8 j) (a8 l)) (a8 h)) fun k=>Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 l (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pz0 (nw::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 l (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 n tt ws) f)) (J5 m60 zs0 zs1 za0 j l (e3 h))) (c0 (beq (lor k zs0) m60) (beq (lor k za0) m60))) (beq (lor k zs1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 l (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pza (nw::a::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 l (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 n tt ws) f)) (beq (land pza e) e)) (beq (lor base0 a.s0) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 l (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pzb (nw::b::r)) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 l (e8 (e3 h)) fun m=>d6 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 n tt ws) f)) (beq (land pzb e) e)) (beq (lor base0 b.s0) m60))))
   (beq (land pz0 e) e)
noncomputable abbrev y6 (p m60 e l sz pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (n o j:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (lor (lor (lor (a8 n) (a8 o)) (a8 j)) zs1) fun i =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->List J->Bool):Bool :=
      Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g1 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 o (e8 (e3 j)) fun m=>d6 n m fun r=>k nw r) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d6 o (e8 (e3 j)) fun m=>d6 n m fun r=>k nw r) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 p tt ws) f)
     c0 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (beq i m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e)) (beq (lor i a.s1) m60))
     (c0 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e)) (beq (lor i b.s1) m60))
      (d9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Bool.rec (motive:=fun _=>Bool) (h tt pzab (nw::a::b::r)) (Bool.rec (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (q2 m60 (nw::a::b::r))) (beq (Nat.succ (Nat.succ sz)) l)) (beq (land pzab e) e)))))
   (beq (land pz0 e) e)
theorem Vh (o m60 f e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (zc:Nat.succ sz=e) :
  G4 o m60 f (shiftRight f 5) (b3 ws) ls pz m ws (e3 ws)=true ->
   (i0 o m60 f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have x:ble sz e=true:=Nat.ble_eq.mpr (by omega);have v:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z1:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have z0:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zc;have z:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have t:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g8 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y5 o m60 f pz m ws n a b j k i=true ->
   (i8 o m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a8 j) (a8 k)) (g0 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i q l h
  cases n <;> (
   simp only [y5,ac,↓reduceIte] at l h;rw [a6] at h;obtain ⟨zd,h⟩:=f5 h;rw [a6,a6,a6,a6,a6,d4,d4,d4,ad,ad,ad] at h;unfold i8
   simp only [ac,↓reduceIte,l,zd,ag,y,x,v,z1,z0,z,
    ah,ai,aj,ak,al,an,
    k0,ao,j7,j8,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f5 h1;obtain ⟨hf,h1⟩:=f5 h1;simp only [k0] at hb;rw [a6,a6] at h1
     (first | unfold g1 at h1 | unfold g2 at h1)
     simp only [a6,j2,i4] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f5 h2;simp only [k0] at hb;rw [a6] at h2;obtain ⟨zb,h2⟩:=f5 h2;rw [a6,a6] at h2;obtain ⟨r,h2⟩:=f5 h2;simp only [k0] at r;obtain ⟨p,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2
     (first | unfold g1 at h2 | unfold g2 at h2);simp only [a6,j2,i4] at h2
     simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad]
     first
     | (have hd:=x7 m60 (f1 f false a b) a j k (e3 i);simp only [f1,ac,↓reduceIte,i4] at hd;rw [hd] at p)
     | (have hd:=x7 m60 (f1 f true a b) a j k (e3 i);simp only [f1,ac,↓reduceIte,i4] at hd;rw [hd] at p)
     left;left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨zb,hb⟩,r⟩,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f5 h3;simp only [k0] at hb;rw [a6] at h3;obtain ⟨za,h3⟩:=f5 h3;rw [a6,a6] at h3;obtain ⟨r,h3⟩:=f5 h3;simp only [k0] at r;obtain ⟨p,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3
     (first | unfold g1 at h3 | unfold g2 at h3);simp only [a6,j2,i4] at h3
     simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad]
     first
     | (have hd:=x7 m60 (f1 f false a b) b j k (e3 i);simp only [f1,ac,↓reduceIte,i4] at hd;rw [hd] at p)
     | (have hd:=x7 m60 (f1 f true a b) b j k (e3 i);simp only [f1,ac,↓reduceIte,i4] at hd;rw [hd] at p)
     left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨za,hb⟩,r⟩,ae.mpr ⟨p,h3⟩⟩
   . obtain ⟨_,h4⟩:=f5 h4;rw [a6] at h4;obtain ⟨z2,h4⟩:=f5 h4;rw [a6] at h4;obtain ⟨u,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4;rw [a6] at h4;(first | unfold g1 at h4 | unfold g2 at h4);simp only [a6,j2,i4] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad]
     first
     | (have hc:=(I8 (f1 f false a b) a b j k i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     | (have hc:=(I8 (f1 f true a b) a b j k i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     right;exact ae.mpr ⟨u,ae.mpr ⟨z2,h4⟩⟩)
 unfold G4
 exact R3 o m60 f e sz ls pz m ws _ _
  (fun a b j k i q l h=>t false a b j k i q l (by simpa only [y5,a6,ac,↓reduceIte] using h))
  (fun a b j k i q l h=>t true a b j k i q l (by simpa only [y5,a6,↓reduceIte] using h))
theorem Vg (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) :
  G3 o m60 f (shiftRight f 5) ls pz m ws (e3 ws)=true ->
   (i0 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have x:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have v:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z0:beq e e=true:=Nat.beq_eq.mpr rfl;have z:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g8 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y4 o m60 f pz m ws n a b j k i=true ->
   (i8 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a8 j) (a8 k)) (g0 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [y4,ac,↓reduceIte] at l h;rw [a6] at h;obtain ⟨za,h⟩:=f5 h;rw [a6,a6,a6,a6,a6,d4,d4,ad,ad] at h;unfold i8
   simp only [ac,↓reduceIte,l,za,ag,y,x,v,z0,z,
    ah,ai,aj,ak,al,an,
    k0,ao,List.any_nil,j7,j8,ad]
   rcases h with h1 | h2 | h3
   . rw [a6] at h1;obtain ⟨hb,h1⟩:=f5 h1;simp only [k0] at hb;rw [a6] at h1;obtain ⟨t,h1⟩:=f5 h1;simp only [k0] at t;obtain ⟨u,h1⟩:=f5 h1;obtain ⟨hf,h1⟩:=f5 h1
     (first | unfold g1 at h1 | unfold g2 at h1);simp only [a6,j2,i4] at h1
     simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j7,j8,ad,Bool.or_false]
     first
     | (have hd:=J1 m60 (f1 f false a b) j k (e3 i);simp only [f1,ac,↓reduceIte,i4] at hd;rw [hd] at u)
     | (have hd:=J1 m60 (f1 f true a b) j k (e3 i);simp only [f1,ac,↓reduceIte,i4] at hd;rw [hd] at u)
     rw [d4] at t;left;left;exact ae.mpr ⟨ae.mpr ⟨hb,t⟩,ae.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f5 h2;rw [a6] at h2;obtain ⟨z2,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2;rw [a6] at h2;(first | unfold g1 at h2 | unfold g2 at h2);simp only [a6,j2,i4] at h2;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j7,j8,ad,Bool.or_false]
     first
     | (have hc:=(x9 (f1 f false a b) a j k i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x9 (f1 f true a b) a j k i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact ae.mpr ⟨z2,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f5 h3;rw [a6] at h3;obtain ⟨z1,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3;rw [a6] at h3;(first | unfold g1 at h3 | unfold g2 at h3);simp only [a6,j2,i4] at h3;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j7,j8,ad,Bool.or_false]
     first
     | (have hc:=(x9 (f1 f false a b) b j k i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x9 (f1 f true a b) b j k i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [hc] at p)
     right;exact ae.mpr ⟨z1,ae.mpr ⟨p,h3⟩⟩)
 unfold G3
 exact R3 o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [y4,a6,ac,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [y4,a6,↓reduceIte] using h))
theorem Vi (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (hsz:Nat.succ sz < e) :
  G5 o m60 i (shiftRight i 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) m ws (e3 ws)=true ->
   (i0 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have u:ble sz e=true:=Nat.ble_eq.mpr (by omega);have t:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   g8 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y6 o m60 i e sz pz m ws n a b k l f=true ->
   (i8 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (a8 k) (a8 l)) (g0 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [y6,ac,↓reduceIte] at j h;rw [a6] at h;obtain ⟨z1,h⟩:=f5 h;rw [a6,a6,a6,a6,d4,d4,d4,ad,ad,ad] at h;unfold i8
   simp only [ac,↓reduceIte,j,z1,ag,v,u,t,y,x,
    ah,ai,aj,ak,al,an,
    k0,ao,j7,j8,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f5 h1;obtain ⟨hf,h1⟩:=f5 h1;simp only [k0] at hb;rw [a6,a6] at h1;(first | unfold g1 at h1 | unfold g2 at h1);simp only [a6,j2,i4] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f5 h2;simp only [k0] at hb;rw [a6] at h2;obtain ⟨z0,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2;rw [a6,a6] at h2;(first | unfold g1 at h2 | unfold g2 at h2);simp only [a6,j2,i4] at h2;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;left;right;exact ae.mpr ⟨ae.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f5 h3;simp only [k0] at hb;rw [a6] at h3;obtain ⟨z,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3;rw [a6,a6] at h3;(first | unfold g1 at h3 | unfold g2 at h3);simp only [a6,j2,i4] at h3;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;right;exact ae.mpr ⟨ae.mpr ⟨z,hb⟩,h3⟩
   . rw [a6] at h4;obtain ⟨r,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4;rw [a6,a6] at h4;(first | unfold g1 at h4 | unfold g2 at h4);simp only [a6,j2,i4] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];right;rw [af];refine ⟨r,?_⟩
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f5 h4;exact ae.mpr ⟨z2,h4⟩)
 unfold G5
 exact R3 o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [y6,a6,ac,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [y6,a6,↓reduceIte] using h))
theorem Uv (i target m m60 f k2:ℕ) (p:Bool×f4) :
  i5 i target m m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (s7 target p.2.ws||(k7 i m60 f (Nat.succ (Nat.succ k2)) p).any
    (fun q=>i5 i target m m60 f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold i5 k7;simp only [s,ac,↓reduceIte,ah,ak,J3];unfold K4;simp only [a6,d4,K6,l7,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f5 e;obtain ⟨o,e⟩:=f5 e;simp only [o,↓reduceIte,List.any_map,Function.comp_def]
     cases n:beq (f7 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [n] at e
       have x:f7 p.2.ws <= Nat.succ (Nat.succ (Nat.succ k2)):=by
        have h1:=Nat.ble_eq.mp r
        have hne:f7 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at n;cases n
        omega
       rw [Ca i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f7 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [Nat.beq_eq.mp n];rw [J4 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i5 k7;simp only [s,↓reduceIte,ag,al,J3];unfold K7;simp only [a6,d4,K6,Cr,l7,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f5 e;have hle_all:f7 p.2.ws <= Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=Nat.ble_eq.mp r
     cases j:beq (f7 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [j] at e;simp only [j,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad]
       have hneT:f7 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at j;cases j
       cases l:beq (f7 p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2)))
       . rw [l] at e
         have hne0:f7 p.2.ws≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at l;cases l
         cases k:beq (Nat.succ (f7 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2)))
         . rw [k] at e;rw [ad] at e
           have hne1:Nat.succ (f7 p.2.ws)≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at k;cases k
           have v:Nat.succ (f7 p.2.ws) < Nat.succ (Nat.succ (Nat.succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Vi i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f7 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact R4 i m60 f (b7 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [ad] at e;have t:Nat.succ (f7 p.2.ws)=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp k;rcases e with hb | hu
           . left;exact Vh i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f7 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [l7] using hb)
           . right;exact R4 i m60 f (b7 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [ad] at e;have u:f7 p.2.ws=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp l;rcases e with hb | hu
         . left;rw [u];exact Vg i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (Nat.succ (f7 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))):=by
            cases y:ble (Nat.succ (f7 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp y;omega
           exact R4 i m60 f (b7 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f7 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=f5 e;simp only [j,o,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp j];rw [J4 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem P7 (f target i m60 e k2:ℕ) (ps:List (Bool×f4))
  (k:ps.all (fun p=>!s7 target p.2.ws)=true)
  (j:(ps.flatMap (k7 f m60 e (Nat.succ (Nat.succ k2)))).all
   (fun q=>!i5 f target i m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i5 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [all_eq_true] at k j ⊢;intro p hp;have hg:s7 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:i5 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Uv f target i m60 e k2 p h;rw [hg,al,any_eq_true] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (k7 f m60 e (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
theorem t7 (h target f m60 e k2:ℕ) (rs:List f4)
  (j:rs.all (fun s=>!s7 target s.ws)=true)
  (i:(rs.flatMap (fun s=>k7 h m60 e (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!i5 h target f m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i5 h target f m60 e (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=P7 h target f m60 e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def e7 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def t6 (m60 e f k:ℕ) (l:List J):Bool :=
 !l.isEmpty&&ble l.length (k+1) &&
 beq (land (Nat.sub f (e7 l)) e) e &&
 beq (b7 (!beq l.length (k+1)) l) m60 &&
 (if beq l.length k then q2 m60 l else true)
end FastEval
section Soundness
def G0 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b6 x l <= 1/\(b6 x l=1->P l)
structure d0 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q5 pairs w.tt
 hhi:w.hi=q4 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:G0 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:G0 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m4 lanes.length^^^w.c
lemma p5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) :
  G0 w.c lanes.length (fun l=>e9 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q9 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,p8];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=S6 i f;refine ⟨h1,fun he=>(r8 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma l5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,testBit_xor,p7,p6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,testBit_xor,p7,p6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma t8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,testBit_xor,ap,testBit_xor,p7,p6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Tv {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply ar;intro r;simp only [aq,testBit_xor,ap]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Vv {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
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
  d0 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m4 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Vr]
 . rw [ha.hhi,hb.hhi,Vp]
 . refine ⟨q9 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [p8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=S6 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q6];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r7 ha.hb.1,fun l hl=>?_⟩;rw [t9];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=K5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q6,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Wp {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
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
  d0 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m4 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [r0,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Wn]
 . rw [ha.hhi,hb.hhi,Vx]
 . refine ⟨r7 ha.ha.1,fun l hl=>?_⟩;rw [t9];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=K5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r0,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q9 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [p8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=S6 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r0];rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,y1 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,y1 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Vw {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d0 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d0 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ar;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [ap,testBit_xor] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Vs (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,Vq (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply ar;intro r;simp only [testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply ar;intro r;simp only [ap,testBit_xor,au,p7,p6]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply ar;intro r;simp only [testBit_xor]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [F4 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [F4 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Ui {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} {pz:ℕ}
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
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Cd (Bu _) (p5 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Cd (Bu _) (p5 hb).1;have v:a.c < 64^lanes.length:=(p5 ha).1;have hbc_lt:b.c < 64^lanes.length:=(p5 hb).1
 have j:=P8 lanes.length pz (a.c&&&b.c) m (r7 v) (fun l hl=>by
  rw [t9];have:=u l hl;have:=((p5 ha).2 l hl).1;have:=((p5 hb).2 l hl).1;have:=(K5 (by omega:b6 a.c l <= 1) (by omega:b6 b.c l <= 1)).1;omega)
 cases q <;> simp only [↓reduceIte,ac,i2,g7]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=q9 (r7 ha.ha.1) (r7 hb.ha.1);have k:zc < 64^lanes.length:=q9 (q9 ha.ha.1 hb.ha.1) (r7 ha.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Tx h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,K0,I7 _ _ hl,p8]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,K0,I7 _ _ hl,p8]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,p8]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,p8]
    simpa [d,zc,p8,t9,s,r,y,x] using t
   have i:=k9 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k9 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Bm lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=q9 (r7 ha.hb.1) (r7 hb.hb.1);have k:zc < 64^lanes.length:=q9 (r7 ha.ha.1) (q9 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Ue h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,K0,I7 _ _ hl,p8]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,K0,I7 _ _ hl,p8]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,p8]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,p8]
    simpa [d,zc,p8,t9,s,r,y,x] using t
   have i:=k9 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k9 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Bm lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Sc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b6 (a.c&&&b.c) l <= b6 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,ac,t9,p8]
 . exact Sr h1 h2 h3 h4
 . exact Tc h1 h2 h3 h4
lemma Vm (M p q a b z:ℕ) (hz:z ∈ e4 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e4,mem_filter,mem_insert,mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Vu (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f0 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f0,mem_filter,mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma D0 (M p q a b z:ℕ) (hz:z ∈ e4 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e4,mem_filter,mem_insert,mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Vc (M p q a b z:ℕ) (hz:z ∈ e4 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e4,mem_filter,mem_insert,mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma C4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (i:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e4 M) (f0 M) target nu zs (ws.map J.tt).toFinset) :
  b7 true ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [l3,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,any_eq_true];have e:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=Rt (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (Vm M pairs[r].1 pairs[r].2) (Vu M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l6 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e1 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s1.testBit r=true at f;rw [l6 (i w hw)] at f;simp [hr] at f
lemma Q3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e4 M) (f0 M) target 0 zs (ws.map J.tt).toFinset) :
  b7 false ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [l3,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,any_eq_true];have i:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Ru (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (D0 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l5 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at e;rw [l5 (f w hw)] at e;simp [hr] at e
lemma A7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e4 M) (f0 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  b7 false ws=2^pairs.length - 1:=by
 have e:=m8 h;rw [toFinset_card_of_nodup m,List.length_map,hc] at e;have i:zs.length=k:=by omega
 apply ar;intro r;rw [l3,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,any_eq_true];have l:=hp _ (List.getElem_mem hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Q2 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (D0 M pairs[r].1 pairs[r].2) h (by rw [toFinset_card_of_nodup m,List.length_map,hc,i])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l5 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e1 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at f;rw [l5 (j w hw)] at f;simp [hr] at f
theorem P4 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i1 (e4 M) (f0 M) target nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ mem_union_right _ hm);have l:=m8 t;rw [card_insert_of_notMem q] at l;have hs':s=insert a (insert b e):=by rw [hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw [hs'] at hc;simp only [length_cons] at hc;rcases m with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=Finset.card_insert_le b e;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc;have:=Finset.card_insert_le a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw [card_insert_of_notMem q];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=Q2 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (D0 M pairs[r].1 pairs[r].2) t k
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases D0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at m;obtain ⟨j,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw [hs',card_insert_of_notMem (by simp [zl,j]),card_insert_of_notMem p]
      have k:(insert z e).card=zs.length:=by
       rw [card_insert_of_notMem q];simp only [length_cons] at hc;omega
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
            . subst v;rcases D0 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases Vc M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [v,hw],z1⟩
        . have i:R' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',i.trans (fun u hu=>hs' ▸ by simp [hu]),f.trans (fun u hu=>hs' ▸ by simp [hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ mem_union_right _ hm);have l:=m8 t;rw [card_insert_of_notMem q] at l;have hs':s=insert a e:=by rw [hs];ext x;simp
    have j:a ∉ e:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [length_cons] at hc;omega
    have zk:s.card=e.card+1:=by rw [hs',card_insert_of_notMem j]
    have k:(insert z e).card=zs.length+1:=by
     rw [card_insert_of_notMem q];simp only [length_cons] at hc;omega
    have zi:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have o:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=Q2 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (D0 M pairs[r].1 pairs[r].2) t k
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩;rw [zi,testBit_xor,testBit_xor,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma Bh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List J) (h:∀ w ∈ ws,d0 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  q2 (2^pairs.length - 1) ws=true:=by
 rw [R8,af]
 set m60:=2^pairs.length - 1
 set once:=m60^^^f6 ws
 have y:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z0:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have l:=e.2;rw [l5 (h w hw)] at l
  split_ifs at l with hr
  rw [af,Bool.not_eq_true'] at l;have j:w.s1.testBit r=true:=by rw [l6 (h w hw)];simp [hr,l.1,l.2]
  have k:(f6 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,testBit_xor,au,hr,decide_true] at ho
   cases hd:(f6 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=J0 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=J0 ws r k w hw w' hw' j hw'_s1;rw [<- p,l.1] at f;cases f
 have x:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z0:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have m:=e.2;rw [t8 (h w hw)] at m
  split_ifs at m with hr
  rw [af,Bool.not_eq_true'] at m;have j:w.s1.testBit r=true:=by rw [l6 (h w hw)];simp [hr,m.1,m.2]
  have k:(f6 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,testBit_xor,au,hr,decide_true] at ho
   cases hd:(f6 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=J0 ws r k w hw w' hw' j hw'_s1;rw [<- p,m.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=J0 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw [all_eq_true];intro w hw;unfold D5;rw [ad]
   by_cases h1:land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp q (y w hw h1) (x w hw h2)
 . rw [beq_eq];apply ar;intro r;rw [Tg,au]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,any_eq_true];rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_left.mp q hu (x w hw o))
       unfold w6;simp only [s,↓reduceIte]
       by_cases t:beq (land once w.s0) 0=true
       . simp only [t,↓reduceIte];rw [l6 (h w hw)];simp [hr,f,i]
       . simp only [t,ac,↓reduceIte];rw [l5 (h w hw)];simp [hr,f,i]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w6;simp only [t,↓reduceIte]
       by_cases s:beq (land once w.a0) 0=true
       . simp only [s,↓reduceIte];rw [l6 (h w hw)];simp [hr,f,i]
       . simp only [s,ac,↓reduceIte];rw [t8 (h w hw)];simp [hr,f,i]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(w6 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=List.any_eq_true.mp ha;unfold w6 at n
       split_ifs at n
       . rw [l6 (h w hw)] at n;simp [hr] at n
       . rw [t8 (h w hw)] at n;simp [hr] at n
       . rw [l5 (h w hw)] at n;simp [hr] at n
lemma P9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (l:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i1 (e4 M) (f0 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  q2 (2^pairs.length - 1) ws=true:=by
 have f:=m8 h;rw [toFinset_card_of_nodup l,List.length_map,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=A7 hp l j h (Nat.le_refl _) (by omega);refine Bh ws j (ws.map J.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [l3,au] at i;simp only [hr,decide_true,any_eq_true] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [l5 (j w hw)] at e;simp only [hr,↓reduceDIte,af,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    P4 hp zs nu (ws.map J.tt).toFinset h (by rw [toFinset_card_of_nodup l,List.length_map,hc,o])
   exact Bh ws j R S hR hS m p
lemma Th {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:J} {r:List J} (z:((nw::r).map J.tt).Nodup)
  (q:∀ w ∈ nw::r,d0 M pairs lanes w)
  (h:i1 (e4 M) (f0 M) target nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (beq (lor (b7 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (b7 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=m8 h;rw [toFinset_card_of_nodup z,List.length_map,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=A7 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [l3,au] at p;simp only [hi,decide_true,any_eq_true] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [l5 (q w hw)] at n;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at n;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact P4 hp zs nu _ h (by rw [toFinset_card_of_nodup z,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length <= i->(b7 true r).testBit i=false:=fun i hi=>by
  rw [l3];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l6 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [ad,beq_eq,beq_eq]
 by_cases t:nw.tt ∈ R
 . left;apply ar;intro i;rw [g7,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [l5 e];simp [hi,m,l]
       . left;rw [l3,any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp z0 t)
       . left;rw [l3,any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [l5 e];simp [hi]
 . right;apply ar;intro i;rw [g7,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [l3,any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [t8 e];simp [hi,m,l]
       . left;rw [l3,any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [t8 e];simp [hi]
lemma Bw {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:J} {r:List J} (z1:((nw::kw::r).map J.tt).Nodup)
  (t:∀ w ∈ nw::kw::r,d0 M pairs lanes w)
  (h:i1 (e4 M) (f0 M) target nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  v4 (2^pairs.length - 1) (b7 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=m8 h;rw [toFinset_card_of_nodup z1,List.length_map,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=A7 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [l3,au] at v;simp only [hi,decide_true,any_eq_true] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [l5 (t w hw)] at m;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at m;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact P4 hp zs nu _ h (by rw [toFinset_card_of_nodup z1,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length <= i->(b7 true r).testBit i=false:=fun i hi=>by
  rw [l3];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l6 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (b7 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply ar;intro i;rw [g7,g7,aq,aq,au]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,ad];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte,ac];rw [l5 e];simp [hi,p,o]
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte,ac];rw [l5 f];simp [hi,p,o]
        . left;left;rw [l3,any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l6 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,ac];rw [t8 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,ac];rw [t8 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [l3,any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l6 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (Nat.le_of_not_lt hi),al]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,ac]
    . rw [t8 e,t8 f];simp [hi]
    . rw [t8 e,l5 f];simp [hi]
    . rw [l5 e,t8 f];simp [hi]
    . rw [l5 e,l5 f];simp [hi]
 unfold v4;simp only [a6,d4,ad,beq_eq]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>Finset.disjoint_left.mp l z) (by simp) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>Finset.disjoint_left.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma Q4 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (k:(ws.map J.tt).Nodup)
  (h:i1 (e4 M) (f0 M) target nb.toNat zs (ws.map J.tt).toFinset) (t:zs.length <= 1) :
  t4 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=I9 k h;simp [t4,d4,ha]
 | cons z zs =>
  have q:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [length_cons] at t;omega);subst q
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,v,rfl,hz⟩,j,hs,rfl⟩,f⟩ |
            ⟨o,⟨A,e,⟨a,rfl,hz⟩,j,hs,rfl⟩,f⟩⟩
  . change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ mem_union_right _ hm)
    have n:e=∅:=by
     have hc:=congrArg Finset.card f;rw [card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have p:ws.length=2:=by
     rw [<- List.length_map J.tt,<- toFinset_card_of_nodup k,hs',Finset.card_pair v]
    match ws,p,hs' with
    | [x,y],_,hs' =>
     have i:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have r:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      simp only [mem_insert,mem_singleton] at hx hy;have s:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp k).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) s | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [e4,mem_filter,mem_insert,mem_singleton] at hz;rcases r with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [t4,d4,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [t4,d4,ad,beq_eq,i2];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [t4,d4,ad,beq_eq,g7];right;rw [h1,h2,Nat.or_comm,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ mem_union_right _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=I9 k hs';simp only [f0,mem_filter,mem_singleton] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [t4,d4,hx,u]
lemma Bp {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (xd:(ws.map J.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:target≠0) (xa:target≠M)
  (h:i1 (e4 M) (f0 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length <= 2) :
  w7 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,aq,testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length <= 1
 . have zu:=Q4 xd h h1
   cases ws with
   | nil=>simp [t4] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [w7,t4] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [t4,d4,ad,beq_eq] at zu;simp only [w7,a6,d4,ad,beq_eq];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [t4] at zu
 . have zw:zs.length=2:=by omega
   have zc:=m8 h;rw [toFinset_card_of_nodup xd,List.length_map,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have xv:∃ isU1 isU2 s1 e6,
      isU1.toNat+isU2.toNat <= nb.toNat /\
      p9 (e4 M) (f0 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      p9 (e4 M) (f0 M) isU2 s1 z2 e6/\e6={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨e6,⟨zh,zb⟩ | ⟨xu,zh,zb⟩⟩⟩ | ⟨xw,hs1,⟨e6,⟨zh,zb⟩ | ⟨xu,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,e6,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,e6,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,e6,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,e6,by cases nb <;> simp at xw xu,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,e6,zf,⟨A1,rest1,s,xk,hs0,rfl⟩,⟨A2,zp,o,xj,hs1,rfl⟩,zb⟩:=xv;have xr:z2 ∉ zp:=fun hm=>xj (hs1 ▸ mem_union_right _ hm)
    have xt:zp=∅:=by
     have hc:=congrArg Finset.card zb;rw [card_insert_of_notMem xr,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xt;have hz2g:z2=target:=Finset.singleton_injective (by simpa using zb);subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have zj:z1 ∉ rest1:=fun hm=>xk (hs0 ▸ mem_union_right _ hm)
    have zz:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
     . rcases s with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,zc,zz with
    | [x],_,_ =>
     have zm:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,zy,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=zm ▸ mem_union_left _ (by simp);have hb:b ∈ ({x.tt}:Finset ℕ):=zm ▸ mem_union_left _ (by simp);simp only [mem_singleton] at ha hb;exact zy (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,za⟩;have xs:x.tt=a:=(Finset.mem_singleton.mp (zm ▸ mem_union_left _ (by simp))).symm;have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
      have zt:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=zm ▸ mem_union_right _ hu;simpa [xs] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,z,rfl,l⟩;have zq:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 zt;have hu:u=z1\/u=a:=by simpa using zq (by simp)
       have hv:v=z1\/v=a:=by simpa using zq (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have z0:=j a (xs ▸ zr x (by simp));simp only [e4,mem_filter,mem_insert,mem_singleton] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
      rw [<- xh] at hu;simpa only [mem_insert,mem_singleton] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      have xf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (mem_union_left _ (by simp));have hb:=i b (mem_union_left _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl zy | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have zl:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [e4,mem_filter,mem_insert,mem_singleton] at za;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zi⟩:=ze;simp only [e4,mem_filter,mem_insert,mem_singleton] at l
       have zg:target=z1&&&w\/target=z1|||w:=by
        rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply ar;intro r;simp only [ap,aq];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [w7,a6,d4,ad,beq_eq,i2,g7];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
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
        simp only [w7,a6,d4,ad,beq_eq,i2,g7,q8];rcases zl with he | he
        . right;right;right;right;left;exact he.symm.trans zk
        . right;right;right;right;right;left;exact he.symm.trans zk
     | true =>
      cases nb with
      | false=>simp at zf
      | true =>
       cases isU2 with
       | true=>simp at zf
       | false =>
        rcases s with ⟨a,rfl,za⟩;rcases o with ⟨u,v,z,rfl,l⟩;have xp:a=x.tt\/a=y.tt:=i a (mem_union_left _ (by simp));have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
        have zd:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
        have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zd with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zi⟩:=ze;simp only [e4,mem_filter,mem_insert,mem_singleton] at l
        have zg:target=z1&&&w\/target=z1|||w:=by
         rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [w7,a6,d4,ad,beq_eq,i2,g7,q8];rcases xp with rfl | rfl <;> rcases hw with rfl | rfl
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
      rw [<- xg,card_insert_of_notMem (by simp [zv.1,zv.2.1]),
        card_insert_of_notMem (by simp [zv.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩
      have zn:rest1.card <= 1:=by
       cases isU2
       . rcases o with ⟨u,v,z,rfl,_⟩;have xm:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
         rw [card_insert_of_notMem zj] at xm;omega
       . rcases o with ⟨u,rfl,_⟩;have xn:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [card_insert_of_notMem zj] at xn;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have xn:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [card_insert_of_notMem zj] at xn;have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zn:rest1.card=1:=by
        have xm:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
        rw [card_insert_of_notMem zj] at xm;omega
       obtain ⟨c,xl⟩:=Finset.card_eq_one.mp zn;subst xl
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [mem_insert,mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have zx:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [xg];ext q;simp only [mem_union,mem_insert,mem_singleton];tauto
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
        simp only [mem_insert,mem_singleton] at ha hb hc'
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
       simp only [e4,mem_filter,mem_insert,mem_singleton] at za l
       have zg:target=z1&&&c\/target=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [w7,a6,d4,ad,beq_eq,i2,g7]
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
    | _::_::_::_::_,hc,_=>simp only [length_cons] at hc;omega
def f9 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>b6 w.c l).sum
lemma Sj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d0 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  f9 ws l <= ((ws.map J.tt).toFinset.filter (fun t=>e9 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [f9]
 | cons w e ih =>
  have hnd':=List.nodup_cons.mp k;have f:=i w (by simp);have h:∀ x ∈ e,d0 M pairs lanes x:=fun x hx=>i x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(p5 f).2 l hl;simp only [f9,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>e9 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:e9 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,card_insert_of_notMem j];unfold f9 at iht;omega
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
   l4 (e4 M_l) (f0 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,i7 M_l av (w.tt&&&M_l)) /\
   b6 pz l+lb_l+f9 ws l=32+u+k
lemma Ss {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J}
  (h:q0 avM_fn lanes k nu2 pz ws) (hle:nu1 <= nu2) :
  q0 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma F1 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j1 (e4 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (z1:(ws.map J.tt).Nodup) (x:∀ w ∈ ws,d0 M pairs lanes w)
  (j:q0 avM_fn lanes k nu pz ws)
  (z:i1 (e4 M) (f0 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length <= k) :
  pz&&&f8 lanes.length=f8 lanes.length:=by
 rw [x8 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,i7 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=Ax e o n zs nu (ws.map J.tt).toFinset av z i;have f:=Bv q v
 have hge_lb:(lanes.getD l (0,0)).2 <= u+m:=by
  by_contra hlt
  exact z0 (F7 f (by omega) y)
 have hfc:=Sj z1 x hl;omega
lemma Sf {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List J} {a b:J} :
  ∀ (l1 acc:List J) (accCut:ℕ) (e:List J) (c:f4),
   (c ∈ i8 j m60 i d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor accCut (b7 d l1)) (g0 k (l1.reverse++acc) e) e false \/
    c ∈ i8 j m60 i d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor accCut (b7 d l1)) (g0 k (l1.reverse++acc) e) e true) ->
   c ∈ j0 j m60 i d f sz ls pz ws a (e1 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,j0,mem_append,List.reverse_nil,y8,g7,Nat.or_zero] at hc ⊢;rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,j0,mem_append];right;apply ih (y::acc) (lor accCut (e1 d y)) e c;simpa [reverse_cons,append_assoc,m5,g7,Nat.or_assoc] using hc
lemma Sg {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (l1 e:List J) (c:f4),
   (c ∈ i8 i m60 h d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor (lor accCut (b7 d l0)) (b7 d l1)) (g0 (l0.reverse++acc) l1.reverse e) e false \/
    c ∈ i8 i m60 h d f sz ls pz ws a b (e1 d a) (e1 d b)
      (lor (lor accCut (b7 d l0)) (b7 d l1)) (g0 (l0.reverse++acc) l1.reverse e) e true) ->
   c ∈ i0 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [List.nil_append,i0,mem_append,List.reverse_nil,y8,g7,Nat.or_zero] at hc ⊢;left;exact Sf l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [List.cons_append,i0,mem_append];right;apply ih (y::acc) (lor accCut (e1 d y)) l1 e c;simpa [reverse_cons,append_assoc,m5,g7,Nat.or_assoc] using hc
lemma Tm {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (e:List J) (c:f4),
   c ∈ C8 i m60 h f sz ls pz ws a (lor accCut (b7 false l0)) ((l0.reverse++acc).reverse++e) e ->
   c ∈ t5 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,t5,mem_append,List.reverse_nil,y8,g7,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,t5,mem_append];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [reverse_cons,append_assoc,m5,e1,g7,Nat.or_assoc] using hc
lemma Ce {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):f9 l1 l=f9 l2 l :=
 (hp.map _).sum_eq
lemma Rs {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (n:Bool)
  (m:d0 M pairs lanes a) (o:d0 M pairs lanes b)
  (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt)
  (za:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b))
  (zl:nw.tt ∈ e4 M a.tt b.tt)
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
  . exact q9 (q9 m.ha.1 o.ha.1) (r7 m.hb.1)
  . exact q9 (r7 m.ha.1) (q9 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,b6 nw.c l <= 1:=by
  intro l hl;rw [za];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,ac,t9,p8]
  . exact Tr h1 h2 h3 h4
  . exact Tw h1 h2 h3 h4
 have zd:∀ l < lanes.length,b6 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw [t9];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (K5 h1 h2).1
 have zi:=P8 lanes.length pz (a.c&&&b.c) zb.1 zj (fun l hl=>by
  have:=(zb.2 l hl).1;have:=zd l hl;omega)
 have p:=k9 lanes.length (pz+(a.c&&&b.c)) nw.c zi.1 zk (fun l hl=>by
  rw [zi.2 l hl];have:=zh l hl;have:=z l hl;omega)
 have zx:=Sc m o n
 have e:∀ l < lanes.length,b6 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= b6 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b6 ((pz+(a.c&&&b.c)) - nw.c) l+b6 nw.c l=b6 pz l+b6 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zi.2 l hl];have zr:=(zb.2 l hl).1;have h32:=zh l hl;have hcz:=z l hl;have hle_cz:b6 (a.c&&&b.c) l <= b6 nw.c l:=by rw [za];exact zx l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu <= 1 /\
    l4 (e4 M_l) (f0 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),i7 M_l av' (w.tt&&&M_l)) /\
    b6 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+f9 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zo,z2,f,heq⟩:=zb.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have z1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:f9 ws l=b6 a.c l+b6 b.c l+f9 r l:=by
   rw [Ce y l];simp only [f9,List.map_cons,List.sum_cons];omega
  have hsum_nwr:f9 (nw::r) l=b6 nw.c l+f9 r l:=by
   simp only [f9,List.map_cons,List.sum_cons]
  have ⟨_,_,zg⟩:=e l hl;have zu:=(h.2 l hl).1;have zt:=(i.2 l hl).1
  by_cases v:b6 a.c l=0/\b6 b.c l=0
  . rcases Bk av (f a s) (f b q) zl with z0 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zo,Bg z2,?_,?_⟩
      . intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact z0
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (z1 w zf)
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [t9,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zo,Bi z2 ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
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
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [t9,v.1,v.2];rfl
        omega
  . have zn:b6 a.c l=1\/b6 b.c l=1:=by omega
    have z0:i7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zn with zq | zp
     . rcases (r8 _ _).mp ((h.2 l hl).2 zq) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h0];left;simp
         . rw [r0,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b q
         . rw [r0,h1,Nat.or_comm,y1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (r8 _ _).mp ((i.2 l hl).2 zp) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h0];left;simp
         . rw [r0,h0,Nat.or_zero];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q6,h1,Nat.and_assoc,Nat.and_self];exact f a s
         . rw [r0,h1,y1 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,zo,z2,?_,?_⟩
    . intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
      . exact z0
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (z1 w zf)
    . have hrel:=(Tq zu zt).2 zn;rw [t9] at zg;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),heq'⟩
 . have zs:=k9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zs.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zp:=(i.2 l hl).1;rw [zs.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have ze:f9 (nw::b::r) l=b6 b.c l+f9 (nw::r) l:=by
    simp only [f9,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zc.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;rw [zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have ze:f9 (nw::a::r) l=b6 a.c l+f9 (nw::r) l:=by
    simp only [f9,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zm:=k9 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zc.1 i.1
    (fun l hl=>by rw [zc.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zm.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;have zp:=(i.2 l hl).1;rw [zm.2 l hl,zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ze:f9 (nw::a::b::r) l=b6 a.c l+b6 b.c l+f9 (nw::r) l:=by
    simp only [f9,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
lemma Rz {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (v:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (z2:d0 M pairs lanes a)
  (z0:nw.tt=M^^^a.tt) (za:nw.c=a.c)
  (z:nw.tt ∈ f0 M a.tt)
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
 have e:=k9 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 <= 1 /\
    l4 (e4 M_l) (f0 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),i7 M_l av' (w.tt&&&M_l)) /\
    b6 (pz - a.c) l+lb_l+f9 (nw::r) l=32+u'+k:=by
  intro l hl
  have z1:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,s,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=t.mem_iff.mpr (by simp);have q:∀ x ∈ r,x ∈ ws:=fun x hx=>t.mem_iff.mpr (by simp [hx])
  have hsum_ws:f9 ws l=b6 a.c l+f9 r l:=by
   rw [Ce t l];simp only [f9,List.map_cons,List.sum_cons]
  have hsum_nwr:f9 (nw::r) l=b6 a.c l+f9 r l:=by
   simp only [f9,List.map_cons,List.sum_cons,za]
  have hca1:=(h.2 l hl).1;have zc:=j l hl;rw [e.2 l hl]
  by_cases hca0:b6 a.c l=0
  . rcases Bl (v _ z1) av (f a m) z with o | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Bg s,?_,by omega⟩;intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact o
      . rw [hwa];exact f a m
      . exact f w (q w y)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Bj s ha' hz',?_,by omega⟩;intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | y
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
    have o:i7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z0,F4 (v _ z1)];rcases (r8 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,s,?_,by omega⟩;intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | y
    . exact o
    . rw [hwa];exact f a m
    . exact f w (q w y)
 refine ⟨?_,e.1,fun l hl=>⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte,ac]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl
   exact ⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),heq'⟩
 . have zb:=k9 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have zc:=j l hl;have hca:=(h.2 l hl).1;rw [zb.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:f9 (nw::a::r) l=b6 a.c l+f9 (nw::r) l:=by
    simp only [f9,List.map_cons,List.sum_cons];omega
   rw [e.2 l hl] at heq';omega
lemma Bx {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List J} {zlo zhi:ℕ}
  (e:∀ w ∈ ws,d0 M pairs lanes w)
  (hlo:∀ r,pairs.length <= r->zlo.testBit r=false)
  (hhi:∀ r,pairs.length <= r->zhi.testBit r=false)
  (h:lor (b3 ws) (land zlo (xor zlo zhi))=2^pairs.length - 1) :
  lor (b3 ws) (xor zlo zhi)=2^pairs.length - 1:=by
 apply ar;intro r;rw [g7,aq,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,ad];have hb:=congrArg (fun x=>x.testBit r) h;rw [g7,i2,aq,ap,au] at hb;simp only [hr,decide_true,ad,af] at hb;rcases hb with h1 | ⟨_,h2⟩
   . exact Or.inl h1
   . exact Or.inr h2
 . simp only [hr,decide_false]
   have h1:(b3 ws).testBit r=false:=by
    rw [l7,l3];simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l5 (e w hw)];simp [hr]
   have h2:(xor zlo zhi).testBit r=false:=by
    rw [q8,testBit_xor,hlo r (Nat.le_of_not_lt hr),hhi r (Nat.le_of_not_lt hr)];rfl
   rw [h1,h2];rfl
theorem Q1 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (allowKeep:Bool) (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (z:∀ w ∈ ws,d0 M pairs lanes w)
  (z2:sz <= f) (zc:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem e,
   ws=e.reverse++rem ->
   (t5 M (2^pairs.length - 1) i f sz ls pz ws rem e (b3 e)).any (fun s=>l s.ls s.pz s.ws)=true ->
    B1 M (2^pairs.length - 1) i (b3 ws) ls pz allowKeep l ws rem e=true:=by
 have v:ble sz f=true:=Nat.ble_eq.mpr z2;intro rem;induction rem with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro e u h;simp only [t5,ao,ad] at h;change c0 _ (B1 M (2^pairs.length - 1) i (b3 ws) ls pz allowKeep l ws m (a::e))=true;rw [d4,ad];rcases h with h1 | h2
  . left;unfold C8 at h1
    cases hp':z4 ls a.tt (xor M a.tt)
    . simp only [hp',ah,↓reduceIte,List.any_nil,ac] at h1
    cases hg':beq (land (Nat.sub pz a.c) i) i
    . simp only [hp',hg',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    cases hf':r3 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    simp only [hp',hg',hf',ag,ac,↓reduceIte,ao,j7,List.any_cons,List.any_nil,Bool.or_false,v,ai,<- zc,l7,ad] at h1;simp only [a6,d5,j2,d4,l7]
    have o:beq (lor (b7 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have y:a ∈ ws:=u ▸ by simp
     have n:=z a y
     have za:∀ r,pairs.length <= r->(b7 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [aq,l3,l6 n]
      have h1:ws.any (fun w=>(e1 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l5 (z w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (b7 false e) (b7 false m)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (b7 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx t;apply ar;intro r;rw [g7,au]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases t with rfl | t
         . rw [aq,au];simp [hr]
         . rw [<- g7,t,au];simp [hr]
        rw [<- hx] at q
        have p:b7 false ws|||a.s1=((b7 false e|||b7 false m)|||a.a0)|||a.s0:=by
         rw [u,y2,R1,m5,<- Tv n];apply ar;intro j;simp only [aq,e1,d5]
         cases (b7 false e).testBit j <;> cases (b7 false m).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [p];exact q
      . simp only [hr,decide_false];exact za r (Nat.le_of_not_lt hr)
     apply Nat.beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ae.mp hd).1;exact k _ rfl (Or.inl (Nat.beq_eq.mp hb))
     . have hb:=(ae.mp (ae.mp hk).1).2;exact k _ rfl (Or.inr (Nat.beq_eq.mp hb))
    simp only [o,hp',hg',hf',↓reduceIte];rw [ad];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ae.mp hd;simp only [hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ae.mp hk;obtain ⟨h2',zb⟩:=ae.mp h1';obtain ⟨ha,z0⟩:=ae.mp h2';simp only [ha,z0,zb,hn,↓reduceIte]
  . right
    have z1:b3 (a::e)=lor (b3 e) a.s0:=by
     change a.s0|||b3 e=b3 e|||a.s0;exact Nat.or_comm _ _
    rw [<- z1] at h2;exact ih (a::e) (by simpa [reverse_cons,append_assoc] using u) h2
theorem Tt {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List J->Bool) (ws:List J)
  (zi:(ws.map J.tt).Nodup) (z:∀ w ∈ ws,d0 M pairs lanes w) (zh:Nat.succ sz=e) :
  (i0 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   G4 M (2^pairs.length - 1) f (shiftRight f 5) (b3 ws) ls pz o ws (e3 ws)=true:=by
 have za:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have z2:ble sz e=true:=Nat.ble_eq.mpr (by omega);have z1:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have zd:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have zc:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zh;have zb:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i8 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (lor (a8 k) (a8 l)) (g0 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   g8 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true /\
   y5 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:d0 M pairs lanes a:=z a (q ▸ by simp)
  have m:d0 M pairs lanes b:=z b (q ▸ by simp)
  cases p <;> (
   unfold i8 at h
   simp only [ac,↓reduceIte,za,z2,z1,zd,zc,zb,
    ah,ai,aj,ak,al,an,k0] at h
   first
   | (
    cases j:g8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j4 (land a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j7,j8,ad] at h)
   | (
    cases j:g8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j5 M (lor a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j7,j8,ad] at h)
   refine ⟨j,?_⟩;simp only [y5,ac,↓reduceIte];rw [a6];apply g4 t;rw [a6,a6,a6,a6,a6,d4,d4,d4,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k0] at hb;apply g4 hb;apply g4 hf;rw [a6,a6]
     (first | unfold g1 | unfold g2);simp only [a6,j2,i4];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ae.mp h2;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zg,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k0] at hb;apply g4 hb;rw [a6];apply g4 zg;rw [a6,a6];simp only [<- k0] at v;apply g4 v
     first
     | (have hd:=x7 (2^pairs.length - 1) (f1 f false a b) a k l (e3 i);simp only [f1,ac,↓reduceIte,i4] at hd;rw [<- hd] at u)
     | (have hd:=x7 (2^pairs.length - 1) (f1 f true a b) a k l (e3 i);simp only [f1,ac,↓reduceIte,i4] at hd;rw [<- hd] at u)
     apply g4 u;apply g4 hf;(first | unfold g1 | unfold g2);simp only [a6,j2,i4];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ae.mp h3;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zf,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k0] at hb;apply g4 hb;rw [a6];apply g4 zf;rw [a6,a6];simp only [<- k0] at v;apply g4 v
     first
     | (have hd:=x7 (2^pairs.length - 1) (f1 f false a b) b k l (e3 i);simp only [f1,ac,↓reduceIte,i4] at hd;rw [<- hd] at u)
     | (have hd:=x7 (2^pairs.length - 1) (f1 f true a b) b k l (e3 i);simp only [f1,ac,↓reduceIte,i4] at hd;rw [<- hd] at u)
     apply g4 u;apply g4 hf;(first | unfold g1 | unfold g2);simp only [a6,j2,i4];exact hn
   . right;right;right;obtain ⟨z0,h2'⟩:=ae.mp h4;obtain ⟨y,hn⟩:=ae.mp h2'
     first
     | (
      have hc:=(I8 (f1 f false a b) a b k l i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b3 ws) (xor (land a.lo b.lo) (land a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Bx z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hlo,m.hlo,p7,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hhi,m.hhi,p6,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g4 ze)
     | (
      have hc:=(I8 (f1 f true a b) a b k l i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b3 ws) (xor (lor a.lo b.lo) (lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Bx z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g7,aq,n.hlo,m.hlo,p7,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g7,aq,n.hhi,m.hhi,p6,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g4 ze)
     rw [a6];apply g4 y;rw [a6];apply g4 z0;apply g4 hf;rw [a6];(first | unfold g1 | unfold g2);simp only [a6,j2,i4];exact hn)
 unfold G4
 exact Q0 M (2^pairs.length - 1) f e sz ls pz o ws zi _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x false a b k l i q h;exact ⟨hp,by simpa only [y5,a6,ac,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x true a b k l i q h;exact ⟨hp,by simpa only [y5,a6,↓reduceIte] using hd⟩)
theorem Ts (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (zb:(ws.map J.tt).Nodup) :
  (i0 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   G3 m m60 f (shiftRight f 5) ls pz n ws (e3 ws)=true:=by
 have z:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have y:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have x:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z1:beq e e=true:=Nat.beq_eq.mpr rfl;have z0:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i8 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a8 k) (a8 l)) (g0 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g8 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   y4 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold i8 at h
   simp only [ac,↓reduceIte,z,y,x,z1,z0,
    ah,ai,aj,ak,al,an,k0] at h
   first
   | (
    cases j:g8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j4 (land a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j7,j8,ad,Bool.or_false] at h)
   | (
    cases j:g8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j5 m (lor a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j7,j8,ad,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [y4,ac,↓reduceIte];rw [a6];apply g4 p;rw [a6,a6,a6,a6,a6,d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=ae.mp h1;obtain ⟨hb,u⟩:=ae.mp h1';obtain ⟨v,hn⟩:=ae.mp h2';rw [a6];simp only [<- k0] at hb;apply g4 hb;rw [a6];simp only [<- k0] at u;rw [<- d4] at u;apply g4 u
     first
     | (have hd:=J1 m60 (f1 f false a b) k l (e3 i);simp only [f1,ac,↓reduceIte,i4] at hd;rw [<- hd] at v)
     | (have hd:=J1 m60 (f1 f true a b) k l (e3 i);simp only [f1,ac,↓reduceIte,i4] at hd;rw [<- hd] at v)
     apply g4 v;apply g4 hf;(first | unfold g1 | unfold g2);simp only [a6,j2,i4];exact hn
   . right;left;obtain ⟨za,h2'⟩:=ae.mp h2;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x9 (f1 f false a b) a k l i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x9 (f1 f true a b) a k l i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g4 q;rw [a6];apply g4 za;apply g4 hf;rw [a6]
     (first | unfold g1 | unfold g2);simp only [a6,j2,i4];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=ae.mp h3;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x9 (f1 f false a b) b k l i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x9 (f1 f true a b) b k l i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g4 q;rw [a6];apply g4 z2;apply g4 hf;rw [a6]
     (first | unfold g1 | unfold g2);simp only [a6,j2,i4];exact hn)
 unfold G3
 exact Q0 m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [y4,a6,ac,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [y4,a6,↓reduceIte] using hd⟩)
theorem Tu (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (z2:(ws.map J.tt).Nodup) (hsz:Nat.succ sz < e) :
  (i0 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   G5 k m60 f (shiftRight f 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) n ws (e3 ws)=true:=by
 have x:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have v:ble sz e=true:=Nat.ble_eq.mpr (by omega);have u:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (i8 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a8 l) (a8 m)) (g0 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g8 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   y6 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold i8 at h
   simp only [ac,↓reduceIte,x,v,u,z,y,
    ah,ai,aj,ak,al,an,k0] at h
   first
   | (
    cases i:g8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j4 (land a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j7,j8,ad] at h)
   | (
    cases i:g8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j5 k (lor a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j7,j8,ad] at h)
   refine ⟨i,?_⟩;simp only [y6,ac,↓reduceIte];rw [a6];apply g4 p;rw [a6,a6,a6,a6,d4,d4,d4,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k0] at hb;apply g4 hb;apply g4 hf;rw [a6,a6]
     (first | unfold g1 | unfold g2);simp only [a6,j2,i4];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ae.mp h2;obtain ⟨z1,hb⟩:=ae.mp h1';simp only [<- k0] at hb;apply g4 hb;rw [a6];apply g4 z1;apply g4 hf;rw [a6,a6]
     (first | unfold g1 | unfold g2);simp only [a6,j2,i4];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ae.mp h3;obtain ⟨z0,hb⟩:=ae.mp h1';simp only [<- k0] at hb;apply g4 hb;rw [a6];apply g4 z0;apply g4 hf;rw [a6,a6]
     (first | unfold g1 | unfold g2);simp only [a6,j2,i4];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=ae.mp h4;rw [a6];apply g4 t;apply g4 hf;rw [a6,a6]
     (first | unfold g1 | unfold g2);simp only [a6,j2,i4]
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=ae.mp h2';exact g4 za hn)
 unfold G5
 exact Q0 k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [y6,a6,ac,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [y6,a6,↓reduceIte] using hd⟩)
theorem Tp {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (m k:ℕ) (nb:Bool) (st0:f4)
  (p:(st0.ws.map J.tt).Nodup) (n:∀ w ∈ st0.ws,d0 M pairs lanes w)
  (s:st0.ws.length <= k+4) :
  (s7 target st0.ws||(k7 M (2^pairs.length - 1) (f8 lanes.length) (k+2) (nb,st0)).any
   (fun q=>i5 M target m (2^pairs.length - 1) (f8 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i5 M target m (2^pairs.length - 1) (f8 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (f7 st0.ws) (Nat.succ (Nat.succ (k+2)))=true:=by
  rw [u5];exact Nat.ble_eq.mpr s
 cases nb
 . unfold i5 k7;simp only [ac,↓reduceIte,ah,ak,J3];unfold K4;simp only [a6,d4,d5,K6,l7,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases hc:beq (b7 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢
       cases l:beq (f7 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [l,↓reduceIte,ac]
         have x:f7 st0.ws <= Nat.succ (k+2):=by
          rw [u5] at l ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at l;cases l
          omega
         rw [Ca M (2^pairs.length - 1) (f8 lanes.length) (Nat.succ (k+2)) (f7 st0.ws) st0.ls st0.pz _ st0.ws x];exact e
       . simp only [l,↓reduceIte];rw [Nat.beq_eq.mp l] at e;rw [J4 M (2^pairs.length - 1) (f8 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold i5 k7;simp only [↓reduceIte,ag,al,J3];unfold K7;simp only [a6,d4,d5,K6,Cr,l7,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases f:beq (f7 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [f,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad] at e ⊢;have r:f7 st0.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at f;cases f
       rw [u5] at r
       cases j:beq (f7 st0.ws) (Nat.succ (k+2))
       . simp only [j,↓reduceIte,ac];have hne0:st0.ws.length≠k+3:=fun he=>by rw [u5,Nat.beq_eq.mpr he] at j;cases j
         cases i:beq (Nat.succ (f7 st0.ws)) (Nat.succ (k+2))
         . simp only [i,↓reduceIte,ac,ad];have hne1:Nat.succ st0.ws.length≠k+3:=fun he=>by rw [u5,Nat.beq_eq.mpr he] at i;cases i
           have v:Nat.succ (f7 st0.ws) < Nat.succ (k+2):=by rw [u5];omega
           rcases e with hb | hu
           . left;exact Tu M (2^pairs.length - 1) (f8 lanes.length) (Nat.succ (k+2)) (f7 st0.ws) st0.ls st0.pz _ st0.ws p v hb
           . right;rw [<- l7];exact Q1 (f8 lanes.length) (Nat.succ (k+2)) (f7 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u5];omega) (Nat.ble_eq.mpr (by rw [u5];omega)).symm st0.ws [] rfl hu
         . simp only [i,↓reduceIte,ad];have t:Nat.succ (f7 st0.ws)=Nat.succ (k+2):=Nat.beq_eq.mp i;rcases e with hb | hu
           . left;rw [<- l7];exact Tt (f8 lanes.length) (Nat.succ (k+2)) (f7 st0.ws) st0.ls st0.pz _ st0.ws p n t hb
           . right;rw [<- l7];exact Q1 (f8 lanes.length) (Nat.succ (k+2)) (f7 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u5];omega) (Nat.ble_eq.mpr (by rw [u5];omega)).symm st0.ws [] rfl hu
       . simp only [j,↓reduceIte,ad];have u:f7 st0.ws=Nat.succ (k+2):=Nat.beq_eq.mp j;rcases e with hb | hu
         . left;rw [u] at hb;exact Ts M (2^pairs.length - 1) (f8 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws p hb
         . right
           have z:false=ble (Nat.succ (f7 st0.ws)) (Nat.succ (k+2)):=by
            cases y:ble (Nat.succ (f7 st0.ws)) (Nat.succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp y;omega
           rw [<- l7];exact Q1 (f8 lanes.length) (Nat.succ (k+2)) (f7 st0.ws) st0.ls st0.pz false _ st0.ws n (by omega) z st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (b7 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢;rw [Nat.beq_eq.mp f] at e;rw [J4 M (2^pairs.length - 1) (f8 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma Ul {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (xg:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j1 (e4 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (xz:(ws.map J.tt).Nodup) (xw:∀ w ∈ ws,d0 M pairs lanes w)
  (xq:q0 avM_fn lanes (k+3) nb.toNat pz ws)
  (yy:l8 (e4 M) (f0 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (uu:zs.length <= k+3) (vd:ws.map J.tt≠[target]) :
  ∃ (c:f4) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     b7 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ i0 M (2^pairs.length - 1) (f8 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i0 M (2^pairs.length - 1) (f8 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ t5 M (2^pairs.length - 1) (f8 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d0 M pairs lanes w) /\
    q0 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l8 (e4 M) (f0 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have ur:=m7 yy
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=I9 xz yy;exact absurd (by simp [hx]) vd
 | cons z zs' =>
  let m60:=2^pairs.length - 1;let gd:=f8 lanes.length
  have xo:∀ l < lanes.length,32 <= b6 pz l :=
   (x8 lanes.length pz xq.1).mp (F1 xg xz xw xq ur uu)
  have hle':zs'.length <= k+2:=by simp only [length_cons] at uu;omega
  have zt:∀ (nu_c:ℕ) (f:Finset ℕ) (zo:i1 (e4 M) (f0 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ z3 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zo chkT chkS cls cpz cws hnc q z1 hT hS;unfold z3;cases chkT
   . simp only [ac,↓reduceIte]
     cases chkS
     . simp
     . have hd:=P9 hp hnc q (z1 ▸ zo) hle' (hS rfl);simp [hd,m60]
   . have h0:=A7 hp hnc q (z1 ▸ zo) hle' (hT rfl);simp [h0,m60]
  rcases yy with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,ul,rfl,hz⟩,xt,xh,hs,rfl⟩,ze⟩ |
            ⟨va,⟨A,f,⟨a_tt,rfl,hz⟩,xt,xh,hs,rfl⟩,ze⟩⟩
  . have zo:=m7 ze;have xk:z ∉ f:=fun hm=>xh (hs ▸ mem_union_right _ hm);have xc:=m8 zo;rw [card_insert_of_notMem xk] at xc;have xv:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ mem_union_left _ (by simp));have uk:b_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ mem_union_left _ (by simp));obtain ⟨wa,yi,rfl⟩:=List.mem_map.mp xv;obtain ⟨wb,yh,rfl⟩:=List.mem_map.mp uk;have un:wa≠wb:=fun he=>ul (congrArg J.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 o:List J},
      nu_out <= nb.toNat ->
      ws=l0++(a::(l1++(b::o))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ e4 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l8 (e4 M) (f0 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z f->b7 d cws=m60) ->
      ∃ c ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d0 M pairs lanes w) /\
        q0 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l8 (e4 M) (f0 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 o ug xb yu hz' yx zz uj;have m:=m7 zz;let r:=l0++l1++o
     have u:ws.Perm (a::b::r):=by
      rw [xb];have p1:(l0++(a::(l1++(b::o)))).Perm (a::(l0++(l1++(b::o)))):=List.perm_middle
      have p2:(l0++(l1++(b::o))).Perm (b::(l0++l1++o)):=by
       simpa [append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=o))
      exact p1.trans (p2.cons a)
     have xa:((a::b::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp xz;have xf:a.tt ∉ r.map J.tt:=fun hm=>(List.nodup_cons.mp xa).1 (List.mem_cons_of_mem _ hm);have yf:b.tt ∉ r.map J.tt:=(List.nodup_cons.mp (List.nodup_cons.mp xa).2).1;have zx:(r.map J.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp xa).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp xa).1 (by simp [he]);have ud:ws.length=r.length+2:=by simpa using u.length_eq
     have z0:d0 M pairs lanes a:=xw a (u.mem_iff.mpr (by simp));have zw:d0 M pairs lanes b:=xw b (u.mem_iff.mpr (by simp));have zv:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>xw w (u.mem_iff.mpr (by simp [hw]));have t:=Finset.mem_filter.mp hz'
     have ui:r3 M z ws=true :=
      Cc t.2.1 t.2.2 (fun hm=>xh (List.mem_toFinset.mpr hm))
     have uf:g8 ls a.tt b.tt z=true:=Vt ls a.tt b.tt z yx
     have up:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [mem_insert,mem_singleton] at t;rcases t.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zn⟩:=up;let zlo:=if e then a.lo|||b.lo else a.lo&&&b.lo;let zhi:=if e then a.hi|||b.hi else a.hi&&&b.hi;let zs1:=zlo^^^zhi;let zs0:=zlo&&&zs1;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let za0:=zs1^^^zs0;let znc:=m4 lanes.length^^^zc;let nw:J:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have zk:d0 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,ac] at zn zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst zn;exact Vv z0 zw
      . subst zn;exact Wp z0 zw
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
       rw [<- ye,<- yu]
      simp only [mem_insert,mem_union,mem_singleton,mem_toFinset] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xf (h ▸ hv);have h2:v≠b.tt:=fun h=>yf (h ▸ hv);rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);let keepB:Bool:=decide (b.tt ∈ f);let pz0:=(pz+(a.c&&&b.c)) - nw.c;have ya:=Rs (nw:=nw) e z0 zw zn rfl hz' u (Ss xq ug) xo keepA keepB;have zf:=ya.1;have zg:=ya.2.1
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
         ext v;simp only [List.map_cons,List.toFinset_cons,mem_insert,mem_toFinset,zp,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have n:(nw::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- toFinset_card_of_nodup s,zi,card_insert_of_notMem xk];omega
        exact ⟨nw::r,pz0,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;exact zv w hw,zi,n⟩
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using ym
        have s:((nw::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,yr,zu],List.nodup_cons.mpr ⟨yf,zx⟩⟩
        have zi:((nw::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,mem_insert,mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have n:(nw::b::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- toFinset_card_of_nodup s,zi,card_insert_of_notMem xk];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using ym
        have s:((nw::a::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xr,zu],List.nodup_cons.mpr ⟨xf,zx⟩⟩
        have zi:((nw::a::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,mem_insert,mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have n:(nw::a::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- toFinset_card_of_nodup s,zi,card_insert_of_notMem xk];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using ym
        have s:((nw::a::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xr,yr,zu],List.nodup_cons.mpr ⟨by simp [hab',xf],List.nodup_cons.mpr ⟨yf,zx⟩⟩⟩
        have zi:((nw::a::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,mem_insert,mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have n:(nw::a::b::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- toFinset_card_of_nodup s,zi,card_insert_of_notMem xk];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
     obtain ⟨cws,cpz,zm,zj,hnc,q,z1,n⟩:=yg;have hstep_inv':q0 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zm,zj];exact zf
     have y:cpz&&&gd=gd:=F1 xg hnc q hstep_inv' (z1 ▸ m) hle'
     have xm:pz0&&&gd=gd:=by
      rw [x8 lanes.length pz0 zg];intro l hl;have yk:=(x8 lanes.length cpz hstep_inv'.1).mp y l hl
      have hsub_le:b6 cpz l <= b6 pz0 l:=by
       rw [zj];have zl:=p5 z0;have xj:=p5 zw
       have um:∀ j < lanes.length,31 <= b6 pz0 j:=by
        intro j hj;have hq:b6 pz0 j+b6 nw.c j=b6 pz j+b6 (a.c&&&b.c) j:=(ya.2.2 j hj).2;have:=xo j hj;have:=(p5 zk).2 j hj |>.1;omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(k9 lanes.length pz0 b.c zg xj.1 (fun j hj=>by
          have:=um j hj;have:=(xj.2 j hj).1;omega)).2 l hl];omega
       . rw [(k9 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=um j hj;have:=(zl.2 j hj).1;omega)).2 l hl];omega
       . have yv:=k9 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=um j hj;have:=(zl.2 j hj).1;omega)
         have uz:=k9 lanes.length (pz0 - a.c) b.c yv.1 xj.1 (fun j hj=>by
          rw [yv.2 j hj];have:=um j hj;have:=(zl.2 j hj).1;have:=(xj.2 j hj).1;omega)
         rw [uz.2 l hl,yv.2 l hl];omega
      omega
     have u2:b7 d cws=m60:=uj cws hnc q z1
     have zq:lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d o)=b7 d r:=by
      simp [r,y2,Nat.or_assoc]
     have uo:⟨z,cpz,cws⟩ ∈ i8 M m60 gd d (k+3) ws.length ls pz ws a b (e1 d a) (e1 d b)
       (lor (lor 0 (b7 d l0)) (b7 d l1)) r o e:=by
      unfold i8
      have hpor':g8 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simpa [i2,g7,<- zn] using uf
      have hfr':(if e then j5 M z ws else j4 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,ac]
       . exact Ry ui
       . exact Se ui
      have uw:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(xg p hp).2.1 (by rw [h0,Nat.and_zero])
      have yw:(if e then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Ui uw z0 zw xq.1 xo (fun l hl=>(xq.2 l hl).1) e;simpa [pz0,nw,zc,za,zb] using h1
      have yd:beq (land pz0 gd) gd=true:=Nat.beq_eq.mpr xm;simp only [hpor',yw,yd,ag,ac,↓reduceIte]
      have xe:lor (lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d o)) (if d then zs1 else zs0) =
        e1 d nw|||b7 d r:=by
       rw [zq,g7,Nat.or_comm];cases d <;> rfl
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
       have uy:gd>>>5=m4 lanes.length:=Su lanes.length
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simp [nw,zn,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,uy,i2,g7,q8]
      have uq:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zn]
      have yp:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have yq:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have yo:lor (lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d o))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e1 d nw|||b7 d r:=by
       cases e <;> simpa [zlo,zhi,zs1,zs0,i2,g7,q8] using xe
      rw [xu,uq,yo,zq,yq,yp];simp only [hfr',ag,ac,↓reduceIte,mem_append]
      cases zr:keepA <;> cases ym:keepB <;> simp only [zr,ym] at zm zj
      . subst zm;subst zj;left;left;left;have zh:ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 <= k+3;simp at n;omega);have z2:beq (e1 d nw|||b7 d r) m60=true:=by simpa [beq_eq,m5] using u2
        have ux:(!(d&&beq ws.length (k+3))||(beq (lor (b7 d r) nw.s0) m60||beq (lor (b7 d r) nw.a0) m60))=true:=by
         cases ua:d&&beq ws.length (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,ut⟩:=ae.mp ua;have hlen0':=Nat.beq_eq.mp ut;exact Th hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,z2,ux,Bool.and_self,↓reduceIte]
        exact zt nu_out f m false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc q z1 (by simp)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e1 d nw|||b7 d r) (e1 d b)) m60=true:=by
         rw [beq_eq,g7,<- u2,m5,m5];apply ar;intro i;simp only [aq]
         cases (e1 d nw).testBit i <;> cases (b7 d r).testBit i <;> cases (e1 d b).testBit i <;> rfl
        have ys:(!(d&&beq (Nat.succ ws.length) (k+3))||v4 m60 (b7 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ua:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yb⟩:=ae.mp ua;have hlen1':=Nat.beq_eq.mp yb;exact Bw hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,ys,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc q z1
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have yn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e1 d nw|||b7 d r) (e1 d a)) m60=true:=by
         rw [beq_eq,g7,<- u2,m5,m5];apply ar;intro i;simp only [aq]
         cases (e1 d nw).testBit i <;> cases (b7 d r).testBit i <;> cases (e1 d a).testBit i <;> rfl
        have ys:(!(d&&beq (Nat.succ ws.length) (k+3))||v4 m60 (b7 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ua:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yb⟩:=ae.mp ua;have hlen1':=Nat.beq_eq.mp yb;exact Bw hp hnc q (z1 ▸ m) hle' (by simp;omega)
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
       apply Sg l0 [] 0 l1 o ⟨z,cpz,cws⟩;have v1:g0 (l0.reverse++[]) l1.reverse o=r:=by simp [g0,r]
       rw [v1]
       cases e
       . exact Or.inl uo
       . exact Or.inr uo
      rwa [<- xb] at yt
     exact ⟨⟨z,cpz,cws⟩,yl,zs',hle',hnc,q,hstep_inv',z1 ▸ zz⟩
    have xn:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases xt with h0 | hm | us
     . exact Or.inl h0
     . simp only [mem_insert,mem_singleton] at hm;rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr us))
    by_cases xd:(!nb||beq ws.length (k+4))=true
    . have xy:b7 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp xd with hnb0 | xs
       . cases nb with
         | false=>exact Q3 hp xw ur
         | true=>simp at hnb0
       . exact A7 hp xz xw ur uu (Nat.beq_eq.mp xs)
      have zd:l8 (e4 M) (f0 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp xd with hnb0 | xs
       . cases nb with
         | false=>simpa using ze
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp xs
         have hwr:ws.length <= f.card+2:=by
          rw [<- List.length_map J.tt,<- toFinset_card_of_nodup xz,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have uv:(insert z f).card=zs'.length+1:=by
          rw [card_insert_of_notMem xk];omega
         exact Sb ze uv
      have xi:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z f->b7 false cws=m60:=fun cws _ q z1 =>
       Q3 hp q (z1 ▸ m7 zd)
      obtain ⟨l0,l1,o,xb | xb⟩:=Cs yi yh un
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xb hs hz xn zd xi;exact ⟨c,false,by simp [xd,xy,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xb (by rw [hs,Finset.pair_comm]) (Cp M wa.tt wb.tt ▸ hz) (by tauto) zd xi;exact ⟨c,false,by simp [xd,xy,hc,m60,gd],rest_ex⟩
    . have vb:nb=true:=by
       cases nb with
       | false=>simp at xd
       | true=>rfl
      subst vb
      have xx:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xd (by simp [hb])
      obtain ⟨l0,l1,o,xb | xb⟩:=Cs yi yh un
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xb hs hz xn ze (fun _ _ q z1=>C4 hp q (z1 ▸ zo));exact ⟨c,true,by simp [xx,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xb (by rw [hs,Finset.pair_comm]) (Cp M wa.tt wb.tt ▸ hz) (by tauto) ze (fun _ _ q z1=>C4 hp q (z1 ▸ zo));exact ⟨c,true,by simp [xx,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at va
    | true =>
     have zd:l8 (e4 M) (f0 M) target 0 z zs' (insert z f):=by simpa using ze
     have xl:=m7 zd;have xk:z ∉ f:=fun hm=>xh (hs ▸ mem_union_right _ hm);have xc:=m8 xl;rw [card_insert_of_notMem xk] at xc;have xv:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ mem_union_left _ (by simp));obtain ⟨a,ub,rfl⟩:=List.mem_map.mp xv;have t:=Finset.mem_filter.mp hz;have xp:z=M^^^a.tt:=Finset.mem_singleton.mp t.1
     have uc:ws.length <= k+3:=by
      rw [<- List.length_map J.tt,<- toFinset_card_of_nodup xz,hs];have:=Finset.card_union_le ({a.tt}:Finset ℕ) f;rw [Finset.card_singleton] at this;omega
     have ui:r3 M z ws=true :=
      Cc t.2.1 t.2.2 (fun hm=>xh (List.mem_toFinset.mpr hm))
     have ue:z4 ls a.tt z=true:=Vf ls a.tt z (by
      rcases xt with h0 | hm | us
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr us))
     obtain ⟨l0,o,xb⟩:=List.append_of_mem ub;let r:=l0++o;have u:ws.Perm (a::r):=by rw [xb];exact List.perm_middle
     have yj:((a::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp xz;have xf:a.tt ∉ r.map J.tt:=(List.nodup_cons.mp yj).1;have zx:(r.map J.tt).Nodup:=(List.nodup_cons.mp yj).2;have ud:ws.length=r.length+1:=by simpa using u.length_eq
     have z0:d0 M pairs lanes a:=xw a ub;have zv:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>xw w (u.mem_iff.mpr (by simp [hw]));let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zk:d0 M pairs lanes nw:=by
      subst xp;exact Vw (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xg p h).1) z0
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- ye,<- hs]
      simp only [mem_insert,mem_union,mem_singleton,mem_toFinset] at he;constructor
      . intro hv;have uh:v≠a.tt:=fun h=>xf (h ▸ hv);rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 uh
        . exact ⟨hr,uh⟩
      . rintro ⟨hv,uh⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 uh
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);have ya:=Rz (nw:=nw) (fun p h=>(xg p h).1) z0 xp rfl hz u xq xo keepA;have zf:=ya.1;have zg:=ya.2.1;have zu:z ∉ r.map J.tt:=fun hm=>xk (zp z |>.mp hm).1;have xr:z≠a.tt:=fun he=>xh (hs ▸ by simp [he])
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
        ext v;simp only [List.map_cons,List.toFinset_cons,mem_insert,mem_toFinset,zp,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        ext v;simp only [List.map_cons,List.toFinset_cons,mem_insert,mem_toFinset,zp,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl
          by_cases h1:v=a.tt
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr ⟨hv,h1⟩)
     have n:cws.length <= k+3:=by
      rw [<- List.length_map J.tt,<- toFinset_card_of_nodup s,z1,card_insert_of_notMem xk];omega
     have y:cpz&&&gd=gd:=F1 xg s q zf (z1 ▸ xl) hle'
     have xm:(pz - a.c)&&&gd=gd:=by
      rw [x8 lanes.length (pz - a.c) zg];intro l hl;have yk:=(x8 lanes.length cpz zf.1).mp y l hl
      cases zr:keepA <;> simp only [cpz,zr,↓reduceIte,ac] at yk
      . exact yk
      . have zl:=p5 z0
        have yv:=k9 lanes.length (pz - a.c) a.c zg zl.1
         (fun j hj=>by rw [(ya.2.2 j hj).2];have:=xo j hj;have:=(zl.2 j hj).1;omega)
        rw [yv.2 l hl] at yk;omega
     have yc:b7 false cws=m60:=Q3 hp q (z1 ▸ xl)
     have zq:lor (lor 0 (b7 false l0)) (b7 false o)=b7 false r:=by
      simp [r,y2]
     have vc:⟨z,cpz,cws⟩ ∈ C8 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (b7 false l0)) r o:=by
      unfold C8;have hpor':z4 ls a.tt (xor M a.tt)=true:=by simpa [q8,<- xp] using ue
      have hpz0':beq (land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr xm;have hfr':r3 M (xor M a.tt) ws=true:=by simpa [q8,<- xp] using ui
      simp only [hpor',ag,ac,↓reduceIte,hpz0',hfr',mem_append]
      have xu:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp [nw,xp,q8]
      have xe:lor (lor (lor 0 (b7 false l0)) (b7 false o)) a.a0 =
        e1 false nw|||b7 false r:=by
       rw [zq,g7,Nat.or_comm];rfl
      rw [xu,xe,show xor M a.tt=z from xp.symm]
      cases zr:keepA <;> simp only [cws,cpz,zr,↓reduceIte,ac] at s q z1 n y yc ⊢
      . left;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr uc;have z2:beq (e1 false nw|||b7 false r) m60=true:=by simpa [beq_eq,m5] using yc
        simp [zh,z2]
      . right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e1 false nw|||b7 false r) a.s0) m60=true:=by
         rw [beq_eq,g7,<- yc,m5,m5];apply ar;intro i;simp only [aq]
         change ((e1 false nw).testBit i||(b7 false r).testBit i||(e1 false a).testBit i) =
             ((e1 false nw).testBit i||((e1 false a).testBit i||(b7 false r).testBit i))
         cases (e1 false nw).testBit i <;> cases (b7 false r).testBit i <;> cases (e1 false a).testBit i <;> rfl
        simp only [zh,zy,z2,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have u1:⟨z,cpz,cws⟩ ∈ t5 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have yt:⟨z,cpz,cws⟩ ∈ t5 M m60 gd (k+3) ws.length ls pz ws (l0++(a::o)) [] 0:=by
       apply Tm l0 [] 0 o ⟨z,cpz,cws⟩;simpa [r] using vc
      rwa [<- xb] at yt
     have yz:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [yz,u1,m60,gd],zs',hle',s,q,zf,z1 ▸ zd⟩
theorem Bt {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (y:target≠0) (v:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (u:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j1 (e4 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d0 M pairs lanes w) ->
   q0 avM_fn lanes k nb.toNat pz ws ->
   l8 (e4 M) (f0 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length <= k ->
   i5 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=I9 f e
  cases nb <;> simp [i5,u3,z5,Cn,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold i5 u3;simp only [z5,ac,↓reduceIte];exact Q4 f (m7 e) h
   . unfold i5 u3;simp only [z5,↓reduceIte];exact Q4 f (m7 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold i5 u3;simp only [z5,ac,↓reduceIte];exact Bp f (fun w hw=>(o w hw).sub) y v (m7 e) h
    . unfold i5 u3;simp only [z5,↓reduceIte];exact Bp f (fun w hw=>(o w hw).sub) y v (m7 e) h
   | succ k =>
    intro nb ls pz zs ws f o z e h
    have m:ws.length <= k+4:=by
     have hc:=m8 (m7 e);rw [toFinset_card_of_nodup f,List.length_map] at hc;omega
    apply Tp (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o m
    rw [ad]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Cn,hg]
    . right;obtain ⟨c,nb',l,zs',hle',hnc,n,j,i⟩:=Ul hp u f o z e h hg;unfold k7;simp only [u5]
      by_cases q:(!nb||beq ws.length (k+4))=true
      . simp only [q,↓reduceIte] at l ⊢;obtain ⟨r,rfl,t⟩:=l;have s:beq (b7 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [s,↓reduceIte,List.any_map,Function.comp_def,any_eq_true];exact ⟨c,t,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
      . simp only [q,ac,↓reduceIte,ao,List.any_map,Function.comp_def,ad,any_eq_true] at l ⊢;rcases l with ⟨rfl,t⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,t,ih true c.ls c.pz zs' c.ws hnc n j i hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
def v9 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*v9 tt rest
def w3 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*w3 tt rest
lemma Sm (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  G0 (v9 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [v9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v9;have f:(if beq (land tt p.1) 0 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n2];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*v9 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [beq_eq,i2] using he
    | succ l =>
     rw [n1]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*v9 tt e)/64 =
       v9 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Sn (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  G0 (w3 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [w3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold w3;have f:(if beq (land tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n2];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*w3 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [beq_eq,i2] using he
    | succ l =>
     rw [n1]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*w3 tt e)/64 =
       w3 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma F9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (o:∀ w ∈ ws,d0 M pairs lanes w) (i:ws.length <= 63) :
  e7 ws < 64^lanes.length /\
  ∀ l < lanes.length,b6 (e7 ws) l=f9 ws l/\f9 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e7,f9,K3],by simp [f9]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d0 M pairs lanes x:=fun x hx=>o x (List.mem_cons_of_mem _ hx);have ⟨n,h⟩:=ih m (by simp only [length_cons] at i;omega);have f:=p5 k
  have j:=P8 lanes.length w.c (e7 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [length_cons] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b6 (w.c+e7 e) l=b6 w.c l+f9 e l /\
   b6 w.c l+f9 e l <= e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i3:ℕ:=36
def a7:ℕ:=68719476735
def h9:ℕ:=39605844858
lemma Vd:a7=2^i3 - 1:=by decide +kernel
lemma y3 (r:ℕ):a7.testBit r=decide (r < i3):=by
 rw [Vd,au]
def Ct:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Ye (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def w8:List (List Bool):=Ct.map Ye
def Z:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def E5 (M:ℕ):Finset ℕ:=(Z.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def b9 (M k:ℕ):Prop:=¬ j1 (e4 M) (f0 M) (h9&&&M) k 1 (E5 M)
def D4 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool :=
 beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M &&
 beq w.lo (q5 pairs w.tt)&&beq w.hi (q4 pairs w.tt) &&
 beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1) &&
 beq w.a0 (xor w.s1 w.s0) &&
 beq w.a (v9 w.tt lanes)&&beq w.b (w3 w.tt lanes) &&
 beq w.c (lor w.a w.b)&&beq w.nc (xor (m4 lanes.length) w.c)
def E6 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=q5 pairs w
 let hi:=q4 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=v9 w lanes
 let b:=w3 w lanes
 let c:=lor a b
 let nc:=xor (m4 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r9:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r9 xs acc else r9 xs (x::acc)
lemma K2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:D4 M pairs lanes w=true):d0 M pairs lanes w:=by
 unfold D4 at h;simp only [af,Bool.not_eq_true',beq_eq,i2,g7,q8] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Sm w.tt lanes
 . rw [hb];exact Sn w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f3 (J:List (List Bool)) (i:ℕ):ℕ:=u8 (J.map fun w=>w.getD i false)
theorem Ty (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
theorem u0 (J:List (List Bool)) (i r:ℕ) :
  (f3 J i).testBit r=(J.getD r []).getD i false:=by
 rw [f3,S0,Ty]
theorem S5 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem S4 {J:List (List Bool)} {r:ℕ} (h:J.length <= r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Ua {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Tz {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Cl (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem S8 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f3 (J.map (fun w=>step w g)) i=f3 J i:=by
 apply ar;intro r;rw [u0,u0,Cl]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Ua (by rw [hl _ (S5 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [S4 (Nat.le_of_not_lt h)]
theorem Un {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L <= i):f3 J i=0:=by
 apply ar;intro r;rw [u0,Nat.zero_testBit]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (S5 h)];exact hi)
 . rw [S4 (Nat.le_of_not_lt h)];rfl
theorem Vl {J:List (List Bool)} (hN:J.length=i3) (i r:ℕ) (hr:i3 <= r) :
  (f3 J i).testBit r=false:=by
 rw [u0,S4 (by omega)];rfl
lemma Cq {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x&&&a7=x:=by
 apply ar;intro r;rw [ap,y3]
 by_cases h:r < i3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Cu {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x|||a7=a7:=by
 apply ar;intro r;rw [aq,y3]
 by_cases h:r < i3 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def S9 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
theorem w5 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i3->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i3 <= r->z.testBit r=false)) :
  f3 (J.map (fun w=>step w g)) L=z:=by
 apply ar;intro r;rw [u0,Cl]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];have:=Tz (w:=J.getD r []) (g:=g);rw [hl _ (S5 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Cw:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def u4 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Cw g.op).length
lemma Rq (C:Circuit):u4 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold u4 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Up {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (av:Finset ℕ) (e:∀ i,i7 a7 av (f3 J i))
  (g:Gate) (hg:S9 g) :
  ∃ z,(i7 a7 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e4 a7 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f0 a7 a)) /\
   f3 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Vl hN;have n:∀ r,i3 <= r->a7.testBit r=false:=fun r hr=>by rw [y3];simp;omega
 have hmk':∀ r,r < i3->a7.testBit r=true:=fun r hr=>by rw [y3];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨a7,Or.inl (Or.inr (Or.inl rfl)),w5 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),w5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a7,Or.inl (Or.inr (Or.inl rfl)),w5 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f3 J i,Or.inl (e i),w5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [u0,GateOp.eval],hi i r⟩
  . refine ⟨f3 J i,Or.inl (e i),w5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [u0,GateOp.eval],hi i r⟩
  . refine ⟨a7^^^f3 J i,?_,w5 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a7^^^f3 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a7^^^f3 J i=a7
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f3 J i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [testBit_xor,hmk' r hr,u0,GateOp.eval],
       fun hr=>by simp [testBit_xor,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f3 J i&&&f3 J j,?_,w5 hl hN _ _ ?_⟩
    . by_cases k:f3 J i&&&f3 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f3 J i&&&f3 J j=a7
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,Nat.and_comm,Cq (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,Cq (hi i)];exact e i
            . by_cases he:f3 J i=f3 J j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u0,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f3 J i|||f3 J j,?_,w5 hl hN _ _ ?_⟩
    . by_cases k:f3 J i|||f3 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f3 J i|||f3 J j=a7
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,Nat.or_comm,Cu (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,Nat.or_zero];exact e i
            . rw [hj1,Cu (hi i)] at f;exact absurd rfl f
            . by_cases he:f3 J i=f3 J j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u0,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a7^^^f3 J i,?_,w5 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a7^^^f3 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a7^^^f3 J i=a7
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f3 J i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [testBit_xor,hmk' r hr,u0,GateOp.eval],
       fun hr=>by simp [testBit_xor,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def G1 (gs:List Gate) (J:List (List Bool)):List (List Bool) :=
 gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Uw (gs:List Gate) :
  ∀ J,G1 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [G1]
 | cons g gs ih=>intro J;show G1 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Ux (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,S9 g)
  (n:tgt≠0) (m:tgt≠a7) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=i3 ->
   (∀ i,i7 a7 av (f3 J i))->∀ o,f3 (G1 gs J) o=tgt ->
   j1 (e4 a7) (f0 a7) tgt gs.length (u4 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN e o ho;obtain ⟨z,hz,h⟩:=Up hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 l]
  have hN':(J.map (fun w=>step w g)).length=i3:=by simp [hN]
  have f:u4 gs <= u4 (g::gs):=by
   unfold u4;rw [List.filter_cons];split_ifs <;> simp
  rw [length_cons];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,i7 a7 av (f3 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [S8 hl g hi];exact e i
    exact Or.inl (A8 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,i7 a7 (insert z av) (f3 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [S8 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,p,z,hz,
     A8 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,i7 a7 (insert z av) (f3 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [S8 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:u4 (g::gs)=u4 gs+1:=by
     unfold u4;rw [List.filter_cons,if_pos (by simp [Cw,k])];simp
    have j:u4 (g::gs) - 1=u4 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Wt:w8.length=i3:=by decide +kernel
lemma Cv:∀ w ∈ w8,w.length=12:=by decide +kernel
lemma By:h9≠0/\h9≠a7/\h9&&&a7=h9:=by decide +kernel
lemma Vo:(List.range 12).all (fun i =>
 let x:=f3 w8 i
 beq x 0||beq x a7||(Z.map (fun u=>land u a7)).contains x)=true:=by decide +kernel
def J8 (i j w:Nat):Nat :=
 I6 (Nat.pow 2 i) fun pi=>I6 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q1V (i j w:Nat):J8 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold J8;rw [z5,z5,L7,L7];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Sy (i j w k:Nat) :
  (J8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [q1V]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h
   . simp only [if_neg h,testBit_xor,aq,Nat.testBit_two_pow_self,ak]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k;simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h.symm
   . simp only [if_neg h,testBit_xor,aq,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp [testBit_xor,aq,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def k5:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>J8 i j (k5 xs w)
def R2:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (R2 xs)
theorem F0 (xs:List (Nat×Nat)) (w k:Nat) :
  (k5 xs w).testBit k=w.testBit (R2 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Sy i j _ k).trans (ih _)
theorem Sw (xs:List (Nat×Nat)):Function.Injective (k5 xs):=by
 intro x y eq;apply ar;intro k;obtain ⟨j,rfl⟩:=(R2 xs).surjective k;simpa only [F0] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Sv (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a&&&b)=k5 xs a&&&k5 xs b:=by
 apply ar;intro j;simp only [F0,ap]
theorem Te (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a|||b)=k5 xs a|||k5 xs b:=by
 apply ar;intro j;simp only [F0,aq]
theorem Sx (xs:List (Nat×Nat)) (a b:Nat) :
  k5 xs (a^^^b)=k5 xs a^^^k5 xs b:=by
 apply ar;intro j;simp only [F0,testBit_xor]
theorem So (xs:List (Nat×Nat)):k5 xs 0=0:=by
 apply ar;intro j;simp [F0]
theorem Bb (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j1 (e4 m) (f0 m) g k nu s ->
  j1 (e4 (k5 xs m)) (f0 (k5 xs m))
   (k5 xs g) k nu (s.image (k5 xs)):=by
 let f:=k5 xs;have fi:Function.Injective f:=Sw xs;have z0:f 0=0:=So xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Sv xs a b))
      . rcases Finset.mem_singleton.mp h with rfl;exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Te xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ i
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl;exact Finset.mem_singleton.mpr (Sx xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ i
def j6 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def O (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j1 (e4 M) (f0 M) (h9&&&M) k 1 (j6 M A)
def y9:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::y9 xs (am/2) else y9 xs (am/2)
def B (am:ℕ):List ℕ:=y9 Z am
theorem Sq {M k:ℕ} (h:b9 M k):O M Z k:=h
theorem Bq {M k:ℕ} (h:O M Z k):b9 M k:=h
theorem Va {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j6 M A ⊆ j6 M A':=by
 intro x hx;simp only [j6,mem_filter,mem_toFinset,mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Bd {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':O M A' k):O M A k :=
 fun hb=>h' (C6 hb (Va h))
theorem Sh {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':O M A' k):O M A k :=
 Bd (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem J7 (L:List ℕ):∀ (am a:ℕ),a ∈ y9 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [y9] at ha
 | cons x xs ih =>
  intro am a ha;simp only [y9] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Rr (am:ℕ) {M k:ℕ} (h:b9 M k):O M (B am) k :=
 Bd (fun a ha=>J7 Z am a ha) h
def N (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j6 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l8 (e4 M) (f0 M) (h9&&&M) 1 0 zs S
theorem P3 {M K:ℕ} {A:List ℕ} (h:N M A K []) :
  O M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Td hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem To (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:N M A' K req) (h2:N M A K (w::req)):N M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f;intro r hr;rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f;intro x hx;have h:=hS hx;simp only [j6,mem_filter,mem_toFinset,mem_map] at h ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=h;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [ad,beq_iff_eq,List.contains_iff_mem] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def G2 (M:ℕ) (req:List ℕ) (l:List J):Bool :=
 req.all (fun r=>(l.map J.tt).contains (land r M))
def g6 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=t0 M target (List.range i3)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r9 raw []).map (E6 pairs lanes)
def v8 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=t0 M target (List.range i3)
 beq (land M a7) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (f8 lanes.length) &&
 beq i (j9 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (D4 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def a1 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=t0 M target (List.range i3)
 beq (land M a7) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (f8 lanes.length) &&
 beq h (j9 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem Tj (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  v8 M target f m60 h i K lanes e A =
   (a1 M target f m60 h i K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (D4 M (t0 M target (List.range i3)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Cg:∀ (xs acc:List ℕ) (y:ℕ),y ∈ r9 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [r9]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc;rw [r9,if_pos hc,ih,mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [r9,if_neg hc,ih,mem_cons,mem_cons]
    tauto
theorem Tk:∀ (xs acc:List ℕ),acc.Nodup->(r9 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [r9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [r9,if_pos hc];exact ih acc h
  . rw [r9,if_neg hc];exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Ya (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(E6 pairs lanes w).tt=w:=rfl
theorem Ut (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (E6 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Ya]
theorem Co (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (g6 M target lanes A).map J.tt =
   r9 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Ut _ _ _
theorem Uo {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  D4 M pairs lanes (E6 pairs lanes y)=true:=by
 unfold D4 E6;simp only [hy,h0,h1,ah,Nat.beq_refl,an]
theorem Cm {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ g6 M target lanes A) :
  ∃ x ∈ A,w=E6 (t0 M target (List.range i3)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [g6,mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Cg _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,mem_map,af,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem J6 {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a1 M target e m60 f i K lanes=true) :
  v8 M target e m60 f i K lanes (g6 M target lanes A) A=true:=by
 rw [Tj,h,ai];simp only [af,decide_eq_true_eq,all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Co];exact Tk _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Cm hw;exact Uo (by rw [i2,i2,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((g6 M target lanes A).map J.tt).contains (land x M))=true
   rw [Co]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply List.contains_iff_mem.mpr;apply (Cg _ _ _).mpr;left;simp only [List.mem_filter,mem_map,af,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Cm hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Vb ha hl
theorem Rw {M k1 k2:ℕ} {A:List ℕ} (e:k1 <= k2)
  (h:O M A k2):O M A k1 :=
 fun hb=>h (F7 hb e (le_refl 1))
theorem Sp {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:N M A K req'):N M A K req :=
 fun zs S j hS f i =>
  h zs S j hS (fun r hr=>f r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) i
theorem Rm {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:O M A K) :
  N M A K req:=by
 intro zs S f hS _ e;exact h (C6 (F7 (Az (m7 e)) f (le_refl 1)) hS)
theorem Cf {M target xc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J}
  {A req:List ℕ}
  (zp:v8 M target xc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>G2 M req l&&t6 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l8 (e4 M) (f0 M) target 1 0 zs (l.map J.tt).toFinset) :
  N M A K req:=by
 unfold v8 at zp
 simp only [af,Bool.not_eq_true',beq_eq,ble_eq,i2,q8,
  decide_eq_true_eq,all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,xg⟩,xf⟩,hngoal⟩,xb⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have ya:target≠0:=fun he=>by simp [he] at xg
 have xz:target≠M:=fun he=>by simp [he] at xf
 let pairs:=t0 M target (List.range i3)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R5 M target (List.range i3)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j1 (e4 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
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
  K2 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,mem_toFinset,mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xx⟩,rfl⟩;exact xx
  . intro xm;have zj:=zy xm;simp only [j6,mem_filter,mem_toFinset,mem_map] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,xv,xu⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 xv
    . exact absurd h1 xu
    . obtain ⟨w,xd,zk⟩:=List.mem_map.mp m;exact ⟨w,⟨xd,zk.symm ▸ xm⟩,zk⟩
 have hpor':l8 (e4 M) (f0 M) target 1 0 zs (l.map J.tt).toFinset:=zo ▸ xa;have htr':=m7 hpor'
 have zq:l.length <= K+1:=by
  have:=m8 htr';rw [toFinset_card_of_nodup z1,List.length_map] at this;omega
 have xl:=J2 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=F9 f (by omega)
 have z2:=k9 lanes.length (j9 K lanes) (e7 l) xl.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=t _ m;rw [xl.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:q0 (fun M'=>j6 M' A) lanes K 1 (k - e7 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have yi:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,xl.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,xe⟩:=List.mem_map.mp (zc w zl)
  have xw:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- xe,Nat.and_assoc,Nat.and_comm M _,yi.1]
  rw [xw]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have xk:(k - e7 l)&&&j=j:=by
  rw [zw];exact F1 (avM_fn:=fun M'=>j6 M' A) z z1 f zv htr' o
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=C4 s f htr';rw [hl,y8] at h1
    have zt:0 < pairs.length:=by
     have xr:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply ya;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have xj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,xj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,y3] at this;simp [hb'] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,y3] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     obtain ⟨p,xi,yf,ye⟩:=xr;obtain ⟨q,yd,yc,yb⟩:=xs
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,Q6,F8,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨xi,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have yg:t6 m60 j k K l=true:=by
  unfold t6;simp only [yh,ah,ai,af,ble_eq,beq_eq,i2];refine ⟨⟨⟨zq,xk⟩,?_⟩,?_⟩
  . rw [xb]
    cases xt:beq l.length (K+1)
    . simp only [ah];exact C4 s f htr'
    . simp only [ag];exact A7 s z1 f htr' o (Nat.beq_eq.mp xt)
  . split_ifs with h
    . rw [xb];exact P9 s z1 f htr' o h
    . rfl
 have zr:G2 M req l=true:=by
  simp only [G2,all_eq_true,i2,List.contains_iff_mem];intro r hr;have xq:=xp r hr;rw [<- zo] at xq;exact List.mem_toFinset.mp xq
 have zn:l ∈ v.sublists.filter (fun l=>G2 M req l&&t6 m60 j k K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,yg]⟩
 exact zz l zn zs o hpor'
theorem Bc {M target zc m60 m j K:ℕ} {lanes:List (ℕ×ℕ)} {e:List J}
  {A:List ℕ}
  (zp:v8 M target zc m60 m j K lanes e A=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (zr:t6 m60 m j K e=true ->
   !i5 M target zc m60 m K true 0 (Nat.sub j (e7 e)) e=true) :
  N M A K A:=by
 unfold v8 at zp
 simp only [af,Bool.not_eq_true',beq_eq,ble_eq,i2,q8,
  decide_eq_true_eq,all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zi,r⟩,xa⟩,zz⟩,zu⟩,zo⟩,zh⟩,zv⟩,hK15⟩,zj⟩,
  f⟩,zk⟩,ze⟩,z0⟩:=zp
 have xl:target≠0:=fun he=>by simp [he] at xa
 have xk:target≠M:=fun he=>by simp [he] at zz
 let pairs:=t0 M target (List.range i3)
 have o:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R5 M target (List.range i3)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j1 (e4 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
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
 have k:∀ w ∈ e,d0 M pairs lanes w:=fun w hw=>K2 (zk w hw)
 have xd:(e.map J.tt).toFinset=S:=by
  rw [<- xe];ext x;simp only [l,mem_toFinset,mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xu⟩,rfl⟩;exact xu
  . intro xh;have zl:=zw xh;simp only [j6,mem_filter,mem_toFinset,mem_map] at zl;rcases zl with ⟨⟨u,z,rfl⟩,xs,xr⟩;rcases ze u z with (h0 | h1) | t
    . exact absurd h0 xs
    . exact absurd h1 xr
    . obtain ⟨w,zy,zm⟩:=List.mem_map.mp t;exact ⟨w,⟨zy,zm.symm ▸ xh⟩,zm⟩
 have hpor':l8 (e4 M) (f0 M) target 1 0 zs (e.map J.tt).toFinset:=xd ▸ zx;have htr':=m7 hpor'
 have zq:e.length <= K+1:=by
  have:=m8 htr';rw [toFinset_card_of_nodup f,List.length_map] at this;omega
 have xg:=J2 K lanes (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zn:=F9 k (by omega)
 have za:=k9 lanes.length (j9 K lanes) (e7 e) xg.1 zn.1 (fun idx i=>by
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have:=y _ t;rw [xg.2 idx i,(zn.2 idx i).1];have:=(zn.2 idx i).2;omega)
 have zg:q0 (fun M'=>j6 M' A) lanes K 1 (j - e7 e) e:=by
  rw [zv];refine ⟨za.1,fun idx i=>?_⟩
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have yd:=s _ t;have hlb:=y _ t;rw [za.2 idx i,xg.2 idx i,(zn.2 idx i).1];have hsl:=(zn.2 idx i).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,z,zd⟩:=List.mem_map.mp (z0 w hw)
  have xt:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zd,Nat.and_assoc,Nat.and_comm M _,yd.1]
  rw [xt]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have xf:(j - e7 e)&&&m=m:=by
  rw [zh];exact F1 (avM_fn:=fun M'=>j6 M' A) s f k zg htr' v
 have yc:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=C4 o k htr';rw [hl,y8] at h1
    have zt:0 < pairs.length:=by
     have xo:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra zb;push Not at zb
      apply xl;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i3
      . by_cases z1:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (zb b hb' z1)
        . have xc:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,ap,xc,Bool.and_false]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,y3] at this;simp [hb'] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,y3] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,Bool.and_false]
     obtain ⟨p,xb,ya,xz⟩:=xo;obtain ⟨q,xy,xx,xw⟩:=xp
     have t:(p,q) ∈ pairs:=by
      simp only [pairs,Q6,F8,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨xb,ya,xz⟩,q,⟨xy,xx,xw⟩,rfl⟩
     exact List.length_pos_of_mem t
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have yb:t6 m60 m j K e=true:=by
  unfold t6;simp only [yc,ah,ai,af,ble_eq,beq_eq,i2];refine ⟨⟨⟨zq,xf⟩,?_⟩,?_⟩
  . rw [zo]
    cases xq:beq e.length (K+1)
    . simp only [ah];exact C4 o k htr'
    . simp only [ag];exact A7 o f k htr' v (Nat.beq_eq.mp xq)
  . split_ifs with h
    . rw [zo];exact P9 o f k htr' v h
    . rfl
 have h1:=Bt (avM_fn:=fun M'=>j6 M' A) xl xk o s K true 0
  (j - e7 e) zs e f k zg hpor' v
 rw [<- zu,<- zo,<- zh] at h1;have h2:=zr yb;change !i5 M target zc m60 m K true 0 (j - e7 e) e=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem Rv {M target j m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (k:a1 M target j m60 f i K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (e:!t6 m60 f i K (g6 M target lanes A)=true) :
  N M A K A :=
 Bc (J6 k) hL (fun h=>by rw [h] at e;exact Bool.noConfusion e)
theorem x6 {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a1 M target e m60 f h K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (i:([⟨0,Nat.sub h (e7 (g6 M target lanes A)),g6 M target lanes A⟩]:List f4).all
   (fun s=>!i5 M target e m60 f K true s.ls s.pz s.ws)=true) :
  N M A K A :=
 Bc (J6 j) hL (fun _=>by simpa using i)
theorem Sd {K m:ℕ}
  (e:Z.all (fun x=>(land x a7==x)&&(x != 0)&&(x != a7))=true)
  (h:N a7 (B m) K (B m)) (zs:List ℕ) (hk:zs.length <= K) :
  ¬ l8 (e4 a7) (f0 a7) h9 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a7=x/\x≠0/\x≠a7:=by
  have hp:=List.all_eq_true.mp e x (J7 Z m x hx);simpa [af,i2,and_assoc] using hp
 have ht:h9&&&a7=h9:=By.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=List.mem_toFinset.mp hx;have hp:=valid hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact List.mem_toFinset.mpr hx
theorem c5 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':O M A' k):O M A k:=Sh h h'
theorem Y (am:ℕ) {M k:ℕ} (h:b9 M k):O M (B am) k:=Rr am h
theorem Rg {M k1 k2:ℕ} {A:List ℕ} (e:k1 <= k2) (h:O M A k2):O M A k1:=Rw e h
theorem a5 {M k:ℕ} (h:b9 M k):O M Z k:=h
theorem c7 {M k:ℕ} (h:O M Z k):b9 M k:=h
theorem b5 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:N M A' K req) (h2:N M A K (w::req)):N M A K req:=To w hA h1 h2
theorem b4 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:N M A K req'):N M A K req:=Sp e h
theorem m0 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:O M A K):N M A K req:=Rm req h
theorem i6 {M K:ℕ} {A:List ℕ} (h:N M A K []):O M A K:=P3 h
theorem k4 {a b:Bool} (h:(a&&b)=true):a=true:=(af a b ▸ h).1
theorem i9 {a b:Bool} (h:(a&&b)=true):b=true:=(af a b ▸ h).2
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=k4 (k4 (k4 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=i9 (k4 (k4 h))
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=i9 (k4 h)
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=i9 h
def K9 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Aw {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ K9 M A<->x ∈ j6 M A:=by
 simp only [K9,j6,List.mem_filter,mem_map,mem_filter,mem_toFinset,
  af,Bool.not_eq_true',beq_eq,i2]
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
 (K9 M A).all (fun x=>(K9 M' A').contains (k5 xs x))
theorem X {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:U xs M M' A A'=true)
  (h:O M' A' k):O M A k:=by
 unfold U at e;simp only [af,beq_eq,i2,all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=Bb xs M (h9&&&M) k 1 (j6 M A) hb;rw [hM,hT] at hb';apply h;apply C6 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Aw.mp (f x (Aw.mpr hx))
lemma Q9:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(y9 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e
  unfold y9
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (J7 xs (m/2) x f),Q9 xs (m/2) e.2⟩
  . exact Q9 xs (m/2) e.2
def g3 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 beq (land M_sub a7) M_sub &&
 !beq (land h9 M_sub) 0 &&
 !beq (land h9 M_sub) M_sub &&
 ble K ((A.filter (fun u=>e9 M_sub u)).length+K_sub)
theorem h7 {M_sub K_sub K m:ℕ}
  (r:Z.all (fun x=>(land x a7==x)&&(x != 0)&&(x != a7))=true)
  (za:Z.Nodup)
  (e:g3 M_sub K_sub K (B m)=true)
  (hL:O M_sub (B m) K_sub) :
  N a7 (B m) K (B m):=by
 unfold g3 at e;simp only [af,Bool.not_eq_true',beq_eq,ble_eq,i2] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:h9&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:h9&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:h9&&&a7=h9:=By.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a7=x/\x≠0/\x≠a7:=by
  have hp:=List.all_eq_true.mp r x (J7 Z m x hx);simpa [af,i2,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [j6,mem_filter,mem_toFinset,mem_map] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx;have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=m7 n
 have j:∀ t ∈ (B m).toFinset,i7 M_sub (j6 M_sub (B m)) (t&&&M_sub):=by
  intro t o;have hu:=List.mem_toFinset.mp o
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=Ax l z2 z1 zs 1 (B m).toFinset (j6 M_sub (B m)) z0 j;have s:(B m).Nodup:=Q9 Z m za
 have i:((B m).toFinset.filter (fun w=>e9 M_sub w=true)) =
   ((B m).filter (fun w=>e9 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>e9 M_sub w=true)).card =
   ((B m).filter (fun w=>e9 M_sub w)).length:=by
  rw [i,toFinset_card_of_nodup (s.filter _)]
 have f:mc <= K_sub:=by omega
 exact hL (F7 zb f (le_refl 1))
def C7 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List f4
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List f4) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List f4) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (q2 m60 l) (beq len K))
       (beq (b7 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List f4) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List f4)
       (Bool.rec (motive:=fun _=>List f4) []
        (C7 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List f4) []
       (I6 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List f4) []
         (I6 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List f4) []
           (C7 m60 e K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def k8 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List J):List f4 :=
 C7 m60 f K req M e (D6 true e) 0 h 0 []
lemma Um (l1 l2:List J):e7 (l1++l2)=e7 l1+e7 l2:=by
 induction l1 with
 | nil=>simp [e7]
 | cons w ws ih=>change w.c+e7 (ws++l2)=(w.c+e7 ws)+e7 l2;omega
lemma Uy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d0 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,testBit_xor,p7,p6];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma P5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (e:∀ w ∈ ws,d0 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r) :
  (b7 d ws).testBit r=false:=by
 rw [l3];simp only [List.any_eq_false];intro w hw;have h1:=Uy (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,ap,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma Ba {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:∀ w ∈ ws,d0 M pairs lanes w) (h:b7 false ws=2^pairs.length - 1) :
  b7 true ws=2^pairs.length - 1:=by
 apply ar;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,l3,any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [l3,any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,ap,af] at e;exact e.2
 . have i:pairs.length <= r:=by omega
   rw [P5 f r i,au];simp [hr]
lemma Au {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d0 M pairs lanes w) (f:∀ w ∈ ws,d0 M pairs lanes w)
  (e:b7 true (l1++l2)=2^pairs.length - 1) :
  lor (b7 true l1) (b7 true ws)=2^pairs.length - 1:=by
 apply ar;intro r;change ((b7 true l1)|||(b7 true ws)).testBit r=_;rw [aq]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,y2,aq,ad] at hf;rcases hf with h1 | h2
   . rw [h1,ak]
   . rw [l3,any_eq_true] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(b7 true ws).testBit r=true:=by
      rw [l3,any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length <= r:=by omega
   rw [P5 h r j,P5 f r j,au];simp [hr]
lemma Sl {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K <= 15) (h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K)
  {p q:List J} (l:∀ w ∈ p,d0 M pairs lanes w) (n:∀ w ∈ q,d0 M pairs lanes w)
  (s:(p++q).length <= K+1)
  (hg:(j9 K lanes - e7 (p++q))&&&f8 lanes.length=f8 lanes.length) :
  (j9 K lanes - e7 p)&&&f8 lanes.length=f8 lanes.length:=by
 have t:=J2 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,d0 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=F9 m (by omega);have j:=F9 l (by simp at s;omega)
 have i:=k9 lanes.length (j9 K lanes) (e7 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=k9 lanes.length (j9 K lanes) (e7 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [x8 lanes.length _ i.1] at hg;rw [x8 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:f9 p idx <= f9 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [f9]
  | cons w ws ih=>simp only [List.cons_append,f9];exact Nat.add_le_add_left ih _
 omega
lemma Av {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (zt:K <= 15) (zi:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d0 M pairs lanes w) ->
   G2 M req (acc.reverse++l2)=true ->
   t6 (2^pairs.length - 1) (f8 lanes.length) (j9 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j9 K lanes - e7 (acc.reverse++l2),acc.reverse++l2⟩:f4) ∈
    C7 (2^pairs.length - 1) (f8 lanes.length) K req M ws (D6 true ws)
     acc.length (j9 K lanes - e7 acc.reverse) (b7 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold t6 at q;simp only [af,Bool.not_eq_true',ble_eq,beq_eq,i2] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:b7 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Ba o hnc
  unfold C7
  have zh:(!acc.isEmpty&&beq (b7 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (q2 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (b7 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d5,ac,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d5,↓reduceIte];have zs:acc.length=K:=Nat.beq_eq.mp h2;simp [zs] at zr;exact zr
   . simp only [d5,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [zh]
  change (⟨0,j9 K lanes - e7 acc.reverse,acc.reverse⟩:f4) ∈
   Bool.rec (motive:=fun _=>List f4) [] [⟨0,j9 K lanes - e7 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (q2 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (b7 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,d0 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:d0 M pairs lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d0 M pairs lanes x:=fun x hx=>o x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have zl:∀ x ∈ acc.reverse++l2,d0 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold t6 at i;simp only [af,Bool.not_eq_true',ble_eq,beq_eq,i2] at i
  have l:b7 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Ba zl hnc
  rw [Uk true (w::ws)];unfold C7;simp only [mem_append]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=List.any_eq_true.mp zd;have f:=List.all_eq_true.mp z1 r zm;rw [List.contains_iff_mem] at f;have zb:land r M=w.tt:=Nat.beq_eq.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [List.map_cons,List.nodup_cons] at zj;rw [List.map_append,mem_append] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (b7 true acc.reverse) (b7 true ws)=2^pairs.length - 1 :=
    Au hsub' h j l
   simp only [v,k,Nat.beq_refl,d5,ac,↓reduceIte]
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
    apply Nat.ble_eq.mpr;have hl:=i.1.1.1.2;simp only [List.length_append,List.length_reverse,length_cons] at hl;omega
   have n:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have zc:e7 (w::acc).reverse=e7 acc.reverse+w.c:=by
    rw [reverse_cons,Um];change e7 acc.reverse+(w.c+0)=_;omega
   have ze:Nat.sub (j9 K lanes - e7 acc.reverse) w.c =
     j9 K lanes - e7 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,d0 M pairs lanes x:=fun x hx=>by
    rw [reverse_cons,mem_append,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',d0 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(j9 K lanes - e7 (w::acc).reverse)&&&f8 lanes.length =
     f8 lanes.length:=by
    apply Sl zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (b7 true acc.reverse) w.s1=b7 true (w::acc).reverse:=by
    rw [reverse_cons,y2];change (b7 true acc.reverse)|||w.s1=(b7 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (b7 true (w::acc).reverse) (b7 true ws)=2^pairs.length - 1:=by
    apply Au hsub' m j;rw [n];exact l
   simp only [s,d5,↓reduceIte,z5,ze,i2,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [reverse_cons,append_assoc] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,d0 M pairs lanes x:=by
    simpa [reverse_cons,append_assoc] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
theorem Tf {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J}
  {A req:List ℕ}
  (za:v8 M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (zn:(k8 m60 j f K req M k).all
   (fun s=>!i5 M target z m60 j K true s.ls s.pz s.ws)=true) :
  N M A K req:=by
 have zv:=za;unfold v8 at za
 simp only [af,Bool.not_eq_true',beq_eq,ble_eq,i2,q8,
  decide_eq_true_eq,all_eq_true,ad,List.contains_iff_mem] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have xc:target≠0:=fun he=>by simp [he] at zt
 have xb:target≠M:=fun he=>by simp [he] at zr
 let pairs:=t0 M target (List.range i3)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R5 M target (List.range i3)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j1 (e4 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,xd⟩,_⟩:=t p hp
  have o:target&&&p.1=h9&&&p.1:=by
   rw [zq,Nat.and_assoc,Nat.and_comm M p.1,z1]
  refine ⟨z1,?_,?_,xd,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,d0 M pairs lanes w:=fun w hw=>K2 (zb w hw);apply Cf zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
 have zc:(⟨0,f - e7 l,l⟩:f4) ∈ k8 m60 j f K req M k:=by
  unfold k8;rw [zf,q,r]
  have h1:=Av zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [e7,b7] using h1
 have zd:∀ w ∈ l,d0 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map J.tt).Nodup:=m.sublist (i.map J.tt);have htr':=m7 hpor'
 have hcard_l:l.length <= K+1:=by
  have:=m8 htr';rw [toFinset_card_of_nodup zg,List.length_map] at this;omega
 have zw:=J2 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=F9 zd (by omega)
 have x:=k9 lanes.length (j9 K lanes) (e7 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:q0 (fun M'=>j6 M' A) lanes K 1 (f - e7 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have xe:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=List.mem_map.mp (z0 w (i.subset hw))
  have xa:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,Nat.and_assoc,Nat.and_comm M _,xe.1]
  rw [xa]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Bt (avM_fn:=fun M'=>j6 M' A) xc xb zk n K true 0
  (f - e7 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=List.all_eq_true.mp zn ⟨0,f - e7 l,l⟩ zc;change !i5 M target z m60 j K true 0 (f - e7 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem a9 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (i:(k8 m60 e h K req M (g6 M target lanes A)).all
   (fun s=>!i5 M target f m60 e K true s.ls s.pz s.ws)=true) :
  N M A K req :=
 Tf (J6 j) hL i
theorem e2 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (i:(k8 m60 e h K [] M (g6 M target lanes A)).all
   (fun s=>!i5 M target f m60 e K true s.ls s.pz s.ws)=true) :
  O M A K :=
 P3 (a9 j hL i)
theorem v3 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)}
  (j:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,b9 p.1 (p.2 - 1))
  (i:(k8 m60 e h K [] M (g6 M target lanes Z)).all
   (fun s=>!i5 M target f m60 e K true s.ls s.pz s.ws)=true) :
  b9 M K :=
 Bq (e2 j (fun p hp=>Sq (hL p hp)) i)
theorem Ay {M target e m60 h i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List J}
  (hI:f=g6 M target lanes A)
  (k:a1 M target e m60 h i K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (j:([⟨0,Nat.sub i (e7 f),f⟩]:List f4).all
   (fun s=>!i5 M target e m60 h K true s.ls s.pz s.ws)=true) :
  N M A K A:=by
 subst hI;exact x6 k hL j
theorem A6 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ} {j:List J}
  (hI:j=g6 M target lanes A)
  (k:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (i:(k8 m60 e h K req M j).all
   (fun s=>!i5 M target f m60 e K true s.ls s.pz s.ws)=true) :
  N M A K req:=by
 subst hI;exact a9 k hL i
theorem Bo {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {j:List J}
  (hI:j=g6 M target lanes A)
  (k:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,O p.1 A (p.2 - 1))
  (i:(k8 m60 e h K [] M j).all
   (fun s=>!i5 M target f m60 e K true s.ls s.pz s.ws)=true) :
  O M A K:=by
 subst hI;exact e2 k hL i
noncomputable abbrev m2 (h target e m60 f k:ℕ) (s:f4):Bool :=
 !i5 h target e m60 f k true s.ls s.pz s.ws
noncomputable abbrev t1 (h target e m60 f k:ℕ) (q:Bool×f4):Bool :=
 !i5 h target e m60 f k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev a4 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (k8 M60 GD BI K req M (g6 M T L A)).all (m2 M T NG M60 GD K)
theorem Uf {K m60 u:ℕ} {masks:List ℕ}
  (z1:a1 a7 h9 u m60 0 0 K []=true)
  (v:Z.all (fun x=>(land x a7==x)&&(x != 0)&&(x != a7))=true)
  (z0:(k8 m60 0 0 K [] a7 (g6 a7 h9 [] Z)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,N a7 (B m) K (B m)) :
  b9 a7 K:=by
 have f:=J6 (A:=Z) z1;have z:=f;unfold v8 at f
 simp only [af,Bool.not_eq_true',beq_eq,ble_eq,i2,q8,
  decide_eq_true_eq,all_eq_true,ad,List.contains_iff_mem] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,t⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=t0 a7 h9 (List.range i3)
 have o:∀ w ∈ g6 a7 h9 [] Z,d0 a7 pairs [] w :=
  fun w hw=>K2 (j w hw)
 apply Bq;apply P3;apply Cf z a3;intro l hl zs hz hp;obtain ⟨i,p⟩:=List.mem_filter.mp hl;have r:l.Sublist (g6 a7 h9 [] Z):=List.mem_sublists.mp i;obtain ⟨q,y⟩:=af _ _ ▸ p
 have n:(⟨0,0 - e7 l,l⟩:f4) ∈
   k8 m60 0 0 K [] a7 (g6 a7 h9 [] Z):=by
  unfold k8
  have h1:=Av (lanes:=[]) z2 (fun _ h=>by cases h)
   (g6 a7 h9 [] Z) [] l r
   (by simpa using k) (by simpa using o)
   (by simpa using q) (by simpa [t,f8,j9] using y)
  rw [t];simpa [e7,b7,f8,j9] using h1
 have h:=List.all_eq_true.mp z0 ⟨0,0 - e7 l,l⟩ n;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Sd v (every m hm) zs hz hp
abbrev aw:=[(3993615,9)]
abbrev ax:=[(27263080000,9)]
abbrev ay:=[(15267267470,9)]
abbrev az:=[(385971671,11)]
abbrev aF:=[(494260224,9)]
abbrev aN:=[(285283392,5)]
abbrev bc:=[(3994575,10)]
abbrev bd:=B 4094
abbrev be:=B 4093
abbrev bf:=B 4091
abbrev bg:=B 4031
abbrev bh:=B 4087
abbrev bi:=B 3967
abbrev bj:=B 3055
abbrev bk:=B 4079
abbrev bl:=B 4063
abbrev bn:=B 3583
abbrev bo:=B 4015
abbrev bp:=B 3839
abbrev bq:=B 3071
abbrev br:=B 4030
abbrev bs:=B 3999
abbrev bt:=B 3966
abbrev bu:=B 3579
abbrev bv:=B 3551
abbrev bw:=B 3838
abbrev bx:=B 3039
abbrev bz:=B 3582
abbrev bL:=B 2047
abbrev bR:=B 3963
abbrev ca:=B 3965
abbrev cb:=B 4027
abbrev cc:=B 3575
abbrev cd:=B 3951
abbrev ce:=B 3935
abbrev cf:=B 3067
abbrev cg:=B 4029
abbrev ch:=B 3959
abbrev ci:=B 3831
abbrev cj:=B 3070
abbrev ck:=B 3823
abbrev cl:=B 3567
abbrev cm:=B 2046
abbrev cn:=B 2015
abbrev co:=B 4023
abbrev cp:=B 3069
abbrev cq:=B 2031
abbrev cr:=B 3581
abbrev cs:=B 3063
abbrev ct:=B 3837
abbrev cu:=B 3835
abbrev cv:=B 3807
abbrev cw:=0xfffffffffffffffffffffffff
abbrev cx:=8726282760
abbrev cy:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cz:=2181570690
abbrev da:=17452565520
abbrev db:=4363141380
abbrev dc:=0x7ffffffffffffffffffffffff
abbrev dd:=67645734912
abbrev de:=1056964608
abbrev df:=0x7fffffffffffffff
abbrev dg:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev dh:=1090785345
abbrev di:=0xffffffffffffffff
abbrev dj:=34905131040
abbrev dk:=16106189775
abbrev dl:=64340868800
abbrev dm:=528347167
abbrev dn:=50466061295
abbrev dp:=258048
abbrev dq:=46171077355
abbrev dr:=0x820820820820820820820820820820820820820820820820820820820820
abbrev ds:=16515072
abbrev dt:=255652815
abbrev du:=67612438462
abbrev dv:=1835463
abbrev dw:=35299342912
abbrev dx:=0x820820820820
abbrev dy:=49392315310
abbrev dz:=405876762
abbrev ea:=39605844858
abbrev eb:=29041525888
abbrev ec:=0x7ffffffff
abbrev ed:=0x20820820
abbrev ee:=38654720874
abbrev ef:=122470405
abbrev eg:=3994575
abbrev eh:=0x20820820820820820820
abbrev ei:=11811340421
abbrev ej:=0x820820
abbrev ek:=0x3014821836047853c75486ca84b4ce6507d169681789d
abbrev el:=0xffffffffffffff
abbrev em:=0xfffffffffffffff
abbrev en:=11811209349
abbrev eo:=48318566445
abbrev ep:=29113631877
abbrev er:=11811205835
abbrev es:=0x820820820820820820
abbrev et:=33814218719
abbrev eu:=33806092255
abbrev ev:=4294980426
abbrev ew:=391906775
abbrev ex:=255652800
abbrev ey:=0x20820820820820820
abbrev ez:=53435636800
abbrev fa:=62159822400
abbrev fb:=137376586
abbrev fc:=32715696000
abbrev fd:=16110120975
abbrev fe:=15032386446
abbrev ff:=118276229
abbrev fg:=16110060495
abbrev fh:=0x8408018827837c48c57868877c884980a8cb84c7cd80e78f8908d17928138948557d68d78588997da79b81c8dd
abbrev fj:=50466058287
abbrev fk:=39594306362
abbrev fl:=34359753322
abbrev fm:=28018132100
abbrev fo:=15267324814
abbrev fp:=11811324033
abbrev fq:=520222687
abbrev fr:=0x20820820820
abbrev fs:=41876093415
abbrev ft:=0x6007016426c368474528728840d40e6126937146d565675789f8a0
abbrev fu:=0x6006c16427036847453063c734840938a44b40d3ce6127136d469565675769971a71b85f8608a1
abbrev fv:=0x20820820820820
abbrev fw:=0xfffffffff
abbrev fx:=0x820820820
abbrev fy:=0x20820820820820820820820820820
abbrev fz:=15032443790
abbrev ga:=0x6007016826c364474528740d6126536946d571675771989f
abbrev gb:=494260224
abbrev gc:=27263080000
abbrev gf:=15032443776
abbrev gg:=0x4805014c25435845c53063873483c940a44b69981f
abbrev gh:=0x3c03413823034044452468527d38147958968d77987d981a85b89c8dd85e
abbrev gi:=0x3c03413823034044452465526d885e
abbrev gj:=503441310
abbrev gk:=234939264
abbrev gl:=221564928
abbrev gm:=44023582761
abbrev gn:=520222656
abbrev gp:=511303710
abbrev gq:=1864135
abbrev gr:=67612438400
abbrev gu:=63250345600
abbrev gv:=60129775104
abbrev gw:=37581109440
abbrev gx:=37581107235
abbrev gy:=32715573150
abbrev gz:=0x1431442c92ca44f4505d55d675b75c8e18e2
abbrev ia:=357913920
abbrev ib:=255651855
abbrev ic:=184595136
abbrev ie:=122422405
abbrev ig:=7516193223
abbrev ii:=2929355
abbrev ij:=67612434432
abbrev ik:=45097331370
abbrev il:=29113451653
abbrev im:=29108470917
abbrev io:=453097152
abbrev ip:=0x1c01812822432042c534c40e6526137146d56967577de8a0
abbrev iq:=0x7803017821834846058c64476082c95ca74b7cc7ce44f4d06518526538d47557566d78187d979a81b8dc79d89e860
abbrev ir:=0x78030178218348460580638778878950a68b7cc7ce7cf4d06518527d38147957966d78987d985a81b79c79d8de8a0
abbrev it:=0x1807816021833044852468476c83ca54b6cc80d68e60f6905116128937146d56966978587d97da79b81c89d8df8a0
abbrev iu:=385971671
abbrev iv:=374865942
abbrev iw:=318768339
abbrev ix:=117469639
abbrev iy:=46892497600
abbrev iz:=45097331328
abbrev ja:=3993615
abbrev jb:=29444015808
abbrev jc:=13958696973
abbrev jd:=11811160779
abbrev je:=0x1432c944f7927d38148d589685775b
abbrev jf:=0x10128740d59371989f
abbrev jg:=7516221447
abbrev jh:=4700767066
abbrev ji:=4697621338
abbrev jj:=0x3011824836047857864472c85c974a8cb44e4cf6507d17927d38d48d56968177987d981a8db8dc85d8608e2
abbrev jk:=0x2405413c26c38446c528658740870988a84b40c50d68f81069189289381461579671785871975b8dc89f8e1
abbrev jl:=0x20820
abbrev jm:=453097179
abbrev jn:=436315776
abbrev jo:=184595147
abbrev jp:=0x820820820820820820820
abbrev jq:=0x4c05015824835445c55065875484c948a5cb58c54d48e50f4d05d16526937146156d67577de81f8a08a1
abbrev jr:=62159818752
abbrev js:=38654716714
abbrev jt:=29127
abbrev ju:=13962104845
abbrev jv:=11811995653
abbrev jw:=10737598596
abbrev jx:=0x7fffffe00e01c01e00e00f01c0380e03c00e00780700f003803801c0021c208040082040100804220
abbrev jy:=0x7ffffe000000000000000000000000000000000000000000000000003ffc000000000000000000000
abbrev jz:=0x7ffffe00000000000000000000000000000000000000000000000000021c000000000000000000000
abbrev ka:=0x7ff821fff040041fff02002000000003fff004002008fffc020010023c03800700020408600018000
abbrev kb:=0x7ff801fff000001fff00000000000003fff000000000fffc000000003e03c00780000000e00038000
abbrev kc:=0x7ff801fff000001fff00000000000003fff000000000fffc000000003c03800700000000600018000
abbrev kd:=0x700601ffffffffe1c01c00c0380601803801c00600c00e00700700300010638802001020010400010
abbrev ke:=0x7006000000000001c01c00c0380601803801c00600c00e007007003000139c7002001020010400010
abbrev kf:=0x7006000000000001c01c00c0380601803801c00600c00e00700700300010000002001020010400010
abbrev kg:=0x4097fe012014024112112ffe208421042061037ff88308104084082081e2104001c08102006010882
abbrev kh:=0x40900001201402411211200020842104206103000083081040840820801e104002308102019010882
abbrev kk:=0x409000012014024112112000208421042061030000830810408408208002104000008102000010882
abbrev kl:=0x242484484508908484484284953ff2a89204901481502485285243ffc841082210800700222080003
abbrev km:=0x242484484508908484484284950002a8920490148150248528524200084108221080388022208003c
abbrev kn:=0x242484484508908484484284950002a89204901481502485285242000841082210800000222080000
abbrev ko:=0x120a422412824822412411424a4a9ffc4912488a4fff124094092054042084110840000e000188441
abbrev kp:=0x120a422412824822412411424a4a90004912488a48001240940920540420841108400071000e48441
abbrev kq:=0x120a422412824822412411424a4a90004912488a48001240940920540420841108400000000008441
abbrev kr:=7516221895
abbrev ks:=0x84109108fff211008808809ffe14852040820410420810bffe0850861001c0421038000444100c00
abbrev kt:=0x841091080012110088088080021485204082041042081080020850861002304210c4000444107000
abbrev ku:=0x84109108001211008808808002148520408204104208108002085086100000421000000444100000
abbrev kv:=0x18030030070060030030031fffffffc00c00600300e00300380180382084008842c78f1888020100
abbrev kx:=0x180300300700600300300300000000000c00600300e003003801803820840088423870e888020100
abbrev ky:=0x180300300700600300300300000000000c00600300e0030038018038208400884200000888020100
abbrev kz:=0x10010820821ffe820fff41100100401008fffa012044022013ffe8110800070380102040600000c0
abbrev la:=0x10010820820000820000411001004010080002012044022010000811080008844010204180000300
abbrev lc:=0x10010820820000820000411001004010080002012044022010000811080000000010204000000000
abbrev ld:=0x600c00c00801800c00c00c0100401bffffffffffff000c004006004000010000004080999e41004
abbrev lf:=0x600c00c00801800c00c00c01004018000000000000000c004006004000010000004080666181004
abbrev lg:=0x600c00c00801800c00c00c01004018000000000000000c004006004000010000004080000001004
abbrev lh:=0x180200300600600300300200c03004003001800801ffffffffffffc00400000010000100106733c
abbrev li:=0x180200300600600300300200c030040030018008010000000000000004000000100001001058cc3
abbrev lj:=0x180200300600600300300200c030040030018008010000000000000004000000100001001040000
abbrev lk:=0x7fe000000000000000ffe000000000000007ff80000000000000001fc000003f0000001f000000
abbrev ll:=0x7fe000000000000000ffe000000000000007ff80000000000000001e0000001c00000006000000
abbrev lm:=0x4805015824c35445c53063874083493ca44b40d3ce6126937146556d67576d96da71b81f8a08a1
abbrev ln:=0x3803013c23434044455064875484c958a5cb3cc38d6926136d46557167576586d96da81e81f860
abbrev lp:=528222175
abbrev lq:=511180830
abbrev lr:=402731866
abbrev lu:=357827904
abbrev lv:=269484370
abbrev lw:=251719695
abbrev lx:=117490821
abbrev ly:=117469632
abbrev lz:=0x20000040040000020020000000000000040020080000020010020200400080020408800020000
abbrev ma:=0x20000040040000020020000000000000040020080000020010020000000000020408000000000
abbrev mb:=0x1ffffffffe000000000000000000000000000000000000000000003fff800000000000000000
abbrev md:=0x1ffffffffe000000000000000000000000000000000000000000000638800000000000000000
abbrev me:=0x1e00e01c01e00e00f01c0380e03c00e00780700f003803801c03de0208040082040100804220
abbrev mf:=0x1e00e01c01e00e00f01c0380e03c00e00780700f003803801c00000208040082040100804220
abbrev mg:=3158858
abbrev mh:=0x820820820820820
abbrev mi:=0x60018160230348478570628748840958a88b6cc40d6ce5508516525937147d769881d81e89f
abbrev mj:=0x3017821834846056064478c82c95ca74b7ce44f4d06517927d38148d581669785a75b8dc8a0
abbrev ml:=0x3014821836047857864475c82c974a8cb4ce44f6507d15d56968177987d981a8db8dc85d8e2
abbrev mm:=0x18078130260348418528688740870958a48b40c80d68f5105118d37555d671885975c89e8e2
abbrev mo:=59978772535
abbrev mq:=4298125322
abbrev mr:=0xffe000000000001ffc000000000000000000003ffc0000000003f00000fc000000007c00
abbrev ms:=0xffe000000000001ffc000000000000000000003ffc0000000001c0000038000000000c00
abbrev mt:=0x7927d38148558968d77987d981a85b89c8dd
abbrev mu:=0x3c03413823034044455464c750848958a5cb8527d38147958968d78587d981a79b89c8dd
abbrev mv:=0x3803013c23434044455064875484c958a5cb54c50d4ce48f5905d16986996da81e81f860
abbrev mw:=0x2801811c22432042c57066076486c968a74b40c40d40e6526937146d561675789e89f8a0
abbrev mx:=511303680
abbrev my:=2928651
abbrev mz:=251720655
abbrev nd:=238608384
abbrev nf:=184594443
abbrev ng:=0x1ffe000fff00000000000000fff8000000000003ffe00000000f87c0000001e00003c0
abbrev nh:=0x1ffe000fff00000000000000fff8000000000003ffe0000000070380000000600000c0
abbrev ni:=0x6007016427436846c52872882c940d40e44f7928937d48d581685769971a81f8a0
abbrev nj:=0x6006c16426837047453063c734838940a44b38d3ce6126936d465571675785f860
abbrev nl:=0x1c01812822032442c524828934c40e40f6526137146956d67576da71b7de8a08a1
abbrev nm:=7720989
abbrev nn:=0xfffff
abbrev np:=906194304
abbrev nq:=822287424
abbrev nr:=64424759100
abbrev nt:=460173339
abbrev nv:=38654709800
abbrev nx:=33806217247
abbrev ny:=32715694080
abbrev nz:=30064887552
abbrev oa:=25081939415
abbrev ob:=16361718735
abbrev oc:=16110121920
abbrev od:=11811946629
abbrev oe:=10838130820
abbrev og:=0x3011824836047854863c72485496ca84b3ce4cf6507d15546968176da89d860
abbrev oh:=835717
abbrev oi:=0x9669a5965965924a69a28a28a28a28a238e38e38a59659669a69a69a69a6
abbrev oj:=0x218a28a38e59659658e2
abbrev ol:=0xc10c21033063c734840938a44b40d3ce5535545956d96da71b85f8608a1
abbrev oo:=0x41040001000001040040041000041000000001001000000041000041040
abbrev oq:=0x41001000001001041000041001001000040000001040000041000001040
abbrev os:=0x40001001040000040000040000001041000000001000040000000000000
abbrev ot:=0x40000000041040001000040041000001000000000040001000041000001
abbrev ou:=0x1fffffffc00000000000000000000000000000000000fffff000000000
abbrev ov:=0x1fffffffc00000000000000000000000000000000000c78f1000000000
abbrev ow:=0x1041040000041040041000000001041001001040041040040040000001
abbrev ox:=0x1040040040000001041041040000000000000040001001001040000000
abbrev oy:=0x1040000001041041001001041040040000040000001041001001041040
abbrev oz:=62415
abbrev o0:=9663856645
abbrev o2:=4429193994
abbrev o4:=4298113866
abbrev pa:=426088000
abbrev pb:=0xffffffff
abbrev pc:=0x40001000040000040000041041000000001000000001000001040001
abbrev pd:=0x3ff0000000000000000000000001ffc000000000003f8000000003f
abbrev pe:=0x3ff0000000000000000000000001ffc000000000000700000000003
abbrev pf:=0x1001040000001000041041001000001040001000001041000041001
abbrev pg:=57797726208
abbrev ph:=46171077312
abbrev pk:=45771
abbrev pl:=39594306304
abbrev pm:=30064772892
abbrev pn:=23991418902
abbrev po:=16110059535
abbrev pp:=16106188815
abbrev pt:=15032442894
abbrev pu:=14176800768
abbrev pv:=0x1c02412021832842c53463c738830940a44b4d25536586d97de85f
abbrev pw:=0x1431442c92ca44f4507927d38148d58568977987d981a89b8dc85d
abbrev px:=0x40001000000041000001040040040040000000040000041041040
abbrev py:=0x40000000000041000000040040041000000040000040041000041
abbrev ra:=0xffc0000000007ff000000000000000000000000007f000fc0000
abbrev rb:=0xffc0000000007ff000000000000000000000000000e000180000
abbrev rc:=7454748
abbrev rd:=2929344
abbrev re:=1863687
abbrev rf:=0x3ffffffffffff0000000000000000000000000000ffffc0000
abbrev rg:=0x3ffffffffffff0000000000000000000000000000999e40000
abbrev rh:=486659904
abbrev ri:=469878528
abbrev rj:=453095451
abbrev rk:=436315802
abbrev rl:=426086400
abbrev rm:=419534400
abbrev rn:=369190272
abbrev ro:=369100182
abbrev rp:=137376576
abbrev rq:=118276224
abbrev rr:=9663713289
abbrev rt:=12483
abbrev ru:=0x6007016826c364474528760c64d68e6cf71075159371989f
abbrev rv:=0x4805014c25835445c53063873484093ca44b69971b81f8a1
abbrev rx:=66521915200
abbrev ry:=66521911296
abbrev rz:=61069299200
abbrev sc:=58888249398
abbrev sd:=57797729600
abbrev se:=50164064256
abbrev sf:=45067
abbrev sg:=41876090919
abbrev sh:=39728599077
abbrev si:=3933135
abbrev sj:=32723558430
abbrev sk:=31632656192
abbrev sl:=31625170944
abbrev sn:=31146116957
abbrev so:=31138631709
abbrev sp:=30064887580
abbrev sq:=30064885788
abbrev sr:=28018132096
abbrev ss:=28018001024
abbrev su:=25082032151
abbrev sv:=1864128
abbrev sw:=1573254
abbrev sx:=15267323918
abbrev sy:=15267267470
abbrev s2:=15267266574
abbrev s3:=15036112896
abbrev s4:=15036055566
abbrev s5:=13962051597
abbrev s6:=12884902668
abbrev s8:=0x3016021834847853c76c854a84b64e4d07d171489781d
abbrev s9:=0x41001001040040040000000000001000000000000000
abbrev ta:=906194358
abbrev tb:=903306560
abbrev tc:=391999511
abbrev td:=251720640
abbrev te:=0x6007016827436446c52872c940d44f5935d589f8e1
abbrev tf:=0x6006416827437046c52c944f7927d38148d5896857
abbrev tg:=786627
abbrev th:=4697694976
abbrev ti:=3461133
abbrev tj:=0xffffffffffffc00000000000000000003ffff
abbrev tk:=0xffffffffffffc00000000000000000002733c
abbrev tm:=68702961600
abbrev tn:=63265546240
abbrev tp:=58254
abbrev tq:=52345110528
abbrev tr:=49392126894
abbrev ts:=40802344998
abbrev tu:=35165116480
abbrev tv:=32715573120
abbrev tw:=31146235712
abbrev tx:=31138633565
abbrev ty:=15036112910
abbrev tz:=145635
abbrev ua:=13048945
abbrev ub:=11811205824
abbrev uc:=11811205131
abbrev ud:=0xffffffffffffffffffffffffffffffffffff
abbrev ue:=0x8618a28a28a2
abbrev uf:=0x7927d38148558968d7
abbrev ug:=0x4864c750854958a5cb
abbrev uh:=0x1432c944f5d575b8e1
abbrev ui:=5506389
abbrev uj:=419532800
abbrev uk:=402731840
abbrev ul:=402731610
abbrev um:=385971648
abbrev uo:=170434560
abbrev uq:=137375754
abbrev ur:=118276101
abbrev ut:=117490816
abbrev uu:=216372
abbrev uv:=50365569
abbrev uw:=45760
abbrev ux:=3670030
abbrev uy:=0x1c01812022432842c534c4d26587de
abbrev uz:=0xc22483ce5547987d985a81b89c8dd
abbrev va:=0x218a69a69a59659a69a69a68e4861
abbrev vb:=664697319
abbrev vc:=234938382
abbrev vd:=119304640
abbrev ve:=0x1001040041041041000000040000
abbrev vf:=65498505085
abbrev vg:=61218459705
abbrev vh:=53435633664
abbrev vi:=46892494891
abbrev vj:=46182346795
abbrev vk:=45801971712
abbrev vl:=42530404800
abbrev vm:=40802344960
abbrev vn:=38654717994
abbrev vo:=32723558400
abbrev vp:=31625172800
abbrev vq:=29444126400
abbrev vr:=27262977600
abbrev vs:=25082033623
abbrev vt:=18270520320
abbrev vu:=15270936576
abbrev vv:=13962104832
abbrev vw:=13958696960
abbrev vx:=11929387141
abbrev vy:=11811995776
abbrev vz:=11811340293
abbrev wc:=11811192961
abbrev wd:=10737418372
abbrev we:=0x41041041040000001041041000
abbrev wf:=0x41041000000000040041001000
abbrev wg:=0x249249248e38638e38e4924862
abbrev wh:=0x20820820820820820820820820
abbrev wi:=0x1041041000001
abbrev wj:=1048898
abbrev wk:=0xfffe338618e1c301108044008
abbrev wl:=0xfff9000ff084fe2ec02110060
abbrev wm:=0xfff8000ff000fe0fe000300e0
abbrev wn:=0xfff8000ff000fe0ec00010060
abbrev wo:=0xfff000000000000ff00000000
abbrev wp:=0xfff0000000000001100000000
abbrev wq:=0xfe0003f904fe208e084180180
abbrev wr:=0xfc0003f800fe000f000380380
abbrev wt:=0xfc0003f800fe000e000180180
abbrev wu:=0xc3ffc84183081840334200408
abbrev wv:=0xc38ffc61861838c1018e22204
abbrev ww:=0xc3800061861838c10e7222204
abbrev wx:=0xc3800061861838c1000222204
abbrev wy:=0xc000084183081840cc4200408
abbrev wz:=0xc000084183081840004200408
abbrev xd:=0x9124bee50a1853f4883012203
abbrev xe:=0x912480e50a18520488c81221c
abbrev xf:=0x912480e50a185204880012200
abbrev xg:=0x449254aabf284942221001891
abbrev xh:=0x449254aaa0284942221006491
abbrev xi:=0x449254aaa0284942221000091
abbrev xj:=0x448a5bf2957f28c2440180221
abbrev xk:=0x448a5a02954028c2440640d21
abbrev xl:=0x448a5a02954028c2440000021
abbrev xm:=0x3ffff
abbrev xn:=0x30410bffff060430110a66440
abbrev xo:=0x3041080000060430110999840
abbrev xp:=0x3041080000060430110800040
abbrev xq:=0x2a57e5186fe385180c1082042
abbrev xr:=0x2a5025186023851813108d042
abbrev xt:=0x2a50251860238518001080042
abbrev xu:=0x23ffc8000005fc20ee0111030
abbrev xv:=0x20413ff04086043122ce64080
abbrev xw:=0x20410000408604312231a4080
abbrev xx:=0x2041000040860431220024080
abbrev xy:=0x2000080000040020110111040
abbrev xz:=0x2000080000040020000111000
abbrev ya:=0x1869be1451830618807088922
abbrev yc:=0x1869821451830618808c88922
abbrev yd:=0x1869821451830618800088922
abbrev ye:=0x1020802fffff020000082dd04
abbrev yf:=0x1020802000000200000812204
abbrev yg:=0x1020802000000200000800004
abbrev yh:=0x1000040000041041040000000
abbrev yi:=5368729920
abbrev yj:=4432331594
abbrev yk:=4298126144
abbrev yl:=0xc30c41861fffff000040064c
abbrev ym:=0xc30c418610000000004005b3
abbrev yn:=0xc30c41861000000000400400
abbrev yo:=0xc1846103041fff001004119c
abbrev yp:=0xc18461030410000010041163
abbrev yq:=0xc18461030410000010041100
abbrev yr:=0x3ffc0000001fc00ff0000070
abbrev yu:=0x3ffc0000001fc00ee0000030
abbrev yv:=0x3ffc00000000000ff0000000
abbrev yw:=0x3ffc00000000000330000000
abbrev yx:=0x200000104002081084200200
abbrev yy:=0x200000104002080084000000
abbrev yz:=0x41000001000000001000000
abbrev zd:=0xffc00000000000ffc00000
abbrev ze:=0xffc0000000000018c00000
abbrev zf:=0xe338618e1c30ee08044008
abbrev zg:=0xe338618e1c300008044008
abbrev zh:=0x7c0000fc000001f000f000
abbrev zi:=0x7c0000fc000000c0002000
abbrev zj:=0x1040041041041000001001
abbrev zk:=0x1000000840021202120080
abbrev zl:=0x1000000840020002100000
abbrev zm:=922975735
abbrev zn:=855850176
abbrev zo:=452986587
abbrev zp:=405799770
abbrev zq:=402727706
abbrev zr:=402723392
abbrev zt:=391905303
abbrev zu:=352408896
abbrev zv:=221565760
abbrev zw:=151032384
abbrev zx:=134230858
abbrev zy:=119275975
abbrev zz:=117489797
abbrev L0:=117457029
abbrev L2:=100713604
abbrev L4:=0xa229259249a79249a5964
abbrev St:=0x3ff00000000000ffc0000
abbrev aa0:=0x3ff00000000000ce40000
abbrev aa1:=0x3e00000001f000f80001f
abbrev aa2:=0x3e00000001f0003000003
abbrev aa3:=0x3c000000000000fc00000
abbrev aa4:=0x3c0000000000007000000
abbrev aa5:=786565
abbrev aa6:=7340060
abbrev aa7:=5591061
abbrev aa8:=3461965
abbrev aa9:=0x41040000001041040001
abbrev ab0:=0x40041000001001001041
abbrev ab1:=0x40040040000000001000
abbrev ab2:=0x40040000001000001001
abbrev ab3:=0x40001001041040040040
abbrev ab4:=0x40000001000040040040
abbrev ab5:=0x3ffff0000000003ffc00
abbrev ab6:=0x3ffff000000000266400
abbrev ab7:=0x29a699648e38e4924924
abbrev ab8:=0x289e59649248e68e4923
abbrev ab9:=0x228e49249239229628a2
abbrev ac0:=0x219249249648e1964864
abbrev ac1:=0x1f0003f00000007c0f00
abbrev ac2:=0x1f0003f0000000180200
abbrev ac3:=0x1041041040040041000
abbrev ac4:=0x1000001041041000040
abbrev ac5:=0x1000000000000000000
abbrev ac6:=(sf,5)
abbrev ac7:=(jn,6)
abbrev ac8:=(ja,8)
abbrev ac9:=(gx,6)
abbrev ad0:=(pk,6)
abbrev ad1:=(jg,6)
abbrev ad2:=(ic,6)
abbrev ad3:=(fa,10)
abbrev ad4:=(715,5)
abbrev ad5:=(nf,6)
abbrev ad6:=(jd,5)
abbrev ad7:=(gu,9)
abbrev ad8:=(gk,6)
abbrev ad9:=(oz,9)
abbrev ae0:=(fz,8)
abbrev ae1:=(er,7)
abbrev ae2:=(dv,7)
abbrev ae3:=(37449,5)
abbrev ae4:=(29120,5)
abbrev ae5:=(fs,10)
abbrev ae6:=(dy,10)
abbrev ae7:=(uw,5)
abbrev ae8:=(tp,6)
abbrev ae9:=(iw,6)
abbrev af0:=(gw,6)
abbrev af1:=(gm,6)
abbrev af2:=(dv,6)
abbrev af3:=(53261,5)
lemma g5:Z.all (fun x=>(Nat.land x a7==x)&&(x != 0)&&(x != a7))=true:=by decide +kernel
lemma h8:Z.Nodup:=by decide +kernel
abbrev Rh:List (ℕ×ℕ):=[]
abbrev Ri:List (ℕ×ℕ):=[]
abbrev Rj:=[(sv,6),(jt,6),(re,6),af2]
abbrev Qe:List (ℕ×ℕ):=[]
abbrev Qf:=[ac7]
abbrev Qi:List (ℕ×ℕ):=[]
abbrev Ii:=[(rd,6)]
abbrev Ej:=[ad5,ac7,ae9,ad2,ad0,(104025,6),(rk,7),(rj,7),(285283392,5),(jo,8)]
abbrev Qn:List (ℕ×ℕ):=[]
abbrev Qm:List (ℕ×ℕ):=[]
abbrev Fv:=[(sw,5),(tg,5)]
abbrev Eu:=[ad5,ac7,(iw,7),ad2,ad0,(104025,6),(rk,7),(rj,7)]
abbrev Ev:=[ad5,ac7,ae9,ad2,ad0,(104025,6),(rk,7),(rj,7)]
abbrev Qg:=[(ti,6)]
abbrev Qu:List (ℕ×ℕ):=[]
abbrev Qh:=[(jt,6),(ly,5)]
abbrev Dx:=[ad2,(sv,6),ad8,(gl,7),(rd,6),(nd,6),(zv,7),(vd,7)]
abbrev Dy:=[ad2,(sv,6),ad8,(gl,6),(rd,6),(nd,6),(zv,7),(vd,7)]
abbrev Qj:List (ℕ×ℕ):=[]
abbrev Qk:=[(ic,8)]
abbrev Ql:=ay
abbrev Qo:=aN
abbrev Qp:=ay
abbrev Qq:=[(s6,5)]
abbrev Qr:List (ℕ×ℕ):=[]
abbrev Qs:=[(fz,9)]
abbrev Qt:List (ℕ×ℕ):=[]
abbrev Qv:=[(s6,5),(fe,7),(vc,5),ae8]
abbrev Qw:=[(fe,7)]
abbrev Fn:List (ℕ×ℕ):=[]
abbrev Fo:=[(tr,8),(ik,8)]
abbrev Fp:=[(fz,9)]
abbrev Fq:=[(tq,5)]
abbrev Fr:=[(ik,8)]
abbrev Fs:=[(fe,8)]
abbrev Ft:=[(ik,8),(fe,7),(910,5),(pt,6)]
abbrev Fu:=[(ij,10),(ta,10)]
abbrev Fw:=[ad4,(ux,5),ae2]
abbrev Fx:=[(tp,7),(ri,7),(rn,7)]
abbrev Fy:=[(ij,10),(nr,10)]
abbrev Fz:=[(s4,8)]
abbrev Ga:=aw
abbrev Gb:=aw
abbrev Gc:List (ℕ×ℕ):=[]
abbrev Gl:List (ℕ×ℕ):=[]
abbrev Ef:=[(ty,8),ac8,(ux,5),(rr,5),ac6,ad1,(po,8),(pt,6),(jc,8)]
abbrev Eg:=[(ty,8),ac8,(ux,5),(rr,5),ac6,ad1,(po,8),(pt,6)]
abbrev Gd:=[(gj,10),(fc,10)]
abbrev Ge:=[(rn,7),(zu,7),(jt,7),(iw,7)]
abbrev Gf:=[(vv,7),(ti,7)]
abbrev Gg:=[(gy,10),(ny,9)]
abbrev Gh:=[(se,9),ae6]
abbrev Gi:=[(sx,9)]
abbrev Gj:=[(65431392000,10)]
abbrev Gk:=[(rk,7),ae8,(ro,6),(503441280,8)]
abbrev Dk:=[(gy,9),(np,8),(s2,6),(uu,6),(pm,6),(sq,6),(gv,6),(sp,8),ae0,ad7,(gj,9),(sc,9),ae6]
abbrev Lc:=[(ri,8)]
abbrev Dv:=[(ri,7),(rn,7),(tv,7),ac7,(gf,7),(gk,7)]
abbrev Dw:=[(ri,7),(rn,7),(tv,7),ac7,(gf,6)]
abbrev Eo:=[(gy,9),(np,8),(s2,6),(uu,6),(pm,6),(sq,6),(gv,6),(sp,8),ae0,ad7,(gj,9),(sc,9),(fc,10)]
abbrev Ep:=[(gy,9),(np,8),(s2,6),(uu,6),(pm,6),(sq,6),(gv,6),(sp,8),ae0,ad7,(gj,9),(sc,9)]
abbrev Gm:List (ℕ×ℕ):=[]
abbrev Gn:List (ℕ×ℕ):=[]
abbrev Dz:=[af3,(vw,5),(151589,5),(sh,6),(gm,7)]
abbrev Ea:=[(sh,6),af1]
abbrev Eh:=[ad1,(pt,6),(eo,9),(vm,5),(49392312366,9),ac9]
abbrev Ei:=[ad1,(pt,6),(eo,9),ac9]
abbrev Go:=[(fj,10)]
abbrev Gp:=[(fj,10)]
abbrev Gq:=[(tp,7),(jt,7),ae7,ae4]
abbrev Gr:=[ad9]
abbrev Gs:=[ae5,ad9]
abbrev Gt:=aw
abbrev Gu:=aN
abbrev Gv:=[(gq,9)]
abbrev Gw:=aw
abbrev Gx:=[ac8,(si,8),(gq,8),(910,5),ad4,(re,6),(jt,6)]
abbrev Gy:=[ae6,ae5]
abbrev Gz:=[ad0,ad6,(ub,5),(uc,5)]
abbrev Ec:=[af1,af0,ac9,(tz,6),ad0,(iz,6),ad6,ae1,ad4,(ik,8),ac6]
abbrev Eq:=[af1,af0,ac9,(tz,6),ad0,(iz,7),ad6,ae1]
abbrev Er:=[af1,af0,ac9,(tz,6),ad0,(iz,6),ad6,ae1]
abbrev Ha:=[(kr,9)]
abbrev Hb:=[ad9]
abbrev Hc:=[(jc,8)]
abbrev Hd:=[(jc,8)]
abbrev He:=[ad1,ae1,(rt,5),(yi,5),af3,ac6,ae3,(kr,8)]
abbrev Hf:=[(pp,9)]
abbrev Hg:=[ae7,(my,7),(rd,6)]
abbrev Hh:=[ae1,(ig,7),(gf,7),ad9]
abbrev Hi:=[(pp,9)]
abbrev Ed:=[ae0,(s6,5),(rr,5),ac6,(rt,5),(910,5),ad4,ad1,(ig,7),(jc,8),ae3]
abbrev Ee:=[ae0,(s6,5),(rr,5),ac6,(rt,5),(910,5),ad4,ad1,(ig,7)]
abbrev Di:=[ae1,(kr,8),ad6,(uc,5),(ub,5),ad1,ae8,ad0,(jt,6),ae0,(gf,6),(ig,6),(rt,5),(yi,5),af3,ac6,ae3]
abbrev Dj:=[ae1,(kr,8),ad6,(uc,5),(ub,5),ad1,ae8,ad0,(jt,6),ae0,(gf,6),(ig,6)]
abbrev Dt:=[(sg,8),(ts,6),af1,(sh,6),(gw,7),ac9,(tz,6),(dq,9),(dk,10),ae5]
abbrev Du:=[(sg,8),(ts,6),af1,(sh,6),af0,ac9,(tz,6),(dq,9),(dk,10)]
abbrev Em:=[(rn,7),ae7,ae4,ac7,ad8,(rh,9),(gk,7),(io,8)]
abbrev En:=[(rn,7),ae7,ae4,ac7,ad8,(rh,9)]
abbrev Ek:=[(nd,6),(gl,7),ad5,ac8,(lw,7)]
abbrev El:=[(nd,6),(gl,6),ad5,ac8,(lw,7)]
abbrev Hj:=aF
abbrev Hk:=[(mx,9)]
abbrev Hl:=aF
abbrev Hm:=[(mx,9)]
abbrev Hn:=aF
abbrev Ho:=[(ib,9),(gl,6),(lw,7),(uj,5),(gb,8),(mx,8)]
abbrev Hp:=[(iv,7),(357912576,7),(re,7)]
abbrev Hq:=[(gp,10),(tc,10)]
abbrev Hr:=[(nm,9)]
abbrev Hs:=aw
abbrev Ht:=aw
abbrev Hu:=[(nm,9)]
abbrev Hv:=[(my,7),(uo,5),(rl,7),(rj,8)]
abbrev Dr:=[ac8,(nm,8),(ux,5),ac6,(aa6,5),(gp,9),(nt,10)]
abbrev Ds:=[ac8,(nm,8),(ux,5),ac6,(aa6,5),(gp,9)]
abbrev Hw:=[(ti,7),(my,7),(uo,5),(gl,7),(lw,8),(nd,6)]
abbrev Hx:=[(nt,10),(ib,10)]
abbrev Hy:=[(gb,8),(nm,8),(gp,9),(aa7,6)]
abbrev Hz:=[(gp,10)]
abbrev Ia:List (ℕ×ℕ):=[]
abbrev Ib:=[(gp,9)]
abbrev Km:=[ae2]
abbrev Dg:=[(gb,8),(nm,8),ac8,(vc,5),(mx,8),ad5,(lw,7),(aa7,6),(rc,6),(iv,6),(rl,6),(lq,7),(zt,8)]
abbrev Dh:=[(gb,8),(nm,8),ac8,(vc,5),(mx,8),ad5,(lw,7),(aa7,6),(rc,6),(iv,6),(rl,6),(lq,7)]
abbrev Ic:=[(eg,10),(jo,9)]
abbrev Id:=[(ti,7),(ii,9),ae8,(sv,7)]
abbrev Ie:=[ae8,(lw,8),(jo,9),ad8]
abbrev If:=[(eg,10),(mz,10)]
abbrev Dl:=[ad5,(ix,7),(gl,7),(eg,10),(jo,8),(zw,5)]
abbrev Dm:=[ad5,(ix,7),(gl,7),(eg,10)]
abbrev Ig:=[(gf,6),(s3,6)]
abbrev Ih:=[(ex,10)]
abbrev Ij:=[(lw,7),(ix,7),(jo,8),ad8]
abbrev Ik:=[(ex,9),(ib,9),ad8,(gl,6),ad2,(vd,7),(ix,7),af2,(zw,5),(jo,8),(mz,9)]
abbrev Il:=[(re,8)]
abbrev Im:=[(re,7),(ii,8),(sv,6),af2,(3727374,7)]
abbrev In:=bc
abbrev Io:=bc
abbrev Ip:=[ad9]
abbrev Iq:=bc
abbrev Ir:=[(ib,10)]
abbrev Is:=[(gq,8),(ex,9),ad8,ad2,(ti,6),af2,ae8,ad0,ac8]
abbrev It:=[ad6]
abbrev Iu:=ax
abbrev Iv:=[(vq,10)]
abbrev Iw:=[(jr,9)]
abbrev Ix:=ax
abbrev Iy:=[(nz,7)]
abbrev Iz:=[(iy,10)]
abbrev Ja:=ax
abbrev Jb:=[ad7,(gv,6),(ez,8),(vr,5),(gc,7),(iy,9)]
abbrev Jc:List (ℕ×ℕ):=[]
abbrev Jd:=aN
abbrev Je:=[(rm,8)]
abbrev Jf:=[(er,9)]
abbrev Jg:=[(rz,9),(gc,9),(uj,5),(nq,8)]
abbrev Jh:=[(tz,8)]
abbrev Ji:=[(uj,5)]
abbrev Jj:=[(46171074603,9)]
abbrev Jk:=[(ik,8),ac6,ad4,ac9,(rr,5)]
abbrev Dn:=[ad7,(iy,9),ad2,(jb,7),ad3,(vk,7),(zn,8),(io,8)]
abbrev Do:=[ad7,(iy,9),ad2,(jb,7),ad3]
abbrev Jl:=[(io,9),(ez,9)]
abbrev Dp:=[ae7,(iy,9),(jb,7),ac7,ad7,(iz,6),ad3,(ph,9)]
abbrev Dq:=[ae7,(iy,9),(jb,7),ac7,ad7,(iz,6),ad3]
abbrev Jm:=[(er,9)]
abbrev Jn:=[(pk,8)]
abbrev Jo:=[ac6,(rt,5),af0,ac9,ae3,ae1,(2275,5),(gm,7)]
abbrev Jp:=[ad3]
abbrev Jq:=[(io,9)]
abbrev Jr:=[(iz,7),(vk,7),(zn,8),(io,8)]
abbrev Js:=[ad3]
abbrev Jt:=[(ez,9)]
abbrev Ju:=[ac7,(iy,9),(gv,6),(vr,5),ad7,(gc,7),ad2,(27263078400,5),(52613553216,6),(vh,6),(44711448576,6),(nq,6),(fa,9)]
abbrev Jv:=[(pg,8),(gq,8),ac8,(nm,8),(ia,8),(np,8),(ty,8),(sg,8),(30541987840,8),(jm,9),(gy,9),(vl,9),(vj,9),(du,12),(vf,11),(dm,11),(mo,11),(vb,11),(dl,11),ae9,af1,(ui,6),(gl,6),(30541873152,6),(s4,6),(45108338688,6),(ro,6),(uu,6),(vu,5),ad6,(dk,10),(vp,10),(ex,9),(tn,9),(vg,9),(ta,9),(vi,9),(sp,8),ae0,(46182349504,9)]
abbrev Jw:=[(fe,7),(ig,7),(po,8),(si,8),(sw,5),(tg,5),(910,5),ad4]
abbrev Jx:=[(fg,10)]
abbrev Jy:=[(fo,10),ae6,(dq,10),ae5,(fd,10),(dt,11),(mo,11),(ob,11),(sn,10),(ta,9),(aa6,5),(sw,5),ad4]
abbrev Jz:=[(dm,11),ad3,(fc,10),(mo,11),(np,8),(vb,11),(65447116800,10),(tb,10),(sk,10),(vl,9),(ex,9),(jb,7),ad8]
abbrev Ka:=[(gl,7),(uo,5),(ic,8),(rd,8),(nd,6)]
abbrev Kb:=az
abbrev Kc:=[(nq,8),(vh,6)]
abbrev Kd:=[(io,10)]
abbrev Ke:=[(gn,11)]
abbrev Kf:=[(sv,7),(nd,8),(gk,8),(uo,5),(rd,6)]
abbrev Kg:=az
abbrev Kh:=[(vv,7),(rd,8),ae7,(gf,7),(s3,6)]
abbrev Ki:=az
abbrev Kj:=[(rh,10)]
abbrev Kk:=[ad9,(gn,10),(gj,10),(zu,7),(iw,7),(jt,7),(iu,10),ae4,(120669,9),(ro,6)]
abbrev Kl:=[(ui,8)]
abbrev Kn:=[ae2,(zt,8),(ro,6)]
abbrev Ko:=[ae2,ae9,(ui,6)]
abbrev Kp:=[(dv,8)]
abbrev Kq:=[ae2,(sw,5),(tg,5),(iv,6),(ro,6),ae9,(ui,6)]
abbrev Kr:=[(oa,10)]
abbrev Ks:=ay
abbrev Kt:=[(gy,10)]
abbrev Ku:=[(iv,6),ae9,(ro,6),ae2]
abbrev Kv:=[(oa,10)]
abbrev Kw:=[(gy,10)]
abbrev Kx:=[(pm,6),(ig,6),(tv,7),(pn,7),(s2,6)]
abbrev Ky:=[(sl,9),(pp,9),(ny,9),(mo,11),(dl,11),(vf,11),(pn,7),(tn,9),(eu,11),(vi,9),ac9]
abbrev Lw:=[(nz,7),(pm,6),(26843649625,9),(22548579669,7),(so,9)]
abbrev Lx:=[(dk,11)]
abbrev Ly:=[(nz,8),(gv,8),(uu,7)]
abbrev Lz:=[(dy,11)]
abbrev Ma:=[ad9,ae6,ae5,ae4,(ph,9)]
abbrev Mb:=[(dq,11)]
abbrev Mc:=[ad9,ae6,(iz,7),(gf,7),(ig,7),af0,(vm,5),(158118,7),(162279,9),(fj,10),(dq,10)]
abbrev Kz:=[ad3,(vp,10),(oa,10),(ij,10),(rx,12)]
abbrev La:=[(ny,9),(pn,7),(so,9),(sl,9),(sx,9),(su,10),(sq,6)]
abbrev Lb:=[(vb,11),(ii,9),(ez,9),(se,9)]
abbrev Ld:=[(lq,9)]
abbrev Le:=[(iv,8)]
abbrev Lf:=[(ly,5)]
abbrev Lg:=[ae2,(iv,7),(32723435520,8)]
abbrev Lh:=[(ew,10)]
abbrev Li:=[(lp,11)]
abbrev Lj:=[(ew,10)]
abbrev Eb:=[af2,(s5,5),(si,8)]
abbrev Es:=[ae2,(s5,5)]
abbrev Et:=[af2,(s5,5)]
abbrev Lk:=[(fg,9)]
abbrev Ll:=[(iv,7),af2,(ob,10),(sk,9),(sn,9),(vu,5),(lq,7)]
abbrev Lm:=[(gp,10),(vj,9),(tn,9),(ii,8),(tc,10),(eg,10),(rc,7),(ua,8),(10385895,10),(tb,10),(vg,9),(vo,10),(et,12),(s3,6)]
abbrev Ln:=[(fz,9),(er,9),(gf,6),(jc,8),ad6]
abbrev Lo:=[(dk,11)]
abbrev Lp:=[(tq,5),(nq,8),(22900901184,8),(pg,8)]
abbrev Lq:=[(fs,11)]
abbrev Lr:=[(dq,11)]
abbrev Ls:=[(pu,8),(jr,9),(uj,5),(pg,9)]
abbrev Lt:=[(fj,11)]
abbrev Lu:=[(dq,10),(dk,10),(gm,7),(sg,8),(vw,5),af3,ac6,ae3,(rt,5),(2275,5),af0,ac9,ad1,(143395,5),(44023582720,5),(39728599040,5),(151589,5),(eo,9),ae5]
abbrev Lv:=[(rx,12)]
abbrev Md:=[(zo,8),(lq,8),(si,8),(494143296,8)]
abbrev Me:=[(jo,9),(dk,10),(gp,10),(zo,8),(pa,9),(nt,10),(lp,11)]
abbrev Mf:=[(ez,9),(ij,10),(gw,7),(9320675,9),(59978550775,11)]
abbrev Mg:=[(oa,10),(22900987200,9),(kr,9),(su,10),ae9]
abbrev Dc:=[(ny,9),(nz,7),(tq,5),(56707203072,8),(gv,7)]
abbrev Dd:=[(ij,10),(rz,9),(fc,10),(np,9)]
abbrev De:=[(vo,10),(ua,8),(et,12),(tb,10),(rc,8),(60144451640,8),(pa,8)]
abbrev Df:=[(nt,10),(rc,7),(3727374,7),(gb,8),(lq,9),(gl,6),(ib,9),(rl,6)]
lemma c6:((((((((((U (V gg) sv jt Z Z)&&(U (V gg) re dv Z Z))&&(U (V 0x6003017826031844857464478c84892ca5cb70c40d88e74f5d05916928938147958d68176588197da71b8dc89d8de89f860) pg gq Z Z))&&(U (V ek) ja gq Z Z))&&((((U (V 0x3014821836047853c75486ca84b60c40d58e6cf7108915936968177197dd89f) nm gq Z Z)&&(U (V lm) ia gq Z Z))&&(U (V 0x6403411c23434c47c57464472c87c95ca8cb70c40d5ce4cf5908916925d38d48958d681771975a71b75c79d81f8e1) np gq Z Z))&&(U (V mu) ty gq Z Z)))&&((((U (V mj) sg gq Z Z)&&(U (V 0x8408018827837c48c56c668770860964a74b54c50d58e48f4d05d15935947988997da85b81c8dd81f8a0) 30541987840 gq Z Z))&&(U (V 0x6406c16026837047453463c730838940a44b6cc68d64e60f7107516126536946d57167576586d96da7de85f860) nf jt Z Z))&&(U (V 0x2802411c21832042c54063c734830938a44b70c6cd64e60f6907516d269371465561675789e85f8608a1) jn jt Z Z)))&&((((U (V nl) iw dv Z Z)&&(U (V nj) ic jt Z Z))&&(U (V ol) 104025 pk Z Z))&&(U (V 0x28070158240388560748830978b6cd54e8516938177dd) rj rk Z Z)))&&(((((((U (V 0x6007016426836c474528728828940d40e40f6126d37146556967576996da71b89f8a08a1) 285283392 rt bk bd)&&(U (V 0x4805414c25035845c53063c734838940a44b38d3ce5135546d96da85f860) rd jt Z Z))&&(U (V 0x6126536946d5716757) jo ii bk bh))&&(U (V nl) iw dv be bd))&&((((Z.all (fun a=>a==4032||be.contains a))&&([4032,de].all (fun r=>(4032::[de]).contains r)))&&(Z.all (fun a=>a==de||bk.contains a)))&&([de].all (fun r=>(de::[]).contains r))))&&((((U (V 0x3803413c23034044452062483cc3ce6926536d46157167576d86da81e860) gk dv Z Z)&&(U (V ln) gl dv Z Z))&&(U (V 0x3803413c23034044455064c754848958a5cb3cc3ce6926536d461571675781e860) nd dv Z Z))&&(U (V mv) ti dv Z Z)))&&((((U (V 0x6006416826c3704745) zv aa8 Z Z)&&(U (V gg) vd ix Z Z))&&(U (V 0x6003014826031847856c63c754860960a84b64c4ce64f6507d169269569681771889d89e8a1) gl dv bg bd))&&(Z.all (fun a=>a==dh||bg.contains a)))))&&((((((([dh].all (fun r=>(dh::[]).contains r))&&(U (V it) gy ex Z Z))&&(U (V 0x1431442c92ca44f4507927d38148d585689775b75c8a18e2) vl ex Z Z))&&(U (V 0x1c01812422c32042852c828934c3ce44f4504d25545d55d67d879985a8db81c89d8e08a1) vj ex Z Z))&&((((U (V 0x1c01812022432842c534c6526136946d57167577de) ic my bu bu)&&(U (V it) sy td bw bu))&&(bj.all (fun a=>bk.contains a)))&&(U (V 0x18060178230318448520668780838978a50b38c6cd84e8505517927138948558168176987da7dc7dd89e8e0) sy um bt bj)))&&((((U (V 0x800c18068477887c988a8cb78c7cd80e84f8908d18128537947d58968d77987d981a85b89c8dd81e85f) s6 rt bd bd)&&(U (V 0x30048178218330460540658788828930a70b34c4cd7ce58f4906517d251381489579669779889985a81b7dc81d89e85f8e0) fz gb bz bj))&&(U (V 0x6013021834847856066473486494ca7cb60c6cd3ce64f55085171355471589769981d81f860) vc ly Z Z))&&(U (V gi) tp jt Z Z)))&&((((bd.all (fun a=>a==cx||bz.contains a))&&([cz,db,cx].all (fun r=>(cx::[cz,db]).contains r)))&&(bd.all (fun a=>a==cz||bt.contains a)))&&([cz,db].all (fun r=>(cz::[db]).contains r)))))&&(((((((bd.all (fun a=>a==db||bw.contains a))&&([db].all (fun r=>(db::[]).contains r)))&&(U (V 0x1408c14427432c45c52c688740870958b44c80d68f5115d27936157588598de) ij fo bL bd))&&(cm.all (fun a=>bd.contains a)))&&((((U (V 0x8804011027032845858c64475887492ca5cb78c78d88e60f8d04917d27938d46557d679781889979a79b7dc8dd85e81f8e2) tq 715 bq bd)&&(bj.all (fun a=>bq.contains a)))&&(bt.all (fun a=>bd.contains a)))&&(U (V 0x1c02411822032842c53463c730838940a44b38c38d3ce7d28537948158968d78588197da79b89c8dd81e81f860) fe my bw bu)))&&((((U (V 0x8020638c51269881e) 910 715 bd bd)&&(U (V 0x8408017c27838848c57867c780884988a8cb84c80d7ce78f8908d17927d38148558968d78588197da79b89c8dd) pt dv Z Z))&&([cz,db,cx,dj].all (fun r=>(db::[cz,cx,dj]).contains r)))&&([cz,cx,dj].all (fun r=>(cz::[cx,dj]).contains r))))&&(((([cx,dj].all (fun r=>(cx::[dj]).contains r))&&(bd.all (fun a=>a==dj||cm.contains a)))&&([dj].all (fun r=>(dj::[]).contains r)))&&(U (V 0x5c02c14427438c458628740870988a8cb50c40d68f81059361579671985c89f) ta dy bL bd))))=true:=by decide +kernel
lemma b8:((((((((((U (V 0x1004018827032845855864478c87492ca5cb40c7ce64f4504d15d279461571885a75c89e8e2) ij fo bq bd)&&(U (V 0x1802011c22432842c548c50d4ce54f5905d16126936546d57167577988197da85b89c8dd) tp fe be bd))&&(U (V 0x1802012822431c42c56066877086c964a74b60c64d68e6cf71075151359479881989a85b7dc8dd89f8a0) ri fe be bd))&&(U (V 0x805064c748854958a5cb48c4cd50e54f5905d151269881e) ux 715 bd bd))&&((((U (V 0x1c02012821832442c53463874083093ca44b40c3cd40e40f6526937146156d67576987196da71b7de81f8a08a1) rn dv be bd)&&(U (V 0x5c08c14421432c47455868874082c970b50c80d44f6917935d561785975b8e1) nr gj bq be))&&(U (V 0x5402413c26c38446c558628740870988a84b50c40d68f81069159361579661785975b8dc89f) gj dy bn bd))&&(U (V 0x4c05414825035845c51c624724854c50d4ce48f5905d17d28537948158968d77987d981a85b89c8dd7de85f860) s4 my bw bu)))&&((((U (V 0x2002811821c32442c56867076086496ca74b50c58d48e4cf5505d155359569881e89f8a1) ja gb bz bj)&&(U (V 0x1802812022431c42c56067076886c964a74b40d59371989f) ja gb bt bj))&&(U (V 0xc10c23063c734838940a44b38d3ce7928537d48158968d779881985a7db89c8dd) rr tg bd bd))&&(U (V 0xc13063c738834940a44b5536d985f) sf 715 bd bd)))&&((((U (V 0x7808017c28438848c53063873483c940a44b7927d38148558968d77988197da85b89c8dd) jg dv Z Z)&&(U (V 0x1801c12022432842c54864c750854958a5cb6126536946d5716757) jc pu br bo))&&(br.all (fun a=>bd.contains a)))&&(bd.all (fun a=>a==dh||br.contains a))))&&((((((([dh,cz,db,cx].all (fun r=>(dh::[cz,db,cx]).contains r))&&([cz,db,cx].all (fun r=>(cz::[db,cx]).contains r)))&&([db,cx].all (fun r=>(cx::[db]).contains r)))&&(U (V 0x8402413c26c36c454578678730860984a48b80c80d68f6905118928536947156d66d78d889975b7de8a18e2) fc fd bn bd))&&((((U (V 0x1c02012821832442c53463874083093ca44b40c3cd40e40f4d25135945957d881989a79b85c8dd81e89f8608a1) zu fe be bd)&&(U (V 0x2402011c21832842c53c638734830940a44b54c50d4ce48f5905d16d26936546157167578588197da79b89c8dd) jt fe be bd))&&(U (V 0x28070188240358520668780838988a50b38c6cd84e5518126137948558968176987da7dd8e0) gy iu bp be))&&(U (V 0x3c03013823434044455464875084c958a5cb34c3cd8527938147d58968d77987d981a85b89c8dd85e85f) vv dv bf bd)))&&((((U (V mv) ti dv bf bd)&&(U (V 0x7c06423431c44c57867c760830978a48b80c64d68e68f6105118927d37146157967978d87d975a71b89c79d85e8a0) ny ju bp bf))&&(U (V 0x38008168280320450530638760878930a48b34c68d64e7cf6504d14d25137548d575665871a89b7de81f8a0) se ju bi bf))&&(U (V 0x5c08c14421432c47454c67c73488c97ca64b50c80d44f8106917935d579661785975b8dc89f) dy gj bi be)))&&((((U (V 0x6806016426c370474520620780c78d7ce84f8908d16526936146d57167577de81f) sx ju bl bf)&&(U (V ga) 65431392000 dy bk bd))&&(U (V 0x7c08018427838848c58068477887c988a8cb84c78d7ce80f8908d16526936d46157167577987d981a85b89c8dd81e85f) s2 dv Z Z))&&(U (V 0x4404013823033443c52c62872c93cc44f5d25935d575871975b8de89f8e1) uu jt Z Z))))&&(((((((U (V fh) pm jt Z Z)&&(U (V fh) sq dv Z Z))&&(U (V 0x3c04014423033443852462872c88528938d47957d68177987d981a85b89c8dd85e89f8e0) gv dv Z Z))&&(U (V fh) sp gq Z Z))&&((((U (V gh) fz gq Z Z)&&(U (V 0x1000c21437066476c874960a68b40c3ce44f6126537546957166d78987d985a8db79c81d8608e1) gu ex Z Z))&&(U (V 0x1c02012821832442c520628724828934c38d40e40f6526937146156d67576987196da71b7de81f8a08a1) ro dv Z Z))&&(U (V 0x6403411c23434c47c56c63c724834954a84b70c40d54e4cf5908916925535948177196da71b79d89f8608a1) 503441280 gq Z Z)))&&((((U (V 0x1437867c78088c988a84b44f7927d38148558968d775b8e1) sc gj Z Z)&&(U (V 0x10110328728940d40f59359571971b89f8a1) ui dv Z Z))&&(U (V 0x6806c16027036447456067076886496ca74b68c64d60e6cf7107516126d369471565675769871971b81e85f8a1) ri my cp bu))&&(cr.all (fun a=>bn.contains a))))&&((((U (V 0x28070188210340458520668780888938a50b88c6cd84e40f5518126137948558968176987da71b7dd8e08a1) tv ix Z Z)&&(U (V 0x7c03411c23434c464580638738950a68b78c78d80e7cf4906118527d38147957966d789885981a7db79c79d8de89f) gf dv bi bd))&&(U (V 0x6403411c23434c47c56c63c724834954a84b60c60d6ce64f4907916926d361465561681771869989d89e89f8608a1) gk dv bi bd))&&(ca.all (fun a=>be.contains a)))))&&(((((((ca.all (fun a=>bi.contains a))&&(U (V gh) gf dv Z Z))&&(be.all (fun a=>a==cz||ca.contains a)))&&([cz,cx,da].all (fun r=>(cz::[cx,da]).contains r)))&&((((be.all (fun a=>a==cx||cr.contains a))&&([cx,da].all (fun r=>(cx::[da]).contains r)))&&(be.all (fun a=>a==da||cp.contains a)))&&([da].all (fun r=>(da::[]).contains r))))&&(((([63,4032,de,dd,cz,db,cx,da,dj].all (fun r=>(4032::[63,de,dd,cz,db,cx,da,dj]).contains r))&&(Z.all (fun a=>a==63||bd.contains a)))&&([63,de,dd,cz,db,cx,da,dj].all (fun r=>(63::[de,dd,cz,db,cx,da,dj]).contains r)))&&([de,dd,cz,db,cx,da,dj].all (fun r=>(de::[dd,cz,db,cx,da,dj]).contains r))))&&((((Z.all (fun a=>a==dd||bl.contains a))&&([dd,cz,db,cx,da,dj].all (fun r=>(dd::[cz,db,cx,da,dj]).contains r)))&&(Z.all (fun a=>a==cz||bi.contains a)))&&([cz,db,cx,da,dj].all (fun r=>(cz::[db,cx,da,dj]).contains r)))))=true:=by decide +kernel
lemma c4:((((((((((Z.all (fun a=>a==db||bp.contains a))&&([db,cx,da,dj].all (fun r=>(db::[cx,da,dj]).contains r)))&&(Z.all (fun a=>a==cx||bn.contains a)))&&([cx,da,dj].all (fun r=>(cx::[da,dj]).contains r)))&&((((Z.all (fun a=>a==da||bq.contains a))&&([da,dj].all (fun r=>(da::[dj]).contains r)))&&(Z.all (fun a=>a==dj||bL.contains a)))&&(U (V og) 53261 tg bg bd)))&&((((U (V ir) vw tg bg bd)&&(U (V jj) 151589 tg bg bd))&&(U (V 0x3803014423433c44058067878c87c984a88b8cc80d88e78f7d08518528937d48d58167977d885979a89b8dc81d) sh dv Z Z))&&(U (V iq) gm dv bg bd)))&&((((cb.all (fun a=>bg.contains a))&&(U (V 0x3c03014423433844053463c740830944a38b8527938d47d58168977d885989a79b8dc81d) gm dv Z Z))&&(bf.all (fun a=>a==dh||cb.contains a)))&&([dh,db,cx].all (fun r=>(dh::[db,cx]).contains r))))&&(((((((bf.all (fun a=>a==db||cu.contains a))&&([db,cx].all (fun r=>(db::[cx]).contains r)))&&(bf.all (fun a=>a==cx||bu.contains a)))&&([cx].all (fun r=>(cx::[]).contains r)))&&((((U (V 0x403417c21c34c46457c638780880950a68b34c78e7cf4906116526138d46955d67577987d985a81b85c81d8a08e1) vm sw bi bd)&&(U (V 0x5954d41030428a17e028f1ce20d18c2502d171b65a) td um cl bj))&&(U (V 0x24824b65f6e061e6a37227613ce3d175a6dd5545570c20c5) ph td cn cl))&&(U (V 0x819a32061448278e1462d845e7525c08cc0c90db3e10d57475d945f1532c18cd10a11c422116) 49392312366 ph bR cn)))&&((((U (V 0x7c08c17828038448853464473083893ca40b8cc88d7ce78f8108518528138948d57d679781879985a89b8dc7dd) gx jt Z Z)&&(bR.all (fun a=>bf.contains a)))&&(bR.all (fun a=>bi.contains a)))&&(bf.all (fun a=>a==cz||bR.contains a))))&&(((([cz].all (fun r=>(cz::[]).contains r))&&(U (V 0x801412062c780c8cd78e84f8907d15125d3698759) fj fj bl bf))&&(U (V pv) uw 715 be bd))&&(U (V 0x1c02012421832842c53463873c830940a44b3cc3cd3ce4d25135546586996da7de81f860) 29120 715 be bd))))&&(((((((U (V pw) fs eg be be)&&(U (V ek) eg eg bn be))&&(bz.all (fun a=>bn.contains a)))&&(bo.all (fun a=>bk.contains a)))&&((((U (V 0x6006c16827036447452472893cd40f55359571971b85f8a1) gq ia br bo)&&(U (V 0x1002814027035848852863486494ca7cb70c64d3ce6cf5508515927146157976da81d89e860) ja ia bw bo))&&([dh,cz,db,cx].all (fun r=>(db::[dh,cz,cx]).contains r)))&&([dh,cz,cx].all (fun r=>(dh::[cz,cx]).contains r))))&&(((([cz,cx].all (fun r=>(cz::[cx]).contains r))&&(U (V pw) fs eg bd bd))&&(U (V 0x4403413823033c44058c67c780878984a88b40c44f8927d38148d57968578587d981a89b8dc79d) ts jt Z Z))&&(U (V 0x7808c17c28038448853064473483893ca40b40d44e40f4507928938d47d581685779885989a8db7dc81d81f8608a18e2) gw jt Z Z)))&&((((U (V gz) tz pk Z Z)&&(U (V 0x3c03414423033844052462c82ca40e4508527d38d47958168977987d989a85b8dc81d85e) iz dv Z Z))&&(U (V 0x3c03013423834044453863c730834940a44b34c38d3ce5525535548587997da81b89c8dd81e85f) jd ly Z Z))&&(U (V uz) ub ly Z Z))))&&(((((((U (V 0x1c01812422032842c534c3ce4d25547d879985a81b89c8dd) uc ly Z Z)&&(U (V 0x7c03411c23434c46458c64472c86495ca74b78c78d8ce7cf4906118527d36547957966d78188d975a81b8dc89e85f) iz dv bi bd))&&([63,cz].all (fun r=>(cz::[63]).contains r)))&&([63].all (fun r=>(63::[]).contains r)))&&((((U (V 0xc05418422433c46c53c658788828940a70b54c4cd7ce58f4d06518525138148957d669781885979a7db89c81d7de8e08a1) kr gb cb bj)&&(cg.all (fun a=>be.contains a)))&&(U (V 0x1801c12422032842c54864c754850958a5cb3ce6126536d46957167577987d985a81b89c8dd860) jc pu bs bo))&&(U (V 0x1814823036047854c834964a7cb48c4cd50e50f6908115546d68576da89d860) rt 715 bg bd)))&&((((U (V ir) yi 715 bg bd)&&(U (V og) sf rt bg bd))&&(U (V ek) 37449 715 bg bd))&&(U (V mt) kr gq Z Z)))&&((((bg.all (fun a=>a==63||br.contains a))&&([63,4032,dp,dd].all (fun r=>(63::[4032,dp,dd]).contains r)))&&(bg.all (fun a=>a==dd||bs.contains a)))&&([4032,dp,dd].all (fun r=>(dd::[4032,dp]).contains r)))))=true:=by decide +kernel
lemma c8:((((((((((bg.all (fun a=>a==4032||cg.contains a))&&([4032,dp].all (fun r=>(4032::[dp]).contains r)))&&(bg.all (fun a=>a==dp||cb.contains a)))&&([dp].all (fun r=>(dp::[]).contains r)))&&((((U (V gi) dk dk bn bg)&&(U (V 0x78018178230348460588628748840958a70b80c48d78e78f5106917d25938947d56578d87198da8db85e89f) pp ju bp bf))&&(U (V 0x7c01c23434c464580638950a68b84c5506d17927d38148557966178987d981a85b79c79d8de) ig dv bi bd))&&(U (V gi) uw 715 bf bd)))&&((((U (V 0x3803013c23434044453c638734830940a44b34c3cd3ce6926136d465571675781879985a7db89c8dd7de85f860) my fe bf bd)&&(U (V ek) oz ii bi bf))&&(U (V 0x801011442062872ca80c88d78e84f8d07d15125935d669871975c8df8e2) pp eo bl bf))&&(bw.all (fun a=>bp.contains a))))&&((((bt.all (fun a=>bi.contains a))&&(U (V mt) ig dv bd bd))&&(br.all (fun a=>bg.contains a)))&&(U (V gi) dk dk bf bd)))&&(((((((U (V mt) ig dv Z Z)&&([63,4032,dp,dd,dh,cz,db,cx].all (fun r=>(dh::[63,4032,dp,dd,cz,db,cx]).contains r)))&&([63,4032,dp,dd,cz,db,cx].all (fun r=>(63::[4032,dp,dd,cz,db,cx]).contains r)))&&([4032,dp,dd,cz,db,cx].all (fun r=>(4032::[dp,dd,cz,db,cx]).contains r)))&&((((Z.all (fun a=>a==dp||bf.contains a))&&([dp,dd,cz,db,cx].all (fun r=>(dp::[dd,cz,db,cx]).contains r)))&&([dd,cz,db,cx].all (fun r=>(dd::[cz,db,cx]).contains r)))&&(U (V 0x1408c14422c35c474574678730874948a60b44c80d44f5106916128536947557566d76d889975c8de8e18e2) gw fe bL bd)))&&((((U (V 0x39f09e2236a152204c1d164f4d018560348425d55c297) fs fs bL be)&&([63,4032,dp,dd,dj].all (fun r=>(dj::[63,4032,dp,dd]).contains r)))&&([4032,dp,dd].all (fun r=>(4032::[dp,dd]).contains r)))&&([dp,dd].all (fun r=>(dp::[dd]).contains r))))&&(((([dd].all (fun r=>(dd::[]).contains r))&&(U (V jf) vf dn Z Z))&&(U (V 0x6806016426c37447056466876086c970a74b80c78d7ce84f8d08916126536946d57567176986997de81f) ny eo bl bf))&&(U (V 0x6806416026c37447056066476886c970a74b80c7cd78e84f8d08916926536146d5756717) sl eo bl bf))))&&(((((((U (V 0x6407016826c36047457066076886c964a74b34c40d6126536946d57167576587197de89f) fc fd bk bd)&&(U (V fu) io oz bf be))&&(U (V ga) rh oz be be))&&(U (V mi) io ii bi bh))&&((((U (V ga) vp dk Z Z)&&(U (V s8) lw ix Z Z))&&(U (V 0x60060130218348478570648740828958a88b6cc70d3ce58f5508516526137146556167d76986d981d81e81f8608a1) mx ia ck bo))&&(U (V 0x8010320628950c4cd48e58f5505d169871b81e8a1) gb gb cl bj)))&&((((U (V 0x6006014821833047856c66c75483ca84b70c70d58e8916926938176587dd7de) mx ia cd bo)&&(U (V 0x6404c21c33447c56c65483ca84b70c58e89169281779d) gb ia bo bo))&&(U (V 0x6006c16427036847453063c734840938a44b60c70d6ce68f6507516126536946d57167576d96da71b85f8608a1) uj 715 bk bd))&&(U (V 0x6003014826031847856c63c754860960a84b70c40d58e6cf61089169259369569681765871b7dd7de89f8a1) gb gq Z Z)))&&((((U (V 0x6403414c23431c47c56c63c754834934a84b70c40d58e89169259359581771971b79d89f8a1) mx gq Z Z)&&(bk.all (fun a=>a==dh||bo.contains a)))&&([dh,cz,db,cx,da].all (fun r=>(dh::[cz,db,cx,da]).contains r)))&&(bk.all (fun a=>a==cz||cd.contains a)))))&&((((((([cz,db,cx,da].all (fun r=>(cz::[db,cx,da]).contains r))&&(bk.all (fun a=>a==cx||cl.contains a)))&&([db,cx,da].all (fun r=>(cx::[db,da]).contains r)))&&(bk.all (fun a=>a==db||ck.contains a)))&&(((([db,da].all (fun r=>(db::[da]).contains r))&&(bk.all (fun a=>a==da||bj.contains a)))&&(U (V ug) gp gj bh be))&&(U (V jq) iv dv bh bd)))&&((((U (V 0x4805015824c35445c53063874083493ca44b48c58d54e50f4d05d16126937146556d675769971a71b81f8a08a1) 357912576 dv bh bd)&&(U (V gg) re dv bh bd))&&(U (V 0x1801c12022432842c56066476886c970a74b) nm gb cj bj))&&(U (V 0x401c14c26433447c56462475486c93ca84b34c3cd58e70f8914d25536958176d879d7de85f) nm ia br bo)))&&((((U (V 0x801015065874885494ca5cb48c4cd50e54f5905d151259369871981e89f) aa6 715 bd bd)&&(U (V ug) gp gj Z Z))&&(U (V 0x3003413c23834044454864c754850958a5cb6126536d46957167576da860) uo sw bf bd))&&(U (V 0x3403013c24033844456466076c870968a74b40e40f6126537146956d67577d879985a89b81c8dd8608a1) rl fe bf bd))))=true:=by decide +kernel
lemma c9:((((((((((U (V 0x3803013c23434444053c638734830940a44b34c3cd3ce4505125135545d681879985a7db8dc89d85e81f) rj tr bf bd)&&(U (V 0x58070128240388550668738980b54c6cd8516137977dd) nt nt bn bf))&&(bz.all (fun a=>bd.contains a)))&&([ds,de,dh,cz,db,cx,da].all (fun r=>(cx::[ds,de,dh,cz,db,da]).contains r)))&&(((([ds,de,dh,cz,db,da].all (fun r=>(dh::[ds,de,cz,db,da]).contains r))&&([ds,de,cz,db,da].all (fun r=>(cz::[ds,de,db,da]).contains r)))&&([ds,de,db,da].all (fun r=>(db::[ds,de,da]).contains r)))&&(bd.all (fun a=>a==da||cj.contains a))))&&(((([ds,de,da].all (fun r=>(da::[ds,de]).contains r))&&(U (V ln) gl dv bf bd))&&(U (V 0x3803013c234340444520620724850c48d54e4cf5905d14d255355481879985a7db89c8dd85e81f) lw po bf bd))&&(U (V 0x4805015824c35445c53063874083493ca44b40d3ce59355469971a71b81f8a08a1) aa7 dv Z Z)))&&((((U (V jk) gp dy bn bd)&&(U (V uf) 22900901184 lu bj bj))&&(U (V 0x5404814c25835045c55865474885094ca5cb50c58d54e4cf4905d14d25135945958587997da89b81c8dd89e85f8a08a1) fz ia bv bo))&&(U (V 0x3c04013823033444455465875084894ca5cb6d871985e89f) rc jt Z Z)))&&(((((((U (V jq) iv dv Z Z)&&(U (V 0x5805414824c35045c54063c730834938a44b70c6cd60e64f6907515125946d989e85f8a0) rl jt Z Z))&&(U (V 0x4c01c16421c33447c55462476c83ca84b50c6cd68e64f6908115926537146d56968976986d979d89e85f8a0) lq aa8 Z Z))&&(U (V 0x68050120338480570658738828940a88b6cc54d40f8516525957d771b79d8a1) zt zy bp bd))&&(((([63,dp,ds,de,cz,db,cx,da].all (fun r=>(db::[63,dp,ds,de,cz,cx,da]).contains r))&&([63,dp,ds,de,cz,cx,da].all (fun r=>(cz::[63,dp,ds,de,cx,da]).contains r)))&&([63,dp,ds,de,cx,da].all (fun r=>(cx::[63,dp,ds,de,da]).contains r)))&&([63,dp,ds,de,da].all (fun r=>(da::[63,dp,ds,de]).contains r))))&&(((([63,dp,ds,de].all (fun r=>(dp::[63,ds,de]).contains r))&&([63,ds,de].all (fun r=>(63::[ds,de]).contains r)))&&(Z.all (fun a=>a==ds||bh.contains a)))&&([ds,de].all (fun r=>(ds::[de]).contains r))))&&((((U (V je) mo dm Z Z)&&(U (V 0x3016021834847853c76c854a84b64e4d07d16126536946d569681771a89d8a0) jo oz bn be))&&(U (V 0x3c03413823034044452466d26536946157167578587d981a79b89c8dd85e) sv fe bf bd))&&(U (V ek) eg eg bi bf))))&&(((((((U (V 0x6126536946d5716757) jo ii bf bf)&&(U (V s8) mz mz bi bf))&&(U (V ek) eg eg bg bd))&&(U (V nj) zw rt bk bd))&&((((bo.all (fun a=>bg.contains a))&&(bg.all (fun a=>a==de||bo.contains a)))&&([de,cz,cx].all (fun r=>(de::[cz,cx]).contains r)))&&(U (V mu) s3 dv Z Z)))&&((((U (V uz) ex oc ck bv)&&(cc.all (fun a=>bn.contains a)))&&(ch.all (fun a=>bi.contains a)))&&(co.all (fun a=>bg.contains a))))&&((((U (V 0x1802411c22832042c53063c734840938a44b60c6cd64e70f6907516126536946d57167576d96da71b85f8608a1) re lu ci bj)&&(U (V 0x4805014c25435845c54864c750854958a5cb48c50d4ce54f5905d16126936546d57167577988197da85b89c8dd) 3727374 fe bh bd))&&(bh.all (fun a=>a==db||ci.contains a)))&&(bh.all (fun a=>a==dh||co.contains a)))))&&(((((((bh.all (fun a=>a==cz||ch.contains a))&&(bh.all (fun a=>a==cx||cc.contains a)))&&(U (V ek) eg eg bp bh))&&([63,4032,dp,ds,de,dh,cz,db,cx].all (fun r=>(dp::[63,4032,ds,de,dh,cz,db,cx]).contains r)))&&(((([63,4032,ds,de,dh,cz,db,cx].all (fun r=>(63::[4032,ds,de,dh,cz,db,cx]).contains r))&&([4032,ds,de,dh,cz,db,cx].all (fun r=>(4032::[ds,de,dh,cz,db,cx]).contains r)))&&([ds,de,dh,cz,db,cx].all (fun r=>(ds::[de,dh,cz,db,cx]).contains r)))&&([de,dh,cz,db,cx].all (fun r=>(db::[de,dh,cz,cx]).contains r))))&&(((([de,dh,cz,cx].all (fun r=>(de::[dh,cz,cx]).contains r))&&(U (V gz) vb dt Z Z))&&(U (V fu) gc er bx bv))&&(U (V 0x1000c11021444063c730834944a38b70c6cd60e64f7506916926d375465561671789885979a7db8dc81d89e85f8a08e2) jr um cn bj)))&&((((U (V ft) gc er bv bv)&&(U (V 0x88040128210358470580638728950a68b78c78d80e88f4906118528935956d77d879981a85b89c79d8de8a1) nz dv bq bd))&&(bx.all (fun a=>bq.contains a)))&&(U (V 0x811421442072c82ca38d44e4506126937546d565671775971a81f8e08e2) iy tw ce bx))))=true:=by decide +kernel
lemma d8:((((((((((U (V 0x3c04013423033844452462872886cc70d64e60f6907516d265369461571675771971a85e89f8a0) gc er bs bv)&&(U (V ni) ez ii bl bh))&&(U (V 0xc00c11026c660770864968a74b64c6cd68e60f7107516126537146d569675785879989a7db81c8dd7de85f8a0) vr ly Z Z))&&(U (V fu) gc er Z Z))&&((((U (V 0xc21431442482c92ca3ce44f4506126536d47556967177987d985a8db81c89d8a08a18e2) iy ex Z Z)&&(bl.all (fun a=>a==dh||bs.contains a)))&&([dh,cz,cx,da,dj].all (fun r=>(dh::[cz,cx,da,dj]).contains r)))&&(bl.all (fun a=>a==cz||ce.contains a))))&&(((([cz,cx,da,dj].all (fun r=>(cz::[cx,da,dj]).contains r))&&(bl.all (fun a=>a==cx||bv.contains a)))&&(bl.all (fun a=>a==dj||cn.contains a)))&&([da,dj].all (fun r=>(dj::[da]).contains r))))&&((((bl.all (fun a=>a==da||bx.contains a))&&(U (V 0x1007066476886c960a74b40c59289e) jb jb bk be))&&(U (V lm) er gc bz bj))&&(U (V uh) nq rm bj bj)))&&(((((((U (V 0x4805015825434c45c520728838d40e6126937146d565675781f8a0) dq fa bt bj)&&(U (V 0x4805015424c35c45853063873c834944a40b3cd3ce6126936d465575671775c81f8608e2) tz rm cm bj))&&(U (V 0x1802012822431c42c54865075885494ca5cb38d40e6126937146d565675769971a81f8a0) 46171074603 jr br bo))&&([dh,cz,cx,dj].all (fun r=>(dh::[cz,cx,dj]).contains r)))&&(((([cz,cx,dj].all (fun r=>(dj::[cz,cx]).contains r))&&(U (V ft) fa dq bk bd))&&(U (V 0x7c03416423431c44c58c64477484c92ca5cb78c78d60e7cf8d04918527d36d47957d679781881981b75c81d89e8df) vk dv bi bd))&&(U (V 0x60018160230348478570628748840958a88b74c88d78e44f5d08d16525937148957d769879b81d8e1) zn ii bi bh)))&&((((cd.all (fun a=>bk.contains a))&&(cd.all (fun a=>bi.contains a)))&&([dd,cz].all (fun r=>(cz::[dd]).contains r)))&&(U (V ni) ez ii bf bf)))&&((((U (V mw) fa dq be bd)&&(U (V 0x400811024c650758854948a5cb34c38d40e6526937146d561675771871971a7de81f8a0) ph jr ca bo))&&([dp,de,dd,cz].all (fun r=>(cz::[dp,de,dd]).contains r)))&&(U (V pv) er er bs bv))))&&(((((((U (V 0x5405015824c34845c54c658748850954a5cb50c48d54e58f4d05d16d269371465561675785e81f8a08a1) pk rm cb bj)&&(U (V 0x4c05015825434845c55065874885494ca5cb34c38d40e6526937146d56167577de81f8a0) dq fa cg bj))&&(U (V 0x1813024836047853484c964a7cb78c7cd44e5cf7508d17927d38d48d56968177987d981a8db8dc85d8608e2) 2275 rt bg bd))&&(U (V mw) fa dq bq bg))&&((((U (V mi) io ii bn bf)&&(U (V ft) fa dq bg bg))&&(U (V 0x6003017821836044857464478c82c948a5cb70c40d88e48f6105916526137d459571661769889981a8db79c7dd8de89f860) ez oz bL be))&&(U (V 0x1001010c21037066076c864968a74b40c40d3ce40f6927136546156d675789879985a7db81c8dd7de85f8a08a1) 27263078400 ly Z Z)))&&((((U (V 0x7808c18827c380484530644740834938a3cb3cd44f7928538148d58967d77987d989a85b81c8dd8df8e1) 52613553216 jt Z Z)&&(U (V 0x8808c17827c380484540644730834938a3cb70c74d60e64f6906d18128538948d57967d7) vh jt Z Z))&&(U (V 0x3c03014423433844056c660774864968a70b34c3cd40e4508527938d47d58168976586d971a75c7de85f8a08e2) 44711448576 dv Z Z))&&(U (V 0x6007016427436846c52872882c940d40e44f6126937146d565675775b89f8a08e1) nq pk Z Z)))&&((((U (V ft) fa dq Z Z)&&([4032,dp,de,dd,dh,cz,cx,da,dj].all (fun r=>(dj::[4032,dp,de,dd,dh,cz,cx,da]).contains r)))&&([4032,dp,de,dd,dh,cz,cx,da].all (fun r=>(dh::[4032,dp,de,dd,cz,cx,da]).contains r)))&&([4032,dp,de,dd,cz,cx,da].all (fun r=>(cz::[4032,dp,de,dd,cx,da]).contains r)))))&&((((((([4032,dp,de,dd,cx,da].all (fun r=>(cx::[4032,dp,de,dd,da]).contains r))&&([4032,dp,de,dd,da].all (fun r=>(da::[4032,dp,de,dd]).contains r)))&&([4032,dp,de,dd].all (fun r=>(4032::[dp,de,dd]).contains r)))&&([dp,de,dd].all (fun r=>(dp::[de,dd]).contains r)))&&(((([de,dd].all (fun r=>(de::[dd]).contains r))&&(U (V 0x32045f39e3633e142260e74d68c6516cf71000214161a7594945d31882c7) 587345955 ts Z Z))&&(U (V 0x35d39845931a41c3db0450804573123533944163d535138c1cb2067e381e) 10117158 587345955 Z Z))&&(U (V 0x71428858212088e41a6d724b5450e38513dd41328770159f10d8993d56c33e16cf89640472271061260061e60c) 30541873152 10117158 Z Z)))&&((((U (V 0x541c84c23607ce65a0d724b5453e38516dd11642201231e) s4 10117158 Z Z)&&(U (V 0x5d45d25d61421401448e08de8e244e44c45075a75875c2c82c62ca) 45108338688 s3 Z Z))&&(U (V 0x4c07c21c33446455067c780880938a68b54c7cd84e80f8106d15927d38948558167178187d979a89b85c81d85e8e0) s5 ly Z Z))&&(U (V 0x4936c368260164070474579f6cf68e64d60c710751619187) vu s5 Z Z)))&&((((U (V 0x1000c21437066476c874960a68b40c3ce44f5925545d58987d985a8db79c81d89e) tn ex Z Z)&&(U (V 0x2801812422c31c42051c62872c82c940c40d3ce44f5925935545d589879985a8db7dc81d7de89f8e08e1) vg ex Z Z))&&(U (V 0x2201df19e2e32612a22141d31922d7255296) ta sc Z Z))&&(U (V 0x35030d7e279f15d0db09a05c01911814b0c908800a1070461570d5094116053012044001) vi gu Z Z))))=true:=by decide +kernel
lemma e0:((((((((((U (V 0x3107a22dd25b21a19c1d92985cb54950848a4c7586496004) 46182349504 gu Z Z)&&(U (V jf) sn fg bd bd))&&(U (V 0x6007016826c36447454865875085494ca5cb40d6126536946d571675789f) 65447116800 dy bk bd))&&(U (V te) tb eg bk bd))&&((((U (V ru) sk fg bk bd)&&(U (V uy) rd my bu bu))&&(bu.all (fun a=>bf.contains a)))&&(U (V rv) iu ex cp bu)))&&((((U (V 0x10314430634738840944a3cb44f4505955d671b75c8a18e2) nq rm cq bj)&&(U (V 0x20008150280368438520748878960a30b78c80d54e84f6d08517925535d48d575685769975a89b89d85f8e0) io ez cf cq))&&(U (V 0x811033063873484093ca44b51359569971b81f8a1) gn gn cr cf))&&(U (V 0x800810c21035064875485894ca5cb54c50d58e4cf4905d16926136d471565675765871971a71b81e81f8608a1) nd lu bR bj)))&&((((U (V 0x800810c210320620724828950c48d54e58f4d05d16926136d47156567577186d96da71b81e81f8608a1) gk lu bR bj)&&(U (V rv) iu ex ct bR))&&(U (V gh) gf dv bf bd))&&(U (V 0x4805015824c35445c53063874083493ca44b40d3ce59355479881989a7db85c8dd89f860) iu oc ca bu)))&&(((((((U (V 0x6404c27c33441c56c67c75488493ca84b70c58e88f8917527d35d48d589685775a79b79d860) rh ez cg cq)&&(U (V jf) 120669 oz be be))&&(be.all (fun a=>a==dh||cg.contains a)))&&(be.all (fun a=>a==db||ct.contains a)))&&(((([db,cx,da].all (fun r=>(db::[cx,da]).contains r))&&(U (V uh) zm fq be be))&&(g3 zm 11 14 be))&&(U (V 0x7c08018827838448c58068878487c978a8cb88c84d78e80f7d08d16526937146156d67578587997da89b81c8dd7de81f8a08a1) pn dv bl bd)))&&((((U (V 0x3003413823c340444560c64d68e6cf710751) ui lu cj bj)&&(bw.all (fun a=>bd.contains a)))&&(U (V 0x3003c138240334444524728960c6cd68e70f65075155359585f8a1) dv lu bt bj))&&([dh,cz,db,da].all (fun r=>(cz::[dh,db,da]).contains r))))&&(((([dh,db,da].all (fun r=>(dh::[db,da]).contains r))&&(U (V 0x88070128240358580668738950b84c6cd5517926138148558967977d87dd8de) oa ew bq bd))&&(U (V 0x78030148260318478588640758870988b80c38d50e68f5904918d28d35d475589679785869975a85d7de8e0) sy jr bv bo))&&(U (V 0x1803011826037844852463c76086c984a54b60c38d6ce68f81051185281379471589689771879985a75b8dc89d85e89f8e0) gy tw ce bx))))&&(((((((U (V 0x4c01c23436447c550638968a80b54c6d085161679789d) dv dv bi bd)&&(U (V 0x1c01812822432042c534c40e6526137146d56967577d879989a85b81c8dd7de8a0) oa ew bs cd))&&(cv.all (fun a=>bp.contains a)))&&(bl.all (fun a=>a==db||cv.contains a)))&&(((([dh,cz,db,cx,da].all (fun r=>(db::[dh,cz,cx,da]).contains r))&&([dh,cz,cx,da].all (fun r=>(dh::[cz,cx,da]).contains r)))&&(U (V ol) 26843649625 er bx bv))&&(U (V 0x88010128240358470580628738950a68b7cc58d50e58f4d06517928938147d579661785889981a79b7dc79d8de8a1) 22548579669 dv bq bd)))&&((((U (V 0x801442062ca80c7cd78e84f8d08915125d669875c) so eo bl bf)&&(bx.all (fun a=>bl.contains a)))&&(U (V jf) dk tx ce bx))&&(U (V 0xc00c124624754c48d50e4cf5905d18527938147d58968d77987d981a85b89c8dd85e85f) nz lu cf bj)))&&((((U (V 0xc00c11422462472c854c48d5ce4cf5905118527938d47d58968177987d98da85b89c81d85e85f) gv lu cf bj)&&(U (V 0x5804012821037048855c64472c888974a8cb48c48d5ce58f6107914d27946156567d789a71b85d8e0) uu fe bq bd))&&(cf.all (fun a=>bq.contains a)))&&(U (V jf) dy nr bR cf))))&&(((((((U (V 0x4c03411c23436447c55c64472c87c974a8cb48c48d5ce4cf6107915527d46d68576d86d975a89d7de85f8e0) 158118 fe bi bd)&&(U (V ml) 162279 ii bi bf))&&(U (V 0x1c03417c23434c46452c64478c86495ca74b74c74d78e44f4906115d25d38945d571765885a75b8de8df8e1) fj fo bi bd))&&(U (V uy) dq dq bi bg))&&((((bi.all (fun a=>a==63||bt.contains a))&&(bi.all (fun a=>a==4032||ca.contains a)))&&(bi.all (fun a=>a==dp||bR.contains a)))&&(bi.all (fun a=>a==dd||ce.contains a))))&&((((U (V 0x74570140d11959328789f6c3682600) rx dn bq bi)&&(U (V 0x68080120338450570688738828940a58b60c78d68e70f6104916527d38148957967d76d885989d89e8df8a1) pn dv bp bd))&&(U (V 0x7801817823034846057c67c83494ca64b80c7cd78e78f5106918928948957178d88da8db85e) so ju bp bf))&&(U (V 0x7807816023031844857c678764834978a4cb80c60d68e68f6505118927d37146557967978d889975a71b7dc79d85e81f8e2) sl ju bp bf)))&&((((U (V 0x7c01c16423434c41c578678760830948a7cb80c60d68e68f5106518928937147158978d87d975a7db89c79d85e81f) sx eo bp bf)&&(U (V 0x6407c21c33444c56c68483ca54b70c88e5916927d381485589681779a79d8e0) su tc bp bh))&&(g3 nx 11 14 bp))&&(U (V 0x6406016826c37047456066476886c970a74b34c6526136946d57167577de) se eo bf bf))))=true:=by decide +kernel
lemma e5:((((((((((U (V 0x4805015825434c45c54865874c854950a5cb48c4cd50e54f5905d16126937146d565675779881989a85b7dc8dd) rc fe bh bd)&&(U (V 0x1011021432872882c940d40e44f5935945d571971a75b89f8a08e1) ua ii bh bh))&&(U (V gz) 10385895 eg bh bh))&&(U (V te) tb eg bh bh))&&((((U (V ug) vo fc bh be)&&(U (V 0x18030178260348418528640788870958a48b88c38d80e68f5107917938d47555d671869985a75c8de81f8e2) lq rz cc bj))&&(U (V ip) iv lu ci bj))&&(U (V 0x58070188210328440550668780888980a38b54c6cd84e80f8908116137945957967977da71b7dc7dd8e08a1) 32723435520 ix ch bo)))&&((((ch.all (fun a=>bh.contains a))&&(U (V 0x68050138320480570658740988b6cc54d8516527d779d) ew ew bp bd))&&(U (V ip) lp lp bq bp))&&(cs.all (fun a=>bq.contains a))))&&((((U (V ip) ew ew co cd)&&(U (V 0x3c00c16c25438442453866c768850980a68b34c54d64e4cf7d06d17d28537145958968176d871975a81b8dc89e85f) si ik bn bd))&&(U (V ru) sk fg bh bh))&&(U (V jf) sn fg bh bh)))&&(((((((bh.all (fun a=>a==da||cs.contains a))&&([cz,db,cx,da].all (fun r=>(da::[cz,db,cx]).contains r)))&&(U (V 0x2401c11822032842c55464c748850958a5cb48c4cd50e54f5905d16d26536146957167578587d979a81b89c8dd) jc pu bv bo))&&(U (V gi) dk dk bs bv))&&((((U (V 0xc05418426c33c42452465c78c874944a54c4cd7ce64f4d05d16525938947156d879a85e89f) fs sd cb bj)&&(U (V 0x6407c21c33444c57464c78c82c944a5cb70c88e44f5916927d38148d589681779a75b79d860) pg ia bo bo))&&(U (V 0x1802812022431c42c54865875085494ca5cb40d6127136946d565675789f) fj ry br bo))&&(U (V jj) 143395 rt bg bd)))&&((((U (V iq) 44023582720 tg bg bd)&&(U (V 0x30178218348460578638780880950a68b7ce7cf4d06516126538d46955d67577987d985a81b85c81d8a08e1) 39728599040 sw bg bd))&&(U (V 0x3802018035046853467c94ca64b78f4906116126536948d55d675789b75c8e2) eo ju bg bf))&&(U (V mj) fs eg bg bd)))&&((((U (V ga) rx dn bg bg)&&(g3 tm 12 14 bg))&&(g3 dn 11 14 bi))&&(U (V 0x3c02415426c38446c540628758870988a84b40d48e60f79061159369581669785975b8dc89f) zo ik bn bd))))&&(((((((U (V 0x6003014821836047856c63c75486ca84b70c40d58e6cf6108916526136146d57167d769871981d81e89f8a0) pa oz bn be)&&(U (V jk) lq ik bn bd))&&(U (V 0xc06c13c25438442453c668738850980a38b84c70d40e58f8908116d26537146557d669771875981a81b8dc89d89e8df860) 494143296 ik bn bd))&&(U (V ml) 9320675 oz bL be))&&((((U (V je) 59978550775 lp bL bn)&&(g3 fj 10 14 br))&&(g3 rh 9 14 cg))&&(g3 fs 10 14 cb)))&&((((U (V 0x1023063474083c938a44b6126537146d56967577987d989a85b81c8dd8a0) 22900987200 ia bs bo)&&(U (V 0x4805414c25835045c53063c734840938a44b40d3ce5935547988597da89b81c8dd89f860) kr ia bs bo))&&(U (V uf) su tc bl bh))&&(bs.all (fun a=>bl.contains a))))&&((((U (V uf) 392000983 vs co bs)&&(g3 392000983 11 14 co))&&(g3 ry 10 14 bo))&&(g3 dk 10 14 bs))))&&(((((((g3 dq 10 14 bt)&&(g3 iu 10 14 ca))&&(g3 ex 10 14 bR))&&(U (V 0x6807416027036446c56066c768864974a70b80c8cd78e88f7d08517928538147d58d689769871975b75c81e89f8e18e2) 56707203072 my bx bu))&&((((U (V 0x8804012821035847058c64472c87095ca74b78c78d8ce88f4906118528937145956d77d87997da85b89c79d81e8df) gv dv bq bd)&&(U (V mm) sj gr ch bx))&&(g3 sj 11 14 ch))&&(U (V 0x401c634c4d26587de) ij ry cd bo)))&&((((g3 ij 10 14 cd)&&(g3 dk 10 14 ce))&&(g3 nx 11 14 bw))&&(g3 iu 10 14 ct)))&&((((g3 nx 11 14 cu)&&(cu.all (fun a=>bp.contains a)))&&(U (V 0x2408413c26c35446c528688740870958a54b40c80d68f5106915927936157178d975b89e8e1) gp nr ci cf))&&(g3 gp 10 14 ci))))=true:=by decide +kernel
lemma g9:((((((((g3 nx 11 14 ck)&&(ck.all (fun a=>bp.contains a)))&&((g3 nx 11 14 cv)&&(U (V tf) 6657625 ez bz cq)))&&((g3 6657625 9 14 bz)&&(g3 gn 10 14 cr)))&&((g3 ex 10 14 bu)&&(U (V 0x401434c64875085c958a54b34c44f65875b7de8e1) np gb bj bj)))&&(((((U (V mm) sj gr cc bj)&&(g3 sj 11 14 cc))&&((U (V je) pa ez cl cq)&&(g3 pa 9 14 cl)))&&((g3 dk 10 14 bv)&&(U (V tf) 7722845 sd cj bj)))&&((g3 7722845 10 14 cj)&&((g3 iu 10 14 cp)&&(g3 io 9 14 cf)))))&&(((((U (V 0x800c110320624728950c54d48e58f4d05d15935956986d971b81e85f8a1) rc my cs bu)&&(U (V 0x8804015821032847058c64475c87092ca74b78c78d48e88f8d06118528935547557166d77d879989a8db7dc79d81e85f8e2) 60144451640 si bq bd))&&((U (V 0x6007016426c368474528728840d40e59359469971a89f8a0) pa ii bh bh)&&(cs.all (fun a=>bh.contains a))))&&((g3 sd 10 14 bj)&&(g3 tx 10 14 bx)))&&((U (V 0x6006416826c37047457927d38148558968d7) ua ez cm cq)&&((g3 ua 9 14 cm)&&(g3 zm 11 14 (B 2045))))))&&((((((B 2045).all (fun a=>be.contains a))&&(U (V gz) 664697280 ex (B 2043) bu))&&((g3 664697280 10 14 (B 2043))&&(cc.all (fun a=>bh.contains a))))&&((U (V uh) 937390135 dm (B 2039) cc)&&(g3 937390135 11 14 (B 2039))))&&((g3 ez 9 14 cq)&&((U (V je) mo dm cn cc)&&(g3 mo 11 14 cn)))))=true:=by decide +kernel
lemma n8:(((((((a1 jt 12610 16517 nn 0 0 5 Rh)&&(a1 dv wj aa5 nn 0 0 5 Ri))&&(a1 gq 1061186 802949 fw ej 0x861861 7 Rj))&&(a1 pk 12874 32897 xm 0 0 5 Qe))&&((((a1 rk 402727450 33588352 pb 32 32 6 Qf)&&(a1 rt 12354 129 255 0 0 4 Qi))&&(a1 ii 2110026 819329 ec 32 33 7 Ii))&&(a1 jm ul uv em mh 0x8238618a28a28a2 8 Ej)))&&((((a1 sw 1048834 524420 511 0 0 4 Qn)&&(a1 tg 66 786561 255 0 0 4 Qm))&&(a1 dv wj aa5 nn 2080 2145 6 Fv))&&(a1 jm ul uv em dx 0x8618a28a18a2 8 Eu)))&&((((a1 jm ul uv em dx ue 8 Ev)&&(a1 aa8 3150664 311301 ec 32 32 6 Qg))&&(a1 ly 12608 117457024 nn 0 0 4 Qu))&&(a1 ix 12610 L0 ec 2080 2144 6 Qh)))=true:=by decide +kernel
lemma n9:(((((((a1 ex rp rq di dx 0x8618a28628a2 8 Dx)&&(a1 ex rp rq di dx ue 8 Dy))&&(a1 my 2109450 819201 nn 0 0 7 Qj))&&(a1 td 134230848 117489792 fw 32 32 8 Qk))&&((((a1 fo o2 oe el 32 32 9 Ql)&&(a1 um 268513600 117458048 fw 32 35 8 Qo))&&(a1 fo o2 oe el 32 32 9 Qp))&&(a1 fe 4294968074 wd nn 32 33 6 Qq)))&&((((a1 gb 405868544 88391680 fw 0 0 8 Qr)&&(a1 fo o2 oe el 32 32 9 Qs))&&(a1 715 586 129 255 0 0 4 Qt))&&(a1 fo o2 oe el ej 0x8e48a4 9 Qv)))&&((((a1 tr 38654708522 wd pb 32 32 7 Qw)&&(a1 ik 34359749162 10737582208 ec 0 0 7 Fn))&&(a1 dy js jw df 2080 2145 9 Fo))&&(a1 dy js jw df 32 32 9 Fp)))=true:=by decide +kernel
lemma o3:(((((((a1 rz 35299330560 25769968640 ec 32 35 8 Fq)&&(a1 dy js jw df 32 33 9 Fr))&&(a1 dy js jw df 32 33 9 Fs))&&(a1 dy js jw df ej 0x8e48a1 9 Ft))&&((((a1 du fk fm dg 2080 2145 11 Fu)&&(a1 si 3146570 aa5 ec jl 0x208a2 7 Fw))&&(a1 gj zq L2 df jl 0x228a2 9 Fx))&&(a1 du fk fm dg 2080 2145 11 Fy)))&&((((a1 fd mq jv df 32 33 9 Fz)&&(a1 fd mq jv df 32 32 9 Ga))&&(a1 fd mq jv df 32 32 9 Gb))&&(a1 po 4298113034 11811946501 ec 0 0 7 Gc)))&&((((a1 pu 4429189120 9747611648 xm 0 0 7 Gl)&&(a1 fd mq jv df fv 0x218e18e4924861 9 Ef))&&(a1 fd mq jv df dx 0x8e18e4924861 9 Eg))&&(a1 du fk fm dg 2080 2145 11 Gd)))=true:=by decide +kernel
lemma o5:(((((((a1 iu 268513618 117458053 di ej 0x8a28a2 9 Ge)&&(a1 ju 4298117128 9663987717 ec 2080 2145 8 Gf))&&(a1 du fk fm dg 2080 2209 11 Gg))&&(a1 du fk fm dg 2080 2146 11 Gh))&&((((a1 du fk fm dg 32 34 11 Gi)&&(a1 du fk fm dg 32 33 11 Gj))&&(a1 gj zq L2 df ej 0x8228a1 8 Gk))&&(a1 du fk fm dg eh oj 11 Dk)))&&((((a1 fc th ss df 32 33 9 Lc)&&(a1 fc th ss df fx 0x8a28e28a2 9 Dv))&&(a1 fc th ss df ed 0x238e28a2 9 Dw))&&(a1 du fk fm dg eh oj 11 Eo)))&&((((a1 du fk fm dg es 0x8a28a38e59659658e2 11 Ep)&&(a1 eo nv o0 ec 0 0 8 Gm))&&(a1 eo nv o0 ec 0 0 8 Gn))&&(a1 eo nv o0 ec ed 0x218a38e3 8 Dz)))=true:=by decide +kernel
lemma o6:(((((((a1 eo nv o0 ec 2080 2210 8 Ea)&&(a1 fj vn vz el fx 0x8e09208e3 9 Eh))&&(a1 fj vn vz el ej 0x8e08e3 9 Ei))&&(a1 dn ee ei dc 32 32 10 Go))&&((((a1 dn ee ei dc 32 32 10 Gp)&&(a1 oz 13130 49285 ec ej 0x8e3861 8 Gq))&&(a1 eg mg oh df 32 32 9 Gr))&&(a1 dn ee ei dc 2080 2144 10 Gs)))&&((((a1 eg mg oh df 32 32 9 Gt)&&(a1 ia 269553984 88359936 fw 32 35 8 Gu))&&(a1 eg mg oh df 32 32 9 Gv))&&(a1 eg mg oh df 32 32 9 Gw)))&&((((a1 eg mg oh df fr 0x238e4921861 9 Gx)&&(a1 dn ee ei dc 2080 2080 10 Gy))&&(a1 er 12874 wc fw ej 0x861860 6 Gz))&&(a1 dq fl fp df ey 0x238238638a28a28a2 8 Ec)))=true:=by decide +kernel
lemma o7:(((((((a1 dq fl fp df dx 0x8638628a28a2 8 Eq)&&(a1 dq fl fp df dx 0x8638a28a28a2 8 Er))&&(a1 dk ev en di 32 32 9 Ha))&&(a1 dk ev en di 32 32 9 Hb))&&((((a1 dk ev en di 32 33 9 Hc)&&(a1 dk ev en di 32 33 9 Hd))&&(a1 dk ev en di dx 0x8649249248a3 9 He))&&(a1 dk ev en di 32 32 9 Hf)))&&((((a1 ii 2110026 819329 ec jl 0x22863 8 Hg)&&(a1 dk ev en di ej 0x8228a2 9 Hh))&&(a1 dk ev en di 32 32 9 Hi))&&(a1 dk ev en di ey 0x248628e4924924921 9 Ed)))&&((((a1 dk ev en di fv 0x228e4924924921 9 Ee)&&(a1 dk ev en di wh wg 9 Di))&&(a1 dk ev en di es 0x8e38638e38e4924862 9 Dj))&&(a1 dn ee ei dc mh 0x820864923924922 10 Dt)))=true:=by decide +kernel
lemma o8:(((((((a1 dn ee ei dc fv 0x20864924924922 10 Du)&&(a1 gn uk ut el dx 0x8628238e4922 9 Em))&&(a1 gn uk ut el fx 0x8238e4922 9 En))&&(a1 ib uq ur df ed 0x21822862 8 Ek))&&((((a1 ib uq ur df ed 0x218228a2 8 El)&&(a1 dm dz ef cw 32 33 10 Hj))&&(a1 dm dz ef cw 32 33 10 Hk))&&(a1 dm dz ef cw 32 33 10 Hl)))&&((((a1 dm dz ef cw 32 33 10 Hm)&&(a1 dm dz ef cw 32 33 10 Hn))&&(a1 dm dz ef cw fx 0x8a2963921 10 Ho))&&(a1 tc 269561874 122437637 df jl 0x228a2 9 Hp)))&&((((a1 dm dz ef cw 2080 2080 10 Hq)&&(a1 dm dz ef cw 32 33 10 Hr))&&(a1 dm dz ef cw 32 33 10 Hs))&&(a1 dm dz ef cw 32 33 10 Ht)))=true:=by decide +kernel
lemma o9:(((((((a1 dm dz ef cw 32 33 10 Hu)&&(a1 nt 404828186 55345153 df ej 0x862922 9 Hv))&&(a1 dm dz ef cw fr 0x208659658a2 10 Dr))&&(a1 dm dz ef cw fx 0x8659658a2 10 Ds))&&((((a1 ib uq ur df fx 0x8e18a48a2 9 Hw)&&(a1 dm dz ef cw 2080 2080 10 Hx))&&(a1 dm dz ef cw ej 0x9218a2 10 Hy))&&(a1 dm dz ef cw 32 32 10 Hz)))&&((((a1 lu 269484352 88343552 nn 0 0 7 Ia)&&(a1 dm dz ef cw 32 33 10 Ib))&&(a1 zy wj 118227077 pb 32 32 7 Km))&&(a1 dm dz ef cw eh ab9 10 Dg)))&&((((a1 dm dz ef cw es 0x8e49249239229628a2 10 Dh)&&(a1 dt fb ff cw 2080 2144 10 Ic))&&(a1 eg mg oh df ej 0x8a3822 9 Id))&&(a1 mz zx zz di ej 0x8e0863 9 Ie)))=true:=by decide +kernel
lemma p0:(((((((a1 dt fb ff cw 2080 2080 10 If)&&(a1 dt fb ff cw fx 0x9628238e4 10 Dl))&&(a1 dt fb ff cw ej 0x8238e4 10 Dm))&&(a1 oc yk vy di 2080 2275 9 Ig))&&((((a1 dt fb ff cw 32 32 10 Ih)&&(a1 mz zx zz di ej 0x8a0861 8 Ij))&&(a1 dt fb ff cw ey 0x218a59238e4924861 10 Ik))&&(a1 eg mg oh df 32 33 9 Il)))&&((((a1 eg mg oh df ed 0x228e3862 9 Im)&&(a1 dt fb ff cw 32 32 10 In))&&(a1 dt fb ff cw 32 32 10 Io))&&(a1 dt fb ff cw 32 33 10 Ip)))&&((((a1 dt fb ff cw 32 32 10 Iq)&&(a1 dt fb ff cw 32 32 10 Ir))&&(a1 dt fb ff cw fv 0x22924924924862 10 Is))&&(a1 er 12874 wc fw 32 35 8 It)))=true:=by decide +kernel
lemma p3:(((((((a1 vq 402731584 29041394816 df 32 32 9 Iu)&&(a1 dl dw eb cw 32 32 10 Iv))&&(a1 dl dw eb cw 32 33 10 Iw))&&(a1 dl dw eb cw 32 33 10 Ix))&&((((a1 tw 4298183488 26848052224 di 32 34 9 Iy)&&(a1 dl dw eb cw 32 32 10 Iz))&&(a1 dl dw eb cw 32 33 10 Ja))&&(a1 dl dw eb cw fx 0x863962921 10 Jb)))&&((((a1 jb 402653760 29041362048 pb 0 0 6 Jc)&&(a1 rm zr 16811008 xm 32 34 7 Jd))&&(a1 gc zr 26860356608 fw 32 32 8 Je))&&(a1 dq fl fp df 32 32 9 Jf)))&&((((a1 fa 35299334720 26860487680 df ej 0x8a5861 10 Jg)&&(a1 dq fl fp df 32 33 9 Jh))&&(a1 jr 35299332096 26860486656 fw 32 35 8 Ji))&&(a1 dq fl fp df 32 32 9 Jj)))=true:=by decide +kernel
lemma n3:(((((((a1 dq fl fp df ed 0x248e4921 9 Jk)&&(a1 dl dw eb cw dx 0x8a28e08e4861 10 Dn))&&(a1 dl dw eb cw ed 0x208e4861 10 Do))&&(a1 dl dw eb cw 2080 2145 10 Jl))&&((((a1 dl dw eb cw dx 0x860921923865 10 Dp)&&(a1 dl dw eb cw fr 0x20921923865 10 Dq))&&(a1 dq fl fp df 32 32 9 Jm))&&(a1 dq fl fp df 32 33 9 Jn)))&&((((a1 dq fl fp df dx 0x8a48a48e3924 9 Jo)&&(a1 dl dw eb cw 32 32 10 Jp))&&(a1 dl dw eb cw 32 33 10 Jq))&&(a1 dl dw eb cw ej 0x8a28e3 10 Jr)))&&((((a1 dl dw eb cw 32 32 10 Js)&&(a1 dl dw eb cw 32 33 10 Jt))&&(a1 dl dw eb cw eh ac0 10 Ju))&&(a1 a7 ea ep cy dr oi 14 Jv)))=true:=by decide +kernel
lemma n4:(((((((a1 fg o4 od di dx 0x9249248618a2 9 Jw)&&(a1 ob yj vx dc 32 32 10 Jx))&&(a1 a7 ea ep cy eh ab7 14 Jy))&&(a1 a7 ea ep cy eh ab8 14 Jz))&&((((a1 ex rp rq di ed 0x248a2963 10 Ka)&&(a1 fq lr lx dc 32 32 11 Kb))&&(a1 ez tu vt ec 2080 2273 9 Kc))&&(a1 gn uk ut el 32 32 10 Kd)))&&((((a1 fq lr lx dc 32 32 11 Ke)&&(a1 ex rp rq di ed 0x249628a3 10 Kf))&&(a1 fq lr lx dc 32 32 11 Kg))&&(a1 oc yk vy di ed 0x248e58a3 10 Kh)))&&((((a1 fq lr lx dc 32 32 11 Ki)&&(a1 fq lr lx dc 32 33 11 Kj))&&(a1 fq lr lx dc mh 0x9629a1924921862 11 Kk))&&(a1 ew lv ie em 32 33 9 Kl)))=true:=by decide +kernel
lemma n5:(((((((a1 ew lv ie em jl 0x23862 9 Kn)&&(a1 ew lv ie em jl 0x238e2 9 Ko))&&(a1 ew lv ie em 32 33 9 Kp))&&(a1 ew lv ie em fr 0x238e38e4922 9 Kq))&&((((a1 eu ji im dc 32 32 10 Kr)&&(a1 eu ji im dc 32 33 10 Ks))&&(a1 eu ji im dc 32 32 10 Kt))&&(a1 ew lv ie em ej 0x8a38e3 9 Ku)))&&((((a1 eu ji im dc 32 32 10 Kv)&&(a1 eu ji im dc 32 32 10 Kw))&&(a1 eu ji im dc ed 0x248e3924 10 Kx))&&(a1 a7 ea ep cy ey 0x289639678e38e5965 14 Ky)))&&((((a1 tx 4295037784 26843595781 di ed 0x218e1923 10 Lw)&&(a1 dn ee ei dc 32 32 11 Lx))&&(a1 nr 38654774072 25769985028 df jl 0x238a2 10 Ly))&&(a1 dn ee ei dc 32 32 11 Lz)))=true:=by decide +kernel
lemma n6:(((((((a1 dn ee ei dc ed 0x229a1862 11 Ma)&&(a1 dn ee ei dc 32 32 11 Mb))&&(a1 dn ee ei dc ey 0x21862926964924862 11 Mc))&&(a1 a7 ea ep cy ed 0x22924924 14 Kz))&&((((a1 nx 4697698330 29108518917 dc fr 0x258628a2922 11 La)&&(a1 a7 ea ep cy ej 0x965963 14 Lb))&&(a1 et jh il dg 32 34 11 Ld))&&(a1 et jh il dg 32 35 11 Le)))&&((((a1 ix 12610 L0 ec 32 34 7 Lf)&&(a1 et jh il dg jl 0x23924 11 Lg))&&(a1 lp zp ie cw 32 32 10 Lh))&&(a1 et jh il dg 32 32 11 Li)))&&((((a1 et jh il dg 32 33 11 Lj)&&(a1 fg o4 od di jl 0x208e2 8 Eb))&&(a1 fg o4 od di 2080 2273 8 Es))&&(a1 fg o4 od di 2080 2274 8 Et)))=true:=by decide +kernel
lemma n7:(((((((a1 ob yj vx dc 32 32 9 Lk)&&(a1 et jh il dg fr 0x249a28a1964 11 Ll))&&(a1 a7 ea ep cy jp L4 14 Lm))&&(a1 dk ev en di ed 0x258a4861 10 Ln))&&((((a1 dn ee ei dc 32 32 11 Lo)&&(a1 sd 39460084032 18337645568 df ej 0x8a28a5 10 Lp))&&(a1 dn ee ei dc 32 32 11 Lq))&&(a1 dn ee ei dc 32 32 11 Lr)))&&((((a1 ry 39594299392 26927611904 el ej 0x865862 10 Ls)&&(a1 dn ee ei dc 32 32 11 Lt))&&(a1 dn ee ei dc fy va 11 Lu))&&(a1 tm 39594310464 29108651136 ud 32 32 12 Lv)))&&((((a1 lp zp ie cw ej 0x8a28a2 10 Md)&&(a1 a7 ea ep cy fr 0x239259a4925 14 Me))&&(a1 a7 ea ep cy ed 0x23967925 14 Mf))&&(a1 vs 4563480914 20518552709 dc ed 0x258628a1 11 Mg)))=true:=by decide +kernel
lemma L8:((((a1 gr pl sr cw ed 0x248e6922 11 Dc)&&(a1 gr pl sr cw ej 0x8a18a1 11 Dd))&&(a1 a7 ea ep cy fr 0x269a69229a4 14 De))&&(a1 dm dz ef cw dx 0x9629628e4921 11 Df))=true:=by decide +kernel
lemma q1W:(!t6 cy ed 0x22924924 14 (g6 a7 ea Kz bq))=true:=by decide +kernel
lemma P2:a4 jt 12610 16517 nn 0 0 5 [] Rh Z=true:=by decide +kernel
lemma s0:b9 jt 5:=v3 (G (G n8)) a3 P2
lemma s1:b9 sv 5:=c7 (X (G (G (G c6))) (a5 s0))
lemma q2s:a4 dv wj aa5 nn 0 0 5 [] Ri Z=true:=by decide +kernel
lemma e6:b9 dv 5:=v3 (I (G n8)) a3 q2s
lemma Rk:b9 re 5:=c7 (X (I (G (G c6))) (a5 e6))
lemma q2t:a4 gq 1061186 802949 fw ej 0x861861 7 [] Rj Z=true:=by decide +kernel
lemma n0:b9 gq 7:=v3 (H (G n8)) (E s1 (E s0 (E Rk (E e6 a3)))) q2t
lemma Rl:b9 pg 7:=c7 (X (H (G (G c6))) (a5 n0))
lemma v2:b9 ja 7:=c7 (X (F (G (G c6))) (a5 n0))
lemma E9:b9 nm 7:=c7 (X (G (I (G c6))) (a5 n0))
lemma q2u:b9 ia 7:=c7 (X (I (I (G c6))) (a5 n0))
lemma I3:b9 np 7:=c7 (X (H (I (G c6))) (a5 n0))
lemma Ao:b9 ty 7:=c7 (X (F (I (G c6))) (a5 n0))
lemma O7:b9 sg 7:=c7 (X (G (H (G c6))) (a5 n0))
lemma q2g:b9 30541987840 7:=c7 (X (I (H (G c6))) (a5 n0))
lemma x3:b9 nf 5:=c7 (X (H (H (G c6))) (a5 s0))
lemma u9:b9 jn 5:=c7 (X (F (H (G c6))) (a5 s0))
lemma C0:b9 iw 5:=c7 (X (G (F (G c6))) (a5 e6))
lemma v7:b9 ic 5:=c7 (X (I (F (G c6))) (a5 s0))
lemma q1X:a4 pk 12874 32897 xm 0 0 5 [] Qe Z=true:=by decide +kernel
lemma r5:b9 pk 5:=v3 (F (G n8)) a3 q1X
lemma Ap:b9 104025 5:=c7 (X (H (F (G c6))) (a5 r5))
lemma q1Y:a4 rk 402727450 33588352 pb 32 32 6 [] Qf Z=true:=by decide +kernel
lemma I4:b9 rk 6:=v3 (G (I n8)) (E u9 a3) q1Y
lemma Aq:b9 rj 6:=c7 (X (F (F (G c6))) (a5 I4))
lemma q21:a4 rt 12354 129 255 0 0 4 [] Qi bd=true:=by decide +kernel
lemma A3:O rt bd 4:=e2 (I (I n8)) a3 q21
lemma O9:O 285283392 bk 4:=X (G (G (I c6))) A3
lemma I5:b9 rd 5:=c7 (X (I (G (I c6))) (a5 s0))
lemma jE:a4 ii 2110026 819329 ec 32 33 7 [] Ii bh=true:=by decide +kernel
lemma A0:O ii bh 7:=e2 (H (I n8)) (E (Y 4087 I5) a3) jE
lemma O1:O jo bk 7:=X (H (G (I c6))) A0
lemma aA:a4 jm ul uv em mh 0x8238618a28a28a2 8 [] Ej bk=true:=by decide +kernel
lemma eL:N jm bk 8 []:=a9 (F (I n8)) (E (Y 4079 x3) (E (Y 4079 u9) (E (Y 4079 C0) (E (Y 4079 v7) (E (Y 4079 r5) (E (Y 4079 Ap) (E (Y 4079 I4) (E (Y 4079 Aq) (E O9 (E O1 a3)))))))))) aA
lemma q26:a4 sw 1048834 524420 511 0 0 4 [] Qn bd=true:=by decide +kernel
lemma C3:O sw bd 4:=e2 (G (H n8)) a3 q26
lemma q25:a4 tg 66 786561 255 0 0 4 [] Qm bd=true:=by decide +kernel
lemma A4:O tg bd 4:=e2 (I (H n8)) a3 q25
lemma gF:a4 dv wj aa5 nn 2080 2145 6 [] Fv bd=true:=by decide +kernel
lemma j3:O dv bd 6:=e2 (H (H n8)) (E C3 (E A4 a3)) gF
lemma W8:O iw be 6:=X (F (G (I c6))) j3
lemma aM:a4 jm ul uv em dx 0x8618a28a18a2 8 [de] Eu be=true:=by decide +kernel
lemma fF:N jm be 8 [de]:=a9 (F (H n8)) (E (Y 4093 x3) (E (Y 4093 u9) (E W8 (E (Y 4093 v7) (E (Y 4093 r5) (E (Y 4093 Ap) (E (Y 4093 I4) (E (Y 4093 Aq) a3)))))))) aM
lemma aO:a4 jm ul uv em dx ue 8 [4032,de] Ev Z=true:=by decide +kernel
lemma fG:N jm Z 8 [4032,de]:=a9 (G (F n8)) (E (a5 x3) (E (a5 u9) (E (a5 C0) (E (a5 v7) (E (a5 r5) (E (a5 Ap) (E (a5 I4) (E (a5 Aq) a3)))))))) aO
lemma eM:N jm Z 8 [de]:=b5 4032 (G (I (I c6))) fF (b4 (I (I (I c6))) fG)
lemma eN:N jm Z 8 []:=b5 de (H (I (I c6))) eL (b4 (F (I (I c6))) eM)
lemma q2h:b9 jm 8:=c7 (i6 eN)
lemma x4:b9 gk 5:=c7 (X (G (H (I c6))) (a5 e6))
lemma E7:b9 gl 5:=c7 (X (I (H (I c6))) (a5 e6))
lemma E8:b9 nd 5:=c7 (X (H (H (I c6))) (a5 e6))
lemma Qx:b9 ti 5:=c7 (X (F (H (I c6))) (a5 e6))
lemma q1Z:a4 aa8 3150664 311301 ec 32 32 6 [] Qg Z=true:=by decide +kernel
lemma Qy:b9 aa8 6:=v3 (I (F n8)) (E Qx a3) q1Z
lemma Qz:b9 zv 6:=c7 (X (G (F (I c6))) (a5 Qy))
lemma q2d:a4 ly 12608 117457024 nn 0 0 4 [] Qu Z=true:=by decide +kernel
lemma x5:b9 ly 4:=v3 (H (F n8)) a3 q2d
lemma q20:a4 ix 12610 L0 ec 2080 2144 6 [] Qh Z=true:=by decide +kernel
lemma C1:b9 ix 6:=v3 (F (F n8)) (E s0 (E x5 a3)) q20
lemma Ar:b9 vd 6:=c7 (X (I (F (I c6))) (a5 C1))
lemma N9:O gl bg 6:=X (H (F (I c6))) j3
lemma Zo:a4 ex rp rq di dx 0x8618a28628a2 8 [] Dx bg=true:=by decide +kernel
lemma dT:N ex bg 8 []:=a9 (G (G n9)) (E (Y 4031 v7) (E (Y 4031 s1) (E (Y 4031 x4) (E N9 (E (Y 4031 I5) (E (Y 4031 E8) (E (Y 4031 Qz) (E (Y 4031 Ar) a3)))))))) Zo
set_option maxHeartbeats 0 in
lemma Zp:a4 ex rp rq di dx ue 8 [dh] Dy Z=true:=by decide +kernel
lemma dU:N ex Z 8 [dh]:=a9 (I (G n9)) (E (a5 v7) (E (a5 s1) (E (a5 x4) (E (a5 E7) (E (a5 I5) (E (a5 E8) (E (a5 Qz) (E (a5 Ar) a3)))))))) Zp
lemma dV:N ex Z 8 []:=b5 dh (F (F (I c6))) dT (b4 (G (G (H c6))) dU)
lemma v0:b9 ex 8:=c7 (i6 dV)
lemma O8:b9 gy 8:=c7 (X (I (G (H c6))) (a5 v0))
lemma Ra:b9 vl 8:=c7 (X (H (G (H c6))) (a5 v0))
lemma Rb:b9 vj 8:=c7 (X (F (G (H c6))) (a5 v0))
lemma q22:a4 my 2109450 819201 nn 0 0 7 [] Qj bu=true:=by decide +kernel
lemma C2:O my bu 7:=e2 (H (G n9)) a3 q22
lemma Rc:O ic bu 7:=X (G (I (H c6))) C2
lemma q23:a4 td 134230848 117489792 fw 32 32 8 [] Qk bu=true:=by decide +kernel
lemma q2i:O td bu 8:=e2 (F (G n9)) (E Rc a3) q23
lemma q2j:O sy bw 8:=X (I (I (H c6))) q2i
lemma q24:a4 fo o2 oe el 32 32 9 [] Ql bw=true:=by decide +kernel
lemma q2k:N fo bw 9 []:=a9 (G (I n9)) (E q2j a3) q24
lemma q27:a4 um 268513600 117458048 fw 32 35 8 [] Qo bj=true:=by decide +kernel
lemma As:O um bj 8:=e2 (I (I n9)) (E (c5 (H (I (H c6))) O9) a3) q27
lemma q2l:O sy bt 8:=X (F (I (H c6))) As
lemma q28:a4 fo o2 oe el 32 32 9 [db] Qp bt=true:=by decide +kernel
lemma q2m:N fo bt 9 [db]:=a9 (H (I n9)) (E q2l a3) q28
lemma P0:O s6 bd 4:=X (G (H (H c6))) A3
lemma q29:a4 fe 4294968074 wd nn 32 33 6 [] Qq bd=true:=by decide +kernel
lemma p4:O fe bd 6:=e2 (F (I n9)) (E P0 a3) q29
lemma q2a:a4 gb 405868544 88391680 fw 0 0 8 [] Qr bj=true:=by decide +kernel
lemma A5:O gb bj 8:=e2 (G (H n9)) a3 q2a
lemma Rd:O fz bz 8:=X (I (H (H c6))) A5
lemma q2b:a4 fo o2 oe el 32 32 9 [cz,db] Qs bz=true:=by decide +kernel
lemma q2n:N fo bz 9 [cz,db]:=a9 (I (H n9)) (E Rd a3) q2b
lemma q2c:a4 715 586 129 255 0 0 4 [] Qt bd=true:=by decide +kernel
lemma m1:O 715 bd 4:=e2 (H (H n9)) a3 q2c
lemma At:b9 vc 4:=c7 (X (H (H (H c6))) (a5 x5))
lemma B6:b9 tp 5:=c7 (X (F (H (H c6))) (a5 s0))
set_option maxHeartbeats 0 in
lemma q2e:a4 fo o2 oe el ej 0x8e48a4 9 [cz,db,cx] Qv bd=true:=by decide +kernel
lemma q2o:N fo bd 9 [cz,db,cx]:=a9 (F (H n9)) (E P0 (E p4 (E (Y 4094 At) (E (Y 4094 B6) a3)))) q2e
lemma q2p:N fo bd 9 [cz,db]:=b5 cx (G (F (H c6))) q2n (b4 (I (F (H c6))) q2o)
lemma q2q:N fo bd 9 [db]:=b5 cz (H (F (H c6))) q2m (b4 (F (F (H c6))) q2p)
lemma q2r:N fo bd 9 []:=b5 db (G (G (F c6))) q2k (b4 (I (G (F c6))) q2q)
lemma P1:O fo bd 9:=i6 q2r
lemma Re:O ij bL 9:=X (H (G (F c6))) P1
lemma q2f:a4 tr 38654708522 wd pb 32 32 7 [] Qw bd=true:=by decide +kernel
lemma Rf:O tr bd 7:=e2 (G (F n9)) (E p4 a3) q2f
set_option maxHeartbeats 0 in
lemma fX:a4 ik 34359749162 10737582208 ec 0 0 7 [] Fn bd=true:=by decide +kernel
lemma w9:O ik bd 7:=e2 (I (F n9)) a3 fX
set_option maxHeartbeats 0 in
lemma fY:a4 dy js jw df 2080 2145 9 [] Fo cm=true:=by decide +kernel
lemma nI:N dy cm 9 []:=a9 (H (F n9)) (E (c5 (F (G (F c6))) Rf) (E (c5 (F (G (F c6))) w9) a3)) fY
lemma fZ:a4 dy js jw df 32 32 9 [dj] Fp bz=true:=by decide +kernel
lemma nJ:N dy bz 9 [dj]:=a9 (F (F n9)) (E Rd a3) fZ
lemma W0:O tq bq 4:=X (G (I (F c6))) m1
set_option maxHeartbeats 0 in
lemma gA:a4 rz 35299330560 25769968640 ec 32 35 8 [] Fq bj=true:=by decide +kernel
lemma W1:O rz bj 8:=e2 (G (G o3)) (E (c5 (I (I (F c6))) W0) a3) gA
set_option maxHeartbeats 0 in
lemma gB:a4 dy js jw df 32 33 9 [cx,dj] Fr bt=true:=by decide +kernel
lemma nK:N dy bt 9 [cx,dj]:=a9 (I (G o3)) (E (c5 (H (I (F c6))) w9) a3) gB
lemma nL:O fe bw 7:=X (F (I (F c6))) C2
lemma gC:a4 dy js jw df 32 33 9 [cz,cx,dj] Fs bw=true:=by decide +kernel
lemma nM:N dy bw 9 [cz,cx,dj]:=a9 (H (G o3)) (E nL a3) gC
lemma G6:O 910 bd 4:=X (G (H (F c6))) m1
lemma H2:b9 pt 5:=c7 (X (I (H (F c6))) (a5 e6))
set_option maxHeartbeats 0 in
lemma gD:a4 dy js jw df ej 0x8e48a1 9 [cz,db,cx,dj] Ft bd=true:=by decide +kernel
lemma nN:N dy bd 9 [cz,db,cx,dj]:=a9 (F (G o3)) (E w9 (E p4 (E G6 (E (Y 4094 H2) a3)))) gD
lemma nO:N dy bd 9 [cz,cx,dj]:=b5 db (G (G (F c6))) nM (b4 (H (H (F c6))) nN)
lemma nP:N dy bd 9 [cx,dj]:=b5 cz (H (F (H c6))) nK (b4 (F (H (F c6))) nO)
lemma nQ:N dy bd 9 [dj]:=b5 cx (G (F (H c6))) nJ (b4 (G (F (F c6))) nP)
lemma nR:N dy bd 9 []:=b5 dj (I (F (F c6))) nI (b4 (H (F (F c6))) nQ)
lemma z6:O dy bd 9:=i6 nR
lemma nS:O ta bL 9:=X (F (F (F c6))) z6
lemma gE:a4 du fk fm dg 2080 2145 11 [] Fu bL=true:=by decide +kernel
lemma nT:N du bL 11 []:=a9 (G (I o3)) (E Re (E nS a3)) gE
lemma W2:O ij bq 9:=X (G (G (G b8))) P1
lemma Mk:O tp be 6:=X (I (G (G b8))) p4
lemma W3:O ri be 6:=X (H (G (G b8))) p4
lemma G7:O ux bd 4:=X (F (G (G b8))) m1
lemma gG:a4 si 3146570 aa5 ec jl 0x208a2 7 [] Fw bd=true:=by decide +kernel
lemma W4:O si bd 7:=e2 (I (I o3)) (E m1 (E G7 (E j3 a3))) gG
lemma D9:O rn be 6:=X (G (I (G b8))) j3
set_option maxHeartbeats 0 in
lemma gH:a4 gj zq L2 df jl 0x228a2 9 [] Fx be=true:=by decide +kernel
lemma L9:O gj be 9:=e2 (H (I o3)) (E Mk (E W3 (E D9 a3))) gH
lemma nU:O nr bq 9:=X (I (I (G b8))) L9
lemma gI:a4 du fk fm dg 2080 2145 11 [dj] Fy bq=true:=by decide +kernel
lemma nV:N du bq 11 [dj]:=a9 (F (I o3)) (E W2 (E nU a3)) gI
lemma nW:O gj bn 9:=X (H (I (G b8))) z6
lemma nX:O s4 bw 7:=X (F (I (G b8))) C2
lemma gJ:a4 fd mq jv df 32 33 9 [] Fz bw=true:=by decide +kernel
lemma nY:N fd bw 9 []:=a9 (G (H o3)) (E nX a3) gJ
lemma nZ:O ja bz 8:=X (G (H (G b8))) A5
lemma gK:a4 fd mq jv df 32 32 9 [db] Ga bz=true:=by decide +kernel
lemma oA:N fd bz 9 [db]:=a9 (I (H o3)) (E nZ a3) gK
lemma W5:O ja bt 8:=X (I (H (G b8))) A5
lemma gL:a4 fd mq jv df 32 32 9 [db,cx] Gb bt=true:=by decide +kernel
lemma oB:N fd bt 9 [db,cx]:=a9 (H (H o3)) (E W5 a3) gL
lemma G8:O rr bd 4:=X (H (H (G b8))) A4
lemma z7:O sf bd 4:=X (F (H (G b8))) m1
lemma v5:b9 jg 5:=c7 (X (G (F (G b8))) (a5 e6))
lemma gM:a4 po 4298113034 11811946501 ec 0 0 7 [] Gc bd=true:=by decide +kernel
lemma M0:O po bd 7:=e2 (F (H o3)) a3 gM
lemma gV:a4 pu 4429189120 9747611648 xm 0 0 7 [] Gl bo=true:=by decide +kernel
lemma M6:O pu bo 7:=e2 (G (F o3)) a3 gV
lemma X8:O jc br 7:=X (I (F (G b8))) M6
lemma Zw:a4 fd mq jv df fv 0x218e18e4924861 9 [cz,db,cx] Ef br=true:=by decide +kernel
lemma eG:N fd br 9 [cz,db,cx]:=a9 (I (F o3)) (E (Y 4030 Ao) (E (Y 4030 v2) (E (c5 (H (F (G b8))) G7) (E (c5 (H (F (G b8))) G8) (E (c5 (H (F (G b8))) z7) (E (Y 4030 v5) (E (c5 (H (F (G b8))) M0) (E (Y 4030 H2) (E X8 a3))))))))) Zw
lemma Zx:a4 fd mq jv df dx 0x8e18e4924861 9 [dh,cz,db,cx] Eg bd=true:=by decide +kernel
lemma eH:N fd bd 9 [dh,cz,db,cx]:=a9 (H (F o3)) (E (Y 4094 Ao) (E (Y 4094 v2) (E G7 (E G8 (E z7 (E (Y 4094 v5) (E M0 (E (Y 4094 H2) a3)))))))) Zx
lemma oC:N fd bd 9 [cz,db,cx]:=b5 dh (F (F (G b8))) eG (b4 (G (G (I b8))) eH)
lemma oD:N fd bd 9 [db,cx]:=b5 cz (H (F (H c6))) oB (b4 (I (G (I b8))) oC)
lemma oE:N fd bd 9 [db]:=b5 cx (G (F (H c6))) oA (b4 (H (G (I b8))) oD)
lemma oF:N fd bd 9 []:=b5 db (G (G (F c6))) nY (b4 (I (G (F c6))) oE)
lemma W6:O fd bd 9:=i6 oF
lemma Ml:O fc bn 9:=X (F (G (I b8))) W6
lemma gN:a4 du fk fm dg 2080 2145 11 [da,dj] Gd bn=true:=by decide +kernel
lemma oG:N du bn 11 [da,dj]:=a9 (F (F o3)) (E nW (E Ml a3)) gN
lemma Mm:O zu be 6:=X (G (I (I b8))) p4
lemma W7:O jt be 6:=X (I (I (I b8))) p4
lemma gO:a4 iu 268513618 117458053 di ej 0x8a28a2 9 [] Ge be=true:=by decide +kernel
lemma Mn:O iu be 9:=e2 (G (G o5)) (E D9 (E Mm (E W7 (E W8 a3)))) gO
lemma Mo:O gy bp 9:=X (H (I (I b8))) Mn
lemma Mp:O vv bf 6:=X (F (I (I b8))) j3
lemma W9:O ti bf 6:=X (G (H (I b8))) j3
set_option maxHeartbeats 0 in
lemma gP:a4 ju 4298117128 9663987717 ec 2080 2145 8 [] Gf bf=true:=by decide +kernel
lemma B5:O ju bf 8:=e2 (I (G o5)) (E Mp (E W9 a3)) gP
lemma Mq:O ny bp 8:=X (I (H (I b8))) B5
lemma gQ:a4 du fk fm dg 2080 2209 11 [cx,da,dj] Gg bp=true:=by decide +kernel
lemma oH:N du bp 11 [cx,da,dj]:=a9 (H (G o5)) (E Mo (E Mq a3)) gQ
lemma oI:O se bi 8:=X (H (H (I b8))) B5
lemma X0:O dy bi 9:=X (F (H (I b8))) L9
lemma gR:a4 du fk fm dg 2080 2146 11 [db,cx,da,dj] Gh bi=true:=by decide +kernel
lemma oJ:N du bi 11 [db,cx,da,dj]:=a9 (F (G o5)) (E oI (E X0 a3)) gR
lemma oK:O sx bl 8:=X (G (F (I b8))) B5
lemma gS:a4 du fk fm dg 32 34 11 [cz,db,cx,da,dj] Gi bl=true:=by decide +kernel
lemma oL:N du bl 11 [cz,db,cx,da,dj]:=a9 (G (I o5)) (E oK a3) gS
lemma oM:O 65431392000 bk 9:=X (I (F (I b8))) z6
lemma gT:a4 du fk fm dg 32 33 11 [dd,cz,db,cx,da,dj] Gj bk=true:=by decide +kernel
lemma oN:N du bk 11 [dd,cz,db,cx,da,dj]:=a9 (I (I o5)) (E oM a3) gT
lemma M1:b9 s2 5:=c7 (X (H (F (I b8))) (a5 e6))
lemma M2:b9 uu 5:=c7 (X (F (F (I b8))) (a5 s0))
lemma G9:b9 pm 5:=c7 (X (G (G (H b8))) (a5 s0))
lemma M3:b9 sq 5:=c7 (X (I (G (H b8))) (a5 e6))
lemma H0:b9 gv 5:=c7 (X (H (G (H b8))) (a5 e6))
lemma M4:b9 sp 7:=c7 (X (F (G (H b8))) (a5 n0))
lemma z8:b9 fz 7:=c7 (X (G (I (H b8))) (a5 n0))
lemma u6:b9 gu 8:=c7 (X (I (I (H b8))) (a5 v0))
lemma E0:b9 ro 5:=c7 (X (H (I (H b8))) (a5 e6))
lemma oO:b9 503441280 7:=c7 (X (F (I (H b8))) (a5 n0))
lemma gU:a4 gj zq L2 df ej 0x8228a1 8 [] Gk Z=true:=by decide +kernel
lemma H1:b9 gj 8:=v3 (H (I o5)) (E I4 (E B6 (E E0 (E oO a3)))) gU
lemma M5:b9 sc 8:=c7 (X (G (H (H b8))) (a5 H1))
lemma X1:b9 ui 5:=c7 (X (I (H (H b8))) (a5 e6))
lemma Zb:a4 du fk fm dg eh oj 11 [de,dd,cz,db,cx,da,dj] Dk bd=true:=by decide +kernel
lemma dF:N du bd 11 [de,dd,cz,db,cx,da,dj]:=a9 (F (I o5)) (E (Y 4094 O8) (E (Y 4094 I3) (E (Y 4094 M1) (E (Y 4094 M2) (E (Y 4094 G9) (E (Y 4094 M3) (E (Y 4094 H0) (E (Y 4094 M4) (E (Y 4094 z8) (E (Y 4094 u6) (E (Y 4094 H1) (E (Y 4094 M5) (E z6 a3))))))))))))) Zb
lemma zU:O ri cp 7:=X (H (H (H b8))) C2
lemma lX:a4 fc th ss df 32 33 9 [] Lc cp=true:=by decide +kernel
lemma zV:N fc cp 9 []:=a9 (G (H o5)) (E zU a3) lX
lemma zW:N fc cr 9 [da]:=m0 [da] (c5 (F (H (H b8))) Ml)
lemma Y5:b9 tv 6:=c7 (X (G (F (H b8))) (a5 C1))
lemma Y1:O gf bi 6:=X (I (F (H b8))) j3
lemma Nl:O gk bi 6:=X (H (F (H b8))) j3
lemma Zm:a4 fc th ss df fx 0x8a28e28a2 9 [cx,da] Dv ca=true:=by decide +kernel
lemma dR:N fc ca 9 [cx,da]:=a9 (I (H o5)) (E (c5 (F (F (H b8))) W3) (E (c5 (F (F (H b8))) D9) (E (Y 3965 Y5) (E (Y 3965 u9) (E (c5 (G (G (F b8))) Y1) (E (c5 (G (G (F b8))) Nl) a3)))))) Zm
lemma H8:b9 gf 5:=c7 (X (I (G (F b8))) (a5 e6))
set_option maxHeartbeats 0 in
lemma Zn:a4 fc th ss df ed 0x238e28a2 9 [cz,cx,da] Dw be=true:=by decide +kernel
lemma dS:N fc be 9 [cz,cx,da]:=a9 (H (H o5)) (E W3 (E D9 (E (Y 4093 Y5) (E (Y 4093 u9) (E (Y 4093 H8) a3))))) Zn
lemma zX:N fc be 9 [cx,da]:=b5 cz (H (G (F b8))) dR (b4 (F (G (F b8))) dS)
lemma zY:N fc be 9 [da]:=b5 cx (G (I (F b8))) zW (b4 (I (I (F b8))) zX)
lemma zZ:N fc be 9 []:=b5 da (H (I (F b8))) zV (b4 (F (I (F b8))) zY)
lemma Pl:O fc be 9:=i6 zZ
lemma aG:a4 du fk fm dg eh oj 11 [63,de,dd,cz,db,cx,da,dj] Eo be=true:=by decide +kernel
lemma eZ:N du be 11 [63,de,dd,cz,db,cx,da,dj]:=a9 (F (H o5)) (E (Y 4093 O8) (E (Y 4093 I3) (E (Y 4093 M1) (E (Y 4093 M2) (E (Y 4093 G9) (E (Y 4093 M3) (E (Y 4093 H0) (E (Y 4093 M4) (E (Y 4093 z8) (E (Y 4093 u6) (E (Y 4093 H1) (E (Y 4093 M5) (E Pl a3))))))))))))) aG
set_option maxHeartbeats 0 in
lemma aH:a4 du fk fm dg es 0x8a28a38e59659658e2 11 [63,4032,de,dd,cz,db,cx,da,dj] Ep Z=true:=by decide +kernel
lemma fA:N du Z 11 [63,4032,de,dd,cz,db,cx,da,dj]:=a9 (G (F o5)) (E (a5 O8) (E (a5 I3) (E (a5 M1) (E (a5 M2) (E (a5 G9) (E (a5 M3) (E (a5 H0) (E (a5 M4) (E (a5 z8) (E (a5 u6) (E (a5 H1) (E (a5 M5) a3)))))))))))) aH
lemma dG:N du Z 11 [63,de,dd,cz,db,cx,da,dj]:=b5 4032 (G (I (I c6))) eZ (b4 (G (H (F b8))) fA)
lemma oP:N du Z 11 [de,dd,cz,db,cx,da,dj]:=b5 63 (I (H (F b8))) dF (b4 (H (H (F b8))) dG)
lemma oQ:N du Z 11 [dd,cz,db,cx,da,dj]:=b5 de (H (I (I c6))) oN (b4 (F (H (F b8))) oP)
lemma oR:N du Z 11 [cz,db,cx,da,dj]:=b5 dd (G (F (F b8))) oL (b4 (I (F (F b8))) oQ)
lemma oS:N du Z 11 [db,cx,da,dj]:=b5 cz (H (F (F b8))) oJ (b4 (F (F (F b8))) oR)
lemma oT:N du Z 11 [cx,da,dj]:=b5 db (G (G (G c4))) oH (b4 (I (G (G c4))) oS)
lemma oU:N du Z 11 [da,dj]:=b5 cx (H (G (G c4))) oG (b4 (F (G (G c4))) oT)
lemma oV:N du Z 11 [dj]:=b5 da (G (I (G c4))) nV (b4 (I (I (G c4))) oU)
lemma oW:N du Z 11 []:=b5 dj (H (I (G c4))) nT (b4 (H (F (F c6))) oV)
lemma oX:b9 du 11:=c7 (i6 oW)
lemma gW:a4 eo nv o0 ec 0 0 8 [] Gm bu=true:=by decide +kernel
lemma oY:N eo bu 8 []:=a9 (I (F o5)) a3 gW
lemma gX:a4 eo nv o0 ec 0 0 8 [cx] Gn cu=true:=by decide +kernel
lemma oZ:N eo cu 8 [cx]:=a9 (H (F o5)) a3 gX
lemma N0:O 53261 bg 4:=X (F (I (G c4))) A4
lemma Nm:O vw bg 4:=X (G (H (G c4))) A4
lemma Pt:O 151589 bg 4:=X (I (H (G c4))) A4
lemma M7:b9 sh 5:=c7 (X (H (H (G c4))) (a5 e6))
lemma Ab:O gm bg 6:=X (F (H (G c4))) j3
lemma Zq:a4 eo nv o0 ec ed 0x218a38e3 8 [db,cx] Dz cb=true:=by decide +kernel
lemma dW:N eo cb 8 [db,cx]:=a9 (F (F o5)) (E (c5 (G (F (G c4))) N0) (E (c5 (G (F (G c4))) Nm) (E (c5 (G (F (G c4))) Pt) (E (Y 4027 M7) (E (c5 (G (F (G c4))) Ab) a3))))) Zq
lemma B7:b9 gm 5:=c7 (X (I (F (G c4))) (a5 e6))
set_option maxHeartbeats 0 in
lemma Zr:a4 eo nv o0 ec 2080 2210 8 [dh,db,cx] Ea bf=true:=by decide +kernel
lemma dX:N eo bf 8 [dh,db,cx]:=a9 (G (G o6)) (E (Y 4091 M7) (E (Y 4091 B7) a3)) Zr
lemma pA:N eo bf 8 [db,cx]:=b5 dh (H (F (G c4))) dW (b4 (F (F (G c4))) dX)
lemma pB:N eo bf 8 [cx]:=b5 db (G (G (I c4))) oZ (b4 (I (G (I c4))) pA)
lemma pC:N eo bf 8 []:=b5 cx (H (G (I c4))) oY (b4 (F (G (I c4))) pB)
lemma z9:O eo bf 8:=i6 pC
lemma Py:O vm bi 4:=X (G (I (I c4))) C3
lemma eW:O td cl 8:=X (I (I (I c4))) As
lemma eX:O ph cn 8:=X (H (I (I c4))) eW
lemma eY:O 49392312366 bR 8:=X (F (I (I c4))) eX
lemma u7:b9 gx 5:=c7 (X (G (H (I c4))) (a5 s0))
lemma Zy:a4 fj vn vz el fx 0x8e09208e3 9 [] Eh bR=true:=by decide +kernel
lemma eI:N fj bR 9 []:=a9 (I (G o6)) (E (Y 3963 v5) (E (Y 3963 H2) (E (c5 (I (H (I c4))) z9) (E (c5 (H (H (I c4))) Py) (E eY (E (Y 3963 u7) a3)))))) Zy
lemma Zz:a4 fj vn vz el ej 0x8e08e3 9 [cz] Ei bf=true:=by decide +kernel
lemma eJ:N fj bf 9 [cz]:=a9 (H (G o6)) (E (Y 4091 v5) (E (Y 4091 H2) (E z9 (E (Y 4091 u7) a3)))) Zz
lemma eK:N fj bf 9 []:=b5 cz (F (H (I c4))) eI (b4 (G (F (I c4))) eJ)
lemma Mr:O fj bf 9:=i6 eK
lemma pD:O fj bl 9:=X (I (F (I c4))) Mr
lemma gY:a4 dn ee ei dc 32 32 10 [] Go bl=true:=by decide +kernel
lemma pE:N dn bl 10 []:=a9 (F (G o6)) (E pD a3) gY
lemma gZ:a4 dn ee ei dc 32 32 10 [dd] Gp bf=true:=by decide +kernel
lemma pF:N dn bf 10 [dd]:=a9 (G (I o6)) (E Mr a3) gZ
lemma H3:O uw be 4:=X (H (F (I c4))) m1
lemma H4:O 29120 be 4:=X (F (F (I c4))) m1
set_option maxHeartbeats 0 in
lemma hB:a4 oz 13130 49285 ec ej 0x8e3861 8 [] Gq be=true:=by decide +kernel
lemma r4:O oz be 8:=e2 (I (I o6)) (E Mk (E W7 (E H3 (E H4 a3)))) hB
lemma hC:a4 eg mg oh df 32 32 9 [] Gr be=true:=by decide +kernel
lemma Ms:O eg be 9:=e2 (H (I o6)) (E r4 a3) hC
lemma X2:O fs be 9:=X (G (G (H c4))) Ms
lemma hE:a4 dn ee ei dc 2080 2144 10 [dp,dd] Gs be=true:=by decide +kernel
lemma pG:N dn be 10 [dp,dd]:=a9 (F (I o6)) (E X2 (E r4 a3)) hE
lemma X3:O eg bn 9:=X (I (G (H c4))) Ms
lemma pH:N eg bz 9 []:=m0 [] (c5 (H (G (H c4))) X3)
lemma hG:a4 eg mg oh df 32 32 9 [cx] Gt bt=true:=by decide +kernel
lemma pI:N eg bt 9 [cx]:=a9 (G (H o6)) (E W5 a3) hG
lemma hH:a4 ia 269553984 88359936 fw 32 35 8 [] Gu bo=true:=by decide +kernel
lemma v6:O ia bo 8:=e2 (I (H o6)) (E (c5 (F (G (H c4))) O9) a3) hH
lemma pJ:O gq br 8:=X (G (I (H c4))) v6
lemma hJ:a4 eg mg oh df 32 32 9 [cz,cx] Gv br=true:=by decide +kernel
lemma pK:N eg br 9 [cz,cx]:=a9 (H (H o6)) (E pJ a3) hJ
lemma Mt:O ja bw 8:=X (I (I (H c4))) v6
lemma hO:a4 eg mg oh df 32 32 9 [dh,cz,cx] Gw bw=true:=by decide +kernel
lemma pL:N eg bw 9 [dh,cz,cx]:=a9 (F (H o6)) (E Mt a3) hO
lemma hQ:a4 eg mg oh df fr 0x238e4921861 9 [dh,cz,db,cx] Gx bd=true:=by decide +kernel
lemma pM:N eg bd 9 [dh,cz,db,cx]:=a9 (G (F o6)) (E (Y 4094 v2) (E W4 (E (Y 4094 n0) (E G6 (E m1 (E (Y 4094 Rk) (E (Y 4094 s0) a3))))))) hQ
lemma pN:N eg bd 9 [dh,cz,cx]:=b5 db (G (G (F c6))) pL (b4 (H (I (H c4))) pM)
lemma pO:N eg bd 9 [cz,cx]:=b5 dh (F (F (G b8))) pK (b4 (F (I (H c4))) pN)
lemma pP:N eg bd 9 [cx]:=b5 cz (H (F (H c6))) pI (b4 (G (H (H c4))) pO)
lemma pQ:N eg bd 9 []:=b5 cx (G (F (H c6))) pH (b4 (F (G (I c4))) pP)
lemma H5:O eg bd 9:=i6 pQ
lemma Mu:O fs bd 9:=X (I (H (H c4))) H5
lemma hU:a4 dn ee ei dc 2080 2080 10 [4032,dp,dd] Gy bd=true:=by decide +kernel
lemma pR:N dn bd 10 [4032,dp,dd]:=a9 (I (F o6)) (E z6 (E Mu a3)) hU
lemma X4:b9 ts 5:=c7 (X (H (H (H c4))) (a5 s0))
lemma B8:b9 gw 5:=c7 (X (F (H (H c4))) (a5 s0))
lemma H6:b9 tz 5:=c7 (X (G (F (H c4))) (a5 r5))
lemma M8:b9 iz 5:=c7 (X (I (F (H c4))) (a5 e6))
lemma x0:b9 jd 4:=c7 (X (H (F (H c4))) (a5 x5))
lemma X5:b9 ub 4:=c7 (X (F (F (H c4))) (a5 x5))
lemma X6:b9 uc 4:=c7 (X (G (G (F c4))) (a5 x5))
lemma hV:a4 er 12874 wc fw ej 0x861860 6 [] Gz Z=true:=by decide +kernel
lemma x1:b9 er 6:=v3 (H (F o6)) (E r5 (E x0 (E X5 (E X6 a3)))) hV
lemma Zt:a4 dq fl fp df ey 0x238238638a28a28a2 8 [] Ec bd=true:=by decide +kernel
lemma eB:N dq bd 8 []:=a9 (F (F o6)) (E (Y 4094 B7) (E (Y 4094 B8) (E (Y 4094 u7) (E (Y 4094 H6) (E (Y 4094 r5) (E (Y 4094 M8) (E (Y 4094 x0) (E (Y 4094 x1) (E m1 (E w9 (E z7 a3))))))))))) Zt
lemma Ac:O iz bi 6:=X (I (G (F c4))) j3
lemma aI:a4 dq fl fp df dx 0x8638628a28a2 8 [63] Eq bi=true:=by decide +kernel
lemma fB:N dq bi 8 [63]:=a9 (G (G o7)) (E (Y 3967 B7) (E (Y 3967 B8) (E (Y 3967 u7) (E (Y 3967 H6) (E (Y 3967 r5) (E Ac (E (Y 3967 x0) (E (Y 3967 x1) a3)))))))) aI
lemma aJ:a4 dq fl fp df dx 0x8638a28a28a2 8 [63,cz] Er Z=true:=by decide +kernel
lemma fC:N dq Z 8 [63,cz]:=a9 (I (G o7)) (E (a5 B7) (E (a5 B8) (E (a5 u7) (E (a5 H6) (E (a5 r5) (E (a5 M8) (E (a5 x0) (E (a5 x1) a3)))))))) aJ
lemma eC:N dq Z 8 [63]:=b5 cz (H (F (F b8))) fB (b4 (H (G (F c4))) fC)
lemma eD:N dq Z 8 []:=b5 63 (I (H (F b8))) eB (b4 (F (G (F c4))) eC)
lemma X7:b9 dq 8:=c7 (i6 eD)
lemma pS:O kr cb 8:=X (G (I (F c4))) A5
lemma hW:a4 dk ev en di 32 32 9 [] Ha cb=true:=by decide +kernel
lemma pT:N dk cb 9 []:=a9 (H (G o7)) (E pS a3) hW
lemma hX:a4 dk ev en di 32 32 9 [] Hb be=true:=by decide +kernel
lemma Mv:O dk be 9:=e2 (F (G o7)) (E r4 a3) hX
lemma pU:N dk cg 9 [dp]:=m0 [dp] (c5 (I (I (F c4))) Mv)
lemma pV:O jc bs 7:=X (H (I (F c4))) M6
lemma hY:a4 dk ev en di 32 33 9 [4032,dp] Hc bs=true:=by decide +kernel
lemma pW:N dk bs 9 [4032,dp]:=a9 (G (I o7)) (E pV a3) hY
lemma hZ:a4 dk ev en di 32 33 9 [4032,dp,dd] Hd br=true:=by decide +kernel
lemma pX:N dk br 9 [4032,dp,dd]:=a9 (I (I o7)) (E X8 a3) hZ
lemma M9:O rt bg 4:=X (F (I (F c4))) m1
lemma Mw:O yi bg 4:=X (G (H (F c4))) m1
lemma N1:O sf bg 4:=X (I (H (F c4))) A3
lemma H7:O 37449 bg 4:=X (H (H (F c4))) m1
lemma X9:b9 kr 7:=c7 (X (F (H (F c4))) (a5 n0))
set_option maxHeartbeats 0 in
lemma iA:a4 dk ev en di dx 0x8649249248a3 9 [63,4032,dp,dd] He bg=true:=by decide +kernel
lemma pY:N dk bg 9 [63,4032,dp,dd]:=a9 (H (I o7)) (E (Y 4031 v5) (E (Y 4031 x1) (E M9 (E Mw (E N0 (E N1 (E H7 (E (Y 4031 X9) a3)))))))) iA
lemma pZ:N dk bg 9 [4032,dp,dd]:=b5 63 (G (F (F c4))) pX (b4 (I (F (F c4))) pY)
lemma qA:N dk bg 9 [4032,dp]:=b5 dd (H (F (F c4))) pW (b4 (F (F (F c4))) pZ)
lemma qB:N dk bg 9 [dp]:=b5 4032 (G (G (G c8))) pU (b4 (I (G (G c8))) qA)
lemma qC:N dk bg 9 []:=b5 dp (H (G (G c8))) pT (b4 (F (G (G c8))) qB)
lemma Mx:O dk bg 9:=i6 qC
lemma Y0:O dk bn 9:=X (G (I (G c8))) Mx
lemma qD:N dk bn 9 []:=m0 [] Y0
lemma qE:O pp bp 8:=X (I (I (G c8))) B5
set_option maxHeartbeats 0 in
lemma iB:a4 dk ev en di 32 32 9 [] Hf bp=true:=by decide +kernel
lemma My:O dk bp 9:=e2 (F (I o7)) (E qE a3) iB
lemma qF:N dk bp 9 [cx]:=m0 [cx] My
lemma Mz:O ig bi 6:=X (H (I (G c8))) j3
lemma Na:O uw bf 4:=X (F (I (G c8))) m1
lemma Y2:O my bf 6:=X (G (H (G c8))) p4
set_option maxHeartbeats 0 in
lemma iC:a4 ii 2110026 819329 ec jl 0x22863 8 [] Hg bf=true:=by decide +kernel
lemma B9:O ii bf 8:=e2 (G (H o7)) (E Na (E Y2 (E (Y 4091 I5) a3))) iC
lemma Nb:O oz bi 8:=X (I (H (G c8))) B9
lemma iD:a4 dk ev en di ej 0x8228a2 9 [] Hh bi=true:=by decide +kernel
lemma Nc:O dk bi 9:=e2 (I (H o7)) (E (Y 3967 x1) (E Mz (E Y1 (E Nb a3)))) iD
lemma qG:N dk bi 9 [db,cx]:=m0 [db,cx] Nc
lemma Nd:O pp bl 8:=X (H (H (G c8))) z9
lemma iE:a4 dk ev en di 32 32 9 [] Hi bl=true:=by decide +kernel
lemma qH:O dk bl 9:=e2 (H (H o7)) (E Nd a3) iE
lemma qI:N dk bl 9 [cz,db,cx]:=m0 [cz,db,cx] qH
lemma qJ:N dk bw 9 []:=m0 [] (c5 (F (H (G c8))) My)
lemma qK:N dk bt 9 [db]:=m0 [db] (c5 (G (F (G c8))) Nc)
lemma qL:N dk bz 9 [cz,db]:=m0 [cz,db] (c5 (H (G (H c4))) Y0)
lemma Y3:O ig bd 6:=X (I (F (G c8))) j3
lemma Zu:a4 dk ev en di ey 0x248628e4924924921 9 [cz,db,cx] Ed br=true:=by decide +kernel
lemma eE:N dk br 9 [cz,db,cx]:=a9 (F (H o7)) (E (Y 4030 z8) (E (c5 (H (F (G b8))) P0) (E (c5 (H (F (G b8))) G8) (E (c5 (H (F (G b8))) z7) (E (c5 (H (F (G b8))) A3) (E (c5 (H (F (G b8))) G6) (E (c5 (H (F (G b8))) m1) (E (Y 4030 v5) (E (c5 (H (F (G b8))) Y3) (E X8 (E (c5 (H (F (G c8))) H7) a3))))))))))) Zu
lemma Zv:a4 dk ev en di fv 0x228e4924924921 9 [dh,cz,db,cx] Ee bd=true:=by decide +kernel
lemma eF:N dk bd 9 [dh,cz,db,cx]:=a9 (G (F o7)) (E (Y 4094 z8) (E P0 (E G8 (E z7 (E A3 (E G6 (E m1 (E (Y 4094 v5) (E Y3 a3))))))))) Zv
lemma qM:N dk bd 9 [cz,db,cx]:=b5 dh (F (F (G b8))) eE (b4 (G (G (I b8))) eF)
lemma qN:N dk bd 9 [cz,db]:=b5 cx (G (F (H c6))) qL (b4 (I (F (H c6))) qM)
lemma qO:N dk bd 9 [db]:=b5 cz (H (F (H c6))) qK (b4 (F (F (H c6))) qN)
lemma qP:N dk bd 9 []:=b5 db (G (G (F c6))) qJ (b4 (I (G (F c6))) qO)
lemma Nf:O dk bd 9:=i6 qP
lemma qQ:O dk bf 9:=X (F (F (G c8))) Nf
lemma qR:N dk bf 9 [dd,cz,db,cx]:=m0 [dd,cz,db,cx] qQ
lemma qS:N dk be 9 [dp,dd,cz,db,cx]:=m0 [dp,dd,cz,db,cx] Mv
lemma qT:N dk bd 9 [4032,dp,dd,cz,db,cx]:=m0 [4032,dp,dd,cz,db,cx] Nf
lemma Y4:b9 ig 5:=c7 (X (G (G (I c8))) (a5 e6))
set_option maxHeartbeats 0 in
lemma Yz:a4 dk ev en di wh wg 9 [63,4032,dp,dd,cz,db,cx] Di bg=true:=by decide +kernel
lemma dD:N dk bg 9 [63,4032,dp,dd,cz,db,cx]:=a9 (I (F o7)) (E (Y 4031 x1) (E (Y 4031 X9) (E (Y 4031 x0) (E (Y 4031 X6) (E (Y 4031 X5) (E (Y 4031 v5) (E (Y 4031 B6) (E (Y 4031 r5) (E (Y 4031 s0) (E (Y 4031 z8) (E (Y 4031 H8) (E (Y 4031 Y4) (E M9 (E Mw (E N0 (E N1 (E H7 a3))))))))))))))))) Yz
def Db:List J:=[⟨15,0x3fc00000ff,0x2623084002020933,0x3fc00000cc,0x2623087fc20209cc,0x2623084002020900,0x1000000001000000,0,0x1000000001000000,0x40041041040041041⟩,⟨960,0x1fffc00001ff00,0x4040000400205204,0x1fffc00001ad00,0x405fffc40021ad04,0x4040000400200004,0x40040000,0,0x40040000,0x41041041001001041⟩,⟨61440,0x1fe0000001fe0000,0x80041188c4cca040,0x1fe0000001320000,0x9fe41188c532a040,0x80041188c400a040,0x40000000000001000,0,0x40000000000001000,0x1041041041040041⟩,⟨0x3c0000000,0xe00000003e000000,0x1998e63339110488,0xe000000006000000,0xf998e63307110488,0x1998e63301110488,0x1041000000000,0,0x1041000000000,0x41040000041041041⟩,⟨0x40001041,0x1e007c0001e0700,0x2a09281108120511,0x1e007c0000c0200,0x2be92fd1080c0211,0x2a09281108000011,0x1040001000000000,0,0x1040001000000000,0x40001040041041041⟩,⟨0x80002082,0x1e000003c1e0000f,0x40d042241120520c,0x1e000003c0c00003,0x5ed04227d0c05203,0x40d0422410005200,0,0,0,0x41041041041041041⟩,⟨0x100004104,0xe000f8003e003800,0x42600c846442822,0xe000f80038001000,0xe426f8c878441022,0x42600c840440022,0x40001041001,0,0x40001041001,0x41041001040000040⟩,⟨0x200008208,0x1f003c0001c0f0,0x91009502a08980c0,0x1f003c00004030,0x911f953ea0884030,0x91009502a0880000,0x40001000040000040,0,0x40001000040000040,0x1040041001041001⟩]
set_option maxHeartbeats 0 in
lemma Ws:Db=g6 dk ev Dj Z:=by rfl
noncomputable abbrev Yj:=m2 dk ev en di es
abbrev U3:=k8 di es 0x8e38638e38e4924862 9 [63,4032,dp,dd,dh,cz,db,cx] dk Db
abbrev U0:=U3.flatMap (fun s=>k7 dk di es 8 (true,s))
noncomputable abbrev T3:=t1 dk ev en di es 8
set_option maxHeartbeats 0 in
lemma Wc:(U0.take 46).all (T3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wd:(U0.drop 46).all (T3)=true:=by decide +kernel
lemma Yd:U0.all (T3)=true:=r6 Wc Wd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Za:U3.all (Yj 9)=true:=t7 dk ev en di es 6 U3 (by decide +kernel) Yd
lemma dE:N dk Z 9 [63,4032,dp,dd,dh,cz,db,cx]:=A6 Ws (H (F o7)) (E (a5 x1) (E (a5 X9) (E (a5 x0) (E (a5 X6) (E (a5 X5) (E (a5 v5) (E (a5 B6) (E (a5 r5) (E (a5 s0) (E (a5 z8) (E (a5 H8) (E (a5 Y4) a3)))))))))))) Za
lemma qU:N dk Z 9 [63,4032,dp,dd,cz,db,cx]:=b5 dh (F (F (I c6))) dD (b4 (I (G (I c8))) dE)
lemma qV:N dk Z 9 [4032,dp,dd,cz,db,cx]:=b5 63 (I (H (F b8))) qT (b4 (H (G (I c8))) qU)
lemma qW:N dk Z 9 [dp,dd,cz,db,cx]:=b5 4032 (G (I (I c6))) qS (b4 (F (G (I c8))) qV)
lemma qX:N dk Z 9 [dd,cz,db,cx]:=b5 dp (G (I (I c8))) qR (b4 (I (I (I c8))) qW)
lemma qY:N dk Z 9 [cz,db,cx]:=b5 dd (G (F (F b8))) qI (b4 (H (I (I c8))) qX)
lemma qZ:N dk Z 9 [db,cx]:=b5 cz (H (F (F b8))) qG (b4 (I (G (I b8))) qY)
lemma rA:N dk Z 9 [cx]:=b5 db (G (G (G c4))) qF (b4 (I (G (I c4))) qZ)
lemma rB:N dk Z 9 []:=b5 cx (H (G (G c4))) qD (b4 (F (G (I c4))) rA)
lemma N2:b9 dk 9:=c7 (i6 rB)
lemma Qd:O gw bL 6:=X (F (I (I c8))) p4
lemma eV:O fs bL 9:=X (G (H (I c8))) X2
lemma Zk:a4 dn ee ei dc mh 0x820864923924922 10 [63,4032,dp,dd] Dt bL=true:=by decide +kernel
lemma dP:N dn bL 10 [63,4032,dp,dd]:=a9 (F (F o7)) (E (Y 2047 O7) (E (Y 2047 X4) (E (Y 2047 B7) (E (Y 2047 M7) (E Qd (E (Y 2047 u7) (E (Y 2047 H6) (E (Y 2047 X7) (E (Y 2047 N2) (E eV a3)))))))))) Zk
lemma Zl:a4 dn ee ei dc fv 0x20864924924922 10 [63,4032,dp,dd,dj] Du Z=true:=by decide +kernel
lemma dQ:N dn Z 10 [63,4032,dp,dd,dj]:=a9 (G (G o8)) (E (a5 O7) (E (a5 X4) (E (a5 B7) (E (a5 M7) (E (a5 B8) (E (a5 u7) (E (a5 H6) (E (a5 X7) (E (a5 N2) a3))))))))) Zl
lemma rC:N dn Z 10 [63,4032,dp,dd]:=b5 dj (H (I (G c4))) dP (b4 (I (H (I c8))) dQ)
lemma rD:N dn Z 10 [4032,dp,dd]:=b5 63 (I (H (F b8))) pR (b4 (I (F (F c4))) rC)
lemma rE:N dn Z 10 [dp,dd]:=b5 4032 (G (I (I c6))) pG (b4 (H (H (I c8))) rD)
lemma rF:N dn Z 10 [dd]:=b5 dp (G (I (I c8))) pF (b4 (F (H (I c8))) rE)
lemma rG:N dn Z 10 []:=b5 dd (G (F (F b8))) pE (b4 (G (F (I c8))) rF)
lemma rH:b9 dn 10:=c7 (i6 rG)
lemma Ng:b9 vf 10:=c7 (X (I (F (I c8))) (a5 rH))
lemma Nh:O ny bl 8:=X (H (F (I c8))) z9
lemma rI:O sl bl 8:=X (F (F (I c8))) z9
lemma Ni:O fc bk 9:=X (G (G (H c8))) W6
lemma rJ:O io bf 8:=X (I (G (H c8))) r4
lemma Nj:O rh be 8:=X (H (G (H c8))) r4
lemma Ad:O io bi 7:=X (F (G (H c8))) A0
lemma aD:a4 gn uk ut el dx 0x8628238e4922 9 [] Em ca=true:=by decide +kernel
lemma eR:N gn ca 9 []:=a9 (I (G o8)) (E (c5 (F (F (H b8))) D9) (E (c5 (F (F (H b8))) H3) (E (c5 (F (F (H b8))) H4) (E (Y 3965 u9) (E (Y 3965 x4) (E (c5 (F (F (H b8))) Nj) (E (c5 (G (G (F b8))) Nl) (E (c5 (G (G (F b8))) Ad) a3)))))))) aD
lemma aE:a4 gn uk ut el fx 0x8238e4922 9 [cz] En be=true:=by decide +kernel
lemma eS:N gn be 9 [cz]:=a9 (H (G o8)) (E D9 (E H3 (E H4 (E (Y 4093 u9) (E (Y 4093 x4) (E Nj a3)))))) aE
lemma eT:N gn be 9 []:=b5 cz (H (G (F b8))) eR (b4 (G (F (I c4))) eS)
lemma rK:O gn be 9:=i6 eT
lemma Nk:b9 vp 9:=c7 (X (G (I (H c8))) (a5 N2))
lemma E1:b9 lw 6:=c7 (X (I (I (H c8))) (a5 C1))
lemma aB:a4 ib uq ur df ed 0x21822862 8 [] Ek bg=true:=by decide +kernel
lemma eO:N ib bg 8 []:=a9 (F (G o8)) (E (Y 4031 E8) (E N9 (E (Y 4031 x3) (E (Y 4031 v2) (E (Y 4031 E1) a3))))) aB
lemma aC:a4 ib uq ur df ed 0x218228a2 8 [dh] El Z=true:=by decide +kernel
lemma eP:N ib Z 8 [dh]:=a9 (G (I o8)) (E (a5 E8) (E (a5 E7) (E (a5 x3) (E (a5 v2) (E (a5 E1) a3))))) aC
lemma eQ:N ib Z 8 []:=b5 dh (F (F (I c6))) eO (b4 (G (G (H c6))) eP)
lemma Y6:b9 ib 8:=c7 (i6 eQ)
lemma iF:a4 dm dz ef cw 32 33 10 [] Hj bj=true:=by decide +kernel
lemma rL:N dm bj 10 []:=a9 (I (I o8)) (E A5 a3) iF
lemma rM:O mx ck 8:=X (H (I (H c8))) v6
lemma iG:a4 dm dz ef cw 32 33 10 [da] Hk ck=true:=by decide +kernel
lemma rN:N dm ck 10 [da]:=a9 (H (I o8)) (E rM a3) iG
lemma rO:O gb cl 8:=X (F (I (H c8))) A5
lemma iH:a4 dm dz ef cw 32 33 10 [db,da] Hl cl=true:=by decide +kernel
lemma rP:N dm cl 10 [db,da]:=a9 (F (I o8)) (E rO a3) iH
lemma rQ:O mx cd 8:=X (G (H (H c8))) v6
lemma iI:a4 dm dz ef cw 32 33 10 [db,cx,da] Hm cd=true:=by decide +kernel
lemma rR:N dm cd 10 [db,cx,da]:=a9 (G (H o8)) (E rQ a3) iI
lemma rS:O gb bo 8:=X (I (H (H c8))) v6
lemma iJ:a4 dm dz ef cw 32 33 10 [cz,db,cx,da] Hn bo=true:=by decide +kernel
lemma rT:N dm bo 10 [cz,db,cx,da]:=a9 (I (H o8)) (E rS a3) iJ
lemma N3:O uj bk 4:=X (H (H (H c8))) m1
lemma H9:b9 gb 7:=c7 (X (F (H (H c8))) (a5 n0))
lemma Y7:b9 mx 7:=c7 (X (G (F (H c8))) (a5 n0))
set_option maxHeartbeats 0 in
lemma iK:a4 dm dz ef cw fx 0x8a2963921 10 [dh,cz,db,cx,da] Ho bk=true:=by decide +kernel
lemma rU:N dm bk 10 [dh,cz,db,cx,da]:=a9 (H (H o8)) (E (Y 4079 Y6) (E (Y 4079 E7) (E (Y 4079 E1) (E N3 (E (Y 4079 H9) (E (Y 4079 Y7) a3)))))) iK
lemma rV:N dm bk 10 [cz,db,cx,da]:=b5 dh (I (F (H c8))) rT (b4 (H (F (H c8))) rU)
lemma rW:N dm bk 10 [db,cx,da]:=b5 cz (F (F (H c8))) rR (b4 (G (G (F c8))) rV)
lemma rX:N dm bk 10 [db,da]:=b5 cx (I (G (F c8))) rP (b4 (H (G (F c8))) rW)
lemma rY:N dm bk 10 [da]:=b5 db (F (G (F c8))) rN (b4 (G (I (F c8))) rX)
lemma rZ:N dm bk 10 []:=b5 da (I (I (F c8))) rL (b4 (F (I (F b8))) rY)
lemma Nn:O gp bh 9:=X (H (I (F c8))) L9
lemma Y8:O iv bh 6:=X (F (I (F c8))) j3
lemma sA:O 357912576 bh 6:=X (G (H (F c8))) j3
lemma No:O re bh 6:=X (I (H (F c8))) j3
lemma iL:a4 tc 269561874 122437637 df jl 0x228a2 9 [] Hp bh=true:=by decide +kernel
lemma N4:O tc bh 9:=e2 (F (H o8)) (E Y8 (E sA (E No a3))) iL
lemma iM:a4 dm dz ef cw 2080 2080 10 [de] Hq bh=true:=by decide +kernel
lemma sB:N dm bh 10 [de]:=a9 (G (F o8)) (E Nn (E N4 a3)) iM
lemma sC:O nm cj 8:=X (H (H (F c8))) A5
lemma iN:a4 dm dz ef cw 32 33 10 [ds,de] Hr cj=true:=by decide +kernel
lemma sD:N dm cj 10 [ds,de]:=a9 (I (F o8)) (E sC a3) iN
lemma iO:a4 dm dz ef cw 32 33 10 [ds,de,da] Hs bw=true:=by decide +kernel
lemma sE:N dm bw 10 [ds,de,da]:=a9 (H (F o8)) (E Mt a3) iO
lemma iP:a4 dm dz ef cw 32 33 10 [ds,de,db,da] Ht bt=true:=by decide +kernel
lemma sF:N dm bt 10 [ds,de,db,da]:=a9 (F (F o8)) (E W5 a3) iP
lemma sG:O nm br 8:=X (F (H (F c8))) v6
lemma iQ:a4 dm dz ef cw 32 33 10 [ds,de,cz,db,da] Hu br=true:=by decide +kernel
lemma sH:N dm br 10 [ds,de,cz,db,da]:=a9 (G (G o9)) (E sG a3) iQ
lemma Y9:O aa6 bd 4:=X (G (F (F c8))) m1
lemma N5:b9 gp 8:=c7 (X (I (F (F c8))) (a5 H1))
lemma N6:O uo bf 4:=X (H (F (F c8))) C3
lemma sN:O rl bf 6:=X (F (F (F c8))) p4
lemma sO:O rj bf 7:=X (G (G (G c9))) Rf
lemma iR:a4 nt 404828186 55345153 df ej 0x862922 9 [] Hv bf=true:=by decide +kernel
lemma Np:O nt bf 9:=e2 (I (G o9)) (E Y2 (E N6 (E sN (E sO a3)))) iR
lemma Al:O nt bn 9:=X (I (G (G c9))) Np
lemma Zi:a4 dm dz ef cw fr 0x208659658a2 10 [ds,de,dh,cz,db,da] Dr bz=true:=by decide +kernel
lemma dN:N dm bz 10 [ds,de,dh,cz,db,da]:=a9 (H (G o9)) (E (Y 3582 v2) (E (Y 3582 E9) (E (c5 (H (G (G c9))) G7) (E (c5 (H (G (G c9))) z7) (E (c5 (H (G (G c9))) Y9) (E (Y 3582 N5) (E (c5 (H (G (H c4))) Al) a3))))))) Zi
set_option maxHeartbeats 0 in
lemma Zj:a4 dm dz ef cw fx 0x8659658a2 10 [ds,de,dh,cz,db,cx,da] Ds bd=true:=by decide +kernel
lemma dO:N dm bd 10 [ds,de,dh,cz,db,cx,da]:=a9 (F (G o9)) (E (Y 4094 v2) (E (Y 4094 E9) (E G7 (E z7 (E Y9 (E (Y 4094 N5) a3)))))) Zj
lemma sI:N dm bd 10 [ds,de,dh,cz,db,da]:=b5 cx (G (F (H c6))) dN (b4 (F (G (G c9))) dO)
lemma sJ:N dm bd 10 [ds,de,cz,db,da]:=b5 dh (F (F (G b8))) sH (b4 (G (I (G c9))) sI)
lemma sK:N dm bd 10 [ds,de,db,da]:=b5 cz (H (F (H c6))) sF (b4 (I (I (G c9))) sJ)
lemma sL:N dm bd 10 [ds,de,da]:=b5 db (G (G (F c6))) sE (b4 (H (I (G c9))) sK)
lemma sM:N dm bd 10 [ds,de]:=b5 da (F (I (G c9))) sD (b4 (G (H (G c9))) sL)
lemma Nq:O gl bf 6:=X (I (H (G c9))) j3
lemma Nr:O lw bf 7:=X (H (H (G c9))) M0
lemma iS:a4 ib uq ur df fx 0x8e18a48a2 9 [] Hw bf=true:=by decide +kernel
lemma Ns:O ib bf 9:=e2 (G (I o9)) (E W9 (E Y2 (E N6 (E Nq (E Nr (E (Y 4091 E8) a3)))))) iS
lemma iT:a4 dm dz ef cw 2080 2080 10 [63,ds,de] Hx bf=true:=by decide +kernel
lemma sP:N dm bf 10 [63,ds,de]:=a9 (I (I o9)) (E Np (E Ns a3)) iT
lemma Z0:b9 aa7 5:=c7 (X (F (H (G c9))) (a5 e6))
set_option maxHeartbeats 0 in
lemma iU:a4 dm dz ef cw ej 0x9218a2 10 [63,dp,ds,de] Hy bq=true:=by decide +kernel
lemma sQ:N dm bq 10 [63,dp,ds,de]:=a9 (H (I o9)) (E (Y 3071 H9) (E (Y 3071 E9) (E (Y 3071 N5) (E (Y 3071 Z0) a3)))) iU
lemma Nt:O gp bn 9:=X (G (F (G c9))) z6
lemma iV:a4 dm dz ef cw 32 32 10 [63,dp,ds,de,da] Hz bn=true:=by decide +kernel
lemma sR:N dm bn 10 [63,dp,ds,de,da]:=a9 (F (I o9)) (E Nt a3) iV
lemma iW:a4 lu 269484352 88343552 nn 0 0 7 [] Ia bj=true:=by decide +kernel
lemma x2:O lu bj 7:=e2 (G (H o9)) a3 iW
lemma sS:O 22900901184 bj 7:=X (I (F (G c9))) x2
lemma sT:O fz bv 8:=X (H (F (G c9))) v6
def Fb:List J:=[⟨31,0xfffff00000003ff,ym,0xfffff000000024c,yl,yn,0,0,0,1⟩,⟨0x1f000,ab5,xo,ab6,xn,xp,0,0,0,1⟩,⟨0x7c0000,zd,ww,ze,wv,wx,0,0,0,1⟩,⟨0x1f000000,wo,zf,wp,wk,zg,0,0,0,1⟩,⟨0x1041001,0x1f000000000007c00,xh,0x1f000000000001800,xg,xi,1,0,1,0⟩,⟨0x4104004,aa3,yc,aa4,ya,yd,0,0,0,1⟩,⟨0x8208008,yr,xy,yu,xu,xz,0,0,0,1⟩,⟨0x10410010,wr,yx,wt,wq,yy,0,0,0,1⟩]
set_option maxHeartbeats 0 in
lemma Yk:Fb=g6 dm dz Ib bi:=by rfl
noncomputable abbrev fH:=m2 dm dz ef cw 32
abbrev V2:=k8 cw 32 33 10 [63,dp,ds,de,cx,da] dm Fb
abbrev U6:=V2.flatMap (fun s=>k7 dm cw 32 9 (true,s))
noncomputable abbrev T4:=t1 dm dz ef cw 32 9
set_option maxHeartbeats 0 in
lemma Wu:(U6.take 43).all (T4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wv:(U6.drop 43).all (T4)=true:=by decide +kernel
lemma aP:U6.all (T4)=true:=r6 Wu Wv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iX:V2.all (fH 10)=true:=t7 dm dz ef cw 32 7 V2 (by decide +kernel) aP
lemma sU:N dm bi 10 [63,dp,ds,de,cx,da]:=A6 Yk (I (H o9)) (E (Y 3967 N5) a3) iX
lemma Nu:b9 rc 5:=c7 (X (F (F (G c9))) (a5 s0))
lemma N7:b9 iv 5:=c7 (X (G (G (I c9))) (a5 e6))
lemma Z1:b9 rl 5:=c7 (X (I (G (I c9))) (a5 s0))
lemma Z2:b9 lq 6:=c7 (X (H (G (I c9))) (a5 Qy))
lemma lI:a4 zy wj 118227077 pb 32 32 7 [] Km bd=true:=by decide +kernel
lemma yK:O zy bd 7:=e2 (H (H o9)) (E j3 a3) lI
lemma Pc:O zt bp 7:=X (F (G (I c9))) yK
lemma Yx:a4 dm dz ef cw eh ab9 10 [63,dp,ds,de,cz,cx,da] Dg bp=true:=by decide +kernel
lemma dB:N dm bp 10 [63,dp,ds,de,cz,cx,da]:=a9 (F (H o9)) (E (Y 3839 H9) (E (Y 3839 E9) (E (Y 3839 v2) (E (Y 3839 At) (E (Y 3839 Y7) (E (Y 3839 x3) (E (Y 3839 E1) (E (Y 3839 Z0) (E (Y 3839 Nu) (E (Y 3839 N7) (E (Y 3839 Z1) (E (Y 3839 Z2) (E Pc a3))))))))))))) Yx
def Da:List J:=[⟨31,0xfffff00000003ff,ym,0xfffff000000024c,yl,yn,0x1000000001000001,0,0x1000000001000001,0x40041041040041040⟩,⟨0x1f000,ab5,xo,ab6,xn,xp,0x40040000000000000,0,0x40040000000000000,0x1001041041041041⟩,⟨0x7c0000,zd,ww,ze,wv,wx,0x1040040000,0,0x1040040000,0x41041040001001041⟩,⟨0x1f000000,wo,zf,wp,wk,zg,0x1040000001040,0,0x1040000001040,0x41040001041040001⟩,⟨0x1041001,0x1f000000000007c00,xh,0x1f000000000001800,xg,xi,0x40041000001040000,0,0x40041000001040000,0x1000041040001041⟩,⟨0x2082002,0x7e00003f000007800f,0x810421400a50900444206000c,0x7e00003f0000018003,0x81042147ea5093f4442018003,0x810421400a509004442000000,0x1001040000000041,0,0x1001040000000041,0x40040001041041000⟩,⟨0x4104004,aa3,yc,aa4,ya,yd,0x1000000040000000,0,0x1000000040000000,0x40041041001041041⟩,⟨0x8208008,yr,xy,yu,xu,xz,0x40040000000000,0,0x40040000000000,0x41001001041041041⟩,⟨0x10410010,wr,yx,wt,wq,yy,0x1040041000,0,0x1040041000,0x41041040001000041⟩]
set_option maxHeartbeats 0 in
lemma Wr:Da=g6 dm dz Dh Z:=by rfl
noncomputable abbrev Yi:=m2 dm dz ef cw es
abbrev U2:=k8 cw es 0x8e49249239229628a2 10 [63,dp,ds,de,cz,db,cx,da] dm Da
abbrev T9:=U2.flatMap (fun s=>k7 dm cw es 9 (true,s))
noncomputable abbrev T2:=t1 dm dz ef cw es 9
set_option maxHeartbeats 0 in
lemma Wa:(T9.take 55).all (T2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wb:(T9.drop 55).all (T2)=true:=by decide +kernel
lemma Yc:T9.all (T2)=true:=r6 Wa Wb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yy:U2.all (Yi 10)=true:=t7 dm dz ef cw es 7 U2 (by decide +kernel) Yc
lemma dC:N dm Z 10 [63,dp,ds,de,cz,db,cx,da]:=A6 Wr (G (F o9)) (E (a5 H9) (E (a5 E9) (E (a5 v2) (E (a5 At) (E (a5 Y7) (E (a5 x3) (E (a5 E1) (E (a5 Z0) (E (a5 Nu) (E (a5 N7) (E (a5 Z1) (E (a5 Z2) a3)))))))))))) Yy
lemma sV:N dm Z 10 [63,dp,ds,de,cz,cx,da]:=b5 db (G (G (G c4))) dB (b4 (G (I (I c9))) dC)
lemma sW:N dm Z 10 [63,dp,ds,de,cx,da]:=b5 cz (H (F (F b8))) sU (b4 (I (I (I c9))) sV)
lemma sX:N dm Z 10 [63,dp,ds,de,da]:=b5 cx (H (G (G c4))) sR (b4 (H (I (I c9))) sW)
lemma sY:N dm Z 10 [63,dp,ds,de]:=b5 da (G (I (G c4))) sQ (b4 (F (I (I c9))) sX)
lemma sZ:N dm Z 10 [63,ds,de]:=b5 dp (G (I (I c8))) sP (b4 (G (H (I c9))) sY)
lemma tA:N dm Z 10 [ds,de]:=b5 63 (I (H (F b8))) sM (b4 (I (H (I c9))) sZ)
lemma tB:N dm Z 10 [de]:=b5 ds (H (H (I c9))) sB (b4 (F (H (I c9))) tA)
lemma tC:N dm Z 10 []:=b5 de (H (I (I c6))) rZ (b4 (F (I (I c6))) tB)
lemma Z3:b9 dm 10:=c7 (i6 tC)
lemma N8:b9 mo 10:=c7 (X (G (F (I c9))) (a5 Z3))
lemma Nv:O jo bn 8:=X (I (F (I c9))) r4
lemma iY:a4 dt fb ff cw 2080 2144 10 [] Ic bn=true:=by decide +kernel
lemma tD:N dt bn 10 []:=a9 (I (F o9)) (E X3 (E Nv a3)) iY
lemma Nw:O sv bf 6:=X (H (F (I c9))) p4
lemma iZ:a4 eg mg oh df ej 0x8a3822 9 [] Id bf=true:=by decide +kernel
lemma tE:O eg bf 9:=e2 (H (F o9)) (E W9 (E B9 (E (Y 4091 B6) (E Nw a3)))) iZ
lemma Nx:O eg bi 9:=X (F (F (I c9))) tE
lemma tF:O jo bf 8:=X (G (G (H c9))) B9
set_option maxHeartbeats 0 in
lemma jA:a4 mz zx zz di ej 0x8e0863 9 [] Ie bf=true:=by decide +kernel
lemma tG:O mz bf 9:=e2 (F (F o9)) (E (Y 4091 B6) (E Nr (E tF (E (Y 4091 x4) a3)))) jA
lemma tH:O mz bi 9:=X (I (G (H c9))) tG
lemma jB:a4 dt fb ff cw 2080 2080 10 [cx] If bi=true:=by decide +kernel
lemma tI:N dt bi 10 [cx]:=a9 (G (G p0)) (E Nx (E tH a3)) jB
lemma Z4:O eg bg 9:=X (H (G (H c9))) H5
lemma Ny:O zw bk 4:=X (F (G (H c9))) A3
set_option maxHeartbeats 0 in
lemma Zc:a4 dt fb ff cw fx 0x9628238e4 10 [cz,cx] Dl bo=true:=by decide +kernel
lemma dH:N dt bo 10 [cz,cx]:=a9 (I (G p0)) (E (Y 4015 x3) (E (Y 4015 C1) (E (c5 (G (I (H c9))) N9) (E (c5 (G (I (H c9))) Z4) (E (c5 (F (G (H c4))) O1) (E (c5 (F (G (H c4))) Ny) a3)))))) Zc
lemma Zd:a4 dt fb ff cw ej 0x8238e4 10 [de,cz,cx] Dm bg=true:=by decide +kernel
lemma dI:N dt bg 10 [de,cz,cx]:=a9 (H (G p0)) (E (Y 4031 x3) (E (Y 4031 C1) (E N9 (E Z4 a3)))) Zd
lemma tJ:N dt bg 10 [cz,cx]:=b5 de (I (I (H c9))) dH (b4 (H (I (H c9))) dI)
lemma O0:b9 s3 5:=c7 (X (F (I (H c9))) (a5 e6))
set_option maxHeartbeats 0 in
lemma jC:a4 oc yk vy di 2080 2275 9 [] Ig bv=true:=by decide +kernel
lemma tK:O oc bv 9:=e2 (F (G p0)) (E (Y 3551 H8) (E (Y 3551 O0) a3)) jC
lemma tL:O ex ck 9:=X (G (H (H c9))) tK
lemma jD:a4 dt fb ff cw 32 32 10 [dh,cz,cx] Ih ck=true:=by decide +kernel
lemma tM:N dt ck 10 [dh,cz,cx]:=a9 (G (I p0)) (E tL a3) jD
lemma jF:a4 mz zx zz di ej 0x8a0861 8 [] Ij bk=true:=by decide +kernel
lemma tN:O mz bk 8:=e2 (I (I p0)) (E (Y 4079 E1) (E (Y 4079 C1) (E O1 (E (Y 4079 x4) a3)))) jF
def Fc:List J:=[⟨15,0xfff00000000ff,yp,0xfff000000009c,yo,yq,0x1000041041001,0,0x1000041041001,0x1040041000000040⟩,⟨960,0xfffff000000003ff00,yf,0xfffff000000002dd00,ye,yg,0x40040,0,0x40040,0x1041041041001001⟩,⟨61440,St,xw,aa0,xv,xx,0x40000000000,0,0x40000000000,0x1041001041041041⟩,⟨0x3c0000,yv,wy,yw,wu,wz,0x1041001001001000,0,0x1041001001001000,0x40040040041⟩,⟨0x1041041,ac1,xk,ac2,xj,xl,4096,0,4096,0x1041041041040041⟩,⟨0x2082082,aa1,xe,aa2,xd,xf,0x1000000040000,0,0x1000000040000,0x1040041041001041⟩,⟨0x4104104,zh,xr,zi,xq,xt,0x41000001000000,0,0x41000001000000,0x1000041040041041⟩,⟨0x8208208,wm,zk,wn,wl,zl,0x41040000000,0,0x41040000000,0x1041000001041041⟩]
set_option maxHeartbeats 0 in
lemma Yl:Fc=g6 dt fb Ik bk:=by rfl
noncomputable abbrev fI:=m2 dt fb ff cw ey
abbrev V3:=k8 cw ey 0x218a59238e4924861 10 [dh,cz,db,cx] dt Fc
abbrev U7:=V3.flatMap (fun s=>k7 dt cw ey 9 (true,s))
noncomputable abbrev T5:=t1 dt fb ff cw ey 9
set_option maxHeartbeats 0 in
lemma Ww:(U7.take 25).all (T5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wx:(U7.drop 25).all (T5)=true:=by decide +kernel
lemma aQ:U7.all (T5)=true:=r6 Ww Wx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jG:V3.all (fI 10)=true:=t7 dt fb ff cw ey 7 V3 (by decide +kernel) aQ
lemma tO:N dt bk 10 [dh,cz,db,cx]:=A6 Yl (H (I p0)) (E (Y 4079 v0) (E (Y 4079 Y6) (E (Y 4079 x4) (E (Y 4079 E7) (E (Y 4079 v7) (E (Y 4079 Ar) (E (Y 4079 C1) (E (Y 4079 e6) (E Ny (E O1 (E tN a3))))))))))) jG
lemma tP:N dt bk 10 [dh,cz,cx]:=b5 db (F (G (F c8))) tM (b4 (H (I (H c4))) tO)
lemma tQ:N eg cc 9 []:=m0 [] (c5 (I (H (H c9))) X3)
lemma tR:N eg ch 9 [cx]:=m0 [cx] (c5 (H (H (H c9))) Nx)
lemma tS:N eg co 9 [cz,cx]:=m0 [cz,cx] (c5 (F (H (H c9))) Z4)
lemma tT:O re ci 7:=X (G (F (H c9))) x2
lemma jH:a4 eg mg oh df 32 33 9 [dh,cz,cx] Il ci=true:=by decide +kernel
lemma tU:N eg ci 9 [dh,cz,cx]:=a9 (F (I p0)) (E tT a3) jH
lemma Nz:O 3727374 bh 6:=X (I (F (H c9))) p4
lemma jI:a4 eg mg oh df ed 0x228e3862 9 [dh,cz,db,cx] Im bh=true:=by decide +kernel
lemma tV:N eg bh 9 [dh,cz,db,cx]:=a9 (G (H p0)) (E No (E A0 (E (Y 4087 s1) (E (Y 4087 e6) (E Nz a3))))) jI
lemma tW:N eg bh 9 [dh,cz,cx]:=b5 db (H (F (H c9))) tU (b4 (H (I (H c4))) tV)
lemma tX:N eg bh 9 [cz,cx]:=b5 dh (F (F (H c9))) tS (b4 (F (I (H c4))) tW)
lemma tY:N eg bh 9 [cx]:=b5 cz (G (G (F c9))) tR (b4 (G (H (H c4))) tX)
lemma tZ:N eg bh 9 []:=b5 cx (I (G (F c9))) tQ (b4 (F (G (I c4))) tY)
lemma I0:O eg bh 9:=i6 tZ
lemma uA:O eg bp 9:=X (H (G (F c9))) I0
lemma jJ:a4 dt fb ff cw 32 32 10 [de,dh,cz,cx] In bp=true:=by decide +kernel
lemma uB:N dt bp 10 [de,dh,cz,cx]:=a9 (I (H p0)) (E uA a3) jJ
lemma jK:a4 dt fb ff cw 32 32 10 [de,dh,cz,db,cx] Io bh=true:=by decide +kernel
lemma uC:N dt bh 10 [de,dh,cz,db,cx]:=a9 (H (H p0)) (E I0 a3) jK
lemma jL:a4 dt fb ff cw 32 33 10 [ds,de,dh,cz,db,cx] Ip be=true:=by decide +kernel
lemma uD:N dt be 10 [ds,de,dh,cz,db,cx]:=a9 (F (H p0)) (E r4 a3) jL
lemma jM:a4 dt fb ff cw 32 32 10 [4032,ds,de,dh,cz,db,cx] Iq bd=true:=by decide +kernel
lemma uE:N dt bd 10 [4032,ds,de,dh,cz,db,cx]:=a9 (G (F p0)) (E H5 a3) jM
lemma jN:a4 dt fb ff cw 32 32 10 [63,4032,ds,de,dh,cz,db,cx] Ir bf=true:=by decide +kernel
lemma uF:N dt bf 10 [63,4032,ds,de,dh,cz,db,cx]:=a9 (I (F p0)) (E Ns a3) jN
def Fd:List J:=[⟨15,0xfff00000000ff,yp,0xfff000000009c,yo,yq,0x41040,0,0x41040,wi⟩,⟨960,0xfffff000000003ff00,yf,0xfffff000000002dd00,ye,yg,0x1000001000000,0,0x1000001000000,0x41040041041⟩,⟨61440,St,xw,aa0,xv,xx,0x40000000,0,0x40000000,0x1041001041041⟩,⟨0x3c0000,yv,wy,yw,wu,wz,0x41000041000,0,0x41000041000,0x1000041000041⟩,⟨0xf000000,0xfc0000000000000f000000000,0x386318e0c30e18e108408810,0xfc00000000000001000000000,0xff86318e0c30e181108408810,0x386318e0c30e180108408810,wi,0,wi,0x41040⟩,⟨0x1041041,ac1,xk,ac2,xj,xl,0x1000001000,0,0x1000001000,0x1040041040041⟩,⟨0x2082082,aa1,xe,aa2,xd,xf,0x1000000,0,0x1000000,0x1041040041041⟩,⟨0x4104104,zh,xr,zi,xq,xt,0x40000040000,0,0x40000040000,0x1001041001041⟩,⟨0x8208208,wm,zk,wn,wl,zl,0x40000001,0,0x40000001,0x1041001041040⟩]
set_option maxHeartbeats 0 in
lemma Ym:Fd=g6 dt fb Is Z:=by rfl
noncomputable abbrev fJ:=m2 dt fb ff cw fv
abbrev V4:=k8 cw fv 0x22924924924862 10 [63,4032,dp,ds,de,dh,cz,db,cx] dt Fd
abbrev U8:=V4.flatMap (fun s=>k7 dt cw fv 9 (true,s))
noncomputable abbrev T6:=t1 dt fb ff cw fv 9
set_option maxHeartbeats 0 in
lemma Wy:(U8.take 35).all (T6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wz:(U8.drop 35).all (T6)=true:=by decide +kernel
lemma aR:U8.all (T6)=true:=r6 Wy Wz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jO:V4.all (fJ 10)=true:=t7 dt fb ff cw fv 7 V4 (by decide +kernel) aR
lemma uG:N dt Z 10 [63,4032,dp,ds,de,dh,cz,db,cx]:=A6 Ym (H (F p0)) (E (a5 n0) (E (a5 v0) (E (a5 x4) (E (a5 v7) (E (a5 Qx) (E (a5 e6) (E (a5 B6) (E (a5 r5) (E (a5 v2) a3))))))))) jO
lemma uH:N dt Z 10 [63,4032,ds,de,dh,cz,db,cx]:=b5 dp (G (I (I c8))) uF (b4 (F (G (F c9))) uG)
lemma uI:N dt Z 10 [4032,ds,de,dh,cz,db,cx]:=b5 63 (I (H (F b8))) uE (b4 (G (I (F c9))) uH)
lemma uJ:N dt Z 10 [ds,de,dh,cz,db,cx]:=b5 4032 (G (I (I c6))) uD (b4 (I (I (F c9))) uI)
lemma uK:N dt Z 10 [de,dh,cz,db,cx]:=b5 ds (H (H (I c9))) uC (b4 (H (I (F c9))) uJ)
lemma uL:N dt Z 10 [de,dh,cz,cx]:=b5 db (G (G (G c4))) uB (b4 (F (I (F c9))) uK)
lemma uM:N dt Z 10 [dh,cz,cx]:=b5 de (H (I (I c6))) tP (b4 (G (H (F c9))) uL)
lemma uN:N dt Z 10 [cz,cx]:=b5 dh (F (F (I c6))) tJ (b4 (F (I (H c4))) uM)
lemma uO:N dt Z 10 [cx]:=b5 cz (H (F (F b8))) tI (b4 (G (H (H c4))) uN)
lemma uQ:N dt Z 10 []:=b5 cx (H (G (G c4))) tD (b4 (F (G (I c4))) uO)
lemma Oa:b9 dt 10:=c7 (i6 uQ)
lemma Z5:b9 vb 10:=c7 (X (I (H (F c9))) (a5 Oa))
set_option maxHeartbeats 0 in
lemma jP:a4 er 12874 wc fw 32 35 8 [] It bv=true:=by decide +kernel
lemma E2:O er bv 8:=e2 (F (F p0)) (E (Y 3551 x0) a3) jP
lemma uR:O gc bx 8:=X (H (H (F c9))) E2
lemma jQ:a4 vq 402731584 29041394816 df 32 32 9 [] Iu bx=true:=by decide +kernel
lemma uS:O vq bx 9:=e2 (G (G p3)) (E uR a3) jQ
lemma jR:a4 dl dw eb cw 32 32 10 [] Iv bx=true:=by decide +kernel
lemma uT:N dl bx 10 []:=a9 (I (G p3)) (E uS a3) jR
lemma uU:O jr cn 8:=X (F (H (F c9))) As
lemma jS:a4 dl dw eb cw 32 33 10 [da] Iw cn=true:=by decide +kernel
lemma uV:N dl cn 10 [da]:=a9 (H (G p3)) (E uU a3) jS
lemma uW:O gc bv 8:=X (G (F (F c9))) E2
lemma jT:a4 dl dw eb cw 32 33 10 [da,dj] Ix bv=true:=by decide +kernel
lemma uX:N dl bv 10 [da,dj]:=a9 (F (G p3)) (E uW a3) jT
lemma Z6:O nz bq 6:=X (I (F (F c9))) j3
set_option maxHeartbeats 0 in
lemma jU:a4 tw 4298183488 26848052224 di 32 34 9 [] Iy bx=true:=by decide +kernel
lemma Ob:O tw bx 9:=e2 (G (I p3)) (E (c5 (H (F (F c9))) Z6) a3) jU
lemma uY:O iy ce 9:=X (F (F (F c9))) Ob
lemma jV:a4 dl dw eb cw 32 32 10 [cx,da,dj] Iz ce=true:=by decide +kernel
lemma uZ:N dl ce 10 [cx,da,dj]:=a9 (I (I p3)) (E uY a3) jV
lemma vA:O gc bs 8:=X (G (G (G d8))) E2
lemma jW:a4 dl dw eb cw 32 33 10 [cz,cx,da,dj] Ja bs=true:=by decide +kernel
lemma vB:N dl bs 10 [cz,cx,da,dj]:=a9 (H (I p3)) (E vA a3) jW
lemma vC:O ez bl 7:=X (I (G (G d8))) A0
lemma Oc:b9 vr 4:=c7 (X (H (G (G d8))) (a5 x5))
lemma Od:b9 gc 6:=c7 (X (F (G (G d8))) (a5 x1))
lemma E3:b9 iy 8:=c7 (X (G (I (G d8))) (a5 v0))
set_option maxHeartbeats 0 in
lemma jX:a4 dl dw eb cw fx 0x863962921 10 [dh,cz,cx,da,dj] Jb bl=true:=by decide +kernel
lemma vD:N dl bl 10 [dh,cz,cx,da,dj]:=a9 (F (I p3)) (E (Y 4063 u6) (E (Y 4063 H0) (E vC (E (Y 4063 Oc) (E (Y 4063 Od) (E (Y 4063 E3) a3)))))) jX
lemma vE:N dl bl 10 [cz,cx,da,dj]:=b5 dh (I (I (G d8))) vB (b4 (H (I (G d8))) vD)
lemma vF:N dl bl 10 [cx,da,dj]:=b5 cz (F (I (G d8))) uZ (b4 (G (H (G d8))) vE)
lemma vG:N dl bl 10 [da,dj]:=b5 cx (I (H (G d8))) uX (b4 (F (G (G c4))) vF)
lemma vH:N dl bl 10 [da]:=b5 dj (H (H (G d8))) uV (b4 (F (H (G d8))) vG)
lemma vI:N dl bl 10 []:=b5 da (G (F (G d8))) uT (b4 (F (I (F b8))) vH)
lemma jY:a4 jb 402653760 29041362048 pb 0 0 6 [] Jc be=true:=by decide +kernel
lemma Z7:O jb be 6:=e2 (G (H p3)) a3 jY
lemma Z8:O jb bk 6:=X (I (F (G d8))) Z7
lemma jZ:a4 rm zr 16811008 xm 32 34 7 [] Jd bj=true:=by decide +kernel
lemma I1:O rm bj 7:=e2 (I (H p3)) (E (c5 (H (I (H c6))) O9) a3) jZ
lemma kA:a4 gc zr 26860356608 fw 32 32 8 [] Je bj=true:=by decide +kernel
lemma Oe:O gc bj 8:=e2 (H (H p3)) (E I1 a3) kA
lemma vJ:O er bz 8:=X (H (F (G d8))) Oe
lemma kB:a4 dq fl fp df 32 32 9 [] Jf bz=true:=by decide +kernel
lemma vK:N dq bz 9 []:=a9 (F (H p3)) (E vJ a3) kB
lemma Of:O nq bj 7:=X (F (F (G d8))) I1
lemma kC:a4 fa 35299334720 26860487680 df ej 0x8a5861 10 [] Jg bj=true:=by decide +kernel
lemma Og:O fa bj 10:=e2 (G (F p3)) (E W1 (E Oe (E (c5 (H (I (H c6))) N3) (E Of a3)))) kC
lemma Z9:O dq bt 10:=X (G (G (I d8))) Og
lemma vL:N dq bt 9 [cx]:=m0 [cx] (Rg (by decide) (Z9))
lemma vM:O tz cm 7:=X (I (G (I d8))) I1
lemma kD:a4 dq fl fp df 32 33 9 [cz,cx] Jh cm=true:=by decide +kernel
lemma vN:N dq cm 9 [cz,cx]:=a9 (I (F p3)) (E vM a3) kD
lemma kE:a4 jr 35299332096 26860486656 fw 32 35 8 [] Ji bo=true:=by decide +kernel
lemma O2:O jr bo 8:=e2 (H (F p3)) (E (c5 (F (G (H c4))) N3) a3) kE
lemma vO:O 46171074603 br 8:=X (H (G (I d8))) O2
lemma kF:a4 dq fl fp df 32 32 9 [cz,cx,dj] Jj br=true:=by decide +kernel
lemma vQ:N dq br 9 [cz,cx,dj]:=a9 (F (F p3)) (E vO a3) kF
set_option maxHeartbeats 0 in
lemma kG:a4 dq fl fp df ed 0x248e4921 9 [dh,cz,cx,dj] Jk bd=true:=by decide +kernel
lemma vR:N dq bd 9 [dh,cz,cx,dj]:=a9 (G (G n3)) (E w9 (E z7 (E m1 (E (Y 4094 u7) (E G8 a3))))) kG
lemma vS:N dq bd 9 [cz,cx,dj]:=b5 dh (F (F (G b8))) vQ (b4 (F (G (I d8))) vR)
lemma vT:N dq bd 9 [cz,cx]:=b5 dj (I (F (F c6))) vN (b4 (G (I (I d8))) vS)
lemma vU:N dq bd 9 [cx]:=b5 cz (H (F (H c6))) vL (b4 (G (H (H c4))) vT)
lemma vV:N dq bd 9 []:=b5 cx (G (F (H c6))) vK (b4 (F (G (I c4))) vU)
lemma O3:O dq bd 9:=i6 vV
lemma Aa:O fa bk 9:=X (I (I (I d8))) O3
lemma Om:O vk bi 6:=X (H (I (I d8))) j3
lemma On:O zn bi 7:=X (F (I (I d8))) A0
lemma Ze:a4 dl dw eb cw dx 0x8a28e08e4861 10 [dd] Dn cd=true:=by decide +kernel
lemma dJ:N dl cd 10 [dd]:=a9 (I (G n3)) (E (Y 3951 u6) (E (Y 3951 E3) (E (Y 3951 v7) (E (c5 (G (H (I d8))) Z8) (E (c5 (G (H (I d8))) Aa) (E (c5 (I (H (I d8))) Om) (E (c5 (I (H (I d8))) On) (E (c5 (I (H (I d8))) Ad) a3)))))))) Ze
lemma Zf:a4 dl dw eb cw ed 0x208e4861 10 [dd,cz] Do bk=true:=by decide +kernel
lemma dK:N dl bk 10 [dd,cz]:=a9 (H (G n3)) (E (Y 4079 u6) (E (Y 4079 E3) (E (Y 4079 v7) (E Z8 (E Aa a3))))) Zf
lemma vW:N dl bk 10 [dd]:=b5 cz (F (F (H c8))) dJ (b4 (H (H (I d8))) dK)
lemma Oh:O ez bf 8:=X (F (H (I d8))) B9
lemma kH:a4 dl dw eb cw 2080 2145 10 [de,dd] Jl bf=true:=by decide +kernel
lemma vX:N dl bf 10 [de,dd]:=a9 (F (G n3)) (E rJ (E Oh a3)) kH
lemma Oi:O fa be 9:=X (G (F (I d8))) O3
lemma Px:O ph ca 8:=X (I (F (I d8))) O2
lemma Zg:a4 dl dw eb cw dx 0x860921923865 10 [dp,de,dd] Dp ca=true:=by decide +kernel
lemma dL:N dl ca 10 [dp,de,dd]:=a9 (G (I n3)) (E (c5 (F (F (H b8))) H3) (E (Y 3965 E3) (E (c5 (F (F (H b8))) Z7) (E (Y 3965 u9) (E (Y 3965 u6) (E (Y 3965 M8) (E (c5 (F (F (H b8))) Oi) (E Px a3)))))))) Zg
lemma Zh:a4 dl dw eb cw fr 0x20921923865 10 [dp,de,dd,cz] Dq be=true:=by decide +kernel
lemma dM:N dl be 10 [dp,de,dd,cz]:=a9 (I (I n3)) (E H3 (E (Y 4093 E3) (E Z7 (E (Y 4093 u9) (E (Y 4093 u6) (E (Y 4093 M8) (E Oi a3))))))) Zh
lemma vY:N dl be 10 [dp,de,dd]:=b5 cz (H (G (F b8))) dL (b4 (H (F (I d8))) dM)
lemma vZ:O er bs 8:=X (F (F (I d8))) E2
lemma kI:a4 dq fl fp df 32 32 9 [] Jm bs=true:=by decide +kernel
lemma wA:N dq bs 9 []:=a9 (H (I n3)) (E vZ a3) kI
lemma wB:O pk cb 7:=X (G (G (H d8))) I1
lemma kJ:a4 dq fl fp df 32 33 9 [dd] Jn cb=true:=by decide +kernel
lemma wC:N dq cb 9 [dd]:=a9 (F (I n3)) (E wB a3) kJ
lemma Oj:O dq cg 10:=X (I (G (H d8))) Og
lemma wD:N dq cg 9 [dp,dd]:=m0 [dp,dd] (Rg (by decide) (Oj))
lemma wE:N dq br 9 [4032,dp,dd]:=m0 [4032,dp,dd] (c5 (H (F (G b8))) O3)
lemma Ok:O 2275 bg 4:=X (H (G (H d8))) A3
set_option maxHeartbeats 0 in
lemma kK:a4 dq fl fp df dx 0x8a48a48e3924 9 [63,4032,dp,dd] Jo bg=true:=by decide +kernel
lemma wF:N dq bg 9 [63,4032,dp,dd]:=a9 (G (H n3)) (E N1 (E M9 (E (Y 4031 B8) (E (Y 4031 u7) (E H7 (E (Y 4031 x1) (E Ok (E Ab a3)))))))) kK
lemma wG:N dq bg 9 [4032,dp,dd]:=b5 63 (G (F (F c4))) wE (b4 (I (F (F c4))) wF)
lemma wH:N dq bg 9 [dp,dd]:=b5 4032 (G (G (G c8))) wD (b4 (H (H (I c8))) wG)
lemma wI:N dq bg 9 [dd]:=b5 dp (H (G (G c8))) wC (b4 (F (H (I c8))) wH)
lemma wJ:N dq bg 9 []:=b5 dd (H (F (F c4))) wA (b4 (G (F (I c8))) wI)
lemma O4:O dq bg 9:=i6 wJ
lemma Ol:O fa bq 9:=X (F (G (H d8))) O4
lemma kL:a4 dl dw eb cw 32 32 10 [4032,dp,de,dd] Jp bq=true:=by decide +kernel
lemma wK:N dl bq 10 [4032,dp,de,dd]:=a9 (I (H n3)) (E Ol a3) kL
lemma wL:O io bn 8:=X (G (I (H d8))) B9
lemma kM:a4 dl dw eb cw 32 33 10 [4032,dp,de,dd,da] Jq bn=true:=by decide +kernel
lemma wM:N dl bn 10 [4032,dp,de,dd,da]:=a9 (H (H n3)) (E wL a3) kM
lemma kN:a4 dl dw eb cw ej 0x8a28e3 10 [4032,dp,de,dd,cx,da] Jr bi=true:=by decide +kernel
lemma wN:N dl bi 10 [4032,dp,de,dd,cx,da]:=a9 (F (H n3)) (E Ac (E Om (E On (E Ad a3)))) kN
lemma wO:O fa bg 9:=X (I (I (H d8))) O4
lemma kO:a4 dl dw eb cw 32 32 10 [4032,dp,de,dd,cz,cx,da] Js bg=true:=by decide +kernel
lemma wP:N dl bg 10 [4032,dp,de,dd,cz,cx,da]:=a9 (G (F n3)) (E wO a3) kO
lemma Oo:O ez bL 8:=X (H (I (H d8))) r4
lemma kP:a4 dl dw eb cw 32 33 10 [4032,dp,de,dd,dh,cz,cx,da] Jt bL=true:=by decide +kernel
lemma wQ:N dl bL 10 [4032,dp,de,dd,dh,cz,cx,da]:=a9 (I (F n3)) (E Oo a3) kP
lemma wR:b9 27263078400 4:=c7 (X (F (I (H d8))) (a5 x5))
lemma wS:b9 52613553216 5:=c7 (X (G (H (H d8))) (a5 s0))
lemma Op:b9 vh 5:=c7 (X (I (H (H d8))) (a5 s0))
lemma wT:b9 44711448576 5:=c7 (X (H (H (H d8))) (a5 e6))
lemma wU:b9 nq 5:=c7 (X (F (H (H d8))) (a5 r5))
lemma wV:b9 fa 8:=c7 (X (G (F (H d8))) (a5 X7))
def Fe:List J:=[⟨3776,0x7ffff00000007ff,0x1830430421800000010108333,0x7ffff00000004cc,0x1830430421fffff00101084cc,0x1830430421800000010108000,0x1040040000000000,0,0x1040040000000000,0x1040001001041041041⟩,⟨0x3b000,0xffff800000000fff800,0x2041840000010430901631c40,0xffff8000000009ce000,0x204184ffff8104309019ce440,0x2041840000010430901000440,0x40000,0,0x40000,0x1041041041041001041⟩,⟨0x3b000000,0x7ffff00000000007ff000000,0xc000001842061840666042004,0x7ffff0000000000199000000,0xc7ffff1842061840199042004,0xc000001842061840000042004,0x1000000001000,0,0x1000000001000,0x1041040041041040041⟩,⟨0xec0000000,0xf80000000000000f800000000,0x78e38e39c78e38f088884088,0xf800000000000000800000000,0xff8e38e39c78e380888884088,0x78e38e39c78e380088884088,0x40000001000000001,0,0x40000001000000001,0x1001041040041041040⟩,⟨0x41001040,0x1f8003f000000780f,0x40820828c00a280122200600c,0x1f8003f0000001803,0x40820828df8a2bf1222001803,0x40820828c00a2801222000000,0x1001001,0,0x1001001,0x1041041041040040040⟩,⟨0x82002080,0x3e00000000000f8000,0x89145154069450c24440c8111,0x3e0000000000030000,0x89145157e69450c2444030111,0x89145154069450c2444000111,ac3,0,ac3,0x1001000041⟩,⟨0x208008200,0x3f000000fc0000f0000f0,0x22488081082101140092108c0,0x3f000000fc00006000030,0x2248bf810821fd14006210830,0x2248808108210114000210800,0x40041000000000000,0,0x40041000000000000,0x1001000041041041041⟩,⟨0x410010400,0xfc0fc000000000f0f00000,0x1420220231408208090900222,0xfc0fc00000000060600000,0x142fe2fe31408208060600222,0x1420220231408208000000222,0x1000001000000040,0,0x1000001000000040,0x1040041040041041001⟩,⟨0x820020800,0xfff00000007f000ff00000700,0x1040000000420900421400,0xfff00000007f000f600000300,0xfff10400007f042f600421300,0x1040000000420000421000,0x41040040001,0,0x41040040001,0x1041041000001001040⟩]
set_option maxHeartbeats 0 in
lemma Yn:Fe=g6 dl dw Ju Z:=by rfl
noncomputable abbrev fK:=m2 dl dw eb cw eh
abbrev V5:=k8 cw eh ac0 10 [4032,dp,de,dd,dh,cz,cx,da,dj] dl Fe
abbrev B3:=V5.flatMap (fun s=>k7 dl cw eh 9 (true,s))
noncomputable abbrev B2:=t1 dl dw eb cw eh 9
set_option maxHeartbeats 0 in
lemma Xa:(B3.take 14).all (B2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xb:((B3.drop 14).take 22).all (B2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xc:((B3.drop 36).take 6).all (B2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xd:((B3.drop 42).take 1).all (B2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xe:((B3.drop 43).take 31).all (B2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xf:(B3.drop 74).all (B2)=true:=by decide +kernel
lemma aS:B3.all (B2)=true:=r6 Xa (k3 Xb (k3 Xc (k3 Xd (k3 Xe Xf))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kQ:V5.all (fK 10)=true:=t7 dl dw eb cw eh 7 V5 (by decide +kernel) aS
lemma wW:N dl Z 10 [4032,dp,de,dd,dh,cz,cx,da,dj]:=A6 Yn (H (F n3)) (E (a5 u9) (E (a5 E3) (E (a5 H0) (E (a5 Oc) (E (a5 u6) (E (a5 Od) (E (a5 v7) (E (a5 wR) (E (a5 wS) (E (a5 Op) (E (a5 wT) (E (a5 wU) (E (a5 wV) a3))))))))))))) kQ
lemma wX:N dl Z 10 [4032,dp,de,dd,dh,cz,cx,da]:=b5 dj (H (I (G c4))) wQ (b4 (I (F (H d8))) wW)
lemma wY:N dl Z 10 [4032,dp,de,dd,cz,cx,da]:=b5 dh (F (F (I c6))) wP (b4 (H (F (H d8))) wX)
lemma wZ:N dl Z 10 [4032,dp,de,dd,cx,da]:=b5 cz (H (F (F b8))) wN (b4 (F (F (H d8))) wY)
lemma xA:N dl Z 10 [4032,dp,de,dd,da]:=b5 cx (H (G (G c4))) wM (b4 (G (G (F d8))) wZ)
lemma xB:N dl Z 10 [4032,dp,de,dd]:=b5 da (G (I (G c4))) wK (b4 (I (G (F d8))) xA)
lemma xC:N dl Z 10 [dp,de,dd]:=b5 4032 (G (I (I c6))) vY (b4 (H (G (F d8))) xB)
lemma xD:N dl Z 10 [de,dd]:=b5 dp (G (I (I c8))) vX (b4 (F (G (F d8))) xC)
lemma xE:N dl Z 10 [dd]:=b5 de (H (I (I c6))) vW (b4 (G (I (F d8))) xD)
lemma xF:N dl Z 10 []:=b5 dd (G (F (F b8))) vI (b4 (G (F (I c8))) xE)
lemma Oq:b9 dl 10:=c7 (i6 xF)
lemma cW:b9 587345955 5:=c7 (X (I (I (F d8))) (a5 X4))
lemma Ex:b9 10117158 5:=c7 (X (H (I (F d8))) (a5 cW))
lemma cX:b9 30541873152 5:=c7 (X (F (I (F d8))) (a5 Ex))
lemma cY:b9 s4 5:=c7 (X (G (H (F d8))) (a5 Ex))
lemma cZ:b9 45108338688 5:=c7 (X (I (H (F d8))) (a5 O0))
lemma O5:b9 s5 4:=c7 (X (H (H (F d8))) (a5 x5))
lemma Ey:b9 vu 4:=c7 (X (F (H (F d8))) (a5 O5))
lemma Ag:b9 tn 8:=c7 (X (G (F (F d8))) (a5 v0))
lemma Pk:b9 vg 8:=c7 (X (I (F (F d8))) (a5 v0))
lemma Ez:b9 ta 8:=c7 (X (H (F (F d8))) (a5 M5))
lemma Fa:b9 vi 8:=c7 (X (F (F (F d8))) (a5 u6))
lemma eU:b9 46182349504 8:=c7 (X (G (G (G e0))) (a5 u6))
def U4:List J:=[⟨63,tj,li,tk,lh,lj,ot,0,ot,0x1041041000001040041001000041040041041041001040041000041040⟩,⟨4032,rf,lf,rg,ld,lg,pf,0,pf,0x41040040001041040041000000040041040001040041040000041000040⟩,⟨0x3f000,ou,kx,ov,kv,ky,s9,0,s9,0x41041041041041000040040001001001041041041040041041041041041⟩,⟨0xfc0000,0x1ffffffffe0000000000000000000000000000000000000007fff00000000000000,0xe01c01c01803800000000000601806007003801c03001c00c00e00c0000020739c40810000202008,0x1ffffffffe0000000000000000000000000000000000000000c6300000000000000,0xe01c01c0180381ffffffffe0601806007003801c03001c00c00e00c00000200c6340810000202008,0xe01c01c01803800000000000601806007003801c03001c00c00e00c0000020000040810000202008,ow,0,ow,0x40000001041000001000041041040000040040001000001001001041040⟩,⟨0x3f000000,mb,ke,md,kd,kf,oo,0,oo,0x1040041040001001000041000041041040040041041000041000001⟩,⟨0xfc0000000,jy,me,jz,jx,mf,px,0,px,0x41041001040041041000041040001001001001041041001041000000001⟩,⟨0x41041041,ra,kp,rb,ko,kq,ox,0,ox,0x40001001001041040000000001041041041041001040040040001041041⟩,⟨0x82082082,pd,km,pe,kl,kn,pc,0,pc,0x41001040041001041001041000000041041040041041040041040001040⟩,⟨0x104104104,lk,kh,ll,kg,kk,os,0,os,0x1040040001041001041001041040000041041040041001041041041041⟩,⟨0x208208208,ng,la,nh,kz,lc,py,0,py,0x41041001041041041000041041001001000041041001041001000041000⟩,⟨0x410410410,mr,kt,ms,ks,ku,oq,0,oq,0x40041040040000041000040040041001041040001041000041040001⟩,⟨fx,kb,lz,kc,ka,ma,oy,0,oy,0x40001041040000000040040000001001041001041040000040040000001⟩]
set_option maxHeartbeats 0 in
lemma Yo:U4=g6 a7 ea Jv (B 4095):=by rfl
noncomputable abbrev fL:=m2 a7 ea ep cy dr
abbrev V6:List f4:=[⟨0,Nat.sub oi (e7 U4),U4⟩]
abbrev k6:=V6.flatMap (fun s=>k7 a7 cy dr 13 (true,s))
noncomputable abbrev l9:=t1 a7 ea ep cy dr 13
noncomputable abbrev D2:=t1 a7 ea ep cy dr 12
set_option maxHeartbeats 0 in
lemma Xg:(k6.take 1).all (l9)=true:=by decide +kernel
abbrev S7:=((k6.drop 1).take 1).flatMap (k7 a7 cy dr 12)
set_option maxHeartbeats 0 in
lemma Ur:(S7.take 19).all (D2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Us:(S7.drop 19).all (D2)=true:=by decide +kernel
lemma Ve:S7.all (D2)=true:=r6 Ur Us
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xh:((k6.drop 1).take 1).all (l9)=true:=P7 a7 ea ep cy dr 10 ((k6.drop 1).take 1) (by decide +kernel) Ve
set_option maxHeartbeats 0 in
lemma Xi:((k6.drop 2).take 4).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xj:((k6.drop 6).take 2).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xk:((k6.drop 8).take 1).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xl:((k6.drop 9).take 1).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xm:((k6.drop 10).take 4).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xn:((k6.drop 14).take 3).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xo:((k6.drop 17).take 1).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xp:((k6.drop 18).take 1).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma We:((k6.drop 19).take 1).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wf:((k6.drop 20).take 1).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wg:((k6.drop 21).take 1).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wh:((k6.drop 22).take 5).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wi:((k6.drop 27).take 3).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wj:((k6.drop 30).take 5).all (l9)=true:=by decide +kernel
abbrev S3:=((k6.drop 35).take 1).flatMap (k7 a7 cy dr 12)
set_option maxHeartbeats 0 in
lemma Ug:(S3.take 10).all (D2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uh:(S3.drop 10).all (D2)=true:=by decide +kernel
lemma Uq:S3.all (D2)=true:=r6 Ug Uh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wk:((k6.drop 35).take 1).all (l9)=true:=P7 a7 ea ep cy dr 10 ((k6.drop 35).take 1) (by decide +kernel) Uq
set_option maxHeartbeats 0 in
lemma Wl:((k6.drop 36).take 2).all (l9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wm:(k6.drop 38).all (l9)=true:=by decide +kernel
lemma aT:k6.all (l9)=true:=r6 Xg (k3 Xh (k3 Xi (k3 Xj (k3 Xk (k3 Xl (k3 Xm (k3 Xn (k3 Xo (k3 Xp (k3 We (k3 Wf (k3 Wg (k3 Wh (k3 Wi (k3 Wj (k3 Wk (k3 Wl Wm)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kR:V6.all (fL 14)=true:=t7 a7 ea ep cy dr 11 V6 (by decide +kernel) aT
lemma xG:N a7 (B 4095) 14 (B 4095):=Ay Yo (F (F n3)) (E (Y 4095 Rl) (E (Y 4095 n0) (E (Y 4095 v2) (E (Y 4095 E9) (E (Y 4095 q2u) (E (Y 4095 I3) (E (Y 4095 Ao) (E (Y 4095 O7) (E (Y 4095 q2g) (E (Y 4095 q2h) (E (Y 4095 O8) (E (Y 4095 Ra) (E (Y 4095 Rb) (E (Y 4095 oX) (E (Y 4095 Ng) (E (Y 4095 Z3) (E (Y 4095 N8) (E (Y 4095 Z5) (E (Y 4095 Oq) (E (Y 4095 C0) (E (Y 4095 B7) (E (Y 4095 X1) (E (Y 4095 E7) (E (Y 4095 cX) (E (Y 4095 cY) (E (Y 4095 cZ) (E (Y 4095 E0) (E (Y 4095 M2) (E (Y 4095 Ey) (E (Y 4095 x0) (E (Y 4095 N2) (E (Y 4095 Nk) (E (Y 4095 v0) (E (Y 4095 Ag) (E (Y 4095 Pk) (E (Y 4095 Ez) (E (Y 4095 Fa) (E (Y 4095 M4) (E (Y 4095 z8) (E (Y 4095 eU) a3)))))))))))))))))))))))))))))))))))))))) kR
lemma kS:a4 fg o4 od di dx 0x9249248618a2 9 [] Jw bd=true:=by decide +kernel
lemma Ae:O fg bd 9:=e2 (G (G n4)) (E p4 (E Y3 (E M0 (E W4 (E C3 (E A4 (E G6 (E m1 a3)))))))) kS
lemma kT:a4 ob yj vx dc 32 32 10 [] Jx bd=true:=by decide +kernel
lemma xH:O ob bd 10:=e2 (I (G n4)) (E Ae a3) kT
lemma xI:O sn bd 9:=X (I (G (G e0))) Ae
abbrev Ff:=g6 a7 ea Jy bd
noncomputable abbrev fM:=m2 a7 ea ep cy eh
abbrev nC:List f4:=[⟨0,Nat.sub ab7 (e7 Ff),Ff⟩]
set_option maxHeartbeats 0 in
lemma kU:nC.all (fM 14)=true:=by decide +kernel
lemma xJ:N a7 bd 14 bd:=x6 (H (G n4)) (E P1 (E z6 (E O3 (E Mu (E W6 (E (Y 4094 Oa) (E (Y 4094 N8) (E xH (E xI (E (Y 4094 Ez) (E Y9 (E C3 (E m1 a3))))))))))))) kU
lemma xK:O 65447116800 bk 9:=X (H (G (G e0))) z6
lemma xL:O tb bk 9:=X (F (G (G e0))) H5
lemma xM:O sk bk 9:=X (G (I (G e0))) Ae
abbrev Fg:=g6 a7 ea Jz bk
noncomputable abbrev fN:=m2 a7 ea ep cy eh
abbrev nD:List f4:=[⟨0,Nat.sub ab8 (e7 Fg),Fg⟩]
set_option maxHeartbeats 0 in
lemma kV:nD.all (fN 14)=true:=by decide +kernel
lemma xN:N a7 bk 14 bk:=x6 (F (G n4)) (E (Y 4079 Z3) (E Aa (E Ni (E (Y 4079 N8) (E (Y 4079 I3) (E (Y 4079 Z5) (E xK (E xL (E xM (E (Y 4079 Ra) (E (Y 4079 v0) (E Z8 (E (Y 4079 x4) a3))))))))))))) kV
lemma Os:O rd bu 7:=X (I (I (G e0))) C2
lemma kW:a4 ex rp rq di ed 0x248a2963 10 [] Ka bu=true:=by decide +kernel
lemma Af:O ex bu 10:=e2 (G (I n4)) (E (c5 (H (I (G e0))) Nq) (E (c5 (H (I (G e0))) N6) (E Rc (E Os (E (Y 3579 E8) a3))))) kW
lemma Ot:O iu cp 10:=X (F (I (G e0))) Af
lemma kX:a4 fq lr lx dc 32 32 11 [] Kb cp=true:=by decide +kernel
lemma xO:N fq cp 11 []:=a9 (I (I n4)) (E Ot a3) kX
lemma xP:O nq cq 7:=X (G (H (G e0))) I1
def Fh:List J:=[⟨3136,0xf8001f,0x241000909,0xf80016,0x241f80916,0x241000900,64,0,64,1⟩,⟨0x31000,0xf0007e0,0x10094230,0xf0005c0,0x1f0945d0,0x10094010,0,0,0,65⟩,⟨0xc40000000,0x600070000,0x1aad62484,0x600010000,0x7aad12484,0x1aad02484,1,0,1,64⟩,⟨0x41001040,0x31800e7,0x4ac6290c6,0x3180021,0x4af7a9021,0x4ac629000,0,0,0,65⟩,⟨0x410010400,0x3c003f00,0x343942d09,0x3c001200,0x37f941209,0x343940009,0,0,0,65⟩]
set_option maxHeartbeats 0 in
lemma Yp:Fh=g6 ez tu Kc cq:=by rfl
noncomputable abbrev fO:=m2 ez tu vt ec 2080
abbrev V7:=k8 ec 2080 2273 9 [] ez Fh
abbrev U9:=V7.flatMap (fun s=>k7 ez ec 2080 8 (true,s))
noncomputable abbrev T7:=t1 ez tu vt ec 2080 8
set_option maxHeartbeats 0 in
lemma Xq:(U9.take 13).all (T7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xr:(U9.drop 13).all (T7)=true:=by decide +kernel
lemma aU:U9.all (T7)=true:=r6 Xq Xr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kY:V7.all (fO 9)=true:=t7 ez tu vt ec 2080 6 V7 (by decide +kernel) aU
lemma E4:O ez cq 9:=Bo Yp (H (I n4)) (E xP (E (Y 2031 Op) a3)) kY
lemma Ou:O io cf 9:=X (I (H (G e0))) E4
lemma kZ:a4 gn uk ut el 32 32 10 [] Kd cf=true:=by decide +kernel
lemma xQ:O gn cf 10:=e2 (F (I n4)) (E Ou a3) kZ
lemma Ov:O gn cr 10:=X (H (H (G e0))) xQ
lemma lA:a4 fq lr lx dc 32 32 11 [da] Ke cr=true:=by decide +kernel
lemma xR:N fq cr 11 [da]:=a9 (G (H n4)) (E Ov a3) lA
lemma xS:O nd bR 7:=X (F (H (G e0))) x2
lemma xT:O gk bR 7:=X (G (F (G e0))) x2
lemma lB:a4 ex rp rq di ed 0x249628a3 10 [] Kf bR=true:=by decide +kernel
lemma Ow:O ex bR 10:=e2 (I (H n4)) (E (c5 (I (H (I c4))) Nw) (E xS (E xT (E (c5 (I (H (I c4))) N6) (E (Y 3963 I5) a3))))) lB
lemma Ox:O iu ct 10:=X (I (F (G e0))) Ow
lemma lC:a4 fq lr lx dc 32 32 11 [cx,da] Kg ct=true:=by decide +kernel
lemma xU:N fq ct 11 [cx,da]:=a9 (H (H n4)) (E Ox a3) lC
lemma xV:O gf bf 6:=X (H (F (G e0))) j3
set_option maxHeartbeats 0 in
lemma lD:a4 oc yk vy di ed 0x248e58a3 10 [] Kh bu=true:=by decide +kernel
lemma xW:O oc bu 10:=e2 (F (H n4)) (E (c5 (H (I (G e0))) Mp) (E Os (E (c5 (H (I (G e0))) Na) (E (c5 (H (I (G e0))) xV) (E (Y 3579 O0) a3))))) lD
lemma Oy:O iu ca 10:=X (F (F (G e0))) xW
lemma lE:a4 fq lr lx dc 32 32 11 [db,cx,da] Ki ca=true:=by decide +kernel
lemma xX:N fq ca 11 [db,cx,da]:=a9 (G (F n4)) (E Oy a3) lE
lemma Oz:O rh cg 9:=X (G (G (I e0))) E4
lemma lF:a4 fq lr lx dc 32 33 11 [cz,db,cx,da] Kj cg=true:=by decide +kernel
lemma xY:N fq cg 11 [cz,db,cx,da]:=a9 (I (F n4)) (E Oz a3) lF
lemma xZ:O 120669 be 8:=X (I (G (I e0))) r4
set_option maxHeartbeats 0 in
lemma lG:a4 fq lr lx dc mh 0x9629a1924921862 11 [dh,cz,db,cx,da] Kk be=true:=by decide +kernel
lemma yA:N fq be 11 [dh,cz,db,cx,da]:=a9 (H (F n4)) (E r4 (E rK (E L9 (E Mm (E W8 (E W7 (E Mn (E H4 (E xZ (E (Y 4093 E0) a3)))))))))) lG
lemma yB:N fq be 11 [cz,db,cx,da]:=b5 dh (H (G (I e0))) xY (b4 (H (F (H c8))) yA)
lemma yC:N fq be 11 [db,cx,da]:=b5 cz (H (G (F b8))) xX (b4 (G (G (F c8))) yB)
lemma yD:N fq be 11 [cx,da]:=b5 db (F (G (I e0))) xU (b4 (G (I (I e0))) yC)
lemma yE:N fq be 11 [da]:=b5 cx (G (I (F b8))) xR (b4 (I (I (F b8))) yD)
lemma yF:N fq be 11 []:=b5 da (H (I (F b8))) xO (b4 (F (I (F b8))) yE)
lemma yG:O fq be 11:=i6 yF
lemma Pa:O zm be 11:=X (I (I (I e0))) yG
lemma yH:N a7 be 14 be:=h7 g5 h8 (H (I (I e0))) Pa
lemma Pb:O pn bl 6:=X (F (I (I e0))) j3
lemma yI:O ui cj 7:=X (G (H (I e0))) x2
lemma lH:a4 ew lv ie em 32 33 9 [] Kl cj=true:=by decide +kernel
lemma yJ:N ew cj 9 []:=a9 (F (F n4)) (E yI a3) lH
lemma lJ:a4 ew lv ie em jl 0x23862 9 [da] Kn bw=true:=by decide +kernel
lemma yL:N ew bw 9 [da]:=a9 (G (G n5)) (E (c5 (I (H (I e0))) j3) (E (c5 (F (H (G c8))) Pc) (E (Y 3838 E0) a3))) lJ
lemma lK:a4 ew lv ie em jl 0x238e2 9 [db,da] Ko br=true:=by decide +kernel
lemma yM:N ew br 9 [db,da]:=a9 (I (G n5)) (E (c5 (H (F (G b8))) j3) (E (Y 4030 C0) (E (Y 4030 X1) a3))) lK
lemma yN:O dv bt 7:=X (H (H (I e0))) x2
lemma lL:a4 ew lv ie em 32 33 9 [dh,db,da] Kp bt=true:=by decide +kernel
lemma yO:N ew bt 9 [dh,db,da]:=a9 (H (G n5)) (E yN a3) lL
set_option maxHeartbeats 0 in
lemma lM:a4 ew lv ie em fr 0x238e38e4922 9 [dh,cz,db,da] Kq bd=true:=by decide +kernel
lemma yP:N ew bd 9 [dh,cz,db,da]:=a9 (F (G n5)) (E j3 (E C3 (E A4 (E (Y 4094 N7) (E (Y 4094 E0) (E (Y 4094 C0) (E (Y 4094 X1) a3))))))) lM
lemma yQ:N ew bd 9 [dh,db,da]:=b5 cz (H (F (H c6))) yO (b4 (F (H (I e0))) yP)
lemma yR:N ew bd 9 [db,da]:=b5 dh (F (F (G b8))) yM (b4 (G (F (I e0))) yQ)
lemma yS:N ew bd 9 [da]:=b5 db (G (G (F c6))) yL (b4 (G (I (F c8))) yR)
lemma yT:N ew bd 9 []:=b5 da (F (I (G c9))) yJ (b4 (F (I (F b8))) yS)
lemma Pd:O ew bd 9:=i6 yT
lemma Pe:O oa bq 9:=X (I (F (I e0))) Pd
lemma lN:a4 eu ji im dc 32 32 10 [] Kr bq=true:=by decide +kernel
lemma yU:O eu bq 10:=e2 (G (I n5)) (E Pe a3) lN
lemma yV:N eu bx 10 []:=m0 [] (c5 (H (F (F c9))) yU)
lemma yW:O sy bv 8:=X (H (F (I e0))) O2
lemma lO:a4 eu ji im dc 32 33 10 [da] Ks bv=true:=by decide +kernel
lemma yX:N eu bv 10 [da]:=a9 (I (I n5)) (E yW a3) lO
lemma yY:O gy ce 9:=X (F (F (I e0))) Ob
lemma lP:a4 eu ji im dc 32 32 10 [cx,da] Kt ce=true:=by decide +kernel
lemma yZ:N eu ce 10 [cx,da]:=a9 (H (I n5)) (E yY a3) lP
lemma Ah:O dv bi 6:=X (G (G (H e0))) j3
set_option maxHeartbeats 0 in
lemma lQ:a4 ew lv ie em ej 0x8a38e3 9 [] Ku cd=true:=by decide +kernel
lemma Pf:O ew cd 9:=e2 (F (I n5)) (E (Y 3951 N7) (E (Y 3951 C0) (E (Y 3951 E0) (E (c5 (I (H (I d8))) Ah) a3)))) lQ
lemma Pg:O oa bs 9:=X (I (G (H e0))) Pf
lemma lR:a4 eu ji im dc 32 32 10 [cz,cx,da] Kv bs=true:=by decide +kernel
lemma zA:N eu bs 10 [cz,cx,da]:=a9 (G (H n5)) (E Pg a3) lR
lemma lS:a4 eu ji im dc 32 32 10 [dh,cz,cx,da] Kw cv=true:=by decide +kernel
lemma zB:N eu cv 10 [dh,cz,cx,da]:=a9 (I (H n5)) (E (c5 (H (G (H e0))) Mo) a3) lS
set_option maxHeartbeats 0 in
lemma lT:a4 eu ji im dc ed 0x248e3924 10 [dh,cz,db,cx,da] Kx bl=true:=by decide +kernel
lemma zC:N eu bl 10 [dh,cz,db,cx,da]:=a9 (H (H n5)) (E (Y 4063 G9) (E (Y 4063 Y4) (E (Y 4063 Y5) (E Pb (E (Y 4063 M1) a3))))) lT
lemma zD:N eu bl 10 [dh,cz,cx,da]:=b5 db (F (G (H e0))) zB (b4 (G (I (H e0))) zC)
lemma zE:N eu bl 10 [cz,cx,da]:=b5 dh (I (I (G d8))) zA (b4 (I (I (H e0))) zD)
lemma zF:N eu bl 10 [cx,da]:=b5 cz (F (I (G d8))) yZ (b4 (F (G (F b8))) zE)
lemma zG:N eu bl 10 [da]:=b5 cx (I (H (G d8))) yX (b4 (I (I (F b8))) zF)
lemma zH:N eu bl 10 []:=b5 da (G (F (G d8))) yV (b4 (F (I (F b8))) zG)
lemma zI:O eu bl 10:=i6 zH
abbrev Fi:=g6 a7 ea Ky bl
noncomputable abbrev fP:=m2 a7 ea ep cy ey
abbrev nE:List f4:=[⟨0,Nat.sub 0x289639678e38e5965 (e7 Fi),Fi⟩]
set_option maxHeartbeats 0 in
lemma lU:nE.all (fP 14)=true:=by decide +kernel
lemma zJ:N a7 bl 14 bl:=x6 (F (H n5)) (E rI (E Nd (E Nh (E (Y 4063 N8) (E (Y 4063 Oq) (E (Y 4063 Ng) (E Pb (E (Y 4063 Ag) (E zI (E (Y 4063 Fa) (E (Y 4063 u7) a3))))))))))) lU
lemma q1h:O 26843649625 bx 8:=X (H (I (H e0))) E2
lemma q1i:O 22548579669 bq 6:=X (F (I (H e0))) j3
lemma q1j:O so bl 8:=X (G (H (H e0))) z9
set_option maxHeartbeats 0 in
lemma mR:a4 tx 4295037784 26843595781 di ed 0x218e1923 10 [] Lw bx=true:=by decide +kernel
lemma Pu:O tx bx 10:=e2 (G (F n5)) (E (c5 (H (F (F c9))) Z6) (E (Y 3039 G9) (E q1h (E (c5 (H (F (F c9))) q1i) (E (c5 (I (H (H e0))) q1j) a3))))) mR
lemma Pv:O dk ce 10:=X (H (H (H e0))) Pu
lemma mS:a4 dn ee ei dc 32 32 11 [] Lx ce=true:=by decide +kernel
lemma q1k:N dn ce 11 []:=a9 (I (F n5)) (E Pv a3) mS
lemma q1l:O nz cf 7:=X (F (H (H e0))) x2
lemma q1m:O gv cf 7:=X (G (F (H e0))) x2
lemma q1n:O uu bq 6:=X (I (F (H e0))) p4
lemma mT:a4 nr 38654774072 25769985028 df jl 0x238a2 10 [] Ly cf=true:=by decide +kernel
lemma Pw:O nr cf 10:=e2 (H (F n5)) (E q1l (E q1m (E (c5 (H (F (H e0))) q1n) a3))) mT
lemma q1o:O dy bR 10:=X (F (F (H e0))) Pw
lemma mU:a4 dn ee ei dc 32 32 11 [dd] Lz bR=true:=by decide +kernel
lemma q1p:N dn bR 11 [dd]:=a9 (F (F n5)) (E q1o a3) mU
lemma mV:a4 dn ee ei dc ed 0x229a1862 11 [dp,dd] Ma ca=true:=by decide +kernel
lemma q1q:N dn ca 11 [dp,dd]:=a9 (G (G n6)) (E (c5 (F (F (H b8))) r4) (E (c5 (G (G (F b8))) X0) (E (c5 (F (F (H b8))) X2) (E (c5 (F (F (H b8))) H4) (E Px a3))))) mV
lemma mW:a4 dn ee ei dc 32 32 11 [4032,dp,dd] Mb bt=true:=by decide +kernel
lemma q1r:N dn bt 11 [4032,dp,dd]:=a9 (I (G n6)) (E Z9 a3) mW
lemma q1s:O 158118 bi 6:=X (G (G (F e0))) p4
lemma q1t:O 162279 bi 8:=X (I (G (F e0))) B9
lemma q1u:O fj bi 9:=X (H (G (F e0))) P1
lemma q1v:O dq bi 9:=X (F (G (F e0))) O4
set_option maxHeartbeats 0 in
lemma mX:a4 dn ee ei dc ey 0x21862926964924862 11 [63,4032,dp,dd] Mc bi=true:=by decide +kernel
lemma q1w:N dn bi 11 [63,4032,dp,dd]:=a9 (H (G n6)) (E Nb (E X0 (E Ac (E Y1 (E Mz (E (Y 3967 B8) (E Py (E q1s (E q1t (E q1u (E q1v a3))))))))))) mX
lemma q1x:N dn bi 11 [4032,dp,dd]:=b5 63 (G (I (F e0))) q1r (b4 (I (F (F c4))) q1w)
lemma q1y:N dn bi 11 [dp,dd]:=b5 4032 (I (I (F e0))) q1q (b4 (H (H (I c8))) q1x)
lemma q1z:N dn bi 11 [dd]:=b5 dp (H (I (F e0))) q1p (b4 (F (H (I c8))) q1y)
lemma q1A:N dn bi 11 []:=b5 dd (F (I (F e0))) q1k (b4 (G (F (I c8))) q1z)
lemma Pz:O dn bi 11:=i6 q1A
lemma dA:O rx bq 11:=X (G (H (F e0))) Pz
lemma zK:N a7 bq 14 bq:=Rv (F (G n6)) (E Ol (E (Y 3071 Nk) (E Pe (E W2 (E dA a3))))) q1W
lemma zL:O pn bp 6:=X (I (H (F e0))) j3
lemma zM:O so bp 8:=X (H (H (F e0))) B5
lemma zN:O sl bp 8:=X (F (H (F e0))) B5
lemma zO:O sx bp 8:=X (G (F (F e0))) z9
lemma zP:O su bp 9:=X (I (F (F e0))) N4
set_option maxHeartbeats 0 in
lemma lV:a4 nx 4697698330 29108518917 dc fr 0x258628a2922 11 [] La bp=true:=by decide +kernel
lemma I2:O nx bp 11:=e2 (G (I n6)) (E Mq (E zL (E zM (E zN (E zO (E zP (E (Y 3839 M3) a3))))))) lV
lemma zQ:N a7 bp 14 bp:=h7 g5 h8 (H (F (F e0))) I2
lemma zR:O se bf 8:=X (F (F (F e0))) z9
abbrev Fj:=g6 a7 ea Lb bf
noncomputable abbrev fQ:=m2 a7 ea ep cy ej
abbrev nF:List f4:=[⟨0,Nat.sub 0x965963 (e7 Fj),Fj⟩]
lemma lW:nF.all (fQ 14)=true:=by decide +kernel
lemma zS:N a7 bf 14 bf:=x6 (I (I n6)) (E (Y 4091 Z5) (E B9 (E Oh (E zR a3)))) lW
lemma Ph:O rc bh 6:=X (G (G (G e5))) p4
lemma Pi:O ua bh 7:=X (I (G (G e5))) A0
lemma zT:O 10385895 bh 9:=X (H (G (G e5))) I0
lemma Pj:O tb bh 9:=X (F (G (G e5))) I0
lemma Pm:O vo bh 9:=X (G (I (G e5))) Pl
lemma Pn:O lq cc 8:=X (I (I (G e5))) W1
lemma lY:a4 et jh il dg 32 34 11 [] Ld cc=true:=by decide +kernel
lemma qa:N et cc 11 []:=a9 (H (I n6)) (E Pn a3) lY
lemma qb:O iv ci 7:=X (H (I (G e5))) x2
lemma lZ:a4 et jh il dg 32 35 11 [cx] Le ci=true:=by decide +kernel
lemma qc:N et ci 11 [cx]:=a9 (F (I n6)) (E qb a3) lZ
lemma mA:a4 ix 12610 L0 ec 32 34 7 [] Lf bo=true:=by decide +kernel
lemma qd:O ix bo 7:=e2 (G (H n6)) (E (Y 4015 x5) a3) mA
lemma qe:O 32723435520 ch 7:=X (F (I (G e5))) qd
set_option maxHeartbeats 0 in
lemma mB:a4 et jh il dg jl 0x23924 11 [db,cx] Lg ch=true:=by decide +kernel
lemma qf:N et ch 11 [db,cx]:=a9 (I (H n6)) (E (c5 (H (H (H c9))) Ah) (E (c5 (G (H (G e5))) Y8) (E qe a3))) mB
lemma qg:O ew bp 9:=X (I (H (G e5))) Pd
lemma mC:a4 lp zp ie cw 32 32 10 [] Lh bp=true:=by decide +kernel
lemma qh:O lp bp 10:=e2 (H (H n6)) (E qg a3) mC
lemma qi:O lp bq 10:=X (H (H (G e5))) qh
lemma mD:a4 et jh il dg 32 32 11 [cz,db,cx] Li cs=true:=by decide +kernel
lemma qj:N et cs 11 [cz,db,cx]:=a9 (F (H n6)) (E (c5 (F (H (G e5))) qi) a3) mD
lemma qk:O ew co 9:=X (G (F (G e5))) Pf
lemma mE:a4 et jh il dg 32 33 11 [cz,db,cx,da] Lj co=true:=by decide +kernel
lemma ql:N et co 11 [cz,db,cx,da]:=a9 (G (F n6)) (E qk a3) mE
lemma Qb:O si bn 7:=X (I (F (G e5))) w9
lemma Zs:a4 fg o4 od di jl 0x208e2 8 [] Eb cc=true:=by decide +kernel
lemma dY:N fg cc 8 []:=a9 (I (F n6)) (E (Y 3575 e6) (E (Y 3575 O5) (E (c5 (I (H (H c9))) Qb) a3))) Zs
lemma aK:a4 fg o4 od di 2080 2273 8 [cx] Es ch=true:=by decide +kernel
lemma fD:N fg ch 8 [cx]:=a9 (H (F n6)) (E (c5 (H (H (H c9))) Ah) (E (Y 3959 O5) a3)) aK
lemma aL:a4 fg o4 od di 2080 2274 8 [cz,cx] Et bh=true:=by decide +kernel
lemma fE:N fg bh 8 [cz,cx]:=a9 (F (F n6)) (E (Y 4087 e6) (E (Y 4087 O5) a3)) aL
lemma dZ:N fg bh 8 [cx]:=b5 cz (G (G (F c9))) fD (b4 (G (H (H c4))) fE)
lemma eA:N fg bh 8 []:=b5 cx (I (G (F c9))) dY (b4 (F (G (I c4))) dZ)
lemma Ai:O fg bh 8:=i6 eA
lemma mF:a4 ob yj vx dc 32 32 9 [] Lk bh=true:=by decide +kernel
lemma qm:O ob bh 9:=e2 (G (G n7)) (E Ai a3) mF
lemma qn:O sk bh 8:=X (H (F (G e5))) Ai
lemma qo:O sn bh 8:=X (F (F (G e5))) Ai
set_option maxHeartbeats 0 in
lemma mG:a4 et jh il dg fr 0x249a28a1964 11 [dh,cz,db,cx,da] Ll bh=true:=by decide +kernel
lemma qp:N et bh 11 [dh,cz,db,cx,da]:=a9 (I (G n7)) (E Y8 (E (Y 4087 e6) (E qm (E qn (E qo (E (Y 4087 Ey) (E (Y 4087 Z2) a3))))))) mG
lemma qq:N et bh 11 [cz,db,cx,da]:=b5 dh (F (F (H c9))) ql (b4 (H (F (H c8))) qp)
lemma qr:N et bh 11 [cz,db,cx]:=b5 da (G (G (I e5))) qj (b4 (I (G (I e5))) qq)
lemma qs:N et bh 11 [db,cx]:=b5 cz (G (G (F c9))) qf (b4 (I (G (I b8))) qr)
lemma qt:N et bh 11 [cx]:=b5 db (H (F (H c9))) qc (b4 (I (G (I c4))) qs)
lemma qu:N et bh 11 []:=b5 cx (I (G (F c9))) qa (b4 (F (G (I c4))) qt)
lemma Po:O et bh 11:=i6 qu
def U5:List J:=[⟨63,tj,li,tk,lh,lj,ab1,0,ab1,0x1001001041041040041⟩,⟨4032,rf,lf,rg,ld,lg,ab0,0,ab0,0x1000041040040040000⟩,⟨0x3f000,ou,kx,ov,kv,ky,ac5,0,ac5,0x40041041041041041041⟩,⟨0x3f000000,mb,ke,md,kd,kf,ab3,0,ab3,0x1040040000001001001⟩,⟨0xfc0000000,jy,me,jz,jx,mf,0x41041041040001,0,0x41041041040001,0x41041000000000001040⟩,⟨0x41041041,ra,kp,rb,ko,kq,ab2,0,ab2,0x1001041040041040040⟩,⟨0x82082082,pd,km,pe,kl,kn,0x1040041000000000,0,0x1040041000000000,0x41040001000041041041⟩,⟨0x104104104,lk,kh,ll,kg,kk,0x1000040000041040,0,0x1000040000041040,0x41040041001041000001⟩,⟨0x208208208,ng,la,nh,kz,lc,0x41040001000000,0,0x41040001000000,0x41041000001040041041⟩,⟨0x410410410,mr,kt,ms,ks,ku,ab4,0,ab4,0x1041040041001001001⟩,⟨fx,kb,lz,kc,ka,ma,aa9,0,aa9,0x1041040000001040⟩]
set_option maxHeartbeats 0 in
lemma Yq:U5=g6 a7 ea Lm bh:=by rfl
noncomputable abbrev fR:=m2 a7 ea ep cy jp
abbrev V8:List f4:=[⟨0,Nat.sub L4 (e7 U5),U5⟩]
abbrev L6:=V8.flatMap (fun s=>k7 a7 cy jp 13 (true,s))
noncomputable abbrev L5:=t1 a7 ea ep cy jp 13
set_option maxHeartbeats 0 in
lemma Xs:(L6.take 9).all (L5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xt:((L6.drop 9).take 11).all (L5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xu:(L6.drop 20).all (L5)=true:=by decide +kernel
lemma aV:L6.all (L5)=true:=r6 Xs (k3 Xt Xu)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mH:V8.all (fR 14)=true:=t7 a7 ea ep cy jp 11 V8 (by decide +kernel) aV
lemma qv:N a7 bh 14 bh:=Ay Yq (H (G n7)) (E Nn (E (Y 4087 Rb) (E (Y 4087 Ag) (E A0 (E N4 (E I0 (E Ph (E Pi (E zT (E Pj (E (Y 4087 Pk) (E Pm (E Po (E (Y 4087 O0) a3)))))))))))))) mH
lemma qw:O jc bv 7:=X (H (G (I e5))) M6
set_option maxHeartbeats 0 in
lemma mI:a4 dk ev en di ed 0x258a4861 10 [] Ln bv=true:=by decide +kernel
lemma Pp:O dk bv 10:=e2 (F (G n7)) (E sT (E E2 (E (Y 3551 H8) (E qw (E (Y 3551 x0) a3))))) mI
lemma Pq:O dk bs 10:=X (F (G (I e5))) Pp
lemma mJ:a4 dn ee ei dc 32 32 11 [] Lo bs=true:=by decide +kernel
lemma qx:N dn bs 11 []:=a9 (G (I n7)) (E Pq a3) mJ
lemma mK:a4 sd 39460084032 18337645568 df ej 0x8a28a5 10 [] Lp bj=true:=by decide +kernel
lemma Aj:O sd bj 10:=e2 (I (I n7)) (E (c5 (I (I (F c6))) W0) (E Of (E sS (E (Y 3055 Rl) a3)))) mK
lemma Pr:O fs cb 10:=X (G (I (I e5))) Aj
lemma mL:a4 dn ee ei dc 32 32 11 [dd] Lq cb=true:=by decide +kernel
lemma qy:N dn cb 11 [dd]:=a9 (H (I n7)) (E Pr a3) mL
lemma mM:a4 dn ee ei dc 32 32 11 [dp,dd] Lr cg=true:=by decide +kernel
lemma qz:N dn cg 11 [dp,dd]:=a9 (F (I n7)) (E Oj a3) mM
lemma q10:O pg bo 8:=X (I (I (I e5))) v6
lemma mN:a4 ry 39594299392 26927611904 el ej 0x865862 10 [] Ls bo=true:=by decide +kernel
lemma Ak:O ry bo 10:=e2 (G (H n7)) (E M6 (E O2 (E (c5 (F (G (H c4))) N3) (E q10 a3)))) mN
lemma Ps:O fj br 10:=X (H (I (I e5))) Ak
lemma mO:a4 dn ee ei dc 32 32 11 [4032,dp,dd] Lt br=true:=by decide +kernel
lemma q11:N dn br 11 [4032,dp,dd]:=a9 (I (H n7)) (E Ps a3) mO
lemma q12:O 143395 bg 4:=X (F (I (I e5))) A3
lemma q13:O 44023582720 bg 4:=X (G (H (I e5))) A4
lemma q14:O 39728599040 bg 4:=X (I (H (I e5))) C3
lemma q15:O eo bg 8:=X (H (H (I e5))) B5
lemma q16:O fs bg 9:=X (F (H (I e5))) H5
def Fk:List J:=[⟨47,0x1fffe00000007ff,0xc4c418608200000100404b33,0x1fffe00000004cc,0xc4c4186083fffe0100404ccc,0xc4c418608200000100404800,yz,0,yz,0x1041000041040041041040041041⟩,⟨3008,0x3fffffe000000003ff800,0x1080800000008400008129004,0x3fffffe000000002d6800,0x1080bfffffe084000082d6804,0x1080800000008400008000004,we,0,we,0x1000000000001041040000000041⟩,⟨0x2f000,0x3fc000000000000ffc00000,0x6300061831c318e2273a50440,0x3fc0000000000008c400000,0x633fc61831c318e228c650440,0x6300061831c318e2200250440,0x40000000000000,0,0x40000000000000,0x1041041041041001041041041041⟩,⟨0xbc0000000,0x7fc000000000001ff00000000,0x333861c61c631dc84082088,0x7fc0000000000002300000000,0x7ff33861c61c6302384082088,0x333861c61c6300084082088,yh,0,yh,0x1040041001041000000001041041⟩,⟨0x80002082,0x3c0000000003e00f800000f,0x108190408208c40888812900c,0x3c0000000003e0070000003,0x10bd90408208c7e8870129003,0x108190408208c408800129000,wf,0,wf,0x1000000041041041001000040041⟩,⟨0x100004104,0x3c00001f8000001f0001c000,0x2808430c00610820310814222,0x3c00001f8000001c00008000,0x2bc8430df8610821c10808222,0x2808430c00610820010800222,zj,0,zj,0x1041040001000000000041040040⟩,⟨0x200008208,0x7e00007c000000e00f0,0x41222401149202510210c00c0,0x7e00007c00000020030,0x4122247f14927e51021020030,0x4122240114920251021000000,ve,0,ve,0x40001000000000041041001041⟩,⟨0x800020820,0x7c003f80001f801e000300700,0x200001021001082042200400,0x7c003f80001f801c000100300,0x7e003f90211f909c042100300,0x200001021001080042000000,ac4,0,ac4,0x1041041040041040000000041001⟩]
set_option maxHeartbeats 0 in
lemma Yr:Fk=g6 dn ee Lu bg:=by rfl
noncomputable abbrev fS:=m2 dn ee ei dc fy
abbrev V9:=k8 dc fy va 11 [63,4032,dp,dd] dn Fk
abbrev D8:=V9.flatMap (fun s=>k7 dn dc fy 10 (true,s))
noncomputable abbrev D7:=t1 dn ee ei dc fy 10
set_option maxHeartbeats 0 in
lemma Xv:(D8.take 7).all (D7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xw:((D8.drop 7).take 5).all (D7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xx:((D8.drop 12).take 5).all (D7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xy:((D8.drop 17).take 1).all (D7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xz:(D8.drop 18).all (D7)=true:=by decide +kernel
lemma aW:D8.all (D7)=true:=r6 Xv (k3 Xw (k3 Xx (k3 Xy Xz)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mP:V9.all (fS 11)=true:=t7 dn ee ei dc fy 8 V9 (by decide +kernel) aW
lemma q17:N dn bg 11 [63,4032,dp,dd]:=A6 Yr (H (H n7)) (E O4 (E Mx (E Ab (E (Y 4031 O7) (E Nm (E N0 (E N1 (E H7 (E M9 (E Ok (E (Y 4031 B8) (E (Y 4031 u7) (E (Y 4031 v5) (E q12 (E q13 (E q14 (E Pt (E q15 (E q16 a3))))))))))))))))))) mP
lemma q18:N dn bg 11 [4032,dp,dd]:=b5 63 (G (F (F c4))) q11 (b4 (I (F (F c4))) q17)
lemma q19:N dn bg 11 [dp,dd]:=b5 4032 (G (G (G c8))) qz (b4 (H (H (I c8))) q18)
lemma q1a:N dn bg 11 [dd]:=b5 dp (H (G (G c8))) qy (b4 (F (H (I c8))) q19)
lemma q1b:N dn bg 11 []:=b5 dd (H (F (F c4))) qx (b4 (G (F (I c8))) q1a)
lemma q1c:O dn bg 11:=i6 q1b
lemma q1d:O rx bg 11:=X (G (F (I e5))) q1c
lemma mQ:a4 tm 39594310464 29108651136 ud 32 32 12 [] Lv bg=true:=by decide +kernel
lemma q1e:N tm bg 12 []:=a9 (F (H n7)) (E q1d a3) mQ
lemma q1f:O tm bg 12:=i6 q1e
lemma q1g:N a7 bg 14 bg:=h7 g5 h8 (I (F (I e5))) q1f
lemma q1B:N a7 bi 14 bi:=h7 g5 h8 (H (F (I e5))) Pz
lemma Qa:O zo bn 7:=X (F (F (I e5))) w9
lemma q1C:O pa bn 8:=X (G (G (H e5))) r4
lemma q1D:O lq bn 7:=X (I (G (H e5))) w9
lemma q1E:O 494143296 bn 7:=X (H (G (H e5))) w9
lemma mY:a4 lp zp ie cw ej 0x8a28a2 10 [] Md bn=true:=by decide +kernel
lemma Qc:O lp bn 10:=e2 (G (F n7)) (E Qa (E q1D (E Qb (E q1E a3)))) mY
abbrev Fl:=g6 a7 ea Me bn
noncomputable abbrev fT:=m2 a7 ea ep cy fr
abbrev nG:List f4:=[⟨0,Nat.sub 0x239259a4925 (e7 Fl),Fl⟩]
set_option maxHeartbeats 0 in
lemma mZ:nG.all (fT 14)=true:=by decide +kernel
lemma q1F:N a7 bn 14 bn:=x6 (I (F n7)) (E Nv (E Y0 (E Nt (E Qa (E q1C (E Al (E Qc a3))))))) mZ
lemma q1G:O 9320675 bL 8:=X (F (G (H e5))) r4
lemma q1H:O 59978550775 bL 10:=X (G (I (H e5))) Qc
abbrev Fm:=g6 a7 ea Mf bL
noncomputable abbrev fU:=m2 a7 ea ep cy ed
abbrev nH:List f4:=[⟨0,Nat.sub 0x23967925 (e7 Fm),Fm⟩]
set_option maxHeartbeats 0 in
lemma nA:nH.all (fU 14)=true:=by decide +kernel
lemma q1I:N a7 bL 14 bL:=x6 (H (F n7)) (E Oo (E Re (E Qd (E q1G (E q1H a3))))) nA
lemma q1J:N a7 br 14 br:=h7 g5 h8 (I (I (H e5))) Ps
lemma q1K:N a7 cg 14 cg:=h7 g5 h8 (H (I (H e5))) Oz
lemma q1L:N a7 cb 14 cb:=h7 g5 h8 (F (I (H e5))) Pr
lemma q1M:O 22900987200 bs 8:=X (G (H (H e5))) v6
lemma q1N:O kr bs 8:=X (I (H (H e5))) v6
lemma q1O:O su bl 9:=X (H (H (H e5))) N4
lemma nB:a4 vs 4563480914 20518552709 dc ed 0x258628a1 11 [] Mg bs=true:=by decide +kernel
lemma q1P:O vs bs 11:=e2 (F (F n7)) (E Pg (E q1M (E q1N (E (c5 (F (H (H e5))) q1O) (E (Y 3999 C0) a3))))) nB
lemma q1Q:O 392000983 co 11:=X (G (F (H e5))) q1P
lemma q1R:N a7 co 14 co:=h7 g5 h8 (I (F (H e5))) q1Q
lemma q1S:N a7 bo 14 bo:=h7 g5 h8 (H (F (H e5))) Ak
lemma q1T:N a7 bs 14 bs:=h7 g5 h8 (F (F (H e5))) Pq
lemma q1U:N a7 bt 14 bt:=h7 g5 h8 (G (G (F e5))) Z9
lemma aY:N a7 ca 14 ca:=h7 g5 h8 (I (G (F e5))) Oy
lemma aZ:N a7 bR 14 bR:=h7 g5 h8 (H (G (F e5))) Ow
lemma bA:O 56707203072 bx 7:=X (F (G (F e5))) C2
lemma bB:O gv bq 6:=X (G (I (F e5))) j3
def Cy:List J:=[⟨3968,0x1ffffc00000007ff,0xc60c10c22000000004020b33,0x1ffffc00000004cc,0xc60c10c23ffffc0004020ccc,0xc60c10c22000000004020800,0x41001,0,0x41001,0x1000040⟩,⟨0x3e000,0x3fe0000000003ff800,0x31830e30000c30c42405c7444,0x3fe000000000238800,0x31830e33fe0c30c4240638c44,0x31830e30000c30c4240400444,0,0,0,0x1041041⟩,⟨0x3e000000,0x1ffffc000000001ffc00000,0xc2000000c430c100599808008,0x1ffffc00000000066400000,0xc21ffffcc430c100466408008,0xc2000000c430c100400008008,0x1000040,0,0x1000040,0x41001⟩,⟨0x82002080,0x1e00000000001f800,0x4624514560514308888818911,0x1e000000000007000,0x462451457e514308888807111,0x4624514560514308888800111,0x1041040,0,0x1041040,1⟩,⟨0x104004100,0x3e0000000000fc3e0000000f,0x900102108424900071104100c,0x3e0000000000fc3800000003,0x93e1021084249fc3911041003,0x9001021084249000111041000,0x1001000,0,0x1001000,0x40041⟩,⟨0x208008200,0xfc0003f000003c000f0,0x208a2402088804510024820c0,0xfc0003f000001800030,0x208a24fe088bf451001882030,0x208a240208880451000082000,0x41000,0,0x41000,0x1000041⟩,⟨0x820020800,0xfc1fc00001fc003c1c0000700,0x100082000002084040104400,0xfc1fc00001fc0038180000300,0xfd1fc82001fc20b8180104300,0x100082000002080000104000,65,0,65,0x1041000⟩]
set_option maxHeartbeats 0 in
lemma Wq:Cy=g6 gr pl Dc bx:=by rfl
noncomputable abbrev Yg:=m2 gr pl sr cw ed
abbrev U1:=k8 cw ed 0x248e6922 11 [] gr Cy
abbrev T8:=U1.flatMap (fun s=>k7 gr cw ed 10 (true,s))
noncomputable abbrev T1:=t1 gr pl sr cw ed 10
set_option maxHeartbeats 0 in
lemma Vy:(T8.take 7).all (T1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vz:(T8.drop 7).all (T1)=true:=by decide +kernel
lemma Yb:T8.all (T1)=true:=r6 Vy Vz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yt:U1.all (Yg 11)=true:=t7 gr pl sr cw ed 8 U1 (by decide +kernel) Yb
lemma bC:O gr bx 11:=Bo Wq (G L8) (E (c5 (I (H (H e0))) Nh) (E (c5 (H (F (F c9))) Z6) (E (c5 (H (F (F c9))) W0) (E bA (E (c5 (H (F (F c9))) bB) a3))))) Yt
lemma bD:O sj ch 11:=X (I (I (F e5))) bC
lemma bE:N a7 ch 14 ch:=h7 g5 h8 (H (I (F e5))) bD
lemma bF:O ij cd 10:=X (F (I (F e5))) Ak
lemma bG:N a7 cd 14 cd:=h7 g5 h8 (G (H (F e5))) bF
lemma bH:N a7 ce 14 ce:=h7 g5 h8 (I (H (F e5))) Pv
lemma bI:N a7 bw 14 bw:=h7 g5 h8 (H (H (F e5))) (c5 (F (H (G c8))) I2)
lemma bJ:N a7 ct 14 ct:=h7 g5 h8 (F (H (F e5))) Ox
lemma bK:N a7 cu 14 cu:=h7 g5 h8 (G (F (F e5))) (c5 (I (F (F e5))) I2)
lemma bM:O gp ci 10:=X (H (F (F e5))) Pw
lemma bN:N a7 ci 14 ci:=h7 g5 h8 (F (F (F e5))) bM
lemma bO:N a7 ck 14 ck:=h7 g5 h8 (k4 (G (G g9))) (c5 (i9 (G (G g9))) I2)
lemma bP:N a7 cv 14 cv:=h7 g5 h8 (k4 (I (G g9))) (c5 (H (G (H e0))) I2)
lemma bQ:O 6657625 bz 9:=X (i9 (I (G g9))) E4
lemma bS:N a7 bz 14 bz:=h7 g5 h8 (k4 (H (G g9))) bQ
lemma bT:N a7 cr 14 cr:=h7 g5 h8 (i9 (H (G g9))) Ov
lemma bU:N a7 bu 14 bu:=h7 g5 h8 (k4 (F (G g9))) Af
lemma bV:O np bj 8:=X (i9 (F (G g9))) A5
lemma Yu:a4 gr pl sr cw ej 0x8a18a1 11 [] Dd bj=true:=by decide +kernel
lemma bW:O gr bj 11:=e2 (I L8) (E (c5 (I (I (F c6))) W2) (E W1 (E (c5 (H (I (H c6))) Ni) (E bV a3)))) Yu
lemma bX:O sj cc 11:=X (k4 (G (I g9))) bW
lemma bY:N a7 cc 14 cc:=h7 g5 h8 (i9 (G (I g9))) bX
lemma bZ:O pa cl 9:=X (k4 (I (I g9))) E4
lemma cA:N a7 cl 14 cl:=h7 g5 h8 (i9 (I (I g9))) bZ
lemma cB:N a7 bv 14 bv:=h7 g5 h8 (k4 (H (I g9))) Pp
lemma cC:O 7722845 cj 10:=X (i9 (H (I g9))) Aj
lemma cD:N a7 cj 14 cj:=h7 g5 h8 (k4 (F (I g9))) cC
lemma cE:N a7 cp 14 cp:=h7 g5 h8 (k4 (i9 (F (I g9)))) Ot
lemma cF:N a7 cf 14 cf:=h7 g5 h8 (i9 (i9 (F (I g9)))) Ou
lemma cG:O rc cs 7:=X (k4 (G (H g9))) C2
lemma cH:O 60144451640 bq 7:=X (i9 (G (H g9))) W4
lemma cI:O pa bh 7:=X (k4 (I (H g9))) A0
abbrev Cz:=g6 a7 ea De cs
noncomputable abbrev Yh:=m2 a7 ea ep cy fr
abbrev aX:List f4:=[⟨0,Nat.sub 0x269a69229a4 (e7 Cz),Cz⟩]
set_option maxHeartbeats 0 in
lemma Yv:aX.all (Yh 14)=true:=by decide +kernel
lemma cJ:N a7 cs 14 cs:=x6 (H L8) (E (c5 (i9 (I (H g9))) Pm) (E (c5 (i9 (I (H g9))) Pi) (E (c5 (i9 (I (H g9))) Po) (E (c5 (i9 (I (H g9))) Pj) (E cG (E (c5 (F (H (G e5))) cH) (E (c5 (i9 (I (H g9))) cI) a3))))))) Yv
lemma cK:N a7 bj 14 bj:=h7 g5 h8 (k4 (H (H g9))) Aj
lemma cL:N a7 bx 14 bx:=h7 g5 h8 (i9 (H (H g9))) Pu
lemma cM:O ua cm 9:=X (k4 (F (H g9))) E4
lemma cN:N a7 cm 14 cm:=h7 g5 h8 (k4 (i9 (F (H g9)))) cM
lemma cO:N a7 (B 2045) 14 (B 2045):=h7 g5 h8 (i9 (i9 (F (H g9)))) (c5 (k4 (G (F g9))) Pa)
lemma cP:O 664697280 (B 2043) 10:=X (i9 (G (F g9))) Af
lemma cQ:N a7 (B 2043) 14 (B 2043):=h7 g5 h8 (k4 (I (F g9))) cP
set_option maxHeartbeats 0 in
lemma Yw:a4 dm dz ef cw dx 0x9629628e4921 11 [] Df cc=true:=by decide +kernel
lemma Ew:O dm cc 11:=e2 (F L8) (E (c5 (I (H (H c9))) Al) (E (c5 (i9 (I (F g9))) Ph) (E (c5 (i9 (I (F g9))) Nz) (E (Y 3575 H9) (E Pn (E (Y 3575 E7) (E (Y 3575 Y6) (E (Y 3575 Z1) a3)))))))) Yw
lemma cR:O 937390135 (B 2039) 11:=X (k4 (H (F g9))) Ew
lemma cS:N a7 (B 2039) 14 (B 2039):=h7 g5 h8 (i9 (H (F g9))) cR
lemma cT:N a7 cq 14 cq:=h7 g5 h8 (k4 (F (F g9))) E4
lemma cU:O mo cn 11:=X (k4 (i9 (F (F g9)))) Ew
lemma cV:N a7 cn 14 cn:=h7 g5 h8 (i9 (i9 (F (F g9)))) cU
abbrev Vj:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vn:a1 a7 h9 ep cy 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ud:(k8 cy 0 0 14 [] a7 (g6 a7 h9 [] Z)).all (fun s=>Vj.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uj:b9 a7 14:=Uf Vn g5 Ud (E cV (E cT (E cS (E cQ (E cO (E cN (E q1I (E cL (E cK (E cJ (E cF (E cE (E cD (E zK (E cB (E cA (E bY (E bU (E bT (E bS (E q1F (E bP (E bO (E bN (E bK (E bJ (E bI (E zQ (E bH (E bG (E bE (E aZ (E aY (E q1U (E q1B (E q1T (E q1S (E q1R (E q1L (E q1K (E q1J (E q1g (E zJ (E xN (E qv (E zS (E yH (E xJ (E xG a3)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev K8:List (Nat×Nat):=[(6,0),(30,24),(6,22),(24,10),(18,4),(0,34),(12,16),(24,28),(10,21),(22,9),(21,3),(9,33),(16,15),(18,27),(16,19),(16,7),(15,1),(1,31),(12,25),(10,23),(10,11),(9,5),(4,35),(7,17),(6,29),(5,20),(4,8),(3,2),(2,32),(1,14),(0,26)]
abbrev y0:Nat:=19526889332
lemma Bz:y0≠0/\y0≠a7:=by decide +kernel
lemma Tn:u8 (Ct.map (fun p=>(y0:ℕ).testBit (6*p.1.val+p.2.val)))=y0:=by decide +kernel
lemma Uu:k5 K8 a7=a7:=by decide +kernel
lemma Uc:k5 K8 y0=h9&&&a7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ub:(E5 a7).image (k5 K8)=E5 a7:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,S9 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(19526889332:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i7 a7 (E5 a7) (f3 w8 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Vo i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f3 w8 i=0
      . exact Or.inl hx0
      . by_cases hx1:f3 w8 i=a7
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Un Cv (Nat.le_of_not_lt h))
 have hfin:f3 (G1 C.gates w8) C.output=y0:=by
  rw [← Tn,f3,Uw,List.map_map]
  congr 1;unfold w8;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=F7 (nu2:=1) (Ux y0 C.gates hF Bz.1 Bz.2 12 w8 (E5 a7) Cv Wt hinv C.output hfin) hs (by rw [Rq];exact hN)
 have moved:=Bb K8 a7 y0 14 1 (E5 a7) hb
 rw [Uu,Uc,Ub] at moved
 exact Uj moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Ys (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (19526889332:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124970__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def T0:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,6]⟩,⟨.or,[5,7]⟩,⟨.or,[9,12]⟩,⟨.or,[2,8]⟩,⟨.or,[1,14]⟩,⟨.or,[10,16]⟩,⟨.and,[12,15]⟩,⟨.and,[13,17]⟩,⟨.or,[0,18]⟩,⟨.or,[7,16]⟩,⟨.or,[19,20]⟩,⟨.and,[21,22]⟩,⟨.not,[23]⟩,⟨.or,[21,22]⟩,⟨.and,[24,25]⟩],26⟩
theorem Yf:PEqualNP.MetaComplexity.FanInTwo T0:=by
 intro g hg
 simp only [T0,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124970__k15_aux
open PEqualNP.Outside.V_meta_124970__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124970__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19526889332 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19526889332 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨T0, Yf, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Ys C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
