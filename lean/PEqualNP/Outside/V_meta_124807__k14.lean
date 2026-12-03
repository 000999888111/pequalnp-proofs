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
namespace PEqualNP.Outside.V_meta_124807__k14_aux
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
def Bk (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def p7 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A e:Finset α,Bk bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def i0:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (p7 bop uop false s z s'/\i0 nu zs s') \/
   (0 < nu/\p7 bop uop true s z s'/\i0 (nu - 1) zs s')
variable {bop uop goal}
theorem z7 {k nu1 nu2:ℕ} {av:Finset α} (h:j1 bop uop goal k nu1 av) (e:nu1 <= nu2) :
  j1 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem H6 {k n nu1 nu2:ℕ} {av:Finset α} (h:j1 bop uop goal k nu1 av)
  (f:k <= n) (e:nu1 <= nu2):j1 bop uop goal n nu2 av:=by
 have h1:j1 bop uop goal k nu2 av:=z7 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem B5 {k nu:ℕ} {av1 av2:Finset α} (h:j1 bop uop goal k nu av1) (e:av1 ⊆ av2) :
  j1 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,i,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨f,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem N1 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:l4 bop uop u un av0 av1) (e:av2 ⊆ av1):l4 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,a,ha,z,hz,ih tail⟩)
theorem Ai {u un m mn:ℕ} {av0 av:Finset α}
  (hr:l4 bop uop u un av0 av) (hb:j1 bop uop goal m mn av) :
  j1 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using z7 (B5 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem Z3 {u un:ℕ} {av0 av:Finset α} (h:l4 bop uop u un av0 av) :
 l4 bop uop (u+1) un av0 av:=Or.inl h
theorem Z5 {u un:ℕ} {av0 av:Finset α} (h:l4 bop uop u un av0 av)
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
theorem Z6 {u un:ℕ} {av0 av:Finset α} (h:l4 bop uop u un av0 av)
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
theorem Z1 {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:l4 bop uop u un av0 s) (hs:p7 bop uop isU s z s') :
  l4 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp);have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp);simpa using N1 (Z5 hr ha hb j hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp);simpa using N1 (Z6 hr ha hz) (Finset.insert_subset_insert z f)
theorem Z2 {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i0 bop uop goal nu1 zs s) (i:nu1 <= nu2) :
  i0 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',Or.inl ⟨f,ih e i⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,f,ih e (by omega)⟩⟩
theorem Af {k nu:ℕ} {av:Finset α} (h:j1 bop uop goal k nu av) :
  ∃ zs:List α,zs.length <= k/\∃ s ⊆ av,i0 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,Z2 l (by omega)⟩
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
theorem Y7 {nu:ℕ} {zs:List α} {s:Finset α} (h:i0 bop uop goal nu zs s) :
  j1 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,b,m,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),m,z,hz,B5 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,rfl,hz⟩;exact Or.inr (Or.inr ⟨l,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,B5 hb i⟩)
theorem m8 {nu:ℕ} {zs:List α} {s:Finset α} (h:i0 bop uop goal nu zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=ih j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [List.length_cons];omega
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=ih j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem Nx (D:α->Prop) (hd:D goal)
  (j:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (i:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i0 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem Ny (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i0 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem N7 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i0 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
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
def D9 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A e:Finset ℕ,Bk bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ e/\s'=insert z e
def l8:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (D9 bop uop false ls s z s'/\l8 nu z zs s') \/
   (0 < nu/\D9 bop uop true ls s z s'/\l8 (nu - 1) z zs s')
variable {bop uop goal}
theorem m7 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l8 bop uop goal nu ls zs s) :
  i0 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',Or.inr ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
theorem Od {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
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
lemma Pc {isU1 isU2:Bool} {s0 s1 h7:Finset ℕ} {z1 z2:ℕ}
  (h1:p7 bop uop isU1 s0 z1 s1) (h2:p7 bop uop isU2 s1 z2 h7)
  (v:¬ D9 bop uop isU2 z1 s1 z2 h7) :
  (∃ s' ⊆ s0,p7 bop uop isU1 s' z1 h7) \/
  (z2 < z1/\∃ sm,p7 bop uop isU2 s0 z2 sm/\p7 bop uop isU1 sm z1 h7):=by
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
def C1:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\C1 xs ys)
 | _,_=>False
lemma Oc (pfx:List ℕ) {xs ys:List ℕ} (h:C1 xs ys) :
  C1 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Po:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ C1 ys xs:=by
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
def q6 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (p7 bop uop false s0 z sm/\q6 bop uop un zs sm s) \/
   (0 < un/\p7 bop uop true s0 z sm/\q6 bop uop (un - 1) zs sm s)
lemma On {u1 u2:ℕ} {p q:List ℕ} {s0 s1 h7:Finset ℕ}
  (h1:q6 bop uop u1 p s0 s1) (h2:q6 bop uop u2 q s1 h7) :
  q6 bop uop (u1+u2) (p++q) s0 h7:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Pd {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 h7:Finset ℕ} {z:ℕ}
  (h1:q6 bop uop un p s0 s1) (h2:p7 bop uop isU s1 z h7) :
  q6 bop uop (un+isU.toNat) (p++[z]) s0 h7:=by
 apply On h1
 cases isU with
 | false=>exact ⟨h7,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨h7,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Nq {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:q6 bop uop u1 p s0 s1) (h2:i0 bop uop goal u2 q s1) :
  i0 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Nz {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (j:s0 ⊆ av0) (h:q6 bop uop un p s0 s) :
  l4 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 h7:Finset ℕ),
   l4 bop uop u un0 av0 s1->q6 bop uop un1 p s1 h7 ->
   l4 bop uop (u+p.length) (un0+un1) av0 h7:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 h7 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 h7 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=Z1 hr i;have res:=ih (u+1) un0 un1 sm h7 (by simpa using hr') f;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Z1 hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm h7 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma Ns:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  q6 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\q6 bop uop u_prev L s_cur s_prev/\p7 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr;simp only [List.nil_append] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨k,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr;rcases hr with ⟨sm,⟨j,e⟩ | ⟨k,j,e⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp un z1 sm s e;exact ⟨isU1,u_prev,s_prev,h,⟨sm,Or.inl ⟨j,f⟩⟩,i⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp (un - 1) z1 sm s e;exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,Or.inr ⟨Nat.zero_lt_succ _,j,by simpa using f⟩⟩,i⟩
lemma Ol {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (q:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i0 bop uop goal nu_tot zs s)
  (p:∀ ys,ys.length=t->(∃ s' ⊆ av0,i0 bop uop goal nu_tot ys s')->¬ C1 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx <= nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   q6 bop uop un_pfx pfx s0 s ->
   i0 bop uop goal nu_sfx sfx s ->
   l8 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ zb;exact zb
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum f l n zb
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl <= nu_sfx ->
    p7 bop uop isU2 s z2 s_next ->
    i0 bop uop goal nu_tl sfx s_next ->
    D9 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    l8 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 i e
   have zd:D9 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Ns prev_rev.reverse un_pfx z1 s0 s (hp ▸ n)
     rcases Pc zj i zm with ⟨s',hs'sub,h⟩ | ⟨zp,sm,v,u⟩
     . have zc:l4 bop uop prev_rev.reverse.length u_prev av0 s' :=
        N1 (Nz hs0 k) hs'sub
       have m:i0 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨h,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,h,by simpa using e⟩⟩
       have zh:j1 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Y7 m
       have z:j1 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        z7 (Ai zc zh) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zk,za⟩:=Af z
       have zf:zs'.length < t:=by
        rw [<- f,hp] at l;simp only [List.length_append,List.length_cons,List.length_nil] at l;omega
       exact q zs' zf s_w zk za
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have o:i0 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:i0 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨u,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,u,by simpa using e⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨v,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,v,by simpa using h1⟩⟩
       have y:i0 bop uop goal nu_tot ys s0 :=
        Z2 (Nq k o) (by omega)
       have x:ys.length=t:=by
        rw [<- f,hp] at l;simp only [ys,List.length_append,List.length_cons,List.length_nil] at l ⊢;omega
       have zn:C1 ys full_zs:=by
        have zq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [<- f,hp];simp
        rw [zq];exact Oc prev_rev.reverse (Or.inl zp)
       exact p ys x ⟨s0,hs0,y⟩ zn
   have hreach':q6 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Pd n i;have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using f
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have j:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' l hreach' e;rw [hlast'] at j;exact ⟨zd,j⟩
  rcases zb with ⟨s_next,⟨i,e⟩ | ⟨zl,i,e⟩⟩
  . obtain ⟨ze,r⟩:=mk_step false nu_sfx s_next (by simp) i e;exact ⟨s_next,Or.inl ⟨ze,r⟩⟩
  . obtain ⟨ze,r⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) i e;exact ⟨s_next,Or.inr ⟨zl,ze,r⟩⟩
theorem Pg {k nu:ℕ} {av0:Finset ℕ} (h:j1 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length <= k/\∃ s ⊆ av0,l8 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,q,s0,hs0,m⟩:=Af h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i0 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,m⟩
 let t:=Nat.find l;have o:t <= k:=le_trans (Nat.find_min' l ⟨zs0,rfl,s0,hs0,m⟩) q;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i0 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i0 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min l r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,e,⟨s,hs,n⟩,i⟩ :=
  Po t (fun xs=>∃ s ⊆ av0,i0 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ o,s,hs,?_⟩;have p:=Ol hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
theorem Rm {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Sa {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem x0 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Rm L f c h1 h2
theorem j3 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Sa L f s c h1 h2
theorem a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Ro {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem G7 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Bf {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) :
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
lemma i1 (a b:ℕ):land a b=a&&&b:=rfl
lemma g7 (a b:ℕ):lor a b=a|||b:=rfl
lemma q8 (a b:ℕ):xor a b=a^^^b:=rfl
theorem d6 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b3 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma I1 (x l:ℕ):b3 x l=(x/64^l) % 64:=by
 unfold b3;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n1 (x:ℕ):b3 x 0=x % 64:=by rw [I1];simp
lemma n0 (x l:ℕ):b3 x (l+1)=b3 (x/64) l:=by
 rw [I1,I1,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma t8 (x y l:ℕ):b3 (x&&&y) l=b3 x l&&&b3 y l:=by
 unfold b3;apply ar;intro r;simp only [ap,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma p6 (x y l:ℕ):b3 (x|||y) l=b3 x l|||b3 y l:=by
 unfold b3;apply ar;intro r;simp only [ap,aq,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma N2:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b3 x l+b3 y l < 64) ->
  x+y < 64^L/\∀ l < L,b3 (x+y) l=b3 x l+b3 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64+y % 64 < 64:=by simpa [n1] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,b3 (x/64) l+b3 (y/64) l < 64:=fun l hl=>by
   simpa [n0] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [n1,n1,n1,i]
    | succ l=>rw [n0,n0,n0,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b3 y l <= b3 x l) ->
  x - y < 64^L/\∀ l < L,b3 (x - y) l=b3 x l - b3 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:y % 64 <= x % 64:=by simpa [n1] using j 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b3 (y/64) l <= b3 (x/64) l:=fun l hl=>by
   simpa [n0] using j (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e
  have hge_div:y/64 <= x/64:=by
   by_contra p
   have q:x/64 < y/64:=Nat.lt_of_not_le p
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b3 b l <= b3 a l)->b <= a:=by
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
def g0:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g0 L
def j9 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j9 K rest
lemma x2:∀ (L x:ℕ),x < 64^L ->
  (x&&&g0 L=g0 L<->∀ l < L,32 <= b3 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [g0]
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
  rw [f];unfold g0;have hm:(32+64*g0 L) % 64=32:=by omega
  have hd:(32+64*g0 L)/64=g0 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n1];exact h0
    | succ l=>rw [n0];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [n1] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [n0] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma H0 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K <= 30) (i:∀ p ∈ lanes,1 <= p.2/\p.2 <= 19+K) :
  j9 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b3 (j9 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j9;refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [n1];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [n0];have h:((32+K - p.2)+64*j9 K e)/64=j9 K e:=by omega
     rw [h];simpa [List.getD_cons_succ] using f l (Nat.lt_of_succ_lt_succ hl)
lemma r6 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Q3 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma I3 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Pt {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ov {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Pf {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Pu {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Pz {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma r3 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m3:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m3 n
lemma Ah (L:ℕ):m3 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m3;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma G4 (L l:ℕ) (hl:l < L):b3 (m3 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m3
  cases l with
  | zero=>rw [n1];omega
  | succ l =>
   rw [n0];have e:(1+64*m3 L)/64=m3 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Nr (L:ℕ):g0 L=32*m3 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold g0 m3;rw [ih];omega
lemma Ox (L:ℕ):shiftRight (g0 L) 5=m3 L:=by
 change (g0 L)>>>5=m3 L;rw [Nat.shiftRight_eq_div_pow,Nr];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma H8 (x y l:ℕ):b3 (x^^^y) l=b3 x l^^^b3 y l:=by
 unfold b3;apply ar;intro r;simp only [ap,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Aq {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Z9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b3 x l=b3 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64=y % 64:=by simpa [n1] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n0] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Qa {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Qh {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma O5 (a b:ℕ):a <= a|||b:=by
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
lemma O2 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply ar;intro r;simp only [aq,ap]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact O5 (a&&&b) a
lemma Aa (a b:ℕ):a&&&b <= b:=by
 rw [Nat.and_comm];exact O2 b a
end BitPacked
section MaskOps
def e4 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e8 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i6 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Bc (M a b:ℕ):e4 M a b=e4 M b a:=by
 simp [e4,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma q5 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply ar;intro r;simp only [ap]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma r4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply ar;intro r;simp only [ap,aq]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma E0 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [ap,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma x5 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [ap,aq] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Z7 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:i6 M' av (a&&&M')) (hb:i6 M' av (b&&&M'))
  (hz:z ∈ e4 M a b) :
  i6 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e4 M' a' b'):=by
 simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [q5] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,q5];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | e
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [r4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,x5 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [hb1,x5 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Z8 {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:i6 M' av (a&&&M')) (hz:z ∈ e8 M a) :
  i6 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ e8 M' a'):=by
 simp only [e8,Finset.mem_filter,Finset.mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;rw [E0 e];rcases ha with ha0 | ha1 | f
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def e7 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma r7 (M' w:ℕ):e7 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold e7;simp
theorem Y6 {M M' target:ℕ} (za:M'&&&M=M')
  (ze:target&&&M'≠0) (zd:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i0 (e4 M) (e8 M) target nu zs s ->
   (∀ w ∈ s,i6 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>e7 M' w=true)).card <= zs.length /\
    j1 (e4 M') (e8 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z1 o;change s={target} at z1;subst z1
  have zg:e7 M' target=false:=by
   cases h:e7 M' target
   . rfl
   . rcases (r7 M' target).mp h with h0 | h1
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
     intro k n;rw [r7] at k n ⊢;simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
     . rw [q5];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [r4];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:e7 M' a=true\/e7 M' b=true\/e7 M' z=true
    . have j:i6 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (r7 M' a).mp k with h0 | h1
         . simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q5,h0];left;simp
           . rw [r4,h0,Nat.zero_or];exact q
         . simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q5,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact q
           . rw [r4,h1,Nat.or_comm,x5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r7 M' b).mp n with h0 | h1
         . simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q5,h0];left;simp
           . rw [r4,h0,Nat.or_zero];exact l
         . simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q5,h1,Nat.and_assoc,Nat.and_self];exact l
           . rw [r4,h1,x5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r7 M' z).mp z0 with h0 | h1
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
      obtain ⟨k,n,z0⟩:=u;have hfa':e7 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':e7 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':e7 M' z=false:=Bool.eq_false_iff.mpr z0;simp only [hfa',hfb',hfz',ac,↓reduceIte,Nat.add_zero] at i hcard_s';rcases Z7 av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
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
     rw [zc,Bool.eq_iff_iff,r7,r7,E0 za];constructor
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
       rcases (r7 M' z).mp (p ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,i6 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,z7 hb' (by omega)⟩
    . rcases Z8 za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,i6 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,z7 hb' (by omega)⟩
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
def u5:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*u5 l
theorem P6 (l:List Bool) (i:ℕ):(u5 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [u5]
 | cons b l ih =>
  cases i with
  | zero=>simp only [u5,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only [u5];cases b
   . simp
   . simp;omega
lemma J1 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ah,beq_iff_eq];apply ar;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ag,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def q3 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def q2 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma Ur (pairs:List (ℕ×ℕ)) (w:ℕ):q3 pairs w=u5 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (q3 tl w))) (Nat.mul 2 (q3 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [J1,ih,List.map_cons,u5];cases w.testBit pq.1 <;> simp
lemma Uq (pairs:List (ℕ×ℕ)) (w:ℕ):q2 pairs w=u5 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (q2 tl w))) (Nat.mul 2 (q2 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [J1,ih,List.map_cons,u5];cases w.testBit pq.2 <;> simp
lemma Ao {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma p5 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q3 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Ur,P6,Ao]
lemma p4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q2 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Uq,P6,Ao]
lemma Sh (pairs:List (ℕ×ℕ)) (a b:ℕ):q3 pairs (a&&&b)=q3 pairs a&&&q3 pairs b:=by
 apply ar;intro r;rw [ap,p5,p5,p5]
 split_ifs <;> simp
lemma Ta (pairs:List (ℕ×ℕ)) (a b:ℕ):q3 pairs (a|||b)=q3 pairs a|||q3 pairs b:=by
 apply ar;intro r;rw [aq,p5,p5,p5]
 split_ifs <;> simp
lemma Sf (pairs:List (ℕ×ℕ)) (a b:ℕ):q2 pairs (a&&&b)=q2 pairs a&&&q2 pairs b:=by
 apply ar;intro r;rw [ap,p4,p4,p4]
 split_ifs <;> simp
lemma Sn (pairs:List (ℕ×ℕ)) (a b:ℕ):q2 pairs (a|||b)=q2 pairs a|||q2 pairs b:=by
 apply ar;intro r;rw [aq,p4,p4,p4]
 split_ifs <;> simp
lemma Si {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  q3 pairs (M^^^a)=(2^pairs.length - 1)^^^q3 pairs a:=by
 apply ar;intro r;rw [Nat.testBit_xor,au,p5,p5]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Sg {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  q2 pairs (M^^^a)=(2^pairs.length - 1)^^^q2 pairs a:=by
 apply ar;intro r;rw [Nat.testBit_xor,au,p4,p4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def E3 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def P8 (pq:ℕ×ℕ):Bool :=
 beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t1 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>P8 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!P8 (p,q)).map fun q=>(p,q))
lemma O1 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ t1 M target cells<->pq ∈ E3 M target cells:=by
 simp only [t1,E3,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:P8 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma P1 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ t1 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [O1] at e;simp only [E3,List.mem_flatMap,List.mem_map,List.mem_filter,af,Bool.not_eq_true'] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
end Encoding
structure F where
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
structure g9 where
 ls:ℕ
 pz:ℕ
 ws:List F
 deriving DecidableEq
inductive m2 where
 | nil:m2
 | cons:F->ℕ->m2->m2
inductive d8 where
 | nil:d8
 | cons:F->ℕ->ℕ->d8->d8
section FastEval
def e1 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def G3 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem a5 (n:ℕ) (f:ℕ->Bool):e1 n f=f n:=rfl
theorem y6 {α:Type} (n:ℕ) (f:ℕ->α):G3 n f=f n:=rfl
def b7 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem d4 (x y:Bool):b7 x y=(x||y):=by cases x <;> rfl
lemma f6 {c t:Bool} (h:Bool.rec (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g6 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def g8 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
    true (beq b ls))
   true (beq a ls))
  true (beq ls 0)
def y5 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
   true (beq a ls))
  true (beq ls 0)
theorem Sj (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):g8 ls a b s=true:=by
 unfold g8;simp only [d6];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Rv (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):y5 ls a s=true:=by
 unfold y5;simp only [d6];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m9 (ls a b s:ℕ):g8 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold g8;simp only [d6]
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
def e2 (d:Bool) (w:F):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b6 (d:Bool) (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e2 d w) ih) ws
theorem y2 (d:Bool):b6 d []=0:=rfl
theorem m4 (d:Bool) (w:F) (ws:List F):b6 d (w::ws)=(e2 d w)|||b6 d ws:=rfl
theorem x6 (d:Bool) (l1 l2:List F):b6 d (l1++l2)=b6 d l1|||b6 d l2:=by
 induction l1 with
 | nil=>simp [y2]
 | cons x xs ih=>simp [m4,ih,Nat.or_assoc]
theorem O7 (d:Bool) (l:List F):b6 d l.reverse=b6 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,x6,ih,m4,m4,y2,Nat.or_zero,Nat.or_comm]
theorem l3 (d:Bool) (ws:List F) (r:ℕ) :
  (b6 d ws).testBit r=ws.any (fun w=>(e2 d w).testBit r):=by
 induction ws with
 | nil=>simp [y2]
 | cons w ws ih=>simp [m4,ih]
def a9 (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a6 (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def C4 (d:Bool):List F->List ℕ
 | []=>[]
 | _::tl =>
  let e:=C4 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,h7::_=>lor (e2 d w2) h7::e
  | _,[]=>[0]
theorem Qp (d:Bool):∀ ws:List F,
  C4 d ws=match ws with | []=>[] | _::tl=>b6 d tl::C4 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold C4
   simp only [ih];rfl
theorem l7 (ws:List F):a9 ws=b6 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a9 ws)=lor w.s0 (b6 false ws);rw [ih]
theorem k0 (ws:List F):a6 ws=b6 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a6 ws)=lor w.s1 (b6 true ws);rw [ih]
def q1:List F->m2
 | []=>.nil
 | w::tl=>.cons w (a9 tl) (q1 tl)
def e3:List F->d8
 | []=>.nil
 | w::tl=>.cons w (a6 tl) (a9 tl) (e3 tl)
noncomputable def C0 (l:m2):List F :=
 m2.rec (motive:=fun _=>List F) [] (fun w _ _ ih=>w::ih) l
noncomputable def e5 (l:d8):List F :=
 d8.rec (motive:=fun _=>List F) [] (fun w _ _ _ ih=>w::ih) l
theorem O0 (ws:List F):C0 (q1 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::C0 (q1 tl)=w::tl;rw [ih]
theorem i4 (ws:List F):e5 (e3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::e5 (e3 tl)=w::tl;rw [ih]
def J0 (ws:List F) (k:ℕ->d8->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->ℕ->d8->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=lor w.s0 suf0;
    let nsuf1:=lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem Be (ws:List F) (k:ℕ->d8->Bool) :
  J0 ws k=k (a9 ws) (e3 ws):=by
 have go:∀ (l:List F) (k2:ℕ->ℕ->d8->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d8->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let nsuf0:=lor w.s0 suf0;
      let nsuf1:=lor w.s1 suf1;
       k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
    l k2=k2 (a9 l) (a6 l) (e3 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [a5];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def I9 (ws:List F) (k:ℕ->m2->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->m2->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem I4 (ws:List F):∀ k,I9 ws k=k (a9 ws) (q1 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change I9 tl _=_;rw [ih];simp only [a5];rfl
def f0:List F->ℕ
 | []=>0
 | w::tl=>w.s1|||f0 tl
def f7:List F->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f0 tl)|||f7 tl
lemma H7 (l1 l2:List F):f0 (l1++l2)=f0 l1|||f0 l2:=by
 induction l1 with
 | nil=>simp [f0]
 | cons w tl ih=>simp [f0,ih,Nat.or_assoc]
lemma P5 (l1 l2:List F):f7 (l1++l2)=(f0 l1&&&f0 l2)|||f7 l1|||f7 l2:=by
 induction l1 with
 | nil=>simp [f0,f7]
 | cons w tl ih =>
  simp only [List.cons_append,f7,f0,H7,ih];apply ar;intro r;simp only [aq,ap]
  cases w.s1.testBit r <;> cases (f0 tl).testBit r <;> cases (f0 l2).testBit r <;> cases (f7 tl).testBit r <;> cases (f7 l2).testBit r <;> rfl
lemma P2 (l:List F):f0 l.reverse=f0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,H7,ih];simp [f0,Nat.or_comm]
lemma Aw (l:List F):f7 l.reverse=f7 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,P5,P2,ih];simp only [f0,f7,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Ax (ws:List F) (r:ℕ) :
  (f0 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f0]
 | cons w tl ih=>simp [f0,ih]
lemma G8 (ws:List F) (r:ℕ) :
  (f7 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f7,aq,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases List.mem_cons.mp f with rfl | hw1' <;> rcases List.mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f0 tl).testBit r=true:=by
     rw [Ax,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f0 tl).testBit r=true:=by
     rw [Ax,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v8 (ws:List F) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma z8 (ws:List F):∀ s d k,
  v8 ws s d k=k (s|||f0 ws) (d|||(s&&&f0 ws)|||f7 ws):=by
 induction ws with
 | nil=>intro s d k;simp [v8,f0,f7]
 | cons w tl ih =>
  intro s d k;change v8 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f0,g7,Nat.or_assoc]
  . simp only [f0,f7,g7,i1];apply ar;intro r;simp only [aq,ap]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f0 tl).testBit r <;> cases (f7 tl).testBit r <;> rfl
noncomputable def P7 (ws:d8) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 d8.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma Av (ws:d8):∀ s d k,P7 ws s d k=v8 (e5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def C3 (once:ℕ) (w:F):Bool :=
 beq (land once w.s0) 0||beq (land once w.a0) 0
def w3 (once:ℕ) (w:F):ℕ :=
 if beq (land once w.s0) 0 then
  (if beq (land once w.a0) 0 then w.s1 else w.a0)
 else w.s0
def m5 (once:ℕ):List F->ℕ
 | []=>0
 | w::tl=>w3 once w|||m5 once tl
lemma O3 (once:ℕ) (l1 l2:List F) :
  m5 once (l1++l2)=m5 once l1|||m5 once l2:=by
 induction l1 with
 | nil=>simp [m5]
 | cons w tl ih=>simp [m5,ih,Nat.or_assoc]
lemma Ae (once:ℕ) (l:List F):m5 once l.reverse=m5 once l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,O3,ih];simp [m5,Nat.or_comm]
lemma Pj (once:ℕ) (ws:List F) (r:ℕ) :
  (m5 once ws).testBit r=ws.any (fun w=>(w3 once w).testBit r):=by
 induction ws with
 | nil=>simp [m5]
 | cons w tl ih=>simp [m5,ih]
def p9 (once:ℕ) (ws:List F) (cov:ℕ) (k:ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma P3 (once:ℕ) (ws:List F):∀ cov k,
  p9 once ws cov k=(ws.all (C3 once)&&k (cov|||m5 once ws)):=by
 induction ws with
 | nil=>intro cov k;simp [p9,m5]
 | cons w tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (p9 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (p9 once tl (lor cov w.a0) k) (p9 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [d6,ih,List.all_cons,C3,w3,m5,g7,Nat.or_assoc]
  cases beq (land once w.s0) 0 <;> cases beq (land once w.a0) 0 <;> simp
noncomputable def y1 (once:ℕ) (ws:d8) (cov:ℕ) (k:ℕ->Bool):Bool :=
 d8.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma Au (once:ℕ) (ws:d8):∀ cov k,y1 once ws cov k=p9 once (e5 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (y1 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (y1 once tl (lor cov w.a0) k) (y1 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [ih];rfl
def q0 (m60:ℕ) (ws:List F):Bool :=
 v8 ws 0 0 fun _ d =>
  let once:=xor m60 d;
   p9 once ws 0 fun cov=>beq cov m60
lemma P4 (m60:ℕ) (ws:List F) :
  q0 m60 ws=(ws.all (C3 (m60^^^f7 ws))&&beq (m5 (m60^^^f7 ws) ws) m60):=by
 unfold q0;rw [z8,P3];simp [q8]
noncomputable def B4 (m60 zs0 zs1 za0:ℕ) (e:F) (h i:List F) (f:d8):Bool :=
 v8 h (lor zs1 e.s1) (land zs1 e.s1) fun s1 d1 =>
 v8 i s1 d1 fun h7 d2 =>
 P7 f h7 d2 fun _ d3 =>
 let once:=xor m60 d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (p9 once h (lor cov0 e.s0) fun c1 =>
      p9 once i c1 fun c2 =>
      y1 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (Bool.rec (motive:=fun _=>Bool)
     (p9 once h (lor cov0 e.a0) fun c1 =>
      p9 once i c1 fun c2 =>
      y1 once f c2 fun c3=>beq c3 m60)
     (p9 once h (lor cov0 e.s1) fun c1 =>
      p9 once i c1 fun c2 =>
      y1 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
   (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
   (beq (land once zs0) 0)
noncomputable def H3 (m60 zs0 zs1 za0:ℕ) (f h:List F) (e:d8):Bool :=
 v8 f zs1 0 fun s1 d1 =>
 v8 h s1 d1 fun h7 d2 =>
 P7 e h7 d2 fun _ d3 =>
  let once:=xor m60 d3;
   let go (cov0:ℕ):Bool :=
    p9 once f cov0 fun c1 =>
    p9 once h c1 fun c2 =>
    y1 once e c2 fun c3=>beq c3 m60
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
    (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
    (beq (land once zs0) 0)
def v0 (m60 e zs0 za0 ks0 ka0:ℕ):Bool :=
 let M6:=lor e zs0;
  b7 (beq (lor M6 ks0) m60)
  (b7 (beq (lor M6 ka0) m60)
   (let o1:=lor e za0;
    b7 (beq (lor o1 ks0) m60)
      (beq (lor o1 ka0) m60)))
def g2 (f h e:List F):List F:=f.reverse++(h.reverse++e)
lemma x1 (m60:ℕ) (nw e:F) (h i:List F) (f:d8) :
  B4 m60 nw.s0 nw.s1 nw.a0 e h i f =
   q0 m60 (nw::e::g2 h i (e5 f)):=by
 unfold B4;rw [z8,z8,Av,z8,P4]
 have j :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f0 h)|||f7 h) |||
    ((lor nw.s1 e.s1|||f0 h)&&&f0 i)|||f7 i) |||
    (((lor nw.s1 e.s1|||f0 h)|||f0 i)&&&f0 (e5 f))|||f7 (e5 f))) =
   f7 (nw::e::g2 h i (e5 f)):=by
  simp only [g2,f7,f0,P5,H7,Aw,P2,i1,g7];apply ar;intro r;simp only [aq,ap]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f0 h).testBit r <;>
  cases (f7 h).testBit r <;> cases (f0 i).testBit r <;> cases (f7 i).testBit r <;>
  cases (f0 (e5 f)).testBit r <;> cases (f7 (e5 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f7 (nw::e::g2 h i (e5 f)) from congrArg (m60^^^·) j]
 set once:=m60^^^f7 (nw::e::g2 h i (e5 f))
 simp only [d6,Au,P3,g2,List.all_cons,List.all_append,List.all_reverse,
  C3,w3,m5,O3,Ae,g7,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [Nat.or_assoc]
lemma G9 (m60:ℕ) (nw:F) (f h:List F) (e:d8) :
  H3 m60 nw.s0 nw.s1 nw.a0 f h e =
   q0 m60 (nw::g2 f h (e5 e)):=by
 unfold H3;rw [z8,z8,Av,z8,P4]
 have i :
   ((((0|||(nw.s1&&&f0 f)|||f7 f) |||
    ((nw.s1|||f0 f)&&&f0 h)|||f7 h) |||
    (((nw.s1|||f0 f)|||f0 h)&&&f0 (e5 e))|||f7 (e5 e))) =
   f7 (nw::g2 f h (e5 e)):=by
  simp only [g2,f7,f0,P5,H7,Aw,P2,i1,g7];apply ar;intro r;simp only [aq,ap,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f0 f).testBit r <;> cases (f7 f).testBit r <;>
  cases (f0 h).testBit r <;> cases (f7 h).testBit r <;>
  cases (f0 (e5 e)).testBit r <;> cases (f7 (e5 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f7 (nw::g2 f h (e5 e)) from congrArg (m60^^^·) i]
 set once:=m60^^^f7 (nw::g2 f h (e5 e))
 simp only [d6,Au,P3,g2,List.all_cons,List.all_append,List.all_reverse,
  C3,w3,m5,O3,Ae,g7,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
def A5 (z:ℕ) (ws:List F):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (beq z x.tt))
  ws
theorem Tb (z:ℕ) (ws:List F):A5 z ws=(ws.map F.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (A5 z xs) true (beq z x.tt)=_;rw [d6,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def r5 (e z:ℕ) (ws:List F):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (A5 z ws))
   false (beq z e))
  false (beq z 0)
def j4 (z:ℕ) (ws:List F):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (A5 z ws))
  false (beq z 0)
def j5 (e z:ℕ) (ws:List F):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (A5 z ws))
  false (beq z e)
theorem Ap {e z:ℕ} {ws:List F} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map F.tt) :
  r5 e z ws=true:=by
 unfold r5;simp only [d6,Tb]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map F.tt).contains z=false:=by
  cases h:(ws.map F.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,ac,↓reduceIte]
theorem Oa {e z:ℕ} {ws:List F} (h:r5 e z ws=true) :
  j4 z ws=true:=by
 unfold r5 at h;unfold j4;simp only [d6] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:A5 z ws <;> simp_all
theorem Oh {e z:ℕ} {ws:List F} (h:r5 e z ws=true) :
  j5 e z ws=true:=by
 unfold r5 at h;unfold j5;simp only [d6] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:A5 z ws <;> simp_all
def d7 (xs acc:List F) (k:List F->Bool):Bool :=
 List.rec (motive:=fun _=>List F->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem j2 (xs:List F):∀ acc k,d7 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change d7 xs (x::acc) k=_;rw [ih];simp
def t0 (target:ℕ) (ws:List F):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Ba (target:ℕ) (ws:List F):t0 target ws=(ws.map F.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [t0];rfl
  | cons _ _=>simp [t0]
def t4 (nb:Bool) (target e:ℕ) (ws:List F):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (b7 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b7 (beq (land a.tt b.tt) target) (beq (lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def w4 (nb:Bool) (f target e:ℕ) (ws:List F):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (b7 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (let ab:=land a.tt b.tt;
     let aob:=lor a.tt b.tt;
      b7 (beq a.tt target)
      (b7 (beq b.tt target)
      (b7 (beq ab target)
      (b7 (beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (b7 (beq ab e)
        (b7 (beq aob e)
         (let na:=xor f a.tt;
         let nbw:=xor f b.tt;
          b7 (beq (land na b.tt) target)
          (b7 (beq (lor na b.tt) target)
          (b7 (beq (land a.tt nbw) target)
             (beq (lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (let ab:=land a.tt b.tt;
      let aob:=lor a.tt b.tt;
       b7 (beq a.tt target)
       (b7 (beq b.tt target)
       (b7 (beq c.tt target)
       (b7 (beq (land ab c.tt) target)
       (b7 (beq (lor aob c.tt) target)
       (b7 (beq (lor ab c.tt) target)
       (b7 (beq (land aob c.tt) target)
       (b7 (beq (lor (land a.tt c.tt) b.tt) target)
       (b7 (beq (land (lor a.tt c.tt) b.tt) target)
       (b7 (beq (lor (land b.tt c.tt) a.tt) target)
         (beq (land (lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def f8 (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem u4 (ws:List F):f8 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change f8 _+1=_+1;rw [ih]
def g4 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:F) (k:F->Bool):Bool :=
 let x:=lor a.a b.a;
 let y:=land a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def g5 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:F) (k:F->Bool):Bool :=
 let x:=land a.a b.a;
 let y:=lor a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def A0 (k m60 e i ls pz:ℕ) (allowKeep:Bool) (h:ℕ->ℕ->List F->Bool) (ws:List F) :
  List F->List F->Bool :=
 fun rem f =>
  List.rec (motive:=fun _=>List F->Bool) (fun _=>false)
   (fun a j ih f =>
    b7
     (Bool.rec (motive:=fun _=>Bool) false
      (let tt:=xor k a.tt;
       Bool.rec (motive:=fun _=>Bool) false
        (let pz0:=Nat.sub pz a.c;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (let baseZ0:=lor (lor (a9 f) (a9 j)) a.a0;
            let zlo:=xor m60 a.lo;
            let zhi:=xor m60 a.hi;
             d7 f j fun r =>
              let nw:F:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              b7
               (Bool.rec (motive:=fun _=>Bool) false (h tt pz0 (nw::r)) (beq baseZ0 m60))
               (Bool.rec (motive:=fun _=>Bool) false
                (let pza:=Nat.sub pz0 a.c;
                 Bool.rec (motive:=fun _=>Bool) false
                  (Bool.rec (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (beq (lor baseZ0 a.s0) m60))
                  (beq (land pza e) e))
                allowKeep))
           (r5 k tt ws))
          (beq (land pz0 e) e))
        (y5 ls a.tt tt))
      (beq (lor i a.s1) m60))
     (ih (a::f)))
   rem f
noncomputable def D8 (m60 f e pz:ℕ) (i:ℕ->ℕ->List F->Bool) (ws:List F)
  (a b:F) (pm0 suf0:ℕ) (j k:List F) (h:m2) (tt:ℕ):Bool :=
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
         d7 k (C0 h) fun m=>d7 j m fun r=>i tt pz0 (nw::r))
       (j4 tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def E1 (j m60 f e pz:ℕ) (i:ℕ->ℕ->List F->Bool) (ws:List F)
  (a b:F) (pm0 suf0:ℕ) (k l:List F) (h:m2) (tt:ℕ):Bool :=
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
         d7 l (C0 h) fun m=>d7 k m fun r=>i tt pz0 (nw::r))
       (j5 j tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def E2 (m m60 h e ls pz:ℕ) (j:ℕ->ℕ->List F->Bool) (ws:List F)
  (rem:m2) (f:List F) (pre0:ℕ):Bool :=
 m2.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
  (fun a _ l ih f pre0 =>
   b7
    (m2.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 i ih2 k pm0 =>
      b7 (let tt:=land a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (D8 m60 h e pz j ws a b pm0 suf0 f k i tt) (g8 ls a.tt b.tt tt))
      (b7 (let tt:=lor a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (E1 m m60 h e pz j ws a b pm0 suf0 f k i tt) (g8 ls a.tt b.tt tt))
       (ih2 (b::k) (lor pm0 b.s0))))
     l [] pre0)
    (ih (a::f) (lor pre0 a.s0)))
  rem f pre0
noncomputable def B8 (q m60 e f j sz pz:ℕ) (i:ℕ->ℕ->List F->Bool) (ws:List F)
  (n:Bool) (a b:F) (pm0 suf0:ℕ) (o p:List F) (l:m2) (tt pz0 zlo zhi:ℕ):Bool :=
 let zs1:=xor zlo zhi;
 let zs0:=land zlo zs1;
 let h:=lor (lor pm0 suf0) zs0;
  let mkC (k:F->List F->Bool):Bool :=
   Bool.rec (motive:=fun _=>Bool) false
    (let za0:=xor zs1 zs0;
     Bool.rec (motive:=fun _=>Bool)
      (g4 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d7 p (C0 l) fun m=>d7 o m fun r=>k nw r)
      (g5 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d7 p (C0 l) fun m=>d7 o m fun r=>k nw r)
      n)
    (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) n)
  b7 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq h m60))
  (b7
   (Bool.rec (motive:=fun _=>Bool) false
    (let pza:=Nat.sub pz0 a.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
    (beq (lor h a.s0) m60))
  (b7
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzb:=Nat.sub pz0 b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
    (beq (lor h b.s0) m60))
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzab (nw::a::b::r)) (beq (land pzab e) e))
    (ble (Nat.succ sz) j))))
noncomputable def H9 (l m60 e f h sz ls pz:ℕ) (k:ℕ->ℕ->List F->Bool) (ws:List F)
  (rem:m2) (i:List F) (pre0:ℕ):Bool :=
 m2.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
  (fun a _ n ih i pre0 =>
   b7
    (m2.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 j ih2 m pm0 =>
      b7
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
            B8 l m60 e f h sz pz k ws false a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g8 ls a.tt b.tt tt))
      (b7
       (let tt:=lor a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
            B8 l m60 e f h sz pz k ws true a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g8 ls a.tt b.tt tt))
       (ih2 (b::m) (lor pm0 b.s0))))
     n [] pre0)
    (ih (a::i) (lor pre0 a.s0)))
  rem i pre0
noncomputable def z9 (ls:ℕ)
  (j k:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d8->ℕ->Bool)
  (l2:d8):Bool :=
 let inFree (a:F) (e:List F) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b7 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
    (b7 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:F) (e:List F) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b7
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      (b7 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
         (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt))
      (beq b.tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGt (a:F) (e:List F) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b7
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
       false (ble b.tt ls))
      (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
      (beq b.tt ls))
    (b7 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLtNE (a:F) (e:List F) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b7
     (let tt:=lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:F) (e:List F) (rem:d8) (pre1 pre0:ℕ):Bool :=
  d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b7
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      false (ble b.tt ls))
    (b7 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 Bool.rec (motive:=fun _=>Bool)
  (d8.rec (motive:=fun _=>Bool) false
   (fun a _ _ i _ =>
    Bool.rec (motive:=fun _=>Bool)
     (d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ i ih e pre1 pre0 =>
       b7
        (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a e i pre1 pre0) (inLt a e i pre1 pre0) (ble a.tt ls))
         (inFree a e i pre1 pre0)
         (beq a.tt ls))
        (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
      l2 [] 0 0)
     (b7 (inFree a [] i 0 0)
      (d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ l ih e pre1 pre0 =>
        b7
         (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 e l pre1 pre0) (inLtNE a2 e l pre1 pre0) (ble a2.tt ls))
         (ih (a2::e) (lor pre1 a2.s1) (lor pre0 a2.s0)))
       i [a] a.s1 a.s0))
     (beq a.tt ls))
   l2)
  (d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ i ih e pre1 pre0 =>
    b7 (inFree a e i pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def F0 (q m60 h e p ls pz:ℕ) (k:ℕ->ℕ->List F->Bool) (ws:List F) (l2:d8):Bool :=
 let bOneG (l:Bool) (a b:F) (pm1 suf1:ℕ) (i j:List F) (f:d8) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let n:=lor pm1 suf1;
  let o:=lor n zs1;
   b7
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (let zs0:=land zlo zs1;
       let za0:=xor zs1 zs0;
        Bool.rec (motive:=fun _=>Bool)
         (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d7 j (e5 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
         (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d7 j (e5 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
         l)
      (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
     (beq o m60))
   (b7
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
              d7 j (e5 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
             (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e5 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
           (B4 m60 zs0 zs1 za0 a i j f))
          (v0 m60 n zs0 za0 a.s0 a.a0))
       (beq (land pza h) h))
     (beq (lor o a.s1) m60))
   (b7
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
              d7 j (e5 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
             (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d7 j (e5 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
           (B4 m60 zs0 zs1 za0 b i j f))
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
             d7 j (e5 f) fun m=>d7 i m fun r=>k tt pzab (nw::a::b::r))
            (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d7 j (e5 f) fun m=>d7 i m fun r=>k tt pzab (nw::a::b::r))
            l)
          (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
         (beq (land pzab h) h))
       (beq (lor p zs0) m60))
     (beq (lor p zs1) m60))))
 let s (a b:F) (pm1 suf1 _ _:ℕ) (i j:List F) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;
     let zhi:=land a.hi b.hi;
      bOneG false a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let t (a b:F) (pm1 suf1 _ _:ℕ) (i j:List F) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;
     let zhi:=lor a.hi b.hi;
      bOneG true a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 z9 ls s t l2
noncomputable def E9 (o m60 h e ls pz:ℕ) (k:ℕ->ℕ->List F->Bool) (ws:List F) (l2:d8):Bool :=
 let bOneG (l:Bool) (a b:F) (pm1 suf1 pm0 suf0:ℕ) (i j:List F) (f:d8) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let zs0:=land zlo zs1;
  let base0:=lor (lor pm0 suf0) zs0;
   b7
    (let n:=lor pm1 suf1;
     Bool.rec (motive:=fun _=>Bool) false
      (let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool)
           (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d7 j (e5 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
           (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d7 j (e5 f) fun m=>d7 i m fun r=>k tt pz0 (nw::r))
           l)
          (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) l))
         (H3 m60 zs0 zs1 za0 i j f))
        (b7 (beq (lor n zs0) m60) (beq (lor n za0) m60)))
      (beq (lor n zs1) m60))
   (b7
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e5 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
          (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e5 f) fun m=>d7 i m fun r=>k tt pza (nw::a::r))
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
          (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e5 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
          (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d7 j (e5 f) fun m=>d7 i m fun r=>k tt pzb (nw::b::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) l))
       (beq (land pzb h) h))
     (beq (lor base0 b.s0) m60)))
 let p (a b:F) (pm1 suf1 pm0 suf0:ℕ) (i j:List F) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let q (a b:F) (pm1 suf1 pm0 suf0:ℕ) (i j:List F) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 z9 ls p q l2
noncomputable def F1 (s m60 e h ls pz:ℕ) (chkS4:Bool) (i:ℕ->ℕ->List F->Bool) (ws:List F) (l2:d8):Bool :=
 let bOneG (o:Bool) (a b:F) (pm1 suf1:ℕ) (l n:List F) (f:d8) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let j:=lor (lor pm1 suf1) zs1;
   let mkC (k:F->List F->Bool):Bool :=
    Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool)
        (g4 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 n (e5 f) fun m=>d7 l m fun r=>k nw r)
        (g5 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d7 n (e5 f) fun m=>d7 l m fun r=>k nw r)
        o)
     (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 s tt ws) o)
   b7 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq j m60))
   (b7
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
     (beq (lor j a.s1) m60))
   (b7
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
     (beq (lor j b.s1) m60))
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false
      (mkC fun nw r =>
       Bool.rec (motive:=fun _=>Bool)
        (i tt pzab (nw::a::b::r))
        (Bool.rec (motive:=fun _=>Bool) false (i tt pzab (nw::a::b::r)) (q0 m60 (nw::a::b::r)))
        chkS4)
      (beq (land pzab e) e))))
 let p (a b:F) (pm1 suf1 _ _:ℕ) (l n:List F) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let q (a b:F) (pm1 suf1 _ _:ℕ) (l n:List F) (f:d8) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 z9 ls p q l2
noncomputable def I2 (k target m60 i f nk:ℕ)
  (h:ℕ->ℕ->List F->Bool) (ls pz:ℕ) (ws:List F):Bool :=
 let sz:=f8 ws;
  let e:=Nat.succ nk;
   b7 (t0 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (I9 ws fun j l0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool)
        (H9 k m60 i f e sz ls pz h ws l0 [] 0)
        (E2 k m60 i f ls pz h ws l0 [] 0)
        (beq sz (Nat.succ e)))
       (beq j m60))
     (ble sz (Nat.succ e)))
noncomputable def I5 (j target m60 i h nk:ℕ)
  (k next1:ℕ->ℕ->List F->Bool) (ls pz:ℕ) (ws:List F):Bool :=
 let sz:=f8 ws;
  let f:=Nat.succ nk;
   b7 (t0 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (J0 ws fun e l2 =>
         b7 (F1 j m60 i h ls pz (beq (Nat.succ (Nat.succ sz)) f) next1 ws l2)
           (A0 j m60 i e ls pz true k ws ws []))
        (J0 ws fun e l2 =>
         b7 (F0 j m60 i h e ls pz next1 ws l2)
           (A0 j m60 i e ls pz true k ws ws []))
        (beq (Nat.succ sz) f))
       (J0 ws fun e l2 =>
        b7 (E9 j m60 i h ls pz next1 ws l2)
          (A0 j m60 i e ls pz false k ws ws []))
       (beq sz f))
      (I9 ws fun e l0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (E2 j m60 i h ls pz k ws l0 [] 0)
        (beq e m60))
      (beq sz (Nat.succ f)))
     (ble sz (Nat.succ f)))
noncomputable def u0 (i target f m60 h:ℕ) :
  ℕ->(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool) :=
 let e:=shiftRight h 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool))
   (fun _ _ ws=>t0 target ws,fun _ _ ws=>t0 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool))
     (fun _ _ ws=>t4 false target f ws,fun _ _ ws=>t4 true target f ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool))
       (fun _ _ ws=>w4 false i target f ws,fun _ _ ws=>w4 true i target f ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool))
         (fun ih0 ih1 =>
          (I2 i target m60 h e (Nat.succ (Nat.succ k2)) ih0,
           I5 i target m60 h e (Nat.succ (Nat.succ k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i5 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List F):Bool :=
 if nb then (u0 h target e m60 f k).2 ls pz ws
 else (u0 h target e m60 f k).1 ls pz ws
theorem H1 (f target h m60 e k:ℕ) :
  u0 f target h m60 e (k+3) =
   (I2 f target m60 e (shiftRight e 5) (k+2)
    (u0 f target h m60 e (k+2)).1,
    I5 f target m60 e (shiftRight e 5) (k+2)
    (u0 f target h m60 e (k+2)).1
    (u0 f target h m60 e (k+2)).2):=by
 rfl
def y4 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List F):List g9 :=
 if chkT then (if beq (b6 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if q0 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def i7 (l m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List F)
  (a b:F) (sa sb pmCut:ℕ) (r k:List F) (h:Bool):List g9 :=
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
 let nw:F:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=lor pmCut (b6 d k)
 let i:=lor other (if d then zs1 else zs0)
 (if ble (Nat.sub sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other zs0) m60||beq (lor other za0) m60))
  then y4 m60 false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (Nat.succ sz) e)||v0 m60 other zs0 za0 a.s0 a.a0)
  then y4 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (Nat.succ sz) e)||v0 m60 other zs0 za0 b.s0 b.a0)
  then y4 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if ble (Nat.succ sz) e&&beq (land pzab f) f
  then y4 m60 (d&&beq (Nat.succ sz) e) (d&&beq (Nat.succ (Nat.succ sz)) e) tt pzab (nw::a::b::r) else [])
def j0 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List F) (a:F) (sa:ℕ) (j:List F) :
  List F->List F->ℕ->List g9
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=e2 d b
  let r:=g2 j k h
  i7 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  i7 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  j0 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def h9 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List F):List F->List F->ℕ->List g9
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=e2 d a
  j0 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  h9 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def B7 (i m60 e:ℕ) (f sz ls pz:ℕ) (ws:List F) (a:F) (h:ℕ) (r j:List F):List g9 :=
 let tt:=xor i a.tt
 if !y5 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !beq (land pz0 e) e then [] else
 if !r5 i tt ws then [] else
 let zlo:=xor m60 a.lo
 let zhi:=xor m60 a.hi
 let nw:F:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (b6 false j)) a.a0
 (if ble sz f&&beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble (Nat.succ sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def t5 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List F):List F->List F->ℕ->List g9
 | [],_,_=>[]
 | a::post,j,e =>
  B7 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  t5 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def m1 (h m60 f nk:ℕ) (p:Bool×g9):List (Bool×g9) :=
 let sz:=f8 p.2.ws
 let e:=Nat.succ nk
 if !p.1||beq sz (Nat.succ e) then
  if beq (b6 false p.2.ws) m60 then
   (h9 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (h9 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (t5 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j7 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma j8 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List F) (f:g9->Bool) :
  (y4 m60 chkT chkS ls pz c).any f =
   if chkT then (beq (b6 false c) m60&&f ⟨ls,pz,c⟩)
   else if chkS then (q0 m60 c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold y4;cases chkT <;> cases chkS <;> cases beq (b6 false c) m60 <;> cases q0 m60 c <;> simp
lemma G6 (nw a b:F) (f h e:List F) :
  b6 false (nw::a::b::g2 f h e) =
   lor (a9 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g2,l7,m4,x6,O7,e2,d6,g7];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (b6 false f).testBit r <;> cases (b6 false h).testBit r <;> cases (b6 false e).testBit r <;> rfl
lemma x3 (nw a:F) (f h e:List F) :
  b6 false (nw::a::g2 f h e) =
   lor (lor (lor (lor (a9 f) (a9 h)) (a9 e)) nw.s0) a.s0:=by
 simp only [g2,l7,m4,x6,O7,e2,d6,g7];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (b6 false f).testBit r <;> cases (b6 false h).testBit r <;> cases (b6 false e).testBit r <;> rfl
theorem Pe (p m60 f e ls pz:ℕ) (m:ℕ->ℕ->List F->Bool)
  (ws:List F) (a b:F) (pm0:ℕ) (n o i:List F) :
  (Bool.rec (motive:=fun _=>Bool) false
   (D8 m60 f (shiftRight f 5) pz m ws a b pm0 (a9 i) n o (q1 i) (land a.tt b.tt))
   (g8 ls a.tt b.tt (land a.tt b.tt))) =
  (i7 p m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g2 n o i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold D8 g4 i7 g2;simp only [a5,d6,j2,O0,l7,j8,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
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
       cases beq (lor (lor pm0 (b6 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
theorem Pl (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List F->Bool)
  (ws:List F) (a b:F) (pm0:ℕ) (o p i:List F) :
  (Bool.rec (motive:=fun _=>Bool) false
   (E1 m m60 f (shiftRight f 5) pz n ws a b pm0 (a9 i) o p (q1 i) (lor a.tt b.tt))
   (g8 ls a.tt b.tt (lor a.tt b.tt))) =
  (i7 m m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g2 o p i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold E1 g5 i7 g2;simp only [a5,d6,j2,O0,l7,j8,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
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
       cases beq (lor (lor pm0 (b6 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
theorem H2 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List F->Bool) (ws:List F) :
  ∀ rem i pre0,
   E2 k m60 e (shiftRight e 5) ls pz h ws (q1 rem) i pre0 =
    (h9 k m60 e false f (Nat.succ f) ls pz ws rem i pre0).any (fun s=>h s.ls s.pz s.ws):=by
 have m:∀ a i rem l pm0,
   m2.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 j ih2 l pm0 =>
     b7 (e1 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (D8 m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (g8 ls a.tt b.tt tt))
     (b7 (e1 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (E1 k m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (g8 ls a.tt b.tt tt))
      (ih2 (b::l) (lor pm0 b.s0))))
    (q1 rem) l pm0 =
   (j0 k m60 e false f (Nat.succ f) ls pz ws a a.s0 i rem l pm0).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i rem;induction rem with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro l pm0
   change b7 (e1 (land a.tt b.tt) fun tt=>Bool.rec false (D8 m60 e (shiftRight e 5) pz h ws a b pm0 (a9 j) i l (q1 j) tt) (g8 ls a.tt b.tt tt))
    (b7 (e1 (lor a.tt b.tt) fun tt=>Bool.rec false (E1 k m60 e (shiftRight e 5) pz h ws a b pm0 (a9 j) i l (q1 j) tt) (g8 ls a.tt b.tt tt))
     _)=_
   rw [d4,d4,ih];simp only [j0,e2,ao];rw [Bool.or_assoc];congr 1
   . rw [a5];simpa only [g2,List.append_assoc] using Pe k m60 e f ls pz h ws a b pm0 i l j
   . congr 1;rw [a5];simpa only [g2,List.append_assoc] using Pl k m60 e f ls pz h ws a b pm0 i l j
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro i pre0
  conv_lhs=>unfold E2
  change b7 _ (E2 k m60 e (shiftRight e 5) ls pz h ws (q1 n) (a::i) (lor pre0 a.s0))=_;rw [d4,ih];simp only [h9,e2,ao];congr 1;exact m a i n [] pre0
theorem An (j m60 e f sz ls pz:ℕ) (m:ℕ->ℕ->List F->Bool) (ws:List F)
  (r:sz <= f) :
  ∀ rem k pre0,
   H9 j m60 e (shiftRight e 5) f sz ls pz m ws (q1 rem) k pre0 =
    (h9 j m60 e false f sz ls pz ws rem k pre0).any (fun s=>m s.ls s.pz s.ws):=by
 have q:ble (Nat.sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1 <= f;omega);have p:ble sz f=true:=Nat.ble_eq.mpr r
 have o:∀ (i:Bool) (a b:F) (pm0:ℕ) (k l h:List F),
   (Bool.rec (motive:=fun _=>Bool) false
    (e1 (Nat.sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (e1 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       e1 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        B8 j m60 e (shiftRight e 5) f sz pz m ws i a b pm0 (a9 h) k l (q1 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (g8 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (i7 j m60 e false f sz ls pz ws a b a.s0 b.s0 pm0 (g2 k l h) h i).any (fun s=>m s.ls s.pz s.ws):=by
  intro i a b pm0 k l h;unfold B8 g4 g5 i7 g2
  simp only [a5,d6,j2,d4,O0,l7,q,p,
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
  conv_lhs=>unfold H9
  change b7 _ (H9 j m60 e (shiftRight e 5) f sz ls pz m ws (q1 n) (a::k) (lor pre0 a.s0))=_;rw [d4,ih];simp only [h9,e2,ao];congr 1;clear ih
  have t:∀ rem2 l pm0,
    m2.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 l pm0 =>
      b7
       (e1 (land a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (e1 (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (e1 (land a.lo b.lo) fun zlo=>e1 (land a.hi b.hi) fun zhi =>
            B8 j m60 e (shiftRight e 5) f sz pz m ws false a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g8 ls a.tt b.tt tt))
      (b7
       (e1 (lor a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (e1 (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (e1 (lor a.lo b.lo) fun zlo=>e1 (lor a.hi b.hi) fun zhi =>
            B8 j m60 e (shiftRight e 5) f sz pz m ws true a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g8 ls a.tt b.tt tt))
       (ih2 (b::l) (lor pm0 b.s0))))
     (q1 rem2) l pm0 =
    (j0 j m60 e false f sz ls pz ws a a.s0 k rem2 l pm0).any (fun s=>m s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro l pm0;change b7 (e1 (land a.tt b.tt) _) (b7 (e1 (lor a.tt b.tt) _) _)=_;rw [d4,d4,ih2];simp only [j0,e2,ao,List.append_assoc];congr 1
    . rw [a5];have hF:=o false a b pm0 k l h;simp only [ac,↓reduceIte,g2,List.append_assoc] at hF;exact hF
    . congr 1;rw [a5];have hT:=o true a b pm0 k l h;simp only [ac,↓reduceIte,g2,List.append_assoc] at hT;exact hT
  exact t n [] pre0
theorem P0 (j m60 e k f sz ls pz:ℕ) (allowKeep:Bool)
  (l:ℕ->ℕ->List F->Bool) (ws:List F)
  (r:sz <= f) (t:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem i,
   A0 j m60 e k ls pz allowKeep l ws rem i=true ->
    (t5 j m60 e f sz ls pz ws rem i (a9 i)).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have o:ble sz f=true:=Nat.ble_eq.mpr r;intro rem;induction rem with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro i h;change b7 _ (A0 j m60 e k ls pz allowKeep l ws m (a::i))=true at h;rw [d4,ad] at h;simp only [t5,ao,ad];rcases h with h1 | h2
  . left;unfold B7;simp only [a5,d6,j2,d4,l7] at h1
    by_cases hw:beq (lor k a.s1) m60=true
    . simp only [hw,↓reduceIte,a5,d6] at h1
      by_cases hp:y5 ls a.tt (xor j a.tt)=true
      . simp only [hp,↓reduceIte,a5,d6] at h1
        by_cases hg:beq (land (Nat.sub pz a.c) e) e=true
        . simp only [hg,↓reduceIte,a5,d6] at h1
          by_cases hf:r5 j (xor j a.tt) ws=true
          . simp only [hf,↓reduceIte,a5,d6,j2,d4,l7,ad] at h1
            simp only [hp,hg,hf,ag,ac,↓reduceIte,ao,
             j7,List.any_cons,List.any_nil,Bool.or_false,o,ai,
             <- t,l7,ad]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (b6 false i) (b6 false m)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact ae.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:allowKeep=true
              . simp only [ha,↓reduceIte,a5,d6] at hk
                by_cases n:beq (land (Nat.sub (Nat.sub pz a.c) a.c) e) e=true
                . simp only [n,↓reduceIte,a5,d6] at hk
                  by_cases p:beq (lor (lor (lor (b6 false i) (b6 false m)) a.a0) a.s0) m60=true
                  . simp only [p,↓reduceIte] at hk;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨ha,n⟩,p⟩,hk⟩
                  . simp only [p,↓reduceIte] at hk;cases hk
                . simp only [n,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have q:a9 (a::i)=lor (a9 i) a.s0:=by
     change a.s0|||a9 i=a9 i|||a.s0;exact Nat.or_comm _ _
    rw [<- q];exact ih (a::i) h2
noncomputable abbrev L9 (h j:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d8->ℕ->Bool) (a:F) (i:List F) (l:d8) (e:List F) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b7 (e1 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt)
   (b7 (e1 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev X4 (ls:ℕ) (j h:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d8->ℕ->Bool) (a:F) (i:List F) (l:d8) (e:List F) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b7 (Bool.rec (motive:=fun _=>Bool)
    (e1 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
    (b7 (e1 (land a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (e1 (lor a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt))
    (beq b.tt ls)) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev X3 (ls:ℕ) (h j:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d8->ℕ->Bool) (a:F) (i:List F) (l:d8) (e:List F) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b7 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (e1 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
    (e1 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt) (beq b.tt ls))
   (b7 (e1 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev R3 (ls:ℕ) (h:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d8->ℕ->Bool) (a:F) (i:List F) (l:d8) (e:List F) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b7 (e1 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
   (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev R2 (ls:ℕ) (h j:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d8->ℕ->Bool) (a:F) (i:List F) (l:d8) (e:List F) (pm1 pm0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b7 (Bool.rec (motive:=fun _=>Bool) (e1 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
   (b7 (e1 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Ia (f i:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d8->ℕ->Bool) (l:d8) (e:List F) (pre1 pre0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih e pre1 pre0=>b7 (L9 f i a e h [] pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0))) l e pre1 pre0
noncomputable abbrev Ib (ls:ℕ) (e i:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d8->ℕ->Bool) (l:d8) (f:List F) (pre1 pre0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih f pre1 pre0 =>
   b7 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (X3 ls e i a f h [] pre1 pre0) (X4 ls e i a f h [] pre1 pre0) (ble a.tt ls))
    (L9 e i a f h [] pre1 pre0) (beq a.tt ls)) (ih (a::f) (lor pre1 a.s1) (lor pre0 a.s0))) l f pre1 pre0
noncomputable abbrev Ic (ls:ℕ) (i h:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d8->ℕ->Bool) (l:d8) (f:List F) (pre1 pre0:ℕ):Bool :=
 d8.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ e ih f pre1 pre0 =>
   b7 (Bool.rec (motive:=fun _=>Bool) (R2 ls i h a2 f e [] pre1 pre0) (R3 ls h a2 f e [] pre1 pre0) (ble a2.tt ls))
   (ih (a2::f) (lor pre1 a2.s1) (lor pre0 a2.s0))) l f pre1 pre0
theorem O9 (z m60 p l sz ls pz:ℕ) (t:ℕ->ℕ->List F->Bool) (ws:List F)
  (q v:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d8->ℕ->Bool)
  (z2:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   g8 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (a6 e) (a6 f)) (a6 i) (lor (a9 e) (a9 f)) (a9 i) e f (e3 i) (land a.tt b.tt)=true ->
   (i7 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a6 e) (a6 f)) (g2 e f i) i false).any (fun s=>t s.ls s.pz s.ws)=true)
  (zg:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   g8 ls a.tt b.tt (lor a.tt b.tt)=true ->
   v a b (lor (a6 e) (a6 f)) (a6 i) (lor (a9 e) (a9 f)) (a9 i) e f (e3 i) (lor a.tt b.tt)=true ->
   (i7 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a6 e) (a6 f)) (g2 e f i) i true).any (fun s=>t s.ls s.pz s.ws)=true) :
  z9 ls q v (e3 ws)=true ->
   (h9 z m60 p true l sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have n:∀ (x:F) (xs:List F),lor (a6 xs) x.s1=a6 (x::xs):=fun x xs=>by
  change a6 xs|||x.s1=x.s1|||a6 xs;exact Nat.or_comm _ _
 have u:∀ (x:F) (xs:List F),lor (a9 xs) x.s0=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s0=x.s0|||a9 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List F) (b:F),lor (lor (a6 e) (a6 f)) b.s1=lor (a6 e) (a6 (b::f)):=fun e f b=>by
  change (a6 e|||a6 f)|||b.s1=a6 e|||(b.s1|||a6 f);rw [Nat.or_assoc,Nat.or_comm (a6 f) b.s1]
 have r:∀ (e f:List F) (b:F),lor (lor (a9 e) (a9 f)) b.s0=lor (a9 e) (a9 (b::f)):=fun e f b=>by
  change (a9 e|||a9 f)|||b.s0=a9 e|||(b.s0|||a9 f);rw [Nat.or_assoc,Nat.or_comm (a9 f) b.s0]
 have j:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zs;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt zs);rw [this] at h;cases h
 unfold z9;dsimp only
 have ze:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (ls=0\/a.tt=ls) ->
   L9 q v a e (e3 rem) f (lor (a6 e) (a6 f)) (lor (a9 e) (a9 f))=true ->
   (j0 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a6 e) (a6 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zm h
   change b7 (e1 (land a.tt b.tt) fun tt=>q a b (lor (a6 e) (a6 f)) (a6 i) (lor (a9 e) (a9 f)) (a9 i) e f (e3 i) tt)
    (b7 (e1 (lor a.tt b.tt) fun tt=>v a b (lor (a6 e) (a6 f)) (a6 i) (lor (a9 e) (a9 f)) (a9 i) e f (e3 i) tt) _)=true at h
   rw [d4,d4,a5,a5,ad,ad] at h;simp only [j0,e2,d6,ao,ad];rcases h with h1 | h2 | h3
   . left;left;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zm h3
 have zt:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   X4 ls q v a e (e3 rem) f (lor (a6 e) (a6 f)) (lor (a9 e) (a9 f))=true ->
   (j0 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a6 e) (a6 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change b7 _ _=true at h;rw [d4,ad] at h;simp only [j0,e2,d6,ao,ad];rcases h with h1 | h2
   . simp only [d4,a5,d6] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a5,ad] at h1;have zq:b.tt=ls:=Nat.beq_eq.mp zb;rcases h1 with ha1 | ho1
       . left;left;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ha1
       . left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ho1
     . simp only [zb,ac,↓reduceIte,a5,d6] at h1
       cases o:ble (lor a.tt b.tt) ls
       . simp only [o,ac,↓reduceIte,a5,d6] at h1;left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
       . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zu:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   X3 ls q v a e (e3 rem) f (lor (a6 e) (a6 f)) (lor (a9 e) (a9 f))=true ->
   (j0 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a6 e) (a6 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change b7 _ (b7 _ _)=true at h;rw [d4,d4,ad,ad] at h;simp only [j0,e2,d6,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d4,a5,d6] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a5] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp zb))))) h1
     . simp only [zb,ac,↓reduceIte,a5,d6] at h1
       cases zj:ble b.tt ls
       . simp only [zj,ac,↓reduceIte] at h1
         cases zc:ble (land a.tt b.tt) ls
         . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
         . simp only [zc,↓reduceIte] at h1;cases h1
       . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a5] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (O5 a.tt b.tt);exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zi h3
 have zo:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   R3 ls v a e (e3 rem) f (lor (a6 e) (a6 f)) (lor (a9 e) (a9 f))=true ->
   (j0 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a6 e) (a6 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change b7 _ _=true at h;rw [d4,ad] at h;simp only [j0,e2,d6,ao,ad];rcases h with h1 | h2
   . simp only [d4,a5,d6] at h1
     cases o:ble (lor a.tt b.tt) ls
     . simp only [o,ac,↓reduceIte,a5,d6] at h1;left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
     . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zp:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   R2 ls q v a e (e3 rem) f (lor (a6 e) (a6 f)) (lor (a9 e) (a9 f))=true ->
   (j0 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a6 e) (a6 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change b7 _ (b7 _ _)=true at h;rw [d4,d4,ad,ad] at h;simp only [j0,e2,d6,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d4,a5,d6] at h1
     cases zj:ble b.tt ls
     . simp only [zj,ac,↓reduceIte,a5,d6] at h1
       cases zc:ble (land a.tt b.tt) ls
       . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
       . simp only [zc,↓reduceIte] at h1;cases h1
     . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a5] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (O5 a.tt b.tt);exact zg a b e f i m (m9 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zi h3
 have zf:∀ rem e,
   ws=e.reverse++rem ->
   ls=0 ->
   Ia q v (e3 rem) e (a6 e) (a9 e)=true ->
   (h9 z m60 p true l sz ls pz ws rem e (a6 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a z0 ih =>
   intro e m zm h;change b7 _ _=true at h;rw [d4,ad] at h;simp only [h9,e2,d6,ao,ad];rcases h with h1 | h2
   . left;have za:a6 e=lor (a6 e) (a6 []):=by change a6 e=a6 e|||0;simp
     have zl:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     rw [za,zl] at h1;rw [za];exact ze a e z0 [] (by simpa using m) (Or.inl zm) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using m) zm h2
 have zk:∀ rem e,
   ws=e.reverse++rem ->
   Ib ls q v (e3 rem) e (a6 e) (a9 e)=true ->
   (h9 z m60 p true l sz ls pz ws rem e (a6 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a z0 ih =>
   intro e m h;change b7 _ _=true at h;rw [d4,ad] at h;simp only [h9,e2,d6,ao,ad];rcases h with h1 | h2
   . left;have za:a6 e=lor (a6 e) (a6 []):=by change a6 e=a6 e|||0;simp
     have zl:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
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
   Ic ls q v (e3 rem) e (a6 e) (a9 e)=true ->
   (h9 z m60 p true l sz ls pz ws rem e (a6 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a2 zh ih =>
   intro e m h;change b7 _ _=true at h;rw [d4,ad] at h;simp only [h9,e2,d6,ao,ad];rcases h with h1 | h2
   . left;have za:a6 e=lor (a6 e) (a6 []):=by change a6 e=a6 e|||0;simp
     have zl:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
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
    . simp only [zd,↓reduceIte] at h;rw [d4,ad] at h;simp only [h9,e2,d6,ao,ad];rcases h with h1 | h2
      . left;exact ze a [] z0 [] rfl (Or.inr (Nat.beq_eq.mp zd)) h1
      . right;have zv:a6 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zw:a9 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zr:lor 0 a.s1=a6 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zv,<- zw] at h2;rw [zr];exact zn z0 [a] rfl h2
    . simp only [zd,ac,↓reduceIte] at h;exact zk (a::z0) [] rfl h
theorem N5 (z1 m60 q m sz ls pz:ℕ) (v:ℕ->ℕ->List F->Bool) (ws:List F)
  (zz:(ws.map F.tt).Nodup)
  (r z0:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d8->ℕ->Bool)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (i7 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a6 e) (a6 f)) (g2 e f i) i false).any (fun s=>v s.ls s.pz s.ws)=true ->
   g8 ls a.tt b.tt (land a.tt b.tt)=true /\
   r a b (lor (a6 e) (a6 f)) (a6 i) (lor (a9 e) (a9 f)) (a9 i) e f (e3 i) (land a.tt b.tt)=true)
  (zs:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (i7 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a6 e) (a6 f)) (g2 e f i) i true).any (fun s=>v s.ls s.pz s.ws)=true ->
   g8 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z0 a b (lor (a6 e) (a6 f)) (a6 i) (lor (a9 e) (a9 f)) (a9 i) e f (e3 i) (lor a.tt b.tt)=true) :
  (h9 z1 m60 q true m sz ls pz ws ws [] 0).any (fun s=>v s.ls s.pz s.ws)=true ->
   z9 ls r z0 (e3 ws)=true:=by
 have o:∀ (x:F) (xs:List F),lor (a6 xs) x.s1=a6 (x::xs):=fun x xs=>by
  change a6 xs|||x.s1=x.s1|||a6 xs;exact Nat.or_comm _ _
 have z:∀ (x:F) (xs:List F),lor (a9 xs) x.s0=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s0=x.s0|||a9 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List F) (b:F),lor (lor (a6 e) (a6 f)) b.s1=lor (a6 e) (a6 (b::f)):=fun e f b=>by
  change (a6 e|||a6 f)|||b.s1=a6 e|||(b.s1|||a6 f);rw [Nat.or_assoc,Nat.or_comm (a6 f) b.s1]
 have t:∀ (e f:List F) (b:F),lor (lor (a9 e) (a9 f)) b.s0=lor (a9 e) (a9 (b::f)):=fun e f b=>by
  change (a9 e|||a9 f)|||b.s0=a9 e|||(b.s0|||a9 f);rw [Nat.or_assoc,Nat.or_comm (a9 f) b.s0]
 have j:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold z9;dsimp only
 have zm:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (j0 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a6 e) (a6 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   L9 r z0 a e (e3 rem) f (lor (a6 e) (a6 f)) (lor (a9 e) (a9 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;simp only [j0,e2,d6,ao,ad] at h
   change b7 (e1 (land a.tt b.tt) fun tt=>r a b (lor (a6 e) (a6 f)) (a6 i) (lor (a9 e) (a9 f)) (a9 i) e f (e3 i) tt)
    (b7 (e1 (lor a.tt b.tt) fun tt=>z0 a b (lor (a6 e) (a6 f)) (a6 i) (lor (a9 e) (a9 f)) (a9 i) e f (e3 i) tt) _)=true
   rw [d4,d4,a5,a5,ad,ad];rcases h with (h1 | h2) | h3
   . left;exact (zh a b e f i n h1).2
   . right;left;simpa only [a5] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) h3
 have qb:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls ->
   (j0 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a6 e) (a6 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   X4 ls r z0 a e (e3 rem) f (lor (a6 e) (a6 f)) (lor (a9 e) (a9 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg h;simp only [j0,e2,d6,ao,ad] at h;change b7 _ _=true;rw [d4,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a5,d6];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m9 _ _ _ _).mp z2;have zo:land a.tt b.tt <= ls:=le_trans (O2 a.tt b.tt) zg;have qa:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact h | omega
     simp only [Nat.beq_eq.mpr qa,↓reduceIte,ac,ad,a5,zb,true_or,or_true]
   . left;simp only [d4,a5,d6];have ⟨z2,zb⟩:=zs a b e f i n h2
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a5,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       simp only [zk,j _ _ zd,↓reduceIte,ac,ad,a5,d6,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p zg h3
 have qc:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls ->
   (j0 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a6 e) (a6 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   X3 ls r z0 a e (e3 rem) f (lor (a6 e) (a6 f)) (lor (a9 e) (a9 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p h;simp only [j0,e2,d6,ao,ad] at h;change b7 _ (b7 _ _)=true;rw [d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a5,d6];have ⟨z2,zb⟩:=zh a b e f i n h1
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a5,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       have zp:ls < b.tt:=lt_of_lt_of_le zd (Aa a.tt b.tt);simp only [zk,j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a5,d6,zb,true_or,or_true]
   . right;left;simpa only [a5] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p h3
 have zw:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j0 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a6 e) (a6 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   R3 ls z0 a e (e3 rem) f (lor (a6 e) (a6 f)) (lor (a9 e) (a9 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j0,e2,d6,ao,ad] at h;change b7 _ _=true;rw [d4,ad];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(m9 _ _ _ _).mp (zh a b e f i n h1).1;have zo:land a.tt b.tt <= ls:=le_trans (O2 a.tt b.tt) zg;rcases hpor' with h | h | h | h <;> first | exact l h | exact p h | exact za h | omega
   . left;simp only [d4,a5,d6];have ⟨z2,zb⟩:=zs a b e f i n h2;have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     simp only [j _ _ zd,↓reduceIte,ac,ad,a5,d6,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p zg (fun x hx=>zf x (by simp [hx])) h3
 have zx:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j0 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a6 e) (a6 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   R2 ls r z0 a e (e3 rem) f (lor (a6 e) (a6 f)) (lor (a9 e) (a9 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j0,e2,d6,ao,ad] at h;change b7 _ (b7 _ _)=true;rw [d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d4,a5,d6];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     have zp:ls < b.tt:=lt_of_lt_of_le zd (Aa a.tt b.tt);simp only [j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a5,d6,zb,true_or,or_true]
   . right;left;simpa only [a5] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p (fun x hx=>zf x (by simp [hx])) h3
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   (h9 z1 m60 q true m sz ls pz ws rem e (a6 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Ia r z0 (e3 rem) e (a6 e) (a9 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a u ih =>
   intro e n h;simp only [h9,e2,d6,ao,ad] at h;change b7 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a6 e=lor (a6 e) (a6 []):=by change a6 e=a6 e|||0;simp
     have zt:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     rw [zi] at h1;rw [zi,zt];exact zm a e u [] (by simpa using n) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using n) h2
 have zr:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0 ->
   (h9 z1 m60 q true m sz ls pz ws rem e (a6 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Ib ls r z0 (e3 rem) e (a6 e) (a9 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a u ih =>
   intro e n l h;simp only [h9,e2,d6,ao,ad] at h;change b7 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a6 e=lor (a6 e) (a6 []):=by change a6 e=a6 e|||0;simp
     have zt:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     rw [zi] at h1;rw [zi,zt];rw [d6]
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
   (h9 z1 m60 q true m sz ls pz ws rem e (a6 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Ic ls r z0 (e3 rem) e (a6 e) (a9 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zj ih =>
   intro e n l zf h;have zq:a2.tt≠ls:=zf a2 (by simp);have ze:∀ x ∈ zj,x.tt≠ls:=fun x hx=>zf x (by simp [hx]);simp only [h9,e2,d6,ao,ad] at h;change b7 _ _=true;rw [d4,ad];rcases h with h1 | h2
   . left;have zi:a6 e=lor (a6 e) (a6 []):=by change a6 e=a6 e|||0;simp
     have zt:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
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
    . simp only [zl,↓reduceIte];rw [d4,ad];simp only [h9,e2,d6,ao,ad] at h;rcases h with h1 | h2
      . left;exact zm a [] u [] rfl h1
      . right;have qd:a6 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have qe:a9 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zy:lor 0 a.s1=a6 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zv:a.tt ∉ u.map F.tt:=(List.nodup_cons.mp zz).1
        have ze:∀ x ∈ u,x.tt≠ls:=fun x hx he =>
         zv (List.mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp zl).symm⟩)
        rw [zy] at h2;rw [<- qd,<- qe];exact zu u [a] rfl l ze h2
    . simp only [zl,ac,↓reduceIte];exact zr (a::u) [] rfl l h
abbrev e9 (guard:ℕ) (isOr:Bool) (a b:F):F :=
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
noncomputable abbrev x9 (o m60 e pz:ℕ) (i:ℕ->ℕ->List F->Bool) (ws:List F) (f:Bool) (a b:F) (j k h:List F):Bool :=
 e1 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (e1 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e1 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e1 (xor zlo zhi) fun zs1 =>
    e1 (lor (lor (a6 j) (a6 k)) (a6 h)) fun l =>
    e1 (lor l zs1) fun n =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     b7 (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (e1 (land zlo zs1) fun zs0=>e1 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (beq n m60))
     (b7 (Bool.rec (motive:=fun _=>Bool) false (e1 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (e1 (land zlo zs1) fun zs0=>e1 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (B4 m60 zs0 zs1 za0 a j k (e3 h))) (v0 m60 l zs0 za0 a.s0 a.a0)) (beq (land pza e) e)) (beq (lor n a.s1) m60))
     (b7 (Bool.rec (motive:=fun _=>Bool) false (e1 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (e1 (land zlo zs1) fun zs0=>e1 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (B4 m60 zs0 zs1 za0 b j k (e3 h))) (v0 m60 l zs0 za0 b.s0 b.a0)) (beq (land pzb e) e)) (beq (lor n b.s1) m60))
      (Bool.rec (motive:=fun _=>Bool) false (e1 (land zlo zs1) fun zs0=>Bool.rec (motive:=fun _=>Bool) false (e1 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (e1 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pzab (nw::a::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 k (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pzab (nw::a::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (beq (land pzab e) e)) (beq (lor (a9 ws) zs0) m60)) (beq (lor (a9 ws) zs1) m60)))))
   (beq (land pz0 e) e)
noncomputable abbrev x8 (n m60 e pz:ℕ) (i:ℕ->ℕ->List F->Bool) (ws:List F) (f:Bool) (a b:F) (j l h:List F):Bool :=
 e1 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (e1 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e1 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e1 (xor zlo zhi) fun zs1 =>
    e1 (land zlo zs1) fun zs0 =>
    e1 (lor (lor (lor (a9 j) (a9 l)) (a9 h)) zs0) fun base0 =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     b7 (e1 (lor (lor (a6 j) (a6 l)) (a6 h)) fun k=>Bool.rec (motive:=fun _=>Bool) false (e1 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 n tt ws) f)) (H3 m60 zs0 zs1 za0 j l (e3 h))) (b7 (beq (lor k zs0) m60) (beq (lor k za0) m60))) (beq (lor k zs1) m60))
     (b7 (Bool.rec (motive:=fun _=>Bool) false (e1 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (e1 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 n tt ws) f)) (beq (land pza e) e)) (beq (lor base0 a.s0) m60))
      (Bool.rec (motive:=fun _=>Bool) false (e1 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (e1 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 l (e5 (e3 h)) fun m=>d7 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 n tt ws) f)) (beq (land pzb e) e)) (beq (lor base0 b.s0) m60))))
   (beq (land pz0 e) e)
noncomputable abbrev y0 (p m60 e l sz pz:ℕ) (h:ℕ->ℕ->List F->Bool) (ws:List F) (f:Bool) (a b:F) (n o j:List F):Bool :=
 e1 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (e1 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e1 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e1 (xor zlo zhi) fun zs1 =>
    e1 (lor (lor (lor (a6 n) (a6 o)) (a6 j)) zs1) fun i =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:F->List F->Bool):Bool :=
      Bool.rec (motive:=fun _=>Bool) false (e1 (land zlo zs1) fun zs0=>e1 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 o (e5 (e3 j)) fun m=>d7 n m fun r=>k nw r) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d7 o (e5 (e3 j)) fun m=>d7 n m fun r=>k nw r) f) (Bool.rec (motive:=fun _=>Bool) (j4 tt ws) (j5 p tt ws) f)
     b7 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (beq i m60))
     (b7 (Bool.rec (motive:=fun _=>Bool) false (e1 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e)) (beq (lor i a.s1) m60))
     (b7 (Bool.rec (motive:=fun _=>Bool) false (e1 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e)) (beq (lor i b.s1) m60))
      (e1 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Bool.rec (motive:=fun _=>Bool) (h tt pzab (nw::a::b::r)) (Bool.rec (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (q0 m60 (nw::a::b::r))) (beq (Nat.succ (Nat.succ sz)) l)) (beq (land pzab e) e)))))
   (beq (land pz0 e) e)
theorem Rx (o m60 f e sz ls pz:ℕ) (m:ℕ->ℕ->List F->Bool) (ws:List F)
  (zc:Nat.succ sz=e) :
  F0 o m60 f (shiftRight f 5) (a9 ws) ls pz m ws (e3 ws)=true ->
   (h9 o m60 f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have x:ble sz e=true:=Nat.ble_eq.mpr (by omega);have v:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z1:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have z0:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zc;have z:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have t:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g8 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   x9 o m60 f pz m ws n a b j k i=true ->
   (i7 o m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a6 j) (a6 k)) (g2 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i q l h
  cases n <;> (
   simp only [x9,ac,↓reduceIte] at l h;rw [a5] at h;obtain ⟨zd,h⟩:=f6 h;rw [a5,a5,a5,a5,a5,d4,d4,d4,ad,ad,ad] at h;unfold i7
   simp only [ac,↓reduceIte,l,zd,ag,y,x,v,z1,z0,z,
    ah,ai,aj,ak,al,an,
    k0,ao,j7,j8,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1;simp only [k0] at hb;rw [a5,a5] at h1
     (first | unfold g4 at h1 | unfold g5 at h1)
     simp only [a5,j2,i4] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f6 h2;simp only [k0] at hb;rw [a5] at h2;obtain ⟨zb,h2⟩:=f6 h2;rw [a5,a5] at h2;obtain ⟨r,h2⟩:=f6 h2;simp only [k0] at r;obtain ⟨p,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
     (first | unfold g4 at h2 | unfold g5 at h2);simp only [a5,j2,i4] at h2
     simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad]
     first
     | (have hd:=x1 m60 (e9 f false a b) a j k (e3 i);simp only [e9,ac,↓reduceIte,i4] at hd;rw [hd] at p)
     | (have hd:=x1 m60 (e9 f true a b) a j k (e3 i);simp only [e9,ac,↓reduceIte,i4] at hd;rw [hd] at p)
     left;left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨zb,hb⟩,r⟩,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f6 h3;simp only [k0] at hb;rw [a5] at h3;obtain ⟨za,h3⟩:=f6 h3;rw [a5,a5] at h3;obtain ⟨r,h3⟩:=f6 h3;simp only [k0] at r;obtain ⟨p,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
     (first | unfold g4 at h3 | unfold g5 at h3);simp only [a5,j2,i4] at h3
     simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad]
     first
     | (have hd:=x1 m60 (e9 f false a b) b j k (e3 i);simp only [e9,ac,↓reduceIte,i4] at hd;rw [hd] at p)
     | (have hd:=x1 m60 (e9 f true a b) b j k (e3 i);simp only [e9,ac,↓reduceIte,i4] at hd;rw [hd] at p)
     left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨za,hb⟩,r⟩,ae.mpr ⟨p,h3⟩⟩
   . obtain ⟨_,h4⟩:=f6 h4;rw [a5] at h4;obtain ⟨z2,h4⟩:=f6 h4;rw [a5] at h4;obtain ⟨u,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4;rw [a5] at h4;(first | unfold g4 at h4 | unfold g5 at h4);simp only [a5,j2,i4] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad]
     first
     | (have hc:=(G6 (e9 f false a b) a b j k i).symm;simp only [e9,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     | (have hc:=(G6 (e9 f true a b) a b j k i).symm;simp only [e9,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     right;exact ae.mpr ⟨u,ae.mpr ⟨z2,h4⟩⟩)
 unfold F0
 exact O9 o m60 f e sz ls pz m ws _ _
  (fun a b j k i q l h=>t false a b j k i q l (by simpa only [x9,a5,ac,↓reduceIte] using h))
  (fun a b j k i q l h=>t true a b j k i q l (by simpa only [x9,a5,↓reduceIte] using h))
theorem Rw (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List F->Bool) (ws:List F) :
  E9 o m60 f (shiftRight f 5) ls pz m ws (e3 ws)=true ->
   (h9 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have x:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have v:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z0:beq e e=true:=Nat.beq_eq.mpr rfl;have z:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g8 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   x8 o m60 f pz m ws n a b j k i=true ->
   (i7 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a6 j) (a6 k)) (g2 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [x8,ac,↓reduceIte] at l h;rw [a5] at h;obtain ⟨za,h⟩:=f6 h;rw [a5,a5,a5,a5,a5,d4,d4,ad,ad] at h;unfold i7
   simp only [ac,↓reduceIte,l,za,ag,y,x,v,z0,z,
    ah,ai,aj,ak,al,an,
    k0,ao,List.any_nil,j7,j8,ad]
   rcases h with h1 | h2 | h3
   . rw [a5] at h1;obtain ⟨hb,h1⟩:=f6 h1;simp only [k0] at hb;rw [a5] at h1;obtain ⟨t,h1⟩:=f6 h1;simp only [k0] at t;obtain ⟨u,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1
     (first | unfold g4 at h1 | unfold g5 at h1);simp only [a5,j2,i4] at h1
     simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j7,j8,ad,Bool.or_false]
     first
     | (have hd:=G9 m60 (e9 f false a b) j k (e3 i);simp only [e9,ac,↓reduceIte,i4] at hd;rw [hd] at u)
     | (have hd:=G9 m60 (e9 f true a b) j k (e3 i);simp only [e9,ac,↓reduceIte,i4] at hd;rw [hd] at u)
     rw [d4] at t;left;left;exact ae.mpr ⟨ae.mpr ⟨hb,t⟩,ae.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f6 h2;rw [a5] at h2;obtain ⟨z2,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2;rw [a5] at h2;(first | unfold g4 at h2 | unfold g5 at h2);simp only [a5,j2,i4] at h2;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j7,j8,ad,Bool.or_false]
     first
     | (have hc:=(x3 (e9 f false a b) a j k i).symm;simp only [e9,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x3 (e9 f true a b) a j k i).symm;simp only [e9,ac,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact ae.mpr ⟨z2,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f6 h3;rw [a5] at h3;obtain ⟨z1,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3;rw [a5] at h3;(first | unfold g4 at h3 | unfold g5 at h3);simp only [a5,j2,i4] at h3;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j7,j8,ad,Bool.or_false]
     first
     | (have hc:=(x3 (e9 f false a b) b j k i).symm;simp only [e9,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x3 (e9 f true a b) b j k i).symm;simp only [e9,ac,↓reduceIte] at hc;rw [hc] at p)
     right;exact ae.mpr ⟨z1,ae.mpr ⟨p,h3⟩⟩)
 unfold E9
 exact O9 o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [x8,a5,ac,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [x8,a5,↓reduceIte] using h))
theorem Ry (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List F->Bool) (ws:List F)
  (hsz:Nat.succ sz < e) :
  F1 o m60 i (shiftRight i 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) m ws (e3 ws)=true ->
   (h9 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have u:ble sz e=true:=Nat.ble_eq.mpr (by omega);have t:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   g8 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y0 o m60 i e sz pz m ws n a b k l f=true ->
   (i7 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (a6 k) (a6 l)) (g2 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [y0,ac,↓reduceIte] at j h;rw [a5] at h;obtain ⟨z1,h⟩:=f6 h;rw [a5,a5,a5,a5,d4,d4,d4,ad,ad,ad] at h;unfold i7
   simp only [ac,↓reduceIte,j,z1,ag,v,u,t,y,x,
    ah,ai,aj,ak,al,an,
    k0,ao,j7,j8,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1;simp only [k0] at hb;rw [a5,a5] at h1;(first | unfold g4 at h1 | unfold g5 at h1);simp only [a5,j2,i4] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f6 h2;simp only [k0] at hb;rw [a5] at h2;obtain ⟨z0,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2;rw [a5,a5] at h2;(first | unfold g4 at h2 | unfold g5 at h2);simp only [a5,j2,i4] at h2;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;left;right;exact ae.mpr ⟨ae.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f6 h3;simp only [k0] at hb;rw [a5] at h3;obtain ⟨z,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3;rw [a5,a5] at h3;(first | unfold g4 at h3 | unfold g5 at h3);simp only [a5,j2,i4] at h3;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;right;exact ae.mpr ⟨ae.mpr ⟨z,hb⟩,h3⟩
   . rw [a5] at h4;obtain ⟨r,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4;rw [a5,a5] at h4;(first | unfold g4 at h4 | unfold g5 at h4);simp only [a5,j2,i4] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];right;rw [af];refine ⟨r,?_⟩
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f6 h4;exact ae.mpr ⟨z2,h4⟩)
 unfold F1
 exact O9 o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [y0,a5,ac,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [y0,a5,↓reduceIte] using h))
theorem Ri (i target m m60 f k2:ℕ) (p:Bool×g9) :
  i5 i target m m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (t0 target p.2.ws||(m1 i m60 f (Nat.succ (Nat.succ k2)) p).any
    (fun q=>i5 i target m m60 f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold i5 m1;simp only [s,ac,↓reduceIte,ah,ak,H1];unfold I2;simp only [a5,d4,I4,l7,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f6 e;obtain ⟨o,e⟩:=f6 e;simp only [o,↓reduceIte,List.any_map,Function.comp_def]
     cases n:beq (f8 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [n] at e
       have x:f8 p.2.ws <= Nat.succ (Nat.succ (Nat.succ k2)):=by
        have h1:=Nat.ble_eq.mp r
        have hne:f8 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at n;cases n
        omega
       rw [An i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [Nat.beq_eq.mp n];rw [H2 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i5 m1;simp only [s,↓reduceIte,ag,al,H1];unfold I5;simp only [a5,d4,I4,Be,l7,ad];intro h;rcases h with hg | e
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
           . left;exact Ry i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact P0 i m60 f (b6 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [ad] at e;have t:Nat.succ (f8 p.2.ws)=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp k;rcases e with hb | hu
           . left;exact Rx i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [l7] using hb)
           . right;exact P0 i m60 f (b6 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [ad] at e;have u:f8 p.2.ws=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp l;rcases e with hb | hu
         . left;rw [u];exact Rw i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (Nat.succ (f8 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))):=by
            cases y:ble (Nat.succ (f8 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp y;omega
           exact P0 i m60 f (b6 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=f6 e;simp only [j,o,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp j];rw [H2 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem z5 (f target i m60 e k2:ℕ) (ps:List (Bool×g9))
  (k:ps.all (fun p=>!t0 target p.2.ws)=true)
  (j:(ps.flatMap (m1 f m60 e (Nat.succ (Nat.succ k2)))).all
   (fun q=>!i5 f target i m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i5 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:t0 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:i5 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Ri f target i m60 e k2 p h;rw [hg,al,List.any_eq_true] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (m1 f m60 e (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
theorem N3 (h target f m60 e k2:ℕ) (rs:List g9)
  (j:rs.all (fun s=>!t0 target s.ws)=true)
  (i:(rs.flatMap (fun s=>m1 h m60 e (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!i5 h target f m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i5 h target f m60 e (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=z5 h target f m60 e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def e6 (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def u9 (m60 e f k:ℕ) (l:List F):Bool :=
 !l.isEmpty&&ble l.length (k+1) &&
 beq (land (Nat.sub f (e6 l)) e) e &&
 beq (b6 (!beq l.length (k+1)) l) m60 &&
 (if beq l.length k then q0 m60 l else true)
end FastEval
section Soundness
def E5 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b3 x l <= 1/\(b3 x l=1->P l)
structure d0 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:F):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q3 pairs w.tt
 hhi:w.hi=q2 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:E5 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:E5 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m3 lanes.length^^^w.c
lemma p3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:d0 M pairs lanes w) :
  E5 w.c lanes.length (fun l=>e7 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r3 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,p6];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Q3 i f;refine ⟨h1,fun he=>(r7 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma l5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,Nat.testBit_xor,p5,p4]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,p5,p4]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma t7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:d0 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,ap,Nat.testBit_xor,p5,p4]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Py {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:d0 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply ar;intro r;simp only [aq,Nat.testBit_xor,ap]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Sl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:F}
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
  d0 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m3 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Sh]
 . rw [ha.hhi,hb.hhi,Sf]
 . refine ⟨r3 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [p6];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Q3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q5];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r6 ha.hb.1,fun l hl=>?_⟩;rw [t8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=I3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q5,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Tc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:F}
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
  d0 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m3 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [r4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Ta]
 . rw [ha.hhi,hb.hhi,Sn]
 . refine ⟨r6 ha.ha.1,fun l hl=>?_⟩;rw [t8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=I3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r3 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [p6];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Q3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r4];rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,x5 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,x5 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Sm {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:F}
  (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d0 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d0 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ar;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [ap,Nat.testBit_xor] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Si (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,Sg (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply ar;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply ar;intro r;simp only [ap,Nat.testBit_xor,au,p5,p4]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply ar;intro r;simp only [Nat.testBit_xor]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E0 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E0 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Qn {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:F} {pz:ℕ}
  (z:∀ p ∈ lanes,p.1≠0)
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b)
  (m:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 <= b3 pz l)
  (u:∀ l < lanes.length,b3 pz l <= 62)
  (q:Bool) :
  (if q then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if q then a.a&&&b.a else a.a|||b.a)|||(if q then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:F),d0 M pairs lanes w->∀ l < lanes.length,¬(b3 w.a l=1/\b3 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z0:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z _ z0 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Aq (Ah _) (p3 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Aq (Ah _) (p3 hb).1;have v:a.c < 64^lanes.length:=(p3 ha).1;have hbc_lt:b.c < 64^lanes.length:=(p3 hb).1
 have j:=N2 lanes.length pz (a.c&&&b.c) m (r6 v) (fun l hl=>by
  rw [t8];have:=u l hl;have:=((p3 ha).2 l hl).1;have:=((p3 hb).2 l hl).1;have:=(I3 (by omega:b3 a.c l <= 1) (by omega:b3 b.c l <= 1)).1;omega)
 cases q <;> simp only [↓reduceIte,ac,i1,g7]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=r3 (r6 ha.ha.1) (r6 hb.ha.1);have k:zc < 64^lanes.length:=r3 (r3 ha.ha.1 hb.ha.1) (r6 ha.hb.1)
   have e:∀ l < lanes.length,b3 d l <= 1/\b3 d l+b3 (a.c&&&b.c) l=b3 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Qa h1 h2 h3 h4 h5 h6
    have s:b3 a.nc l=1^^^(b3 a.a l|||b3 a.b l):=by
     rw [ha.hnc,ha.hc,H8,G4 _ _ hl,p6]
    have r:b3 b.nc l=1^^^(b3 b.a l|||b3 b.b l):=by
     rw [hb.hnc,hb.hc,H8,G4 _ _ hl,p6]
    have y:b3 a.c l=b3 a.a l|||b3 a.b l:=by rw [ha.hc,p6]
    have x:b3 b.c l=b3 b.a l|||b3 b.b l:=by rw [hb.hc,p6]
    simpa [d,zc,p6,t8,s,r,y,x] using t
   have i:=k9 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k9 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Z9 lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b3 (pz - d) l=b3 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=r3 (r6 ha.hb.1) (r6 hb.hb.1);have k:zc < 64^lanes.length:=r3 (r6 ha.ha.1) (r3 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,b3 d l <= 1/\b3 d l+b3 (a.c&&&b.c) l=b3 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Qh h1 h2 h3 h4 h5 h6
    have s:b3 a.nc l=1^^^(b3 a.a l|||b3 a.b l):=by
     rw [ha.hnc,ha.hc,H8,G4 _ _ hl,p6]
    have r:b3 b.nc l=1^^^(b3 b.a l|||b3 b.b l):=by
     rw [hb.hnc,hb.hc,H8,G4 _ _ hl,p6]
    have y:b3 a.c l=b3 a.a l|||b3 a.b l:=by rw [ha.hc,p6]
    have x:b3 b.c l=b3 b.a l|||b3 b.b l:=by rw [hb.hc,p6]
    simpa [d,zc,p6,t8,s,r,y,x] using t
   have i:=k9 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k9 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Z9 lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b3 (pz - d) l=b3 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Of {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:F}
  (ha:d0 M pairs lanes a) (hb:d0 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b3 (a.c&&&b.c) l <= b3 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,ac,t8,p6]
 . exact Ov h1 h2 h3 h4
 . exact Pf h1 h2 h3 h4
lemma Sc (M p q a b z:ℕ) (hz:z ∈ e4 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Sk (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ e8 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [e8,Finset.mem_filter,Finset.mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma B9 (M p q a b z:ℕ) (hz:z ∈ e4 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Rp (M p q a b z:ℕ) (hz:z ∈ e4 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma B3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List F} (i:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i0 (e4 M) (e8 M) target nu zs (ws.map F.tt).toFinset) :
  b6 true ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [l3,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have e:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=Nx (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (Sc M pairs[r].1 pairs[r].2) (Sk M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l6 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e2 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s1.testBit r=true at f;rw [l6 (i w hw)] at f;simp [hr] at f
lemma N8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List F} (f:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i0 (e4 M) (e8 M) target 0 zs (ws.map F.tt).toFinset) :
  b6 false ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [l3,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have i:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Ny (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (B9 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l5 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e2 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at e;rw [l5 (f w hw)] at e;simp [hr] at e
lemma z6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List F} (m:(ws.map F.tt).Nodup)
  (j:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i0 (e4 M) (e8 M) target nu zs (ws.map F.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  b6 false ws=2^pairs.length - 1:=by
 have e:=m8 h;rw [List.toFinset_card_of_nodup m,List.length_map,hc] at e;have i:zs.length=k:=by omega
 apply ar;intro r;rw [l3,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have l:=hp _ (List.getElem_mem hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=N7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (B9 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup m,List.length_map,hc,i])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l5 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e2 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at f;rw [l5 (j w hw)] at f;simp [hr] at f
theorem M9 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i0 (e4 M) (e8 M) target nu zs s->s.card=zs.length ->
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
      obtain ⟨w,hw,hd⟩:=N7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (B9 M pairs[r].1 pairs[r].2) t k
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases B9 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases B9 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases Rp M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=N7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (B9 M pairs[r].1 pairs[r].2) t k
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩;rw [zi,Nat.testBit_xor,Nat.testBit_xor,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma Z4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List F) (h:∀ w ∈ ws,d0 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map F.tt).toFinset) (hS:S ⊆ (ws.map F.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  q0 (2^pairs.length - 1) ws=true:=by
 rw [P4,af]
 set m60:=2^pairs.length - 1
 set once:=m60^^^f7 ws
 have y:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z0:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i1,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have l:=e.2;rw [l5 (h w hw)] at l
  split_ifs at l with hr
  rw [af,Bool.not_eq_true'] at l;have j:w.s1.testBit r=true:=by rw [l6 (h w hw)];simp [hr,l.1,l.2]
  have k:(f7 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,au,hr,decide_true] at ho
   cases hd:(f7 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=G8 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=G8 ws r k w hw w' hw' j hw'_s1;rw [<- p,l.1] at f;cases f
 have x:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z0:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i1,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have m:=e.2;rw [t7 (h w hw)] at m
  split_ifs at m with hr
  rw [af,Bool.not_eq_true'] at m;have j:w.s1.testBit r=true:=by rw [l6 (h w hw)];simp [hr,m.1,m.2]
  have k:(f7 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,au,hr,decide_true] at ho
   cases hd:(f7 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=G8 ws r k w hw w' hw' j hw'_s1;rw [<- p,m.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l6 (h w' hw')];simp [hr,f,i]
    have p:=G8 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw;unfold C3;rw [ad]
   by_cases h1:land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp q (y w hw h1) (x w hw h2)
 . rw [Nat.beq_eq];apply ar;intro r;rw [Pj,au]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true];rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_left.mp q hu (x w hw o))
       unfold w3;simp only [s,↓reduceIte]
       by_cases t:beq (land once w.s0) 0=true
       . simp only [t,↓reduceIte];rw [l6 (h w hw)];simp [hr,f,i]
       . simp only [t,ac,↓reduceIte];rw [l5 (h w hw)];simp [hr,f,i]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w3;simp only [t,↓reduceIte]
       by_cases s:beq (land once w.a0) 0=true
       . simp only [s,↓reduceIte];rw [l6 (h w hw)];simp [hr,f,i]
       . simp only [s,ac,↓reduceIte];rw [t7 (h w hw)];simp [hr,f,i]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(w3 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=List.any_eq_true.mp ha;unfold w3 at n
       split_ifs at n
       . rw [l6 (h w hw)] at n;simp [hr] at n
       . rw [t7 (h w hw)] at n;simp [hr] at n
       . rw [l5 (h w hw)] at n;simp [hr] at n
lemma N4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List F} (l:(ws.map F.tt).Nodup)
  (j:∀ w ∈ ws,d0 M pairs lanes w)
  (h:i0 (e4 M) (e8 M) target nu zs (ws.map F.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  q0 (2^pairs.length - 1) ws=true:=by
 have f:=m8 h;rw [List.toFinset_card_of_nodup l,List.length_map,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=z6 hp l j h (Nat.le_refl _) (by omega);refine Z4 ws j (ws.map F.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [l3,au] at i;simp only [hr,decide_true,List.any_eq_true] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [l5 (j w hw)] at e;simp only [hr,↓reduceDIte,af,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    M9 hp zs nu (ws.map F.tt).toFinset h (by rw [List.toFinset_card_of_nodup l,List.length_map,hc,o])
   exact Z4 ws j R S hR hS m p
lemma Pk {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:F} {r:List F} (z:((nw::r).map F.tt).Nodup)
  (q:∀ w ∈ nw::r,d0 M pairs lanes w)
  (h:i0 (e4 M) (e8 M) target nu zs ((nw::r).map F.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (beq (lor (b6 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (b6 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=m8 h;rw [List.toFinset_card_of_nodup z,List.length_map,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map F.tt).toFinset/\S ⊆ ((nw::r).map F.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=z6 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map F.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [l3,au] at p;simp only [hi,decide_true,List.any_eq_true] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [l5 (q w hw)] at n;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at n;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact M9 hp zs nu _ h (by rw [List.toFinset_card_of_nodup z,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length <= i->(b6 true r).testBit i=false:=fun i hi=>by
  rw [l3];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l6 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [ad,Nat.beq_eq,Nat.beq_eq]
 by_cases t:nw.tt ∈ R
 . left;apply ar;intro i;rw [g7,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [l5 e];simp [hi,m,l]
       . left;rw [l3,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp z0 t)
       . left;rw [l3,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [l5 e];simp [hi]
 . right;apply ar;intro i;rw [g7,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [l3,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [t7 e];simp [hi,m,l]
       . left;rw [l3,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l6 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [t7 e];simp [hi]
lemma Aj {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:F} {r:List F} (z1:((nw::kw::r).map F.tt).Nodup)
  (t:∀ w ∈ nw::kw::r,d0 M pairs lanes w)
  (h:i0 (e4 M) (e8 M) target nu zs ((nw::kw::r).map F.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  v0 (2^pairs.length - 1) (b6 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=m8 h;rw [List.toFinset_card_of_nodup z1,List.length_map,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map F.tt).toFinset/\S ⊆ ((nw::kw::r).map F.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=z6 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map F.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [l3,au] at v;simp only [hi,decide_true,List.any_eq_true] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [l5 (t w hw)] at m;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at m;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact M9 hp zs nu _ h (by rw [List.toFinset_card_of_nodup z1,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length <= i->(b6 true r).testBit i=false:=fun i hi=>by
  rw [l3];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l6 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (b6 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply ar;intro i;rw [g7,g7,aq,aq,au]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,ad];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte,ac];rw [l5 e];simp [hi,p,o]
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte,ac];rw [l5 f];simp [hi,p,o]
        . left;left;rw [l3,List.any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l6 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,ac];rw [t7 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,ac];rw [t7 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [l3,List.any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l6 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (Nat.le_of_not_lt hi),al]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,ac]
    . rw [t7 e,t7 f];simp [hi]
    . rw [t7 e,l5 f];simp [hi]
    . rw [l5 e,t7 f];simp [hi]
    . rw [l5 e,l5 f];simp [hi]
 unfold v0;simp only [a5,d4,ad,Nat.beq_eq]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>Finset.disjoint_left.mp l z) (by simp) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>Finset.disjoint_left.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma N9 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List F}
  (k:(ws.map F.tt).Nodup)
  (h:i0 (e4 M) (e8 M) target nb.toNat zs (ws.map F.tt).toFinset) (t:zs.length <= 1) :
  t4 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=G7 k h;simp [t4,d4,ha]
 | cons z zs =>
  have q:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at t;omega);subst q
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,v,rfl,hz⟩,j,hs,rfl⟩,f⟩ |
            ⟨o,⟨A,e,⟨a,rfl,hz⟩,j,hs,rfl⟩,f⟩⟩
  . change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ Finset.mem_union_right _ hm)
    have n:e=∅:=by
     have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map F.tt).toFinset={a,b}:=by simpa using hs
    have p:ws.length=2:=by
     rw [<- List.length_map F.tt,<- List.toFinset_card_of_nodup k,hs',Finset.card_pair v]
    match ws,p,hs' with
    | [x,y],_,hs' =>
     have i:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have r:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy;have s:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp k).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) s | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases r with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [t4,d4,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [t4,d4,ad,Nat.beq_eq,i1];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [t4,d4,ad,Nat.beq_eq,g7];right;rw [h1,h2,Nat.or_comm,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ Finset.mem_union_right _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map F.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=G7 k hs';simp only [e8,Finset.mem_filter,Finset.mem_singleton] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [t4,d4,hx,u]
lemma Ac {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List F}
  (qd:(ws.map F.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (qb:target≠0) (qa:target≠M)
  (h:i0 (e4 M) (e8 M) target nb.toNat zs (ws.map F.tt).toFinset) (hle:zs.length <= 2) :
  w4 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,aq,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length <= 1
 . have zu:=N9 qd h h1
   cases ws with
   | nil=>simp [t4] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [w4,t4] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [t4,d4,ad,Nat.beq_eq] at zu;simp only [w4,a5,d4,ad,Nat.beq_eq];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [t4] at zu
 . have zw:zs.length=2:=by omega
   have zc:=m8 h;rw [List.toFinset_card_of_nodup qd,List.length_map,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have qv:∃ isU1 isU2 s1 h7,
      isU1.toNat+isU2.toNat <= nb.toNat /\
      p7 (e4 M) (e8 M) isU1 (ws.map F.tt).toFinset z1 s1 /\
      p7 (e4 M) (e8 M) isU2 s1 z2 h7/\h7={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨h7,⟨zh,zb⟩ | ⟨qu,zh,zb⟩⟩⟩ | ⟨qw,hs1,⟨h7,⟨zh,zb⟩ | ⟨qu,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,h7,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,h7,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,h7,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,h7,by cases nb <;> simp at qw qu,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,h7,zf,⟨A1,rest1,s,qk,hs0,rfl⟩,⟨A2,zp,o,qj,hs1,rfl⟩,zb⟩:=qv;have qr:z2 ∉ zp:=fun hm=>qj (hs1 ▸ Finset.mem_union_right _ hm)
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
       have z0:=j a (qs ▸ zr x (by simp));simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at za;rcases qf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       obtain ⟨w,hw,zi⟩:=ze;simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l
       have zg:target=z1&&&w\/target=z1|||w:=by
        rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply ar;intro r;simp only [ap,aq];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [w4,a5,d4,ad,Nat.beq_eq,i1,g7];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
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
        simp only [w4,a5,d4,ad,Nat.beq_eq,i1,g7,q8];rcases zl with he | he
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
        obtain ⟨w,hw,zi⟩:=ze;simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l
        have zg:target=z1&&&w\/target=z1|||w:=by
         rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [w4,a5,d4,ad,Nat.beq_eq,i1,g7,q8];rcases qp with rfl | rfl <;> rcases hw with rfl | rfl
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
       simp only [e4,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at za l
       have zg:target=z1&&&c\/target=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [w4,a5,d4,ad,Nat.beq_eq,i1,g7]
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
def g1 (ws:List F) (l:ℕ):ℕ:=(ws.map fun w=>b3 w.c l).sum
lemma Om {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List F} (k:(ws.map F.tt).Nodup) (i:∀ w ∈ ws,d0 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g1 ws l <= ((ws.map F.tt).toFinset.filter (fun t=>e7 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g1]
 | cons w e ih =>
  have hnd':=List.nodup_cons.mp k;have f:=i w (by simp);have h:∀ x ∈ e,d0 M pairs lanes x:=fun x hx=>i x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(p3 f).2 l hl;simp only [g1,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (e.map F.tt).toFinset.filter (fun t=>e7 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:e7 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem j];unfold g1 at iht;omega
  . have n:b3 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def p8 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List F):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b3 pz l <= 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu <= 1 /\
   l4 (e4 M_l) (e8 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,i6 M_l av (w.tt&&&M_l)) /\
   b3 pz l+lb_l+g1 ws l=32+u+k
lemma Ow {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List F}
  (h:p8 avM_fn lanes k nu2 pz ws) (hle:nu1 <= nu2) :
  p8 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma D7 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j1 (e4 p.1) (e8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List F}
  (z1:(ws.map F.tt).Nodup) (x:∀ w ∈ ws,d0 M pairs lanes w)
  (j:p8 avM_fn lanes k nu pz ws)
  (z:i0 (e4 M) (e8 M) target nu zs (ws.map F.tt).toFinset) (hle:zs.length <= k) :
  pz&&&g0 lanes.length=g0 lanes.length:=by
 rw [x2 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map F.tt).toFinset,i6 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=Y6 e o n zs nu (ws.map F.tt).toFinset av z i;have f:=Ai q v
 have hge_lb:(lanes.getD l (0,0)).2 <= u+m:=by
  by_contra hlt
  exact z0 (H6 f (by omega) y)
 have hfc:=Om z1 x hl;omega
lemma Oi {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List F} {a b:F} :
  ∀ (l1 acc:List F) (accCut:ℕ) (e:List F) (c:g9),
   (c ∈ i7 j m60 i d f sz ls pz ws a b (e2 d a) (e2 d b)
      (lor accCut (b6 d l1)) (g2 k (l1.reverse++acc) e) e false \/
    c ∈ i7 j m60 i d f sz ls pz ws a b (e2 d a) (e2 d b)
      (lor accCut (b6 d l1)) (g2 k (l1.reverse++acc) e) e true) ->
   c ∈ j0 j m60 i d f sz ls pz ws a (e2 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,j0,List.mem_append,List.reverse_nil,y2,g7,Nat.or_zero] at hc ⊢;rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,j0,List.mem_append];right;apply ih (y::acc) (lor accCut (e2 d y)) e c;simpa [List.reverse_cons,List.append_assoc,m4,g7,Nat.or_assoc] using hc
lemma Oj {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List F} {a b:F} :
  ∀ (l0 acc:List F) (accCut:ℕ) (l1 e:List F) (c:g9),
   (c ∈ i7 i m60 h d f sz ls pz ws a b (e2 d a) (e2 d b)
      (lor (lor accCut (b6 d l0)) (b6 d l1)) (g2 (l0.reverse++acc) l1.reverse e) e false \/
    c ∈ i7 i m60 h d f sz ls pz ws a b (e2 d a) (e2 d b)
      (lor (lor accCut (b6 d l0)) (b6 d l1)) (g2 (l0.reverse++acc) l1.reverse e) e true) ->
   c ∈ h9 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [List.nil_append,h9,List.mem_append,List.reverse_nil,y2,g7,Nat.or_zero] at hc ⊢;left;exact Oi l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [List.cons_append,h9,List.mem_append];right;apply ih (y::acc) (lor accCut (e2 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,m4,g7,Nat.or_assoc] using hc
lemma Pp {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List F} {a:F} :
  ∀ (l0 acc:List F) (accCut:ℕ) (e:List F) (c:g9),
   c ∈ B7 i m60 h f sz ls pz ws a (lor accCut (b6 false l0)) ((l0.reverse++acc).reverse++e) e ->
   c ∈ t5 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,t5,List.mem_append,List.reverse_nil,y2,g7,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,t5,List.mem_append];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [List.reverse_cons,List.append_assoc,m4,e2,g7,Nat.or_assoc] using hc
lemma Ar {l1 l2:List F} (hp:l1.Perm l2) (l:ℕ):g1 l1 l=g1 l2 l :=
 (hp.map _).sum_eq
lemma Nw {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List F} {a b nw:F} (n:Bool)
  (m:d0 M pairs lanes a) (o:d0 M pairs lanes b)
  (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt)
  (za:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b))
  (zl:nw.tt ∈ e4 M a.tt b.tt)
  (y:ws.Perm (a::b::r))
  (zb:p8 avM_fn lanes (k+1) nu pz ws)
  (zh:∀ l < lanes.length,32 <= b3 pz l)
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
  p8 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b3 pz0 l <= 62 /\
   b3 pz0 l+b3 nw.c l=b3 pz l+b3 (a.c&&&b.c) l):=by
 have h:=p3 m;have i:=p3 o;have zj:a.c&&&b.c < 64^lanes.length:=r6 h.1
 have zk:nw.c < 64^lanes.length:=by
  rw [za];cases n <;> simp only [↓reduceIte,ac]
  . exact r3 (r3 m.ha.1 o.ha.1) (r6 m.hb.1)
  . exact r3 (r6 m.ha.1) (r3 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,b3 nw.c l <= 1:=by
  intro l hl;rw [za];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,ac,t8,p6]
  . exact Pu h1 h2 h3 h4
  . exact Pz h1 h2 h3 h4
 have zd:∀ l < lanes.length,b3 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw [t8];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (I3 h1 h2).1
 have zi:=N2 lanes.length pz (a.c&&&b.c) zb.1 zj (fun l hl=>by
  have:=(zb.2 l hl).1;have:=zd l hl;omega)
 have p:=k9 lanes.length (pz+(a.c&&&b.c)) nw.c zi.1 zk (fun l hl=>by
  rw [zi.2 l hl];have:=zh l hl;have:=z l hl;omega)
 have zx:=Of m o n
 have e:∀ l < lanes.length,b3 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= b3 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b3 ((pz+(a.c&&&b.c)) - nw.c) l+b3 nw.c l=b3 pz l+b3 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zi.2 l hl];have zr:=(zb.2 l hl).1;have h32:=zh l hl;have hcz:=z l hl;have hle_cz:b3 (a.c&&&b.c) l <= b3 nw.c l:=by rw [za];exact zx l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu <= 1 /\
    l4 (e4 M_l) (e8 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),i6 M_l av' (w.tt&&&M_l)) /\
    b3 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g1 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zo,z2,f,heq⟩:=zb.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have z1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:g1 ws l=b3 a.c l+b3 b.c l+g1 r l:=by
   rw [Ar y l];simp only [g1,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g1 (nw::r) l=b3 nw.c l+g1 r l:=by
   simp only [g1,List.map_cons,List.sum_cons]
  have ⟨_,_,zg⟩:=e l hl;have zu:=(h.2 l hl).1;have zt:=(i.2 l hl).1
  by_cases v:b3 a.c l=0/\b3 b.c l=0
  . rcases Z7 av (f a s) (f b q) zl with z0 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zo,Z3 z2,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact z0
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (z1 w zf)
      . have zv:b3 (a.c&&&b.c) l=0:=by rw [t8,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zo,Z5 z2 ha' hb' hab' hz',?_,?_⟩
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
      . have zv:b3 (a.c&&&b.c) l=0:=by rw [t8,v.1,v.2];rfl
        omega
  . have zn:b3 a.c l=1\/b3 b.c l=1:=by omega
    have z0:i6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zn with zq | zp
     . rcases (r7 _ _).mp ((h.2 l hl).2 zq) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q5,h0];left;simp
         . rw [r4,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q5,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b q
         . rw [r4,h1,Nat.or_comm,x5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (r7 _ _).mp ((i.2 l hl).2 zp) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q5,h0];left;simp
         . rw [r4,h0,Nat.or_zero];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q5,h1,Nat.and_assoc,Nat.and_self];exact f a s
         . rw [r4,h1,x5 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,zo,z2,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
      . exact z0
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (z1 w zf)
    . have hrel:=(Pt zu zt).2 zn;rw [t8] at zg;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have zs:=k9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zs.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zp:=(i.2 l hl).1;rw [zs.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ze:g1 (nw::b::r) l=b3 b.c l+g1 (nw::r) l:=by
    simp only [g1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zc.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;rw [zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ze:g1 (nw::a::r) l=b3 a.c l+g1 (nw::r) l:=by
    simp only [g1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zm:=k9 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zc.1 i.1
    (fun l hl=>by rw [zc.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zm.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;have zp:=(i.2 l hl).1;rw [zm.2 l hl,zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ze:g1 (nw::a::b::r) l=b3 a.c l+b3 b.c l+g1 (nw::r) l:=by
    simp only [g1,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
lemma Ob {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (v:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List F} {a nw:F}
  (z2:d0 M pairs lanes a)
  (z0:nw.tt=M^^^a.tt) (za:nw.c=a.c)
  (z:nw.tt ∈ e8 M a.tt)
  (t:ws.Perm (a::r))
  (n:p8 avM_fn lanes (k+1) 1 pz ws)
  (j:∀ l < lanes.length,32 <= b3 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  p8 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b3 pz0 l <= 62/\b3 pz0 l=b3 pz l - b3 a.c l):=by
 have h:=p3 z2
 have e:=k9 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 <= 1 /\
    l4 (e4 M_l) (e8 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),i6 M_l av' (w.tt&&&M_l)) /\
    b3 (pz - a.c) l+lb_l+g1 (nw::r) l=32+u'+k:=by
  intro l hl
  have z1:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,s,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=t.mem_iff.mpr (by simp);have q:∀ x ∈ r,x ∈ ws:=fun x hx=>t.mem_iff.mpr (by simp [hx])
  have hsum_ws:g1 ws l=b3 a.c l+g1 r l:=by
   rw [Ar t l];simp only [g1,List.map_cons,List.sum_cons]
  have hsum_nwr:g1 (nw::r) l=b3 a.c l+g1 r l:=by
   simp only [g1,List.map_cons,List.sum_cons,za]
  have hca1:=(h.2 l hl).1;have zc:=j l hl;rw [e.2 l hl]
  by_cases hca0:b3 a.c l=0
  . rcases Z8 (v _ z1) av (f a m) z with o | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Z3 s,?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact o
      . rw [hwa];exact f a m
      . exact f w (q w y)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Z6 s ha' hz',?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [hwa];rcases f a m with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases f w (q w y) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':b3 a.c l=1:=by omega
    have o:i6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z0,E0 (v _ z1)];rcases (r7 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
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
 . have zb:=k9 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have zc:=j l hl;have hca:=(h.2 l hl).1;rw [zb.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g1 (nw::a::r) l=b3 a.c l+g1 (nw::r) l:=by
    simp only [g1,List.map_cons,List.sum_cons];omega
   rw [e.2 l hl] at heq';omega
lemma Ak {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List F} {zlo zhi:ℕ}
  (e:∀ w ∈ ws,d0 M pairs lanes w)
  (hlo:∀ r,pairs.length <= r->zlo.testBit r=false)
  (hhi:∀ r,pairs.length <= r->zhi.testBit r=false)
  (h:lor (a9 ws) (land zlo (xor zlo zhi))=2^pairs.length - 1) :
  lor (a9 ws) (xor zlo zhi)=2^pairs.length - 1:=by
 apply ar;intro r;rw [g7,aq,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,ad];have hb:=congrArg (fun x=>x.testBit r) h;rw [g7,i1,aq,ap,au] at hb;simp only [hr,decide_true,ad,af] at hb;rcases hb with h1 | ⟨_,h2⟩
   . exact Or.inl h1
   . exact Or.inr h2
 . simp only [hr,decide_false]
   have h1:(a9 ws).testBit r=false:=by
    rw [l7,l3];simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l5 (e w hw)];simp [hr]
   have h2:(xor zlo zhi).testBit r=false:=by
    rw [q8,Nat.testBit_xor,hlo r (Nat.le_of_not_lt hr),hhi r (Nat.le_of_not_lt hr)];rfl
   rw [h1,h2];rfl
theorem N6 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (allowKeep:Bool) (l:ℕ->ℕ->List F->Bool) (ws:List F)
  (z:∀ w ∈ ws,d0 M pairs lanes w)
  (z2:sz <= f) (zc:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem e,
   ws=e.reverse++rem ->
   (t5 M (2^pairs.length - 1) i f sz ls pz ws rem e (a9 e)).any (fun s=>l s.ls s.pz s.ws)=true ->
    A0 M (2^pairs.length - 1) i (a9 ws) ls pz allowKeep l ws rem e=true:=by
 have v:ble sz f=true:=Nat.ble_eq.mpr z2;intro rem;induction rem with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro e u h;simp only [t5,ao,ad] at h;change b7 _ (A0 M (2^pairs.length - 1) i (a9 ws) ls pz allowKeep l ws m (a::e))=true;rw [d4,ad];rcases h with h1 | h2
  . left;unfold B7 at h1
    cases hp':y5 ls a.tt (xor M a.tt)
    . simp only [hp',ah,↓reduceIte,List.any_nil,ac] at h1
    cases hg':beq (land (Nat.sub pz a.c) i) i
    . simp only [hp',hg',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    cases hf':r5 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    simp only [hp',hg',hf',ag,ac,↓reduceIte,ao,j7,List.any_cons,List.any_nil,Bool.or_false,v,ai,<- zc,l7,ad] at h1;simp only [a5,d6,j2,d4,l7]
    have o:beq (lor (b6 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have y:a ∈ ws:=u ▸ by simp
     have n:=z a y
     have za:∀ r,pairs.length <= r->(b6 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [aq,l3,l6 n]
      have h1:ws.any (fun w=>(e2 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l5 (z w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (b6 false e) (b6 false m)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (b6 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx t;apply ar;intro r;rw [g7,au]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases t with rfl | t
         . rw [aq,au];simp [hr]
         . rw [<- g7,t,au];simp [hr]
        rw [<- hx] at q
        have p:b6 false ws|||a.s1=((b6 false e|||b6 false m)|||a.a0)|||a.s0:=by
         rw [u,x6,O7,m4,<- Py n];apply ar;intro j;simp only [aq,e2,d6]
         cases (b6 false e).testBit j <;> cases (b6 false m).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [p];exact q
      . simp only [hr,decide_false];exact za r (Nat.le_of_not_lt hr)
     apply Nat.beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ae.mp hd).1;exact k _ rfl (Or.inl (Nat.beq_eq.mp hb))
     . have hb:=(ae.mp (ae.mp hk).1).2;exact k _ rfl (Or.inr (Nat.beq_eq.mp hb))
    simp only [o,hp',hg',hf',↓reduceIte];rw [ad];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ae.mp hd;simp only [hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ae.mp hk;obtain ⟨h2',zb⟩:=ae.mp h1';obtain ⟨ha,z0⟩:=ae.mp h2';simp only [ha,z0,zb,hn,↓reduceIte]
  . right
    have z1:a9 (a::e)=lor (a9 e) a.s0:=by
     change a.s0|||a9 e=a9 e|||a.s0;exact Nat.or_comm _ _
    rw [<- z1] at h2;exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
theorem Pw {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List F->Bool) (ws:List F)
  (zi:(ws.map F.tt).Nodup) (z:∀ w ∈ ws,d0 M pairs lanes w) (zh:Nat.succ sz=e) :
  (h9 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   F0 M (2^pairs.length - 1) f (shiftRight f 5) (a9 ws) ls pz o ws (e3 ws)=true:=by
 have za:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have z2:ble sz e=true:=Nat.ble_eq.mpr (by omega);have z1:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have zd:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have zc:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zh;have zb:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i7 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (lor (a6 k) (a6 l)) (g2 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   g8 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true /\
   x9 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:d0 M pairs lanes a:=z a (q ▸ by simp)
  have m:d0 M pairs lanes b:=z b (q ▸ by simp)
  cases p <;> (
   unfold i7 at h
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
   refine ⟨j,?_⟩;simp only [x9,ac,↓reduceIte];rw [a5];apply g6 t;rw [a5,a5,a5,a5,a5,d4,d4,d4,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k0] at hb;apply g6 hb;apply g6 hf;rw [a5,a5]
     (first | unfold g4 | unfold g5);simp only [a5,j2,i4];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ae.mp h2;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zg,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k0] at hb;apply g6 hb;rw [a5];apply g6 zg;rw [a5,a5];simp only [<- k0] at v;apply g6 v
     first
     | (have hd:=x1 (2^pairs.length - 1) (e9 f false a b) a k l (e3 i);simp only [e9,ac,↓reduceIte,i4] at hd;rw [<- hd] at u)
     | (have hd:=x1 (2^pairs.length - 1) (e9 f true a b) a k l (e3 i);simp only [e9,ac,↓reduceIte,i4] at hd;rw [<- hd] at u)
     apply g6 u;apply g6 hf;(first | unfold g4 | unfold g5);simp only [a5,j2,i4];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ae.mp h3;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zf,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k0] at hb;apply g6 hb;rw [a5];apply g6 zf;rw [a5,a5];simp only [<- k0] at v;apply g6 v
     first
     | (have hd:=x1 (2^pairs.length - 1) (e9 f false a b) b k l (e3 i);simp only [e9,ac,↓reduceIte,i4] at hd;rw [<- hd] at u)
     | (have hd:=x1 (2^pairs.length - 1) (e9 f true a b) b k l (e3 i);simp only [e9,ac,↓reduceIte,i4] at hd;rw [<- hd] at u)
     apply g6 u;apply g6 hf;(first | unfold g4 | unfold g5);simp only [a5,j2,i4];exact hn
   . right;right;right;obtain ⟨z0,h2'⟩:=ae.mp h4;obtain ⟨y,hn⟩:=ae.mp h2'
     first
     | (
      have hc:=(G6 (e9 f false a b) a b k l i).symm;simp only [e9,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (a9 ws) (xor (land a.lo b.lo) (land a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Ak z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i1,ap,n.hlo,m.hlo,p5,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i1,ap,n.hhi,m.hhi,p4,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g6 ze)
     | (
      have hc:=(G6 (e9 f true a b) a b k l i).symm;simp only [e9,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (a9 ws) (xor (lor a.lo b.lo) (lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Ak z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g7,aq,n.hlo,m.hlo,p5,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g7,aq,n.hhi,m.hhi,p4,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g6 ze)
     rw [a5];apply g6 y;rw [a5];apply g6 z0;apply g6 hf;rw [a5];(first | unfold g4 | unfold g5);simp only [a5,j2,i4];exact hn)
 unfold F0
 exact N5 M (2^pairs.length - 1) f e sz ls pz o ws zi _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x false a b k l i q h;exact ⟨hp,by simpa only [x9,a5,ac,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x true a b k l i q h;exact ⟨hp,by simpa only [x9,a5,↓reduceIte] using hd⟩)
theorem Pv (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List F->Bool) (ws:List F)
  (zb:(ws.map F.tt).Nodup) :
  (h9 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   E9 m m60 f (shiftRight f 5) ls pz n ws (e3 ws)=true:=by
 have z:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have y:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have x:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z1:beq e e=true:=Nat.beq_eq.mpr rfl;have z0:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i7 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a6 k) (a6 l)) (g2 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g8 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   x8 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold i7 at h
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
   refine ⟨j,?_⟩;simp only [x8,ac,↓reduceIte];rw [a5];apply g6 p;rw [a5,a5,a5,a5,a5,d4,d4,ad,ad];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=ae.mp h1;obtain ⟨hb,u⟩:=ae.mp h1';obtain ⟨v,hn⟩:=ae.mp h2';rw [a5];simp only [<- k0] at hb;apply g6 hb;rw [a5];simp only [<- k0] at u;rw [<- d4] at u;apply g6 u
     first
     | (have hd:=G9 m60 (e9 f false a b) k l (e3 i);simp only [e9,ac,↓reduceIte,i4] at hd;rw [<- hd] at v)
     | (have hd:=G9 m60 (e9 f true a b) k l (e3 i);simp only [e9,ac,↓reduceIte,i4] at hd;rw [<- hd] at v)
     apply g6 v;apply g6 hf;(first | unfold g4 | unfold g5);simp only [a5,j2,i4];exact hn
   . right;left;obtain ⟨za,h2'⟩:=ae.mp h2;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x3 (e9 f false a b) a k l i).symm;simp only [e9,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x3 (e9 f true a b) a k l i).symm;simp only [e9,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g6 q;rw [a5];apply g6 za;apply g6 hf;rw [a5]
     (first | unfold g4 | unfold g5);simp only [a5,j2,i4];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=ae.mp h3;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x3 (e9 f false a b) b k l i).symm;simp only [e9,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x3 (e9 f true a b) b k l i).symm;simp only [e9,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g6 q;rw [a5];apply g6 z2;apply g6 hf;rw [a5]
     (first | unfold g4 | unfold g5);simp only [a5,j2,i4];exact hn)
 unfold E9
 exact N5 m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [x8,a5,ac,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [x8,a5,↓reduceIte] using hd⟩)
theorem Px (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List F->Bool) (ws:List F)
  (z2:(ws.map F.tt).Nodup) (hsz:Nat.succ sz < e) :
  (h9 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   F1 k m60 f (shiftRight f 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) n ws (e3 ws)=true:=by
 have x:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have v:ble sz e=true:=Nat.ble_eq.mpr (by omega);have u:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (i7 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a6 l) (a6 m)) (g2 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g8 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   y0 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold i7 at h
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
   refine ⟨i,?_⟩;simp only [y0,ac,↓reduceIte];rw [a5];apply g6 p;rw [a5,a5,a5,a5,d4,d4,d4,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k0] at hb;apply g6 hb;apply g6 hf;rw [a5,a5]
     (first | unfold g4 | unfold g5);simp only [a5,j2,i4];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ae.mp h2;obtain ⟨z1,hb⟩:=ae.mp h1';simp only [<- k0] at hb;apply g6 hb;rw [a5];apply g6 z1;apply g6 hf;rw [a5,a5]
     (first | unfold g4 | unfold g5);simp only [a5,j2,i4];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ae.mp h3;obtain ⟨z0,hb⟩:=ae.mp h1';simp only [<- k0] at hb;apply g6 hb;rw [a5];apply g6 z0;apply g6 hf;rw [a5,a5]
     (first | unfold g4 | unfold g5);simp only [a5,j2,i4];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=ae.mp h4;rw [a5];apply g6 t;apply g6 hf;rw [a5,a5]
     (first | unfold g4 | unfold g5);simp only [a5,j2,i4]
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=ae.mp h2';exact g6 za hn)
 unfold F1
 exact N5 k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [y0,a5,ac,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [y0,a5,↓reduceIte] using hd⟩)
theorem Ps {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (m k:ℕ) (nb:Bool) (st0:g9)
  (p:(st0.ws.map F.tt).Nodup) (n:∀ w ∈ st0.ws,d0 M pairs lanes w)
  (s:st0.ws.length <= k+4) :
  (t0 target st0.ws||(m1 M (2^pairs.length - 1) (g0 lanes.length) (k+2) (nb,st0)).any
   (fun q=>i5 M target m (2^pairs.length - 1) (g0 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i5 M target m (2^pairs.length - 1) (g0 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))=true:=by
  rw [u4];exact Nat.ble_eq.mpr s
 cases nb
 . unfold i5 m1;simp only [ac,↓reduceIte,ah,ak,H1];unfold I2;simp only [a5,d4,d6,I4,l7,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases hc:beq (b6 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢
       cases l:beq (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [l,↓reduceIte,ac]
         have x:f8 st0.ws <= Nat.succ (k+2):=by
          rw [u4] at l ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at l;cases l
          omega
         rw [An M (2^pairs.length - 1) (g0 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws x];exact e
       . simp only [l,↓reduceIte];rw [Nat.beq_eq.mp l] at e;rw [H2 M (2^pairs.length - 1) (g0 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold i5 m1;simp only [↓reduceIte,ag,al,H1];unfold I5;simp only [a5,d4,d6,I4,Be,l7,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases f:beq (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [f,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad] at e ⊢;have r:f8 st0.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at f;cases f
       rw [u4] at r
       cases j:beq (f8 st0.ws) (Nat.succ (k+2))
       . simp only [j,↓reduceIte,ac];have hne0:st0.ws.length≠k+3:=fun he=>by rw [u4,Nat.beq_eq.mpr he] at j;cases j
         cases i:beq (Nat.succ (f8 st0.ws)) (Nat.succ (k+2))
         . simp only [i,↓reduceIte,ac,ad];have hne1:Nat.succ st0.ws.length≠k+3:=fun he=>by rw [u4,Nat.beq_eq.mpr he] at i;cases i
           have v:Nat.succ (f8 st0.ws) < Nat.succ (k+2):=by rw [u4];omega
           rcases e with hb | hu
           . left;exact Px M (2^pairs.length - 1) (g0 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws p v hb
           . right;rw [<- l7];exact N6 (g0 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u4];omega) (Nat.ble_eq.mpr (by rw [u4];omega)).symm st0.ws [] rfl hu
         . simp only [i,↓reduceIte,ad];have t:Nat.succ (f8 st0.ws)=Nat.succ (k+2):=Nat.beq_eq.mp i;rcases e with hb | hu
           . left;rw [<- l7];exact Pw (g0 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws p n t hb
           . right;rw [<- l7];exact N6 (g0 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u4];omega) (Nat.ble_eq.mpr (by rw [u4];omega)).symm st0.ws [] rfl hu
       . simp only [j,↓reduceIte,ad];have u:f8 st0.ws=Nat.succ (k+2):=Nat.beq_eq.mp j;rcases e with hb | hu
         . left;rw [u] at hb;exact Pv M (2^pairs.length - 1) (g0 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws p hb
         . right
           have z:false=ble (Nat.succ (f8 st0.ws)) (Nat.succ (k+2)):=by
            cases y:ble (Nat.succ (f8 st0.ws)) (Nat.succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp y;omega
           rw [<- l7];exact N6 (g0 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz false _ st0.ws n (by omega) z st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (b6 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢;rw [Nat.beq_eq.mp f] at e;rw [H2 M (2^pairs.length - 1) (g0 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma Qq {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (qg:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j1 (e4 p.1) (e8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List F}
  (qz:(ws.map F.tt).Nodup) (qw:∀ w ∈ ws,d0 M pairs lanes w)
  (qq:p8 avM_fn lanes (k+3) nb.toNat pz ws)
  (xy:l8 (e4 M) (e8 M) target nb.toNat ls zs (ws.map F.tt).toFinset)
  (yw:zs.length <= k+3) (ue:ws.map F.tt≠[target]) :
  ∃ (c:g9) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     b6 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ h9 M (2^pairs.length - 1) (g0 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ h9 M (2^pairs.length - 1) (g0 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ t5 M (2^pairs.length - 1) (g0 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,d0 M pairs lanes w) /\
    p8 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l8 (e4 M) (e8 M) target nb'.toNat c.ls zs' (c.ws.map F.tt).toFinset:=by
 have yt:=m7 xy
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=G7 qz xy;exact absurd (by simp [hx]) ue
 | cons z zs' =>
  let m60:=2^pairs.length - 1;let gd:=g0 lanes.length
  have qo:∀ l < lanes.length,32 <= b3 pz l :=
   (x2 lanes.length pz qq.1).mp (D7 qg qz qw qq yt yw)
  have hle':zs'.length <= k+2:=by simp only [List.length_cons] at yw;omega
  have zt:∀ (nu_c:ℕ) (f:Finset ℕ) (zo:i0 (e4 M) (e8 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List F),
    (cws.map F.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
    (cws.map F.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ y4 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zo chkT chkS cls cpz cws hnc q z1 hT hS;unfold y4;cases chkT
   . simp only [ac,↓reduceIte]
     cases chkS
     . simp
     . have hd:=N4 hp hnc q (z1 ▸ zo) hle' (hS rfl);simp [hd,m60]
   . have h0:=z6 hp hnc q (z1 ▸ zo) hle' (hT rfl);simp [h0,m60]
  rcases xy with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,yn,rfl,hz⟩,qt,qh,hs,rfl⟩,ze⟩ |
            ⟨ub,⟨A,f,⟨a_tt,rfl,hz⟩,qt,qh,hs,rfl⟩,ze⟩⟩
  . have zo:=m7 ze;have qk:z ∉ f:=fun hm=>qh (hs ▸ Finset.mem_union_right _ hm);have qc:=m8 zo;rw [Finset.card_insert_of_notMem qk] at qc;have qv:a_tt ∈ ws.map F.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));have ym:b_tt ∈ ws.map F.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨wa,xi,rfl⟩:=List.mem_map.mp qv;obtain ⟨wb,xh,rfl⟩:=List.mem_map.mp ym;have yp:wa≠wb:=fun he=>yn (congrArg F.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:F} {l0 l1 o:List F},
      nu_out <= nb.toNat ->
      ws=l0++(a::(l1++(b::o))) ->
      (ws.map F.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ e4 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l8 (e4 M) (e8 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List F,(cws.map F.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
       (cws.map F.tt).toFinset=insert z f->b6 d cws=m60) ->
      ∃ c ∈ h9 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,d0 M pairs lanes w) /\
        p8 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l8 (e4 M) (e8 M) target nu_out c.ls zs' (c.ws.map F.tt).toFinset:=by
     intro d nu_out a b l0 l1 o yi qb xu hz' xx zz yl;have m:=m7 zz;let r:=l0++l1++o
     have u:ws.Perm (a::b::r):=by
      rw [qb];have p1:(l0++(a::(l1++(b::o)))).Perm (a::(l0++(l1++(b::o)))):=List.perm_middle
      have p2:(l0++(l1++(b::o))).Perm (b::(l0++l1++o)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=o))
      exact p1.trans (p2.cons a)
     have qa:((a::b::r).map F.tt).Nodup:=(u.map F.tt).nodup_iff.mp qz;have qf:a.tt ∉ r.map F.tt:=fun hm=>(List.nodup_cons.mp qa).1 (List.mem_cons_of_mem _ hm);have xf:b.tt ∉ r.map F.tt:=(List.nodup_cons.mp (List.nodup_cons.mp qa).2).1;have zx:(r.map F.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp qa).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp qa).1 (by simp [he]);have yf:ws.length=r.length+2:=by simpa using u.length_eq
     have z0:d0 M pairs lanes a:=qw a (u.mem_iff.mpr (by simp));have zw:d0 M pairs lanes b:=qw b (u.mem_iff.mpr (by simp));have zv:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>qw w (u.mem_iff.mpr (by simp [hw]));have t:=Finset.mem_filter.mp hz'
     have yk:r5 M z ws=true :=
      Ap t.2.1 t.2.2 (fun hm=>qh (List.mem_toFinset.mpr hm))
     have yh:g8 ls a.tt b.tt z=true:=Sj ls a.tt b.tt z xx
     have yr:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at t;rcases t.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zn⟩:=yr;let zlo:=if e then a.lo|||b.lo else a.lo&&&b.lo;let zhi:=if e then a.hi|||b.hi else a.hi&&&b.hi;let zs1:=zlo^^^zhi;let zs0:=zlo&&&zs1;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let za0:=zs1^^^zs0;let znc:=m3 lanes.length^^^zc;let nw:F:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have zk:d0 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,ac] at zn zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst zn;exact Sl z0 zw
      . subst zn;exact Tc z0 zw
     have zp:∀ v,v ∈ r.map F.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have xe:(ws.map F.tt).toFinset=insert a.tt (insert b.tt (r.map F.tt).toFinset):=by
       ext x;simp [(u.map F.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map F.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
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
     let keepA:Bool:=decide (a.tt ∈ f);let keepB:Bool:=decide (b.tt ∈ f);let pz0:=(pz+(a.c&&&b.c)) - nw.c;have xa:=Nw (nw:=nw) e z0 zw zn rfl hz' u (Ow qq yi) qo keepA keepB;have zf:=xa.1;have zg:=xa.2.1
     have xg:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map F.tt).Nodup/\(∀ w ∈ cws,d0 M pairs lanes w) /\
       (cws.map F.tt).toFinset=insert z f/\cws.length <= k+3:=by
      have zu:z ∉ r.map F.tt:=fun hm=>qk (zp z |>.mp hm).1;have qr:z≠a.tt:=fun he=>qh (xu ▸ by simp [he])
      have xr:z≠b.tt:=fun he=>qh (xu ▸ by simp [he])
      cases zr:keepA <;> cases xm:keepB
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using xm
        have s:((nw::r).map F.tt).Nodup:=List.nodup_cons.mpr ⟨zu,zx⟩
        have zi:((nw::r).map F.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have n:(nw::r).length <= k+3:=by
         rw [<- List.length_map F.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem qk];omega
        exact ⟨nw::r,pz0,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;exact zv w hw,zi,n⟩
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using xm
        have s:((nw::b::r).map F.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xr,zu],List.nodup_cons.mpr ⟨xf,zx⟩⟩
        have zi:((nw::b::r).map F.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have n:(nw::b::r).length <= k+3:=by
         rw [<- List.length_map F.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem qk];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using xm
        have s:((nw::a::r).map F.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,qr,zu],List.nodup_cons.mpr ⟨qf,zx⟩⟩
        have zi:((nw::a::r).map F.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have n:(nw::a::r).length <= k+3:=by
         rw [<- List.length_map F.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem qk];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using xm
        have s:((nw::a::b::r).map F.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,qr,xr,zu],List.nodup_cons.mpr ⟨by simp [hab',qf],List.nodup_cons.mpr ⟨xf,zx⟩⟩⟩
        have zi:((nw::a::b::r).map F.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have n:(nw::a::b::r).length <= k+3:=by
         rw [<- List.length_map F.tt,<- List.toFinset_card_of_nodup s,zi,Finset.card_insert_of_notMem qk];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
     obtain ⟨cws,cpz,zm,zj,hnc,q,z1,n⟩:=xg;have hstep_inv':p8 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zm,zj];exact zf
     have y:cpz&&&gd=gd:=D7 qg hnc q hstep_inv' (z1 ▸ m) hle'
     have qm:pz0&&&gd=gd:=by
      rw [x2 lanes.length pz0 zg];intro l hl;have xk:=(x2 lanes.length cpz hstep_inv'.1).mp y l hl
      have hsub_le:b3 cpz l <= b3 pz0 l:=by
       rw [zj];have zl:=p3 z0;have qj:=p3 zw
       have yo:∀ j < lanes.length,31 <= b3 pz0 j:=by
        intro j hj;have hq:b3 pz0 j+b3 nw.c j=b3 pz j+b3 (a.c&&&b.c) j:=(xa.2.2 j hj).2;have:=qo j hj;have:=(p3 zk).2 j hj |>.1;omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(k9 lanes.length pz0 b.c zg qj.1 (fun j hj=>by
          have:=yo j hj;have:=(qj.2 j hj).1;omega)).2 l hl];omega
       . rw [(k9 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=yo j hj;have:=(zl.2 j hj).1;omega)).2 l hl];omega
       . have xv:=k9 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=yo j hj;have:=(zl.2 j hj).1;omega)
         have u2:=k9 lanes.length (pz0 - a.c) b.c xv.1 qj.1 (fun j hj=>by
          rw [xv.2 j hj];have:=yo j hj;have:=(zl.2 j hj).1;have:=(qj.2 j hj).1;omega)
         rw [u2.2 l hl,xv.2 l hl];omega
      omega
     have yb:b6 d cws=m60:=yl cws hnc q z1
     have zq:lor (lor (lor 0 (b6 d l0)) (b6 d l1)) (b6 d o)=b6 d r:=by
      simp [r,x6,Nat.or_assoc]
     have yq:⟨z,cpz,cws⟩ ∈ i7 M m60 gd d (k+3) ws.length ls pz ws a b (e2 d a) (e2 d b)
       (lor (lor 0 (b6 d l0)) (b6 d l1)) r o e:=by
      unfold i7
      have hpor':g8 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simpa [i1,g7,<- zn] using yh
      have hfr':(if e then j5 M z ws else j4 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,ac]
       . exact Oa yk
       . exact Oh yk
      have yy:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(qg p hp).2.1 (by rw [h0,Nat.and_zero])
      have xw:(if e then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Qn yy z0 zw qq.1 qo (fun l hl=>(qq.2 l hl).1) e;simpa [pz0,nw,zc,za,zb] using h1
      have xd:beq (land pz0 gd) gd=true:=Nat.beq_eq.mpr qm;simp only [hpor',xw,xd,ag,ac,↓reduceIte]
      have qe:lor (lor (lor (lor 0 (b6 d l0)) (b6 d l1)) (b6 d o)) (if d then zs1 else zs0) =
        e2 d nw|||b6 d r:=by
       rw [zq,g7,Nat.or_comm];cases d <;> rfl
      have qu:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:F)=nw:=by
       have u1:gd>>>5=m3 lanes.length:=Ox lanes.length
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simp [nw,zn,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,u1,i1,g7,q8]
      have ys:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zn]
      have xp:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have xq:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have xo:lor (lor (lor (lor 0 (b6 d l0)) (b6 d l1)) (b6 d o))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e2 d nw|||b6 d r:=by
       cases e <;> simpa [zlo,zhi,zs1,zs0,i1,g7,q8] using qe
      rw [qu,ys,xo,zq,xq,xp];simp only [hfr',ag,ac,↓reduceIte,List.mem_append]
      cases zr:keepA <;> cases xm:keepB <;> simp only [zr,xm] at zm zj
      . subst zm;subst zj;left;left;left;have zh:ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 <= k+3;simp at n;omega);have z2:beq (e2 d nw|||b6 d r) m60=true:=by simpa [Nat.beq_eq,m4] using yb
        have yz:(!(d&&beq ws.length (k+3))||(beq (lor (b6 d r) nw.s0) m60||beq (lor (b6 d r) nw.a0) m60))=true:=by
         cases yc:d&&beq ws.length (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yv⟩:=ae.mp yc;have hlen0':=Nat.beq_eq.mp yv;exact Pk hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,z2,yz,Bool.and_self,↓reduceIte]
        exact zt nu_out f m false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc q z1 (by simp)
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e2 d nw|||b6 d r) (e2 d b)) m60=true:=by
         rw [Nat.beq_eq,g7,<- yb,m4,m4];apply ar;intro i;simp only [aq]
         cases (e2 d nw).testBit i <;> cases (b6 d r).testBit i <;> cases (e2 d b).testBit i <;> rfl
        have xs:(!(d&&beq (Nat.succ ws.length) (k+3))||v0 m60 (b6 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yc:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xb⟩:=ae.mp yc;have hlen1':=Nat.beq_eq.mp xb;exact Aj hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,xs,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc q z1
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e2 d nw|||b6 d r) (e2 d a)) m60=true:=by
         rw [Nat.beq_eq,g7,<- yb,m4,m4];apply ar;intro i;simp only [aq]
         cases (e2 d nw).testBit i <;> cases (b6 d r).testBit i <;> cases (e2 d a).testBit i <;> rfl
        have xs:(!(d&&beq (Nat.succ ws.length) (k+3))||v0 m60 (b6 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases yc:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xb⟩:=ae.mp yc;have hlen1':=Nat.beq_eq.mp xb;exact Aj hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,xs,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc q z1
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr y;simp only [zh,zy,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq (Nat.succ ws.length) (k+3)) (d&&beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc q z1
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
     have xl:⟨z,cpz,cws⟩ ∈ h9 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have xt:⟨z,cpz,cws⟩ ∈ h9 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::o)))) [] 0:=by
       apply Oj l0 [] 0 l1 o ⟨z,cpz,cws⟩;have ua:g2 (l0.reverse++[]) l1.reverse o=r:=by simp [g2,r]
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
    . have qy:b6 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp qd with hnb0 | qs
       . cases nb with
         | false=>exact N8 hp qw yt
         | true=>simp at hnb0
       . exact z6 hp qz qw yt yw (Nat.beq_eq.mp qs)
      have zd:l8 (e4 M) (e8 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp qd with hnb0 | qs
       . cases nb with
         | false=>simpa using ze
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp qs
         have hwr:ws.length <= f.card+2:=by
          rw [<- List.length_map F.tt,<- List.toFinset_card_of_nodup qz,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have yx:(insert z f).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem qk];omega
         exact Od ze yx
      have qi:∀ (cws:List F),(cws.map F.tt).Nodup->(∀ w ∈ cws,d0 M pairs lanes w) ->
        (cws.map F.tt).toFinset=insert z f->b6 false cws=m60:=fun cws _ q z1 =>
       N8 hp q (z1 ▸ m7 zd)
      obtain ⟨l0,l1,o,qb | qb⟩:=Bf xi xh yp
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qb hs hz qn zd qi;exact ⟨c,false,by simp [qd,qy,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qb (by rw [hs,Finset.pair_comm]) (Bc M wa.tt wb.tt ▸ hz) (by tauto) zd qi;exact ⟨c,false,by simp [qd,qy,hc,m60,gd],rest_ex⟩
    . have uc:nb=true:=by
       cases nb with
       | false=>simp at qd
       | true=>rfl
      subst uc
      have qx:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact qd (by simp [hb])
      obtain ⟨l0,l1,o,qb | qb⟩:=Bf xi xh yp
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qb hs hz qn ze (fun _ _ q z1=>B3 hp q (z1 ▸ zo));exact ⟨c,true,by simp [qx,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qb (by rw [hs,Finset.pair_comm]) (Bc M wa.tt wb.tt ▸ hz) (by tauto) ze (fun _ _ q z1=>B3 hp q (z1 ▸ zo));exact ⟨c,true,by simp [qx,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at ub
    | true =>
     have zd:l8 (e4 M) (e8 M) target 0 z zs' (insert z f):=by simpa using ze
     have ql:=m7 zd;have qk:z ∉ f:=fun hm=>qh (hs ▸ Finset.mem_union_right _ hm);have qc:=m8 ql;rw [Finset.card_insert_of_notMem qk] at qc;have qv:a_tt ∈ ws.map F.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨a,yd,rfl⟩:=List.mem_map.mp qv;have t:=Finset.mem_filter.mp hz;have qp:z=M^^^a.tt:=Finset.mem_singleton.mp t.1
     have ye:ws.length <= k+3:=by
      rw [<- List.length_map F.tt,<- List.toFinset_card_of_nodup qz,hs];have:=Finset.card_union_le ({a.tt}:Finset ℕ) f;rw [Finset.card_singleton] at this;omega
     have yk:r5 M z ws=true :=
      Ap t.2.1 t.2.2 (fun hm=>qh (List.mem_toFinset.mpr hm))
     have yg:y5 ls a.tt z=true:=Rv ls a.tt z (by
      rcases qt with h0 | hm | yu
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr yu))
     obtain ⟨l0,o,qb⟩:=List.append_of_mem yd;let r:=l0++o;have u:ws.Perm (a::r):=by rw [qb];exact List.perm_middle
     have xj:((a::r).map F.tt).Nodup:=(u.map F.tt).nodup_iff.mp qz;have qf:a.tt ∉ r.map F.tt:=(List.nodup_cons.mp xj).1;have zx:(r.map F.tt).Nodup:=(List.nodup_cons.mp xj).2;have yf:ws.length=r.length+1:=by simpa using u.length_eq
     have z0:d0 M pairs lanes a:=qw a yd;have zv:∀ w ∈ r,d0 M pairs lanes w:=fun w hw=>qw w (u.mem_iff.mpr (by simp [hw]));let nw:F:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zk:d0 M pairs lanes nw:=by
      subst qp;exact Sm (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qg p h).1) z0
     have zp:∀ v,v ∈ r.map F.tt<->v ∈ f/\v≠a.tt:=by
      intro v
      have xe:(ws.map F.tt).toFinset=insert a.tt (r.map F.tt).toFinset:=by
       ext x;simp [(u.map F.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map F.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- xe,<- hs]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have yj:v≠a.tt:=fun h=>qf (h ▸ hv);rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 yj
        . exact ⟨hr,yj⟩
      . rintro ⟨hv,yj⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 yj
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);have xa:=Ob (nw:=nw) (fun p h=>(qg p h).1) z0 qp rfl hz u qq qo keepA;have zf:=xa.1;have zg:=xa.2.1;have zu:z ∉ r.map F.tt:=fun hm=>qk (zp z |>.mp hm).1;have qr:z≠a.tt:=fun he=>qh (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r;let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have s:(cws.map F.tt).Nodup:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . exact List.nodup_cons.mpr ⟨zu,zx⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,qr,zu],List.nodup_cons.mpr ⟨qf,zx⟩⟩
     have q:∀ w ∈ cws,d0 M pairs lanes w:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact zk;exact zv w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;exact zv w hw
     have z1:(cws.map F.tt).toFinset=insert z f:=by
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
      rw [<- List.length_map F.tt,<- List.toFinset_card_of_nodup s,z1,Finset.card_insert_of_notMem qk];omega
     have y:cpz&&&gd=gd:=D7 qg s q zf (z1 ▸ ql) hle'
     have qm:(pz - a.c)&&&gd=gd:=by
      rw [x2 lanes.length (pz - a.c) zg];intro l hl;have xk:=(x2 lanes.length cpz zf.1).mp y l hl
      cases zr:keepA <;> simp only [cpz,zr,↓reduceIte,ac] at xk
      . exact xk
      . have zl:=p3 z0
        have xv:=k9 lanes.length (pz - a.c) a.c zg zl.1
         (fun j hj=>by rw [(xa.2.2 j hj).2];have:=qo j hj;have:=(zl.2 j hj).1;omega)
        rw [xv.2 l hl] at xk;omega
     have xc:b6 false cws=m60:=N8 hp q (z1 ▸ ql)
     have zq:lor (lor 0 (b6 false l0)) (b6 false o)=b6 false r:=by
      simp [r,x6]
     have ud:⟨z,cpz,cws⟩ ∈ B7 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (b6 false l0)) r o:=by
      unfold B7;have hpor':y5 ls a.tt (xor M a.tt)=true:=by simpa [q8,<- qp] using yg
      have hpz0':beq (land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr qm;have hfr':r5 M (xor M a.tt) ws=true:=by simpa [q8,<- qp] using yk
      simp only [hpor',ag,ac,↓reduceIte,hpz0',hfr',List.mem_append]
      have qu:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:F)=nw:=by
       simp [nw,qp,q8]
      have qe:lor (lor (lor 0 (b6 false l0)) (b6 false o)) a.a0 =
        e2 false nw|||b6 false r:=by
       rw [zq,g7,Nat.or_comm];rfl
      rw [qu,qe,show xor M a.tt=z from qp.symm]
      cases zr:keepA <;> simp only [cws,cpz,zr,↓reduceIte,ac] at s q z1 n y xc ⊢
      . left;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr ye;have z2:beq (e2 false nw|||b6 false r) m60=true:=by simpa [Nat.beq_eq,m4] using xc
        simp [zh,z2]
      . right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e2 false nw|||b6 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,g7,<- xc,m4,m4];apply ar;intro i;simp only [aq]
         change ((e2 false nw).testBit i||(b6 false r).testBit i||(e2 false a).testBit i) =
             ((e2 false nw).testBit i||((e2 false a).testBit i||(b6 false r).testBit i))
         cases (e2 false nw).testBit i <;> cases (b6 false r).testBit i <;> cases (e2 false a).testBit i <;> rfl
        simp only [zh,zy,z2,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have ya:⟨z,cpz,cws⟩ ∈ t5 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have xt:⟨z,cpz,cws⟩ ∈ t5 M m60 gd (k+3) ws.length ls pz ws (l0++(a::o)) [] 0:=by
       apply Pp l0 [] 0 o ⟨z,cpz,cws⟩;simpa [r] using ud
      rwa [<- qb] at xt
     have xz:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [xz,ya,m60,gd],zs',hle',s,q,zf,z1 ▸ zd⟩
theorem Ag {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (y:target≠0) (v:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (u:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j1 (e4 p.1) (e8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List F),
   (ws.map F.tt).Nodup->(∀ w ∈ ws,d0 M pairs lanes w) ->
   p8 avM_fn lanes k nb.toNat pz ws ->
   l8 (e4 M) (e8 M) target nb.toNat ls zs (ws.map F.tt).toFinset ->
   zs.length <= k ->
   i5 M target (M^^^target) (2^pairs.length - 1) (g0 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=G7 f e
  cases nb <;> simp [i5,u0,y6,Ba,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold i5 u0;simp only [y6,ac,↓reduceIte];exact N9 f (m7 e) h
   . unfold i5 u0;simp only [y6,↓reduceIte];exact N9 f (m7 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold i5 u0;simp only [y6,ac,↓reduceIte];exact Ac f (fun w hw=>(o w hw).sub) y v (m7 e) h
    . unfold i5 u0;simp only [y6,↓reduceIte];exact Ac f (fun w hw=>(o w hw).sub) y v (m7 e) h
   | succ k =>
    intro nb ls pz zs ws f o z e h
    have m:ws.length <= k+4:=by
     have hc:=m8 (m7 e);rw [List.toFinset_card_of_nodup f,List.length_map] at hc;omega
    apply Ps (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o m
    rw [ad]
    by_cases hg:ws.map F.tt=[target]
    . left;simp [Ba,hg]
    . right;obtain ⟨c,nb',l,zs',hle',hnc,n,j,i⟩:=Qq hp u f o z e h hg;unfold m1;simp only [u4]
      by_cases q:(!nb||beq ws.length (k+4))=true
      . simp only [q,↓reduceIte] at l ⊢;obtain ⟨r,rfl,t⟩:=l;have s:beq (b6 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [s,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,t,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
      . simp only [q,ac,↓reduceIte,ao,List.any_map,Function.comp_def,ad,List.any_eq_true] at l ⊢;rcases l with ⟨rfl,t⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,t,ih true c.ls c.pz zs' c.ws hnc n j i hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
def v6 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*v6 tt rest
def v7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*v7 tt rest
lemma Op (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  E5 (v6 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [v6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v6;have f:(if beq (land tt p.1) 0 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n1];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*v6 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [Nat.beq_eq,i1] using he
    | succ l =>
     rw [n0]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*v6 tt e)/64 =
       v6 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Oq (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  E5 (v7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [v7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v7;have f:(if beq (land tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n1];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*v7 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [Nat.beq_eq,i1] using he
    | succ l =>
     rw [n0]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*v7 tt e)/64 =
       v7 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma E4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List F} (o:∀ w ∈ ws,d0 M pairs lanes w) (i:ws.length <= 63) :
  e6 ws < 64^lanes.length /\
  ∀ l < lanes.length,b3 (e6 ws) l=g1 ws l/\g1 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e6,g1,I1],by simp [g1]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d0 M pairs lanes x:=fun x hx=>o x (List.mem_cons_of_mem _ hx);have ⟨n,h⟩:=ih m (by simp only [List.length_cons] at i;omega);have f:=p3 k
  have j:=N2 lanes.length w.c (e6 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [List.length_cons] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b3 (w.c+e6 e) l=b3 w.c l+g1 e l /\
   b3 w.c l+g1 e l <= e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i2:ℕ:=36
def a8:ℕ:=68719476735
def h8:ℕ:=33023058182
lemma Rq:a8=2^i2 - 1:=by decide +kernel
lemma x7 (r:ℕ):a8.testBit r=decide (r < i2):=by
 rw [Rq,au]
def Bg:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Ub (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def w5:List (List Bool):=Bg.map Ub
def O:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def D3 (M:ℕ):Finset ℕ:=(O.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def b5 (M k:ℕ):Prop:=¬ j1 (e4 M) (e8 M) (h8&&&M) k 1 (D3 M)
def C2 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:F):Bool :=
 beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M &&
 beq w.lo (q3 pairs w.tt)&&beq w.hi (q2 pairs w.tt) &&
 beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1) &&
 beq w.a0 (xor w.s1 w.s0) &&
 beq w.a (v6 w.tt lanes)&&beq w.b (v7 w.tt lanes) &&
 beq w.c (lor w.a w.b)&&beq w.nc (xor (m3 lanes.length) w.c)
def D4 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):F :=
 let lo:=q3 pairs w
 let hi:=q2 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=v6 w lanes
 let b:=v7 w lanes
 let c:=lor a b
 let nc:=xor (m3 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r8:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r8 xs acc else r8 xs (x::acc)
lemma I0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (h:C2 M pairs lanes w=true):d0 M pairs lanes w:=by
 unfold C2 at h;simp only [af,Bool.not_eq_true',Nat.beq_eq,i1,g7,q8] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Op w.tt lanes
 . rw [hb];exact Oq w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f3 (F:List (List Bool)) (i:ℕ):ℕ:=u5 (F.map fun w=>w.getD i false)
theorem Qb (F:List (List Bool)) (i r:ℕ) :
  (F.map fun w=>w.getD i false).getD r false=(F.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases F[r]? <;> simp
theorem t9 (F:List (List Bool)) (i r:ℕ) :
  (f3 F i).testBit r=(F.getD r []).getD i false:=by
 rw [f3,P6,Qb]
theorem Q2 {F:List (List Bool)} {r:ℕ} (h:r < F.length):F.getD r [] ∈ F:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem Q1 {F:List (List Bool)} {r:ℕ} (h:F.length <= r):F.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Qd {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Qc {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Ay (F:List (List Bool)) (g:Gate) (r:ℕ) :
  (F.map (fun w=>step w g)).getD r []=if r < F.length then step (F.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < F.length
 . simp [h]
 . simp [h]
theorem Q7 {F:List (List Bool)} {L:ℕ} (hl:∀ w ∈ F,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f3 (F.map (fun w=>step w g)) i=f3 F i:=by
 apply ar;intro r;rw [t9,t9,Ay]
 by_cases h:r < F.length
 . simp only [h,↓reduceIte];rw [Qd (by rw [hl _ (Q2 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [Q1 (Nat.le_of_not_lt h)]
theorem Qs {F:List (List Bool)} {L:ℕ} (hl:∀ w ∈ F,w.length=L) {i:ℕ}
  (hi:L <= i):f3 F i=0:=by
 apply ar;intro r;rw [t9,Nat.zero_testBit]
 by_cases h:r < F.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (Q2 h)];exact hi)
 . rw [Q1 (Nat.le_of_not_lt h)];rfl
theorem Sb {F:List (List Bool)} (hN:F.length=i2) (i r:ℕ) (hr:i2 <= r) :
  (f3 F i).testBit r=false:=by
 rw [t9,Q1 (by omega)];rfl
lemma Bd {x:ℕ} (hx:∀ r,i2 <= r->x.testBit r=false):x&&&a8=x:=by
 apply ar;intro r;rw [ap,x7]
 by_cases h:r < i2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Bh {x:ℕ} (hx:∀ r,i2 <= r->x.testBit r=false):x|||a8=a8:=by
 apply ar;intro r;rw [aq,x7]
 by_cases h:r < i2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def Q8 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
theorem v9 {F:List (List Bool)} {L:ℕ} (hl:∀ w ∈ F,w.length=L)
  (hN:F.length=i2) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i2->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(F.getD r []).getD i false)) /\
   (i2 <= r->z.testBit r=false)) :
  f3 (F.map (fun w=>step w g)) L=z:=by
 apply ar;intro r;rw [t9,Ay]
 by_cases h:r < F.length
 . simp only [h,↓reduceIte];have:=Qc (w:=F.getD r []) (g:=g);rw [hl _ (Q2 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Bj:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def u3 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Bj g.op).length
lemma Nt (C:Circuit):u3 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold u3 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Qu {F:List (List Bool)} {L:ℕ} (hl:∀ w ∈ F,w.length=L)
  (hN:F.length=i2) (av:Finset ℕ) (e:∀ i,i6 a8 av (f3 F i))
  (g:Gate) (hg:Q8 g) :
  ∃ z,(i6 a8 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e4 a8 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ e8 a8 a)) /\
   f3 (F.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Sb hN;have n:∀ r,i2 <= r->a8.testBit r=false:=fun r hr=>by rw [x7];simp;omega
 have hmk':∀ r,r < i2->a8.testBit r=true:=fun r hr=>by rw [x7];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨a8,Or.inl (Or.inr (Or.inl rfl)),v9 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),v9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a8,Or.inl (Or.inr (Or.inl rfl)),v9 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f3 F i,Or.inl (e i),v9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [t9,GateOp.eval],hi i r⟩
  . refine ⟨f3 F i,Or.inl (e i),v9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [t9,GateOp.eval],hi i r⟩
  . refine ⟨a8^^^f3 F i,?_,v9 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a8^^^f3 F i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a8^^^f3 F i=a8
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f3 F i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,t9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f3 F i&&&f3 F j,?_,v9 hl hN _ _ ?_⟩
    . by_cases k:f3 F i&&&f3 F j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f3 F i&&&f3 F j=a8
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,Nat.and_comm,Bd (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,Bd (hi i)];exact e i
            . by_cases he:f3 F i=f3 F j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t9,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f3 F i|||f3 F j,?_,v9 hl hN _ _ ?_⟩
    . by_cases k:f3 F i|||f3 F j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f3 F i|||f3 F j=a8
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,Nat.or_comm,Bh (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,Nat.or_zero];exact e i
            . rw [hj1,Bh (hi i)] at f;exact absurd rfl f
            . by_cases he:f3 F i=f3 F j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t9,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a8^^^f3 F i,?_,v9 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a8^^^f3 F i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a8^^^f3 F i=a8
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f3 F i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,t9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def E7 (gs:List Gate) (F:List (List Bool)):List (List Bool) :=
 gs.foldl (fun F g=>F.map (fun w=>step w g)) F
theorem Rj (gs:List Gate) :
  ∀ F,E7 gs F=F.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro F;simp [E7]
 | cons g gs ih=>intro F;show E7 gs (F.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Rk (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,Q8 g)
  (n:tgt≠0) (m:tgt≠a8) :
  ∀ (L:ℕ) (F:List (List Bool)) (av:Finset ℕ),(∀ w ∈ F,w.length=L)->F.length=i2 ->
   (∀ i,i6 a8 av (f3 F i))->∀ o,f3 (E7 gs F) o=tgt ->
   j1 (e4 a8) (e8 a8) tgt gs.length (u3 gs) av:=by
 induction gs with
 | nil =>
  intro L F av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L F av hl hN e o ho;obtain ⟨z,hz,h⟩:=Qu hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ F.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 l]
  have hN':(F.map (fun w=>step w g)).length=i2:=by simp [hN]
  have f:u3 gs <= u3 (g::gs):=by
   unfold u3;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,i6 a8 av (f3 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [Q7 hl g hi];exact e i
    exact Or.inl (z7 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,i6 a8 (insert z av) (f3 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Q7 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,p,z,hz,
     z7 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,i6 a8 (insert z av) (f3 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Q7 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:u3 (g::gs)=u3 gs+1:=by
     unfold u3;rw [List.filter_cons,if_pos (by simp [Bj,k])];simp
    have j:u3 (g::gs) - 1=u3 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Td:w5.length=i2:=by decide +kernel
lemma Bi:∀ w ∈ w5,w.length=12:=by decide +kernel
lemma Al:h8≠0/\h8≠a8/\h8&&&a8=h8:=by decide +kernel
lemma Se:(List.range 12).all (fun i =>
 let x:=f3 w5 i
 beq x 0||beq x a8||(O.map (fun u=>land u a8)).contains x)=true:=by decide +kernel
def H5 (i j w:Nat):Nat :=
 G3 (Nat.pow 2 i) fun pi=>G3 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma qA (i j w:Nat):H5 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold H5;rw [y6,y6,J1,J1];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Pb (i j w k:Nat) :
  (H5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [qA]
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
def k4:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>H5 i j (k4 xs w)
def O8:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (O8 xs)
theorem D6 (xs:List (Nat×Nat)) (w k:Nat) :
  (k4 xs w).testBit k=w.testBit (O8 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Pb i j _ k).trans (ih _)
theorem Oz (xs:List (Nat×Nat)):Function.Injective (k4 xs):=by
 intro x y eq;apply ar;intro k;obtain ⟨j,rfl⟩:=(O8 xs).surjective k;simpa only [D6] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Oy (xs:List (Nat×Nat)) (a b:Nat) :
  k4 xs (a&&&b)=k4 xs a&&&k4 xs b:=by
 apply ar;intro j;simp only [D6,ap]
theorem Ph (xs:List (Nat×Nat)) (a b:Nat) :
  k4 xs (a|||b)=k4 xs a|||k4 xs b:=by
 apply ar;intro j;simp only [D6,aq]
theorem Pa (xs:List (Nat×Nat)) (a b:Nat) :
  k4 xs (a^^^b)=k4 xs a^^^k4 xs b:=by
 apply ar;intro j;simp only [D6,Nat.testBit_xor]
theorem Os (xs:List (Nat×Nat)):k4 xs 0=0:=by
 apply ar;intro j;simp [D6]
theorem Y9 (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j1 (e4 m) (e8 m) g k nu s ->
  j1 (e4 (k4 xs m)) (e8 (k4 xs m))
   (k4 xs g) k nu (s.image (k4 xs)):=by
 let f:=k4 xs;have fi:Function.Injective f:=Oz xs;have z0:f 0=0:=Os xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Oy xs a b))
      . rcases Finset.mem_singleton.mp h with rfl;exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Ph xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ i
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl;exact Finset.mem_singleton.mpr (Pa xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ i
def j6 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def N (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j1 (e4 M) (e8 M) (h8&&&M) k 1 (j6 M A)
def y3:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::y3 xs (am/2) else y3 xs (am/2)
def B (am:ℕ):List ℕ:=y3 O am
theorem Ou {M k:ℕ} (h:b5 M k):N M O k:=h
theorem Ad {M k:ℕ} (h:N M O k):b5 M k:=h
theorem Rn {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j6 M A ⊆ j6 M A':=by
 intro x hx;simp only [j6,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Z0 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':N M A' k):N M A k :=
 fun hb=>h' (B5 hb (Rn h))
theorem Ok {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':N M A' k):N M A k :=
 Z0 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem H4 (L:List ℕ):∀ (am a:ℕ),a ∈ y3 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [y3] at ha
 | cons x xs ih =>
  intro am a ha;simp only [y3] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Nv (am:ℕ) {M k:ℕ} (h:b5 M k):N M (B am) k :=
 Z0 (fun a ha=>H4 O am a ha) h
def Z (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j6 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l8 (e4 M) (e8 M) (h8&&&M) 1 0 zs S
theorem M8 {M K:ℕ} {A:List ℕ} (h:Z M A K []) :
  N M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Pg hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Pr (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f;intro r hr;rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f;intro x hx;have h:=hS hx;simp only [j6,Finset.mem_filter,List.mem_toFinset,List.mem_map] at h ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=h;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [ad,beq_iff_eq,List.contains_iff_mem] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def E8 (M:ℕ) (req:List ℕ) (l:List F):Bool :=
 req.all (fun r=>(l.map F.tt).contains (land r M))
def k3 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List F :=
 let pairs:=t1 M target (List.range i2)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r8 raw []).map (D4 pairs lanes)
def v5 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List F)
  (A:List ℕ):Bool :=
 let pairs:=t1 M target (List.range i2)
 beq (land M a8) M &&
 beq target (land h8 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (g0 lanes.length) &&
 beq i (j9 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h8 p.1) 0&&!beq (land h8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map F.tt).Nodup &&
 e.all (C2 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map F.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def a1 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=t1 M target (List.range i2)
 beq (land M a8) M &&
 beq target (land h8 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (g0 lanes.length) &&
 beq h (j9 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h8 p.1) 0&&!beq (land h8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem Pm (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List F)
  (A:List ℕ) :
  v5 M target f m60 h i K lanes e A =
   (a1 M target f m60 h i K lanes &&
   decide (e.map F.tt).Nodup &&
   e.all (C2 M (t1 M target (List.range i2)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map F.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem At:∀ (xs acc:List ℕ) (y:ℕ),y ∈ r8 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [r8]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc;rw [r8,if_pos hc,ih,List.mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [r8,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Pn:∀ (xs acc:List ℕ),acc.Nodup->(r8 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [r8];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [r8,if_pos hc];exact ih acc h
  . rw [r8,if_neg hc];exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Ua (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(D4 pairs lanes w).tt=w:=rfl
theorem Rg (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (D4 pairs lanes)).map F.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Ua]
theorem Bb (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (k3 M target lanes A).map F.tt =
   r8 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Rg _ _ _
theorem Qt {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  C2 M pairs lanes (D4 pairs lanes y)=true:=by
 unfold C2 D4;simp only [hy,h0,h1,ah,Nat.beq_refl,an]
theorem Az {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:F}
  (hw:w ∈ k3 M target lanes A) :
  ∃ x ∈ A,w=D4 (t1 M target (List.range i2)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [k3,List.mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(At _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,af,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem O6 {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a1 M target e m60 f i K lanes=true) :
  v5 M target e m60 f i K lanes (k3 M target lanes A) A=true:=by
 rw [Pm,h,ai];simp only [af,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Bb];exact Pn _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Az hw;exact Qt (by rw [i1,i1,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((k3 M target lanes A).map F.tt).contains (land x M))=true
   rw [Bb]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply List.contains_iff_mem.mpr;apply (At _ _ _).mpr;left;simp only [List.mem_filter,List.mem_map,af,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Az hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Ro ha hl
theorem Ot {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req :=
 fun zs S j hS f i =>
  h zs S j hS (fun r hr=>f r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) i
theorem Np {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K) :
  Z M A K req:=by
 intro zs S f hS _ e;exact h (B5 (H6 (Y7 (m7 e)) f (le_refl 1)) hS)
theorem As {M target qc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List F}
  {A req:List ℕ}
  (zp:v5 M target qc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>E8 M req l&&u9 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l8 (e4 M) (e8 M) target 1 0 zs (l.map F.tt).toFinset) :
  Z M A K req:=by
 unfold v5 at zp
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i1,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,qg⟩,qf⟩,hngoal⟩,qb⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have xa:target≠0:=fun he=>by simp [he] at qg
 have qz:target≠M:=fun he=>by simp [he] at qf
 let pairs:=t1 M target (List.range i2)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=P1 M target (List.range i2)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j1 (e4 p.1) (e8 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,qo⟩,qn⟩,qi⟩,_⟩:=zg p hp
  have z0:target&&&p.1=h8&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,ze]
  refine ⟨ze,?_,?_,qi,?_⟩
  . rw [z0];intro he;simp [he] at qo
  . rw [z0];intro he;simp [he] at qn
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy qp qa;rw [<- i] at qa;let l:=v.filter (fun w=>decide (w.tt ∈ S));have zu:l ∈ v.sublists:=List.mem_sublists.mpr List.filter_sublist
 have z1:(l.map F.tt).Nodup:=by
  have qh:(l.map F.tt).Sublist (v.map F.tt):=List.Sublist.map F.tt List.filter_sublist;exact zi.sublist qh
 have f:∀ w ∈ l,d0 M pairs lanes w:=fun w hw =>
  I0 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map F.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qx⟩,rfl⟩;exact qx
  . intro qm;have zj:=zy qm;simp only [j6,Finset.mem_filter,List.mem_toFinset,List.mem_map] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,qv,qu⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 qv
    . exact absurd h1 qu
    . obtain ⟨w,qd,zk⟩:=List.mem_map.mp m;exact ⟨w,⟨qd,zk.symm ▸ qm⟩,zk⟩
 have hpor':l8 (e4 M) (e8 M) target 1 0 zs (l.map F.tt).toFinset:=zo ▸ qa;have htr':=m7 hpor'
 have zq:l.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup z1,List.length_map] at this;omega
 have ql:=H0 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=E4 f (by omega)
 have z2:=k9 lanes.length (j9 K lanes) (e6 l) ql.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=t _ m;rw [ql.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:p8 (fun M'=>j6 M' A) lanes K 1 (k - e6 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have xi:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,ql.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,qe⟩:=List.mem_map.mp (zc w zl)
  have qw:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- qe,Nat.and_assoc,Nat.and_comm M _,xi.1]
  rw [qw]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have qk:(k - e6 l)&&&j=j:=by
  rw [zw];exact D7 (avM_fn:=fun M'=>j6 M' A) z z1 f zv htr' o
 have xh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=B3 s f htr';rw [hl,y2] at h1
    have zt:0 < pairs.length:=by
     have qr:∃ b < i2,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply xa;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i2
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have qj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,qj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,x7] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     have qs:∃ b < i2,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply qz;apply ar;intro b
      by_cases hb':b < i2
      . by_cases y:M.testBit b=true
        . have qy:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [qy,y]
        . have qj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,qj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,x7] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     obtain ⟨p,qi,xf,xe⟩:=qr;obtain ⟨q,xd,xc,xb⟩:=qs
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,O1,E3,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨qi,xf,xe⟩,q,⟨xd,xc,xb⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xg:u9 m60 j k K l=true:=by
  unfold u9;simp only [xh,ah,ai,af,Nat.ble_eq,Nat.beq_eq,i1];refine ⟨⟨⟨zq,qk⟩,?_⟩,?_⟩
  . rw [qb]
    cases qt:beq l.length (K+1)
    . simp only [ah];exact B3 s f htr'
    . simp only [ag];exact z6 s z1 f htr' o (Nat.beq_eq.mp qt)
  . split_ifs with h
    . rw [qb];exact N4 s z1 f htr' o h
    . rfl
 have zr:E8 M req l=true:=by
  simp only [E8,List.all_eq_true,i1,List.contains_iff_mem];intro r hr;have qq:=qp r hr;rw [<- zo] at qq;exact List.mem_toFinset.mp qq
 have zn:l ∈ v.sublists.filter (fun l=>E8 M req l&&u9 m60 j k K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,xg]⟩
 exact zz l zn zs o hpor'
theorem Oe {M target zc m60 m j K:ℕ} {lanes:List (ℕ×ℕ)} {e:List F}
  {A:List ℕ}
  (zp:v5 M target zc m60 m j K lanes e A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (zr:u9 m60 m j K e=true ->
   !i5 M target zc m60 m K true 0 (Nat.sub j (e6 e)) e=true) :
  Z M A K A:=by
 unfold v5 at zp
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i1,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zi,r⟩,qa⟩,zz⟩,zu⟩,zo⟩,zh⟩,zv⟩,hK15⟩,zj⟩,
  f⟩,zk⟩,ze⟩,z0⟩:=zp
 have ql:target≠0:=fun he=>by simp [he] at qa
 have qk:target≠M:=fun he=>by simp [he] at zz
 let pairs:=t1 M target (List.range i2)
 have o:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=P1 M target (List.range i2)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j1 (e4 p.1) (e8 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zf,qj⟩,qi⟩,qb⟩,_⟩:=zj p hp
  have z2:target&&&p.1=h8&&&p.1:=by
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
 have k:∀ w ∈ e,d0 M pairs lanes w:=fun w hw=>I0 (zk w hw)
 have qd:(e.map F.tt).toFinset=S:=by
  rw [<- qe];ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qu⟩,rfl⟩;exact qu
  . intro qh;have zl:=zw qh;simp only [j6,Finset.mem_filter,List.mem_toFinset,List.mem_map] at zl;rcases zl with ⟨⟨u,z,rfl⟩,qs,qr⟩;rcases ze u z with (h0 | h1) | t
    . exact absurd h0 qs
    . exact absurd h1 qr
    . obtain ⟨w,zy,zm⟩:=List.mem_map.mp t;exact ⟨w,⟨zy,zm.symm ▸ qh⟩,zm⟩
 have hpor':l8 (e4 M) (e8 M) target 1 0 zs (e.map F.tt).toFinset:=qd ▸ zx;have htr':=m7 hpor'
 have zq:e.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup f,List.length_map] at this;omega
 have qg:=H0 K lanes (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zn:=E4 k (by omega)
 have za:=k9 lanes.length (j9 K lanes) (e6 e) qg.1 zn.1 (fun idx i=>by
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have:=y _ t;rw [qg.2 idx i,(zn.2 idx i).1];have:=(zn.2 idx i).2;omega)
 have zg:p8 (fun M'=>j6 M' A) lanes K 1 (j - e6 e) e:=by
  rw [zv];refine ⟨za.1,fun idx i=>?_⟩
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have xd:=s _ t;have hlb:=y _ t;rw [za.2 idx i,qg.2 idx i,(zn.2 idx i).1];have hsl:=(zn.2 idx i).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,z,zd⟩:=List.mem_map.mp (z0 w hw)
  have qt:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zd,Nat.and_assoc,Nat.and_comm M _,xd.1]
  rw [qt]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have qf:(j - e6 e)&&&m=m:=by
  rw [zh];exact D7 (avM_fn:=fun M'=>j6 M' A) s f k zg htr' v
 have xc:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=B3 o k htr';rw [hl,y2] at h1
    have zt:0 < pairs.length:=by
     have qo:∃ b < i2,M.testBit b=true/\target.testBit b=true:=by
      by_contra zb;push Not at zb
      apply ql;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i2
      . by_cases z1:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (zb b hb' z1)
        . have qc:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,ap,qc,Bool.and_false]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,x7] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,Bool.and_false]
     have qp:∃ b < i2,M.testBit b=true/\target.testBit b=false:=by
      by_contra zb;push Not at zb
      apply qk;apply ar;intro b
      by_cases hb':b < i2
      . by_cases z1:M.testBit b=true
        . have qv:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (zb b hb' z1)
           . rfl
          rw [qv,z1]
        . have qc:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,ap,qc,Bool.and_false]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,x7] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,Bool.and_false]
     obtain ⟨p,qb,xa,qz⟩:=qo;obtain ⟨q,qy,qx,qw⟩:=qp
     have t:(p,q) ∈ pairs:=by
      simp only [pairs,O1,E3,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨qb,xa,qz⟩,q,⟨qy,qx,qw⟩,rfl⟩
     exact List.length_pos_of_mem t
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xb:u9 m60 m j K e=true:=by
  unfold u9;simp only [xc,ah,ai,af,Nat.ble_eq,Nat.beq_eq,i1];refine ⟨⟨⟨zq,qf⟩,?_⟩,?_⟩
  . rw [zo]
    cases qq:beq e.length (K+1)
    . simp only [ah];exact B3 o k htr'
    . simp only [ag];exact z6 o f k htr' v (Nat.beq_eq.mp qq)
  . split_ifs with h
    . rw [zo];exact N4 o f k htr' v h
    . rfl
 have h1:=Ag (avM_fn:=fun M'=>j6 M' A) ql qk o s K true 0
  (j - e6 e) zs e f k zg hpor' v
 rw [<- zu,<- zo,<- zh] at h1;have h2:=zr xb;change !i5 M target zc m60 m K true 0 (j - e6 e) e=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem G5 {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a1 M target e m60 f h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:([⟨0,Nat.sub h (e6 (k3 M target lanes A)),k3 M target lanes A⟩]:List g9).all
   (fun s=>!i5 M target e m60 f K true s.ls s.pz s.ws)=true) :
  Z M A K A :=
 Oe (O6 j) hL (fun _=>by simpa using i)
theorem Og {K m:ℕ}
  (e:O.all (fun x=>(land x a8==x)&&(x != 0)&&(x != a8))=true)
  (h:Z a8 (B m) K (B m)) (zs:List ℕ) (hk:zs.length <= K) :
  ¬ l8 (e4 a8) (e8 a8) h8 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a8=x/\x≠0/\x≠a8:=by
  have hp:=List.all_eq_true.mp e x (H4 O m x hx);simpa [af,i1,and_assoc] using hp
 have ht:h8&&&a8=h8:=Al.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=List.mem_toFinset.mp hx;have hp:=valid hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact List.mem_toFinset.mpr hx
theorem b4 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':N M A' k):N M A k:=Ok h h'
theorem Y (am:ℕ) {M k:ℕ} (h:b5 M k):N M (B am) k:=Nv am h
theorem a7 {M k:ℕ} (h:b5 M k):N M O k:=h
theorem b8 {M k:ℕ} (h:N M O k):b5 M k:=h
theorem c8 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=Pr w hA h1 h2
theorem c7 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req:=Ot e h
theorem J2 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K):Z M A K req:=Np req h
theorem k8 {M K:ℕ} {A:List ℕ} (h:Z M A K []):N M A K:=M8 h
theorem i3 {a b:Bool} (h:(a&&b)=true):a=true:=(af a b ▸ h).1
theorem f9 {a b:Bool} (h:(a&&b)=true):b=true:=(af a b ▸ h).2
theorem J {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=i3 (i3 (i3 h))
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=f9 (i3 (i3 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=f9 (i3 h)
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=f9 h
def I8 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Y5 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ I8 M A<->x ∈ j6 M A:=by
 simp only [I8,j6,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  af,Bool.not_eq_true',Nat.beq_eq,i1]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def V (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::V (n/4096)
def U (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 beq (k4 xs M) M' &&
 beq (k4 xs (land h8 M)) (land h8 M') &&
 (I8 M A).all (fun x=>(I8 M' A').contains (k4 xs x))
theorem X {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:U xs M M' A A'=true)
  (h:N M' A' k):N M A k:=by
 unfold U at e;simp only [af,Nat.beq_eq,i1,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=Y9 xs M (h8&&&M) k 1 (j6 M A) hb;rw [hM,hT] at hb';apply h;apply B5 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Y5.mp (f x (Y5.mpr hx))
lemma O4:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(y3 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e
  unfold y3
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (H4 xs (m/2) x f),O4 xs (m/2) e.2⟩
  . exact O4 xs (m/2) e.2
def f1 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 beq (land M_sub a8) M_sub &&
 !beq (land h8 M_sub) 0 &&
 !beq (land h8 M_sub) M_sub &&
 ble K ((A.filter (fun u=>e7 M_sub u)).length+K_sub)
theorem f4 {M_sub K_sub K m:ℕ}
  (r:O.all (fun x=>(land x a8==x)&&(x != 0)&&(x != a8))=true)
  (za:O.Nodup)
  (e:f1 M_sub K_sub K (B m)=true)
  (hL:N M_sub (B m) K_sub) :
  Z a8 (B m) K (B m):=by
 unfold f1 at e;simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i1] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:h8&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:h8&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:h8&&&a8=h8:=Al.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a8=x/\x≠0/\x≠a8:=by
  have hp:=List.all_eq_true.mp r x (H4 O m x hx);simpa [af,i1,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [j6,Finset.mem_filter,List.mem_toFinset,List.mem_map] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx;have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=m7 n
 have j:∀ t ∈ (B m).toFinset,i6 M_sub (j6 M_sub (B m)) (t&&&M_sub):=by
  intro t o;have hu:=List.mem_toFinset.mp o
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=Y6 l z2 z1 zs 1 (B m).toFinset (j6 M_sub (B m)) z0 j;have s:(B m).Nodup:=O4 O m za
 have i:((B m).toFinset.filter (fun w=>e7 M_sub w=true)) =
   ((B m).filter (fun w=>e7 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>e7 M_sub w=true)).card =
   ((B m).filter (fun w=>e7 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc <= K_sub:=by omega
 exact hL (H6 zb f (le_refl 1))
def B6 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List F->List ℕ->ℕ->ℕ->ℕ->List F->List g9
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List g9) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List g9) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (q0 m60 l) (beq len K))
       (beq (b6 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List g9) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List g9)
       (Bool.rec (motive:=fun _=>List g9) []
        (B6 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List g9) []
       (G3 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List g9) []
         (G3 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List g9) []
           (B6 m60 e K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def q7 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List F):List g9 :=
 B6 m60 f K req M e (C4 true e) 0 h 0 []
lemma Qr (l1 l2:List F):e6 (l1++l2)=e6 l1+e6 l2:=by
 induction l1 with
 | nil=>simp [e6]
 | cons w ws ih=>change w.c+e6 (ws++l2)=(w.c+e6 ws)+e6 l2;omega
lemma Rl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:d0 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,p5,p4];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma N0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List F} (e:∀ w ∈ ws,d0 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r) :
  (b6 d ws).testBit r=false:=by
 rw [l3];simp only [List.any_eq_false];intro w hw;have h1:=Rl (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,ap,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma Y8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List F} (f:∀ w ∈ ws,d0 M pairs lanes w) (h:b6 false ws=2^pairs.length - 1) :
  b6 true ws=2^pairs.length - 1:=by
 apply ar;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,l3,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [l3,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,ap,af] at e;exact e.2
 . have i:pairs.length <= r:=by omega
   rw [N0 f r i,au];simp [hr]
lemma Y3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List F} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d0 M pairs lanes w) (f:∀ w ∈ ws,d0 M pairs lanes w)
  (e:b6 true (l1++l2)=2^pairs.length - 1) :
  lor (b6 true l1) (b6 true ws)=2^pairs.length - 1:=by
 apply ar;intro r;change ((b6 true l1)|||(b6 true ws)).testBit r=_;rw [aq]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,x6,aq,ad] at hf;rcases hf with h1 | h2
   . rw [h1,ak]
   . rw [l3,List.any_eq_true] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(b6 true ws).testBit r=true:=by
      rw [l3,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length <= r:=by omega
   rw [N0 h r j,N0 f r j,au];simp [hr]
lemma Oo {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K <= 15) (h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K)
  {p q:List F} (l:∀ w ∈ p,d0 M pairs lanes w) (n:∀ w ∈ q,d0 M pairs lanes w)
  (s:(p++q).length <= K+1)
  (hg:(j9 K lanes - e6 (p++q))&&&g0 lanes.length=g0 lanes.length) :
  (j9 K lanes - e6 p)&&&g0 lanes.length=g0 lanes.length:=by
 have t:=H0 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,d0 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=E4 m (by omega);have j:=E4 l (by simp at s;omega)
 have i:=k9 lanes.length (j9 K lanes) (e6 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=k9 lanes.length (j9 K lanes) (e6 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [x2 lanes.length _ i.1] at hg;rw [x2 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:g1 p idx <= g1 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [g1]
  | cons w ws ih=>simp only [List.cons_append,g1];exact Nat.add_le_add_left ih _
 omega
lemma Y4 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (zt:K <= 15) (zi:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K) :
  ∀ (ws acc l2:List F),
   l2.Sublist ws ->
   ((acc.reverse++ws).map F.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d0 M pairs lanes w) ->
   E8 M req (acc.reverse++l2)=true ->
   u9 (2^pairs.length - 1) (g0 lanes.length) (j9 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j9 K lanes - e6 (acc.reverse++l2),acc.reverse++l2⟩:g9) ∈
    B6 (2^pairs.length - 1) (g0 lanes.length) K req M ws (C4 true ws)
     acc.length (j9 K lanes - e6 acc.reverse) (b6 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold u9 at q;simp only [af,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,i1] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:b6 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Y8 o hnc
  unfold B6
  have zh:(!acc.isEmpty&&beq (b6 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (q0 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (b6 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d6,ac,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d6,↓reduceIte];have zs:acc.length=K:=Nat.beq_eq.mp h2;simp [zs] at zr;exact zr
   . simp only [d6,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [zh]
  change (⟨0,j9 K lanes - e6 acc.reverse,acc.reverse⟩:g9) ∈
   Bool.rec (motive:=fun _=>List g9) [] [⟨0,j9 K lanes - e6 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (q0 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (b6 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,d0 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:d0 M pairs lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d0 M pairs lanes x:=fun x hx=>o x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have zl:∀ x ∈ acc.reverse++l2,d0 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold u9 at i;simp only [af,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,i1] at i
  have l:b6 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Y8 zl hnc
  rw [Qp true (w::ws)];unfold B6;simp only [List.mem_append]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=List.any_eq_true.mp zd;have f:=List.all_eq_true.mp z1 r zm;rw [List.contains_iff_mem] at f;have zb:land r M=w.tt:=Nat.beq_eq.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [List.map_cons,List.nodup_cons] at zj;rw [List.map_append,List.mem_append] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((List.Sublist.map F.tt hsub').subset za)
   have k:lor (b6 true acc.reverse) (b6 true ws)=2^pairs.length - 1 :=
    Y3 hsub' h j l
   simp only [v,k,Nat.beq_refl,d6,ac,↓reduceIte]
   have hnd':((acc.reverse++ws).map F.tt).Nodup:=by
    have u:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zf.sublist (u.map F.tt)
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
    rw [List.reverse_cons,Qr];change e6 acc.reverse+(w.c+0)=_;omega
   have ze:Nat.sub (j9 K lanes - e6 acc.reverse) w.c =
     j9 K lanes - e6 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,d0 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',d0 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(j9 K lanes - e6 (w::acc).reverse)&&&g0 lanes.length =
     g0 lanes.length:=by
    apply Oo zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (b6 true acc.reverse) w.s1=b6 true (w::acc).reverse:=by
    rw [List.reverse_cons,x6];change (b6 true acc.reverse)|||w.s1=(b6 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (b6 true (w::acc).reverse) (b6 true ws)=2^pairs.length - 1:=by
    apply Y3 hsub' m j;rw [n];exact l
   simp only [s,d6,↓reduceIte,y6,ze,i1,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map F.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,d0 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
theorem Pi {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List F}
  {A req:List ℕ}
  (za:v5 M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (zn:(q7 m60 j f K req M k).all
   (fun s=>!i5 M target z m60 j K true s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 have zv:=za;unfold v5 at za
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i1,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have qc:target≠0:=fun he=>by simp [he] at zt
 have qb:target≠M:=fun he=>by simp [he] at zr
 let pairs:=t1 M target (List.range i2)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=P1 M target (List.range i2)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j1 (e4 p.1) (e8 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,qd⟩,_⟩:=t p hp
  have o:target&&&p.1=h8&&&p.1:=by
   rw [zq,Nat.and_assoc,Nat.and_comm M p.1,z1]
  refine ⟨z1,?_,?_,qd,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,d0 M pairs lanes w:=fun w hw=>I0 (zb w hw);apply As zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
 have zc:(⟨0,f - e6 l,l⟩:g9) ∈ q7 m60 j f K req M k:=by
  unfold q7;rw [zf,q,r]
  have h1:=Y4 zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [e6,b6] using h1
 have zd:∀ w ∈ l,d0 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map F.tt).Nodup:=m.sublist (i.map F.tt);have htr':=m7 hpor'
 have hcard_l:l.length <= K+1:=by
  have:=m8 htr';rw [List.toFinset_card_of_nodup zg,List.length_map] at this;omega
 have zw:=H0 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=E4 zd (by omega)
 have x:=k9 lanes.length (j9 K lanes) (e6 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:p8 (fun M'=>j6 M' A) lanes K 1 (f - e6 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have qe:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=List.mem_map.mp (z0 w (i.subset hw))
  have qa:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,Nat.and_assoc,Nat.and_comm M _,qe.1]
  rw [qa]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Ag (avM_fn:=fun M'=>j6 M' A) qc qb zk n K true 0
  (f - e6 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=List.all_eq_true.mp zn ⟨0,f - e6 l,l⟩ zc;change !i5 M target z m60 j K true 0 (f - e6 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem b9 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:(q7 m60 e h K req M (k3 M target lanes A)).all
   (fun s=>!i5 M target f m60 e K true s.ls s.pz s.ws)=true) :
  Z M A K req :=
 Pi (O6 j) hL i
theorem c6 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:(q7 m60 e h K [] M (k3 M target lanes A)).all
   (fun s=>!i5 M target f m60 e K true s.ls s.pz s.ws)=true) :
  N M A K :=
 M8 (b9 j hL i)
theorem m0 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)}
  (j:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,b5 p.1 (p.2 - 1))
  (i:(q7 m60 e h K [] M (k3 M target lanes O)).all
   (fun s=>!i5 M target f m60 e K true s.ls s.pz s.ws)=true) :
  b5 M K :=
 Ad (c6 j (fun p hp=>Ou (hL p hp)) i)
theorem Nu {M target e m60 h i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List F}
  (hI:f=k3 M target lanes A)
  (k:a1 M target e m60 h i K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (j:([⟨0,Nat.sub i (e6 f),f⟩]:List g9).all
   (fun s=>!i5 M target e m60 h K true s.ls s.pz s.ws)=true) :
  Z M A K A:=by
 subst hI;exact G5 k hL j
theorem Ab {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {j:List F}
  (hI:j=k3 M target lanes A)
  (k:a1 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:(q7 m60 e h K [] M j).all
   (fun s=>!i5 M target f m60 e K true s.ls s.pz s.ws)=true) :
  N M A K:=by
 subst hI;exact c6 k hL i
noncomputable abbrev A4 (h target e m60 f k:ℕ) (s:g9):Bool :=
 !i5 h target e m60 f k true s.ls s.pz s.ws
noncomputable abbrev E6 (h target e m60 f k:ℕ) (q:Bool×g9):Bool :=
 !i5 h target e m60 f k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev a4 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (q7 M60 GD BI K req M (k3 M T L A)).all (A4 M T NG M60 GD K)
theorem Qi {K m60 u:ℕ} {masks:List ℕ}
  (z1:a1 a8 h8 u m60 0 0 K []=true)
  (v:O.all (fun x=>(land x a8==x)&&(x != 0)&&(x != a8))=true)
  (z0:(q7 m60 0 0 K [] a8 (k3 a8 h8 [] O)).all
   (fun s=>masks.any (fun m=>s.ws.map F.tt==B m))=true)
  (every:∀ m ∈ masks,Z a8 (B m) K (B m)) :
  b5 a8 K:=by
 have f:=O6 (A:=O) z1;have z:=f;unfold v5 at f
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,i1,q8,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,t⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=t1 a8 h8 (List.range i2)
 have o:∀ w ∈ k3 a8 h8 [] O,d0 a8 pairs [] w :=
  fun w hw=>I0 (j w hw)
 apply Ad;apply M8;apply As z a3;intro l hl zs hz hp;obtain ⟨i,p⟩:=List.mem_filter.mp hl;have r:l.Sublist (k3 a8 h8 [] O):=List.mem_sublists.mp i;obtain ⟨q,y⟩:=af _ _ ▸ p
 have n:(⟨0,0 - e6 l,l⟩:g9) ∈
   q7 m60 0 0 K [] a8 (k3 a8 h8 [] O):=by
  unfold q7
  have h1:=Y4 (lanes:=[]) z2 (fun _ h=>by cases h)
   (k3 a8 h8 [] O) [] l r
   (by simpa using k) (by simpa using o)
   (by simpa using q) (by simpa [t,g0,j9] using y)
  rw [t];simpa [e6,b6,g0,j9] using h1
 have h:=List.all_eq_true.mp z0 ⟨0,0 - e6 l,l⟩ n;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Og v (every m hm) zs hz hp
abbrev aw:=[(58902183990,10)]
abbrev ax:=[(920125494,9)]
abbrev ay:=[(54525952000,5)]
abbrev az:=B 4094
abbrev aF:=B 4031
abbrev aN:=B 4079
abbrev bc:=B 4091
abbrev bd:=B 3071
abbrev be:=B 2047
abbrev bf:=B 3967
abbrev bg:=B 4027
abbrev bh:=B 4063
abbrev bi:=B 3839
abbrev bj:=B 4087
abbrev bk:=B 3551
abbrev bl:=B 3583
abbrev bn:=B 3582
abbrev bo:=B 4093
abbrev bp:=B 3579
abbrev bq:=B 3575
abbrev br:=B 2031
abbrev bs:=B 4023
abbrev bt:=B 3581
abbrev bu:=B 3063
abbrev bv:=B 2015
abbrev bw:=B 3999
abbrev bx:=B 3963
abbrev bz:=B 3935
abbrev bL:=B 3039
abbrev bR:=B 3831
abbrev ca:=B 2039
abbrev cb:=B 3965
abbrev cc:=B 3959
abbrev cd:=B 3567
abbrev ce:=B 3966
abbrev cf:=B 3838
abbrev cg:=B 3070
abbrev ch:=B 2046
abbrev ci:=B 4030
abbrev cj:=B 4029
abbrev ck:=B 3837
abbrev cl:=B 3807
abbrev cm:=B 3067
abbrev cn:=B 3951
abbrev co:=B 2045
abbrev cp:=B 3835
abbrev cq:=B 3823
abbrev cr:=67645734912
abbrev cs:=0xfffffffffffffffffffffffff
abbrev ct:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cu:=0xfffffffffffffffffffffffffffffffffffffff
abbrev cv:=34905131040
abbrev cw:=17452565520
abbrev cx:=1056964608
abbrev cy:=0x7fffffffffffffff
abbrev cz:=58902187446
abbrev da:=16515072
abbrev db:=4363141380
abbrev dc:=0xffffffffffffffffffffffff
abbrev dd:=58902183990
abbrev de:=2181570690
abbrev df:=0x7ffffffffffffffffffffffff
abbrev dg:=59993193920
abbrev dh:=0xffffffffffffffff
abbrev di:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev dj:=0x7fffffffffffffffffffffffffffffffffff
abbrev dk:=258048
abbrev dl:=0x820820820820
abbrev dm:=1090785345
abbrev dn:=34469317808
abbrev dp:=24432869638
abbrev dq:=0x820820820820820820820820
abbrev dr:=0x6007417026436846c56066c768874970a64b44d40e44f7928d38947d581685771a85f8e1
abbrev ds:=24433090816
abbrev dt:=58902187392
abbrev du:=851968050
abbrev dv:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev dw:=0x7ffffffff
abbrev dx:=58888031670
abbrev dy:=35560103104
abbrev dz:=51254590447
abbrev ea:=0x820820820
abbrev eb:=0x6007417026836446c52c72882892ca44d40e40f4507928d38948157d68576d96da71b75c85f8608a18e2
abbrev ec:=34469314608
abbrev ed:=24432869382
abbrev ee:=0x1802012421c32842c524724838d3ce5135546996da81f860
abbrev ef:=391905303
abbrev eg:=369100182
abbrev eh:=920125494
abbrev ei:=67628433470
abbrev ej:=58902183936
abbrev ek:=374865942
abbrev el:=63366475835
abbrev em:=54525952050
abbrev en:=41449684992
abbrev eo:=0x6007417026436846c56066c768874970a64b44d40e44f5d35945d571a8df8a08e1
abbrev ep:=0x820820820820820
abbrev er:=61083746360
abbrev es:=56706990132
abbrev et:=0x20820820
abbrev eu:=937390135
abbrev ev:=0x820820
abbrev ew:=0x6007417026836446c54865c75885094ca54b44d40e40f4505535545955d66d96da71b75c8df8a08a18e2
abbrev ex:=0x20820820820
abbrev ey:=33023058182
abbrev ez:=637536678
abbrev fa:=528347167
abbrev fb:=1073737791
abbrev fc:=0x118926248c224c466251894625308c4894444a48948845244523148c293144120204102484481081
abbrev fd:=385971671
abbrev fe:=66537905984
abbrev ff:=59978776000
abbrev fg:=41439725952
abbrev fh:=34469317760
abbrev fj:=24427626758
abbrev fk:=0xfffffffff
abbrev fl:=0x1c07c23436444c578830960a48b78c7cd80e80f6905116126538946957167178da89b75c860
abbrev fm:=0x820820820820820820820
abbrev fo:=56706993408
abbrev fp:=54539059250
abbrev fq:=54525955250
abbrev fr:=0x6007416827036446c52c72892ca44d40f4506126d36946557567177988d981a89b7dc85d
abbrev fs:=5767190
abbrev ft:=35696418553
abbrev fu:=520222687
abbrev fv:=369190294
abbrev fw:=0x6007417026436846c52c72882c944d40e44f7928d38947d58168576d975b85f8e1
abbrev fx:=0x6007417026c36846452c728844d40e5d35948df8a0
abbrev fy:=0x20820
abbrev fz:=5058579
abbrev ga:=0x6007417026436846c52c72882c944d40e44f5d35945d56d975b8df8a08e1
abbrev gb:=0x1802412021c32842c53cd5536d985f
abbrev gc:=35685145321
abbrev gf:=34605629496
abbrev gg:=19629342738
abbrev gh:=15569445126
abbrev gi:=0x7ffffffffffffffffffffff
abbrev gj:=511180830
abbrev gk:=7188507
abbrev gl:=59978550775
abbrev gm:=58902408576
abbrev gn:=54539062400
abbrev gp:=54525952000
abbrev gq:=391999511
abbrev gr:=0xfffff
abbrev gu:=0xffffffff
abbrev gv:=35444756537
abbrev gw:=34460404912
abbrev gx:=33022803974
abbrev gy:=32723435550
abbrev gz:=24432869632
abbrev ia:=647495718
abbrev ib:=352407573
abbrev ic:=306708498
abbrev ie:=45771
abbrev ig:=0x1c07c17c24c364434578778848960a30b60c88d64e58f7107116128d38945d57567177988197da89b7dc81d85f8e0
abbrev ii:=0x805018022036843855064c77c84c964a34b68c58d88e64f7107118128137947956166978986998da89b75c7de860
abbrev ij:=374957440
abbrev ik:=273801222
abbrev il:=58888031616
abbrev im:=0x7808817c28c38048457868078888497ca8cb40d40e44f7927d38148d58968577988997da85b81c8dd81f8a08e1
abbrev io:=0x1407414425c38c42c52c660730848978a5cc6cd3ce54f8504917526536d46557d661775869981c8de81f860
abbrev ip:=920128950
abbrev iq:=57797729600
abbrev ir:=57797512512
abbrev it:=50175934510
abbrev iu:=46892494891
abbrev iv:=45801799722
abbrev iw:=37077647394
abbrev ix:=27921719298
abbrev iy:=1022361660
abbrev iz:=0x7808417c28038c48857868078487c988a8cb3cd3ce4507927d38148558d68976d96da75c85f860
abbrev ja:=0x2656531b2994cac65292552a454d21084425121
abbrev jb:=0x20820820820820820820820820
abbrev jc:=886046772
abbrev jd:=810803206
abbrev je:=810770438
abbrev jf:=810549254
abbrev jg:=126619697
abbrev jh:=0x28070140258388560730848978b48c6cd3ce54f5908516126536d46557167d769981d81f860
abbrev ji:=68702961663
abbrev jj:=61083975736
abbrev jk:=55616683251
abbrev jl:=47982837804
abbrev jm:=44023582761
abbrev jn:=23991420310
abbrev jo:=21810380820
abbrev jp:=0x78c7cd80e84f8908d17987d981a85b89c8dd
abbrev jq:=0x78c7cd80e84f8908d17927d38148558968d7
abbrev jr:=0x78c7cd80e84f8908d1
abbrev js:=0x6007416826c36447052c72ca44d4506127136946d57566577988d981a85b7dc89d8df8e2
abbrev jt:=971477049
abbrev ju:=937164855
abbrev jv:=886046720
abbrev jw:=511303710
abbrev jx:=4792338
abbrev jy:=4719762
abbrev jz:=385971648
abbrev ka:=234881934
abbrev kb:=119304192
abbrev kc:=0xffffffffffffff
abbrev kd:=0x3fffffffffffff
abbrev ke:=0x20820820820820
abbrev kf:=0xc02463cc5526d885e
abbrev kg:=6922266
abbrev kh:=1056440382
abbrev kk:=903086133
abbrev kl:=63265308730
abbrev km:=62174761017
abbrev kn:=55616683200
abbrev ko:=51266715695
abbrev kp:=486658077
abbrev kq:=41449840640
abbrev kr:=41439881600
abbrev ks:=37086560256
abbrev kt:=34504441912
abbrev ku:=30875566336
abbrev kv:=28998107163
abbrev kx:=273678342
abbrev ky:=268558598
abbrev kz:=268525830
abbrev la:=26579533824
abbrev lc:=262934585
abbrev ld:=254545945
abbrev lf:=0x1802012421c32842c524724838d3ce6126936d46557167576d96da81f860
abbrev lg:=0x8120778c80d7ce84f8908d16126936546d57167577987d981a85b89c8dd
abbrev lh:=920128896
abbrev li:=647651366
abbrev lj:=374867328
abbrev lk:=1056694334
abbrev ll:=62159818809
abbrev lm:=55616474304
abbrev ln:=53700201650
abbrev lp:=52613553216
abbrev lq:=49073544000
abbrev lr:=45801802410
abbrev lu:=44034330624
abbrev lv:=35662339648
abbrev lw:=23997186070
abbrev lx:=19332071442
abbrev ly:=0x78c7cd80e84f8908d16126536946d57167577987d981a85b89c8dd
abbrev lz:=0x6c07417026036846452462c72883cc44d40e5525d359485e8df8a0
abbrev ma:=0x20820820820820820
abbrev mb:=886263040
abbrev md:=886050048
abbrev me:=869216307
abbrev mf:=851971250
abbrev mg:=273768454
abbrev mh:=251664089
abbrev mi:=237502488
abbrev mj:=184594443
abbrev ml:=0x7807c18028438c48852ca4507927d38148558968d775c8e2
abbrev mm:=0x8120748c50d4ce54f5905d16126936546d571675769981f
abbrev mo:=65446871100
abbrev mq:=63250104378
abbrev mr:=61218459705
abbrev ms:=61069066296
abbrev mt:=54539267200
abbrev mu:=53700201600
abbrev mv:=53687094450
abbrev mw:=51254397935
abbrev mx:=47982840576
abbrev my:=45801971754
abbrev mz:=43620761640
abbrev nd:=42530404800
abbrev nf:=39258685476
abbrev ng:=35550928064
abbrev nh:=35550924017
abbrev ni:=34402205744
abbrev nj:=26579304448
abbrev nl:=24427847936
abbrev nm:=20136853506
abbrev nn:=20132864002
abbrev np:=15570305030
abbrev nq:=15036055566
abbrev nr:=0xfffffffffffffff
abbrev nt:=937393600
abbrev nv:=637536640
abbrev nx:=579338274
abbrev ny:=477216796
abbrev nz:=369098774
abbrev oa:=255651855
abbrev ob:=13578291
abbrev oc:=0x1802011c22432842c538d6126936546d571675781f
abbrev od:=0x3fffffffffffffffffffffffffffffffffffff
abbrev oe:=61069066240
abbrev og:=56706990080
abbrev oh:=54761045235
abbrev oi:=54526156850
abbrev oj:=52613550129
abbrev ol:=50163878830
abbrev oo:=46182346795
abbrev oq:=45801974442
abbrev os:=37581109440
abbrev ot:=37077786624
abbrev ou:=33017815302
abbrev ov:=25081939415
abbrev ow:=25081939392
abbrev ox:=23997187456
abbrev oy:=15270936590
abbrev oz:=0x3063473883c940a44b48c4cd50e54f5905d1
abbrev o0:=0x1801c12022432842c5
abbrev o2:=835129393
abbrev o3:=810549510
abbrev o5:=570427554
abbrev o8:=486659904
abbrev pa:=477102108
abbrev pb:=453095451
abbrev pc:=4300802
abbrev pd:=374956054
abbrev pe:=118231057
abbrev pf:=117469632
abbrev pg:=117445841
abbrev ph:=109576240
abbrev pk:=101187600
abbrev pl:=100664464
abbrev pm:=0x3ffff
abbrev pn:=5768598
abbrev po:=0x4805815025434c45c528740d71989f
abbrev pp:=0x1444864c75085495ca58b45075c8e2
abbrev pt:=0x8120738d6126936546d571675781f
abbrev pu:=0x29a69a698e39a28a38e69a68a38e3
abbrev pv:=0x20820820820820820820820820820
abbrev pw:=603982116
abbrev px:=524304
abbrev py:=385877463
abbrev qa:=352408896
abbrev qb:=335545620
abbrev qc:=318844947
abbrev qd:=251720655
abbrev qe:=251719695
abbrev qf:=218157888
abbrev qg:=117440967
abbrev qh:=67662508095
abbrev qi:=67628687422
abbrev qj:=66521911357
abbrev qk:=65447116860
abbrev ql:=63265550010
abbrev qm:=62174527545
abbrev qn:=62159822400
abbrev qo:=61069295672
abbrev qp:=60144222264
abbrev qq:=55616679987
abbrev qr:=54761041971
abbrev qs:=54539059200
abbrev qt:=53700403250
abbrev qu:=51266908207
abbrev qv:=50176122926
abbrev qw:=44711448617
abbrev qx:=44711280640
abbrev qy:=43620925440
abbrev qz:=37590282240
abbrev ra:=35696410665
abbrev rb:=35685146361
abbrev rc:=35595227193
abbrev rd:=35483819249
abbrev re:=34605629480
abbrev rf:=34571550776
abbrev rg:=34538520632
abbrev rh:=34469314560
abbrev ri:=34393292848
abbrev rj:=28726788098
abbrev rk:=28353495066
abbrev rl:=26575339520
abbrev rm:=24432869376
abbrev rn:=20719862976
abbrev ro:=20401095891
abbrev rp:=15267266574
abbrev rq:=15033434118
abbrev rr:=0x229659659229229659238628a2
abbrev rt:=0x219659659229229659238628a2
abbrev ru:=6656025
abbrev rv:=4268034
abbrev rx:=2887705
abbrev ry:=0x228a2
abbrev rz:=13048896
abbrev sc:=1056444350
abbrev sd:=0x9a59669a58a28a28e5968a28
abbrev se:=0x9659659229229659238628a2
abbrev sf:=0x218e38e3
abbrev sg:=0x41001000000001000041001
abbrev sh:=0x40041001000000041001040
abbrev si:=0x40040000000040001000040
abbrev sj:=0x40001001000000001000040
abbrev sk:=0x238619249248a19228a28a2
abbrev sl:=0x20820820820820820820820
abbrev sn:=0x1040040041000000041041
abbrev so:=0x1000041001040041001001
abbrev sp:=0x1000040000000000041001
abbrev sq:=872418560
abbrev sr:=852176050
abbrev ss:=852172850
abbrev su:=809500674
abbrev sv:=788724719
abbrev sw:=664694823
abbrev sx:=664694784
abbrev sy:=654473664
abbrev s2:=630607872
abbrev s3:=587348160
abbrev s4:=570564642
abbrev s5:=503441310
abbrev s6:=419532825
abbrev s7:=374867350
abbrev s8:=369190272
abbrev s9:=369188886
abbrev ta:=369100160
abbrev tb:=340788480
abbrev tc:=335627520
abbrev td:=318846144
abbrev te:=302063634
abbrev tf:=273768704
abbrev tg:=272629762
abbrev th:=268435718
abbrev ti:=245891128
abbrev tj:=218157069
abbrev tk:=126615601
abbrev tm:=118226961
abbrev tn:=109579440
abbrev tp:=101188736
abbrev tq:=0xa28a288a28e59659628a2
abbrev tr:=0x8219249248a19228a28a2
abbrev ts:=525456
abbrev tu:=2928651
abbrev tv:=0x41041000041000000000
abbrev tw:=0x41041000001000000000
abbrev tx:=0x41040000000001000040
abbrev ty:=0x40040040000000041041
abbrev tz:=0x40001001000040000000
abbrev tO:=0x219249248a19228a28a2
abbrev tP:=0x20820820820820820820
abbrev tQ:=0x1001000000040000041
abbrev tR:=0x1000040000000040000
abbrev tS:=0x1000000000040041000
lemma f2:O.all (fun x=>(Nat.land x a8==x)&&(x != 0)&&(x != a8))=true:=by decide +kernel
lemma f5:O.Nodup:=by decide +kernel
abbrev Ni:List (ℕ×ℕ):=[]
abbrev Nj:List (ℕ×ℕ):=[]
abbrev Nk:=[(jx,4)]
abbrev Nl:List (ℕ×ℕ):=[]
abbrev Nm:=ay
abbrev Li:=[(lj,5)]
abbrev Lj:List (ℕ×ℕ):=[]
abbrev Cw:List (ℕ×ℕ):=[]
abbrev Lk:=[(357826581,5),(ek,6),(119275527,4)]
abbrev Ll:=[(ny,6),(gj,7)]
abbrev Lm:=[(jx,4)]
abbrev Ln:=[(fz,5),(kg,6)]
abbrev Lo:=[(oe,5),(gp,5),(mz,5),(ks,5),(62292230202,7),(rk,6)]
abbrev Lp:List (ℕ×ℕ):=[]
abbrev Lq:=[(eg,6)]
abbrev Lr:=[(ek,6)]
abbrev Ls:=[(ek,6),(jc,6),(du,6),(ia,6)]
abbrev Mi:List (ℕ×ℕ):=[]
abbrev Lt:=[(es,6),(em,6),(en,6),(ej,7),(lw,7),(eh,8),(nf,4)]
abbrev Lu:=[(kl,9),(dd,9)]
abbrev Lv:=[(nx,5)]
abbrev Lw:=[(du,7)]
abbrev Lx:=[(eh,8),(45812809770,8)]
abbrev Ly:=[(fs,5)]
abbrev Lz:=[(ek,7)]
abbrev Ma:=[(gj,8)]
abbrev Mb:=[(du,7),(gy,9)]
abbrev Cq:=[(340787220,4)]
abbrev Cr:=[(pa,6)]
abbrev Ho:=[(eh,8),(ef,7),(kk,7),(ef,8)]
abbrev Hp:=[(eh,8),(ef,7),(kk,7)]
abbrev Mc:=[(kh,9)]
abbrev Md:=[(dd,9),(gj,7),(jl,6)]
abbrev Me:=[(mz,5)]
abbrev Mf:=[(it,9)]
abbrev Mg:=[(mw,10)]
abbrev Mh:=[(lr,8)]
abbrev Mj:=[(nz,4)]
abbrev Mk:=[(s8,6),(s9,5)]
abbrev Ml:=[(ss,8)]
abbrev Mm:=[(oq,9)]
abbrev Mn:List (ℕ×ℕ):=[]
abbrev Mo:=ay
abbrev Mp:=[(o5,5)]
abbrev Mq:=[(jm,5),(qw,7),(my,7),(46892318763,7)]
abbrev Mr:=[(lq,9)]
abbrev Ms:=[(iu,9)]
abbrev Mt:=[(jl,6)]
abbrev Mu:=[(eh,8),(iy,8),(kk,8)]
abbrev Mv:=[(ju,9),(kh,9)]
abbrev Bq:=[(fv,8),(469878528,6),(436314138,6)]
abbrev Hq:=[(fv,8),(jz,7),(ib,5),(qa,5),(qc,5),(ib,6)]
abbrev Hr:=[(fv,8),(jz,7),(ib,5),(qa,5),(qc,5)]
abbrev Br:=[(s5,9),(fd,9)]
abbrev Bs:=[(li,8),(1005563963,10)]
abbrev Bt:=[(eh,8),(gj,8),(ef,8)]
abbrev Bu:=[(eh,8),(kk,8)]
abbrev Bv:=[(li,8),(me,9)]
abbrev Bw:=[(eh,8),(ef,8)]
abbrev Bx:=[(ju,9)]
abbrev Db:=[(ie,4)]
abbrev By:=[(fv,7),(qa,5),(eg,6),(qc,5),(pf,4),(95703,5)]
abbrev Cz:=[(qp,4),(954204216,4),(ms,5)]
abbrev He:=[(ib,5),(eh,8),(ef,7),(fz,5),(s2,5),(kk,7),(sw,8),(me,8),(13045809,4),(kb,4),(ob,7),(sx,7)]
abbrev Hf:=[(ib,5),(eh,8),(ef,7),(fz,5),(s2,5),(kk,7),(sw,8),(me,8),(13045809,4),(kb,4)]
abbrev Bz:=[(jw,8),(du,6),(ia,6),(gj,7),(iy,7),(eu,10)]
abbrev Ca:=[(gp,5),(jv,5),(en,7)]
abbrev Cb:=[(en,7),(kr,8)]
abbrev Cc:=[(ej,8),(ta,5),(tb,5),(gn,7)]
abbrev Dj:=[(s8,6)]
abbrev Hm:=[(tc,5),(qs,6),(ej,8),(dt,9),(ij,8)]
abbrev Hn:=[(tc,5),(qs,6),(ej,8),(dt,9)]
abbrev Cd:=[(gm,10)]
abbrev Ce:=[(oe,5),(mz,5)]
abbrev Cf:=[(er,8)]
abbrev Cg:=[(mt,9)]
abbrev Ch:=[(42540625920,9)]
abbrev Ci:List (ℕ×ℕ):=[]
abbrev Cj:=[(qy,5),(954433592,7)]
abbrev Ck:=[(jj,9)]
abbrev Cl:=[(55630052544,10)]
abbrev Cm:=[(nd,9)]
abbrev Cn:=[(ef,7),(jw,8)]
abbrev Hg:=[(en,6),(lj,5),(ot,5),(nt,9),(fg,7)]
abbrev Hh:=[(en,6),(lj,5),(ot,5),(nt,9)]
abbrev Co:=[(ot,5),(s4,5),(te,5),(em,7)]
abbrev Cp:=[(fo,7),(mb,8)]
abbrev Cs:=[(ef,8)]
abbrev Ct:=[(gq,9)]
abbrev Cu:=[(ib,6),(kb,5),(fz,6)]
abbrev Cv:=[(gq,9)]
abbrev Cx:=[(834928689,4)]
abbrev Cy:=[(o2,5),(s6,4)]
abbrev Da:=[(pd,7),(ib,5),(fz,5),(ef,7)]
abbrev Dc:=[(ef,7),(ib,5),(fz,5),(kb,4),(oa,7),(gk,7),(pb,7),(kp,7),(gq,8),(7720989,5)]
abbrev Dd:=[(ir,8)]
abbrev De:=[(iq,9)]
abbrev Df:=[(ms,5)]
abbrev Dg:=[(ms,5),(s6,4),(44711448576,5),(53435633713,5)]
abbrev Dh:=[(ow,7),(sy,7),(jz,7),(lp,4),(55616679936,6),(40349356032,5),(iq,8),(kn,7),(38168309760,5)]
abbrev Di:=[(nt,10),(ff,10)]
abbrev Dk:=[(ks,5),(og,5),(ox,8)]
abbrev Dl:=[(dt,9)]
abbrev Dm:=[(fz,5)]
abbrev Hd:=[(en,6),(lj,5),(jv,5),(gn,6),(lh,7),(ej,8)]
abbrev Hy:=[(en,6),(lj,5),(jv,5),(gn,6),(lh,7),(md,7)]
abbrev Hz:=[(en,6),(lj,5),(jv,5),(gn,6),(lh,7)]
abbrev Dn:=[(dt,9)]
abbrev Do:=[(gm,10)]
abbrev Hb:=[(iq,8),(en,6),(mu,4),(rz,4),(kr,7),(mb,7),(kq,7),(ij,8)]
abbrev Eh:List (ℕ×ℕ):=[]
abbrev Fj:=[(es,6),(jl,6),(er,7),(qp,4),(iy,7),(ms,5),(jo,5)]
abbrev Hu:=[(iq,8),(en,6),(mu,4),(rz,4),(kr,7),(mb,7),(kq,7),(dt,9)]
abbrev Hv:=[(iq,8),(en,6),(mu,4),(rz,4),(kr,7),(mb,7),(kq,7)]
abbrev Dp:=[(qx,5),(477103872,5),(qy,5),(qn,8),(jw,8),(ei,10),(dz,11),(fb,11),(66537902141,11),(fe,11),(gy,8),(44722196480,7),(jn,7),(1022611200,8),(ll,8),(fv,7)]
abbrev Dq:=[(me,9),(kg,6),(li,8),(ij,8),(oq,9),(fe,11),(qt,8),(ny,8)]
abbrev Dr:List (ℕ×ℕ):=[]
abbrev Ds:=[(oe,5),(gp,5),(mz,5),(45801799680,5),(iv,7)]
abbrev Dt:=[(il,9)]
abbrev Du:=[(nv,5),(o5,5)]
abbrev Dv:=[(en,8)]
abbrev Dw:=[(ej,9)]
abbrev Dx:=[(du,7)]
abbrev Dy:=[(mv,4),(il,8),(fo,6),(ez,7),(fq,7),(nv,5),(fg,7)]
abbrev Dz:=[(dx,10)]
abbrev Ea:=[(jv,5),(du,6),(ia,7),(647495680,5)]
abbrev Eb:=ax
abbrev Ec:=aw
abbrev Ed:=[(du,7),(ia,7),(es,6),(jc,6),(637534246,5)]
abbrev Ee:=[(ek,7),(fs,5),(ia,6),(es,7),(jc,7)]
abbrev Ef:=[(fp,9)]
abbrev Eg:=[(du,8)]
abbrev Ei:=[(ek,7),(nx,5),(fs,5),(du,7),(es,6),(em,6),(jc,6),(gg,5)]
abbrev Ej:=aw
abbrev Ek:=[(ez,7),(en,7),(es,6),(du,6)]
abbrev El:=ay
abbrev Em:=[(ej,8),(lw,8),(em,7),(es,7)]
abbrev En:=[(jv,5),(jc,7),(13107250,5),(ek,7)]
abbrev Eo:=ax
abbrev Ep:=[(ek,7),(jc,6),(du,6),(ej,8),(jo,5),(lx,5),(nz,5),(gg,5)]
abbrev Eq:=[(eg,6)]
abbrev Er:=[(dt,9),(ta,5),(tb,5),(fo,6),(fq,7),(gn,7),(eg,7),(ln,7),(dd,10),(mf,7)]
abbrev Es:=[(ox,8),(og,5),(fo,7),(en,6),(fg,6)]
abbrev Et:=[(dt,10)]
abbrev Eu:=[(s7,9)]
abbrev Ev:=ax
abbrev Ew:=[(gp,5),(ks,5),(nx,5),(iw,5),(em,7)]
abbrev Ex:=[(il,9)]
abbrev Ey:=[(dx,10)]
abbrev Ez:=aw
abbrev Fa:=[(fo,7),(eh,8),(eg,6),(nv,5),(pn,6),(md,7)]
abbrev Hk:=[(eh,8),(eg,6),(sq,4),(md,6),(ez,6),(lh,7),(ez,7)]
abbrev Hl:=[(eh,8),(eg,6),(sq,4),(md,6),(ez,6),(lh,7)]
abbrev Fb:=[(em,7),(gp,5),(ks,5),(lx,5),(gg,5)]
abbrev Fc:=[(fp,9)]
abbrev Fd:=[(em,7),(ej,8),(eh,8),(iw,5),(jo,5),(gg,5),(es,7),(ia,7)]
abbrev Fe:=ax
abbrev Ff:=[(em,7),(du,7),(ia,6),(lx,5),(gg,5),(gp,5)]
abbrev Gx:=[(eg,6),(du,7),(fq,8),(ln,7),(fg,6),(ip,9),(dd,10),(lh,7),(gn,7),(dt,9)]
abbrev Gy:=[(eg,6),(du,7),(fq,8),(ln,7),(fg,6),(ip,9),(dd,10),(lh,7)]
abbrev Fg:List (ℕ×ℕ):=[]
abbrev Fh:=[(dd,9),(og,5),(gp,5),(ox,8),(fg,6),(lw,7),(jn,8),(23628088726,6)]
abbrev Fi:=aw
abbrev Hc:=[(es,6),(em,6),(fg,6),(ez,6),(eg,6),(mv,4),(fq,7),(fo,6),(qb,4),(nf,4),(iw,4),(pw,4),(jn,7),(fq,8)]
abbrev Hw:=[(es,6),(em,6),(fg,6),(ez,6),(eg,6),(mv,4),(fq,7),(fo,6),(qb,4),(nf,4),(iw,4),(pw,4),(jn,7),(eg,7),(gg,5)]
abbrev Hx:=[(es,6),(em,6),(fg,6),(ez,6),(eg,6),(mv,4),(fq,7),(fo,6),(qb,4),(nf,4),(iw,4),(pw,4),(jn,7)]
abbrev Fk:=[(ip,9),(fo,6),(fg,6),(eg,6),(fq,7),(mu,4),(21810382080,5),(gn,7),(dt,9),(dx,9)]
abbrev Fl:=aw
abbrev Fm:=[(dt,9),(dd,9),(ip,9),(du,6),(ia,6),(jv,5),(fs,5)]
abbrev Fn:=[(dd,9),(dx,9),(ip,9),(fo,6),(es,6),(en,6),(du,6),(ek,6),(eg,6),(lj,5),(53700198450,5)]
abbrev Fp:=[(fz,6),(ru,5),(tu,5)]
abbrev Gw:=[(kp,7),(pb,7),(jz,7),(fd,8),(eg,6),(ib,5),(ie,4),(qg,4),(o8,7),(qe,5),(qd,7),(95703,5),(pf,4),(79059,4),(qf,4),(mj,4),(kp,8)]
abbrev Hs:=[(kp,7),(pb,7),(jz,7),(fd,8),(eg,6),(ib,5),(ie,4),(qg,4),(o8,7),(qe,5),(qd,7),(95703,5),(pf,4),(79059,4),(qf,4),(mj,4),(py,7)]
abbrev Ht:=[(kp,7),(pb,7),(jz,7),(fd,8),(eg,6),(ib,5),(ie,4),(qg,4),(o8,7),(qe,5),(qd,7),(95703,5),(pf,4),(79059,4),(qf,4),(mj,4)]
abbrev Fo:=[(46171077355,7),(16357786575,7),(nd,8),(iu,8),(lq,8),(sv,10)]
abbrev Fq:=[(kv,8)]
abbrev Fr:=[(ob,7),(gk,7),(61218459648,5),(qz,4),(oo,7),(kv,7),(mr,7)]
abbrev Fs:=[(gk,8)]
abbrev Ft:=[(kv,7),(gk,7),(mr,7),(ob,7),(oo,7),(qr,5),(jm,4),(oj,4)]
abbrev Fu:=[(kv,7),(jm,4),(gk,7),(mr,7),(oo,7),(ob,7),(qz,4),(oj,4),(lu,4),(ru,4),(11814043659,4)]
abbrev Fv:=[(el,10)]
abbrev Fw:=[(ff,10),(eu,10),(fa,10),(cz,11),(jz,7),(ob,7),(sx,7),(64340865083,10),(qj,10),(qu,11),(qh,11),(mr,7),(el,10),(fu,10),(kb,4),(oj,4),(lp,4),(26850100800,4),(lu,4)]
abbrev Fx:=[(ef,8),(ob,7),(qj,10),(el,10),(fu,10),(qu,11),(57797726261,8),(fd,8),(qr,5),(oh,7)]
abbrev Hi:=[(79059,4),(fq,7),(lp,4),(os,4),(rn,4),(td,4),(s3,4),(qq,8),(kn,7),(oh,7)]
abbrev Hj:=[(79059,4),(fq,7),(lp,4),(os,4),(rn,4),(td,4),(s3,4),(qq,8)]
abbrev Gz:=[(fq,7),(dx,9),(ro,4),(ov,8),(ir,7),(ow,7)]
abbrev Ha:=[(fq,7),(dx,9),(ro,4),(ov,8),(ir,7)]
abbrev Fy:=[(ff,10),(sv,10),(fu,10),(ow,7),(sy,7),(o8,7),(oh,7),(jk,9),(66521915200,10),(gl,10),(lp,4),(os,4),(11811160779,4),(jm,4)]
abbrev Fz:=[(tj,5),(kb,5),(tu,5)]
abbrev Ga:=[(gk,8),(gq,9),(kb,5),(tu,5),(221564928,5),(tj,5),(mj,5),(kp,8),(oa,8)]
abbrev Gb:=[(gj,8),(iy,8)]
abbrev Gc:=[(kh,10)]
abbrev Gd:=[(es,7),(em,7),(ez,7),(fo,7),(fg,7),(eg,7)]
abbrev Ge:=[(ez,7),(ir,8),(55616471091,8),(57797509173,8),(dx,10),(ov,8)]
abbrev Gf:=[(ss,8),(oq,9),(qt,8),(kg,6),(s4,5),(te,5),(mt,9)]
abbrev Gg:=[(fs,5)]
abbrev Gh:=[(fs,5)]
abbrev Gi:=[(li,8),(ny,8),(738377772,6),(886259712,6)]
abbrev Gj:=[(du,7),(iv,6),(er,7)]
abbrev Gk:=[(dd,10),(du,7),(gj,8),(mo,9),(jl,6),(iv,6),(iy,7),(kl,9)]
abbrev Gl:=[(ei,11)]
abbrev Gm:=[(jt,7),(jm,5),(qw,7),(er,7)]
abbrev Gn:=[(er,7)]
abbrev Go:=[(lq,9),(mx,6),(44023585344,5),(1039654720,9),(65446874880,9),(62174764608,10),(62174531136,8),(1022365440,7)]
abbrev Gp:List (ℕ×ℕ):=[]
abbrev Gq:List (ℕ×ℕ):=[]
abbrev Gr:=[(rk,6),(oy,7),(nq,5),(30072111132,5),(30541873152,5),(27924103194,6),(30534533148,6),(30541873180,8),(rp,5)]
abbrev Gs:=[(1022607420,10)]
abbrev Gt:=[(fg,7),(ez,7),(iw,5),(jl,7),(iv,7),(mx,7)]
abbrev Gu:=[(it,10)]
abbrev Gv:=[(li,8),(kq,8),(my,8),(47983018028,8),(it,10)]
lemma c0:((((((((((U (V 0xc08412423c36c45453c67873c830960a48b84c7cd78e7cf6504d15528d35548d57568588197da79b7dc8dd89f860) qx jy bl az)&&(U (V 0x2402011821c32842c51c624854c50d48e4cf5905d16d26936146557167576986d96da85e81f860) 477103872 fz O O))&&(U (V 0xc08413c22436c454524678730860a48b84c7cd7ce78f6504d15528d38d47567988197da85b7dc8dd85e89f) qy fs bl az))&&(U (V 0x6007417026836446c56066c764870974a68b60c68d74e64f6d07117928d38948157d68577196da75b75c85f8608a18e2) gp fs aN az))&&((((U (V 0x1c06416424c33447c560760848930a78b70d70e58f8916126936546557168176d985d85f860) qn kn bl aN)&&(U (V 0x1c02011822432842c52062074cc50d48e54f5905d16526936146d57167577de81f) lj fz O O))&&(U (V gb) ny ij O O))&&(U (V mm) 357826581 fz O O)))&&((((U (V 0x7808417c28c38048854865474c85c950a58b3cd3ce44f4507928d38548957d681779881989a7db8dc85d) lu ie O O)&&(U (V 0x69508f52139b80920361200c61e0180066570514e335d7cb1c539420e6a009a3531cd65f05971611072211c10a) 119275527 lu O O))&&(U (V kf) gj ef O O))&&(U (V 0x7808418827c38c48057867c78c884980a88b78c84d80e7cf8908d16126d37146557566977987d989a85b8dc81d) oe fs bh az)))&&((((U (V 0x7807c18828038c48457867c78c888984a80b78c7cd84e8cf8108916126537146957566d77987d981a85b89c8dd8e08a1) gp fs bh az)&&(U (V 0x7808417c28038c48857868078487c988a8cb78c7cd80e84f8d08916126d36546957567177988597da81b89c8dd) mz jy bh az))&&(U (V 0x7807c18028438c48854864c75085495ca58b78c7cd80e84f8908d16126536946d575671775c8e2) ks jy bh az))&&(U (V 0x1401422c62c88cc7cd78e84f8908115d25d48187d98da85b89c79d) 62292230202 gk bh bc)))&&(((((((U (V ly) rk kg bh bc)&&(U (V fw) es ek O O))&&(U (V eb) em ek O O))&&(U (V 0x7807c18028438c48854864c75085495ca58b78c7cd80e84f8908d175c8e2) en eg O O))&&((((U (V ii) ej fv O O)&&(U (V jr) lw pd O O))&&(U (V ga) jc ek O O))&&(U (V 0x6007417026836446c54865c75885094ca54b48c54d4ce58f5d05115135d45d55d66d96da71b75c8df8a08a18e2) du eg O O)))&&((((U (V 0x1444864c75085495ca58b48c4cd50e54f5905d15d675c8e2) ia eg O O)&&(U (V 0x6007416426c36847052c72c82ca44d44e4506127137546d56566977988d97da85b81c89d) nf ic O O))&&(U (V 0x1444864c75085495ca58b48c4cd50e54f5905d16126536946d57567178e2) nx jy az az))&&(U (V 0x6007416827036446c54865c75085894ca54b48c54d50e4cf5d05916126d36946557567177988d981a89b7dc85d85f8e2) 45812809770 mf aN az)))&&((((U (V kf) gj ef az az)&&(U (V jr) gy jw az az))&&(U (V ga) kk ef O O))&&(U (V mm) 340787220 jx O O))))&&(((((((U (V kf) ef gj bs bq)&&(bj.all (fun a=>a==dm||bs.contains a)))&&([dm].all (fun r=>(dm::[]).contains r)))&&(U (V kf) kh ju bj bj))&&((((U (V 0x7808418027c38c48857867c780884988a8cb78c84d80e7cf8d08917927d38148558968d76d975c85f8e2) jl eg O O)&&(O.all (fun a=>a==da||bj.contains a)))&&([63,da,cx,cr].all (fun r=>(da::[63,cx,cr]).contains r)))&&(O.all (fun a=>a==63||az.contains a))))&&(((([63,cx,cr].all (fun r=>(63::[cx,cr]).contains r))&&(O.all (fun a=>a==cx||aN.contains a)))&&([cx,cr].all (fun r=>(cx::[cr]).contains r)))&&(O.all (fun a=>a==cr||bh.contains a))))&&(((([cr].all (fun r=>(cr::[]).contains r))&&(bk.all (fun a=>bh.contains a)))&&(U (V oz) mw ko bk bk))&&(U (V fr) lr mf aN az))))&&(((((((cd.all (fun a=>aN.contains a))&&(U (V lf) s8 kg bc bc))&&(U (V jh) nz ic O O))&&(U (V ew) ss fv bc bc))&&((((U (V fr) oq sr bc bc)&&(bp.all (fun a=>bc.contains a)))&&(U (V 0x2408413c25446c52c68c74486c95ca74b8cc7cd7ce84f4d06516528137d48557d66977587998da79c8de89f) jm ka bn bn))&&(U (V 0x406411c24c33447c564660764848930a78b60c68d64e50f6508116927136145956568977186d985d7de85f8608a1) qw lm bl aN)))&&((((U (V iz) my fv O O)&&(U (V 0x1442ca4506126536946d57567178e2) o5 jy az az))&&(U (V 0x2408413c25446c578730848a60b80d5106918937178d9) 46892318763 lr bl az))&&(bn.all (fun a=>bl.contains a))))&&((((U (V 0x1802011c22432842c538d51369981f) lq iu bt bn)&&(bl.all (fun a=>a==63||bn.contains a)))&&([63,4032,dk,cx,cr].all (fun r=>(63::[4032,dk,cx,cr]).contains r)))&&(bl.all (fun a=>a==4032||bt.contains a)))))=true:=by decide +kernel
lemma d9:(((((((((([4032,dk,cx,cr].all (fun r=>(4032::[dk,cx,cr]).contains r))&&(bl.all (fun a=>a==dk||bp.contains a)))&&([dk,cx,cr].all (fun r=>(dk::[cx,cr]).contains r)))&&(bl.all (fun a=>a==cx||cd.contains a)))&&((((bl.all (fun a=>a==cr||bk.contains a))&&(U (V lz) iy ef aN az))&&(U (V ga) kk ef aN az))&&(U (V pp) li fv bc bc)))&&((((U (V oc) 469878528 kg bc bc)&&(U (V 0x6126536946d5716757) 436314138 kg bc bc))&&(U (V lf) jz gk bc bc))&&(U (V pt) ib fz O O)))&&((((U (V oc) qa fz O O)&&(U (V 0x6126536946d5716757) qc fz O O))&&(U (V 0x400c11c62474cc54d50e48f5905d15525536586d97de85f) ib pa bg bq))&&(bg.all (fun a=>bc.contains a))))&&(((((((bc.all (fun a=>a==dm||bg.contains a))&&(U (V 0x6007417026c36446854865c75885494ca50b44d40e4505135d669975c8df8a08e2) 1005563963 fu bc bc))&&(U (V lz) iy ef O O))&&(U (V ew) me fd bc bc))&&((((U (V 0x4805014c25435c45854864c750854958a5cb38d4506126936546d575671781f8e2) s2 fz O O)&&(U (V 0x1802012421c32842c56066876c864970a74b38d3ce6126536946d57167576996da81f860) pf ie O O))&&(U (V 0x10328940f59571b8a1) 95703 62415 O O))&&(U (V pp) sw fd O O)))&&((((U (V ew) me fd O O)&&(U (V 0x11540f5a189b70928301201e01800615716315d14b29440e12059a88870271340d29f11958788189672229c10a) 13045809 lu O O))&&(U (V 0x4805015424c35845c56066876c864970a74b38d3ce5535546d96da81f860) kb ie O O))&&(U (V 0x5c05814825434c45055064c75c854958a48b8cc88d78e84f7d08115938187d98da85b89c79d89f) qp ie O O)))&&((((U (V 0x5405814825c34c45055c64c754850958a48b6cc70d60e74f6506915125935d45d57586da85e89f8608e1) 954204216 ie O O)&&(U (V 0xc08412423c36c45453c67873c830960a48b6cc88d60e40f7105915528d35545957568587d979a89b7dc8dd89e81f) ms fz O O))&&(U (V 0x18060178248330418520668780850938a78b50c6cd84e54f5504917927538d45d57968176987da75b75c7dd85e8a0) ob er aF az))&&(U (V 0x1817826033044856062478486c93ca54b3cd88e70f5916126d37d46557166d779885981a81b89c7dd85f8e0) sx er aF az))))&&(((((((O.all (fun a=>a==dm||aF.contains a))&&([63,dk,da,cx,dm].all (fun r=>(dm::[63,dk,da,cx]).contains r)))&&([63,dk,da,cx].all (fun r=>(da::[63,dk,cx]).contains r)))&&([63,dk,cx].all (fun r=>(63::[dk,cx]).contains r)))&&((((O.all (fun a=>a==dk||bc.contains a))&&([dk,cx].all (fun r=>(dk::[cx]).contains r)))&&([cx].all (fun r=>(cx::[]).contains r)))&&([63,dk,da,cx].all (fun r=>(63::[dk,da,cx]).contains r))))&&(((([dk,da,cx].all (fun r=>(dk::[da,cx]).contains r))&&([da,cx].all (fun r=>(da::[cx]).contains r)))&&(U (V 0x1407412c24438c45c55c66075c830978a48b44c6cd44e8505517526536146d57d665775869981c8de81f8e0) en du be az))&&(U (V 0x6007417026436846c56066c768874970a64b60c64d70e6cf6907515d35945d575975b8df8a08e1) jv fs aN az)))&&((((U (V 0x6007416c27036846456066477086896ca74b60c74d68e6cf7106515d35545957988d985a89b81c7dd8df8a08a1) en du aN az)&&(U (V 0x1817824833046054862478485493ca6cb3cd88e58f7115537d46576d98da85f) kr ej be aN))&&(U (V 0x10070140258328488528660730848978b70c64d64e4cf6107d16126936546557168177186d985d89e85f860) tc fs bd az))&&(U (V 0x407c11c24c36443457c67877c848960a30b64c88d60e58f7107118928d36545d57567177988197da81b7dc79d8de85f8a0) qs kg bd bc))))&&(((((((U (V ii) ej fv bd bc)&&(U (V 0x1007014025832848857066473484c964a7cb64c60d64e48f7107917126936546556168176d971a85d89e85f8a08a1) ta jy bd az))&&(U (V 0x10070158240328488528660748830978b70c64d4ce64f6107d15926936958176d985d89e85f) tb fs bd az))&&(U (V ig) gn gk bd bc))&&((((cm.all (fun a=>bd.contains a))&&(cm.all (fun a=>bc.contains a)))&&(bd.all (fun a=>a==dk||cm.contains a)))&&([dk].all (fun r=>(dk::[]).contains r))))&&((((U (V ee) mt jj bz bk)&&(U (V 0x4805015424c35845c54865474c850958a5cb38d3ce6996da81f860) 42540625920 iu cc bn))&&(U (V 0x6007417026c36446852c72882ca78c8cd88e84f7d08115d35945d669975c81f8e2) 954433592 oy bp bk))&&(bp.all (fun a=>bl.contains a))))&&((((U (V ee) 55630052544 km bx bp)&&(U (V ee) nd iu cb bn))&&(U (V 0x407c13421c36444c57c67873087c960a48b34c80d80f6905114d28d38d575679885981a7db7dc8dd85e89f) ot fs bf az))&&(U (V eo) nt fa O O))))=true:=by decide +kernel
lemma d5:((((((((((U (V 0x6007416c27036846456066477086896ca74b44d3ce40f6127536946d57166577988d985a89b81c7dd8df8a08a1) fg du aN az)&&(cn.all (fun a=>bf.contains a)))&&(cn.all (fun a=>aN.contains a)))&&(bf.all (fun a=>a==cx||cn.contains a)))&&(((([4032,dk,da,cx,cr,cw,cv].all (fun r=>(cx::[4032,dk,da,cr,cw,cv]).contains r))&&(bf.all (fun a=>a==4032||cb.contains a)))&&([4032,dk,da,cr,cw,cv].all (fun r=>(4032::[dk,da,cr,cw,cv]).contains r)))&&(bf.all (fun a=>a==dk||bx.contains a))))&&(((([dk,da,cr,cw,cv].all (fun r=>(dk::[da,cr,cw,cv]).contains r))&&(bf.all (fun a=>a==da||cc.contains a)))&&([da,cr,cw,cv].all (fun r=>(da::[cr,cw,cv]).contains r)))&&(bf.all (fun a=>a==cr||bz.contains a))))&&(((([cr,cw,cv].all (fun r=>(cr::[cw,cv]).contains r))&&(U (V 0x8020180238368450580680778830960a48b78c80d7ce80f6504d16926138946557167178986998da89b75c7de860) fo ek bi az))&&(U (V 0x1c03424c36447c530848960a78b50f6908117927d38145d57568d77987d981a8db8dc85d8e2) s4 fs bf az))&&(U (V 0x1c03424c36447c530848960a78b50f69081161265369459571689771b85d8a1) te fs bf az)))&&(((((((U (V fl) em ek bf az)&&(U (V 0x1802011c22432842c538d7928137d48558968d7699) mb oi bi bf))&&(U (V 0x3c03413823034044455464c750848958a5cb6d885e) kb ka bg bn))&&(U (V 0x800c10c220624724868c6cd64e60f7107516526136d46957167576d86996da81e85f860) fz pa bg bq))&&((((U (V 0x4805814c25c35045454865075885494ca5cb60c70d64e74f6906d15d569971a89f8a08e1) 834928689 ie O O)&&(U (V 0x6007016426c36847456066877086c964a74b40d40e6126536946d571675771971a89f8a0) s6 ie O O))&&(U (V 0x60018178248330460570628788858940a30b68c88d80e50f8107916d25938548566d76588197da85b89c89d89e8e0) oa jt aF az))&&(U (V 0x18060178248330418520668780850938a78b78c74d8ce5cf4508115126d38545d68576987da75c7dd8de8a0) gk er aF az)))&&((((U (V 0x18048178260330418520650780868938a78b78c5cd8ce74f4508116925538546d57566178586d97da85c7dd8de8a0) pb er aF az)&&(U (V 0x1804817826033041851c64c77c864934a48b48c5cd8ce74f4504d16525538546d57566177d885981a81b8dc79d7de8a08e1) kp er aF az))&&(U (V 0x4805815025434c45c54864c750854958a5cb40d59371989f) 7720989 62415 O O))&&(aF.all (fun a=>a==dk||bg.contains a))))&&(((([dk,da].all (fun r=>(dk::[da]).contains r))&&(aF.all (fun a=>a==da||bs.contains a)))&&([da].all (fun r=>(da::[]).contains r)))&&(U (V eo) nt fa aF aF))))&&(((((((U (V 0x6407417026036846c57466c768864970a60b34c44d40e44f7d28d38947958168576d86d971a75b8de85f) ir gj bw bq)&&(U (V dr) iq gq bg bg))&&(U (V 0x3014826037841856063c75486c984a6cb60c44d5ce74f8d06d16126d36d46557d67577596da81c8df8e08e1) ow er aF az))&&(U (V 0x4817826033041856065478486c93ca6cb58d88e70f7117d46556577987d981a81b89c85d8e0) sy er aF az))&&((((U (V 0x4817826033041856065478486c93ca6cb60c5cd8ce74f4506d17d46555d66577987d981a81b8dc85d8a08e1) jz er aF az)&&(U (V 0x7808817c28c38048452872882c940d40e44f7928138948557d68d77987d981a8db89c85d89f8a0) lp ie O O))&&(U (V 0x18148260330478548620750868938a80b38d58e70f8916126935546d57168576d97dd81f860) 55616679936 qo aF az))&&(U (V 0x7808017c28438c48857867c780884988a8cb38d4506126936546d57567177988197da85b8dc89d81f8e2) 40349356032 fz O O)))&&((((U (V dr) iq gq O O)&&(U (V 0x7808417c28038c48857868078487c988a8cb3cd3ce4506126d36546957567177987d981a85b8dc89d81f8608e2) 44711448576 fz O O))&&(U (V 0x7927d38148558968d7) 53435633713 o2 az az))&&(U (V 0x18018148260330478520648750868938a80b38c38d58e70f8916926135546d57168576986d97dd81e81f860) kn ll aF az)))&&((((U (V 0x7807c18028438c48857867c780884988a8cb4506126536946d57567177987d981a85b8dc89d8e2) 38168309760 fz O O)&&([dk,cr].all (fun r=>(dk::[cr]).contains r)))&&(aF.all (fun a=>a==cr||bw.contains a)))&&(U (V 0x7808018827c38c48457868878c880984a7cb78c8cd84e88f7d08116126937146557566d77988597da8db81c89d81f8a08a18e2) og fs bh az))))&&(((((((U (V jr) ox ij bh bc)&&(U (V 0x4805015824c35c45454865875c850954a4cb48c5cd54e58f4d05116126937146557566d781f8a08a18e2) jv fs bj az))&&(U (V ig) gn gk O O))&&(U (V 0x6407417026036846c57466c768864970a60b34c44d40e44f4d25d35945d56d86d971a75b7de8df8a08e1) lh ef O O))&&((((bu.all (fun a=>bj.contains a))&&(bu.all (fun a=>bd.contains a)))&&(U (V 0x8020150238368480550650748830960a78b48c50d4ce50f6507d169261359465571689781879989a7db75c8dd81e89f8e1) md ek bi az))&&(bR.all (fun a=>bj.contains a))))&&((((bR.all (fun a=>bi.contains a))&&(bj.all (fun a=>a==db||bR.contains a)))&&([db,cw].all (fun r=>(db::[cw]).contains r)))&&(bj.all (fun a=>a==cw||bu.contains a))))&&(((([cw].all (fun r=>(cw::[]).contains r))&&(U (V 0x5c05814824c35045452c62872c82892ca8cc88d78e7cf8108515525135d45958588198da89b79c7dd7de8608e2) mu ie O O))&&(U (V 0x4805814c25c35045452872882c940d40e44f51359471971a75b89f8a08e1) rz ie O O))&&(U (V ml) kr fv O O))))=true:=by decide +kernel
lemma c4:((((((((((U (V eo) mb pd O O)&&(U (V 0x7807c18028438c48854864c75085495ca58b4507927d38148558968d775c) kq fv O O))&&(U (V lg) jo jx az az))&&(U (V gb) dt mo bo az))&&((((O.all (fun a=>a==4032||bo.contains a))&&([4032,dk,da,cr,dm,de,db,cw,cv].all (fun r=>(4032::[dk,da,cr,dm,de,db,cw,cv]).contains r)))&&([dk,da,cr,dm,de,db,cw,cv].all (fun r=>(dk::[da,cr,dm,de,db,cw,cv]).contains r)))&&([da,cr,dm,de,db,cw,cv].all (fun r=>(da::[cr,dm,de,db,cw,cv]).contains r))))&&(((([cr,dm,de,db,cw,cv].all (fun r=>(cr::[dm,de,db,cw,cv]).contains r))&&([dm,de,db,cw,cv].all (fun r=>(dm::[de,db,cw,cv]).contains r)))&&(O.all (fun a=>a==db||bi.contains a)))&&([de,db,cw,cv].all (fun r=>(db::[de,cw,cv]).contains r))))&&((((O.all (fun a=>a==de||bf.contains a))&&([de,cw,cv].all (fun r=>(de::[cw,cv]).contains r)))&&(O.all (fun a=>a==cw||bd.contains a)))&&([cw,cv].all (fun r=>(cw::[cv]).contains r))))&&(((((((O.all (fun a=>a==cv||be.contains a))&&([cv].all (fun r=>(cv::[]).contains r)))&&(U (V gb) 66537902141 dg O O))&&(U (V 0xc12473cd5536d985f) fe dg O O))&&((((U (V jr) gy jw O O)&&(U (V 0x4c06416421c33447c54866074c848930a78b50c68d64e4cf6508115927136946956568976986d985d89e85f8608a1) 44722196480 lm bl aN))&&(U (V jq) jn fv O O))&&(U (V 0x8a04b1470c90061085164d76846457416c36007023a236345f3e131e42069c65d) 1022611200 gy O O)))&&((((U (V 0xc90d510a11604705300601208809414b157) ll qn bl bl)&&(U (V 0x1802c11c22032842452472c844d44e44f7928d37d48158968577988598da7db89c81d81f8608e1) qt ij bc bc))&&(U (V gb) ny ij bc bc))&&(U (V 0x1407412c24438c45c55c66075c830978a48b48c68d5ce5cf8105117526536146957d66576d975a85c8de85f8e08e1) 45801799680 ic be az)))&&((((U (V 0x4407415c28c31442c530660748878944a30b3cc6cd54e84f8d07916d26536547d57566177d869981b7dc81d8de8a1) ez du be az)&&(U (V 0x78019e8c52e37c21e00484d465a34e1c40627ca4d665c35084125f0c75536d93cd843261) iv ez be be))&&(bv.all (fun a=>bh.contains a)))&&(bv.all (fun a=>be.contains a)))))&&(((((((U (V ee) il mq bv bv)&&(U (V 0x1407414425c32c48c57466473484c964a7cb8cc60d8ce48f7507917926938d48d56168178186d979a8db79c85d7de8608e2) nv jy be az))&&(U (V 0x6007416826c36447052c72ca44d4506127136946d57566578df8e2) o5 jy aN az))&&(br.all (fun a=>be.contains a)))&&((((br.all (fun a=>aN.contains a))&&(U (V 0x7807c18028438848c54864c750854958a5cb78c7cd80e84f8908d1) en ez br br))&&(U (V 0x1401421031442c62c82892ca8cc7cd78e88f8108518527d38d48157968978987d985a79b8dc81d81e8a08e18e2) mv ie O O))&&(U (V io) il fp be az)))&&((((U (V dr) fo ek O O)&&(U (V fl) fq ef O O))&&(U (V 0x6007416c27036846452c724828944d3ce40f5d355459571a71b8df8608a1) ia du aN az))&&(U (V 0x4d53567d40526571d31cf1d084e0cc6d124d65b65c8da1582d97c38448028008c52011ca8888468a17e27a0) fg ia be aN)))&&((((co.all (fun a=>be.contains a))&&(U (V 0x2c07414428c31445c56073087892ca48b78c6cd3ce84f8d05516126536d47d575665779869985a81b7dc81d8e08a1) ia du be az))&&(U (V 0x4558cf7615db2c91433527cc65e4d81c60403978116a351d20b08569468e6a07d364d416890722) 647495680 qx be bl))&&(ca.all (fun a=>bj.contains a)))))&&(((((((ca.all (fun a=>be.contains a))&&(U (V jh) nz ic bd az))&&(U (V 0x4505d62ca75c1448e2) 637534246 nz be bd))&&(ch.all (fun a=>az.contains a)))&&((((ch.all (fun a=>be.contains a))&&(U (V 0x20008180238368450520778830960a48b78c80d7ce80f6504d16126938946557167178998da8db75c8608e2) es ek bi az))&&(U (V 0x49e4865e35cb5205085a258a4df4c7561549) jc es bi bi))&&(cf.all (fun a=>az.contains a))))&&((((cf.all (fun a=>bi.contains a))&&(U (V 0x2c07414425c38c460730848978a68d50f8106d38567dc) fp mq cg bv))&&(U (V 0x6007417026836c46454865c758850954a4cb48c4cd54e58f5105d15d36da71b8df8a08a1) du ez ce br))&&(U (V ly) gg jx az az)))&&((((az.all (fun a=>a==de||ce.contains a))&&([de,db,cw,cv].all (fun r=>(de::[db,cw,cv]).contains r)))&&(az.all (fun a=>a==cw||cg.contains a)))&&([db,cw,cv].all (fun r=>(cw::[db,cv]).contains r)))))=true:=by decide +kernel
lemma e0:((((((((((az.all (fun a=>a==db||cf.contains a))&&([db,cv].all (fun r=>(db::[cv]).contains r)))&&(az.all (fun a=>a==cv||ch.contains a)))&&(be.all (fun a=>a==63||ch.contains a)))&&(((([63,4032,da,cx,cr].all (fun r=>(63::[4032,da,cx,cr]).contains r))&&(be.all (fun a=>a==da||ca.contains a)))&&([4032,da,cx,cr].all (fun r=>(da::[4032,cx,cr]).contains r)))&&(be.all (fun a=>a==4032||co.contains a))))&&(((([4032,cx,cr].all (fun r=>(4032::[cx,cr]).contains r))&&(be.all (fun a=>a==cx||br.contains a)))&&(be.all (fun a=>a==cr||bv.contains a)))&&(U (V 0x40070158288328530660748878940a30b3cc6cd54e84f8907916d26536547d57166177d869981b81d81f8e1) eg du bd az)))&&((((U (V 0x1801813026037844852c64874487498ca5cb44c44d68f8105117526136946d58566d78d879981a71b89c85d85e89f) ln lm bd aN)&&(U (V 0x6007016c27436846452872482c92ca78c88d84e8cf8107d17928138d47d585689769975a75b75c85f8608a18e2) lw oi bd bf))&&(bL.all (fun a=>bh.contains a)))&&(U (V 0x8120738d51369981f) es em bL bL)))&&(((((((bL.all (fun a=>bd.contains a))&&(U (V 0x8120738d7928137d48558968d7699) jc em bu bL))&&(U (V 0x2805814027038852c65c744874988a8cb8cc48d8ce60f8907915d25d46557d77987d98da8db89c81d81e8e1) 13107250 jy bd az))&&(U (V 0x28070158240388560748830978b6cd54e8516938177dd) ek ek bd az))&&((((cg.all (fun a=>az.contains a))&&(U (V 0x28070188240358560778830948b60c64d7ce64f7104d17926938147d58968176d985a7dd8e0) jo fs bd az))&&(U (V 0x28058188240370548778830960b78c50d80e80f8906917d47d56577987d985a81b89c81d8e0) lx fs bd az))&&(U (V 0x28070188240358560778830948b78c68d80e80f8905116126537d46957166577986d985a81b89c85d85f8e0) gg fs bd az)))&&((((bd.all (fun a=>a==63||cg.contains a))&&([63,da,cr].all (fun r=>(63::[da,cr]).contains r)))&&(bd.all (fun a=>a==da||bu.contains a)))&&([da,cr].all (fun r=>(da::[cr]).contains r))))&&((((bd.all (fun a=>a==cr||bL.contains a))&&(U (V 0x2805817024038852c65c774844988a8cb8cc48d60e8cf89079175251369461571681781869975b7dd81f8e1) mf py bd az))&&(U (V 0x7807c18028438c48852ca78c7cd80e84f8908d17927d38148558d689775c) fg eg O O))&&(cl.all (fun a=>bh.contains a)))))&&(((((((cl.all (fun a=>bi.contains a))&&(U (V 0x3407c21c34c464530634778830948a60b3cc84e5506d16d26538d46155d675789a75c85e8e2) s7 mq cq bv))&&(U (V fx) eh eh bR bu))&&(U (V 0x6007416826c36447054865c75085494ca58b60c70d68e6cf7506517928d38148557d68977987d981a85b89c8dd) ks jy aN az))&&((((U (V 0x6007416826c36447054865c75085494ca58b48c58d50e54f5d04d16127136946d575665771975c8df8e2) nx jy aN az)&&(U (V js) iw ic aN az))&&(U (V eb) em ek aN az))&&(U (V io) il fp ck br)))&&((((U (V 0x802013825036848052063484c964a7cb38c48f6107918127d37945d57568d77987d981a8db8dc85d81e8e2) nv jy bi az)&&(U (V 0x3406421c34c47c530634760830948a78b38c64d68e60f5108115127147158976da85d81e860) pn kg bi bc))&&(bi.all (fun a=>a==63||cf.contains a)))&&(bi.all (fun a=>a==4032||ck.contains a))))&&(((([4032,da,cx,cr].all (fun r=>(4032::[da,cx,cr]).contains r))&&(bi.all (fun a=>a==da||bR.contains a)))&&([da,cx,cr].all (fun r=>(da::[cx,cr]).contains r)))&&(bi.all (fun a=>a==cx||cq.contains a)))))&&(((((((bi.all (fun a=>a==cr||cl.contains a))&&(U (V 0x1c03427c36444c530878960a48b80f6905118d575689b) du du bf az))&&(U (V fl) fq ef bf az))&&(U (V 0x1804813026037841852c65c74487498ca44c50d68f8107525536946d58566176d97dc8de85f) ln lm bf aN))&&((((U (V 0x8020138250368480538638730848960a78b38d4cf6507d16926136545957168978187997da89b75c8dd8e1) sq ic O O)&&(U (V eo) md ek O O))&&(U (V 0x1442ca4505d675c8e2) ez eg O O))&&(U (V 0x1c07c23434c464578830948a60b78c7cd80e80f5106918948957177987d985a81b89c81d8e0) lx fs bf az)))&&((((U (V 0x1c07c23436444c578830960a48b78c7cd80e80f6905116126538946957167177987d985a81b81c85d8e08a1) gg fs bf az)&&(bz.all (fun a=>bf.contains a)))&&(bz.all (fun a=>bh.contains a)))&&(U (V 0x6007016426c368474528728878c88d7ce84f8108d16126937146d565675779881989a85b7dc8dd81f8a0) jo jx aN az)))&&((((U (V 0x6007016826c364474528778c88d80e84f7d08d16126536946d57167577987d981a85b89c8dd89f) gg jx aN az)&&(U (V fw) es ek aN az))&&(ce.all (fun a=>az.contains a)))&&(U (V fx) eh eh cc ca))))=true:=by decide +kernel
lemma c5:((((((((((U (V 0x407c11c23436444c57c67877c830960a48b64c88d60e40f7105914d28d38d45957567988197da79b7dc8dd89e85f) gp jx bf az)&&(bf.all (fun a=>a==63||ce.contains a)))&&(U (V ee) gn er bo az))&&(cb.all (fun a=>bf.contains a)))&&((((cb.all (fun a=>bo.contains a))&&([4032,db,cw,cv].all (fun r=>(4032::[db,cw,cv]).contains r)))&&(U (V jq) jn fv bh bc))&&(U (V jp) 23628088726 5858710 bh bc)))&&((((U (V 0x1802011c22432842c578c80d7ce84f8908d16126936546d57167577987d981a85b89c8dd) 21810382080 jx bo az)&&(U (V 0x6007016426c36847453064073483c938a44b48c58d4ce54f5105d16126937146d565675769971a89f8a0) qb ic O O))&&(U (V js) iw ic O O))&&(U (V 0x6007416426c36847053064473483c938a40b48c5cd4ce54f5105916127137546d565669775975a75c8df8e08e2) pw ic O O)))&&(((([de,cw].all (fun r=>(cw::[de]).contains r))&&([de].all (fun r=>(de::[]).contains r)))&&(U (V po) fs fs bj az))&&(U (V 0x1401421432c62c82c98cc7cd78e80f8908515d25d45d58587d98da79b89c81d81e8608e1) 53700198450 fz O O)))&&((((((([63,4032,da,cx,cr,de,db,cw,cv].all (fun r=>(da::[63,4032,cx,cr,de,db,cw,cv]).contains r))&&([63,4032,cx,cr,de,db,cw,cv].all (fun r=>(63::[4032,cx,cr,de,db,cw,cv]).contains r)))&&([4032,cx,cr,de,db,cw,cv].all (fun r=>(4032::[cx,cr,de,db,cw,cv]).contains r)))&&([cx,cr,de,db,cw,cv].all (fun r=>(cx::[cr,de,db,cw,cv]).contains r)))&&(((([cr,de,db,cw,cv].all (fun r=>(cr::[de,db,cw,cv]).contains r))&&([db,cw,cv].all (fun r=>(db::[cw,cv]).contains r)))&&(f1 cz 10 13 (B 4095)))&&(f1 dd 9 13 az)))&&((((f1 cz 10 13 bo)&&(f1 cz 10 13 bj))&&(f1 dd 9 13 aN))&&(f1 cz 10 13 bh)))&&((((U (V 0x1802411c22032842c52072483cd3ce5535546d96da85f860) 64340865083 ff aF aF)&&(U (V gb) qj ff aF aF))&&(U (V 0x18048160218330478520650768860938a80b50c4cd64e48f4d07d18125d37547957d68d77996da81c85d8e2) 46171077355 jt aF az))&&(U (V 0x60030148218378460570640758828988a78b68c38d50e58f8104916d259355489585671765889985a81b7dc85d85e81f8e2) 16357786575 jt aF az))))&&(((((((U (V ml) nd fd O O)&&(U (V iz) iu fd O O))&&(U (V 0x7808418027c38c48852472ca3cd4507927d38148558968d76d975c85f8e2) lq fd O O))&&(U (V 0x7808418027c38c48852472ca78c7cd80e84f8908d17928538147d58d68976d975c) mx eg O O))&&((((U (V 0x7808417c28038c48857868078487c988a8cb78c7cd80e84f8d08917928537d48158968d76d96da75c81f8608e2) iv eg O O)&&(U (V 0x1802012421c32842c56066876c864970a74b60c64d68e6cf7107516126936d46557167576d96da81f860) qg ie O O))&&(U (V 0x78c7cd80e84f8908d17927d38148558968d77987d981a85b89c8dd) 11811160779 ie O O))&&(U (V 0x4817826033041854864c77c864934a4cb48c5cd8ce74f4504d16125538546d575665779885981a81b8dc7dd8a08e1) o8 er aF az)))&&((((U (V 0x60018148278330460570628758888940a30b64c40d4ce7cf7116d28935548557d67976987d985a81b89c81d81e8e1) qe o2 aF az)&&(U (V 0x60048178218330460570658788828940a30b68c50d80e88f8107916d25538548158967176588197da89b85c89d89e85f8e0) qd jt aF az))&&(U (V 0x10328940f59571b8a1) 79059 ie O O))&&(U (V 0x1802011c22432842c56066876486c970a74b38d6126936546d571675781f) qf ie O O)))&&((((U (V 0x6066476886c970a74b6126536946d5716757) mj ie O O)&&(U (V 0x3403c14023033844454c654758848950a5cb54c48d50e4cf5905d16526d37146156967576d86d971a7de85f8a0) ru ka bg bn))&&(U (V 0x3803c13423034044453463073c838940a44b3cc38d3ce6926d36546157167576586da81e85f860) tu ka bg bn))&&(U (V pt) kp gk bg bg))))&&(((((((bg.all (fun a=>aF.contains a))&&(ci.all (fun a=>aF.contains a)))&&(ci.all (fun a=>az.contains a)))&&(aF.all (fun a=>a==63||ci.contains a)))&&(((([63,dk].all (fun r=>(63::[dk]).contains r))&&(U (V 0x1442ca4505d675c8e2) sv fu aF aF))&&(U (V 0x4864c750854958a5cb) qu dz aF aF))&&(U (V jp) kv gk bw bg)))&&((((U (V 0x7808418828c37c48054865475885c94ca50b3cd40e44f4507928d37d48158568977988998da7db81c85d) 61218459648 62415 O O)&&(U (V 0x7807c18028c38448854864c75085c954a58b44f4507927d38148958d68577987d981a8db85c89d8a18e2) qz ie O O))&&(U (V 0x48018160248330478550620768860938a80b4cc68d64e50f6907d15d28137547957d68d77987996da8db75c85d7de8608e2) oo jt aF az))&&(U (V 0x18030160248378418520638768850980a60b60c44d74e5cf8d06915125d36d48566d77586997dc81e8df8e0) kv er aF az)))&&((((U (V 0x1816024833047856484c934a7cb70e58f8917927d37545d58968d77987d96da8db89c85d8e0) mr jt aF az)&&(bs.all (fun a=>aF.contains a)))&&(U (V im) qr 62415 O O))&&(U (V 0x7808417c28c38048857868c78488897ca80b3cd3ce44f4507928938d48158567d779881989a7db8dc85d) jm ie O O))))=true:=by decide +kernel
lemma c9:((((((((((U (V im) oj ie O O)&&(U (V 0x4805814c25435045c54865075885494ca5cb40d40e71971a89f8a0) ru ie O O))&&(U (V 0x4864c750854958a5cb78c7cd80e84f8908d17987d981a85b89c8dd) 11814043659 ie O O))&&([63,dk,da,cr].all (fun r=>(63::[dk,da,cr]).contains r)))&&(((([dk,da,cr].all (fun r=>(dk::[da,cr]).contains r))&&(U (V 0x29588f5a141b70910319278c19e1987175912a389d40b10541428e72059a88810289370d41f299587101) 26850100800 lu O O))&&(f1 dd 9 13 bf))&&(f1 cz 10 13 bi)))&&((((f1 dd 9 13 bd)&&(f1 cz 10 13 be))&&(U (V 0x5e349e5615a25204df) 903306560 iq O O))&&(U (V 0x89610a8848d714b8c58140888027d30477c17920067808550c9843) 57797726261 903306560 O O)))&&((((U (V 0x18048160218330478520650768860938a80b50c4cd64e48f4d07d18125d37547957d68d76587d971a75b8dc89d7de8a08e1) oh jt aF az)&&(U (V 0x7807c18028c38448852c92ca44f4507927d38148958d68577987d981a85b89c8dd8e18e2) os ie O O))&&(U (V 0x6007016826436c474528728978c88d80e7cf8508d16126d369471565675779885981a89b7dc8dd85f8a1) rn ie O O))&&(U (V 0x6007016826436c474528728940d40f6126d369471565675789f8a1) td ie O O)))&&(((((((U (V 0x6007416826436c47052c72c92ca44d44f4506127136947556566d76d971b75c8df8e18e2) s3 ie O O)&&(U (V eb) qq gq O O))&&(U (V 0xc12473cd5536d985f) 66521915200 ff aF aF))&&(U (V 0x10328978c7cd80e88f8508d17927d38148558968d77987d981a89b85c8dd) ro ie O O))&&((((U (V jq) ov fd O O)&&(U (V dr) ir ef O O))&&(cj.all (fun a=>aF.contains a)))&&(bo.all (fun a=>a==dm||cj.contains a))))&&((((cj.all (fun a=>bo.contains a))&&(f1 ji 12 13 cj))&&(U (V 0x3403c13823034044454c654750848958a5cb3cc3cd5525536586d97de85f) 221564928 ka bg bn))&&(U (V 0x3403c13823034044453c630738834940a44b4d25536586d97de85f) tj ka bg bn)))&&((((U (V 0x3803c13423034044453463073c838940a44b3cc38d3ce5125535546986d96da81e85f860) mj ka bg bn)&&(f1 fa 10 13 bg))&&(U (V fx) iy gj bq bq))&&(U (V kf) 937168375 sc bs bq))))&&(((((((f1 937168375 10 13 bs)&&(U (V 0x6007416c27036846453064473c840938a34b48c5cd54e58f5104d15d371a71b8df8608a1) ez du aN az))&&(U (V dr) ir ef aN az))&&(U (V eb) 55616471091 ef aN az))&&((((U (V fw) 57797509173 ef aN az)&&(U (V dr) fo ek aN az))&&(U (V 0x6007016c27436846453064073c844938a34b48c58d54e5cf5104d15535545955d669975a75b75c89f8608e18e2) eg du aN az))&&(f1 gl 10 13 (B 4015))))&&(((((B 4015).all (fun a=>aN.contains a))&&(U (V jr) 33814216735 fa bw bg))&&(f1 33814216735 10 13 bw))&&(f1 du 7 13 ce)))&&((((f1 cz 10 13 cb)&&(U (V ee) mt jj bx bp))&&(bx.all (fun a=>bc.contains a)))&&(bx.all (fun a=>bf.contains a)))))&&(((((((f1 ql 11 13 bx)&&(f1 eh 8 13 cc))&&(f1 dx 9 13 cn))&&(f1 fp 8 13 bz))&&((((f1 dd 9 13 cf)&&(f1 il 8 13 ck))&&(U (V 0x2000813825036848052465073c85496ca84b54c3cd54e48f6107918528137945d57568d77988d985a81b8dc7dd81e85f8e2) 738377772 pn bi az))&&(U (V 0x8050138220368480538648730838960a78b68c58d40e60f7108918125d38947957568d78988d975a81b8dc7dd7de8a08e1) 886259712 5857302 bi az)))&&((((cp.all (fun a=>bc.contains a))&&(cp.all (fun a=>bi.contains a)))&&(f1 lk 10 13 cp))&&(f1 eh 8 13 bR)))&&((((f1 s7 8 13 cq)&&(f1 dt 9 13 cl))&&(f1 qi 11 13 bn))&&(bn.all (fun a=>az.contains a)))))=true:=by decide +kernel
lemma g3:((((((((U (V 0xc08413c22435446c56c68c74482c95ca74b84c7cd7ce8cf4d06518d28137d46557d669775879985a8dc89f) 44023585344 ka bt bn)&&(U (V 0x6007417026c36846456066476886c970a74b44d40e5d359475971a8df8a0) 1039654720 fa O O))&&((U (V o0) 65446874880 mo bo az)&&((U (V o0) 62174764608 km bt bn)&&(U (V o0) 62174531136 qm bt bn))))&&((U (V 0x6c07417026036846456066476886c970a74b3cc44d40e5525d35946d875971a85e8df8a0) 1022365440 ef O O)&&(bt.all (fun a=>bo.contains a))))&&((f1 fe 11 13 bt)&&((U (V po) 30072111132 nq bk bk)&&(U (V 0x4805015825434c45c54865874c854950a5cb48c4cd50e54f5905d16126937146d565675771971a81f8a0) 30541873152 nq bk bk))))&&(((((U (V jp) 27924103194 kg bh bc)&&(U (V lg) 30534533148 kg bh bc))&&((U (V 0x1802412021c32842c578c84d80e7cf8908d15536d9) 30541873180 ij bh bc)&&((U (V 0x6007417026c36846452c728878c8cd88e84f8107d15d3594) 1022607420 gy bp bk)&&(f1 qk 10 13 bp))))&&((f1 kh 9 13 bq)&&((U (V 0x6007416427036846c52c72c82892ca44d44e40f4506126d37546956567177988d97da89b81c85d81f8a08e18e2) jl du aN az)&&(U (V fr) iv du aN az))))&&((U (V 0x6007416427036846c56066c774868964a70b44d44e40f4506127136d46557566977988d97da89b81c85d) mx du aN az)&&((U (V 0x4864c750854958a5cb48c4cd50e54f5905d1) it ol aN aN)&&(U (V oz) mw ko cd cd)))))&&(((((f1 mw 10 13 cd)&&(f1 gy 9 13 bk))&&((f1 fp 8 13 cg)&&((f1 cz 10 13 (B 3069))&&(U (V fx) lk lk cm cp))))&&((f1 lk 10 13 cm)&&((f1 eh 8 13 bu)&&(f1 dx 9 13 (B 3055)))))&&(((B 3055).all (fun a=>aN.contains a))&&((f1 dd 9 13 bL)&&(f1 dd 9 13 ch)))))&&(((((f1 dx 9 13 co)&&(U (V 0x1804811827833046052465477888493ca6cb3cc58d3ce88f7115525547d56576d86da8db860) li ej be aN))&&((U (V 0x4817821833046055478483ca6cb58d88e7117d46578da) kq ej be aN)&&((U (V 0x18018178248330460520678780850938a68b38c38d88e58f7115125138546d76986998da81f) my ej be aN)&&(U (V 0x1801817824833046051c67c84c934a64b34c88e58f7114d28546d76588da7de) 47983018028 ej be aN))))&&((U (V 0x1c07c24c33446452464c78485493ca6cb54c4cd78e48f5506118945957176d88da71b85e8a1) it ol be aN)&&((f1 qv 10 13 (B 2043))&&((B 2043).all (fun a=>be.contains a)))))&&((f1 eh 8 13 ca)&&((f1 ez 7 13 br)&&(f1 il 8 13 bv)))))=true:=by decide +kernel
lemma n5:(((((((a1 jy 4194306 ts 255 0 0 4 Ni)&&(a1 jx rv px 255 0 0 3 Nj))&&(a1 fz rv 790545 gr 32 32 4 Nk))&&(a1 fs 5242886 px 255 0 0 4 Nl))&&((((a1 kn 20132864000 35483819200 cy 32 34 7 Nm)&&(a1 ij tf tp dw 32 32 5 Li))&&(a1 ek kx pk gr 0 0 5 Lj))&&(a1 ie 40962 4809 pm 0 0 3 Cw)))&&((((a1 ef kx tm dw fy 0x22821 6 Lk)&&(a1 jw ik mi cy 2080 2081 7 Ll))&&(a1 kg pc 2621464 gr 32 33 5 Lm))&&(a1 gk pc rx dw 2080 2081 6 Ln)))&&((((a1 kl rj rg cy ea 0x8a18e38e3 8 Lo)&&(a1 eg th pl gr 0 0 5 Lp))&&(a1 fv kz pl dw 32 32 6 Lq))&&(a1 pd mg pk gu 32 32 6 Lr)))=true:=by decide +kernel
lemma n6:(((((((a1 eh jf ph fk ev 0x861861 7 Ls)&&(a1 ic tg 34078736 511 0 0 3 Mi))&&(a1 dd ed ec cy ex 0x248218628a2 8 Lt))&&(a1 ei gx gf cs 2080 2080 9 Lu))&&((((a1 du su 42467376 gr 32 33 6 Lv)&&(a1 mf su 42470576 gu 32 32 7 Lw))&&(a1 ei gx gf cs 2080 2145 9 Lx))&&(a1 ek kx pk gr 32 33 6 Ly)))&&((((a1 ef kx tm dw 32 32 7 Lz)&&(a1 jw ik mi cy 32 32 8 Ma))&&(a1 ei gx gf cs 2080 2082 9 Mb))&&(a1 pa 273678340 203423768 gr 32 33 5 Cq)))&&((((a1 gj kx mi dw 32 33 7 Cr)&&(a1 ju jf tk kd ev 0x821860 8 Ho))&&(a1 ju jf tk kd fy 0x21860 8 Hp))&&(a1 ei gx gf cs 32 32 9 Mc)))=true:=by decide +kernel
lemma n7:(((((((a1 ei gx gf cs fy 0x238a0 9 Md)&&(a1 it np re cy 32 35 8 Me))&&(a1 ko np ra gi 32 32 9 Mf))&&(a1 dz gh gc di 32 32 10 Mg))&&((((a1 dz gh gc di 32 34 10 Mh)&&(a1 s9 268525574 100663312 pm 32 32 4 Mj))&&(a1 fv kz pl dw 2080 2209 7 Mk))&&(a1 sr 809705474 42470576 kc 32 32 8 Ml)))&&((((a1 dz gh gc di 32 33 10 Mm)&&(a1 ka 262 234881672 pm 0 0 4 Mn))&&(a1 lm 20132659200 35483815104 gu 32 33 6 Mo))&&(a1 lr 11274289154 34527513256 gu 32 33 6 Mp)))&&((((a1 iu 11274461186 35618033705 cy ev 0x861863 8 Mq)&&(a1 dz gh gc di 32 33 10 Mr))&&(a1 dz gh gc di 32 33 10 Ms))&&(a1 dz gh gc di 32 36 10 Mt)))=true:=by decide +kernel
lemma n8:(((((((a1 fb jd lc dj fy ry 10 Mu)&&(a1 fb jd lc dj 2080 2145 10 Mv))&&(a1 s5 ky 234882712 dh fy 0x228a0 8 Bq))&&(a1 fd kz pg cy ea 0x8a38e3860 8 Hq))&&((((a1 fd kz pg cy et 0x238e3860 8 Hr)&&(a1 fu ky mh dc 2080 2080 9 Br))&&(a1 fb jd lc dj 2080 2082 10 Bs))&&(a1 fb jd lc dj fy ry 10 Bt)))&&((((a1 eu je jg cs 2080 2145 9 Bu)&&(a1 eu je jg cs 2080 2081 9 Bv))&&(a1 eu je jg cs 2080 2145 9 Bw))&&(a1 eu je jg cs 32 32 9 Bx)))&&((((a1 62415 57606 4809 fk 32 32 4 Db)&&(a1 fd kz pg cy ea 0x8a38a18a0 7 By))&&(a1 er nj kt dw fy 0x218a2 6 Cz))&&(a1 eu je jg cs 0x820820820820820820 0x8a29658618a4922864 9 He)))=true:=by decide +kernel
lemma n9:(((((((a1 eu je jg cs ep 0x9658618a4922864 9 Hf)&&(a1 fb jd lc dj ea 0x8238e4922 10 Bz))&&(a1 ej rm rh dw fy 0x208a2 7 Ca))&&(a1 dg ds dy cu 2080 2211 10 Cb))&&((((a1 dt gz fh dh ev 0x8638e0 8 Cc)&&(a1 ij tf tp dw 32 33 7 Dj))&&(a1 gm ds fh dc et 0x218218e4 9 Hm))&&(a1 gm ds fh dc ev 0x8218e4 9 Hn)))&&((((a1 dg ds dy cu 32 32 10 Cd)&&(a1 er nj kt dw 2080 2210 7 Ce))&&(a1 jj la kt kc 32 32 8 Cf))&&(a1 dg ds dy cu 32 33 10 Cg)))&&((((a1 dg ds dy cu 32 33 10 Ch)&&(a1 oy rq 237502472 fk 0 0 6 Ci))&&(a1 jj la kt kc 2080 2147 8 Cj))&&(a1 km la rc dc 32 32 9 Ck)))=true:=by decide +kernel
lemma o4:(((((((a1 dg ds dy cu 32 32 10 Cl)&&(a1 dg ds dy cu 32 33 10 Cm))&&(a1 fa ik ld df 2080 2081 8 Cn))&&(a1 dg ds dy cu et 0x23865964 10 Hg))&&((((a1 dg ds dy cu ev 0x865964 10 Hh)&&(a1 oi nn ri gu ev 0x8228a2 7 Co))&&(a1 dg ds dy cu 2080 2211 10 Cp))&&(a1 gq mg pe dh 32 32 8 Cs)))&&((((a1 fa ik ld df 32 32 9 Ct)&&(a1 gq mg pe dh fy 0x228e2 8 Cu))&&(a1 fa ik ld df 32 32 9 Cv))&&(a1 o2 809697280 25432113 dw 32 32 4 Cx)))&&((((a1 jt 809730048 161747001 nr 2080 2209 6 Cy)&&(a1 gq mg pe dh ev 0x8228a0 7 Da))&&(a1 fa ik ld df ep 0x9218a28a2964922 9 Dc))&&(a1 ff nl ng cs 32 33 9 Dd)))=true:=by decide +kernel
lemma o6:(((((((a1 ff nl ng cs 32 32 9 De)&&(a1 qo rl 34493956152 dw 32 32 5 Df))&&(a1 ll rl 35584479289 cy ev 0x8618a1 6 Dg))&&(a1 ff nl ng cs ke 0x248a19239628a2 9 Dh))&&((((a1 dg ds dy cu 2080 2080 10 Di)&&(a1 dt gz fh dh fy 0x208e3 8 Dk))&&(a1 dg ds dy cu 32 33 10 Dl))&&(a1 gk pc rx dw 32 32 5 Dm)))&&((((a1 dt gz fh dh ea 0x8218a38e2 8 Hd)&&(a1 dt gz fh dh ea 0x8618a38e2 8 Hy))&&(a1 dt gz fh dh et 0x218a38e2 8 Hz))&&(a1 gm ds fh dc 32 32 9 Dn)))&&((((a1 dg ds dy cu 32 32 10 Do)&&(a1 dg ds dy cu dl 0x8a38e39a6922 10 Hb))&&(a1 jx rv px 255 0 0 4 Eh))&&(a1 mo 30875320324 rf dh ex 0x238e19218a2 8 Fj)))=true:=by decide +kernel
lemma o7:(((((((a1 dg ds dy cu dl 0x8638e39a6922 10 Hu)&&(a1 dg ds dy cu ex 0x238e39a6922 10 Hv))&&(a1 a8 ey ft ct dq sd 13 Dp))&&(a1 a8 ey ft ct dl 0x9658a49659e4 13 Dq))&&((((a1 ic tg 34078736 511 0 0 4 Dr)&&(a1 mq 28722593794 34527510584 fk et sf 8 Ds))&&(a1 cz dp dn cs 32 33 10 Dt))&&(a1 ez 536871174 100665504 gr 2080 2210 7 Du)))&&((((a1 ej rm rh dw 32 32 8 Dv)&&(a1 cz dp dn cs 32 33 10 Dw))&&(a1 fp nm ni fk 32 32 7 Dx))&&(a1 dx fj gw dh ex 0x229228a3865 9 Dy)))&&((((a1 cz dp dn cs 32 32 10 Dz)&&(a1 eh jf ph fk ev 0x8e18a3 8 Ea))&&(a1 dd ed ec cy 32 32 9 Eb))&&(a1 cz dp dn cs 32 32 10 Ec)))=true:=by decide +kernel
lemma o9:(((((((a1 dd ed ec cy et 0x248e38a2 9 Ed)&&(a1 dd ed ec cy et 0x228a3922 9 Ee))&&(a1 dd ed ec cy 32 32 9 Ef))&&(a1 dd ed ec cy 32 33 9 Eg))&&((((a1 dd ed ec cy dl 0x9238e38a4922 9 Ei)&&(a1 cz dp dn cs 32 32 10 Ej))&&(a1 cz dp dn cs ev 0x9248e3 10 Ek))&&(a1 em 20132659202 ri gr 32 33 6 El)))&&((((a1 dd ed ec cy ev 0x8a2861 9 Em)&&(a1 eh jf ph fk ev 0x863863 8 En))&&(a1 dd ed ec cy 32 32 9 Eo))&&(a1 dd ed ec cy dl 0x9249248638e2 9 Ep)))&&((((a1 py th 117441745 gu 32 32 6 Eq)&&(a1 cz dp dn cs ep 0x8e08e38e3925961 10 Er))&&(a1 dt gz fh dh et 0x238e2921 9 Es))&&(a1 cz dp dn cs 32 32 10 Et)))=true:=by decide +kernel
lemma p0:(((((((a1 cz dp dn cs 32 33 10 Eu)&&(a1 cz dp dn cs 32 33 10 Ev))&&(a1 fp nm ni fk et sf 8 Ew))&&(a1 dx fj gw dh 32 32 9 Ex))&&((((a1 cz dp dn cs 32 32 10 Ey)&&(a1 cz dp dn cs 32 32 10 Ez))&&(a1 cz dp dn cs ea 0x8e49648a3 10 Fa))&&(a1 ip o3 tn cy ex 0x218628a48a0 8 Hk)))&&((((a1 ip o3 tn cy ea 0x8628a48a0 8 Hl)&&(a1 fp nm ni fk et 0x238e38e1 8 Fb))&&(a1 dd ed ec cy 32 32 9 Fc))&&(a1 dd ed ec cy dl 0x8a2924921862 9 Fd)))&&((((a1 dd ed ec cy 32 32 9 Fe)&&(a1 dd ed ec cy ea 0x9249238a2 9 Ff))&&(a1 cz dp dn cs ep 0x8638e08648e28e4 10 Gx))&&(a1 cz dp dn cs dl 0x8e08648e28e4 10 Gy)))=true:=by decide +kernel
lemma n2:(((((((a1 5858710 5333254 ts gu 0 0 5 Fg)&&(a1 cz dp dn cs dl 0x9228e48a5961 10 Fh))&&(a1 cz dp dn cs 32 32 10 Fi))&&(a1 dx fj gw dh fm tr 8 Hc))&&((((a1 dx fj gw dh sl sk 8 Hw)&&(a1 dx fj gw dh tP tO 8 Hx))&&(a1 cz dp dn cs ep 0x8618e59a3924921 10 Fk))&&(a1 cz dp dn cs 32 32 10 Fl)))&&((((a1 cz dp dn cs ex 0x25964921861 10 Fm)&&(a1 cz dp dn cs ma 0x25964924924921861 10 Fn))&&(a1 gk pc rx dw fy 0x228a1 7 Fp))&&(a1 fu ky mh dc jb rt 9 Gw)))&&((((a1 fu ky mh dc jb rr 9 Hs)&&(a1 fu ky mh dc dq se 9 Ht))&&(a1 dz gh gc di ea 0x8228a28e3 10 Fo))&&(a1 el ix gv df 32 33 9 Fq)))=true:=by decide +kernel
lemma n3:(((((((a1 el ix gv df ex 0x228a29648a2 9 Fr)&&(a1 el ix gv df 32 33 9 Fs))&&(a1 el ix gv df dl 0x9659228a28a2 9 Ft))&&(a1 el ix gv df ma 0x259659658a28a2962 9 Fu))&&((((a1 qh 32217751558 gv dj 32 32 10 Fv)&&(a1 a8 ey ft ct pv pu 13 Fw))&&(a1 a8 ey ft ct ep 0x9a89658a38e39a5 13 Fx))&&(a1 jk nn rd dc ep 0x861824924924864 8 Hi)))&&((((a1 jk nn rd dc dl 0x824924924864 8 Hj)&&(a1 gl fj nh dc ea 0x8a2865822 9 Gz))&&(a1 gl fj nh dc et 0x22865822 9 Ha))&&(a1 ji ou rb dv fm tq 12 Fy)))&&((((a1 oa 1105926 254545929 nr fy ry 7 Fz)&&(a1 fa ik ld df ke 0x228a5965965862 10 Ga))&&(a1 kh jf ti kd 2080 2145 9 Gb))&&(a1 sc o3 245894840 gi 32 32 10 Gc)))=true:=by decide +kernel
lemma n4:(((((((a1 dx fj gw dh ea 0x8a28a28a2 9 Gd)&&(a1 gl fj nh dc ea 0x8a08a28a3 10 Ge))&&(a1 ql 28727025666 34538524344 dj ex 0x229a69638a3 11 Gf))&&(a1 pn 5243142 ts gr 32 32 5 Gg))&&((((a1 5857302 5332998 px 16383 32 32 5 Gh)&&(a1 lk jd ti df ev 0x9248a2 10 Gi))&&(a1 kl rj rg cy fy 0x218a1 8 Gj))&&(a1 ei gx gf cs dl 0x8639248628e0 10 Gk)))&&((((a1 qi 33023057926 gf od 32 32 11 Gl)&&(a1 km la rc dc ev 0x8a2922 9 Gm))&&(a1 qm nj 35595223097 0x7fffffffffffff 32 32 7 Gn))&&(a1 fe ku lv cu dl 0x9238628a6962 11 Go)))&&((((a1 nq rq 2621448 pm 0 0 4 Gp)&&(a1 rp 15032385542 234881032 gr 0 0 4 Gq))&&(a1 gy 32485933062 mi cy ke 0x248638e49248a3 9 Gr))&&(a1 qk 30875566084 rf dc 32 32 10 Gs)))=true:=by decide +kernel
lemma R1:((a1 ol 15569256710 34594622120 cy ea 0x8a28a48a2 9 Gt)&&((a1 ko np ra gi 32 32 10 Gu)&&(a1 qv 15570493446 re df et 0x208a28a2 10 Gv)))=true:=by decide +kernel
lemma M6:a4 jy 4194306 ts 255 0 0 4 [] Ni az=true:=by decide +kernel
lemma s0:N jy az 4:=c6 (J (J n5)) a3 M6
lemma s1:N qx bl 4:=X (J (J (J c0))) s0
lemma tI:a4 jx rv px 255 0 0 3 [] Nj O=true:=by decide +kernel
lemma h7:b5 jx 3:=m0 (H (J n5)) a3 tI
lemma tJ:a4 fz rv 790545 gr 32 32 4 [] Nk O=true:=by decide +kernel
lemma m6:b5 fz 4:=m0 (I (J n5)) (E h7 a3) tJ
lemma tM:b5 477103872 4:=b8 (X (H (J (J c0))) (a7 m6))
lemma tK:a4 fs 5242886 px 255 0 0 4 [] Nl az=true:=by decide +kernel
lemma k6:N fs az 4:=c6 (G (J n5)) a3 tK
lemma Nn:N qy bl 4:=X (I (J (J c0))) k6
lemma M7:N gp aN 4:=X (G (J (J c0))) k6
lemma tL:a4 kn 20132864000 35483819200 cy 32 34 7 [] Nm aN=true:=by decide +kernel
lemma tN:N kn aN 7:=c6 (J (H n5)) (E M7 a3) tL
lemma No:N qn bl 7:=X (J (H (J c0))) tN
lemma A9:b5 lj 4:=b8 (X (H (H (J c0))) (a7 m6))
lemma qB:a4 ij tf tp dw 32 32 5 [] Li O=true:=by decide +kernel
lemma rP:b5 ij 5:=m0 (H (H n5)) (E A9 a3) qB
lemma rQ:b5 ny 5:=b8 (X (I (H (J c0))) (a7 rP))
lemma rR:b5 357826581 4:=b8 (X (G (H (J c0))) (a7 m6))
lemma qC:a4 ek kx pk gr 0 0 5 [] Lj O=true:=by decide +kernel
lemma w8:b5 ek 5:=m0 (I (H n5)) a3 qC
lemma Vy:a4 ie 40962 4809 pm 0 0 3 [] Cw O=true:=by decide +kernel
lemma i9:b5 ie 3:=m0 (G (H n5)) a3 Vy
lemma F8:b5 lu 3:=b8 (X (J (I (J c0))) (a7 i9))
lemma oG:b5 119275527 3:=b8 (X (H (I (J c0))) (a7 F8))
lemma qD:a4 ef kx tm dw fy 0x22821 6 [] Lk O=true:=by decide +kernel
lemma q9:b5 ef 6:=m0 (J (I n5)) (E rR (E w8 (E oG a3))) qD
lemma X5:b5 gj 6:=b8 (X (I (I (J c0))) (a7 q9))
lemma qE:a4 jw ik mi cy 2080 2081 7 [] Ll O=true:=by decide +kernel
lemma M0:b5 jw 7:=m0 (H (I n5)) (E rQ (E X5 a3)) qE
lemma X6:N oe bh 4:=X (G (I (J c0))) k6
lemma F9:N gp bh 4:=X (J (G (J c0))) k6
lemma M1:N mz bh 4:=X (H (G (J c0))) s0
lemma X7:N ks bh 4:=X (I (G (J c0))) s0
lemma qF:a4 kg pc 2621464 gr 32 33 5 [] Lm bc=true:=by decide +kernel
lemma u6:N kg bc 5:=c6 (I (I n5)) (E (Y 4091 h7) a3) qF
lemma qG:a4 gk pc rx dw 2080 2081 6 [] Ln bc=true:=by decide +kernel
lemma X8:N gk bc 6:=c6 (G (I n5)) (E (Y 4091 m6) (E u6 a3)) qG
lemma rS:N 62292230202 bh 6:=X (G (G (J c0))) X8
lemma Mw:N rk bh 5:=X (J (J (H c0))) u6
lemma qH:a4 kl rj rg cy ea 0x8a18e38e3 8 [] Lo bh=true:=by decide +kernel
lemma rT:N kl bh 8:=c6 (J (G n5)) (E X6 (E F9 (E M1 (E X7 (E rS (E Mw a3)))))) qH
lemma w9:b5 es 5:=b8 (X (H (J (H c0))) (a7 w8))
lemma G0:b5 em 5:=b8 (X (I (J (H c0))) (a7 w8))
lemma qI:a4 eg th pl gr 0 0 5 [] Lp O=true:=by decide +kernel
lemma k5:b5 eg 5:=m0 (H (G n5)) a3 qI
lemma u7:b5 en 5:=b8 (X (G (J (H c0))) (a7 k5))
lemma qJ:a4 fv kz pl dw 32 32 6 [] Lq O=true:=by decide +kernel
lemma B0:b5 fv 6:=m0 (I (G n5)) (E k5 a3) qJ
lemma rU:b5 ej 6:=b8 (X (J (H (H c0))) (a7 B0))
lemma qK:a4 pd mg pk gu 32 32 6 [] Lr O=true:=by decide +kernel
lemma X9:b5 pd 6:=m0 (G (G n5)) (E w8 a3) qK
lemma Mx:b5 lw 6:=b8 (X (H (H (H c0))) (a7 X9))
lemma M2:b5 jc 5:=b8 (X (I (H (H c0))) (a7 w8))
lemma B1:b5 du 5:=b8 (X (G (H (H c0))) (a7 k5))
lemma G1:b5 ia 5:=b8 (X (J (I (H c0))) (a7 k5))
lemma qL:a4 eh jf ph fk ev 0x861861 7 [] Ls O=true:=by decide +kernel
lemma r0:b5 eh 7:=m0 (J (J n6)) (E w8 (E M2 (E B1 (E G1 a3)))) qL
lemma rB:a4 ic tg 34078736 511 0 0 3 [] Mi O=true:=by decide +kernel
lemma D5:b5 ic 3:=m0 (H (J n6)) a3 rB
lemma K5:b5 nf 3:=b8 (X (H (I (H c0))) (a7 D5))
lemma qM:a4 dd ed ec cy ex 0x248218628a2 8 [] Lt O=true:=by decide +kernel
lemma G2:b5 dd 8:=m0 (I (J n6)) (E w9 (E G0 (E u7 (E rU (E Mx (E r0 (E K5 a3))))))) qM
lemma qN:a4 ei gx gf cs 2080 2080 9 [] Lu bh=true:=by decide +kernel
lemma rV:Z ei bh 9 []:=b9 (G (J n6)) (E rT (E (Y 4063 G2) a3)) qN
lemma My:N nx az 4:=X (I (I (H c0))) s0
lemma qO:a4 du su 42467376 gr 32 33 6 [] Lv az=true:=by decide +kernel
lemma l9:N du az 6:=c6 (J (H n6)) (E My a3) qO
lemma qP:a4 mf su 42470576 gu 32 32 7 [] Lw az=true:=by decide +kernel
lemma Mz:N mf az 7:=c6 (H (H n6)) (E l9 a3) qP
lemma rW:N 45812809770 aN 7:=X (G (I (H c0))) Mz
lemma qQ:a4 ei gx gf cs 2080 2145 9 [cr] Lx aN=true:=by decide +kernel
lemma rX:Z ei aN 9 [cr]:=b9 (I (H n6)) (E (Y 4079 r0) (E rW a3)) qQ
lemma qR:a4 ek kx pk gr 32 33 6 [] Ly az=true:=by decide +kernel
lemma u8:N ek az 6:=c6 (G (H n6)) (E k6 a3) qR
lemma qS:a4 ef kx tm dw 32 32 7 [] Lz az=true:=by decide +kernel
lemma v4:N ef az 7:=c6 (J (I n6)) (E u8 a3) qS
lemma Y0:N gj az 7:=X (J (G (H c0))) v4
lemma qT:a4 jw ik mi cy 32 32 8 [] Ma az=true:=by decide +kernel
lemma rY:N jw az 8:=c6 (H (I n6)) (E Y0 a3) qT
lemma rZ:N gy az 8:=X (H (G (H c0))) rY
lemma qU:a4 ei gx gf cs 2080 2082 9 [cx,cr] Mb az=true:=by decide +kernel
lemma sA:Z ei az 9 [cx,cr]:=b9 (I (I n6)) (E l9 (E rZ a3)) qU
lemma J4:b5 kk 6:=b8 (X (I (G (H c0))) (a7 q9))
lemma dE:b5 340787220 3:=b8 (X (G (G (H c0))) (a7 h7))
lemma Vs:a4 pa 273678340 203423768 gr 32 33 5 [] Cq bq=true:=by decide +kernel
lemma S4:N pa bq 5:=c6 (G (I n6)) (E (Y 3575 dE) a3) Vs
lemma Vt:a4 gj kx mi dw 32 33 7 [] Cr bq=true:=by decide +kernel
lemma J5:N gj bq 7:=c6 (J (G n6)) (E S4 a3) Vt
lemma Ix:N ef bs 7:=X (J (J (I c0))) J5
lemma aS:a4 ju jf tk kd ev 0x821860 8 [] Ho bs=true:=by decide +kernel
lemma pL:Z ju bs 8 []:=b9 (H (G n6)) (E (Y 4023 r0) (E (Y 4023 q9) (E (Y 4023 J4) (E Ix a3)))) aS
lemma aT:a4 ju jf tk kd fy 0x21860 8 [dm] Hp bj=true:=by decide +kernel
lemma pM:Z ju bj 8 [dm]:=b9 (I (G n6)) (E (Y 4087 r0) (E (Y 4087 q9) (E (Y 4087 J4) a3))) aT
lemma pN:Z ju bj 8 []:=c8 dm (H (J (I c0))) pL (c7 (I (J (I c0))) pM)
lemma Y1:N ju bj 8:=k8 pN
lemma Na:N kh bj 8:=X (G (J (I c0))) Y1
lemma qV:a4 ei gx gf cs 32 32 9 [63,cx,cr] Mc bj=true:=by decide +kernel
lemma sB:Z ei bj 9 [63,cx,cr]:=b9 (G (G n6)) (E Na a3) qV
lemma M3:b5 jl 5:=b8 (X (J (H (I c0))) (a7 k5))
lemma qW:a4 ei gx gf cs fy 0x238a0 9 [63,da,cx,cr] Md O=true:=by decide +kernel
lemma sC:Z ei O 9 [63,da,cx,cr]:=b9 (J (J n7)) (E (a7 G2) (E (a7 X5) (E (a7 M3) a3))) qW
lemma sD:Z ei O 9 [63,cx,cr]:=c8 da (H (H (I c0))) sB (c7 (I (H (I c0))) sC)
lemma sE:Z ei O 9 [cx,cr]:=c8 63 (G (H (I c0))) sA (c7 (J (I (I c0))) sD)
lemma sF:Z ei O 9 [cr]:=c8 cx (H (I (I c0))) rX (c7 (I (I (I c0))) sE)
lemma sG:Z ei O 9 []:=c8 cr (G (I (I c0))) rV (c7 (J (G (I c0))) sF)
lemma sH:b5 ei 9:=b8 (k8 sG)
lemma qX:a4 it np re cy 32 35 8 [] Me bk=true:=by decide +kernel
lemma sI:N it bk 8:=c6 (H (J n7)) (E (b4 (H (G (I c0))) M1) a3) qX
lemma qY:a4 ko np ra gi 32 32 9 [] Mf bk=true:=by decide +kernel
lemma sJ:N ko bk 9:=c6 (I (J n7)) (E sI a3) qY
lemma sK:N mw bk 9:=X (I (G (I c0))) sJ
lemma qZ:a4 dz gh gc di 32 32 10 [] Mg bk=true:=by decide +kernel
lemma sL:Z dz bk 10 []:=b9 (G (J n7)) (E sK a3) qZ
lemma sM:N lr aN 7:=X (G (G (I c0))) Mz
lemma rA:a4 dz gh gc di 32 34 10 [cr] Mh cd=true:=by decide +kernel
lemma sN:Z dz cd 10 [cr]:=b9 (J (H n7)) (E (b4 (J (J (G c0))) sM) a3) rA
lemma Nb:N s8 bc 5:=X (H (J (G c0))) u6
lemma sO:b5 nz 3:=b8 (X (I (J (G c0))) (a7 D5))
lemma rC:a4 s9 268525574 100663312 pm 32 32 4 [] Mj O=true:=by decide +kernel
lemma sP:b5 s9 4:=m0 (H (H n7)) (E sO a3) rC
lemma rD:a4 fv kz pl dw 2080 2209 7 [] Mk bc=true:=by decide +kernel
lemma B2:N fv bc 7:=c6 (I (H n7)) (E Nb (E (Y 4091 sP) a3)) rD
lemma Nc:N ss bc 7:=X (G (J (G c0))) B2
lemma rE:a4 sr 809705474 42470576 kc 32 32 8 [] Ml bc=true:=by decide +kernel
lemma sQ:N sr bc 8:=c6 (G (H n7)) (E Nc a3) rE
lemma Y2:N oq bc 8:=X (J (H (G c0))) sQ
lemma rF:a4 dz gh gc di 32 33 10 [cx,cr] Mm bp=true:=by decide +kernel
lemma sR:Z dz bp 10 [cx,cr]:=b9 (J (I n7)) (E (b4 (H (H (G c0))) Y2) a3) rF
lemma rG:a4 ka 262 234881672 pm 0 0 4 [] Mn bn=true:=by decide +kernel
lemma z4:N ka bn 4:=c6 (H (I n7)) a3 rG
lemma Nd:N jm bn 4:=X (I (H (G c0))) z4
lemma rH:a4 lm 20132659200 35483815104 gu 32 33 6 [] Mo aN=true:=by decide +kernel
lemma M4:N lm aN 6:=c6 (I (I n7)) (E M7 a3) rH
lemma Nf:N qw bl 6:=X (G (H (G c0))) M4
lemma sS:b5 my 6:=b8 (X (J (I (G c0))) (a7 B0))
lemma sT:N o5 az 4:=X (H (I (G c0))) s0
lemma rI:a4 lr 11274289154 34527513256 gu 32 33 6 [] Mp az=true:=by decide +kernel
lemma sU:N lr az 6:=c6 (G (I n7)) (E sT a3) rI
lemma sV:N 46892318763 bl 6:=X (I (I (G c0))) sU
lemma rJ:a4 iu 11274461186 35618033705 cy ev 0x861863 8 [] Mq bn=true:=by decide +kernel
lemma M5:N iu bn 8:=c6 (J (G n7)) (E Nd (E (b4 (G (I (G c0))) Nf) (E (Y 3582 sS) (E (b4 (G (I (G c0))) sV) a3)))) rJ
lemma Ng:N lq bt 8:=X (J (G (G c0))) M5
lemma rK:a4 dz gh gc di 32 33 10 [dk,cx,cr] Mr bt=true:=by decide +kernel
lemma sW:Z dz bt 10 [dk,cx,cr]:=b9 (H (G n7)) (E Ng a3) rK
lemma rL:a4 dz gh gc di 32 33 10 [4032,dk,cx,cr] Ms bn=true:=by decide +kernel
lemma sX:Z dz bn 10 [4032,dk,cx,cr]:=b9 (I (G n7)) (E M5 a3) rL
lemma rM:a4 dz gh gc di 32 36 10 [63,4032,dk,cx,cr] Mt bl=true:=by decide +kernel
lemma sY:Z dz bl 10 [63,4032,dk,cx,cr]:=b9 (G (G n7)) (E (Y 3583 M3) a3) rM
lemma sZ:Z dz bl 10 [4032,dk,cx,cr]:=c8 63 (H (G (G c0))) sX (c7 (I (G (G c0))) sY)
lemma tA:Z dz bl 10 [dk,cx,cr]:=c8 4032 (G (G (G c0))) sW (c7 (J (J (J d9))) sZ)
lemma tB:Z dz bl 10 [cx,cr]:=c8 dk (H (J (J d9))) sR (c7 (I (J (J d9))) tA)
lemma tC:Z dz bl 10 [cr]:=c8 cx (G (J (J d9))) sN (c7 (I (I (I c0))) tB)
lemma tD:Z dz bl 10 []:=c8 cr (J (H (J d9))) sL (c7 (J (G (I c0))) tC)
lemma tE:N dz bl 10:=k8 tD
lemma tF:N iy aN 7:=X (H (H (J d9))) v4
lemma Nh:N kk aN 7:=X (I (H (J d9))) v4
lemma rN:a4 fb jd lc dj fy ry 10 [] Mu aN=true:=by decide +kernel
lemma tG:Z fb aN 10 []:=b9 (J (J n8)) (E (Y 4079 r0) (E tF (E Nh a3))) rN
lemma rO:a4 fb jd lc dj 2080 2145 10 [cx] Mv bj=true:=by decide +kernel
lemma tH:Z fb bj 10 [cx]:=b9 (H (J n8)) (E Y1 (E Na a3)) rO
lemma J3:N li bc 7:=X (G (H (J d9))) B2
lemma bH:N 469878528 bc 5:=X (J (I (J d9))) u6
lemma bI:N 436314138 bc 5:=X (H (I (J d9))) u6
lemma Us:a4 s5 ky 234882712 dh fy 0x228a0 8 [] Bq bc=true:=by decide +kernel
lemma bJ:N s5 bc 8:=c6 (I (J n8)) (E B2 (E bH (E bI a3))) Us
lemma Id:N jz bc 6:=X (I (I (J d9))) X8
lemma w6:b5 ib 4:=b8 (X (G (I (J d9))) (a7 m6))
lemma R7:b5 qa 4:=b8 (X (J (G (J d9))) (a7 m6))
lemma R9:b5 qc 4:=b8 (X (H (G (J d9))) (a7 m6))
lemma Iy:N ib bg 5:=X (I (G (J d9))) S4
lemma aU:a4 fd kz pg cy ea 0x8a38e3860 8 [] Hq bg=true:=by decide +kernel
lemma pO:Z fd bg 8 []:=b9 (G (J n8)) (E (b4 (G (G (J d9))) B2) (E (b4 (G (G (J d9))) Id) (E (Y 4027 w6) (E (Y 4027 R7) (E (Y 4027 R9) (E Iy a3)))))) aU
lemma aV:a4 fd kz pg cy et 0x238e3860 8 [dm] Hr bc=true:=by decide +kernel
lemma pP:Z fd bc 8 [dm]:=b9 (J (H n8)) (E B2 (E Id (E (Y 4091 w6) (E (Y 4091 R7) (E (Y 4091 R9) a3))))) aV
lemma pQ:Z fd bc 8 []:=c8 dm (J (J (H d9))) pO (c7 (I (J (I c0))) pP)
lemma Ie:N fd bc 8:=k8 pQ
lemma Ut:a4 fu ky mh dc 2080 2080 9 [] Br bc=true:=by decide +kernel
lemma bK:N fu bc 9:=c6 (H (H n8)) (E bJ (E Ie a3)) Ut
lemma bM:N 1005563963 bc 9:=X (H (J (H d9))) bK
lemma Uu:a4 fb jd lc dj 2080 2082 10 [da,cx] Bs bc=true:=by decide +kernel
lemma bN:Z fb bc 10 [da,cx]:=b9 (I (H n8)) (E J3 (E bM a3)) Uu
lemma Uv:a4 fb jd lc dj fy ry 10 [dk,da,cx] Bt az=true:=by decide +kernel
lemma bO:Z fb az 10 [dk,da,cx]:=b9 (G (H n8)) (E (Y 4094 r0) (E Y0 (E v4 a3))) Uv
lemma R8:b5 iy 6:=b8 (X (I (J (H d9))) (a7 q9))
lemma Uw:a4 eu je jg cs 2080 2145 9 [] Bu aN=true:=by decide +kernel
lemma bP:Z eu aN 9 []:=b9 (J (I n8)) (E (Y 4079 r0) (E Nh a3)) Uw
lemma If:N me bc 8:=X (G (J (H d9))) Ie
lemma Ux:a4 eu je jg cs 2080 2081 9 [cx] Bv bc=true:=by decide +kernel
lemma bQ:Z eu bc 9 [cx]:=b9 (H (I n8)) (E J3 (E If a3)) Ux
lemma Uy:a4 eu je jg cs 2080 2145 9 [dk,cx] Bw az=true:=by decide +kernel
lemma bS:Z eu az 9 [dk,cx]:=b9 (I (I n8)) (E (Y 4094 r0) (E v4 a3)) Uy
lemma Uz:a4 eu je jg cs 32 32 9 [63,dk,cx] Bx bj=true:=by decide +kernel
lemma bT:Z eu bj 9 [63,dk,cx]:=b9 (G (I n8)) (E Y1 a3) Uz
lemma Ig:b5 s2 4:=b8 (X (J (H (H d9))) (a7 m6))
lemma L1:b5 pf 3:=b8 (X (H (H (H d9))) (a7 i9))
lemma Wd:a4 62415 57606 4809 fk 32 32 4 [] Db O=true:=by decide +kernel
lemma K0:b5 62415 4:=m0 (J (G n8)) (E i9 a3) Wd
lemma K9:b5 95703 4:=b8 (X (I (H (H d9))) (a7 K0))
lemma Va:a4 fd kz pg cy ea 0x8a38a18a0 7 [] By O=true:=by decide +kernel
lemma v2:b5 fd 7:=m0 (H (G n8)) (E B0 (E R7 (E k5 (E R9 (E L1 (E K9 a3)))))) Va
lemma Ih:b5 sw 7:=b8 (X (G (H (H d9))) (a7 v2))
lemma Ii:b5 me 7:=b8 (X (J (I (H d9))) (a7 v2))
lemma Lh:b5 13045809 3:=b8 (X (H (I (H d9))) (a7 F8))
lemma J6:b5 kb 3:=b8 (X (I (I (H d9))) (a7 i9))
lemma Jb:b5 qp 3:=b8 (X (G (I (H d9))) (a7 i9))
lemma dK:b5 954204216 3:=b8 (X (J (G (H d9))) (a7 i9))
lemma K1:b5 ms 4:=b8 (X (H (G (H d9))) (a7 m6))
lemma Wb:a4 er nj kt dw fy 0x218a2 6 [] Cz az=true:=by decide +kernel
lemma q4:N er az 6:=c6 (I (G n8)) (E (Y 4094 Jb) (E (Y 4094 dK) (E (Y 4094 K1) a3))) Wb
lemma D2:N ob aF 6:=X (I (G (H d9))) q4
lemma Kn:N sx aF 6:=X (G (G (H d9))) q4
lemma aH:a4 eu je jg cs 0x820820820820820820 0x8a29658618a4922864 9 [63,dk,da,cx] He aF=true:=by decide +kernel
lemma oY:Z eu aF 9 [63,dk,da,cx]:=b9 (G (G n8)) (E (Y 4031 w6) (E (Y 4031 r0) (E (Y 4031 q9) (E (Y 4031 m6) (E (Y 4031 Ig) (E (Y 4031 J4) (E (Y 4031 Ih) (E (Y 4031 Ii) (E (Y 4031 Lh) (E (Y 4031 J6) (E D2 (E Kn a3)))))))))))) aH
lemma aI:a4 eu je jg cs ep 0x9658618a4922864 9 [63,dk,da,cx,dm] Hf O=true:=by decide +kernel
lemma oZ:Z eu O 9 [63,dk,da,cx,dm]:=b9 (J (J n9)) (E (a7 w6) (E (a7 r0) (E (a7 q9) (E (a7 m6) (E (a7 Ig) (E (a7 J4) (E (a7 Ih) (E (a7 Ii) (E (a7 Lh) (E (a7 J6) a3)))))))))) aI
lemma bU:Z eu O 9 [63,dk,da,cx]:=c8 dm (J (J (I d9))) oY (c7 (H (J (I d9))) oZ)
lemma bV:Z eu O 9 [63,dk,cx]:=c8 da (H (H (I c0))) bT (c7 (I (J (I d9))) bU)
lemma bW:Z eu O 9 [dk,cx]:=c8 63 (G (H (I c0))) bS (c7 (G (J (I d9))) bV)
lemma bX:Z eu O 9 [cx]:=c8 dk (J (H (I d9))) bQ (c7 (H (H (I d9))) bW)
lemma bY:Z eu O 9 []:=c8 cx (H (I (I c0))) bP (c7 (I (H (I d9))) bX)
lemma Ij:b5 eu 9:=b8 (k8 bY)
set_option maxHeartbeats 0 in
lemma Vb:a4 fb jd lc dj ea 0x8238e4922 10 [63,dk,da,cx] Bz O=true:=by decide +kernel
lemma bZ:Z fb O 10 [63,dk,da,cx]:=b9 (H (J n9)) (E (a7 M0) (E (a7 B1) (E (a7 G1) (E (a7 X5) (E (a7 R8) (E (a7 Ij) a3)))))) Vb
lemma cA:Z fb O 10 [dk,da,cx]:=c8 63 (G (H (I c0))) bO (c7 (G (H (I d9))) bZ)
lemma cB:Z fb O 10 [da,cx]:=c8 dk (J (H (I d9))) bN (c7 (J (I (I d9))) cA)
lemma cC:Z fb O 10 [cx]:=c8 da (H (H (I c0))) tH (c7 (H (I (I d9))) cB)
lemma cD:Z fb O 10 []:=c8 cx (H (I (I c0))) tG (c7 (I (H (I d9))) cC)
lemma cE:b5 fb 10:=b8 (k8 cD)
lemma Ik:N en be 6:=X (I (I (I d9))) l9
lemma cF:N jv aN 4:=X (G (I (I d9))) k6
lemma cG:N en aN 6:=X (J (G (I d9))) l9
lemma Vc:a4 ej rm rh dw fy 0x208a2 7 [] Ca aN=true:=by decide +kernel
lemma C7:N ej aN 7:=c6 (I (J n9)) (E M7 (E cF (E cG a3))) Vc
lemma cH:N kr be 7:=X (H (G (I d9))) C7
lemma Vd:a4 dg ds dy cu 2080 2211 10 [] Cb be=true:=by decide +kernel
lemma cI:Z dg be 10 []:=b9 (G (J n9)) (E Ik (E cH a3)) Vd
lemma Il:N tc bd 4:=X (I (G (I d9))) k6
lemma Im:N qs bd 5:=X (G (G (I d9))) u6
lemma C8:N ej bd 7:=X (J (J (G d9))) B2
lemma In:N ta bd 4:=X (H (J (G d9))) s0
lemma Io:N tb bd 4:=X (I (J (G d9))) k6
lemma Ip:N gn bd 6:=X (G (J (G d9))) X8
lemma Ve:a4 dt gz fh dh ev 0x8638e0 8 [] Cc bd=true:=by decide +kernel
lemma S0:N dt bd 8:=c6 (J (H n9)) (E C8 (E In (E Io (E Ip a3)))) Ve
set_option maxHeartbeats 0 in
lemma Wl:a4 ij tf tp dw 32 33 7 [] Dj bc=true:=by decide +kernel
lemma A6:N ij bc 7:=c6 (H (H n9)) (E Nb a3) Wl
lemma aQ:a4 gm ds fh dc et 0x218218e4 9 [] Hm cm=true:=by decide +kernel
lemma pI:Z gm cm 9 []:=b9 (I (H n9)) (E (b4 (J (H (G d9))) Il) (E (b4 (J (H (G d9))) Im) (E (b4 (J (H (G d9))) C8) (E (b4 (J (H (G d9))) S0) (E (b4 (H (H (G d9))) A6) a3))))) aQ
lemma aR:a4 gm ds fh dc ev 0x8218e4 9 [dk] Hn bd=true:=by decide +kernel
lemma pJ:Z gm bd 9 [dk]:=b9 (G (H n9)) (E Il (E Im (E C8 (E S0 a3)))) aR
lemma pK:Z gm bd 9 []:=c8 dk (I (H (G d9))) pI (c7 (G (H (G d9))) pJ)
lemma cJ:N gm bd 9:=k8 pK
lemma Vf:a4 dg ds dy cu 32 32 10 [cv] Cd bd=true:=by decide +kernel
lemma cK:Z dg bd 10 [cv]:=b9 (J (I n9)) (E cJ a3) Vf
lemma Vg:a4 er nj kt dw 2080 2210 7 [] Ce bk=true:=by decide +kernel
lemma cL:N er bk 7:=c6 (H (I n9)) (E (b4 (H (G (I c0))) X6) (E (b4 (H (G (I c0))) M1) a3)) Vg
lemma Vh:a4 jj la kt kc 32 32 8 [] Cf bk=true:=by decide +kernel
lemma cM:N jj bk 8:=c6 (I (I n9)) (E cL a3) Vh
lemma cN:N mt bz 8:=X (J (I (G d9))) cM
lemma Vi:a4 dg ds dy cu 32 33 10 [cw,cv] Cg bz=true:=by decide +kernel
lemma cO:Z dg bz 10 [cw,cv]:=b9 (G (I n9)) (E cN a3) Vi
lemma cP:N 42540625920 cc 8:=X (H (I (G d9))) M5
lemma Vj:a4 dg ds dy cu 32 33 10 [cr,cw,cv] Ch cc=true:=by decide +kernel
lemma cQ:Z dg cc 10 [cr,cw,cv]:=b9 (J (G n9)) (E cP a3) Vj
lemma Vk:a4 oy rq 237502472 fk 0 0 6 [] Ci bk=true:=by decide +kernel
lemma Iq:N oy bk 6:=c6 (H (G n9)) a3 Vk
lemma cR:N 954433592 bp 6:=X (I (I (G d9))) Iq
lemma Vl:a4 jj la kt kc 2080 2147 8 [] Cj bp=true:=by decide +kernel
lemma Ir:N jj bp 8:=c6 (I (G n9)) (E (b4 (G (I (G d9))) Nn) (E cR a3)) Vl
lemma Vm:a4 km la rc dc 32 32 9 [] Ck bp=true:=by decide +kernel
lemma cS:N km bp 9:=c6 (G (G n9)) (E Ir a3) Vm
lemma cT:N 55630052544 bx 9:=X (J (G (G d9))) cS
lemma Vn:a4 dg ds dy cu 32 32 10 [da,cr,cw,cv] Cl bx=true:=by decide +kernel
lemma cU:Z dg bx 10 [da,cr,cw,cv]:=b9 (J (J o4)) (E cT a3) Vn
lemma cV:N nd cb 8:=X (H (G (G d9))) M5
lemma Vo:a4 dg ds dy cu 32 33 10 [dk,da,cr,cw,cv] Cm cb=true:=by decide +kernel
lemma cW:Z dg cb 10 [dk,da,cr,cw,cv]:=b9 (H (J o4)) (E cV a3) Vo
lemma S1:N ot bf 4:=X (I (G (G d9))) k6
lemma Vp:a4 fa ik ld df 2080 2081 8 [] Cn O=true:=by decide +kernel
lemma Is:b5 fa 8:=m0 (I (J o4)) (E q9 (E M0 a3)) Vp
lemma It:b5 nt 8:=b8 (X (G (G (G d9))) (a7 Is))
lemma X0:N fg aN 6:=X (J (J (J d5))) l9
lemma aJ:a4 dg ds dy cu et 0x23865964 10 [4032,dk,da,cr,cw,cv] Hg cn=true:=by decide +kernel
lemma pA:Z dg cn 10 [4032,dk,da,cr,cw,cv]:=b9 (G (J o4)) (E (Y 3951 u7) (E (Y 3951 A9) (E (b4 (H (J (J d5))) S1) (E (Y 3951 It) (E (b4 (I (J (J d5))) X0) a3))))) aJ
lemma aK:a4 dg ds dy cu ev 0x865964 10 [4032,dk,da,cx,cr,cw,cv] Hh bf=true:=by decide +kernel
lemma pB:Z dg bf 10 [4032,dk,da,cx,cr,cw,cv]:=b9 (J (H o4)) (E (Y 3967 u7) (E (Y 3967 A9) (E S1 (E (Y 3967 It) a3)))) aK
lemma cX:Z dg bf 10 [4032,dk,da,cr,cw,cv]:=c8 cx (G (J (J d5))) pA (c7 (J (H (J d5))) pB)
lemma cY:Z dg bf 10 [dk,da,cr,cw,cv]:=c8 4032 (H (H (J d5))) cW (c7 (I (H (J d5))) cX)
lemma cZ:Z dg bf 10 [da,cr,cw,cv]:=c8 dk (G (H (J d5))) cU (c7 (J (I (J d5))) cY)
lemma dA:Z dg bf 10 [cr,cw,cv]:=c8 da (H (I (J d5))) cQ (c7 (I (I (J d5))) cZ)
lemma dB:Z dg bf 10 [cw,cv]:=c8 cr (G (I (J d5))) cO (c7 (J (G (J d5))) dA)
lemma S2:N fo bi 6:=X (H (G (J d5))) u8
lemma Iu:N s4 bf 4:=X (I (G (J d5))) k6
lemma Iv:N te bf 4:=X (G (G (J d5))) k6
lemma S3:N em bf 6:=X (J (J (H d5))) u8
lemma Vq:a4 oi nn ri gu ev 0x8228a2 7 [] Co bf=true:=by decide +kernel
lemma Iw:N oi bf 7:=c6 (H (H o4)) (E S1 (E Iu (E Iv (E S3 a3)))) Vq
lemma dC:N mb bi 7:=X (H (J (H d5))) Iw
lemma Vr:a4 dg ds dy cu 2080 2211 10 [de,cw,cv] Cp bi=true:=by decide +kernel
lemma dD:Z dg bi 10 [de,cw,cv]:=b9 (I (H o4)) (E S2 (E dC a3)) Vr
lemma Vu:a4 gq mg pe dh 32 32 8 [] Cs bs=true:=by decide +kernel
lemma dF:N gq bs 8:=c6 (G (H o4)) (E Ix a3) Vu
lemma Vv:a4 fa ik ld df 32 32 9 [] Ct bs=true:=by decide +kernel
lemma dG:Z fa bs 9 []:=b9 (J (I o4)) (E dF a3) Vv
lemma S5:N kb bg 4:=X (I (J (H d5))) z4
lemma Iz:N fz bg 5:=X (G (J (H d5))) S4
lemma Vw:a4 gq mg pe dh fy 0x228e2 8 [] Cu bg=true:=by decide +kernel
lemma S6:N gq bg 8:=c6 (H (I o4)) (E Iy (E S5 (E Iz a3))) Vw
lemma Vx:a4 fa ik ld df 32 32 9 [da] Cv bg=true:=by decide +kernel
lemma dH:Z fa bg 9 [da]:=b9 (I (I o4)) (E S6 a3) Vx
lemma dI:b5 834928689 3:=b8 (X (J (H (H d5))) (a7 i9))
lemma Vz:a4 o2 809697280 25432113 dw 32 32 4 [] Cx az=true:=by decide +kernel
lemma S7:N o2 az 4:=c6 (G (I o4)) (E (Y 4094 dI) a3) Vz
lemma Ja:b5 s6 3:=b8 (X (H (H (H d5))) (a7 i9))
lemma Wa:a4 jt 809730048 161747001 nr 2080 2209 6 [] Cy az=true:=by decide +kernel
lemma y8:N jt az 6:=c6 (J (G o4)) (E S7 (E (Y 4094 Ja) a3)) Wa
lemma dJ:N oa aF 6:=X (I (H (H d5))) y8
lemma J7:N gk aF 6:=X (G (H (H d5))) q4
lemma J8:N pb aF 6:=X (J (I (H d5))) q4
lemma J9:N kp aF 6:=X (H (I (H d5))) q4
lemma Wc:a4 gq mg pe dh ev 0x8228a0 7 [] Da O=true:=by decide +kernel
lemma S8:b5 gq 7:=m0 (H (G o4)) (E X9 (E w6 (E m6 (E q9 a3)))) Wc
lemma dL:b5 7720989 4:=b8 (X (I (I (H d5))) (a7 K0))
set_option maxHeartbeats 0 in
lemma We:a4 fa ik ld df ep 0x9218a28a2964922 9 [dk,da] Dc aF=true:=by decide +kernel
lemma dM:Z fa aF 9 [dk,da]:=b9 (I (G o4)) (E (Y 4031 q9) (E (Y 4031 w6) (E (Y 4031 m6) (E (Y 4031 J6) (E dJ (E J7 (E J8 (E J9 (E (Y 4031 S8) (E (Y 4031 dL) a3)))))))))) We
lemma dN:Z fa aF 9 [da]:=c8 dk (G (I (H d5))) dH (c7 (J (G (H d5))) dM)
lemma dO:Z fa aF 9 []:=c8 da (H (G (H d5))) dG (c7 (I (G (H d5))) dN)
lemma Jc:N fa aF 9:=k8 dO
lemma dP:N nt aF 9:=X (G (G (H d5))) Jc
lemma dQ:N ir bw 7:=X (J (J (I d5))) J5
lemma Wf:a4 ff nl ng cs 32 33 9 [] Dd bw=true:=by decide +kernel
lemma dR:Z ff bw 9 []:=b9 (G (G o4)) (E dQ a3) Wf
lemma dS:N iq bg 8:=X (H (J (I d5))) S6
lemma Wg:a4 ff nl ng cs 32 32 9 [cr] De bg=true:=by decide +kernel
lemma dT:Z ff bg 9 [cr]:=b9 (J (J o6)) (E dS a3) Wg
lemma S9:N ow aF 6:=X (I (J (I d5))) q4
lemma Jd:N sy aF 6:=X (G (J (I d5))) q4
lemma F2:N jz aF 6:=X (J (H (I d5))) q4
lemma F3:b5 lp 3:=b8 (X (H (H (I d5))) (a7 i9))
lemma Wh:a4 qo rl 34493956152 dw 32 32 5 [] Df az=true:=by decide +kernel
lemma dU:N qo az 5:=c6 (H (J o6)) (E (Y 4094 K1) a3) Wh
lemma dV:N 55616679936 aF 5:=X (I (H (I d5))) dU
lemma dW:b5 40349356032 4:=b8 (X (G (H (I d5))) (a7 m6))
lemma F4:b5 iq 7:=b8 (X (J (I (I d5))) (a7 S8))
lemma dX:b5 44711448576 4:=b8 (X (H (I (I d5))) (a7 m6))
lemma dY:N 53435633713 az 4:=X (I (I (I d5))) S7
lemma Wi:a4 ll rl 35584479289 cy ev 0x8618a1 6 [] Dg az=true:=by decide +kernel
lemma dZ:N ll az 6:=c6 (I (J o6)) (E (Y 4094 K1) (E (Y 4094 Ja) (E (Y 4094 dX) (E dY a3)))) Wi
lemma Je:N kn aF 6:=X (G (I (I d5))) dZ
lemma eA:b5 38168309760 4:=b8 (X (J (G (I d5))) (a7 m6))
set_option maxHeartbeats 0 in
lemma Wj:a4 ff nl ng cs ke 0x248a19239628a2 9 [dk,cr] Dh aF=true:=by decide +kernel
lemma eB:Z ff aF 9 [dk,cr]:=b9 (G (J o6)) (E S9 (E Jd (E F2 (E (Y 4031 F3) (E dV (E (Y 4031 dW) (E (Y 4031 F4) (E Je (E (Y 4031 eA) a3))))))))) Wj
lemma eC:Z ff aF 9 [cr]:=c8 dk (G (I (H d5))) dT (c7 (H (G (I d5))) eB)
lemma eD:Z ff aF 9 []:=c8 cr (I (G (I d5))) dR (c7 (J (G (I c0))) eC)
lemma C9:N ff aF 9:=k8 eD
lemma Wk:a4 dg ds dy cu 2080 2080 10 [de,db,cw,cv] Di aF=true:=by decide +kernel
lemma eE:Z dg aF 10 [de,db,cw,cv]:=b9 (J (H o6)) (E dP (E C9 a3)) Wk
lemma T0:N og bh 4:=X (G (G (I d5))) k6
lemma T1:N ox bh 7:=X (J (J (G d5))) A6
lemma Wm:a4 dt gz fh dh fy 0x208e3 8 [] Dk bh=true:=by decide +kernel
lemma eF:N dt bh 8:=c6 (H (H o6)) (E X7 (E T0 (E T1 a3))) Wm
lemma Wn:a4 dg ds dy cu 32 33 10 [dm,de,db,cw,cv] Dl bh=true:=by decide +kernel
lemma eG:Z dg bh 10 [dm,de,db,cw,cv]:=b9 (I (H o6)) (E eF a3) Wn
lemma D0:N jv bj 4:=X (H (J (G d5))) k6
lemma Wo:a4 gk pc rx dw 32 32 5 [] Dm O=true:=by decide +kernel
lemma eH:b5 gk 5:=m0 (G (H o6)) (E m6 a3) Wo
lemma T2:b5 gn 5:=b8 (X (I (J (G d5))) (a7 eH))
lemma A8:b5 lh 6:=b8 (X (G (J (G d5))) (a7 q9))
lemma aG:a4 dt gz fh dh ea 0x8218a38e2 8 [] Hd bu=true:=by decide +kernel
lemma oV:Z dt bu 8 []:=b9 (J (I o6)) (E (Y 3063 u7) (E (Y 3063 A9) (E (b4 (J (H (G d5))) D0) (E (Y 3063 T2) (E (Y 3063 A8) (E (b4 (H (H (G d5))) C8) a3)))))) aG
lemma Kb:N md bi 6:=X (I (H (G d5))) u8
lemma bC:a4 dt gz fh dh ea 0x8618a38e2 8 [cw] Hy bR=true:=by decide +kernel
lemma pY:Z dt bR 8 [cw]:=b9 (H (I o6)) (E (Y 3831 u7) (E (Y 3831 A9) (E (b4 (G (H (G d5))) D0) (E (Y 3831 T2) (E (Y 3831 A8) (E (b4 (J (I (G d5))) Kb) a3)))))) bC
lemma bD:a4 dt gz fh dh et 0x218a38e2 8 [db,cw] Hz bj=true:=by decide +kernel
lemma pZ:Z dt bj 8 [db,cw]:=b9 (I (I o6)) (E (Y 4087 u7) (E (Y 4087 A9) (E D0 (E (Y 4087 T2) (E (Y 4087 A8) a3))))) bD
lemma oW:Z dt bj 8 [cw]:=c8 db (H (I (G d5))) pY (c7 (I (I (G d5))) pZ)
lemma oX:Z dt bj 8 []:=c8 cw (G (I (G d5))) oV (c7 (J (G (G d5))) oW)
lemma Jf:N dt bj 8:=k8 oX
lemma Wp:a4 gm ds fh dc 32 32 9 [] Dn bj=true:=by decide +kernel
lemma eI:N gm bj 9:=c6 (G (I o6)) (E Jf a3) Wp
lemma Wq:a4 dg ds dy cu 32 32 10 [cr,dm,de,db,cw,cv] Do bj=true:=by decide +kernel
lemma eJ:Z dg bj 10 [cr,dm,de,db,cw,cv]:=b9 (J (G o6)) (E eI a3) Wq
lemma K2:b5 mu 3:=b8 (X (H (G (G d5))) (a7 i9))
lemma T3:b5 rz 3:=b8 (X (I (G (G d5))) (a7 i9))
lemma T4:b5 kr 6:=b8 (X (G (G (G d5))) (a7 B0))
lemma T5:b5 mb 6:=b8 (X (J (J (J c4))) (a7 X9))
lemma T6:b5 kq 6:=b8 (X (H (J (J c4))) (a7 B0))
lemma aD:a4 dg ds dy cu dl 0x8a38e39a6922 10 [da,cr,dm,de,db,cw,cv] Hb bc=true:=by decide +kernel
lemma oQ:Z dg bc 10 [da,cr,dm,de,db,cw,cv]:=b9 (H (G o6)) (E (Y 4091 F4) (E (Y 4091 u7) (E (Y 4091 K2) (E (Y 4091 T3) (E (Y 4091 T4) (E (Y 4091 T5) (E (Y 4091 T6) (E A6 a3)))))))) aD
lemma Xj:a4 jx rv px 255 0 0 4 [] Eh az=true:=by decide +kernel
lemma D1:N jx az 4:=c6 (I (G o6)) a3 Xj
lemma iL:N jo az 4:=X (I (J (J c4))) D1
lemma Yl:a4 mo 30875320324 rf dh ex 0x238e19218a2 8 [] Fj az=true:=by decide +kernel
lemma V0:N mo az 8:=c6 (G (G o6)) (E (Y 4094 w9) (E (Y 4094 M3) (E q4 (E (Y 4094 Jb) (E (Y 4094 R8) (E (Y 4094 K1) (E iL a3))))))) Yl
lemma V1:N dt bo 8:=X (G (J (J c4))) V0
lemma aY:a4 dg ds dy cu dl 0x8638e39a6922 10 [dk,da,cr,dm,de,db,cw,cv] Hu bo=true:=by decide +kernel
lemma pU:Z dg bo 10 [dk,da,cr,dm,de,db,cw,cv]:=b9 (J (J o7)) (E (Y 4093 F4) (E (Y 4093 u7) (E (Y 4093 K2) (E (Y 4093 T3) (E (Y 4093 T4) (E (Y 4093 T5) (E (Y 4093 T6) (E V1 a3)))))))) aY
set_option maxHeartbeats 0 in
lemma aZ:a4 dg ds dy cu ex 0x238e39a6922 10 [4032,dk,da,cr,dm,de,db,cw,cv] Hv O=true:=by decide +kernel
lemma pV:Z dg O 10 [4032,dk,da,cr,dm,de,db,cw,cv]:=b9 (H (J o7)) (E (a7 F4) (E (a7 u7) (E (a7 K2) (E (a7 T3) (E (a7 T4) (E (a7 T5) (E (a7 T6) a3))))))) aZ
lemma oR:Z dg O 10 [dk,da,cr,dm,de,db,cw,cv]:=c8 4032 (J (H (J c4))) pU (c7 (H (H (J c4))) pV)
lemma eK:Z dg O 10 [da,cr,dm,de,db,cw,cv]:=c8 dk (J (H (I d9))) oQ (c7 (I (H (J c4))) oR)
lemma eL:Z dg O 10 [cr,dm,de,db,cw,cv]:=c8 da (H (H (I c0))) eJ (c7 (G (H (J c4))) eK)
lemma eM:Z dg O 10 [dm,de,db,cw,cv]:=c8 cr (G (I (I c0))) eG (c7 (J (I (J c4))) eL)
lemma eN:Z dg O 10 [de,db,cw,cv]:=c8 dm (J (J (I d9))) eE (c7 (H (I (J c4))) eM)
lemma eO:Z dg O 10 [de,cw,cv]:=c8 db (I (I (J c4))) dD (c7 (G (I (J c4))) eN)
lemma eP:Z dg O 10 [cw,cv]:=c8 de (J (G (J c4))) dB (c7 (H (G (J c4))) eO)
lemma eQ:Z dg O 10 [cv]:=c8 cw (I (G (J c4))) cK (c7 (G (G (J c4))) eP)
lemma eR:Z dg O 10 []:=c8 cv (J (J (H c4))) cI (c7 (H (J (H c4))) eQ)
lemma Jg:b5 dg 10:=b8 (k8 eR)
lemma eS:b5 66537902141 10:=b8 (X (I (J (H c4))) (a7 Jg))
lemma Jh:b5 fe 10:=b8 (X (G (J (H c4))) (a7 Jg))
lemma Ji:b5 gy 7:=b8 (X (J (H (H c4))) (a7 M0))
lemma eT:N 44722196480 bl 6:=X (H (H (H c4))) M4
lemma K6:b5 jn 6:=b8 (X (I (H (H c4))) (a7 B0))
lemma nY:b5 1022611200 7:=b8 (X (G (H (H c4))) (a7 Ji))
lemma nZ:N ll bl 7:=X (J (I (H c4))) No
def R0:List F:=[⟨63,0xfffffff00000000000000000fff,0x7001c001e003c01c007001c0078007000380070003c003c00f00000001040004104012100078f,0xfffffff00000000000000000870,0x7001c001e003c01c007001c0078007000380070003c003c00ffffffff10400041040121000870,0x7001c001e003c01c007001c0078007000380070003c003c00f000000010400041040121000000,ty,0,ty,0x41001001001041041000000⟩,⟨4032,0x3fff00000000000000000000003f000,0x7801e003e003c01e007801e00f80078003c0078007c003c0000003e00f2080408208024205f010,0x3fff000000000000000000000020000,0x7801e003e003c01e007801e00f80078003c0078007c003c3fff003e00f20804082080242060010,0x7801e003e003c01e007801e00f80078003c0078007c003c0000003e00f20804082080242040010,so,0,so,0x40041000040001000040040⟩,⟨0x3f000,0x7fffffffffffffffffffc000000000000000000001ffffc0000,0x800200040004002000800200100000000000000000000000010004001000000000000484480000,0x7fffffffffffffffffffc000000000000000000001b7bb40000,0x8002000400040020008002001007fffffffffffffffffffc010004001000000000001b7bb40000,0x800200040004002000800200100000000000000000000000010004001000000000000000000000,tQ,0,tQ,0x41040040041041001041000⟩,⟨0xfc0000,0xfffffff800000000000000000000000000000000000000ffe000000000,0xf001c0078003801c00f000000000038003c00380078001c001e007800e001008100f1e808100020,0xfffffff8000000000000000000000000000000000000000e0000000000,0xf001c0078003801c00f00fffffff838003c00380078001c001e007800e0010081000e0808100020,0xf001c0078003801c00f000000000038003c00380078001c001e007800e001008100000808100020,sg,0,sg,0x40041041040041000040⟩,⟨0x3f000000,0x3ffffff0000000000000000000000000000000000000000003fff000000000000,0xf000e0038001c0000000003c00e003c003c001c0038000e000e00380070002091e3c020010a20840,0x3ffffff00000000000000000000000000000000000000000021c3000000000000,0xf000e0038001c003ffffff3c00e003c003c001c0038000e000e003800700020921c3020010a20840,0xf000e0038001c0000000003c00e003c003c001c0038000e000e00380070002090000020010a20840,0,0,0,0x41041041041041041041041⟩,⟨0xfc0000000,0xfffffffffffffffc00000000000000000000000000000000000000000000ffffc000000000000000,0x2003000c0030004000c0006000c00030003000c001800cc362000001000000000,0xfffffffffffffffc0000000000000000000000000000000000000000000033c9c000000000000000,0xfffffffffffffffe003000c0030004000c0006000c00030003000c00180033c9e000001000000000,0x2003000c0030004000c0006000c00030003000c00180000002000001000000000,si,0,si,0x1001041041001040041001⟩,⟨0x41041041,0,fc,0,fc,fc,sh,0,sh,0x1000040041041000040001⟩,⟨0x82082082,0x1fffc000000000000000000000000000003fffc0000001fff0007c0000000003c007f,0x2210484110400000840210084041009100888091011080000044011040000001c408204000342070,0x1fffc000000000000000000000000000003fffc0000001fff0006000000000008000f,0x221048411041fffc840210084041009100888091011083fffc4401105fff0006040820400008200f,0x22104841104000008402100840410091008880910110800000440110400000000408204000002000,sn,0,sn,0x40001001000041041000000⟩,⟨0x104104104,0x3fffe00000000000003fff800000000000ffffc0003ffffffe0000038000003e000c3ff80,0x40008000000080000000001000000100010001000000004000000000020000080810020000820800,0x3fffe00000000000003fff800000000000ffffc0003ffffffe0000030000001e00041f780,0x40008003fffe80000000001003fff900010001000ffffc4003ffffffe2000030081001e00041f780,0x40008000000080000000001000000100010001000000004000000000020000000810000000000000,sp,0,sp,0x40041001041041041000040⟩,⟨0x410410410,0xffff000000000000003ffffffc0000000ffff80000000000000000000000f000003ffc00e0000000,0x880108011011000000000420044000000220021001100040010004300000030c0060008204,0xffff000000000000003ffffffc0000000ffff80000000000000000000000c000003cf00080000000,0xffff008801080110113ffffffc0420044ffff80220021001100040010004c000003cf00080008204,0x88010801101100000000042004400000022002100110004001000400000000000000008204,0x40000001000001001,0,0x40000001000001001,0x41041001041040041040040⟩,⟨ea,0x3ffc00000000007fff00000000000000000000000000000003fc0001f00000000,0x84411104210222000284481120840000822242448442212221088421088882421c0811b00010408,0x3ffc00000000007fff00000000000000000000000000000001e00000400000000,0x844111042102223ffe84481120847fff82224244844221222108842108888241e00810400010408,0x8441110421022200028448112084000082224244844221222108842108888240000810000010408,sj,0,sj,0x1040040041041040041001⟩]
set_option maxHeartbeats 0 in
lemma Ud:R0=k3 a8 ey Dp bl:=by rfl
noncomputable abbrev Uk:=A4 a8 ey ft ct dq
abbrev R4:List g9:=[⟨0,Nat.sub sd (e6 R0),R0⟩]
abbrev i8:=R4.flatMap (fun s=>m1 a8 ct dq 12 (true,s))
noncomputable abbrev k7:=E6 a8 ey ft ct dq 12
noncomputable abbrev r9:=E6 a8 ey ft ct dq 11
set_option maxHeartbeats 0 in
lemma Te:(i8.take 1).all (k7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tf:((i8.drop 1).take 1).all (k7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tg:((i8.drop 2).take 2).all (k7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Th:((i8.drop 4).take 2).all (k7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ti:((i8.drop 6).take 1).all (k7)=true:=by decide +kernel
abbrev Q4:=((i8.drop 7).take 1).flatMap (m1 a8 ct dq 11)
set_option maxHeartbeats 0 in
lemma Qx:(Q4.take 10).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qy:(Q4.drop 10).all (r9)=true:=by decide +kernel
lemma Rr:Q4.all (r9)=true:=x0 Qx Qy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tj:((i8.drop 7).take 1).all (k7)=true:=z5 a8 ey ft ct dq 9 ((i8.drop 7).take 1) (by decide +kernel) Rr
set_option maxHeartbeats 0 in
lemma Tk:((i8.drop 8).take 5).all (k7)=true:=by decide +kernel
abbrev Q5:=((i8.drop 13).take 1).flatMap (m1 a8 ct dq 11)
set_option maxHeartbeats 0 in
lemma Qz:(Q5.take 20).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ra:(Q5.drop 20).all (r9)=true:=by decide +kernel
lemma Rs:Q5.all (r9)=true:=x0 Qz Ra
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tl:((i8.drop 13).take 1).all (k7)=true:=z5 a8 ey ft ct dq 9 ((i8.drop 13).take 1) (by decide +kernel) Rs
set_option maxHeartbeats 0 in
lemma Tm:((i8.drop 14).take 1).all (k7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tn:((i8.drop 15).take 1).all (k7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma So:((i8.drop 16).take 5).all (k7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sp:((i8.drop 21).take 1).all (k7)=true:=by decide +kernel
abbrev P9:=((i8.drop 22).take 1).flatMap (m1 a8 ct dq 11)
set_option maxHeartbeats 0 in
lemma Qj:(P9.take 12).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qk:(P9.drop 12).all (r9)=true:=by decide +kernel
lemma Qv:P9.all (r9)=true:=x0 Qj Qk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sq:((i8.drop 22).take 1).all (k7)=true:=z5 a8 ey ft ct dq 9 ((i8.drop 22).take 1) (by decide +kernel) Qv
set_option maxHeartbeats 0 in
lemma Sr:((i8.drop 23).take 4).all (k7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ss:((i8.drop 27).take 1).all (k7)=true:=by decide +kernel
abbrev Q0:=((i8.drop 28).take 1).flatMap (m1 a8 ct dq 11)
set_option maxHeartbeats 0 in
lemma Ql:(Q0.take 23).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qm:(Q0.drop 23).all (r9)=true:=by decide +kernel
lemma Qw:Q0.all (r9)=true:=x0 Ql Qm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Su:((i8.drop 28).take 1).all (k7)=true:=z5 a8 ey ft ct dq 9 ((i8.drop 28).take 1) (by decide +kernel) Qw
set_option maxHeartbeats 0 in
lemma Sv:((i8.drop 29).take 1).all (k7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sw:((i8.drop 30).take 1).all (k7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sx:((i8.drop 31).take 1).all (k7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sy:((i8.drop 32).take 2).all (k7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sz:(i8.drop 34).all (k7)=true:=by decide +kernel
lemma Uh:i8.all (k7)=true:=x0 Te (j3 Tf (j3 Tg (j3 Th (j3 Ti (j3 Tj (j3 Tk (j3 Tl (j3 Tm (j3 Tn (j3 So (j3 Sp (j3 Sq (j3 Sr (j3 Ss (j3 Su (j3 Sv (j3 Sw (j3 Sx (j3 Sy Sz)))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wr:R4.all (Uk 13)=true:=N3 a8 ey ft ct dq 10 R4 (by decide +kernel) Uh
lemma eU:Z a8 bl 13 bl:=Nu Ud (I (J o7)) (E s1 (E (Y 3583 tM) (E Nn (E No (E (Y 3583 M0) (E (Y 3583 sH) (E tE (E (Y 3583 cE) (E (Y 3583 eS) (E (Y 3583 Jh) (E (Y 3583 Ji) (E eT (E (Y 3583 K6) (E (Y 3583 nY) (E nZ (E (Y 3583 B0) a3)))))))))))))))) Wr
lemma Jj:N qt bc 7:=X (H (I (H c4))) A6
lemma Jk:N ny bc 7:=X (I (I (H c4))) A6
abbrev Bl:=k3 a8 ey Dq bc
noncomputable abbrev Ul:=A4 a8 ey ft ct dl
abbrev bE:List g9:=[⟨0,Nat.sub 0x9658a49659e4 (e6 Bl),Bl⟩]
lemma Ws:bE.all (Ul 13)=true:=by decide +kernel
lemma eV:Z a8 bc 13 bc:=G5 (G (J o7)) (E If (E u6 (E J3 (E A6 (E Y2 (E (Y 4091 Jh) (E Jj (E Jk a3)))))))) Ws
lemma Wt:a4 ic tg 34078736 511 0 0 4 [] Dr az=true:=by decide +kernel
lemma T7:N ic az 4:=c6 (J (H o7)) a3 Wt
lemma eW:N 45801799680 be 4:=X (G (I (H c4))) T7
lemma K4:N ez be 6:=X (J (G (H c4))) l9
lemma oB:N iv be 6:=X (H (G (H c4))) K4
lemma Wu:a4 mq 28722593794 34527510584 fk et sf 8 [] Ds bv=true:=by decide +kernel
lemma T8:N mq bv 8:=c6 (H (H o7)) (E (b4 (I (G (H c4))) X6) (E (b4 (I (G (H c4))) F9) (E (b4 (I (G (H c4))) M1) (E (b4 (G (G (H c4))) eW) (E (b4 (G (G (H c4))) oB) a3))))) Wu
lemma Jl:N il bv 8:=X (J (J (I c4))) T8
lemma Wv:a4 cz dp dn cs 32 33 10 [] Dt bv=true:=by decide +kernel
lemma eX:Z cz bv 10 []:=b9 (I (H o7)) (E Jl a3) Wv
lemma Jm:N nv be 4:=X (H (J (I c4))) s0
lemma eY:N o5 aN 4:=X (I (J (I c4))) s0
lemma Ww:a4 ez 536871174 100665504 gr 2080 2210 7 [] Du br=true:=by decide +kernel
lemma T9:N ez br 7:=c6 (G (H o7)) (E (b4 (G (J (I c4))) Jm) (E (b4 (J (H (I c4))) eY) a3)) Ww
lemma eZ:N en br 7:=X (H (H (I c4))) T9
lemma Wx:a4 ej rm rh dw 32 32 8 [] Dv br=true:=by decide +kernel
lemma fA:N ej br 8:=c6 (J (I o7)) (E eZ a3) Wx
lemma Wy:a4 cz dp dn cs 32 33 10 [cr] Dw br=true:=by decide +kernel
lemma fB:Z cz br 10 [cr]:=b9 (H (I o7)) (E fA a3) Wy
lemma K3:b5 mv 3:=b8 (X (I (H (I c4))) (a7 i9))
lemma Wz:a4 fp nm ni fk 32 32 7 [] Dx az=true:=by decide +kernel
lemma fC:N fp az 7:=c6 (I (I o7)) (E l9 a3) Wz
lemma fD:N il be 7:=X (G (H (I c4))) fC
lemma A7:b5 fo 5:=b8 (X (J (I (I c4))) (a7 w8))
lemma v3:b5 fq 6:=b8 (X (H (I (I c4))) (a7 q9))
lemma Kj:N ia aN 6:=X (I (I (I c4))) l9
lemma oA:N fg be 6:=X (G (I (I c4))) Kj
set_option maxHeartbeats 0 in
lemma Xa:a4 dx fj gw dh ex 0x229228a3865 9 [] Dy co=true:=by decide +kernel
lemma Jn:N dx co 9:=c6 (G (I o7)) (E (Y 2045 K3) (E (b4 (J (G (I c4))) fD) (E (Y 2045 A7) (E (b4 (J (G (I c4))) K4) (E (Y 2045 v3) (E (b4 (J (G (I c4))) Jm) (E (b4 (J (G (I c4))) oA) a3))))))) Xa
lemma Xb:a4 cz dp dn cs 32 32 10 [cx,cr] Dz co=true:=by decide +kernel
lemma fE:Z cz co 10 [cx,cr]:=b9 (J (G o7)) (E Jn a3) Xb
lemma Jo:N ia be 6:=X (H (G (I c4))) l9
lemma oC:N 647495680 be 4:=X (I (G (I c4))) s1
lemma Xc:a4 eh jf ph fk ev 0x8e18a3 8 [] Ea ca=true:=by decide +kernel
lemma U0:N eh ca 8:=c6 (H (G o7)) (E (b4 (G (G (I c4))) D0) (E (Y 2039 B1) (E (b4 (J (J (G c4))) Jo) (E (b4 (J (J (G c4))) oC) a3)))) Xc
lemma Xd:a4 dd ed ec cy 32 32 9 [] Eb ca=true:=by decide +kernel
lemma fF:N dd ca 9:=c6 (I (G o7)) (E U0 a3) Xd
lemma Xe:a4 cz dp dn cs 32 32 10 [4032,cx,cr] Ec ca=true:=by decide +kernel
lemma fG:Z cz ca 10 [4032,cx,cr]:=b9 (G (G o7)) (E fF a3) Xe
lemma Ju:N nz bd 4:=X (H (J (G c4))) T7
lemma oF:N 637534246 be 4:=X (I (J (G c4))) Ju
lemma Xf:a4 dd ed ec cy et 0x248e38a2 9 [] Ed ch=true:=by decide +kernel
lemma fH:Z dd ch 9 []:=b9 (J (J o9)) (E (b4 (G (J (G c4))) l9) (E (b4 (J (H (G c4))) Jo) (E (Y 2046 w9) (E (Y 2046 M2) (E (b4 (J (H (G c4))) oF) a3))))) Xf
lemma Jp:N es bi 6:=X (H (H (G c4))) u8
lemma oH:N jc bi 6:=X (I (H (G c4))) Jp
lemma Xg:a4 dd ed ec cy et 0x228a3922 9 [cv] Ee cf=true:=by decide +kernel
lemma fI:Z dd cf 9 [cv]:=b9 (H (J o9)) (E (b4 (G (H (G c4))) u8) (E (b4 (G (H (G c4))) k6) (E (Y 3838 G1) (E (b4 (J (I (G c4))) Jp) (E (b4 (J (I (G c4))) oH) a3))))) Xg
lemma Jq:N fp cg 8:=X (H (I (G c4))) T8
lemma Xh:a4 dd ed ec cy 32 32 9 [db,cv] Ef cg=true:=by decide +kernel
lemma fJ:Z dd cg 9 [db,cv]:=b9 (I (J o9)) (E Jq a3) Xh
lemma Jr:N du ce 7:=X (I (I (G c4))) T9
lemma Xi:a4 dd ed ec cy 32 33 9 [db,cw,cv] Eg ce=true:=by decide +kernel
lemma fK:Z dd ce 9 [db,cw,cv]:=b9 (G (J o9)) (E Jr a3) Xi
lemma fL:N gg az 4:=X (G (I (G c4))) D1
lemma Xk:a4 dd ed ec cy dl 0x9238e38a4922 9 [de,db,cw,cv] Ei az=true:=by decide +kernel
lemma fM:Z dd az 9 [de,db,cw,cv]:=b9 (J (H o9)) (E u8 (E My (E k6 (E l9 (E (Y 4094 w9) (E (Y 4094 G0) (E (Y 4094 M2) (E fL a3)))))))) Xk
lemma fN:Z dd az 9 [db,cw,cv]:=c8 de (J (G (G c4))) fK (c7 (H (G (G c4))) fM)
lemma fO:Z dd az 9 [db,cv]:=c8 cw (I (G (G c4))) fJ (c7 (G (G (G c4))) fN)
lemma fP:Z dd az 9 [cv]:=c8 db (J (J (J e0))) fI (c7 (H (J (J e0))) fO)
lemma fQ:Z dd az 9 []:=c8 cv (I (J (J e0))) fH (c7 (H (J (H c4))) fP)
lemma w7:N dd az 9:=k8 fQ
lemma Xl:a4 cz dp dn cs 32 32 10 [4032,da,cx,cr] Ej ch=true:=by decide +kernel
lemma fR:Z cz ch 10 [4032,da,cx,cr]:=b9 (H (H o9)) (E (b4 (G (J (G c4))) w7) a3) Xl
set_option maxHeartbeats 0 in
lemma Xm:a4 cz dp dn cs ev 0x9248e3 10 [63,4032,da,cx,cr] Ek be=true:=by decide +kernel
lemma fS:Z cz be 10 [63,4032,da,cx,cr]:=b9 (I (H o9)) (E K4 (E Ik (E (Y 2047 w9) (E (Y 2047 B1) a3)))) Xm
lemma fT:Z cz be 10 [4032,da,cx,cr]:=c8 63 (G (J (J e0))) fR (c7 (J (H (J e0))) fS)
lemma fU:Z cz be 10 [4032,cx,cr]:=c8 da (H (H (J e0))) fG (c7 (I (H (J e0))) fT)
lemma fV:Z cz be 10 [cx,cr]:=c8 4032 (G (H (J e0))) fE (c7 (J (I (J e0))) fU)
lemma fW:Z cz be 10 [cr]:=c8 cx (H (I (J e0))) fB (c7 (I (I (I c0))) fV)
lemma fX:Z cz be 10 []:=c8 cr (I (I (J e0))) eX (c7 (J (G (I c0))) fW)
lemma Js:N eg bd 6:=X (G (I (J e0))) l9
lemma fY:N ln bd 6:=X (J (G (J e0))) M4
lemma fZ:N lw bd 7:=X (H (G (J e0))) Iw
lemma Xn:a4 em 20132659202 ri gr 32 33 6 [] El bL=true:=by decide +kernel
lemma U1:N em bL 6:=c6 (G (H o9)) (E (b4 (I (G (J e0))) F9) a3) Xn
lemma gA:N es bL 6:=X (G (G (J e0))) U1
lemma Xo:a4 dd ed ec cy ev 0x8a2861 9 [] Em bL=true:=by decide +kernel
lemma gB:Z dd bL 9 []:=b9 (J (I o9)) (E (b4 (J (J (H e0))) C8) (E (b4 (J (J (H e0))) fZ) (E U1 (E gA a3)))) Xo
lemma gC:N jc bu 6:=X (H (J (H e0))) U1
lemma gD:N 13107250 bd 4:=X (I (J (H e0))) s0
lemma Jt:N ek bd 6:=X (G (J (H e0))) u8
lemma Xp:a4 eh jf ph fk ev 0x863863 8 [] En bu=true:=by decide +kernel
lemma U2:N eh bu 8:=c6 (H (I o9)) (E (b4 (J (H (G d5))) D0) (E gC (E (b4 (H (H (G d5))) gD) (E (b4 (H (H (G d5))) Jt) a3)))) Xp
lemma Xq:a4 dd ed ec cy 32 32 9 [cr] Eo bu=true:=by decide +kernel
lemma gE:Z dd bu 9 [cr]:=b9 (I (I o9)) (E U2 a3) Xq
lemma gF:Z dd cg 9 [da,cr]:=J2 [da,cr] (b4 (J (H (H e0))) w7)
lemma gG:N jo bd 4:=X (H (H (H e0))) k6
lemma gH:N lx bd 4:=X (I (H (H e0))) k6
lemma Jv:N gg bd 4:=X (G (H (H e0))) k6
set_option maxHeartbeats 0 in
lemma Xr:a4 dd ed ec cy dl 0x9249248638e2 9 [63,da,cr] Ep bd=true:=by decide +kernel
lemma gI:Z dd bd 9 [63,da,cr]:=b9 (G (I o9)) (E Jt (E (Y 3071 M2) (E (Y 3071 B1) (E C8 (E gG (E gH (E Ju (E Jv a3)))))))) Xr
lemma gJ:Z dd bd 9 [da,cr]:=c8 63 (J (I (H e0))) gF (c7 (H (I (H e0))) gI)
lemma gK:Z dd bd 9 [cr]:=c8 da (I (I (H e0))) gE (c7 (G (I (H e0))) gJ)
lemma gL:Z dd bd 9 []:=c8 cr (J (G (H e0))) gB (c7 (J (G (I c0))) gK)
lemma U3:N dd bd 9:=k8 gL
lemma Xs:a4 py th 117441745 gu 32 32 6 [] Eq az=true:=by decide +kernel
lemma Jw:N py az 6:=c6 (J (G o9)) (E (Y 4094 k5) a3) Xs
lemma gM:N mf bd 6:=X (H (G (H e0))) Jw
set_option maxHeartbeats 0 in
lemma Xt:a4 cz dp dn cs ep 0x8e08e38e3925961 10 [cv] Er bd=true:=by decide +kernel
lemma gN:Z cz bd 10 [cv]:=b9 (H (G o9)) (E S0 (E In (E Io (E (Y 3071 A7) (E (Y 3071 v3) (E Ip (E Js (E fY (E U3 (E gM a3)))))))))) Xt
lemma y9:b5 fg 5:=b8 (X (I (G (H e0))) (a7 k5))
lemma Xu:a4 dt gz fh dh et 0x238e2921 9 [] Es cl=true:=by decide +kernel
lemma Jx:N dt cl 9:=c6 (I (G o9)) (E (b4 (G (G (H e0))) T1) (E (b4 (G (G (H e0))) T0) (E (b4 (J (J (I e0))) S2) (E (Y 3807 u7) (E (Y 3807 y9) a3))))) Xu
lemma Xv:a4 cz dp dn cs 32 32 10 [] Et cl=true:=by decide +kernel
lemma gO:Z cz cl 10 []:=b9 (G (G o9)) (E Jx a3) Xv
lemma Jy:N s7 cq 8:=X (H (J (I e0))) T8
lemma Xw:a4 cz dp dn cs 32 33 10 [cr] Eu cq=true:=by decide +kernel
lemma gP:Z cz cq 10 [cr]:=b9 (J (J p0)) (E Jy a3) Xw
lemma Jz:N eh bR 8:=X (I (J (I e0))) U2
lemma Xx:a4 cz dp dn cs 32 33 10 [cx,cr] Ev bR=true:=by decide +kernel
lemma gQ:Z cz bR 10 [cx,cr]:=b9 (H (J p0)) (E Jz a3) Xx
lemma gR:N ks aN 4:=X (G (J (I e0))) s0
lemma gS:N nx aN 4:=X (J (H (I e0))) s0
lemma U4:N iw aN 4:=X (H (H (I e0))) T7
lemma U5:N em aN 6:=X (I (H (I e0))) u8
lemma Xy:a4 fp nm ni fk et sf 8 [] Ew br=true:=by decide +kernel
lemma gT:N fp br 8:=c6 (I (J p0)) (E (b4 (J (H (I c4))) M7) (E (b4 (J (H (I c4))) gR) (E (b4 (J (H (I c4))) gS) (E (b4 (J (H (I c4))) U4) (E (b4 (J (H (I c4))) U5) a3))))) Xy
lemma Ka:N il ck 8:=X (G (H (I e0))) gT
lemma Xz:a4 dx fj gw dh 32 32 9 [] Ex ck=true:=by decide +kernel
lemma gU:N dx ck 9:=c6 (G (J p0)) (E Ka a3) Xz
lemma Ya:a4 cz dp dn cs 32 32 10 [da,cx,cr] Ey ck=true:=by decide +kernel
lemma gV:Z cz ck 10 [da,cx,cr]:=b9 (J (H p0)) (E gU a3) Ya
lemma Yb:a4 cz dp dn cs 32 32 10 [4032,da,cx,cr] Ez cf=true:=by decide +kernel
lemma gW:Z cz cf 10 [4032,da,cx,cr]:=b9 (H (H p0)) (E (b4 (G (H (G c4))) w7) a3) Yb
lemma gX:N nv bi 4:=X (J (I (I e0))) s0
lemma gY:N pn bi 5:=X (H (I (I e0))) u6
lemma Yc:a4 cz dp dn cs ea 0x8e49648a3 10 [63,4032,da,cx,cr] Fa bi=true:=by decide +kernel
lemma gZ:Z cz bi 10 [63,4032,da,cx,cr]:=b9 (I (H p0)) (E S2 (E (Y 3839 r0) (E (Y 3839 k5) (E gX (E gY (E Kb a3)))))) Yc
lemma hB:Z cz bi 10 [4032,da,cx,cr]:=c8 63 (I (I (I e0))) gW (c7 (J (H (J e0))) gZ)
lemma hC:Z cz bi 10 [da,cx,cr]:=c8 4032 (G (I (I e0))) gV (c7 (J (G (I e0))) hB)
lemma hE:Z cz bi 10 [cx,cr]:=c8 da (H (G (I e0))) gQ (c7 (I (G (I e0))) hC)
lemma hG:Z cz bi 10 [cr]:=c8 cx (G (G (I e0))) gP (c7 (I (I (I c0))) hE)
lemma hH:Z cz bi 10 []:=c8 cr (J (J (G e0))) gO (c7 (J (G (I c0))) hG)
lemma Kc:N cz bi 10:=k8 hH
lemma hJ:Z cz bi 10 [cw,cv]:=J2 [cw,cv] Kc
lemma U6:N du bf 6:=X (H (J (G e0))) l9
lemma U7:N fq bf 7:=X (I (J (G e0))) v4
lemma Kd:N ln bf 6:=X (G (J (G e0))) M4
lemma Ke:b5 sq 3:=b8 (X (J (H (G e0))) (a7 D5))
lemma Kf:b5 md 5:=b8 (X (H (H (G e0))) (a7 w8))
lemma F5:b5 ez 5:=b8 (X (I (H (G e0))) (a7 k5))
lemma aO:a4 ip o3 tn cy ex 0x218628a48a0 8 [] Hk be=true:=by decide +kernel
lemma pF:Z ip be 8 []:=b9 (G (H p0)) (E (Y 2047 r0) (E (Y 2047 k5) (E (Y 2047 Ke) (E (Y 2047 Kf) (E (Y 2047 F5) (E (Y 2047 A8) (E K4 a3))))))) aO
lemma aP:a4 ip o3 tn cy ea 0x8628a48a0 8 [cv] Hl O=true:=by decide +kernel
lemma pG:Z ip O 8 [cv]:=b9 (J (I p0)) (E (a7 r0) (E (a7 k5) (E (a7 Ke) (E (a7 Kf) (E (a7 F5) (E (a7 A8) a3)))))) aP
lemma pH:Z ip O 8 []:=c8 cv (J (J (H c4))) pF (c7 (H (J (H c4))) pG)
lemma F6:b5 ip 8:=b8 (k8 pH)
lemma Kg:N lx bf 4:=X (G (H (G e0))) k6
lemma Kl:N gg bf 4:=X (J (I (G e0))) k6
lemma Yd:a4 fp nm ni fk et 0x238e38e1 8 [] Fb bz=true:=by decide +kernel
lemma Kh:N fp bz 8:=c6 (H (I p0)) (E (b4 (H (I (G e0))) S3) (E (b4 (I (I (G e0))) F9) (E (b4 (I (I (G e0))) X7) (E (b4 (H (I (G e0))) Kg) (E (b4 (H (I (G e0))) Kl) a3))))) Yd
lemma Ye:a4 dd ed ec cy 32 32 9 [] Fc bz=true:=by decide +kernel
lemma hO:Z dd bz 9 []:=b9 (I (I p0)) (E Kh a3) Ye
lemma hQ:N jo aN 4:=X (G (I (G e0))) D1
lemma hU:N gg aN 4:=X (J (G (G e0))) D1
lemma Ki:N es aN 6:=X (H (G (G e0))) u8
lemma Yf:a4 dd ed ec cy dl 0x8a2924921862 9 [] Fd aN=true:=by decide +kernel
lemma U8:N dd aN 9:=c6 (G (I p0)) (E U5 (E C7 (E (Y 4079 r0) (E U4 (E hQ (E hU (E Ki (E Kj a3)))))))) Yf
lemma hV:Z dd cn 9 [cr]:=J2 [cr] (b4 (I (J (J d5))) U8)
lemma hW:Z dd ce 9 [cx,cr]:=J2 [cx,cr] (b4 (I (G (G e0))) w7)
lemma Kk:N eh cc 8:=X (G (G (G e0))) U0
lemma Yg:a4 dd ed ec cy 32 32 9 [63,cx,cr] Fe cc=true:=by decide +kernel
lemma hX:Z dd cc 9 [63,cx,cr]:=b9 (J (G p0)) (E Kk a3) Yg
lemma hY:N gp bf 4:=X (J (J (J c5))) D1
lemma Yh:a4 dd ed ec cy ea 0x9249238a2 9 [63,da,cx,cr] Ff bf=true:=by decide +kernel
lemma hZ:Z dd bf 9 [63,da,cx,cr]:=b9 (H (G p0)) (E S3 (E U6 (E (Y 3967 G1) (E Kg (E Kl (E hY a3)))))) Yh
lemma iA:Z dd bf 9 [63,cx,cr]:=c8 da (H (I (J d5))) hX (c7 (I (H (I c0))) hZ)
lemma iB:Z dd bf 9 [cx,cr]:=c8 63 (H (J (J c5))) hW (c7 (J (I (I c0))) iA)
lemma iC:Z dd bf 9 [cr]:=c8 cx (G (J (J d5))) hV (c7 (I (I (I c0))) iB)
lemma iD:Z dd bf 9 []:=c8 cr (G (I (J d5))) hO (c7 (J (G (I c0))) iC)
lemma U9:N dd bf 9:=k8 iD
lemma Km:N gn bo 6:=X (I (J (J c5))) q4
set_option maxHeartbeats 0 in
lemma Zz:a4 cz dp dn cs ep 0x8638e08648e28e4 10 [db,cw,cv] Gx cb=true:=by decide +kernel
lemma oL:Z cz cb 10 [db,cw,cv]:=b9 (I (G p0)) (E (Y 3965 k5) (E (b4 (G (J (J c5))) U6) (E (b4 (G (J (J c5))) U7) (E (b4 (G (J (J c5))) Kd) (E (Y 3965 y9) (E (Y 3965 F6) (E (b4 (G (J (J c5))) U9) (E (Y 3965 A8) (E (b4 (J (H (J c5))) Km) (E (b4 (J (H (J c5))) V1) a3)))))))))) Zz
lemma aA:a4 cz dp dn cs dl 0x8e08648e28e4 10 [4032,db,cw,cv] Gy bf=true:=by decide +kernel
lemma oM:Z cz bf 10 [4032,db,cw,cv]:=b9 (G (G p0)) (E (Y 3967 k5) (E U6 (E U7 (E Kd (E (Y 3967 y9) (E (Y 3967 F6) (E U9 (E (Y 3967 A8) a3)))))))) aA
lemma iE:Z cz bf 10 [db,cw,cv]:=c8 4032 (H (H (J d5))) oL (c7 (H (H (J c5))) oM)
lemma iF:N jn bh 7:=X (I (H (J c5))) B2
lemma Yi:a4 5858710 5333254 ts gu 0 0 5 [] Fg bc=true:=by decide +kernel
lemma iG:N 5858710 bc 5:=c6 (J (J n2)) a3 Yi
lemma iH:N 23628088726 bh 5:=X (G (H (J c5))) iG
set_option maxHeartbeats 0 in
lemma Yj:a4 cz dp dn cs dl 0x9228e48a5961 10 [de,db,cw,cv] Fh bh=true:=by decide +kernel
lemma iI:Z cz bh 10 [de,db,cw,cv]:=b9 (H (J n2)) (E (Y 4063 G2) (E T0 (E F9 (E T1 (E (Y 4063 y9) (E (Y 4063 Mx) (E iF (E iH a3)))))))) Yj
lemma Yk:a4 cz dp dn cs 32 32 10 [cr,de,db,cw,cv] Fi aN=true:=by decide +kernel
lemma iJ:Z cz aN 10 [cr,de,db,cw,cv]:=b9 (I (J n2)) (E U8 a3) Yk
lemma iK:N 21810382080 bo 4:=X (J (I (J c5))) D1
lemma V2:b5 qb 3:=b8 (X (H (I (J c5))) (a7 D5))
lemma V3:b5 iw 3:=b8 (X (I (I (J c5))) (a7 D5))
lemma V4:b5 pw 3:=b8 (X (G (I (J c5))) (a7 D5))
lemma aE:a4 dx fj gw dh fm tr 8 [] Hc bf=true:=by decide +kernel
lemma oS:Z dx bf 8 []:=b9 (G (J n2)) (E (Y 3967 w9) (E (Y 3967 G0) (E (Y 3967 y9) (E (Y 3967 F5) (E (Y 3967 k5) (E (Y 3967 K3) (E (Y 3967 v3) (E (Y 3967 A7) (E (Y 3967 V2) (E (Y 3967 K5) (E (Y 3967 V3) (E (Y 3967 V4) (E (Y 3967 K6) (E U7 a3)))))))))))))) aE
lemma bA:a4 dx fj gw dh sl sk 8 [de] Hw bd=true:=by decide +kernel
lemma pW:Z dx bd 8 [de]:=b9 (J (H n2)) (E (Y 3071 w9) (E (Y 3071 G0) (E (Y 3071 y9) (E (Y 3071 F5) (E (Y 3071 k5) (E (Y 3071 K3) (E (Y 3071 v3) (E (Y 3071 A7) (E (Y 3071 V2) (E (Y 3071 K5) (E (Y 3071 V3) (E (Y 3071 V4) (E (Y 3071 K6) (E Js (E Jv a3))))))))))))))) bA
lemma bB:a4 dx fj gw dh tP tO 8 [de,cw] Hx O=true:=by decide +kernel
lemma pX:Z dx O 8 [de,cw]:=b9 (H (H n2)) (E (a7 w9) (E (a7 G0) (E (a7 y9) (E (a7 F5) (E (a7 k5) (E (a7 K3) (E (a7 v3) (E (a7 A7) (E (a7 V2) (E (a7 K5) (E (a7 V3) (E (a7 V4) (E (a7 K6) a3))))))))))))) bB
lemma oT:Z dx O 8 [de]:=c8 cw (I (G (J c4))) pW (c7 (J (G (J c5))) pX)
lemma oU:Z dx O 8 []:=c8 de (J (G (J c4))) oS (c7 (H (G (J c5))) oT)
lemma K7:b5 dx 8:=b8 (k8 oU)
set_option maxHeartbeats 0 in
lemma Ym:a4 cz dp dn cs ep 0x8618e59a3924921 10 [cx,cr,de,db,cw,cv] Fk bo=true:=by decide +kernel
lemma iM:Z cz bo 10 [cx,cr,de,db,cw,cv]:=b9 (I (H n2)) (E (Y 4093 F6) (E (Y 4093 A7) (E (Y 4093 y9) (E (Y 4093 k5) (E (Y 4093 v3) (E (Y 4093 K2) (E iK (E Km (E V1 (E (Y 4093 K7) a3)))))))))) Ym
lemma Yn:a4 cz dp dn cs 32 32 10 [4032,cx,cr,de,db,cw,cv] Fl az=true:=by decide +kernel
lemma iN:Z cz az 10 [4032,cx,cr,de,db,cw,cv]:=b9 (G (H n2)) (E w7 a3) Yn
lemma iO:N fs bj 4:=X (I (G (J c5))) k6
set_option maxHeartbeats 0 in
lemma Yo:a4 cz dp dn cs ex 0x25964921861 10 [63,4032,cx,cr,de,db,cw,cv] Fm bj=true:=by decide +kernel
lemma iP:Z cz bj 10 [63,4032,cx,cr,de,db,cw,cv]:=b9 (J (I n2)) (E Jf (E (Y 4087 G2) (E (Y 4087 F6) (E (Y 4087 B1) (E (Y 4087 G1) (E D0 (E iO a3))))))) Yo
lemma iQ:b5 53700198450 4:=b8 (X (G (G (J c5))) (a7 m6))
set_option maxHeartbeats 0 in
lemma Yp:a4 cz dp dn cs ma 0x25964924924921861 10 [63,4032,da,cx,cr,de,db,cw,cv] Fn O=true:=by decide +kernel
lemma iR:Z cz O 10 [63,4032,da,cx,cr,de,db,cw,cv]:=b9 (H (I n2)) (E (a7 G2) (E (a7 K7) (E (a7 F6) (E (a7 A7) (E (a7 w9) (E (a7 u7) (E (a7 B1) (E (a7 w8) (E (a7 k5) (E (a7 A9) (E (a7 iQ) a3))))))))))) Yp
lemma iS:Z cz O 10 [63,4032,cx,cr,de,db,cw,cv]:=c8 da (H (H (I c0))) iP (c7 (J (J (H c5))) iR)
lemma iT:Z cz O 10 [4032,cx,cr,de,db,cw,cv]:=c8 63 (G (H (I c0))) iN (c7 (H (J (H c5))) iS)
lemma iU:Z cz O 10 [cx,cr,de,db,cw,cv]:=c8 4032 (J (H (J c4))) iM (c7 (I (J (H c5))) iT)
lemma iV:Z cz O 10 [cr,de,db,cw,cv]:=c8 cx (H (I (I c0))) iJ (c7 (G (J (H c5))) iU)
lemma iW:Z cz O 10 [de,db,cw,cv]:=c8 cr (G (I (I c0))) iI (c7 (J (H (H c5))) iV)
lemma iX:Z cz O 10 [db,cw,cv]:=c8 de (J (G (J c4))) iE (c7 (H (G (G c4))) iW)
lemma iY:Z cz O 10 [cw,cv]:=c8 db (I (I (J c4))) hJ (c7 (H (H (H c5))) iX)
lemma iZ:Z cz O 10 [cv]:=c8 cw (I (G (J c4))) gN (c7 (G (G (J c4))) iY)
lemma jA:Z cz O 10 []:=c8 cv (J (J (H c4))) fX (c7 (H (J (H c4))) iZ)
lemma z3:b5 cz 10:=b8 (k8 jA)
lemma jB:Z a8 (B 4095) 13 (B 4095):=f4 f2 f5 (I (H (H c5))) (Y 4095 z3)
lemma jC:Z a8 az 13 az:=f4 f2 f5 (G (H (H c5))) w7
lemma jD:Z a8 bo 13 bo:=f4 f2 f5 (J (I (H c5))) (Y 4093 z3)
lemma jE:Z a8 bj 13 bj:=f4 f2 f5 (H (I (H c5))) (Y 4087 z3)
lemma jF:Z a8 aN 13 aN:=f4 f2 f5 (I (I (H c5))) U8
lemma jG:Z a8 bh 13 bh:=f4 f2 f5 (G (I (H c5))) (Y 4063 z3)
lemma jH:N 64340865083 aF 9:=X (J (G (H c5))) C9
lemma Ko:N qj aF 9:=X (H (G (H c5))) C9
lemma jI:N 46171077355 aF 6:=X (I (G (H c5))) y8
lemma jJ:N 16357786575 aF 6:=X (G (G (H c5))) y8
lemma jK:b5 nd 7:=b8 (X (J (J (I c5))) (a7 v2))
lemma jL:b5 iu 7:=b8 (X (H (J (I c5))) (a7 v2))
lemma jM:b5 lq 7:=b8 (X (I (J (I c5))) (a7 v2))
lemma jN:b5 mx 5:=b8 (X (G (J (I c5))) (a7 k5))
lemma Kp:b5 iv 5:=b8 (X (J (H (I c5))) (a7 k5))
lemma V5:b5 qg 3:=b8 (X (H (H (I c5))) (a7 i9))
lemma jO:b5 11811160779 3:=b8 (X (I (H (I c5))) (a7 i9))
lemma K8:N o8 aF 6:=X (G (H (I c5))) q4
lemma V6:N qe aF 4:=X (J (I (I c5))) S7
lemma V7:N qd aF 6:=X (H (I (I c5))) y8
lemma F7:b5 79059 3:=b8 (X (I (I (I c5))) (a7 i9))
lemma V8:b5 qf 3:=b8 (X (G (I (I c5))) (a7 i9))
lemma V9:b5 mj 3:=b8 (X (J (G (I c5))) (a7 i9))
lemma jQ:N ru bg 4:=X (H (G (I c5))) z4
lemma W0:N tu bg 4:=X (I (G (I c5))) z4
lemma Yr:a4 gk pc rx dw fy 0x228a1 7 [] Fp bg=true:=by decide +kernel
lemma L6:N gk bg 7:=c6 (I (I n2)) (E Iz (E jQ (E W0 a3))) Yr
lemma Lb:N kp bg 7:=X (G (G (I c5))) L6
lemma Zy:a4 fu ky mh dc jb rt 9 [] Gw bg=true:=by decide +kernel
lemma oI:Z fu bg 9 []:=b9 (G (I n2)) (E (b4 (J (J (G c5))) J9) (E (b4 (J (J (G c5))) J8) (E (b4 (J (J (G c5))) F2) (E (Y 4027 v2) (E (Y 4027 k5) (E (Y 4027 w6) (E (Y 4027 i9) (E (Y 4027 V5) (E (b4 (J (J (G c5))) K8) (E (b4 (J (J (G c5))) V6) (E (b4 (J (J (G c5))) V7) (E (Y 4027 K9) (E (Y 4027 L1) (E (Y 4027 F7) (E (Y 4027 V8) (E (Y 4027 V9) (E Lb a3))))))))))))))))) Zy
lemma aW:a4 fu ky mh dc jb rr 9 [dk] Hs ci=true:=by decide +kernel
lemma pS:Z fu ci 9 [dk]:=b9 (J (G n2)) (E (b4 (H (J (G c5))) J9) (E (b4 (H (J (G c5))) J8) (E (b4 (H (J (G c5))) F2) (E (Y 4030 v2) (E (Y 4030 k5) (E (Y 4030 w6) (E (Y 4030 i9) (E (Y 4030 V5) (E (b4 (H (J (G c5))) K8) (E (b4 (H (J (G c5))) V6) (E (b4 (H (J (G c5))) V7) (E (Y 4030 K9) (E (Y 4030 L1) (E (Y 4030 F7) (E (Y 4030 V8) (E (Y 4030 V9) (E (b4 (I (J (G c5))) Jw) a3))))))))))))))))) aW
set_option maxHeartbeats 0 in
lemma aX:a4 fu ky mh dc dq se 9 [63,dk] Ht aF=true:=by decide +kernel
lemma pT:Z fu aF 9 [63,dk]:=b9 (H (G n2)) (E J9 (E J8 (E F2 (E (Y 4031 v2) (E (Y 4031 k5) (E (Y 4031 w6) (E (Y 4031 i9) (E (Y 4031 V5) (E K8 (E V6 (E V7 (E (Y 4031 K9) (E (Y 4031 L1) (E (Y 4031 F7) (E (Y 4031 V8) (E (Y 4031 V9) a3)))))))))))))))) aX
lemma oJ:Z fu aF 9 [dk]:=c8 63 (G (J (G c5))) pS (c7 (J (H (G c5))) pT)
lemma oK:Z fu aF 9 []:=c8 dk (G (I (H d5))) oI (c7 (G (H (G d9))) oJ)
lemma L4:N fu aF 9:=k8 oK
lemma Kq:N sv aF 9:=X (H (H (G c5))) L4
lemma Yq:a4 dz gh gc di ea 0x8228a28e3 10 [] Fo aF=true:=by decide +kernel
lemma jP:N dz aF 10:=c6 (I (G n2)) (E jI (E jJ (E (Y 4031 jK) (E (Y 4031 jL) (E (Y 4031 jM) (E Kq a3)))))) Yq
lemma Kr:N qu aF 10:=X (I (H (G c5))) jP
lemma jR:N kv bw 7:=X (G (H (G c5))) L6
lemma Ys:a4 el ix gv df 32 33 9 [] Fq bw=true:=by decide +kernel
lemma jS:Z el bw 9 []:=b9 (G (G n2)) (E jR a3) Ys
lemma jT:b5 61218459648 4:=b8 (X (J (I (G c5))) (a7 K0))
lemma Ks:b5 qz 3:=b8 (X (H (I (G c5))) (a7 i9))
lemma W1:N oo aF 6:=X (I (I (G c5))) y8
lemma W2:N kv aF 6:=X (G (I (G c5))) q4
lemma L7:N mr aF 6:=X (J (G (G c5))) y8
set_option maxHeartbeats 0 in
lemma Yt:a4 el ix gv df ex 0x228a29648a2 9 [cr] Fr bs=true:=by decide +kernel
lemma jU:Z el bs 9 [cr]:=b9 (J (J n3)) (E (b4 (H (G (G c5))) D2) (E (b4 (H (G (G c5))) J7) (E (Y 4023 jT) (E (Y 4023 Ks) (E (b4 (H (G (G c5))) W1) (E (b4 (H (G (G c5))) W2) (E (b4 (H (G (G c5))) L7) a3))))))) Yt
lemma Yu:a4 el ix gv df 32 33 9 [da,cr] Fs bg=true:=by decide +kernel
lemma jV:Z el bg 9 [da,cr]:=b9 (H (J n3)) (E L6 a3) Yu
lemma Kt:b5 qr 4:=b8 (X (I (G (G c5))) (a7 K0))
lemma W3:b5 jm 3:=b8 (X (G (G (G c5))) (a7 i9))
lemma W4:b5 oj 3:=b8 (X (J (J (J c9))) (a7 i9))
set_option maxHeartbeats 0 in
lemma Yv:a4 el ix gv df dl 0x9659228a28a2 9 [dk,da,cr] Ft ci=true:=by decide +kernel
lemma jW:Z el ci 9 [dk,da,cr]:=b9 (I (J n3)) (E (b4 (H (J (G c5))) W2) (E (b4 (H (J (G c5))) J7) (E (b4 (H (J (G c5))) L7) (E (b4 (H (J (G c5))) D2) (E (b4 (H (J (G c5))) W1) (E (Y 4030 Kt) (E (Y 4030 W3) (E (Y 4030 W4) a3)))))))) Yv
lemma jX:b5 ru 3:=b8 (X (H (J (J c9))) (a7 i9))
lemma jY:b5 11814043659 3:=b8 (X (I (J (J c9))) (a7 i9))
set_option maxHeartbeats 0 in
lemma Yw:a4 el ix gv df ma 0x259659658a28a2962 9 [63,dk,da,cr] Fu aF=true:=by decide +kernel
lemma jZ:Z el aF 9 [63,dk,da,cr]:=b9 (G (J n3)) (E W2 (E (Y 4031 W3) (E J7 (E L7 (E W1 (E D2 (E (Y 4031 Ks) (E (Y 4031 W4) (E (Y 4031 F8) (E (Y 4031 jX) (E (Y 4031 jY) a3))))))))))) Yw
lemma kA:Z el aF 9 [dk,da,cr]:=c8 63 (G (J (G c5))) jW (c7 (G (J (J c9))) jZ)
lemma kB:Z el aF 9 [da,cr]:=c8 dk (G (I (H d5))) jV (c7 (J (H (J c9))) kA)
lemma kC:Z el aF 9 [cr]:=c8 da (H (G (H d5))) jU (c7 (G (I (H e0))) kB)
lemma kD:Z el aF 9 []:=c8 cr (I (G (I d5))) jS (c7 (J (G (I c0))) kC)
lemma W5:N el aF 9:=k8 kD
lemma Yx:a4 qh 32217751558 gv dj 32 32 10 [] Fv aF=true:=by decide +kernel
lemma kE:N qh aF 10:=c6 (J (H n3)) (E W5 a3) Yx
lemma pR:b5 26850100800 3:=b8 (X (H (H (J c9))) (a7 F8))
abbrev Bm:=k3 a8 ey Fw aF
noncomputable abbrev Um:=A4 a8 ey ft ct pv
abbrev bF:List g9:=[⟨0,Nat.sub pu (e6 Bm),Bm⟩]
set_option maxHeartbeats 0 in
lemma Yy:bF.all (Um 13)=true:=by decide +kernel
lemma kF:Z a8 aF 13 aF:=G5 (H (H n3)) (E C9 (E (Y 4031 Ij) (E Jc (E (Y 4031 z3) (E F2 (E D2 (E Kn (E jH (E Ko (E Kr (E kE (E L7 (E W5 (E L4 (E (Y 4031 J6) (E (Y 4031 W4) (E (Y 4031 F3) (E (Y 4031 pR) (E (Y 4031 F8) a3))))))))))))))))))) Yy
lemma kG:Z a8 bf 13 bf:=f4 f2 f5 (I (H (J c9))) U9
lemma kH:Z a8 bi 13 bi:=f4 f2 f5 (G (H (J c9))) Kc
lemma kI:Z a8 bd 13 bd:=f4 f2 f5 (J (I (J c9))) U3
lemma kJ:Z a8 be 13 be:=f4 f2 f5 (H (I (J c9))) (Y 2047 z3)
lemma oD:b5 903306560 7:=b8 (X (I (I (J c9))) (a7 F4))
lemma oE:b5 57797726261 7:=b8 (X (G (I (J c9))) (a7 oD))
lemma W6:N oh aF 6:=X (J (G (J c9))) y8
abbrev Bn:=k3 a8 ey Fx ci
noncomputable abbrev Un:=A4 a8 ey ft ct ep
abbrev bG:List g9:=[⟨0,Nat.sub 0x9a89658a38e39a5 (e6 Bn),Bn⟩]
lemma Yz:bG.all (Un 13)=true:=by decide +kernel
lemma kK:Z a8 ci 13 ci:=G5 (I (H n3)) (E (b4 (I (J (G c5))) v4) (E (b4 (H (J (G c5))) D2) (E (b4 (H (J (G c5))) Ko) (E (b4 (H (J (G c5))) W5) (E (b4 (H (J (G c5))) L4) (E (b4 (H (J (G c5))) Kr) (E (Y 4030 oE) (E (Y 4030 v2) (E (Y 4030 Kt) (E (b4 (H (J (G c5))) W6) a3)))))))))) Yz
lemma W7:b5 os 3:=b8 (X (H (G (J c9))) (a7 i9))
lemma Ku:b5 rn 3:=b8 (X (I (G (J c9))) (a7 i9))
lemma Kv:b5 td 3:=b8 (X (G (G (J c9))) (a7 i9))
lemma Kw:b5 s3 3:=b8 (X (J (J (H c9))) (a7 i9))
lemma Kx:b5 qq 7:=b8 (X (H (J (H c9))) (a7 S8))
lemma aL:a4 jk nn rd dc ep 0x861824924924864 8 [] Hi aF=true:=by decide +kernel
lemma pC:Z jk aF 8 []:=b9 (G (H n3)) (E (Y 4031 F7) (E (Y 4031 v3) (E (Y 4031 F3) (E (Y 4031 W7) (E (Y 4031 Ku) (E (Y 4031 Kv) (E (Y 4031 Kw) (E (Y 4031 Kx) (E Je (E W6 a3)))))))))) aL
lemma aM:a4 jk nn rd dc dl 0x824924924864 8 [dm] Hj O=true:=by decide +kernel
lemma pD:Z jk O 8 [dm]:=b9 (J (I n3)) (E (a7 F7) (E (a7 v3) (E (a7 F3) (E (a7 W7) (E (a7 Ku) (E (a7 Kv) (E (a7 Kw) (E (a7 Kx) a3)))))))) aM
lemma pE:Z jk O 8 []:=c8 dm (J (J (I d9))) pC (c7 (I (J (I c0))) pD)
lemma kL:b5 jk 8:=b8 (k8 pE)
lemma kM:N 66521915200 aF 9:=X (I (J (H c9))) C9
lemma Ky:b5 ro 3:=b8 (X (G (J (H c9))) (a7 i9))
lemma W8:b5 ov 7:=b8 (X (J (H (H c9))) (a7 v2))
lemma Kz:b5 ir 6:=b8 (X (H (H (H c9))) (a7 q9))
set_option maxHeartbeats 0 in
lemma aB:a4 gl fj nh dc ea 0x8a2865822 9 [] Gz cj=true:=by decide +kernel
lemma oN:Z gl cj 9 []:=b9 (H (I n3)) (E (Y 4029 v3) (E (Y 4029 K7) (E (Y 4029 Ky) (E (Y 4029 W8) (E (Y 4029 Kz) (E (b4 (I (H (H c9))) S9) a3)))))) aB
lemma aC:a4 gl fj nh dc et 0x22865822 9 [dm] Ha bo=true:=by decide +kernel
lemma oO:Z gl bo 9 [dm]:=b9 (I (I n3)) (E (Y 4093 v3) (E (Y 4093 K7) (E (Y 4093 Ky) (E (Y 4093 W8) (E (Y 4093 Kz) a3))))) aC
lemma oP:Z gl bo 9 []:=c8 dm (G (H (H c9))) oN (c7 (I (J (I c0))) oO)
lemma kN:N gl bo 9:=k8 oP
def Bo:List F:=[⟨63,0x7ffffc0000000000007ff,0x700e00f00f0380e00e007007003c01e078000004200082244003cf,0x7ffffc000000000000430,0x700e00f00f0380e00e007007003c01e07fffffc420008224400430,0x700e00f00f0380e00e007007003c01e07800000420008224400000,0x41001000041040001,0,0x41001000041040001,0x41000040041000001040⟩,⟨0x3f000,0x1fffffffffffffffe000000000000001fffe0000,0x8010020010040100000000000000000008020040000000091140000,0x1fffffffffffffffe0000000000000016eea0000,0x8010020010040101fffffffffffffffe0802004000000016eea0000,0x8010020010040100000000000000000008020040000000000000000,tR,0,tR,0x40041001041041001041⟩,⟨0x3f000000,0xffffe0000000000000000000000000003ffe00000000,0xf00e01c00e0000000f007803803800e00701c03800849e7802290420,0xffffe000000000000000000000000000218600000000,0xf00e01c00e00ffffef007803803800e00701c0380084a18602290420,0xf00e01c00e0000000f007803803800e00701c0380084800002290420,tw,0,tw,0x41040041041041⟩,⟨0xfc0000000,0xffffffffffff00000000000000000000000000003fffc00000000000,0x80601001800c00c00300180600c0331b200100000000,0xffffffffffff00000000000000000000000000000ce4c00000000000,0xffffffffffff80601001800c00c00300180600c00ce4e00100000000,0x80601001800c00c00300180600c00000200100000000,0x41001040,0,0x41001040,0x41041041041000040001⟩,⟨0x82002082,0xfff000000000000000003ffe00000ffc003c000000e003f,0x21042082000008020220110110108000020082000000c410000a1030,0xfff000000000000000003ffe00000ffc00300000004000f,0x210420820fff080202201101101083ffe20082ffc00304100004100f,0x21042082000008020220110110108000020082000000041000001000,tz,0,tz,0x1040040041001041041⟩,⟨0x104004104,0x1fff00000000000000000fffc001fffff00001c00000031ffc0,0x40080000040000000400200200000040000000100004082000210400,0x1fff00000000000000000fffc001fffff00001800000010fbc0,0x400801fff40000000400200200fffc401fffff10001808200010fbc0,0x40080000040000000400200200000040000000100000082000000000,tv,0,tv,0x41000041041041⟩,⟨0x208008208,0xffe00000000000000000fff0000000000000003e0000003c00000,0x822001042822110448444220002108844411042080e0104002c02082,0xffe00000000000000000fff000000000000000300000001000000,0x822fff04282211044844422fff210884441104208300104001002082,0x82200104282211044844422000210884441104208000104000002082,0x41040041001040001,0,0x41040041001040001,0x41000001000040001040⟩,⟨0x410010410,0xfff000000000007fe001fff000000000000000003c00007e1c000000,0x4408404422000088000022021008802008010c0000060c004104,0xfff000000000007fe001fff000000000000000003000007810000000,0xfff044084044227fe089fff022021008802008013000007810004104,0x4408404422000088000022021008802008010000000000004104,tx,0,tx,0x1041041040041001⟩,⟨0x820020820,0xff801ffe0000000000000000000000003f81e0000000,0x4408810808800488001044844842211104410822212218160008208,0xff801ffe0000000000000000000000001e0080000000,0x44088108088ffc89fff0448448422111044108222121e0080008208,0x4408810808800488001044844842211104410822212000000008208,tS,0,tS,0x40041041041001000041⟩]
set_option maxHeartbeats 0 in
lemma Ue:Bo=k3 ji ou Fy cj:=by rfl
noncomputable abbrev Uo:=A4 ji ou rb dv fm
abbrev R5:=q7 dv fm tq 12 [] ji Bo
abbrev C6:=R5.flatMap (fun s=>m1 ji dv fm 11 (true,s))
noncomputable abbrev C5:=E6 ji ou rb dv fm 11
set_option maxHeartbeats 0 in
lemma To:(C6.take 5).all (C5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tp:((C6.drop 5).take 3).all (C5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tq:((C6.drop 8).take 1).all (C5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tr:((C6.drop 9).take 2).all (C5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ts:(C6.drop 11).all (C5)=true:=by decide +kernel
lemma Ui:C6.all (C5)=true:=x0 To (j3 Tp (j3 Tq (j3 Tr Ts)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Za:R5.all (Uo 12)=true:=N3 ji ou rb dv fm 9 R5 (by decide +kernel) Ui
lemma kO:N ji cj 12:=Ab Ue (G (I n3)) (E (b4 (I (H (H c9))) C9) (E (b4 (I (H (H c9))) Kq) (E (b4 (I (H (H c9))) L4) (E (b4 (I (H (H c9))) S9) (E (b4 (I (H (H c9))) Jd) (E (b4 (I (H (H c9))) K8) (E (b4 (I (H (H c9))) W6) (E (Y 4029 kL) (E (b4 (I (H (H c9))) kM) (E (b4 (J (I (H c9))) kN) (E (Y 4029 F3) (E (Y 4029 W7) (E (Y 4029 jO) (E (Y 4029 W3) a3)))))))))))))) Za
lemma kP:Z a8 cj 13 cj:=f4 f2 f5 (H (I (H c9))) kO
lemma kQ:N 221564928 bg 4:=X (I (I (H c9))) z4
lemma La:N tj bg 4:=X (G (I (H c9))) z4
lemma kR:N mj bg 4:=X (J (G (H c9))) z4
lemma Zb:a4 oa 1105926 254545929 nr fy ry 7 [] Fz bg=true:=by decide +kernel
lemma kS:N oa bg 7:=c6 (J (G n3)) (E La (E S5 (E W0 a3))) Zb
lemma Zc:a4 fa ik ld df ke 0x228a5965965862 10 [] Ga bg=true:=by decide +kernel
lemma Lc:N fa bg 10:=c6 (H (G n3)) (E L6 (E S6 (E S5 (E W0 (E kQ (E La (E kR (E Lb (E kS a3))))))))) Zc
lemma kT:Z a8 bg 13 bg:=f4 f2 f5 (H (G (H c9))) Lc
lemma kU:N iy bq 7:=X (I (G (H c9))) J5
set_option maxHeartbeats 0 in
lemma Zd:a4 kh jf ti kd 2080 2145 9 [] Gb bq=true:=by decide +kernel
lemma Ld:N kh bq 9:=c6 (I (G n3)) (E J5 (E kU a3)) Zd
lemma Ze:a4 sc o3 245894840 gi 32 32 10 [] Gc bq=true:=by decide +kernel
lemma kV:N sc bq 10:=c6 (G (G n3)) (E Ld a3) Ze
lemma kW:N 937168375 bs 10:=X (G (G (H c9))) kV
lemma kX:Z a8 bs 13 bs:=f4 f2 f5 (J (J (I c9))) kW
lemma W9:N ez aN 6:=X (H (J (I c9))) l9
lemma kY:N ir aN 7:=X (I (J (I c9))) v4
lemma kZ:N 55616471091 aN 7:=X (G (J (I c9))) v4
lemma lA:N 57797509173 aN 7:=X (J (H (I c9))) v4
lemma lB:N fo aN 6:=X (H (H (I c9))) u8
lemma lC:N eg aN 6:=X (I (H (I c9))) l9
lemma Zf:a4 dx fj gw dh ea 0x8a28a28a2 9 [] Gd aN=true:=by decide +kernel
lemma X1:N dx aN 9:=c6 (J (J n4)) (E Ki (E U5 (E W9 (E lB (E X0 (E lC a3)))))) Zf
lemma Zg:a4 gl fj nh dc ea 0x8a08a28a3 10 [] Ge aN=true:=by decide +kernel
lemma lD:N gl aN 10:=c6 (H (J n4)) (E W9 (E kY (E kZ (E lA (E X1 (E (Y 4079 W8) a3)))))) Zg
lemma lE:Z a8 (B 4015) 13 (B 4015):=f4 f2 f5 (G (H (I c9))) (b4 (J (I (I c9))) lD)
lemma lF:N 33814216735 bw 10:=X (H (I (I c9))) Lc
lemma lG:Z a8 bw 13 bw:=f4 f2 f5 (I (I (I c9))) lF
lemma lH:Z a8 ce 13 ce:=f4 f2 f5 (G (I (I c9))) Jr
lemma lI:Z a8 cb 13 cb:=f4 f2 f5 (J (G (I c9))) (Y 3965 z3)
lemma lJ:N mt bx 8:=X (H (G (I c9))) Ir
lemma Zh:a4 ql 28727025666 34538524344 dj ex 0x229a69638a3 11 [] Gf bx=true:=by decide +kernel
lemma lK:N ql bx 11:=c6 (I (J n4)) (E (b4 (I (G (I c9))) Nc) (E (b4 (I (G (I c9))) Y2) (E (b4 (I (G (I c9))) Jj) (E (b4 (I (G (I c9))) u6) (E (b4 (G (G (I c9))) Iu) (E (b4 (G (G (I c9))) Iv) (E lJ a3))))))) Zh
lemma lL:Z a8 bx 13 bx:=f4 f2 f5 (J (J (G c9))) lK
lemma lM:Z a8 cc 13 cc:=f4 f2 f5 (H (J (G c9))) Kk
lemma lN:Z a8 cn 13 cn:=f4 f2 f5 (I (J (G c9))) (b4 (I (J (J d5))) X1)
lemma lO:Z a8 bz 13 bz:=f4 f2 f5 (G (J (G c9))) Kh
lemma lP:Z a8 cf 13 cf:=f4 f2 f5 (J (H (G c9))) (b4 (G (H (G c4))) w7)
lemma lQ:Z a8 ck 13 ck:=f4 f2 f5 (H (H (G c9))) Ka
lemma Zi:a4 pn 5243142 ts gr 32 32 5 [] Gg az=true:=by decide +kernel
lemma lR:N pn az 5:=c6 (G (J n4)) (E k6 a3) Zi
lemma lS:N 738377772 bi 5:=X (I (H (G c9))) lR
lemma Zj:a4 5857302 5332998 px 16383 32 32 5 [] Gh az=true:=by decide +kernel
lemma lT:N 5857302 az 5:=c6 (J (H n4)) (E k6 a3) Zj
lemma lU:N 886259712 bi 5:=X (G (H (G c9))) lT
lemma Zk:a4 lk jd ti df ev 0x9248a2 10 [] Gi cp=true:=by decide +kernel
lemma Le:N lk cp 10:=c6 (H (H n4)) (E (b4 (J (I (G c9))) J3) (E (b4 (J (I (G c9))) Jk) (E (b4 (H (I (G c9))) lS) (E (b4 (H (I (G c9))) lU) a3)))) Zk
lemma lV:Z a8 cp 13 cp:=f4 f2 f5 (I (I (G c9))) Le
lemma lW:Z a8 bR 13 bR:=f4 f2 f5 (G (I (G c9))) Jz
lemma lX:Z a8 cq 13 cq:=f4 f2 f5 (J (G (G c9))) Jy
lemma lY:Z a8 cl 13 cl:=f4 f2 f5 (H (G (G c9))) Jx
lemma Zl:a4 kl rj rg cy fy 0x218a1 8 [] Gj az=true:=by decide +kernel
lemma lZ:N kl az 8:=c6 (I (H n4)) (E l9 (E (Y 4094 Kp) (E q4 a3))) Zl
set_option maxHeartbeats 0 in
lemma Zm:a4 ei gx gf cs dl 0x8639248628e0 10 [] Gk az=true:=by decide +kernel
lemma mA:N ei az 10:=c6 (G (H n4)) (E w7 (E l9 (E Y0 (E V0 (E (Y 4094 M3) (E (Y 4094 Kp) (E (Y 4094 R8) (E lZ a3)))))))) Zm
lemma Zn:a4 qi 33023057926 gf od 32 32 11 [] Gl az=true:=by decide +kernel
lemma mB:N qi az 11:=c6 (J (I n4)) (E mA a3) Zn
lemma mC:Z a8 bn 13 bn:=f4 f2 f5 (I (G (G c9))) (b4 (G (G (G c9))) mB)
lemma mD:N 44023585344 bt 4:=X (i3 (J (J g3))) z4
lemma mE:b5 1039654720 8:=b8 (X (f9 (J (J g3))) (a7 Is))
lemma mF:N 65446874880 bo 8:=X (i3 (H (J g3))) V0
set_option maxHeartbeats 0 in
lemma Zo:a4 km la rc dc ev 0x8a2922 9 [] Gm bn=true:=by decide +kernel
lemma mG:N km bn 9:=c6 (H (I n4)) (E (b4 (G (G (G c9))) y8) (E Nd (E (b4 (G (I (G c0))) Nf) (E (b4 (G (G (G c9))) q4) a3)))) Zo
lemma mH:N 62174764608 bt 9:=X (i3 (f9 (H (J g3)))) mG
lemma Zp:a4 qm nj 35595223097 0x7fffffffffffff 32 32 7 [] Gn bn=true:=by decide +kernel
lemma mI:N qm bn 7:=c6 (I (I n4)) (E (b4 (G (G (G c9))) q4) a3) Zp
lemma mJ:N 62174531136 bt 7:=X (f9 (f9 (H (J g3)))) mI
lemma mK:b5 1022365440 6:=b8 (X (i3 (I (J g3))) (a7 q9))
def Bp:List F:=[⟨0x3d000,0x3fffffffffc000000001ffe0,0x20201010080404000000000000400000005120,0x3fffffffffc000000001aec0,0x202010100804043fffffffffc040000001aec0,0x20201010080404000000000000400000000000,0x41001000040,0,0x41001000040,0x40041001⟩,⟨0xf40000,0xffffc00000000000000001fe0000,0x1c0c0e0607000000300e0301c03808041ce8200,0xffffc00000000000000000300000,0x1c0c0e06070ffffc300e0301c03808040308200,0x1c0c0e0607000000300e0301c03808040008200,4161,0,4161,0x41041040000⟩,⟨0x3d000000,0xffff00000000000000000007fe000000,0xe030300000038181c0700c0600c010b9c100450,0xffff0000000000000000000462000000,0xe030300ffff38181c0700c0600c010c62100450,0xe030300000038181c0700c0600c010800100450,4096,0,4096,0x41041040041⟩,⟨0xf40000000,0xfffffff000000000000000000003ff800000000,0x8180c060201803018030363400010000,0xfffffff0000000000000000000009c800000000,0xfffffff8180c06020180301803009cc00010000,0x8180c060201803018030000400010000,0x40000040000,0,0x40000040000,0x1041001041⟩,⟨0x41041040,0,ja,0,ja,ja,0x40001000040,0,0x40001000040,0x1040041001⟩,⟨0x104104100,0x3ff0000007fc0000001ffffc038001e007f,0x402000000001000080200800000000908100050,0x3ff0000007fc0000001ffffc030000e002f,0x40203ff0000107fc8020081ffffc031080e002f,0x402000000001000080200800000000108000000,0x1040001000,0,0x1040001000,0x40001040041⟩,⟨0x410410400,0xffc000001ffff80001ffc00000038001fe01800,0x80408000001008000040100080002200804,0xffc000001ffff80001ffc00000030001dc01000,0xffc080409ffff81009ffc04010030001dc01004,0x80408000001008000040100000000000004,4161,0,4161,0x41041040000⟩,⟨0x820820800,0xfe0000003fe0000000000007e001e000,0x11090880144824200109229122224246109a008,0xfe0000003fe000000000000380004000,0x1109088ff4482423ff092291222242381084008,0x110908801448242001092291222242001080008,0,0,0,0x41041041041⟩]
set_option maxHeartbeats 0 in
lemma Uf:Bp=k3 fe ku Go bt:=by rfl
noncomputable abbrev Up:=A4 fe ku lv cu dl
abbrev R6:=q7 cu dl 0x9238628a6962 11 [] fe Bp
abbrev t6:=R6.flatMap (fun s=>m1 fe cu dl 10 (true,s))
noncomputable abbrev y7:=E6 fe ku lv cu dl 10
noncomputable abbrev A3:=E6 fe ku lv cu dl 9
abbrev I6:=(t6.take 1).flatMap (m1 fe cu dl 9)
set_option maxHeartbeats 0 in
lemma Rb:(I6.take 18).all (A3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rc:((I6.drop 18).take 7).all (A3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rd:(I6.drop 25).all (A3)=true:=by decide +kernel
lemma Rt:I6.all (A3)=true:=x0 Rb (j3 Rc Rd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tt:(t6.take 1).all (y7)=true:=z5 fe ku lv cu dl 7 (t6.take 1) (by decide +kernel) Rt
set_option maxHeartbeats 0 in
lemma Tu:((t6.drop 1).take 2).all (y7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tv:((t6.drop 3).take 8).all (y7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tw:((t6.drop 11).take 1).all (y7)=true:=by decide +kernel
abbrev Q6:=((t6.drop 12).take 1).flatMap (m1 fe cu dl 9)
set_option maxHeartbeats 0 in
lemma Re:(Q6.take 20).all (A3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rf:(Q6.drop 20).all (A3)=true:=by decide +kernel
lemma Ru:Q6.all (A3)=true:=x0 Re Rf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tx:((t6.drop 12).take 1).all (y7)=true:=z5 fe ku lv cu dl 7 ((t6.drop 12).take 1) (by decide +kernel) Ru
set_option maxHeartbeats 0 in
lemma Ty:((t6.drop 13).take 2).all (y7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tz:(t6.drop 15).all (y7)=true:=by decide +kernel
lemma Uj:t6.all (y7)=true:=x0 Tt (j3 Tu (j3 Tv (j3 Tw (j3 Tx (j3 Ty Tz)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zq:R6.all (Up 11)=true:=N3 fe ku lv cu dl 8 R6 (by decide +kernel) Uj
lemma mL:N fe bt 11:=Ab Uf (G (I n4)) (E Ng (E (Y 3581 jN) (E mD (E (Y 3581 mE) (E (b4 (f9 (I (J g3))) mF) (E mH (E mJ (E (Y 3581 mK) a3)))))))) Zq
lemma mM:Z a8 bt 13 bt:=f4 f2 f5 (i3 (G (J g3))) mL
lemma Zr:a4 nq rq 2621448 pm 0 0 4 [] Gp bk=true:=by decide +kernel
lemma X2:N nq bk 4:=c6 (J (G n4)) a3 Zr
lemma mN:N 30072111132 bk 4:=X (i3 (f9 (G (J g3)))) X2
lemma mO:N 30541873152 bk 4:=X (f9 (f9 (G (J g3)))) X2
lemma mP:N 27924103194 bh 5:=X (i3 (J (H g3))) u6
lemma mQ:N 30534533148 bh 5:=X (f9 (J (H g3))) u6
lemma mR:N 30541873180 bh 7:=X (i3 (H (H g3))) A6
lemma Zs:a4 rp 15032385542 234881032 gr 0 0 4 [] Gq bk=true:=by decide +kernel
lemma mS:N rp bk 4:=c6 (H (G n4)) a3 Zs
set_option maxHeartbeats 0 in
lemma Zt:a4 gy 32485933062 mi cy ke 0x248638e49248a3 9 [] Gr bk=true:=by decide +kernel
lemma Lf:N gy bk 9:=c6 (I (G n4)) (E (b4 (H (G (I c0))) Mw) (E Iq (E X2 (E mN (E mO (E (b4 (H (G (I c0))) mP) (E (b4 (H (G (I c0))) mQ) (E (b4 (H (G (I c0))) mR) (E mS a3))))))))) Zt
lemma mT:N 1022607420 bp 9:=X (i3 (f9 (H (H g3)))) Lf
lemma Zu:a4 qk 30875566084 rf dc 32 32 10 [] Gs bp=true:=by decide +kernel
lemma mU:N qk bp 10:=c6 (G (G n4)) (E mT a3) Zu
lemma mV:Z a8 bp 13 bp:=f4 f2 f5 (f9 (f9 (H (H g3)))) mU
lemma mW:Z a8 bq 13 bq:=f4 f2 f5 (i3 (I (H g3))) Ld
lemma mX:N jl aN 6:=X (i3 (f9 (I (H g3)))) l9
lemma mY:N iv aN 6:=X (f9 (f9 (I (H g3)))) l9
lemma mZ:N mx aN 6:=X (i3 (G (H g3))) l9
lemma Zv:a4 ol 15569256710 34594622120 cy ea 0x8a28a48a2 9 [] Gt aN=true:=by decide +kernel
lemma Lg:N ol aN 9:=c6 (i3 R1) (E X0 (E W9 (E U4 (E mX (E mY (E mZ a3)))))) Zv
lemma nA:N it aN 9:=X (i3 (f9 (G (H g3)))) Lg
lemma Zw:a4 ko np ra gi 32 32 10 [] Gu cd=true:=by decide +kernel
lemma nB:N ko cd 10:=c6 (i3 (f9 R1)) (E (b4 (J (J (G c0))) nA) a3) Zw
lemma nC:N mw cd 10:=X (f9 (f9 (G (H g3)))) nB
lemma nD:Z a8 cd 13 cd:=f4 f2 f5 (i3 (J (I g3))) nC
lemma nE:Z a8 bk 13 bk:=f4 f2 f5 (f9 (J (I g3))) Lf
lemma nF:Z a8 cg 13 cg:=f4 f2 f5 (i3 (H (I g3))) Jq
lemma nG:Z a8 (B 3069) 13 (B 3069):=f4 f2 f5 (i3 (f9 (H (I g3)))) (Y 3069 z3)
lemma nH:N lk cm 10:=X (f9 (f9 (H (I g3)))) Le
lemma nI:Z a8 cm 13 cm:=f4 f2 f5 (i3 (I (I g3))) nH
lemma nJ:Z a8 bu 13 bu:=f4 f2 f5 (i3 (f9 (I (I g3)))) U2
lemma nK:Z a8 (B 3055) 13 (B 3055):=f4 f2 f5 (f9 (f9 (I (I g3)))) (b4 (i3 (G (I g3))) X1)
lemma nL:Z a8 bL 13 bL:=f4 f2 f5 (i3 (f9 (G (I g3)))) (b4 (J (J (H e0))) U3)
lemma nM:Z a8 ch 13 ch:=f4 f2 f5 (f9 (f9 (G (I g3)))) (b4 (G (J (G c4))) w7)
lemma nN:Z a8 co 13 co:=f4 f2 f5 (i3 (J (G g3))) Jn
lemma nO:N li be 7:=X (f9 (J (G g3))) C7
lemma nP:N kq be 7:=X (i3 (H (G g3))) C7
lemma nQ:N my be 7:=X (i3 (f9 (H (G g3)))) C7
lemma nR:N 47983018028 be 7:=X (f9 (f9 (H (G g3)))) C7
lemma nS:N it be 9:=X (i3 (I (G g3))) Lg
lemma Zx:a4 qv 15570493446 re df et 0x208a28a2 10 [] Gv be=true:=by decide +kernel
lemma nT:N qv be 10:=c6 (f9 (f9 R1)) (E nO (E nP (E nQ (E nR (E nS a3))))) Zx
lemma nU:Z a8 (B 2043) 13 (B 2043):=f4 f2 f5 (i3 (f9 (I (G g3)))) (b4 (f9 (f9 (I (G g3)))) nT)
lemma nV:Z a8 ca 13 ca:=f4 f2 f5 (i3 (G (G g3))) U0
lemma nW:Z a8 br 13 br:=f4 f2 f5 (i3 (f9 (G (G g3)))) T9
lemma nX:Z a8 bv 13 bv:=f4 f2 f5 (f9 (f9 (G (G g3)))) Jl
abbrev Rz:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sd:a1 a8 h8 ft ct 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:(q7 ct 0 0 13 [] a8 (k3 a8 h8 [] O)).all (fun s=>Rz.any (fun m=>s.ws.map F.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:b5 a8 13:=Qi Sd f2 Qg (E nX (E nW (E nV (E nU (E nN (E nM (E kJ (E nL (E nK (E nJ (E nI (E nG (E nF (E kI (E nE (E nD (E mW (E mV (E mM (E mC (E eU (E lY (E lX (E lW (E lV (E lQ (E lP (E kH (E lO (E lN (E lM (E lL (E lI (E lH (E kG (E lG (E lE (E kX (E kT (E kP (E kK (E kF (E jG (E jF (E jE (E eV (E jD (E jC (E jB a3)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev I7:List (Nat×Nat):=[(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,29),(10,28),(9,27),(8,26),(7,25),(6,24),(5,35),(4,34),(3,33),(2,32),(1,31),(0,30)]
abbrev x4:Nat:=6525897758
lemma Am:x4≠0/\x4≠a8:=by decide +kernel
lemma Pq:u5 (Bg.map (fun p=>(x4:ℕ).testBit (6*p.1.val+p.2.val)))=x4:=by decide +kernel
lemma Rh:k4 I7 a8=a8:=by decide +kernel
lemma Qf:k4 I7 x4=h8&&&a8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qe:(D3 a8).image (k4 I7)=D3 a8:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Q8 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(6525897758:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i6 a8 (D3 a8) (f3 w5 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Se i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f3 w5 i=0
      . exact Or.inl hx0
      . by_cases hx1:f3 w5 i=a8
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Qs Bi (Nat.le_of_not_lt h))
 have hfin:f3 (E7 C.gates w5) C.output=x4:=by
  rw [← Pq,f3,Rj,List.map_map]
  congr 1;unfold w5;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=H6 (nu2:=1) (Rk x4 C.gates hF Am.1 Am.2 12 w5 (D3 a8) Bi Td hinv C.output hfin) hs (by rw [Nt];exact hN)
 have moved:=Y9 I7 a8 x4 13 1 (D3 a8) hb
 rw [Rh,Qf,Qe] at moved
 exact Qo moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Ug (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (6525897758:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124807__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Q9:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.and,[5,7]⟩,⟨.or,[10,11]⟩,⟨.or,[1,3]⟩,⟨.or,[12,14]⟩,⟨.or,[6,11]⟩,⟨.and,[2,10]⟩,⟨.or,[8,15]⟩,⟨.or,[17,18]⟩,⟨.or,[0,19]⟩,⟨.or,[1,16]⟩,⟨.not,[21]⟩,⟨.and,[20,22]⟩,⟨.and,[13,18]⟩,⟨.or,[23,24]⟩],25⟩
theorem Uc:PEqualNP.MetaComplexity.FanInTwo Q9:=by
 intro g hg
 simp only [Q9,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124807__k14_aux
open PEqualNP.Outside.V_meta_124807__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124807__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6525897758 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6525897758 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨Q9, Uc, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Ug C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
