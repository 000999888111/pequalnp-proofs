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
namespace PEqualNP.Outside.V_meta_124711__k14_aux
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
def i8:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>i8 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,i8 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,i8 k (nu - 1) (insert z av))
def k7:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>k7 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,k7 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,k7 u (un - 1) (insert z av0) av)
def Aw (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def p0 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A e:Finset α,Aw bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def g9:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (p0 bop uop false s z s'/\g9 nu zs s') \/
   (0 < nu/\p0 bop uop true s z s'/\g9 (nu - 1) zs s')
variable {bop uop goal}
theorem y0 {k nu1 nu2:ℕ} {av:Finset α} (h:i8 bop uop goal k nu1 av) (e:nu1 <= nu2) :
  i8 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem H4 {k n nu1 nu2:ℕ} {av:Finset α} (h:i8 bop uop goal k nu1 av)
  (f:k <= n) (e:nu1 <= nu2):i8 bop uop goal n nu2 av:=by
 have h1:i8 bop uop goal k nu2 av:=y0 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem z5 {k nu:ℕ} {av1 av2:Finset α} (h:i8 bop uop goal k nu av1) (e:av1 ⊆ av2) :
  i8 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,i,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨f,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem M2 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:k7 bop uop u un av0 av1) (e:av2 ⊆ av1):k7 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,a,ha,z,hz,ih tail⟩)
theorem Z4 {u un m mn:ℕ} {av0 av:Finset α}
  (hr:k7 bop uop u un av0 av) (hb:i8 bop uop goal m mn av) :
  i8 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using y0 (z5 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem X8 {u un:ℕ} {av0 av:Finset α} (h:k7 bop uop u un av0 av) :
 k7 bop uop (u+1) un av0 av:=Or.inl h
theorem Y1 {u un:ℕ} {av0 av:Finset α} (h:k7 bop uop u un av0 av)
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
theorem Y2 {u un:ℕ} {av0 av:Finset α} (h:k7 bop uop u un av0 av)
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
theorem X6 {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:k7 bop uop u un av0 s) (hs:p0 bop uop isU s z s') :
  k7 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp);have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp);simpa using M2 (Y1 hr ha hb j hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp);simpa using M2 (Y2 hr ha hz) (Finset.insert_subset_insert z f)
theorem X7 {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:g9 bop uop goal nu1 zs s) (i:nu1 <= nu2) :
  g9 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',Or.inl ⟨f,ih e i⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,f,ih e (by omega)⟩⟩
theorem Z1 {k nu:ℕ} {av:Finset α} (h:i8 bop uop goal k nu av) :
  ∃ zs:List α,zs.length <= k/\∃ s ⊆ av,g9 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,X7 l (by omega)⟩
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
theorem X2 {nu:ℕ} {zs:List α} {s:Finset α} (h:g9 bop uop goal nu zs s) :
  i8 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,b,m,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),m,z,hz,z5 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,rfl,hz⟩;exact Or.inr (Or.inr ⟨l,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,z5 hb i⟩)
theorem m2 {nu:ℕ} {zs:List α} {s:Finset α} (h:g9 bop uop goal nu zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=ih j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [List.length_cons];omega
  . have i:z ∉ e:=fun hm=>f (Finset.mem_union_right _ hm);have ht:=ih j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem Kz (D:α->Prop) (hd:D goal)
  (j:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (i:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:g9 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
theorem La (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:g9 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem M7 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:g9 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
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
def C5 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A e:Finset ℕ,Aw bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ e/\s'=insert z e
def l4:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (C5 bop uop false ls s z s'/\l4 nu z zs s') \/
   (0 < nu/\C5 bop uop true ls s z s'/\l4 (nu - 1) z zs s')
variable {bop uop goal}
theorem m1 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l4 bop uop goal nu ls zs s) :
  g9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',Or.inr ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
theorem Lg {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l4 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l4 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,k,l,f,hs,rfl⟩,j⟩ | ⟨_,⟨A,e,k,_,f,hs,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ Finset.mem_union_right _ hm);have ht:=m2 (m1 j);rw [Finset.card_insert_of_notMem i] at ht;rcases k with ⟨a,b,m,rfl,hz⟩;have hu:=Finset.card_union_le ({a,b}:Finset ℕ) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];rw [hs] at hc;simp only [List.length_cons] at hc;omega
    exact ⟨insert z e,Or.inl ⟨⟨{a,b},e,⟨a,b,m,rfl,hz⟩,l,f,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ Finset.mem_union_right _ hm);have ht:=m2 (m1 j);rw [Finset.card_insert_of_notMem i] at ht;rcases k with ⟨a,rfl,_⟩;have hu:=Finset.card_union_le ({a}:Finset ℕ) e;rw [hs] at hc;simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
lemma Me {isU1 isU2:Bool} {s0 s1 i1:Finset ℕ} {z1 z2:ℕ}
  (h1:p0 bop uop isU1 s0 z1 s1) (h2:p0 bop uop isU2 s1 z2 i1)
  (v:¬ C5 bop uop isU2 z1 s1 z2 i1) :
  (∃ s' ⊆ s0,p0 bop uop isU1 s' z1 i1) \/
  (z2 < z1/\∃ sm,p0 bop uop isU2 s0 z2 sm/\p0 bop uop isU1 sm z1 i1):=by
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
def A4:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\A4 xs ys)
 | _,_=>False
lemma Lf (pfx:List ℕ) {xs ys:List ℕ} (h:A4 xs ys) :
  A4 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Mq:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ A4 ys xs:=by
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
def q0 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (p0 bop uop false s0 z sm/\q0 bop uop un zs sm s) \/
   (0 < un/\p0 bop uop true s0 z sm/\q0 bop uop (un - 1) zs sm s)
lemma Lq {u1 u2:ℕ} {p q:List ℕ} {s0 s1 i1:Finset ℕ}
  (h1:q0 bop uop u1 p s0 s1) (h2:q0 bop uop u2 q s1 i1) :
  q0 bop uop (u1+u2) (p++q) s0 i1:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Mf {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 i1:Finset ℕ} {z:ℕ}
  (h1:q0 bop uop un p s0 s1) (h2:p0 bop uop isU s1 z i1) :
  q0 bop uop (un+isU.toNat) (p++[z]) s0 i1:=by
 apply Lq h1
 cases isU with
 | false=>exact ⟨i1,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i1,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Ks {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:q0 bop uop u1 p s0 s1) (h2:g9 bop uop goal u2 q s1) :
  g9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Lc {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (j:s0 ⊆ av0) (h:q0 bop uop un p s0 s) :
  k7 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 i1:Finset ℕ),
   k7 bop uop u un0 av0 s1->q0 bop uop un1 p s1 i1 ->
   k7 bop uop (u+p.length) (un0+un1) av0 i1:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i1 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i1 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=X6 hr i;have res:=ih (u+1) un0 un1 sm i1 (by simpa using hr') f;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=X6 hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm i1 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma Ku:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  q0 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\q0 bop uop u_prev L s_cur s_prev/\p0 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr;simp only [List.nil_append] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨k,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr;rcases hr with ⟨sm,⟨j,e⟩ | ⟨k,j,e⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp un z1 sm s e;exact ⟨isU1,u_prev,s_prev,h,⟨sm,Or.inl ⟨j,f⟩⟩,i⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp (un - 1) z1 sm s e;exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,Or.inr ⟨Nat.zero_lt_succ _,j,by simpa using f⟩⟩,i⟩
lemma Lo {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (q:∀ zs,zs.length < t->∀ s ⊆ av0,¬ g9 bop uop goal nu_tot zs s)
  (p:∀ ys,ys.length=t->(∃ s' ⊆ av0,g9 bop uop goal nu_tot ys s')->¬ A4 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx <= nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   q0 bop uop un_pfx pfx s0 s ->
   g9 bop uop goal nu_sfx sfx s ->
   l4 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ zb;exact zb
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum f l n zb
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl <= nu_sfx ->
    p0 bop uop isU2 s z2 s_next ->
    g9 bop uop goal nu_tl sfx s_next ->
    C5 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    l4 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 i e
   have zd:C5 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Ku prev_rev.reverse un_pfx z1 s0 s (hp ▸ n)
     rcases Me zj i zm with ⟨s',hs'sub,h⟩ | ⟨zp,sm,v,u⟩
     . have zc:k7 bop uop prev_rev.reverse.length u_prev av0 s' :=
        M2 (Lc hs0 k) hs'sub
       have m:g9 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨h,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,h,by simpa using e⟩⟩
       have zh:i8 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using X2 m
       have z:i8 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        y0 (Z4 zc zh) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zk,za⟩:=Z1 z
       have zf:zs'.length < t:=by
        rw [<- f,hp] at l;simp only [List.length_append,List.length_cons,List.length_nil] at l;omega
       exact q zs' zf s_w zk za
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have o:g9 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:g9 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨u,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,u,by simpa using e⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨v,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,v,by simpa using h1⟩⟩
       have y:g9 bop uop goal nu_tot ys s0 :=
        X7 (Ks k o) (by omega)
       have x:ys.length=t:=by
        rw [<- f,hp] at l;simp only [ys,List.length_append,List.length_cons,List.length_nil] at l ⊢;omega
       have zn:A4 ys full_zs:=by
        have zq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [<- f,hp];simp
        rw [zq];exact Lf prev_rev.reverse (Or.inl zp)
       exact p ys x ⟨s0,hs0,y⟩ zn
   have hreach':q0 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Mf n i;have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using f
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have j:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' l hreach' e;rw [hlast'] at j;exact ⟨zd,j⟩
  rcases zb with ⟨s_next,⟨i,e⟩ | ⟨zl,i,e⟩⟩
  . obtain ⟨ze,r⟩:=mk_step false nu_sfx s_next (by simp) i e;exact ⟨s_next,Or.inl ⟨ze,r⟩⟩
  . obtain ⟨ze,r⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) i e;exact ⟨s_next,Or.inr ⟨zl,ze,r⟩⟩
theorem Mi {k nu:ℕ} {av0:Finset ℕ} (h:i8 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length <= k/\∃ s ⊆ av0,l4 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,q,s0,hs0,m⟩:=Z1 h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,g9 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,m⟩
 let t:=Nat.find l;have o:t <= k:=le_trans (Nat.find_min' l ⟨zs0,rfl,s0,hs0,m⟩) q;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,g9 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ g9 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min l r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,e,⟨s,hs,n⟩,i⟩ :=
  Mq t (fun xs=>∃ s ⊆ av0,g9 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ o,s,hs,?_⟩;have p:=Lo hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
theorem Pk {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Qb {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem o2 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Pk L f c h1 h2
theorem i2 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Qb L f s c h1 h2
theorem a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Pm {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem G5 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ar {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) :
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
lemma h8 (a b:ℕ):land a b=a&&&b:=rfl
lemma g5 (a b:ℕ):lor a b=a|||b:=rfl
lemma q1 (a b:ℕ):xor a b=a^^^b:=rfl
theorem c9 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b4 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma H9 (x l:ℕ):b4 x l=(x/64^l) % 64:=by
 unfold b4;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma m9 (x:ℕ):b4 x 0=x % 64:=by rw [H9];simp
lemma m8 (x l:ℕ):b4 x (l+1)=b4 (x/64) l:=by
 rw [H9,H9,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma r7 (x y l:ℕ):b4 (x&&&y) l=b4 x l&&&b4 y l:=by
 unfold b4;apply ar;intro r;simp only [ap,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma o9 (x y l:ℕ):b4 (x|||y) l=b4 x l|||b4 y l:=by
 unfold b4;apply ar;intro r;simp only [ap,aq,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma M3:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b4 x l+b4 y l < 64) ->
  x+y < 64^L/\∀ l < L,b4 (x+y) l=b4 x l+b4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64+y % 64 < 64:=by simpa [m9] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,b4 (x/64) l+b4 (y/64) l < 64:=fun l hl=>by
   simpa [m8] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [m9,m9,m9,i]
    | succ l=>rw [m8,m8,m8,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k5:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b4 y l <= b4 x l) ->
  x - y < 64^L/\∀ l < L,b4 (x - y) l=b4 x l - b4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:y % 64 <= x % 64:=by simpa [m9] using j 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b4 (y/64) l <= b4 (x/64) l:=fun l hl=>by
   simpa [m8] using j (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e
  have hge_div:y/64 <= x/64:=by
   by_contra p
   have q:x/64 < y/64:=Nat.lt_of_not_le p
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b4 b l <= b4 a l)->b <= a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha);have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb);have hhd:b % 64 <= a % 64:=by simpa [m9] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [m8] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have m:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [m9,m9,m9,i]
  | succ l=>rw [m8,m8,m8,m];exact f l (Nat.lt_of_succ_lt_succ hl)
def f9:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f9 L
def j5 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j5 K rest
lemma v7:∀ (L x:ℕ),x < 64^L ->
  (x&&&f9 L=f9 L<->∀ l < L,32 <= b4 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [f9]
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
  rw [f];unfold f9;have hm:(32+64*f9 L) % 64=32:=by omega
  have hd:(32+64*f9 L)/64=f9 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [m9];exact h0
    | succ l=>rw [m8];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [m9] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [m8] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma G8 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K <= 30) (i:∀ p ∈ lanes,1 <= p.2/\p.2 <= 19+K) :
  j5 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b4 (j5 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j5],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j5;refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [m9];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [m8];have h:((32+K - p.2)+64*j5 K e)/64=j5 K e:=by omega
     rw [h];simpa [List.getD_cons_succ] using f l (Nat.lt_of_succ_lt_succ hl)
lemma q6 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma P3 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma I1 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Mv {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Lx {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Mh {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Mw {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Nb {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q3 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def l7:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*l7 n
lemma Z3 (L:ℕ):l7 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold l7;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma G3 (L l:ℕ) (hl:l < L):b4 (l7 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold l7
  cases l with
  | zero=>rw [m9];omega
  | succ l =>
   rw [m8];have e:(1+64*l7 L)/64=l7 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Kt (L:ℕ):f9 L=32*l7 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f9 l7;rw [ih];omega
lemma Lz (L:ℕ):shiftRight (f9 L) 5=l7 L:=by
 change (f9 L)>>>5=l7 L;rw [Nat.shiftRight_eq_div_pow,Kt];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma H6 (x y l:ℕ):b4 (x^^^y) l=b4 x l^^^b4 y l:=by
 unfold b4;apply ar;intro r;simp only [ap,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Ac {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Y5:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b4 x l=b4 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64=y % 64:=by simpa [m9] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [m8] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Nc {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Nk {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma N5 (a b:ℕ):a <= a|||b:=by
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
lemma N2 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply ar;intro r;simp only [aq,ap]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact N5 (a&&&b) a
lemma Y6 (a b:ℕ):a&&&b <= b:=by
 rw [Nat.and_comm];exact N2 b a
end BitPacked
section MaskOps
def d9 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f1 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i5 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Ao (M a b:ℕ):d9 M a b=d9 M b a:=by
 simp [d9,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma p9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply ar;intro r;simp only [ap]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma q4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply ar;intro r;simp only [ap,aq]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma C6 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [ap,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma w3 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [ap,aq] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Y3 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:i5 M' av (a&&&M')) (hb:i5 M' av (b&&&M'))
  (hz:z ∈ d9 M a b) :
  i5 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ d9 M' a' b'):=by
 simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [p9] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,p9];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | e
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [q4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,w3 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [hb1,w3 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Y4 {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:i5 M' av (a&&&M')) (hz:z ∈ f1 M a) :
  i5 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f1 M' a'):=by
 simp only [f1,Finset.mem_filter,Finset.mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;rw [C6 e];rcases ha with ha0 | ha1 | f
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def e9 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma q8 (M' w:ℕ):e9 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold e9;simp
theorem X1 {M M' target:ℕ} (za:M'&&&M=M')
  (ze:target&&&M'≠0) (zd:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   g9 (d9 M) (f1 M) target nu zs s ->
   (∀ w ∈ s,i5 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>e9 M' w=true)).card <= zs.length /\
    i8 (d9 M') (f1 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z1 o;change s={target} at z1;subst z1
  have zg:e9 M' target=false:=by
   cases h:e9 M' target
   . rfl
   . rcases (q8 M' target).mp h with h0 | h1
     . exact absurd h0 ze
     . exact absurd h1 zd
  have zh:({target}:Finset ℕ).filter (fun w=>e9 M' w=true)=∅:=by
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
    have f:∀ w ∈ e,i5 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ Finset.mem_union_right _ hw)
    have r:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have z2:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have l:=o a r;have q:=o b z2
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
     . rw [Finset.card_insert_of_notMem (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    have t:e9 M' a=true->e9 M' b=true->e9 M' z=true:=by
     intro k n;rw [q8] at k n ⊢;simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
     . rw [p9];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [q4];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:e9 M' a=true\/e9 M' b=true\/e9 M' z=true
    . have j:i5 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (q8 M' a).mp k with h0 | h1
         . simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [p9,h0];left;simp
           . rw [q4,h0,Nat.zero_or];exact q
         . simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [p9,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact q
           . rw [q4,h1,Nat.or_comm,w3 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (q8 M' b).mp n with h0 | h1
         . simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [p9,h0];left;simp
           . rw [q4,h0,Nat.or_zero];exact l
         . simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [p9,h1,Nat.and_assoc,Nat.and_self];exact l
           . rw [q4,h1,w3 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (q8 M' z).mp z0 with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,i5 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z e) av v hinv';refine ⟨m',?_,hb'⟩;simp only [List.length_cons]
      cases k:e9 M' a <;> cases n:e9 M' b
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . have z0:=t k n;simp only [k,n,z0,↓reduceIte] at i hcard_s';omega
    . push Not at u
      obtain ⟨k,n,z0⟩:=u;have hfa':e9 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':e9 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':e9 M' z=false:=Bool.eq_false_iff.mpr z0;simp only [hfa',hfb',hfz',ac,↓reduceIte,Nat.add_zero] at i hcard_s';rcases Y3 av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z e,i5 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z e,i5 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have f:∀ w ∈ e,i5 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ Finset.mem_union_right _ hw)
    have r:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp);have l:=o a r;have zc:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have p:e9 M' z=e9 M' a:=by
     rw [zc,Bool.eq_iff_iff,q8,q8,C6 za];constructor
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
     . rw [Finset.card_insert_of_notMem (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:e9 M' a=true
    . have j:i5 M' av (z&&&M'):=by
       rcases (q8 M' z).mp (p ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,i5 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,y0 hb' (by omega)⟩
    . rcases Y4 za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,i5 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [List.length_cons];omega,y0 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z e,i5 M' (insert (z&&&M') av) (w&&&M'):=by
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
def t4:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*t4 l
theorem O6 (l:List Bool) (i:ℕ):(t4 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [t4]
 | cons b l ih =>
  cases i with
  | zero=>simp only [t4,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only [t4];cases b
   . simp
   . simp;omega
lemma J2 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ah,beq_iff_eq];apply ar;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ag,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def p8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def p7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma Sy (pairs:List (ℕ×ℕ)) (w:ℕ):p8 pairs w=t4 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (p8 tl w))) (Nat.mul 2 (p8 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [J2,ih,List.map_cons,t4];cases w.testBit pq.1 <;> simp
lemma Sx (pairs:List (ℕ×ℕ)) (w:ℕ):p7 pairs w=t4 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (p7 tl w))) (Nat.mul 2 (p7 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [J2,ih,List.map_cons,t4];cases w.testBit pq.2 <;> simp
lemma Aa {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma o7 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Sy,O6,Aa]
lemma o6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Sx,O6,Aa]
lemma Qi (pairs:List (ℕ×ℕ)) (a b:ℕ):p8 pairs (a&&&b)=p8 pairs a&&&p8 pairs b:=by
 apply ar;intro r;rw [ap,o7,o7,o7]
 split_ifs <;> simp
lemma Rc (pairs:List (ℕ×ℕ)) (a b:ℕ):p8 pairs (a|||b)=p8 pairs a|||p8 pairs b:=by
 apply ar;intro r;rw [aq,o7,o7,o7]
 split_ifs <;> simp
lemma Qg (pairs:List (ℕ×ℕ)) (a b:ℕ):p7 pairs (a&&&b)=p7 pairs a&&&p7 pairs b:=by
 apply ar;intro r;rw [ap,o6,o6,o6]
 split_ifs <;> simp
lemma Qo (pairs:List (ℕ×ℕ)) (a b:ℕ):p7 pairs (a|||b)=p7 pairs a|||p7 pairs b:=by
 apply ar;intro r;rw [aq,o6,o6,o6]
 split_ifs <;> simp
lemma Qj {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  p8 pairs (M^^^a)=(2^pairs.length - 1)^^^p8 pairs a:=by
 apply ar;intro r;rw [Nat.testBit_xor,au,o7,o7]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Qh {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  p7 pairs (M^^^a)=(2^pairs.length - 1)^^^p7 pairs a:=by
 apply ar;intro r;rw [Nat.testBit_xor,au,o6,o6]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def C9 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def O8 (pq:ℕ×ℕ):Bool :=
 beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def r3 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>O8 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!O8 (p,q)).map fun q=>(p,q))
lemma N1 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ r3 M target cells<->pq ∈ C9 M target cells:=by
 simp only [r3,C9,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:O8 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma O1 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ r3 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [N1] at e;simp only [C9,List.mem_flatMap,List.mem_map,List.mem_filter,af,Bool.not_eq_true'] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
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
structure i0 where
 ls:ℕ
 pz:ℕ
 ws:List F
 deriving DecidableEq
inductive l5 where
 | nil:l5
 | cons:F->ℕ->l5->l5
inductive d4 where
 | nil:d4
 | cons:F->ℕ->ℕ->d4->d4
section FastEval
def d5 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def G2 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem a1 (n:ℕ) (f:ℕ->Bool):d5 n f=f n:=rfl
theorem x4 {α:Type} (n:ℕ) (f:ℕ->α):G2 n f=f n:=rfl
def b7 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem c6 (x y:Bool):b7 x y=(x||y):=by cases x <;> rfl
lemma f5 {c t:Bool} (h:Bool.rec (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g4 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def g6 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
    true (beq b ls))
   true (beq a ls))
  true (beq ls 0)
def x3 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
   true (beq a ls))
  true (beq ls 0)
theorem Qk (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):g6 ls a b s=true:=by
 unfold g6;simp only [c9];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Pw (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):x3 ls a s=true:=by
 unfold x3;simp only [c9];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m4 (ls a b s:ℕ):g6 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold g6;simp only [c9]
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
def d7 (d:Bool) (w:F):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b5 (d:Bool) (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (d7 d w) ih) ws
theorem x0 (d:Bool):b5 d []=0:=rfl
theorem l8 (d:Bool) (w:F) (ws:List F):b5 d (w::ws)=(d7 d w)|||b5 d ws:=rfl
theorem w4 (d:Bool) (l1 l2:List F):b5 d (l1++l2)=b5 d l1|||b5 d l2:=by
 induction l1 with
 | nil=>simp [x0]
 | cons x xs ih=>simp [l8,ih,Nat.or_assoc]
theorem N7 (d:Bool) (l:List F):b5 d l.reverse=b5 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,w4,ih,l8,l8,x0,Nat.or_zero,Nat.or_comm]
theorem k6 (d:Bool) (ws:List F) (r:ℕ) :
  (b5 d ws).testBit r=ws.any (fun w=>(d7 d w).testBit r):=by
 induction ws with
 | nil=>simp [x0]
 | cons w ws ih=>simp [l8,ih]
def a8 (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a5 (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def A8 (d:Bool):List F->List ℕ
 | []=>[]
 | _::tl =>
  let e:=A8 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i1::_=>lor (d7 d w2) i1::e
  | _,[]=>[0]
theorem Oa (d:Bool):∀ ws:List F,
  A8 d ws=match ws with | []=>[] | _::tl=>b5 d tl::A8 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold A8
   simp only [ih];rfl
theorem l3 (ws:List F):a8 ws=b5 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a8 ws)=lor w.s0 (b5 false ws);rw [ih]
theorem j6 (ws:List F):a5 ws=b5 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a5 ws)=lor w.s1 (b5 true ws);rw [ih]
def p6:List F->l5
 | []=>.nil
 | w::tl=>.cons w (a8 tl) (p6 tl)
def d8:List F->d4
 | []=>.nil
 | w::tl=>.cons w (a5 tl) (a8 tl) (d8 tl)
noncomputable def A3 (l:l5):List F :=
 l5.rec (motive:=fun _=>List F) [] (fun w _ _ ih=>w::ih) l
noncomputable def e8 (l:d4):List F :=
 d4.rec (motive:=fun _=>List F) [] (fun w _ _ _ ih=>w::ih) l
theorem N0 (ws:List F):A3 (p6 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::A3 (p6 tl)=w::tl;rw [ih]
theorem i3 (ws:List F):e8 (d8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::e8 (d8 tl)=w::tl;rw [ih]
def I9 (ws:List F) (k:ℕ->d4->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->ℕ->d4->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=lor w.s0 suf0;
    let nsuf1:=lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem Aq (ws:List F) (k:ℕ->d4->Bool) :
  I9 ws k=k (a8 ws) (d8 ws):=by
 have go:∀ (l:List F) (k2:ℕ->ℕ->d4->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d4->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let nsuf0:=lor w.s0 suf0;
      let nsuf1:=lor w.s1 suf1;
       k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
    l k2=k2 (a8 l) (a5 l) (d8 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [a1];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def I8 (ws:List F) (k:ℕ->l5->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->l5->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem I3 (ws:List F):∀ k,I8 ws k=k (a8 ws) (p6 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change I8 tl _=_;rw [ih];simp only [a1];rfl
def f3:List F->ℕ
 | []=>0
 | w::tl=>w.s1|||f3 tl
def f6:List F->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f3 tl)|||f6 tl
lemma H5 (l1 l2:List F):f3 (l1++l2)=f3 l1|||f3 l2:=by
 induction l1 with
 | nil=>simp [f3]
 | cons w tl ih=>simp [f3,ih,Nat.or_assoc]
lemma O5 (l1 l2:List F):f6 (l1++l2)=(f3 l1&&&f3 l2)|||f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp [f3,f6]
 | cons w tl ih =>
  simp only [List.cons_append,f6,f3,H5,ih];apply ar;intro r;simp only [aq,ap]
  cases w.s1.testBit r <;> cases (f3 tl).testBit r <;> cases (f3 l2).testBit r <;> cases (f6 tl).testBit r <;> cases (f6 l2).testBit r <;> rfl
lemma O2 (l:List F):f3 l.reverse=f3 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,H5,ih];simp [f3,Nat.or_comm]
lemma Ai (l:List F):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,O5,O2,ih];simp only [f3,f6,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Aj (ws:List F) (r:ℕ) :
  (f3 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f3]
 | cons w tl ih=>simp [f3,ih]
lemma G6 (ws:List F) (r:ℕ) :
  (f6 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f6,aq,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases List.mem_cons.mp f with rfl | hw1' <;> rcases List.mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f3 tl).testBit r=true:=by
     rw [Aj,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f3 tl).testBit r=true:=by
     rw [Aj,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def u8 (ws:List F) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma y1 (ws:List F):∀ s d k,
  u8 ws s d k=k (s|||f3 ws) (d|||(s&&&f3 ws)|||f6 ws):=by
 induction ws with
 | nil=>intro s d k;simp [u8,f3,f6]
 | cons w tl ih =>
  intro s d k;change u8 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f3,g5,Nat.or_assoc]
  . simp only [f3,f6,g5,h8];apply ar;intro r;simp only [aq,ap]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f3 tl).testBit r <;> cases (f6 tl).testBit r <;> rfl
noncomputable def O7 (ws:d4) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 d4.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma Ah (ws:d4):∀ s d k,O7 ws s d k=u8 (e8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def A6 (once:ℕ) (w:F):Bool :=
 beq (land once w.s0) 0||beq (land once w.a0) 0
def v0 (once:ℕ) (w:F):ℕ :=
 if beq (land once w.s0) 0 then
  (if beq (land once w.a0) 0 then w.s1 else w.a0)
 else w.s0
def l9 (once:ℕ):List F->ℕ
 | []=>0
 | w::tl=>v0 once w|||l9 once tl
lemma N3 (once:ℕ) (l1 l2:List F) :
  l9 once (l1++l2)=l9 once l1|||l9 once l2:=by
 induction l1 with
 | nil=>simp [l9]
 | cons w tl ih=>simp [l9,ih,Nat.or_assoc]
lemma Z0 (once:ℕ) (l:List F):l9 once l.reverse=l9 once l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,N3,ih];simp [l9,Nat.or_comm]
lemma Ml (once:ℕ) (ws:List F) (r:ℕ) :
  (l9 once ws).testBit r=ws.any (fun w=>(v0 once w).testBit r):=by
 induction ws with
 | nil=>simp [l9]
 | cons w tl ih=>simp [l9,ih]
def p4 (once:ℕ) (ws:List F) (cov:ℕ) (k:ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma O3 (once:ℕ) (ws:List F):∀ cov k,
  p4 once ws cov k=(ws.all (A6 once)&&k (cov|||l9 once ws)):=by
 induction ws with
 | nil=>intro cov k;simp [p4,l9]
 | cons w tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (p4 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (p4 once tl (lor cov w.a0) k) (p4 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [c9,ih,List.all_cons,A6,v0,l9,g5,Nat.or_assoc]
  cases beq (land once w.s0) 0 <;> cases beq (land once w.a0) 0 <;> simp
noncomputable def w9 (once:ℕ) (ws:d4) (cov:ℕ) (k:ℕ->Bool):Bool :=
 d4.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma Ag (once:ℕ) (ws:d4):∀ cov k,w9 once ws cov k=p4 once (e8 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (w9 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (w9 once tl (lor cov w.a0) k) (w9 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [ih];rfl
def p5 (m60:ℕ) (ws:List F):Bool :=
 u8 ws 0 0 fun _ d =>
  let once:=xor m60 d;
   p4 once ws 0 fun cov=>beq cov m60
lemma O4 (m60:ℕ) (ws:List F) :
  p5 m60 ws=(ws.all (A6 (m60^^^f6 ws))&&beq (l9 (m60^^^f6 ws) ws) m60):=by
 unfold p5;rw [y1,O3];simp [q1]
noncomputable def z4 (m60 zs0 zs1 za0:ℕ) (e:F) (h i:List F) (f:d4):Bool :=
 u8 h (lor zs1 e.s1) (land zs1 e.s1) fun s1 d1 =>
 u8 i s1 d1 fun i1 d2 =>
 O7 f i1 d2 fun _ d3 =>
 let once:=xor m60 d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (p4 once h (lor cov0 e.s0) fun c1 =>
      p4 once i c1 fun c2 =>
      w9 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (Bool.rec (motive:=fun _=>Bool)
     (p4 once h (lor cov0 e.a0) fun c1 =>
      p4 once i c1 fun c2 =>
      w9 once f c2 fun c3=>beq c3 m60)
     (p4 once h (lor cov0 e.s1) fun c1 =>
      p4 once i c1 fun c2 =>
      w9 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
   (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
   (beq (land once zs0) 0)
noncomputable def H1 (m60 zs0 zs1 za0:ℕ) (f h:List F) (e:d4):Bool :=
 u8 f zs1 0 fun s1 d1 =>
 u8 h s1 d1 fun i1 d2 =>
 O7 e i1 d2 fun _ d3 =>
  let once:=xor m60 d3;
   let go (cov0:ℕ):Bool :=
    p4 once f cov0 fun c1 =>
    p4 once h c1 fun c2 =>
    w9 once e c2 fun c3=>beq c3 m60
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
    (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
    (beq (land once zs0) 0)
def t7 (m60 e zs0 za0 ks0 ka0:ℕ):Bool :=
 let L4:=lor e zs0;
  b7 (beq (lor L4 ks0) m60)
  (b7 (beq (lor L4 ka0) m60)
   (let o1:=lor e za0;
    b7 (beq (lor o1 ks0) m60)
      (beq (lor o1 ka0) m60)))
def g1 (f h e:List F):List F:=f.reverse++(h.reverse++e)
lemma v6 (m60:ℕ) (nw e:F) (h i:List F) (f:d4) :
  z4 m60 nw.s0 nw.s1 nw.a0 e h i f =
   p5 m60 (nw::e::g1 h i (e8 f)):=by
 unfold z4;rw [y1,y1,Ah,y1,O4]
 have j :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f3 h)|||f6 h) |||
    ((lor nw.s1 e.s1|||f3 h)&&&f3 i)|||f6 i) |||
    (((lor nw.s1 e.s1|||f3 h)|||f3 i)&&&f3 (e8 f))|||f6 (e8 f))) =
   f6 (nw::e::g1 h i (e8 f)):=by
  simp only [g1,f6,f3,O5,H5,Ai,O2,h8,g5];apply ar;intro r;simp only [aq,ap]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f3 h).testBit r <;>
  cases (f6 h).testBit r <;> cases (f3 i).testBit r <;> cases (f6 i).testBit r <;>
  cases (f3 (e8 f)).testBit r <;> cases (f6 (e8 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f6 (nw::e::g1 h i (e8 f)) from congrArg (m60^^^·) j]
 set once:=m60^^^f6 (nw::e::g1 h i (e8 f))
 simp only [c9,Ag,O3,g1,List.all_cons,List.all_append,List.all_reverse,
  A6,v0,l9,N3,Z0,g5,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [Nat.or_assoc]
lemma G7 (m60:ℕ) (nw:F) (f h:List F) (e:d4) :
  H1 m60 nw.s0 nw.s1 nw.a0 f h e =
   p5 m60 (nw::g1 f h (e8 e)):=by
 unfold H1;rw [y1,y1,Ah,y1,O4]
 have i :
   ((((0|||(nw.s1&&&f3 f)|||f6 f) |||
    ((nw.s1|||f3 f)&&&f3 h)|||f6 h) |||
    (((nw.s1|||f3 f)|||f3 h)&&&f3 (e8 e))|||f6 (e8 e))) =
   f6 (nw::g1 f h (e8 e)):=by
  simp only [g1,f6,f3,O5,H5,Ai,O2,h8,g5];apply ar;intro r;simp only [aq,ap,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f3 f).testBit r <;> cases (f6 f).testBit r <;>
  cases (f3 h).testBit r <;> cases (f6 h).testBit r <;>
  cases (f3 (e8 e)).testBit r <;> cases (f6 (e8 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f6 (nw::g1 f h (e8 e)) from congrArg (m60^^^·) i]
 set once:=m60^^^f6 (nw::g1 f h (e8 e))
 simp only [c9,Ag,O3,g1,List.all_cons,List.all_append,List.all_reverse,
  A6,v0,l9,N3,Z0,g5,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
def y6 (z:ℕ) (ws:List F):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (beq z x.tt))
  ws
theorem Rd (z:ℕ) (ws:List F):y6 z ws=(ws.map F.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (y6 z xs) true (beq z x.tt)=_;rw [c9,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def q5 (e z:ℕ) (ws:List F):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (y6 z ws))
   false (beq z e))
  false (beq z 0)
def j0 (z:ℕ) (ws:List F):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (y6 z ws))
  false (beq z 0)
def j1 (e z:ℕ) (ws:List F):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (y6 z ws))
  false (beq z e)
theorem Ab {e z:ℕ} {ws:List F} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map F.tt) :
  q5 e z ws=true:=by
 unfold q5;simp only [c9,Rd]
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
theorem Ld {e z:ℕ} {ws:List F} (h:q5 e z ws=true) :
  j0 z ws=true:=by
 unfold q5 at h;unfold j0;simp only [c9] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:y6 z ws <;> simp_all
theorem Lk {e z:ℕ} {ws:List F} (h:q5 e z ws=true) :
  j1 e z ws=true:=by
 unfold q5 at h;unfold j1;simp only [c9] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:y6 z ws <;> simp_all
def d0 (xs acc:List F) (k:List F->Bool):Bool :=
 List.rec (motive:=fun _=>List F->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem i9 (xs:List F):∀ acc k,d0 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change d0 xs (x::acc) k=_;rw [ih];simp
def r0 (target:ℕ) (ws:List F):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Am (target:ℕ) (ws:List F):r0 target ws=(ws.map F.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [r0];rfl
  | cons _ _=>simp [r0]
def r4 (nb:Bool) (target e:ℕ) (ws:List F):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (b7 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (b7 (beq (land a.tt b.tt) target) (beq (lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def v2 (nb:Bool) (f target e:ℕ) (ws:List F):Bool :=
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
theorem t1 (ws:List F):f8 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change f8 _+1=_+1;rw [ih]
def g2 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:F) (k:F->Bool):Bool :=
 let x:=lor a.a b.a;
 let y:=land a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def g3 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:F) (k:F->Bool):Bool :=
 let x:=land a.a b.a;
 let y:=lor a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def y3 (k m60 e i ls pz:ℕ) (allowKeep:Bool) (h:ℕ->ℕ->List F->Bool) (ws:List F) :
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
           (let baseZ0:=lor (lor (a8 f) (a8 j)) a.a0;
            let zlo:=xor m60 a.lo;
            let zhi:=xor m60 a.hi;
             d0 f j fun r =>
              let nw:F:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              b7
               (Bool.rec (motive:=fun _=>Bool) false (h tt pz0 (nw::r)) (beq baseZ0 m60))
               (Bool.rec (motive:=fun _=>Bool) false
                (let pza:=Nat.sub pz0 a.c;
                 Bool.rec (motive:=fun _=>Bool) false
                  (Bool.rec (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (beq (lor baseZ0 a.s0) m60))
                  (beq (land pza e) e))
                allowKeep))
           (q5 k tt ws))
          (beq (land pz0 e) e))
        (x3 ls a.tt tt))
      (beq (lor i a.s1) m60))
     (ih (a::f)))
   rem f
noncomputable def C4 (m60 f e pz:ℕ) (i:ℕ->ℕ->List F->Bool) (ws:List F)
  (a b:F) (pm0 suf0:ℕ) (j k:List F) (h:l5) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=land a.lo b.lo;
    let zhi:=land a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d0 k (A3 h) fun m=>d0 j m fun r=>i tt pz0 (nw::r))
       (j0 tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def C7 (j m60 f e pz:ℕ) (i:ℕ->ℕ->List F->Bool) (ws:List F)
  (a b:F) (pm0 suf0:ℕ) (k l:List F) (h:l5) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
  Bool.rec (motive:=fun _=>Bool) false
   (let zlo:=lor a.lo b.lo;
    let zhi:=lor a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     Bool.rec (motive:=fun _=>Bool) false
      (Bool.rec (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g3 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d0 l (A3 h) fun m=>d0 k m fun r=>i tt pz0 (nw::r))
       (j1 j tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def C8 (m m60 h e ls pz:ℕ) (j:ℕ->ℕ->List F->Bool) (ws:List F)
  (rem:l5) (f:List F) (pre0:ℕ):Bool :=
 l5.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
  (fun a _ l ih f pre0 =>
   b7
    (l5.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 i ih2 k pm0 =>
      b7 (let tt:=land a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (C4 m60 h e pz j ws a b pm0 suf0 f k i tt) (g6 ls a.tt b.tt tt))
      (b7 (let tt:=lor a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (C7 m m60 h e pz j ws a b pm0 suf0 f k i tt) (g6 ls a.tt b.tt tt))
       (ih2 (b::k) (lor pm0 b.s0))))
     l [] pre0)
    (ih (a::f) (lor pre0 a.s0)))
  rem f pre0
noncomputable def z9 (q m60 e f j sz pz:ℕ) (i:ℕ->ℕ->List F->Bool) (ws:List F)
  (n:Bool) (a b:F) (pm0 suf0:ℕ) (o p:List F) (l:l5) (tt pz0 zlo zhi:ℕ):Bool :=
 let zs1:=xor zlo zhi;
 let zs0:=land zlo zs1;
 let h:=lor (lor pm0 suf0) zs0;
  let mkC (k:F->List F->Bool):Bool :=
   Bool.rec (motive:=fun _=>Bool) false
    (let za0:=xor zs1 zs0;
     Bool.rec (motive:=fun _=>Bool)
      (g2 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d0 p (A3 l) fun m=>d0 o m fun r=>k nw r)
      (g3 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d0 p (A3 l) fun m=>d0 o m fun r=>k nw r)
      n)
    (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 q tt ws) n)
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
noncomputable def H7 (l m60 e f h sz ls pz:ℕ) (k:ℕ->ℕ->List F->Bool) (ws:List F)
  (rem:l5) (i:List F) (pre0:ℕ):Bool :=
 l5.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
  (fun a _ n ih i pre0 =>
   b7
    (l5.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 j ih2 m pm0 =>
      b7
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
            z9 l m60 e f h sz pz k ws false a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g6 ls a.tt b.tt tt))
      (b7
       (let tt:=lor a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
            z9 l m60 e f h sz pz k ws true a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g6 ls a.tt b.tt tt))
       (ih2 (b::m) (lor pm0 b.s0))))
     n [] pre0)
    (ih (a::i) (lor pre0 a.s0)))
  rem i pre0
noncomputable def y2 (ls:ℕ)
  (j k:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d4->ℕ->Bool)
  (l2:d4):Bool :=
 let inFree (a:F) (e:List F) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b7 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
    (b7 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:F) (e:List F) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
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
 let inGt (a:F) (e:List F) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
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
 let inLtNE (a:F) (e:List F) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b7
     (let tt:=lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:F) (e:List F) (rem:d4) (pre1 pre0:ℕ):Bool :=
  d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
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
  (d4.rec (motive:=fun _=>Bool) false
   (fun a _ _ i _ =>
    Bool.rec (motive:=fun _=>Bool)
     (d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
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
      (d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ l ih e pre1 pre0 =>
        b7
         (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 e l pre1 pre0) (inLtNE a2 e l pre1 pre0) (ble a2.tt ls))
         (ih (a2::e) (lor pre1 a2.s1) (lor pre0 a2.s0)))
       i [a] a.s1 a.s0))
     (beq a.tt ls))
   l2)
  (d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ i ih e pre1 pre0 =>
    b7 (inFree a e i pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def E0 (q m60 h e p ls pz:ℕ) (k:ℕ->ℕ->List F->Bool) (ws:List F) (l2:d4):Bool :=
 let bOneG (l:Bool) (a b:F) (pm1 suf1:ℕ) (i j:List F) (f:d4) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let n:=lor pm1 suf1;
  let o:=lor n zs1;
   b7
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (let zs0:=land zlo zs1;
       let za0:=xor zs1 zs0;
        Bool.rec (motive:=fun _=>Bool)
         (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d0 j (e8 f) fun m=>d0 i m fun r=>k tt pz0 (nw::r))
         (g3 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d0 j (e8 f) fun m=>d0 i m fun r=>k tt pz0 (nw::r))
         l)
      (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 q tt ws) l))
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
             (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d0 j (e8 f) fun m=>d0 i m fun r=>k tt pza (nw::a::r))
             (g3 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d0 j (e8 f) fun m=>d0 i m fun r=>k tt pza (nw::a::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 q tt ws) l))
           (z4 m60 zs0 zs1 za0 a i j f))
          (t7 m60 n zs0 za0 a.s0 a.a0))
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
             (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d0 j (e8 f) fun m=>d0 i m fun r=>k tt pzb (nw::b::r))
             (g3 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d0 j (e8 f) fun m=>d0 i m fun r=>k tt pzb (nw::b::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 q tt ws) l))
           (z4 m60 zs0 zs1 za0 b i j f))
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
            (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d0 j (e8 f) fun m=>d0 i m fun r=>k tt pzab (nw::a::b::r))
            (g3 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d0 j (e8 f) fun m=>d0 i m fun r=>k tt pzab (nw::a::b::r))
            l)
          (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 q tt ws) l))
         (beq (land pzab h) h))
       (beq (lor p zs0) m60))
     (beq (lor p zs1) m60))))
 let s (a b:F) (pm1 suf1 _ _:ℕ) (i j:List F) (f:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;
     let zhi:=land a.hi b.hi;
      bOneG false a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let t (a b:F) (pm1 suf1 _ _:ℕ) (i j:List F) (f:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;
     let zhi:=lor a.hi b.hi;
      bOneG true a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 y2 ls s t l2
noncomputable def D9 (o m60 h e ls pz:ℕ) (k:ℕ->ℕ->List F->Bool) (ws:List F) (l2:d4):Bool :=
 let bOneG (l:Bool) (a b:F) (pm1 suf1 pm0 suf0:ℕ) (i j:List F) (f:d4) (tt pz0 zlo zhi:ℕ):Bool :=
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
           (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d0 j (e8 f) fun m=>d0 i m fun r=>k tt pz0 (nw::r))
           (g3 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d0 j (e8 f) fun m=>d0 i m fun r=>k tt pz0 (nw::r))
           l)
          (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 o tt ws) l))
         (H1 m60 zs0 zs1 za0 i j f))
        (b7 (beq (lor n zs0) m60) (beq (lor n za0) m60)))
      (beq (lor n zs1) m60))
   (b7
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d0 j (e8 f) fun m=>d0 i m fun r=>k tt pza (nw::a::r))
          (g3 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d0 j (e8 f) fun m=>d0 i m fun r=>k tt pza (nw::a::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 o tt ws) l))
       (beq (land pza h) h))
     (beq (lor base0 a.s0) m60))
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g2 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d0 j (e8 f) fun m=>d0 i m fun r=>k tt pzb (nw::b::r))
          (g3 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d0 j (e8 f) fun m=>d0 i m fun r=>k tt pzb (nw::b::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 o tt ws) l))
       (beq (land pzb h) h))
     (beq (lor base0 b.s0) m60)))
 let p (a b:F) (pm1 suf1 pm0 suf0:ℕ) (i j:List F) (f:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let q (a b:F) (pm1 suf1 pm0 suf0:ℕ) (i j:List F) (f:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 y2 ls p q l2
noncomputable def E1 (s m60 e h ls pz:ℕ) (chkS4:Bool) (i:ℕ->ℕ->List F->Bool) (ws:List F) (l2:d4):Bool :=
 let bOneG (o:Bool) (a b:F) (pm1 suf1:ℕ) (l n:List F) (f:d4) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let j:=lor (lor pm1 suf1) zs1;
   let mkC (k:F->List F->Bool):Bool :=
    Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool)
        (g2 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d0 n (e8 f) fun m=>d0 l m fun r=>k nw r)
        (g3 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d0 n (e8 f) fun m=>d0 l m fun r=>k nw r)
        o)
     (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 s tt ws) o)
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
        (Bool.rec (motive:=fun _=>Bool) false (i tt pzab (nw::a::b::r)) (p5 m60 (nw::a::b::r)))
        chkS4)
      (beq (land pzab e) e))))
 let p (a b:F) (pm1 suf1 _ _:ℕ) (l n:List F) (f:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let q (a b:F) (pm1 suf1 _ _:ℕ) (l n:List F) (f:d4) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 y2 ls p q l2
noncomputable def I0 (k target m60 i f nk:ℕ)
  (h:ℕ->ℕ->List F->Bool) (ls pz:ℕ) (ws:List F):Bool :=
 let sz:=f8 ws;
  let e:=Nat.succ nk;
   b7 (r0 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (I8 ws fun j l0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool)
        (H7 k m60 i f e sz ls pz h ws l0 [] 0)
        (C8 k m60 i f ls pz h ws l0 [] 0)
        (beq sz (Nat.succ e)))
       (beq j m60))
     (ble sz (Nat.succ e)))
noncomputable def I4 (j target m60 i h nk:ℕ)
  (k next1:ℕ->ℕ->List F->Bool) (ls pz:ℕ) (ws:List F):Bool :=
 let sz:=f8 ws;
  let f:=Nat.succ nk;
   b7 (r0 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (I9 ws fun e l2 =>
         b7 (E1 j m60 i h ls pz (beq (Nat.succ (Nat.succ sz)) f) next1 ws l2)
           (y3 j m60 i e ls pz true k ws ws []))
        (I9 ws fun e l2 =>
         b7 (E0 j m60 i h e ls pz next1 ws l2)
           (y3 j m60 i e ls pz true k ws ws []))
        (beq (Nat.succ sz) f))
       (I9 ws fun e l2 =>
        b7 (D9 j m60 i h ls pz next1 ws l2)
          (y3 j m60 i e ls pz false k ws ws []))
       (beq sz f))
      (I8 ws fun e l0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (C8 j m60 i h ls pz k ws l0 [] 0)
        (beq e m60))
      (beq sz (Nat.succ f)))
     (ble sz (Nat.succ f)))
noncomputable def r9 (i target f m60 h:ℕ) :
  ℕ->(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool) :=
 let e:=shiftRight h 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool))
   (fun _ _ ws=>r0 target ws,fun _ _ ws=>r0 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool))
     (fun _ _ ws=>r4 false target f ws,fun _ _ ws=>r4 true target f ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool))
       (fun _ _ ws=>v2 false i target f ws,fun _ _ ws=>v2 true i target f ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool))
         (fun ih0 ih1 =>
          (I0 i target m60 h e (Nat.succ (Nat.succ k2)) ih0,
           I4 i target m60 h e (Nat.succ (Nat.succ k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i4 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List F):Bool :=
 if nb then (r9 h target e m60 f k).2 ls pz ws
 else (r9 h target e m60 f k).1 ls pz ws
theorem G9 (f target h m60 e k:ℕ) :
  r9 f target h m60 e (k+3) =
   (I0 f target m60 e (shiftRight e 5) (k+2)
    (r9 f target h m60 e (k+2)).1,
    I4 f target m60 e (shiftRight e 5) (k+2)
    (r9 f target h m60 e (k+2)).1
    (r9 f target h m60 e (k+2)).2):=by
 rfl
def x2 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List F):List i0 :=
 if chkT then (if beq (b5 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if p5 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def i6 (l m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List F)
  (a b:F) (sa sb pmCut:ℕ) (r k:List F) (h:Bool):List i0 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !g6 ls a.tt b.tt tt then [] else
 let pz0:=if h then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then j1 l tt ws else j0 tt ws) then [] else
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
 let other:=lor pmCut (b5 d k)
 let i:=lor other (if d then zs1 else zs0)
 (if ble (Nat.sub sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other zs0) m60||beq (lor other za0) m60))
  then x2 m60 false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (Nat.succ sz) e)||t7 m60 other zs0 za0 a.s0 a.a0)
  then x2 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (Nat.succ sz) e)||t7 m60 other zs0 za0 b.s0 b.a0)
  then x2 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if ble (Nat.succ sz) e&&beq (land pzab f) f
  then x2 m60 (d&&beq (Nat.succ sz) e) (d&&beq (Nat.succ (Nat.succ sz)) e) tt pzab (nw::a::b::r) else [])
def i7 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List F) (a:F) (sa:ℕ) (j:List F) :
  List F->List F->ℕ->List i0
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=d7 d b
  let r:=g1 j k h
  i6 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  i6 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  i7 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def g8 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List F):List F->List F->ℕ->List i0
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=d7 d a
  i7 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  g8 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def z8 (i m60 e:ℕ) (f sz ls pz:ℕ) (ws:List F) (a:F) (h:ℕ) (r j:List F):List i0 :=
 let tt:=xor i a.tt
 if !x3 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !beq (land pz0 e) e then [] else
 if !q5 i tt ws then [] else
 let zlo:=xor m60 a.lo
 let zhi:=xor m60 a.hi
 let nw:F:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (b5 false j)) a.a0
 (if ble sz f&&beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble (Nat.succ sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def r5 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List F):List F->List F->ℕ->List i0
 | [],_,_=>[]
 | a::post,j,e =>
  z8 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  r5 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def j7 (h m60 f nk:ℕ) (p:Bool×i0):List (Bool×i0) :=
 let sz:=f8 p.2.ws
 let e:=Nat.succ nk
 if !p.1||beq sz (Nat.succ e) then
  if beq (b5 false p.2.ws) m60 then
   (g8 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (g8 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (r5 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j3 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma j4 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List F) (f:i0->Bool) :
  (x2 m60 chkT chkS ls pz c).any f =
   if chkT then (beq (b5 false c) m60&&f ⟨ls,pz,c⟩)
   else if chkS then (p5 m60 c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold x2;cases chkT <;> cases chkS <;> cases beq (b5 false c) m60 <;> cases p5 m60 c <;> simp
lemma G4 (nw a b:F) (f h e:List F) :
  b5 false (nw::a::b::g1 f h e) =
   lor (a8 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g1,l3,l8,w4,N7,d7,c9,g5];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (b5 false f).testBit r <;> cases (b5 false h).testBit r <;> cases (b5 false e).testBit r <;> rfl
lemma v8 (nw a:F) (f h e:List F) :
  b5 false (nw::a::g1 f h e) =
   lor (lor (lor (lor (a8 f) (a8 h)) (a8 e)) nw.s0) a.s0:=by
 simp only [g1,l3,l8,w4,N7,d7,c9,g5];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (b5 false f).testBit r <;> cases (b5 false h).testBit r <;> cases (b5 false e).testBit r <;> rfl
theorem Mg (p m60 f e ls pz:ℕ) (m:ℕ->ℕ->List F->Bool)
  (ws:List F) (a b:F) (pm0:ℕ) (n o i:List F) :
  (Bool.rec (motive:=fun _=>Bool) false
   (C4 m60 f (shiftRight f 5) pz m ws a b pm0 (a8 i) n o (p6 i) (land a.tt b.tt))
   (g6 ls a.tt b.tt (land a.tt b.tt))) =
  (i6 p m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g1 n o i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold C4 g2 i6 g1;simp only [a1,c9,i9,N0,l3,j4,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (Nat.succ e) e=false:=by
  cases h:ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases g6 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j0 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j3,j4]
       cases beq (lor (lor pm0 (b5 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
theorem Mn (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List F->Bool)
  (ws:List F) (a b:F) (pm0:ℕ) (o p i:List F) :
  (Bool.rec (motive:=fun _=>Bool) false
   (C7 m m60 f (shiftRight f 5) pz n ws a b pm0 (a8 i) o p (p6 i) (lor a.tt b.tt))
   (g6 ls a.tt b.tt (lor a.tt b.tt))) =
  (i6 m m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g1 o p i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold C7 g3 i6 g1;simp only [a1,c9,i9,N0,l3,j4,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (Nat.succ e) e=false:=by
  cases h:ble (Nat.succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (Nat.succ (Nat.succ e)) e=false:=by
  cases h:ble (Nat.succ (Nat.succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases g6 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j1 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j3,j4]
       cases beq (lor (lor pm0 (b5 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
theorem H0 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List F->Bool) (ws:List F) :
  ∀ rem i pre0,
   C8 k m60 e (shiftRight e 5) ls pz h ws (p6 rem) i pre0 =
    (g8 k m60 e false f (Nat.succ f) ls pz ws rem i pre0).any (fun s=>h s.ls s.pz s.ws):=by
 have m:∀ a i rem l pm0,
   l5.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 j ih2 l pm0 =>
     b7 (d5 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (C4 m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (g6 ls a.tt b.tt tt))
     (b7 (d5 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (C7 k m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (g6 ls a.tt b.tt tt))
      (ih2 (b::l) (lor pm0 b.s0))))
    (p6 rem) l pm0 =
   (i7 k m60 e false f (Nat.succ f) ls pz ws a a.s0 i rem l pm0).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i rem;induction rem with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro l pm0
   change b7 (d5 (land a.tt b.tt) fun tt=>Bool.rec false (C4 m60 e (shiftRight e 5) pz h ws a b pm0 (a8 j) i l (p6 j) tt) (g6 ls a.tt b.tt tt))
    (b7 (d5 (lor a.tt b.tt) fun tt=>Bool.rec false (C7 k m60 e (shiftRight e 5) pz h ws a b pm0 (a8 j) i l (p6 j) tt) (g6 ls a.tt b.tt tt))
     _)=_
   rw [c6,c6,ih];simp only [i7,d7,ao];rw [Bool.or_assoc];congr 1
   . rw [a1];simpa only [g1,List.append_assoc] using Mg k m60 e f ls pz h ws a b pm0 i l j
   . congr 1;rw [a1];simpa only [g1,List.append_assoc] using Mn k m60 e f ls pz h ws a b pm0 i l j
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro i pre0
  conv_lhs=>unfold C8
  change b7 _ (C8 k m60 e (shiftRight e 5) ls pz h ws (p6 n) (a::i) (lor pre0 a.s0))=_;rw [c6,ih];simp only [g8,d7,ao];congr 1;exact m a i n [] pre0
theorem Z9 (j m60 e f sz ls pz:ℕ) (m:ℕ->ℕ->List F->Bool) (ws:List F)
  (r:sz <= f) :
  ∀ rem k pre0,
   H7 j m60 e (shiftRight e 5) f sz ls pz m ws (p6 rem) k pre0 =
    (g8 j m60 e false f sz ls pz ws rem k pre0).any (fun s=>m s.ls s.pz s.ws):=by
 have q:ble (Nat.sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1 <= f;omega);have p:ble sz f=true:=Nat.ble_eq.mpr r
 have o:∀ (i:Bool) (a b:F) (pm0:ℕ) (k l h:List F),
   (Bool.rec (motive:=fun _=>Bool) false
    (d5 (Nat.sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (d5 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       d5 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        z9 j m60 e (shiftRight e 5) f sz pz m ws i a b pm0 (a8 h) k l (p6 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (g6 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (i6 j m60 e false f sz ls pz ws a b a.s0 b.s0 pm0 (g1 k l h) h i).any (fun s=>m s.ls s.pz s.ws):=by
  intro i a b pm0 k l h;unfold z9 g2 g3 i6 g1
  simp only [a1,c9,i9,c6,N0,l3,q,p,
   aj,ai,ah,ak,al,an]
  cases i <;> simp only [↓reduceIte,ac]
  . cases g6 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j0 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j3,j4,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases g6 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j1 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j3,j4,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro k pre0
  conv_lhs=>unfold H7
  change b7 _ (H7 j m60 e (shiftRight e 5) f sz ls pz m ws (p6 n) (a::k) (lor pre0 a.s0))=_;rw [c6,ih];simp only [g8,d7,ao];congr 1;clear ih
  have t:∀ rem2 l pm0,
    l5.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 l pm0 =>
      b7
       (d5 (land a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d5 (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d5 (land a.lo b.lo) fun zlo=>d5 (land a.hi b.hi) fun zhi =>
            z9 j m60 e (shiftRight e 5) f sz pz m ws false a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g6 ls a.tt b.tt tt))
      (b7
       (d5 (lor a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d5 (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d5 (lor a.lo b.lo) fun zlo=>d5 (lor a.hi b.hi) fun zhi =>
            z9 j m60 e (shiftRight e 5) f sz pz m ws true a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (g6 ls a.tt b.tt tt))
       (ih2 (b::l) (lor pm0 b.s0))))
     (p6 rem2) l pm0 =
    (i7 j m60 e false f sz ls pz ws a a.s0 k rem2 l pm0).any (fun s=>m s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro l pm0;change b7 (d5 (land a.tt b.tt) _) (b7 (d5 (lor a.tt b.tt) _) _)=_;rw [c6,c6,ih2];simp only [i7,d7,ao,List.append_assoc];congr 1
    . rw [a1];have hF:=o false a b pm0 k l h;simp only [ac,↓reduceIte,g1,List.append_assoc] at hF;exact hF
    . congr 1;rw [a1];have hT:=o true a b pm0 k l h;simp only [ac,↓reduceIte,g1,List.append_assoc] at hT;exact hT
  exact t n [] pre0
theorem O0 (j m60 e k f sz ls pz:ℕ) (allowKeep:Bool)
  (l:ℕ->ℕ->List F->Bool) (ws:List F)
  (r:sz <= f) (t:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem i,
   y3 j m60 e k ls pz allowKeep l ws rem i=true ->
    (r5 j m60 e f sz ls pz ws rem i (a8 i)).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have o:ble sz f=true:=Nat.ble_eq.mpr r;intro rem;induction rem with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro i h;change b7 _ (y3 j m60 e k ls pz allowKeep l ws m (a::i))=true at h;rw [c6,ad] at h;simp only [r5,ao,ad];rcases h with h1 | h2
  . left;unfold z8;simp only [a1,c9,i9,c6,l3] at h1
    by_cases hw:beq (lor k a.s1) m60=true
    . simp only [hw,↓reduceIte,a1,c9] at h1
      by_cases hp:x3 ls a.tt (xor j a.tt)=true
      . simp only [hp,↓reduceIte,a1,c9] at h1
        by_cases hg:beq (land (Nat.sub pz a.c) e) e=true
        . simp only [hg,↓reduceIte,a1,c9] at h1
          by_cases hf:q5 j (xor j a.tt) ws=true
          . simp only [hf,↓reduceIte,a1,c9,i9,c6,l3,ad] at h1
            simp only [hp,hg,hf,ag,ac,↓reduceIte,ao,
             j3,List.any_cons,List.any_nil,Bool.or_false,o,ai,
             <- t,l3,ad]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (b5 false i) (b5 false m)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact ae.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:allowKeep=true
              . simp only [ha,↓reduceIte,a1,c9] at hk
                by_cases n:beq (land (Nat.sub (Nat.sub pz a.c) a.c) e) e=true
                . simp only [n,↓reduceIte,a1,c9] at hk
                  by_cases p:beq (lor (lor (lor (b5 false i) (b5 false m)) a.a0) a.s0) m60=true
                  . simp only [p,↓reduceIte] at hk;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨ha,n⟩,p⟩,hk⟩
                  . simp only [p,↓reduceIte] at hk;cases hk
                . simp only [n,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have q:a8 (a::i)=lor (a8 i) a.s0:=by
     change a.s0|||a8 i=a8 i|||a.s0;exact Nat.or_comm _ _
    rw [<- q];exact ih (a::i) h2
noncomputable abbrev K6 (h j:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d4->ℕ->Bool) (a:F) (i:List F) (l:d4) (e:List F) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b7 (d5 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt)
   (b7 (d5 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev V1 (ls:ℕ) (j h:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d4->ℕ->Bool) (a:F) (i:List F) (l:d4) (e:List F) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b7 (Bool.rec (motive:=fun _=>Bool)
    (d5 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
    (b7 (d5 (land a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (d5 (lor a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt))
    (beq b.tt ls)) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev V0 (ls:ℕ) (h j:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d4->ℕ->Bool) (a:F) (i:List F) (l:d4) (e:List F) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b7 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (d5 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
    (d5 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt) (beq b.tt ls))
   (b7 (d5 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Q5 (ls:ℕ) (h:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d4->ℕ->Bool) (a:F) (i:List F) (l:d4) (e:List F) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b7 (d5 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
   (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev Q4 (ls:ℕ) (h j:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d4->ℕ->Bool) (a:F) (i:List F) (l:d4) (e:List F) (pm1 pm0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b7 (Bool.rec (motive:=fun _=>Bool) (d5 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
   (b7 (d5 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Fx (f i:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d4->ℕ->Bool) (l:d4) (e:List F) (pre1 pre0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih e pre1 pre0=>b7 (K6 f i a e h [] pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0))) l e pre1 pre0
noncomputable abbrev Fy (ls:ℕ) (e i:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d4->ℕ->Bool) (l:d4) (f:List F) (pre1 pre0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih f pre1 pre0 =>
   b7 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (V0 ls e i a f h [] pre1 pre0) (V1 ls e i a f h [] pre1 pre0) (ble a.tt ls))
    (K6 e i a f h [] pre1 pre0) (beq a.tt ls)) (ih (a::f) (lor pre1 a.s1) (lor pre0 a.s0))) l f pre1 pre0
noncomputable abbrev Fz (ls:ℕ) (i h:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d4->ℕ->Bool) (l:d4) (f:List F) (pre1 pre0:ℕ):Bool :=
 d4.rec (motive:=fun _=>List F->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ e ih f pre1 pre0 =>
   b7 (Bool.rec (motive:=fun _=>Bool) (Q4 ls i h a2 f e [] pre1 pre0) (Q5 ls h a2 f e [] pre1 pre0) (ble a2.tt ls))
   (ih (a2::f) (lor pre1 a2.s1) (lor pre0 a2.s0))) l f pre1 pre0
theorem N9 (z m60 p l sz ls pz:ℕ) (t:ℕ->ℕ->List F->Bool) (ws:List F)
  (q v:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d4->ℕ->Bool)
  (z2:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   g6 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (a5 e) (a5 f)) (a5 i) (lor (a8 e) (a8 f)) (a8 i) e f (d8 i) (land a.tt b.tt)=true ->
   (i6 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a5 e) (a5 f)) (g1 e f i) i false).any (fun s=>t s.ls s.pz s.ws)=true)
  (zg:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   g6 ls a.tt b.tt (lor a.tt b.tt)=true ->
   v a b (lor (a5 e) (a5 f)) (a5 i) (lor (a8 e) (a8 f)) (a8 i) e f (d8 i) (lor a.tt b.tt)=true ->
   (i6 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a5 e) (a5 f)) (g1 e f i) i true).any (fun s=>t s.ls s.pz s.ws)=true) :
  y2 ls q v (d8 ws)=true ->
   (g8 z m60 p true l sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have n:∀ (x:F) (xs:List F),lor (a5 xs) x.s1=a5 (x::xs):=fun x xs=>by
  change a5 xs|||x.s1=x.s1|||a5 xs;exact Nat.or_comm _ _
 have u:∀ (x:F) (xs:List F),lor (a8 xs) x.s0=a8 (x::xs):=fun x xs=>by
  change a8 xs|||x.s0=x.s0|||a8 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List F) (b:F),lor (lor (a5 e) (a5 f)) b.s1=lor (a5 e) (a5 (b::f)):=fun e f b=>by
  change (a5 e|||a5 f)|||b.s1=a5 e|||(b.s1|||a5 f);rw [Nat.or_assoc,Nat.or_comm (a5 f) b.s1]
 have r:∀ (e f:List F) (b:F),lor (lor (a8 e) (a8 f)) b.s0=lor (a8 e) (a8 (b::f)):=fun e f b=>by
  change (a8 e|||a8 f)|||b.s0=a8 e|||(b.s0|||a8 f);rw [Nat.or_assoc,Nat.or_comm (a8 f) b.s0]
 have j:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zs;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt zs);rw [this] at h;cases h
 unfold y2;dsimp only
 have ze:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (ls=0\/a.tt=ls) ->
   K6 q v a e (d8 rem) f (lor (a5 e) (a5 f)) (lor (a8 e) (a8 f))=true ->
   (i7 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a5 e) (a5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zm h
   change b7 (d5 (land a.tt b.tt) fun tt=>q a b (lor (a5 e) (a5 f)) (a5 i) (lor (a8 e) (a8 f)) (a8 i) e f (d8 i) tt)
    (b7 (d5 (lor a.tt b.tt) fun tt=>v a b (lor (a5 e) (a5 f)) (a5 i) (lor (a8 e) (a8 f)) (a8 i) e f (d8 i) tt) _)=true at h
   rw [c6,c6,a1,a1,ad,ad] at h;simp only [i7,d7,c9,ao,ad];rcases h with h1 | h2 | h3
   . left;left;exact z2 a b e f i m (m4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zg a b e f i m (m4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zm h3
 have zt:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   V1 ls q v a e (d8 rem) f (lor (a5 e) (a5 f)) (lor (a8 e) (a8 f))=true ->
   (i7 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a5 e) (a5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change b7 _ _=true at h;rw [c6,ad] at h;simp only [i7,d7,c9,ao,ad];rcases h with h1 | h2
   . simp only [c6,a1,c9] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a1,ad] at h1;have zq:b.tt=ls:=Nat.beq_eq.mp zb;rcases h1 with ha1 | ho1
       . left;left;exact z2 a b e f i m (m4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ha1
       . left;right;exact zg a b e f i m (m4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ho1
     . simp only [zb,ac,↓reduceIte,a1,c9] at h1
       cases o:ble (lor a.tt b.tt) ls
       . simp only [o,ac,↓reduceIte,a1,c9] at h1;left;right;exact zg a b e f i m (m4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
       . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zu:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   V0 ls q v a e (d8 rem) f (lor (a5 e) (a5 f)) (lor (a8 e) (a8 f))=true ->
   (i7 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a5 e) (a5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change b7 _ (b7 _ _)=true at h;rw [c6,c6,ad,ad] at h;simp only [i7,d7,c9,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [c6,a1,c9] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a1] at h1;exact z2 a b e f i m (m4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp zb))))) h1
     . simp only [zb,ac,↓reduceIte,a1,c9] at h1
       cases zj:ble b.tt ls
       . simp only [zj,ac,↓reduceIte] at h1
         cases zc:ble (land a.tt b.tt) ls
         . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
         . simp only [zc,↓reduceIte] at h1;cases h1
       . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a1] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (N5 a.tt b.tt);exact zg a b e f i m (m4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zi h3
 have zo:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   Q5 ls v a e (d8 rem) f (lor (a5 e) (a5 f)) (lor (a8 e) (a8 f))=true ->
   (i7 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a5 e) (a5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change b7 _ _=true at h;rw [c6,ad] at h;simp only [i7,d7,c9,ao,ad];rcases h with h1 | h2
   . simp only [c6,a1,c9] at h1
     cases o:ble (lor a.tt b.tt) ls
     . simp only [o,ac,↓reduceIte,a1,c9] at h1;left;right;exact zg a b e f i m (m4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
     . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zp:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   Q4 ls q v a e (d8 rem) f (lor (a5 e) (a5 f)) (lor (a8 e) (a8 f))=true ->
   (i7 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a5 e) (a5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change b7 _ (b7 _ _)=true at h;rw [c6,c6,ad,ad] at h;simp only [i7,d7,c9,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [c6,a1,c9] at h1
     cases zj:ble b.tt ls
     . simp only [zj,ac,↓reduceIte,a1,c9] at h1
       cases zc:ble (land a.tt b.tt) ls
       . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
       . simp only [zc,↓reduceIte] at h1;cases h1
     . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a1] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (N5 a.tt b.tt);exact zg a b e f i m (m4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using m) zi h3
 have zf:∀ rem e,
   ws=e.reverse++rem ->
   ls=0 ->
   Fx q v (d8 rem) e (a5 e) (a8 e)=true ->
   (g8 z m60 p true l sz ls pz ws rem e (a5 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a z0 ih =>
   intro e m zm h;change b7 _ _=true at h;rw [c6,ad] at h;simp only [g8,d7,c9,ao,ad];rcases h with h1 | h2
   . left;have za:a5 e=lor (a5 e) (a5 []):=by change a5 e=a5 e|||0;simp
     have zl:a8 e=lor (a8 e) (a8 []):=by change a8 e=a8 e|||0;simp
     rw [za,zl] at h1;rw [za];exact ze a e z0 [] (by simpa using m) (Or.inl zm) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using m) zm h2
 have zk:∀ rem e,
   ws=e.reverse++rem ->
   Fy ls q v (d8 rem) e (a5 e) (a8 e)=true ->
   (g8 z m60 p true l sz ls pz ws rem e (a5 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a z0 ih =>
   intro e m h;change b7 _ _=true at h;rw [c6,ad] at h;simp only [g8,d7,c9,ao,ad];rcases h with h1 | h2
   . left;have za:a5 e=lor (a5 e) (a5 []):=by change a5 e=a5 e|||0;simp
     have zl:a8 e=lor (a8 e) (a8 []):=by change a8 e=a8 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [c9] at h1
     by_cases zd:beq a.tt ls=true
     . simp only [zd,↓reduceIte] at h1;exact ze a e z0 [] (by simpa using m) (Or.inr (Nat.beq_eq.mp zd)) h1
     . simp only [zd,ac,↓reduceIte] at h1;rw [c9] at h1
       cases o:ble a.tt ls
       . simp only [o,ac,↓reduceIte] at h1;exact zu a e z0 [] (by simpa using m) (j _ _ o) h1
       . simp only [o,↓reduceIte] at h1;exact zt a e z0 [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   Fz ls q v (d8 rem) e (a5 e) (a8 e)=true ->
   (g8 z m60 p true l sz ls pz ws rem e (a5 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a2 zh ih =>
   intro e m h;change b7 _ _=true at h;rw [c6,ad] at h;simp only [g8,d7,c9,ao,ad];rcases h with h1 | h2
   . left;have za:a5 e=lor (a5 e) (a5 []):=by change a5 e=a5 e|||0;simp
     have zl:a8 e=lor (a8 e) (a8 []):=by change a8 e=a8 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [c9] at h1
     cases o:ble a2.tt ls
     . simp only [o,ac,↓reduceIte] at h1;exact zp a2 e zh [] (by simpa using m) (j _ _ o) h1
     . simp only [o,↓reduceIte] at h1;exact zo a2 e zh [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using m) h2
 intro h;rw [c9] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zf ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,ac,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z0 =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [c9] at h
    by_cases zd:beq a.tt ls=true
    . simp only [zd,↓reduceIte] at h;rw [c6,ad] at h;simp only [g8,d7,c9,ao,ad];rcases h with h1 | h2
      . left;exact ze a [] z0 [] rfl (Or.inr (Nat.beq_eq.mp zd)) h1
      . right;have zv:a5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zw:a8 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zr:lor 0 a.s1=a5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zv,<- zw] at h2;rw [zr];exact zn z0 [a] rfl h2
    . simp only [zd,ac,↓reduceIte] at h;exact zk (a::z0) [] rfl h
theorem M5 (z1 m60 q m sz ls pz:ℕ) (v:ℕ->ℕ->List F->Bool) (ws:List F)
  (zz:(ws.map F.tt).Nodup)
  (r z0:F->F->ℕ->ℕ->ℕ->ℕ->List F->List F->d4->ℕ->Bool)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (i6 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a5 e) (a5 f)) (g1 e f i) i false).any (fun s=>v s.ls s.pz s.ws)=true ->
   g6 ls a.tt b.tt (land a.tt b.tt)=true /\
   r a b (lor (a5 e) (a5 f)) (a5 i) (lor (a8 e) (a8 f)) (a8 i) e f (d8 i) (land a.tt b.tt)=true)
  (zs:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (i6 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a5 e) (a5 f)) (g1 e f i) i true).any (fun s=>v s.ls s.pz s.ws)=true ->
   g6 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z0 a b (lor (a5 e) (a5 f)) (a5 i) (lor (a8 e) (a8 f)) (a8 i) e f (d8 i) (lor a.tt b.tt)=true) :
  (g8 z1 m60 q true m sz ls pz ws ws [] 0).any (fun s=>v s.ls s.pz s.ws)=true ->
   y2 ls r z0 (d8 ws)=true:=by
 have o:∀ (x:F) (xs:List F),lor (a5 xs) x.s1=a5 (x::xs):=fun x xs=>by
  change a5 xs|||x.s1=x.s1|||a5 xs;exact Nat.or_comm _ _
 have z:∀ (x:F) (xs:List F),lor (a8 xs) x.s0=a8 (x::xs):=fun x xs=>by
  change a8 xs|||x.s0=x.s0|||a8 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List F) (b:F),lor (lor (a5 e) (a5 f)) b.s1=lor (a5 e) (a5 (b::f)):=fun e f b=>by
  change (a5 e|||a5 f)|||b.s1=a5 e|||(b.s1|||a5 f);rw [Nat.or_assoc,Nat.or_comm (a5 f) b.s1]
 have t:∀ (e f:List F) (b:F),lor (lor (a8 e) (a8 f)) b.s0=lor (a8 e) (a8 (b::f)):=fun e f b=>by
  change (a8 e|||a8 f)|||b.s0=a8 e|||(b.s0|||a8 f);rw [Nat.or_assoc,Nat.or_comm (a8 f) b.s0]
 have j:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold y2;dsimp only
 have zm:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (i7 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a5 e) (a5 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   K6 r z0 a e (d8 rem) f (lor (a5 e) (a5 f)) (lor (a8 e) (a8 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;simp only [i7,d7,c9,ao,ad] at h
   change b7 (d5 (land a.tt b.tt) fun tt=>r a b (lor (a5 e) (a5 f)) (a5 i) (lor (a8 e) (a8 f)) (a8 i) e f (d8 i) tt)
    (b7 (d5 (lor a.tt b.tt) fun tt=>z0 a b (lor (a5 e) (a5 f)) (a5 i) (lor (a8 e) (a8 f)) (a8 i) e f (d8 i) tt) _)=true
   rw [c6,c6,a1,a1,ad,ad];rcases h with (h1 | h2) | h3
   . left;exact (zh a b e f i n h1).2
   . right;left;simpa only [a1] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) h3
 have qb:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls ->
   (i7 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a5 e) (a5 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   V1 ls r z0 a e (d8 rem) f (lor (a5 e) (a5 f)) (lor (a8 e) (a8 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg h;simp only [i7,d7,c9,ao,ad] at h;change b7 _ _=true;rw [c6,ad];rcases h with (h1 | h2) | h3
   . left;simp only [c6,a1,c9];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m4 _ _ _ _).mp z2;have zo:land a.tt b.tt <= ls:=le_trans (N2 a.tt b.tt) zg;have qa:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact h | omega
     simp only [Nat.beq_eq.mpr qa,↓reduceIte,ac,ad,a1,zb,true_or,or_true]
   . left;simp only [c6,a1,c9];have ⟨z2,zb⟩:=zs a b e f i n h2
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a1,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m4 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       simp only [zk,j _ _ zd,↓reduceIte,ac,ad,a1,c9,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p zg h3
 have qc:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls ->
   (i7 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a5 e) (a5 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   V0 ls r z0 a e (d8 rem) f (lor (a5 e) (a5 f)) (lor (a8 e) (a8 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p h;simp only [i7,d7,c9,ao,ad] at h;change b7 _ (b7 _ _)=true;rw [c6,c6,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [c6,a1,c9];have ⟨z2,zb⟩:=zh a b e f i n h1
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a1,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m4 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       have zp:ls < b.tt:=lt_of_lt_of_le zd (Y6 a.tt b.tt);simp only [zk,j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a1,c9,zb,true_or,or_true]
   . right;left;simpa only [a1] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p h3
 have zw:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls->(∀ b ∈ rem,b.tt≠ls) ->
   (i7 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a5 e) (a5 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Q5 ls z0 a e (d8 rem) f (lor (a5 e) (a5 f)) (lor (a8 e) (a8 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg zf h;have za:b.tt≠ls:=zf b (by simp);simp only [i7,d7,c9,ao,ad] at h;change b7 _ _=true;rw [c6,ad];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(m4 _ _ _ _).mp (zh a b e f i n h1).1;have zo:land a.tt b.tt <= ls:=le_trans (N2 a.tt b.tt) zg;rcases hpor' with h | h | h | h <;> first | exact l h | exact p h | exact za h | omega
   . left;simp only [c6,a1,c9];have ⟨z2,zb⟩:=zs a b e f i n h2;have hpor':=(m4 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     simp only [j _ _ zd,↓reduceIte,ac,ad,a1,c9,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p zg (fun x hx=>zf x (by simp [hx])) h3
 have zx:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->(∀ b ∈ rem,b.tt≠ls) ->
   (i7 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a5 e) (a5 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Q4 ls r z0 a e (d8 rem) f (lor (a5 e) (a5 f)) (lor (a8 e) (a8 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zf h;have za:b.tt≠ls:=zf b (by simp);simp only [i7,d7,c9,ao,ad] at h;change b7 _ (b7 _ _)=true;rw [c6,c6,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [c6,a1,c9];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m4 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     have zp:ls < b.tt:=lt_of_lt_of_le zd (Y6 a.tt b.tt);simp only [j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a1,c9,zb,true_or,or_true]
   . right;left;simpa only [a1] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using n) l p (fun x hx=>zf x (by simp [hx])) h3
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   (g8 z1 m60 q true m sz ls pz ws rem e (a5 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Fx r z0 (d8 rem) e (a5 e) (a8 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a u ih =>
   intro e n h;simp only [g8,d7,c9,ao,ad] at h;change b7 _ _=true;rw [c6,ad];rcases h with h1 | h2
   . left;have zi:a5 e=lor (a5 e) (a5 []):=by change a5 e=a5 e|||0;simp
     have zt:a8 e=lor (a8 e) (a8 []):=by change a8 e=a8 e|||0;simp
     rw [zi] at h1;rw [zi,zt];exact zm a e u [] (by simpa using n) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using n) h2
 have zr:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0 ->
   (g8 z1 m60 q true m sz ls pz ws rem e (a5 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Fy ls r z0 (d8 rem) e (a5 e) (a8 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a u ih =>
   intro e n l h;simp only [g8,d7,c9,ao,ad] at h;change b7 _ _=true;rw [c6,ad];rcases h with h1 | h2
   . left;have zi:a5 e=lor (a5 e) (a5 []):=by change a5 e=a5 e|||0;simp
     have zt:a8 e=lor (a8 e) (a8 []):=by change a8 e=a8 e|||0;simp
     rw [zi] at h1;rw [zi,zt];rw [c9]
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
   (g8 z1 m60 q true m sz ls pz ws rem e (a5 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Fz ls r z0 (d8 rem) e (a5 e) (a8 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zj ih =>
   intro e n l zf h;have zq:a2.tt≠ls:=zf a2 (by simp);have ze:∀ x ∈ zj,x.tt≠ls:=fun x hx=>zf x (by simp [hx]);simp only [g8,d7,c9,ao,ad] at h;change b7 _ _=true;rw [c6,ad];rcases h with h1 | h2
   . left;have zi:a5 e=lor (a5 e) (a5 []):=by change a5 e=a5 e|||0;simp
     have zt:a8 e=lor (a8 e) (a8 []):=by change a8 e=a8 e|||0;simp
     rw [zi] at h1;rw [zi,zt]
     cases zc:ble a2.tt ls
     . simp only [zc,ac,↓reduceIte];exact zx a2 e zj [] (by simpa using n) l zq ze h1
     . simp only [zc,↓reduceIte];exact zw a2 e zj [] (by simpa using n) l zq (Nat.ble_eq.mp zc) ze h1
   . right;rw [o] at h2;rw [o,z];exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using n) l ze h2
 intro h;rw [c9]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zn ws [] rfl h
 . simp only [h0,ac,↓reduceIte];have l:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a u =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [c9]
    by_cases zl:beq a.tt ls=true
    . simp only [zl,↓reduceIte];rw [c6,ad];simp only [g8,d7,c9,ao,ad] at h;rcases h with h1 | h2
      . left;exact zm a [] u [] rfl h1
      . right;have qd:a5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have qe:a8 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zy:lor 0 a.s1=a5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zv:a.tt ∉ u.map F.tt:=(List.nodup_cons.mp zz).1
        have ze:∀ x ∈ u,x.tt≠ls:=fun x hx he =>
         zv (List.mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp zl).symm⟩)
        rw [zy] at h2;rw [<- qd,<- qe];exact zu u [a] rfl l ze h2
    . simp only [zl,ac,↓reduceIte];exact zr (a::u) [] rfl l h
abbrev f2 (guard:ℕ) (isOr:Bool) (a b:F):F :=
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
noncomputable abbrev w7 (o m60 e pz:ℕ) (i:ℕ->ℕ->List F->Bool) (ws:List F) (f:Bool) (a b:F) (j k h:List F):Bool :=
 d5 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d5 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d5 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d5 (xor zlo zhi) fun zs1 =>
    d5 (lor (lor (a5 j) (a5 k)) (a5 h)) fun l =>
    d5 (lor l zs1) fun n =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     b7 (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d5 (land zlo zs1) fun zs0=>d5 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 k (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pz0 (nw::r)) (g3 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 k (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 o tt ws) f)) (beq n m60))
     (b7 (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (d5 (land zlo zs1) fun zs0=>d5 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 k (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pza (nw::a::r)) (g3 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 k (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 o tt ws) f)) (z4 m60 zs0 zs1 za0 a j k (d8 h))) (t7 m60 l zs0 za0 a.s0 a.a0)) (beq (land pza e) e)) (beq (lor n a.s1) m60))
     (b7 (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (d5 (land zlo zs1) fun zs0=>d5 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 k (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pzb (nw::b::r)) (g3 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 k (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 o tt ws) f)) (z4 m60 zs0 zs1 za0 b j k (d8 h))) (t7 m60 l zs0 za0 b.s0 b.a0)) (beq (land pzb e) e)) (beq (lor n b.s1) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d5 (land zlo zs1) fun zs0=>Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d5 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 k (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pzab (nw::a::b::r)) (g3 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 k (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pzab (nw::a::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 o tt ws) f)) (beq (land pzab e) e)) (beq (lor (a8 ws) zs0) m60)) (beq (lor (a8 ws) zs1) m60)))))
   (beq (land pz0 e) e)
noncomputable abbrev w6 (n m60 e pz:ℕ) (i:ℕ->ℕ->List F->Bool) (ws:List F) (f:Bool) (a b:F) (j l h:List F):Bool :=
 d5 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d5 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d5 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d5 (xor zlo zhi) fun zs1 =>
    d5 (land zlo zs1) fun zs0 =>
    d5 (lor (lor (lor (a8 j) (a8 l)) (a8 h)) zs0) fun base0 =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     b7 (d5 (lor (lor (a5 j) (a5 l)) (a5 h)) fun k=>Bool.rec (motive:=fun _=>Bool) false (d5 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 l (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pz0 (nw::r)) (g3 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 l (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 n tt ws) f)) (H1 m60 zs0 zs1 za0 j l (d8 h))) (b7 (beq (lor k zs0) m60) (beq (lor k za0) m60))) (beq (lor k zs1) m60))
     (b7 (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d5 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 l (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pza (nw::a::r)) (g3 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 l (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 n tt ws) f)) (beq (land pza e) e)) (beq (lor base0 a.s0) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d5 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 l (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pzb (nw::b::r)) (g3 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 l (e8 (d8 h)) fun m=>d0 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 n tt ws) f)) (beq (land pzb e) e)) (beq (lor base0 b.s0) m60))))
   (beq (land pz0 e) e)
noncomputable abbrev w8 (p m60 e l sz pz:ℕ) (h:ℕ->ℕ->List F->Bool) (ws:List F) (f:Bool) (a b:F) (n o j:List F):Bool :=
 d5 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d5 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d5 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d5 (xor zlo zhi) fun zs1 =>
    d5 (lor (lor (lor (a5 n) (a5 o)) (a5 j)) zs1) fun i =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:F->List F->Bool):Bool :=
      Bool.rec (motive:=fun _=>Bool) false (d5 (land zlo zs1) fun zs0=>d5 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g2 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 o (e8 (d8 j)) fun m=>d0 n m fun r=>k nw r) (g3 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d0 o (e8 (d8 j)) fun m=>d0 n m fun r=>k nw r) f) (Bool.rec (motive:=fun _=>Bool) (j0 tt ws) (j1 p tt ws) f)
     b7 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (beq i m60))
     (b7 (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e)) (beq (lor i a.s1) m60))
     (b7 (Bool.rec (motive:=fun _=>Bool) false (d5 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e)) (beq (lor i b.s1) m60))
      (d5 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Bool.rec (motive:=fun _=>Bool) (h tt pzab (nw::a::b::r)) (Bool.rec (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (p5 m60 (nw::a::b::r))) (beq (Nat.succ (Nat.succ sz)) l)) (beq (land pzab e) e)))))
   (beq (land pz0 e) e)
theorem Py (o m60 f e sz ls pz:ℕ) (m:ℕ->ℕ->List F->Bool) (ws:List F)
  (zc:Nat.succ sz=e) :
  E0 o m60 f (shiftRight f 5) (a8 ws) ls pz m ws (d8 ws)=true ->
   (g8 o m60 f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have x:ble sz e=true:=Nat.ble_eq.mpr (by omega);have v:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z1:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have z0:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zc;have z:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have t:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g6 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   w7 o m60 f pz m ws n a b j k i=true ->
   (i6 o m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a5 j) (a5 k)) (g1 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i q l h
  cases n <;> (
   simp only [w7,ac,↓reduceIte] at l h;rw [a1] at h;obtain ⟨zd,h⟩:=f5 h;rw [a1,a1,a1,a1,a1,c6,c6,c6,ad,ad,ad] at h;unfold i6
   simp only [ac,↓reduceIte,l,zd,ag,y,x,v,z1,z0,z,
    ah,ai,aj,ak,al,an,
    j6,ao,j3,j4,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f5 h1;obtain ⟨hf,h1⟩:=f5 h1;simp only [j6] at hb;rw [a1,a1] at h1
     (first | unfold g2 at h1 | unfold g3 at h1)
     simp only [a1,i9,i3] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j3,j4,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f5 h2;simp only [j6] at hb;rw [a1] at h2;obtain ⟨zb,h2⟩:=f5 h2;rw [a1,a1] at h2;obtain ⟨r,h2⟩:=f5 h2;simp only [j6] at r;obtain ⟨p,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2
     (first | unfold g2 at h2 | unfold g3 at h2);simp only [a1,i9,i3] at h2
     simp only [hf,ag,ac,↓reduceIte,ao,j3,j4,ad]
     first
     | (have hd:=v6 m60 (f2 f false a b) a j k (d8 i);simp only [f2,ac,↓reduceIte,i3] at hd;rw [hd] at p)
     | (have hd:=v6 m60 (f2 f true a b) a j k (d8 i);simp only [f2,ac,↓reduceIte,i3] at hd;rw [hd] at p)
     left;left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨zb,hb⟩,r⟩,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f5 h3;simp only [j6] at hb;rw [a1] at h3;obtain ⟨za,h3⟩:=f5 h3;rw [a1,a1] at h3;obtain ⟨r,h3⟩:=f5 h3;simp only [j6] at r;obtain ⟨p,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3
     (first | unfold g2 at h3 | unfold g3 at h3);simp only [a1,i9,i3] at h3
     simp only [hf,ag,ac,↓reduceIte,ao,j3,j4,ad]
     first
     | (have hd:=v6 m60 (f2 f false a b) b j k (d8 i);simp only [f2,ac,↓reduceIte,i3] at hd;rw [hd] at p)
     | (have hd:=v6 m60 (f2 f true a b) b j k (d8 i);simp only [f2,ac,↓reduceIte,i3] at hd;rw [hd] at p)
     left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨za,hb⟩,r⟩,ae.mpr ⟨p,h3⟩⟩
   . obtain ⟨_,h4⟩:=f5 h4;rw [a1] at h4;obtain ⟨z2,h4⟩:=f5 h4;rw [a1] at h4;obtain ⟨u,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4;rw [a1] at h4;(first | unfold g2 at h4 | unfold g3 at h4);simp only [a1,i9,i3] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j3,j4,ad]
     first
     | (have hc:=(G4 (f2 f false a b) a b j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     | (have hc:=(G4 (f2 f true a b) a b j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     right;exact ae.mpr ⟨u,ae.mpr ⟨z2,h4⟩⟩)
 unfold E0
 exact N9 o m60 f e sz ls pz m ws _ _
  (fun a b j k i q l h=>t false a b j k i q l (by simpa only [w7,a1,ac,↓reduceIte] using h))
  (fun a b j k i q l h=>t true a b j k i q l (by simpa only [w7,a1,↓reduceIte] using h))
theorem Px (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List F->Bool) (ws:List F) :
  D9 o m60 f (shiftRight f 5) ls pz m ws (d8 ws)=true ->
   (g8 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have x:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have v:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z0:beq e e=true:=Nat.beq_eq.mpr rfl;have z:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g6 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   w6 o m60 f pz m ws n a b j k i=true ->
   (i6 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a5 j) (a5 k)) (g1 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [w6,ac,↓reduceIte] at l h;rw [a1] at h;obtain ⟨za,h⟩:=f5 h;rw [a1,a1,a1,a1,a1,c6,c6,ad,ad] at h;unfold i6
   simp only [ac,↓reduceIte,l,za,ag,y,x,v,z0,z,
    ah,ai,aj,ak,al,an,
    j6,ao,List.any_nil,j3,j4,ad]
   rcases h with h1 | h2 | h3
   . rw [a1] at h1;obtain ⟨hb,h1⟩:=f5 h1;simp only [j6] at hb;rw [a1] at h1;obtain ⟨t,h1⟩:=f5 h1;simp only [j6] at t;obtain ⟨u,h1⟩:=f5 h1;obtain ⟨hf,h1⟩:=f5 h1
     (first | unfold g2 at h1 | unfold g3 at h1);simp only [a1,i9,i3] at h1
     simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j3,j4,ad,Bool.or_false]
     first
     | (have hd:=G7 m60 (f2 f false a b) j k (d8 i);simp only [f2,ac,↓reduceIte,i3] at hd;rw [hd] at u)
     | (have hd:=G7 m60 (f2 f true a b) j k (d8 i);simp only [f2,ac,↓reduceIte,i3] at hd;rw [hd] at u)
     rw [c6] at t;left;left;exact ae.mpr ⟨ae.mpr ⟨hb,t⟩,ae.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f5 h2;rw [a1] at h2;obtain ⟨z2,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2;rw [a1] at h2;(first | unfold g2 at h2 | unfold g3 at h2);simp only [a1,i9,i3] at h2;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j3,j4,ad,Bool.or_false]
     first
     | (have hc:=(v8 (f2 f false a b) a j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(v8 (f2 f true a b) a j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact ae.mpr ⟨z2,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f5 h3;rw [a1] at h3;obtain ⟨z1,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3;rw [a1] at h3;(first | unfold g2 at h3 | unfold g3 at h3);simp only [a1,i9,i3] at h3;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j3,j4,ad,Bool.or_false]
     first
     | (have hc:=(v8 (f2 f false a b) b j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(v8 (f2 f true a b) b j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [hc] at p)
     right;exact ae.mpr ⟨z1,ae.mpr ⟨p,h3⟩⟩)
 unfold D9
 exact N9 o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [w6,a1,ac,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [w6,a1,↓reduceIte] using h))
theorem Pz (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List F->Bool) (ws:List F)
  (hsz:Nat.succ sz < e) :
  E1 o m60 i (shiftRight i 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) m ws (d8 ws)=true ->
   (g8 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have u:ble sz e=true:=Nat.ble_eq.mpr (by omega);have t:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   g6 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   w8 o m60 i e sz pz m ws n a b k l f=true ->
   (i6 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (a5 k) (a5 l)) (g1 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [w8,ac,↓reduceIte] at j h;rw [a1] at h;obtain ⟨z1,h⟩:=f5 h;rw [a1,a1,a1,a1,c6,c6,c6,ad,ad,ad] at h;unfold i6
   simp only [ac,↓reduceIte,j,z1,ag,v,u,t,y,x,
    ah,ai,aj,ak,al,an,
    j6,ao,j3,j4,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f5 h1;obtain ⟨hf,h1⟩:=f5 h1;simp only [j6] at hb;rw [a1,a1] at h1;(first | unfold g2 at h1 | unfold g3 at h1);simp only [a1,i9,i3] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j3,j4,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f5 h2;simp only [j6] at hb;rw [a1] at h2;obtain ⟨z0,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2;rw [a1,a1] at h2;(first | unfold g2 at h2 | unfold g3 at h2);simp only [a1,i9,i3] at h2;simp only [hf,ag,ac,↓reduceIte,ao,j3,j4,ad];left;left;right;exact ae.mpr ⟨ae.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f5 h3;simp only [j6] at hb;rw [a1] at h3;obtain ⟨z,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3;rw [a1,a1] at h3;(first | unfold g2 at h3 | unfold g3 at h3);simp only [a1,i9,i3] at h3;simp only [hf,ag,ac,↓reduceIte,ao,j3,j4,ad];left;right;exact ae.mpr ⟨ae.mpr ⟨z,hb⟩,h3⟩
   . rw [a1] at h4;obtain ⟨r,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4;rw [a1,a1] at h4;(first | unfold g2 at h4 | unfold g3 at h4);simp only [a1,i9,i3] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j3,j4,ad];right;rw [af];refine ⟨r,?_⟩
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f5 h4;exact ae.mpr ⟨z2,h4⟩)
 unfold E1
 exact N9 o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [w8,a1,ac,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [w8,a1,↓reduceIte] using h))
theorem Pg (i target m m60 f k2:ℕ) (p:Bool×i0) :
  i4 i target m m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (r0 target p.2.ws||(j7 i m60 f (Nat.succ (Nat.succ k2)) p).any
    (fun q=>i4 i target m m60 f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold i4 j7;simp only [s,ac,↓reduceIte,ah,ak,G9];unfold I0;simp only [a1,c6,I3,l3,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f5 e;obtain ⟨o,e⟩:=f5 e;simp only [o,↓reduceIte,List.any_map,Function.comp_def]
     cases n:beq (f8 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [n] at e
       have x:f8 p.2.ws <= Nat.succ (Nat.succ (Nat.succ k2)):=by
        have h1:=Nat.ble_eq.mp r
        have hne:f8 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at n;cases n
        omega
       rw [Z9 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [Nat.beq_eq.mp n];rw [H0 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i4 j7;simp only [s,↓reduceIte,ag,al,G9];unfold I4;simp only [a1,c6,I3,Aq,l3,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f5 e;have hle_all:f8 p.2.ws <= Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=Nat.ble_eq.mp r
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
           . left;exact Pz i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact O0 i m60 f (b5 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [ad] at e;have t:Nat.succ (f8 p.2.ws)=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp k;rcases e with hb | hu
           . left;exact Py i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [l3] using hb)
           . right;exact O0 i m60 f (b5 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [ad] at e;have u:f8 p.2.ws=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp l;rcases e with hb | hu
         . left;rw [u];exact Px i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (Nat.succ (f8 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))):=by
            cases y:ble (Nat.succ (f8 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp y;omega
           exact O0 i m60 f (b5 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f8 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=f5 e;simp only [j,o,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp j];rw [H0 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem q7 (f target i m60 e k2:ℕ) (ps:List (Bool×i0))
  (k:ps.all (fun p=>!r0 target p.2.ws)=true)
  (j:(ps.flatMap (j7 f m60 e (Nat.succ (Nat.succ k2)))).all
   (fun q=>!i4 f target i m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i4 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:r0 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:i4 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Pg f target i m60 e k2 p h;rw [hg,al,List.any_eq_true] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (j7 f m60 e (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
theorem C1 (h target f m60 e k2:ℕ) (rs:List i0)
  (j:rs.all (fun s=>!r0 target s.ws)=true)
  (i:(rs.flatMap (fun s=>j7 h m60 e (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!i4 h target f m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i4 h target f m60 e (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=q7 h target f m60 e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def f0 (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def t6 (m60 e f k:ℕ) (l:List F):Bool :=
 !l.isEmpty&&ble l.length (k+1) &&
 beq (land (Nat.sub f (f0 l)) e) e &&
 beq (b5 (!beq l.length (k+1)) l) m60 &&
 (if beq l.length k then p5 m60 l else true)
end FastEval
section Soundness
def D3 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b4 x l <= 1/\(b4 x l=1->P l)
structure c5 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:F):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=p8 pairs w.tt
 hhi:w.hi=p7 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:D3 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:D3 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=l7 lanes.length^^^w.c
lemma o4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:c5 M pairs lanes w) :
  D3 w.c lanes.length (fun l=>e9 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q3 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,o9];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=P3 i f;refine ⟨h1,fun he=>(q8 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma k8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:c5 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,Nat.testBit_xor,o7,o6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma k9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:c5 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,o7,o6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma r6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:c5 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,ap,Nat.testBit_xor,o7,o6]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Na {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:c5 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply ar;intro r;simp only [aq,Nat.testBit_xor,ap]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Qm {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:F}
  (ha:c5 M pairs lanes a) (hb:c5 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  c5 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l7 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [p9,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Qi]
 . rw [ha.hhi,hb.hhi,Qg]
 . refine ⟨q3 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [o9];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=P3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p9];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨q6 ha.hb.1,fun l hl=>?_⟩;rw [r7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=I1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p9,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Re {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:F}
  (ha:c5 M pairs lanes a) (hb:c5 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  c5 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l7 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Rc]
 . rw [ha.hhi,hb.hhi,Qo]
 . refine ⟨q6 ha.ha.1,fun l hl=>?_⟩;rw [r7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=I1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q3 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [o9];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=P3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q4];rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,w3 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,w3 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Qn {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:F}
  (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c5 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  c5 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ar;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [ap,Nat.testBit_xor] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Qj (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,Qh (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply ar;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply ar;intro r;simp only [ap,Nat.testBit_xor,au,o7,o6]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply ar;intro r;simp only [Nat.testBit_xor]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [C6 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [C6 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Ny {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:F} {pz:ℕ}
  (z:∀ p ∈ lanes,p.1≠0)
  (ha:c5 M pairs lanes a) (hb:c5 M pairs lanes b)
  (m:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 <= b4 pz l)
  (u:∀ l < lanes.length,b4 pz l <= 62)
  (q:Bool) :
  (if q then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if q then a.a&&&b.a else a.a|||b.a)|||(if q then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:F),c5 M pairs lanes w->∀ l < lanes.length,¬(b4 w.a l=1/\b4 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z0:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z _ z0 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Ac (Z3 _) (o4 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Ac (Z3 _) (o4 hb).1;have v:a.c < 64^lanes.length:=(o4 ha).1;have hbc_lt:b.c < 64^lanes.length:=(o4 hb).1
 have j:=M3 lanes.length pz (a.c&&&b.c) m (q6 v) (fun l hl=>by
  rw [r7];have:=u l hl;have:=((o4 ha).2 l hl).1;have:=((o4 hb).2 l hl).1;have:=(I1 (by omega:b4 a.c l <= 1) (by omega:b4 b.c l <= 1)).1;omega)
 cases q <;> simp only [↓reduceIte,ac,h8,g5]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=q3 (q6 ha.ha.1) (q6 hb.ha.1);have k:zc < 64^lanes.length:=q3 (q3 ha.ha.1 hb.ha.1) (q6 ha.hb.1)
   have e:∀ l < lanes.length,b4 d l <= 1/\b4 d l+b4 (a.c&&&b.c) l=b4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Nc h1 h2 h3 h4 h5 h6
    have s:b4 a.nc l=1^^^(b4 a.a l|||b4 a.b l):=by
     rw [ha.hnc,ha.hc,H6,G3 _ _ hl,o9]
    have r:b4 b.nc l=1^^^(b4 b.a l|||b4 b.b l):=by
     rw [hb.hnc,hb.hc,H6,G3 _ _ hl,o9]
    have y:b4 a.c l=b4 a.a l|||b4 a.b l:=by rw [ha.hc,o9]
    have x:b4 b.c l=b4 b.a l|||b4 b.b l:=by rw [hb.hc,o9]
    simpa [d,zc,o9,r7,s,r,y,x] using t
   have i:=k5 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k5 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Y5 lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b4 (pz - d) l=b4 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=q3 (q6 ha.hb.1) (q6 hb.hb.1);have k:zc < 64^lanes.length:=q3 (q6 ha.ha.1) (q3 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,b4 d l <= 1/\b4 d l+b4 (a.c&&&b.c) l=b4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Nk h1 h2 h3 h4 h5 h6
    have s:b4 a.nc l=1^^^(b4 a.a l|||b4 a.b l):=by
     rw [ha.hnc,ha.hc,H6,G3 _ _ hl,o9]
    have r:b4 b.nc l=1^^^(b4 b.a l|||b4 b.b l):=by
     rw [hb.hnc,hb.hc,H6,G3 _ _ hl,o9]
    have y:b4 a.c l=b4 a.a l|||b4 a.b l:=by rw [ha.hc,o9]
    have x:b4 b.c l=b4 b.a l|||b4 b.b l:=by rw [hb.hc,o9]
    simpa [d,zc,o9,r7,s,r,y,x] using t
   have i:=k5 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k5 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Y5 lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b4 (pz - d) l=b4 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Li {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:F}
  (ha:c5 M pairs lanes a) (hb:c5 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b4 (a.c&&&b.c) l <= b4 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,ac,r7,o9]
 . exact Lx h1 h2 h3 h4
 . exact Mh h1 h2 h3 h4
lemma Qd (M p q a b z:ℕ) (hz:z ∈ d9 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ql (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f1 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f1,Finset.mem_filter,Finset.mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma A0 (M p q a b z:ℕ) (hz:z ∈ d9 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Pn (M p q a b z:ℕ) (hz:z ∈ d9 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma z3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List F} (i:∀ w ∈ ws,c5 M pairs lanes w)
  (h:g9 (d9 M) (f1 M) target nu zs (ws.map F.tt).toFinset) :
  b5 true ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k6,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have e:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=Kz (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (Qd M pairs[r].1 pairs[r].2) (Ql M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [k9 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s1.testBit r=true at f;rw [k9 (i w hw)] at f;simp [hr] at f
lemma M8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List F} (f:∀ w ∈ ws,c5 M pairs lanes w)
  (h:g9 (d9 M) (f1 M) target 0 zs (ws.map F.tt).toFinset) :
  b5 false ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k6,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have i:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=La (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (A0 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [k8 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at e;rw [k8 (f w hw)] at e;simp [hr] at e
lemma x9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List F} (m:(ws.map F.tt).Nodup)
  (j:∀ w ∈ ws,c5 M pairs lanes w)
  (h:g9 (d9 M) (f1 M) target nu zs (ws.map F.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  b5 false ws=2^pairs.length - 1:=by
 have e:=m2 h;rw [List.toFinset_card_of_nodup m,List.length_map,hc] at e;have i:zs.length=k:=by omega
 apply ar;intro r;rw [k6,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true];have l:=hp _ (List.getElem_mem hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=M7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (A0 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup m,List.length_map,hc,i])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [k8 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(d7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at f;rw [k8 (j w hw)] at f;simp [hr] at f
theorem M0 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),g9 (d9 M) (f1 M) target nu zs s->s.card=zs.length ->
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
      obtain ⟨w,hw,hd⟩:=M7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (A0 M pairs[r].1 pairs[r].2) t k
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases A0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases A0 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases Pn M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=M7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (A0 M pairs[r].1 pairs[r].2) t k
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩;rw [zi,Nat.testBit_xor,Nat.testBit_xor,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma X9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List F) (h:∀ w ∈ ws,c5 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map F.tt).toFinset) (hS:S ⊆ (ws.map F.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  p5 (2^pairs.length - 1) ws=true:=by
 rw [O4,af]
 set m60:=2^pairs.length - 1
 set once:=m60^^^f6 ws
 have y:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z0:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [h8,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have l:=e.2;rw [k8 (h w hw)] at l
  split_ifs at l with hr
  rw [af,Bool.not_eq_true'] at l;have j:w.s1.testBit r=true:=by rw [k9 (h w hw)];simp [hr,l.1,l.2]
  have k:(f6 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,au,hr,decide_true] at ho
   cases hd:(f6 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [k9 (h w' hw')];simp [hr,f,i]
    have p:=G6 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [k9 (h w' hw')];simp [hr,f,i]
    have p:=G6 ws r k w hw w' hw' j hw'_s1;rw [<- p,l.1] at f;cases f
 have x:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z0:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [h8,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have m:=e.2;rw [r6 (h w hw)] at m
  split_ifs at m with hr
  rw [af,Bool.not_eq_true'] at m;have j:w.s1.testBit r=true:=by rw [k9 (h w hw)];simp [hr,m.1,m.2]
  have k:(f6 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,au,hr,decide_true] at ho
   cases hd:(f6 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [k9 (h w' hw')];simp [hr,f,i]
    have p:=G6 ws r k w hw w' hw' j hw'_s1;rw [<- p,m.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [k9 (h w' hw')];simp [hr,f,i]
    have p:=G6 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw;unfold A6;rw [ad]
   by_cases h1:land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp q (y w hw h1) (x w hw h2)
 . rw [Nat.beq_eq];apply ar;intro r;rw [Ml,au]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true];rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_left.mp q hu (x w hw o))
       unfold v0;simp only [s,↓reduceIte]
       by_cases t:beq (land once w.s0) 0=true
       . simp only [t,↓reduceIte];rw [k9 (h w hw)];simp [hr,f,i]
       . simp only [t,ac,↓reduceIte];rw [k8 (h w hw)];simp [hr,f,i]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold v0;simp only [t,↓reduceIte]
       by_cases s:beq (land once w.a0) 0=true
       . simp only [s,↓reduceIte];rw [k9 (h w hw)];simp [hr,f,i]
       . simp only [s,ac,↓reduceIte];rw [r6 (h w hw)];simp [hr,f,i]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(v0 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=List.any_eq_true.mp ha;unfold v0 at n
       split_ifs at n
       . rw [k9 (h w hw)] at n;simp [hr] at n
       . rw [r6 (h w hw)] at n;simp [hr] at n
       . rw [k8 (h w hw)] at n;simp [hr] at n
lemma M4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List F} (l:(ws.map F.tt).Nodup)
  (j:∀ w ∈ ws,c5 M pairs lanes w)
  (h:g9 (d9 M) (f1 M) target nu zs (ws.map F.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  p5 (2^pairs.length - 1) ws=true:=by
 have f:=m2 h;rw [List.toFinset_card_of_nodup l,List.length_map,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=x9 hp l j h (Nat.le_refl _) (by omega);refine X9 ws j (ws.map F.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [k6,au] at i;simp only [hr,decide_true,List.any_eq_true] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [k8 (j w hw)] at e;simp only [hr,↓reduceDIte,af,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    M0 hp zs nu (ws.map F.tt).toFinset h (by rw [List.toFinset_card_of_nodup l,List.length_map,hc,o])
   exact X9 ws j R S hR hS m p
lemma Mm {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:F} {r:List F} (z:((nw::r).map F.tt).Nodup)
  (q:∀ w ∈ nw::r,c5 M pairs lanes w)
  (h:g9 (d9 M) (f1 M) target nu zs ((nw::r).map F.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (beq (lor (b5 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (b5 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=m2 h;rw [List.toFinset_card_of_nodup z,List.length_map,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map F.tt).toFinset/\S ⊆ ((nw::r).map F.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=x9 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map F.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [k6,au] at p;simp only [hi,decide_true,List.any_eq_true] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [k8 (q w hw)] at n;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at n;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact M0 hp zs nu _ h (by rw [List.toFinset_card_of_nodup z,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,c5 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length <= i->(b5 true r).testBit i=false:=fun i hi=>by
  rw [k6];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [k9 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [ad,Nat.beq_eq,Nat.beq_eq]
 by_cases t:nw.tt ∈ R
 . left;apply ar;intro i;rw [g5,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [k8 e];simp [hi,m,l]
       . left;rw [k6,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [k9 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp z0 t)
       . left;rw [k6,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [k9 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [k8 e];simp [hi]
 . right;apply ar;intro i;rw [g5,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [k6,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [k9 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [r6 e];simp [hi,m,l]
       . left;rw [k6,List.any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [k9 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [r6 e];simp [hi]
lemma Z5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:F} {r:List F} (z1:((nw::kw::r).map F.tt).Nodup)
  (t:∀ w ∈ nw::kw::r,c5 M pairs lanes w)
  (h:g9 (d9 M) (f1 M) target nu zs ((nw::kw::r).map F.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  t7 (2^pairs.length - 1) (b5 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=m2 h;rw [List.toFinset_card_of_nodup z1,List.length_map,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map F.tt).toFinset/\S ⊆ ((nw::kw::r).map F.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=x9 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map F.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [k6,au] at v;simp only [hi,decide_true,List.any_eq_true] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [k8 (t w hw)] at m;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at m;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact M0 hp zs nu _ h (by rw [List.toFinset_card_of_nodup z1,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,c5 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length <= i->(b5 true r).testBit i=false:=fun i hi=>by
  rw [k6];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [k9 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (b5 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply ar;intro i;rw [g5,g5,aq,aq,au]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,ad];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte,ac];rw [k8 e];simp [hi,p,o]
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte,ac];rw [k8 f];simp [hi,p,o]
        . left;left;rw [k6,List.any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [k9 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,ac];rw [r6 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,ac];rw [r6 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [k6,List.any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [k9 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (Nat.le_of_not_lt hi),al]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,ac]
    . rw [r6 e,r6 f];simp [hi]
    . rw [r6 e,k8 f];simp [hi]
    . rw [k8 e,r6 f];simp [hi]
    . rw [k8 e,k8 f];simp [hi]
 unfold t7;simp only [a1,c6,ad,Nat.beq_eq]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>Finset.disjoint_left.mp l z) (by simp) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>Finset.disjoint_left.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma M9 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List F}
  (k:(ws.map F.tt).Nodup)
  (h:g9 (d9 M) (f1 M) target nb.toNat zs (ws.map F.tt).toFinset) (t:zs.length <= 1) :
  r4 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=G5 k h;simp [r4,c6,ha]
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
     simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz;rcases r with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [r4,c6,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [r4,c6,ad,Nat.beq_eq,h8];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [r4,c6,ad,Nat.beq_eq,g5];right;rw [h1,h2,Nat.or_comm,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ Finset.mem_union_right _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map F.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=G5 k hs';simp only [f1,Finset.mem_filter,Finset.mem_singleton] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [r4,c6,hx,u]
lemma Y8 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List F}
  (qd:(ws.map F.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (qb:target≠0) (qa:target≠M)
  (h:g9 (d9 M) (f1 M) target nb.toNat zs (ws.map F.tt).toFinset) (hle:zs.length <= 2) :
  v2 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,aq,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length <= 1
 . have zu:=M9 qd h h1
   cases ws with
   | nil=>simp [r4] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [v2,r4] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [r4,c6,ad,Nat.beq_eq] at zu;simp only [v2,a1,c6,ad,Nat.beq_eq];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [r4] at zu
 . have zw:zs.length=2:=by omega
   have zc:=m2 h;rw [List.toFinset_card_of_nodup qd,List.length_map,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have qv:∃ isU1 isU2 s1 i1,
      isU1.toNat+isU2.toNat <= nb.toNat /\
      p0 (d9 M) (f1 M) isU1 (ws.map F.tt).toFinset z1 s1 /\
      p0 (d9 M) (f1 M) isU2 s1 z2 i1/\i1={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨i1,⟨zh,zb⟩ | ⟨qu,zh,zb⟩⟩⟩ | ⟨qw,hs1,⟨i1,⟨zh,zb⟩ | ⟨qu,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,i1,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,i1,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,i1,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,i1,by cases nb <;> simp at qw qu,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,i1,zf,⟨A1,rest1,s,qk,hs0,rfl⟩,⟨A2,zp,o,qj,hs1,rfl⟩,zb⟩:=qv;have qr:z2 ∉ zp:=fun hm=>qj (hs1 ▸ Finset.mem_union_right _ hm)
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
       have z0:=j a (qs ▸ zr x (by simp));simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at za;rcases qf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       obtain ⟨w,hw,zi⟩:=ze;simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l
       have zg:target=z1&&&w\/target=z1|||w:=by
        rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply ar;intro r;simp only [ap,aq];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [v2,a1,c6,ad,Nat.beq_eq,h8,g5];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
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
        simp only [v2,a1,c6,ad,Nat.beq_eq,h8,g5,q1];rcases zl with he | he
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
        obtain ⟨w,hw,zi⟩:=ze;simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at l
        have zg:target=z1&&&w\/target=z1|||w:=by
         rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [v2,a1,c6,ad,Nat.beq_eq,h8,g5,q1];rcases qp with rfl | rfl <;> rcases hw with rfl | rfl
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
       simp only [d9,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at za l
       have zg:target=z1&&&c\/target=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [v2,a1,c6,ad,Nat.beq_eq,h8,g5]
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
def g0 (ws:List F) (l:ℕ):ℕ:=(ws.map fun w=>b4 w.c l).sum
lemma Lp {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List F} (k:(ws.map F.tt).Nodup) (i:∀ w ∈ ws,c5 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g0 ws l <= ((ws.map F.tt).toFinset.filter (fun t=>e9 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g0]
 | cons w e ih =>
  have hnd':=List.nodup_cons.mp k;have f:=i w (by simp);have h:∀ x ∈ e,c5 M pairs lanes x:=fun x hx=>i x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(o4 f).2 l hl;simp only [g0,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (e.map F.tt).toFinset.filter (fun t=>e9 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:e9 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem j];unfold g0 at iht;omega
  . have n:b4 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def p3 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List F):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b4 pz l <= 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu <= 1 /\
   k7 (d9 M_l) (f1 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,i5 M_l av (w.tt&&&M_l)) /\
   b4 pz l+lb_l+g0 ws l=32+u+k
lemma Ly {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List F}
  (h:p3 avM_fn lanes k nu2 pz ws) (hle:nu1 <= nu2) :
  p3 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma C3 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ i8 (d9 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List F}
  (z1:(ws.map F.tt).Nodup) (x:∀ w ∈ ws,c5 M pairs lanes w)
  (j:p3 avM_fn lanes k nu pz ws)
  (z:g9 (d9 M) (f1 M) target nu zs (ws.map F.tt).toFinset) (hle:zs.length <= k) :
  pz&&&f9 lanes.length=f9 lanes.length:=by
 rw [v7 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map F.tt).toFinset,i5 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=X1 e o n zs nu (ws.map F.tt).toFinset av z i;have f:=Z4 q v
 have hge_lb:(lanes.getD l (0,0)).2 <= u+m:=by
  by_contra hlt
  exact z0 (H4 f (by omega) y)
 have hfc:=Lp z1 x hl;omega
lemma Ll {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List F} {a b:F} :
  ∀ (l1 acc:List F) (accCut:ℕ) (e:List F) (c:i0),
   (c ∈ i6 j m60 i d f sz ls pz ws a b (d7 d a) (d7 d b)
      (lor accCut (b5 d l1)) (g1 k (l1.reverse++acc) e) e false \/
    c ∈ i6 j m60 i d f sz ls pz ws a b (d7 d a) (d7 d b)
      (lor accCut (b5 d l1)) (g1 k (l1.reverse++acc) e) e true) ->
   c ∈ i7 j m60 i d f sz ls pz ws a (d7 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,i7,List.mem_append,List.reverse_nil,x0,g5,Nat.or_zero] at hc ⊢;rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,i7,List.mem_append];right;apply ih (y::acc) (lor accCut (d7 d y)) e c;simpa [List.reverse_cons,List.append_assoc,l8,g5,Nat.or_assoc] using hc
lemma Lm {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List F} {a b:F} :
  ∀ (l0 acc:List F) (accCut:ℕ) (l1 e:List F) (c:i0),
   (c ∈ i6 i m60 h d f sz ls pz ws a b (d7 d a) (d7 d b)
      (lor (lor accCut (b5 d l0)) (b5 d l1)) (g1 (l0.reverse++acc) l1.reverse e) e false \/
    c ∈ i6 i m60 h d f sz ls pz ws a b (d7 d a) (d7 d b)
      (lor (lor accCut (b5 d l0)) (b5 d l1)) (g1 (l0.reverse++acc) l1.reverse e) e true) ->
   c ∈ g8 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [List.nil_append,g8,List.mem_append,List.reverse_nil,x0,g5,Nat.or_zero] at hc ⊢;left;exact Ll l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [List.cons_append,g8,List.mem_append];right;apply ih (y::acc) (lor accCut (d7 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,l8,g5,Nat.or_assoc] using hc
lemma Mr {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List F} {a:F} :
  ∀ (l0 acc:List F) (accCut:ℕ) (e:List F) (c:i0),
   c ∈ z8 i m60 h f sz ls pz ws a (lor accCut (b5 false l0)) ((l0.reverse++acc).reverse++e) e ->
   c ∈ r5 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,r5,List.mem_append,List.reverse_nil,x0,g5,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,r5,List.mem_append];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [List.reverse_cons,List.append_assoc,l8,d7,g5,Nat.or_assoc] using hc
lemma Ad {l1 l2:List F} (hp:l1.Perm l2) (l:ℕ):g0 l1 l=g0 l2 l :=
 (hp.map _).sum_eq
lemma Ky {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List F} {a b nw:F} (n:Bool)
  (m:c5 M pairs lanes a) (o:c5 M pairs lanes b)
  (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt)
  (za:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b))
  (zl:nw.tt ∈ d9 M a.tt b.tt)
  (y:ws.Perm (a::b::r))
  (zb:p3 avM_fn lanes (k+1) nu pz ws)
  (zh:∀ l < lanes.length,32 <= b4 pz l)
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
  p3 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b4 pz0 l <= 62 /\
   b4 pz0 l+b4 nw.c l=b4 pz l+b4 (a.c&&&b.c) l):=by
 have h:=o4 m;have i:=o4 o;have zj:a.c&&&b.c < 64^lanes.length:=q6 h.1
 have zk:nw.c < 64^lanes.length:=by
  rw [za];cases n <;> simp only [↓reduceIte,ac]
  . exact q3 (q3 m.ha.1 o.ha.1) (q6 m.hb.1)
  . exact q3 (q6 m.ha.1) (q3 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,b4 nw.c l <= 1:=by
  intro l hl;rw [za];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,ac,r7,o9]
  . exact Mw h1 h2 h3 h4
  . exact Nb h1 h2 h3 h4
 have zd:∀ l < lanes.length,b4 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw [r7];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (I1 h1 h2).1
 have zi:=M3 lanes.length pz (a.c&&&b.c) zb.1 zj (fun l hl=>by
  have:=(zb.2 l hl).1;have:=zd l hl;omega)
 have p:=k5 lanes.length (pz+(a.c&&&b.c)) nw.c zi.1 zk (fun l hl=>by
  rw [zi.2 l hl];have:=zh l hl;have:=z l hl;omega)
 have zx:=Li m o n
 have e:∀ l < lanes.length,b4 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= b4 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b4 ((pz+(a.c&&&b.c)) - nw.c) l+b4 nw.c l=b4 pz l+b4 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zi.2 l hl];have zr:=(zb.2 l hl).1;have h32:=zh l hl;have hcz:=z l hl;have hle_cz:b4 (a.c&&&b.c) l <= b4 nw.c l:=by rw [za];exact zx l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu <= 1 /\
    k7 (d9 M_l) (f1 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),i5 M_l av' (w.tt&&&M_l)) /\
    b4 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g0 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zo,z2,f,heq⟩:=zb.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have z1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:g0 ws l=b4 a.c l+b4 b.c l+g0 r l:=by
   rw [Ad y l];simp only [g0,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g0 (nw::r) l=b4 nw.c l+g0 r l:=by
   simp only [g0,List.map_cons,List.sum_cons]
  have ⟨_,_,zg⟩:=e l hl;have zu:=(h.2 l hl).1;have zt:=(i.2 l hl).1
  by_cases v:b4 a.c l=0/\b4 b.c l=0
  . rcases Y3 av (f a s) (f b q) zl with z0 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zo,X8 z2,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact z0
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (z1 w zf)
      . have zv:b4 (a.c&&&b.c) l=0:=by rw [r7,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zo,Y1 z2 ha' hb' hab' hz',?_,?_⟩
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
      . have zv:b4 (a.c&&&b.c) l=0:=by rw [r7,v.1,v.2];rfl
        omega
  . have zn:b4 a.c l=1\/b4 b.c l=1:=by omega
    have z0:i5 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zn with zq | zp
     . rcases (q8 _ _).mp ((h.2 l hl).2 zq) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [p9,h0];left;simp
         . rw [q4,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [p9,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b q
         . rw [q4,h1,Nat.or_comm,w3 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (q8 _ _).mp ((i.2 l hl).2 zp) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [p9,h0];left;simp
         . rw [q4,h0,Nat.or_zero];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [p9,h1,Nat.and_assoc,Nat.and_self];exact f a s
         . rw [q4,h1,w3 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,zo,z2,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
      . exact z0
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (z1 w zf)
    . have hrel:=(Mv zu zt).2 zn;rw [r7] at zg;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have zs:=k5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zs.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zp:=(i.2 l hl).1;rw [zs.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ze:g0 (nw::b::r) l=b4 b.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zc.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;rw [zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have ze:g0 (nw::a::r) l=b4 a.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zm:=k5 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zc.1 i.1
    (fun l hl=>by rw [zc.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zm.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;have zp:=(i.2 l hl).1;rw [zm.2 l hl,zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ze:g0 (nw::a::b::r) l=b4 a.c l+b4 b.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
lemma Le {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (v:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List F} {a nw:F}
  (z2:c5 M pairs lanes a)
  (z0:nw.tt=M^^^a.tt) (za:nw.c=a.c)
  (z:nw.tt ∈ f1 M a.tt)
  (t:ws.Perm (a::r))
  (n:p3 avM_fn lanes (k+1) 1 pz ws)
  (j:∀ l < lanes.length,32 <= b4 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  p3 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b4 pz0 l <= 62/\b4 pz0 l=b4 pz l - b4 a.c l):=by
 have h:=o4 z2
 have e:=k5 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 <= 1 /\
    k7 (d9 M_l) (f1 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),i5 M_l av' (w.tt&&&M_l)) /\
    b4 (pz - a.c) l+lb_l+g0 (nw::r) l=32+u'+k:=by
  intro l hl
  have z1:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,s,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=t.mem_iff.mpr (by simp);have q:∀ x ∈ r,x ∈ ws:=fun x hx=>t.mem_iff.mpr (by simp [hx])
  have hsum_ws:g0 ws l=b4 a.c l+g0 r l:=by
   rw [Ad t l];simp only [g0,List.map_cons,List.sum_cons]
  have hsum_nwr:g0 (nw::r) l=b4 a.c l+g0 r l:=by
   simp only [g0,List.map_cons,List.sum_cons,za]
  have hca1:=(h.2 l hl).1;have zc:=j l hl;rw [e.2 l hl]
  by_cases hca0:b4 a.c l=0
  . rcases Y4 (v _ z1) av (f a m) z with o | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,X8 s,?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact o
      . rw [hwa];exact f a m
      . exact f w (q w y)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Y2 s ha' hz',?_,by omega⟩;intro w hw;simp only [List.mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [hwa];rcases f a m with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases f w (q w y) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':b4 a.c l=1:=by omega
    have o:i5 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z0,C6 (v _ z1)];rcases (q8 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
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
 . have zb:=k5 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have zc:=j l hl;have hca:=(h.2 l hl).1;rw [zb.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g0 (nw::a::r) l=b4 a.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   rw [e.2 l hl] at heq';omega
lemma Z6 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List F} {zlo zhi:ℕ}
  (e:∀ w ∈ ws,c5 M pairs lanes w)
  (hlo:∀ r,pairs.length <= r->zlo.testBit r=false)
  (hhi:∀ r,pairs.length <= r->zhi.testBit r=false)
  (h:lor (a8 ws) (land zlo (xor zlo zhi))=2^pairs.length - 1) :
  lor (a8 ws) (xor zlo zhi)=2^pairs.length - 1:=by
 apply ar;intro r;rw [g5,aq,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,ad];have hb:=congrArg (fun x=>x.testBit r) h;rw [g5,h8,aq,ap,au] at hb;simp only [hr,decide_true,ad,af] at hb;rcases hb with h1 | ⟨_,h2⟩
   . exact Or.inl h1
   . exact Or.inr h2
 . simp only [hr,decide_false]
   have h1:(a8 ws).testBit r=false:=by
    rw [l3,k6];simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [k8 (e w hw)];simp [hr]
   have h2:(xor zlo zhi).testBit r=false:=by
    rw [q1,Nat.testBit_xor,hlo r (Nat.le_of_not_lt hr),hhi r (Nat.le_of_not_lt hr)];rfl
   rw [h1,h2];rfl
theorem M6 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (allowKeep:Bool) (l:ℕ->ℕ->List F->Bool) (ws:List F)
  (z:∀ w ∈ ws,c5 M pairs lanes w)
  (z2:sz <= f) (zc:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem e,
   ws=e.reverse++rem ->
   (r5 M (2^pairs.length - 1) i f sz ls pz ws rem e (a8 e)).any (fun s=>l s.ls s.pz s.ws)=true ->
    y3 M (2^pairs.length - 1) i (a8 ws) ls pz allowKeep l ws rem e=true:=by
 have v:ble sz f=true:=Nat.ble_eq.mpr z2;intro rem;induction rem with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro e u h;simp only [r5,ao,ad] at h;change b7 _ (y3 M (2^pairs.length - 1) i (a8 ws) ls pz allowKeep l ws m (a::e))=true;rw [c6,ad];rcases h with h1 | h2
  . left;unfold z8 at h1
    cases hp':x3 ls a.tt (xor M a.tt)
    . simp only [hp',ah,↓reduceIte,List.any_nil,ac] at h1
    cases hg':beq (land (Nat.sub pz a.c) i) i
    . simp only [hp',hg',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    cases hf':q5 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    simp only [hp',hg',hf',ag,ac,↓reduceIte,ao,j3,List.any_cons,List.any_nil,Bool.or_false,v,ai,<- zc,l3,ad] at h1;simp only [a1,c9,i9,c6,l3]
    have o:beq (lor (b5 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have y:a ∈ ws:=u ▸ by simp
     have n:=z a y
     have za:∀ r,pairs.length <= r->(b5 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [aq,k6,k9 n]
      have h1:ws.any (fun w=>(d7 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [k8 (z w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (b5 false e) (b5 false m)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (b5 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx t;apply ar;intro r;rw [g5,au]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases t with rfl | t
         . rw [aq,au];simp [hr]
         . rw [<- g5,t,au];simp [hr]
        rw [<- hx] at q
        have p:b5 false ws|||a.s1=((b5 false e|||b5 false m)|||a.a0)|||a.s0:=by
         rw [u,w4,N7,l8,<- Na n];apply ar;intro j;simp only [aq,d7,c9]
         cases (b5 false e).testBit j <;> cases (b5 false m).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [p];exact q
      . simp only [hr,decide_false];exact za r (Nat.le_of_not_lt hr)
     apply Nat.beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ae.mp hd).1;exact k _ rfl (Or.inl (Nat.beq_eq.mp hb))
     . have hb:=(ae.mp (ae.mp hk).1).2;exact k _ rfl (Or.inr (Nat.beq_eq.mp hb))
    simp only [o,hp',hg',hf',↓reduceIte];rw [ad];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ae.mp hd;simp only [hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ae.mp hk;obtain ⟨h2',zb⟩:=ae.mp h1';obtain ⟨ha,z0⟩:=ae.mp h2';simp only [ha,z0,zb,hn,↓reduceIte]
  . right
    have z1:a8 (a::e)=lor (a8 e) a.s0:=by
     change a.s0|||a8 e=a8 e|||a.s0;exact Nat.or_comm _ _
    rw [<- z1] at h2;exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
theorem My {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List F->Bool) (ws:List F)
  (zi:(ws.map F.tt).Nodup) (z:∀ w ∈ ws,c5 M pairs lanes w) (zh:Nat.succ sz=e) :
  (g8 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   E0 M (2^pairs.length - 1) f (shiftRight f 5) (a8 ws) ls pz o ws (d8 ws)=true:=by
 have za:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have z2:ble sz e=true:=Nat.ble_eq.mpr (by omega);have z1:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have zd:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have zc:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zh;have zb:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i6 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (lor (a5 k) (a5 l)) (g1 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   g6 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true /\
   w7 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:c5 M pairs lanes a:=z a (q ▸ by simp)
  have m:c5 M pairs lanes b:=z b (q ▸ by simp)
  cases p <;> (
   unfold i6 at h
   simp only [ac,↓reduceIte,za,z2,z1,zd,zc,zb,
    ah,ai,aj,ak,al,an,j6] at h
   first
   | (
    cases j:g6 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j0 (land a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j3,j4,ad] at h)
   | (
    cases j:g6 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j1 M (lor a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j3,j4,ad] at h)
   refine ⟨j,?_⟩;simp only [w7,ac,↓reduceIte];rw [a1];apply g4 t;rw [a1,a1,a1,a1,a1,c6,c6,c6,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- j6] at hb;apply g4 hb;apply g4 hf;rw [a1,a1]
     (first | unfold g2 | unfold g3);simp only [a1,i9,i3];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ae.mp h2;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zg,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- j6] at hb;apply g4 hb;rw [a1];apply g4 zg;rw [a1,a1];simp only [<- j6] at v;apply g4 v
     first
     | (have hd:=v6 (2^pairs.length - 1) (f2 f false a b) a k l (d8 i);simp only [f2,ac,↓reduceIte,i3] at hd;rw [<- hd] at u)
     | (have hd:=v6 (2^pairs.length - 1) (f2 f true a b) a k l (d8 i);simp only [f2,ac,↓reduceIte,i3] at hd;rw [<- hd] at u)
     apply g4 u;apply g4 hf;(first | unfold g2 | unfold g3);simp only [a1,i9,i3];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ae.mp h3;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zf,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- j6] at hb;apply g4 hb;rw [a1];apply g4 zf;rw [a1,a1];simp only [<- j6] at v;apply g4 v
     first
     | (have hd:=v6 (2^pairs.length - 1) (f2 f false a b) b k l (d8 i);simp only [f2,ac,↓reduceIte,i3] at hd;rw [<- hd] at u)
     | (have hd:=v6 (2^pairs.length - 1) (f2 f true a b) b k l (d8 i);simp only [f2,ac,↓reduceIte,i3] at hd;rw [<- hd] at u)
     apply g4 u;apply g4 hf;(first | unfold g2 | unfold g3);simp only [a1,i9,i3];exact hn
   . right;right;right;obtain ⟨z0,h2'⟩:=ae.mp h4;obtain ⟨y,hn⟩:=ae.mp h2'
     first
     | (
      have hc:=(G4 (f2 f false a b) a b k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (a8 ws) (xor (land a.lo b.lo) (land a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Z6 z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [h8,ap,n.hlo,m.hlo,o7,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [h8,ap,n.hhi,m.hhi,o6,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g4 ze)
     | (
      have hc:=(G4 (f2 f true a b) a b k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (a8 ws) (xor (lor a.lo b.lo) (lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Z6 z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g5,aq,n.hlo,m.hlo,o7,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g5,aq,n.hhi,m.hhi,o6,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g4 ze)
     rw [a1];apply g4 y;rw [a1];apply g4 z0;apply g4 hf;rw [a1];(first | unfold g2 | unfold g3);simp only [a1,i9,i3];exact hn)
 unfold E0
 exact M5 M (2^pairs.length - 1) f e sz ls pz o ws zi _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x false a b k l i q h;exact ⟨hp,by simpa only [w7,a1,ac,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x true a b k l i q h;exact ⟨hp,by simpa only [w7,a1,↓reduceIte] using hd⟩)
theorem Mx (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List F->Bool) (ws:List F)
  (zb:(ws.map F.tt).Nodup) :
  (g8 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   D9 m m60 f (shiftRight f 5) ls pz n ws (d8 ws)=true:=by
 have z:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have y:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have x:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z1:beq e e=true:=Nat.beq_eq.mpr rfl;have z0:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i6 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a5 k) (a5 l)) (g1 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g6 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   w6 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold i6 at h
   simp only [ac,↓reduceIte,z,y,x,z1,z0,
    ah,ai,aj,ak,al,an,j6] at h
   first
   | (
    cases j:g6 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j0 (land a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j3,j4,ad,Bool.or_false] at h)
   | (
    cases j:g6 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j1 m (lor a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j3,j4,ad,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [w6,ac,↓reduceIte];rw [a1];apply g4 p;rw [a1,a1,a1,a1,a1,c6,c6,ad,ad];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=ae.mp h1;obtain ⟨hb,u⟩:=ae.mp h1';obtain ⟨v,hn⟩:=ae.mp h2';rw [a1];simp only [<- j6] at hb;apply g4 hb;rw [a1];simp only [<- j6] at u;rw [<- c6] at u;apply g4 u
     first
     | (have hd:=G7 m60 (f2 f false a b) k l (d8 i);simp only [f2,ac,↓reduceIte,i3] at hd;rw [<- hd] at v)
     | (have hd:=G7 m60 (f2 f true a b) k l (d8 i);simp only [f2,ac,↓reduceIte,i3] at hd;rw [<- hd] at v)
     apply g4 v;apply g4 hf;(first | unfold g2 | unfold g3);simp only [a1,i9,i3];exact hn
   . right;left;obtain ⟨za,h2'⟩:=ae.mp h2;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(v8 (f2 f false a b) a k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(v8 (f2 f true a b) a k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g4 q;rw [a1];apply g4 za;apply g4 hf;rw [a1]
     (first | unfold g2 | unfold g3);simp only [a1,i9,i3];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=ae.mp h3;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(v8 (f2 f false a b) b k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(v8 (f2 f true a b) b k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g4 q;rw [a1];apply g4 z2;apply g4 hf;rw [a1]
     (first | unfold g2 | unfold g3);simp only [a1,i9,i3];exact hn)
 unfold D9
 exact M5 m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [w6,a1,ac,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [w6,a1,↓reduceIte] using hd⟩)
theorem Mz (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List F->Bool) (ws:List F)
  (z2:(ws.map F.tt).Nodup) (hsz:Nat.succ sz < e) :
  (g8 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   E1 k m60 f (shiftRight f 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) n ws (d8 ws)=true:=by
 have x:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have v:ble sz e=true:=Nat.ble_eq.mpr (by omega);have u:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (i6 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a5 l) (a5 m)) (g1 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g6 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   w8 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold i6 at h
   simp only [ac,↓reduceIte,x,v,u,z,y,
    ah,ai,aj,ak,al,an,j6] at h
   first
   | (
    cases i:g6 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j0 (land a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j3,j4,ad] at h)
   | (
    cases i:g6 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j1 k (lor a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j3,j4,ad] at h)
   refine ⟨i,?_⟩;simp only [w8,ac,↓reduceIte];rw [a1];apply g4 p;rw [a1,a1,a1,a1,c6,c6,c6,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- j6] at hb;apply g4 hb;apply g4 hf;rw [a1,a1]
     (first | unfold g2 | unfold g3);simp only [a1,i9,i3];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ae.mp h2;obtain ⟨z1,hb⟩:=ae.mp h1';simp only [<- j6] at hb;apply g4 hb;rw [a1];apply g4 z1;apply g4 hf;rw [a1,a1]
     (first | unfold g2 | unfold g3);simp only [a1,i9,i3];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ae.mp h3;obtain ⟨z0,hb⟩:=ae.mp h1';simp only [<- j6] at hb;apply g4 hb;rw [a1];apply g4 z0;apply g4 hf;rw [a1,a1]
     (first | unfold g2 | unfold g3);simp only [a1,i9,i3];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=ae.mp h4;rw [a1];apply g4 t;apply g4 hf;rw [a1,a1]
     (first | unfold g2 | unfold g3);simp only [a1,i9,i3]
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=ae.mp h2';exact g4 za hn)
 unfold E1
 exact M5 k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [w8,a1,ac,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [w8,a1,↓reduceIte] using hd⟩)
theorem Mu {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (m k:ℕ) (nb:Bool) (st0:i0)
  (p:(st0.ws.map F.tt).Nodup) (n:∀ w ∈ st0.ws,c5 M pairs lanes w)
  (s:st0.ws.length <= k+4) :
  (r0 target st0.ws||(j7 M (2^pairs.length - 1) (f9 lanes.length) (k+2) (nb,st0)).any
   (fun q=>i4 M target m (2^pairs.length - 1) (f9 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i4 M target m (2^pairs.length - 1) (f9 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))=true:=by
  rw [t1];exact Nat.ble_eq.mpr s
 cases nb
 . unfold i4 j7;simp only [ac,↓reduceIte,ah,ak,G9];unfold I0;simp only [a1,c6,c9,I3,l3,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases hc:beq (b5 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢
       cases l:beq (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [l,↓reduceIte,ac]
         have x:f8 st0.ws <= Nat.succ (k+2):=by
          rw [t1] at l ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at l;cases l
          omega
         rw [Z9 M (2^pairs.length - 1) (f9 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws x];exact e
       . simp only [l,↓reduceIte];rw [Nat.beq_eq.mp l] at e;rw [H0 M (2^pairs.length - 1) (f9 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold i4 j7;simp only [↓reduceIte,ag,al,G9];unfold I4;simp only [a1,c6,c9,I3,Aq,l3,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases f:beq (f8 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [f,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad] at e ⊢;have r:f8 st0.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at f;cases f
       rw [t1] at r
       cases j:beq (f8 st0.ws) (Nat.succ (k+2))
       . simp only [j,↓reduceIte,ac];have hne0:st0.ws.length≠k+3:=fun he=>by rw [t1,Nat.beq_eq.mpr he] at j;cases j
         cases i:beq (Nat.succ (f8 st0.ws)) (Nat.succ (k+2))
         . simp only [i,↓reduceIte,ac,ad];have hne1:Nat.succ st0.ws.length≠k+3:=fun he=>by rw [t1,Nat.beq_eq.mpr he] at i;cases i
           have v:Nat.succ (f8 st0.ws) < Nat.succ (k+2):=by rw [t1];omega
           rcases e with hb | hu
           . left;exact Mz M (2^pairs.length - 1) (f9 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws p v hb
           . right;rw [<- l3];exact M6 (f9 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [t1];omega) (Nat.ble_eq.mpr (by rw [t1];omega)).symm st0.ws [] rfl hu
         . simp only [i,↓reduceIte,ad];have t:Nat.succ (f8 st0.ws)=Nat.succ (k+2):=Nat.beq_eq.mp i;rcases e with hb | hu
           . left;rw [<- l3];exact My (f9 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz _ st0.ws p n t hb
           . right;rw [<- l3];exact M6 (f9 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [t1];omega) (Nat.ble_eq.mpr (by rw [t1];omega)).symm st0.ws [] rfl hu
       . simp only [j,↓reduceIte,ad];have u:f8 st0.ws=Nat.succ (k+2):=Nat.beq_eq.mp j;rcases e with hb | hu
         . left;rw [u] at hb;exact Mx M (2^pairs.length - 1) (f9 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws p hb
         . right
           have z:false=ble (Nat.succ (f8 st0.ws)) (Nat.succ (k+2)):=by
            cases y:ble (Nat.succ (f8 st0.ws)) (Nat.succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp y;omega
           rw [<- l3];exact M6 (f9 lanes.length) (Nat.succ (k+2)) (f8 st0.ws) st0.ls st0.pz false _ st0.ws n (by omega) z st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (b5 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢;rw [Nat.beq_eq.mp f] at e;rw [H0 M (2^pairs.length - 1) (f9 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma Ob {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (qg:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ i8 (d9 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List F}
  (qz:(ws.map F.tt).Nodup) (qw:∀ w ∈ ws,c5 M pairs lanes w)
  (qq:p3 avM_fn lanes (k+3) nb.toNat pz ws)
  (xy:l4 (d9 M) (f1 M) target nb.toNat ls zs (ws.map F.tt).toFinset)
  (yw:zs.length <= k+3) (ue:ws.map F.tt≠[target]) :
  ∃ (c:i0) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     b5 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ g8 M (2^pairs.length - 1) (f9 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ g8 M (2^pairs.length - 1) (f9 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ r5 M (2^pairs.length - 1) (f9 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,c5 M pairs lanes w) /\
    p3 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l4 (d9 M) (f1 M) target nb'.toNat c.ls zs' (c.ws.map F.tt).toFinset:=by
 have yt:=m1 xy
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=G5 qz xy;exact absurd (by simp [hx]) ue
 | cons z zs' =>
  let m60:=2^pairs.length - 1;let gd:=f9 lanes.length
  have qo:∀ l < lanes.length,32 <= b4 pz l :=
   (v7 lanes.length pz qq.1).mp (C3 qg qz qw qq yt yw)
  have hle':zs'.length <= k+2:=by simp only [List.length_cons] at yw;omega
  have zt:∀ (nu_c:ℕ) (f:Finset ℕ) (zo:g9 (d9 M) (f1 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List F),
    (cws.map F.tt).Nodup->(∀ w ∈ cws,c5 M pairs lanes w) ->
    (cws.map F.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ x2 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zo chkT chkS cls cpz cws hnc q z1 hT hS;unfold x2;cases chkT
   . simp only [ac,↓reduceIte]
     cases chkS
     . simp
     . have hd:=M4 hp hnc q (z1 ▸ zo) hle' (hS rfl);simp [hd,m60]
   . have h0:=x9 hp hnc q (z1 ▸ zo) hle' (hT rfl);simp [h0,m60]
  rcases xy with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,yn,rfl,hz⟩,qt,qh,hs,rfl⟩,ze⟩ |
            ⟨ub,⟨A,f,⟨a_tt,rfl,hz⟩,qt,qh,hs,rfl⟩,ze⟩⟩
  . have zo:=m1 ze;have qk:z ∉ f:=fun hm=>qh (hs ▸ Finset.mem_union_right _ hm);have qc:=m2 zo;rw [Finset.card_insert_of_notMem qk] at qc;have qv:a_tt ∈ ws.map F.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));have ym:b_tt ∈ ws.map F.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨wa,xi,rfl⟩:=List.mem_map.mp qv;obtain ⟨wb,xh,rfl⟩:=List.mem_map.mp ym;have yp:wa≠wb:=fun he=>yn (congrArg F.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:F} {l0 l1 o:List F},
      nu_out <= nb.toNat ->
      ws=l0++(a::(l1++(b::o))) ->
      (ws.map F.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ d9 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l4 (d9 M) (f1 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List F,(cws.map F.tt).Nodup->(∀ w ∈ cws,c5 M pairs lanes w) ->
       (cws.map F.tt).toFinset=insert z f->b5 d cws=m60) ->
      ∃ c ∈ g8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,c5 M pairs lanes w) /\
        p3 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l4 (d9 M) (f1 M) target nu_out c.ls zs' (c.ws.map F.tt).toFinset:=by
     intro d nu_out a b l0 l1 o yi qb xu hz' xx zz yl;have m:=m1 zz;let r:=l0++l1++o
     have u:ws.Perm (a::b::r):=by
      rw [qb];have p1:(l0++(a::(l1++(b::o)))).Perm (a::(l0++(l1++(b::o)))):=List.perm_middle
      have p2:(l0++(l1++(b::o))).Perm (b::(l0++l1++o)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=o))
      exact p1.trans (p2.cons a)
     have qa:((a::b::r).map F.tt).Nodup:=(u.map F.tt).nodup_iff.mp qz;have qf:a.tt ∉ r.map F.tt:=fun hm=>(List.nodup_cons.mp qa).1 (List.mem_cons_of_mem _ hm);have xf:b.tt ∉ r.map F.tt:=(List.nodup_cons.mp (List.nodup_cons.mp qa).2).1;have zx:(r.map F.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp qa).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp qa).1 (by simp [he]);have yf:ws.length=r.length+2:=by simpa using u.length_eq
     have z0:c5 M pairs lanes a:=qw a (u.mem_iff.mpr (by simp));have zw:c5 M pairs lanes b:=qw b (u.mem_iff.mpr (by simp));have zv:∀ w ∈ r,c5 M pairs lanes w:=fun w hw=>qw w (u.mem_iff.mpr (by simp [hw]));have t:=Finset.mem_filter.mp hz'
     have yk:q5 M z ws=true :=
      Ab t.2.1 t.2.2 (fun hm=>qh (List.mem_toFinset.mpr hm))
     have yh:g6 ls a.tt b.tt z=true:=Qk ls a.tt b.tt z xx
     have yr:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at t;rcases t.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zn⟩:=yr;let zlo:=if e then a.lo|||b.lo else a.lo&&&b.lo;let zhi:=if e then a.hi|||b.hi else a.hi&&&b.hi;let zs1:=zlo^^^zhi;let zs0:=zlo&&&zs1;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let za0:=zs1^^^zs0;let znc:=l7 lanes.length^^^zc;let nw:F:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have zk:c5 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,ac] at zn zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst zn;exact Qm z0 zw
      . subst zn;exact Re z0 zw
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
     let keepA:Bool:=decide (a.tt ∈ f);let keepB:Bool:=decide (b.tt ∈ f);let pz0:=(pz+(a.c&&&b.c)) - nw.c;have xa:=Ky (nw:=nw) e z0 zw zn rfl hz' u (Ly qq yi) qo keepA keepB;have zf:=xa.1;have zg:=xa.2.1
     have xg:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map F.tt).Nodup/\(∀ w ∈ cws,c5 M pairs lanes w) /\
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
     obtain ⟨cws,cpz,zm,zj,hnc,q,z1,n⟩:=xg;have hstep_inv':p3 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zm,zj];exact zf
     have y:cpz&&&gd=gd:=C3 qg hnc q hstep_inv' (z1 ▸ m) hle'
     have qm:pz0&&&gd=gd:=by
      rw [v7 lanes.length pz0 zg];intro l hl;have xk:=(v7 lanes.length cpz hstep_inv'.1).mp y l hl
      have hsub_le:b4 cpz l <= b4 pz0 l:=by
       rw [zj];have zl:=o4 z0;have qj:=o4 zw
       have yo:∀ j < lanes.length,31 <= b4 pz0 j:=by
        intro j hj;have hq:b4 pz0 j+b4 nw.c j=b4 pz j+b4 (a.c&&&b.c) j:=(xa.2.2 j hj).2;have:=qo j hj;have:=(o4 zk).2 j hj |>.1;omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(k5 lanes.length pz0 b.c zg qj.1 (fun j hj=>by
          have:=yo j hj;have:=(qj.2 j hj).1;omega)).2 l hl];omega
       . rw [(k5 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=yo j hj;have:=(zl.2 j hj).1;omega)).2 l hl];omega
       . have xv:=k5 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=yo j hj;have:=(zl.2 j hj).1;omega)
         have u2:=k5 lanes.length (pz0 - a.c) b.c xv.1 qj.1 (fun j hj=>by
          rw [xv.2 j hj];have:=yo j hj;have:=(zl.2 j hj).1;have:=(qj.2 j hj).1;omega)
         rw [u2.2 l hl,xv.2 l hl];omega
      omega
     have yb:b5 d cws=m60:=yl cws hnc q z1
     have zq:lor (lor (lor 0 (b5 d l0)) (b5 d l1)) (b5 d o)=b5 d r:=by
      simp [r,w4,Nat.or_assoc]
     have yq:⟨z,cpz,cws⟩ ∈ i6 M m60 gd d (k+3) ws.length ls pz ws a b (d7 d a) (d7 d b)
       (lor (lor 0 (b5 d l0)) (b5 d l1)) r o e:=by
      unfold i6
      have hpor':g6 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simpa [h8,g5,<- zn] using yh
      have hfr':(if e then j1 M z ws else j0 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,ac]
       . exact Ld yk
       . exact Lk yk
      have yy:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(qg p hp).2.1 (by rw [h0,Nat.and_zero])
      have xw:(if e then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Ny yy z0 zw qq.1 qo (fun l hl=>(qq.2 l hl).1) e;simpa [pz0,nw,zc,za,zb] using h1
      have xd:beq (land pz0 gd) gd=true:=Nat.beq_eq.mpr qm;simp only [hpor',xw,xd,ag,ac,↓reduceIte]
      have qe:lor (lor (lor (lor 0 (b5 d l0)) (b5 d l1)) (b5 d o)) (if d then zs1 else zs0) =
        d7 d nw|||b5 d r:=by
       rw [zq,g5,Nat.or_comm];cases d <;> rfl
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
       have u1:gd>>>5=l7 lanes.length:=Lz lanes.length
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simp [nw,zn,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,u1,h8,g5,q1]
      have ys:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zn]
      have xp:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have xq:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have xo:lor (lor (lor (lor 0 (b5 d l0)) (b5 d l1)) (b5 d o))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        d7 d nw|||b5 d r:=by
       cases e <;> simpa [zlo,zhi,zs1,zs0,h8,g5,q1] using qe
      rw [qu,ys,xo,zq,xq,xp];simp only [hfr',ag,ac,↓reduceIte,List.mem_append]
      cases zr:keepA <;> cases xm:keepB <;> simp only [zr,xm] at zm zj
      . subst zm;subst zj;left;left;left;have zh:ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 <= k+3;simp at n;omega);have z2:beq (d7 d nw|||b5 d r) m60=true:=by simpa [Nat.beq_eq,l8] using yb
        have yz:(!(d&&beq ws.length (k+3))||(beq (lor (b5 d r) nw.s0) m60||beq (lor (b5 d r) nw.a0) m60))=true:=by
         cases yc:d&&beq ws.length (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yv⟩:=ae.mp yc;have hlen0':=Nat.beq_eq.mp yv;exact Mm hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,z2,yz,Bool.and_self,↓reduceIte]
        exact zt nu_out f m false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc q z1 (by simp)
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (d7 d nw|||b5 d r) (d7 d b)) m60=true:=by
         rw [Nat.beq_eq,g5,<- yb,l8,l8];apply ar;intro i;simp only [aq]
         cases (d7 d nw).testBit i <;> cases (b5 d r).testBit i <;> cases (d7 d b).testBit i <;> rfl
        have xs:(!(d&&beq (Nat.succ ws.length) (k+3))||t7 m60 (b5 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yc:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xb⟩:=ae.mp yc;have hlen1':=Nat.beq_eq.mp xb;exact Z5 hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,xs,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc q z1
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (d7 d nw|||b5 d r) (d7 d a)) m60=true:=by
         rw [Nat.beq_eq,g5,<- yb,l8,l8];apply ar;intro i;simp only [aq]
         cases (d7 d nw).testBit i <;> cases (b5 d r).testBit i <;> cases (d7 d a).testBit i <;> rfl
        have xs:(!(d&&beq (Nat.succ ws.length) (k+3))||t7 m60 (b5 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases yc:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xb⟩:=ae.mp yc;have hlen1':=Nat.beq_eq.mp xb;exact Z5 hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,xs,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc q z1
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr y;simp only [zh,zy,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq (Nat.succ ws.length) (k+3)) (d&&beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc q z1
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
     have xl:⟨z,cpz,cws⟩ ∈ g8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have xt:⟨z,cpz,cws⟩ ∈ g8 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::o)))) [] 0:=by
       apply Lm l0 [] 0 l1 o ⟨z,cpz,cws⟩;have ua:g1 (l0.reverse++[]) l1.reverse o=r:=by simp [g1,r]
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
    . have qy:b5 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp qd with hnb0 | qs
       . cases nb with
         | false=>exact M8 hp qw yt
         | true=>simp at hnb0
       . exact x9 hp qz qw yt yw (Nat.beq_eq.mp qs)
      have zd:l4 (d9 M) (f1 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp qd with hnb0 | qs
       . cases nb with
         | false=>simpa using ze
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp qs
         have hwr:ws.length <= f.card+2:=by
          rw [<- List.length_map F.tt,<- List.toFinset_card_of_nodup qz,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have yx:(insert z f).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem qk];omega
         exact Lg ze yx
      have qi:∀ (cws:List F),(cws.map F.tt).Nodup->(∀ w ∈ cws,c5 M pairs lanes w) ->
        (cws.map F.tt).toFinset=insert z f->b5 false cws=m60:=fun cws _ q z1 =>
       M8 hp q (z1 ▸ m1 zd)
      obtain ⟨l0,l1,o,qb | qb⟩:=Ar xi xh yp
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qb hs hz qn zd qi;exact ⟨c,false,by simp [qd,qy,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qb (by rw [hs,Finset.pair_comm]) (Ao M wa.tt wb.tt ▸ hz) (by tauto) zd qi;exact ⟨c,false,by simp [qd,qy,hc,m60,gd],rest_ex⟩
    . have uc:nb=true:=by
       cases nb with
       | false=>simp at qd
       | true=>rfl
      subst uc
      have qx:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact qd (by simp [hb])
      obtain ⟨l0,l1,o,qb | qb⟩:=Ar xi xh yp
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qb hs hz qn ze (fun _ _ q z1=>z3 hp q (z1 ▸ zo));exact ⟨c,true,by simp [qx,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qb (by rw [hs,Finset.pair_comm]) (Ao M wa.tt wb.tt ▸ hz) (by tauto) ze (fun _ _ q z1=>z3 hp q (z1 ▸ zo));exact ⟨c,true,by simp [qx,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at ub
    | true =>
     have zd:l4 (d9 M) (f1 M) target 0 z zs' (insert z f):=by simpa using ze
     have ql:=m1 zd;have qk:z ∉ f:=fun hm=>qh (hs ▸ Finset.mem_union_right _ hm);have qc:=m2 ql;rw [Finset.card_insert_of_notMem qk] at qc;have qv:a_tt ∈ ws.map F.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp));obtain ⟨a,yd,rfl⟩:=List.mem_map.mp qv;have t:=Finset.mem_filter.mp hz;have qp:z=M^^^a.tt:=Finset.mem_singleton.mp t.1
     have ye:ws.length <= k+3:=by
      rw [<- List.length_map F.tt,<- List.toFinset_card_of_nodup qz,hs];have:=Finset.card_union_le ({a.tt}:Finset ℕ) f;rw [Finset.card_singleton] at this;omega
     have yk:q5 M z ws=true :=
      Ab t.2.1 t.2.2 (fun hm=>qh (List.mem_toFinset.mpr hm))
     have yg:x3 ls a.tt z=true:=Pw ls a.tt z (by
      rcases qt with h0 | hm | yu
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr yu))
     obtain ⟨l0,o,qb⟩:=List.append_of_mem yd;let r:=l0++o;have u:ws.Perm (a::r):=by rw [qb];exact List.perm_middle
     have xj:((a::r).map F.tt).Nodup:=(u.map F.tt).nodup_iff.mp qz;have qf:a.tt ∉ r.map F.tt:=(List.nodup_cons.mp xj).1;have zx:(r.map F.tt).Nodup:=(List.nodup_cons.mp xj).2;have yf:ws.length=r.length+1:=by simpa using u.length_eq
     have z0:c5 M pairs lanes a:=qw a yd;have zv:∀ w ∈ r,c5 M pairs lanes w:=fun w hw=>qw w (u.mem_iff.mpr (by simp [hw]));let nw:F:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zk:c5 M pairs lanes nw:=by
      subst qp;exact Qn (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qg p h).1) z0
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
     let keepA:Bool:=decide (a.tt ∈ f);have xa:=Le (nw:=nw) (fun p h=>(qg p h).1) z0 qp rfl hz u qq qo keepA;have zf:=xa.1;have zg:=xa.2.1;have zu:z ∉ r.map F.tt:=fun hm=>qk (zp z |>.mp hm).1;have qr:z≠a.tt:=fun he=>qh (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r;let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have s:(cws.map F.tt).Nodup:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . exact List.nodup_cons.mpr ⟨zu,zx⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,qr,zu],List.nodup_cons.mpr ⟨qf,zx⟩⟩
     have q:∀ w ∈ cws,c5 M pairs lanes w:=by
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
     have y:cpz&&&gd=gd:=C3 qg s q zf (z1 ▸ ql) hle'
     have qm:(pz - a.c)&&&gd=gd:=by
      rw [v7 lanes.length (pz - a.c) zg];intro l hl;have xk:=(v7 lanes.length cpz zf.1).mp y l hl
      cases zr:keepA <;> simp only [cpz,zr,↓reduceIte,ac] at xk
      . exact xk
      . have zl:=o4 z0
        have xv:=k5 lanes.length (pz - a.c) a.c zg zl.1
         (fun j hj=>by rw [(xa.2.2 j hj).2];have:=qo j hj;have:=(zl.2 j hj).1;omega)
        rw [xv.2 l hl] at xk;omega
     have xc:b5 false cws=m60:=M8 hp q (z1 ▸ ql)
     have zq:lor (lor 0 (b5 false l0)) (b5 false o)=b5 false r:=by
      simp [r,w4]
     have ud:⟨z,cpz,cws⟩ ∈ z8 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (b5 false l0)) r o:=by
      unfold z8;have hpor':x3 ls a.tt (xor M a.tt)=true:=by simpa [q1,<- qp] using yg
      have hpz0':beq (land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr qm;have hfr':q5 M (xor M a.tt) ws=true:=by simpa [q1,<- qp] using yk
      simp only [hpor',ag,ac,↓reduceIte,hpz0',hfr',List.mem_append]
      have qu:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:F)=nw:=by
       simp [nw,qp,q1]
      have qe:lor (lor (lor 0 (b5 false l0)) (b5 false o)) a.a0 =
        d7 false nw|||b5 false r:=by
       rw [zq,g5,Nat.or_comm];rfl
      rw [qu,qe,show xor M a.tt=z from qp.symm]
      cases zr:keepA <;> simp only [cws,cpz,zr,↓reduceIte,ac] at s q z1 n y xc ⊢
      . left;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr ye;have z2:beq (d7 false nw|||b5 false r) m60=true:=by simpa [Nat.beq_eq,l8] using xc
        simp [zh,z2]
      . right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (d7 false nw|||b5 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,g5,<- xc,l8,l8];apply ar;intro i;simp only [aq]
         change ((d7 false nw).testBit i||(b5 false r).testBit i||(d7 false a).testBit i) =
             ((d7 false nw).testBit i||((d7 false a).testBit i||(b5 false r).testBit i))
         cases (d7 false nw).testBit i <;> cases (b5 false r).testBit i <;> cases (d7 false a).testBit i <;> rfl
        simp only [zh,zy,z2,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have ya:⟨z,cpz,cws⟩ ∈ r5 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have xt:⟨z,cpz,cws⟩ ∈ r5 M m60 gd (k+3) ws.length ls pz ws (l0++(a::o)) [] 0:=by
       apply Mr l0 [] 0 o ⟨z,cpz,cws⟩;simpa [r] using ud
      rwa [<- qb] at xt
     have xz:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [xz,ya,m60,gd],zs',hle',s,q,zf,z1 ▸ zd⟩
theorem Z2 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (y:target≠0) (v:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (u:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ i8 (d9 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List F),
   (ws.map F.tt).Nodup->(∀ w ∈ ws,c5 M pairs lanes w) ->
   p3 avM_fn lanes k nb.toNat pz ws ->
   l4 (d9 M) (f1 M) target nb.toNat ls zs (ws.map F.tt).toFinset ->
   zs.length <= k ->
   i4 M target (M^^^target) (2^pairs.length - 1) (f9 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=G5 f e
  cases nb <;> simp [i4,r9,x4,Am,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold i4 r9;simp only [x4,ac,↓reduceIte];exact M9 f (m1 e) h
   . unfold i4 r9;simp only [x4,↓reduceIte];exact M9 f (m1 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold i4 r9;simp only [x4,ac,↓reduceIte];exact Y8 f (fun w hw=>(o w hw).sub) y v (m1 e) h
    . unfold i4 r9;simp only [x4,↓reduceIte];exact Y8 f (fun w hw=>(o w hw).sub) y v (m1 e) h
   | succ k =>
    intro nb ls pz zs ws f o z e h
    have m:ws.length <= k+4:=by
     have hc:=m2 (m1 e);rw [List.toFinset_card_of_nodup f,List.length_map] at hc;omega
    apply Mu (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o m
    rw [ad]
    by_cases hg:ws.map F.tt=[target]
    . left;simp [Am,hg]
    . right;obtain ⟨c,nb',l,zs',hle',hnc,n,j,i⟩:=Ob hp u f o z e h hg;unfold j7;simp only [t1]
      by_cases q:(!nb||beq ws.length (k+4))=true
      . simp only [q,↓reduceIte] at l ⊢;obtain ⟨r,rfl,t⟩:=l;have s:beq (b5 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [s,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,t,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
      . simp only [q,ac,↓reduceIte,ao,List.any_map,Function.comp_def,ad,List.any_eq_true] at l ⊢;rcases l with ⟨rfl,t⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,t,ih true c.ls c.pz zs' c.ws hnc n j i hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
def u6 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*u6 tt rest
def u7 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*u7 tt rest
lemma Ls (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  D3 (u6 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [u6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold u6;have f:(if beq (land tt p.1) 0 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m9];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*u6 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [Nat.beq_eq,h8] using he
    | succ l =>
     rw [m8]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*u6 tt e)/64 =
       u6 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Lt (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  D3 (u7 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [u7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold u7;have f:(if beq (land tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m9];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*u7 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [Nat.beq_eq,h8] using he
    | succ l =>
     rw [m8]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*u7 tt e)/64 =
       u7 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma D0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List F} (o:∀ w ∈ ws,c5 M pairs lanes w) (i:ws.length <= 63) :
  f0 ws < 64^lanes.length /\
  ∀ l < lanes.length,b4 (f0 ws) l=g0 ws l/\g0 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [f0,g0,H9],by simp [g0]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,c5 M pairs lanes x:=fun x hx=>o x (List.mem_cons_of_mem _ hx);have ⟨n,h⟩:=ih m (by simp only [List.length_cons] at i;omega);have f:=o4 k
  have j:=M3 lanes.length w.c (f0 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [List.length_cons] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b4 (w.c+f0 e) l=b4 w.c l+g0 e l /\
   b4 w.c l+g0 e l <= e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def h9:ℕ:=36
def a6:ℕ:=68719476735
def g7:ℕ:=8758216605
lemma Po:a6=2^h9 - 1:=by decide +kernel
lemma w5 (r:ℕ):a6.testBit r=decide (r < h9):=by
 rw [Po,au]
def As:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Se (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def v3:List (List Bool):=As.map Se
def Y:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def B5 (M:ℕ):Finset ℕ:=(Y.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def b9 (M k:ℕ):Prop:=¬ i8 (d9 M) (f1 M) (g7&&&M) k 1 (B5 M)
def A5 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:F):Bool :=
 beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M &&
 beq w.lo (p8 pairs w.tt)&&beq w.hi (p7 pairs w.tt) &&
 beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1) &&
 beq w.a0 (xor w.s1 w.s0) &&
 beq w.a (u6 w.tt lanes)&&beq w.b (u7 w.tt lanes) &&
 beq w.c (lor w.a w.b)&&beq w.nc (xor (l7 lanes.length) w.c)
def B6 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):F :=
 let lo:=p8 pairs w
 let hi:=p7 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=u6 w lanes
 let b:=u7 w lanes
 let c:=lor a b
 let nc:=xor (l7 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def q9:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then q9 xs acc else q9 xs (x::acc)
lemma H8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (h:A5 M pairs lanes w=true):c5 M pairs lanes w:=by
 unfold A5 at h;simp only [af,Bool.not_eq_true',Nat.beq_eq,h8,g5,q1] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Ls w.tt lanes
 . rw [hb];exact Lt w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f4 (F:List (List Bool)) (i:ℕ):ℕ:=t4 (F.map fun w=>w.getD i false)
theorem Nd (F:List (List Bool)) (i r:ℕ) :
  (F.map fun w=>w.getD i false).getD r false=(F.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases F[r]? <;> simp
theorem r8 (F:List (List Bool)) (i r:ℕ) :
  (f4 F i).testBit r=(F.getD r []).getD i false:=by
 rw [f4,O6,Nd]
theorem P2 {F:List (List Bool)} {r:ℕ} (h:r < F.length):F.getD r [] ∈ F:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem P1 {F:List (List Bool)} {r:ℕ} (h:F.length <= r):F.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Ng {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Nf {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Ak (F:List (List Bool)) (g:Gate) (r:ℕ) :
  (F.map (fun w=>step w g)).getD r []=if r < F.length then step (F.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < F.length
 . simp [h]
 . simp [h]
theorem P8 {F:List (List Bool)} {L:ℕ} (hl:∀ w ∈ F,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f4 (F.map (fun w=>step w g)) i=f4 F i:=by
 apply ar;intro r;rw [r8,r8,Ak]
 by_cases h:r < F.length
 . simp only [h,↓reduceIte];rw [Ng (by rw [hl _ (P2 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [P1 (Nat.le_of_not_lt h)]
theorem Od {F:List (List Bool)} {L:ℕ} (hl:∀ w ∈ F,w.length=L) {i:ℕ}
  (hi:L <= i):f4 F i=0:=by
 apply ar;intro r;rw [r8,Nat.zero_testBit]
 by_cases h:r < F.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (P2 h)];exact hi)
 . rw [P1 (Nat.le_of_not_lt h)];rfl
theorem Qc {F:List (List Bool)} (hN:F.length=h9) (i r:ℕ) (hr:h9 <= r) :
  (f4 F i).testBit r=false:=by
 rw [r8,P1 (by omega)];rfl
lemma Ap {x:ℕ} (hx:∀ r,h9 <= r->x.testBit r=false):x&&&a6=x:=by
 apply ar;intro r;rw [ap,w5]
 by_cases h:r < h9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma At {x:ℕ} (hx:∀ r,h9 <= r->x.testBit r=false):x|||a6=a6:=by
 apply ar;intro r;rw [aq,w5]
 by_cases h:r < h9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def P9 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
theorem u9 {F:List (List Bool)} {L:ℕ} (hl:∀ w ∈ F,w.length=L)
  (hN:F.length=h9) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < h9->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(F.getD r []).getD i false)) /\
   (h9 <= r->z.testBit r=false)) :
  f4 (F.map (fun w=>step w g)) L=z:=by
 apply ar;intro r;rw [r8,Ak]
 by_cases h:r < F.length
 . simp only [h,↓reduceIte];have:=Nf (w:=F.getD r []) (g:=g);rw [hl _ (P2 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Av:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def t0 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Av g.op).length
lemma Kv (C:Circuit):t0 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold t0 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Of {F:List (List Bool)} {L:ℕ} (hl:∀ w ∈ F,w.length=L)
  (hN:F.length=h9) (av:Finset ℕ) (e:∀ i,i5 a6 av (f4 F i))
  (g:Gate) (hg:P9 g) :
  ∃ z,(i5 a6 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d9 a6 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f1 a6 a)) /\
   f4 (F.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Qc hN;have n:∀ r,h9 <= r->a6.testBit r=false:=fun r hr=>by rw [w5];simp;omega
 have hmk':∀ r,r < h9->a6.testBit r=true:=fun r hr=>by rw [w5];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨a6,Or.inl (Or.inr (Or.inl rfl)),u9 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),u9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a6,Or.inl (Or.inr (Or.inl rfl)),u9 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f4 F i,Or.inl (e i),u9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [r8,GateOp.eval],hi i r⟩
  . refine ⟨f4 F i,Or.inl (e i),u9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [r8,GateOp.eval],hi i r⟩
  . refine ⟨a6^^^f4 F i,?_,u9 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a6^^^f4 F i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a6^^^f4 F i=a6
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f4 F i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,r8,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f4 F i&&&f4 F j,?_,u9 hl hN _ _ ?_⟩
    . by_cases k:f4 F i&&&f4 F j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f4 F i&&&f4 F j=a6
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,Nat.and_comm,Ap (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,Ap (hi i)];exact e i
            . by_cases he:f4 F i=f4 F j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [r8,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f4 F i|||f4 F j,?_,u9 hl hN _ _ ?_⟩
    . by_cases k:f4 F i|||f4 F j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f4 F i|||f4 F j=a6
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,Nat.or_comm,At (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,Nat.or_zero];exact e i
            . rw [hj1,At (hi i)] at f;exact absurd rfl f
            . by_cases he:f4 F i=f4 F j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [r8,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a6^^^f4 F i,?_,u9 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a6^^^f4 F i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a6^^^f4 F i=a6
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f4 F i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,r8,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def D5 (gs:List Gate) (F:List (List Bool)):List (List Bool) :=
 gs.foldl (fun F g=>F.map (fun w=>step w g)) F
theorem Ph (gs:List Gate) :
  ∀ F,D5 gs F=F.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro F;simp [D5]
 | cons g gs ih=>intro F;show D5 gs (F.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Pi (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,P9 g)
  (n:tgt≠0) (m:tgt≠a6) :
  ∀ (L:ℕ) (F:List (List Bool)) (av:Finset ℕ),(∀ w ∈ F,w.length=L)->F.length=h9 ->
   (∀ i,i5 a6 av (f4 F i))->∀ o,f4 (D5 gs F) o=tgt ->
   i8 (d9 a6) (f1 a6) tgt gs.length (t0 gs) av:=by
 induction gs with
 | nil =>
  intro L F av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L F av hl hN e o ho;obtain ⟨z,hz,h⟩:=Of hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ F.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 l]
  have hN':(F.map (fun w=>step w g)).length=h9:=by simp [hN]
  have f:t0 gs <= t0 (g::gs):=by
   unfold t0;rw [List.filter_cons];split_ifs <;> simp
  rw [List.length_cons];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,i5 a6 av (f4 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [P8 hl g hi];exact e i
    exact Or.inl (y0 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,i5 a6 (insert z av) (f4 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [P8 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,p,z,hz,
     y0 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,i5 a6 (insert z av) (f4 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [P8 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:t0 (g::gs)=t0 gs+1:=by
     unfold t0;rw [List.filter_cons,if_pos (by simp [Av,k])];simp
    have j:t0 (g::gs) - 1=t0 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Rf:v3.length=h9:=by decide +kernel
lemma Au:∀ w ∈ v3,w.length=12:=by decide +kernel
lemma Z7:g7≠0/\g7≠a6/\g7&&&a6=g7:=by decide +kernel
lemma Qf:(List.range 12).all (fun i =>
 let x:=f4 v3 i
 beq x 0||beq x a6||(Y.map (fun u=>land u a6)).contains x)=true:=by decide +kernel
def H3 (i j w:Nat):Nat :=
 G2 (Nat.pow 2 i) fun pi=>G2 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma jX (i j w:Nat):H3 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold H3;rw [x4,x4,J2,J2];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Md (i j w k:Nat) :
  (H3 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [jX]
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
def k0:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>H3 i j (k0 xs w)
def N8:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (N8 xs)
theorem C2 (xs:List (Nat×Nat)) (w k:Nat) :
  (k0 xs w).testBit k=w.testBit (N8 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Md i j _ k).trans (ih _)
theorem Mb (xs:List (Nat×Nat)):Function.Injective (k0 xs):=by
 intro x y eq;apply ar;intro k;obtain ⟨j,rfl⟩:=(N8 xs).surjective k;simpa only [C2] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Ma (xs:List (Nat×Nat)) (a b:Nat) :
  k0 xs (a&&&b)=k0 xs a&&&k0 xs b:=by
 apply ar;intro j;simp only [C2,ap]
theorem Mj (xs:List (Nat×Nat)) (a b:Nat) :
  k0 xs (a|||b)=k0 xs a|||k0 xs b:=by
 apply ar;intro j;simp only [C2,aq]
theorem Mc (xs:List (Nat×Nat)) (a b:Nat) :
  k0 xs (a^^^b)=k0 xs a^^^k0 xs b:=by
 apply ar;intro j;simp only [C2,Nat.testBit_xor]
theorem Lu (xs:List (Nat×Nat)):k0 xs 0=0:=by
 apply ar;intro j;simp [C2]
theorem X4 (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  i8 (d9 m) (f1 m) g k nu s ->
  i8 (d9 (k0 xs m)) (f1 (k0 xs m))
   (k0 xs g) k nu (s.image (k0 xs)):=by
 let f:=k0 xs;have fi:Function.Injective f:=Mb xs;have z0:f 0=0:=Lu xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Ma xs a b))
      . rcases Finset.mem_singleton.mp h with rfl;exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Mj xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ i
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl;exact Finset.mem_singleton.mpr (Mc xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ i
def j2 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def N (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ i8 (d9 M) (f1 M) (g7&&&M) k 1 (j2 M A)
def x1:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::x1 xs (am/2) else x1 xs (am/2)
def B (am:ℕ):List ℕ:=x1 Y am
theorem Lw {M k:ℕ} (h:b9 M k):N M Y k:=h
theorem Y9 {M k:ℕ} (h:N M Y k):b9 M k:=h
theorem Pl {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j2 M A ⊆ j2 M A':=by
 intro x hx;simp only [j2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem X5 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':N M A' k):N M A k :=
 fun hb=>h' (z5 hb (Pl h))
theorem Ln {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':N M A' k):N M A k :=
 X5 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem H2 (L:List ℕ):∀ (am a:ℕ),a ∈ x1 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [x1] at ha
 | cons x xs ih =>
  intro am a ha;simp only [x1] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Kx (am:ℕ) {M k:ℕ} (h:b9 M k):N M (B am) k :=
 X5 (fun a ha=>H2 Y am a ha) h
def V (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j2 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l4 (d9 M) (f1 M) (g7&&&M) 1 0 zs S
theorem L9 {M K:ℕ} {A:List ℕ} (h:V M A K []) :
  N M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Mi hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Mt (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:V M A' K req) (h2:V M A K (w::req)):V M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f;intro r hr;rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f;intro x hx;have h:=hS hx;simp only [j2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at h ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=h;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [ad,beq_iff_eq,List.contains_iff_mem] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def D8 (M:ℕ) (req:List ℕ) (l:List F):Bool :=
 req.all (fun r=>(l.map F.tt).contains (land r M))
def j8 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List F :=
 let pairs:=r3 M target (List.range h9)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (q9 raw []).map (B6 pairs lanes)
def u5 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List F)
  (A:List ℕ):Bool :=
 let pairs:=r3 M target (List.range h9)
 beq (land M a6) M &&
 beq target (land g7 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (f9 lanes.length) &&
 beq i (j5 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g7 p.1) 0&&!beq (land g7 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map F.tt).Nodup &&
 e.all (A5 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map F.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def a3 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=r3 M target (List.range h9)
 beq (land M a6) M &&
 beq target (land g7 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (f9 lanes.length) &&
 beq h (j5 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g7 p.1) 0&&!beq (land g7 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem Mo (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List F)
  (A:List ℕ) :
  u5 M target f m60 h i K lanes e A =
   (a3 M target f m60 h i K lanes &&
   decide (e.map F.tt).Nodup &&
   e.all (A5 M (r3 M target (List.range h9)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map F.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Af:∀ (xs acc:List ℕ) (y:ℕ),y ∈ q9 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [q9]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc;rw [q9,if_pos hc,ih,List.mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [q9,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Mp:∀ (xs acc:List ℕ),acc.Nodup->(q9 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [q9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [q9,if_pos hc];exact ih acc h
  . rw [q9,if_neg hc];exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Sd (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(B6 pairs lanes w).tt=w:=rfl
theorem Pe (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (B6 pairs lanes)).map F.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Sd]
theorem An (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (j8 M target lanes A).map F.tt =
   q9 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Pe _ _ _
theorem Oe {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  A5 M pairs lanes (B6 pairs lanes y)=true:=by
 unfold A5 B6;simp only [hy,h0,h1,ah,Nat.beq_refl,an]
theorem Al {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:F}
  (hw:w ∈ j8 M target lanes A) :
  ∃ x ∈ A,w=B6 (r3 M target (List.range h9)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [j8,List.mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Af _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,af,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem N6 {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a3 M target e m60 f i K lanes=true) :
  u5 M target e m60 f i K lanes (j8 M target lanes A) A=true:=by
 rw [Mo,h,ai];simp only [af,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [An];exact Mp _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Al hw;exact Oe (by rw [h8,h8,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((j8 M target lanes A).map F.tt).contains (land x M))=true
   rw [An]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply List.contains_iff_mem.mpr;apply (Af _ _ _).mpr;left;simp only [List.mem_filter,List.mem_map,af,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Al hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Pm ha hl
theorem Lv {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:V M A K req'):V M A K req :=
 fun zs S j hS f i =>
  h zs S j hS (fun r hr=>f r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) i
theorem Kr {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K) :
  V M A K req:=by
 intro zs S f hS _ e;exact h (z5 (H4 (X2 (m1 e)) f (le_refl 1)) hS)
theorem Ae {M target qc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List F}
  {A req:List ℕ}
  (zp:u5 M target qc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>D8 M req l&&t6 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l4 (d9 M) (f1 M) target 1 0 zs (l.map F.tt).toFinset) :
  V M A K req:=by
 unfold u5 at zp
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h8,q1,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,qg⟩,qf⟩,hngoal⟩,qb⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have xa:target≠0:=fun he=>by simp [he] at qg
 have qz:target≠M:=fun he=>by simp [he] at qf
 let pairs:=r3 M target (List.range h9)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=O1 M target (List.range h9)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ i8 (d9 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (j2 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,qo⟩,qn⟩,qi⟩,_⟩:=zg p hp
  have z0:target&&&p.1=g7&&&p.1:=by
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
 have f:∀ w ∈ l,c5 M pairs lanes w:=fun w hw =>
  H8 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map F.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qx⟩,rfl⟩;exact qx
  . intro qm;have zj:=zy qm;simp only [j2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,qv,qu⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 qv
    . exact absurd h1 qu
    . obtain ⟨w,qd,zk⟩:=List.mem_map.mp m;exact ⟨w,⟨qd,zk.symm ▸ qm⟩,zk⟩
 have hpor':l4 (d9 M) (f1 M) target 1 0 zs (l.map F.tt).toFinset:=zo ▸ qa;have htr':=m1 hpor'
 have zq:l.length <= K+1:=by
  have:=m2 htr';rw [List.toFinset_card_of_nodup z1,List.length_map] at this;omega
 have ql:=G8 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=D0 f (by omega)
 have z2:=k5 lanes.length (j5 K lanes) (f0 l) ql.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=t _ m;rw [ql.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:p3 (fun M'=>j2 M' A) lanes K 1 (k - f0 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have xi:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,ql.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j2 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,qe⟩:=List.mem_map.mp (zc w zl)
  have qw:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- qe,Nat.and_assoc,Nat.and_comm M _,xi.1]
  rw [qw]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have qk:(k - f0 l)&&&j=j:=by
  rw [zw];exact C3 (avM_fn:=fun M'=>j2 M' A) z z1 f zv htr' o
 have xh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=z3 s f htr';rw [hl,x0] at h1
    have zt:0 < pairs.length:=by
     have qr:∃ b < h9,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply xa;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < h9
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have qj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,qj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,w5] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     have qs:∃ b < h9,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply qz;apply ar;intro b
      by_cases hb':b < h9
      . by_cases y:M.testBit b=true
        . have qy:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [qy,y]
        . have qj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,qj,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,w5] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     obtain ⟨p,qi,xf,xe⟩:=qr;obtain ⟨q,xd,xc,xb⟩:=qs
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,N1,C9,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨qi,xf,xe⟩,q,⟨xd,xc,xb⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xg:t6 m60 j k K l=true:=by
  unfold t6;simp only [xh,ah,ai,af,Nat.ble_eq,Nat.beq_eq,h8];refine ⟨⟨⟨zq,qk⟩,?_⟩,?_⟩
  . rw [qb]
    cases qt:beq l.length (K+1)
    . simp only [ah];exact z3 s f htr'
    . simp only [ag];exact x9 s z1 f htr' o (Nat.beq_eq.mp qt)
  . split_ifs with h
    . rw [qb];exact M4 s z1 f htr' o h
    . rfl
 have zr:D8 M req l=true:=by
  simp only [D8,List.all_eq_true,h8,List.contains_iff_mem];intro r hr;have qq:=qp r hr;rw [<- zo] at qq;exact List.mem_toFinset.mp qq
 have zn:l ∈ v.sublists.filter (fun l=>D8 M req l&&t6 m60 j k K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,xg]⟩
 exact zz l zn zs o hpor'
theorem Lh {M target zc m60 m j K:ℕ} {lanes:List (ℕ×ℕ)} {e:List F}
  {A:List ℕ}
  (zp:u5 M target zc m60 m j K lanes e A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (zr:t6 m60 m j K e=true ->
   !i4 M target zc m60 m K true 0 (Nat.sub j (f0 e)) e=true) :
  V M A K A:=by
 unfold u5 at zp
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h8,q1,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zi,r⟩,qa⟩,zz⟩,zu⟩,zo⟩,zh⟩,zv⟩,hK15⟩,zj⟩,
  f⟩,zk⟩,ze⟩,z0⟩:=zp
 have ql:target≠0:=fun he=>by simp [he] at qa
 have qk:target≠M:=fun he=>by simp [he] at zz
 let pairs:=r3 M target (List.range h9)
 have o:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=O1 M target (List.range h9)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ i8 (d9 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (j2 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zf,qj⟩,qi⟩,qb⟩,_⟩:=zj p hp
  have z2:target&&&p.1=g7&&&p.1:=by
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
 have k:∀ w ∈ e,c5 M pairs lanes w:=fun w hw=>H8 (zk w hw)
 have qd:(e.map F.tt).toFinset=S:=by
  rw [<- qe];ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qu⟩,rfl⟩;exact qu
  . intro qh;have zl:=zw qh;simp only [j2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at zl;rcases zl with ⟨⟨u,z,rfl⟩,qs,qr⟩;rcases ze u z with (h0 | h1) | t
    . exact absurd h0 qs
    . exact absurd h1 qr
    . obtain ⟨w,zy,zm⟩:=List.mem_map.mp t;exact ⟨w,⟨zy,zm.symm ▸ qh⟩,zm⟩
 have hpor':l4 (d9 M) (f1 M) target 1 0 zs (e.map F.tt).toFinset:=qd ▸ zx;have htr':=m1 hpor'
 have zq:e.length <= K+1:=by
  have:=m2 htr';rw [List.toFinset_card_of_nodup f,List.length_map] at this;omega
 have qg:=G8 K lanes (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zn:=D0 k (by omega)
 have za:=k5 lanes.length (j5 K lanes) (f0 e) qg.1 zn.1 (fun idx i=>by
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have:=y _ t;rw [qg.2 idx i,(zn.2 idx i).1];have:=(zn.2 idx i).2;omega)
 have zg:p3 (fun M'=>j2 M' A) lanes K 1 (j - f0 e) e:=by
  rw [zv];refine ⟨za.1,fun idx i=>?_⟩
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have xd:=s _ t;have hlb:=y _ t;rw [za.2 idx i,qg.2 idx i,(zn.2 idx i).1];have hsl:=(zn.2 idx i).2;refine ⟨by omega,0,0,j2 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,z,zd⟩:=List.mem_map.mp (z0 w hw)
  have qt:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zd,Nat.and_assoc,Nat.and_comm M _,xd.1]
  rw [qt]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have qf:(j - f0 e)&&&m=m:=by
  rw [zh];exact C3 (avM_fn:=fun M'=>j2 M' A) s f k zg htr' v
 have xc:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=z3 o k htr';rw [hl,x0] at h1
    have zt:0 < pairs.length:=by
     have qo:∃ b < h9,M.testBit b=true/\target.testBit b=true:=by
      by_contra zb;push Not at zb
      apply ql;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < h9
      . by_cases z1:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (zb b hb' z1)
        . have qc:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,ap,qc,Bool.and_false]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,w5] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,Bool.and_false]
     have qp:∃ b < h9,M.testBit b=true/\target.testBit b=false:=by
      by_contra zb;push Not at zb
      apply qk;apply ar;intro b
      by_cases hb':b < h9
      . by_cases z1:M.testBit b=true
        . have qv:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (zb b hb' z1)
           . rfl
          rw [qv,z1]
        . have qc:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,ap,qc,Bool.and_false]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,w5] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,Bool.and_false]
     obtain ⟨p,qb,xa,qz⟩:=qo;obtain ⟨q,qy,qx,qw⟩:=qp
     have t:(p,q) ∈ pairs:=by
      simp only [pairs,N1,C9,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨qb,xa,qz⟩,q,⟨qy,qx,qw⟩,rfl⟩
     exact List.length_pos_of_mem t
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xb:t6 m60 m j K e=true:=by
  unfold t6;simp only [xc,ah,ai,af,Nat.ble_eq,Nat.beq_eq,h8];refine ⟨⟨⟨zq,qf⟩,?_⟩,?_⟩
  . rw [zo]
    cases qq:beq e.length (K+1)
    . simp only [ah];exact z3 o k htr'
    . simp only [ag];exact x9 o f k htr' v (Nat.beq_eq.mp qq)
  . split_ifs with h
    . rw [zo];exact M4 o f k htr' v h
    . rfl
 have h1:=Z2 (avM_fn:=fun M'=>j2 M' A) ql qk o s K true 0
  (j - f0 e) zs e f k zg hpor' v
 rw [<- zu,<- zo,<- zh] at h1;have h2:=zr xb;change !i4 M target zc m60 m K true 0 (j - f0 e) e=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem Lb {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a3 M target e m60 f h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:([⟨0,Nat.sub h (f0 (j8 M target lanes A)),j8 M target lanes A⟩]:List i0).all
   (fun s=>!i4 M target e m60 f K true s.ls s.pz s.ws)=true) :
  V M A K A :=
 Lh (N6 j) hL (fun _=>by simpa using i)
theorem Lj {K m:ℕ}
  (e:Y.all (fun x=>(land x a6==x)&&(x != 0)&&(x != a6))=true)
  (h:V a6 (B m) K (B m)) (zs:List ℕ) (hk:zs.length <= K) :
  ¬ l4 (d9 a6) (f1 a6) g7 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a6=x/\x≠0/\x≠a6:=by
  have hp:=List.all_eq_true.mp e x (H2 Y m x hx);simpa [af,h8,and_assoc] using hp
 have ht:g7&&&a6=g7:=Z7.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=List.mem_toFinset.mp hx;have hp:=valid hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact List.mem_toFinset.mpr hx
theorem Z {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':N M A' k):N M A k:=Ln h h'
theorem b3 (am:ℕ) {M k:ℕ} (h:b9 M k):N M (B am) k:=Kx am h
theorem b8 {M k:ℕ} (h:b9 M k):N M Y k:=h
theorem e3 {M k:ℕ} (h:N M Y k):b9 M k:=h
theorem e1 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:V M A' K req) (h2:V M A K (w::req)):V M A K req:=Mt w hA h1 h2
theorem e0 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:V M A K req'):V M A K req:=Lv e h
theorem R1 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K):V M A K req:=Kr req h
theorem m7 {M K:ℕ} {A:List ℕ} (h:V M A K []):N M A K:=L9 h
theorem m0 {a b:Bool} (h:(a&&b)=true):a=true:=(af a b ▸ h).1
theorem o3 {a b:Bool} (h:(a&&b)=true):b=true:=(af a b ▸ h).2
theorem J {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=m0 (m0 (m0 h))
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=o3 (m0 (m0 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=o3 (m0 h)
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=o3 h
def I7 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma X0 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ I7 M A<->x ∈ j2 M A:=by
 simp only [I7,j2,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  af,Bool.not_eq_true',Nat.beq_eq,h8]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def U (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::U (n/4096)
def O (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 beq (k0 xs M) M' &&
 beq (k0 xs (land g7 M)) (land g7 M') &&
 (I7 M A).all (fun x=>(I7 M' A').contains (k0 xs x))
theorem X {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:O xs M M' A A'=true)
  (h:N M' A' k):N M A k:=by
 unfold O at e;simp only [af,Nat.beq_eq,h8,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=X4 xs M (g7&&&M) k 1 (j2 M A) hb;rw [hM,hT] at hb';apply h;apply z5 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact X0.mp (f x (X0.mpr hx))
lemma N4:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(x1 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e
  unfold x1
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (H2 xs (m/2) x f),N4 xs (m/2) e.2⟩
  . exact N4 xs (m/2) e.2
def e4 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 beq (land M_sub a6) M_sub &&
 !beq (land g7 M_sub) 0 &&
 !beq (land g7 M_sub) M_sub &&
 ble K ((A.filter (fun u=>e9 M_sub u)).length+K_sub)
theorem e6 {M_sub K_sub K m:ℕ}
  (r:Y.all (fun x=>(land x a6==x)&&(x != 0)&&(x != a6))=true)
  (za:Y.Nodup)
  (e:e4 M_sub K_sub K (B m)=true)
  (hL:N M_sub (B m) K_sub) :
  V a6 (B m) K (B m):=by
 unfold e4 at e;simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h8] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:g7&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:g7&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:g7&&&a6=g7:=Z7.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a6=x/\x≠0/\x≠a6:=by
  have hp:=List.all_eq_true.mp r x (H2 Y m x hx);simpa [af,h8,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [j2,Finset.mem_filter,List.mem_toFinset,List.mem_map] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx;have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=m1 n
 have j:∀ t ∈ (B m).toFinset,i5 M_sub (j2 M_sub (B m)) (t&&&M_sub):=by
  intro t o;have hu:=List.mem_toFinset.mp o
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=X1 l z2 z1 zs 1 (B m).toFinset (j2 M_sub (B m)) z0 j;have s:(B m).Nodup:=N4 Y m za
 have i:((B m).toFinset.filter (fun w=>e9 M_sub w=true)) =
   ((B m).filter (fun w=>e9 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>e9 M_sub w=true)).card =
   ((B m).filter (fun w=>e9 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc <= K_sub:=by omega
 exact hL (H4 zb f (le_refl 1))
def z6 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List F->List ℕ->ℕ->ℕ->ℕ->List F->List i0
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List i0) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List i0) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (p5 m60 l) (beq len K))
       (beq (b5 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List i0) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List i0)
       (Bool.rec (motive:=fun _=>List i0) []
        (z6 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List i0) []
       (G2 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List i0) []
         (G2 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List i0) []
           (z6 m60 e K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def m5 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List F):List i0 :=
 z6 m60 f K req M e (A8 true e) 0 h 0 []
lemma Oc (l1 l2:List F):f0 (l1++l2)=f0 l1+f0 l2:=by
 induction l1 with
 | nil=>simp [f0]
 | cons w ws ih=>change w.c+f0 (ws++l2)=(w.c+f0 ws)+f0 l2;omega
lemma Pj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:c5 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,o7,o6];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma M1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List F} (e:∀ w ∈ ws,c5 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r) :
  (b5 d ws).testBit r=false:=by
 rw [k6];simp only [List.any_eq_false];intro w hw;have h1:=Pj (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,ap,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma X3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List F} (f:∀ w ∈ ws,c5 M pairs lanes w) (h:b5 false ws=2^pairs.length - 1) :
  b5 true ws=2^pairs.length - 1:=by
 apply ar;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k6,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k6,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,ap,af] at e;exact e.2
 . have i:pairs.length <= r:=by omega
   rw [M1 f r i,au];simp [hr]
lemma W8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List F} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,c5 M pairs lanes w) (f:∀ w ∈ ws,c5 M pairs lanes w)
  (e:b5 true (l1++l2)=2^pairs.length - 1) :
  lor (b5 true l1) (b5 true ws)=2^pairs.length - 1:=by
 apply ar;intro r;change ((b5 true l1)|||(b5 true ws)).testBit r=_;rw [aq]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,w4,aq,ad] at hf;rcases hf with h1 | h2
   . rw [h1,ak]
   . rw [k6,List.any_eq_true] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(b5 true ws).testBit r=true:=by
      rw [k6,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length <= r:=by omega
   rw [M1 h r j,M1 f r j,au];simp [hr]
lemma Lr {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K <= 15) (h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K)
  {p q:List F} (l:∀ w ∈ p,c5 M pairs lanes w) (n:∀ w ∈ q,c5 M pairs lanes w)
  (s:(p++q).length <= K+1)
  (hg:(j5 K lanes - f0 (p++q))&&&f9 lanes.length=f9 lanes.length) :
  (j5 K lanes - f0 p)&&&f9 lanes.length=f9 lanes.length:=by
 have t:=G8 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,c5 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=D0 m (by omega);have j:=D0 l (by simp at s;omega)
 have i:=k5 lanes.length (j5 K lanes) (f0 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=k5 lanes.length (j5 K lanes) (f0 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [v7 lanes.length _ i.1] at hg;rw [v7 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:g0 p idx <= g0 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [g0]
  | cons w ws ih=>simp only [List.cons_append,g0];exact Nat.add_le_add_left ih _
 omega
lemma W9 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (zt:K <= 15) (zi:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K) :
  ∀ (ws acc l2:List F),
   l2.Sublist ws ->
   ((acc.reverse++ws).map F.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,c5 M pairs lanes w) ->
   D8 M req (acc.reverse++l2)=true ->
   t6 (2^pairs.length - 1) (f9 lanes.length) (j5 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j5 K lanes - f0 (acc.reverse++l2),acc.reverse++l2⟩:i0) ∈
    z6 (2^pairs.length - 1) (f9 lanes.length) K req M ws (A8 true ws)
     acc.length (j5 K lanes - f0 acc.reverse) (b5 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold t6 at q;simp only [af,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,h8] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:b5 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact X3 o hnc
  unfold z6
  have zh:(!acc.isEmpty&&beq (b5 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (p5 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (b5 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [c9,ac,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [c9,↓reduceIte];have zs:acc.length=K:=Nat.beq_eq.mp h2;simp [zs] at zr;exact zr
   . simp only [c9,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [zh]
  change (⟨0,j5 K lanes - f0 acc.reverse,acc.reverse⟩:i0) ∈
   Bool.rec (motive:=fun _=>List i0) [] [⟨0,j5 K lanes - f0 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (p5 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (b5 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,c5 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:c5 M pairs lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,c5 M pairs lanes x:=fun x hx=>o x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have zl:∀ x ∈ acc.reverse++l2,c5 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold t6 at i;simp only [af,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,h8] at i
  have l:b5 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact X3 zl hnc
  rw [Oa true (w::ws)];unfold z6;simp only [List.mem_append]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=List.any_eq_true.mp zd;have f:=List.all_eq_true.mp z1 r zm;rw [List.contains_iff_mem] at f;have zb:land r M=w.tt:=Nat.beq_eq.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [List.map_cons,List.nodup_cons] at zj;rw [List.map_append,List.mem_append] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((List.Sublist.map F.tt hsub').subset za)
   have k:lor (b5 true acc.reverse) (b5 true ws)=2^pairs.length - 1 :=
    W8 hsub' h j l
   simp only [v,k,Nat.beq_refl,c9,ac,↓reduceIte]
   have hnd':((acc.reverse++ws).map F.tt).Nodup:=by
    have u:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zf.sublist (u.map F.tt)
   have hwf':∀ x ∈ acc.reverse++ws,c5 M pairs lanes x:=fun x hx=>by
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
   have zc:f0 (w::acc).reverse=f0 acc.reverse+w.c:=by
    rw [List.reverse_cons,Oc];change f0 acc.reverse+(w.c+0)=_;omega
   have ze:Nat.sub (j5 K lanes - f0 acc.reverse) w.c =
     j5 K lanes - f0 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,c5 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',c5 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(j5 K lanes - f0 (w::acc).reverse)&&&f9 lanes.length =
     f9 lanes.length:=by
    apply Lr zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (b5 true acc.reverse) w.s1=b5 true (w::acc).reverse:=by
    rw [List.reverse_cons,w4];change (b5 true acc.reverse)|||w.s1=(b5 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (b5 true (w::acc).reverse) (b5 true ws)=2^pairs.length - 1:=by
    apply W8 hsub' m j;rw [n];exact l
   simp only [s,c9,↓reduceIte,x4,ze,h8,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map F.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,c5 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
theorem Mk {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List F}
  {A req:List ℕ}
  (za:u5 M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (zn:(m5 m60 j f K req M k).all
   (fun s=>!i4 M target z m60 j K true s.ls s.pz s.ws)=true) :
  V M A K req:=by
 have zv:=za;unfold u5 at za
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h8,q1,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have qc:target≠0:=fun he=>by simp [he] at zt
 have qb:target≠M:=fun he=>by simp [he] at zr
 let pairs:=r3 M target (List.range h9)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=O1 M target (List.range h9)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ i8 (d9 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (j2 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,qd⟩,_⟩:=t p hp
  have o:target&&&p.1=g7&&&p.1:=by
   rw [zq,Nat.and_assoc,Nat.and_comm M p.1,z1]
  refine ⟨z1,?_,?_,qd,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,c5 M pairs lanes w:=fun w hw=>H8 (zb w hw);apply Ae zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
 have zc:(⟨0,f - f0 l,l⟩:i0) ∈ m5 m60 j f K req M k:=by
  unfold m5;rw [zf,q,r]
  have h1:=W9 zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [f0,b5] using h1
 have zd:∀ w ∈ l,c5 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map F.tt).Nodup:=m.sublist (i.map F.tt);have htr':=m1 hpor'
 have hcard_l:l.length <= K+1:=by
  have:=m2 htr';rw [List.toFinset_card_of_nodup zg,List.length_map] at this;omega
 have zw:=G8 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=D0 zd (by omega)
 have x:=k5 lanes.length (j5 K lanes) (f0 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:p3 (fun M'=>j2 M' A) lanes K 1 (f - f0 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have qe:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j2 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=List.mem_map.mp (z0 w (i.subset hw))
  have qa:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,Nat.and_assoc,Nat.and_comm M _,qe.1]
  rw [qa]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Z2 (avM_fn:=fun M'=>j2 M' A) qc qb zk n K true 0
  (f - f0 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=List.all_eq_true.mp zn ⟨0,f - f0 l,l⟩ zc;change !i4 M target z m60 j K true 0 (f - f0 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem c4 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:(m5 m60 e h K req M (j8 M target lanes A)).all
   (fun s=>!i4 M target f m60 e K true s.ls s.pz s.ws)=true) :
  V M A K req :=
 Mk (N6 j) hL i
theorem d6 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:(m5 m60 e h K [] M (j8 M target lanes A)).all
   (fun s=>!i4 M target f m60 e K true s.ls s.pz s.ws)=true) :
  N M A K :=
 L9 (c4 j hL i)
theorem m3 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)}
  (j:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,b9 p.1 (p.2 - 1))
  (i:(m5 m60 e h K [] M (j8 M target lanes Y)).all
   (fun s=>!i4 M target f m60 e K true s.ls s.pz s.ws)=true) :
  b9 M K :=
 Y9 (d6 j (fun p hp=>Lw (hL p hp)) i)
theorem Kw {M target e m60 h i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List F}
  (hI:f=j8 M target lanes A)
  (k:a3 M target e m60 h i K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (j:([⟨0,Nat.sub i (f0 f),f⟩]:List i0).all
   (fun s=>!i4 M target e m60 h K true s.ls s.pz s.ws)=true) :
  V M A K A:=by
 subst hI;exact Lb k hL j
theorem Y0 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ} {j:List F}
  (hI:j=j8 M target lanes A)
  (k:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:(m5 m60 e h K req M j).all
   (fun s=>!i4 M target f m60 e K true s.ls s.pz s.ws)=true) :
  V M A K req:=by
 subst hI;exact c4 k hL i
theorem Y7 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {j:List F}
  (hI:j=j8 M target lanes A)
  (k:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:(m5 m60 e h K [] M j).all
   (fun s=>!i4 M target f m60 e K true s.ls s.pz s.ws)=true) :
  N M A K:=by
 subst hI;exact d6 k hL i
noncomputable abbrev A7 (h target e m60 f k:ℕ) (s:i0):Bool :=
 !i4 h target e m60 f k true s.ls s.pz s.ws
noncomputable abbrev y4 (h target e m60 f k:ℕ) (q:Bool×i0):Bool :=
 !i4 h target e m60 f k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev a7 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (m5 M60 GD BI K req M (j8 M T L A)).all (A7 M T NG M60 GD K)
theorem Nl {K m60 u:ℕ} {masks:List ℕ}
  (z1:a3 a6 g7 u m60 0 0 K []=true)
  (v:Y.all (fun x=>(land x a6==x)&&(x != 0)&&(x != a6))=true)
  (z0:(m5 m60 0 0 K [] a6 (j8 a6 g7 [] Y)).all
   (fun s=>masks.any (fun m=>s.ws.map F.tt==B m))=true)
  (every:∀ m ∈ masks,V a6 (B m) K (B m)) :
  b9 a6 K:=by
 have f:=N6 (A:=Y) z1;have z:=f;unfold u5 at f
 simp only [af,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h8,q1,
  decide_eq_true_eq,List.all_eq_true,ad,List.contains_iff_mem] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,t⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=r3 a6 g7 (List.range h9)
 have o:∀ w ∈ j8 a6 g7 [] Y,c5 a6 pairs [] w :=
  fun w hw=>H8 (j w hw)
 apply Y9;apply L9;apply Ae z a4;intro l hl zs hz hp;obtain ⟨i,p⟩:=List.mem_filter.mp hl;have r:l.Sublist (j8 a6 g7 [] Y):=List.mem_sublists.mp i;obtain ⟨q,y⟩:=af _ _ ▸ p
 have n:(⟨0,0 - f0 l,l⟩:i0) ∈
   m5 m60 0 0 K [] a6 (j8 a6 g7 [] Y):=by
  unfold m5
  have h1:=W9 (lanes:=[]) z2 (fun _ h=>by cases h)
   (j8 a6 g7 [] Y) [] l r
   (by simpa using k) (by simpa using o)
   (by simpa using q) (by simpa [t,f9,j5] using y)
  rw [t];simpa [f0,b5,f9,j5] using h1
 have h:=List.all_eq_true.mp z0 ⟨0,0 - f0 l,l⟩ n;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Lj v (every m hm) zs hz hp
abbrev aw:=[(620908581,5),(766771245,6),(1331205,5),(221564928,6),(630607909,7),(9850917,7)]
abbrev ax:=[(13962052416,6),(11814044352,6),(7518028231,7),(16106189775,8),(16110060495,9)]
abbrev ay:=[(7635468743,10)]
abbrev az:=[(654473703,10)]
abbrev aF:=[(119304192,8)]
abbrev aN:=[(119275975,9)]
abbrev bc:=B 4094
abbrev bd:=B 3839
abbrev be:=B 4031
abbrev bf:=B 3838
abbrev bg:=B 4087
abbrev bh:=B 3807
abbrev bi:=B 4091
abbrev bj:=B 3831
abbrev bk:=B 4063
abbrev bl:=B 3967
abbrev bn:=B 2047
abbrev bo:=B 3837
abbrev bp:=B 4079
abbrev bq:=B 3835
abbrev br:=B 3583
abbrev bs:=B 3823
abbrev bt:=B 3071
abbrev bu:=B 2043
abbrev bv:=B 3999
abbrev bw:=B 3567
abbrev bx:=B 3935
abbrev bz:=B 2046
abbrev bL:=B 2039
abbrev bR:=B 2015
abbrev ca:=B 3579
abbrev cb:=B 3551
abbrev cc:=B 4093
abbrev cd:=B 4030
abbrev ce:=B 3959
abbrev cf:=B 2045
abbrev cg:=B 2031
abbrev ch:=B 3069
abbrev ci:=B 3055
abbrev cj:=B 2815
abbrev ck:=B 3966
abbrev cl:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cm:=0x20820820820820820820820820820820820820820820820820820
abbrev cn:=0xfffffffffffffffffffffffffffffffffffffff
abbrev co:=0x3fffffffffffffffffffffffffffffffffffff
abbrev cp:=1056964608
abbrev cq:=4363141380
abbrev cr:=67645734912
abbrev cs:=34905131040
abbrev ct:=0x1c01812022432842c534c6526136946d57167577de
abbrev cu:=2181570690
abbrev cv:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev cw:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cx:=16515072
abbrev cy:=8726282760
abbrev cz:=0x7fffffffffffffffffffffffffffffffffff
abbrev da:=0x7fffffffffffffff
abbrev db:=801045487
abbrev dc:=1090785345
abbrev dd:=258048
abbrev de:=0xfffffffffffffffffffffffff
abbrev df:=0x20820820820820820820820820820
abbrev dg:=0x7ffffffffffffffffffffffff
abbrev dh:=0x1011443064073883c944a34b44d4505935d679889981a85b8dc7dd8df8e2
abbrev di:=0x7ffffffff
abbrev dj:=0x1411431443064473883493ca40b40d44f5d35d55d675975b75c8df8e18e2
abbrev dk:=50478382063
abbrev dl:=0x20820820820820
abbrev dm:=10385895
abbrev dn:=0x3c03013824034443454063c738844934a30b44c40d40f4508527938148958d67d789885981a8db7dc79d8de89f8a18e2
abbrev dp:=0xfffffffffffffff
abbrev dq:=0x1c02c12021832442853464473883093ca40b40c3cd44f4506527536946156d671775871971b75c7de8df8e18e2
abbrev dr:=51266911168
abbrev ds:=50176125870
abbrev dt:=0xffffffffffffffff
abbrev du:=0x1c01812022432842c534c7d27938148558968d77987d981a85b89c8dd7de
abbrev dv:=654473703
abbrev dw:=51266908207
abbrev dx:=632830050
abbrev dy:=168215437
abbrev dz:=16361718735
abbrev ea:=664694823
abbrev eb:=766955565
abbrev ec:=41876093415
abbrev ed:=10385856
abbrev ee:=7635496960
abbrev ef:=0xfffffffff
abbrev eg:=0xffffffffffffffffffffffff
abbrev eh:=1864128
abbrev ei:=0xffffffffffffffffffffffffffffffff
abbrev ej:=16110060495
abbrev ek:=0x20820820
abbrev el:=0x48030148218360478550638748848968a80b4cc4ce4cf6507d15526d68576d86da89d85e860
abbrev em:=0x20820820820
abbrev en:=59961260130
abbrev eo:=51266911215
abbrev ep:=10119590
abbrev er:=8758216605
abbrev es:=788724719
abbrev et:=119275975
abbrev eu:=117440967
abbrev ev:=42508761152
abbrev ew:=41888004194
abbrev ex:=41418237986
abbrev ey:=40802347430
abbrev ez:=16110121935
abbrev fa:=0x20820820820820820820820
abbrev fb:=0x820820
abbrev fc:=8758150016
abbrev fd:=8590377869
abbrev fe:=7516221895
abbrev ff:=50478189551
abbrev fg:=39728601445
abbrev fh:=0x4403013823c34043453464473883c940a30b5d25d37587598de8df
abbrev fj:=119275527
abbrev fk:=0x820820820820820
abbrev fl:=8757887884
abbrev fm:=10119552
abbrev fo:=9850917
abbrev fp:=42508759074
abbrev fq:=39738298405
abbrev fr:=0x3805012022036848053464c74c850964a7cb3cc54d50e4cf6d08518525d37d48157568d78d885981a7db8dc79d7de8608e2
abbrev fs:=0x3fffffffffffff
abbrev ft:=1331205
abbrev fu:=0xc224878c7cd84e80f8908d15547987d981a85b89c8dd860
abbrev fv:=0x38050120368480530648738830960a78b34c4cd50e48f6507d17d25d38147957568d77d879981a8db8dc85d85f8e2
abbrev fw:=0x806812023835048056866476483494ca7cb64c60d68e64f4907916926d36146556568577196da89d81e89f8a08a1
abbrev fx:=647653760
abbrev fy:=630730786
abbrev fz:=620771426
abbrev ga:=117469191
abbrev gb:=100663686
abbrev gc:=33964037
abbrev gf:=1835463
abbrev gg:=11451115
abbrev gh:=0x820820820
abbrev gi:=0x4403013823433c440540644738830934a3cb3cc40d44f4507526136946556d671771875971b75c8de8df8e18e2
abbrev gj:=8758149133
abbrev gk:=8757969805
abbrev gl:=7603748930
abbrev gm:=0x48030148218360478550638748848968a80b4cc4ce4cf6507d15526d68578587d979a81b75c8dd81e8608e2
abbrev gn:=0x2005013823836848052465473c83896ca84b6cc58d40e68f7108915525945956567d77186da79d85e8a08a1
abbrev gp:=0x805013822036848052065473c86ca84b68c58d40e6cf7108917127136946d56167976987197dd81e81f8a0
abbrev gq:=0x805012023836848055064c74c834964a7cb38c54d54e6d08514d26167978187997da85b75c8dd7de81f8e2
abbrev gr:=9975906
abbrev gu:=1864135
abbrev gv:=0xfffff
abbrev gw:=409989
abbrev gx:=119304199
abbrev gy:=0x820820820820
abbrev gz:=40802347392
abbrev ia:=37581109475
abbrev ib:=7635468743
abbrev ic:=7518028231
abbrev ie:=162279
abbrev ig:=0x4c04815c25035445856466077486896ca70b34c44e44f4506126537147556966d77de8e08e18e2
abbrev ii:=766771245
abbrev ij:=630607909
abbrev ik:=234938368
abbrev il:=0x4806014821833047855466c75483ca84b4cc64d60e6cf6507d151269361681771989d81e89f
abbrev im:=0x3806812035048053466476886494ca7cb60d60f4907917927538147d55d68d76d97dc85d8e2
abbrev io:=0x38068120350480530660738830948a78b3cc6cd5508518527538147955d68d76d875c7dd8e2
abbrev ip:=0x38050120368480530648738830960a78b34c4cd50e48f6507d15536d68576586d989d7de85f
abbrev iq:=0x806813822035048052066c73c854a84b50c70d40e54f59089159261379769871a7dd81e8a0
abbrev ir:=42540628455
abbrev it:=42540625959
abbrev iu:=41886317031
abbrev iv:=16361779215
abbrev iw:=10226151
abbrev ix:=0xffffffff
abbrev iy:=0x7927d38148558968d77987d981a85b89c8dd
abbrev iz:=0x6006816c26437047456066c764868970a74b60c64d68e6cf7107515135546996da81f860
abbrev ja:=0x7ffffffffffffffffffffff
abbrev jb:=0xc22483ce5546da860
abbrev jc:=0x4804c15c25035445856066477486896ca70b44e44f4505945d571a75b8e08e18e2
abbrev jd:=0x1c01812822032442c524828934c40e40f6526137146956d67576da71b7de8a08a1
abbrev je:=0x20820
abbrev jf:=8758150029
abbrev jg:=7633661959
abbrev jh:=7633633735
abbrev ji:=647651366
abbrev jj:=632295456
abbrev jk:=42540628416
abbrev jl:=42508761186
abbrev jm:=255651855
abbrev jn:=234881038
abbrev jo:=16106189775
abbrev jp:=134660109
abbrev jq:=12483
abbrev jr:=119304192
abbrev js:=119275968
abbrev jt:=0xfffffffffffffffffffff
abbrev ju:=0x20050138368480548730960a78b54d6d08516567d77987d981a85b75c8dd8e2
abbrev jv:=786627
abbrev jw:=1863687
abbrev jx:=1311045
abbrev jy:=0x1413064473883c940a34b5d37598df
abbrev jz:=8590197645
abbrev ka:=620908581
abbrev kb:=238551054
abbrev kc:=221564928
abbrev kd:=153354249
abbrev ke:=151589
abbrev kf:=9963942
abbrev kg:=8785953
abbrev kh:=41886316992
abbrev kk:=41439881600
abbrev kl:=33816965
abbrev km:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev kn:=0x820820820820820820
abbrev ko:=0x29a219a69a69669a69e6a269a6928a239e79218a28e4965969a69
abbrev kp:=0x1040041041001041041041041001041041000000040041041041
abbrev kq:=0x1040040001040040041040000041040000000040000040001041
abbrev kr:=0x1040001000001001040040000001041041000000041041041041
abbrev ks:=0x1040000040041040040000000000000000001000000000041001
abbrev kt:=0x1000040000040000001040040040040041040000040000040001
abbrev ku:=0x1000040000000000040001000041040000000040000040000040
abbrev kv:=0x1000000000000001000040000000040040040000001000000001
abbrev kx:=0x20820820820820820
abbrev ky:=9853248
abbrev kz:=1863680
abbrev la:=0x40001040001000000001041001000001000001000000001040
abbrev lc:=0x40000041000040001001041001001041000000000001001040
abbrev ld:=771943296
abbrev lf:=755159085
abbrev lg:=698781696
abbrev lh:=664697280
abbrev li:=664535079
abbrev lj:=637689894
abbrev lk:=255651840
abbrev ll:=251659215
abbrev lm:=221511693
abbrev ln:=167953293
abbrev lp:=0x1001001000001000040001000000000040000001001001041
abbrev lq:=7518056455
abbrev lr:=50331843
abbrev lu:=0x4403413823c33044052c62ca40c4505d25d675875c8de8e2
abbrev lv:=0x1411443064473883c934a40b40d4505d35d675975c8df8e2
abbrev lw:=49392315310
abbrev lx:=48330362925
abbrev ly:=41887991906
abbrev lz:=41875945570
abbrev ma:=39738300736
abbrev mb:=15270936590
abbrev md:=13962104832
abbrev me:=0x20050138368480548730960a78b54d6d08516567d789d
abbrev mf:=990101243
abbrev mg:=783810606
abbrev mh:=732868651
abbrev mi:=221512512
abbrev mj:=0xffffffffffffff
abbrev ml:=9320640
abbrev mm:=8590246797
abbrev mo:=7519875138
abbrev mq:=7518056896
abbrev mr:=50176125824
abbrev ms:=41439879206
abbrev mt:=409984
abbrev mu:=39738149221
abbrev mv:=33964421
abbrev mw:=29451093723
abbrev mx:=15270993920
abbrev my:=147845
abbrev mz:=13962052416
abbrev nd:=11814044352
abbrev nf:=0x7987d981a85b89c8dd
abbrev ng:=0x10228840e59471a8a0
abbrev nh:=9975872
abbrev ni:=9850880
abbrev nj:=755161965
abbrev nl:=749731884
abbrev nm:=654471207
abbrev nn:=637692326
abbrev np:=184549387
abbrev nq:=1331520
abbrev nr:=119304640
abbrev nt:=102236166
abbrev nv:=0x3ffff
abbrev nx:=7635496967
abbrev ny:=145635
abbrev nz:=85459010
abbrev nC:=83886146
abbrev nD:=33832960
abbrev nE:=33702277
abbrev nF:=33554821
abbrev nG:=0xfe00000000000000000007f8000000
abbrev nH:=0x1c01812022432842c534c4d26587de
abbrev nI:=0xc26066476c868970a74b3ce554860
abbrev nJ:=0x8120760c68d64e6cf71075151381f
abbrev nK:=0x299e69e7a28a289e78e18669658a4
abbrev nL:=0x259a38e18639659249e4924965966
abbrev nM:=784001920
abbrev nN:=766958400
abbrev nO:=749912108
abbrev nP:=664697319
abbrev nQ:=637689856
abbrev nR:=553785441
abbrev nS:=195567
abbrev nT:=119304647
abbrev nU:=102260736
abbrev nV:=100688256
abbrev nW:=0x1041041041001000000041040000
abbrev nX:=0x1041040041041000000000040000
abbrev nY:=0x1041040001041040041001000001
abbrev nZ:=0x1040041040000001000001000000
abbrev oa:=0x1040040001041041000000041041
abbrev ob:=0x1040000001000000000001000001
abbrev oc:=0x1000000041000041001001000001
abbrev od:=0x1000000000041040000000041040
abbrev oe:=0x1000000000000000000000041041
abbrev og:=68719476672
abbrev oh:=49392126894
abbrev oi:=44034330624
abbrev oj:=42530402343
abbrev ol:=42506664034
abbrev oo:=41885907042
abbrev oq:=41439725990
abbrev os:=39728599077
abbrev ot:=39728449893
abbrev ou:=16110121920
abbrev ov:=16106128335
abbrev ow:=15270937486
abbrev ox:=15267267456
abbrev oy:=12888096768
abbrev oz:=0x8a69a39a69a69659628a29628a4
abbrev oA:=0x8618a38a3
abbrev oB:=0x820820820820820820820820820
abbrev oC:=0x41001041041041040001001001
abbrev oD:=0x40000000040001040000040000
abbrev oE:=9971746
abbrev oF:=9853285
abbrev oG:=8788032
abbrev oH:=1585218
abbrev oI:=0x21861
abbrev oJ:=0x1001000040000040000000000
abbrev oK:=0x1000040001000041040041040
abbrev oL:=8758018061
abbrev oM:=85197120
abbrev oN:=7635497415
abbrev oO:=7633662400
abbrev oP:=7603761154
abbrev oQ:=7601664000
abbrev oR:=7601651778
abbrev oS:=6513229826
abbrev oT:=158118
abbrev oU:=10383399
abbrev oV:=0x218e38e3
abbrev oW:=0x208628e3
abbrev oX:=0x41041041041040001001000
abbrev oY:=0x41000040041000000041000
abbrev oZ:=0x25962924861922965965965
abbrev o0:=0x1041041000040040001000
abbrev o5:=0x1000000001000001000040
abbrev o8:=0x1000000000041000001041
abbrev pa:=801045440
abbrev pb:=704815104
abbrev pc:=654313959
abbrev pd:=637534246
abbrev pe:=630610277
abbrev pf:=587345955
abbrev pg:=251719695
abbrev ph:=238608384
abbrev pk:=221512525
abbrev pl:=221511680
abbrev pm:=167773069
abbrev pn:=167772172
abbrev po:=134479885
abbrev pp:=117469639
abbrev pt:=0x7ffffff
abbrev pu:=278917
abbrev pv:=262533
abbrev pw:=153957
abbrev px:=147844
abbrev py:=0x40040000000040000000
abbrev pA:=0x40000000001000040000
abbrev pB:=0x219248e69a68a2965964
abbrev pC:=0x20820820820820820820
abbrev pD:=0x1fffffffffffffffffff
abbrev pE:=0x1041000040001040041
lemma e5:Y.all (fun x=>(Nat.land x a6==x)&&(x != 0)&&(x != a6))=true:=by decide +kernel
lemma e7:Y.Nodup:=by decide +kernel
abbrev Kn:List (ℕ×ℕ):=[]
abbrev Ko:List (ℕ×ℕ):=[]
abbrev Kp:=[(100687878,4),(nt,5),(50343939,5)]
abbrev Iq:=[(jv,4)]
abbrev Ir:=[(nq,4)]
abbrev Is:=[(eu,6),(gf,6),(js,6),(fj,6)]
abbrev It:List (ℕ×ℕ):=[]
abbrev Iu:=[(ft,4)]
abbrev Iv:=[(fm,5)]
abbrev Iw:List (ℕ×ℕ):=[]
abbrev Cp:List (ℕ×ℕ):=[]
abbrev Cv:=[(gf,6),(kf,4),(9701733,5)]
abbrev Js:=[(jx,5),(455,5)]
abbrev Fh:=aw
abbrev Jc:List (ℕ×ℕ):=[]
abbrev Jp:=[(lr,5),(455,5)]
abbrev Ft:=aw
abbrev Fu:=[(ka,5),(ii,6),(ft,5),(kc,6),(ij,7)]
abbrev Ix:List (ℕ×ℕ):=[]
abbrev Jf:=[(kd,4)]
abbrev Iy:=[(455,5),(ke,5),(155686,4),(oT,6)]
abbrev Iz:=[(ie,9)]
abbrev Ja:=[(ie,9)]
abbrev Jb:=[(ie,9)]
abbrev Kc:=[(nq,5),(798912,5)]
abbrev Jd:=[(ft,5),(kz,5),(jx,5),(nq,5),(eh,7)]
abbrev Je:=[(gu,9)]
abbrev Jg:=[(oT,6),(pw,6),(29127,6)]
abbrev Jh:=[(ed,8),(jx,5),(ft,5),(oT,6),(ie,8),(pw,6),(29127,6)]
abbrev Ji:=az
abbrev Jj:=[(158080,4)]
abbrev Jk:=[(fm,6)]
abbrev Jl:=[(fe,8)]
abbrev Jm:=[(lw,9)]
abbrev Jn:=[(ep,8)]
abbrev Jo:=[(nn,9)]
abbrev Jq:=[(eu,7)]
abbrev Jr:=[(kk,8)]
abbrev Jt:=[(gf,7)]
abbrev Ju:=[(nn,8)]
abbrev Jv:=[(nt,5),(12888047628,4)]
abbrev Jw:=[(mb,8)]
abbrev Jx:=[(ow,9)]
abbrev Jy:=[(oT,6)]
abbrev Jz:=[(fm,6)]
abbrev Ka:=[(ic,8),(jh,8)]
abbrev Kb:=ay
abbrev Kd:=[(jx,5),(fj,6),(js,7),(oM,5)]
abbrev Bb:=aN
abbrev Bc:=aN
abbrev Bd:=[(gf,7),(jx,5),(nt,5),(eu,7)]
abbrev Be:=aN
abbrev Bf:=ay
abbrev Bg:=ay
abbrev Bh:=[(et,8),(jx,5),(js,6),(fj,6),(gb,5),(ej,9),(mi,6)]
abbrev Bi:=[(119275520,5),(kz,5)]
abbrev Bj:=[(fj,6)]
abbrev Bk:=[(ed,8),(ma,7),(mq,7),(gz,5)]
abbrev Em:=[(jn,5)]
abbrev Bl:=[(ee,7),(jg,7),(lq,7)]
abbrev Bm:=[(os,6),(fq,8),(ee,7),(ms,7),(oj,9),(nx,9),(jg,7),(lq,7)]
abbrev Bn:=[(it,11)]
abbrev Bo:=[(kz,5)]
abbrev Bp:=aF
abbrev Bq:=[(ee,9)]
abbrev Br:=aF
abbrev Bs:=[(jn,5)]
abbrev Bt:=[(eb,9),(kz,5),(oj,9),(mx,8),(nU,5),(ka,6),(fq,8)]
abbrev Bu:=[(nm,8),(ke,5),(nt,5),(ft,5),(gx,8),(fo,7),(pd,5),(ga,6)]
abbrev Bv:=[(lh,10)]
abbrev Bw:=[(it,11)]
abbrev Bx:List (ℕ×ℕ):=[]
abbrev Fl:=[(fj,6),(jg,7),(ee,7),(kc,6),(ik,5),(ft,5),(jn,5),(md,6),(nx,9)]
abbrev Fm:=[(fj,6),(jg,7),(ee,7),(kc,6),(ik,5),(ft,5),(jn,5),(md,6)]
abbrev By:=[(ft,5),(ee,7),(nm,8),(fj,6),(eb,9),(pd,5),(lx,9),(ik,5),(iv,10),(jn,5)]
abbrev Bz:=[(jk,11)]
abbrev Ca:=[(ee,9)]
abbrev Cb:=aF
abbrev Cc:=[(kk,8),(mx,8),(nU,5),(oy,4),(gz,6),(fx,8),(fm,6)]
abbrev Cd:=[(mr,11)]
abbrev Ce:=[(lh,10)]
abbrev Cu:=[(eu,6)]
abbrev Cw:=[(ld,7),(11184768,5),(ph,5),(fx,7)]
abbrev Cf:=[(md,6),(ee,7),(js,6),(kc,6),(ed,8),(nV,5),(mz,6),(nM,8),(mi,6)]
abbrev Cg:=[(dr,12)]
abbrev El:=[(lm,6)]
abbrev Ec:=[(lg,6),(ky,6),(mi,6)]
abbrev Ch:=[(5591040,4),(369098774,4),(369188864,4),(ed,8),(nm,8),(et,8),(971477049,9),(dm,10),(ds,11),(mw,11),(og,12),(61218459705,9),(oT,6),(pw,6),(dv,10),(jx,5),(gb,5),(ej,9),(ms,7),(ey,7),(oq,7),(ft,5),(fe,7),(js,6),(ij,7),(oO,7),(fx,7),(ou,8),(jg,7),(kk,7),(ji,7),(ic,7),(dw,12),(nV,5),(5506368,4)]
abbrev Ci:=[(pf,8)]
abbrev Cj:=[(ml,8)]
abbrev Ck:=[(oG,5),(ke,5),(137313,5),(kg,5),(fo,7)]
abbrev Cl:=[(oF,9)]
abbrev Cm:=[(647653798,10)]
abbrev Cn:=[(ny,8)]
abbrev Co:=[(ny,8)]
abbrev Cq:=[(nl,4)]
abbrev Cr:=[(eh,6),(gf,6)]
abbrev Cs:=[(fm,5),(kf,4)]
abbrev Ct:=[(gf,6),(715,5),(15036056462,5),(11814044363,7),(11814043659,5),(2884299,6),(16110059535,7),(nd,6),(ic,7)]
abbrev Cx:=[(kz,5),(ft,5),(fj,6),(nm,8),(ji,7)]
abbrev Cy:=[(ga,7),(fj,7)]
abbrev Cz:=[(eu,7)]
abbrev Da:=[(ij,8)]
abbrev Fg:=[(fj,6),(kg,4),(ni,4),(nQ,4),(lj,6),(fo,6),(ga,6),(ij,7),(fo,7)]
abbrev Dg:=[(eh,7),(798912,5),(js,7),(85217280,5),(oM,5),(51130368,5)]
abbrev Fr:=[(fj,6),(kg,4),(ni,4),(nQ,4),(lj,6),(fo,6),(ga,6),(ij,7),(gx,9)]
abbrev Fs:=[(fj,6),(kg,4),(ni,4),(nQ,4),(lj,6),(fo,6),(ga,6),(ij,7)]
abbrev Db:=[(153354816,4),(lg,6),(mi,6),(2929344,6),(ld,7),(nM,8),(lh,9)]
abbrev Dc:=[(mi,6)]
abbrev Ff:=[(fo,6),(ep,6),(jv,4),(kg,4),(gu,7),(iw,7),(eh,6),(ky,6),(oU,7),(fm,6),(fo,7)]
abbrev Fp:=[(fo,6),(ep,6),(jv,4),(kg,4),(gu,7),(iw,7),(eh,6),(ky,6),(oU,7),(jq,5),(455,5),(ke,5)]
abbrev Fq:=[(fo,6),(ep,6),(jv,4),(kg,4),(gu,7),(iw,7),(eh,6),(ky,6),(oU,7)]
abbrev Dd:=[(eb,9),(pa,10),(dv,9),(gg,9),(749734656,4)]
abbrev De:=[(mh,10),(gg,10)]
abbrev Df:=[(dm,10),(es,11)]
abbrev Dh:=[(kg,4),(455,5),(2275,5),(143395,5),(jx,5),(ft,5),(fo,7),(gf,7),(ed,9)]
abbrev Di:=az
abbrev Dj:=[(eh,7),(fm,6),(kz,5),(ky,7),(9701696,5)]
abbrev Dk:=[(ml,8)]
abbrev Dl:=[(ml,8)]
abbrev Dm:=[(eh,7),(798912,5),(ky,7),(oG,5)]
abbrev Dn:=[(lk,9)]
abbrev Do:=[(es,11),(jm,10)]
abbrev Dp:=[(dm,10),(lk,9)]
abbrev Dq:=[(gx,9)]
abbrev Dr:=[(ke,5),(455,5)]
abbrev Ds:=[(eu,7),(jn,5),(np,5),(715,5)]
abbrev Dt:=[(ny,8)]
abbrev Du:=[(pp,9)]
abbrev Dv:=[(lj,6),(eu,7),(ga,6),(455,5),(ke,5),(lr,5),(50343939,5)]
abbrev Et:=[(ka,5)]
abbrev Fi:=[(pb,5),(ik,5),(174720,5),(167977,5),(nS,8),(ld,8),(dv,10),(721596459,9),(lf,6)]
abbrev Fj:=[(pb,5),(ik,5),(174720,5),(167977,5),(nS,8),(ld,8),(dv,10)]
abbrev Dw:=[(es,11)]
abbrev Dx:=az
abbrev Dy:=[(gg,10)]
abbrev Dz:=[(lk,9)]
abbrev Ea:=[(pk,7),(ea,9),(dv,9),(2929344,6),(lh,9),(gg,9),(dm,9),(kc,6),(lj,6),(eu,6),(ka,5),(ph,5),(11184768,5),(637536678,5),(et,8),(117469632,5),(kb,5),(mh,9)]
abbrev Eb:=[(lj,6)]
abbrev Fn:=[(455,5),(ke,5),(ia,7),(fg,7),(fe,7)]
abbrev Fo:=[(455,5),(ke,5),(ia,7)]
abbrev Ed:=[(iw,7),(oh,5),(ot,4),(48330178605,7)]
abbrev Ee:=[(iw,7),(46182346752,7),(ia,7),(48330365760,8),(fg,7),(ey,7),(ec,9),(lx,9),(ff,10),(oi,6)]
abbrev Ef:=[(2470,4)]
abbrev Eg:=[(6543114624,4)]
abbrev Eh:=[(553783329,5)]
abbrev Ei:=[(lg,6),(kc,6),(ii,8),(nl,5),(kd,5),(688033833,6),(218157069,5),(766771200,6),(lf,6)]
abbrev Ej:=[(ej,10)]
abbrev Ek:=[(ff,11)]
abbrev Fb:=[(fg,8),(ey,8),(os,6),(fe,8),(7516193223,6),(gz,6)]
abbrev Fd:=[(ma,7),(mq,7),(dm,10),(kh,9),(ey,7),(mu,7),(fe,7),(lq,7),(fg,7),(fq,7),(ic,7),(ec,10)]
abbrev Fe:=[(ma,7),(mq,7),(dm,10),(kh,9),(ey,7),(mu,7),(fe,7),(lq,7),(fg,7),(fq,7),(ic,7)]
abbrev En:=[(iu,11)]
abbrev Eo:=[(fq,7),(ej,9),(ey,7),(50478379055,10),(46182173376,7),(ia,7),(ou,8),(fe,7),(ec,9),(nd,6)]
abbrev Ep:=[(ik,5),(np,5),(ga,7)]
abbrev Eq:=[(ke,5),(ij,8),(pl,5),(kd,5),(ni,5),(3461120,5),(2396169,5),(lg,7),(10915881,7),(221564941,8)]
abbrev Er:=[(ej,10)]
abbrev Es:=[(ff,11)]
abbrev Eu:=[(lf,6),(620910949,7)]
abbrev Fk:=ax
abbrev Fv:=ax
abbrev Fw:=[(mz,6),(nd,6),(ic,7),(jo,8)]
abbrev Ev:=[(gz,5),(oi,6),(md,6),(mz,6),(ey,7),(fq,7),(fg,7),(ot,4),(ic,7),(fe,7),(48318566445,6),(ov,6),(lw,8),(48330365805,10),(ez,10),(jo,8),(48318569325,8),(oh,5),(49392315264,6)]
abbrev Ew:=[(dk,12)]
abbrev Ex:=[(ji,7),(29127,6),(pw,6),(ga,6),(et,9),(ie,9),(gb,5),(ft,5),(jx,5),(gu,8),(fo,7),(eu,7),(ea,10)]
abbrev Ey:=[(kh,9),(mr,11),(fx,8),(mx,8),(fo,7),(dw,12),(dk,12),(dv,10),(ky,6),(fm,6),(nU,5),(nV,5),(kz,5),(ft,5),(ka,6),(kc,6),(jg,7),(5453926400,6),(oy,4)]
abbrev Ez:=[(jr,8),(ft,5),(oM,5),(gu,9),(et,9)]
abbrev Fa:=[(nT,11)]
abbrev Fc:=[(lq,7),(mq,7),(jg,7),(mu,7),(ma,7),(ms,7),(ib,10),(fe,8),(jk,11),(it,11),(fg,8),(ey,8),(ec,10),(oq,7),(oO,7)]
lemma a9:((((((((((O (U 0x38050120368480530648738830960a78b34c4cd50e48f6507d165259369461571689765871b85d7de89f8a1) 5591040 jv Y Y)&&(O (U 0x806812023835048056866476483494ca7cb64c60d68e64f4907915127137147158976986d985d81e85f860) 369098774 jv Y Y))&&(O (U 0x3806812035048053466476886494ca7cb60d60f4907917137158976d985d85f) 369188864 jv Y Y))&&(O (U 0x806866476086c970a74b60c64d68e6cf7107516926536146d571675781e) 100687878 jv Y Y))&&((((O (U 0x806866476086c970a74b50c4cd48e54f5905d16126536946d571675781e) nt jq bc bc)&&(O (U 0x6066476886c970a74b6126536946d5716757) 50343939 jq bc bc))&&(O (U 0x3805012022036848053c65472486ca84b34c4cd54e50f6507d17d25d38548157568d78d87d985a81b8dc79d7de8e2) ed gx bd bc))&&(O (U 0x3806812035048053c66c754a84b60d4907917927538148555d68d775c7dd8e2) nm gx bd bc)))&&((((O (U ct) eu gf Y Y)&&(O (U 0x2001811c22432842c55064874c854958a5cb48c4cd50e54f5905d151251369869981e81f) nq jv Y Y))&&(O (U nJ) js eh Y Y))&&(O (U 0x1c02011822432842c52062074cc50d48e54f5905d16526936146d57167577de81f) fj eh Y Y)))&&((((O (U el) ft 455 Y Y)&&(O (U im) ka jw Y Y))&&(O (U 0x38050120220368480530648730838960a78b34c4cd48e50f6507d17d25d37948157568d77988197da8db8dc85d81e85f8e2) fm jw Y Y))&&(O (U 0x20050138380468548730978a60b54d8506d16125d36946d58d67577597dc8df) ii ep Y Y)))&&(((((((O (U ip) ft 455 bd bc)&&(O (U 0x810c23063873c834940a44b60c68d6ce64f71075151355481f860) kc eh Y Y))&&(O (U dj) 9701733 jw Y Y))&&(O (U 0x38050120380468530648738830978a60b34c4cd50e48f7d06516525d36946158d675765875b85c7de8df8e1) ij iw Y Y))&&((((O (U 0x20050138368480548730960a78b48c4cd50e4cf6507d15536d68576d989d85f) jx 455 bd bc)&&(bf.all (fun a=>bd.contains a)))&&(bf.all (fun a=>bc.contains a)))&&(O (U dj) fo gf bf bf)))&&((((O (U gi) fo eu bi bc)&&(bq.all (fun a=>bd.contains a)))&&(bq.all (fun a=>bi.contains a)))&&(bd.all (fun a=>a==dd||bq.contains a))))&&(((([63,dd].all (fun r=>(dd::[63]).contains r))&&(bd.all (fun a=>a==63||bf.contains a)))&&([63].all (fun r=>(63::[]).contains r)))&&(O (U ng) 971477049 eb bt bd))))&&(((((((O (U dj) ke 455 bc bc)&&(O (U jy) 155686 2470 bf bf))&&(O (U il) kd 455 Y Y))&&(O (U ju) oT lm bd bc))&&((((O (U fh) ie ie bq bf)&&(O (U nH) ie ie bo bf))&&(O (U ip) kz jq bd bc))&&(O (U 0x4805014c25435845c520748c4cd50e54f5905d16126936546d571675781f) nq lr bg bc)))&&((((O (U 0x4804c15025435845c5) 798912 jq bg bc)&&(bj.all (fun a=>bd.contains a)))&&(bj.all (fun a=>bg.contains a)))&&(O (U gq) pw lm bd bc)))&&((((O (U gp) 29127 lm bd bc)&&(bd.all (fun a=>a==cx||bj.contains a)))&&([63,4032,dd,cx].all (fun r=>(cx::[63,4032,dd]).contains r)))&&([63,4032,dd].all (fun r=>(63::[4032,dd]).contains r)))))&&(((((((bd.all (fun a=>a==4032||bo.contains a))&&([4032,dd].all (fun r=>(4032::[dd]).contains r)))&&([dd].all (fun r=>(dd::[]).contains r)))&&(O (U ct) dv dm bd bd))&&((((O (U ng) mf es bt bd)&&(O (U 0x1c02c12021832442853464473883093ca40b40c3cd44f4504d25d35d55d665875975b75c7de8df8e18e2) 158080 455 Y Y))&&(O (U dn) fe ep bh bj))&&(O (U 0x1c02c12022431842853464473883c930a40b40c40d4504d25d35d665875975c7de8df8e2) lw jo bh bh)))&&((((O (U dq) nn gu bs bj)&&(O (U 0x4403413823033c44052c62c92ca40c44f5d25d55d675875b75c8de8e18e2) kk jh bi bc))&&(O (U dq) nn gu bo bf))&&(O (U 0x2008013836845052468473883c96ca54b3cc78d6104918527d38147956567d76d889989d8df) 12888047628 2470 bf bf)))&&(((([63,4032,dd,cx,cp,cr].all (fun r=>(63::[4032,dd,cx,cp,cr]).contains r))&&([4032,dd,cx,cp,cr].all (fun r=>(4032::[dd,cx,cp,cr]).contains r)))&&([dd,cx,cp,cr].all (fun r=>(dd::[cx,cp,cr]).contains r)))&&(bd.all (fun a=>a==cp||bs.contains a)))))=true:=by decide +kernel
lemma b6:(((((((((([cx,cp,cr].all (fun r=>(cp::[cx,cr]).contains r))&&([cx,cr].all (fun r=>(cx::[cr]).contains r)))&&(bd.all (fun a=>a==cr||bh.contains a)))&&([cr].all (fun r=>(cr::[]).contains r)))&&((((O (U dn) ic fx bh bj)&&(O (U 0x3c03413824034443052462892ca40c44f8527d38148958d67976d871b75c89e8e1) jh fx bh bj))&&(O (U nJ) js eh bg bg))&&(O (U 0x4805014c25435845c520760c68d64e6cf71075181f) oM jq bg bc)))&&((((O (U ct) et et bs bj)&&(O (U ct) ib ib bo bf))&&(O (U fw) gb 455 bd bc))&&(O (U dh) ej eb bd bd)))&&((((O (U 0x810c220724860c68d6ce64f7107515135546d96da81f860) mi eh Y Y)&&([63,4032,cx,cp,cr].all (fun r=>(63::[4032,cx,cp,cr]).contains r)))&&([4032,cx,cp,cr].all (fun r=>(4032::[cx,cp,cr]).contains r)))&&([cx,cp,cr].all (fun r=>(cx::[cp,cr]).contains r))))&&((((((([cp,cr].all (fun r=>(cp::[cr]).contains r))&&(O (U ng) mw dz bt bd))&&(O (U du) os fm bh bj))&&(O (U du) fq fx bh bj))&&((((O (U 0x4806014821833047854c664760864934a7cb50c68d48e60f4908115526d36d46556168577196da89d85e89f8608a1) 119275520 jq be bc)&&(O (U el) kz jq be bc))&&(O (U 0x8008120620768c60d64e6cf7107516526936146d571675781e81f) ee ee bd be))&&(O (U io) ms li bd bc)))&&((((O (U fr) ma li bd bc)&&(O (U gn) mq li bd bc))&&(O (U 0x38080120220350468530678730838948a60b34c7cd78e80f4d06516528d36146955d675781885979a7db79c7dd8de89f860) gz jw Y Y))&&(O (U ct) oj kh bd bd)))&&((((O (U iq) jg li bd bc)&&(O (U 0x800c26866476c860970a74b6cc64d60e68f7107516126536946d57167576986da81e860) jn 455 bc bc))&&(O (U gn) lq mg bd bc))&&(bh.all (fun a=>bd.contains a)))))&&(((((((O (U 0x401c634c6526136946d57167577de) ee ee bs bj)&&(O (U 0x3003413823c34044453063473883c940a44b) mx mb bq bf))&&(O (U 0x3803413023c34044456866476086c970a74b50c4cd48e54f5905d151281e) nU jq bi bc))&&(O (U 0x3403014423833c44051c62c82c92ca4cc48d5ce50f5505916526137546956d67177de8e08e18e2) ka kb bi bc))&&((((O (U gi) fq jh bi bc)&&(O (U 0x806812023835048056866476483494ca7cb80c74d7ce44f5d08d16526136948156567977d86d975a8db81c85d85e81f8e2) pd jq bd bc))&&(O (U ct) ga eh Y Y))&&(O (U ct) lh ea bo bf)))&&((((O (U ct) it jk bf bo)&&(O (U nf) lx eb bd bd))&&(O (U 0x806813822035048052066c73c854a84b38c60d4907915127138976987dd81e) ik gb bd bc))&&(O (U 0x2006813835048052466c73883c954a84b3cc60d4907915527138976d87dd85e) jn gb bd bc)))&&((((O (U 0x810c23063873c834940a44b78c80d84e7cf8908d15135547987d981a85b89c8dd81f860) md eh Y Y)&&([63,dd,cx,cp,cr].all (fun r=>(63::[dd,cx,cp,cr]).contains r)))&&(O (U ct) jk it bh bh))&&(O (U 0x808013822036845052068473c86ca54b38c78d6104918127d37948556567d769889989d8df) oy 2470 bq bf))))&&(((((((O (U 0x3003414423833c440530634740844938a3cb48c4cd5ce50f5505917927d38d48158568977987d98da81b85c89d8a08e1) gz kb bi bc)&&(O (U 0x4403413823033c44052c62c92ca40c44f8d27d381479585689775875b75c89e8e1) fx jh bi bc))&&(O (U 0x3003414423833c440530634740844938a3cb60c64d74e68f6d07115d45d55d68e08e18e2) fm kb bi bc))&&(O (U 0x3806812022035048053466476486894ca7cb60d60e60f4907916126d36946556568577196da89d89f8a08a1) nV 455 bd bc))&&((((O (U 0x810c220724878c80d84e7cf8908d15135547988597da81b89c8dd) mz eh Y Y)&&(O (U lu) ld ll Y Y))&&(O (U 0x3c05412426c48453064873083c960a78b34c4cd48e54f6507d17d25d37948557568d77d87998da85b8dc81d81f8e2) 11184768 jw Y Y))&&(O (U 0x3c05416c22448453064876083c930a78b34c4cd64e54f4907d16525136946d561681765871a89d7de81f8a0) ph jw Y Y)))&&((((O (U 0x3806812022038045053466476486897ca4cb60d60e60f7904917537547558d66d985c85f860) fx iw Y Y)&&(cj.all (fun a=>bd.contains a)))&&(O (U 0x10228840e5947987d989a85b81c8dd) 61218459705 eb bt bd))&&(O (U ju) ey ii bd bc)))&&((((O (U io) oq mg bd bc)&&(O (U gp) fe ii bd bc))&&(O (U iq) oO mg bd bc))&&(O (U 0x1410c21431443064473c834938a40b60c74d6ce64f6907115d35545d55d669975a71b75c8df8608e18e2) lg eh Y Y))))=true:=by decide +kernel
lemma c7:((((((((((O (U dj) ky eh Y Y)&&(O (U dh) ou nN Y Y))&&(O (U 0x7d84c634c6521c005e05b64934f7d54c31e181a5088148028dd5cb8d78c51dc7ca3500566444e24d90470537c1) kk ij Y Y))&&(O (U 0x38068120380450530660738830978a48b3cc6cd8505515527538d66d87dc85e) ji li bd bc))&&((((O (U me) ic iw Y Y)&&(O (U 0x5584c050658c5de25a1c228e2e06dc55664424a6d07620db4d50431c964f16134145f15d445) 5506368 nq Y Y))&&(cj.all (fun a=>bt.contains a)))&&(O (U 0x1c01812c22032442854c64875c850954a58b34c44e44f4506526137546956d67177de8e08e18e2) pf jr cg bj)))&&((((O (U 0x1421431446066477486896ca70b44e44f4505d45d55d671a75b8e08e18e2) ml jr bL bj)&&(O (U 0x4403013423833c44055c64874c850954a58b58c5cd48e4cf5105515125535945d575875975a75b75c8de8df8e08e18e2) oG jq bi bc))&&(O (U 0x2c01414425c37448c520644738850968a80b44c8cd8ce4cf6507d15125d35d46d68578d88197da85b8dc79d7de8e2) ke gb bn bc))&&(O (U 0x4403013423833c440540644730834938a3cb3cc40d44e5d25d35d45d55d675875975a75b75c8de8df8e08e18e2) 137313 jq bi bc)))&&((((O (U 0x4403013423833c440540644730834938a3cb3cc40d44e7526136546956d671771875971a75b8de8df8e08e18e2) kg lr bi bc)&&(bu.all (fun a=>bi.contains a)))&&(bu.all (fun a=>bn.contains a)))&&(O (U ct) 647653798 pe bu bu)))&&(((((((O (U ig) ny jr cf bj)&&(O (U jc) ny jr bz bj))&&(O (U 0x3401c24c36447c53c64c72485496ca84b38c4cd54e50f6908116926536d45957168977186da79d81e8608a1) 715 gb bl bc))&&(O (U iz) nl kf Y Y))&&((((O (U dh) 15036056462 nO Y Y)&&(O (U fu) 11814044363 gu Y Y))&&(O (U fu) 11814043659 jw Y Y))&&(O (U jb) 2884299 gf Y Y)))&&((((O (U me) 16110059535 ep bl bg)&&(O (U fu) nd eh Y Y))&&(O (U 0x1411443064473883c934a40b40d4505d35d67988d981a85b7dc89d89f8e2) eb ej bn bl))&&(O (U 0x2401811c22032842c55464874c850958a5cb4cc50d54e48f5905d16d26136546957167576d86d96da85e85f860) 153354816 jv Y Y)))&&((((O (U jb) 2929344 eh Y Y)&&(O (U 0x6c03c10c224354484568638724850a80b60c60d6ce68f4907916526136946d56167d77186da89d89e89f860) ga eh bl bg))&&(O (U 0x6c05410c22433c48456064876c860930a78b68c50d60e6cf6108116525546556567d77186da89d89e8608a1) fj eh bl bg))&&(O (U 0x48030148218378460550638748848980a68b4cc4ce4cf7d06515528566d76d86da8dc85e860) ij pc be bc))))&&(((((((O (U 0x1411421431443064473483893ca40b40d44e40f4505d35d45d55d675975a75b75c8df8e08e18e2) kg jv Y Y)&&(O (U fv) ni jv Y Y))&&(O (U im) nQ jv Y Y))&&(O (U dq) lj eh Y Y))&&((((O (U dj) fo gf Y Y)&&(O (U 0x4805014c25435845c53063873483c940a44b60c68d64e6cf71075169981f) 85217280 jq bg bc))&&(O (U 0x4804c15025435845c56066476886c970a74b) 51130368 jq bg bc))&&(O (U ct) gx nr bp bg)))&&((((Y.all (fun a=>a==cp||bp.contains a))&&([dd,cp,dc,cu,cq].all (fun r=>(cp::[dd,dc,cu,cq]).contains r)))&&(Y.all (fun a=>a==dd||bi.contains a)))&&([dd,dc,cu,cq].all (fun r=>(dd::[dc,cu,cq]).contains r))))&&((((Y.all (fun a=>a==dc||be.contains a))&&([dc,cu,cq].all (fun r=>(dc::[cu,cq]).contains r)))&&(Y.all (fun a=>a==cu||bl.contains a)))&&([cu,cq].all (fun r=>(cu::[cq]).contains r)))))&&(((((((Y.all (fun a=>a==cq||bd.contains a))&&([cq].all (fun r=>(cq::[]).contains r)))&&(O (U ct) lh ea Y Y))&&(O (U dq) 637536678 jw Y Y))&&((((O (U 0x6006816c264370474520724860c6cd64e68f71075151355481f860) 749734656 kf Y Y)&&(O (U jy) oU iw Y Y))&&(Y.all (fun a=>a==63||bc.contains a)))&&([63,dd].all (fun r=>(63::[dd]).contains r))))&&((((O (U ct) dv dm Y Y)&&(O (U jb) gg dm Y Y))&&(bn.all (fun a=>a==63||bz.contains a)))&&([63,4032,dd,cx,cp].all (fun r=>(63::[4032,dd,cx,cp]).contains r))))&&((((bn.all (fun a=>a==4032||cf.contains a))&&([4032,dd,cx,cp].all (fun r=>(4032::[dd,cx,cp]).contains r)))&&(bn.all (fun a=>a==dd||bu.contains a)))&&([dd,cx,cp].all (fun r=>(dd::[cx,cp]).contains r)))))=true:=by decide +kernel
lemma c8:((((((((((bn.all (fun a=>a==cx||bL.contains a))&&([cx,cp].all (fun r=>(cx::[cp]).contains r)))&&(bn.all (fun a=>a==cp||cg.contains a)))&&([cp].all (fun r=>(cp::[]).contains r)))&&((((O (U nI) mh dm br bd)&&(O (U jb) gg dm br bd))&&(O (U 0x30018130248360478538620730850968a80b3cc50d48e54f6d08516d26936145957168977196da7dd85e81f8608a1) 455 gb be bc))&&(O (U 0x1813024836047853484c964a7cb78c7cd44e5cf7508d17927d38d48d56968177987d981a8db8dc85d8608e2) 2275 jq be bc)))&&((((O (U 0x3011824836047857864472c85c974a8cb44e4cf6507d17927d38d48d56968177987d981a8db8dc85d8608e2) 143395 jq be bc)&&(O (U 0x48018148230360478550620748838968a80b4cc48d50e48f6507d15525136d68576d86996da89d85e81f860) jx 455 be bc))&&(O (U el) ft 455 be bc))&&(O (U gm) fo eu be bc)))&&((((O (U 0x48018148230360478550620748838968a80b54c38d54e6d08515926936146d57168976987197dd89e81f8a0) gf eu be bc)&&(O (U 0x5403c12426c484550638768a80b4cc6507d16167977987d981a85b75c8dd8e2) ed nr be bg))&&(O (U ct) dv dm bl be))&&(O (U dj) ky eh bg bg)))&&(((((((O (U 0x4806014821833047855466c75483ca84b50c68d48e54f4908114d26536146d56967d769871989d7de89f8a0) pl jq be bc)&&(O (U 0x51868638c21208081e21b50938f6950838215da74844e2d41428e05dd5cb59c58a4d94c7) 9701696 pl bd be))&&(O (U 0x1411421431446067476486896ca70b60c70d74e64f6906d15d35d45d55d66d971a75b75c8df8e08e18e2) ml jr ce bj))&&(O (U 0x4805c14c25035445853064473483893ca40b40d44e40f4505935d45955d675975a75b75c8df8e08e18e2) oG jq bg bc))&&((((bg.all (fun a=>a==cu||ce.contains a))&&([cu,cq,cs].all (fun r=>(cu::[cq,cs]).contains r)))&&(bg.all (fun a=>a==cs||bL.contains a)))&&([cq,cs].all (fun r=>(cs::[cq]).contains r))))&&((((bg.all (fun a=>a==cq||bj.contains a))&&(O (U 0xc21031446066476c870974a68b3ce40f4505545955d671a75b8608a18e2) lk ed bg bg))&&(O (U 0x6c05413c224484570658740888b68c50d8116527d779d) jm jm bl bg))&&(O (U 0x5804017021032848855463c76c828984b4cc64e40f7d161459579771b81d8a1) lk nr be bg)))&&((((O (U 0x4403413c23033844057466476c860968a70b40c40e44f4507126536147556d669769875a71b75c8de8608e18e2) pb 455 bi bc)&&(O (U 0x3803413c23034044456866476c860970a74b3cc3ce6d265361469571675781e860) ik 455 bi bc))&&(O (U 0x4403413c23033844052c62482c92ca40c40e44f4505d25545d55d67586da75b75c8de8608e18e2) 174720 455 bi bc))&&(O (U 0x4403013c23433844054064473483093ca38b38c40d44f5d25d35545d55d67587596da75b75c8de8df8608e18e2) 167977 455 bi bc))))&&(((((((O (U fh) nS nS bi bc)&&(O (U 0xc26066476c868970a74b60c64d68e6cf7107516126536d4695716757860) np 455 bc bc))&&(O (U jb) 715 455 bc bc))&&(O (U lu) ld ll bi bc))&&((((ck.all (fun a=>bl.contains a))&&(O (U 0x1c02412022832c41853463c738840944a30b40c44d40f4506526d36947157566176d871975b75c7de85f8a18e2) pp oF cd bu))&&(bc.all (fun a=>a==dc||cd.contains a)))&&([dc,cu,cq,cs].all (fun r=>(dc::[cu,cq,cs]).contains r))))&&((((bc.all (fun a=>a==cu||ck.contains a))&&(bc.all (fun a=>a==cq||bf.contains a)))&&([cq,cs].all (fun r=>(cq::[cs]).contains r)))&&(bc.all (fun a=>a==cs||bz.contains a))))&&(((([cs].all (fun r=>(cs::[]).contains r))&&(O (U 0x4403413823c34043052c65d27588de) dv dv bi bc))&&(O (U 0x19830621b38968f51508382139a3881dd34b6514d70457e329c40a359347) 721596459 ie ca bo))&&(ca.all (fun a=>bi.contains a)))))&&(((((((bi.all (fun a=>a==cy||ca.contains a))&&([cy].all (fun r=>(cy::[]).contains r)))&&(O (U 0x1c01812422032842c534c3ce6526136d46957167577de860) gg dv cc bc))&&(O (U ct) 117469632 jw Y Y))&&((((O (U 0xc05416c22433c484524648760830a78b54c4cd64e48f4d07d16d25136946156568176d871a89d85e81f8a0) kb jw Y Y)&&(O (U nI) mh dm Y Y))&&(Y.all (fun a=>a==cx||bg.contains a)))&&([63,4032,dd,cx,cp,dc,cu,cq,cy,cs].all (fun r=>(cx::[63,4032,dd,cp,dc,cu,cq,cy,cs]).contains r))))&&((((Y.all (fun a=>a==4032||cc.contains a))&&([63,4032,dd,cp,dc,cu,cq,cy,cs].all (fun r=>(4032::[63,dd,cp,dc,cu,cq,cy,cs]).contains r)))&&([63,dd,cp,dc,cu,cq,cy,cs].all (fun r=>(63::[dd,cp,dc,cu,cq,cy,cs]).contains r)))&&([dd,cp,dc,cu,cq,cy,cs].all (fun r=>(dd::[cp,dc,cu,cq,cy,cs]).contains r))))&&(((([cp,dc,cu,cq,cy,cs].all (fun r=>(cp::[dc,cu,cq,cy,cs]).contains r))&&([dc,cu,cq,cy,cs].all (fun r=>(dc::[cu,cq,cy,cs]).contains r)))&&([cu,cq,cy,cs].all (fun r=>(cu::[cq,cy,cs]).contains r)))&&([cq,cy,cs].all (fun r=>(cq::[cy,cs]).contains r)))))=true:=by decide +kernel
lemma c0:((((((((((Y.all (fun a=>a==cy||br.contains a))&&([cy,cs].all (fun r=>(cy::[cs]).contains r)))&&(Y.all (fun a=>a==cs||bn.contains a)))&&(e4 db 11 13 (B 4095)))&&((((e4 dv 9 13 bc)&&(e4 gg 9 13 cc))&&(e4 dv 9 13 bi))&&(e4 ed 8 13 bg)))&&((((e4 gx 8 13 bp)&&(O (U 0x1405c14422c37448c544650738838968a80b80c54d3ce6d08515d25546567d78d87d981a85b8dc79d8608e2) 46182346752 ji bn bc))&&(O (U 0x5c04814c25035445857466076486896ca70b70c74d60e64f6906d16d27137546156566976586996da71b75c8de8df8e08e18e2) ia ee bn be))&&(O (U nf) 48330365760 nN Y Y)))&&((((O (U du) fg ep bk bg)&&(O (U iy) ey ep bk bg))&&(O (U 0x18030118248360478520638750968a80b38c4cf6507d15126d68578187d979a85b75c8dd8e2) ke gb be bc))&&(O (U jc) ia ee be be)))&&(((((((O (U dn) fe ep bk bg)&&(bv.all (fun a=>be.contains a)))&&(bv.all (fun a=>bk.contains a)))&&(be.all (fun a=>a==cr||bv.contains a)))&&((((O (U fh) ec ec bn be)&&(O (U lv) lx ej bn bl))&&(O (U 0x38050120368480530648738830960a78b3cc54d6d08518525d38147957568d77988d981a85b8dc7dd85e8e2) oh nO Y Y))&&(O (U du) ot kf Y Y)))&&((((O (U 0x20050138368480548730960a78b54d6d08517925d38148557568d77988d981a85b8dc7dd8e2) 48330178605 ep bn bg)&&(bR.all (fun a=>bn.contains a)))&&(O (U 0x1410c21431443064473c834938a40b78c8cd84e7cf8108915d35545d55d67988198da89b7dc85d85f8a08a18e2) oi eh Y Y))&&(bR.all (fun a=>bk.contains a))))&&((((O (U 0x2405416c23c48451c64c764854934a7cb34c58d70e8917d25d37548558968d78d87d98da85b89c79d7de8e0) ii mb bw bf)&&(O (U iz) nl kf bw bf))&&(O (U 0x6c05410c22433c48456064876c860930a78b64c4cd54e48f4d07d16925136146d56d68177186d989d89e81f8608a1) kd 455 br bc))&&(O (U 0xc02416c23c35448452466483494ca7cb6cc64d68e68f5108116926536146d56967978587d975a81b79c8dd81e8e2) 688033833 lm br bc))))&&(((((((O (U fw) 6543114624 2470 bo bf)&&(O (U 0x1c03416423434c47c52463c76c834954a84b54c40d70e4cf5908918528937547d55d68d76d871971b75c81d8de8a1) 218157069 ox bw bo))&&(O (U 0x1411421431443064473483893ca40b60c74d64e68f6d07116126d37147556566976996da71b75c8df8e08e18e2) 553783329 jq bc bc))&&(O (U 0x6c00c12423c384454568624738980a50b60c6cd68e60f7904916526136946d57d66177586d98dc8de85f8e1) 766771200 nR br bc))&&((((bw.all (fun a=>br.contains a))&&(O (U dh) ej eb cb bw))&&(O (U fr) mu mg bd bc))&&(O (U gq) fg ii bd bc)))&&((((O (U fv) fq iw Y Y)&&(O (U du) fg ep bh bj))&&(O (U iy) ey ep bh bj))&&(O (U dn) 7516193223 fm bh bj)))&&((((O (U iy) gz fm bh bj)&&(O (U jy) 50478379055 ff bx bR))&&(O (U 0x404c11c23436447c51c650738968a80b34c54d6d08517d25d38148557568d78d87d981a85b8dc79d7de8e2) 46182173376 ji bl bc))&&(O (U ig) ia ee bl be))))&&(((((((O (U nH) ec ec bl be)&&(bx.all (fun a=>bl.contains a)))&&(bx.all (fun a=>bk.contains a)))&&(O (U il) kd 455 be bc))&&((((O (U gm) ni lr be bc)&&(O (U 0x48030148218360478550638748848968a80b4cc4ce4cf6507d159265361469571689769871b85d89e8a08a1) 3461120 lr be bc))&&(O (U 0x4803014821836047855463c75486ca84b4cc4ce6507d151269681769889d81e) 2396169 455 be bc))&&(O (U 0x4c06413426431c47c55466c73c864964a84b5cc74d44e7cf8508d16135d46156167977986998da75b7dc81d8608e2) lg eh be bg)))&&((((O (U 0x4803014821836047855463c75486ca84b4cc4ce6507d15126968178187d979a85b75c8dd8e2) 10915881 eu be bc)&&(O (U 0x6406816c26037047453463873c830940a44b68c6cd60e64f7107516126536946d57167576586996da7de81f860) ik 455 bp bc))&&(O (U 0x6406016c26837047456066476886c970a74b64c60d6ce68f7107516126536946d57167576586da7de860) np 455 bp bc))&&(O (U ct) ga eh bp bg)))&&((((O (U 0x6c05413c22448456464c73485494ca7cb68c50d51081171259389771979d89f) 221564941 pg be bp)&&(O (U dh) ej eb be be))&&(O (U nf) 48318566445 lf Y Y))&&(O (U dh) ov lf Y Y))))=true:=by decide +kernel
lemma e2:((((((((((O (U ct) 620910949 ep bp bg)&&(O (U 0x1c01812022432842c534c4d27d879981a85b89c8dd) lw nj bk bp))&&(O (U dh) jo nj bk bp))&&(bh.all (fun a=>bk.contains a)))&&((((bk.all (fun a=>a==cu||bx.contains a))&&(bk.all (fun a=>a==cq||bh.contains a)))&&(O (U lv) 48330365805 ez bk bk))&&(O (U 0x79879281a81489c89685b8557d97d38dd8d7) 48318569325 nj bk bp)))&&((((O (U 0x6584d21c034604c7de20238865c4d634404a1d07e22433c97595d32c144714d8df2c544b) 49392315264 ov Y Y)&&(bk.all (fun a=>a==dc||bv.contains a)))&&(bk.all (fun a=>a==cy||cb.contains a)))&&(bk.all (fun a=>a==cs||bR.contains a))))&&((((e4 eo 12 13 bk)&&(e4 ed 8 13 be))&&(e4 jm 9 13 bl))&&(e4 dm 9 13 bd)))&&(((((((e4 gg 9 13 br)&&(e4 mf 10 13 bt))&&(e4 db 11 13 bn))&&(e4 pp 8 13 cd))&&((((e4 ed 8 13 (B 4029))&&((B 4029).all (fun a=>be.contains a)))&&(e4 ed 8 13 (B 4027)))&&((B 4027).all (fun a=>be.contains a))))&&((((e4 ed 8 13 (B 4023))&&((B 4023).all (fun a=>be.contains a)))&&(e4 gx 8 13 (B 4015)))&&((B 4015).all (fun a=>bp.contains a))))&&((((e4 ej 9 13 bv)&&(e4 jm 9 13 ck))&&(e4 gg 9 13 (B 3965)))&&((B 3965).all (fun a=>cc.contains a)))))&&(((((((e4 jm 9 13 (B 3963))&&((B 3963).all (fun a=>bl.contains a)))&&(e4 ml 7 13 ce))&&(e4 gx 8 13 (B 3951)))&&(((((B 3951).all (fun a=>bp.contains a))&&(e4 dk 11 13 bx))&&(e4 ie 8 13 bf))&&(e4 ie 8 13 bo)))&&((((e4 ie 8 13 bq)&&(e4 jr 7 13 bj))&&(e4 et 8 13 bs))&&(e4 ib 9 13 bh)))&&((((e4 gg 9 13 (B 3582))&&((B 3582).all (fun a=>br.contains a)))&&(e4 gg 9 13 (B 3581)))&&((B 3581).all (fun a=>br.contains a)))))&&(((((((e4 gg 9 13 ca)&&(ca.all (fun a=>br.contains a)))&&(e4 lk 8 13 (B 3575)))&&((B 3575).all (fun a=>bg.contains a)))&&((((e4 mh 9 13 bw)&&(e4 ej 9 13 cb))&&(e4 mf 10 13 (B 3070)))&&((B 3070).all (fun a=>bt.contains a))))&&((((e4 mf 10 13 ch)&&(ch.all (fun a=>bt.contains a)))&&(e4 mf 10 13 (B 3067)))&&((B 3067).all (fun a=>bt.contains a))))&&((((e4 mw 10 13 (B 3063))&&((B 3063).all (fun a=>bt.contains a)))&&(e4 mf 10 13 ci))&&(ci.all (fun a=>bt.contains a)))))=true:=by decide +kernel
lemma k4:(((((((e4 mw 10 13 (B 3039))&&((B 3039).all (fun a=>bt.contains a)))&&(e4 ny 7 13 bz))&&((e4 ny 7 13 cf)&&(e4 oF 8 13 bu)))&&((((e4 ml 7 13 bL)&&((e4 pf 7 13 cg)&&(e4 dk 11 13 bR)))&&(e4 nP 11 13 (B 2814)))&&(((B 2814).all (fun a=>bf.contains a))&&(O (U jd) 869219571 nP ch bf))))&&((((e4 869219571 11 13 (B 2813))&&(((B 2813).all (fun a=>ch.contains a))&&(O (U 0x3803413c24034443056866476c870974a60b50c4cd54e58f5d04915925d45955d68187d985a89b8dc79d89e8e08a18e2) 5453926400 nR bi bc)))&&(e4 eo 13 13 (B 2811)))&&(((B 2811).all (fun a=>bq.contains a))&&(e4 oN 11 13 (B 2807)))))&&(((((B 2807).all (fun a=>bj.contains a))&&((O (U jd) 323826899 nT ci bj)&&(e4 323826899 10 13 (B 2799))))&&((B 2799).all (fun a=>ci.contains a)))&&((e4 ir 12 13 (B 2783))&&((B 2783).all (fun a=>bh.contains a)))))=true:=by decide +kernel
lemma n0:(((((((a3 jv 262273 524354 511 0 0 3 Kn)&&(a3 jq 129 12354 255 0 0 4 Ko))&&(a3 gx 33832965 85471234 di je 0x228a3 7 Kp))&&(a3 gf pv 1572930 gv 32 33 5 Iq))&&((((a3 eh 278912 1585216 gv 32 33 5 Ir)&&(a3 et kl nz ef fb 0x861861 7 Is))&&(a3 455 389 66 255 0 0 3 It))&&(a3 jw 278533 1585154 gv 32 32 4 Iu)))&&((((a3 ep px oE di 32 32 5 Iv)&&(a3 455 389 66 255 0 0 4 Iw))&&(a3 kf 388 9963554 nv 0 0 3 Cp))&&(a3 iw pv 9963618 di je 0x218a0 6 Cv)))&&((((a3 gf pv 1572930 gv 2080 2145 6 Js)&&(a3 eb jp jj dt gh oA 8 Fh))&&(a3 lr 33554561 16777282 511 0 0 4 Jc))&&(a3 eu nF nC gv 2080 2145 6 Jp)))=true:=by decide +kernel
lemma n1:(((((((a3 eb jp jj dt gh oA 8 Ft)&&(a3 eb jp jj dt ek 0x218a38a3 8 Fu))&&(a3 2470 388 2082 511 0 0 3 Ix))&&(a3 lm po 87031808 gv 32 33 5 Jf))&&((((a3 ie my 14434 ef fb 0x8a48e3 8 Iy)&&(a3 dm gw gr da 32 32 9 Iz))&&(a3 dm gw gr da 32 32 9 Ja))&&(a3 dm gw gr da 32 32 9 Jb)))&&((((a3 eh 278912 1585216 gv 2080 2145 6 Kc)&&(a3 gu pu oH ef ek oV 8 Jd))&&(a3 dm gw gr da 32 32 9 Je))&&(a3 ie my 14434 ef je oI 7 Jg)))&&((((a3 dm gw gr da em 0x238e18e4921 9 Jh)&&(a3 es ln fz dg 32 32 10 Ji))&&(a3 fm 147840 9971712 gv 32 33 5 Jj))&&(a3 ep px oE di 32 33 7 Jk)))=true:=by decide +kernel
lemma n2:(((((((a3 jo 8589984653 7516205122 da 32 32 8 Jl)&&(a3 ds fl ex cz 32 33 10 Jm))&&(a3 ds fl ex cz 32 34 10 Jn))&&(a3 ds fl ex cz 32 33 10 Jo))&&((((a3 jh nF 7600078914 di 32 32 7 Jq)&&(a3 ds fl ex cz 32 34 10 Jr))&&(a3 gu pu oH ef 32 32 7 Jt))&&(a3 ds fl ex cz 32 34 10 Ju)))&&((((a3 mb 8757706764 oS di 2080 2274 7 Jv)&&(a3 ow 8757707660 oS mj 32 32 8 Jw))&&(a3 ds fl ex cz 32 33 10 Jx))&&(a3 ds fl ex cz 32 36 10 Jy)))&&((((a3 fx 33702272 613951488 di 32 33 7 Jz)&&(a3 ib kl oR fs 2080 2145 9 Ka))&&(a3 dz gk gl de 32 32 10 Kb))&&(a3 et kl nz ef fb 0x8e18a3 8 Kd)))=true:=by decide +kernel
lemma n3:(((((((a3 dz gk gl de 32 33 10 Bb)&&(a3 dz gk gl de 32 33 10 Bc))&&(a3 et kl nz ef fb 0x8638e1 8 Bd))&&(a3 ib kl oR fs 32 32 9 Be))&&((((a3 dz gk gl de 32 32 10 Bf)&&(a3 dz gk gl de 32 32 10 Bg))&&(a3 dz gk gl de em 0x24865924962 10 Bh))&&(a3 ee nD oQ pt 2080 2145 6 Bi)))&&((((a3 li 33816581 630718498 ix 32 32 6 Bj)&&(a3 kh mt 41885907008 0x7fffffffffffff fb 0x8e1860 8 Bk))&&(a3 mg pn 616038434 ix 32 33 6 Em))&&(a3 nx 33832965 7601664002 0x3ffffffffffff je oI 8 Bl)))&&((((a3 it gc 42506661922 jt gy 0x8e38618e38a4 10 Bm)&&(a3 dw gj fp co 32 32 11 Bn))&&(a3 jr nD 85471232 nv 32 34 7 Bo))&&(a3 ee nD oQ pt 32 32 8 Bp)))=true:=by decide +kernel
lemma n4:(((((((a3 dw gj fp co 32 34 11 Bq)&&(a3 dw gj fp co 32 35 11 Br))&&(a3 kb pn 70778882 gv 32 32 5 Bs))&&(a3 dw gj fp co em 0x239668e29a2 11 Bt))&&((((a3 ea gc fy dp gy 0x8e48a1924921 9 Bu)&&(a3 jk 33964416 42506664000 jt 32 32 10 Bv))&&(a3 dw gj fp co 32 32 11 Bw))&&(a3 gb 33554820 67108866 255 0 0 4 Bx)))&&((((a3 iv oL oP dg dl 0x208e49248e28a3 9 Fl)&&(a3 iv oL oP dg gy 0x8e49248e28a3 9 Fm))&&(a3 dw gj fp co fk 0x9a19a29a2963926 11 By))&&(a3 dr fc ev co 32 32 11 Bz)))&&((((a3 dr fc ev co 32 34 11 Ca)&&(a3 dr fc ev co 32 35 11 Cb))&&(a3 mr 8757887872 41418237952 dg em 0x248a49a58a2 10 Cc))&&(a3 dr fc ev co 32 32 11 Cd)))=true:=by decide +kernel
lemma n5:(((((((a3 dr fc ev co 32 33 11 Ce)&&(a3 ll pm nC ix 32 32 6 Cu))&&(a3 nM 167953280 616048640 dt fb 0x8228a0 7 Cw))&&(a3 dr fc ev co dl 0x258e59a3965925 11 Cf))&&((((a3 og 8758216576 59961260096 km 32 31 11 Cg)&&(a3 ii po 632291360 di 32 32 6 El))&&(a3 nN 134660864 632297536 da je oI 7 Ec))&&(a3 a6 er en cl cm ko 13 Ch)))&&((((a3 db dy dx cn 32 35 11 Ci)&&(a3 db dy dx cn 32 35 11 Cj))&&(a3 oF 409861 9443424 ef ek oV 8 Ck))&&(a3 pe 409861 630200416 fs 32 32 9 Cl)))&&((((a3 db dy dx cn 32 33 11 Cm)&&(a3 db dy dx cn 32 35 11 Cn))&&(a3 db dy dx cn 32 35 11 Co))&&(a3 nO 134397964 615514144 ef 32 32 4 Cq)))=true:=by decide +kernel
lemma n6:(((((((a3 gu pu oH ef 2080 2080 6 Cr)&&(a3 ep px oE di 2080 2209 6 Cs))&&(a3 ej jz 7519862850 dt dl 0x218a18a38638e2 8 Ct))&&(a3 ea gc fy dp ek 0x218228e3 8 Cx))&&((((a3 ea gc fy dp 2080 2145 8 Cy)&&(a3 pc nF 620759138 di 32 32 7 Cz))&&(a3 ea gc fy dp 32 32 8 Da))&&(a3 ea gc fy dp dl 0x218628a2924922 8 Fg)))&&((((a3 nr 33833344 85471296 di gh 0x8e38e18e1 8 Dg)&&(a3 ea gc fy dp dl 0x1f8628a2924922 8 Fr))&&(a3 ea gc fy dp gy 0x8628a2924922 8 Fs))&&(a3 pa 168215424 632830016 dg em 0x208628e38e5 9 Db)))&&((((a3 pk 134480653 87031872 di 32 32 6 Dc)&&(a3 dm gw gr da kx 0x218a18a28619248a2 8 Ff))&&(a3 dm gw gr da kn 0x8e38e18a28619248a2 8 Fp))&&(a3 dm gw gr da dl 0x218a28619248a2 8 Fq)))=true:=by decide +kernel
lemma n7:(((((((a3 db dy dx cn ek 0x278a2862 11 Dd)&&(a3 db dy dx cn 2080 2145 11 De))&&(a3 db dy dx cn 2080 2081 11 Df))&&(a3 dm gw gr da dl 0x208a2924924925 9 Dh))&&((((a3 es ln fz dg 32 32 10 Di)&&(a3 ed mt nh di ek 0x238638a1 8 Dj))&&(a3 ed mt nh di 32 32 8 Dk))&&(a3 ed mt nh di 32 32 8 Dl)))&&((((a3 ed mt nh di fb 0x8e18e1 8 Dm)&&(a3 jm 168083469 87568386 dt 32 32 9 Dn))&&(a3 db dy dx cn 2080 2144 11 Do))&&(a3 db dy dx cn 2080 2209 11 Dp)))&&((((a3 db dy dx cn 32 34 11 Dq)&&(a3 nS 181133 14434 fs 2080 2210 7 Dr))&&(a3 ll pm nC ix fb 0x8a28a0 7 Ds))&&(a3 dv nE fz da 32 33 9 Dt)))=true:=by decide +kernel
lemma n8:(((((((a3 dv nE fz da 32 32 9 Du)&&(a3 dv nE fz da em 0x249249238a3 9 Dv))&&(a3 lf 134397965 620761120 di 32 32 5 Et))&&(a3 es ln fz dg dl 0x248608a2965965 10 Fi))&&((((a3 es ln fz dg em 0x208a2965965 10 Fj)&&(a3 db dy dx cn 32 32 11 Dw))&&(a3 db dy dx cn 32 33 11 Dx))&&(a3 db dy dx cn 32 33 11 Dy)))&&((((a3 db dy dx cn 32 34 11 Dz)&&(a3 db dy dx cn oB oz 11 Ea))&&(a3 ji 33701892 613949474 ix 32 32 6 Eb))&&(a3 ec my lz dp ek 0x218618e3 8 Fn)))&&((((a3 ec my lz dp je 0x218e3 8 Fo)&&(a3 ff jz ly eg fb 0x8a5922 9 Ed))&&(a3 dk fd ew cv fk 0x9618a29248e4924 11 Ee))&&(a3 kf 388 9963554 nv 32 32 4 Ef)))=true:=by decide +kernel
lemma n9:(((((((a3 ox 8757707648 6509559808 nv 32 32 4 Eg)&&(a3 nR 131073 553654368 4095 32 32 5 Eh))&&(a3 eb jp jj dt dl 0x238e48e49218e3 9 Ei))&&(a3 ff jz ly eg 32 32 10 Ej))&&((((a3 dk fd ew cv 32 32 11 Ek)&&(a3 ec my lz dp gh 0x8e3863861 9 Fb))&&(a3 iu gw oo ja kn 0x8238e38e38e38608e3 10 Fd))&&(a3 iu gw oo ja kx 0x238e38e38e38608e3 10 Fe)))&&((((a3 dk fd ew cv 32 32 11 En)&&(a3 dk fd ew cv fk 0x9629239248648a4 11 Eo))&&(a3 pg 167821325 83898370 di je 0x208a2 7 Ep))&&(a3 eb jp jj dt fk 0x8628a4924924864 9 Eq)))&&((((a3 ff jz ly eg 32 32 10 Er)&&(a3 dk fd ew cv 32 32 11 Es))&&(a3 nj 134398733 620763232 da 2080 2081 7 Eu))&&(a3 ez mm mo de ek oW 9 Fk)))=true:=by decide +kernel
lemma v4:(((((a3 ez mm mo de ek oW 9 Fv)&&(a3 ez mm mo de fb 0x8628e3 9 Fw))&&((a3 dk fd ew cv df nL 11 Ev)&&(a3 eo jf jl cw 32 32 12 Ew)))&&((a3 nP mv 630732898 eg pC pB 11 Ex)&&(a3 eo jf jl cw df nK 13 Ey)))&&((a3 nT 33833349 85471298 mj ek 0x21865962 10 Ez)&&((a3 oN 33833349 7601664066 pD 32 32 11 Fa)&&(a3 ir mv ol ei fa oZ 12 Fc))))=true:=by decide +kernel
lemma L4:a7 jv 262273 524354 511 0 0 3 [] Kn Y=true:=by decide +kernel
lemma s0:b9 jv 3:=m3 (J (J n0)) a4 L4
lemma s1:b9 5591040 3:=e3 (X (J (J (J a9))) (b8 s0))
lemma i1:b9 369098774 3:=e3 (X (G (J (J a9))) (b8 s0))
lemma nA:b9 369188864 3:=e3 (X (I (J (J a9))) (b8 s0))
lemma nB:b9 100687878 3:=e3 (X (H (J (J a9))) (b8 s0))
lemma mY:a7 jq 129 12354 255 0 0 4 [] Ko bc=true:=by decide +kernel
lemma l6:N jq bc 4:=d6 (G (J n0)) a4 mY
lemma L6:N nt bc 4:=X (J (G (J a9))) l6
lemma Kq:N 50343939 bc 4:=X (G (G (J a9))) l6
lemma mZ:a7 gx 33832965 85471234 di je 0x228a3 7 [] Kp bc=true:=by decide +kernel
lemma W7:N gx bc 7:=d6 (I (J n0)) (E (b3 4094 nB) (E L6 (E Kq a4))) mZ
lemma L7:N ed bd 7:=X (I (G (J a9))) W7
lemma K7:N nm bd 7:=X (H (G (J a9))) W7
lemma jY:a7 gf pv 1572930 gv 32 33 5 [] Iq Y=true:=by decide +kernel
lemma y9:b9 gf 5:=m3 (H (J n0)) (E s0 a4) jY
lemma V2:b9 eu 5:=e3 (X (J (I (J a9))) (b8 y9))
lemma Ke:b9 nq 3:=e3 (X (G (I (J a9))) (b8 s0))
lemma jZ:a7 eh 278912 1585216 gv 32 33 5 [] Ir Y=true:=by decide +kernel
lemma m6:b9 eh 5:=m3 (J (G n0)) (E Ke a4) jZ
lemma K8:b9 js 5:=e3 (X (I (I (J a9))) (b8 m6))
lemma t5:b9 fj 5:=e3 (X (H (I (J a9))) (b8 m6))
lemma kA:a7 et kl nz ef fb 0x861861 7 [] Is Y=true:=by decide +kernel
lemma V3:b9 et 7:=m3 (G (G n0)) (E V2 (E y9 (E K8 (E t5 a4)))) kA
lemma kB:a7 455 389 66 255 0 0 3 [] It Y=true:=by decide +kernel
lemma V4:b9 455 3:=m3 (I (G n0)) a4 kB
lemma lM:b9 ft 3:=e3 (X (J (H (J a9))) (b8 V4))
lemma kC:a7 jw 278533 1585154 gv 32 32 4 [] Iu Y=true:=by decide +kernel
lemma u0:b9 jw 4:=m3 (H (G n0)) (E lM a4) kC
lemma F5:b9 ka 4:=e3 (X (G (H (J a9))) (b8 u0))
lemma Kf:b9 fm 4:=e3 (X (I (H (J a9))) (b8 u0))
lemma kD:a7 ep px oE di 32 32 5 [] Iv Y=true:=by decide +kernel
lemma K9:b9 ep 5:=m3 (J (I n0)) (E Kf a4) kD
lemma V5:b9 ii 5:=e3 (X (H (H (J a9))) (b8 K9))
lemma kE:a7 455 389 66 255 0 0 4 [] Iw bc=true:=by decide +kernel
lemma j9:N 455 bc 4:=d6 (G (I n0)) a4 kE
lemma q2:N ft bd 4:=X (J (J (G a9))) j9
lemma v5:b9 kc 5:=e3 (X (G (J (G a9))) (b8 m6))
lemma Un:a7 kf 388 9963554 nv 0 0 3 [] Cp Y=true:=by decide +kernel
lemma E6:b9 kf 3:=m3 (I (I n0)) a4 Un
lemma aO:b9 9701733 4:=e3 (X (I (J (G a9))) (b8 u0))
lemma Ut:a7 iw pv 9963618 di je 0x218a0 6 [] Cv Y=true:=by decide +kernel
lemma t9:b9 iw 6:=m3 (H (I n0)) (E y9 (E E6 (E aO a4))) Ut
lemma x5:b9 ij 6:=e3 (X (H (J (G a9))) (b8 t9))
lemma x7:N jx bd 4:=X (J (G (G a9))) j9
lemma lA:a7 gf pv 1572930 gv 2080 2145 6 [] Js bf=true:=by decide +kernel
lemma W1:N gf bf 6:=d6 (J (H n0)) (E (Z (G (G (G a9))) x7) (E (Z (I (G (G a9))) j9) a4)) lA
lemma S1:N fo bf 6:=X (H (G (G a9))) W1
lemma Xf:a7 eb jp jj dt gh oA 8 [] Fh bf=true:=by decide +kernel
lemma iY:V eb bf 8 []:=c4 (G (H n0)) (E (b3 3838 F5) (E (b3 3838 V5) (E (Z (G (G (G a9))) q2) (E (b3 3838 v5) (E (b3 3838 x5) (E S1 a4)))))) Xf
lemma kK:a7 lr 33554561 16777282 511 0 0 4 [] Jc bc=true:=by decide +kernel
lemma B9:N lr bc 4:=d6 (I (H n0)) a4 kK
lemma kX:a7 eu nF nC gv 2080 2145 6 [] Jp bc=true:=by decide +kernel
lemma u3:N eu bc 6:=d6 (H (H n0)) (E B9 (E j9 a4)) kX
lemma E5:N fo bi 6:=X (J (I (G a9))) u3
lemma Xr:a7 eb jp jj dt gh oA 8 [63] Ft bq=true:=by decide +kernel
lemma jT:V eb bq 8 [63]:=c4 (J (J n1)) (E (b3 3835 F5) (E (b3 3835 V5) (E (Z (G (I (G a9))) q2) (E (b3 3835 v5) (E (b3 3835 x5) (E (Z (I (I (G a9))) E5) a4)))))) Xr
lemma Xs:a7 eb jp jj dt ek 0x218a38a3 8 [63,dd] Fu bd=true:=by decide +kernel
lemma jU:V eb bd 8 [63,dd]:=c4 (G (J n1)) (E (b3 3839 F5) (E (b3 3839 V5) (E q2 (E (b3 3839 v5) (E (b3 3839 x5) a4))))) Xs
lemma iZ:V eb bd 8 [63]:=e1 dd (H (I (G a9))) jT (e0 (J (H (G a9))) jU)
lemma jA:V eb bd 8 []:=e1 63 (G (H (G a9))) iY (e0 (I (H (G a9))) iZ)
lemma B7:N eb bd 8:=m7 jA
lemma lN:N 971477049 bt 8:=X (H (H (G a9))) B7
lemma F6:N ke bc 4:=X (J (J (I a9))) j9
lemma kF:a7 2470 388 2082 511 0 0 3 [] Ix bf=true:=by decide +kernel
lemma F7:N 2470 bf 3:=d6 (I (J n1)) a4 kF
lemma lO:N 155686 bf 3:=X (G (J (I a9))) F7
lemma lT:b9 kd 3:=e3 (X (I (J (I a9))) (b8 V4))
lemma kN:a7 lm po 87031808 gv 32 33 5 [] Jf bc=true:=by decide +kernel
lemma F9:N lm bc 5:=d6 (H (J n1)) (E (b3 4094 lT) a4) kN
lemma G0:N oT bd 5:=X (H (J (I a9))) F9
lemma kG:a7 ie my 14434 ef fb 0x8a48e3 8 [] Iy bf=true:=by decide +kernel
lemma F8:N ie bf 8:=d6 (J (G n1)) (E (Z (I (G (G a9))) j9) (E (Z (I (G (G a9))) F6) (E lO (E (Z (G (G (G a9))) G0) a4)))) kG
lemma Kg:N ie bq 8:=X (J (G (I a9))) F8
lemma kH:a7 dm gw gr da 32 32 9 [] Iz bq=true:=by decide +kernel
lemma lP:V dm bq 9 []:=c4 (G (G n1)) (E Kg a4) kH
lemma V6:N ie bo 8:=X (G (G (I a9))) F8
lemma kI:a7 dm gw gr da 32 32 9 [dd] Ja bo=true:=by decide +kernel
lemma lQ:V dm bo 9 [dd]:=c4 (I (G n1)) (E V6 a4) kI
lemma kJ:a7 dm gw gr da 32 32 9 [4032,dd] Jb bf=true:=by decide +kernel
lemma lR:V dm bf 9 [4032,dd]:=c4 (H (G n1)) (E F8 a4) kJ
lemma B8:N kz bd 4:=X (I (G (I a9))) l6
lemma Kh:N nq bg 4:=X (H (G (I a9))) B9
lemma W5:N 798912 bg 4:=X (J (I (I a9))) l6
lemma lK:a7 eh 278912 1585216 gv 2080 2145 6 [] Kc bg=true:=by decide +kernel
lemma u4:N eh bg 6:=d6 (J (I n1)) (E Kh (E W5 a4)) lK
lemma kL:a7 gu pu oH ef ek oV 8 [] Jd bj=true:=by decide +kernel
lemma V7:N gu bj 8:=d6 (G (I n1)) (E (Z (G (I (I a9))) q2) (E (Z (G (I (I a9))) B8) (E (Z (G (I (I a9))) x7) (E (Z (I (I (I a9))) Kh) (E (Z (I (I (I a9))) u4) a4))))) kL
lemma kM:a7 dm gw gr da 32 32 9 [63,4032,dd] Je bj=true:=by decide +kernel
lemma lS:V dm bj 9 [63,4032,dd]:=c4 (I (I n1)) (E V7 a4) kM
lemma L1:N pw bd 5:=X (H (I (I a9))) F9
lemma V8:N 29127 bd 5:=X (J (H (I a9))) F9
lemma kO:a7 ie my 14434 ef je oI 7 [] Jg bd=true:=by decide +kernel
lemma lU:N ie bd 7:=d6 (H (I n1)) (E G0 (E L1 (E V8 a4))) kO
set_option maxHeartbeats 0 in
lemma kP:a7 dm gw gr da em 0x238e18e4921 9 [63,4032,dd,cx] Jh bd=true:=by decide +kernel
lemma lV:V dm bd 9 [63,4032,dd,cx]:=c4 (J (H n1)) (E L7 (E x7 (E q2 (E G0 (E lU (E L1 (E V8 a4))))))) kP
lemma lW:V dm bd 9 [63,4032,dd]:=e1 cx (G (H (I a9))) lS (e0 (I (H (I a9))) lV)
lemma lX:V dm bd 9 [4032,dd]:=e1 63 (G (H (G a9))) lR (e0 (H (H (I a9))) lW)
lemma lY:V dm bd 9 [dd]:=e1 4032 (J (J (H a9))) lQ (e0 (G (J (H a9))) lX)
lemma lZ:V dm bd 9 []:=e1 dd (H (I (G a9))) lP (e0 (I (J (H a9))) lY)
lemma x8:N dm bd 9:=m7 lZ
lemma L2:N dv bd 9:=X (H (J (H a9))) x8
lemma kQ:a7 es ln fz dg 32 32 10 [] Ji bd=true:=by decide +kernel
lemma Ki:N es bd 10:=d6 (G (H n1)) (E L2 a4) kQ
lemma G1:N mf bt 10:=X (J (G (H a9))) Ki
lemma mA:b9 158080 3:=e3 (X (G (G (H a9))) (b8 V4))
lemma kR:a7 fm 147840 9971712 gv 32 33 5 [] Jj bj=true:=by decide +kernel
lemma C0:N fm bj 5:=d6 (I (H n1)) (E (b3 3831 mA) a4) kR
lemma kS:a7 ep px oE di 32 33 7 [] Jk bj=true:=by decide +kernel
lemma L3:N ep bj 7:=d6 (H (H n1)) (E C0 a4) kS
lemma V9:N fe bh 7:=X (I (G (H a9))) L3
lemma kT:a7 jo 8589984653 7516205122 da 32 32 8 [] Jl bh=true:=by decide +kernel
lemma mB:N jo bh 8:=d6 (J (J n2)) (E V9 a4) kT
lemma mC:N lw bh 8:=X (H (G (H a9))) mB
lemma kU:a7 ds fl ex cz 32 33 10 [] Jm bh=true:=by decide +kernel
lemma mD:V ds bh 10 []:=c4 (G (J n2)) (E mC a4) kU
lemma kV:a7 ds fl ex cz 32 34 10 [cr] Jn bj=true:=by decide +kernel
lemma mE:V ds bj 10 [cr]:=c4 (I (J n2)) (E L3 a4) kV
lemma mF:N nn bs 8:=X (J (I (H a9))) V7
lemma kW:a7 ds fl ex cz 32 33 10 [cx,cr] Jo bs=true:=by decide +kernel
lemma mG:V ds bs 10 [cx,cr]:=c4 (H (J n2)) (E mF a4) kW
lemma kY:a7 jh nF 7600078914 di 32 32 7 [] Jq bc=true:=by decide +kernel
lemma W0:N jh bc 7:=d6 (J (G n2)) (E u3 a4) kY
lemma Kj:N kk bi 7:=X (G (I (H a9))) W0
lemma kZ:a7 ds fl ex cz 32 34 10 [cx,cp,cr] Jr bq=true:=by decide +kernel
lemma mH:V ds bq 10 [cx,cp,cr]:=c4 (G (G n2)) (E (Z (I (I (G a9))) Kj) a4) kZ
lemma lB:a7 gu pu oH ef 32 32 7 [] Jt bf=true:=by decide +kernel
lemma Kk:N gu bf 7:=d6 (I (G n2)) (E W1 a4) lB
lemma mI:N nn bo 7:=X (I (I (H a9))) Kk
lemma lC:a7 ds fl ex cz 32 34 10 [dd,cx,cp,cr] Ju bo=true:=by decide +kernel
lemma mJ:V ds bo 10 [dd,cx,cp,cr]:=c4 (H (G n2)) (E mI a4) lC
lemma mK:N 12888047628 bf 3:=X (H (I (H a9))) F7
lemma lD:a7 mb 8757706764 oS di 2080 2274 7 [] Jv bf=true:=by decide +kernel
lemma W2:N mb bf 7:=d6 (J (I n2)) (E (Z (I (G (G a9))) L6) (E mK a4)) lD
lemma lE:a7 ow 8757707660 oS mj 32 32 8 [] Jw bf=true:=by decide +kernel
lemma mL:N ow bf 8:=d6 (G (I n2)) (E W2 a4) lE
lemma lF:a7 ds fl ex cz 32 33 10 [4032,dd,cx,cp,cr] Jx bf=true:=by decide +kernel
lemma mM:V ds bf 10 [4032,dd,cx,cp,cr]:=c4 (I (I n2)) (E mL a4) lF
lemma lG:a7 ds fl ex cz 32 36 10 [63,4032,dd,cx,cp,cr] Jy bd=true:=by decide +kernel
lemma mN:V ds bd 10 [63,4032,dd,cx,cp,cr]:=c4 (H (I n2)) (E G0 a4) lG
lemma mO:V ds bd 10 [4032,dd,cx,cp,cr]:=e1 63 (G (H (G a9))) mM (e0 (J (H (H a9))) mN)
lemma mP:V ds bd 10 [dd,cx,cp,cr]:=e1 4032 (J (J (H a9))) mJ (e0 (G (H (H a9))) mO)
lemma mQ:V ds bd 10 [cx,cp,cr]:=e1 dd (H (I (G a9))) mH (e0 (I (H (H a9))) mP)
lemma mR:V ds bd 10 [cx,cr]:=e1 cp (H (H (H a9))) mG (e0 (J (J (J b6))) mQ)
lemma mS:V ds bd 10 [cr]:=e1 cx (G (H (I a9))) mE (e0 (G (J (J b6))) mR)
lemma mT:V ds bd 10 []:=e1 cr (I (J (J b6))) mD (e0 (H (J (J b6))) mS)
lemma mU:N ds bd 10:=m7 mT
lemma lH:a7 fx 33702272 613951488 di 32 33 7 [] Jz bj=true:=by decide +kernel
lemma W3:N fx bj 7:=d6 (J (H n2)) (E C0 a4) lH
lemma mV:N ic bh 7:=X (J (G (J b6))) W3
lemma mW:N jh bh 7:=X (G (G (J b6))) W3
set_option maxHeartbeats 0 in
lemma lI:a7 ib kl oR fs 2080 2145 9 [] Ka bh=true:=by decide +kernel
lemma W4:N ib bh 9:=d6 (G (H n2)) (E mV (E mW a4)) lI
lemma lJ:a7 dz gk gl de 32 32 10 [] Kb bh=true:=by decide +kernel
lemma mX:V dz bh 10 []:=c4 (I (H n2)) (E W4 a4) lJ
lemma Kl:N js bg 6:=X (I (G (J b6))) u4
lemma T5:N oM bg 4:=X (H (G (J b6))) l6
lemma lL:a7 et kl nz ef fb 0x8e18a3 8 [] Kd bj=true:=by decide +kernel
lemma W6:N et bj 8:=d6 (H (H n2)) (E (Z (G (I (I a9))) x7) (E (b3 3831 t5) (E (Z (I (I (I a9))) Kl) (E (Z (I (I (I a9))) T5) a4)))) lL
lemma Km:N et bs 8:=X (J (I (J b6))) W6
lemma Sz:a7 dz gk gl de 32 33 10 [cr] Bb bs=true:=by decide +kernel
lemma Xv:V dz bs 10 [cr]:=c4 (J (J n3)) (E Km a4) Sz
lemma Ta:a7 dz gk gl de 32 33 10 [cp,cr] Bc bj=true:=by decide +kernel
lemma Xw:V dz bj 10 [cp,cr]:=c4 (G (J n3)) (E W6 a4) Ta
lemma Tb:a7 et kl nz ef fb 0x8638e1 8 [] Bd bf=true:=by decide +kernel
lemma Ga:N et bf 8:=d6 (I (J n3)) (E W1 (E (Z (G (G (G a9))) x7) (E (Z (I (G (G a9))) L6) (E (Z (I (G (G a9))) u3) a4)))) Tb
lemma Tc:a7 ib kl oR fs 32 32 9 [] Be bf=true:=by decide +kernel
lemma Gb:N ib bf 9:=d6 (H (J n3)) (E Ga a4) Tc
lemma Xx:N ib bo 9:=X (G (I (J b6))) Gb
lemma Td:a7 dz gk gl de 32 32 10 [cx,cp,cr] Bf bo=true:=by decide +kernel
lemma Xy:V dz bo 10 [cx,cp,cr]:=c4 (J (G n3)) (E Xx a4) Td
lemma Te:a7 dz gk gl de 32 32 10 [4032,cx,cp,cr] Bg bf=true:=by decide +kernel
lemma Xz:V dz bf 10 [4032,cx,cp,cr]:=c4 (G (G n3)) (E Gb a4) Te
lemma R2:N gb bd 4:=X (I (I (J b6))) j9
lemma R3:N ej bd 8:=X (H (I (J b6))) B7
lemma E7:b9 mi 5:=e3 (X (J (H (J b6))) (b8 m6))
set_option maxHeartbeats 0 in
lemma Tf:a7 dz gk gl de em 0x24865924962 10 [63,4032,cx,cp,cr] Bh bd=true:=by decide +kernel
lemma Ya:V dz bd 10 [63,4032,cx,cp,cr]:=c4 (I (G n3)) (E (b3 3839 V3) (E x7 (E (b3 3839 K8) (E (b3 3839 t5) (E R2 (E R3 (E (b3 3839 E7) a4))))))) Tf
lemma Yb:V dz bd 10 [4032,cx,cp,cr]:=e1 63 (G (H (G a9))) Xz (e0 (G (H (J b6))) Ya)
lemma Yc:V dz bd 10 [cx,cp,cr]:=e1 4032 (J (J (H a9))) Xy (e0 (I (H (J b6))) Yb)
lemma Yd:V dz bd 10 [cp,cr]:=e1 cx (G (H (I a9))) Xw (e0 (H (H (J b6))) Yc)
lemma Ye:V dz bd 10 [cr]:=e1 cp (H (H (H a9))) Xv (e0 (J (J (G b6))) Yd)
lemma Yf:V dz bd 10 []:=e1 cr (I (J (J b6))) mX (e0 (H (J (J b6))) Ye)
lemma Yg:N dz bd 10:=m7 Yf
lemma R4:N mw bt 10:=X (G (J (G b6))) Yg
lemma Gc:N os bh 5:=X (I (J (G b6))) C0
lemma Yh:N fq bh 7:=X (H (J (G b6))) W3
lemma Yi:N 119275520 be 4:=X (J (G (G b6))) l6
lemma Yj:N kz be 4:=X (G (G (G b6))) l6
lemma Tg:a7 ee nD oQ pt 2080 2145 6 [] Bi be=true:=by decide +kernel
lemma J3:N ee be 6:=d6 (H (G n3)) (E Yi (E Yj a4)) Tg
lemma A9:N ee bd 6:=X (I (G (G b6))) J3
lemma Th:a7 li 33816581 630718498 ix 32 32 6 [] Bj bc=true:=by decide +kernel
lemma E3:N li bc 6:=d6 (J (I n3)) (E (b3 4094 t5) a4) Th
lemma R5:N ms bd 6:=X (H (G (G b6))) E3
lemma J4:N ma bd 6:=X (J (I (G b6))) E3
lemma J5:N mq bd 6:=X (G (I (G b6))) E3
lemma Gd:b9 gz 4:=e3 (X (I (I (G b6))) (b8 u0))
lemma Ti:a7 kh mt 41885907008 0x7fffffffffffff fb 0x8e1860 8 [] Bk bd=true:=by decide +kernel
lemma J6:N kh bd 8:=d6 (G (I n3)) (E L7 (E J4 (E J5 (E (b3 3839 Gd) a4)))) Ti
lemma Ge:N oj bd 8:=X (H (I (G b6))) J6
lemma y7:N jg bd 6:=X (J (H (G b6))) E3
lemma R9:N jn bc 4:=X (G (H (G b6))) j9
lemma Wk:a7 mg pn 616038434 ix 32 33 6 [] Em bc=true:=by decide +kernel
lemma K3:N mg bc 6:=d6 (I (I n3)) (E R9 a4) Wk
lemma F2:N lq bd 6:=X (I (H (G b6))) K3
lemma Tj:a7 nx 33832965 7601664002 0x3ffffffffffff je oI 8 [] Bl bh=true:=by decide +kernel
lemma Gf:N nx bh 8:=d6 (H (I n3)) (E (Z (H (H (G b6))) A9) (E (Z (H (H (G b6))) y7) (E (Z (H (H (G b6))) F2) a4))) Tj
set_option maxHeartbeats 0 in
lemma Tk:a7 it gc 42506661922 jt gy 0x8e38618e38a4 10 [] Bm bh=true:=by decide +kernel
lemma R6:N it bh 10:=d6 (J (H n3)) (E Gc (E Yh (E (Z (H (H (G b6))) A9) (E (Z (H (H (G b6))) R5) (E (Z (H (H (G b6))) Ge) (E Gf (E (Z (H (H (G b6))) y7) (E (Z (H (H (G b6))) F2) a4)))))))) Tk
lemma Tl:a7 dw gj fp co 32 32 11 [] Bn bh=true:=by decide +kernel
lemma Yk:V dw bh 11 []:=c4 (G (H n3)) (E R6 a4) Tl
lemma Tm:a7 jr nD 85471232 nv 32 34 7 [] Bo bj=true:=by decide +kernel
lemma t8:N jr bj 7:=d6 (I (H n3)) (E (Z (G (I (I a9))) B8) a4) Tm
lemma Tn:a7 ee nD oQ pt 32 32 8 [] Bp bj=true:=by decide +kernel
lemma Yl:N ee bj 8:=d6 (H (H n3)) (E t8 a4) Tn
lemma Gg:N ee bs 8:=X (J (J (I b6))) Yl
lemma To:a7 dw gj fp co 32 34 11 [cr] Bq bs=true:=by decide +kernel
lemma Ym:V dw bs 11 [cr]:=c4 (J (J n4)) (E Gg a4) To
lemma Tp:a7 dw gj fp co 32 35 11 [cp,cr] Br bj=true:=by decide +kernel
lemma Yn:V dw bj 11 [cp,cr]:=c4 (G (J n4)) (E t8 a4) Tp
lemma R7:N mx bq 7:=X (G (J (I b6))) W2
lemma R8:N nU bi 4:=X (I (J (I b6))) l6
lemma Tq:a7 kb pn 70778882 gv 32 32 5 [] Bs bc=true:=by decide +kernel
lemma S0:N kb bc 5:=d6 (I (J n4)) (E R9 a4) Tq
lemma Gh:N ka bi 5:=X (H (J (I b6))) S0
lemma Yo:N fq bi 7:=X (J (G (I b6))) W0
lemma Tr:a7 dw gj fp co em 0x239668e29a2 11 [cx,cp,cr] Bt bq=true:=by decide +kernel
lemma Yp:V dw bq 11 [cx,cp,cr]:=c4 (H (J n4)) (E (Z (G (I (G a9))) B7) (E (Z (G (I (G a9))) B8) (E (Z (G (I (G a9))) Ge) (E R7 (E (Z (I (I (G a9))) R8) (E (Z (I (I (G a9))) Gh) (E (Z (I (I (G a9))) Yo) a4))))))) Tr
lemma Gk:N pd bd 4:=X (G (G (I b6))) l6
lemma B4:b9 ga 5:=e3 (X (I (G (I b6))) (b8 m6))
lemma Ts:a7 ea gc fy dp gy 0x8e48a1924921 9 [] Bu bf=true:=by decide +kernel
lemma Gi:N ea bf 9:=d6 (J (G n4)) (E (Z (G (G (G a9))) K7) (E (Z (I (G (G a9))) F6) (E (Z (I (G (G a9))) L6) (E (Z (G (G (G a9))) q2) (E (Z (I (G (G a9))) W7) (E S1 (E (Z (G (G (G a9))) Gk) (E (b3 3838 B4) a4)))))))) Ts
lemma Gj:N lh bo 9:=X (H (G (I b6))) Gi
lemma Tt:a7 jk 33964416 42506664000 jt 32 32 10 [] Bv bo=true:=by decide +kernel
lemma Yq:N jk bo 10:=d6 (G (G n4)) (E Gj a4) Tt
lemma Yr:N it bf 10:=X (J (I (I b6))) Yq
lemma Tu:a7 dw gj fp co 32 32 11 [dd,cx,cp,cr] Bw bf=true:=by decide +kernel
lemma Ys:V dw bf 11 [dd,cx,cp,cr]:=c4 (I (G n4)) (E Yr a4) Tu
lemma Yt:N lx bd 8:=X (G (I (I b6))) B7
lemma Tv:a7 gb 33554820 67108866 255 0 0 4 [] Bx bc=true:=by decide +kernel
lemma B0:N gb bc 4:=d6 (H (G n4)) a4 Tv
lemma S2:N ik bd 4:=X (I (I (I b6))) B0
lemma S3:N jn bd 4:=X (H (I (I b6))) B0
lemma J7:b9 md 5:=e3 (X (J (H (I b6))) (b8 m6))
lemma Xj:a7 iv oL oP dg dl 0x208e49248e28a3 9 [] Fl bh=true:=by decide +kernel
lemma jH:V iv bh 9 []:=c4 (J (I n4)) (E (b3 3807 t5) (E (Z (H (H (G b6))) y7) (E (Z (H (H (G b6))) A9) (E (b3 3807 v5) (E (Z (H (H (G b6))) S2) (E (Z (H (H (G b6))) q2) (E (Z (H (H (G b6))) S3) (E (b3 3807 J7) (E Gf a4))))))))) Xj
lemma Xk:a7 iv oL oP dg gy 0x8e49248e28a3 9 [cr] Fm bd=true:=by decide +kernel
lemma jI:V iv bd 9 [cr]:=c4 (G (I n4)) (E (b3 3839 t5) (E y7 (E A9 (E (b3 3839 v5) (E S2 (E q2 (E S3 (E (b3 3839 J7) a4)))))))) Xk
lemma jJ:V iv bd 9 []:=e1 cr (I (J (J b6))) jH (e0 (H (J (J b6))) jI)
lemma Yu:N iv bd 9:=m7 jJ
set_option maxHeartbeats 0 in
lemma Tw:a7 dw gj fp co fk 0x9a19a29a2963926 11 [63,dd,cx,cp,cr] By bd=true:=by decide +kernel
lemma Yv:V dw bd 11 [63,dd,cx,cp,cr]:=c4 (I (I n4)) (E q2 (E A9 (E K7 (E (b3 3839 t5) (E B7 (E Gk (E Yt (E S2 (E Yu (E S3 a4)))))))))) Tw
lemma Yw:V dw bd 11 [dd,cx,cp,cr]:=e1 63 (G (H (G a9))) Ys (e0 (G (H (I b6))) Yv)
lemma Yx:V dw bd 11 [cx,cp,cr]:=e1 dd (H (I (G a9))) Yp (e0 (I (H (H a9))) Yw)
lemma Yy:V dw bd 11 [cp,cr]:=e1 cx (G (H (I a9))) Yn (e0 (H (H (J b6))) Yx)
lemma Yz:V dw bd 11 [cr]:=e1 cp (H (H (H a9))) Ym (e0 (J (J (G b6))) Yy)
lemma Za:V dw bd 11 []:=e1 cr (I (J (J b6))) Yk (e0 (H (J (J b6))) Yz)
lemma Gl:N dw bd 11:=m7 Za
lemma Gm:N jk bh 10:=X (I (H (I b6))) R6
lemma Tx:a7 dr fc ev co 32 32 11 [] Bz bh=true:=by decide +kernel
lemma Zb:V dr bh 11 []:=c4 (H (I n4)) (E Gm a4) Tx
lemma Ty:a7 dr fc ev co 32 34 11 [cr] Ca bs=true:=by decide +kernel
lemma Zc:V dr bs 11 [cr]:=c4 (J (H n4)) (E Gg a4) Ty
lemma Tz:a7 dr fc ev co 32 35 11 [cp,cr] Cb bj=true:=by decide +kernel
lemma Zd:V dr bj 11 [cp,cr]:=c4 (G (H n4)) (E t8 a4) Tz
lemma Gn:N oy bq 3:=X (H (H (I b6))) F7
lemma Ze:N gz bi 5:=X (J (J (H b6))) S0
lemma Go:N fx bi 7:=X (G (J (H b6))) W0
lemma S4:N fm bi 5:=X (I (J (H b6))) S0
set_option maxHeartbeats 0 in
lemma Ua:a7 mr 8757887872 41418237952 dg em 0x248a49a58a2 10 [] Cc bq=true:=by decide +kernel
lemma Gp:N mr bq 10:=d6 (I (H n4)) (E (Z (I (I (G a9))) Kj) (E R7 (E (Z (I (I (G a9))) R8) (E Gn (E (Z (I (I (G a9))) Ze) (E (Z (I (I (G a9))) Go) (E (Z (I (I (G a9))) S4) a4))))))) Ua
lemma Ub:a7 dr fc ev co 32 32 11 [cx,cp,cr] Cd bq=true:=by decide +kernel
lemma Zf:V dr bq 11 [cx,cp,cr]:=c4 (H (H n4)) (E Gp a4) Ub
lemma Uc:a7 dr fc ev co 32 33 11 [dd,cx,cp,cr] Ce bo=true:=by decide +kernel
lemma Zg:V dr bo 11 [dd,cx,cp,cr]:=c4 (J (J n5)) (E Gj a4) Uc
lemma S5:N nV bd 4:=X (H (J (H b6))) j9
lemma E4:b9 mz 5:=e3 (X (J (G (H b6))) (b8 m6))
lemma Us:a7 ll pm nC ix 32 32 6 [] Cu Y=true:=by decide +kernel
lemma aM:b9 ll 6:=m3 (G (J n5)) (E V2 a4) Us
lemma Gu:b9 ld 6:=e3 (X (G (G (H b6))) (b8 aM))
lemma Gv:b9 11184768 4:=e3 (X (I (G (H b6))) (b8 u0))
lemma Gw:b9 ph 4:=e3 (X (H (G (H b6))) (b8 u0))
lemma Gx:b9 fx 6:=e3 (X (J (I (H b6))) (b8 t9))
lemma Uu:a7 nM 167953280 616048640 dt fb 0x8228a0 7 [] Cw Y=true:=by decide +kernel
lemma Gy:b9 nM 7:=m3 (I (J n5)) (E Gu (E Gv (E Gw (E Gx a4)))) Uu
def Ax:List F:=[⟨3008,0x3fffffffc000000001fff,0x300603020100300c00000000000008200c63,0x3fffffffc00000000139c,0x300603020100300ffffffffc00000820139c,0x300603020100300c00000000000008200000,0x40041,0,0x40041,0x1041041001000⟩,⟨0x2f000,0x1fffffffc00000000000007ffe000,0xc01804040000000000c03004000810cc6004,0x1fffffffc00000000000007338000,0xc0180405fffffffc00c03004000817338004,0xc01804040000000000c03004000810000004,0x1001000001000,0,0x1001000001000,0x40041040041⟩,⟨0xbc0000,nG,0x700e038000e01c0700701c0382211e1109088,0xfe0000000000000000000618000000,0x700e038fe0e01c0700701c038221619109088,0x700e038000e01c0700701c038221001109088,0x40000000,0,0x40000000,0x1041001041041⟩,⟨0x2f000000,0xfffff0000000000000000001ff800000000,0x3800000018300e0180380601c01ce202010100,0xfffff000000000000000000031800000000,0x380fffff18300e0180380601c0031a02010100,0x3800000018300e0180380601c0000202010100,0x1001000001,0,0x1001000001,0x1040040041040⟩,⟨0xbc0000000,0x3ff00000000000000000000003e00000000000,0xf01c0e1c0f00e03c0380e03c10404020210,0x3ff00000000000000000000000200000000000,0x3fff01c0e1c0f00e03c0380e00210404020210,0xf01c0e1c0f00e03c0380e00010404020210,0x1040041041000,0,0x1040041041000,0x1000000041⟩,⟨0x41041040,nG,0x8510a450051121284484a1244442618442421,0xfe00000000000000000001e0000000,0x8510a45fe51121284484a12444421e0442421,0x8510a450051121284484a1244442000442421,0x40040000000,0,0x40040000000,0x1001001041041⟩,⟨0x82082080,0x1ff000000000000000ffc01f80000001f,0x182300024822044108190600081182088401c,0x1ff000000000000000ffc00e000000003,0x18231ff248220441081906ffc80e020884003,0x1823000248220441081906000800020884000,0x1001000040001,0,0x1001000040001,0x40041001040⟩,⟨0x208208200,0x3ffffe000000fff003ffc00003fe00001c1c00,0x10000800002000008010220080101000,0x3ffffe000000fff003ffc00003dc00000c0c00,0x3ffffe100008fff023ffc08013dc00800c0c00,0x10000800002000008010000080000000,0x41001040,0,0x41001040,0x1041000040001⟩,⟨0x820820800,0x1ff00000000000000000007e00000,0x24288522920089294a24250922108107200842,0x1ff00000000000000000000c00000,0x2428852293ff89294a24250922108100c00842,0x24288522920089294a24250922108100000842,0x1001040041041,0,0x1001040041041,0x40001000000⟩]
set_option maxHeartbeats 0 in
lemma Sg:Ax=j8 dr fc Cf bd:=by rfl
noncomputable abbrev Sr:=A7 dr fc ev co dl
abbrev Q6:=m5 co dl 0x258e59a3965925 11 [4032,dd,cx,cp,cr] dr Ax
abbrev Q3:=Q6.flatMap (fun s=>j7 dr co dl 10 (true,s))
noncomputable abbrev Q1:=y4 dr fc ev co dl 10
set_option maxHeartbeats 0 in
lemma Rg:(Q3.take 37).all (Q1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rh:(Q3.drop 37).all (Q1)=true:=by decide +kernel
lemma Sm:Q3.all (Q1)=true:=o2 Rg Rh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ud:Q6.all (Sr 11)=true:=C1 dr fc ev co dl 8 Q6 (by decide +kernel) Sm
lemma Zh:V dr bd 11 [4032,dd,cx,cp,cr]:=Y0 Sg (H (J n5)) (E (b3 3839 J7) (E A9 (E (b3 3839 K8) (E (b3 3839 v5) (E L7 (E S5 (E (b3 3839 E4) (E (b3 3839 Gy) (E (b3 3839 E7) a4))))))))) Ud
lemma Zi:V dr bd 11 [dd,cx,cp,cr]:=e1 4032 (J (J (H a9))) Zg (e0 (G (H (H a9))) Zh)
lemma Zj:V dr bd 11 [cx,cp,cr]:=e1 dd (H (I (G a9))) Zf (e0 (I (H (H a9))) Zi)
lemma Zk:V dr bd 11 [cp,cr]:=e1 cx (G (H (I a9))) Zd (e0 (H (H (J b6))) Zj)
lemma Zl:V dr bd 11 [cr]:=e1 cp (H (H (H a9))) Zc (e0 (J (J (G b6))) Zk)
lemma Zm:V dr bd 11 []:=e1 cr (I (J (J b6))) Zb (e0 (H (J (J b6))) Zl)
lemma Zn:N dr bd 11:=m7 Zm
lemma Ue:a7 og 8758216576 59961260096 km 32 31 11 [] Cg cj=true:=by decide +kernel
lemma Zo:N og cj 11:=d6 (J (G n5)) (E (Z (G (I (H b6))) Zn) a4) Ue
lemma Zp:N 61218459705 bt 8:=X (I (I (H b6))) B7
lemma Wj:a7 ii po 632291360 di 32 32 6 [] El bc=true:=by decide +kernel
lemma U3:N ii bc 6:=d6 (G (G n5)) (E F9 a4) Wj
lemma U4:N ey bd 6:=X (H (I (H b6))) U3
lemma Io:N oq bd 6:=X (J (H (H b6))) K3
lemma U6:N fe bd 6:=X (G (H (H b6))) U3
lemma Ip:N oO bd 6:=X (I (H (H b6))) K3
lemma S9:b9 lg 5:=e3 (X (H (H (H b6))) (b8 m6))
lemma E8:b9 ky 5:=e3 (X (J (J (J c7))) (b8 m6))
lemma Wa:a7 nN 134660864 632297536 da je oI 7 [] Ec Y=true:=by decide +kernel
lemma Ht:b9 nN 7:=m3 (I (G n5)) (E S9 (E E8 (E E7 a4))) Wa
lemma Ie:b9 ou 7:=e3 (X (G (J (J c7))) (b8 Ht))
lemma iM:b9 kk 6:=e3 (X (I (J (J c7))) (b8 x5))
lemma T0:N ji bd 6:=X (H (J (J c7))) E3
lemma x6:b9 ic 6:=e3 (X (J (G (J c7))) (b8 t9))
lemma jN:b9 5506368 3:=e3 (X (G (G (J c7))) (b8 Ke))
def Q2:List F:=[⟨63,0x7ffffffffffffffc00000000000000007ffff,0xc001800803000800300018003000600030006000800000000000000000008000800000008d8c3,0x7ffffffffffffffc00000000000000007273c,0xc001800803000800300018003000600030006000fffffffffffffffc0000800080000000f273c,0xc0018008030008003000180030006000300060008000000000000000000080008000000080000,ks,0,ks,0x1041001000001001041041041041041040041041041000040⟩,⟨4032,0xfffffffffffffff8000000000000000000000000003ffff80000,0x30006003004001000c0006000c00000000000000000030001800300040000004100006c6300004,0xfffffffffffffff8000000000000000000000000003939c80000,0x30006003004001000c0006000cfffffffffffffff8003000180030004000000410003939c80004,0x30006003004001000c0006000c0000000000000000003000180030004000000410000000000004,lp,0,lp,0x1040040040041040041001040041041041001041040040040000⟩,⟨0x3f000,0xfffffffffffffff00000000000000000000000000000000000003ffffc000000000,0xc00180040080000000000000000018000c0018001000c0006000c0008000100860d8c000400008,0xfffffffffffffff000000000000000000000000000000000000039f270000000000,0xc0018004008fffffffffffffff0018000c0018001000c0006000c0008000100b9f270000400008,0xc00180040080000000000000000018000c0018001000c0006000c0008000100800000000400008,ku,0,ku,0x41001041041041001040041000001041041001041001041001⟩,⟨0xfc0000,0x7ff000000000000000000000000000000000000000000000000007fc00000000000000,0xf001e007800001e00f0007800f001e000f001e001e00f0007800f001f010821f081210908812100,0x7ff0000000000000000000000000000000000000000000000000060c00000000000000,0xf001e00787ff01e00f0007800f001e000f001e001e00f0007800f001f0108260c81210908812100,0xf001e007800001e00f0007800f001e000f001e001e00f0007800f001f0108200081210908812100,lc,0,lc,0x1001041000041001040040000040040000041041041040040001⟩,⟨0x3f000000,0x3ffffff80000000000000000000000000000000000000000000000000fff80000000000000000,0xf0000000000700e00700078007000e000f000e001e00700078007000e000f3c20102021010020210,0x3ffffff800000000000000000000000000000000000000000000000000c380000000000000000,0xf003ffffff8700e00700078007000e000f000e001e00700078007000e0000c3a0102021010020210,0xf0000000000700e00700078007000e000f000e001e00700078007000e00000020102021010020210,kt,0,kt,0x41001041001041040001001001001000001041001041001040⟩,⟨0xfc0000000,0xfffc0000000000000000000000000000000000000000000000000000003f00000000000000000000,0x3e00780780f007800f8007800f001f000f001e007800f8007800f003e04040204042021040420,0xfffc0000000000000000000000000000000000000000000000000000000100000000000000000000,0xffffe00780780f007800f8007800f001f000f001e007800f8007800f000104040204042021040420,0x3e00780780f007800f8007800f001f000f001e007800f8007800f000004040204042021040420,kr,0,kr,0x1040041040040001001041040000000041041000000000000⟩,⟨0x41041041,0x7ff000000000000000000000000000000000000000000fffc00007fc0000000000003f,0x105020a0850001210904088209041208110412082210905088289050000210460c2048424210003c,0x7ff000000000000000000000000000000000000000000fffc00001f000000000000003,0x105020a0857ff121090408820904120811041208221090508828905fffc21041f020484242100003,0x105020a0850001210904088209041208110412082210905088289050000210400020484242100000,la,0,la,0x1001040001040041041040000040041040041040041041040001⟩,⟨0x82082082,0x7ff800000000000000000000000000001fff8000000000000000007f80000000001f80000,0x1844308000892029011100890112032201920320001018100c10181018404381040908001c84841,0x7ff800000000000000000000000000001fff8000000000000000003c00000000000300000,0x184430fff889202901110089011203220192033fff9018100c10181018403c01040908000304841,0x1844308000892029011100890112032201920320001018100c10181018400001040908000004841,kv,0,kv,0x41041041041040041001041041001001001041040041041040⟩,⟨0x208208208,0xfffffff8000000000000ffff80000001ffff00000000000ffff80000003ff80000003801c0003800,0x100000080040000000200080000000400040040000000200040108004000200100002000,0xfffffff8000000000000ffff80000001ffff00000000000ffff80000003ef00000001800c0001800,0xfffffff8100000080040ffff80200081ffff00400040040ffff80200043ef00040001800c0001800,0x100000080040000000200080000000400040040000000200040000004000000000000000,kp,0,kp,0x1000000040000000000000040000000041041001000000000⟩,⟨gh,0xfff80000000000000000000000000000000000000000000000003f8000000000000,0x882a105442c46000448a8445448a890508828905110c482844144828906082010398000484209082,0xfff8000000000000000000000000000000000000000000000000060000000000000,0x882a105442c46fffc48a8445448a890508828905110c482844144828906082010060000484209082,0x882a105442c46000448a8445448a890508828905110c482844144828906082010000000484209082,kq,0,kq,0x1001040001001000001041000001041041001041001040000⟩]
set_option maxHeartbeats 0 in
lemma Sh:Q2=j8 a6 er Ch cj:=by rfl
noncomputable abbrev Ss:=A7 a6 er en cl cm
abbrev Q7:List i0:=[⟨0,Nat.sub ko (f0 Q2),Q2⟩]
abbrev f7:=Q7.flatMap (fun s=>j7 a6 cl cm 12 (true,s))
noncomputable abbrev k3:=y4 a6 er en cl cm 12
noncomputable abbrev h7:=y4 a6 er en cl cm 11
set_option maxHeartbeats 0 in
lemma Ri:(f7.take 1).all (k3)=true:=by decide +kernel
abbrev P4:=((f7.drop 1).take 1).flatMap (j7 a6 cl cm 11)
set_option maxHeartbeats 0 in
lemma Ok:(P4.take 21).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ol:(P4.drop 21).all (h7)=true:=by decide +kernel
lemma Pp:P4.all (h7)=true:=o2 Ok Ol
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rj:((f7.drop 1).take 1).all (k3)=true:=q7 a6 er en cl cm 9 ((f7.drop 1).take 1) (by decide +kernel) Pp
abbrev P5:=((f7.drop 2).take 1).flatMap (j7 a6 cl cm 11)
set_option maxHeartbeats 0 in
lemma Om:(P5.take 12).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma On:(P5.drop 12).all (h7)=true:=by decide +kernel
lemma Pq:P5.all (h7)=true:=o2 Om On
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rk:((f7.drop 2).take 1).all (k3)=true:=q7 a6 er en cl cm 9 ((f7.drop 2).take 1) (by decide +kernel) Pq
set_option maxHeartbeats 0 in
lemma Rl:((f7.drop 3).take 1).all (k3)=true:=by decide +kernel
abbrev D1:=((f7.drop 4).take 1).flatMap (j7 a6 cl cm 11)
set_option maxHeartbeats 0 in
lemma Oo:(D1.take 7).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Op:((D1.drop 7).take 3).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oq:((D1.drop 10).take 14).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Os:(D1.drop 24).all (h7)=true:=by decide +kernel
lemma Pr:D1.all (h7)=true:=o2 Oo (i2 Op (i2 Oq Os))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rm:((f7.drop 4).take 1).all (k3)=true:=q7 a6 er en cl cm 9 ((f7.drop 4).take 1) (by decide +kernel) Pr
set_option maxHeartbeats 0 in
lemma Rn:((f7.drop 5).take 1).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ro:((f7.drop 6).take 1).all (k3)=true:=by decide +kernel
abbrev P6:=((f7.drop 7).take 1).flatMap (j7 a6 cl cm 11)
set_option maxHeartbeats 0 in
lemma Ot:(P6.take 10).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ou:(P6.drop 10).all (h7)=true:=by decide +kernel
lemma Ps:P6.all (h7)=true:=o2 Ot Ou
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rp:((f7.drop 7).take 1).all (k3)=true:=q7 a6 er en cl cm 9 ((f7.drop 7).take 1) (by decide +kernel) Ps
abbrev I5:=((f7.drop 8).take 1).flatMap (j7 a6 cl cm 11)
set_option maxHeartbeats 0 in
lemma Ov:(I5.take 9).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ow:((I5.drop 9).take 14).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ox:(I5.drop 23).all (h7)=true:=by decide +kernel
lemma Pt:I5.all (h7)=true:=o2 Ov (i2 Ow Ox)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rq:((f7.drop 8).take 1).all (k3)=true:=q7 a6 er en cl cm 9 ((f7.drop 8).take 1) (by decide +kernel) Pt
abbrev P7:=((f7.drop 9).take 1).flatMap (j7 a6 cl cm 11)
set_option maxHeartbeats 0 in
lemma Oy:(P7.take 17).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oz:(P7.drop 17).all (h7)=true:=by decide +kernel
lemma Pu:P7.all (h7)=true:=o2 Oy Oz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rr:((f7.drop 9).take 1).all (k3)=true:=q7 a6 er en cl cm 9 ((f7.drop 9).take 1) (by decide +kernel) Pu
set_option maxHeartbeats 0 in
lemma Qp:((f7.drop 10).take 2).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qq:((f7.drop 12).take 1).all (k3)=true:=by decide +kernel
abbrev O9:=((f7.drop 13).take 1).flatMap (j7 a6 cl cm 11)
set_option maxHeartbeats 0 in
lemma Nm:(O9.take 4).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nn:(O9.drop 4).all (h7)=true:=by decide +kernel
lemma Og:O9.all (h7)=true:=o2 Nm Nn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qr:((f7.drop 13).take 1).all (k3)=true:=q7 a6 er en cl cm 9 ((f7.drop 13).take 1) (by decide +kernel) Og
abbrev P0:=((f7.drop 14).take 1).flatMap (j7 a6 cl cm 11)
set_option maxHeartbeats 0 in
lemma No:(P0.take 19).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Np:(P0.drop 19).all (h7)=true:=by decide +kernel
lemma Oh:P0.all (h7)=true:=o2 No Np
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qs:((f7.drop 14).take 1).all (k3)=true:=q7 a6 er en cl cm 9 ((f7.drop 14).take 1) (by decide +kernel) Oh
set_option maxHeartbeats 0 in
lemma Qt:((f7.drop 15).take 2).all (k3)=true:=by decide +kernel
abbrev z7:=((f7.drop 17).take 1).flatMap (j7 a6 cl cm 11)
set_option maxHeartbeats 0 in
lemma Nq:(z7.take 3).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nr:((z7.drop 3).take 1).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ns:((z7.drop 4).take 3).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nt:((z7.drop 7).take 1).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nu:(z7.drop 8).all (h7)=true:=by decide +kernel
lemma Oi:z7.all (h7)=true:=o2 Nq (i2 Nr (i2 Ns (i2 Nt Nu)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qu:((f7.drop 17).take 1).all (k3)=true:=q7 a6 er en cl cm 9 ((f7.drop 17).take 1) (by decide +kernel) Oi
abbrev I2:=((f7.drop 18).take 1).flatMap (j7 a6 cl cm 11)
set_option maxHeartbeats 0 in
lemma Nv:(I2.take 7).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nw:((I2.drop 7).take 4).all (h7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Nx:(I2.drop 11).all (h7)=true:=by decide +kernel
lemma Oj:I2.all (h7)=true:=o2 Nv (i2 Nw Nx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qv:((f7.drop 18).take 1).all (k3)=true:=q7 a6 er en cl cm 9 ((f7.drop 18).take 1) (by decide +kernel) Oj
set_option maxHeartbeats 0 in
lemma Qw:((f7.drop 19).take 4).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qx:((f7.drop 23).take 3).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qy:((f7.drop 26).take 1).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qz:((f7.drop 27).take 1).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ra:((f7.drop 28).take 2).all (k3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rb:(f7.drop 30).all (k3)=true:=by decide +kernel
lemma Sn:f7.all (k3)=true:=o2 Ri (i2 Rj (i2 Rk (i2 Rl (i2 Rm (i2 Rn (i2 Ro (i2 Rp (i2 Rq (i2 Rr (i2 Qp (i2 Qq (i2 Qr (i2 Qs (i2 Qt (i2 Qu (i2 Qv (i2 Qw (i2 Qx (i2 Qy (i2 Qz (i2 Ra Rb)))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uf:Q7.all (Ss 13)=true:=C1 a6 er en cl cm 10 Q7 (by decide +kernel) Sn
lemma Zq:V a6 cj 13 cj:=Kw Sh (H (G n5)) (E (b3 2815 s1) (E (b3 2815 i1) (E (b3 2815 nA) (E (Z (G (I (H b6))) L7) (E (Z (G (I (H b6))) K7) (E (b3 2815 V3) (E (Z (I (G (J c7))) lN) (E (Z (G (I (H b6))) x8) (E (Z (G (I (H b6))) mU) (E (Z (I (G (J c7))) R4) (E Zo (E (Z (I (G (J c7))) Zp) (E (Z (G (I (H b6))) G0) (E (Z (G (I (H b6))) L1) (E (Z (G (I (H b6))) L2) (E (Z (G (I (H b6))) x7) (E (Z (G (I (H b6))) R2) (E (Z (G (I (H b6))) R3) (E (Z (G (I (H b6))) R5) (E (Z (G (I (H b6))) U4) (E (Z (G (I (H b6))) Io) (E (Z (G (I (H b6))) q2) (E (Z (G (I (H b6))) U6) (E (b3 2815 K8) (E (b3 2815 x5) (E (Z (G (I (H b6))) Ip) (E (b3 2815 Gx) (E (b3 2815 Ie) (E (Z (G (I (H b6))) y7) (E (b3 2815 iM) (E (Z (G (I (H b6))) T0) (E (b3 2815 x6) (E (Z (G (I (H b6))) Gl) (E (Z (G (I (H b6))) S5) (E (b3 2815 jN) a4))))))))))))))))))))))))))))))))))) Uf
lemma Gq:N pf cg 7:=X (H (G (J c7))) t8
lemma Ug:a7 db dy dx cn 32 35 11 [] Ci cg=true:=by decide +kernel
lemma Zr:V db cg 11 []:=c4 (J (I n5)) (E Gq a4) Ug
lemma S6:N ml bL 7:=X (J (I (J c7))) t8
lemma Uh:a7 db dy dx cn 32 35 11 [cp] Cj bL=true:=by decide +kernel
lemma Zs:V db bL 11 [cp]:=c4 (G (I n5)) (E S6 a4) Uh
lemma Zt:N oG bi 4:=X (G (I (J c7))) l6
lemma Zu:N ke bn 4:=X (I (I (J c7))) B0
lemma Zv:N 137313 bi 4:=X (H (I (J c7))) l6
lemma Zw:N kg bi 4:=X (J (H (J c7))) B9
lemma Ui:a7 oF 409861 9443424 ef ek oV 8 [] Ck bu=true:=by decide +kernel
lemma S7:N oF bu 8:=d6 (I (I n5)) (E (Z (G (H (J c7))) Zt) (E (Z (I (H (J c7))) Zu) (E (Z (G (H (J c7))) Zv) (E (Z (G (H (J c7))) Zw) (E (Z (G (H (J c7))) E5) a4))))) Ui
lemma Uj:a7 pe 409861 630200416 fs 32 32 9 [] Cl bu=true:=by decide +kernel
lemma Zx:N pe bu 9:=d6 (H (I n5)) (E S7 a4) Uj
lemma Zy:N 647653798 bu 9:=X (H (H (J c7))) Zx
lemma Uk:a7 db dy dx cn 32 33 11 [cx,cp] Cm bu=true:=by decide +kernel
lemma Zz:V db bu 11 [cx,cp]:=c4 (J (H n5)) (E Zy a4) Uk
lemma Gr:N ny cf 7:=X (J (J (G c7))) t8
lemma Ul:a7 db dy dx cn 32 35 11 [dd,cx,cp] Cn cf=true:=by decide +kernel
lemma aA:V db cf 11 [dd,cx,cp]:=c4 (G (H n5)) (E Gr a4) Ul
lemma S8:N ny bz 7:=X (G (J (G c7))) t8
lemma Um:a7 db dy dx cn 32 35 11 [4032,dd,cx,cp] Co bz=true:=by decide +kernel
lemma aB:V db bz 11 [4032,dd,cx,cp]:=c4 (I (H n5)) (E S8 a4) Um
lemma aC:N 715 bl 4:=X (I (J (G c7))) B0
lemma aD:b9 nl 3:=e3 (X (H (J (G c7))) (b8 E6))
lemma Uo:a7 nO 134397964 615514144 ef 32 32 4 [] Cq Y=true:=by decide +kernel
lemma Gs:b9 nO 4:=m3 (H (H n5)) (E aD a4) Uo
lemma aE:b9 15036056462 4:=e3 (X (J (G (G c7))) (b8 Gs))
lemma Up:a7 gu pu oH ef 2080 2080 6 [] Cr Y=true:=by decide +kernel
lemma J8:b9 gu 6:=m3 (J (J n6)) (E m6 (E y9 a4)) Up
lemma aG:b9 11814044363 6:=e3 (X (G (G (G c7))) (b8 J8))
lemma aH:b9 11814043659 4:=e3 (X (I (G (G c7))) (b8 u0))
lemma aI:b9 2884299 5:=e3 (X (H (G (G c7))) (b8 y9))
lemma Uq:a7 ep px oE di 2080 2209 6 [] Cs bg=true:=by decide +kernel
lemma B1:N ep bg 6:=d6 (G (J n6)) (E (b3 4087 Kf) (E (b3 4087 E6) a4)) Uq
lemma aJ:N 16110059535 bl 6:=X (J (I (G c7))) B1
lemma F3:b9 nd 5:=e3 (X (G (I (G c7))) (b8 m6))
lemma Ur:a7 ej jz 7519862850 dt dl 0x218a18a38638e2 8 [] Ct bl=true:=by decide +kernel
lemma J9:N ej bl 8:=d6 (I (J n6)) (E (b3 3967 y9) (E aC (E (b3 3967 aE) (E (b3 3967 aG) (E (b3 3967 aH) (E (b3 3967 aI) (E aJ (E (b3 3967 F3) (E (b3 3967 x6) a4))))))))) Ur
lemma aK:N eb bn 8:=X (I (I (G c7))) J9
lemma aL:b9 153354816 3:=e3 (X (H (I (G c7))) (b8 s0))
lemma Gt:b9 2929344 5:=e3 (X (J (H (G c7))) (b8 m6))
lemma Uv:a7 ea gc fy dp ek 0x218228e3 8 [] Cx bd=true:=by decide +kernel
lemma aP:V ea bd 8 []:=c4 (H (J n6)) (E B8 (E q2 (E (b3 3839 t5) (E K7 (E T0 a4))))) Uv
lemma aQ:N ga bl 6:=X (G (H (G c7))) u4
lemma aR:N fj bl 6:=X (I (H (G c7))) u4
lemma Uw:a7 ea gc fy dp 2080 2145 8 [cq] Cy bl=true:=by decide +kernel
lemma aS:V ea bl 8 [cq]:=c4 (J (G n6)) (E aQ (E aR a4)) Uw
lemma Ux:a7 pc nF 620759138 di 32 32 7 [] Cz bc=true:=by decide +kernel
lemma aT:N pc bc 7:=d6 (G (G n6)) (E u3 a4) Ux
lemma Gz:N ij be 7:=X (H (H (G c7))) aT
lemma Uy:a7 ea gc fy dp 32 32 8 [cu,cq] Da be=true:=by decide +kernel
lemma aU:V ea be 8 [cu,cq]:=c4 (I (G n6)) (E Gz a4) Uy
lemma y8:b9 kg 3:=e3 (X (J (J (I c7))) (b8 s0))
lemma T1:b9 ni 3:=e3 (X (G (J (I c7))) (b8 s0))
lemma T2:b9 nQ 3:=e3 (X (I (J (I c7))) (b8 s0))
lemma B2:b9 lj 5:=e3 (X (H (J (I c7))) (b8 m6))
lemma B3:b9 fo 5:=e3 (X (J (G (I c7))) (b8 y9))
lemma Xe:a7 ea gc fy dp dl 0x218628a2924922 8 [dc,cu,cq] Fg bi=true:=by decide +kernel
lemma iW:V ea bi 8 [dc,cu,cq]:=c4 (H (G n6)) (E (b3 4091 t5) (E (b3 4091 y8) (E (b3 4091 T1) (E (b3 4091 T2) (E (b3 4091 B2) (E (b3 4091 B3) (E (b3 4091 B4) (E (b3 4091 x5) (E E5 a4))))))))) Xe
lemma bT:N 85217280 bg 4:=X (G (G (I c7))) l6
lemma bU:N 51130368 bg 4:=X (I (G (I c7))) l6
lemma Ve:a7 nr 33833344 85471296 di gh 0x8e38e18e1 8 [] Dg bg=true:=by decide +kernel
lemma T6:N nr bg 8:=d6 (J (I n6)) (E u4 (E W5 (E Kl (E bT (E T5 (E bU a4)))))) Ve
lemma F1:N gx bp 8:=X (H (G (I c7))) T6
lemma Xp:a7 ea gc fy dp dl 0x1f8628a2924922 8 [dd,dc,cu,cq] Fr bp=true:=by decide +kernel
lemma jR:V ea bp 8 [dd,dc,cu,cq]:=c4 (G (I n6)) (E (b3 4079 t5) (E (b3 4079 y8) (E (b3 4079 T1) (E (b3 4079 T2) (E (b3 4079 B2) (E (b3 4079 B3) (E (b3 4079 B4) (E (b3 4079 x5) (E F1 a4))))))))) Xp
lemma Xq:a7 ea gc fy dp gy 0x8628a2924922 8 [dd,cp,dc,cu,cq] Fs Y=true:=by decide +kernel
lemma jS:V ea Y 8 [dd,cp,dc,cu,cq]:=c4 (I (I n6)) (E (b8 t5) (E (b8 y8) (E (b8 T1) (E (b8 T2) (E (b8 B2) (E (b8 B3) (E (b8 B4) (E (b8 x5) a4)))))))) Xq
lemma iX:V ea Y 8 [dd,dc,cu,cq]:=e1 cp (J (I (I c7))) jR (e0 (G (I (I c7))) jS)
lemma aV:V ea Y 8 [dc,cu,cq]:=e1 dd (I (I (I c7))) iW (e0 (H (I (I c7))) iX)
lemma aW:V ea Y 8 [cu,cq]:=e1 dc (J (H (I c7))) aU (e0 (G (H (I c7))) aV)
lemma aX:V ea Y 8 [cq]:=e1 cu (I (H (I c7))) aS (e0 (H (H (I c7))) aW)
lemma aY:V ea Y 8 []:=e1 cq (J (J (H c7))) aP (e0 (G (J (H c7))) aX)
lemma Ha:b9 ea 8:=e3 (m7 aY)
lemma Hb:b9 lh 8:=e3 (X (I (J (H c7))) (b8 Ha))
lemma Uz:a7 pa 168215424 632830016 dg em 0x208628e38e5 9 [] Db Y=true:=by decide +kernel
lemma aZ:b9 pa 9:=m3 (H (I n6)) (E aL (E S9 (E E7 (E Gt (E Gu (E Gy (E Hb a4))))))) Uz
lemma bA:b9 637536678 4:=e3 (X (H (J (H c7))) (b8 u0))
lemma bB:b9 749734656 3:=e3 (X (J (G (H c7))) (b8 E6))
lemma Va:a7 pk 134480653 87031872 di 32 32 6 [] Dc Y=true:=by decide +kernel
lemma bC:b9 pk 6:=m3 (J (H n6)) (E E7 a4) Va
lemma T3:b9 oU 6:=e3 (X (G (G (H c7))) (b8 t9))
lemma Xd:a7 dm gw gr da kx 0x218a18a28619248a2 8 [] Ff bi=true:=by decide +kernel
lemma iT:V dm bi 8 []:=c4 (G (H n6)) (E (b3 4091 B3) (E (b3 4091 K9) (E (b3 4091 s0) (E (b3 4091 y8) (E (b3 4091 J8) (E (b3 4091 t9) (E (b3 4091 m6) (E (b3 4091 E8) (E (b3 4091 T3) (E S4 (E E5 a4))))))))))) Xd
lemma Xn:a7 dm gw gr da kn 0x8e38e18a28619248a2 8 [dd] Fp bc=true:=by decide +kernel
lemma jP:V dm bc 8 [dd]:=c4 (I (H n6)) (E (b3 4094 B3) (E (b3 4094 K9) (E (b3 4094 s0) (E (b3 4094 y8) (E (b3 4094 J8) (E (b3 4094 t9) (E (b3 4094 m6) (E (b3 4094 E8) (E (b3 4094 T3) (E l6 (E j9 (E F6 a4)))))))))))) Xn
set_option maxHeartbeats 0 in
lemma Xo:a7 dm gw gr da dl 0x218a28619248a2 8 [63,dd] Fq Y=true:=by decide +kernel
lemma jQ:V dm Y 8 [63,dd]:=c4 (H (H n6)) (E (b8 B3) (E (b8 K9) (E (b8 s0) (E (b8 y8) (E (b8 J8) (E (b8 t9) (E (b8 m6) (E (b8 E8) (E (b8 T3) a4))))))))) Xo
lemma iU:V dm Y 8 [dd]:=e1 63 (I (G (H c7))) jP (e0 (H (G (H c7))) jQ)
lemma iV:V dm Y 8 []:=e1 dd (I (I (I c7))) iT (e0 (I (J (H a9))) iU)
lemma K0:b9 dm 8:=e3 (m7 iV)
lemma Hc:b9 dv 8:=e3 (X (J (I (H c7))) (b8 K0))
lemma Hd:b9 gg 8:=e3 (X (G (I (H c7))) (b8 K0))
set_option maxHeartbeats 0 in
lemma Vb:a7 db dy dx cn ek 0x278a2862 11 [63,4032,dd,cx,cp] Dd bn=true:=by decide +kernel
lemma bD:V db bn 11 [63,4032,dd,cx,cp]:=c4 (J (J n7)) (E aK (E (b3 2047 aZ) (E (b3 2047 Hc) (E (b3 2047 Hd) (E (b3 2047 bB) a4))))) Vb
lemma bE:V db bn 11 [4032,dd,cx,cp]:=e1 63 (I (I (H c7))) aB (e0 (H (I (H c7))) bD)
lemma bF:V db bn 11 [dd,cx,cp]:=e1 4032 (J (H (H c7))) aA (e0 (G (H (H c7))) bE)
lemma bG:V db bn 11 [cx,cp]:=e1 dd (I (H (H c7))) Zz (e0 (H (H (H c7))) bF)
lemma bH:V db bn 11 [cp]:=e1 cx (J (J (J c8))) Zs (e0 (G (J (J c8))) bG)
lemma bI:V db bn 11 []:=e1 cp (I (J (J c8))) Zr (e0 (H (J (J c8))) bH)
lemma He:N mh br 9:=X (J (G (J c8))) x8
lemma E9:N gg br 9:=X (G (G (J c8))) x8
lemma Vc:a7 db dy dx cn 2080 2145 11 [cs] De br=true:=by decide +kernel
lemma bJ:V db br 11 [cs]:=c4 (G (J n7)) (E He (E E9 a4)) Vc
lemma Vd:a7 db dy dx cn 2080 2081 11 [cy,cs] Df bd=true:=by decide +kernel
lemma bK:V db bd 11 [cy,cs]:=c4 (I (J n7)) (E x8 (E Ki a4)) Vd
lemma T4:N 455 be 4:=X (I (G (J c8))) B0
lemma bM:N 2275 be 4:=X (H (G (J c8))) l6
lemma bN:N 143395 be 4:=X (J (I (J c8))) l6
lemma bO:N jx be 4:=X (G (I (J c8))) j9
lemma bP:N ft be 4:=X (I (I (J c8))) j9
lemma bQ:N fo be 6:=X (H (I (J c8))) u3
lemma bS:N gf be 6:=X (J (H (J c8))) u3
lemma F0:N ed be 8:=X (G (H (J c8))) T6
lemma Vf:a7 dm gw gr da dl 0x208a2924924925 9 [] Dh be=true:=by decide +kernel
lemma Hf:N dm be 9:=d6 (H (J n7)) (E (b3 4031 y8) (E T4 (E bM (E bN (E bO (E bP (E bQ (E bS (E F0 a4))))))))) Vf
lemma Hg:N dv bl 9:=X (I (H (J c8))) Hf
lemma Vg:a7 es ln fz dg 32 32 10 [] Di bl=true:=by decide +kernel
lemma bV:N es bl 10:=d6 (J (G n7)) (E Hg a4) Vg
lemma Hh:N ky bg 6:=X (H (H (J c8))) u4
lemma If:N pl be 4:=X (J (J (G c8))) l6
lemma iP:N 9701696 bd 4:=X (G (J (G c8))) If
lemma Vh:a7 ed mt nh di ek 0x238638a1 8 [] Dj bj=true:=by decide +kernel
lemma bW:V ed bj 8 []:=c4 (G (G n7)) (E (Z (I (I (I a9))) u4) (E C0 (E (Z (G (I (I a9))) B8) (E (Z (I (I (I a9))) Hh) (E (Z (G (I (I a9))) iP) a4))))) Vh
lemma Vi:a7 ed mt nh di 32 32 8 [cq] Dk bL=true:=by decide +kernel
lemma bX:V ed bL 8 [cq]:=c4 (I (G n7)) (E S6 a4) Vi
lemma Hi:N ml ce 7:=X (I (J (G c8))) t8
lemma Vj:a7 ed mt nh di 32 32 8 [cq,cs] Dl ce=true:=by decide +kernel
lemma bY:V ed ce 8 [cq,cs]:=c4 (H (G n7)) (E Hi a4) Vj
lemma bZ:N oG bg 4:=X (H (J (G c8))) l6
lemma Vk:a7 ed mt nh di fb 0x8e18e1 8 [cu,cq,cs] Dm bg=true:=by decide +kernel
lemma cA:V ed bg 8 [cu,cq,cs]:=c4 (J (I n7)) (E u4 (E W5 (E Hh (E bZ a4)))) Vk
lemma cB:V ed bg 8 [cq,cs]:=e1 cu (J (G (G c8))) bY (e0 (G (G (G c8))) cA)
lemma cC:V ed bg 8 [cq]:=e1 cs (I (G (G c8))) bX (e0 (H (G (G c8))) cB)
lemma cD:V ed bg 8 []:=e1 cq (J (I (G c8))) bW (e0 (G (J (H c7))) cC)
lemma Hj:N ed bg 8:=m7 cD
lemma T7:N lk bg 8:=X (G (I (G c8))) Hj
lemma Vl:a7 jm 168083469 87568386 dt 32 32 9 [] Dn bg=true:=by decide +kernel
lemma cE:N jm bg 9:=d6 (G (I n7)) (E T7 a4) Vl
lemma K1:N jm bl 9:=X (I (I (G c8))) cE
lemma Vm:a7 db dy dx cn 2080 2144 11 [cq,cy,cs] Do bl=true:=by decide +kernel
lemma cF:V db bl 11 [cq,cy,cs]:=c4 (I (I n7)) (E bV (E K1 a4)) Vm
lemma cG:N lk be 8:=X (H (I (G c8))) T6
lemma Vn:a7 db dy dx cn 2080 2209 11 [cu,cq,cy,cs] Dp be=true:=by decide +kernel
lemma cH:V db be 11 [cu,cq,cy,cs]:=c4 (H (I n7)) (E Hf (E cG a4)) Vn
lemma Vo:a7 db dy dx cn 32 34 11 [dc,cu,cq,cy,cs] Dq bp=true:=by decide +kernel
lemma cI:V db bp 11 [dc,cu,cq,cy,cs]:=c4 (J (H n7)) (E F1 a4) Vo
lemma Hk:N pb bi 4:=X (J (H (G c8))) j9
lemma Hl:N ik bi 4:=X (G (H (G c8))) j9
lemma Hm:N 174720 bi 4:=X (I (H (G c8))) j9
lemma Hn:N 167977 bi 4:=X (H (H (G c8))) j9
lemma Vp:a7 nS 181133 14434 fs 2080 2210 7 [] Dr bc=true:=by decide +kernel
lemma cJ:N nS bc 7:=d6 (G (H n7)) (E F6 (E j9 a4)) Vp
lemma Ho:N nS bi 7:=X (J (J (I c8))) cJ
lemma cK:N np bc 4:=X (G (J (I c8))) j9
lemma cL:N 715 bc 4:=X (I (J (I c8))) j9
lemma Vq:a7 ll pm nC ix fb 0x8a28a0 7 [] Ds bc=true:=by decide +kernel
lemma cM:N ll bc 7:=d6 (I (H n7)) (E u3 (E R9 (E cK (E cL a4)))) Vq
lemma Hp:N ld bi 7:=X (H (J (I c8))) cM
lemma Vr:a7 dv nE fz da 32 33 9 [] Dt bz=true:=by decide +kernel
lemma cN:V dv bz 9 []:=c4 (H (H n7)) (E S8 a4) Vr
lemma cO:V dv bf 9 [cs]:=R1 [cs] (Z (G (G (G a9))) L2)
lemma cP:V dv ck 9 [cq,cs]:=R1 [cq,cs] (Z (J (G (I c8))) Hg)
lemma Hq:N pp cd 8:=X (G (G (I c8))) S7
lemma Vs:a7 dv nE fz da 32 32 9 [cu,cq,cs] Du cd=true:=by decide +kernel
lemma cQ:V dv cd 9 [cu,cq,cs]:=c4 (J (J n8)) (E Hq a4) Vs
set_option maxHeartbeats 0 in
lemma Vt:a7 dv nE fz da em 0x249249238a3 9 [dc,cu,cq,cs] Dv bc=true:=by decide +kernel
lemma cR:V dv bc 9 [dc,cu,cq,cs]:=c4 (G (J n8)) (E (b3 4094 B2) (E u3 (E (b3 4094 B4) (E j9 (E F6 (E B9 (E Kq a4))))))) Vt
lemma cS:V dv bc 9 [cu,cq,cs]:=e1 dc (I (G (I c8))) cQ (e0 (H (G (I c8))) cR)
lemma cT:V dv bc 9 [cq,cs]:=e1 cu (J (I (I c8))) cP (e0 (G (G (G c8))) cS)
lemma cU:V dv bc 9 [cs]:=e1 cq (G (I (I c8))) cO (e0 (I (I (I c8))) cT)
lemma cV:V dv bc 9 []:=e1 cs (H (I (I c8))) cN (e0 (J (H (I c8))) cU)
lemma K2:N dv bc 9:=m7 cV
lemma T8:N dv bi 9:=X (G (H (I c8))) K2
lemma jO:N 721596459 ca 8:=X (I (H (I c8))) V6
lemma Wr:a7 lf 134397965 620761120 di 32 32 5 [] Et Y=true:=by decide +kernel
lemma F4:b9 lf 5:=m3 (I (J n8)) (E F5 a4) Wr
lemma Xg:a7 es ln fz dg dl 0x248608a2965965 10 [] Fi ca=true:=by decide +kernel
lemma jB:V es ca 10 []:=c4 (H (J n8)) (E (Z (H (H (I c8))) Hk) (E (Z (H (H (I c8))) Hl) (E (Z (H (H (I c8))) Hm) (E (Z (H (H (I c8))) Hn) (E (Z (H (H (I c8))) Ho) (E (Z (H (H (I c8))) Hp) (E (Z (H (H (I c8))) T8) (E jO (E (b3 3579 F4) a4))))))))) Xg
lemma Xh:a7 es ln fz dg em 0x208a2965965 10 [cy] Fj bi=true:=by decide +kernel
lemma jC:V es bi 10 [cy]:=c4 (J (G n8)) (E Hk (E Hl (E Hm (E Hn (E Ho (E Hp (E T8 a4))))))) Xh
lemma jD:V es bi 10 []:=e1 cy (J (J (H c8))) jB (e0 (G (J (H c8))) jC)
lemma cW:N es bi 10:=m7 jD
lemma Vu:a7 db dy dx cn 32 32 11 [cp,dc,cu,cq,cy,cs] Dw bi=true:=by decide +kernel
lemma cX:V db bi 11 [cp,dc,cu,cq,cy,cs]:=c4 (G (G n8)) (E cW a4) Vu
lemma Vv:a7 db dy dx cn 32 33 11 [dd,cp,dc,cu,cq,cy,cs] Dx bc=true:=by decide +kernel
lemma cY:V db bc 11 [dd,cp,dc,cu,cq,cy,cs]:=c4 (I (G n8)) (E K2 a4) Vv
lemma T9:N gg cc 9:=X (I (J (H c8))) K2
lemma Vw:a7 db dy dx cn 32 33 11 [63,dd,cp,dc,cu,cq,cy,cs] Dy cc=true:=by decide +kernel
lemma cZ:V db cc 11 [63,dd,cp,dc,cu,cq,cy,cs]:=c4 (H (G n8)) (E T9 a4) Vw
lemma Vx:a7 db dy dx cn 32 34 11 [63,4032,dd,cp,dc,cu,cq,cy,cs] Dz bg=true:=by decide +kernel
lemma dA:V db bg 11 [63,4032,dd,cp,dc,cu,cq,cy,cs]:=c4 (J (I n8)) (E T7 a4) Vx
lemma dB:b9 117469632 4:=e3 (X (H (J (H c8))) (b8 u0))
lemma dC:b9 kb 4:=e3 (X (J (G (H c8))) (b8 u0))
lemma dD:b9 mh 8:=e3 (X (G (G (H c8))) (b8 K0))
set_option maxHeartbeats 0 in
lemma Vy:a7 db dy dx cn oB oz 11 [63,4032,dd,cx,cp,dc,cu,cq,cy,cs] Ea Y=true:=by decide +kernel
lemma dE:V db Y 11 [63,4032,dd,cx,cp,dc,cu,cq,cy,cs]:=c4 (G (I n8)) (E (b8 bC) (E (b8 Ha) (E (b8 Hc) (E (b8 Gt) (E (b8 Hb) (E (b8 Hd) (E (b8 K0) (E (b8 v5) (E (b8 B2) (E (b8 V2) (E (b8 F5) (E (b8 Gw) (E (b8 Gv) (E (b8 bA) (E (b8 V3) (E (b8 dB) (E (b8 dC) (E (b8 dD) a4)))))))))))))))))) Vy
lemma dF:V db Y 11 [63,4032,dd,cp,dc,cu,cq,cy,cs]:=e1 cx (I (G (H c8))) dA (e0 (H (G (H c8))) dE)
lemma dG:V db Y 11 [63,dd,cp,dc,cu,cq,cy,cs]:=e1 4032 (J (I (H c8))) cZ (e0 (G (I (H c8))) dF)
lemma dH:V db Y 11 [dd,cp,dc,cu,cq,cy,cs]:=e1 63 (I (G (H c7))) cY (e0 (I (I (H c8))) dG)
lemma dI:V db Y 11 [cp,dc,cu,cq,cy,cs]:=e1 dd (I (I (I c7))) cX (e0 (H (I (H c8))) dH)
lemma dJ:V db Y 11 [dc,cu,cq,cy,cs]:=e1 cp (J (I (I c7))) cI (e0 (J (H (H c8))) dI)
lemma dK:V db Y 11 [cu,cq,cy,cs]:=e1 dc (J (H (I c7))) cH (e0 (G (H (H c8))) dJ)
lemma dL:V db Y 11 [cq,cy,cs]:=e1 cu (I (H (I c7))) cF (e0 (I (H (H c8))) dK)
lemma dM:V db Y 11 [cy,cs]:=e1 cq (J (J (H c7))) bK (e0 (H (H (H c8))) dL)
lemma dN:V db Y 11 [cs]:=e1 cy (J (J (J c0))) bJ (e0 (G (J (J c0))) dM)
lemma dO:V db Y 11 []:=e1 cs (I (J (J c0))) bI (e0 (J (H (I c8))) dN)
lemma Hr:b9 db 11:=e3 (m7 dO)
lemma dP:V a6 (B 4095) 13 (B 4095):=e6 e5 e7 (H (J (J c0))) (b3 4095 Hr)
lemma dQ:V a6 bc 13 bc:=e6 e5 e7 (J (G (J c0))) K2
lemma dR:V a6 cc 13 cc:=e6 e5 e7 (G (G (J c0))) T9
lemma dS:V a6 bi 13 bi:=e6 e5 e7 (I (G (J c0))) T8
lemma dT:V a6 bg 13 bg:=e6 e5 e7 (H (G (J c0))) Hj
lemma dU:V a6 bp 13 bp:=e6 e5 e7 (J (I (J c0))) F1
lemma Vz:a7 ji 33701892 613949474 ix 32 32 6 [] Eb bc=true:=by decide +kernel
lemma Hs:N ji bc 6:=d6 (I (I n8)) (E (b3 4094 B2) a4) Vz
lemma dV:N 46182346752 bn 6:=X (G (I (J c0))) Hs
lemma dW:N ia bn 6:=X (I (I (J c0))) J3
lemma dX:b9 48330365760 7:=e3 (X (H (I (J c0))) (b8 Ht))
lemma U0:N fg bk 6:=X (J (H (J c0))) B1
lemma U1:N ey bk 6:=X (G (H (J c0))) B1
lemma U2:N ke be 4:=X (I (H (J c0))) B0
lemma Hu:N ia be 6:=X (H (H (J c0))) J3
lemma U7:N fe bk 6:=X (J (J (G c0))) B1
lemma Xl:a7 ec my lz dp ek 0x218618e3 8 [] Fn bv=true:=by decide +kernel
lemma jK:V ec bv 8 []:=c4 (H (I n8)) (E (Z (G (J (G c0))) T4) (E (Z (G (J (G c0))) U2) (E (Z (G (J (G c0))) Hu) (E (Z (I (J (G c0))) U0) (E (Z (I (J (G c0))) U7) a4))))) Xl
lemma Xm:a7 ec my lz dp je 0x218e3 8 [cr] Fo be=true:=by decide +kernel
lemma jL:V ec be 8 [cr]:=c4 (J (H n8)) (E T4 (E U2 (E Hu a4))) Xm
lemma jM:V ec be 8 []:=e1 cr (H (J (G c0))) jK (e0 (H (J (J b6))) jL)
lemma Hv:N ec be 8:=m7 jM
lemma dY:N ec bn 8:=X (J (G (G c0))) Hv
lemma dZ:N lx bn 8:=X (G (G (G c0))) J9
lemma Hw:b9 oh 4:=e3 (X (I (G (G c0))) (b8 Gs))
lemma Hx:b9 ot 3:=e3 (X (H (G (G c0))) (b8 E6))
lemma eA:N 48330178605 bn 6:=X (J (I (G c0))) B1
set_option maxHeartbeats 0 in
lemma Wb:a7 ff jz ly eg fb 0x8a5922 9 [] Ed bR=true:=by decide +kernel
lemma Hy:N ff bR 9:=d6 (G (H n8)) (E (b3 2015 t9) (E (b3 2015 Hw) (E (b3 2015 Hx) (E (Z (G (I (G c0))) eA) a4)))) Wb
lemma Hz:b9 oi 5:=e3 (X (I (I (G c0))) (b8 m6))
set_option maxHeartbeats 0 in
lemma Wc:a7 dk fd ew cv fk 0x9618a29248e4924 11 [] Ee bR=true:=by decide +kernel
lemma eB:V dk bR 11 []:=c4 (I (H n8)) (E (b3 2015 t9) (E (Z (G (I (G c0))) dV) (E (Z (G (I (G c0))) dW) (E (b3 2015 dX) (E (Z (H (I (G c0))) U0) (E (Z (H (I (G c0))) U1) (E (Z (G (I (G c0))) dY) (E (Z (G (I (G c0))) dZ) (E Hy (E (b3 2015 Hz) a4)))))))))) Wc
lemma eC:N ii bw 7:=X (J (H (G c0))) W2
lemma Wd:a7 kf 388 9963554 nv 32 32 4 [] Ef bf=true:=by decide +kernel
lemma eD:N kf bf 4:=d6 (H (H n8)) (E F7 a4) Wd
lemma eE:N nl bw 4:=X (G (H (G c0))) eD
lemma eF:N kd br 4:=X (I (H (G c0))) j9
lemma eG:N 688033833 br 5:=X (H (H (G c0))) F9
lemma eH:N 6543114624 bo 3:=X (J (J (I c0))) F7
lemma We:a7 ox 8757707648 6509559808 nv 32 32 4 [] Eg bo=true:=by decide +kernel
lemma eI:N ox bo 4:=d6 (J (J n9)) (E eH a4) We
lemma eJ:N 218157069 bw 4:=X (G (J (I c0))) eI
lemma eK:N 553783329 bc 4:=X (I (J (I c0))) l6
lemma Wf:a7 nR 131073 553654368 4095 32 32 5 [] Eh bc=true:=by decide +kernel
lemma Ia:N nR bc 5:=d6 (G (J n9)) (E eK a4) Wf
lemma eL:N 766771200 br 5:=X (H (J (I c0))) Ia
set_option maxHeartbeats 0 in
lemma Wg:a7 eb jp jj dt dl 0x238e48e49218e3 9 [] Ei bw=true:=by decide +kernel
lemma eM:N eb bw 9:=d6 (I (J n9)) (E (b3 3567 S9) (E (b3 3567 v5) (E eC (E eE (E (Z (J (G (I c0))) eF) (E (Z (J (G (I c0))) eG) (E eJ (E (Z (J (G (I c0))) eL) (E (b3 3567 F4) a4))))))))) Wg
lemma Ib:N ej cb 9:=X (G (G (I c0))) eM
lemma Wh:a7 ff jz ly eg 32 32 10 [] Ej cb=true:=by decide +kernel
lemma eN:N ff cb 10:=d6 (H (J n9)) (E Ib a4) Wh
lemma Wi:a7 dk fd ew cv 32 32 11 [cs] Ek cb=true:=by decide +kernel
lemma eO:V dk cb 11 [cs]:=c4 (J (G n9)) (E eN a4) Wi
lemma U5:N mu bd 6:=X (I (G (I c0))) K3
lemma Ic:N fg bd 6:=X (H (G (I c0))) U3
lemma K4:b9 fq 6:=e3 (X (J (I (I c0))) (b8 t9))
lemma Il:N fg bh 7:=X (G (I (I c0))) L3
lemma Im:N ey bh 7:=X (I (I (I c0))) L3
lemma iI:N 7516193223 bh 5:=X (H (I (I c0))) C0
lemma iJ:N gz bh 5:=X (J (H (I c0))) C0
lemma Wz:a7 ec my lz dp gh 0x8e3863861 9 [] Fb bh=true:=by decide +kernel
lemma In:N ec bh 9:=d6 (G (G n9)) (E Il (E Im (E Gc (E V9 (E iI (E iJ a4)))))) Wz
lemma Xb:a7 iu gw oo ja kn 0x8238e38e38e38608e3 10 [] Fd bh=true:=by decide +kernel
lemma iQ:V iu bh 10 []:=c4 (I (G n9)) (E (Z (H (H (G b6))) J4) (E (Z (H (H (G b6))) J5) (E (Z (H (H (G b6))) x8) (E (Z (H (H (G b6))) J6) (E (Z (H (H (G b6))) U4) (E (Z (H (H (G b6))) U5) (E (Z (H (H (G b6))) U6) (E (Z (H (H (G b6))) F2) (E (Z (H (H (G b6))) Ic) (E (b3 3807 K4) (E (b3 3807 x6) (E In a4)))))))))))) Xb
lemma Xc:a7 iu gw oo ja kx 0x238e38e38e38608e3 10 [cr] Fe bd=true:=by decide +kernel
lemma iR:V iu bd 10 [cr]:=c4 (H (G n9)) (E J4 (E J5 (E x8 (E J6 (E U4 (E U5 (E U6 (E F2 (E Ic (E (b3 3839 K4) (E (b3 3839 x6) a4))))))))))) Xc
lemma iS:V iu bd 10 []:=e1 cr (I (J (J b6))) iQ (e0 (H (J (J b6))) iR)
lemma eP:N iu bd 10:=m7 iS
lemma Wl:a7 dk fd ew cv 32 32 11 [] En bd=true:=by decide +kernel
lemma Id:N dk bd 11:=d6 (J (I n9)) (E eP a4) Wl
lemma eQ:V dk bh 11 [cy,cs]:=R1 [cy,cs] (Z (H (H (G b6))) Id)
lemma eR:N 50478379055 bx 9:=X (G (H (I c0))) Hy
lemma eS:N 46182173376 bl 6:=X (I (H (I c0))) Hs
lemma eT:N ia bl 6:=X (H (H (I c0))) J3
lemma eU:N ec bl 8:=X (J (J (H c0))) Hv
set_option maxHeartbeats 0 in
lemma Wm:a7 dk fd ew cv fk 0x9629239248648a4 11 [cq,cy,cs] Eo bx=true:=by decide +kernel
lemma eV:V dk bx 11 [cq,cy,cs]:=c4 (G (I n9)) (E (b3 3935 K4) (E (Z (G (J (H c0))) J9) (E (Z (I (J (H c0))) U1) (E eR (E (Z (G (J (H c0))) eS) (E (Z (G (J (H c0))) eT) (E (b3 3935 Ie) (E (Z (I (J (H c0))) U7) (E (Z (G (J (H c0))) eU) (E (b3 3935 F3) a4)))))))))) Wm
lemma eW:N kd be 4:=X (H (J (H c0))) j9
lemma eX:N ni be 4:=X (J (G (H c0))) B9
lemma eY:N 3461120 be 4:=X (G (G (H c0))) B9
lemma eZ:N 2396169 be 4:=X (I (G (H c0))) j9
lemma fA:N lg be 6:=X (H (G (H c0))) u4
lemma fB:N 10915881 be 6:=X (J (I (H c0))) u3
lemma fC:N ik bp 4:=X (G (I (H c0))) j9
lemma fD:N np bp 4:=X (I (I (H c0))) j9
lemma fE:N ga bp 6:=X (H (I (H c0))) u4
lemma Wn:a7 pg 167821325 83898370 di je 0x208a2 7 [] Ep bp=true:=by decide +kernel
lemma fF:N pg bp 7:=d6 (I (I n9)) (E fC (E fD (E fE a4))) Wn
lemma fG:N 221564941 be 7:=X (J (H (H c0))) fF
lemma Wo:a7 eb jp jj dt fk 0x8628a4924924864 9 [] Eq be=true:=by decide +kernel
lemma fH:N eb be 9:=d6 (H (I n9)) (E U2 (E Gz (E If (E eW (E eX (E eY (E eZ (E fA (E fB (E fG a4)))))))))) Wo
lemma Ig:N ej be 9:=X (G (H (H c0))) fH
lemma Wp:a7 ff jz ly eg 32 32 10 [] Er bv=true:=by decide +kernel
lemma fI:N ff bv 10:=d6 (J (H n9)) (E (Z (G (J (G c0))) Ig) a4) Wp
lemma Wq:a7 dk fd ew cv 32 32 11 [cu,cq,cy,cs] Es bv=true:=by decide +kernel
lemma fJ:V dk bv 11 [cu,cq,cy,cs]:=c4 (G (H n9)) (E fI a4) Wq
lemma fK:b9 48318566445 5:=e3 (X (I (H (H c0))) (b8 F4))
lemma Ih:b9 ov 5:=e3 (X (H (H (H c0))) (b8 F4))
lemma fL:N 620910949 bp 6:=X (J (J (J e2))) B1
lemma Ws:a7 nj 134398733 620763232 da 2080 2081 7 [] Eu bp=true:=by decide +kernel
lemma U8:N nj bp 7:=d6 (I (H n9)) (E (b3 4079 F4) (E fL a4)) Ws
lemma fM:N lw bk 7:=X (G (J (J e2))) U8
lemma K5:N jo bk 7:=X (I (J (J e2))) U8
lemma Xi:a7 ez mm mo de ek oW 9 [] Fk bh=true:=by decide +kernel
lemma jE:V ez bh 9 []:=c4 (H (H n9)) (E (b3 3807 E4) (E (b3 3807 F3) (E (b3 3807 x6) (E (Z (H (J (J e2))) K5) (E (Z (H (H (G b6))) R3) a4))))) Xi
lemma Xt:a7 ez mm mo de ek oW 9 [cq] Fv bx=true:=by decide +kernel
lemma jV:V ez bx 9 [cq]:=c4 (m0 (J v4)) (E (b3 3935 E4) (E (b3 3935 F3) (E (b3 3935 x6) (E (Z (I (J (H c0))) K5) (E (Z (G (J (H c0))) J9) a4))))) Xt
lemma Xu:a7 ez mm mo de fb 0x8628e3 9 [cu,cq] Fw bk=true:=by decide +kernel
lemma jW:V ez bk 9 [cu,cq]:=c4 (o3 (J v4)) (E (b3 4063 E4) (E (b3 4063 F3) (E (b3 4063 x6) (E K5 a4)))) Xu
lemma jF:V ez bk 9 [cq]:=e1 cu (J (G (J e2))) jV (e0 (H (H (I c7))) jW)
lemma jG:V ez bk 9 []:=e1 cq (G (G (J e2))) jE (e0 (G (J (H c7))) jF)
lemma Ii:N ez bk 9:=m7 jG
lemma fN:N 48330365805 bk 9:=X (I (G (J e2))) Ii
lemma iN:N 48318569325 bk 7:=X (H (G (J e2))) U8
lemma iO:b9 49392315264 5:=e3 (X (J (I (J e2))) (b8 Ih))
def Ay:List F:=[⟨47,0xfffffffc000000000fff,0x60c040180600c030100000000000100001663,0xfffffffc00000000099c,0x60c040180600c0301fffffffc00010000199c,0x60c040180600c030100000000000100001000,oe,0,oe,0x41041041041041041041000000⟩,⟨3008,0x1fffffff00000000000001fff000,0x18100806018000000000601804004200cc6004,0x1fffffff00000000000001339000,0x18100806019fffffff00601804004201339004,0x18100806018000000000601804004200000004,0x1000000040001040,0,0x1000000040001040,0x1041041041040041041001040001⟩,⟨0x2f000,0x3ffffffe000000000000000003ffe000000,0x602000000000300c0201806008008c66008008,0x3ffffffe000000000000000003398000000,0x6023ffffffe0300c020180600800b398008008,0x602000000000300c0201806008008000008008,oD,0,oD,0x1001041041001040001041001041⟩,⟨0xbc0000,0x1fc00000000000000000000001fc000000000,0x3800070380e01c0701c0e0380f02f1089110880,0x1fc000000000000000000000010c000000000,0x381fc70380e01c0701c0e0380f030d089110880,0x3800070380e01c0701c0e0380f0201089110880,nY,0,nY,0x1040000001000040041040⟩,⟨0x40041041,0x1fc00000000000000000007fc1fc00000001f,0x28008842108210842210a4280050c42244201c,0x1fc00000000000000000007fc0f0000000003,0x29fc8842108210842210a42ffc4f0422442003,0x28008842108210842210a42800400422442000,ob,0,ob,0x1041040041041041040041040⟩,⟨0x80082082,0xff0000000000000003f000,0xc2651488a2246519002308c118810844039221,0xff00000000000000006000,0xc2651488a2246519ff2308c118810844006221,0xc2651488a2246519002308c118810844000221,oK,0,oK,0x1040041001040041000001000001⟩,⟨0x100104104,0x7fe003ff00001ff80000001e3c01e0,0x100822110000880004444000221020018300180,0x7fe003ff00001ff8000000060c0060,0x1008221107fe883ff44441ffa210200060c0060,0x100822110000880004444000221020000000000,64,0,64,0x1041041041041041041041041001⟩,⟨0x200208208,0x3fe0003ff801ffc0000ffe00003e000e1c00e00,0x4000040000200800010040240081000800,0x3fe0003ff801ffc0000ffe00003c00060c00600,0x3fe0043ff841ffc2008ffe10043c40060c00600,0x4000040000200800010040040000000000,0x41041041000001,0,0x41041041000001,0x1041041041041000000000041040⟩,⟨0x800820820,0x3fc00000000000000000000003f00000000,0x21518022549510a429188521486083300884442,0x3fc00000000000000000000000c00000000,0x2151bfe2549510a429188521486080c00884442,0x21518022549510a429188521486080000884442,oY,0,oY,0x1041000041001000041041000041⟩]
set_option maxHeartbeats 0 in
lemma Si:Ay=j8 dk fd Ev bk:=by rfl
noncomputable abbrev Su:=A7 dk fd ew cv df
abbrev Q8:=m5 cv df nL 11 [dc,cu,cq,cy,cs] dk Ay
abbrev J1:=Q8.flatMap (fun s=>j7 dk cv df 10 (true,s))
noncomputable abbrev J0:=y4 dk fd ew cv df 10
set_option maxHeartbeats 0 in
lemma Rs:(J1.take 22).all (J0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rt:((J1.drop 22).take 25).all (J0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ru:(J1.drop 47).all (J0)=true:=by decide +kernel
lemma So:J1.all (J0)=true:=o2 Rs (i2 Rt Ru)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wt:Q8.all (Su 11)=true:=C1 dk fd ew cv df 8 Q8 (by decide +kernel) So
lemma fO:V dk bk 11 [dc,cu,cq,cy,cs]:=Y0 Si (m0 (G v4)) (E (b3 4063 Gd) (E (b3 4063 Hz) (E (b3 4063 J7) (E (b3 4063 E4) (E U1 (E (b3 4063 K4) (E U0 (E (b3 4063 Hx) (E (b3 4063 x6) (E U7 (E (b3 4063 fK) (E (b3 4063 Ih) (E fM (E fN (E Ii (E K5 (E iN (E (b3 4063 Hw) (E (b3 4063 iO) a4))))))))))))))))))) Wt
lemma fP:V dk bk 11 [cu,cq,cy,cs]:=e1 dc (G (I (J e2))) fJ (e0 (G (H (H c8))) fO)
lemma fQ:V dk bk 11 [cq,cy,cs]:=e1 cu (J (G (J e2))) eV (e0 (I (H (H c8))) fP)
lemma fR:V dk bk 11 [cy,cs]:=e1 cq (G (G (J e2))) eQ (e0 (H (H (H c8))) fQ)
lemma fS:V dk bk 11 [cs]:=e1 cy (I (I (J e2))) eO (e0 (G (J (J c0))) fR)
lemma fT:V dk bk 11 []:=e1 cs (H (I (J e2))) eB (e0 (J (H (I c8))) fS)
lemma U9:N dk bk 11:=m7 fT
lemma Wu:a7 eo jf jl cw 32 32 12 [] Ew bk=true:=by decide +kernel
lemma fU:N eo bk 12:=d6 (o3 (G v4)) (E U9 a4) Wu
lemma fV:V a6 bk 13 bk:=e6 e5 e7 (J (H (J e2))) fU
lemma fW:V a6 be 13 be:=e6 e5 e7 (G (H (J e2))) F0
lemma fX:V a6 bl 13 bl:=e6 e5 e7 (I (H (J e2))) K1
lemma fY:V a6 bd 13 bd:=e6 e5 e7 (H (H (J e2))) x8
lemma fZ:V a6 br 13 br:=e6 e5 e7 (J (J (G e2))) E9
lemma gA:V a6 bt 13 bt:=e6 e5 e7 (G (J (G e2))) G1
lemma gB:V a6 bn 13 bn:=e6 e5 e7 (I (J (G e2))) (b3 2047 Hr)
lemma gC:V a6 cd 13 cd:=e6 e5 e7 (H (J (G e2))) Hq
lemma gD:V a6 (B 4029) 13 (B 4029):=e6 e5 e7 (J (G (G e2))) (Z (G (G (G e2))) F0)
lemma gE:V a6 (B 4027) 13 (B 4027):=e6 e5 e7 (I (G (G e2))) (Z (H (G (G e2))) F0)
lemma gF:V a6 (B 4023) 13 (B 4023):=e6 e5 e7 (J (I (G e2))) (Z (G (I (G e2))) F0)
lemma gG:V a6 (B 4015) 13 (B 4015):=e6 e5 e7 (I (I (G e2))) (Z (H (I (G e2))) F1)
lemma gH:V a6 bv 13 bv:=e6 e5 e7 (J (H (G e2))) (Z (G (J (G c0))) Ig)
lemma gI:V a6 ck 13 ck:=e6 e5 e7 (G (H (G e2))) (Z (J (G (I c8))) K1)
lemma gJ:V a6 (B 3965) 13 (B 3965):=e6 e5 e7 (I (H (G e2))) (Z (H (H (G e2))) T9)
lemma gK:V a6 (B 3963) 13 (B 3963):=e6 e5 e7 (J (J (I e2))) (Z (G (J (I e2))) K1)
lemma gL:V a6 ce 13 ce:=e6 e5 e7 (I (J (I e2))) Hi
lemma gM:V a6 (B 3951) 13 (B 3951):=e6 e5 e7 (H (J (I e2))) (Z (J (G (I e2))) F1)
lemma gN:V a6 bx 13 bx:=e6 e5 e7 (G (G (I e2))) (Z (I (J (H c0))) U9)
lemma gO:V a6 bf 13 bf:=e6 e5 e7 (I (G (I e2))) F8
lemma gP:V a6 bo 13 bo:=e6 e5 e7 (H (G (I e2))) V6
lemma gQ:V a6 bq 13 bq:=e6 e5 e7 (J (I (I e2))) Kg
lemma gR:V a6 bj 13 bj:=e6 e5 e7 (G (I (I e2))) t8
lemma gS:V a6 bs 13 bs:=e6 e5 e7 (I (I (I e2))) Km
lemma gT:V a6 bh 13 bh:=e6 e5 e7 (H (I (I e2))) W4
lemma gU:V a6 (B 3582) 13 (B 3582):=e6 e5 e7 (J (H (I e2))) (Z (G (H (I e2))) E9)
lemma gV:V a6 (B 3581) 13 (B 3581):=e6 e5 e7 (I (H (I e2))) (Z (H (H (I e2))) E9)
lemma gW:V a6 ca 13 ca:=e6 e5 e7 (J (J (H e2))) (Z (G (J (H e2))) E9)
lemma gX:V a6 (B 3575) 13 (B 3575):=e6 e5 e7 (I (J (H e2))) (Z (H (J (H e2))) T7)
lemma gY:V a6 bw 13 bw:=e6 e5 e7 (J (G (H e2))) (Z (J (G (I c0))) He)
lemma gZ:V a6 cb 13 cb:=e6 e5 e7 (G (G (H e2))) Ib
lemma hB:V a6 (B 3070) 13 (B 3070):=e6 e5 e7 (I (G (H e2))) (Z (H (G (H e2))) G1)
lemma hC:V a6 ch 13 ch:=e6 e5 e7 (J (I (H e2))) (Z (G (I (H e2))) G1)
lemma hE:V a6 (B 3067) 13 (B 3067):=e6 e5 e7 (I (I (H e2))) (Z (H (I (H e2))) G1)
lemma hG:V a6 (B 3063) 13 (B 3063):=e6 e5 e7 (J (H (H e2))) (Z (G (H (H e2))) R4)
lemma hH:V a6 ci 13 ci:=e6 e5 e7 (I (H (H e2))) (Z (H (H (H e2))) G1)
lemma hJ:V a6 (B 3039) 13 (B 3039):=e6 e5 e7 (J (J k4)) (Z (G (J k4)) R4)
lemma hO:V a6 bz 13 bz:=e6 e5 e7 (I (J k4)) S8
lemma hQ:V a6 cf 13 cf:=e6 e5 e7 (m0 (H (J k4))) Gr
lemma hU:V a6 bu 13 bu:=e6 e5 e7 (o3 (H (J k4))) S7
lemma hV:V a6 bL 13 bL:=e6 e5 e7 (J (G k4)) S6
lemma hW:V a6 cg 13 cg:=e6 e5 e7 (m0 (G (G k4))) Gq
lemma hX:V a6 bR 13 bR:=e6 e5 e7 (o3 (G (G k4))) (Z (H (I (G c0))) U9)
set_option maxHeartbeats 0 in
lemma Wv:a7 nP mv 630732898 eg pC pB 11 [] Ex bf=true:=by decide +kernel
lemma Ij:N nP bf 11:=d6 (m0 (I v4)) (E (Z (G (G (G a9))) T0) (E (Z (G (G (G a9))) V8) (E (Z (G (G (G a9))) L1) (E (b3 3838 B4) (E Ga (E F8 (E (Z (G (G (G a9))) R2) (E (Z (G (G (G a9))) q2) (E (Z (G (G (G a9))) x7) (E Kk (E S1 (E (Z (I (G (G a9))) u3) (E Gi a4))))))))))))) Wv
lemma hY:V a6 (B 2814) 13 (B 2814):=e6 e5 e7 (I (G k4)) (Z (m0 (H (G k4))) Ij)
lemma hZ:N 869219571 ch 11:=X (o3 (H (G k4))) Ij
lemma iA:V a6 (B 2813) 13 (B 2813):=e6 e5 e7 (J (I k4)) (Z (m0 (G (I k4))) hZ)
lemma iB:N 5453926400 bi 5:=X (o3 (G (I k4))) Ia
def Az:List F:=[⟨47,0xfffffffff80000000000003fff,0x600300406008006006001801801000000000000080010000058c3,0xfffffffff8000000000000273c,0x600300406008006006001801801fffffffff8000800100000673c,0x60030040600800600600180180100000000000008001000004000,oa,0,oa,0x1001040000000041041000000⟩,⟨3008,0x1fffffffff0000000000000000000fffc000,0x1800c01808010018018000000000000c00c0080000082006318004,0x1fffffffff00000000000000000009ce4000,0x1800c01808010018019fffffffff000c00c0080000082009ce4004,0x1800c01808010018018000000000000c00c0080000082000000004,nW,0,nW,0x40041041000001041⟩,⟨0xbc0000,0x3fe00000000000000000000000000000007f80000000000,0x3801c01c0000e00e00e003803801c01c01c01e04421e10848442100,0x3fe00000000000000000000000000000006180000000000,0x3801c01c3fe0e00e00e003803801c01c01c01e04426190848442100,0x3801c01c0000e00e00e003803801c01c01c01e04420010848442100,oJ,0,oJ,0x1040040041001041001041041041⟩,⟨0x2f000000,0x1fffffc0000000000000000000000000000003ff8000000000000,0x1c00000000603007003001c00c00e00e0060060039c2020080800210,0x1fffffc0000000000000000000000000000000638000000000000,0x1c01fffffc603007003001c00c00e00e00600600063a020080800210,0x1c00000000603007003001c00c00e00e006006000002020080800210,oc,0,oc,0x41041000041000040040041040⟩,⟨0xbc0000000,0x1ffe000000000000000000000000000000000007c000000000000000,0x1e00e0381c07801c01e00700700f0038038078204040101080420,0x1ffe0000000000000000000000000000000000004000000000000000,0x1fffe00e0381c07801c01e00700700f0038038004204040101080420,0x1e00e0381c07801c01e00700700f0038038000204040101080420,oX,0,oX,0x1041000000000000001040040041⟩,⟨0x41041041,0x3fe0000000000000000000000003ff80007f8000000003f,0x428214228005109085082421421221214a14000884618421210803c,0x3fe0000000000000000000000003ff80001e00000000003,0x42821422bfe5109085082421421221214a17ff88841e04212108003,0x428214228005109085082421421221214a140008840004212108000,od,0,od,0x41041041000001041041000001⟩,⟨0x82082082,0xffc000000000000000007ff000000000003f80000000fc000,0xc24610009282902282240ca0c800206106083102382084200e4841,0xffc000000000000000007ff000000000001c0000000018000,0xc2461ffc9282902282240ca0cfff206106083101c0208420018841,0xc24610009282902282240ca0c80020610608310000208420000841,nZ,0,nZ,0x1000001041040041040041041⟩,⟨0x208208208,0x1ffffff00000007ffe001fff800000fffc000007fc00000e0e003800,0x800008000004000001000800000800804400800808002000,0x1ffffff00000007ffe001fff800000fffc000007b800000606001800,0x1ffffff08000087ffe041fff810008fffc080087b800800606001800,0x800008000004000001000800000800800000800000000000,oC,0,oC,0x1000040000000000001040040040⟩,⟨gh,0x1ff80000000000000000000000000000007f000000000,0x121510a9164c0044952951214a1491890a50a50c2101073004211082,0x1ff80000000000000000000000000000000c000000000,0x121510a9164dffc4952951214a1491890a50a50c210100c004211082,0x121510a9164c0044952951214a1491890a50a50c2101000004211082,nX,0,nX,0x1000000041041041001041⟩]
set_option maxHeartbeats 0 in
lemma Sj:Az=j8 eo jf Ey bq:=by rfl
noncomputable abbrev Sv:=A7 eo jf jl cw df
abbrev Q9:=m5 cw df nK 13 [] eo Az
abbrev y5:=Q9.flatMap (fun s=>j7 eo cw df 12 (true,s))
noncomputable abbrev D6:=y4 eo jf jl cw df 12
noncomputable abbrev D4:=y4 eo jf jl cw df 11
set_option maxHeartbeats 0 in
lemma Rv:(y5.take 4).all (D6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rw:((y5.drop 4).take 1).all (D6)=true:=by decide +kernel
abbrev D2:=((y5.drop 5).take 1).flatMap (j7 eo cw df 11)
set_option maxHeartbeats 0 in
lemma Pa:(D2.take 2).all (D4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pb:((D2.drop 2).take 1).all (D4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pc:((D2.drop 3).take 1).all (D4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Pd:(D2.drop 4).all (D4)=true:=by decide +kernel
lemma Pv:D2.all (D4)=true:=o2 Pa (i2 Pb (i2 Pc Pd))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rx:((y5.drop 5).take 1).all (D6)=true:=q7 eo jf jl cw df 9 ((y5.drop 5).take 1) (by decide +kernel) Pv
set_option maxHeartbeats 0 in
lemma Ry:(y5.drop 6).all (D6)=true:=by decide +kernel
lemma Sp:y5.all (D6)=true:=o2 Rv (i2 Rw (i2 Rx Ry))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ww:Q9.all (Sv 13)=true:=C1 eo jf jl cw df 10 Q9 (by decide +kernel) Sp
lemma iC:N eo bq 13:=Y7 Sj (o3 (I v4)) (E (Z (G (I (G a9))) J6) (E Gp (E (Z (I (I (G a9))) Go) (E R7 (E (Z (I (I (G a9))) E5) (E (Z (G (I (G a9))) Gl) (E (Z (G (I (G a9))) Id) (E (Z (G (I (G a9))) L2) (E (b3 3835 E8) (E (Z (I (I (G a9))) S4) (E (Z (I (I (G a9))) R8) (E (Z (G (I (G a9))) S5) (E (Z (G (I (G a9))) B8) (E (Z (G (I (G a9))) q2) (E (Z (I (I (G a9))) Gh) (E (b3 3835 v5) (E (Z (G (I (G a9))) y7) (E (Z (I (I (G a9))) iB) (E Gn a4))))))))))))))))))) Ww
lemma iD:V a6 (B 2811) 13 (B 2811):=e6 e5 e7 (I (I k4)) (Z (m0 (H (I k4))) iC)
lemma Wx:a7 nT 33833349 85471298 mj ek 0x21865962 10 [] Ez bj=true:=by decide +kernel
lemma Ik:N nT bj 10:=d6 (m0 (H v4)) (E t8 (E (Z (G (I (I a9))) q2) (E (Z (I (I (I a9))) T5) (E V7 (E W6 a4))))) Wx
lemma Wy:a7 oN 33833349 7601664066 pD 32 32 11 [] Fa bj=true:=by decide +kernel
lemma iE:N oN bj 11:=d6 (m0 (o3 (H v4))) (E Ik a4) Wy
lemma iF:V a6 (B 2807) 13 (B 2807):=e6 e5 e7 (o3 (H (I k4))) (Z (J (H k4)) iE)
lemma iG:N 323826899 ci 10:=X (m0 (G (H k4))) Ik
lemma iH:V a6 (B 2799) 13 (B 2799):=e6 e5 e7 (o3 (G (H k4))) (Z (I (H k4)) iG)
def Ba:List F:=[⟨39,0x1fffff0000000007ff,0x80c0200c01802000000200080008c3,0x1fffff00000000073c,0x80c0200c01803fffff020008000f3c,0x80c0200c0180200000020008000800,o5,0,o5,0x41041040041040041001⟩,⟨2496,0x3ffffe000000000003ff800,0x3010040300000000c01000410063004,0x3ffffe0000000000039c800,0x301004033ffffe00c0100041039c804,0x3010040300000000c01000410000004,0x40000040001001,0,0x40000040001001,0x1041041001041001040040⟩,⟨0x27000,0x3ffffc00000000000003ffc00000,0x4020000000600403002040860c04008,0x3ffffc000000000000039f000000,0x4023ffffc0600403002040b9f004008,0x4020000000600403002040800004008,pA,0,pA,0x1001041041040041001041⟩,⟨0x9c0000,0x7fc00000000000000001fc00000000,0x18000180c0180180c01c087081088100,0x7fc000000000000000018c00000000,0x187fc180c0180180c01c098c81088100,0x18000180c0180180c01c080081088100,o0,0,o0,0x41001001040041⟩,⟨0x27000000,0xff800000000000000000fe0000000000,0xc060300600e030060708102100210,0xff8000000000000000008e0000000000,0xff8c060300600e0300608e8102100210,0xc060300600e030060008102100210,pE,0,pE,0x1040000041001040001000⟩,⟨0x41041041,0x7fc0000000000003ff01fc0000003f,0x25000a4510a212451400118c2042103c,0x7fc0000000000003ff007000000003,0x257fca4510a2124517ff107020421003,0x25000a4510a212451400100020421000,py,0,py,0x1001001041041001041041⟩,⟨0x82082082,0xff80000000007fe00000fe000001f800,0x1250a8450c800860868e104081c841,0xff80000000007fe00000700000003000,0xff9250a8450cffe86086701040803041,0x1250a8450c80086086001040800041,0x1000000001040000,0,0x1000000001040000,0x1041040041041040001041⟩,⟨gh,0x3fe00000000000000003f8000000,0x92c98012aa5149328a51404398042082,0x3fe0000000000000000060000000,0x92c9bff2aa5149328a51404060042082,0x92c98012aa5149328a51404000042082,o8,0,o8,0x41041041000041040000⟩]
set_option maxHeartbeats 0 in
lemma Sk:Ba=j8 ir mv Fc bh:=by rfl
noncomputable abbrev Sw:=A7 ir mv ol ei fa
abbrev R0:=m5 ei fa oZ 12 [] ir Ba
abbrev E2:=R0.flatMap (fun s=>j7 ir ei fa 11 (true,s))
noncomputable abbrev D7:=y4 ir mv ol ei fa 11
set_option maxHeartbeats 0 in
lemma Rz:(E2.take 1).all (D7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sa:((E2.drop 1).take 1).all (D7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sb:((E2.drop 2).take 5).all (D7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Sc:(E2.drop 7).all (D7)=true:=by decide +kernel
lemma Sq:E2.all (D7)=true:=o2 Rz (i2 Sa (i2 Sb Sc))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xa:R0.all (Sw 12)=true:=C1 ir mv ol ei fa 9 R0 (by decide +kernel) Sq
lemma iK:N ir bh 12:=Y7 Sk (o3 (o3 (H v4))) (E (Z (H (H (G b6))) F2) (E (Z (H (H (G b6))) J5) (E (Z (H (H (G b6))) y7) (E (Z (H (H (G b6))) U5) (E (Z (H (H (G b6))) J4) (E (Z (H (H (G b6))) R5) (E W4 (E V9 (E Gm (E R6 (E Il (E Im (E In (E (Z (H (H (G b6))) Io) (E (Z (H (H (G b6))) Ip) a4))))))))))))))) Xa
lemma iL:V a6 (B 2783) 13 (B 2783):=e6 e5 e7 (m0 (H (H k4))) (Z (o3 (H (H k4))) iK)
abbrev Qa:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,2783,2799,2807,2811,2813,2814,2815,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qe:a3 a6 g7 en cl 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nj:(m5 cl 0 0 13 [] a6 (j8 a6 g7 [] Y)).all (fun s=>Qa.any (fun m=>s.ws.map F.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nz:b9 a6 13:=Nl Qe e5 Nj (E hX (E hW (E hV (E hU (E hQ (E hO (E gB (E iL (E iH (E iF (E iD (E iA (E hY (E Zq (E hJ (E hH (E hG (E hE (E hC (E hB (E gA (E gZ (E gY (E gX (E gW (E gV (E gU (E fZ (E gT (E gS (E gR (E gQ (E gP (E gO (E fY (E gN (E gM (E gL (E gK (E gJ (E gI (E fX (E gH (E gG (E gF (E gE (E gD (E gC (E fW (E fV (E dU (E dT (E dS (E dR (E dQ (E dP a4))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev I6:List (Nat×Nat):=[(5,17),(29,35),(29,25),(17,19),(23,1),(11,7),(25,13),(5,31),(23,27),(13,21),(21,3),(7,9),(19,15),(15,33),(17,28),(13,22),(15,4),(7,10),(13,16),(1,34),(11,26),(10,20),(9,2),(7,14),(2,32),(5,24),(4,18),(3,0),(2,6),(1,12),(0,30)]
abbrev v9:Nat:=2763842456
lemma Z8:v9≠0/\v9≠a6:=by decide +kernel
lemma Ms:t4 (As.map (fun p=>(v9:ℕ).testBit (6*p.1.val+p.2.val)))=v9:=by decide +kernel
lemma Pf:k0 I6 a6=a6:=by decide +kernel
lemma Ni:k0 I6 v9=g7&&&a6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nh:(B5 a6).image (k0 I6)=B5 a6:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,P9 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(2763842456:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i5 a6 (B5 a6) (f4 v3 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Qf i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f4 v3 i=0
      . exact Or.inl hx0
      . by_cases hx1:f4 v3 i=a6
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Od Au (Nat.le_of_not_lt h))
 have hfin:f4 (D5 C.gates v3) C.output=v9:=by
  rw [← Ms,f4,Ph,List.map_map]
  congr 1;unfold v3;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=H4 (nu2:=1) (Pi v9 C.gates hF Z8.1 Z8.2 12 v3 (B5 a6) Au Rf hinv C.output hfin) hs (by rw [Kv];exact hN)
 have moved:=X4 I6 a6 v9 13 1 (B5 a6) hb
 rw [Pf,Ni,Nh] at moved
 exact Nz moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Sl (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (2763842456:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124711__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Q0:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,11]⟩,⟨.or,[5,11]⟩,⟨.or,[4,10]⟩,⟨.or,[3,7]⟩,⟨.or,[9,14]⟩,⟨.or,[8,12]⟩,⟨.or,[6,13]⟩,⟨.or,[0,14]⟩,⟨.and,[15,18]⟩,⟨.or,[18,19]⟩,⟨.not,[21]⟩,⟨.and,[16,17]⟩,⟨.or,[20,23]⟩,⟨.or,[22,24]⟩],25⟩
theorem Sf:PEqualNP.MetaComplexity.FanInTwo Q0:=by
 intro g hg
 simp only [Q0,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124711__k14_aux
open PEqualNP.Outside.V_meta_124711__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124711__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2763842456 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2763842456 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨Q0, Sf, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Sl C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
