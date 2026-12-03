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
namespace PEqualNP.Outside.V_meta_124928__k15_aux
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
def i8:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>i8 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,i8 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,i8 k (nu - 1) (insert z av))
def k8:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>k8 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,k8 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,k8 u (un - 1) (insert z av0) av)
def Bt (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def p6 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A e:Finset α,Bt bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def i0:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (p6 bop uop false s z s'/\i0 nu zs s') \/
   (0 < nu/\p6 bop uop true s z s'/\i0 (nu - 1) zs s')
variable {bop uop goal}
theorem y8 {k nu1 nu2:ℕ} {av:Finset α} (h:i8 bop uop goal k nu1 av) (e:nu1 <= nu2) :
  i8 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem D8 {k n nu1 nu2:ℕ} {av:Finset α} (h:i8 bop uop goal k nu1 av)
  (f:k <= n) (e:nu1 <= nu2):i8 bop uop goal n nu2 av:=by
 have h1:i8 bop uop goal k nu2 av:=y8 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem A9 {k nu:ℕ} {av1 av2:Finset α} (h:i8 bop uop goal k nu av1) (e:av1 ⊆ av2) :
  i8 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,i,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨f,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem O0 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:k8 bop uop u un av0 av1) (e:av2 ⊆ av1):k8 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,a,ha,z,hz,ih tail⟩)
theorem Ar {u un m mn:ℕ} {av0 av:Finset α}
  (hr:k8 bop uop u un av0 av) (hb:i8 bop uop goal m mn av) :
  i8 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using y8 (A9 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem Ad {u un:ℕ} {av0 av:Finset α} (h:k8 bop uop u un av0 av) :
 k8 bop uop (u+1) un av0 av:=Or.inl h
theorem Af {u un:ℕ} {av0 av:Finset α} (h:k8 bop uop u un av0 av)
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
theorem Ag {u un:ℕ} {av0 av:Finset α} (h:k8 bop uop u un av0 av)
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
theorem Ab {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:k8 bop uop u un av0 s) (hs:p6 bop uop isU s z s') :
  k8 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ mem_union_left _ (by simp);have hb:b ∈ s:=e ▸ mem_union_left _ (by simp);simpa using O0 (Af hr ha hb j hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ mem_union_left _ (by simp);simpa using O0 (Ag hr ha hz) (Finset.insert_subset_insert z f)
theorem Ac {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i0 bop uop goal nu1 zs s) (i:nu1 <= nu2) :
  i0 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',Or.inl ⟨f,ih e i⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,f,ih e (by omega)⟩⟩
theorem Ao {k nu:ℕ} {av:Finset α} (h:i8 bop uop goal k nu av) :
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
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,Ac l (by omega)⟩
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
theorem Z7 {nu:ℕ} {zs:List α} {s:Finset α} (h:i0 bop uop goal nu zs s) :
  i8 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,b,m,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ mem_union_left _ (by simp),
     b,e ▸ mem_union_left _ (by simp),m,z,hz,A9 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,rfl,hz⟩;exact Or.inr (Or.inr ⟨l,a,e ▸ mem_union_left _ (by simp),z,hz,A9 hb i⟩)
theorem m4 {nu:ℕ} {zs:List α} {s:Finset α} (h:i0 bop uop goal nu zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (mem_union_right _ hm);have ht:=ih j;rw [card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [length_cons];omega
  . have i:z ∉ e:=fun hm=>f (mem_union_right _ hm);have ht:=ih j;rw [card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,length_cons] at hu ⊢;omega
theorem Qd (D:α->Prop) (hd:D goal)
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
      . exact ⟨a,mem_union_left _ (by simp),ha⟩
      . exact ⟨b,mem_union_left _ (by simp),hb⟩
    . exact ⟨w,mem_union_right _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . exact ⟨a,mem_union_left _ (by simp),i a w hz hD⟩
    . exact ⟨w,mem_union_right _ hw,hD⟩
theorem Qe (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i0 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
theorem O6 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i0 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (mem_union_right _ hm);have ht:=m4 j;rw [card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [card_insert_of_notMem i];simp only [length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard';rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,mem_union_left _ (by simp),ha⟩
      . exact ⟨b,mem_union_left _ (by simp),hb⟩
    . exact ⟨w,mem_union_right _ hw,hD⟩
  . have i:z ∉ e:=fun hm=>f (mem_union_right _ hm);have ht:=m4 j;rw [card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def D4 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A e:Finset ℕ,Bt bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ e/\s'=insert z e
def l6:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (D4 bop uop false ls s z s'/\l6 nu z zs s') \/
   (0 < nu/\D4 bop uop true ls s z s'/\l6 (nu - 1) z zs s')
variable {bop uop goal}
theorem m3 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l6 bop uop goal nu ls zs s) :
  i0 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',Or.inr ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
theorem Qk {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l6 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l6 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,k,l,f,hs,rfl⟩,j⟩ | ⟨_,⟨A,e,k,_,f,hs,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ mem_union_right _ hm);have ht:=m4 (m3 j);rw [card_insert_of_notMem i] at ht;rcases k with ⟨a,b,m,rfl,hz⟩;have hu:=Finset.card_union_le ({a,b}:Finset ℕ) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [card_insert_of_notMem i];rw [hs] at hc;simp only [length_cons] at hc;omega
    exact ⟨insert z e,Or.inl ⟨⟨{a,b},e,⟨a,b,m,rfl,hz⟩,l,f,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ mem_union_right _ hm);have ht:=m4 (m3 j);rw [card_insert_of_notMem i] at ht;rcases k with ⟨a,rfl,_⟩;have hu:=Finset.card_union_le ({a}:Finset ℕ) e;rw [hs] at hc;simp only [Finset.card_singleton,length_cons] at hu hc;omega
lemma Rj {isU1 isU2:Bool} {s0 s1 g2:Finset ℕ} {z1 z2:ℕ}
  (h1:p6 bop uop isU1 s0 z1 s1) (h2:p6 bop uop isU2 s1 z2 g2)
  (v:¬ D4 bop uop isU2 z1 s1 z2 g2) :
  (∃ s' ⊆ s0,p6 bop uop isU1 s' z1 g2) \/
  (z2 < z1/\∃ sm,p6 bop uop isU2 s0 z2 sm/\p6 bop uop isU1 sm z1 g2):=by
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
def B5:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\B5 xs ys)
 | _,_=>False
lemma Qj (pfx:List ℕ) {xs ys:List ℕ} (h:B5 xs ys) :
  B5 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Rv:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ B5 ys xs:=by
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
def q5 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (p6 bop uop false s0 z sm/\q5 bop uop un zs sm s) \/
   (0 < un/\p6 bop uop true s0 z sm/\q5 bop uop (un - 1) zs sm s)
lemma Qv {u1 u2:ℕ} {p q:List ℕ} {s0 s1 g2:Finset ℕ}
  (h1:q5 bop uop u1 p s0 s1) (h2:q5 bop uop u2 q s1 g2) :
  q5 bop uop (u1+u2) (p++q) s0 g2:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Rk {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 g2:Finset ℕ} {z:ℕ}
  (h1:q5 bop uop un p s0 s1) (h2:p6 bop uop isU s1 z g2) :
  q5 bop uop (un+isU.toNat) (p++[z]) s0 g2:=by
 apply Qv h1
 cases isU with
 | false=>exact ⟨g2,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g2,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Px {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:q5 bop uop u1 p s0 s1) (h2:i0 bop uop goal u2 q s1) :
  i0 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Qg {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (j:s0 ⊆ av0) (h:q5 bop uop un p s0 s) :
  k8 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 g2:Finset ℕ),
   k8 bop uop u un0 av0 s1->q5 bop uop un1 p s1 g2 ->
   k8 bop uop (u+p.length) (un0+un1) av0 g2:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g2 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g2 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=Ab hr i;have res:=ih (u+1) un0 un1 sm g2 (by simpa using hr') f;simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Ab hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm g2 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma Pz:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  q5 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\q5 bop uop u_prev L s_cur s_prev/\p6 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr;simp only [List.nil_append] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨k,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr;rcases hr with ⟨sm,⟨j,e⟩ | ⟨k,j,e⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp un z1 sm s e;exact ⟨isU1,u_prev,s_prev,h,⟨sm,Or.inl ⟨j,f⟩⟩,i⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp (un - 1) z1 sm s e;exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,Or.inr ⟨Nat.zero_lt_succ _,j,by simpa using f⟩⟩,i⟩
lemma Qt {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (q:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i0 bop uop goal nu_tot zs s)
  (p:∀ ys,ys.length=t->(∃ s' ⊆ av0,i0 bop uop goal nu_tot ys s')->¬ B5 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx <= nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   q5 bop uop un_pfx pfx s0 s ->
   i0 bop uop goal nu_sfx sfx s ->
   l6 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ zb;exact zb
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum f l n zb
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl <= nu_sfx ->
    p6 bop uop isU2 s z2 s_next ->
    i0 bop uop goal nu_tl sfx s_next ->
    D4 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    l6 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 i e
   have zd:D4 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Pz prev_rev.reverse un_pfx z1 s0 s (hp ▸ n)
     rcases Rj zj i zm with ⟨s',hs'sub,h⟩ | ⟨zp,sm,v,u⟩
     . have zc:k8 bop uop prev_rev.reverse.length u_prev av0 s' :=
        O0 (Qg hs0 k) hs'sub
       have m:i0 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨h,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,h,by simpa using e⟩⟩
       have zh:i8 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Z7 m
       have z:i8 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        y8 (Ar zc zh) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zk,za⟩:=Ao z
       have zf:zs'.length < t:=by
        rw [<- f,hp] at l;simp only [List.length_append,length_cons,List.length_nil] at l;omega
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
        Ac (Px k o) (by omega)
       have x:ys.length=t:=by
        rw [<- f,hp] at l;simp only [ys,List.length_append,length_cons,List.length_nil] at l ⊢;omega
       have zn:B5 ys full_zs:=by
        have zq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [<- f,hp];simp
        rw [zq];exact Qj prev_rev.reverse (Or.inl zp)
       exact p ys x ⟨s0,hs0,y⟩ zn
   have hreach':q5 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Rk n i;have heq':(pfx++[z2])++sfx=full_zs:=by simpa [append_assoc] using f
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have j:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' l hreach' e;rw [hlast'] at j;exact ⟨zd,j⟩
  rcases zb with ⟨s_next,⟨i,e⟩ | ⟨zl,i,e⟩⟩
  . obtain ⟨ze,r⟩:=mk_step false nu_sfx s_next (by simp) i e;exact ⟨s_next,Or.inl ⟨ze,r⟩⟩
  . obtain ⟨ze,r⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) i e;exact ⟨s_next,Or.inr ⟨zl,ze,r⟩⟩
theorem Rn {k nu:ℕ} {av0:Finset ℕ} (h:i8 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length <= k/\∃ s ⊆ av0,l6 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,q,s0,hs0,m⟩:=Ao h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i0 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,m⟩
 let t:=Nat.find l;have o:t <= k:=le_trans (Nat.find_min' l ⟨zs0,rfl,s0,hs0,m⟩) q;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i0 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i0 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min l r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,e,⟨s,hs,n⟩,i⟩ :=
  Rv t (fun xs=>∃ s ⊆ av0,i0 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ o,s,hs,?_⟩;have p:=Qt hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
theorem Tf {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem Tp {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem Z1 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Tf L f c h1 h2
theorem m7 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Tp L f s c h1 h2
theorem a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Th {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem H4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Bo {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) :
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
lemma i1 (a b:ℕ):land a b=a&&&b:=rfl
lemma g9 (a b:ℕ):lor a b=a|||b:=rfl
lemma q6 (a b:ℕ):xor a b=a^^^b:=rfl
theorem d4 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b4 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma I7 (x l:ℕ):b4 x l=(x/64^l) % 64:=by
 unfold b4;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma m9 (x:ℕ):b4 x 0=x % 64:=by rw [I7];simp
lemma m8 (x l:ℕ):b4 x (l+1)=b4 (x/64) l:=by
 rw [I7,I7,Nat.div_div_eq_div_mul,Nat.pow_succ,mul_comm]
lemma t6 (x y l:ℕ):b4 (x&&&y) l=b4 x l&&&b4 y l:=by
 unfold b4;apply ar;intro r;simp only [ap,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma p5 (x y l:ℕ):b4 (x|||y) l=b4 x l|||b4 y l:=by
 unfold b4;apply ar;intro r;simp only [ap,aq,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma O1:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b4 x l+b4 y l < 64) ->
  x+y < 64^L/\∀ l < L,b4 (x+y) l=b4 x l+b4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hy);have h0:x % 64+y % 64 < 64:=by simpa [m9] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,b4 (x/64) l+b4 (y/64) l < 64:=fun l hl=>by
   simpa [m8] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,mul_comm]
    omega
  . cases l with
    | zero=>rw [m9,m9,m9,i]
    | succ l=>rw [m8,m8,m8,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b4 y l <= b4 x l) ->
  x - y < 64^L/\∀ l < L,b4 (x - y) l=b4 x l - b4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hy);have h0:y % 64 <= x % 64:=by simpa [m9] using j 0 (Nat.zero_lt_succ L)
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
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using ha);have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hb);have hhd:b % 64 <= a % 64:=by simpa [m9] using h 0 (Nat.zero_lt_succ k)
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
def j8 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j8 K rest
lemma w9:∀ (L x:ℕ),x < 64^L ->
  (x&&&f9 L=f9 L<->∀ l < L,32 <= b4 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [f9]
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
lemma H7 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K <= 30) (i:∀ p ∈ lanes,1 <= p.2/\p.2 <= 19+K) :
  j8 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b4 (j8 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j8;refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,mul_comm];omega
  . cases l with
    | zero=>rw [m9];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [m8];have h:((32+K - p.2)+64*j8 K e)/64=j8 K e:=by omega
     rw [h];simpa [List.getD_cons_succ] using f l (Nat.lt_of_succ_lt_succ hl)
lemma r5 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma R0 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma I9 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Sa {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Rc {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Rm {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Sb {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Sg {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q9 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def l8:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*l8 n
lemma Aq (L:ℕ):l8 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold l8;rw [Nat.pow_succ,mul_comm];omega
lemma H2 (L l:ℕ) (hl:l < L):b4 (l8 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold l8
  cases l with
  | zero=>rw [m9];omega
  | succ l =>
   rw [m8];have e:(1+64*l8 L)/64=l8 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Py (L:ℕ):f9 L=32*l8 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f9 l8;rw [ih];omega
lemma Re (L:ℕ):shiftRight (f9 L) 5=l8 L:=by
 change (f9 L)>>>5=l8 L;rw [Nat.shiftRight_eq_div_pow,Py];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma I4 (x y l:ℕ):b4 (x^^^y) l=b4 x l^^^b4 y l:=by
 unfold b4;apply ar;intro r;simp only [ap,testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Az {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Aj:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b4 x l=b4 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,mul_comm] using hy);have h0:x % 64=y % 64:=by simpa [m9] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [m8] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Sh {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma So {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma P4 (a b:ℕ):a <= a|||b:=by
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
lemma P1 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply ar;intro r;simp only [aq,ap]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact P4 (a&&&b) a
lemma Ak (a b:ℕ):a&&&b <= b:=by
 rw [Nat.and_comm];exact P1 b a
end BitPacked
section MaskOps
def e4 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f0 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i4 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Bl (M a b:ℕ):e4 M a b=e4 M b a:=by
 simp [e4,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma q4 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply ar;intro r;simp only [ap]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma r0 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply ar;intro r;simp only [ap,aq]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma D5 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [ap,testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma x2 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [ap,aq] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Ah {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:i4 M' av (a&&&M')) (hb:i4 M' av (b&&&M'))
  (hz:z ∈ e4 M a b) :
  i4 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e4 M' a' b'):=by
 simp only [e4,mem_filter,mem_insert,mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [q4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,q4];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | e
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [r0] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,x2 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [hb1,x2 (by rw [Nat.and_assoc,Nat.and_self])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Ai {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:i4 M' av (a&&&M')) (hz:z ∈ f0 M a) :
  i4 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f0 M' a'):=by
 simp only [f0,mem_filter,mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;rw [D5 e];rcases ha with ha0 | ha1 | f
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def e9 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma r6 (M' w:ℕ):e9 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold e9;simp
theorem Z6 {M M' target:ℕ} (za:M'&&&M=M')
  (ze:target&&&M'≠0) (zd:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i0 (e4 M) (f0 M) target nu zs s ->
   (∀ w ∈ s,i4 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>e9 M' w=true)).card <= zs.length /\
    i8 (e4 M') (f0 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z1 o;change s={target} at z1;subst z1
  have zg:e9 M' target=false:=by
   cases h:e9 M' target
   . rfl
   . rcases (r6 M' target).mp h with h0 | h1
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
    have f:∀ w ∈ e,i4 M' av (w&&&M'):=fun w hw =>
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
     intro k n;rw [r6] at k n ⊢;simp only [e4,mem_filter,mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
     . rw [q4];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [r0];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:e9 M' a=true\/e9 M' b=true\/e9 M' z=true
    . have j:i4 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (r6 M' a).mp k with h0 | h1
         . simp only [e4,mem_filter,mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q4,h0];left;simp
           . rw [r0,h0,Nat.zero_or];exact q
         . simp only [e4,mem_filter,mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q4,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact q
           . rw [r0,h1,Nat.or_comm,x2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r6 M' b).mp n with h0 | h1
         . simp only [e4,mem_filter,mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q4,h0];left;simp
           . rw [r0,h0,Nat.or_zero];exact l
         . simp only [e4,mem_filter,mem_insert,mem_singleton] at hz;rcases hz.1 with rfl | rfl
           . rw [q4,h1,Nat.and_assoc,Nat.and_self];exact l
           . rw [r0,h1,x2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r6 M' z).mp z0 with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,i4 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z e) av v hinv';refine ⟨m',?_,hb'⟩;simp only [length_cons]
      cases k:e9 M' a <;> cases n:e9 M' b
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . have z0:=t k n;simp only [k,n,z0,↓reduceIte] at i hcard_s';omega
    . push Not at u
      obtain ⟨k,n,z0⟩:=u;have hfa':e9 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':e9 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':e9 M' z=false:=Bool.eq_false_iff.mpr z0;simp only [hfa',hfb',hfz',ac,↓reduceIte,Nat.add_zero] at i hcard_s';rcases Ah av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z e,i4 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) av v hinv';exact ⟨m',by simp only [length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z e,i4 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have f:∀ w ∈ e,i4 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ mem_union_right _ hw)
    have r:a ∈ s:=hs ▸ mem_union_left _ (by simp);have l:=o a r;have zc:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have p:e9 M' z=e9 M' a:=by
     rw [zc,Bool.eq_iff_iff,r6,r6,D5 za];constructor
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
    . have j:i4 M' av (z&&&M'):=by
       rcases (r6 M' z).mp (p ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,i4 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [length_cons];omega,y8 hb' (by omega)⟩
    . rcases Ai za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,i4 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [length_cons];omega,y8 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z e,i4 M' (insert (z&&&M') av) (w&&&M'):=by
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
def u4:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*u4 l
theorem Q5 (l:List Bool) (i:ℕ):(u4 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [u4]
 | cons b l ih =>
  cases i with
  | zero=>simp only [u4,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only [u4];cases b
   . simp
   . simp;omega
lemma J8 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ah,beq_iff_eq];apply ar;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ag,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def q2 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def q1 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma jP (pairs:List (ℕ×ℕ)) (w:ℕ):q2 pairs w=u4 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (q2 tl w))) (Nat.mul 2 (q2 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [J8,ih,List.map_cons,u4];cases w.testBit pq.1 <;> simp
lemma jO (pairs:List (ℕ×ℕ)) (w:ℕ):q1 pairs w=u4 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (Nat.add 1 (Nat.mul 2 (q1 tl w))) (Nat.mul 2 (q1 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [J8,ih,List.map_cons,u4];cases w.testBit pq.2 <;> simp
lemma Ax {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma p4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q2 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [jP,Q5,Ax]
lemma p3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q1 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [jO,Q5,Ax]
lemma Ud (pairs:List (ℕ×ℕ)) (a b:ℕ):q2 pairs (a&&&b)=q2 pairs a&&&q2 pairs b:=by
 apply ar;intro r;rw [ap,p4,p4,p4]
 split_ifs <;> simp
lemma Va (pairs:List (ℕ×ℕ)) (a b:ℕ):q2 pairs (a|||b)=q2 pairs a|||q2 pairs b:=by
 apply ar;intro r;rw [aq,p4,p4,p4]
 split_ifs <;> simp
lemma Tu (pairs:List (ℕ×ℕ)) (a b:ℕ):q1 pairs (a&&&b)=q1 pairs a&&&q1 pairs b:=by
 apply ar;intro r;rw [ap,p3,p3,p3]
 split_ifs <;> simp
lemma Uj (pairs:List (ℕ×ℕ)) (a b:ℕ):q1 pairs (a|||b)=q1 pairs a|||q1 pairs b:=by
 apply ar;intro r;rw [aq,p3,p3,p3]
 split_ifs <;> simp
lemma Ue {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  q2 pairs (M^^^a)=(2^pairs.length - 1)^^^q2 pairs a:=by
 apply ar;intro r;rw [testBit_xor,au,p4,p4]
 by_cases hr:r < pairs.length
 . simp [hr,testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Tv {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  q1 pairs (M^^^a)=(2^pairs.length - 1)^^^q1 pairs a:=by
 apply ar;intro r;rw [testBit_xor,au,p3,p3]
 by_cases hr:r < pairs.length
 . simp [hr,testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def D9 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def Q7 (pq:ℕ×ℕ):Bool :=
 beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def r9 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Q7 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Q7 (p,q)).map fun q=>(p,q))
lemma P0 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ r9 M target cells<->pq ∈ D9 M target cells:=by
 simp only [r9,D9,mem_append,List.mem_flatMap,mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Q7 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Q0 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ r9 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [P0] at e;simp only [D9,List.mem_flatMap,mem_map,List.mem_filter,af,Bool.not_eq_true'] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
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
structure f7 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
inductive l7 where
 | nil:l7
 | cons:J->ℕ->l7->l7
inductive d6 where
 | nil:d6
 | cons:J->ℕ->ℕ->d6->d6
section FastEval
def d9 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def H0 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem a6 (n:ℕ) (f:ℕ->Bool):d9 n f=f n:=rfl
theorem y3 {α:Type} (n:ℕ) (f:ℕ->α):H0 n f=f n:=rfl
def c4 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem d0 (x y:Bool):c4 x y=(x||y):=by cases x <;> rfl
lemma f4 {c t:Bool} (h:Bool.rec (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g8 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def h7 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
    true (beq b ls))
   true (beq a ls))
  true (beq ls 0)
def y2 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (ble s ls))
   true (beq a ls))
  true (beq ls 0)
theorem Uf (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h7 ls a b s=true:=by
 unfold h7;simp only [d4];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [beq_eq]
 . subst h;simp [beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Tk (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):y2 ls a s=true:=by
 unfold y2;simp only [d4];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m5 (ls a b s:ℕ):h7 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold h7;simp only [d4]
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
def e0 (d:Bool) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b5 (d:Bool) (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e0 d w) ih) ws
theorem x9 (d:Bool):b5 d []=0:=rfl
theorem l9 (d:Bool) (w:J) (ws:List J):b5 d (w::ws)=(e0 d w)|||b5 d ws:=rfl
theorem x3 (d:Bool) (l1 l2:List J):b5 d (l1++l2)=b5 d l1|||b5 d l2:=by
 induction l1 with
 | nil=>simp [x9]
 | cons x xs ih=>simp [l9,ih,Nat.or_assoc]
theorem P6 (d:Bool) (l:List J):b5 d l.reverse=b5 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [reverse_cons,x3,ih,l9,l9,x9,Nat.or_zero,Nat.or_comm]
theorem k7 (d:Bool) (ws:List J) (r:ℕ) :
  (b5 d ws).testBit r=ws.any (fun w=>(e0 d w).testBit r):=by
 induction ws with
 | nil=>simp [x9]
 | cons w ws ih=>simp [l9,ih]
def a9 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a7 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def B8 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let e:=B8 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g2::_=>lor (e0 d w2) g2::e
  | _,[]=>[0]
theorem Ss (d:Bool):∀ ws:List J,
  B8 d ws=match ws with | []=>[] | _::tl=>b5 d tl::B8 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold B8
   simp only [ih];rfl
theorem l5 (ws:List J):a9 ws=b5 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a9 ws)=lor w.s0 (b5 false ws);rw [ih]
theorem j9 (ws:List J):a7 ws=b5 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a7 ws)=lor w.s1 (b5 true ws);rw [ih]
def q0:List J->l7
 | []=>.nil
 | w::tl=>.cons w (a9 tl) (q0 tl)
def e2:List J->d6
 | []=>.nil
 | w::tl=>.cons w (a7 tl) (a9 tl) (e2 tl)
noncomputable def B4 (l:l7):List J :=
 l7.rec (motive:=fun _=>List J) [] (fun w _ _ ih=>w::ih) l
noncomputable def e8 (l:d6):List J :=
 d6.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
theorem O9 (ws:List J):B4 (q0 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::B4 (q0 tl)=w::tl;rw [ih]
theorem i3 (ws:List J):e8 (e2 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::e8 (e2 tl)=w::tl;rw [ih]
def J5 (ws:List J) (k:ℕ->d6->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->ℕ->d6->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=lor w.s0 suf0;
    let nsuf1:=lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem Bn (ws:List J) (k:ℕ->d6->Bool) :
  J5 ws k=k (a9 ws) (e2 ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->d6->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d6->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let nsuf0:=lor w.s0 suf0;
      let nsuf1:=lor w.s1 suf1;
       k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
    l k2=k2 (a9 l) (a7 l) (e2 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [a6];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def J4 (ws:List J) (k:ℕ->l7->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->l7->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem J0 (ws:List J):∀ k,J4 ws k=k (a9 ws) (q0 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change J4 tl _=_;rw [ih];simp only [a6];rfl
def f2:List J->ℕ
 | []=>0
 | w::tl=>w.s1|||f2 tl
def f5:List J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f2 tl)|||f5 tl
lemma I3 (l1 l2:List J):f2 (l1++l2)=f2 l1|||f2 l2:=by
 induction l1 with
 | nil=>simp [f2]
 | cons w tl ih=>simp [f2,ih,Nat.or_assoc]
lemma Q4 (l1 l2:List J):f5 (l1++l2)=(f2 l1&&&f2 l2)|||f5 l1|||f5 l2:=by
 induction l1 with
 | nil=>simp [f2,f5]
 | cons w tl ih =>
  simp only [List.cons_append,f5,f2,I3,ih];apply ar;intro r;simp only [aq,ap]
  cases w.s1.testBit r <;> cases (f2 tl).testBit r <;> cases (f2 l2).testBit r <;> cases (f5 tl).testBit r <;> cases (f5 l2).testBit r <;> rfl
lemma Q1 (l:List J):f2 l.reverse=f2 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [reverse_cons,I3,ih];simp [f2,Nat.or_comm]
lemma Bf (l:List J):f5 l.reverse=f5 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [reverse_cons,Q4,Q1,ih];simp only [f2,f5,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Bg (ws:List J) (r:ℕ) :
  (f2 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f2]
 | cons w tl ih=>simp [f2,ih]
lemma H5 (ws:List J) (r:ℕ) :
  (f5 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f5,aq,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases List.mem_cons.mp f with rfl | hw1' <;> rcases List.mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f2 tl).testBit r=true:=by
     rw [Bg,any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f2 tl).testBit r=true:=by
     rw [Bg,any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v4 (ws:List J) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma y9 (ws:List J):∀ s d k,
  v4 ws s d k=k (s|||f2 ws) (d|||(s&&&f2 ws)|||f5 ws):=by
 induction ws with
 | nil=>intro s d k;simp [v4,f2,f5]
 | cons w tl ih =>
  intro s d k;change v4 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f2,g9,Nat.or_assoc]
  . simp only [f2,f5,g9,i1];apply ar;intro r;simp only [aq,ap]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f2 tl).testBit r <;> cases (f5 tl).testBit r <;> rfl
noncomputable def Q6 (ws:d6) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 d6.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma Be (ws:d6):∀ s d k,Q6 ws s d k=v4 (e8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def B7 (once:ℕ) (w:J):Bool :=
 beq (land once w.s0) 0||beq (land once w.a0) 0
def v6 (once:ℕ) (w:J):ℕ :=
 if beq (land once w.s0) 0 then
  (if beq (land once w.a0) 0 then w.s1 else w.a0)
 else w.s0
def m0 (once:ℕ):List J->ℕ
 | []=>0
 | w::tl=>v6 once w|||m0 once tl
lemma P2 (once:ℕ) (l1 l2:List J) :
  m0 once (l1++l2)=m0 once l1|||m0 once l2:=by
 induction l1 with
 | nil=>simp [m0]
 | cons w tl ih=>simp [m0,ih,Nat.or_assoc]
lemma An (once:ℕ) (l:List J):m0 once l.reverse=m0 once l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [reverse_cons,P2,ih];simp [m0,Nat.or_comm]
lemma Rq (once:ℕ) (ws:List J) (r:ℕ) :
  (m0 once ws).testBit r=ws.any (fun w=>(v6 once w).testBit r):=by
 induction ws with
 | nil=>simp [m0]
 | cons w tl ih=>simp [m0,ih]
def p8 (once:ℕ) (ws:List J) (cov:ℕ) (k:ℕ->Bool):Bool :=
 List.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma Q2 (once:ℕ) (ws:List J):∀ cov k,
  p8 once ws cov k=(ws.all (B7 once)&&k (cov|||m0 once ws)):=by
 induction ws with
 | nil=>intro cov k;simp [p8,m0]
 | cons w tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (p8 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (p8 once tl (lor cov w.a0) k) (p8 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [d4,ih,List.all_cons,B7,v6,m0,g9,Nat.or_assoc]
  cases beq (land once w.s0) 0 <;> cases beq (land once w.a0) 0 <;> simp
noncomputable def x8 (once:ℕ) (ws:d6) (cov:ℕ) (k:ℕ->Bool):Bool :=
 d6.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih cov =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (Bool.rec (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma Bd (once:ℕ) (ws:d6):∀ cov k,x8 once ws cov k=p8 once (e8 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (x8 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (Bool.rec (motive:=fun _=>Bool) (x8 once tl (lor cov w.a0) k) (x8 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [ih];rfl
def p9 (m60:ℕ) (ws:List J):Bool :=
 v4 ws 0 0 fun _ d =>
  let once:=xor m60 d;
   p8 once ws 0 fun cov=>beq cov m60
lemma Q3 (m60:ℕ) (ws:List J) :
  p9 m60 ws=(ws.all (B7 (m60^^^f5 ws))&&beq (m0 (m60^^^f5 ws) ws) m60):=by
 unfold p9;rw [y9,Q2];simp [q6]
noncomputable def A8 (m60 zs0 zs1 za0:ℕ) (e:J) (h i:List J) (f:d6):Bool :=
 v4 h (lor zs1 e.s1) (land zs1 e.s1) fun s1 d1 =>
 v4 i s1 d1 fun g2 d2 =>
 Q6 f g2 d2 fun _ d3 =>
 let once:=xor m60 d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     (p8 once h (lor cov0 e.s0) fun c1 =>
      p8 once i c1 fun c2 =>
      x8 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (Bool.rec (motive:=fun _=>Bool)
     (p8 once h (lor cov0 e.a0) fun c1 =>
      p8 once i c1 fun c2 =>
      x8 once f c2 fun c3=>beq c3 m60)
     (p8 once h (lor cov0 e.s1) fun c1 =>
      p8 once i c1 fun c2 =>
      x8 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
   (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
   (beq (land once zs0) 0)
noncomputable def I0 (m60 zs0 zs1 za0:ℕ) (f h:List J) (e:d6):Bool :=
 v4 f zs1 0 fun s1 d1 =>
 v4 h s1 d1 fun g2 d2 =>
 Q6 e g2 d2 fun _ d3 =>
  let once:=xor m60 d3;
   let go (cov0:ℕ):Bool :=
    p8 once f cov0 fun c1 =>
    p8 once h c1 fun c2 =>
    x8 once e c2 fun c3=>beq c3 m60
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
    (Bool.rec (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
    (beq (land once zs0) 0)
def u6 (m60 e zs0 za0 ks0 ka0:ℕ):Bool :=
 let N4:=lor e zs0;
  c4 (beq (lor N4 ks0) m60)
  (c4 (beq (lor N4 ka0) m60)
   (let o1:=lor e za0;
    c4 (beq (lor o1 ks0) m60)
      (beq (lor o1 ka0) m60)))
def g1 (f h e:List J):List J:=f.reverse++(h.reverse++e)
lemma w8 (m60:ℕ) (nw e:J) (h i:List J) (f:d6) :
  A8 m60 nw.s0 nw.s1 nw.a0 e h i f =
   p9 m60 (nw::e::g1 h i (e8 f)):=by
 unfold A8;rw [y9,y9,Be,y9,Q3]
 have j :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f2 h)|||f5 h) |||
    ((lor nw.s1 e.s1|||f2 h)&&&f2 i)|||f5 i) |||
    (((lor nw.s1 e.s1|||f2 h)|||f2 i)&&&f2 (e8 f))|||f5 (e8 f))) =
   f5 (nw::e::g1 h i (e8 f)):=by
  simp only [g1,f5,f2,Q4,I3,Bf,Q1,i1,g9];apply ar;intro r;simp only [aq,ap]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f2 h).testBit r <;>
  cases (f5 h).testBit r <;> cases (f2 i).testBit r <;> cases (f5 i).testBit r <;>
  cases (f2 (e8 f)).testBit r <;> cases (f5 (e8 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f5 (nw::e::g1 h i (e8 f)) from congrArg (m60^^^·) j]
 set once:=m60^^^f5 (nw::e::g1 h i (e8 f))
 simp only [d4,Bd,Q2,g1,List.all_cons,List.all_append,List.all_reverse,
  B7,v6,m0,P2,An,g9,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [Nat.or_assoc]
lemma H6 (m60:ℕ) (nw:J) (f h:List J) (e:d6) :
  I0 m60 nw.s0 nw.s1 nw.a0 f h e =
   p9 m60 (nw::g1 f h (e8 e)):=by
 unfold I0;rw [y9,y9,Be,y9,Q3]
 have i :
   ((((0|||(nw.s1&&&f2 f)|||f5 f) |||
    ((nw.s1|||f2 f)&&&f2 h)|||f5 h) |||
    (((nw.s1|||f2 f)|||f2 h)&&&f2 (e8 e))|||f5 (e8 e))) =
   f5 (nw::g1 f h (e8 e)):=by
  simp only [g1,f5,f2,Q4,I3,Bf,Q1,i1,g9];apply ar;intro r;simp only [aq,ap,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f2 f).testBit r <;> cases (f5 f).testBit r <;>
  cases (f2 h).testBit r <;> cases (f5 h).testBit r <;>
  cases (f2 (e8 e)).testBit r <;> cases (f5 (e8 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f5 (nw::g1 f h (e8 e)) from congrArg (m60^^^·) i]
 set once:=m60^^^f5 (nw::g1 f h (e8 e))
 simp only [d4,Bd,Q2,g1,List.all_cons,List.all_append,List.all_reverse,
  B7,v6,m0,P2,An,g9,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
def z5 (z:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (beq z x.tt))
  ws
theorem Vb (z:ℕ) (ws:List J):z5 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (z5 z xs) true (beq z x.tt)=_;rw [d4,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def r3 (e z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (z5 z ws))
   false (beq z e))
  false (beq z 0)
def j1 (z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (z5 z ws))
  false (beq z 0)
def j2 (e z:ℕ) (ws:List J):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) true false (z5 z ws))
  false (beq z e)
theorem Ay {e z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map J.tt) :
  r3 e z ws=true:=by
 unfold r3;simp only [d4,Vb]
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
theorem Qh {e z:ℕ} {ws:List J} (h:r3 e z ws=true) :
  j1 z ws=true:=by
 unfold r3 at h;unfold j1;simp only [d4] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:z5 z ws <;> simp_all
theorem Qp {e z:ℕ} {ws:List J} (h:r3 e z ws=true) :
  j2 e z ws=true:=by
 unfold r3 at h;unfold j2;simp only [d4] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:z5 z ws <;> simp_all
def d5 (xs acc:List J) (k:List J->Bool):Bool :=
 List.rec (motive:=fun _=>List J->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem i9 (xs:List J):∀ acc k,d5 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change d5 xs (x::acc) k=_;rw [ih];simp
def r8 (target:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Bj (target:ℕ) (ws:List J):r8 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [r8];rfl
  | cons _ _=>simp [r8]
def t0 (nb:Bool) (target e:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c4 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c4 (beq (land a.tt b.tt) target) (beq (lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def v7 (nb:Bool) (f target e:ℕ) (ws:List J):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c4 (beq a.tt target) (Bool.rec (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (let ab:=land a.tt b.tt;
     let aob:=lor a.tt b.tt;
      c4 (beq a.tt target)
      (c4 (beq b.tt target)
      (c4 (beq ab target)
      (c4 (beq aob target)
       (Bool.rec (motive:=fun _=>Bool) false
        (c4 (beq ab e)
        (c4 (beq aob e)
         (let na:=xor f a.tt;
         let nbw:=xor f b.tt;
          c4 (beq (land na b.tt) target)
          (c4 (beq (lor na b.tt) target)
          (c4 (beq (land a.tt nbw) target)
             (beq (lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (let ab:=land a.tt b.tt;
      let aob:=lor a.tt b.tt;
       c4 (beq a.tt target)
       (c4 (beq b.tt target)
       (c4 (beq c.tt target)
       (c4 (beq (land ab c.tt) target)
       (c4 (beq (lor aob c.tt) target)
       (c4 (beq (lor ab c.tt) target)
       (c4 (beq (land aob c.tt) target)
       (c4 (beq (lor (land a.tt c.tt) b.tt) target)
       (c4 (beq (land (lor a.tt c.tt) b.tt) target)
       (c4 (beq (lor (land b.tt c.tt) a.tt) target)
         (beq (land (lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def f6 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem u3 (ws:List J):f6 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change f6 _+1=_+1;rw [ih]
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
def z4 (k m60 e i ls pz:ℕ) (allowKeep:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  List J->List J->Bool :=
 fun rem f =>
  List.rec (motive:=fun _=>List J->Bool) (fun _=>false)
   (fun a j ih f =>
    c4
     (Bool.rec (motive:=fun _=>Bool) false
      (let tt:=xor k a.tt;
       Bool.rec (motive:=fun _=>Bool) false
        (let pz0:=Nat.sub pz a.c;
         Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool) false
           (let baseZ0:=lor (lor (a9 f) (a9 j)) a.a0;
            let zlo:=xor m60 a.lo;
            let zhi:=xor m60 a.hi;
             d5 f j fun r =>
              let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              c4
               (Bool.rec (motive:=fun _=>Bool) false (h tt pz0 (nw::r)) (beq baseZ0 m60))
               (Bool.rec (motive:=fun _=>Bool) false
                (let pza:=Nat.sub pz0 a.c;
                 Bool.rec (motive:=fun _=>Bool) false
                  (Bool.rec (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (beq (lor baseZ0 a.s0) m60))
                  (beq (land pza e) e))
                allowKeep))
           (r3 k tt ws))
          (beq (land pz0 e) e))
        (y2 ls a.tt tt))
      (beq (lor i a.s1) m60))
     (ih (a::f)))
   rem f
noncomputable def D3 (m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (j k:List J) (h:l7) (tt:ℕ):Bool :=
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
         d5 k (B4 h) fun m=>d5 j m fun r=>i tt pz0 (nw::r))
       (j1 tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def D6 (j m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (k l:List J) (h:l7) (tt:ℕ):Bool :=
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
         d5 l (B4 h) fun m=>d5 k m fun r=>i tt pz0 (nw::r))
       (j2 j tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def D7 (m m60 h e ls pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:l7) (f:List J) (pre0:ℕ):Bool :=
 l7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ l ih f pre0 =>
   c4
    (l7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 i ih2 k pm0 =>
      c4 (let tt:=land a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (D3 m60 h e pz j ws a b pm0 suf0 f k i tt) (h7 ls a.tt b.tt tt))
      (c4 (let tt:=lor a.tt b.tt;Bool.rec (motive:=fun _=>Bool) false (D6 m m60 h e pz j ws a b pm0 suf0 f k i tt) (h7 ls a.tt b.tt tt))
       (ih2 (b::k) (lor pm0 b.s0))))
     l [] pre0)
    (ih (a::f) (lor pre0 a.s0)))
  rem f pre0
noncomputable def B2 (q m60 e f j sz pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (n:Bool) (a b:J) (pm0 suf0:ℕ) (o p:List J) (l:l7) (tt pz0 zlo zhi:ℕ):Bool :=
 let zs1:=xor zlo zhi;
 let zs0:=land zlo zs1;
 let h:=lor (lor pm0 suf0) zs0;
  let mkC (k:J->List J->Bool):Bool :=
   Bool.rec (motive:=fun _=>Bool) false
    (let za0:=xor zs1 zs0;
     Bool.rec (motive:=fun _=>Bool)
      (g4 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d5 p (B4 l) fun m=>d5 o m fun r=>k nw r)
      (g5 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d5 p (B4 l) fun m=>d5 o m fun r=>k nw r)
      n)
    (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 q tt ws) n)
  c4 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq h m60))
  (c4
   (Bool.rec (motive:=fun _=>Bool) false
    (let pza:=Nat.sub pz0 a.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
    (beq (lor h a.s0) m60))
  (c4
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzb:=Nat.sub pz0 b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
    (beq (lor h b.s0) m60))
   (Bool.rec (motive:=fun _=>Bool) false
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzab (nw::a::b::r)) (beq (land pzab e) e))
    (ble (Nat.succ sz) j))))
noncomputable def I5 (l m60 e f h sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:l7) (i:List J) (pre0:ℕ):Bool :=
 l7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ n ih i pre0 =>
   c4
    (l7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 j ih2 m pm0 =>
      c4
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
            B2 l m60 e f h sz pz k ws false a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (c4
       (let tt:=lor a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) false
         (let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
          Bool.rec (motive:=fun _=>Bool) false
           (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
            B2 l m60 e f h sz pz k ws true a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::m) (lor pm0 b.s0))))
     n [] pre0)
    (ih (a::i) (lor pre0 a.s0)))
  rem i pre0
noncomputable def z3 (ls:ℕ)
  (j k:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d6->ℕ->Bool)
  (l2:d6):Bool :=
 let inFree (a:J) (e:List J) (rem:d6) (pre1 pre0:ℕ):Bool :=
  d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c4 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
    (c4 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:J) (e:List J) (rem:d6) (pre1 pre0:ℕ):Bool :=
  d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c4
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      (c4 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
         (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt))
      (beq b.tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGt (a:J) (e:List J) (rem:d6) (pre1 pre0:ℕ):Bool :=
  d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c4
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        Bool.rec (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
       false (ble b.tt ls))
      (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
      (beq b.tt ls))
    (c4 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLtNE (a:J) (e:List J) (rem:d6) (pre1 pre0:ℕ):Bool :=
  d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c4
     (let tt:=lor a.tt b.tt;
      Bool.rec (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:J) (e:List J) (rem:d6) (pre1 pre0:ℕ):Bool :=
  d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    c4
     (Bool.rec (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       Bool.rec (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      false (ble b.tt ls))
    (c4 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 Bool.rec (motive:=fun _=>Bool)
  (d6.rec (motive:=fun _=>Bool) false
   (fun a _ _ i _ =>
    Bool.rec (motive:=fun _=>Bool)
     (d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ i ih e pre1 pre0 =>
       c4
        (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool)
          (inGt a e i pre1 pre0) (inLt a e i pre1 pre0) (ble a.tt ls))
         (inFree a e i pre1 pre0)
         (beq a.tt ls))
        (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
      l2 [] 0 0)
     (c4 (inFree a [] i 0 0)
      (d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ l ih e pre1 pre0 =>
        c4
         (Bool.rec (motive:=fun _=>Bool)
          (inGtNE a2 e l pre1 pre0) (inLtNE a2 e l pre1 pre0) (ble a2.tt ls))
         (ih (a2::e) (lor pre1 a2.s1) (lor pre0 a2.s0)))
       i [a] a.s1 a.s0))
     (beq a.tt ls))
   l2)
  (d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ i ih e pre1 pre0 =>
    c4 (inFree a e i pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def E7 (q m60 h e p ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d6):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1:ℕ) (i j:List J) (f:d6) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let n:=lor pm1 suf1;
  let o:=lor n zs1;
   c4
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (let zs0:=land zlo zs1;
       let za0:=xor zs1 zs0;
        Bool.rec (motive:=fun _=>Bool)
         (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d5 j (e8 f) fun m=>d5 i m fun r=>k tt pz0 (nw::r))
         (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d5 j (e8 f) fun m=>d5 i m fun r=>k tt pz0 (nw::r))
         l)
      (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 q tt ws) l))
     (beq o m60))
   (c4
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
              d5 j (e8 f) fun m=>d5 i m fun r=>k tt pza (nw::a::r))
             (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d5 j (e8 f) fun m=>d5 i m fun r=>k tt pza (nw::a::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 q tt ws) l))
           (A8 m60 zs0 zs1 za0 a i j f))
          (u6 m60 n zs0 za0 a.s0 a.a0))
       (beq (land pza h) h))
     (beq (lor o a.s1) m60))
   (c4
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
              d5 j (e8 f) fun m=>d5 i m fun r=>k tt pzb (nw::b::r))
             (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d5 j (e8 f) fun m=>d5 i m fun r=>k tt pzb (nw::b::r))
             l)
            (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 q tt ws) l))
           (A8 m60 zs0 zs1 za0 b i j f))
          (u6 m60 n zs0 za0 b.s0 b.a0))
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
             d5 j (e8 f) fun m=>d5 i m fun r=>k tt pzab (nw::a::b::r))
            (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d5 j (e8 f) fun m=>d5 i m fun r=>k tt pzab (nw::a::b::r))
            l)
          (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 q tt ws) l))
         (beq (land pzab h) h))
       (beq (lor p zs0) m60))
     (beq (lor p zs1) m60))))
 let s (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d6) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;
     let zhi:=land a.hi b.hi;
      bOneG false a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let t (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d6) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;
     let zhi:=lor a.hi b.hi;
      bOneG true a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 z3 ls s t l2
noncomputable def E6 (o m60 h e ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d6):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d6) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let zs0:=land zlo zs1;
  let base0:=lor (lor pm0 suf0) zs0;
   c4
    (let n:=lor pm1 suf1;
     Bool.rec (motive:=fun _=>Bool) false
      (let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool) false
        (Bool.rec (motive:=fun _=>Bool) false
         (Bool.rec (motive:=fun _=>Bool) false
          (Bool.rec (motive:=fun _=>Bool)
           (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d5 j (e8 f) fun m=>d5 i m fun r=>k tt pz0 (nw::r))
           (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d5 j (e8 f) fun m=>d5 i m fun r=>k tt pz0 (nw::r))
           l)
          (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 o tt ws) l))
         (I0 m60 zs0 zs1 za0 i j f))
        (c4 (beq (lor n zs0) m60) (beq (lor n za0) m60)))
      (beq (lor n zs1) m60))
   (c4
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d5 j (e8 f) fun m=>d5 i m fun r=>k tt pza (nw::a::r))
          (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d5 j (e8 f) fun m=>d5 i m fun r=>k tt pza (nw::a::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 o tt ws) l))
       (beq (land pza h) h))
     (beq (lor base0 a.s0) m60))
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         Bool.rec (motive:=fun _=>Bool)
          (g4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d5 j (e8 f) fun m=>d5 i m fun r=>k tt pzb (nw::b::r))
          (g5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d5 j (e8 f) fun m=>d5 i m fun r=>k tt pzb (nw::b::r))
          l)
        (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 o tt ws) l))
       (beq (land pzb h) h))
     (beq (lor base0 b.s0) m60)))
 let p (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d6) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let q (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d6) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 z3 ls p q l2
noncomputable def E8 (s m60 e h ls pz:ℕ) (chkS4:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d6):Bool :=
 let bOneG (o:Bool) (a b:J) (pm1 suf1:ℕ) (l n:List J) (f:d6) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let j:=lor (lor pm1 suf1) zs1;
   let mkC (k:J->List J->Bool):Bool :=
    Bool.rec (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       Bool.rec (motive:=fun _=>Bool)
        (g4 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d5 n (e8 f) fun m=>d5 l m fun r=>k nw r)
        (g5 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d5 n (e8 f) fun m=>d5 l m fun r=>k nw r)
        o)
     (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 s tt ws) o)
   c4 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq j m60))
   (c4
    (Bool.rec (motive:=fun _=>Bool) false
     (let pza:=Nat.sub pz0 a.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
     (beq (lor j a.s1) m60))
   (c4
    (Bool.rec (motive:=fun _=>Bool) false
     (let pzb:=Nat.sub pz0 b.c;
      Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
     (beq (lor j b.s1) m60))
    (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c;
     Bool.rec (motive:=fun _=>Bool) false
      (mkC fun nw r =>
       Bool.rec (motive:=fun _=>Bool)
        (i tt pzab (nw::a::b::r))
        (Bool.rec (motive:=fun _=>Bool) false (i tt pzab (nw::a::b::r)) (p9 m60 (nw::a::b::r)))
        chkS4)
      (beq (land pzab e) e))))
 let p (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d6) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let q (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d6) (tt:ℕ):Bool :=
  let pz0:=Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 z3 ls p q l2
noncomputable def I8 (k target m60 i f nk:ℕ)
  (h:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=f6 ws;
  let e:=Nat.succ nk;
   c4 (r8 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (J4 ws fun j l0 =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool)
        (I5 k m60 i f e sz ls pz h ws l0 [] 0)
        (D7 k m60 i f ls pz h ws l0 [] 0)
        (beq sz (Nat.succ e)))
       (beq j m60))
     (ble sz (Nat.succ e)))
noncomputable def J1 (j target m60 i h nk:ℕ)
  (k next1:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=f6 ws;
  let f:=Nat.succ nk;
   c4 (r8 target ws)
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (J5 ws fun e l2 =>
         c4 (E8 j m60 i h ls pz (beq (Nat.succ (Nat.succ sz)) f) next1 ws l2)
           (z4 j m60 i e ls pz true k ws ws []))
        (J5 ws fun e l2 =>
         c4 (E7 j m60 i h e ls pz next1 ws l2)
           (z4 j m60 i e ls pz true k ws ws []))
        (beq (Nat.succ sz) f))
       (J5 ws fun e l2 =>
        c4 (E6 j m60 i h ls pz next1 ws l2)
          (z4 j m60 i e ls pz false k ws ws []))
       (beq sz f))
      (J4 ws fun e l0 =>
       Bool.rec (motive:=fun _=>Bool) false
        (D7 j m60 i h ls pz k ws l0 [] 0)
        (beq e m60))
      (beq sz (Nat.succ f)))
     (ble sz (Nat.succ f)))
noncomputable def t8 (i target f m60 h:ℕ) :
  ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool) :=
 let e:=shiftRight h 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
   (fun _ _ ws=>r8 target ws,fun _ _ ws=>r8 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
     (fun _ _ ws=>t0 false target f ws,fun _ _ ws=>t0 true target f ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
       (fun _ _ ws=>v7 false i target f ws,fun _ _ ws=>v7 true i target f ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
         (fun ih0 ih1 =>
          (I8 i target m60 h e (Nat.succ (Nat.succ k2)) ih0,
           J1 i target m60 h e (Nat.succ (Nat.succ k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i6 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool :=
 if nb then (t8 h target e m60 f k).2 ls pz ws
 else (t8 h target e m60 f k).1 ls pz ws
theorem H8 (f target h m60 e k:ℕ) :
  t8 f target h m60 e (k+3) =
   (I8 f target m60 e (shiftRight e 5) (k+2)
    (t8 f target h m60 e (k+2)).1,
    J1 f target m60 e (shiftRight e 5) (k+2)
    (t8 f target h m60 e (k+2)).1
    (t8 f target h m60 e (k+2)).2):=by
 rfl
def y1 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List f7 :=
 if chkT then (if beq (b5 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if p9 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def i5 (l m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r k:List J) (h:Bool):List f7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !h7 ls a.tt b.tt tt then [] else
 let pz0:=if h then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then j2 l tt ws else j1 tt ws) then [] else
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
 let other:=lor pmCut (b5 d k)
 let i:=lor other (if d then zs1 else zs0)
 (if ble (Nat.sub sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other zs0) m60||beq (lor other za0) m60))
  then y1 m60 false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (Nat.succ sz) e)||u6 m60 other zs0 za0 a.s0 a.a0)
  then y1 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (Nat.succ sz) e)||u6 m60 other zs0 za0 b.s0 b.a0)
  then y1 m60 (d&&beq sz e) (d&&beq (Nat.succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if ble (Nat.succ sz) e&&beq (land pzab f) f
  then y1 m60 (d&&beq (Nat.succ sz) e) (d&&beq (Nat.succ (Nat.succ sz)) e) tt pzab (nw::a::b::r) else [])
def i7 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (j:List J) :
  List J->List J->ℕ->List f7
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=e0 d b
  let r:=g1 j k h
  i5 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  i5 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  i7 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def h9 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List f7
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=e0 d a
  i7 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  h9 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def B1 (i m60 e:ℕ) (f sz ls pz:ℕ) (ws:List J) (a:J) (h:ℕ) (r j:List J):List f7 :=
 let tt:=xor i a.tt
 if !y2 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !beq (land pz0 e) e then [] else
 if !r3 i tt ws then [] else
 let zlo:=xor m60 a.lo
 let zhi:=xor m60 a.hi
 let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (b5 false j)) a.a0
 (if ble sz f&&beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if ble (Nat.succ sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def t1 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List f7
 | [],_,_=>[]
 | a::post,j,e =>
  B1 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  t1 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def r4 (h m60 f nk:ℕ) (p:Bool×f7):List (Bool×f7) :=
 let sz:=f6 p.2.ws
 let e:=Nat.succ nk
 if !p.1||beq sz (Nat.succ e) then
  if beq (b5 false p.2.ws) m60 then
   (h9 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (h9 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (t1 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j6 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma j7 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J) (f:f7->Bool) :
  (y1 m60 chkT chkS ls pz c).any f =
   if chkT then (beq (b5 false c) m60&&f ⟨ls,pz,c⟩)
   else if chkS then (p9 m60 c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold y1;cases chkT <;> cases chkS <;> cases beq (b5 false c) m60 <;> cases p9 m60 c <;> simp
lemma H3 (nw a b:J) (f h e:List J) :
  b5 false (nw::a::b::g1 f h e) =
   lor (a9 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g1,l5,l9,x3,P6,e0,d4,g9];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (b5 false f).testBit r <;> cases (b5 false h).testBit r <;> cases (b5 false e).testBit r <;> rfl
lemma x0 (nw a:J) (f h e:List J) :
  b5 false (nw::a::g1 f h e) =
   lor (lor (lor (lor (a9 f) (a9 h)) (a9 e)) nw.s0) a.s0:=by
 simp only [g1,l5,l9,x3,P6,e0,d4,g9];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (b5 false f).testBit r <;> cases (b5 false h).testBit r <;> cases (b5 false e).testBit r <;> rfl
theorem Rl (p m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (n o i:List J) :
  (Bool.rec (motive:=fun _=>Bool) false
   (D3 m60 f (shiftRight f 5) pz m ws a b pm0 (a9 i) n o (q0 i) (land a.tt b.tt))
   (h7 ls a.tt b.tt (land a.tt b.tt))) =
  (i5 p m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g1 n o i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold D3 g4 i5 g1;simp only [a6,d4,i9,O9,l5,j7,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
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
     cases j1 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j6,j7]
       cases beq (lor (lor pm0 (b5 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
theorem Rs (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (o p i:List J) :
  (Bool.rec (motive:=fun _=>Bool) false
   (D6 m m60 f (shiftRight f 5) pz n ws a b pm0 (a9 i) o p (q0 i) (lor a.tt b.tt))
   (h7 ls a.tt b.tt (lor a.tt b.tt))) =
  (i5 m m60 f false e (Nat.succ e) ls pz ws a b a.s0 b.s0 pm0 (g1 o p i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold D6 g5 i5 g1;simp only [a6,d4,i9,O9,l5,j7,aj,ac,↓reduceIte];have l:ble (Nat.sub (Nat.succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 <= e;omega)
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
     cases j2 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,List.any_nil,Bool.or_false,j6,j7]
       cases beq (lor (lor pm0 (b5 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
theorem H9 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem i pre0,
   D7 k m60 e (shiftRight e 5) ls pz h ws (q0 rem) i pre0 =
    (h9 k m60 e false f (Nat.succ f) ls pz ws rem i pre0).any (fun s=>h s.ls s.pz s.ws):=by
 have m:∀ a i rem l pm0,
   l7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 j ih2 l pm0 =>
     c4 (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (D3 m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h7 ls a.tt b.tt tt))
     (c4 (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) false (D6 k m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h7 ls a.tt b.tt tt))
      (ih2 (b::l) (lor pm0 b.s0))))
    (q0 rem) l pm0 =
   (i7 k m60 e false f (Nat.succ f) ls pz ws a a.s0 i rem l pm0).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i rem;induction rem with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro l pm0
   change c4 (d9 (land a.tt b.tt) fun tt=>Bool.rec false (D3 m60 e (shiftRight e 5) pz h ws a b pm0 (a9 j) i l (q0 j) tt) (h7 ls a.tt b.tt tt))
    (c4 (d9 (lor a.tt b.tt) fun tt=>Bool.rec false (D6 k m60 e (shiftRight e 5) pz h ws a b pm0 (a9 j) i l (q0 j) tt) (h7 ls a.tt b.tt tt))
     _)=_
   rw [d0,d0,ih];simp only [i7,e0,ao];rw [Bool.or_assoc];congr 1
   . rw [a6];simpa only [g1,append_assoc] using Rl k m60 e f ls pz h ws a b pm0 i l j
   . congr 1;rw [a6];simpa only [g1,append_assoc] using Rs k m60 e f ls pz h ws a b pm0 i l j
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro i pre0
  conv_lhs=>unfold D7
  change c4 _ (D7 k m60 e (shiftRight e 5) ls pz h ws (q0 n) (a::i) (lor pre0 a.s0))=_;rw [d0,ih];simp only [h9,e0,ao];congr 1;exact m a i n [] pre0
theorem Aw (j m60 e f sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) :
  ∀ rem k pre0,
   I5 j m60 e (shiftRight e 5) f sz ls pz m ws (q0 rem) k pre0 =
    (h9 j m60 e false f sz ls pz ws rem k pre0).any (fun s=>m s.ls s.pz s.ws):=by
 have q:ble (Nat.sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1 <= f;omega);have p:ble sz f=true:=Nat.ble_eq.mpr r
 have o:∀ (i:Bool) (a b:J) (pm0:ℕ) (k l h:List J),
   (Bool.rec (motive:=fun _=>Bool) false
    (d9 (Nat.sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     Bool.rec (motive:=fun _=>Bool) false
      (d9 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       d9 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        B2 j m60 e (shiftRight e 5) f sz pz m ws i a b pm0 (a9 h) k l (q0 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (h7 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (i5 j m60 e false f sz ls pz ws a b a.s0 b.s0 pm0 (g1 k l h) h i).any (fun s=>m s.ls s.pz s.ws):=by
  intro i a b pm0 k l h;unfold B2 g4 g5 i5 g1
  simp only [a6,d4,i9,d0,O9,l5,q,p,
   aj,ai,ah,ak,al,an]
  cases i <;> simp only [↓reduceIte,ac]
  . cases h7 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j1 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j6,j7,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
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
        cases j2 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j6,j7,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro k pre0
  conv_lhs=>unfold I5
  change c4 _ (I5 j m60 e (shiftRight e 5) f sz ls pz m ws (q0 n) (a::k) (lor pre0 a.s0))=_;rw [d0,ih];simp only [h9,e0,ao];congr 1;clear ih
  have t:∀ rem2 l pm0,
    l7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 l pm0 =>
      c4
       (d9 (land a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d9 (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d9 (land a.lo b.lo) fun zlo=>d9 (land a.hi b.hi) fun zhi =>
            B2 j m60 e (shiftRight e 5) f sz pz m ws false a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (c4
       (d9 (lor a.tt b.tt) fun tt =>
        Bool.rec (motive:=fun _=>Bool) false
         (d9 (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          Bool.rec (motive:=fun _=>Bool) false
           (d9 (lor a.lo b.lo) fun zlo=>d9 (lor a.hi b.hi) fun zhi =>
            B2 j m60 e (shiftRight e 5) f sz pz m ws true a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::l) (lor pm0 b.s0))))
     (q0 rem2) l pm0 =
    (i7 j m60 e false f sz ls pz ws a a.s0 k rem2 l pm0).any (fun s=>m s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro l pm0;change c4 (d9 (land a.tt b.tt) _) (c4 (d9 (lor a.tt b.tt) _) _)=_;rw [d0,d0,ih2];simp only [i7,e0,ao,append_assoc];congr 1
    . rw [a6];have hF:=o false a b pm0 k l h;simp only [ac,↓reduceIte,g1,append_assoc] at hF;exact hF
    . congr 1;rw [a6];have hT:=o true a b pm0 k l h;simp only [ac,↓reduceIte,g1,append_assoc] at hT;exact hT
  exact t n [] pre0
theorem P9 (j m60 e k f sz ls pz:ℕ) (allowKeep:Bool)
  (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) (t:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem i,
   z4 j m60 e k ls pz allowKeep l ws rem i=true ->
    (t1 j m60 e f sz ls pz ws rem i (a9 i)).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have o:ble sz f=true:=Nat.ble_eq.mpr r;intro rem;induction rem with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro i h;change c4 _ (z4 j m60 e k ls pz allowKeep l ws m (a::i))=true at h;rw [d0,ad] at h;simp only [t1,ao,ad];rcases h with h1 | h2
  . left;unfold B1;simp only [a6,d4,i9,d0,l5] at h1
    by_cases hw:beq (lor k a.s1) m60=true
    . simp only [hw,↓reduceIte,a6,d4] at h1
      by_cases hp:y2 ls a.tt (xor j a.tt)=true
      . simp only [hp,↓reduceIte,a6,d4] at h1
        by_cases hg:beq (land (Nat.sub pz a.c) e) e=true
        . simp only [hg,↓reduceIte,a6,d4] at h1
          by_cases hf:r3 j (xor j a.tt) ws=true
          . simp only [hf,↓reduceIte,a6,d4,i9,d0,l5,ad] at h1
            simp only [hp,hg,hf,ag,ac,↓reduceIte,ao,
             j6,List.any_cons,List.any_nil,Bool.or_false,o,ai,
             <- t,l5,ad]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (b5 false i) (b5 false m)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact ae.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:allowKeep=true
              . simp only [ha,↓reduceIte,a6,d4] at hk
                by_cases n:beq (land (Nat.sub (Nat.sub pz a.c) a.c) e) e=true
                . simp only [n,↓reduceIte,a6,d4] at hk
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
    have q:a9 (a::i)=lor (a9 i) a.s0:=by
     change a.s0|||a9 i=a9 i|||a.s0;exact Nat.or_comm _ _
    rw [<- q];exact ih (a::i) h2
noncomputable abbrev M8 (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d6->ℕ->Bool) (a:J) (i:List J) (l:d6) (e:List J) (pm1 pm0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c4 (d9 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt)
   (c4 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev X5 (ls:ℕ) (j h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d6->ℕ->Bool) (a:J) (i:List J) (l:d6) (e:List J) (pm1 pm0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c4 (Bool.rec (motive:=fun _=>Bool)
    (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
    (c4 (d9 (land a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (d9 (lor a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt))
    (beq b.tt ls)) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev X4 (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d6->ℕ->Bool) (a:J) (i:List J) (l:d6) (e:List J) (pm1 pm0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c4 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
    (d9 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt) (beq b.tt ls))
   (c4 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev S9 (ls:ℕ) (h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d6->ℕ->Bool) (a:J) (i:List J) (l:d6) (e:List J) (pm1 pm0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c4 (d9 (lor a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
   (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev S8 (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d6->ℕ->Bool) (a:J) (i:List J) (l:d6) (e:List J) (pm1 pm0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   c4 (Bool.rec (motive:=fun _=>Bool) (d9 (land a.tt b.tt) fun tt=>Bool.rec (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
   (c4 (d9 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Ln (f i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d6->ℕ->Bool) (l:d6) (e:List J) (pre1 pre0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih e pre1 pre0=>c4 (M8 f i a e h [] pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0))) l e pre1 pre0
noncomputable abbrev Lo (ls:ℕ) (e i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d6->ℕ->Bool) (l:d6) (f:List J) (pre1 pre0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih f pre1 pre0 =>
   c4 (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (X4 ls e i a f h [] pre1 pre0) (X5 ls e i a f h [] pre1 pre0) (ble a.tt ls))
    (M8 e i a f h [] pre1 pre0) (beq a.tt ls)) (ih (a::f) (lor pre1 a.s1) (lor pre0 a.s0))) l f pre1 pre0
noncomputable abbrev Lp (ls:ℕ) (i h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d6->ℕ->Bool) (l:d6) (f:List J) (pre1 pre0:ℕ):Bool :=
 d6.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ e ih f pre1 pre0 =>
   c4 (Bool.rec (motive:=fun _=>Bool) (S8 ls i h a2 f e [] pre1 pre0) (S9 ls h a2 f e [] pre1 pre0) (ble a2.tt ls))
   (ih (a2::f) (lor pre1 a2.s1) (lor pre0 a2.s0))) l f pre1 pre0
theorem P8 (z m60 p l sz ls pz:ℕ) (t:ℕ->ℕ->List J->Bool) (ws:List J)
  (q v:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d6->ℕ->Bool)
  (z2:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (a7 e) (a7 f)) (a7 i) (lor (a9 e) (a9 f)) (a9 i) e f (e2 i) (land a.tt b.tt)=true ->
   (i5 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g1 e f i) i false).any (fun s=>t s.ls s.pz s.ws)=true)
  (zg:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true ->
   v a b (lor (a7 e) (a7 f)) (a7 i) (lor (a9 e) (a9 f)) (a9 i) e f (e2 i) (lor a.tt b.tt)=true ->
   (i5 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g1 e f i) i true).any (fun s=>t s.ls s.pz s.ws)=true) :
  z3 ls q v (e2 ws)=true ->
   (h9 z m60 p true l sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have n:∀ (x:J) (xs:List J),lor (a7 xs) x.s1=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s1=x.s1|||a7 xs;exact Nat.or_comm _ _
 have u:∀ (x:J) (xs:List J),lor (a9 xs) x.s0=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s0=x.s0|||a9 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a7 e) (a7 f)) b.s1=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s1=a7 e|||(b.s1|||a7 f);rw [Nat.or_assoc,Nat.or_comm (a7 f) b.s1]
 have r:∀ (e f:List J) (b:J),lor (lor (a9 e) (a9 f)) b.s0=lor (a9 e) (a9 (b::f)):=fun e f b=>by
  change (a9 e|||a9 f)|||b.s0=a9 e|||(b.s0|||a9 f);rw [Nat.or_assoc,Nat.or_comm (a9 f) b.s0]
 have j:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zs;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt zs);rw [this] at h;cases h
 unfold z3;dsimp only
 have ze:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (ls=0\/a.tt=ls) ->
   M8 q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (a9 e) (a9 f))=true ->
   (i7 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zm h
   change c4 (d9 (land a.tt b.tt) fun tt=>q a b (lor (a7 e) (a7 f)) (a7 i) (lor (a9 e) (a9 f)) (a9 i) e f (e2 i) tt)
    (c4 (d9 (lor a.tt b.tt) fun tt=>v a b (lor (a7 e) (a7 f)) (a7 i) (lor (a9 e) (a9 f)) (a9 i) e f (e2 i) tt) _)=true at h
   rw [d0,d0,a6,a6,ad,ad] at h;simp only [i7,e0,d4,ao,ad];rcases h with h1 | h2 | h3
   . left;left;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zg a b e f i m (m5 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using m) zm h3
 have zt:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   X5 ls q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (a9 e) (a9 f))=true ->
   (i7 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change c4 _ _=true at h;rw [d0,ad] at h;simp only [i7,e0,d4,ao,ad];rcases h with h1 | h2
   . simp only [d0,a6,d4] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a6,ad] at h1;have zq:b.tt=ls:=Nat.beq_eq.mp zb;rcases h1 with ha1 | ho1
       . left;left;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ha1
       . left;right;exact zg a b e f i m (m5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zq)))) ho1
     . simp only [zb,ac,↓reduceIte,a6,d4] at h1
       cases o:ble (lor a.tt b.tt) ls
       . simp only [o,ac,↓reduceIte,a6,d4] at h1;left;right;exact zg a b e f i m (m5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
       . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using m) h2
 have zu:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   X4 ls q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (a9 e) (a9 f))=true ->
   (i7 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change c4 _ (c4 _ _)=true at h;rw [d0,d0,ad,ad] at h;simp only [i7,e0,d4,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d0,a6,d4] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a6] at h1;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp zb))))) h1
     . simp only [zb,ac,↓reduceIte,a6,d4] at h1
       cases zj:ble b.tt ls
       . simp only [zj,ac,↓reduceIte] at h1
         cases zc:ble (land a.tt b.tt) ls
         . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
         . simp only [zc,↓reduceIte] at h1;cases h1
       . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a6] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (P4 a.tt b.tt);exact zg a b e f i m (m5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using m) zi h3
 have zo:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   S9 ls v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (a9 e) (a9 f))=true ->
   (i7 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change c4 _ _=true at h;rw [d0,ad] at h;simp only [i7,e0,d4,ao,ad];rcases h with h1 | h2
   . simp only [d0,a6,d4] at h1
     cases o:ble (lor a.tt b.tt) ls
     . simp only [o,ac,↓reduceIte,a6,d4] at h1;left;right;exact zg a b e f i m (m5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ o))))) h1
     . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using m) h2
 have zp:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   S8 ls q v a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (a9 e) (a9 f))=true ->
   (i7 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change c4 _ (c4 _ _)=true at h;rw [d0,d0,ad,ad] at h;simp only [i7,e0,d4,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d0,a6,d4] at h1
     cases zj:ble b.tt ls
     . simp only [zj,ac,↓reduceIte,a6,d4] at h1
       cases zc:ble (land a.tt b.tt) ls
       . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (j _ _ zc))))) h1
       . simp only [zc,↓reduceIte] at h1;cases h1
     . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a6] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (P4 a.tt b.tt);exact zg a b e f i m (m5 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using m) zi h3
 have zf:∀ rem e,
   ws=e.reverse++rem ->
   ls=0 ->
   Ln q v (e2 rem) e (a7 e) (a9 e)=true ->
   (h9 z m60 p true l sz ls pz ws rem e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a z0 ih =>
   intro e m zm h;change c4 _ _=true at h;rw [d0,ad] at h;simp only [h9,e0,d4,ao,ad];rcases h with h1 | h2
   . left;have za:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zl:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     rw [za,zl] at h1;rw [za];exact ze a e z0 [] (by simpa using m) (Or.inl zm) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [reverse_cons,append_assoc] using m) zm h2
 have zk:∀ rem e,
   ws=e.reverse++rem ->
   Lo ls q v (e2 rem) e (a7 e) (a9 e)=true ->
   (h9 z m60 p true l sz ls pz ws rem e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a z0 ih =>
   intro e m h;change c4 _ _=true at h;rw [d0,ad] at h;simp only [h9,e0,d4,ao,ad];rcases h with h1 | h2
   . left;have za:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zl:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d4] at h1
     by_cases zd:beq a.tt ls=true
     . simp only [zd,↓reduceIte] at h1;exact ze a e z0 [] (by simpa using m) (Or.inr (Nat.beq_eq.mp zd)) h1
     . simp only [zd,ac,↓reduceIte] at h1;rw [d4] at h1
       cases o:ble a.tt ls
       . simp only [o,ac,↓reduceIte] at h1;exact zu a e z0 [] (by simpa using m) (j _ _ o) h1
       . simp only [o,↓reduceIte] at h1;exact zt a e z0 [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [reverse_cons,append_assoc] using m) h2
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   Lp ls q v (e2 rem) e (a7 e) (a9 e)=true ->
   (h9 z m60 p true l sz ls pz ws rem e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a2 zh ih =>
   intro e m h;change c4 _ _=true at h;rw [d0,ad] at h;simp only [h9,e0,d4,ao,ad];rcases h with h1 | h2
   . left;have za:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zl:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d4] at h1
     cases o:ble a2.tt ls
     . simp only [o,ac,↓reduceIte] at h1;exact zp a2 e zh [] (by simpa using m) (j _ _ o) h1
     . simp only [o,↓reduceIte] at h1;exact zo a2 e zh [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a2::e) (by simpa [reverse_cons,append_assoc] using m) h2
 intro h;rw [d4] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zf ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,ac,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z0 =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [d4] at h
    by_cases zd:beq a.tt ls=true
    . simp only [zd,↓reduceIte] at h;rw [d0,ad] at h;simp only [h9,e0,d4,ao,ad];rcases h with h1 | h2
      . left;exact ze a [] z0 [] rfl (Or.inr (Nat.beq_eq.mp zd)) h1
      . right;have zv:a7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zw:a9 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zr:lor 0 a.s1=a7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zv,<- zw] at h2;rw [zr];exact zn z0 [a] rfl h2
    . simp only [zd,ac,↓reduceIte] at h;exact zk (a::z0) [] rfl h
theorem O4 (z1 m60 q m sz ls pz:ℕ) (v:ℕ->ℕ->List J->Bool) (ws:List J)
  (zz:(ws.map J.tt).Nodup)
  (r z0:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d6->ℕ->Bool)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (i5 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g1 e f i) i false).any (fun s=>v s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true /\
   r a b (lor (a7 e) (a7 f)) (a7 i) (lor (a9 e) (a9 f)) (a9 i) e f (e2 i) (land a.tt b.tt)=true)
  (zs:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (i5 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a7 e) (a7 f)) (g1 e f i) i true).any (fun s=>v s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z0 a b (lor (a7 e) (a7 f)) (a7 i) (lor (a9 e) (a9 f)) (a9 i) e f (e2 i) (lor a.tt b.tt)=true) :
  (h9 z1 m60 q true m sz ls pz ws ws [] 0).any (fun s=>v s.ls s.pz s.ws)=true ->
   z3 ls r z0 (e2 ws)=true:=by
 have o:∀ (x:J) (xs:List J),lor (a7 xs) x.s1=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s1=x.s1|||a7 xs;exact Nat.or_comm _ _
 have z:∀ (x:J) (xs:List J),lor (a9 xs) x.s0=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s0=x.s0|||a9 xs;exact Nat.or_comm _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a7 e) (a7 f)) b.s1=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s1=a7 e|||(b.s1|||a7 f);rw [Nat.or_assoc,Nat.or_comm (a7 f) b.s1]
 have t:∀ (e f:List J) (b:J),lor (lor (a9 e) (a9 f)) b.s0=lor (a9 e) (a9 (b::f)):=fun e f b=>by
  change (a9 e|||a9 f)|||b.s0=a9 e|||(b.s0|||a9 f);rw [Nat.or_assoc,Nat.or_comm (a9 f) b.s0]
 have j:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold z3;dsimp only
 have zm:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (i7 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   M8 r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (a9 e) (a9 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;simp only [i7,e0,d4,ao,ad] at h
   change c4 (d9 (land a.tt b.tt) fun tt=>r a b (lor (a7 e) (a7 f)) (a7 i) (lor (a9 e) (a9 f)) (a9 i) e f (e2 i) tt)
    (c4 (d9 (lor a.tt b.tt) fun tt=>z0 a b (lor (a7 e) (a7 f)) (a7 i) (lor (a9 e) (a9 f)) (a9 i) e f (e2 i) tt) _)=true
   rw [d0,d0,a6,a6,ad,ad];rcases h with (h1 | h2) | h3
   . left;exact (zh a b e f i n h1).2
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using n) h3
 have qg:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls ->
   (i7 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   X5 ls r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (a9 e) (a9 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg h;simp only [i7,e0,d4,ao,ad] at h;change c4 _ _=true;rw [d0,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d0,a6,d4];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m5 _ _ _ _).mp z2;have zo:land a.tt b.tt <= ls:=le_trans (P1 a.tt b.tt) zg;have qf:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact h | omega
     simp only [Nat.beq_eq.mpr qf,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
   . left;simp only [d0,a6,d4];have ⟨z2,zb⟩:=zs a b e f i n h2
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m5 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       simp only [zk,j _ _ zd,↓reduceIte,ac,ad,a6,d4,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using n) l p zg h3
 have qh:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls ->
   (i7 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   X4 ls r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (a9 e) (a9 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p h;simp only [i7,e0,d4,ao,ad] at h;change c4 _ (c4 _ _)=true;rw [d0,d0,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d0,a6,d4];have ⟨z2,zb⟩:=zh a b e f i n h1
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a6,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (Nat.beq_eq.mpr he);have hpor':=(m5 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       have zp:ls < b.tt:=lt_of_lt_of_le zd (Ak a.tt b.tt);simp only [zk,j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a6,d4,zb,true_or,or_true]
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using n) l p h3
 have zw:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls->(∀ b ∈ rem,b.tt≠ls) ->
   (i7 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   S9 ls z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (a9 e) (a9 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg zf h;have za:b.tt≠ls:=zf b (by simp);simp only [i7,e0,d4,ao,ad] at h;change c4 _ _=true;rw [d0,ad];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(m5 _ _ _ _).mp (zh a b e f i n h1).1;have zo:land a.tt b.tt <= ls:=le_trans (P1 a.tt b.tt) zg;rcases hpor' with h | h | h | h <;> first | exact l h | exact p h | exact za h | omega
   . left;simp only [d0,a6,d4];have ⟨z2,zb⟩:=zs a b e f i n h2;have hpor':=(m5 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     simp only [j _ _ zd,↓reduceIte,ac,ad,a6,d4,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using n) l p zg (fun x hx=>zf x (by simp [hx])) h3
 have zx:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->(∀ b ∈ rem,b.tt≠ls) ->
   (i7 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a7 e) (a7 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   S8 ls r z0 a e (e2 rem) f (lor (a7 e) (a7 f)) (lor (a9 e) (a9 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zf h;have za:b.tt≠ls:=zf b (by simp);simp only [i7,e0,d4,ao,ad] at h;change c4 _ (c4 _ _)=true;rw [d0,d0,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d0,a6,d4];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m5 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     have zp:ls < b.tt:=lt_of_lt_of_le zd (Ak a.tt b.tt);simp only [j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a6,d4,zb,true_or,or_true]
   . right;left;simpa only [a6] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [reverse_cons,append_assoc] using n) l p (fun x hx=>zf x (by simp [hx])) h3
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   (h9 z1 m60 q true m sz ls pz ws rem e (a7 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Ln r z0 (e2 rem) e (a7 e) (a9 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a u ih =>
   intro e n h;simp only [h9,e0,d4,ao,ad] at h;change c4 _ _=true;rw [d0,ad];rcases h with h1 | h2
   . left;have zi:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zt:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     rw [zi] at h1;rw [zi,zt];exact zm a e u [] (by simpa using n) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [reverse_cons,append_assoc] using n) h2
 have zr:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0 ->
   (h9 z1 m60 q true m sz ls pz ws rem e (a7 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Lo ls r z0 (e2 rem) e (a7 e) (a9 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a u ih =>
   intro e n l h;simp only [h9,e0,d4,ao,ad] at h;change c4 _ _=true;rw [d0,ad];rcases h with h1 | h2
   . left;have zi:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zt:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     rw [zi] at h1;rw [zi,zt];rw [d4]
     by_cases zl:beq a.tt ls=true
     . simp only [zl,↓reduceIte];exact zm a e u [] (by simpa using n) h1
     . simp only [zl,ac,↓reduceIte];have p:a.tt≠ls:=fun he=>zl (Nat.beq_eq.mpr he)
       cases zc:ble a.tt ls
       . simp only [zc,ac,↓reduceIte];exact qh a e u [] (by simpa using n) l p h1
       . simp only [zc,↓reduceIte];exact qg a e u [] (by simpa using n) l p (Nat.ble_eq.mp zc) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [reverse_cons,append_assoc] using n) l h2
 have zu:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0->(∀ x ∈ rem,x.tt≠ls) ->
   (h9 z1 m60 q true m sz ls pz ws rem e (a7 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Lp ls r z0 (e2 rem) e (a7 e) (a9 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zj ih =>
   intro e n l zf h;have zq:a2.tt≠ls:=zf a2 (by simp);have ze:∀ x ∈ zj,x.tt≠ls:=fun x hx=>zf x (by simp [hx]);simp only [h9,e0,d4,ao,ad] at h;change c4 _ _=true;rw [d0,ad];rcases h with h1 | h2
   . left;have zi:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have zt:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     rw [zi] at h1;rw [zi,zt]
     cases zc:ble a2.tt ls
     . simp only [zc,ac,↓reduceIte];exact zx a2 e zj [] (by simpa using n) l zq ze h1
     . simp only [zc,↓reduceIte];exact zw a2 e zj [] (by simpa using n) l zq (Nat.ble_eq.mp zc) ze h1
   . right;rw [o] at h2;rw [o,z];exact ih (a2::e) (by simpa [reverse_cons,append_assoc] using n) l ze h2
 intro h;rw [d4]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zn ws [] rfl h
 . simp only [h0,ac,↓reduceIte];have l:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a u =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [d4]
    by_cases zl:beq a.tt ls=true
    . simp only [zl,↓reduceIte];rw [d0,ad];simp only [h9,e0,d4,ao,ad] at h;rcases h with h1 | h2
      . left;exact zm a [] u [] rfl h1
      . right;have qi:a7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have qj:a9 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zy:lor 0 a.s1=a7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zv:a.tt ∉ u.map J.tt:=(List.nodup_cons.mp zz).1
        have ze:∀ x ∈ u,x.tt≠ls:=fun x hx he =>
         zv (List.mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp zl).symm⟩)
        rw [zy] at h2;rw [<- qi,<- qj];exact zu u [a] rfl l ze h2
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
noncomputable abbrev x6 (o m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j k h:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (lor (lor (a7 j) (a7 k)) (a7 h)) fun l =>
    d9 (lor l zs1) fun n =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     c4 (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 k (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pz0 (nw::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 k (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 o tt ws) f)) (beq n m60))
     (c4 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 k (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pza (nw::a::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 k (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 o tt ws) f)) (A8 m60 zs0 zs1 za0 a j k (e2 h))) (u6 m60 l zs0 za0 a.s0 a.a0)) (beq (land pza e) e)) (beq (lor n a.s1) m60))
     (c4 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 k (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pzb (nw::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 k (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 o tt ws) f)) (A8 m60 zs0 zs1 za0 b j k (e2 h))) (u6 m60 l zs0 za0 b.s0 b.a0)) (beq (land pzb e) e)) (beq (lor n b.s1) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 k (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pzab (nw::a::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 k (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pzab (nw::a::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 o tt ws) f)) (beq (land pzab e) e)) (beq (lor (a9 ws) zs0) m60)) (beq (lor (a9 ws) zs1) m60)))))
   (beq (land pz0 e) e)
noncomputable abbrev x5 (n m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j l h:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (land zlo zs1) fun zs0 =>
    d9 (lor (lor (lor (a9 j) (a9 l)) (a9 h)) zs0) fun base0 =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     c4 (d9 (lor (lor (a7 j) (a7 l)) (a7 h)) fun k=>Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 l (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pz0 (nw::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 l (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pz0 (nw::r)) f) (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 n tt ws) f)) (I0 m60 zs0 zs1 za0 j l (e2 h))) (c4 (beq (lor k zs0) m60) (beq (lor k za0) m60))) (beq (lor k zs1) m60))
     (c4 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 l (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pza (nw::a::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 l (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pza (nw::a::r)) f) (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 n tt ws) f)) (beq (land pza e) e)) (beq (lor base0 a.s0) m60))
      (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 l (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pzb (nw::b::r)) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 l (e8 (e2 h)) fun m=>d5 j m fun r=>i tt pzb (nw::b::r)) f) (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 n tt ws) f)) (beq (land pzb e) e)) (beq (lor base0 b.s0) m60))))
   (beq (land pz0 e) e)
noncomputable abbrev x7 (p m60 e l sz pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (n o j:List J):Bool :=
 d9 (Nat.sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (d9 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    d9 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    d9 (xor zlo zhi) fun zs1 =>
    d9 (lor (lor (lor (a7 n) (a7 o)) (a7 j)) zs1) fun i =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->List J->Bool):Bool :=
      Bool.rec (motive:=fun _=>Bool) false (d9 (land zlo zs1) fun zs0=>d9 (xor zs1 zs0) fun za0=>Bool.rec (motive:=fun _=>Bool) (g4 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 o (e8 (e2 j)) fun m=>d5 n m fun r=>k nw r) (g5 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d5 o (e8 (e2 j)) fun m=>d5 n m fun r=>k nw r) f) (Bool.rec (motive:=fun _=>Bool) (j1 tt ws) (j2 p tt ws) f)
     c4 (Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (beq i m60))
     (c4 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 a.c) fun pza=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e)) (beq (lor i a.s1) m60))
     (c4 (Bool.rec (motive:=fun _=>Bool) false (d9 (Nat.sub pz0 b.c) fun pzb=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e)) (beq (lor i b.s1) m60))
      (d9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab=>Bool.rec (motive:=fun _=>Bool) false (mkC fun nw r=>Bool.rec (motive:=fun _=>Bool) (h tt pzab (nw::a::b::r)) (Bool.rec (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (p9 m60 (nw::a::b::r))) (beq (Nat.succ (Nat.succ sz)) l)) (beq (land pzab e) e)))))
   (beq (land pz0 e) e)
theorem Tm (o m60 f e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (zc:Nat.succ sz=e) :
  E7 o m60 f (shiftRight f 5) (a9 ws) ls pz m ws (e2 ws)=true ->
   (h9 o m60 f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have x:ble sz e=true:=Nat.ble_eq.mpr (by omega);have v:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z1:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have z0:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zc;have z:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have t:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   x6 o m60 f pz m ws n a b j k i=true ->
   (i5 o m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a7 j) (a7 k)) (g1 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i q l h
  cases n <;> (
   simp only [x6,ac,↓reduceIte] at l h;rw [a6] at h;obtain ⟨zd,h⟩:=f4 h;rw [a6,a6,a6,a6,a6,d0,d0,d0,ad,ad,ad] at h;unfold i5
   simp only [ac,↓reduceIte,l,zd,ag,y,x,v,z1,z0,z,
    ah,ai,aj,ak,al,an,
    j9,ao,j6,j7,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f4 h1;obtain ⟨hf,h1⟩:=f4 h1;simp only [j9] at hb;rw [a6,a6] at h1
     (first | unfold g4 at h1 | unfold g5 at h1)
     simp only [a6,i9,i3] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j6,j7,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f4 h2;simp only [j9] at hb;rw [a6] at h2;obtain ⟨zb,h2⟩:=f4 h2;rw [a6,a6] at h2;obtain ⟨r,h2⟩:=f4 h2;simp only [j9] at r;obtain ⟨p,h2⟩:=f4 h2;obtain ⟨hf,h2⟩:=f4 h2
     (first | unfold g4 at h2 | unfold g5 at h2);simp only [a6,i9,i3] at h2
     simp only [hf,ag,ac,↓reduceIte,ao,j6,j7,ad]
     first
     | (have hd:=w8 m60 (f1 f false a b) a j k (e2 i);simp only [f1,ac,↓reduceIte,i3] at hd;rw [hd] at p)
     | (have hd:=w8 m60 (f1 f true a b) a j k (e2 i);simp only [f1,ac,↓reduceIte,i3] at hd;rw [hd] at p)
     left;left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨zb,hb⟩,r⟩,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f4 h3;simp only [j9] at hb;rw [a6] at h3;obtain ⟨za,h3⟩:=f4 h3;rw [a6,a6] at h3;obtain ⟨r,h3⟩:=f4 h3;simp only [j9] at r;obtain ⟨p,h3⟩:=f4 h3;obtain ⟨hf,h3⟩:=f4 h3
     (first | unfold g4 at h3 | unfold g5 at h3);simp only [a6,i9,i3] at h3
     simp only [hf,ag,ac,↓reduceIte,ao,j6,j7,ad]
     first
     | (have hd:=w8 m60 (f1 f false a b) b j k (e2 i);simp only [f1,ac,↓reduceIte,i3] at hd;rw [hd] at p)
     | (have hd:=w8 m60 (f1 f true a b) b j k (e2 i);simp only [f1,ac,↓reduceIte,i3] at hd;rw [hd] at p)
     left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨za,hb⟩,r⟩,ae.mpr ⟨p,h3⟩⟩
   . obtain ⟨_,h4⟩:=f4 h4;rw [a6] at h4;obtain ⟨z2,h4⟩:=f4 h4;rw [a6] at h4;obtain ⟨u,h4⟩:=f4 h4;obtain ⟨hf,h4⟩:=f4 h4;rw [a6] at h4;(first | unfold g4 at h4 | unfold g5 at h4);simp only [a6,i9,i3] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j6,j7,ad]
     first
     | (have hc:=(H3 (f1 f false a b) a b j k i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     | (have hc:=(H3 (f1 f true a b) a b j k i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     right;exact ae.mpr ⟨u,ae.mpr ⟨z2,h4⟩⟩)
 unfold E7
 exact P8 o m60 f e sz ls pz m ws _ _
  (fun a b j k i q l h=>t false a b j k i q l (by simpa only [x6,a6,ac,↓reduceIte] using h))
  (fun a b j k i q l h=>t true a b j k i q l (by simpa only [x6,a6,↓reduceIte] using h))
theorem Tl (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) :
  E6 o m60 f (shiftRight f 5) ls pz m ws (e2 ws)=true ->
   (h9 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have x:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have v:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z0:beq e e=true:=Nat.beq_eq.mpr rfl;have z:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   x5 o m60 f pz m ws n a b j k i=true ->
   (i5 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a7 j) (a7 k)) (g1 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [x5,ac,↓reduceIte] at l h;rw [a6] at h;obtain ⟨za,h⟩:=f4 h;rw [a6,a6,a6,a6,a6,d0,d0,ad,ad] at h;unfold i5
   simp only [ac,↓reduceIte,l,za,ag,y,x,v,z0,z,
    ah,ai,aj,ak,al,an,
    j9,ao,List.any_nil,j6,j7,ad]
   rcases h with h1 | h2 | h3
   . rw [a6] at h1;obtain ⟨hb,h1⟩:=f4 h1;simp only [j9] at hb;rw [a6] at h1;obtain ⟨t,h1⟩:=f4 h1;simp only [j9] at t;obtain ⟨u,h1⟩:=f4 h1;obtain ⟨hf,h1⟩:=f4 h1
     (first | unfold g4 at h1 | unfold g5 at h1);simp only [a6,i9,i3] at h1
     simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j6,j7,ad,Bool.or_false]
     first
     | (have hd:=H6 m60 (f1 f false a b) j k (e2 i);simp only [f1,ac,↓reduceIte,i3] at hd;rw [hd] at u)
     | (have hd:=H6 m60 (f1 f true a b) j k (e2 i);simp only [f1,ac,↓reduceIte,i3] at hd;rw [hd] at u)
     rw [d0] at t;left;left;exact ae.mpr ⟨ae.mpr ⟨hb,t⟩,ae.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f4 h2;rw [a6] at h2;obtain ⟨z2,h2⟩:=f4 h2;obtain ⟨hf,h2⟩:=f4 h2;rw [a6] at h2;(first | unfold g4 at h2 | unfold g5 at h2);simp only [a6,i9,i3] at h2;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j6,j7,ad,Bool.or_false]
     first
     | (have hc:=(x0 (f1 f false a b) a j k i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x0 (f1 f true a b) a j k i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact ae.mpr ⟨z2,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f4 h3;rw [a6] at h3;obtain ⟨z1,h3⟩:=f4 h3;obtain ⟨hf,h3⟩:=f4 h3;rw [a6] at h3;(first | unfold g4 at h3 | unfold g5 at h3);simp only [a6,i9,i3] at h3;simp only [hf,ag,ac,↓reduceIte,ao,List.any_nil,j6,j7,ad,Bool.or_false]
     first
     | (have hc:=(x0 (f1 f false a b) b j k i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x0 (f1 f true a b) b j k i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [hc] at p)
     right;exact ae.mpr ⟨z1,ae.mpr ⟨p,h3⟩⟩)
 unfold E6
 exact P8 o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [x5,a6,ac,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [x5,a6,↓reduceIte] using h))
theorem Tn (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (hsz:Nat.succ sz < e) :
  E8 o m60 i (shiftRight i 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) m ws (e2 ws)=true ->
   (h9 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have u:ble sz e=true:=Nat.ble_eq.mpr (by omega);have t:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   x7 o m60 i e sz pz m ws n a b k l f=true ->
   (i5 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (a7 k) (a7 l)) (g1 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [x7,ac,↓reduceIte] at j h;rw [a6] at h;obtain ⟨z1,h⟩:=f4 h;rw [a6,a6,a6,a6,d0,d0,d0,ad,ad,ad] at h;unfold i5
   simp only [ac,↓reduceIte,j,z1,ag,v,u,t,y,x,
    ah,ai,aj,ak,al,an,
    j9,ao,j6,j7,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f4 h1;obtain ⟨hf,h1⟩:=f4 h1;simp only [j9] at hb;rw [a6,a6] at h1;(first | unfold g4 at h1 | unfold g5 at h1);simp only [a6,i9,i3] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j6,j7,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f4 h2;simp only [j9] at hb;rw [a6] at h2;obtain ⟨z0,h2⟩:=f4 h2;obtain ⟨hf,h2⟩:=f4 h2;rw [a6,a6] at h2;(first | unfold g4 at h2 | unfold g5 at h2);simp only [a6,i9,i3] at h2;simp only [hf,ag,ac,↓reduceIte,ao,j6,j7,ad];left;left;right;exact ae.mpr ⟨ae.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f4 h3;simp only [j9] at hb;rw [a6] at h3;obtain ⟨z,h3⟩:=f4 h3;obtain ⟨hf,h3⟩:=f4 h3;rw [a6,a6] at h3;(first | unfold g4 at h3 | unfold g5 at h3);simp only [a6,i9,i3] at h3;simp only [hf,ag,ac,↓reduceIte,ao,j6,j7,ad];left;right;exact ae.mpr ⟨ae.mpr ⟨z,hb⟩,h3⟩
   . rw [a6] at h4;obtain ⟨r,h4⟩:=f4 h4;obtain ⟨hf,h4⟩:=f4 h4;rw [a6,a6] at h4;(first | unfold g4 at h4 | unfold g5 at h4);simp only [a6,i9,i3] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j6,j7,ad];right;rw [af];refine ⟨r,?_⟩
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f4 h4;exact ae.mpr ⟨z2,h4⟩)
 unfold E8
 exact P8 o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [x7,a6,ac,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [x7,a6,↓reduceIte] using h))
theorem Tb (i target m m60 f k2:ℕ) (p:Bool×f7) :
  i6 i target m m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (r8 target p.2.ws||(r4 i m60 f (Nat.succ (Nat.succ k2)) p).any
    (fun q=>i6 i target m m60 f (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold i6 r4;simp only [s,ac,↓reduceIte,ah,ak,H8];unfold I8;simp only [a6,d0,J0,l5,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f4 e;obtain ⟨o,e⟩:=f4 e;simp only [o,↓reduceIte,List.any_map,Function.comp_def]
     cases n:beq (f6 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [n] at e
       have x:f6 p.2.ws <= Nat.succ (Nat.succ (Nat.succ k2)):=by
        have h1:=Nat.ble_eq.mp r
        have hne:f6 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at n;cases n
        omega
       rw [Aw i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f6 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [Nat.beq_eq.mp n];rw [H9 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i6 r4;simp only [s,↓reduceIte,ag,al,H8];unfold J1;simp only [a6,d0,J0,Bn,l5,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f4 e;have hle_all:f6 p.2.ws <= Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=Nat.ble_eq.mp r
     cases j:beq (f6 p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))
     . rw [j] at e;simp only [j,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad]
       have hneT:f6 p.2.ws≠Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at j;cases j
       cases l:beq (f6 p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2)))
       . rw [l] at e
         have hne0:f6 p.2.ws≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at l;cases l
         cases k:beq (Nat.succ (f6 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2)))
         . rw [k] at e;rw [ad] at e
           have hne1:Nat.succ (f6 p.2.ws)≠Nat.succ (Nat.succ (Nat.succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at k;cases k
           have v:Nat.succ (f6 p.2.ws) < Nat.succ (Nat.succ (Nat.succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Tn i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f6 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact P9 i m60 f (b5 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f6 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [ad] at e;have t:Nat.succ (f6 p.2.ws)=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp k;rcases e with hb | hu
           . left;exact Tm i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) (f6 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [l5] using hb)
           . right;exact P9 i m60 f (b5 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f6 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [ad] at e;have u:f6 p.2.ws=Nat.succ (Nat.succ (Nat.succ k2)):=Nat.beq_eq.mp l;rcases e with hb | hu
         . left;rw [u];exact Tl i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (Nat.succ (f6 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))):=by
            cases y:ble (Nat.succ (f6 p.2.ws)) (Nat.succ (Nat.succ (Nat.succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp y;omega
           exact P9 i m60 f (b5 false p.2.ws) (Nat.succ (Nat.succ (Nat.succ k2))) (f6 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=f4 e;simp only [j,o,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp j];rw [H9 i m60 f (Nat.succ (Nat.succ (Nat.succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem Ql (f target i m60 e k2:ℕ) (ps:List (Bool×f7))
  (k:ps.all (fun p=>!r8 target p.2.ws)=true)
  (j:(ps.flatMap (r4 f m60 e (Nat.succ (Nat.succ k2)))).all
   (fun q=>!i6 f target i m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i6 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [all_eq_true] at k j ⊢;intro p hp;have hg:r8 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:i6 f target i m60 e (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Tb f target i m60 e k2 p h;rw [hg,al,any_eq_true] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (r4 f m60 e (Nat.succ (Nat.succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
theorem O2 (h target f m60 e k2:ℕ) (rs:List f7)
  (j:rs.all (fun s=>!r8 target s.ws)=true)
  (i:(rs.flatMap (fun s=>r4 h m60 e (Nat.succ (Nat.succ k2)) (true,s))).all
   (fun q=>!i6 h target f m60 e (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i6 h target f m60 e (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Ql h target f m60 e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def e7 (ws:List J):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def u5 (m60 e f k:ℕ) (l:List J):Bool :=
 !l.isEmpty&&ble l.length (k+1) &&
 beq (land (Nat.sub f (e7 l)) e) e &&
 beq (b5 (!beq l.length (k+1)) l) m60 &&
 (if beq l.length k then p9 m60 l else true)
end FastEval
section Soundness
def E1 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b4 x l <= 1/\(b4 x l=1->P l)
structure c9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q2 pairs w.tt
 hhi:w.hi=q1 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:E1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:E1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=l8 lanes.length^^^w.c
lemma p0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c9 M pairs lanes w) :
  E1 w.c lanes.length (fun l=>e9 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q9 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,p5];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=R0 i f;refine ⟨h1,fun he=>(r6 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma l3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c9 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,testBit_xor,p4,p3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c9 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,testBit_xor,p4,p3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma t5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c9 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,testBit_xor,ap,testBit_xor,p4,p3]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Sf {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c9 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply ar;intro r;simp only [aq,testBit_xor,ap]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Uh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:c9 M pairs lanes a) (hb:c9 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  c9 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l8 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Ud]
 . rw [ha.hhi,hb.hhi,Tu]
 . refine ⟨q9 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [p5];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=R0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q4];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r5 ha.hb.1,fun l hl=>?_⟩;rw [t6];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=I9 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q4,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Vc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:c9 M pairs lanes a) (hb:c9 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  c9 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l8 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [r0,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Va]
 . rw [ha.hhi,hb.hhi,Uj]
 . refine ⟨r5 ha.ha.1,fun l hl=>?_⟩;rw [t6];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=I9 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r0,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q9 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [p5];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=R0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r0];rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,x2 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,x2 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Ui {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:c9 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  c9 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ar;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [ap,testBit_xor] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Ue (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,Tv (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply ar;intro r;simp only [testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply ar;intro r;simp only [ap,testBit_xor,au,p4,p3]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply ar;intro r;simp only [testBit_xor]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [D5 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [D5 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Sq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z:∀ p ∈ lanes,p.1≠0)
  (ha:c9 M pairs lanes a) (hb:c9 M pairs lanes b)
  (m:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 <= b4 pz l)
  (u:∀ l < lanes.length,b4 pz l <= 62)
  (q:Bool) :
  (if q then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if q then a.a&&&b.a else a.a|||b.a)|||(if q then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),c9 M pairs lanes w->∀ l < lanes.length,¬(b4 w.a l=1/\b4 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z0:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z _ z0 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Az (Aq _) (p0 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Az (Aq _) (p0 hb).1;have v:a.c < 64^lanes.length:=(p0 ha).1;have hbc_lt:b.c < 64^lanes.length:=(p0 hb).1
 have j:=O1 lanes.length pz (a.c&&&b.c) m (r5 v) (fun l hl=>by
  rw [t6];have:=u l hl;have:=((p0 ha).2 l hl).1;have:=((p0 hb).2 l hl).1;have:=(I9 (by omega:b4 a.c l <= 1) (by omega:b4 b.c l <= 1)).1;omega)
 cases q <;> simp only [↓reduceIte,ac,i1,g9]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=q9 (r5 ha.ha.1) (r5 hb.ha.1);have k:zc < 64^lanes.length:=q9 (q9 ha.ha.1 hb.ha.1) (r5 ha.hb.1)
   have e:∀ l < lanes.length,b4 d l <= 1/\b4 d l+b4 (a.c&&&b.c) l=b4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Sh h1 h2 h3 h4 h5 h6
    have s:b4 a.nc l=1^^^(b4 a.a l|||b4 a.b l):=by
     rw [ha.hnc,ha.hc,I4,H2 _ _ hl,p5]
    have r:b4 b.nc l=1^^^(b4 b.a l|||b4 b.b l):=by
     rw [hb.hnc,hb.hc,I4,H2 _ _ hl,p5]
    have y:b4 a.c l=b4 a.a l|||b4 a.b l:=by rw [ha.hc,p5]
    have x:b4 b.c l=b4 b.a l|||b4 b.b l:=by rw [hb.hc,p5]
    simpa [d,zc,p5,t6,s,r,y,x] using t
   have i:=k6 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k6 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Aj lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b4 (pz - d) l=b4 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=q9 (r5 ha.hb.1) (r5 hb.hb.1);have k:zc < 64^lanes.length:=q9 (r5 ha.ha.1) (q9 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,b4 d l <= 1/\b4 d l+b4 (a.c&&&b.c) l=b4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=So h1 h2 h3 h4 h5 h6
    have s:b4 a.nc l=1^^^(b4 a.a l|||b4 a.b l):=by
     rw [ha.hnc,ha.hc,I4,H2 _ _ hl,p5]
    have r:b4 b.nc l=1^^^(b4 b.a l|||b4 b.b l):=by
     rw [hb.hnc,hb.hc,I4,H2 _ _ hl,p5]
    have y:b4 a.c l=b4 a.a l|||b4 a.b l:=by rw [ha.hc,p5]
    have x:b4 b.c l=b4 b.a l|||b4 b.b l:=by rw [hb.hc,p5]
    simpa [d,zc,p5,t6,s,r,y,x] using t
   have i:=k6 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k6 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Aj lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b4 (pz - d) l=b4 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Qn {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:c9 M pairs lanes a) (hb:c9 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b4 (a.c&&&b.c) l <= b4 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,ac,t6,p5]
 . exact Rc h1 h2 h3 h4
 . exact Rm h1 h2 h3 h4
lemma Tr (M p q a b z:ℕ) (hz:z ∈ e4 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e4,mem_filter,mem_insert,mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ug (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f0 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f0,mem_filter,mem_singleton] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma B3 (M p q a b z:ℕ) (hz:z ∈ e4 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e4,mem_filter,mem_insert,mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Ti (M p q a b z:ℕ) (hz:z ∈ e4 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e4,mem_filter,mem_insert,mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma A7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (i:∀ w ∈ ws,c9 M pairs lanes w)
  (h:i0 (e4 M) (f0 M) target nu zs (ws.map J.tt).toFinset) :
  b5 true ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k7,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,any_eq_true];have e:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=Qd (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (Tr M pairs[r].1 pairs[r].2) (Ug M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l4 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e0 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s1.testBit r=true at f;rw [l4 (i w hw)] at f;simp [hr] at f
lemma O7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,c9 M pairs lanes w)
  (h:i0 (e4 M) (f0 M) target 0 zs (ws.map J.tt).toFinset) :
  b5 false ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k7,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,any_eq_true];have i:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Qe (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (B3 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l3 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at e;rw [l3 (f w hw)] at e;simp [hr] at e
lemma y7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,c9 M pairs lanes w)
  (h:i0 (e4 M) (f0 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  b5 false ws=2^pairs.length - 1:=by
 have e:=m4 h;rw [toFinset_card_of_nodup m,List.length_map,hc] at e;have i:zs.length=k:=by omega
 apply ar;intro r;rw [k7,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,any_eq_true];have l:=hp _ (List.getElem_mem hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=O6 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (B3 M pairs[r].1 pairs[r].2) h (by rw [toFinset_card_of_nodup m,List.length_map,hc,i])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l3 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e0 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at f;rw [l3 (j w hw)] at f;simp [hr] at f
theorem N7 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i0 (e4 M) (f0 M) target nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ mem_union_right _ hm);have l:=m4 t;rw [card_insert_of_notMem q] at l;have hs':s=insert a (insert b e):=by rw [hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw [hs'] at hc;simp only [length_cons] at hc;rcases m with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=Finset.card_insert_le b e;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc;have:=Finset.card_insert_le a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw [card_insert_of_notMem q];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=O6 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (B3 M pairs[r].1 pairs[r].2) t k
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases B3 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases B3 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases Ti M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [v,hw],z1⟩
        . have i:R' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',i.trans (fun u hu=>hs' ▸ by simp [hu]),f.trans (fun u hu=>hs' ▸ by simp [hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ mem_union_right _ hm);have l:=m4 t;rw [card_insert_of_notMem q] at l;have hs':s=insert a e:=by rw [hs];ext x;simp
    have j:a ∉ e:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [length_cons] at hc;omega
    have zk:s.card=e.card+1:=by rw [hs',card_insert_of_notMem j]
    have k:(insert z e).card=zs.length+1:=by
     rw [card_insert_of_notMem q];simp only [length_cons] at hc;omega
    have zi:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have o:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=O6 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (B3 M pairs[r].1 pairs[r].2) t k
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩;rw [zi,testBit_xor,testBit_xor,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma Ae {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List J) (h:∀ w ∈ ws,c9 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  p9 (2^pairs.length - 1) ws=true:=by
 rw [Q3,af]
 set m60:=2^pairs.length - 1
 set once:=m60^^^f5 ws
 have y:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z0:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i1,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have l:=e.2;rw [l3 (h w hw)] at l
  split_ifs at l with hr
  rw [af,Bool.not_eq_true'] at l;have j:w.s1.testBit r=true:=by rw [l4 (h w hw)];simp [hr,l.1,l.2]
  have k:(f5 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,testBit_xor,au,hr,decide_true] at ho
   cases hd:(f5 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (h w' hw')];simp [hr,f,i]
    have p:=H5 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (h w' hw')];simp [hr,f,i]
    have p:=H5 ws r k w hw w' hw' j hw'_s1;rw [<- p,l.1] at f;cases f
 have x:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z0:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i1,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have m:=e.2;rw [t5 (h w hw)] at m
  split_ifs at m with hr
  rw [af,Bool.not_eq_true'] at m;have j:w.s1.testBit r=true:=by rw [l4 (h w hw)];simp [hr,m.1,m.2]
  have k:(f5 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,testBit_xor,au,hr,decide_true] at ho
   cases hd:(f5 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (h w' hw')];simp [hr,f,i]
    have p:=H5 ws r k w hw w' hw' j hw'_s1;rw [<- p,m.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (h w' hw')];simp [hr,f,i]
    have p:=H5 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw [all_eq_true];intro w hw;unfold B7;rw [ad]
   by_cases h1:land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp q (y w hw h1) (x w hw h2)
 . rw [beq_eq];apply ar;intro r;rw [Rq,au]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,any_eq_true];rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_left.mp q hu (x w hw o))
       unfold v6;simp only [s,↓reduceIte]
       by_cases t:beq (land once w.s0) 0=true
       . simp only [t,↓reduceIte];rw [l4 (h w hw)];simp [hr,f,i]
       . simp only [t,ac,↓reduceIte];rw [l3 (h w hw)];simp [hr,f,i]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold v6;simp only [t,↓reduceIte]
       by_cases s:beq (land once w.a0) 0=true
       . simp only [s,↓reduceIte];rw [l4 (h w hw)];simp [hr,f,i]
       . simp only [s,ac,↓reduceIte];rw [t5 (h w hw)];simp [hr,f,i]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(v6 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=List.any_eq_true.mp ha;unfold v6 at n
       split_ifs at n
       . rw [l4 (h w hw)] at n;simp [hr] at n
       . rw [t5 (h w hw)] at n;simp [hr] at n
       . rw [l3 (h w hw)] at n;simp [hr] at n
lemma O3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (l:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,c9 M pairs lanes w)
  (h:i0 (e4 M) (f0 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  p9 (2^pairs.length - 1) ws=true:=by
 have f:=m4 h;rw [toFinset_card_of_nodup l,List.length_map,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=y7 hp l j h (Nat.le_refl _) (by omega);refine Ae ws j (ws.map J.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [k7,au] at i;simp only [hr,decide_true,any_eq_true] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [l3 (j w hw)] at e;simp only [hr,↓reduceDIte,af,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    N7 hp zs nu (ws.map J.tt).toFinset h (by rw [toFinset_card_of_nodup l,List.length_map,hc,o])
   exact Ae ws j R S hR hS m p
lemma Rr {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:J} {r:List J} (z:((nw::r).map J.tt).Nodup)
  (q:∀ w ∈ nw::r,c9 M pairs lanes w)
  (h:i0 (e4 M) (f0 M) target nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (beq (lor (b5 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (b5 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=m4 h;rw [toFinset_card_of_nodup z,List.length_map,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=y7 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [k7,au] at p;simp only [hi,decide_true,any_eq_true] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [l3 (q w hw)] at n;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at n;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact N7 hp zs nu _ h (by rw [toFinset_card_of_nodup z,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,c9 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length <= i->(b5 true r).testBit i=false:=fun i hi=>by
  rw [k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l4 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [ad,beq_eq,beq_eq]
 by_cases t:nw.tt ∈ R
 . left;apply ar;intro i;rw [g9,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [l3 e];simp [hi,m,l]
       . left;rw [k7,any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l4 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp z0 t)
       . left;rw [k7,any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l4 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [l3 e];simp [hi]
 . right;apply ar;intro i;rw [g9,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [k7,any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l4 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | f
       . right;rw [t5 e];simp [hi,m,l]
       . left;rw [k7,any_eq_true];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l4 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),al];rw [t5 e];simp [hi]
lemma As {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:J} {r:List J} (z1:((nw::kw::r).map J.tt).Nodup)
  (t:∀ w ∈ nw::kw::r,c9 M pairs lanes w)
  (h:i0 (e4 M) (f0 M) target nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  u6 (2^pairs.length - 1) (b5 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=m4 h;rw [toFinset_card_of_nodup z1,List.length_map,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=y7 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [k7,au] at v;simp only [hi,decide_true,any_eq_true] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [l3 (t w hw)] at m;simp only [hi,↓reduceDIte,af,Bool.not_eq_true'] at m;exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact N7 hp zs nu _ h (by rw [toFinset_card_of_nodup z1,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,c9 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length <= i->(b5 true r).testBit i=false:=fun i hi=>by
  rw [k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l4 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (b5 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply ar;intro i;rw [g9,g9,aq,aq,au]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,ad];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte,ac];rw [l3 e];simp [hi,p,o]
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte,ac];rw [l3 f];simp [hi,p,o]
        . left;left;rw [k7,any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l4 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,ac];rw [t5 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases List.mem_cons.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,ac];rw [t5 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [k7,any_eq_true];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l4 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (Nat.le_of_not_lt hi),al]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,ac]
    . rw [t5 e,t5 f];simp [hi]
    . rw [t5 e,l3 f];simp [hi]
    . rw [l3 e,t5 f];simp [hi]
    . rw [l3 e,l3 f];simp [hi]
 unfold u6;simp only [a6,d0,ad,beq_eq]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>Finset.disjoint_left.mp l z) (by simp) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>Finset.disjoint_left.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma O8 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (k:(ws.map J.tt).Nodup)
  (h:i0 (e4 M) (f0 M) target nb.toNat zs (ws.map J.tt).toFinset) (t:zs.length <= 1) :
  t0 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=H4 k h;simp [t0,d0,ha]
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
     . rcases hz.1 with he | he <;> simp [t0,d0,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [t0,d0,ad,beq_eq,i1];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [t0,d0,ad,beq_eq,g9];right;rw [h1,h2,Nat.or_comm,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ mem_union_right _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [card_insert_of_notMem l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=H4 k hs';simp only [f0,mem_filter,mem_singleton] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [t0,d0,hx,u]
lemma Al {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (qi:(ws.map J.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (qg:target≠0) (qf:target≠M)
  (h:i0 (e4 M) (f0 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length <= 2) :
  v7 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,aq,testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length <= 1
 . have zu:=O8 qi h h1
   cases ws with
   | nil=>simp [t0] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [v7,t0] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [t0,d0,ad,beq_eq] at zu;simp only [v7,a6,d0,ad,beq_eq];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [t0] at zu
 . have zw:zs.length=2:=by omega
   have zc:=m4 h;rw [toFinset_card_of_nodup qi,List.length_map,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have xa:∃ isU1 isU2 s1 g2,
      isU1.toNat+isU2.toNat <= nb.toNat /\
      p6 (e4 M) (f0 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      p6 (e4 M) (f0 M) isU2 s1 z2 g2/\g2={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨g2,⟨zh,zb⟩ | ⟨qz,zh,zb⟩⟩⟩ | ⟨xb,hs1,⟨g2,⟨zh,zb⟩ | ⟨qz,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,g2,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,g2,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,g2,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,g2,by cases nb <;> simp at xb qz,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,g2,zf,⟨A1,rest1,s,qp,hs0,rfl⟩,⟨A2,zp,o,qo,hs1,rfl⟩,zb⟩:=xa;have qw:z2 ∉ zp:=fun hm=>qo (hs1 ▸ mem_union_right _ hm)
    have qy:zp=∅:=by
     have hc:=congrArg Finset.card zb;rw [card_insert_of_notMem qw,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst qy;have hz2g:z2=target:=Finset.singleton_injective (by simpa using zb);subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have zj:z1 ∉ rest1:=fun hm=>qp (hs0 ▸ mem_union_right _ hm)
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
      rcases s with ⟨a,rfl,za⟩;have qx:x.tt=a:=(Finset.mem_singleton.mp (zm ▸ mem_union_left _ (by simp))).symm;have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
      have zt:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=zm ▸ mem_union_right _ hu;simpa [qx] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,z,rfl,l⟩;have zq:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 zt;have hu:u=z1\/u=a:=by simpa using zq (by simp)
       have hv:v=z1\/v=a:=by simpa using zq (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have z0:=j a (qx ▸ zr x (by simp));simp only [e4,mem_filter,mem_insert,mem_singleton] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact qg (h.trans (e ▸ z0.1))
         . exact qf (h.trans (e ▸ z0.2))
       . rcases l.1 with h | h
         . exact qg (h.trans (Nat.and_comm _ _ ▸ e ▸ z0.1))
         . exact qf (h.trans (Nat.or_comm _ _ ▸ e ▸ z0.2))
      | true =>
       cases nb <;> simp at zf
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp qi).1
     have qm:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- qm] at hu;simpa only [mem_insert,mem_singleton] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      have qk:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (mem_union_left _ (by simp));have hb:=i b (mem_union_left _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl zy | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have zl:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [e4,mem_filter,mem_insert,mem_singleton] at za;rcases qk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only [v7,a6,d0,ad,beq_eq,i1,g9];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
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
        rcases o with ⟨u,rfl,l⟩;have qn:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
        have zk:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp l).1;rw [<- qn] at h1;have:=congrArg (M^^^·) h1;simpa [<- Nat.xor_assoc] using this.symm
        simp only [v7,a6,d0,ad,beq_eq,i1,g9,q6];rcases zl with he | he
        . right;right;right;right;left;exact he.symm.trans zk
        . right;right;right;right;right;left;exact he.symm.trans zk
     | true =>
      cases nb with
      | false=>simp at zf
      | true =>
       cases isU2 with
       | true=>simp at zf
       | false =>
        rcases s with ⟨a,rfl,za⟩;rcases o with ⟨u,v,z,rfl,l⟩;have qu:a=x.tt\/a=y.tt:=i a (mem_union_left _ (by simp));have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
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
        simp only [v7,a6,d0,ad,beq_eq,i1,g9,q6];rcases qu with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso;have z0:=j x.tt (zr x (by simp));rcases zg with h | h
          . exact qg (h.trans (e ▸ z0.1))
          . exact qf (h.trans (e ▸ z0.2))
        . rcases zg with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases zg with h | h
          . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (e ▸ h).symm
        . exfalso;have z0:=j y.tt (zr y (by simp));rcases zg with h | h
          . exact qg (h.trans (e ▸ z0.1))
          . exact qf (h.trans (e ▸ z0.2))
    | [x,y,w],_,_ =>
     have zv:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp qi;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have ql:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have zo:(A1 ∪ rest1).card=3:=by
      rw [<- ql,card_insert_of_notMem (by simp [zv.1,zv.2.1]),
        card_insert_of_notMem (by simp [zv.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩
      have zn:rest1.card <= 1:=by
       cases isU2
       . rcases o with ⟨u,v,z,rfl,_⟩;have qr:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
         rw [card_insert_of_notMem zj] at qr;omega
       . rcases o with ⟨u,rfl,_⟩;have qs:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [card_insert_of_notMem zj] at qs;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have qs:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [card_insert_of_notMem zj] at qs;have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zn:rest1.card=1:=by
        have qr:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
        rw [card_insert_of_notMem zj] at qr;omega
       obtain ⟨c,qq⟩:=Finset.card_eq_one.mp zn;subst qq
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [mem_insert,mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have zx:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [ql];ext q;simp only [mem_union,mem_insert,mem_singleton];tauto
       have qv:a≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at zo;have:=Finset.card_insert_le a {b};simp at this;omega
       have qt:b≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at zo;have:=Finset.card_insert_le a {b};simp at this;omega
       have qh:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        simp only [mem_insert,mem_singleton] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl zy
         | exact absurd rfl qv
         | exact absurd rfl qt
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
       simp only [v7,a6,d0,ad,beq_eq,i1,g9]
       have qj:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply ar;intro k;simp only [ap,aq];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases qh with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases za.1 with rfl | rfl <;> rcases zg with h | h
       all_goals
        try (rw [Nat.and_comm y.tt x.tt] at h)
        try (rw [Nat.or_comm y.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt x.tt] at h)
        try (rw [Nat.or_comm w.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt y.tt] at h)
        try (rw [Nat.or_comm w.tt y.tt] at h)
        try (rw [(qj x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(qj x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(qj x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(qj x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [<- h]
    | _::_::_::_::_,hc,_=>simp only [length_cons] at hc;omega
def g0 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>b4 w.c l).sum
lemma Qu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,c9 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g0 ws l <= ((ws.map J.tt).toFinset.filter (fun t=>e9 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g0]
 | cons w e ih =>
  have hnd':=List.nodup_cons.mp k;have f:=i w (by simp);have h:∀ x ∈ e,c9 M pairs lanes x:=fun x hx=>i x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(p0 f).2 l hl;simp only [g0,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>e9 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:e9 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,card_insert_of_notMem j];unfold g0 at iht;omega
  . have n:b4 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def p7 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b4 pz l <= 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu <= 1 /\
   k8 (e4 M_l) (f0 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,i4 M_l av (w.tt&&&M_l)) /\
   b4 pz l+lb_l+g0 ws l=32+u+k
lemma Rd {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J}
  (h:p7 avM_fn lanes k nu2 pz ws) (hle:nu1 <= nu2) :
  p7 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma D2 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ i8 (e4 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (z1:(ws.map J.tt).Nodup) (x:∀ w ∈ ws,c9 M pairs lanes w)
  (j:p7 avM_fn lanes k nu pz ws)
  (z:i0 (e4 M) (f0 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length <= k) :
  pz&&&f9 lanes.length=f9 lanes.length:=by
 rw [w9 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,i4 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=Z6 e o n zs nu (ws.map J.tt).toFinset av z i;have f:=Ar q v
 have hge_lb:(lanes.getD l (0,0)).2 <= u+m:=by
  by_contra hlt
  exact z0 (D8 f (by omega) y)
 have hfc:=Qu z1 x hl;omega
lemma Qq {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List J} {a b:J} :
  ∀ (l1 acc:List J) (accCut:ℕ) (e:List J) (c:f7),
   (c ∈ i5 j m60 i d f sz ls pz ws a b (e0 d a) (e0 d b)
      (lor accCut (b5 d l1)) (g1 k (l1.reverse++acc) e) e false \/
    c ∈ i5 j m60 i d f sz ls pz ws a b (e0 d a) (e0 d b)
      (lor accCut (b5 d l1)) (g1 k (l1.reverse++acc) e) e true) ->
   c ∈ i7 j m60 i d f sz ls pz ws a (e0 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,i7,mem_append,List.reverse_nil,x9,g9,Nat.or_zero] at hc ⊢;rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,i7,mem_append];right;apply ih (y::acc) (lor accCut (e0 d y)) e c;simpa [reverse_cons,append_assoc,l9,g9,Nat.or_assoc] using hc
lemma Qr {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (l1 e:List J) (c:f7),
   (c ∈ i5 i m60 h d f sz ls pz ws a b (e0 d a) (e0 d b)
      (lor (lor accCut (b5 d l0)) (b5 d l1)) (g1 (l0.reverse++acc) l1.reverse e) e false \/
    c ∈ i5 i m60 h d f sz ls pz ws a b (e0 d a) (e0 d b)
      (lor (lor accCut (b5 d l0)) (b5 d l1)) (g1 (l0.reverse++acc) l1.reverse e) e true) ->
   c ∈ h9 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [List.nil_append,h9,mem_append,List.reverse_nil,x9,g9,Nat.or_zero] at hc ⊢;left;exact Qq l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [List.cons_append,h9,mem_append];right;apply ih (y::acc) (lor accCut (e0 d y)) l1 e c;simpa [reverse_cons,append_assoc,l9,g9,Nat.or_assoc] using hc
lemma Rw {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (e:List J) (c:f7),
   c ∈ B1 i m60 h f sz ls pz ws a (lor accCut (b5 false l0)) ((l0.reverse++acc).reverse++e) e ->
   c ∈ t1 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,t1,mem_append,List.reverse_nil,x9,g9,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,t1,mem_append];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [reverse_cons,append_assoc,l9,e0,g9,Nat.or_assoc] using hc
lemma Ba {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):g0 l1 l=g0 l2 l :=
 (hp.map _).sum_eq
lemma Qc {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (n:Bool)
  (m:c9 M pairs lanes a) (o:c9 M pairs lanes b)
  (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt)
  (za:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b))
  (zl:nw.tt ∈ e4 M a.tt b.tt)
  (y:ws.Perm (a::b::r))
  (zb:p7 avM_fn lanes (k+1) nu pz ws)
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
  p7 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b4 pz0 l <= 62 /\
   b4 pz0 l+b4 nw.c l=b4 pz l+b4 (a.c&&&b.c) l):=by
 have h:=p0 m;have i:=p0 o;have zj:a.c&&&b.c < 64^lanes.length:=r5 h.1
 have zk:nw.c < 64^lanes.length:=by
  rw [za];cases n <;> simp only [↓reduceIte,ac]
  . exact q9 (q9 m.ha.1 o.ha.1) (r5 m.hb.1)
  . exact q9 (r5 m.ha.1) (q9 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,b4 nw.c l <= 1:=by
  intro l hl;rw [za];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,ac,t6,p5]
  . exact Sb h1 h2 h3 h4
  . exact Sg h1 h2 h3 h4
 have zd:∀ l < lanes.length,b4 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw [t6];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (I9 h1 h2).1
 have zi:=O1 lanes.length pz (a.c&&&b.c) zb.1 zj (fun l hl=>by
  have:=(zb.2 l hl).1;have:=zd l hl;omega)
 have p:=k6 lanes.length (pz+(a.c&&&b.c)) nw.c zi.1 zk (fun l hl=>by
  rw [zi.2 l hl];have:=zh l hl;have:=z l hl;omega)
 have zx:=Qn m o n
 have e:∀ l < lanes.length,b4 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= b4 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b4 ((pz+(a.c&&&b.c)) - nw.c) l+b4 nw.c l=b4 pz l+b4 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zi.2 l hl];have zr:=(zb.2 l hl).1;have h32:=zh l hl;have hcz:=z l hl;have hle_cz:b4 (a.c&&&b.c) l <= b4 nw.c l:=by rw [za];exact zx l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu <= 1 /\
    k8 (e4 M_l) (f0 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),i4 M_l av' (w.tt&&&M_l)) /\
    b4 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g0 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zo,z2,f,heq⟩:=zb.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have z1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:g0 ws l=b4 a.c l+b4 b.c l+g0 r l:=by
   rw [Ba y l];simp only [g0,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g0 (nw::r) l=b4 nw.c l+g0 r l:=by
   simp only [g0,List.map_cons,List.sum_cons]
  have ⟨_,_,zg⟩:=e l hl;have zu:=(h.2 l hl).1;have zt:=(i.2 l hl).1
  by_cases v:b4 a.c l=0/\b4 b.c l=0
  . rcases Ah av (f a s) (f b q) zl with z0 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zo,Ad z2,?_,?_⟩
      . intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact z0
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (z1 w zf)
      . have zv:b4 (a.c&&&b.c) l=0:=by rw [t6,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zo,Af z2 ha' hb' hab' hz',?_,?_⟩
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
      . have zv:b4 (a.c&&&b.c) l=0:=by rw [t6,v.1,v.2];rfl
        omega
  . have zn:b4 a.c l=1\/b4 b.c l=1:=by omega
    have z0:i4 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zn with zq | zp
     . rcases (r6 _ _).mp ((h.2 l hl).2 zq) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q4,h0];left;simp
         . rw [r0,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q4,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b q
         . rw [r0,h1,Nat.or_comm,x2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (r6 _ _).mp ((i.2 l hl).2 zp) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q4,h0];left;simp
         . rw [r0,h0,Nat.or_zero];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q4,h1,Nat.and_assoc,Nat.and_self];exact f a s
         . rw [r0,h1,x2 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,zo,z2,?_,?_⟩
    . intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | hwb | zf
      . exact z0
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (z1 w zf)
    . have hrel:=(Sa zu zt).2 zn;rw [t6] at zg;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),heq'⟩
 . have zs:=k6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zs.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zp:=(i.2 l hl).1;rw [zs.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have ze:g0 (nw::b::r) l=b4 b.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zc.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;rw [zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have ze:g0 (nw::a::r) l=b4 a.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zm:=k6 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zc.1 i.1
    (fun l hl=>by rw [zc.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zm.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;have zp:=(i.2 l hl).1;rw [zm.2 l hl,zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ze:g0 (nw::a::b::r) l=b4 a.c l+b4 b.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [ze];omega
lemma Qi {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (v:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (z2:c9 M pairs lanes a)
  (z0:nw.tt=M^^^a.tt) (za:nw.c=a.c)
  (z:nw.tt ∈ f0 M a.tt)
  (t:ws.Perm (a::r))
  (n:p7 avM_fn lanes (k+1) 1 pz ws)
  (j:∀ l < lanes.length,32 <= b4 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  p7 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b4 pz0 l <= 62/\b4 pz0 l=b4 pz l - b4 a.c l):=by
 have h:=p0 z2
 have e:=k6 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 <= 1 /\
    k8 (e4 M_l) (f0 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),i4 M_l av' (w.tt&&&M_l)) /\
    b4 (pz - a.c) l+lb_l+g0 (nw::r) l=32+u'+k:=by
  intro l hl
  have z1:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,s,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=t.mem_iff.mpr (by simp);have q:∀ x ∈ r,x ∈ ws:=fun x hx=>t.mem_iff.mpr (by simp [hx])
  have hsum_ws:g0 ws l=b4 a.c l+g0 r l:=by
   rw [Ba t l];simp only [g0,List.map_cons,List.sum_cons]
  have hsum_nwr:g0 (nw::r) l=b4 a.c l+g0 r l:=by
   simp only [g0,List.map_cons,List.sum_cons,za]
  have hca1:=(h.2 l hl).1;have zc:=j l hl;rw [e.2 l hl]
  by_cases hca0:b4 a.c l=0
  . rcases Ai (v _ z1) av (f a m) z with o | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Ad s,?_,by omega⟩;intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | y
      . exact o
      . rw [hwa];exact f a m
      . exact f w (q w y)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Ag s ha' hz',?_,by omega⟩;intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | y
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
    have o:i4 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z0,D5 (v _ z1)];rcases (r6 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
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
 . have zb:=k6 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have zc:=j l hl;have hca:=(h.2 l hl).1;rw [zb.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g0 (nw::a::r) l=b4 a.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   rw [e.2 l hl] at heq';omega
lemma At {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List J} {zlo zhi:ℕ}
  (e:∀ w ∈ ws,c9 M pairs lanes w)
  (hlo:∀ r,pairs.length <= r->zlo.testBit r=false)
  (hhi:∀ r,pairs.length <= r->zhi.testBit r=false)
  (h:lor (a9 ws) (land zlo (xor zlo zhi))=2^pairs.length - 1) :
  lor (a9 ws) (xor zlo zhi)=2^pairs.length - 1:=by
 apply ar;intro r;rw [g9,aq,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,ad];have hb:=congrArg (fun x=>x.testBit r) h;rw [g9,i1,aq,ap,au] at hb;simp only [hr,decide_true,ad,af] at hb;rcases hb with h1 | ⟨_,h2⟩
   . exact Or.inl h1
   . exact Or.inr h2
 . simp only [hr,decide_false]
   have h1:(a9 ws).testBit r=false:=by
    rw [l5,k7];simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l3 (e w hw)];simp [hr]
   have h2:(xor zlo zhi).testBit r=false:=by
    rw [q6,testBit_xor,hlo r (Nat.le_of_not_lt hr),hhi r (Nat.le_of_not_lt hr)];rfl
   rw [h1,h2];rfl
theorem O5 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (allowKeep:Bool) (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (z:∀ w ∈ ws,c9 M pairs lanes w)
  (z2:sz <= f) (zc:allowKeep=ble (Nat.succ sz) f) :
  ∀ rem e,
   ws=e.reverse++rem ->
   (t1 M (2^pairs.length - 1) i f sz ls pz ws rem e (a9 e)).any (fun s=>l s.ls s.pz s.ws)=true ->
    z4 M (2^pairs.length - 1) i (a9 ws) ls pz allowKeep l ws rem e=true:=by
 have v:ble sz f=true:=Nat.ble_eq.mpr z2;intro rem;induction rem with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro e u h;simp only [t1,ao,ad] at h;change c4 _ (z4 M (2^pairs.length - 1) i (a9 ws) ls pz allowKeep l ws m (a::e))=true;rw [d0,ad];rcases h with h1 | h2
  . left;unfold B1 at h1
    cases hp':y2 ls a.tt (xor M a.tt)
    . simp only [hp',ah,↓reduceIte,List.any_nil,ac] at h1
    cases hg':beq (land (Nat.sub pz a.c) i) i
    . simp only [hp',hg',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    cases hf':r3 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ag,ah,ac,↓reduceIte,List.any_nil] at h1
    simp only [hp',hg',hf',ag,ac,↓reduceIte,ao,j6,List.any_cons,List.any_nil,Bool.or_false,v,ai,<- zc,l5,ad] at h1;simp only [a6,d4,i9,d0,l5]
    have o:beq (lor (b5 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have y:a ∈ ws:=u ▸ by simp
     have n:=z a y
     have za:∀ r,pairs.length <= r->(b5 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [aq,k7,l4 n]
      have h1:ws.any (fun w=>(e0 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l3 (z w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (b5 false e) (b5 false m)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (b5 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx t;apply ar;intro r;rw [g9,au]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases t with rfl | t
         . rw [aq,au];simp [hr]
         . rw [<- g9,t,au];simp [hr]
        rw [<- hx] at q
        have p:b5 false ws|||a.s1=((b5 false e|||b5 false m)|||a.a0)|||a.s0:=by
         rw [u,x3,P6,l9,<- Sf n];apply ar;intro j;simp only [aq,e0,d4]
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
    have z1:a9 (a::e)=lor (a9 e) a.s0:=by
     change a.s0|||a9 e=a9 e|||a.s0;exact Nat.or_comm _ _
    rw [<- z1] at h2;exact ih (a::e) (by simpa [reverse_cons,append_assoc] using u) h2
theorem Sd {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List J->Bool) (ws:List J)
  (zi:(ws.map J.tt).Nodup) (z:∀ w ∈ ws,c9 M pairs lanes w) (zh:Nat.succ sz=e) :
  (h9 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   E7 M (2^pairs.length - 1) f (shiftRight f 5) (a9 ws) ls pz o ws (e2 ws)=true:=by
 have za:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have z2:ble sz e=true:=Nat.ble_eq.mpr (by omega);have z1:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have zd:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have zc:beq (Nat.succ sz) e=true:=Nat.beq_eq.mpr zh;have zb:beq (Nat.succ (Nat.succ sz)) e=false:=by cases h:beq (Nat.succ (Nat.succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i5 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (lor (a7 k) (a7 l)) (g1 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true /\
   x6 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:c9 M pairs lanes a:=z a (q ▸ by simp)
  have m:c9 M pairs lanes b:=z b (q ▸ by simp)
  cases p <;> (
   unfold i5 at h
   simp only [ac,↓reduceIte,za,z2,z1,zd,zc,zb,
    ah,ai,aj,ak,al,an,j9] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j1 (land a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j6,j7,ad] at h)
   | (
    cases j:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases t:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j2 M (lor a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j6,j7,ad] at h)
   refine ⟨j,?_⟩;simp only [x6,ac,↓reduceIte];rw [a6];apply g8 t;rw [a6,a6,a6,a6,a6,d0,d0,d0,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- j9] at hb;apply g8 hb;apply g8 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,i9,i3];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ae.mp h2;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zg,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- j9] at hb;apply g8 hb;rw [a6];apply g8 zg;rw [a6,a6];simp only [<- j9] at v;apply g8 v
     first
     | (have hd:=w8 (2^pairs.length - 1) (f1 f false a b) a k l (e2 i);simp only [f1,ac,↓reduceIte,i3] at hd;rw [<- hd] at u)
     | (have hd:=w8 (2^pairs.length - 1) (f1 f true a b) a k l (e2 i);simp only [f1,ac,↓reduceIte,i3] at hd;rw [<- hd] at u)
     apply g8 u;apply g8 hf;(first | unfold g4 | unfold g5);simp only [a6,i9,i3];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ae.mp h3;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zf,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- j9] at hb;apply g8 hb;rw [a6];apply g8 zf;rw [a6,a6];simp only [<- j9] at v;apply g8 v
     first
     | (have hd:=w8 (2^pairs.length - 1) (f1 f false a b) b k l (e2 i);simp only [f1,ac,↓reduceIte,i3] at hd;rw [<- hd] at u)
     | (have hd:=w8 (2^pairs.length - 1) (f1 f true a b) b k l (e2 i);simp only [f1,ac,↓reduceIte,i3] at hd;rw [<- hd] at u)
     apply g8 u;apply g8 hf;(first | unfold g4 | unfold g5);simp only [a6,i9,i3];exact hn
   . right;right;right;obtain ⟨z0,h2'⟩:=ae.mp h4;obtain ⟨y,hn⟩:=ae.mp h2'
     first
     | (
      have hc:=(H3 (f1 f false a b) a b k l i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (a9 ws) (xor (land a.lo b.lo) (land a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (At z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i1,ap,n.hlo,m.hlo,p4,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i1,ap,n.hhi,m.hhi,p3,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g8 ze)
     | (
      have hc:=(H3 (f1 f true a b) a b k l i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (a9 ws) (xor (lor a.lo b.lo) (lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (At z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,aq,n.hlo,m.hlo,p4,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,aq,n.hhi,m.hhi,p3,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp y))
      apply g8 ze)
     rw [a6];apply g8 y;rw [a6];apply g8 z0;apply g8 hf;rw [a6];(first | unfold g4 | unfold g5);simp only [a6,i9,i3];exact hn)
 unfold E7
 exact O4 M (2^pairs.length - 1) f e sz ls pz o ws zi _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x false a b k l i q h;exact ⟨hp,by simpa only [x6,a6,ac,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x true a b k l i q h;exact ⟨hp,by simpa only [x6,a6,↓reduceIte] using hd⟩)
theorem Sc (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (zb:(ws.map J.tt).Nodup) :
  (h9 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   E6 m m60 f (shiftRight f 5) ls pz n ws (e2 ws)=true:=by
 have z:ble (Nat.sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 <= e;omega);have y:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have x:ble (Nat.succ e) e=false:=by cases h:ble (Nat.succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have z1:beq e e=true:=Nat.beq_eq.mpr rfl;have z0:beq (Nat.succ e) e=false:=by cases h:beq (Nat.succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i5 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a7 k) (a7 l)) (g1 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   x5 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold i5 at h
   simp only [ac,↓reduceIte,z,y,x,z1,z0,
    ah,ai,aj,ak,al,an,j9] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j1 (land a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j6,j7,ad,Bool.or_false] at h)
   | (
    cases j:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j2 m (lor a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,List.any_nil,j6,j7,ad,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [x5,ac,↓reduceIte];rw [a6];apply g8 p;rw [a6,a6,a6,a6,a6,d0,d0,ad,ad];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=ae.mp h1;obtain ⟨hb,u⟩:=ae.mp h1';obtain ⟨v,hn⟩:=ae.mp h2';rw [a6];simp only [<- j9] at hb;apply g8 hb;rw [a6];simp only [<- j9] at u;rw [<- d0] at u;apply g8 u
     first
     | (have hd:=H6 m60 (f1 f false a b) k l (e2 i);simp only [f1,ac,↓reduceIte,i3] at hd;rw [<- hd] at v)
     | (have hd:=H6 m60 (f1 f true a b) k l (e2 i);simp only [f1,ac,↓reduceIte,i3] at hd;rw [<- hd] at v)
     apply g8 v;apply g8 hf;(first | unfold g4 | unfold g5);simp only [a6,i9,i3];exact hn
   . right;left;obtain ⟨za,h2'⟩:=ae.mp h2;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x0 (f1 f false a b) a k l i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x0 (f1 f true a b) a k l i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g8 q;rw [a6];apply g8 za;apply g8 hf;rw [a6]
     (first | unfold g4 | unfold g5);simp only [a6,i9,i3];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=ae.mp h3;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x0 (f1 f false a b) b k l i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x0 (f1 f true a b) b k l i).symm;simp only [f1,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g8 q;rw [a6];apply g8 z2;apply g8 hf;rw [a6]
     (first | unfold g4 | unfold g5);simp only [a6,i9,i3];exact hn)
 unfold E6
 exact O4 m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [x5,a6,ac,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [x5,a6,↓reduceIte] using hd⟩)
theorem Se (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (z2:(ws.map J.tt).Nodup) (hsz:Nat.succ sz < e) :
  (h9 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   E8 k m60 f (shiftRight f 5) ls pz (beq (Nat.succ (Nat.succ sz)) e) n ws (e2 ws)=true:=by
 have x:ble (Nat.sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 <= e;omega);have v:ble sz e=true:=Nat.ble_eq.mpr (by omega);have u:ble (Nat.succ sz) e=true:=Nat.ble_eq.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:beq (Nat.succ sz) e=false:=by cases h:beq (Nat.succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (i5 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a7 l) (a7 m)) (g1 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   x7 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold i5 at h
   simp only [ac,↓reduceIte,x,v,u,z,y,
    ah,ai,aj,ak,al,an,j9] at h
   first
   | (
    cases i:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j1 (land a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j6,j7,ad] at h)
   | (
    cases i:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ah,↓reduceIte,List.any_nil,ac] at h
    cases p:beq (land (Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,List.any_nil] at h
    cases hf:j2 k (lor a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,List.any_nil] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j6,j7,ad] at h)
   refine ⟨i,?_⟩;simp only [x7,ac,↓reduceIte];rw [a6];apply g8 p;rw [a6,a6,a6,a6,d0,d0,d0,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- j9] at hb;apply g8 hb;apply g8 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,i9,i3];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ae.mp h2;obtain ⟨z1,hb⟩:=ae.mp h1';simp only [<- j9] at hb;apply g8 hb;rw [a6];apply g8 z1;apply g8 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,i9,i3];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ae.mp h3;obtain ⟨z0,hb⟩:=ae.mp h1';simp only [<- j9] at hb;apply g8 hb;rw [a6];apply g8 z0;apply g8 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,i9,i3];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=ae.mp h4;rw [a6];apply g8 t;apply g8 hf;rw [a6,a6]
     (first | unfold g4 | unfold g5);simp only [a6,i9,i3]
     cases hc:beq (Nat.succ (Nat.succ sz)) e
     . simp only [hc,ac,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=ae.mp h2';exact g8 za hn)
 unfold E8
 exact O4 k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [x7,a6,ac,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [x7,a6,↓reduceIte] using hd⟩)
theorem Rz {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (m k:ℕ) (nb:Bool) (st0:f7)
  (p:(st0.ws.map J.tt).Nodup) (n:∀ w ∈ st0.ws,c9 M pairs lanes w)
  (s:st0.ws.length <= k+4) :
  (r8 target st0.ws||(r4 M (2^pairs.length - 1) (f9 lanes.length) (k+2) (nb,st0)).any
   (fun q=>i6 M target m (2^pairs.length - 1) (f9 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i6 M target m (2^pairs.length - 1) (f9 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (f6 st0.ws) (Nat.succ (Nat.succ (k+2)))=true:=by
  rw [u3];exact Nat.ble_eq.mpr s
 cases nb
 . unfold i6 r4;simp only [ac,↓reduceIte,ah,ak,H8];unfold I8;simp only [a6,d0,d4,J0,l5,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases hc:beq (b5 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢
       cases l:beq (f6 st0.ws) (Nat.succ (Nat.succ (k+2)))
       . simp only [l,↓reduceIte,ac]
         have x:f6 st0.ws <= Nat.succ (k+2):=by
          rw [u3] at l ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at l;cases l
          omega
         rw [Aw M (2^pairs.length - 1) (f9 lanes.length) (Nat.succ (k+2)) (f6 st0.ws) st0.ls st0.pz _ st0.ws x];exact e
       . simp only [l,↓reduceIte];rw [Nat.beq_eq.mp l] at e;rw [H9 M (2^pairs.length - 1) (f9 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold i6 r4;simp only [↓reduceIte,ag,al,H8];unfold J1;simp only [a6,d0,d4,J0,Bn,l5,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases f:beq (f6 st0.ws) (Nat.succ (Nat.succ (k+2)))
     . simp only [f,↓reduceIte,ac,ao,List.any_map,Function.comp_def,ad] at e ⊢;have r:f6 st0.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at f;cases f
       rw [u3] at r
       cases j:beq (f6 st0.ws) (Nat.succ (k+2))
       . simp only [j,↓reduceIte,ac];have hne0:st0.ws.length≠k+3:=fun he=>by rw [u3,Nat.beq_eq.mpr he] at j;cases j
         cases i:beq (Nat.succ (f6 st0.ws)) (Nat.succ (k+2))
         . simp only [i,↓reduceIte,ac,ad];have hne1:Nat.succ st0.ws.length≠k+3:=fun he=>by rw [u3,Nat.beq_eq.mpr he] at i;cases i
           have v:Nat.succ (f6 st0.ws) < Nat.succ (k+2):=by rw [u3];omega
           rcases e with hb | hu
           . left;exact Se M (2^pairs.length - 1) (f9 lanes.length) (Nat.succ (k+2)) (f6 st0.ws) st0.ls st0.pz _ st0.ws p v hb
           . right;rw [<- l5];exact O5 (f9 lanes.length) (Nat.succ (k+2)) (f6 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u3];omega) (Nat.ble_eq.mpr (by rw [u3];omega)).symm st0.ws [] rfl hu
         . simp only [i,↓reduceIte,ad];have t:Nat.succ (f6 st0.ws)=Nat.succ (k+2):=Nat.beq_eq.mp i;rcases e with hb | hu
           . left;rw [<- l5];exact Sd (f9 lanes.length) (Nat.succ (k+2)) (f6 st0.ws) st0.ls st0.pz _ st0.ws p n t hb
           . right;rw [<- l5];exact O5 (f9 lanes.length) (Nat.succ (k+2)) (f6 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u3];omega) (Nat.ble_eq.mpr (by rw [u3];omega)).symm st0.ws [] rfl hu
       . simp only [j,↓reduceIte,ad];have u:f6 st0.ws=Nat.succ (k+2):=Nat.beq_eq.mp j;rcases e with hb | hu
         . left;rw [u] at hb;exact Sc M (2^pairs.length - 1) (f9 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws p hb
         . right
           have z:false=ble (Nat.succ (f6 st0.ws)) (Nat.succ (k+2)):=by
            cases y:ble (Nat.succ (f6 st0.ws)) (Nat.succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp y;omega
           rw [<- l5];exact O5 (f9 lanes.length) (Nat.succ (k+2)) (f6 st0.ws) st0.ls st0.pz false _ st0.ws n (by omega) z st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (b5 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,ac] at e ⊢;rw [Nat.beq_eq.mp f] at e;rw [H9 M (2^pairs.length - 1) (f9 lanes.length) (Nat.succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma Su {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (ql:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ i8 (e4 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (xe:(ws.map J.tt).Nodup) (xb:∀ w ∈ ws,c9 M pairs lanes w)
  (qv:p7 avM_fn lanes (k+3) nb.toNat pz ws)
  (yd:l6 (e4 M) (f0 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (u2:zs.length <= k+3) (uj:ws.map J.tt≠[target]) :
  ∃ (c:f7) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     b5 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ h9 M (2^pairs.length - 1) (f9 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ h9 M (2^pairs.length - 1) (f9 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ t1 M (2^pairs.length - 1) (f9 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,c9 M pairs lanes w) /\
    p7 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l6 (e4 M) (f0 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have yy:=m3 yd
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=H4 xe yd;exact absurd (by simp [hx]) uj
 | cons z zs' =>
  let m60:=2^pairs.length - 1;let gd:=f9 lanes.length
  have qt:∀ l < lanes.length,32 <= b4 pz l :=
   (w9 lanes.length pz qv.1).mp (D2 ql xe xb qv yy u2)
  have hle':zs'.length <= k+2:=by simp only [length_cons] at u2;omega
  have zt:∀ (nu_c:ℕ) (f:Finset ℕ) (zo:i0 (e4 M) (f0 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,c9 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ y1 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zo chkT chkS cls cpz cws hnc q z1 hT hS;unfold y1;cases chkT
   . simp only [ac,↓reduceIte]
     cases chkS
     . simp
     . have hd:=O3 hp hnc q (z1 ▸ zo) hle' (hS rfl);simp [hd,m60]
   . have h0:=y7 hp hnc q (z1 ▸ zo) hle' (hT rfl);simp [h0,m60]
  rcases yd with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,ys,rfl,hz⟩,qy,qm,hs,rfl⟩,ze⟩ |
            ⟨ug,⟨A,f,⟨a_tt,rfl,hz⟩,qy,qm,hs,rfl⟩,ze⟩⟩
  . have zo:=m3 ze;have qp:z ∉ f:=fun hm=>qm (hs ▸ mem_union_right _ hm);have qh:=m4 zo;rw [card_insert_of_notMem qp] at qh;have xa:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ mem_union_left _ (by simp));have yr:b_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ mem_union_left _ (by simp));obtain ⟨wa,xn,rfl⟩:=List.mem_map.mp xa;obtain ⟨wb,xm,rfl⟩:=List.mem_map.mp yr;have yu:wa≠wb:=fun he=>ys (congrArg J.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 o:List J},
      nu_out <= nb.toNat ->
      ws=l0++(a::(l1++(b::o))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ e4 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l6 (e4 M) (f0 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,c9 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z f->b5 d cws=m60) ->
      ∃ c ∈ h9 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,c9 M pairs lanes w) /\
        p7 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l6 (e4 M) (f0 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 o yn qg xz hz' yc zz yq;have m:=m3 zz;let r:=l0++l1++o
     have u:ws.Perm (a::b::r):=by
      rw [qg];have p1:(l0++(a::(l1++(b::o)))).Perm (a::(l0++(l1++(b::o)))):=List.perm_middle
      have p2:(l0++(l1++(b::o))).Perm (b::(l0++l1++o)):=by
       simpa [append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=o))
      exact p1.trans (p2.cons a)
     have qf:((a::b::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp xe;have qk:a.tt ∉ r.map J.tt:=fun hm=>(List.nodup_cons.mp qf).1 (List.mem_cons_of_mem _ hm);have xk:b.tt ∉ r.map J.tt:=(List.nodup_cons.mp (List.nodup_cons.mp qf).2).1;have zx:(r.map J.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp qf).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp qf).1 (by simp [he]);have yk:ws.length=r.length+2:=by simpa using u.length_eq
     have z0:c9 M pairs lanes a:=xb a (u.mem_iff.mpr (by simp));have zw:c9 M pairs lanes b:=xb b (u.mem_iff.mpr (by simp));have zv:∀ w ∈ r,c9 M pairs lanes w:=fun w hw=>xb w (u.mem_iff.mpr (by simp [hw]));have t:=Finset.mem_filter.mp hz'
     have yp:r3 M z ws=true :=
      Ay t.2.1 t.2.2 (fun hm=>qm (List.mem_toFinset.mpr hm))
     have ym:h7 ls a.tt b.tt z=true:=Uf ls a.tt b.tt z yc
     have yw:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [mem_insert,mem_singleton] at t;rcases t.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zn⟩:=yw;let zlo:=if e then a.lo|||b.lo else a.lo&&&b.lo;let zhi:=if e then a.hi|||b.hi else a.hi&&&b.hi;let zs1:=zlo^^^zhi;let zs0:=zlo&&&zs1;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let za0:=zs1^^^zs0;let znc:=l8 lanes.length^^^zc;let nw:J:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have zk:c9 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,ac] at zn zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst zn;exact Uh z0 zw
      . subst zn;exact Vc z0 zw
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have xj:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
       rw [<- xj,<- xz]
      simp only [mem_insert,mem_union,mem_singleton,mem_toFinset] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>qk (h ▸ hv);have h2:v≠b.tt:=fun h=>xk (h ▸ hv);rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);let keepB:Bool:=decide (b.tt ∈ f);let pz0:=(pz+(a.c&&&b.c)) - nw.c;have xf:=Qc (nw:=nw) e z0 zw zn rfl hz' u (Rd qv yn) qt keepA keepB;have zf:=xf.1;have zg:=xf.2.1
     have xl:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,c9 M pairs lanes w) /\
       (cws.map J.tt).toFinset=insert z f/\cws.length <= k+3:=by
      have zu:z ∉ r.map J.tt:=fun hm=>qp (zp z |>.mp hm).1;have qw:z≠a.tt:=fun he=>qm (xz ▸ by simp [he])
      have xw:z≠b.tt:=fun he=>qm (xz ▸ by simp [he])
      cases zr:keepA <;> cases xr:keepB
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using xr
        have s:((nw::r).map J.tt).Nodup:=List.nodup_cons.mpr ⟨zu,zx⟩
        have zi:((nw::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,mem_insert,mem_toFinset,zp,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have n:(nw::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- toFinset_card_of_nodup s,zi,card_insert_of_notMem qp];omega
        exact ⟨nw::r,pz0,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;exact zv w hw,zi,n⟩
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using xr
        have s:((nw::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xw,zu],List.nodup_cons.mpr ⟨xk,zx⟩⟩
        have zi:((nw::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,mem_insert,mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have n:(nw::b::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- toFinset_card_of_nodup s,zi,card_insert_of_notMem qp];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using xr
        have s:((nw::a::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,qw,zu],List.nodup_cons.mpr ⟨qk,zx⟩⟩
        have zi:((nw::a::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,mem_insert,mem_toFinset,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have n:(nw::a::r).length <= k+3:=by
         rw [<- List.length_map J.tt,<- toFinset_card_of_nodup s,zi,card_insert_of_notMem qp];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using xr
        have s:((nw::a::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,qw,xw,zu],List.nodup_cons.mpr ⟨by simp [hab',qk],List.nodup_cons.mpr ⟨xk,zx⟩⟩⟩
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
         rw [<- List.length_map J.tt,<- toFinset_card_of_nodup s,zi,card_insert_of_notMem qp];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,s,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact zk;rcases List.mem_cons.mp hw with rfl | hw;exact z0;rcases List.mem_cons.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
     obtain ⟨cws,cpz,zm,zj,hnc,q,z1,n⟩:=xl;have hstep_inv':p7 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zm,zj];exact zf
     have y:cpz&&&gd=gd:=D2 ql hnc q hstep_inv' (z1 ▸ m) hle'
     have qr:pz0&&&gd=gd:=by
      rw [w9 lanes.length pz0 zg];intro l hl;have xp:=(w9 lanes.length cpz hstep_inv'.1).mp y l hl
      have hsub_le:b4 cpz l <= b4 pz0 l:=by
       rw [zj];have zl:=p0 z0;have qo:=p0 zw
       have yt:∀ j < lanes.length,31 <= b4 pz0 j:=by
        intro j hj;have hq:b4 pz0 j+b4 nw.c j=b4 pz j+b4 (a.c&&&b.c) j:=(xf.2.2 j hj).2;have:=qt j hj;have:=(p0 zk).2 j hj |>.1;omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(k6 lanes.length pz0 b.c zg qo.1 (fun j hj=>by
          have:=yt j hj;have:=(qo.2 j hj).1;omega)).2 l hl];omega
       . rw [(k6 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=yt j hj;have:=(zl.2 j hj).1;omega)).2 l hl];omega
       . have ya:=k6 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=yt j hj;have:=(zl.2 j hj).1;omega)
         have ue:=k6 lanes.length (pz0 - a.c) b.c ya.1 qo.1 (fun j hj=>by
          rw [ya.2 j hj];have:=yt j hj;have:=(zl.2 j hj).1;have:=(qo.2 j hj).1;omega)
         rw [ue.2 l hl,ya.2 l hl];omega
      omega
     have yg:b5 d cws=m60:=yq cws hnc q z1
     have zq:lor (lor (lor 0 (b5 d l0)) (b5 d l1)) (b5 d o)=b5 d r:=by
      simp [r,x3,Nat.or_assoc]
     have yv:⟨z,cpz,cws⟩ ∈ i5 M m60 gd d (k+3) ws.length ls pz ws a b (e0 d a) (e0 d b)
       (lor (lor 0 (b5 d l0)) (b5 d l1)) r o e:=by
      unfold i5
      have hpor':h7 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simpa [i1,g9,<- zn] using ym
      have hfr':(if e then j2 M z ws else j1 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,ac]
       . exact Qh yp
       . exact Qp yp
      have ub:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(ql p hp).2.1 (by rw [h0,Nat.and_zero])
      have yb:(if e then Nat.sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else Nat.sub pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Sq ub z0 zw qv.1 qt (fun l hl=>(qv.2 l hl).1) e;simpa [pz0,nw,zc,za,zb] using h1
      have xi:beq (land pz0 gd) gd=true:=Nat.beq_eq.mpr qr;simp only [hpor',yb,xi,ag,ac,↓reduceIte]
      have qj:lor (lor (lor (lor 0 (b5 d l0)) (b5 d l1)) (b5 d o)) (if d then zs1 else zs0) =
        e0 d nw|||b5 d r:=by
       rw [zq,g9,Nat.or_comm];cases d <;> rfl
      have qz:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have ud:gd>>>5=l8 lanes.length:=Re lanes.length
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simp [nw,zn,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,ud,i1,g9,q6]
      have yx:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zn]
      have xu:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have xv:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have xt:lor (lor (lor (lor 0 (b5 d l0)) (b5 d l1)) (b5 d o))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e0 d nw|||b5 d r:=by
       cases e <;> simpa [zlo,zhi,zs1,zs0,i1,g9,q6] using qj
      rw [qz,yx,xt,zq,xv,xu];simp only [hfr',ag,ac,↓reduceIte,mem_append]
      cases zr:keepA <;> cases xr:keepB <;> simp only [zr,xr] at zm zj
      . subst zm;subst zj;left;left;left;have zh:ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 <= k+3;simp at n;omega);have z2:beq (e0 d nw|||b5 d r) m60=true:=by simpa [beq_eq,l9] using yg
        have uc:(!(d&&beq ws.length (k+3))||(beq (lor (b5 d r) nw.s0) m60||beq (lor (b5 d r) nw.a0) m60))=true:=by
         cases yh:d&&beq ws.length (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,u1⟩:=ae.mp yh;have hlen0':=Nat.beq_eq.mp u1;exact Rr hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,z2,uc,Bool.and_self,↓reduceIte]
        exact zt nu_out f m false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc q z1 (by simp)
         (fun h=>by have xs:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e0 d nw|||b5 d r) (e0 d b)) m60=true:=by
         rw [beq_eq,g9,<- yg,l9,l9];apply ar;intro i;simp only [aq]
         cases (e0 d nw).testBit i <;> cases (b5 d r).testBit i <;> cases (e0 d b).testBit i <;> rfl
        have xx:(!(d&&beq (Nat.succ ws.length) (k+3))||u6 m60 (b5 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yh:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xg⟩:=ae.mp yh;have hlen1':=Nat.beq_eq.mp xg;exact As hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,xx,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc q z1
         (fun h=>by have xs:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xs:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;left;right;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e0 d nw|||b5 d r) (e0 d a)) m60=true:=by
         rw [beq_eq,g9,<- yg,l9,l9];apply ar;intro i;simp only [aq]
         cases (e0 d nw).testBit i <;> cases (b5 d r).testBit i <;> cases (e0 d a).testBit i <;> rfl
        have xx:(!(d&&beq (Nat.succ ws.length) (k+3))||u6 m60 (b5 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases yh:d&&beq (Nat.succ ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xg⟩:=ae.mp yh;have hlen1':=Nat.beq_eq.mp xg;exact As hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,xx,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc q z1
         (fun h=>by have xs:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xs:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr y;simp only [zh,zy,Bool.and_self,↓reduceIte]
        exact zt nu_out f m (d&&beq (Nat.succ ws.length) (k+3)) (d&&beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc q z1
         (fun h=>by have xs:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xs:=Nat.beq_eq.mp (ae.mp h).2;simp;omega)
     have xq:⟨z,cpz,cws⟩ ∈ h9 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have xy:⟨z,cpz,cws⟩ ∈ h9 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::o)))) [] 0:=by
       apply Qr l0 [] 0 l1 o ⟨z,cpz,cws⟩;have uf:g1 (l0.reverse++[]) l1.reverse o=r:=by simp [g1,r]
       rw [uf]
       cases e
       . exact Or.inl yv
       . exact Or.inr yv
      rwa [<- qg] at xy
     exact ⟨⟨z,cpz,cws⟩,xq,zs',hle',hnc,q,hstep_inv',z1 ▸ zz⟩
    have qs:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases qy with h0 | hm | yz
     . exact Or.inl h0
     . simp only [mem_insert,mem_singleton] at hm;rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr yz))
    by_cases qi:(!nb||beq ws.length (k+4))=true
    . have xd:b5 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp qi with hnb0 | qx
       . cases nb with
         | false=>exact O7 hp xb yy
         | true=>simp at hnb0
       . exact y7 hp xe xb yy u2 (Nat.beq_eq.mp qx)
      have zd:l6 (e4 M) (f0 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp qi with hnb0 | qx
       . cases nb with
         | false=>simpa using ze
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp qx
         have hwr:ws.length <= f.card+2:=by
          rw [<- List.length_map J.tt,<- toFinset_card_of_nodup xe,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have ua:(insert z f).card=zs'.length+1:=by
          rw [card_insert_of_notMem qp];omega
         exact Qk ze ua
      have qn:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,c9 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z f->b5 false cws=m60:=fun cws _ q z1 =>
       O7 hp q (z1 ▸ m3 zd)
      obtain ⟨l0,l1,o,qg | qg⟩:=Bo xn xm yu
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qg hs hz qs zd qn;exact ⟨c,false,by simp [qi,xd,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qg (by rw [hs,Finset.pair_comm]) (Bl M wa.tt wb.tt ▸ hz) (by tauto) zd qn;exact ⟨c,false,by simp [qi,xd,hc,m60,gd],rest_ex⟩
    . have uh:nb=true:=by
       cases nb with
       | false=>simp at qi
       | true=>rfl
      subst uh
      have xc:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact qi (by simp [hb])
      obtain ⟨l0,l1,o,qg | qg⟩:=Bo xn xm yu
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qg hs hz qs ze (fun _ _ q z1=>A7 hp q (z1 ▸ zo));exact ⟨c,true,by simp [xc,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qg (by rw [hs,Finset.pair_comm]) (Bl M wa.tt wb.tt ▸ hz) (by tauto) ze (fun _ _ q z1=>A7 hp q (z1 ▸ zo));exact ⟨c,true,by simp [xc,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at ug
    | true =>
     have zd:l6 (e4 M) (f0 M) target 0 z zs' (insert z f):=by simpa using ze
     have qq:=m3 zd;have qp:z ∉ f:=fun hm=>qm (hs ▸ mem_union_right _ hm);have qh:=m4 qq;rw [card_insert_of_notMem qp] at qh;have xa:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ mem_union_left _ (by simp));obtain ⟨a,yi,rfl⟩:=List.mem_map.mp xa;have t:=Finset.mem_filter.mp hz;have qu:z=M^^^a.tt:=Finset.mem_singleton.mp t.1
     have yj:ws.length <= k+3:=by
      rw [<- List.length_map J.tt,<- toFinset_card_of_nodup xe,hs];have:=Finset.card_union_le ({a.tt}:Finset ℕ) f;rw [Finset.card_singleton] at this;omega
     have yp:r3 M z ws=true :=
      Ay t.2.1 t.2.2 (fun hm=>qm (List.mem_toFinset.mpr hm))
     have yl:y2 ls a.tt z=true:=Tk ls a.tt z (by
      rcases qy with h0 | hm | yz
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr yz))
     obtain ⟨l0,o,qg⟩:=List.append_of_mem yi;let r:=l0++o;have u:ws.Perm (a::r):=by rw [qg];exact List.perm_middle
     have xo:((a::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp xe;have qk:a.tt ∉ r.map J.tt:=(List.nodup_cons.mp xo).1;have zx:(r.map J.tt).Nodup:=(List.nodup_cons.mp xo).2;have yk:ws.length=r.length+1:=by simpa using u.length_eq
     have z0:c9 M pairs lanes a:=xb a yi;have zv:∀ w ∈ r,c9 M pairs lanes w:=fun w hw=>xb w (u.mem_iff.mpr (by simp [hw]));let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zk:c9 M pairs lanes nw:=by
      subst qu;exact Ui (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(ql p h).1) z0
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt:=by
      intro v
      have xj:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- xj,<- hs]
      simp only [mem_insert,mem_union,mem_singleton,mem_toFinset] at he;constructor
      . intro hv;have yo:v≠a.tt:=fun h=>qk (h ▸ hv);rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 yo
        . exact ⟨hr,yo⟩
      . rintro ⟨hv,yo⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 yo
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);have xf:=Qi (nw:=nw) (fun p h=>(ql p h).1) z0 qu rfl hz u qv qt keepA;have zf:=xf.1;have zg:=xf.2.1;have zu:z ∉ r.map J.tt:=fun hm=>qp (zp z |>.mp hm).1;have qw:z≠a.tt:=fun he=>qm (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r;let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have s:(cws.map J.tt).Nodup:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . exact List.nodup_cons.mpr ⟨zu,zx⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,qw,zu],List.nodup_cons.mpr ⟨qk,zx⟩⟩
     have q:∀ w ∈ cws,c9 M pairs lanes w:=by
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
      rw [<- List.length_map J.tt,<- toFinset_card_of_nodup s,z1,card_insert_of_notMem qp];omega
     have y:cpz&&&gd=gd:=D2 ql s q zf (z1 ▸ qq) hle'
     have qr:(pz - a.c)&&&gd=gd:=by
      rw [w9 lanes.length (pz - a.c) zg];intro l hl;have xp:=(w9 lanes.length cpz zf.1).mp y l hl
      cases zr:keepA <;> simp only [cpz,zr,↓reduceIte,ac] at xp
      . exact xp
      . have zl:=p0 z0
        have ya:=k6 lanes.length (pz - a.c) a.c zg zl.1
         (fun j hj=>by rw [(xf.2.2 j hj).2];have:=qt j hj;have:=(zl.2 j hj).1;omega)
        rw [ya.2 l hl] at xp;omega
     have xh:b5 false cws=m60:=O7 hp q (z1 ▸ qq)
     have zq:lor (lor 0 (b5 false l0)) (b5 false o)=b5 false r:=by
      simp [r,x3]
     have ui:⟨z,cpz,cws⟩ ∈ B1 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (b5 false l0)) r o:=by
      unfold B1;have hpor':y2 ls a.tt (xor M a.tt)=true:=by simpa [q6,<- qu] using yl
      have hpz0':beq (land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr qr;have hfr':r3 M (xor M a.tt) ws=true:=by simpa [q6,<- qu] using yp
      simp only [hpor',ag,ac,↓reduceIte,hpz0',hfr',mem_append]
      have qz:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp [nw,qu,q6]
      have qj:lor (lor (lor 0 (b5 false l0)) (b5 false o)) a.a0 =
        e0 false nw|||b5 false r:=by
       rw [zq,g9,Nat.or_comm];rfl
      rw [qz,qj,show xor M a.tt=z from qu.symm]
      cases zr:keepA <;> simp only [cws,cpz,zr,↓reduceIte,ac] at s q z1 n y xh ⊢
      . left;have zh:ble ws.length (k+3)=true:=Nat.ble_eq.mpr yj;have z2:beq (e0 false nw|||b5 false r) m60=true:=by simpa [beq_eq,l9] using xh
        simp [zh,z2]
      . right;have zh:ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at n;omega);have zy:beq (land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr y
        have z2:beq (lor (e0 false nw|||b5 false r) a.s0) m60=true:=by
         rw [beq_eq,g9,<- xh,l9,l9];apply ar;intro i;simp only [aq]
         change ((e0 false nw).testBit i||(b5 false r).testBit i||(e0 false a).testBit i) =
             ((e0 false nw).testBit i||((e0 false a).testBit i||(b5 false r).testBit i))
         cases (e0 false nw).testBit i <;> cases (b5 false r).testBit i <;> cases (e0 false a).testBit i <;> rfl
        simp only [zh,zy,z2,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have yf:⟨z,cpz,cws⟩ ∈ t1 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have xy:⟨z,cpz,cws⟩ ∈ t1 M m60 gd (k+3) ws.length ls pz ws (l0++(a::o)) [] 0:=by
       apply Rw l0 [] 0 o ⟨z,cpz,cws⟩;simpa [r] using ui
      rwa [<- qg] at xy
     have ye:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [ye,yf,m60,gd],zs',hle',s,q,zf,z1 ▸ zd⟩
theorem Ap {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (y:target≠0) (v:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (u:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ i8 (e4 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,c9 M pairs lanes w) ->
   p7 avM_fn lanes k nb.toNat pz ws ->
   l6 (e4 M) (f0 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length <= k ->
   i6 M target (M^^^target) (2^pairs.length - 1) (f9 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=H4 f e
  cases nb <;> simp [i6,t8,y3,Bj,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold i6 t8;simp only [y3,ac,↓reduceIte];exact O8 f (m3 e) h
   . unfold i6 t8;simp only [y3,↓reduceIte];exact O8 f (m3 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold i6 t8;simp only [y3,ac,↓reduceIte];exact Al f (fun w hw=>(o w hw).sub) y v (m3 e) h
    . unfold i6 t8;simp only [y3,↓reduceIte];exact Al f (fun w hw=>(o w hw).sub) y v (m3 e) h
   | succ k =>
    intro nb ls pz zs ws f o z e h
    have m:ws.length <= k+4:=by
     have hc:=m4 (m3 e);rw [toFinset_card_of_nodup f,List.length_map] at hc;omega
    apply Rz (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o m
    rw [ad]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Bj,hg]
    . right;obtain ⟨c,nb',l,zs',hle',hnc,n,j,i⟩:=Su hp u f o z e h hg;unfold r4;simp only [u3]
      by_cases q:(!nb||beq ws.length (k+4))=true
      . simp only [q,↓reduceIte] at l ⊢;obtain ⟨r,rfl,t⟩:=l;have s:beq (b5 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [s,↓reduceIte,List.any_map,Function.comp_def,any_eq_true];exact ⟨c,t,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
      . simp only [q,ac,↓reduceIte,ao,List.any_map,Function.comp_def,ad,any_eq_true] at l ⊢;rcases l with ⟨rfl,t⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,t,ih true c.ls c.pz zs' c.ws hnc n j i hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
def v2 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*v2 tt rest
def v3 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*v3 tt rest
lemma Qx (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  E1 (v2 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [v2],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v2;have f:(if beq (land tt p.1) 0 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m9];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*v2 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [beq_eq,i1] using he
    | succ l =>
     rw [m8]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*v2 tt e)/64 =
       v2 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Qy (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  E1 (v3 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [v3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v3;have f:(if beq (land tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m9];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*v3 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [beq_eq,i1] using he
    | succ l =>
     rw [m8]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*v3 tt e)/64 =
       v3 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma E0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (o:∀ w ∈ ws,c9 M pairs lanes w) (i:ws.length <= 63) :
  e7 ws < 64^lanes.length /\
  ∀ l < lanes.length,b4 (e7 ws) l=g0 ws l/\g0 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e7,g0,I7],by simp [g0]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,c9 M pairs lanes x:=fun x hx=>o x (List.mem_cons_of_mem _ hx);have ⟨n,h⟩:=ih m (by simp only [length_cons] at i;omega);have f:=p0 k
  have j:=O1 lanes.length w.c (e7 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [length_cons] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b4 (w.c+e7 e) l=b4 w.c l+g0 e l /\
   b4 w.c l+g0 e l <= e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i2:ℕ:=36
def a8:ℕ:=68719476735
def h8:ℕ:=62596995576
lemma Tj:a8=2^i2 - 1:=by decide +kernel
lemma x4 (r:ℕ):a8.testBit r=decide (r < i2):=by
 rw [Tj,au]
def Bp:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Vl (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def v8:List (List Bool):=Bp.map Vl
def Y:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def C7 (M:ℕ):Finset ℕ:=(Y.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def b6 (M k:ℕ):Prop:=¬ i8 (e4 M) (f0 M) (h8&&&M) k 1 (C7 M)
def B6 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool :=
 beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M &&
 beq w.lo (q2 pairs w.tt)&&beq w.hi (q1 pairs w.tt) &&
 beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1) &&
 beq w.a0 (xor w.s1 w.s0) &&
 beq w.a (v2 w.tt lanes)&&beq w.b (v3 w.tt lanes) &&
 beq w.c (lor w.a w.b)&&beq w.nc (xor (l8 lanes.length) w.c)
def C8 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=q2 pairs w
 let hi:=q1 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=v2 w lanes
 let b:=v3 w lanes
 let c:=lor a b
 let nc:=xor (l8 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r7:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r7 xs acc else r7 xs (x::acc)
lemma I6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:B6 M pairs lanes w=true):c9 M pairs lanes w:=by
 unfold B6 at h;simp only [af,Bool.not_eq_true',beq_eq,i1,g9,q6] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Qx w.tt lanes
 . rw [hb];exact Qy w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f3 (J:List (List Bool)) (i:ℕ):ℕ:=u4 (J.map fun w=>w.getD i false)
theorem Si (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
theorem t7 (J:List (List Bool)) (i r:ℕ) :
  (f3 J i).testBit r=(J.getD r []).getD i false:=by
 rw [f3,Q5,Si]
theorem Q9 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem Q8 {J:List (List Bool)} {r:ℕ} (h:J.length <= r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Sk {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Sj {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Bh (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem R1 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f3 (J.map (fun w=>step w g)) i=f3 J i:=by
 apply ar;intro r;rw [t7,t7,Bh]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Sk (by rw [hl _ (Q9 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [Q8 (Nat.le_of_not_lt h)]
theorem Sw {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L <= i):f3 J i=0:=by
 apply ar;intro r;rw [t7,Nat.zero_testBit]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (Q9 h)];exact hi)
 . rw [Q8 (Nat.le_of_not_lt h)];rfl
theorem Tq {J:List (List Bool)} (hN:J.length=i2) (i r:ℕ) (hr:i2 <= r) :
  (f3 J i).testBit r=false:=by
 rw [t7,Q8 (by omega)];rfl
lemma Bm {x:ℕ} (hx:∀ r,i2 <= r->x.testBit r=false):x&&&a8=x:=by
 apply ar;intro r;rw [ap,x4]
 by_cases h:r < i2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Bq {x:ℕ} (hx:∀ r,i2 <= r->x.testBit r=false):x|||a8=a8:=by
 apply ar;intro r;rw [aq,x4]
 by_cases h:r < i2 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def R3 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
theorem v5 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i2) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i2->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i2 <= r->z.testBit r=false)) :
  f3 (J.map (fun w=>step w g)) L=z:=by
 apply ar;intro r;rw [t7,Bh]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];have:=Sj (w:=J.getD r []) (g:=g);rw [hl _ (Q9 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Bs:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def t9 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Bs g.op).length
lemma Qa (C:Circuit):t9 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold t9 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Sy {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i2) (av:Finset ℕ) (e:∀ i,i4 a8 av (f3 J i))
  (g:Gate) (hg:R3 g) :
  ∃ z,(i4 a8 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e4 a8 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f0 a8 a)) /\
   f3 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Tq hN;have n:∀ r,i2 <= r->a8.testBit r=false:=fun r hr=>by rw [x4];simp;omega
 have hmk':∀ r,r < i2->a8.testBit r=true:=fun r hr=>by rw [x4];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨a8,Or.inl (Or.inr (Or.inl rfl)),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a8,Or.inl (Or.inr (Or.inl rfl)),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f3 J i,Or.inl (e i),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [t7,GateOp.eval],hi i r⟩
  . refine ⟨f3 J i,Or.inl (e i),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [t7,GateOp.eval],hi i r⟩
  . refine ⟨a8^^^f3 J i,?_,v5 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a8^^^f3 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a8^^^f3 J i=a8
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f3 J i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [testBit_xor,hmk' r hr,t7,GateOp.eval],
       fun hr=>by simp [testBit_xor,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f3 J i&&&f3 J j,?_,v5 hl hN _ _ ?_⟩
    . by_cases k:f3 J i&&&f3 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f3 J i&&&f3 J j=a8
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,Nat.and_comm,Bm (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,Bm (hi i)];exact e i
            . by_cases he:f3 J i=f3 J j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t7,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f3 J i|||f3 J j,?_,v5 hl hN _ _ ?_⟩
    . by_cases k:f3 J i|||f3 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f3 J i|||f3 J j=a8
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,Nat.or_comm,Bq (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,Nat.or_zero];exact e i
            . rw [hj1,Bq (hi i)] at f;exact absurd rfl f
            . by_cases he:f3 J i=f3 J j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t7,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a8^^^f3 J i,?_,v5 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a8^^^f3 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a8^^^f3 J i=a8
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f3 J i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [testBit_xor,hmk' r hr,t7,GateOp.eval],
       fun hr=>by simp [testBit_xor,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def E2 (gs:List Gate) (J:List (List Bool)):List (List Bool) :=
 gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Tc (gs:List Gate) :
  ∀ J,E2 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [E2]
 | cons g gs ih=>intro J;show E2 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Td (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,R3 g)
  (n:tgt≠0) (m:tgt≠a8) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=i2 ->
   (∀ i,i4 a8 av (f3 J i))->∀ o,f3 (E2 gs J) o=tgt ->
   i8 (e4 a8) (f0 a8) tgt gs.length (t9 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN e o ho;obtain ⟨z,hz,h⟩:=Sy hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 l]
  have hN':(J.map (fun w=>step w g)).length=i2:=by simp [hN]
  have f:t9 gs <= t9 (g::gs):=by
   unfold t9;rw [List.filter_cons];split_ifs <;> simp
  rw [length_cons];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,i4 a8 av (f3 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [R1 hl g hi];exact e i
    exact Or.inl (y8 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,i4 a8 (insert z av) (f3 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [R1 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,p,z,hz,
     y8 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,i4 a8 (insert z av) (f3 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [R1 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:t9 (g::gs)=t9 gs+1:=by
     unfold t9;rw [List.filter_cons,if_pos (by simp [Bs,k])];simp
    have j:t9 (g::gs) - 1=t9 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Vg:v8.length=i2:=by decide +kernel
lemma Br:∀ w ∈ v8,w.length=12:=by decide +kernel
lemma Au:h8≠0/\h8≠a8/\h8&&&a8=h8:=by decide +kernel
lemma Tt:(List.range 12).all (fun i =>
 let x:=f3 v8 i
 beq x 0||beq x a8||(Y.map (fun u=>land u a8)).contains x)=true:=by decide +kernel
def I2 (i j w:Nat):Nat :=
 H0 (Nat.pow 2 i) fun pi=>H0 (Nat.pow 2 j) fun pj =>
  Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma yT (i j w:Nat):I2 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold I2;rw [y3,y3,J8,J8];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Ri (i j w k:Nat) :
  (I2 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [yT]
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
def k4:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>I2 i j (k4 xs w)
def P7:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (P7 xs)
theorem D1 (xs:List (Nat×Nat)) (w k:Nat) :
  (k4 xs w).testBit k=w.testBit (P7 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Ri i j _ k).trans (ih _)
theorem Rg (xs:List (Nat×Nat)):Function.Injective (k4 xs):=by
 intro x y eq;apply ar;intro k;obtain ⟨j,rfl⟩:=(P7 xs).surjective k;simpa only [D1] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Rf (xs:List (Nat×Nat)) (a b:Nat) :
  k4 xs (a&&&b)=k4 xs a&&&k4 xs b:=by
 apply ar;intro j;simp only [D1,ap]
theorem Ro (xs:List (Nat×Nat)) (a b:Nat) :
  k4 xs (a|||b)=k4 xs a|||k4 xs b:=by
 apply ar;intro j;simp only [D1,aq]
theorem Rh (xs:List (Nat×Nat)) (a b:Nat) :
  k4 xs (a^^^b)=k4 xs a^^^k4 xs b:=by
 apply ar;intro j;simp only [D1,testBit_xor]
theorem Qz (xs:List (Nat×Nat)):k4 xs 0=0:=by
 apply ar;intro j;simp [D1]
theorem Z9 (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  i8 (e4 m) (f0 m) g k nu s ->
  i8 (e4 (k4 xs m)) (f0 (k4 xs m))
   (k4 xs g) k nu (s.image (k4 xs)):=by
 let f:=k4 xs;have fi:Function.Injective f:=Rg xs;have z0:f 0=0:=Qz xs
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
      . exact Finset.mem_insert.mpr (Or.inl (Rf xs a b))
      . rcases Finset.mem_singleton.mp h with rfl;exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Ro xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ i
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl;exact Finset.mem_singleton.mpr (Rh xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ i
def j3 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def N (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ i8 (e4 M) (f0 M) (h8&&&M) k 1 (j3 M A)
def y0:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::y0 xs (am/2) else y0 xs (am/2)
def B (am:ℕ):List ℕ:=y0 Y am
theorem Rb {M k:ℕ} (h:b6 M k):N M Y k:=h
theorem Am {M k:ℕ} (h:N M Y k):b6 M k:=h
theorem Tg {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j3 M A ⊆ j3 M A':=by
 intro x hx;simp only [j3,mem_filter,mem_toFinset,mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Aa {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':N M A' k):N M A k :=
 fun hb=>h' (A9 hb (Tg h))
theorem Qs {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':N M A' k):N M A k :=
 Aa (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem I1 (L:List ℕ):∀ (am a:ℕ),a ∈ y0 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [y0] at ha
 | cons x xs ih =>
  intro am a ha;simp only [y0] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Qb (am:ℕ) {M k:ℕ} (h:b6 M k):N M (B am) k :=
 Aa (fun a ha=>I1 Y am a ha) h
def O (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j3 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l6 (e4 M) (f0 M) (h8&&&M) 1 0 zs S
theorem N6 {M K:ℕ} {A:List ℕ} (h:O M A K []) :
  N M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Rn hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Ry (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:O M A' K req) (h2:O M A K (w::req)):O M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f;intro r hr;rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f;intro x hx;have h:=hS hx;simp only [j3,mem_filter,mem_toFinset,mem_map] at h ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=h;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [ad,beq_iff_eq,List.contains_iff_mem] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def E5 (M:ℕ) (req:List ℕ) (l:List J):Bool :=
 req.all (fun r=>(l.map J.tt).contains (land r M))
def k0 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=r9 M target (List.range i2)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r7 raw []).map (C8 pairs lanes)
def v0 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=r9 M target (List.range i2)
 beq (land M a8) M &&
 beq target (land h8 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (f9 lanes.length) &&
 beq i (j8 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h8 p.1) 0&&!beq (land h8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (B6 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def Z (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=r9 M target (List.range i2)
 beq (land M a8) M &&
 beq target (land h8 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (f9 lanes.length) &&
 beq h (j8 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h8 p.1) 0&&!beq (land h8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem Rt (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  v0 M target f m60 h i K lanes e A =
   (Z M target f m60 h i K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (B6 M (r9 M target (List.range i2)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Bc:∀ (xs acc:List ℕ) (y:ℕ),y ∈ r7 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [r7]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc;rw [r7,if_pos hc,ih,mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [r7,if_neg hc,ih,mem_cons,mem_cons]
    tauto
theorem Ru:∀ (xs acc:List ℕ),acc.Nodup->(r7 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [r7];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [r7,if_pos hc];exact ih acc h
  . rw [r7,if_neg hc];exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Vh (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(C8 pairs lanes w).tt=w:=rfl
theorem Sz (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (C8 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Vh]
theorem Bk (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (k0 M target lanes A).map J.tt =
   r7 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Sz _ _ _
theorem Sx {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  B6 M pairs lanes (C8 pairs lanes y)=true:=by
 unfold B6 C8;simp only [hy,h0,h1,ah,Nat.beq_refl,an]
theorem Bi {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ k0 M target lanes A) :
  ∃ x ∈ A,w=C8 (r9 M target (List.range i2)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [k0,mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Bc _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,mem_map,af,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem P5 {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Z M target e m60 f i K lanes=true) :
  v0 M target e m60 f i K lanes (k0 M target lanes A) A=true:=by
 rw [Rt,h,ai];simp only [af,decide_eq_true_eq,all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Bk];exact Ru _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Bi hw;exact Sx (by rw [i1,i1,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((k0 M target lanes A).map J.tt).contains (land x M))=true
   rw [Bk]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply List.contains_iff_mem.mpr;apply (Bc _ _ _).mpr;left;simp only [List.mem_filter,mem_map,af,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Bi hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Th ha hl
theorem Qf {M k1 k2:ℕ} {A:List ℕ} (e:k1 <= k2)
  (h:N M A k2):N M A k1 :=
 fun hb=>h (D8 hb e (le_refl 1))
theorem Ra {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:O M A K req'):O M A K req :=
 fun zs S j hS f i =>
  h zs S j hS (fun r hr=>f r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) i
theorem Pw {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K) :
  O M A K req:=by
 intro zs S f hS _ e;exact h (A9 (D8 (Z7 (m3 e)) f (le_refl 1)) hS)
theorem Bb {M target qh m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J}
  {A req:List ℕ}
  (zp:v0 M target qh m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>E5 M req l&&u5 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l6 (e4 M) (f0 M) target 1 0 zs (l.map J.tt).toFinset) :
  O M A K req:=by
 unfold v0 at zp
 simp only [af,Bool.not_eq_true',beq_eq,ble_eq,i1,q6,
  decide_eq_true_eq,all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,ql⟩,qk⟩,hngoal⟩,qg⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have xf:target≠0:=fun he=>by simp [he] at ql
 have xe:target≠M:=fun he=>by simp [he] at qk
 let pairs:=r9 M target (List.range i2)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Q0 M target (List.range i2)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ i8 (e4 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (j3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,qt⟩,qs⟩,qn⟩,_⟩:=zg p hp
  have z0:target&&&p.1=h8&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,ze]
  refine ⟨ze,?_,?_,qn,?_⟩
  . rw [z0];intro he;simp [he] at qt
  . rw [z0];intro he;simp [he] at qs
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy qu qf;rw [<- i] at qf;let l:=v.filter (fun w=>decide (w.tt ∈ S));have zu:l ∈ v.sublists:=List.mem_sublists.mpr List.filter_sublist
 have z1:(l.map J.tt).Nodup:=by
  have qm:(l.map J.tt).Sublist (v.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zi.sublist qm
 have f:∀ w ∈ l,c9 M pairs lanes w:=fun w hw =>
  I6 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,mem_toFinset,mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xc⟩,rfl⟩;exact xc
  . intro qr;have zj:=zy qr;simp only [j3,mem_filter,mem_toFinset,mem_map] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,xa,qz⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 xa
    . exact absurd h1 qz
    . obtain ⟨w,qi,zk⟩:=List.mem_map.mp m;exact ⟨w,⟨qi,zk.symm ▸ qr⟩,zk⟩
 have hpor':l6 (e4 M) (f0 M) target 1 0 zs (l.map J.tt).toFinset:=zo ▸ qf;have htr':=m3 hpor'
 have zq:l.length <= K+1:=by
  have:=m4 htr';rw [toFinset_card_of_nodup z1,List.length_map] at this;omega
 have qq:=H7 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=E0 f (by omega)
 have z2:=k6 lanes.length (j8 K lanes) (e7 l) qq.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=t _ m;rw [qq.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:p7 (fun M'=>j3 M' A) lanes K 1 (k - e7 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have xn:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,qq.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,qj⟩:=List.mem_map.mp (zc w zl)
  have xb:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- qj,Nat.and_assoc,Nat.and_comm M _,xn.1]
  rw [xb]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have qp:(k - e7 l)&&&j=j:=by
  rw [zw];exact D2 (avM_fn:=fun M'=>j3 M' A) z z1 f zv htr' o
 have xm:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=A7 s f htr';rw [hl,x9] at h1
    have zt:0 < pairs.length:=by
     have qw:∃ b < i2,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply xf;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i2
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have qo:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,qo,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,x4] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     have qx:∃ b < i2,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply xe;apply ar;intro b
      by_cases hb':b < i2
      . by_cases y:M.testBit b=true
        . have xd:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [xd,y]
        . have qo:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,ap,qo,Bool.and_false]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,x4] at this;simp [hb'] at this;exact this
        rw [i,ap,y,Bool.and_false]
     obtain ⟨p,qn,xk,xj⟩:=qw;obtain ⟨q,xi,xh,xg⟩:=qx
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,P0,D9,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨qn,xk,xj⟩,q,⟨xi,xh,xg⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xl:u5 m60 j k K l=true:=by
  unfold u5;simp only [xm,ah,ai,af,ble_eq,beq_eq,i1];refine ⟨⟨⟨zq,qp⟩,?_⟩,?_⟩
  . rw [qg]
    cases qy:beq l.length (K+1)
    . simp only [ah];exact A7 s f htr'
    . simp only [ag];exact y7 s z1 f htr' o (Nat.beq_eq.mp qy)
  . split_ifs with h
    . rw [qg];exact O3 s z1 f htr' o h
    . rfl
 have zr:E5 M req l=true:=by
  simp only [E5,all_eq_true,i1,List.contains_iff_mem];intro r hr;have qv:=qu r hr;rw [<- zo] at qv;exact List.mem_toFinset.mp qv
 have zn:l ∈ v.sublists.filter (fun l=>E5 M req l&&u5 m60 j k K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,xl]⟩
 exact zz l zn zs o hpor'
theorem Qm {M target zc m60 m j K:ℕ} {lanes:List (ℕ×ℕ)} {e:List J}
  {A:List ℕ}
  (zp:v0 M target zc m60 m j K lanes e A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (zr:u5 m60 m j K e=true ->
   !i6 M target zc m60 m K true 0 (Nat.sub j (e7 e)) e=true) :
  O M A K A:=by
 unfold v0 at zp
 simp only [af,Bool.not_eq_true',beq_eq,ble_eq,i1,q6,
  decide_eq_true_eq,all_eq_true,ad,List.contains_iff_mem] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zi,r⟩,qf⟩,zz⟩,zu⟩,zo⟩,zh⟩,zv⟩,hK15⟩,zj⟩,
  f⟩,zk⟩,ze⟩,z0⟩:=zp
 have qq:target≠0:=fun he=>by simp [he] at qf
 have qp:target≠M:=fun he=>by simp [he] at zz
 let pairs:=r9 M target (List.range i2)
 have o:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Q0 M target (List.range i2)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ i8 (e4 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (j3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zf,qo⟩,qn⟩,qg⟩,_⟩:=zj p hp
  have z2:target&&&p.1=h8&&&p.1:=by
   rw [r,Nat.and_assoc,Nat.and_comm M p.1,zf]
  refine ⟨zf,?_,?_,qg,?_⟩
  . rw [z2];intro he;simp [he] at qo
  . rw [z2];intro he;simp [he] at qn
  . rw [z2];exact hL p hp
 have y:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zj p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S v zw qs zx;rw [<- r] at zx;let l:=e.filter (fun w=>decide (w.tt ∈ S))
 have qj:l=e:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z,zd⟩:=List.mem_map.mp (z0 w hw);have qr:=qs u z;rw [zd] at qr;exact decide_eq_true qr
 have k:∀ w ∈ e,c9 M pairs lanes w:=fun w hw=>I6 (zk w hw)
 have qi:(e.map J.tt).toFinset=S:=by
  rw [<- qj];ext x;simp only [l,mem_toFinset,mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qz⟩,rfl⟩;exact qz
  . intro qm;have zl:=zw qm;simp only [j3,mem_filter,mem_toFinset,mem_map] at zl;rcases zl with ⟨⟨u,z,rfl⟩,qx,qw⟩;rcases ze u z with (h0 | h1) | t
    . exact absurd h0 qx
    . exact absurd h1 qw
    . obtain ⟨w,zy,zm⟩:=List.mem_map.mp t;exact ⟨w,⟨zy,zm.symm ▸ qm⟩,zm⟩
 have hpor':l6 (e4 M) (f0 M) target 1 0 zs (e.map J.tt).toFinset:=qi ▸ zx;have htr':=m3 hpor'
 have zq:e.length <= K+1:=by
  have:=m4 htr';rw [toFinset_card_of_nodup f,List.length_map] at this;omega
 have ql:=H7 K lanes (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zn:=E0 k (by omega)
 have za:=k6 lanes.length (j8 K lanes) (e7 e) ql.1 zn.1 (fun idx i=>by
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have:=y _ t;rw [ql.2 idx i,(zn.2 idx i).1];have:=(zn.2 idx i).2;omega)
 have zg:p7 (fun M'=>j3 M' A) lanes K 1 (j - e7 e) e:=by
  rw [zv];refine ⟨za.1,fun idx i=>?_⟩
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have xi:=s _ t;have hlb:=y _ t;rw [za.2 idx i,ql.2 idx i,(zn.2 idx i).1];have hsl:=(zn.2 idx i).2;refine ⟨by omega,0,0,j3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,z,zd⟩:=List.mem_map.mp (z0 w hw)
  have qy:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zd,Nat.and_assoc,Nat.and_comm M _,xi.1]
  rw [qy]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have qk:(j - e7 e)&&&m=m:=by
  rw [zh];exact D2 (avM_fn:=fun M'=>j3 M' A) s f k zg htr' v
 have xh:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=A7 o k htr';rw [hl,x9] at h1
    have zt:0 < pairs.length:=by
     have qt:∃ b < i2,M.testBit b=true/\target.testBit b=true:=by
      by_contra zb;push Not at zb
      apply qq;apply ar;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i2
      . by_cases z1:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (zb b hb' z1)
        . have qh:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,ap,qh,Bool.and_false]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,x4] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,Bool.and_false]
     have qu:∃ b < i2,M.testBit b=true/\target.testBit b=false:=by
      by_contra zb;push Not at zb
      apply qp;apply ar;intro b
      by_cases hb':b < i2
      . by_cases z1:M.testBit b=true
        . have xa:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (zb b hb' z1)
           . rfl
          rw [xa,z1]
        . have qh:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,ap,qh,Bool.and_false]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,x4] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,Bool.and_false]
     obtain ⟨p,qg,xf,xe⟩:=qt;obtain ⟨q,xd,xc,xb⟩:=qu
     have t:(p,q) ∈ pairs:=by
      simp only [pairs,P0,D9,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       af,Bool.not_eq_true']
      exact ⟨p,⟨qg,xf,xe⟩,q,⟨xd,xc,xb⟩,rfl⟩
     exact List.length_pos_of_mem t
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xg:u5 m60 m j K e=true:=by
  unfold u5;simp only [xh,ah,ai,af,ble_eq,beq_eq,i1];refine ⟨⟨⟨zq,qk⟩,?_⟩,?_⟩
  . rw [zo]
    cases qv:beq e.length (K+1)
    . simp only [ah];exact A7 o k htr'
    . simp only [ag];exact y7 o f k htr' v (Nat.beq_eq.mp qv)
  . split_ifs with h
    . rw [zo];exact O3 o f k htr' v h
    . rfl
 have h1:=Ap (avM_fn:=fun M'=>j3 M' A) qq qp o s K true 0
  (j - e7 e) zs e f k zg hpor' v
 rw [<- zu,<- zo,<- zh] at h1;have h2:=zr xg;change !i6 M target zc m60 m K true 0 (j - e7 e) e=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem A6 {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:Z M target e m60 f h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:([⟨0,Nat.sub h (e7 (k0 M target lanes A)),k0 M target lanes A⟩]:List f7).all
   (fun s=>!i6 M target e m60 f K true s.ls s.pz s.ws)=true) :
  O M A K A :=
 Qm (P5 j) hL (fun _=>by simpa using i)
theorem Qo {K m:ℕ}
  (e:Y.all (fun x=>(land x a8==x)&&(x != 0)&&(x != a8))=true)
  (h:O a8 (B m) K (B m)) (zs:List ℕ) (hk:zs.length <= K) :
  ¬ l6 (e4 a8) (f0 a8) h8 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a8=x/\x≠0/\x≠a8:=by
  have hp:=List.all_eq_true.mp e x (I1 Y m x hx);simpa [af,i1,and_assoc] using hp
 have ht:h8&&&a8=h8:=Au.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=List.mem_toFinset.mp hx;have hp:=valid hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact List.mem_toFinset.mpr hx
theorem c0 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':N M A' k):N M A k:=Qs h h'
theorem a1 (am:ℕ) {M k:ℕ} (h:b6 M k):N M (B am) k:=Qb am h
theorem G9 {M k1 k2:ℕ} {A:List ℕ} (e:k1 <= k2) (h:N M A k2):N M A k1:=Qf e h
theorem a5 {M k:ℕ} (h:b6 M k):N M Y k:=h
theorem c6 {M k:ℕ} (h:N M Y k):b6 M k:=h
theorem b8 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:O M A' K req) (h2:O M A K (w::req)):O M A K req:=Ry w hA h1 h2
theorem b7 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:O M A K req'):O M A K req:=Ra e h
theorem n4 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K):O M A K req:=Pw req h
theorem j0 {M K:ℕ} {A:List ℕ} (h:O M A K []):N M A K:=N6 h
theorem q3 {a b:Bool} (h:(a&&b)=true):a=true:=(af a b ▸ h).1
theorem q8 {a b:Bool} (h:(a&&b)=true):b=true:=(af a b ▸ h).2
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=q3 (q3 (q3 h))
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=q8 (q3 (q3 h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=q8 (q3 h)
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=q8 h
def J3 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Z5 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ J3 M A<->x ∈ j3 M A:=by
 simp only [J3,j3,List.mem_filter,mem_map,mem_filter,mem_toFinset,
  af,Bool.not_eq_true',beq_eq,i1]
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
 (J3 M A).all (fun x=>(J3 M' A').contains (k4 xs x))
theorem X {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:U xs M M' A A'=true)
  (h:N M' A' k):N M A k:=by
 unfold U at e;simp only [af,beq_eq,i1,all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=Z9 xs M (h8&&&M) k 1 (j3 M A) hb;rw [hM,hT] at hb';apply h;apply A9 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Z5.mp (f x (Z5.mpr hx))
lemma P3:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(y0 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e
  unfold y0
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (I1 xs (m/2) x f),P3 xs (m/2) e.2⟩
  . exact P3 xs (m/2) e.2
def f8 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 beq (land M_sub a8) M_sub &&
 !beq (land h8 M_sub) 0 &&
 !beq (land h8 M_sub) M_sub &&
 ble K ((A.filter (fun u=>e9 M_sub u)).length+K_sub)
theorem g6 {M_sub K_sub K m:ℕ}
  (r:Y.all (fun x=>(land x a8==x)&&(x != 0)&&(x != a8))=true)
  (za:Y.Nodup)
  (e:f8 M_sub K_sub K (B m)=true)
  (hL:N M_sub (B m) K_sub) :
  O a8 (B m) K (B m):=by
 unfold f8 at e;simp only [af,Bool.not_eq_true',beq_eq,ble_eq,i1] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:h8&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:h8&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:h8&&&a8=h8:=Au.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&a8=x/\x≠0/\x≠a8:=by
  have hp:=List.all_eq_true.mp r x (I1 Y m x hx);simpa [af,i1,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [j3,mem_filter,mem_toFinset,mem_map] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx;have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=m3 n
 have j:∀ t ∈ (B m).toFinset,i4 M_sub (j3 M_sub (B m)) (t&&&M_sub):=by
  intro t o;have hu:=List.mem_toFinset.mp o
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=Z6 l z2 z1 zs 1 (B m).toFinset (j3 M_sub (B m)) z0 j;have s:(B m).Nodup:=P3 Y m za
 have i:((B m).toFinset.filter (fun w=>e9 M_sub w=true)) =
   ((B m).filter (fun w=>e9 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>e9 M_sub w=true)).card =
   ((B m).filter (fun w=>e9 M_sub w)).length:=by
  rw [i,toFinset_card_of_nodup (s.filter _)]
 have f:mc <= K_sub:=by omega
 exact hL (D8 zb f (le_refl 1))
def B0 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List f7
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List f7) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List f7) [] [⟨0,pz,l⟩]
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) true (p9 m60 l) (beq len K))
       (beq (b5 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List f7) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List f7)
       (Bool.rec (motive:=fun _=>List f7) []
        (B0 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List f7) []
       (H0 (Nat.sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List f7) []
         (H0 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List f7) []
           (B0 m60 e K req M ws sufsTl (Nat.succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (Nat.succ len) (K+1))
     om++incl)
    sufs
def u0 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List J):List f7 :=
 B0 m60 f K req M e (B8 true e) 0 h 0 []
lemma Sv (l1 l2:List J):e7 (l1++l2)=e7 l1+e7 l2:=by
 induction l1 with
 | nil=>simp [e7]
 | cons w ws ih=>change w.c+e7 (ws++l2)=(w.c+e7 ws)+e7 l2;omega
lemma Te {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:c9 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,testBit_xor,p4,p3];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma N8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (e:∀ w ∈ ws,c9 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r) :
  (b5 d ws).testBit r=false:=by
 rw [k7];simp only [List.any_eq_false];intro w hw;have h1:=Te (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,ap,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma Z8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:∀ w ∈ ws,c9 M pairs lanes w) (h:b5 false ws=2^pairs.length - 1) :
  b5 true ws=2^pairs.length - 1:=by
 apply ar;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k7,any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k7,any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,ap,af] at e;exact e.2
 . have i:pairs.length <= r:=by omega
   rw [N8 f r i,au];simp [hr]
lemma Z3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,c9 M pairs lanes w) (f:∀ w ∈ ws,c9 M pairs lanes w)
  (e:b5 true (l1++l2)=2^pairs.length - 1) :
  lor (b5 true l1) (b5 true ws)=2^pairs.length - 1:=by
 apply ar;intro r;change ((b5 true l1)|||(b5 true ws)).testBit r=_;rw [aq]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,x3,aq,ad] at hf;rcases hf with h1 | h2
   . rw [h1,ak]
   . rw [k7,any_eq_true] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(b5 true ws).testBit r=true:=by
      rw [k7,any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length <= r:=by omega
   rw [N8 h r j,N8 f r j,au];simp [hr]
lemma Qw {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K <= 15) (h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K)
  {p q:List J} (l:∀ w ∈ p,c9 M pairs lanes w) (n:∀ w ∈ q,c9 M pairs lanes w)
  (s:(p++q).length <= K+1)
  (hg:(j8 K lanes - e7 (p++q))&&&f9 lanes.length=f9 lanes.length) :
  (j8 K lanes - e7 p)&&&f9 lanes.length=f9 lanes.length:=by
 have t:=H7 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,c9 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=E0 m (by omega);have j:=E0 l (by simp at s;omega)
 have i:=k6 lanes.length (j8 K lanes) (e7 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=k6 lanes.length (j8 K lanes) (e7 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [w9 lanes.length _ i.1] at hg;rw [w9 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:g0 p idx <= g0 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [g0]
  | cons w ws ih=>simp only [List.cons_append,g0];exact Nat.add_le_add_left ih _
 omega
lemma Z4 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (zt:K <= 15) (zi:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,c9 M pairs lanes w) ->
   E5 M req (acc.reverse++l2)=true ->
   u5 (2^pairs.length - 1) (f9 lanes.length) (j8 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j8 K lanes - e7 (acc.reverse++l2),acc.reverse++l2⟩:f7) ∈
    B0 (2^pairs.length - 1) (f9 lanes.length) K req M ws (B8 true ws)
     acc.length (j8 K lanes - e7 acc.reverse) (b5 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold u5 at q;simp only [af,Bool.not_eq_true',ble_eq,beq_eq,i1] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:b5 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Z8 o hnc
  unfold B0
  have zh:(!acc.isEmpty&&beq (b5 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true (p9 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (b5 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d4,ac,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d4,↓reduceIte];have zs:acc.length=K:=Nat.beq_eq.mp h2;simp [zs] at zr;exact zr
   . simp only [d4,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [zh]
  change (⟨0,j8 K lanes - e7 acc.reverse,acc.reverse⟩:f7) ∈
   Bool.rec (motive:=fun _=>List f7) [] [⟨0,j8 K lanes - e7 acc.reverse,acc.reverse⟩]
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) true (p9 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (b5 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,c9 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:c9 M pairs lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,c9 M pairs lanes x:=fun x hx=>o x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have zl:∀ x ∈ acc.reverse++l2,c9 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold u5 at i;simp only [af,Bool.not_eq_true',ble_eq,beq_eq,i1] at i
  have l:b5 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Z8 zl hnc
  rw [Ss true (w::ws)];unfold B0;simp only [mem_append]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=List.any_eq_true.mp zd;have f:=List.all_eq_true.mp z1 r zm;rw [List.contains_iff_mem] at f;have zb:land r M=w.tt:=Nat.beq_eq.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [List.map_cons,List.nodup_cons] at zj;rw [List.map_append,mem_append] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (b5 true acc.reverse) (b5 true ws)=2^pairs.length - 1 :=
    Z3 hsub' h j l
   simp only [v,k,Nat.beq_refl,d4,ac,↓reduceIte]
   have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have u:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zf.sublist (u.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,c9 M pairs lanes x:=fun x hx=>by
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
    rw [reverse_cons,Sv];change e7 acc.reverse+(w.c+0)=_;omega
   have ze:Nat.sub (j8 K lanes - e7 acc.reverse) w.c =
     j8 K lanes - e7 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,c9 M pairs lanes x:=fun x hx=>by
    rw [reverse_cons,mem_append,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',c9 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(j8 K lanes - e7 (w::acc).reverse)&&&f9 lanes.length =
     f9 lanes.length:=by
    apply Qw zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (b5 true acc.reverse) w.s1=b5 true (w::acc).reverse:=by
    rw [reverse_cons,x3];change (b5 true acc.reverse)|||w.s1=(b5 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (b5 true (w::acc).reverse) (b5 true ws)=2^pairs.length - 1:=by
    apply Z3 hsub' m j;rw [n];exact l
   simp only [s,d4,↓reduceIte,y3,ze,i1,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [reverse_cons,append_assoc] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,c9 M pairs lanes x:=by
    simpa [reverse_cons,append_assoc] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
theorem Rp {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J}
  {A req:List ℕ}
  (za:v0 M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (zn:(u0 m60 j f K req M k).all
   (fun s=>!i6 M target z m60 j K true s.ls s.pz s.ws)=true) :
  O M A K req:=by
 have zv:=za;unfold v0 at za
 simp only [af,Bool.not_eq_true',beq_eq,ble_eq,i1,q6,
  decide_eq_true_eq,all_eq_true,ad,List.contains_iff_mem] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have qh:target≠0:=fun he=>by simp [he] at zt
 have qg:target≠M:=fun he=>by simp [he] at zr
 let pairs:=r9 M target (List.range i2)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Q0 M target (List.range i2)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ i8 (e4 p.1) (f0 p.1) (target&&&p.1) (p.2 - 1) 1 (j3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,qi⟩,_⟩:=t p hp
  have o:target&&&p.1=h8&&&p.1:=by
   rw [zq,Nat.and_assoc,Nat.and_comm M p.1,z1]
  refine ⟨z1,?_,?_,qi,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,c9 M pairs lanes w:=fun w hw=>I6 (zb w hw);apply Bb zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
 have zc:(⟨0,f - e7 l,l⟩:f7) ∈ u0 m60 j f K req M k:=by
  unfold u0;rw [zf,q,r]
  have h1:=Z4 zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [e7,b5] using h1
 have zd:∀ w ∈ l,c9 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map J.tt).Nodup:=m.sublist (i.map J.tt);have htr':=m3 hpor'
 have hcard_l:l.length <= K+1:=by
  have:=m4 htr';rw [toFinset_card_of_nodup zg,List.length_map] at this;omega
 have zw:=H7 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=E0 zd (by omega)
 have x:=k6 lanes.length (j8 K lanes) (e7 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:p7 (fun M'=>j3 M' A) lanes K 1 (f - e7 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have qj:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=List.mem_map.mp (z0 w (i.subset hw))
  have qf:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,Nat.and_assoc,Nat.and_comm M _,qj.1]
  rw [qf]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Ap (avM_fn:=fun M'=>j3 M' A) qh qg zk n K true 0
  (f - e7 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=List.all_eq_true.mp zn ⟨0,f - e7 l,l⟩ zc;change !i6 M target z m60 j K true 0 (f - e7 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem b3 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:Z M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:(u0 m60 e h K req M (k0 M target lanes A)).all
   (fun s=>!i6 M target f m60 e K true s.ls s.pz s.ws)=true) :
  O M A K req :=
 Rp (P5 j) hL i
theorem e1 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:Z M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (i:(u0 m60 e h K [] M (k0 M target lanes A)).all
   (fun s=>!i6 M target f m60 e K true s.ls s.pz s.ws)=true) :
  N M A K :=
 N6 (b3 j hL i)
theorem o9 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)}
  (j:Z M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,b6 p.1 (p.2 - 1))
  (i:(u0 m60 e h K [] M (k0 M target lanes Y)).all
   (fun s=>!i6 M target f m60 e K true s.ls s.pz s.ws)=true) :
  b6 M K :=
 Am (e1 j (fun p hp=>Rb (hL p hp)) i)
theorem N9 {M target e m60 h i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List J}
  (hI:f=k0 M target lanes A)
  (k:Z M target e m60 h i K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (j:([⟨0,Nat.sub i (e7 f),f⟩]:List f7).all
   (fun s=>!i6 M target e m60 h K true s.ls s.pz s.ws)=true) :
  O M A K A:=by
 subst hI;exact A6 k hL j
noncomputable abbrev v9 (h target e m60 f k:ℕ) (s:f7):Bool :=
 !i6 h target e m60 f k true s.ls s.pz s.ws
noncomputable abbrev R2 (h target e m60 f k:ℕ) (q:Bool×f7):Bool :=
 !i6 h target e m60 f k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev a4 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (u0 M60 GD BI K req M (k0 M T L A)).all (v9 M T NG M60 GD K)
theorem Sp {K m60 u:ℕ} {masks:List ℕ}
  (z1:Z a8 h8 u m60 0 0 K []=true)
  (v:Y.all (fun x=>(land x a8==x)&&(x != 0)&&(x != a8))=true)
  (z0:(u0 m60 0 0 K [] a8 (k0 a8 h8 [] Y)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,O a8 (B m) K (B m)) :
  b6 a8 K:=by
 have f:=P5 (A:=Y) z1;have z:=f;unfold v0 at f
 simp only [af,Bool.not_eq_true',beq_eq,ble_eq,i1,q6,
  decide_eq_true_eq,all_eq_true,ad,List.contains_iff_mem] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,t⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=r9 a8 h8 (List.range i2)
 have o:∀ w ∈ k0 a8 h8 [] Y,c9 a8 pairs [] w :=
  fun w hw=>I6 (j w hw)
 apply Am;apply N6;apply Bb z a3;intro l hl zs hz hp;obtain ⟨i,p⟩:=List.mem_filter.mp hl;have r:l.Sublist (k0 a8 h8 [] Y):=List.mem_sublists.mp i;obtain ⟨q,y⟩:=af _ _ ▸ p
 have n:(⟨0,0 - e7 l,l⟩:f7) ∈
   u0 m60 0 0 K [] a8 (k0 a8 h8 [] Y):=by
  unfold u0
  have h1:=Z4 (lanes:=[]) z2 (fun _ h=>by cases h)
   (k0 a8 h8 [] Y) [] l r
   (by simpa using k) (by simpa using o)
   (by simpa using q) (by simpa [t,f9,j8] using y)
  rw [t];simpa [e7,b5,f9,j8] using h1
 have h:=List.all_eq_true.mp z0 ⟨0,0 - e7 l,l⟩ n;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Qo v (every m hm) zs hz hp
abbrev aw:=[(46903593707,11)]
abbrev ax:=[(16357786575,11)]
abbrev ay:=[(906190902,9)]
abbrev az:=[(838864050,8)]
abbrev aF:=[(630456357,8)]
abbrev aN:=[(119304192,6)]
abbrev bc:=B 4094
abbrev bd:=B 4093
abbrev be:=B 3967
abbrev bf:=B 4031
abbrev bg:=B 4079
abbrev bh:=B 3583
abbrev bi:=B 2047
abbrev bj:=B 4091
abbrev bk:=B 3951
abbrev bl:=B 3839
abbrev bn:=B 3071
abbrev bo:=B 4087
abbrev bp:=B 4063
abbrev bq:=B 4023
abbrev br:=B 2031
abbrev bs:=B 2046
abbrev bt:=B 4029
abbrev bu:=B 2043
abbrev bv:=B 3965
abbrev bw:=B 3069
abbrev bx:=B 3966
abbrev bz:=B 2039
abbrev bL:=B 4030
abbrev bR:=B 3959
abbrev ca:=B 3551
abbrev cb:=B 3070
abbrev cc:=B 4015
abbrev cd:=B 3581
abbrev ce:=B 2015
abbrev cf:=B 3838
abbrev cg:=B 3582
abbrev ch:=B 4027
abbrev ci:=B 3963
abbrev cj:=B 3575
abbrev ck:=B 2045
abbrev cl:=B 3837
abbrev cm:=B 3063
abbrev cn:=B 3831
abbrev co:=B 3835
abbrev cp:=B 3579
abbrev cq:=B 3999
abbrev cr:=B 3567
abbrev cs:=B 3067
abbrev ct:=34905131040
abbrev cu:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cv:=2181570690
abbrev cw:=4363141380
abbrev cx:=1090785345
abbrev cy:=8726282760
abbrev cz:=1056964608
abbrev da:=0x7ffffffffffffffffffffffff
abbrev db:=67645734912
abbrev dc:=17452565520
abbrev dd:=0x7fffffffffffffff
abbrev de:=0xffffffffffffffffffffffff
abbrev df:=0xfffffffffffffff
abbrev dg:=16515072
abbrev dh:=0xfffffffffffffffffffffffffffffffffffffff
abbrev di:=0xffffffffffffffff
abbrev dj:=903089525
abbrev dk:=0xfffffffffffffffffffffffff
abbrev dl:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev dm:=258048
abbrev dn:=46892497643
abbrev dp:=16361779215
abbrev dq:=51266718703
abbrev dr:=29444015835
abbrev ds:=25082033600
abbrev dt:=920346678
abbrev du:=11537196
abbrev dv:=62596995576
abbrev dw:=55616474355
abbrev dx:=494143325
abbrev dy:=906194358
abbrev dz:=58902187446
abbrev ea:=46892497600
abbrev eb:=33814343711
abbrev ec:=0x20820820
abbrev ed:=357827925
abbrev ee:=16361718735
abbrev ef:=0x7ffffffff
abbrev eg:=251719695
abbrev eh:=0x20820820820
abbrev ei:=0x820820820
abbrev ej:=0x820820820820
abbrev ek:=664694823
abbrev el:=50478379055
abbrev em:=0x820820820820820820
abbrev en:=0x820820
abbrev eo:=766774125
abbrev ep:=255651855
abbrev er:=46892321515
abbrev es:=25087968704
abbrev et:=937390135
abbrev eu:=64340868800
abbrev ev:=49404373934
abbrev ew:=16110120975
abbrev ex:=45771
abbrev ey:=6122481159
abbrev ez:=0x20820820820820820820820820820820820820820820
abbrev fa:=616825861
abbrev fb:=286263664
abbrev fc:=45148539368
abbrev fd:=45147625704
abbrev fe:=10788818952
abbrev ff:=0xfffffffff
abbrev fg:=0xfffffffffffffc00c008008030010010018004003001000c00600600339e700082001040100400000
abbrev fh:=0xfffffffffffff0000000000000000000000000000000000000000000fffff00000000000000000000
abbrev fj:=0xfffffffffffff0000000000000000000000000000000000000000000339e700000000000000000000
abbrev fk:=0xc003801801c00fffffffff600c00c00e006003000e00e003001c0180201001c78d020801080020040
abbrev fl:=0xc003801801c00000000000600c00c00e006003000e00e003001c018020100e3871020801080020040
abbrev fm:=0xc003801801c00000000000600c00c00e006003000e00e003001c01802010000001020801080020040
abbrev fo:=0x9121251ffe8941280941242909104884484881220448448244892fff0060041020204208221080007
abbrev fp:=0x91212500008941280941242909104884484881220448448244892800001e041020204208221080078
abbrev fq:=0x912125000089412809412429091048844848812204484482448928000000041020204208221080000
abbrev fr:=0x4010808808402804802802ffe409fff2052027ffe2052029004404808841020810f80700060008204
abbrev fs:=0x401080880840280480280200240800120520200022052029004404808841020813041880190008204
abbrev ft:=0x401080880840280480280200240800120520200022052029004404808841020810000000000008204
abbrev fu:=0x2243ffe250128fff12824812022011009011004400900900897ff8250c000e0000408410442100380
abbrev fv:=0x22400002501280001282481202201100901100440090090089000025038001c000408410442101c00
abbrev fw:=0x224000025012800012824812022011009011004400900900890000250000000000408410442100000
abbrev fx:=1040445374
abbrev fy:=0x888124125fff092fff091048084044022045011bffe0250220090120001803800102104003004102
abbrev fz:=0x8881241240000920000910480840440220450118000025022009012000070070010210400c804102
abbrev ga:=0x88812412400009200009104808404402204501180000250220090120000000000102104000004102
abbrev gb:=0x404082082041441441fff805043023ffe820c085023fff410204208442080007008001c000182081
abbrev gc:=0x404082082041441441000805043022000820c085022000410204208442080008c080062000642081
abbrev gf:=0x404082082041441441000805043022000820c0850220004102042084420800000080000000002081
abbrev gg:=0x3800600600300300300701c3ffffffffe01c007001801c00e00300601042082000318e2004000810
abbrev gh:=0x3800600600300300300701c000000000001c007001801c00e003006010420820000e71c004000810
abbrev gi:=0x3800600600300300300701c000000000001c007001801c00e0030060104208200000000004000810
abbrev gj:=0x6001001000c00800c00c030030018019fffffffffffff001800801008200400000000199ce40408
abbrev gk:=0x6001001000c00800c00c03003001801800000000000000018008010082004000000000663180408
abbrev gl:=0x6001001000c00800c00c03003001801800000000000000018008010082004000000000000000408
abbrev gm:=0x1c00e00e00300700300300c00e006006003800c006003fffffffff0000100104040082010871c78
abbrev gn:=0x1c00e00e00300700300300c00e006006003800c006003000000000000010010404008201084e387
abbrev gp:=0x1c00e00e00300700300300c00e006006003800c0060030000000000000100104040082010840000
abbrev gq:=0x3ffe000000fff00000000000000000000000000000000007ff8000f800fc000000000000001f80
abbrev gr:=0x3ffe000000fff00000000000000000000000000000000007ff8000c000e0000000000000000380
abbrev gu:=6118179335
abbrev gv:=5572960263
abbrev gw:=1744871939
abbrev gx:=0x1ffe00000000000000000000000000000000000000000007ff007e00000000000000000007f
abbrev gy:=0x1ffe00000000000000000000000000000000000000000007ff0060000000000000000000007
abbrev gz:=16361779200
abbrev ia:=0x6006c16827037446452472892ca60c70d68e74f6506d16127536946556d671785f8a18e2
abbrev ib:=0x1fff000fff0000000000000000000003ffe0000000000000001f03f0000000000f800000
abbrev ic:=0x1fff000fff0000000000000000000003ffe0000000000000001803800000000003000000
abbrev ie:=0x10328940f59571b8a1
abbrev ig:=0xfffffffff000000000000000000000000000000000000000ffffc000000000000000
abbrev ii:=0xfffffffff0000000000000000000000000000000000000001c78c000000000000000
abbrev ij:=0xc00c008008030010010018004003001000c00600600cc61800082001040100400000
abbrev ik:=0xc00c008008030010010018004003001000c006006000000000082001040100400000
abbrev il:=29451093723
abbrev im:=0x820820820820820
abbrev io:=0x20820
abbrev ip:=0x7406016826437046c544630738834940a3cb3cc44d5d25d35d56d87598de8df8e1
abbrev iq:=0x4003413023833c44458867c778880984a8cb3cc40e59259459571871a71b85e8a0
abbrev ir:=40812150822
abbrev it:=352322901
abbrev iu:=221512525
abbrev iv:=16361717775
abbrev iw:=0x7fffffffffffff
abbrev ix:=0xfff000000001ffe0000000001fff00000000000000000fc00007e0007c0000
abbrev iy:=0xfff000000001ffe0000000001fff000000000000000007000001c000180000
abbrev iz:=218104653
abbrev ja:=0xffc001ffe0000007ffc0000000000000000000000003fc1f801f0000000
abbrev jb:=0xffc001ffe0000007ffc0000000000000000000000000f80700060000000
abbrev jc:=53990132144
abbrev jd:=42540625920
abbrev je:=42540466215
abbrev jf:=28237123608
abbrev jg:=28236054744
abbrev jh:=0x3ffffffffe0000000000000000000000000000000003fffe000000000
abbrev ji:=0x3ffffffffe000000000000000000000000000000000318e2000000000
abbrev jj:=956305017
abbrev jk:=42530402304
abbrev jl:=16357786575
abbrev jm:=15032442894
abbrev jn:=12247086
abbrev jo:=838864050
abbrev jp:=834931825
abbrev jq:=5577220103
abbrev jr:=4912055302
abbrev js:=0x5c04c14825035445858c67c778880984a88b58c4cd5ce48f5105518927d38d47958168577987d981a85b89c8dd8de8e08e18e2
abbrev jt:=0x20820820820820820820
abbrev ju:=57996217782
abbrev jv:=46903593707
abbrev jw:=46892494848
abbrev jx:=45147625664
abbrev jy:=25081939392
abbrev jz:=19646140864
abbrev ka:=10788798920
abbrev kb:=0x3404c14c21c37c464530648734830978a60b40c58d7ce78f8907117925537948958566d77d879989a85b81c89d81e85f8e2
abbrev kc:=0x2000816825038043852465076c854984a3cb54c6cd60e48f7905515126936546957d66d785881971a7db89c79d81e85f8e2
abbrev kd:=920128950
abbrev ke:=822086769
abbrev kf:=419432025
abbrev kg:=0x8020168250338480538628770858940a88b68c38d60e48f6907917126936546956167d781889975a7db79c8dd89e81f8e1
abbrev kh:=0x403411c26434c47c57c64472c87495ca8cb64c3cd74e6cf5508516d26537d46156d67978587598da8db7dc81d81e85f8e2
abbrev kk:=0x20820820820820
abbrev kl:=0x6807416026436c47053864473083493ca40b50c5cd48e4cf5505916127136947556566d769875975b75c81e8df8e18e2
abbrev km:=0x3404413023833c44051c62c72c82c92ca64c74d60e68f6d07114d25d35d45d55d67d88d979a81b85c89d85e81f8a08e1
abbrev kn:=0x1fffffffffffff0000000000000000000000001ffffc0000
abbrev ko:=0x1fffffffffffff000000000000000000000000199ce40000
abbrev kp:=0x1c02412822032c41856466c770868974a60b68c70d60e74f6506d17d28538948158d679771875975a71b85e81f8e08a1
abbrev kq:=0x1c02412822032c41856466c770868974a60b34c3cd40e40f4506927136147556566d771875975a71b7de85f8a08a18e2
abbrev kr:=9439524
abbrev ks:=0x400811c620734c38d6526936146d57167576986997de81f
abbrev kt:=0x401c13426434c47c57c62c74487495ca8cb8cc7cd8ce60f4907917d27938d46958d681765875975a75c85d81f8e2
abbrev ku:=0x401c13424c36447c57c62c74485c974a8cb8cc7cd8ce48f6107917d27938d48d569681765875975a75b89d81f8e1
abbrev kv:=687868521
abbrev kx:=357826581
abbrev ky:=286261592
abbrev kz:=207881733
abbrev la:=55616683200
abbrev lc:=44711283264
abbrev ld:=38168166435
abbrev lf:=20401095891
abbrev lg:=0x1446066476886c974a70b4505d68e2
abbrev lh:=5572919815
abbrev li:=5435892736
abbrev lj:=1744871936
abbrev lk:=5506389
abbrev ll:=0x401c634c4d26587de
abbrev lm:=0x20820820820820820
abbrev ln:=906190902
abbrev lp:=647651328
abbrev lq:=369190294
abbrev lr:=0x3c03413023834044458467c778880988a8cb38c3ce8127d38547958968d77987d981a85b89c8dd85e860
abbrev lu:=62595930304
abbrev lv:=58888031670
abbrev lw:=54005860592
abbrev lx:=46171077312
abbrev ly:=45098356776
abbrev lz:=45098355112
abbrev ma:=38168309795
abbrev mb:=25081939415
abbrev md:=22900901184
abbrev me:=15036056462
abbrev mf:=10738487304
abbrev mg:=0xfffe401401200200200400403ffea00901fffa800900900fff920140c00008204080e00060000e000
abbrev mh:=0xfffc000000000000000000003ffe000001fff8000000000fff800000f00000000003e001e0003e000
abbrev mi:=0xfffc000000000000000000003ffe000001fff8000000000fff800000c00000000000e00060000e000
abbrev mj:=0x3c007807803c03c03c0780ffc3c03e01e01e00f801e01e00f003c078120841040b050020808211020
abbrev ml:=0x3c007807803c03c03c07800003c03e01e01e00f801e01e00f003c0781208410408f90020808211020
abbrev mm:=0x3c007807803c03c03c07800003c03e01e01e00f801e01e00f003c0781208410408010020808211020
abbrev mo:=7518056448
abbrev mq:=0x2401401200200200400400000a0090000028009009000001201403000082040830001800030000
abbrev mr:=0x2401401200200200400400000a0090000028009009000001201400000082040800000000000000
abbrev ms:=0x20820820820820820820820820
abbrev mt:=839065650
abbrev mu:=637689894
abbrev mv:=617422855
abbrev mw:=617160710
abbrev mx:=604054534
abbrev my:=453097179
abbrev mz:=319967280
abbrev nd:=303185968
abbrev nf:=302139824
abbrev ng:=204251143
abbrev nh:=184594443
abbrev ni:=0xfffff
abbrev nj:=0x3404c14c26437c41c54465c75c87498ca48d48e60f7906125536546d58567576da81c85f860
abbrev nl:=5380022279
abbrev nm:=5371633671
abbrev nn:=4306018822
abbrev np:=20401095872
abbrev nq:=1744938496
abbrev nr:=1610613763
abbrev nt:=13962104832
abbrev nv:=0x6806c17426437046053863c744834940a30b44c44e7526536146d57166976d981e85f8e0
abbrev nx:=0x3c03413823034044458467c780878988a8cb7927d38148558968d78587d981a79b89c8dd
abbrev ny:=0x3063473883c940a44b
abbrev nz:=839068850
abbrev oa:=503441310
abbrev ob:=369188886
abbrev oc:=221511693
abbrev od:=0xfffffffff000000000000000000003ffff
abbrev oe:=0xfffffffff0000000000000000000031c78
abbrev og:=51400712
abbrev oh:=0x4003413c23833044458867c784880978a8cb7927d38148558968d77186da89e860
abbrev oi:=0x4003413823c34443057066476886c974a60b44c4505925d68987d981a85b8dc79d
abbrev oj:=0x400811446466876086c974a70b34c38d4506926136546d571675775c7de81f8e2
abbrev ol:=886259764
abbrev oo:=748945925
abbrev oq:=738305542
abbrev os:=56720624896
abbrev ot:=49404370990
abbrev ou:=49404185518
abbrev ov:=49085156160
abbrev ow:=41886314535
abbrev ox:=302139832
abbrev oy:=29444126400
abbrev oz:=20401173696
abbrev o0:=19647168960
abbrev o3:=16361717760
abbrev o6:=16110121920
abbrev pa:=0x7808818028437c48c53064073883c934a44b78c7cd80e84f8908d1593719
abbrev pb:=0xffc00000000000000000000000000000000000000003fc0000000000000
abbrev pc:=0xffc00000000000000000000000000000000000000003040000000000000
abbrev pd:=0x811446066876486c974a70b38d4506126536946d571675769975c81f8e2
abbrev pe:=0x8008110320620728950c48d4ce58f5505d14d251369869971b81e81f8a1
abbrev pf:=0x401c64cc48d50e54f5905d16587de
abbrev pg:=903303221
abbrev ph:=587345955
abbrev pk:=553650273
abbrev pl:=5440799744
abbrev pm:=369190272
abbrev pn:=357827904
abbrev po:=255652815
abbrev pp:=234881934
abbrev pt:=1207961091
abbrev pu:=119304640
abbrev pv:=119304199
abbrev pw:=0xffffffff
abbrev px:=46892494891
abbrev py:=41449684992
abbrev qf:=23628088726
abbrev qg:=23628087318
abbrev qh:=17828200
abbrev qi:=14180156224
abbrev qj:=11814044363
abbrev qk:=11811205131
abbrev ql:=11811160779
abbrev qm:=0x4c04815825435045c56466077086c968a74b7cc78d88e84f8108d1
abbrev qn:=0x800813863073483c940a44b50c48d4ce54f5905d169869981e81f
abbrev qo:=920350080
abbrev qp:=903086133
abbrev qq:=822083633
abbrev qr:=647651366
abbrev qs:=613163015
abbrev qt:=385971671
abbrev qu:=352322880
abbrev qv:=0x7406c16826437046054463c738834940a30b5d25538de85f
abbrev qw:=0x8120760c68d64e6cf7107516126536946d571675769981f
abbrev qx:=0x8008120620750c48d4ce54f5905d14d251369869981e81f
abbrev qy:=62159588928
abbrev qz:=59070443575
abbrev ra:=55848209664
abbrev rb:=53435436096
abbrev rc:=50176122926
abbrev rd:=47256177408
abbrev re:=40358903808
abbrev rf:=3408717
abbrev rg:=16357847055
abbrev rh:=15267323918
abbrev ri:=11995754496
abbrev rj:=11811205824
abbrev rk:=0x8629249248648e3
abbrev rl:=0x4c03427c36441c55c64488c974a50c80f69079561689b
abbrev rm:=0x259a4a26964966a259e79238e38e38a38a59669a69a6
abbrev rn:=0x1041001041041041040000000000040000001041000
abbrev ro:=0x1040040040001040041000000041000001041040001
abbrev rp:=0x1000040041001040041000000001000001040040001
abbrev rq:=0x1000040000000000041001001000000000000000041
abbrev rr:=920125494
abbrev rt:=886050048
abbrev ru:=872418612
abbrev rv:=647495718
abbrev rx:=637692326
abbrev ry:=613416996
abbrev rz:=51531808
abbrev sc:=494260253
abbrev sd:=436207642
abbrev se:=238551950
abbrev sf:=10117158
abbrev sg:=0x41000040000000000040040000040000001000041
abbrev sh:=0x401031c628934c40f4d25957d879981a89b85c8dd
abbrev si:=0x40000000040041001040040000000001001000000
abbrev sj:=0x40000000001000000040000001000041040001001
abbrev sk:=1215038979
abbrev sl:=0x1041001040001000001001000001040040001000
abbrev sn:=0x41000000041000040000040001000000040040
abbrev so:=0x40000000000000000041000000000001000040
abbrev sp:=0x1000040000001001000040001000000001040
abbrev sq:=0x1000001040040000000000000000000041000
abbrev sr:=66537902080
abbrev ss:=58902187392
abbrev su:=58888252854
abbrev sv:=46892321472
abbrev sw:=44023417408
abbrev sx:=41610
abbrev sy:=40802344960
abbrev s2:=37581107200
abbrev s3:=35987263488
abbrev s4:=33814216735
abbrev s5:=31625170944
abbrev s6:=29444124699
abbrev s7:=23622321536
abbrev s8:=16357847040
abbrev s9:=15270937472
abbrev ta:=15270936576
abbrev tb:=11998593035
abbrev tc:=11995754507
abbrev td:=11811160768
abbrev te:=0x7fffffffffffffffffffffffffffffffffff
abbrev tf:=0x7807c18028438848c578c7cd80e84f8908d1
abbrev tg:=0x6066476886c970a74b6126536946d5716757
abbrev th:=0x1031442892ca40f4505955d671b75c8a18e2
abbrev ti:=920350134
abbrev tj:=839068800
abbrev tk:=834931776
abbrev tm:=704817792
abbrev tn:=630456357
abbrev tp:=620757029
abbrev tq:=443025050
abbrev tr:=436209306
abbrev ts:=374865942
abbrev tu:=369100182
abbrev tv:=3461133
abbrev tw:=285214832
abbrev tx:=285213777
abbrev ty:=218157069
abbrev tz:=201367559
abbrev ua:=119304192
abbrev ub:=0x40041041041001041
abbrev uc:=7633662400
abbrev ud:=7633661952
abbrev ue:=6444024192
abbrev uf:=0x1000000000040000
abbrev ug:=9584676
abbrev uh:=85197120
abbrev ui:=50352136
abbrev uj:=0x7406416826c37046052c644c5d28de
abbrev uk:=920128896
abbrev ul:=783813550
abbrev um:=721599211
abbrev uo:=721596459
abbrev uq:=469763868
abbrev ur:=419430425
abbrev ut:=385971648
abbrev uu:=301991058
abbrev uv:=178923
abbrev uw:=51266718656
abbrev ux:=49392312366
abbrev uy:=47256354816
abbrev uz:=45098352680
abbrev va:=40812306470
abbrev vb:=36558753792
abbrev vc:=36558602272
abbrev vd:=33806217247
abbrev ve:=31632773120
abbrev vf:=26843547200
abbrev vg:=22554169344
abbrev vh:=20719940800
abbrev vi:=19646120400
abbrev vj:=16110060495
abbrev vk:=15270937486
abbrev vl:=14176748352
abbrev vm:=11995709451
abbrev vn:=11811205835
abbrev vo:=0x228a28a28a1965965965962923
abbrev vp:=0x218a28a28a1965965965962923
abbrev vq:=3994575
abbrev vr:=0x3ffff
abbrev vs:=79059
abbrev vt:=7635496960
abbrev vu:=7635468736
abbrev vv:=7635468288
abbrev vw:=5981872128
abbrev vx:=5981863943
abbrev vy:=5435819015
abbrev vz:=4306018310
abbrev wc:=37449
abbrev wd:=3221237952
abbrev we:=13634868
abbrev wf:=12848241
abbrev wg:=1057226751
abbrev wh:=0x8a28a28a1965965965962923
abbrev wi:=0x820820820820820820820820
abbrev wj:=0x208a28a4924921864924924
abbrev wk:=0x20820820820820820820820
abbrev wl:=905973174
abbrev wm:=889409589
abbrev wn:=886050100
abbrev wo:=851971250
abbrev wp:=838864000
abbrev wq:=838860850
abbrev wr:=805503024
abbrev wt:=784001920
abbrev wu:=671090177
abbrev wv:=637534246
abbrev ww:=630458725
abbrev wx:=603987974
abbrev wy:=587348195
abbrev wz:=570566784
abbrev xd:=549716993
abbrev xe:=503439390
abbrev xf:=469876764
abbrev xg:=391999511
abbrev xh:=357912597
abbrev xi:=335627520
abbrev xj:=318771416
abbrev xk:=301992112
abbrev xl:=286261584
abbrev xm:=285214840
abbrev xn:=238551040
abbrev xo:=234938368
abbrev xp:=221511680
abbrev xq:=218103821
abbrev xr:=204251655
abbrev xt:=134325763
abbrev xu:=0x8a28a4924921864924924
abbrev xv:=0x820820820820820820820
abbrev xw:=0x228a49249a69a68618a4
abbrev xx:=0x218668a48619268a38e6
abbrev xy:=0x218628a49269a69a59a6
lemma g3:Y.all (fun x=>(Nat.land x a8==x)&&(x != 0)&&(x != a8))=true:=by decide +kernel
lemma g7:Y.Nodup:=by decide +kernel
abbrev Pt:List (ℕ×ℕ):=[]
abbrev Pu:List (ℕ×ℕ):=[]
abbrev Pv:=[(pn,6),(it,6),(kx,6),(lk,6)]
abbrev Ot:List (ℕ×ℕ):=[]
abbrev Ou:=aN
abbrev Ov:=[(md,6),(oz,6),(ud,6),(pm,6),(vh,7),(uc,7),(ut,7)]
abbrev Ow:List (ℕ×ℕ):=[]
abbrev Ox:=[(s3,5),(lx,7)]
abbrev Oy:List (ℕ×ℕ):=[]
abbrev Oz:=[(td,5)]
abbrev Pa:=[(wz,5),(sv,7)]
abbrev Pb:List (ℕ×ℕ):=[]
abbrev Pc:List (ℕ×ℕ):=[]
abbrev Pd:=[(kr,5)]
abbrev Ix:=[(wp,5),(wr,5),(tj,7)]
abbrev Fh:=[(lc,6),(ri,6),(sv,7),(lx,7),(tm,5),(jw,9),(rj,7)]
abbrev Fi:=[(lc,6),(ri,6),(sv,7),(lx,7),(tm,5)]
abbrev Pe:List (ℕ×ℕ):=[]
abbrev Pf:=[(sf,5)]
abbrev Pg:=[(wq,5)]
abbrev Ph:=[(ph,8)]
abbrev Pi:=[(jy,9)]
abbrev Pj:=[(s2,5)]
abbrev Pk:=[(md,7),(uc,7),(pm,6)]
abbrev Pl:=[(md,7),(s7,5),(np,5)]
abbrev Pm:List (ℕ×ℕ):=[]
abbrev Ha:=[(jy,8),(23622411648,7),(vh,7),(ut,7)]
abbrev Hb:=[(uc,7),(np,5),(md,7),(qu,5),(oz,7),(wd,5)]
abbrev Hc:=[(md,7),(jy,8),(s7,5),(np,5),(qu,5)]
abbrev Hd:=[(tq,8),(tb,7),(qj,7),(dr,10)]
abbrev He:=aw
abbrev Hf:=[(715,4)]
abbrev Hg:=[(kf,7),(tr,7),(vs,7),(nh,7)]
abbrev Hh:=[(ob,7),(kx,7),(pv,8)]
abbrev Hi:=[(jl,10),(vj,10)]
abbrev Hj:=[(ex,7)]
abbrev Hk:=[(nh,7),(uo,8),(kv,7),(uv,8)]
abbrev Hl:List (ℕ×ℕ):=[]
abbrev Hm:=[(rf,7),(iz,7)]
abbrev Hn:=[(ou,10),(o3,9)]
abbrev Ho:=aw
abbrev Hp:List (ℕ×ℕ):=[]
abbrev Hq:List (ℕ×ℕ):=[]
abbrev Hr:=[(754977645,9)]
abbrev Hs:List (ℕ×ℕ):=[]
abbrev Ht:=aF
abbrev Hu:=[(ww,9)]
abbrev Hv:List (ℕ×ℕ):=[]
abbrev Eu:=[(tp,5),(xq,5),(uh,5),(kv,7),(rf,6),(iz,6),(tn,8),(2665,5),(pk,5)]
abbrev Ev:=[(tp,5),(xq,5),(uh,5),(kv,7),(rf,6),(iz,6)]
abbrev Hw:=[(ov,10)]
abbrev Hx:=[(uw,11),(eo,10)]
abbrev Hy:=[(qi,9)]
abbrev Hz:=[(tr,7),(kf,7),(29444014107,8),(lf,7)]
abbrev Ia:=[(kf,8)]
abbrev Ex:=[(kf,7),(tr,7),(uu,5),(sd,5),(ql,7),(vm,7)]
abbrev Ey:=[(kf,7),(tr,7),(uu,5),(sd,5)]
abbrev Ib:=[(dr,10)]
abbrev Ic:=aw
abbrev Id:=[(qj,7),(tb,7),(27269531200,7),(tq,7),(dr,9)]
abbrev Ie:List (ℕ×ℕ):=[]
abbrev If:=[(ua,6),(xo,5),(xn,5),(nh,6),(pv,7)]
abbrev Ig:=[(ua,6),(xp,5)]
abbrev Ih:=aN
abbrev Ii:=[(pv,8)]
abbrev Ij:=[(nh,6),(ua,6),(tv,6),(ty,6),(pv,7)]
abbrev Ik:List (ℕ×ℕ):=[]
abbrev Il:=[(tp,5),(pv,7)]
abbrev Im:=aN
abbrev In:=[(sf,5),(ua,6),(lp,6),(ph,6)]
abbrev Em:=[(me,8),(qj,7),(er,9),(lc,6),(ld,6),(ir,6),(kv,6),(pp,6),(iz,6),(rd,6),(jv,10),(je,9),(iv,9),(ul,9),(eo,9),(ov,9),(se,9)]
abbrev Lj:=[(jy,9)]
abbrev Lf:List (ℕ×ℕ):=[]
abbrev Lk:=[(np,5),(jy,8),(374867328,7),(vu,8)]
abbrev Jm:=[(tu,7),(pm,7)]
abbrev Ll:=[(22906406208,9)]
abbrev Lm:=[(qu,5),(md,7),(np,5),(s7,5),(vu,8)]
abbrev Fj:=[(me,8),(qj,7),(er,9),(lc,6),(ld,6),(ir,6),(kv,6),(pp,6),(iz,6),(rd,6),(jv,10),(je,9),(iv,9),(ul,9),(eo,9),(ov,9),(ou,10)]
abbrev Fk:=[(me,8),(qj,7),(er,9),(lc,6),(ld,6),(ir,6),(kv,6),(pp,6),(iz,6),(rd,6),(jv,10),(je,9),(iv,9),(ul,9),(eo,9),(ov,9)]
abbrev Io:=[(it,6),(ut,7),(352407573,6),(vs,6),(lq,8)]
abbrev Ip:List (ℕ×ℕ):=[]
abbrev Iq:=az
abbrev Ir:=[(jp,9)]
abbrev Is:=[(s2,5),(s3,5),(38168309760,8),(sy,5)]
abbrev It:=[(jk,10)]
abbrev Iu:=aF
abbrev Iv:=aF
abbrev Jj:=[(ke,6),(tk,5),(wf,5)]
abbrev Iw:=[(ed,8),(kx,6),(uh,5),(tp,5),(jp,7)]
abbrev Iz:=[(mo,7),(jk,9),(lp,6)]
abbrev Jd:=[(pn,7),(qp,9)]
abbrev Er:=[(it,6),(kx,6),(kr,5),(ed,8),(ry,5),(3185,5),(pk,5),(qq,5),(we,7),(ke,8)]
abbrev Fl:=[(it,6),(kx,6),(kr,5),(ed,8),(ry,5),(3185,5),(pk,5),(qq,5),(we,7),(tn,8)]
abbrev Fm:=[(it,6),(kx,6),(kr,5),(ed,8),(ry,5),(3185,5),(pk,5),(qq,5),(we,7)]
abbrev Je:List (ℕ×ℕ):=[]
abbrev Jf:List (ℕ×ℕ):=[]
abbrev Jg:=[(nh,7),(ty,6)]
abbrev Jh:=[(qp,9)]
abbrev Ez:=[(kf,7),(qq,5),(pk,5),(3185,5),(2665,5),(kv,7),(ur,5),(ke,8)]
abbrev Fa:=[(kf,7),(qq,5),(pk,5),(3185,5),(2665,5),(kv,7),(ur,5)]
abbrev Ji:=[(889195893,9)]
abbrev Ei:=[(ed,8),(lk,7),(it,6),(kx,6),(ke,6),(tk,5),(wf,5),(rt,6),(ru,6),(wn,8),(jp,7),(kr,5)]
abbrev Ej:=[(ed,8),(lk,6),(it,6),(kx,6),(ke,6),(tk,5),(wf,5),(rt,6),(ru,6),(wn,8),(jp,7)]
abbrev Ff:=[(py,6),(ir,6),(os,9),(ju,9),(lv,9),(kd,10)]
abbrev Fg:=[(py,6),(ir,6),(os,8),(ju,9),(lv,9),(kd,10)]
abbrev Iy:=[(wd,5),(sw,5),(rj,7),(lc,7),(jw,9)]
abbrev Ja:=[(lv,10),(kd,10)]
abbrev Jb:=[(rr,9),(ju,10)]
abbrev Jc:=[(py,6),(ir,6),(lv,9),(ue,5),(37077647394,5),(19327354002,5),(kd,10),(qg,6),(ss,9),(qf,8),(23628087296,4)]
abbrev Es:=[(os,8),(qf,8),(ss,9),(lv,9),(ju,9),(py,6),(ir,6),(qg,6),(23628088704,7),(ra,6),(kd,10)]
abbrev Et:=[(os,8),(qf,8),(ss,9),(lv,9),(ju,9),(py,6),(ir,6),(qg,6),(ra,6),(kd,10)]
abbrev Jk:=[(kf,7),(kx,6),(ur,5),(iu,9),(lk,7),(477102108,6)]
abbrev Jl:=[(ve,10),(gz,10)]
abbrev Jn:=[(ol,9)]
abbrev Jo:=[(rr,9)]
abbrev Jp:=ay
abbrev Fd:=[(ol,8),(ry,5),(ug,5),(14377014,8),(ts,6),(ln,8),(qr,9)]
abbrev Fe:=[(ol,8),(ry,5),(ug,5),(14377014,8),(ts,6),(ln,8)]
abbrev Jq:=[(gz,10),(sc,10)]
abbrev Jr:=[(o3,9),(511180830,9)]
abbrev Js:=[(xe,9),(25082032151,10)]
abbrev Jt:=[(eg,9),(sc,10)]
abbrev Ju:=[(pp,6),(pu,7),(ep,9),(ex,6),(715,4),(iz,6),(58254,6)]
abbrev Jv:=[(eg,9),(14180208640,9)]
abbrev Jw:=[(o3,9),(rh,9)]
abbrev Jx:=[(it,8)]
abbrev Jy:=[(iu,9)]
abbrev Ew:=[(lk,6),(iz,6),(qu,5),(tx,5),(it,7),(uq,7),(ed,9)]
abbrev Fn:=[(lk,6),(iz,6),(qu,5),(tx,5),(it,7),(uq,7),(pn,7)]
abbrev Fo:=[(lk,6),(iz,6),(qu,5),(tx,5),(it,7),(uq,7)]
abbrev Jz:=[(rg,10),(gz,10)]
abbrev Ka:=[(gz,10),(rg,10)]
abbrev Kb:=[(gz,10)]
abbrev Kc:=[(o3,9)]
abbrev Kd:=[(rh,9)]
abbrev Ke:=[(eg,9)]
abbrev Ek:=[(ud,6),(vv,6),(ty,6),(ri,6),(nh,6),(ep,9),(iv,9),(ta,6),(jm,6),(nt,6),(mo,6),(tc,8),(s8,8),(vt,8),(gz,10)]
abbrev El:=[(ud,6),(vv,6),(ty,6),(ri,6),(nh,6),(ep,9),(iv,9),(ta,6),(jm,6),(nt,6),(mo,6),(tc,8),(s8,8),(vt,8)]
abbrev En:=[(qg,6),(s5,8),(vg,7),(xf,6),(ob,6),(xh,8),(s6,9),(s4,10),(dp,11)]
abbrev Eo:=[(qg,6),(s5,8),(xf,6),(ob,6),(xh,8),(s6,9),(s4,10),(dp,11)]
abbrev Kf:=[(ma,9),(er,10)]
abbrev Kg:=[(uh,5),(lk,6),(kx,6)]
abbrev Kh:=[(wv,5)]
abbrev Ki:=[(er,10)]
abbrev Kj:=az
abbrev Kk:=[(ru,6),(nz,9),(pm,7),(xi,5),(mu,7)]
abbrev Kl:=ay
abbrev Km:=ay
abbrev Kn:=[(ln,8),(uu,5),(ob,6),(ru,6),(3250,5),(91542,7)]
abbrev Ko:=[(er,10),(px,10)]
abbrev Kp:=[(ea,10),(er,10)]
abbrev Kq:=[(jw,9)]
abbrev Kr:=[(px,10)]
abbrev Ks:=[(er,10)]
abbrev Kt:List (ℕ×ℕ):=[]
abbrev Ku:=[(ma,9)]
abbrev Kv:=[(tc,8),(ph,6),(uo,8),(ea,9),(lc,6),(er,9),(tm,5),(vn,8)]
abbrev Kw:=[(qr,9),(855846963,9)]
abbrev Kx:=[(qp,9),(rr,9)]
abbrev Ky:=[(wm,9),(dt,10)]
abbrev Kz:=[(dt,10),(pg,10)]
abbrev La:=[(vs,6),(ex,6)]
abbrev Ep:=[(ln,8),(ob,6),(ts,6),(ph,6),(lp,6),(ek,9),(pg,10),(qr,9)]
abbrev Eq:=[(ln,8),(ob,6),(ts,6),(ph,6),(lp,6),(ek,9),(pg,10)]
abbrev Lb:=[(rf,7),(wc,5),(ex,7),(tv,7),(58254,6)]
abbrev Lc:=[(jy,8),(it,7),(lf,7)]
abbrev Ld:=[(wp,5)]
abbrev Le:=[(nh,6),(vs,6),(ex,6),(715,4),(112347,7),(419532825,6),(kf,6),(436315802,7)]
abbrev Lg:=[(40812306432,7),(ir,6),(uy,7),(ux,8)]
abbrev Lh:=[(ue,5),(xn,5),(ta,6)]
abbrev Li:=[(va,9)]
abbrev Bz:=[(uo,8),(ol,8),(me,8),(20401173715,8),(s5,8),(er,9),(ea,9),(dq,12),(dz,11),(eb,12),(dn,11),(su,11),(1039404925,11),(sr,11),(1056444350,11),(jd,10),(973319808,7),(112347,7),(es,9),(oz,6),(vn,8),(32723437440,9),(il,10),(s6,9),(qf,8),(ke,6),(s4,10),(s8,8),(my,9)]
abbrev Ca:=[(lp,8),(wz,5),(uk,9),(pm,7),(tj,7)]
abbrev Cb:=ax
abbrev Cc:=[(ld,8),(rv,8),(re,8)]
abbrev Cd:=[(iv,11)]
abbrev Ce:=[(rv,8),(re,8)]
abbrev Cf:=[(iv,11)]
abbrev Cg:=[(ql,8),(15032386446,8),(vl,7),(iz,7),(715,5)]
abbrev Ch:=ax
abbrev Ci:=[(td,5),(13962052416,8),(nt,8),(15032443776,7)]
abbrev Cj:=ax
abbrev Ck:=[(vl,7),(iu,9),(jl,10),(vj,10),(td,5),(715,5),(3670030,5),(14176747520,5),(pp,7),(ql,7),(vm,7),(se,9),(qi,9)]
abbrev Cl:=[(va,9)]
abbrev Cm:=[(ou,10)]
abbrev Cn:=[(me,9)]
abbrev Co:=[(5768598,7)]
abbrev Cp:=[(12250030,10)]
abbrev Cq:=[(rd,6),(ir,7)]
abbrev Cr:=[(tm,5),(647653760,8)]
abbrev Cs:=[(kd,10),(pg,10),(dj,10),(sr,11),(dq,12),(dp,11),(57996438966,11),(il,10),(qf,8),(38177341475,7),(44722196480,7),(tb,7)]
abbrev Ct:=[(es,10),(mb,10),(dj,10),(il,11),(dn,11),(ou,10),(ju,10),(rf,6),(ra,6),(lk,6)]
abbrev Cu:=[(s2,5),(mo,6),(sy,5)]
abbrev Cv:=[(jm,8)]
abbrev Cw:=[(mo,7),(jm,7)]
abbrev Cx:=[(qk,8)]
abbrev Fb:=[(jm,7),(mo,6),(qk,7),(nt,6),(tv,6)]
abbrev Fc:=[(jm,7),(tv,6),(mo,6),(nt,6),(qk,7)]
abbrev Cy:=[(sy,5),(46171074603,8),(ow,9),(ew,10)]
abbrev Cz:=[(dt,10),(sr,11),(px,10),(wm,9),(jm,7),(gz,10),(qz,11),(qt,9)]
abbrev Da:=[(58888252800,10),(dj,10),(6125015,10),(5768598,7),(vg,7),(lk,7),(57797726208,9),(ds,10),(dr,10),(ra,6)]
abbrev Db:=[(ve,10),(jd,10),(su,11),(uy,7),(jw,9),(qi,9),(o6,10),(oz,6)]
abbrev Dc:=[(vq,10),(dx,10),(sc,10),(dy,10),(jj,9),(vs,7)]
abbrev Dd:=[(wr,5),(ol,8),(lq,8),(qr,9),(xi,5),(lp,7),(kd,10),(dy,10),(tj,7),(nz,9),(100688256,5),(qo,10),(dt,10)]
abbrev De:=[(it,8),(jy,9),(lf,8)]
abbrev Df:=[(oy,11)]
abbrev Dg:=[(ke,8),(rb,8),(3250,5)]
abbrev Dh:=[(la,11)]
abbrev Di:=[(jo,8),(3185,5),(pk,5),(qq,5),(wq,5),(ke,8),(54760836339,8),(587202595,5),(ld,7)]
abbrev Dj:=[(la,11)]
abbrev Dk:=[(sw,5),(np,5),(rj,7),(ea,10),(rb,8),(vf,5),(822086720,5),(oy,10)]
abbrev Dl:=[(lf,8)]
abbrev Dm:=az
abbrev Dn:=[(np,5),(lf,7),(tx,5),(3250,5)]
abbrev Do:=[(rj,7),(sw,5),(vf,5),(jw,9),(oy,10),(27263078400,7),(qy,9),(la,10)]
abbrev Dp:=[(mu,8),(tj,7),(lq,9),(jo,8)]
abbrev Dq:=[(dy,11)]
abbrev Dr:=[(oc,8),(rf,6),(lk,6),(pn,6),(425985625,8),(xp,5),(ed,9)]
abbrev Ds:=[(oa,11)]
abbrev Dt:=[(wl,10)]
abbrev Du:=[(mt,8),(lp,7),(rv,8),(ol,8)]
abbrev Dv:=[(oa,11)]
abbrev Dw:=[(wv,5),(xo,5),(ob,6),(sd,5),(704815104,5),(2730,5),(3250,5),(704645802,7),(704815146,7),(973082298,9),(771940398,9),(oa,10),(dy,10)]
abbrev Dx:=[(fx,12)]
abbrev Dy:=[(ot,10)]
abbrev Dz:=[(ot,10)]
abbrev Ea:=[(11980845,9)]
abbrev Eb:=[(ir,6),(ux,8),(46182346795,9),(38664290304,5),(ug,5),(ow,9)]
abbrev Ec:=[(pg,10),(ek,10),(jd,10),(jv,11),(su,11),(ma,9),(dt,10),(qz,11),(s3,5),(ru,6),(uv,8),(kd,10)]
abbrev Ed:=[(wc,5),(iz,7),(eg,9),(iu,9),(vq,10),(se,9),(234939278,9)]
abbrev Ee:=[(s9,9),(ue,5),(me,9),(238551054,8)]
abbrev Ef:=[(xe,9),(22900985856,8),(20401172499,7)]
abbrev Eg:=[(tk,5)]
abbrev Eh:=[(qp,9),(lk,7),(pn,6),(rt,7),(jp,9)]
lemma b9:((((((((((U (V 0x6406c16827037446051c62472892ca6cc70d68e74f6106514d25535955d671875971b75c7de85f8a18e2) pn du Y Y)&&(U (V kq) it du Y Y))&&(U (V 0x5804814c25035445c57066076486896ca74b54c58d48e4cf5105d16d271361465569675789e89f8a08a1) kx ex Y Y))&&(U (V pe) lk ex Y Y))&&((((U (V 0x3c02416c25435448453063076084893ca78b38c60d68e50f6d08116126936546956167d781879975a7db85c8dd7de8608e2) uo ed Y Y)&&(U (V ip) ol ed Y Y))&&(U (V sh) me ed Y Y))&&(U (V 0x400811c62074cc50d48e54f5905d15125137d881979a85b89c8dd81e81f) 20401173715 ed Y Y)))&&((((U (V 0x6c00c13c22438445456066c730860978a48b64c60d60e6cf7d04d16926d36146558166177188597da79b89c81d81e85f8e2) s5 ed Y Y)&&(U (V kp) md du Y Y))&&(U (V 0x8008417828838c47c52062472892ca78c88d80e8cf7d08518128d37947d58568977987d981a85b89c8dd81e85f8a18e2) oz du Y Y))&&(U (V 0x3c04013423834443056c670764868974a60b38c44d40e44f8528937d48158d679769875971a75b81e8df8a08e1) ud du Y Y)))&&((((U (V ia) pm du Y Y)&&(U (V 0x6c07016826437446053c640738834944a30b64c74d68e70f6106d15525935955d67586d975b75c85e89f8a18e2) ua du Y Y))&&(U (V 0x401011021036467076086896ca74b70c6cd64e60f6907516d26937146556167577d889979a81b85c8dd) vh pu Y Y))&&(U (V 0x8120760c68d64e6cf7107517928137d48558968d7) uc pu Y Y)))&&(((((((U (V 0x2403c16c254484530760848a78b64e4d07d171489781d) ut pu Y Y)&&(U (V km) er ds Y Y))&&(U (V 0x7401412c28c35c444560674760878948a30b64c44d74e7cf4d06926536148156167576d88d979a85b81c7dd81e8a1) s3 2665 bi bc))&&(U (V 0x2003818028035046852c64478c86895ca74b44c7ce7cf4d06516927d38548158166d775879a8db79c8de8a0) lx pu Y Y))&&((((U (V 0xc03c12425436c48453c63473484c964a7cb4cc38d50f6908115526167976d869989d85e81f) td kr bh bc)&&(U (V 0x3404c26437c41c54465c87498ca48e60f79069581685c) wz 2665 be bc))&&(U (V 0x2006818028033845051c66477c868934a4cb4cc74d8ce50f4505d16926d385481585681765879a7db7dc79d8a08e1) sv pu Y Y))&&(U (V 0x7c08017828438848c51c620780c78d7ce84f8908d16526936146d57167577987d981a85b89c8dd81e81f) lc du Y Y)))&&((((U (V 0x8008817828438c47c56867076086c974a64b78c8cd80e84f7d08918127d37948558968d775975c89f8e2) ri du Y Y)&&(U (V 0x3003c13423834044453063873c834940a44b6126d36546957167576996da85f860) tm sf Y Y))&&(U (V 0x7406016827036c46452c62c728964c74d68e6cf7106116126536947156d67577587598de8df8a1) wp 2665 bg bc))&&(U (V 0x6006417426836c470560664770874968a6cb60c64d6ce70f7506916126536946d571675775a75b75c8e08e18e2) wr kr bg bc)))&&((((U (V 0x6006817427036c46452072c828960c74d64e6cf7106916126536947156d675769975a81f8e08a1) tj du bg bc)&&(U (V 0x403411c24c36447c57c64472c85c974a8cb4cc3cd5ce54f6d08518525d38d48d56968178d88197da85b8dc79d81e85f8e2) jw nz bf bg))&&(U (V 0x4817823036041854864c77c834964a4cb78c50d80e80f6907d17925538548156d68576d989a89b89d85f8e0) rj du bf bc))&&(Y.all (fun a=>a==cx||bf.contains a)))))&&((((((([cx,cv,cy,ct].all (fun r=>(cx::[cv,cy,ct]).contains r))&&(Y.all (fun a=>a==cv||be.contains a)))&&([cv,cy,ct].all (fun r=>(cv::[cy,ct]).contains r)))&&(Y.all (fun a=>a==cy||bh.contains a)))&&(((([cy,ct].all (fun r=>(cy::[ct]).contains r))&&(Y.all (fun a=>a==ct||bi.contains a)))&&([ct].all (fun r=>(ct::[]).contains r)))&&(U (V kb) tq jn be bc)))&&((((U (V 0x2405416c23c48452065076886c938a80b50c4cd64e54f4d07d16926936146d561679765871a89d81e81f8a0) tb jn Y Y)&&(U (V 0x3c05412426c484538650768a80b34c4cd50e54f6507d14d261679765889d7de) qj jn Y Y))&&(U (V 0x2c04417425c38c428640770858988a8cb88c88d60e48f7908d17928936548957d68d771871971b81c7de8a1) wq kr bi bc))&&(br.all (fun a=>bi.contains a))))&&((((U (V 0x3803413c24033044452062482893cc40e5125545956986da71b81e8608a1) ph mt br br)&&(U (V 0x6808013835042056467c78083494ca7cb60c78d68e60f4906516d285369461561679771889985d85e8df8a1) jy wy bw br))&&(U (V kp) md du bd bc))&&(U (V 0x3403813c23034044457c680784878988a8cb38c3cd8128537947d58968d78587997da81b89c8dd) s2 2665 bj bc))))&&(((((((bu.all (fun a=>bj.contains a))&&(cl.all (fun a=>bd.contains a)))&&(U (V 0x2801812422032c41c58867878488098ca7cb7cc8cd84e80f7908917927d38148558968d789879985a81b8dc7dd8de89f) s7 2665 bd bc))&&(U (V 0x2802012421832c41c58868078487898ca7cb7cc78d88e8cf8108518128938d47d58567978588d97da81b79c89d) np 2665 bd bc))&&((((U (V 0x3003414023c33844457867c788884980a8cb5947987d981a85b89c8dd8a0) 23622411648 tu bv bk)&&(bv.all (fun a=>bd.contains a)))&&(U (V 0x2801c12422032c41857066476c868974a60b60c64d6ce68f7107517126536946d57566177586da75c89e8608e2) qu 2665 bd bc))&&(U (V 0x4817823036041854864c77c834964a4cb78c50d80e80f6907d161259389469571665779869985a81b81c89d85f8e0) oz du bf bc)))&&((((U (V 0x7807814823036041857c67874c834964a78b80c48d50e50f6904d18528135546d68578988996da89d8de860) wd 2665 bf bc)&&(bt.all (fun a=>bd.contains a)))&&(bt.all (fun a=>bf.contains a)))&&(bd.all (fun a=>a==cx||bt.contains a))))&&(((([cx,cv,cw,dc].all (fun r=>(cx::[cv,cw,dc]).contains r))&&(bd.all (fun a=>a==cv||bv.contains a)))&&([cv,cw,dc].all (fun r=>(cv::[cw,dc]).contains r)))&&(bd.all (fun a=>a==cw||cl.contains a)))))=true:=by decide +kernel
lemma c5:(((((((((([cw,dc].all (fun r=>(cw::[dc]).contains r))&&(bd.all (fun a=>a==dc||bw.contains a)))&&([dc].all (fun r=>(dc::[]).contains r)))&&(U (V 0x6808012023832045056467c77c834980a4cb60c78d64e60f6904917528d38d47558d671889981a81b7dc8dd81e85f) dr ds be bd))&&((((U (V 0x6c07416826036447056067076886c974a64b3cc44d4505525d35d68588d981a79b7dc89d8df8e2) jv il bi be)&&(U (V oj) kf du bc bc))&&(U (V pd) tr du bc bc))&&(U (V ie) vs ex bc bc)))&&((((U (V tg) nh ex bc bc)&&(U (V 0x2406c13c284454560730878a48b68d8105117927138148558968977dc7dd8e2) jl my bh bc))&&(U (V 0x68008120238350480570650728840958a88b64c58d50e58f4d07d16126937146556167976d871985d85e81f8a08a1) ob ex bl bc))&&(U (V 0x68008120250338480570638728858940a88b60c68d70e48f6107916526137146156967d76d871985d85e81f8a08a1) kx ex bl bc)))&&((((U (V kc) pv jn bl bc)&&(U (V 0x4c04815425835045c53463073c840938a44b7cc78d84e88f8108d15945957d879981a85b89c8dd8608a1) vj xg bh bl))&&(U (V ks) kv du bc bc))&&(U (V 0x8000813825036842058c62074485c974a7cc38d4cf6507928137d47956168d78587d981a79b79c8dd89e81f) ou um bl bc)))&&(((((((U (V qx) rf ex bc bc)&&(U (V qw) iz ex bc bc))&&(U (V 0x8000816825032043857c66876484c968a34b88c64d70e58f6906917928136147957d68978588596da79b81c7dd8de81f8a1) o3 iu bl bc))&&(U (V lg) jv il be be))&&((((U (V 0x801033863473084093ca44b6926536147156d675781e8a1) 754977645 14110773 cc cn)&&(U (V 0x1431442c92ca44f4505d55d675b75c8e18e2) tn oc bq bq))&&(U (V 0x5c01412c28c37444455062c780968a38b48c5cd50e78f6104914d27d56567d88d981a85b85c79d8de8df8a1) 38664290304 2665 bi bc))&&(U (V 0x1801813026034847852c67874487495ca8cb44c44d68f5108117928d38146558d67d775875975c85d7de8e2) tp sx bf bc)))&&((((U (V 0x1801813026034847852466073c86c954a84b3cc3cd68f5108116126d36946556d67d765871b89d85e85f8a1) xq sx bf bc)&&(U (V 0x48048130260378418550630738868980a38b4cc48d48e64f7d04d15526136546d58566978587997da71b89c81d7de8608e2) uh 2665 bf bc))&&(U (V 0x3004813026037841854465c74487498ca34c4cd48e64f7d05d16525536146d58567576586da81c7de85f860) kv du bf bc))&&(U (V qx) rf ex Y Y)))&&((((U (V qw) iz ex Y Y)&&(U (V 0x4804c15c25035445852c82c92ca44e44f4505945d575a75b75c8e08e18e2) tn oc bL bq))&&(U (V ks) pk kr bc bc))&&(bL.all (fun a=>bf.contains a)))))&&(((((((bL.all (fun a=>bc.contains a))&&(bf.all (fun a=>a==63||bL.contains a)))&&([63,4032,dg,cz].all (fun r=>(63::[4032,dg,cz]).contains r)))&&(bf.all (fun a=>a==4032||bt.contains a)))&&(((([4032,dg,cz].all (fun r=>(4032::[dg,cz]).contains r))&&(bf.all (fun a=>a==dg||bq.contains a)))&&([dg,cz].all (fun r=>(dg::[cz]).contains r)))&&(bf.all (fun a=>a==cz||cc.contains a))))&&(((([cz].all (fun r=>(cz::[]).contains r))&&(U (V tf) ov eo bf bf))&&(U (V tf) qi iu bp bc))&&(U (V 0x2401c12021832c42858467c78087898ca88b84c7cd80e78f8d08917927d38148558968d78587d981a79b8dc89d) 29444014107 lx cb bu)))&&((((U (V 0x4005812821037048853464c74c858964a7cb38c50d4ce64f6908114d269561679765869971b85d81e81f8a1) lf du bn bc)&&(cb.all (fun a=>bc.contains a)))&&(cb.all (fun a=>bn.contains a)))&&(bx.all (fun a=>be.contains a)))))&&(((((((U (V 0x6406c16827437046053463c738844940a30b3cc44d4d25535d56d87597de85f8e1) kf mt bL br)&&(U (V pd) uu kr bc bc))&&(U (V 0x401446466076886c974a70b60c64d68e6cf7107516526136946d57567177de8e2) sd 2665 bc bc))&&(U (V 0x3c05412426c48453464c74c854964a7cb38c50d4ce54f6908114d261679769869989d81e81f) ql du bh bc))&&((((U (V 0x2403c16c25448451c63476483c94ca7cb64c38d68e6cf5108116926536146d569679765871a89d7de81f8a0) vm du bh bc)&&(cg.all (fun a=>bc.contains a)))&&(cg.all (fun a=>bh.contains a)))&&(bc.all (fun a=>a==cy||cg.contains a))))&&(((([cx,cv,cy,dc].all (fun r=>(cy::[cx,cv,dc]).contains r))&&(bc.all (fun a=>a==cx||bL.contains a)))&&([cx,cv,dc].all (fun r=>(cx::[cv,dc]).contains r)))&&(bc.all (fun a=>a==cv||bx.contains a))))&&(((([cv,dc].all (fun r=>(cv::[dc]).contains r))&&(bc.all (fun a=>a==dc||cb.contains a)))&&(U (V 0x2402812021831c42c53cc40d55259385889981a79b7dc8dd) dr dr bd bc))&&(U (V lg) jv il bg bd))))=true:=by decide +kernel
lemma c8:((((((((((U (V 0x6806c17426037046458068478c878988a7cb8cc78d7ce80f8908517526136546957166d77d881985a8db89c79d81e85f8e08e1) ld du Y Y)&&(U (V js) ir ex Y Y))&&(U (V ks) kv du Y Y))&&(U (V 0x400811c620764c68d60e6cf7107516926136546d57167577de81f) pp ex Y Y))&&((((U (V 0x7807c18028438848c578c7cd80e84f8908d17987d981a85b89c8dd) rd du Y Y)&&(U (V 0x4817821833046054864c77c84c934a64b58d88e58f7115538546d779885981a7db89c81d8e0) 27269531200 jn Y Y))&&(U (V kb) tq jn Y Y))&&(U (V 0x3404013023833c44456467076086896ca74b70c6cd64e60f6907514d25935945957d889979a81b85c8dd) dr ds Y Y)))&&((((U (V lg) jv il Y Y)&&(U (V 0x403411c26434c47c51c638768950a80b64c3cd68e6cf5508516d26536946156d679765871b89d7de85f8a1) xo sx be bc))&&(U (V 0x404c11c26433447c51c650768938a80b64c54d68e6cf6d08514d261565679771b89d7de8a1) xn sx be bc))&&(U (V tg) nh ex Y Y)))&&((((U (V kc) pv jn Y Y)&&(U (V 0x48118260330478550768938a80b60c54d68e6cf6d08516556567d771b89d8a1) xp sx bf bc))&&(U (V qn) tv ex Y Y))&&(U (V 0x813063873483c940a44b60c68d64e6cf7107516126936546d571675781f) ty ex Y Y)))&&(((((((Y.all (fun a=>a==cw||bl.contains a))&&([cz,cx,cv,cw,cy].all (fun r=>(cw::[cz,cx,cv,cy]).contains r)))&&(Y.all (fun a=>a==cz||bg.contains a)))&&([cz,cx,cv,cy].all (fun r=>(cz::[cx,cv,cy]).contains r)))&&(((([cx,cv,cy].all (fun r=>(cx::[cv,cy]).contains r))&&([cv,cy].all (fun r=>(cv::[cy]).contains r)))&&([cy].all (fun r=>(cy::[]).contains r)))&&(U (V 0x4c04815c25035445851c62c82c92ca7cc78d8ce80f8508915945d565875a75b75c8a08e1) je ep Y Y)))&&((((U (V 0x4c04815425035845c56466076c868970a74b7cc78d84e80f8908d1) vv ex Y Y)&&(U (V 0x4c05c14825035445857c68c778880984a88b64c74d60e68f6d07115d25935945d58d88997da79b81c85d85e81f8a08e1) py ex Y Y))&&(U (V qv) ek eo bi bf))&&(U (V nv) ek eo bl bf)))&&((((U (V kl) lp ex Y Y)&&(U (V nv) ph du Y Y))&&([cz,cx,cv,cw,ct].all (fun r=>(cw::[cz,cx,cv,ct]).contains r)))&&([cz,cx,cv,ct].all (fun r=>(cz::[cx,cv,ct]).contains r)))))&&((((((([cx,cv,ct].all (fun r=>(cx::[cv,ct]).contains r))&&([cv,ct].all (fun r=>(cv::[ct]).contains r)))&&(U (V 0x5c05414824c35845055064c75c854958a48b48c54d50e4cf5905d17526d36146557166978d885979a7db89c81d) ov ek Y Y))&&(U (V 0x4c04815425035845c51c62487cc78d84e80f8908d16586da) iv ep Y Y))&&((((U (V 0x5c05414c24835845054463c734830940a38b38c38d3ce44f7526d365461571669765875975a75b8de85f8608e1) ul ek Y Y)&&(U (V 0x5c05414824c35845054463c730834940a38b38c44e7526d36146557166976d98de85f8e0) eo ek Y Y))&&(U (V ll) se iu bc bc))&&(U (V 0x4804c15825435045c56066477086c968a74b48c4cd50e54f5905d15948a0) 374867328 tu bv bk)))&&((((U (V 0x8408017828838c47c52462072482892ca6cc68d60e70f7506518927938548d57d68178d885989a7db81c79d81e8df8e08e18e2) vu rx bd bd)&&(U (V ia) pm du bg bc))&&(bk.all (fun a=>bg.contains a)))&&(U (V qm) 22906406208 lq bt bk)))&&((((U (V 0x3404413823033c44051c62c72c92ca64c74d68e60f6d07114d25d35d55d67d88d981a79b85c89d85e85f8a18e2) ou es bd bd)&&(Y.all (fun a=>a==4032||bd.contains a)))&&([63,4032,cz,db,cx,cv,cw,cy,ct].all (fun r=>(4032::[63,cz,db,cx,cv,cw,cy,ct]).contains r)))&&(Y.all (fun a=>a==63||bc.contains a)))))&&((((((([63,cz,db,cx,cv,cw,cy,ct].all (fun r=>(63::[cz,db,cx,cv,cw,cy,ct]).contains r))&&([cz,db,cx,cv,cw,cy,ct].all (fun r=>(cz::[db,cx,cv,cw,cy,ct]).contains r)))&&(Y.all (fun a=>a==db||bp.contains a)))&&([db,cx,cv,cw,cy,ct].all (fun r=>(db::[cx,cv,cw,cy,ct]).contains r)))&&(((([cx,cv,cw,cy,ct].all (fun r=>(cx::[cv,cw,cy,ct]).contains r))&&([cv,cw,cy,ct].all (fun r=>(cv::[cw,cy,ct]).contains r)))&&([cw,cy,ct].all (fun r=>(cw::[cy,ct]).contains r)))&&(U (V 0x7406016826437046c52c62c72c96cc74d68e60f7106515d25d35d58d879981a7db89c85d) os ed Y Y)))&&((((U (V 0x3403c14023834443056466c770868974a60b6cc68d74e70f6106517127536546156d66977587596da75b75c7de85f8a08a18e2) 352407573 du Y Y)&&(U (V ie) vs ex Y Y))&&(U (V pf) lq ed Y Y))&&(U (V 0x5c04c15824835045458c67c788878980a84b54c4cd50e5cf5904915948587d981a8db89c79d8a0) ju qt Y Y)))&&((((U (V iq) lv ea Y Y)&&(U (V ll) jp wo cc bk))&&(U (V 0x6807416c27036046458068c784888978a7cb6cc64d70e60f6907518527d38947958168d771875971a71b89e8df8a08a1) 38168309760 jo bu bk))&&(U (V 0x3403013c23834044457c678784880988a8cb7927d38148558968d77d879985a81b89c8dd) sy 2665 bj bc))))=true:=by decide +kernel
lemma c7:((((((((((bu.all (fun a=>bi.contains a))&&(U (V 0x4404013823433c43058c68878087c984a78b78c84d80e88f7d08d15d259359579889981a7db85c8dd8de85f8a1) dj jd bt bu))&&(U (V 0x1005812824038847055864c74c83497ca64b88c48d58e88f7906117125d36546158d67577d875a8db81c8a1) tk sf Y Y))&&(U (V 0x3004813026037841853464c74886497ca4cb44c5cd5ce74f8d04d18d25937947158967d77d879989a89b81c8dd8de81f8a1) wf sf Y Y))&&(((([4032,dg,cz].all (fun r=>(dg::[4032,cz]).contains r))&&([4032,cz].all (fun r=>(4032::[cz]).contains r)))&&(U (V 0x6007416826437046c52c72c948c5cd50e4cf5905516126d36947557166577988d981a7db89c85d85f8e1) os lq ce bk))&&(U (V uj) dj dj bi bf)))&&((((U (V 0x3404c14c27c31c46453865074c88094ca68b48d48e78f4906117925537d48558166d77988197da89b85c85d89f8e1) mo ex be bc)&&(U (V 0x7811824836043053068c72c85c974a44b80d44e50f6908535d46d67987d98da85b7dc81d89f) jk nz be bg))&&(U (V 0x3004013823433c44457868878087c984a8cb78c84d80e88f7d08d159359571971b89f8a1) dj jd bn be))&&(U (V 0x8038168250380420568630760848978a68b38c64e4cf7d06518127d37145958967977187d96da89b85c81d85e8e2) pn du bl bc)))&&((((U (V 0x8020168250338480538628770858940a88b70c40d64e4cf7d169265361469571679781889975a79b7dc8dd81e8e1) qp iu bl bc)&&(U (V 0x811431444865074c85c954a58b60c68d64e74f6d07115955d671b75c81f8e18e2) ry sx bc bc))&&(U (V ie) 3185 2665 bc bc))&&(U (V 0x1431446066476887496ca70b60c64d68e70f7506d16126536946d571675775b75c8e18e2) qq 2665 bc bc)))&&(((((((U (V ie) we du bc bc)&&(U (V 0x6407416826c37046051c62c734c44d4d25d37587597de8df) ke jo bs bk))&&(bs.all (fun a=>bc.contains a)))&&([cx,ct].all (fun r=>(cx::[ct]).contains r)))&&((((bc.all (fun a=>a==ct||bs.contains a))&&(U (V uj) dj dj bg bc))&&(U (V 0x3c02416c25448453063076083c948a78b40c48d70e54f5908915936547d771871981d89e89f) eg iu bh bc))&&([cv,cw,cy].all (fun r=>(cv::[cw,cy]).contains r))))&&((((bc.all (fun a=>a==cw||cf.contains a))&&([cw,cy].all (fun r=>(cw::[cy]).contains r)))&&(U (V 0x5804815c25034c45452862872c82c94cc58d54e5cf49051171871975a75b89e89f8e08e1) qp eg bo bc))&&(U (V 0x1446066476886c974a70b60c64d68e6cf7107516126536946d57567178e2) ur 2665 bc bc)))&&((((U (V 0x2801c12422031842c540c3ce5925547186da89e860) 889195893 jj bd bc)&&(U (V pe) lk ex bc bc))&&(U (V 0x6807416027036446c52062c72892ca50c5cd48e58f4d05516126d369465575671781e8df8a18e2) rt ex Y Y))&&(U (V 0x1801c12822032442c524828940e40f6126537146956d67576da71b8a08a1) ru du Y Y))))&&(((((((U (V 0x7406016826437046c52c62c72c944c44d44f5d25d35d56d87598de8df8e1) wn ed Y Y)&&([63,4032,dg,cz,cx,cw,dc,ct].all (fun r=>(63::[4032,dg,cz,cx,cw,dc,ct]).contains r)))&&([4032,dg,cz,cx,cw,dc,ct].all (fun r=>(4032::[dg,cz,cx,cw,dc,ct]).contains r)))&&(Y.all (fun a=>a==dg||bo.contains a)))&&(((([dg,cz,cx,cw,dc,ct].all (fun r=>(dg::[cz,cx,cw,dc,ct]).contains r))&&([cz,cx,cw,dc,ct].all (fun r=>(cz::[cx,cw,dc,ct]).contains r)))&&([cx,cw,dc,ct].all (fun r=>(cx::[cw,dc,ct]).contains r)))&&([cw,dc,ct].all (fun r=>(cw::[dc,ct]).contains r))))&&((((Y.all (fun a=>a==dc||bn.contains a))&&([dc,ct].all (fun r=>(dc::[ct]).contains r)))&&(U (V ll) kd dj Y Y))&&(bi.all (fun a=>a==db||ce.contains a))))&&(((([db].all (fun r=>(db::[]).contains r))&&(U (V 0x3017824836041854478c85c974a7ce4cf6508546d67987d981a85b81c8dd8a0) sw kr bf bc))&&(U (V 0x3017826034841854478c87495ca7ce64f4d06126538546d56d67577987d981a81b85c8dd8a0) lc du bf bc))&&(U (V iq) lv ea bn bf))))&&(((((((U (V 0x3404013823033c44457c688780878984a8cb88c84d80e7cf7908d14d259359565871971b) kd jd bn be)&&(U (V kg) rr iu bl bc))&&(U (V 0x8000813825036842058c62074485c974a7cc38d4cf6507928137d47956168d789869989b85e) ju um bl bc))&&(U (V 0x4c03427c36441c550634738880968a38b48c4cd48e78f6105115527d37948556d68176d86da89b89d81e8e1) ue 2665 be bc))&&((((U (V kt) 37077647394 2665 be bc)&&(U (V 0x403414c21c36447c564640758828970a88b34c48e64f6107914d259569681771b85d7de8a1) 19327354002 2665 be bc))&&(U (V ll) kd dj be bf))&&(U (V 0x5804c14825035445c58867c778880984a8cb54c4cd58e48f5105d18527d38947958168d78987d979a81b85c8dd85e8a0) qg ex Y Y)))&&((((U (V 0x4c05c15824835045457c68c788878980a84b64c74d70e60f6906d15d25538d885981a7db89c79d) ss qt Y Y)&&(U (V 0x401c634c4d27d879981a85b89c8dd) qf ed Y Y))&&(U (V 0x4c05814825035445c57c688778880984a8cb58c54d4ce48f5105d18928537d47958168d77987d981a85b89c8dd7de89f8a08a1) 23628087296 715 Y Y))&&(U (V 0x7807c18028838448c528978c7cd80e84f8908d15957987d981a89b85c8dd) ra du Y Y)))&&((((U (V 0x7808418028838c47c52472892ca78c88d80e8cf7d08515535955d67988d981a7db85c89d) 23628088704 du bp bc)&&([db,cv,cw,dc,ct].all (fun r=>(db::[cv,cw,dc,ct]).contains r)))&&([cv,cw,dc,ct].all (fun r=>(cv::[cw,dc,ct]).contains r)))&&(U (V 0x5805414825034c45c54c650758848954a5cb70c6cd60e68f65075155255355459565869971a71b89e85f8a08a1) 477102108 ex Y Y))))=true:=by decide +kernel
lemma d7:((((((((((U (V 0x7807c18028438848c53063473883c940a44b78c7cd80e84f8908d1) ve dx bp bc)&&(U (V pa) gz dx bp bc))&&(U (V 0x6007416826437046c530644738834940a3cb48c5cd50e4cf5905516d975b8df8e1) ol lq bs bk))&&(cf.all (fun a=>bl.contains a)))&&((((U (V 0x1c03424c36447c52c67c74485c974a8cb44c50f6908118d27d38148d561679775875b89d8e1) ln lq cb bk)&&(U (V ny) ug kr bc bc))&&(U (V ie) 14377014 jn bc bc))&&(U (V 0x5804c14825035445c57066476086896ca74b54c4cd58e48f5105d16d265371461569675771871a71b89e8a08a1) ts ex Y Y)))&&((((U (V ku) ln ed Y Y)&&(U (V 0x3404c26431c47c530634748860930a78b38c4cd50e68f4908116926535546d56168578187d985a75b79c8dd85e8e2) qr eg be bc))&&(bx.all (fun a=>bc.contains a)))&&([cw,dc,ct].all (fun r=>(dc::[cw,ct]).contains r))))&&(((([cw,ct].all (fun r=>(cw::[ct]).contains r))&&(U (V 0x7006c16827436446056467476886096ca70b40c3cd44f4505925535d55d689885981a8db7dc79d8de89f8a18e2) gz dt bg bc))&&(U (V 0x6406c16827437046051c62472c934c3cd44f4d25535d56d87597de85f8e1) sc dt bg bc))&&(U (V 0x4c04815425035845c54864c750854958a5cb7cc78d84e80f8908d14d25546586da) o3 eg bo bc)))&&(((((((U (V 0x5804c15425034845c528624848c4cd50e54f5905d15925547186da89e860) 511180830 eg bo bc)&&(U (V 0x4003413c23833044452862485925547186da89e860) xe eg bj bc))&&(U (V oh) 25082032151 my bj bc))&&(U (V ny) sc dx bc bc))&&((((U (V 0x4003c13023833444453463874083093ca44b70c6cd60e68f6507516927136d465561675789e85f8a08a1) xf ex Y Y)&&(U (V 0x4003413023833c44457066476086896ca74b3cc40e6d26537146156967576986da71b89e8a08a1) ob ex Y Y))&&(U (V ny) xh ed Y Y))&&(U (V oh) s6 qt Y Y)))&&((((U (V 0x8020638c51269881e) 58254 ex Y Y)&&(U (V 0x80008168250320438588620770858940b7cc68d64e4cf7106917928136147958967d78588596da79b89c81d8de85f) s4 po Y Y))&&(U (V 0x3c05416c28438442453464c76487c954a4cb48d60e78f79049179259371489585689771981b81c81d89f8e1) 14180208640 eg bh bc))&&(U (V 0x80008168238320450578680760830978a48b7cc68d64e68f8104d18926137148157967978586da7dc81d8de) rh eg bl bc)))&&((((U (V 0x1c03424c37c46452867c740858988a70b88c7cd88e48f7906117927d38948958166978187d979a89b85c89d85e8e2) rg dt be bc)&&(U (V 0x6406816c27436047053463873c844930a40b68c6cd74e70f6506114d25135545d55d675871975a71b7de81f8608e18e2) it mt bw br))&&(U (V 0x2405416c23c48451c64c764854934a7cb4cc48d60e54f4d079159371489765871981d7de89f) iu eg bh bc))&&(cd.all (fun a=>bh.contains a)))))&&(((((((U (V 0x1c02012822432c41856466877086c974a60b34c38d40e4507127536146d565669775875975a75c7de81f8a08e2) tx kr bd bc)&&(U (V kq) it du bd bc))&&(U (V 0x2802411822031c42c51c620728828970c6cd60e68f6507516526937146156d67576d86d96da71b89e85f8a08a1) uq ex bd bc))&&(U (V 0x4c04815825435045c56466077086c968a74b48c4cd50e54f5905d14d25947de8a0) ed lq bt bk))&&((((cl.all (fun a=>bl.contains a))&&([cx,cw,cy,dc].all (fun r=>(cw::[cx,cy,dc]).contains r)))&&([cx,cy,dc].all (fun r=>(cx::[cy,dc]).contains r)))&&(bd.all (fun a=>a==cy||cd.contains a))))&&(((([cy,dc].all (fun r=>(cy::[dc]).contains r))&&(U (V 0x6800818025033842056468077c84c934a80b70c38d88e58f8916d251385485769979a79d8e0) gz dx be bd))&&(U (V 0x48178218330460530658788828940a70b48c4cd7ce58f4d06515538546d779885981a89b7dc81d89f8e08a1) gz dt bf bc))&&(U (V 0x6c02413c28445456066073086c978a48b70c78d40e84f89059169271389485581689765879a7dc7dd7de8e2) rg dx bf bd)))&&((((U (V 0x3403013c23834044457c678784880988a8cb78c7cd80e84f8908d17927d38148558968d76586da7de860) rh iu bj bc)&&(U (V 0x4c05414825035845c57c684778880988a8cb64c6cd60e68f7107515525138588197da79b89c8dd) ta ex Y Y))&&(U (V lr) jm ex Y Y))&&(U (V 0x8007817c28438848c53863073483c940a44b50c48d4ce54f5905d17d28137948558968d77d881979a85b89c8dd) nt ex Y Y))))&&(((((((U (V 0x8007818427c38848c53863073c834940a44b50c48d54e4cf5905d18528137d47958968d781879985a7db89c8dd85e81f) mo ex Y Y)&&(U (V 0x400811036466876087096ca74b68c60d64e6cf7107516126536947156d67577d881979a89b85c8dd81e81f8a1) tc ed Y Y))&&(U (V 0x6c00c13c22438445456066c730860978a48b70c84d40e78f89059169279389471581689765885a7dc79d8e2) s8 ed Y Y))&&(U (V 0x4805414c25835045c56066c764870968a74b48c58d54e50f4d05d17928537d48958168d77987d981a85b89c8dd89f860) vt ed Y Y))&&(((([63,dm,dg,cz,db,cx,cv,cw,cy].all (fun r=>(cz::[63,dm,dg,db,cx,cv,cw,cy]).contains r))&&([63,dm,dg,db,cx,cv,cw,cy].all (fun r=>(63::[dm,dg,db,cx,cv,cw,cy]).contains r)))&&(Y.all (fun a=>a==dm||bj.contains a)))&&([dm,dg,db,cx,cv,cw,cy].all (fun r=>(dm::[dg,db,cx,cv,cw,cy]).contains r))))&&(((([dg,db,cx,cv,cw,cy].all (fun r=>(dg::[db,cx,cv,cw,cy]).contains r))&&([db,cx,cv,cw,cy].all (fun r=>(db::[cx,cv,cw,cy]).contains r)))&&([cx,cv,cw,cy].all (fun r=>(cx::[cv,cw,cy]).contains r)))&&(U (V 0x40058110288328470538650728880968b48d40e78f6115947d56577987d989a85b81c85d8e1) vg ex bn bc)))&&(((([63,dm,dg,cz,db,dc].all (fun r=>(dc::[63,dm,dg,cz,db]).contains r))&&([63,dm,dg,cz,db].all (fun r=>(63::[dm,dg,cz,db]).contains r)))&&([dm,dg,cz,db].all (fun r=>(dm::[dg,cz,db]).contains r)))&&([dg,cz,db].all (fun r=>(dg::[cz,db]).contains r)))))=true:=by decide +kernel
lemma d8:(((((((((([cz,db].all (fun r=>(cz::[db]).contains r))&&(U (V 0x7402c15c21438c444560660748874978a30b68c48d50e5cf8105116d275355485665875a75b7dc7de8608e1) ma jj bi bc))&&(U (V 0x8002013836845058c62c750844974a5cb84c44d6d05518927536946d57167177d87198df8e2) er ds bi bd))&&(U (V 0x6c02413c28445456066073086c978a48b68c68d8105117127938148558968976587dc79d8e2) er dr bh bc))&&((((bq.all (fun a=>bf.contains a))&&(U (V 0x1c03426434c47c52c67c74487495ca8cb44c68f5108118d27d38146158d679775875c85d8e2) wv sx be bc))&&(bk.all (fun a=>be.contains a)))&&(U (V 0x2008016823836845051c67c764834980a4cb7cc78d60e7cf6504918128937146556966978988d975a81b85f) er ds be bd)))&&((((U (V 0x6007416826c37046452c744d5d38df) jo jo bs bk)&&(U (V 0x6806016427036c474520620728938c38d40f6526936146d571675771b81e81f8a1) xi wc bg bc))&&(U (V 0x7406816026436c47054463873083493ca40b70c60d74e68f6506d16527136d47556166976986d96da71b75c8de81f8e08e18e2) mu ex bg bc))&&(U (V rl) dy dy bn bg)))&&((((U (V kg) ln ed bx bq)&&(U (V ku) ln ed cf bq))&&(U (V 0x401031c628934c40f4d259565871b7de8a1) 3250 2665 bc bc))&&(U (V 0x8010320628938c40f51259569871b81e8a1) 91542 ex bc bc)))&&((((((([cv,cw,dc,ct].all (fun r=>(cw::[cv,dc,ct]).contains r))&&([cv,dc,ct].all (fun r=>(cv::[dc,ct]).contains r)))&&(U (V 0x1c03413424c36447c52c64477c85c974a8cb5cc3cd4ce54f6d08517d25546968178d881985a7db8dc79d8e2) px dy be bc))&&(U (V 0x7813026031844856068473c86c96ca54b80d68f6905116128936947156d66d78d975b8e18e2) er dr bf bc))&&((((U (V 0x7808018828437c48c53063874083c934a44b78c88d7ce84f8108d17928138948557d68d769971a89f8a0) jw jj bp bc)&&(U (V 0x3803413c24033044458067c784888978a8cb3cc40e8527d38947958168d76986da71b89e8a08a1) px dy bj bc))&&(U (V km) er ds bd bd))&&(U (V 0x8007818428837c48c53863073c840934a44b84c80d88e7cf7908d17d28937948158568d76986996da71b) ma nz bg bg)))&&((((U (V 0x400811031c62072894cc50d48e58f5505d15125137d881979a89b85c8dd81e81f) vn ed Y Y)&&([63,4032,dm,cz,db,cx,cv,cy,ct].all (fun r=>(cz::[63,4032,dm,db,cx,cv,cy,ct]).contains r)))&&([63,4032,dm,db,cx,cv,cy,ct].all (fun r=>(63::[4032,dm,db,cx,cv,cy,ct]).contains r)))&&([4032,dm,db,cx,cv,cy,ct].all (fun r=>(4032::[dm,db,cx,cv,cy,ct]).contains r))))&&(((([dm,db,cx,cv,cy,ct].all (fun r=>(dm::[db,cx,cv,cy,ct]).contains r))&&([db,cx,cv,cy,ct].all (fun r=>(db::[cx,cv,cy,ct]).contains r)))&&(U (V iq) su dn Y Y))&&(U (V 0x6806017426436c47053863074483493ca40b44c38d40e44f7526937146156566d77187596da81e81f8e08e18e2) qr iu bg bc))))&&(((((((U (V 0x7406816c26436047057066c764868974a60b60c64d68e6cf7107515d25135545d67586996da75c8de81f8608e2) 855846963 jj bg bc)&&(U (V 0x5804c15c25034845452862c82c948c4cd54e5cf59051159271875a75b89e8e08e1) rr eg bo bc))&&(U (V 0x4003413c23833044453063473883c940a44b40c3ce5925547186da89e860) wm jj bj bc))&&(U (V ip) dt dx bj bd))&&((((U (V ny) pg dj bc bc)&&(U (V ny) pg dj Y Y))&&([63,dm,dg,cz,cv].all (fun r=>(cv::[63,dm,dg,cz]).contains r)))&&([63,dm,dg,cz].all (fun r=>(63::[dm,dg,cz]).contains r))))&&(((([dm,dg,cz].all (fun r=>(dm::[dg,cz]).contains r))&&(U (V qv) 1039404925 et Y Y))&&(U (V 0x7406c16826437046056066476886c970a74b44c3cd5d25538d885981a7db89c79d) sr et Y Y))&&(U (V 0x7406c16826037046454463c738830940a34b34c44f5d25535d565875b8de85f8e1) 1056444350 et Y Y)))&&((((U (V 0x7808418028837c48c53063c738840934a44b78c88d80e7cf8508d15535956d971b85f8a1) jd dj Y Y)&&(U (V qn) tv ex bc bc))&&(U (V 0x40058128210370488538650728968a80b48d40f6107915956567d771b85d8a1) 6125015 vq bn bc))&&(U (V 0x2002412821832c41c58068478887898ca7cb38c3cd40e40f4508d28137d48958567977d889985a8db79c81d85e8df8608e18e2) lf du bd bc))))&&(((((((U (V 0x7406016826436c47052c62c72c92ca44c44d44f4505d25d35d55d671875971b75c8de8df8e18e2) rv oc bz bq)&&(U (V qm) es qt Y Y))&&(U (V 0x40028110270388458538620788868980a50b38d40e60f7904916126937146d58566d771985a75b8dc89f8e1) 58888252800 dr bn bc))&&(U (V 0x7808418027c38848c53063c738834940a44b78c7cd80e84f8908d15537987d981a85b89c8dd85f) 40812306432 du bp bc))&&((((U (V 0x4804c15c25435845054864c750854958a5cb44e5d475a8e0) lp mu bk bk)&&(U (V 0x6006c174270368464560670764868974a6cb60c68d6ce74f6507116127537146556d669785f8e08a18e2) 973319808 jn Y Y))&&(U (V 0x400811446466876086c974a70b68c60d64e6cf7107516126536946d57567176586997de81f8e2) 419532825 du Y Y))&&(U (V oj) kf du Y Y)))&&((((U (V 0x4c03413421c37c46454863074c848978a60b58c40d7ce78f8907115527935948566d78587d989a79b81c89d81f8e2) 436315802 jn Y Y)&&(U (V 0x7807c18028438848c53063473883c940a44b78c7cd80e84f8908d17987d981a85b89c8dd) uy du bp bc))&&(U (V 0x1c03413424c36447c52c64477c85c974a8cb5cc3cd4ce54f6d08518d25d38548d56167977d87998da85b8dc81d81e85f8e2) ux rx bi bd))&&(ce.all (fun a=>bp.contains a))))&&((((ce.all (fun a=>bi.contains a))&&(bR.all (fun a=>be.contains a)))&&(U (V 0x1802c12021c32442853064473883493ca40b60c74d68e64f6d07115d35d55d68df8e18e2) va s9 bz bR))&&(U (V 0x80068150320438588670758940b84c6cd50e54f5905517926138147958968577d87db7dd8de) 32723437440 my Y Y))))=true:=by decide +kernel
lemma e3:((((((((((U (V 0x4008812825837053467c77c84c988a64b78d78e48f6117928137d47d589669779885981a7db89c7dd8df860) jl qo ca bk)&&(U (V 0x8007818428837c48c520620724828984c80d88e7cf7908d18928537d47958168d76986996da71b7de89f8a08a1) ld mt br br))&&(U (V 0x5c04814c25035445852c62c72c82c92ca44c44d44e44f4507526136546956d67176d871975a8de8df8e08e18e2) rv oc br bq))&&(U (V 0x5c04c14825035445855864c75c848950a54b54c4cd58e5cf4905117526536146956d67178d87d979a81b85c89d8de8e08e18e2) re oc br bq))&&((((U (V th) iv je cr br)&&(U (V 0x7406416826036c470570664768874960a6cb6cc64d68e70f7506115d25d55d68d87d981a79b85c89d8de8e18e2) re oc bz bq))&&(U (V th) iv je cj bz))&&(U (V 0x8007818828c37c484538630740844934a3cb88c80d7ce84f7908d15125135945d57987d981a85b89c8dd81e81f8a08e1) ql mt cd br)))&&((((U (V 0x7808018828c37c484530638740844934a3cb78c88d7ce84f8108d15135945d579881989a85b7dc8dd89f8a08e1) 15032386446 mt cd br)&&(U (V 0x2406c10c28433c454560724878930a48b78c68d84e80f8505116126536d47d569665779871981a89b85c81d81f8e1) vl ex bh bc))&&(U (V 0x2406c13c254484560730848a78b68d5108116126536946d56567d771989d89f) iz ex bh bc))&&(U (V 0x2403c15426c484530748860a78b4ce6507d169681789d) 715 wc bh bc)))&&((((U (V 0x4c05414825835c45055465874c85c950a48b58c5cd54e50f4904d15d25135945d57d885979a89b8dc81d85e89f8a08e1) 13962052416 mu ca bk)&&(U (V 0x4c05414825835c45055465874c85c950a48b34c3cd3ce40f4505925d35547d885979a89b8dc81d85e89f8a08e1) nt mu ca bk))&&(U (V 0x7808818028438c47c52872ca78c8cd80e84f7d08917927d38148558968d779889981a85b8dc7dd8df8e2) 15032443776 du bp bc))&&(ca.all (fun a=>bh.contains a))))&&(((((((ca.all (fun a=>bp.contains a))&&(U (V 0x7008812821034045856467c77c888934a4cb60c78d64e70f6104916928137d47956567d77588d981a8db81c7dd8de85f8a0) jl o6 cg ca))&&(U (V 0x2405413c26c48452065073883c968a80b50c4cd4ce54f6507d14d261679769869989d81e81f) 3670030 sx bh bc))&&(U (V 0xc06c12428433c454584660784878930a48b78c68d84e80f8505116d26536147d569665781871979a89b85c79d7de8a08e1) 14176747520 sx bh bc))&&((((U (V 0x2406c13c25448451c66473486c94ca7cb34c68d5108116526136946d565679771989d7de89f) pp ex bh bc)&&(U (V 0x2405416c23c484548760830a78b48c4cd64e54f4d07d159371489771981d89f) se eg bh bc))&&(U (V 0x2405416c28438443c51c64c76487c954a34b4cc48d60e78f7d04d15525937148958567d765871981b81c81d89e8e1) qi eg bh bc))&&(bh.all (fun a=>a==63||cg.contains a))))&&(((([63,4032,dg,cz,db].all (fun r=>(63::[4032,dg,cz,db]).contains r))&&(bh.all (fun a=>a==4032||cd.contains a)))&&([4032,dg,cz,db].all (fun r=>(4032::[dg,cz,db]).contains r)))&&(bh.all (fun a=>a==dg||cj.contains a))))&&((((bh.all (fun a=>a==cz||cr.contains a))&&(bh.all (fun a=>a==db||ca.contains a)))&&(f8 ee 11 14 bh))&&(cn.all (fun a=>bl.contains a)))))&&(((((((U (V sh) me ed bR bq)&&(U (V 0x28058140210370488520650738840968a80b50c4cd4ce58f6507d14d269561679765869971b85d81e81f8a1) 5768598 ex bn bc))&&(cm.all (fun a=>bn.contains a)))&&(U (V ie) 12250030 14380470 cj cm))&&((((U (V js) ir ex bo bc)&&(bo.all (fun a=>a==cy||cj.contains a)))&&([cv,cw,cy,ct].all (fun r=>(cy::[cv,cw,ct]).contains r)))&&(bo.all (fun a=>a==cv||bR.contains a))))&&(((([cv,cw,ct].all (fun r=>(cv::[cw,ct]).contains r))&&(bo.all (fun a=>a==cw||cn.contains a)))&&(bo.all (fun a=>a==ct||bz.contains a)))&&(U (V ie) 57996438966 ev bo bo)))&&((((U (V 0x3004813021837846053464c74884c97ca64b40c58d78e7cf8907117d25535948566d779885989a7db81c89d81e8e2) 425985625 jn bf bc)&&(U (V 0x4817826031843054864c77c86494ca34b5cd8ce74f5d06125538546d565675779885981a81b7dc8dd85f8a0) 44722196480 jn Y Y))&&(U (V 0x2c05c17421434448c520650768874938a80b50c4cd64e5cf4d07d16926936148156167977588196da8db79c85d81e85f8e2) 38177341475 jn Y Y))&&(U (V kl) lp ex bg bc))))&&(((((((U (V 0x4c03426437c41c55c64487498ca48c4cd48e60f7905d151269581669885c81e) uv rx bi bd)&&(U (V 0x4804c15c25435845052c844e75a8e0) 647653760 rx bd bd))&&(U (V 0x2003818025036848052c64478c85c974a80b5cc3cd84e54f6d05115125537d465685781885979a7db81c8dd8de8a0) 46182346795 wt bi bd))&&(U (V 0x3404413823034043c51c62c72c964c74d68e60f7106d14d25d35d57d88d981a79b89c85d) ju es bd bd))&&((((U (V lr) jm ex bj bc)&&(U (V pa) gz dx bj bd))&&(U (V nx) 46171074603 uv bj bc))&&(U (V 0x811031442072892ca78c80d7ce88f8d08515135955d67987d981a8db85c89d81f) jm mu co bk)))&&((((ci.all (fun a=>be.contains a))&&(ci.all (fun a=>bj.contains a)))&&(U (V 0x800811031442062072892ca80c78d7ce88f8d08515125135955d67d881979a8db85c89d) qk mu ch bk))&&(U (V nx) qk ex bj bc)))&&((((cp.all (fun a=>bj.contains a))&&(bj.all (fun a=>a==cy||cp.contains a)))&&([cx,cv,cw,cy].all (fun r=>(cy::[cx,cv,cw]).contains r)))&&(bj.all (fun a=>a==cx||ch.contains a)))))=true:=by decide +kernel
lemma e5:(((((((((([cx,cv,cw].all (fun r=>(cx::[cv,cw]).contains r))&&(bj.all (fun a=>a==cv||ci.contains a)))&&([cv,cw].all (fun r=>(cv::[cw]).contains r)))&&(bj.all (fun a=>a==cw||co.contains a)))&&(((([cw].all (fun r=>(cw::[]).contains r))&&(U (V ie) qz el bj bj))&&(U (V 0x28058140210370488520650738840968a80b38c48d68f6107915125956567d771b85d81e8a1) lk ex bn bc))&&(U (V 0x7811824836043053068c72c85c974a44b80d44e50f6907927d38d47d565681789975a89b85f) 57797726208 nz bn bg)))&&((((U (V 0x40028110288370458538620770880968a50b3cc80d88e84f6d05515525135948d57568588996da79b85c8dd81e85f) ds dr bn bc)&&(U (V 0x80068138320450588670740958b84c6cd5518d27537d8) dr ds bn bd))&&(U (V 0x8007818828437c48c53863074083c934a44b50c48d58e54f4d05d18928137d48557968d781879989a85b7dc8dd89e81f) o6 my bp bc))&&(U (V 0x5405c14c25034845858468c77c880978a88b80c88d8ce7cf8507916d275365469561671765871a75b7de8a08e1) rc ee bl bh)))&&((((f8 rc 11 14 bl)&&(U (V ia) 100688256 kr bg bc))&&(U (V 0x6807416027036446c538644730840934a3cb50c5cd48e58f4d05516126d369465575671769875971b75c81e8df8a18e2) qo my bg bc))&&(U (V ip) dt dx bg bc)))&&(((((((f8 ti 11 14 bg)&&(U (V 0x8007818428c37c48853863073c844934a40b84c80d8ce88f7907d15125135545d55d68988d97da79b85c81d7de89f8a08a18e2) lf mt bw br))&&(U (V 0x4003413c23833044458867c784880978a8cb5925547186da) oy mb cq bw))&&(U (V 0x6407416826c36047057467076886c964a60b34c44d4504d25d35d671871975c7de8df8e2) ke jo ck bk))&&((((U (V 0x6407416826c36047057c68c780884978a88b74c70d68e6cf6506117126136946d57566578d889981a85b7dc79d8de89f) rb jo ck bk)&&(U (V 0x2801812021c32442c524628740c40d40f59259359571871971b89e89f8a1) 3250 2665 bd bc))&&(ck.all (fun a=>bd.contains a)))&&(U (V oi) la dw cc ck)))&&((((U (V 0x4003413823033c44458867c780878984a8cb3cc40f59259571871b85e8a1) 54760836339 lx bs bu)&&(U (V 0x7402c14421435c48c560660730874948a78b64c60d60e78f4d07d16926536147d56168176d875979a8db7dc85d7de8608e2) 587202595 wc bi bc))&&(U (V 0x2c04417421435c48c51c63476484494ca7cb64c38d68e74f5108116926536147d56967978187596da8db7dc85d85e81f8e2) ld du bi bc))&&(bs.all (fun a=>bi.contains a))))&&((((U (V oi) la dw ch bs)&&(U (V 0x7c07818028438c48856466076886c974a70b78c7cd80e84f8908d17d27938148558d6897) rb jo bt bk))&&(U (V 0x7807813021834846058468473c854a6cb88c48d40e54f5907117d27937d485579665781889979a85b7dc79d8de81f) vf wc bf bc))&&(U (V 0x2801c12022c32441857066476887496ca60b74c64d68e70f6106d16126536946d571675771875b75c89e8e18e2) 822086720 2665 bd bc))))&&(((((((U (V 0x2406c13c284454560730878a48b68d8105117538d67dc) oy mb bf bd)&&(U (V 0x18178230348460548628788840958a70b48c58d7ce58f4d06518545956d779889981a7db85c81d85f8e08a1) 27263078400 du bf bc))&&(U (V 0x1002814025837048858862c74485c974a8cb58c5cd3ce54f6d08517528d35d48d56567d771889989a75b79d85f8e0) qy nz bf bg))&&(U (V 0x7813024836041858c74485c974a80d50f6908536d6899) dw dw bt bs))&&((((U (V lg) jo jo bv bk)&&([cx,cv,dc,ct].all (fun r=>(cv::[cx,dc,ct]).contains r)))&&([cx,dc,ct].all (fun r=>(cx::[dc,ct]).contains r)))&&(bd.all (fun a=>a==ct||ck.contains a))))&&((((U (V 0x40028110258388470530630740848978a60b38c40d88e50f8106915125135948566d769869971a8dc81e89f) la dw bf bd)&&([4032,dm,cz,db].all (fun r=>(4032::[dm,cz,db]).contains r)))&&(bf.all (fun a=>a==dm||ch.contains a)))&&([dm,cz,db].all (fun r=>(dm::[cz,db]).contains r))))&&((((bf.all (fun a=>a==db||cq.contains a))&&(f8 eu 11 14 bf))&&(U (V pf) oa dx ci bq))&&(U (V 0x4404013823033c43455c658750848954a4cb4cc54d50e5cf4905918d28938147958567d77987d981a85b89c8dd8de89f8e18e2) wl jk bv bu))))&&(((((((br.all (fun a=>bg.contains a))&&(U (V 0x6006c16827437046454865475085c958a4cb48c5cd50e4cf59055175975b85f8e1) oa dt bx br))&&(U (V 0x1c03413424c37c46452864077c858988a70b88c88d40e48f7906115925935948566d77d879989a85b81c89d81e8e2) sd kr be bc))&&(U (V kh) 704815104 sx be bc))&&((((U (V nj) 2730 kr be bc)&&(U (V 0x3404c14c26437c41c54465c75c87498ca48d48e60f7907925937d47158968d77987d989a89b81c8dd81f8a1) 3250 kr be bc))&&(U (V nj) 704645802 du be bc))&&(U (V kh) 704815146 ex be bc)))&&((((U (V 0x4002815828837047054462c75c88c974a70b3cc8cd54e84f6d08918528938547956166d78d871989a7db860) 973082298 nz be bg)&&(U (V kt) 771940398 iu be bc))&&(U (V 0x4c03413427c31c46454863074c878948a60b58c40d58e88f4907115528937d48557966d77d879985a81b89c85d81e89f8e1) oa dt be bc))&&(U (V rl) dy dy be bc)))&&((((be.all (fun a=>a==63||bx.contains a))&&([63,4032,dm,cz].all (fun r=>(63::[4032,dm,cz]).contains r)))&&(be.all (fun a=>a==4032||bv.contains a)))&&([4032,dm,cz].all (fun r=>(4032::[dm,cz]).contains r)))))=true:=by decide +kernel
lemma e6:((((((((((be.all (fun a=>a==dm||ci.contains a))&&([dm,cz].all (fun r=>(dm::[cz]).contains r)))&&(be.all (fun a=>a==cz||bk.contains a)))&&(f8 wg 12 14 be))&&((((U (V 0x2c05c17428c344448760878930a58d70e88f6547d581b) dt dt bi bc)&&(U (V 0x1c02c12022832441853464473884093ca30b64c74d68e70f6d06114d25d35956587597de8df8a1) 11980845 uk bs bk))&&(U (V 0x5c02c17421438c444550620768874980a38b48c50d60e5cf7904914d26936546157d66577596da85c7de81f8608e1) ug 2665 bi bc))&&(U (V 0x4817821836043055478486ca3cb5cd8ce7507d465689a) ow ow bi bj)))&&((((bi.all (fun a=>a==63||bs.contains a))&&([63,dm,dg,db].all (fun r=>(63::[dm,dg,db]).contains r)))&&(bi.all (fun a=>a==dm||bu.contains a)))&&([dm,dg,db].all (fun r=>(dm::[dg,db]).contains r))))&&((((bi.all (fun a=>a==dg||bz.contains a))&&([dg,db].all (fun r=>(dg::[db]).contains r)))&&(U (V ie) qz el bi bi))&&(U (V pf) 234939278 iu bc bc)))&&(((((((f8 po 11 14 bL)&&(f8 dj 10 14 bt))&&(f8 la 10 14 ch))&&(f8 dx 10 14 bq))&&((((f8 la 10 14 cc)&&(f8 oy 10 14 cq))&&(f8 oa 10 14 bx))&&(f8 wl 9 14 bv)))&&((((f8 oa 10 14 ci)&&(U (V ll) 511182750 dx bR bq))&&(f8 511182750 10 14 bR))&&(f8 dy 10 14 bk)))&&((((U (V 0x1401410c22c62c72488cc78d84e80f8907d15d25d35547d88d981a85b89c79d860) jw jk (B 3935) bu)&&(f8 jw 9 14 (B 3935)))&&(f8 po 11 14 cf))&&(cf.all (fun a=>bc.contains a)))))&&(((((((U (V 0x1817824833046057c84c934a64b88e58f7118546d77987d981a85b89c81d8e0) 32715696000 qo cl bk)&&(f8 32715696000 10 14 cl))&&(f8 rc 11 14 co))&&(co.all (fun a=>bl.contains a)))&&((((f8 rc 11 14 cn)&&(f8 ti 11 14 (B 3823)))&&((B 3823).all (fun a=>bg.contains a)))&&(f8 rc 11 14 (B 3807))))&&(((((B 3807).all (fun a=>bl.contains a))&&(f8 jl 10 14 cg))&&(f8 jl 10 14 cd))&&(U (V ll) 238551054 oc bR bq)))&&((((U (V 0x1c03413426434c47c52c64477c87495ca8cb5cc40d4ce70f5908917527136546d56d68577d87196da81d8de85f8a0) 788721711 vk cp bR)&&(f8 788721711 10 14 cp))&&(f8 iv 10 14 cj))&&(f8 iv 10 14 cr))))&&(((((((f8 o6 10 14 ca)&&(U (V 0x4403013c23433844055c64875484c950a58b40c44d44e40f8d27938547d581689781889979a8db7dc85d85e81f8e08a1) jj jk cb bu))&&(f8 jj 9 14 cb))&&(f8 mb 10 14 bw))&&((((U (V 0x6406816c27436047056866c774870964a60b7cc80d84e8cf7908916d27537146156966578188598da89b7dc79d) 22900985856 mt cs br)&&(U (V 0x4003413823033c44458867c780878984a8cb3cc40f8527d38148957968d77987d981a85b89c8dd89e8a1) 20401172499 ex bj bc))&&(cs.all (fun a=>bj.contains a)))&&(f8 vd 11 14 cs)))&&((((U (V 0x28058110270340488520650740868938a80b80c5cd88e74f4508d18d28d38946158167978988d981a8db79c7dd81e89f8e1) rt ex bn bc)&&(U (V 0x2801c12022431842c540c59271889e) jp jp cm bq))&&(cm.all (fun a=>bo.contains a)))&&(f8 dj 10 14 cm)))&&((((f8 ti 11 14 (B 3055))&&((B 3055).all (fun a=>bg.contains a)))&&(U (V 0x1401410c21431444463073c834938a40b8cc78d84e7cf8108915d25d35545d55d681889979a8db7dc85d85e81f8e08a1) qy jk (B 3039) bu))&&(f8 qy 9 14 (B 3039)))))=true:=by decide +kernel
lemma A3:((((f8 dw 10 14 bs)&&((f8 dw 10 14 ck)&&(f8 jk 9 14 bu)))&&((f8 je 10 14 bz)&&(f8 dt 10 14 br)))&&((U (V 0x3806812035048053c66c754a84b44c74d80e84f5d08d15d27138978d88d981a85b89c79d8df) ma jk ce bu)&&(f8 ma 9 14 ce)))=true:=by decide +kernel
lemma n5:(((((((Z du 1050920 10486276 ni 0 0 5 Pt)&&(Z ex 4296 41475 ni 0 0 5 Pu))&&(Z ed xl 71566341 ff en 0x861861 7 Pv))&&(Z 715 200 515 511 0 0 3 Ot))&&((((Z pu 51401152 67903488 pw 32 32 6 Ou)&&(Z ds jz li df eh 0x218618a28a2 8 Ov))&&(Z 2665 2152 513 255 0 0 4 Ow))&&(Z ea jx lj df 2080 2147 8 Ox)))&&((((Z kr 1050912 8388612 255 0 0 4 Oy)&&(Z ea jx lj df 32 35 8 Oz))&&(Z ea jx lj df 2080 2147 8 Pa))&&(Z ke tw 536871937 vr 0 0 5 Pb)))&&((((Z sf 1196064 8921094 ni 0 0 4 Pc)&&(Z du 1050920 10486276 ni 32 33 6 Pd))&&(Z nz 302123184 536945666 ef io 0x218e3 8 Ix))&&(Z ea jx lj df eh 0x217e38618a2 8 Fh)))=true:=by decide +kernel
lemma n6:(((((((Z ea jx lj df ec 0x238618a2 8 Fi)&&(Z jn 1196072 11051014 ef 0 0 7 Pe))&&(Z jn 1196072 11051014 ef 32 33 6 Pf))&&(Z mt 302121008 536944642 ni 32 34 7 Pg))&&((((Z wy 50469088 536879107 pw 32 32 8 Ph)&&(Z ds jz li df 32 32 9 Pi))&&(Z lx 45097294016 1073783296 pw 32 34 7 Pj))&&(Z ds jz li df io 0x238a2 9 Pk)))&&((((Z jy 19646120384 5435819008 pw io 0x228a0 7 Pl)&&(Z tu 301990288 67109894 ni 0 0 6 Pm))&&(Z ds jz li df en 0x8a28a1 9 Ha))&&(Z ds jz li df ei 0x922922922 9 Hb)))&&((((Z ds jz li df ec 0x24924862 9 Hc)&&(Z il jg sk dk en 0x8238e2 10 Hd))&&(Z dq fc gu dh 32 32 11 He))&&(Z ex 4296 41475 ni 32 34 6 Hf)))=true:=by decide +kernel
lemma n7:(((((((Z my xj xt di en 0x8a28a2 9 Hg)&&(Z xg 319836176 72163335 dd io 0x218a2 9 Hh))&&(Z dq fc gu dh 2080 2145 11 Hi))&&(Z uv 137448 41475 ef 32 32 7 Hj))&&((((Z um 50469096 671130115 dd en 0x862862 9 Hk)&&(Z sx 136 41474 255 0 0 4 Hl))&&(Z iu 17826120 203686405 ef 2080 2145 8 Hm))&&(Z dq fc gu dh 2080 2209 11 Hn)))&&((((Z dq fc gu dh 32 32 11 Ho)&&(Z wc 4168 33281 511 0 0 4 Hp))&&(Z 14110773 1200176 12910597 ff 0 0 8 Hq))&&(Z eo qh oo dd 32 32 9 Hr)))&&((((Z oc 17825800 203685893 vr 0 0 7 Hs)&&(Z ww 17828192 612630533 ff 32 32 8 Ht))&&(Z eo qh oo dd 32 32 9 Hu))&&(Z eo qh oo dd 0 0 9 Hv)))=true:=by decide +kernel
lemma n8:(((((((Z eo qh oo dd kk 0x249218e38a4924 9 Eu)&&(Z eo qh oo dd ei 0x8e38a4924 9 Ev))&&(Z uw 45148539328 6118179328 dk 32 32 10 Hw))&&(Z dq fc gu dh 2080 2144 11 Hx))&&((((Z dq fc gu dh 32 34 11 Hy)&&(Z dr jg pt df en 0x8a18a2 9 Hz))&&(Z dr jg pt df 32 33 9 Ia))&&(Z dr jg pt df ei 0x8a29248a2 9 Ex)))&&((((Z dr jg pt df en 0x9248a2 9 Ey)&&(Z il jg sk dk 32 32 10 Ib))&&(Z dq fc gu dh 32 32 11 Ic))&&(Z il jg sk dk ec 0x208a28a2 9 Id)))&&((((Z ep og ng df 0 0 8 Ie)&&(Z ep og ng df ec 0x218a38e2 8 If))&&(Z ep og ng df 2080 2274 8 Ig))&&(Z ep og ng df 32 34 8 Ih)))=true:=by decide +kernel
lemma n9:(((((((Z ep og ng df 32 32 8 Ii)&&(Z ep og ng df ec 0x218a28a2 8 Ij))&&(Z ek rz qs dd 0 0 8 Ik))&&(Z ek rz qs dd 2080 2147 8 Il))&&((((Z ek rz qs dd 32 34 8 Im)&&(Z ek rz qs dd en 0x8a28a3 8 In))&&(Z dq fc gu dh ms vo 11 Em))&&(Z es o0 pl dd 32 32 9 Lj)))&&((((Z rx 33704352 wx ef 0 0 7 Lf)&&(Z es o0 pl dd en 0x862864 9 Lk))&&(Z lq 302006672 67183622 ff 2080 2145 8 Jm))&&(Z es o0 pl dd 32 32 9 Ll)))&&((((Z es o0 pl dd ec 0x219248a4 9 Lm)&&(Z dq fc gu dh ms vp 11 Fj))&&(Z dq fc gu dh wi wh 11 Fk))&&(Z qt 318788048 67183623 dd ec 0x208a2862 8 Io)))=true:=by decide +kernel
lemma o2:(((((((Z jo xk 536871938 vr 0 0 7 Ip)&&(Z wo xk 549979138 ff 32 32 8 Iq))&&(Z dj fb fa di 32 32 9 Ir))&&(Z jk 36557705216 5972697088 ef en 0x921924 9 Is))&&((((Z jd vb vw di 32 32 10 It)&&(Z dj fb fa di 32 33 9 Iu))&&(Z dj fb fa di 32 33 9 Iv))&&(Z jp tw xd ff io 0x21860 6 Jj)))&&((((Z dj fb fa di ec 0x229248e1 9 Iw)&&(Z jd vb vw di io 0x23822 9 Iz))&&(Z dj fb fa di 2080 2082 9 Jd))&&(Z dj fb fa di im rk 9 Er)))&&((((Z dj fb fa di im rk 9 Fl)&&(Z dj fb fa di kk 0x229249248648e3 9 Fm))&&(Z eg ui tz ef 0 0 8 Je))&&(Z eg ui tz ef 0 0 8 Jf)))=true:=by decide +kernel
lemma o4:(((((((Z eg ui tz ef 2080 2209 8 Jg)&&(Z dj fb fa di 32 32 9 Jh))&&(Z jj xm wu ef ej 0x8238638e38e1 8 Ez))&&(Z jj xm wu ef eh 0x238638e38e1 8 Fa))&&((((Z dj fb fa di 32 32 9 Ji)&&(Z dj fb fa di em 0x9228638e49238e38a1 9 Ei))&&(Z dj fb fa di lm 0x228638e49238e38e1 9 Ej))&&(Z dz jc jr da ei 0x821861924 10 Ff)))&&((((Z dz jc jr da ei 0x821862924 10 Fg)&&(Z ea jx lj df ec 0x208a2924 9 Iy))&&(Z dz jc jr da 2080 2080 10 Ja))&&(Z dz jc jr da 2080 2081 10 Jb)))&&((((Z dz jc jr da lm 0x268a1920965961924 10 Jc)&&(Z dz jc jr da lm 0x209239249218618a2 10 Es))&&(Z dz jc jr da im 0x8249249218618a2 10 Et))&&(Z dx ky kz dd ei 0x8e28248e2 9 Jk)))=true:=by decide +kernel
lemma o5:(((((((Z eb jf jq dl 2080 2145 11 Jl)&&(Z dt nd mw dd 32 32 9 Jn))&&(Z dt nd mw dd 32 32 9 Jo))&&(Z dt nd mw dd 32 32 9 Jp))&&((((Z dt nd mw dd eh 0x20863864921 9 Fd)&&(Z dt nd mw dd ei 0x863864921 9 Fe))&&(Z eb jf jq dl 2080 2145 11 Jq))&&(Z eb jf jq dl 2080 2210 11 Jr)))&&((((Z eb jf jq dl 2080 2146 11 Js)&&(Z eb jf jq dl 2080 2146 11 Jt))&&(Z po 51401160 xr da eh 0x238e58e08a3 9 Ju))&&(Z dp fe gv de 2080 2145 10 Jv)))&&((((Z dp fe gv de 2080 2145 10 Jw)&&(Z dx ky kz dd 32 33 9 Jx))&&(Z dx ky kz dd 32 32 9 Jy))&&(Z dx ky kz dd eh 0x208a29248e3 9 Ew)))=true:=by decide +kernel
lemma o7:(((((((Z dx ky kz dd eh 0x228a29248e3 9 Fn)&&(Z dx ky kz dd ei 0x8a29248e3 9 Fo))&&(Z dp fe gv de 2080 2080 10 Jz))&&(Z dp fe gv de 2080 2080 10 Ka))&&((((Z dp fe gv de 32 32 10 Kb)&&(Z dp fe gv de 32 33 10 Kc))&&(Z dp fe gv de 32 33 10 Kd))&&(Z dp fe gv de 32 33 10 Ke)))&&((((Z dp fe gv de wk wj 10 Ek)&&(Z dp fe gv de xv xu 10 El))&&(Z eb jf jq dl kk 0x208628e59648e5 11 En))&&(Z eb jf jq dl ej 0x8218a39658e5 11 Eo)))&&((((Z dn fd gw de 2080 2081 10 Kf)&&(Z ed xl 71566341 ff io 0x228a3 8 Kg))&&(Z mu 33701920 wx ni 32 34 7 Kh))&&(Z dn fd gw de 32 32 10 Ki)))=true:=by decide +kernel
lemma o8:(((((((Z dy nf mx dd 32 33 9 Kj)&&(Z dy nf mx dd ec 0x22922823 9 Kk))&&(Z dy nf mx dd 32 32 9 Kl))&&(Z dy nf mx dd 32 32 9 Km))&&((((Z dy nf mx dd ei 0x8a48e3921 9 Kn)&&(Z dn fd gw de 2080 2080 10 Ko))&&(Z dn fd gw de 2080 2080 10 Kp))&&(Z dn fd gw de 32 33 10 Kq)))&&((((Z dn fd gw de 32 32 10 Kr)&&(Z dn fd gw de 32 32 10 Ks))&&(Z dn fd gw de 0 0 10 Kt))&&(Z dn fd gw de 32 33 10 Ku)))&&((((Z dn fd gw de ej 0x8a5864862922 10 Kv)&&(Z et mz mv da 2080 2145 10 Kw))&&(Z et mz mv da 2080 2145 10 Kx))&&(Z et mz mv da 2080 2081 10 Ky)))=true:=by decide +kernel
lemma n0:(((((((Z et mz mv da 2080 2080 10 Kz)&&(Z 112347 4312 108035 ef 2080 2080 6 La))&&(Z et mz mv da ej 0x860864924922 10 Ep))&&(Z et mz mv da eh 0x20864924922 10 Eq))&&((((Z vq 1069512 2925063 dd ec 0x238a2922 9 Lb)&&(Z mb vi vy dd io 0x228a1 9 Lc))&&(Z uk 303040896 617088000 ff 32 35 8 Ld))&&(Z my xj xt di ej 0x8628a19228a2 8 Le)))&&((((Z ot uz vz di en 0x8628e2 9 Lg)&&(Z s9 10772021632 4498915840 ff io 0x228e3 8 Lh))&&(Z ot uz vz di 32 32 9 Li))&&(Z a8 dv ey cu ez rm 14 Bz)))&&((((Z qo 303188352 617161728 di ec 0x238e1962 10 Ca)&&(Z ee ka lh da 32 32 11 Cb))&&(Z je vc vx df io 0x228a2 10 Cc))&&(Z ee ka lh da 32 32 11 Cd)))=true:=by decide +kernel
lemma n1:(((((((Z je vc vx df 2080 2210 10 Ce)&&(Z ee ka lh da 32 32 11 Cf))&&(Z jl 10787750344 5570036231 di ec 0x258e38a2 10 Cg))&&(Z ee ka lh da 32 32 11 Ch))&&((((Z o6 10738487744 5371634176 di en 0x8e28a5 10 Ci)&&(Z ee ka lh da 32 32 11 Cj))&&(Z ee ka lh da jt xw 11 Ck))&&(Z ev lz nn da 32 33 10 Cl)))&&((((Z ev lz nn da 32 32 10 Cm)&&(Z ev lz nn da 32 33 10 Cn))&&(Z 14380470 1198512 13181958 di 32 34 9 Co))&&(Z ev lz nn da 32 32 10 Cp)))&&((((Z ev lz nn da 2080 2276 10 Cq)&&(Z wt 34752896 749249024 dd 2080 2083 8 Cr))&&(Z a8 dv ey cu em 0x9e79e69238e28e4924 14 Cs))&&(Z a8 dv ey cu im 0xa28a249238e4924 14 Ct)))=true:=by decide +kernel
lemma n2:(((((((Z ow 36508422176 5377892359 dd io 0x238a3 8 Cu)&&(Z ew mf nm df 32 33 9 Cv))&&(Z ew mf nm df 2080 2210 9 Cw))&&(Z ew mf nm df 32 33 9 Cx))&&((((Z ew mf nm df ec 0x238e28e2 9 Fb)&&(Z ew mf nm df ec 0x228e38e2 9 Fc))&&(Z el ly nl da en 0x8218a5 10 Cy))&&(Z a8 dv ey cu ej 0x9639279648e4 14 Cz)))&&((((Z a8 dv ey cu im 0xa249259e79e4924 14 Da)&&(Z a8 dv ey cu ej 0xa249659e3924 14 Db))&&(Z a8 dv ey cu ei 0x9e5924924 14 Dc))&&(Z ti 303188400 617161734 dk jt xx 11 Dd)))&&((((Z mb vi vy dd io 0x22862 10 De)&&(Z eu lu nq de 32 32 11 Df))&&(Z dw lw nr iw io 0x258a2 10 Dg))&&(Z eu lu nq de 32 32 11 Dh)))=true:=by decide +kernel
lemma n3:(((((((Z dw lw nr iw kk 0x239628a5965962 10 Di)&&(Z eu lu nq de 32 32 11 Dj))&&(Z eu lu nq de ej 0x8669a38649a6 11 Dk))&&(Z dw lw nr iw 32 33 9 Dl))&&((((Z dw lw nr iw 32 33 9 Dm)&&(Z dw lw nr iw en 0x9248a4 9 Dn))&&(Z eu lu nq de ej 0x8629218a69a4 11 Do))&&(Z dy nf mx dd en 0x8a18e2 10 Dp)))&&((((Z fx ox oq dk 32 32 11 Dq)&&(Z dx ky kz dd eh 0x21962924922 10 Dr))&&(Z fx ox oq dk 32 32 11 Ds))&&(Z fx ox oq dk 32 33 11 Dt)))&&((((Z dt nd mw dd en 0x8a28e2 10 Du)&&(Z fx ox oq dk 32 32 11 Dv))&&(Z fx ox oq dk jt xy 11 Dw))&&(Z wg 318921208 738305543 te 32 32 12 Dx)))=true:=by decide +kernel
lemma u7:(((((Z el ly nl da 32 32 10 Dy)&&(Z el ly nl da 32 32 10 Dz))&&((Z el ly nl da 32 33 10 Ea)&&((Z el ly nl da ei 0x8659618a4 10 Eb)&&(Z a8 dv ey cu em 0x926a298e49638e4924 14 Ec))))&&((Z po 51401160 xr da eh 0x228a18a2926 11 Ed)&&(Z vk 10772021640 4498915846 0xffffffffffffff en 0x8a1961 10 Ee)))&&((Z vd 28236075032 5570142215 dk io 0x248e2 11 Ef)&&((Z jp tw xd ff 32 35 8 Eg)&&(Z dj fb fa di ec 0x218e48e1 10 Eh))))=true:=by decide +kernel
lemma N4:a4 du 1050920 10486276 ni 0 0 5 [] Pt Y=true:=by decide +kernel
lemma s0:b6 du 5:=o9 (I (I n5)) a3 N4
lemma s1:b6 pn 5:=c6 (X (I (I (I b9))) (a5 s0))
lemma g2:b6 it 5:=c6 (X (G (I (I b9))) (a5 s0))
lemma qd:a4 ex 4296 41475 ni 0 0 5 [] Pu Y=true:=by decide +kernel
lemma j5:b6 ex 5:=o9 (G (I n5)) a3 qd
lemma w7:b6 kx 5:=c6 (X (F (I (I b9))) (a5 j5))
lemma y6:b6 lk 5:=c6 (X (H (I (I b9))) (a5 j5))
lemma qe:a4 ed xl 71566341 ff en 0x861861 7 [] Pv Y=true:=by decide +kernel
lemma k9:b6 ed 7:=o9 (F (I n5)) (E s1 (E g2 (E w7 (E y6 a3)))) qe
lemma Z2:b6 uo 7:=c6 (X (I (G (I b9))) (a5 k9))
lemma H1:b6 ol 7:=c6 (X (G (G (I b9))) (a5 k9))
lemma N5:b6 me 7:=c6 (X (F (G (I b9))) (a5 k9))
lemma zO:b6 20401173715 7:=c6 (X (H (G (I b9))) (a5 k9))
lemma X6:b6 s5 7:=c6 (X (I (F (I b9))) (a5 k9))
lemma zP:b6 md 5:=c6 (X (G (F (I b9))) (a5 s0))
lemma X7:b6 oz 5:=c6 (X (F (F (I b9))) (a5 s0))
lemma X8:b6 ud 5:=c6 (X (H (F (I b9))) (a5 s0))
lemma Pn:b6 pm 5:=c6 (X (I (H (I b9))) (a5 s0))
lemma yU:a4 715 200 515 511 0 0 3 [] Ot Y=true:=by decide +kernel
lemma M9:b6 715 3:=o9 (H (I n5)) a3 yU
lemma A4:b6 ua 5:=c6 (X (G (H (I b9))) (a5 s0))
lemma yV:a4 pu 51401152 67903488 pw 32 32 6 [] Ou Y=true:=by decide +kernel
lemma C9:b6 pu 6:=o9 (I (G n5)) (E A4 a3) yV
lemma Po:b6 vh 6:=c6 (X (F (H (I b9))) (a5 C9))
lemma X9:b6 uc 6:=c6 (X (H (H (I b9))) (a5 C9))
lemma Y0:b6 ut 6:=c6 (X (I (I (G b9))) (a5 C9))
lemma yW:a4 ds jz li df eh 0x218618a28a2 8 [] Ov Y=true:=by decide +kernel
lemma Pp:b6 ds 8:=o9 (G (G n5)) (E zP (E X7 (E X8 (E Pn (E Po (E X9 (E Y0 a3))))))) yW
lemma G5:b6 er 8:=c6 (X (G (I (G b9))) (a5 Pp))
lemma yX:a4 2665 2152 513 255 0 0 4 [] Ow bc=true:=by decide +kernel
lemma k3:N 2665 bc 4:=e1 (F (G n5)) a3 yX
lemma Y1:N s3 bi 4:=X (F (I (G b9))) k3
lemma Y4:b6 lx 6:=c6 (X (H (I (G b9))) (a5 C9))
lemma yY:a4 ea jx lj df 2080 2147 8 [] Ox bi=true:=by decide +kernel
lemma zQ:O ea bi 8 []:=b3 (H (G n5)) (E Y1 (E (a1 2047 Y4) a3)) yY
lemma yZ:a4 kr 1050912 8388612 255 0 0 4 [] Oy bc=true:=by decide +kernel
lemma m6:N kr bc 4:=e1 (I (F n5)) a3 yZ
lemma Y2:N td bh 4:=X (I (G (G b9))) m6
lemma zA:a4 ea jx lj df 32 35 8 [ct] Oz bh=true:=by decide +kernel
lemma zR:O ea bh 8 [ct]:=b3 (G (F n5)) (E Y2 a3) zA
lemma Pq:N wz be 4:=X (G (G (G b9))) k3
lemma Y3:b6 sv 6:=c6 (X (F (G (G b9))) (a5 C9))
lemma zB:a4 ea jx lj df 2080 2147 8 [cy,ct] Pa be=true:=by decide +kernel
lemma zS:O ea be 8 [cy,ct]:=b3 (F (F n5)) (E Pq (E (a1 3967 Y3) a3)) zB
lemma D0:b6 lc 5:=c6 (X (H (G (G b9))) (a5 s0))
lemma N0:b6 ri 5:=c6 (X (I (F (G b9))) (a5 s0))
lemma zC:a4 ke tw 536871937 vr 0 0 5 [] Pb Y=true:=by decide +kernel
lemma N1:b6 ke 5:=o9 (H (F n5)) a3 zC
lemma zD:a4 sf 1196064 8921094 ni 0 0 4 [] Pc Y=true:=by decide +kernel
lemma G6:b6 sf 4:=o9 (I (H n5)) a3 zD
lemma M5:b6 tm 4:=c6 (X (G (F (G b9))) (a5 G6))
lemma Ms:N wp bg 4:=X (F (F (G b9))) k3
lemma Mt:N wr bg 4:=X (H (F (G b9))) m6
lemma zE:a4 du 1050920 10486276 ni 32 33 6 [] Pd bc=true:=by decide +kernel
lemma k5:N du bc 6:=e1 (G (H n5)) (E m6 a3) zE
lemma L4:N tj bg 6:=X (I (H (G b9))) k5
set_option maxHeartbeats 0 in
lemma lN:a4 nz 302123184 536945666 ef io 0x218e3 8 [] Ix bg=true:=by decide +kernel
lemma y5:N nz bg 8:=e1 (F (H n5)) (E Ms (E Mt (E L4 a3))) lN
lemma U9:N jw bf 8:=X (G (H (G b9))) y5
lemma L2:N rj bf 6:=X (F (H (G b9))) k5
lemma Ze:a4 ea jx lj df eh 0x217e38618a2 8 [cv,cy,ct] Fh bf=true:=by decide +kernel
lemma jG:O ea bf 8 [cv,cy,ct]:=b3 (H (H n5)) (E (a1 4031 D0) (E (a1 4031 N0) (E (a1 4031 Y3) (E (a1 4031 Y4) (E (a1 4031 M5) (E U9 (E L2 a3))))))) Ze
lemma Zf:a4 ea jx lj df ec 0x238618a2 8 [cx,cv,cy,ct] Fi Y=true:=by decide +kernel
lemma jH:O ea Y 8 [cx,cv,cy,ct]:=b3 (I (I n6)) (E (a5 D0) (E (a5 N0) (E (a5 Y3) (E (a5 Y4) (E (a5 M5) a3))))) Zf
lemma zT:O ea Y 8 [cv,cy,ct]:=b8 cx (H (H (G b9))) jG (b7 (I (I (F b9))) jH)
lemma zU:O ea Y 8 [cy,ct]:=b8 cv (G (I (F b9))) zS (b7 (F (I (F b9))) zT)
lemma zV:O ea Y 8 [ct]:=b8 cy (H (I (F b9))) zR (b7 (I (G (F b9))) zU)
lemma zW:O ea Y 8 []:=b8 ct (G (G (F b9))) zQ (b7 (F (G (F b9))) zV)
lemma Y5:b6 ea 8:=c6 (j0 zW)
lemma zF:a4 jn 1196072 11051014 ef 0 0 7 [] Pe bc=true:=by decide +kernel
lemma N2:N jn bc 7:=e1 (G (I n6)) a3 zF
lemma zX:N tq be 7:=X (H (G (F b9))) N2
lemma zG:a4 jn 1196072 11051014 ef 32 33 6 [] Pf Y=true:=by decide +kernel
lemma w5:b6 jn 6:=o9 (F (I n6)) (E G6 a3) zG
lemma Y6:b6 tb 6:=c6 (X (I (F (F b9))) (a5 w5))
lemma G7:b6 qj 6:=c6 (X (G (F (F b9))) (a5 w5))
lemma Pr:N wq bi 4:=X (F (F (F b9))) m6
lemma zH:a4 mt 302121008 536944642 ni 32 34 7 [] Pg br=true:=by decide +kernel
lemma w6:N mt br 7:=e1 (H (I n6)) (E (c0 (H (F (F b9))) Pr) a3) zH
lemma zY:N ph br 7:=X (I (H (F b9))) w6
lemma zI:a4 wy 50469088 536879107 pw 32 32 8 [] Ph br=true:=by decide +kernel
lemma zZ:N wy br 8:=e1 (I (G n6)) (E zY a3) zI
lemma Y7:N jy bw 8:=X (G (H (F b9))) zZ
lemma zJ:a4 ds jz li df 32 32 9 [] Pi bw=true:=by decide +kernel
lemma qa:O ds bw 9 []:=b3 (G (G n6)) (E Y7 a3) zJ
lemma G8:N md bd 6:=X (F (H (F b9))) k5
lemma Y8:N s2 bj 4:=X (H (H (F b9))) k3
lemma zK:a4 lx 45097294016 1073783296 pw 32 34 7 [] Pj bu=true:=by decide +kernel
lemma Ps:N lx bu 7:=e1 (F (G n6)) (E (c0 (I (I (H b9))) Y8) a3) zK
set_option maxHeartbeats 0 in
lemma zL:a4 ds jz li df io 0x238a2 9 [dc] Pk cl=true:=by decide +kernel
lemma qb:O ds cl 9 [dc]:=b3 (H (G n6)) (E (c0 (G (I (H b9))) G8) (E (a1 3837 X9) (E (a1 3837 Pn) a3))) zL
lemma Y9:N s7 bd 4:=X (F (I (H b9))) k3
lemma A5:N np bd 4:=X (H (I (H b9))) k3
lemma zM:a4 jy 19646120384 5435819008 pw io 0x228a0 7 [] Pl bd=true:=by decide +kernel
lemma N3:N jy bd 7:=e1 (I (F n6)) (E G8 (E Y9 (E A5 a3))) zM
lemma zN:a4 tu 301990288 67109894 ni 0 0 6 [] Pm bk=true:=by decide +kernel
lemma Z0:N tu bk 6:=e1 (G (F n6)) a3 zN
lemma qc:N 23622411648 bv 6:=X (I (G (H b9))) Z0
lemma jQ:a4 ds jz li df en 0x8a28a1 9 [cw,dc] Ha bv=true:=by decide +kernel
lemma oD:O ds bv 9 [cw,dc]:=b3 (F (F n6)) (E (c0 (G (G (H b9))) N3) (E qc (E (a1 3965 Po) (E (a1 3965 Y0) a3)))) jQ
lemma B9:N qu bd 4:=X (F (G (H b9))) k3
lemma oE:N oz bf 6:=X (H (G (H b9))) k5
lemma Lq:N wd bf 4:=X (I (F (H b9))) k3
lemma jR:a4 ds jz li df ei 0x922922922 9 [cv,cw,dc] Hb bt=true:=by decide +kernel
lemma oF:O ds bt 9 [cv,cw,dc]:=b3 (H (F n6)) (E (a1 4029 X9) (E (c0 (G (F (H b9))) A5) (E (c0 (G (F (H b9))) G8) (E (c0 (G (F (H b9))) B9) (E (c0 (F (F (H b9))) oE) (E (c0 (F (F (H b9))) Lq) a3)))))) jR
set_option maxHeartbeats 0 in
lemma jS:a4 ds jz li df ec 0x24924862 9 [cx,cv,cw,dc] Hc bd=true:=by decide +kernel
lemma oG:O ds bd 9 [cx,cv,cw,dc]:=b3 (I (H n6)) (E G8 (E N3 (E Y9 (E A5 (E B9 a3))))) jS
lemma oH:O ds bd 9 [cv,cw,dc]:=b8 cx (H (F (H b9))) oF (b7 (I (H (H b9))) oG)
lemma oI:O ds bd 9 [cw,dc]:=b8 cv (G (H (H b9))) oD (b7 (F (H (H b9))) oH)
lemma oJ:O ds bd 9 [dc]:=b8 cw (H (H (H b9))) qb (b7 (I (I (I c5))) oI)
lemma oK:O ds bd 9 []:=b8 dc (G (I (I c5))) qa (b7 (F (I (I c5))) oJ)
lemma E9:N ds bd 9:=j0 oK
lemma Lr:N dr be 9:=X (H (I (I c5))) E9
set_option maxHeartbeats 0 in
lemma jT:a4 il jg sk dk en 0x8238e2 10 [] Hd be=true:=by decide +kernel
lemma Ls:N il be 10:=e1 (G (H n6)) (E zX (E (a1 3967 Y6) (E (a1 3967 G7) (E Lr a3)))) jT
lemma Lt:N jv bi 10:=X (I (G (I c5))) Ls
lemma jU:a4 dq fc gu dh 32 32 11 [] He bi=true:=by decide +kernel
lemma oL:O dq bi 11 []:=b3 (F (H n6)) (E Lt a3) jU
lemma z6:N kf bc 6:=X (G (G (I c5))) k5
lemma J9:N tr bc 6:=X (F (G (I c5))) k5
lemma jV:a4 ex 4296 41475 ni 32 34 6 [] Hf bc=true:=by decide +kernel
lemma j4:N ex bc 6:=e1 (H (H n6)) (E (a1 4094 M9) a3) jV
lemma Lu:N vs bc 6:=X (H (G (I c5))) j4
lemma T0:N nh bc 6:=X (I (F (I c5))) j4
lemma jW:a4 my xj xt di en 0x8a28a2 9 [] Hg bc=true:=by decide +kernel
lemma K0:N my bc 9:=e1 (I (I n7)) (E z6 (E J9 (E Lu (E T0 a3)))) jW
lemma Lv:N jl bh 9:=X (G (F (I c5))) K0
lemma oM:N ob bl 6:=X (F (F (I c5))) j4
lemma oN:N kx bl 6:=X (H (F (I c5))) j4
lemma Lw:N pv bl 7:=X (I (H (I c5))) N2
set_option maxHeartbeats 0 in
lemma jX:a4 xg 319836176 72163335 dd io 0x218a2 9 [] Hh bl=true:=by decide +kernel
lemma oO:N xg bl 9:=e1 (G (I n7)) (E oM (E oN (E Lw a3))) jX
lemma Lx:N vj bh 9:=X (G (H (I c5))) oO
lemma jY:a4 dq fc gu dh 2080 2145 11 [ct] Hi bh=true:=by decide +kernel
lemma oP:O dq bh 11 [ct]:=b3 (F (I n7)) (E Lv (E Lx a3)) jY
lemma T1:N kv bc 6:=X (F (H (I c5))) k5
lemma jZ:a4 uv 137448 41475 ef 32 32 7 [] Hj bc=true:=by decide +kernel
lemma Ly:N uv bc 7:=e1 (H (I n7)) (E j4 a3) jZ
lemma kA:a4 um 50469096 671130115 dd en 0x862862 9 [] Hk bc=true:=by decide +kernel
lemma Lz:N um bc 9:=e1 (I (G n7)) (E T0 (E (a1 4094 Z2) (E T1 (E Ly a3)))) kA
lemma Ma:N ou bl 9:=X (H (H (I c5))) Lz
lemma Mb:N rf bc 6:=X (I (I (G c5))) j4
lemma Mc:N iz bc 6:=X (G (I (G c5))) j4
lemma kB:a4 sx 136 41474 255 0 0 4 [] Hl bc=true:=by decide +kernel
lemma u8:N sx bc 4:=e1 (G (G n7)) a3 kB
set_option maxHeartbeats 0 in
lemma kC:a4 iu 17826120 203686405 ef 2080 2145 8 [] Hm bc=true:=by decide +kernel
lemma t4:N iu bc 8:=e1 (F (G n7)) (E Mb (E Mc a3)) kC
lemma Md:N o3 bl 8:=X (F (I (G c5))) t4
lemma kD:a4 dq fc gu dh 2080 2209 11 [cy,ct] Hn bl=true:=by decide +kernel
lemma oQ:O dq bl 11 [cy,ct]:=b3 (H (G n7)) (E Ma (E Md a3)) kD
lemma oR:N jv be 10:=X (H (I (G c5))) Ls
lemma kE:a4 dq fc gu dh 32 32 11 [cw,cy,ct] Ho be=true:=by decide +kernel
lemma oS:O dq be 11 [cw,cy,ct]:=b3 (I (F n7)) (E oR a3) kE
lemma kF:a4 wc 4168 33281 511 0 0 4 [] Hp bc=true:=by decide +kernel
lemma C0:N wc bc 4:=e1 (G (F n7)) a3 kF
set_option maxHeartbeats 0 in
lemma kG:a4 14110773 1200176 12910597 ff 0 0 8 [] Hq cn=true:=by decide +kernel
lemma oT:N 14110773 cn 8:=e1 (F (F n7)) a3 kG
lemma oU:N 754977645 cc 8:=X (I (G (G c5))) oT
lemma kH:a4 eo qh oo dd 32 32 9 [] Hr cc=true:=by decide +kernel
lemma oV:O eo cc 9 []:=b3 (H (F n7)) (E oU a3) kH
lemma kI:a4 oc 17825800 203685893 vr 0 0 7 [] Hs bq=true:=by decide +kernel
lemma y4:N oc bq 7:=e1 (I (H n7)) a3 kI
lemma Me:N tn bq 7:=X (G (G (G c5))) y4
lemma kJ:a4 ww 17828192 612630533 ff 32 32 8 [] Ht bq=true:=by decide +kernel
lemma oW:N ww bq 8:=e1 (G (H n7)) (E Me a3) kJ
lemma kK:a4 eo qh oo dd 32 32 9 [cz] Hu bq=true:=by decide +kernel
lemma oX:O eo bq 9 [cz]:=b3 (F (H n7)) (E oW a3) kK
lemma oY:N 38664290304 bi 4:=X (F (G (G c5))) k3
set_option maxHeartbeats 0 in
lemma kL:a4 eo qh oo dd 0 0 9 [dg,cz] Hv bt=true:=by decide +kernel
lemma oZ:O eo bt 9 [dg,cz]:=b3 (H (H n7)) a3 kL
lemma K1:N tp bf 4:=X (H (G (G c5))) u8
lemma Mf:N xq bf 4:=X (I (F (G c5))) u8
lemma K2:N uh bf 4:=X (G (F (G c5))) k3
lemma Mg:N kv bf 6:=X (F (F (G c5))) k5
lemma K3:b6 rf 5:=c6 (X (H (F (G c5))) (a5 j5))
lemma w3:b6 iz 5:=c6 (X (I (H (G c5))) (a5 j5))
lemma U6:N tn bL 7:=X (G (H (G c5))) y4
lemma z8:N pk bc 4:=X (F (H (G c5))) m6
lemma Yr:a4 eo qh oo dd kk 0x249218e38a4924 9 [4032,dg,cz] Eu bL=true:=by decide +kernel
lemma iR:O eo bL 9 [4032,dg,cz]:=b3 (I (I n8)) (E (c0 (H (H (G c5))) K1) (E (c0 (H (H (G c5))) Mf) (E (c0 (H (H (G c5))) K2) (E (c0 (H (H (G c5))) Mg) (E (a1 4030 K3) (E (a1 4030 w3) (E U6 (E (c0 (I (I (F c5))) k3) (E (c0 (I (I (F c5))) z8) a3))))))))) Yr
set_option maxHeartbeats 0 in
lemma Ys:a4 eo qh oo dd ei 0x8e38a4924 9 [63,4032,dg,cz] Ev bf=true:=by decide +kernel
lemma iS:O eo bf 9 [63,4032,dg,cz]:=b3 (G (I n8)) (E K1 (E Mf (E K2 (E Mg (E (a1 4031 K3) (E (a1 4031 w3) a3)))))) Ys
lemma pA:O eo bf 9 [4032,dg,cz]:=b8 63 (G (I (F c5))) iR (b7 (F (I (F c5))) iS)
lemma pB:O eo bf 9 [dg,cz]:=b8 4032 (H (I (F c5))) oZ (b7 (I (G (F c5))) pA)
lemma pC:O eo bf 9 [cz]:=b8 dg (G (G (F c5))) oX (b7 (F (G (F c5))) pB)
lemma pD:O eo bf 9 []:=b8 cz (H (G (F c5))) oV (b7 (I (F (F c5))) pC)
lemma K4:N eo bf 9:=j0 pD
lemma pE:N ov bf 9:=X (G (F (F c5))) K4
lemma kM:a4 uw 45148539328 6118179328 dk 32 32 10 [] Hw bf=true:=by decide +kernel
lemma pF:N uw bf 10:=e1 (F (I n8)) (E pE a3) kM
lemma kN:a4 dq fc gu dh 2080 2144 11 [cv,cw,cy,ct] Hx bf=true:=by decide +kernel
lemma pG:O dq bf 11 [cv,cw,cy,ct]:=b3 (H (I n8)) (E pF (E K4 a3)) kN
lemma Mh:N qi bp 8:=X (F (F (F c5))) t4
lemma kO:a4 dq fc gu dh 32 34 11 [cx,cv,cw,cy,ct] Hy bp=true:=by decide +kernel
lemma pH:O dq bp 11 [cx,cv,cw,cy,ct]:=b3 (I (G n8)) (E Mh a3) kO
lemma pI:N 29444014107 cb 7:=X (H (F (F c5))) Ps
lemma pJ:N lf bn 6:=X (I (H (F c5))) k5
lemma kP:a4 dr jg pt df en 0x8a18a2 9 [] Hz cb=true:=by decide +kernel
lemma pK:O dr cb 9 []:=b3 (G (G n8)) (E (c0 (G (H (F c5))) J9) (E (c0 (G (H (F c5))) z6) (E pI (E (c0 (F (H (F c5))) pJ) a3)))) kP
lemma pL:O dr bx 9 [dc]:=n4 [dc] (c0 (H (H (F c5))) Lr)
lemma pM:N kf bL 7:=X (I (I (H c5))) w6
lemma kQ:a4 dr jg pt df 32 33 9 [cv,dc] Ia bL=true:=by decide +kernel
lemma pN:O dr bL 9 [cv,dc]:=b3 (F (G n8)) (E pM a3) kQ
lemma T2:N uu bc 4:=X (G (I (H c5))) m6
lemma Mi:N sd bc 4:=X (F (I (H c5))) k3
lemma Fz:N ql bh 6:=X (H (I (H c5))) k5
lemma Ga:N vm bh 6:=X (I (G (H c5))) k5
lemma Yu:a4 dr jg pt df ei 0x8a29248a2 9 [cx,cv,dc] Ex cg=true:=by decide +kernel
lemma iV:O dr cg 9 [cx,cv,dc]:=b3 (H (G n8)) (E (c0 (G (G (H c5))) z6) (E (c0 (G (G (H c5))) J9) (E (c0 (G (G (H c5))) T2) (E (c0 (G (G (H c5))) Mi) (E (c0 (F (G (H c5))) Fz) (E (c0 (F (G (H c5))) Ga) a3)))))) Yu
lemma Yv:a4 dr jg pt df en 0x9248a2 9 [cx,cv,cy,dc] Ey bc=true:=by decide +kernel
lemma iW:O dr bc 9 [cx,cv,cy,dc]:=b3 (I (F n8)) (E z6 (E J9 (E T2 (E Mi a3)))) Yv
lemma pO:O dr bc 9 [cx,cv,dc]:=b8 cy (H (G (H c5))) iV (b7 (I (F (H c5))) iW)
lemma pP:O dr bc 9 [cv,dc]:=b8 cx (G (F (H c5))) pN (b7 (F (F (H c5))) pO)
lemma pQ:O dr bc 9 [dc]:=b8 cv (H (F (H c5))) pL (b7 (I (H (H c5))) pP)
lemma pR:O dr bc 9 []:=b8 dc (G (H (H c5))) pK (b7 (F (I (I c5))) pQ)
lemma F0:N dr bc 9:=j0 pR
lemma pS:N dr bd 9:=X (F (H (H c5))) F0
lemma kR:a4 il jg sk dk 32 32 10 [] Ib bd=true:=by decide +kernel
lemma Mj:N il bd 10:=e1 (G (F n8)) (E pS a3) kR
lemma pT:N jv bg 10:=X (H (H (H c5))) Mj
lemma kS:a4 dq fc gu dh 32 32 11 [db,cx,cv,cw,cy,ct] Ic bg=true:=by decide +kernel
lemma pU:O dq bg 11 [db,cx,cv,cw,cy,ct]:=b3 (F (F n8)) (E pT a3) kS
lemma T3:b6 ld 5:=c6 (X (I (I (I c8))) (a5 s0))
lemma u9:b6 ir 5:=c6 (X (G (I (I c8))) (a5 j5))
lemma T4:b6 kv 5:=c6 (X (F (I (I c8))) (a5 s0))
lemma K5:b6 pp 5:=c6 (X (H (I (I c8))) (a5 j5))
lemma K6:b6 rd 5:=c6 (X (I (G (I c8))) (a5 s0))
lemma pV:b6 27269531200 6:=c6 (X (G (G (I c8))) (a5 w5))
lemma pW:b6 tq 6:=c6 (X (F (G (I c8))) (a5 w5))
lemma pX:b6 dr 8:=c6 (X (H (G (I c8))) (a5 Pp))
lemma kT:a4 il jg sk dk ec 0x208a28a2 9 [] Id Y=true:=by decide +kernel
lemma T5:b6 il 9:=o9 (H (F n8)) (E G7 (E Y6 (E pV (E pW (E pX a3))))) kT
lemma T6:b6 jv 9:=c6 (X (I (F (I c8))) (a5 T5))
lemma kU:a4 ep og ng df 0 0 8 [] Ie bh=true:=by decide +kernel
lemma pY:O ep bh 8 []:=b3 (I (H n8)) a3 kU
lemma Mk:N xo be 4:=X (G (F (I c8))) u8
lemma Ml:N xn be 4:=X (F (F (I c8))) u8
lemma F1:b6 nh 5:=c6 (X (H (F (I c8))) (a5 j5))
lemma T8:b6 pv 6:=c6 (X (I (H (I c8))) (a5 w5))
lemma kV:a4 ep og ng df ec 0x218a38e2 8 [cy] If be=true:=by decide +kernel
lemma pZ:O ep be 8 [cy]:=b3 (G (H n8)) (E (a1 3967 A4) (E Mk (E Ml (E (a1 3967 F1) (E (a1 3967 T8) a3))))) kV
lemma Mm:N xp bf 4:=X (G (H (I c8))) u8
lemma kW:a4 ep og ng df 2080 2274 8 [cv,cy] Ig bf=true:=by decide +kernel
lemma qA:O ep bf 8 [cv,cy]:=b3 (F (H n8)) (E (a1 4031 A4) (E Mm a3)) kW
lemma kX:a4 ep og ng df 32 34 8 [cx,cv,cy] Ih bg=true:=by decide +kernel
lemma qB:O ep bg 8 [cx,cv,cy]:=b3 (H (H n8)) (E (a1 4079 A4) a3) kX
lemma kY:a4 ep og ng df 32 32 8 [cz,cx,cv,cy] Ii bl=true:=by decide +kernel
lemma qC:O ep bl 8 [cz,cx,cv,cy]:=b3 (I (I n9)) (E Lw a3) kY
lemma T7:b6 tv 5:=c6 (X (F (H (I c8))) (a5 j5))
lemma K7:b6 ty 5:=c6 (X (H (H (I c8))) (a5 j5))
lemma kZ:a4 ep og ng df ec 0x218a28a2 8 [cz,cx,cv,cw,cy] Ij Y=true:=by decide +kernel
lemma qD:O ep Y 8 [cz,cx,cv,cw,cy]:=b3 (G (I n9)) (E (a5 F1) (E (a5 A4) (E (a5 T7) (E (a5 K7) (E (a5 T8) a3))))) kZ
lemma qE:O ep Y 8 [cz,cx,cv,cy]:=b8 cw (I (I (G c8))) qC (b7 (G (I (G c8))) qD)
lemma qF:O ep Y 8 [cx,cv,cy]:=b8 cz (F (I (G c8))) qB (b7 (H (I (G c8))) qE)
lemma qG:O ep Y 8 [cv,cy]:=b8 cx (H (H (G b9))) qA (b7 (I (G (G c8))) qF)
lemma qH:O ep Y 8 [cy]:=b8 cv (G (I (F b9))) pZ (b7 (G (G (G c8))) qG)
lemma qI:O ep Y 8 []:=b8 cy (H (I (F b9))) pY (b7 (F (G (G c8))) qH)
lemma F2:b6 ep 8:=c6 (j0 qI)
lemma T9:b6 je 8:=c6 (X (H (G (G c8))) (a5 F2))
lemma Mn:b6 vv 5:=c6 (X (I (F (G c8))) (a5 j5))
lemma F3:b6 py 5:=c6 (X (G (F (G c8))) (a5 j5))
lemma Mo:N ek bi 9:=X (F (F (G c8))) K4
lemma qJ:O ek bi 8 []:=n4 [] (G9 (by decide) (Mo))
lemma lA:a4 ek rz qs dd 0 0 8 [ct] Ik be=true:=by decide +kernel
lemma qK:O ek be 8 [ct]:=b3 (F (I n9)) a3 lA
lemma lB:a4 ek rz qs dd 2080 2147 8 [cv,ct] Il bf=true:=by decide +kernel
lemma qL:O ek bf 8 [cv,ct]:=b3 (H (I n9)) (E K1 (E (a1 4031 T8) a3)) lB
lemma lC:a4 ek rz qs dd 32 34 8 [cx,cv,ct] Im bg=true:=by decide +kernel
lemma qM:O ek bg 8 [cx,cv,ct]:=b3 (I (G n9)) (E (a1 4079 A4) a3) lC
lemma qN:N ek bl 9:=X (H (F (G c8))) K4
lemma qO:O ek bl 8 [cz,cx,cv,ct]:=n4 [cz,cx,cv,ct] (G9 (by decide) (qN))
lemma K8:b6 lp 5:=c6 (X (I (H (G c8))) (a5 j5))
lemma K9:b6 ph 5:=c6 (X (G (H (G c8))) (a5 s0))
lemma lD:a4 ek rz qs dd en 0x8a28a3 8 [cz,cx,cv,cw,ct] In Y=true:=by decide +kernel
lemma qP:O ek Y 8 [cz,cx,cv,cw,ct]:=b3 (G (G n9)) (E (a5 G6) (E (a5 A4) (E (a5 K8) (E (a5 K9) a3)))) lD
lemma qQ:O ek Y 8 [cz,cx,cv,ct]:=b8 cw (I (I (G c8))) qO (b7 (F (H (G c8))) qP)
lemma qR:O ek Y 8 [cx,cv,ct]:=b8 cz (F (I (G c8))) qM (b7 (H (H (G c8))) qQ)
lemma qS:O ek Y 8 [cv,ct]:=b8 cx (H (H (G b9))) qL (b7 (I (I (F c8))) qR)
lemma qT:O ek Y 8 [ct]:=b8 cv (G (I (F b9))) qK (b7 (G (I (F c8))) qS)
lemma qU:O ek Y 8 []:=b8 ct (G (G (F b9))) qJ (b7 (F (G (F b9))) qT)
lemma F4:b6 ek 8:=c6 (j0 qU)
lemma U0:b6 ov 8:=c6 (X (F (I (F c8))) (a5 F4))
lemma F5:b6 iv 8:=c6 (X (H (I (F c8))) (a5 F2))
lemma U1:b6 ul 8:=c6 (X (I (G (F c8))) (a5 F4))
lemma U2:b6 eo 8:=c6 (X (G (G (F c8))) (a5 F4))
lemma Gy:N se bc 8:=X (F (G (F c8))) t4
lemma Yj:a4 dq fc gu dh ms vo 11 [cz,db,cx,cv,cw,cy,ct] Em bc=true:=by decide +kernel
lemma iG:O dq bc 11 [cz,db,cx,cv,cw,cy,ct]:=b3 (F (G n9)) (E (a1 4094 N5) (E (a1 4094 G7) (E (a1 4094 G5) (E (a1 4094 D0) (E (a1 4094 T3) (E (a1 4094 u9) (E (a1 4094 T4) (E (a1 4094 K5) (E (a1 4094 w3) (E (a1 4094 K6) (E (a1 4094 T6) (E (a1 4094 T9) (E (a1 4094 F5) (E (a1 4094 U1) (E (a1 4094 U2) (E (a1 4094 U0) (E Gy a3))))))))))))))))) Yj
lemma nZ:a4 es o0 pl dd 32 32 9 [] Lj bw=true:=by decide +kernel
lemma yJ:O es bw 9 []:=b3 (H (G n9)) (E Y7 a3) nZ
lemma yK:N 374867328 bv 6:=X (H (G (F c8))) Z0
set_option maxHeartbeats 0 in
lemma nV:a4 rx 33704352 wx ef 0 0 7 [] Lf bd=true:=by decide +kernel
lemma M7:N rx bd 7:=e1 (I (F n9)) a3 nV
lemma Os:N vu bd 7:=X (I (F (F c8))) M7
lemma oA:a4 es o0 pl dd en 0x862864 9 [dc] Lk bv=true:=by decide +kernel
lemma yL:O es bv 9 [dc]:=b3 (G (F n9)) (E (c0 (G (G (H b9))) A5) (E (c0 (G (G (H b9))) N3) (E yK (E (c0 (G (G (H b9))) Os) a3)))) oA
lemma V9:N pm bg 6:=X (G (F (F c8))) k5
lemma mC:a4 lq 302006672 67183622 ff 2080 2145 8 [] Jm bk=true:=by decide +kernel
lemma C4:N lq bk 8:=e1 (F (F n9)) (E Z0 (E (c0 (F (F (F c8))) V9) a3)) mC
lemma yM:N 22906406208 bt 8:=X (H (F (F c8))) C4
lemma oB:a4 es o0 pl dd 32 32 9 [cv,dc] Ll bt=true:=by decide +kernel
lemma yN:O es bt 9 [cv,dc]:=b3 (H (F n9)) (E yM a3) oB
set_option maxHeartbeats 0 in
lemma oC:a4 es o0 pl dd ec 0x219248a4 9 [cx,cv,dc] Lm bd=true:=by decide +kernel
lemma yO:O es bd 9 [cx,cv,dc]:=b3 (I (H n9)) (E B9 (E G8 (E A5 (E Y9 (E Os a3))))) oC
lemma yP:O es bd 9 [cv,dc]:=b8 cx (H (F (H b9))) yN (b7 (F (F (H c5))) yO)
lemma yQ:O es bd 9 [dc]:=b8 cv (G (H (H b9))) yL (b7 (I (H (H c5))) yP)
lemma yR:O es bd 9 []:=b8 dc (G (I (I c5))) yJ (b7 (F (I (I c5))) yQ)
lemma X3:N es bd 9:=j0 yR
lemma Gf:N ou bd 9:=X (I (H (F c8))) X3
lemma Zg:a4 dq fc gu dh ms vp 11 [63,cz,db,cx,cv,cw,cy,ct] Fj bd=true:=by decide +kernel
lemma jI:O dq bd 11 [63,cz,db,cx,cv,cw,cy,ct]:=b3 (G (H n9)) (E (a1 4093 N5) (E (a1 4093 G7) (E (a1 4093 G5) (E (a1 4093 D0) (E (a1 4093 T3) (E (a1 4093 u9) (E (a1 4093 T4) (E (a1 4093 K5) (E (a1 4093 w3) (E (a1 4093 K6) (E (a1 4093 T6) (E (a1 4093 T9) (E (a1 4093 F5) (E (a1 4093 U1) (E (a1 4093 U2) (E (a1 4093 U0) (E Gf a3))))))))))))))))) Zg
set_option maxHeartbeats 0 in
lemma Zh:a4 dq fc gu dh wi wh 11 [63,4032,cz,db,cx,cv,cw,cy,ct] Fk Y=true:=by decide +kernel
lemma jJ:O dq Y 11 [63,4032,cz,db,cx,cv,cw,cy,ct]:=b3 (F (H n9)) (E (a5 N5) (E (a5 G7) (E (a5 G5) (E (a5 D0) (E (a5 T3) (E (a5 u9) (E (a5 T4) (E (a5 K5) (E (a5 w3) (E (a5 K6) (E (a5 T6) (E (a5 T9) (E (a5 F5) (E (a5 U1) (E (a5 U2) (E (a5 U0) a3)))))))))))))))) Zh
lemma iH:O dq Y 11 [63,cz,db,cx,cv,cw,cy,ct]:=b8 4032 (G (H (F c8))) jI (b7 (F (H (F c8))) jJ)
lemma qV:O dq Y 11 [cz,db,cx,cv,cw,cy,ct]:=b8 63 (H (H (F c8))) iG (b7 (I (I (H c8))) iH)
lemma qW:O dq Y 11 [db,cx,cv,cw,cy,ct]:=b8 cz (F (I (G c8))) pU (b7 (G (I (H c8))) qV)
lemma qX:O dq Y 11 [cx,cv,cw,cy,ct]:=b8 db (F (I (H c8))) pH (b7 (H (I (H c8))) qW)
lemma qY:O dq Y 11 [cv,cw,cy,ct]:=b8 cx (H (H (G b9))) pG (b7 (I (G (H c8))) qX)
lemma qZ:O dq Y 11 [cw,cy,ct]:=b8 cv (G (I (F b9))) oS (b7 (G (G (H c8))) qY)
lemma rA:O dq Y 11 [cy,ct]:=b8 cw (I (I (G c8))) oQ (b7 (F (G (H c8))) qZ)
lemma rB:O dq Y 11 [ct]:=b8 cy (H (I (F b9))) oP (b7 (I (G (F b9))) rA)
lemma rC:O dq Y 11 []:=b8 ct (G (G (F b9))) oL (b7 (F (G (F b9))) rB)
lemma Mp:b6 dq 11:=c6 (j0 rC)
lemma U3:b6 os 7:=c6 (X (H (G (H c8))) (a5 k9))
lemma rD:b6 352407573 5:=c6 (X (I (F (H c8))) (a5 s0))
lemma U4:b6 vs 5:=c6 (X (G (F (H c8))) (a5 j5))
lemma Mq:b6 lq 7:=c6 (X (F (F (H c8))) (a5 k9))
lemma lE:a4 qt 318788048 67183623 dd ec 0x208a2862 8 [] Io Y=true:=by decide +kernel
lemma F6:b6 qt 8:=o9 (H (H n9)) (E g2 (E Y0 (E rD (E U4 (E Mq a3))))) lE
lemma L1:b6 ju 8:=c6 (X (H (F (H c8))) (a5 F6))
lemma F7:b6 lv 8:=c6 (X (I (H (H c8))) (a5 Y5))
lemma lF:a4 jo xk 536871938 vr 0 0 7 [] Ip bk=true:=by decide +kernel
lemma w4:N jo bk 7:=e1 (I (I o2)) a3 lF
lemma lG:a4 wo xk 549979138 ff 32 32 8 [] Iq bk=true:=by decide +kernel
lemma rE:N wo bk 8:=e1 (G (I o2)) (E w4 a3) lG
lemma rF:N jp cc 8:=X (G (H (H c8))) rE
lemma lH:a4 dj fb fa di 32 32 9 [] Ir cc=true:=by decide +kernel
lemma rG:O dj cc 9 []:=b3 (F (I o2)) (E rF a3) lH
lemma rH:N 38168309760 bu 7:=X (F (H (H c8))) w4
lemma U5:N sy bj 4:=X (H (H (H c8))) k3
set_option maxHeartbeats 0 in
lemma lI:a4 jk 36557705216 5972697088 ef en 0x921924 9 [] Is bu=true:=by decide +kernel
lemma z7:N jk bu 9:=e1 (H (I o2)) (E (c0 (I (I (H b9))) Y8) (E (c0 (I (I (I c7))) Y1) (E rH (E (c0 (I (I (H b9))) U5) a3)))) lI
lemma lJ:a4 jd vb vw di 32 32 10 [] It bu=true:=by decide +kernel
lemma rI:N jd bu 10:=e1 (I (G o2)) (E z7 a3) lJ
lemma Mr:N dj bt 10:=X (G (I (I c7))) rI
lemma rJ:O dj bt 9 [cz]:=n4 [cz] (G9 (by decide) (Mr))
lemma lK:a4 dj fb fa di 32 33 9 [4032,cz] Iu bq=true:=by decide +kernel
lemma rK:O dj bq 9 [4032,cz]:=b3 (G (G o2)) (E Me a3) lK
lemma lL:a4 dj fb fa di 32 33 9 [4032,dg,cz] Iv bL=true:=by decide +kernel
lemma rL:O dj bL 9 [4032,dg,cz]:=b3 (F (G o2)) (E U6 a3) lL
lemma L7:b6 tk 4:=c6 (X (F (I (I c7))) (a5 G6))
lemma V6:b6 wf 4:=c6 (X (H (I (I c7))) (a5 G6))
lemma lZ:a4 jp tw xd ff io 0x21860 6 [] Jj Y=true:=by decide +kernel
lemma V7:b6 jp 6:=o9 (H (G o2)) (E N1 (E L7 (E V6 a3))) lZ
set_option maxHeartbeats 0 in
lemma lM:a4 dj fb fa di ec 0x229248e1 9 [63,4032,dg,cz] Iw bf=true:=by decide +kernel
lemma rM:O dj bf 9 [63,4032,dg,cz]:=b3 (I (F o2)) (E (a1 4031 k9) (E (a1 4031 w7) (E K2 (E K1 (E (a1 4031 V7) a3))))) lM
lemma rN:O dj bf 9 [4032,dg,cz]:=b8 63 (G (I (F c5))) rL (b7 (F (I (F c5))) rM)
lemma rO:O dj bf 9 [4032,cz]:=b8 dg (G (G (F c5))) rK (b7 (I (G (I c7))) rN)
lemma rP:O dj bf 9 [cz]:=b8 4032 (H (I (F c5))) rJ (b7 (G (G (I c7))) rO)
lemma rQ:O dj bf 9 []:=b8 cz (H (G (F c5))) rG (b7 (I (F (F c5))) rP)
lemma U7:N dj bf 9:=j0 rQ
lemma yF:N os ce 8:=X (F (G (I c7))) C4
lemma sE:N dj bi 9:=X (H (G (I c7))) U7
lemma sF:O dj bi 9 []:=n4 [] sE
lemma Mu:N mo be 6:=X (I (F (I c7))) j4
lemma rU:N jk be 8:=X (G (F (I c7))) y5
lemma lP:a4 jd vb vw di io 0x23822 9 [] Iz be=true:=by decide +kernel
lemma Mv:N jd be 9:=e1 (G (F o2)) (E Mu (E rU (E (a1 3967 K8) a3))) lP
lemma Mx:N dj bn 9:=X (F (F (I c7))) Mv
lemma sG:O dj bn 9 [ct]:=n4 [ct] Mx
lemma My:N pn bl 6:=X (H (F (I c7))) k5
lemma sH:N qp bl 8:=X (I (H (I c7))) t4
lemma lT:a4 dj fb fa di 2080 2082 9 [] Jd bl=true:=by decide +kernel
lemma sI:N dj bl 9:=e1 (F (F o2)) (E My (E sH a3)) lT
lemma sJ:O dj bl 9 [dc,ct]:=n4 [dc,ct] sI
lemma sK:O dj bf 9 [cw,dc,ct]:=n4 [cw,dc,ct] U7
lemma G0:N ry bc 4:=X (G (H (I c7))) u8
lemma C1:N 3185 bc 4:=X (F (H (I c7))) k3
lemma C2:N qq bc 4:=X (H (H (I c7))) k3
lemma V3:N we bc 6:=X (I (I (G c7))) k5
lemma S5:N ke bs 7:=X (G (I (G c7))) w4
lemma Yo:a4 dj fb fa di im rk 9 [] Er bs=true:=by decide +kernel
lemma iM:O dj bs 9 []:=b3 (H (F o2)) (E (a1 2046 g2) (E (a1 2046 w7) (E (c0 (F (I (G c7))) m6) (E (a1 2046 k9) (E (c0 (F (I (G c7))) G0) (E (c0 (F (I (G c7))) C1) (E (c0 (F (I (G c7))) z8) (E (c0 (F (I (G c7))) C2) (E (c0 (F (I (G c7))) V3) (E S5 a3)))))))))) Yo
lemma Zi:a4 dj fb fa di im rk 9 [ct] Fl bL=true:=by decide +kernel
lemma jK:O dj bL 9 [ct]:=b3 (I (H o2)) (E (a1 4030 g2) (E (a1 4030 w7) (E (c0 (I (I (F c5))) m6) (E (a1 4030 k9) (E (c0 (I (I (F c5))) G0) (E (c0 (I (I (F c5))) C1) (E (c0 (I (I (F c5))) z8) (E (c0 (I (I (F c5))) C2) (E (c0 (I (I (F c5))) V3) (E U6 a3)))))))))) Zi
lemma Zj:a4 dj fb fa di kk 0x229249248648e3 9 [cx,ct] Fm bc=true:=by decide +kernel
lemma jL:O dj bc 9 [cx,ct]:=b3 (G (H o2)) (E (a1 4094 g2) (E (a1 4094 w7) (E m6 (E (a1 4094 k9) (E G0 (E C1 (E z8 (E C2 (E V3 a3))))))))) Zj
lemma iN:O dj bc 9 [ct]:=b8 cx (G (F (H c5))) jK (b7 (H (I (G c7))) jL)
lemma iO:O dj bc 9 []:=b8 ct (I (G (G c7))) iM (b7 (F (G (F b9))) iN)
lemma Mz:N dj bc 9:=j0 iO
lemma sL:N dj bg 9:=X (G (G (G c7))) Mz
lemma sM:O dj bg 9 [cx,cw,dc,ct]:=n4 [cx,cw,dc,ct] sL
lemma Na:N eg bh 8:=X (F (G (G c7))) t4
lemma sN:O eg cg 8 []:=n4 [] (c0 (F (G (H c5))) Na)
lemma lU:a4 eg ui tz ef 0 0 8 [cy] Je cf=true:=by decide +kernel
lemma sO:O eg cf 8 [cy]:=b3 (F (H o2)) a3 lU
lemma lV:a4 eg ui tz ef 0 0 8 [cw,cy] Jf bx=true:=by decide +kernel
lemma sP:O eg bx 8 [cw,cy]:=b3 (H (H o2)) a3 lV
set_option maxHeartbeats 0 in
lemma lW:a4 eg ui tz ef 2080 2209 8 [cv,cw,cy] Jg bc=true:=by decide +kernel
lemma sQ:O eg bc 8 [cv,cw,cy]:=b3 (I (I o4)) (E T0 (E (a1 4094 K7) a3)) lW
lemma sR:O eg bc 8 [cw,cy]:=b8 cv (H (F (H c5))) sP (b7 (H (G (G c7))) sQ)
lemma sS:O eg bc 8 [cy]:=b8 cw (I (F (G c7))) sO (b7 (G (F (G c7))) sR)
lemma sT:O eg bc 8 []:=b8 cy (H (G (H c5))) sN (b7 (F (G (G c8))) sS)
lemma q7:N eg bc 8:=j0 sT
lemma V4:N qp bo 8:=X (F (F (G c7))) q7
lemma lX:a4 dj fb fa di 32 32 9 [] Jh bo=true:=by decide +kernel
lemma Nb:N dj bo 9:=e1 (G (I o4)) (E V4 a3) lX
lemma sU:O dj bo 9 [cz,cx,cw,dc,ct]:=n4 [cz,cx,cw,dc,ct] Nb
lemma V5:N ur bc 4:=X (H (F (G c7))) k3
lemma Yw:a4 jj xm wu ef ej 0x8238638e38e1 8 [] Ez bs=true:=by decide +kernel
lemma iX:O jj bs 8 []:=b3 (F (I o4)) (E (c0 (F (I (G c7))) z6) (E (c0 (F (I (G c7))) C2) (E (c0 (F (I (G c7))) z8) (E (c0 (F (I (G c7))) C1) (E (c0 (F (I (G c7))) k3) (E (c0 (F (I (G c7))) T1) (E (c0 (F (I (G c7))) V5) (E S5 a3)))))))) Yw
lemma Yx:a4 jj xm wu ef eh 0x238638e38e1 8 [ct] Fa bc=true:=by decide +kernel
lemma iY:O jj bc 8 [ct]:=b3 (H (I o4)) (E z6 (E C2 (E z8 (E C1 (E k3 (E T1 (E V5 a3))))))) Yx
lemma iZ:O jj bc 8 []:=b8 ct (I (G (G c7))) iX (b7 (F (G (F b9))) iY)
lemma C3:N jj bc 8:=j0 iZ
lemma sV:N 889195893 bd 8:=X (I (H (G c7))) C3
lemma lY:a4 dj fb fa di 32 32 9 [] Ji bd=true:=by decide +kernel
lemma Nc:N dj bd 9:=e1 (I (G o4)) (E sV a3) lY
lemma sW:O dj bd 9 [dg,cz,cx,cw,dc,ct]:=n4 [dg,cz,cx,cw,dc,ct] Nc
lemma Ng:N lk bc 6:=X (G (H (G c7))) j4
lemma Nd:b6 rt 5:=c6 (X (F (H (G c7))) (a5 j5))
lemma G1:b6 ru 5:=c6 (X (H (H (G c7))) (a5 s0))
lemma Nf:b6 wn 7:=c6 (X (I (I (F c7))) (a5 k9))
lemma Yf:a4 dj fb fa di em 0x9228638e49238e38a1 9 [4032,dg,cz,cx,cw,dc,ct] Ei bc=true:=by decide +kernel
lemma iC:O dj bc 9 [4032,dg,cz,cx,cw,dc,ct]:=b3 (G (G o4)) (E (a1 4094 k9) (E Ng (E (a1 4094 g2) (E (a1 4094 w7) (E (a1 4094 N1) (E (a1 4094 L7) (E (a1 4094 V6) (E (a1 4094 Nd) (E (a1 4094 G1) (E (a1 4094 Nf) (E (a1 4094 V7) (E m6 a3)))))))))))) Yf
set_option maxHeartbeats 0 in
lemma Yg:a4 dj fb fa di lm 0x228638e49238e38e1 9 [63,4032,dg,cz,cx,cw,dc,ct] Ej Y=true:=by decide +kernel
lemma iD:O dj Y 9 [63,4032,dg,cz,cx,cw,dc,ct]:=b3 (F (G o4)) (E (a5 k9) (E (a5 y6) (E (a5 g2) (E (a5 w7) (E (a5 N1) (E (a5 L7) (E (a5 V6) (E (a5 Nd) (E (a5 G1) (E (a5 Nf) (E (a5 V7) a3))))))))))) Yg
lemma sX:O dj Y 9 [4032,dg,cz,cx,cw,dc,ct]:=b8 63 (H (H (F c8))) iC (b7 (G (I (F c7))) iD)
lemma sY:O dj Y 9 [dg,cz,cx,cw,dc,ct]:=b8 4032 (G (H (F c8))) sW (b7 (F (I (F c7))) sX)
lemma sZ:O dj Y 9 [cz,cx,cw,dc,ct]:=b8 dg (H (I (F c7))) sU (b7 (I (G (F c7))) sY)
lemma tA:O dj Y 9 [cx,cw,dc,ct]:=b8 cz (F (I (G c8))) sM (b7 (G (G (F c7))) sZ)
lemma tB:O dj Y 9 [cw,dc,ct]:=b8 cx (H (H (G b9))) sK (b7 (F (G (F c7))) tA)
lemma tC:O dj Y 9 [dc,ct]:=b8 cw (I (I (G c8))) sJ (b7 (H (G (F c7))) tB)
lemma tD:O dj Y 9 [ct]:=b8 dc (I (F (F c7))) sG (b7 (G (F (F c7))) tC)
lemma tE:O dj Y 9 []:=b8 ct (G (G (F b9))) sF (b7 (F (G (F b9))) tD)
lemma V8:b6 dj 9:=c6 (j0 tE)
lemma z9:b6 kd 9:=c6 (X (F (F (F c7))) (a5 V8))
lemma Zc:a4 dz jc jr da ei 0x821861924 10 [] Ff ce=true:=by decide +kernel
lemma jE:O dz ce 10 []:=b3 (H (G o4)) (E (a1 2015 F3) (E (a1 2015 u9) (E yF (E (a1 2015 L1) (E (a1 2015 F7) (E (a1 2015 z9) a3)))))) Zc
lemma Zd:a4 dz jc jr da ei 0x821862924 10 [db] Fg bi=true:=by decide +kernel
lemma jF:O dz bi 10 [db]:=b3 (I (F o4)) (E (a1 2047 F3) (E (a1 2047 u9) (E (a1 2047 U3) (E (a1 2047 L1) (E (a1 2047 F7) (E (a1 2047 z9) a3)))))) Zd
lemma rR:O dz bi 10 []:=b8 db (H (F (F c7))) jE (b7 (I (H (F c7))) jF)
lemma U8:N sw bf 4:=X (G (H (F c7))) m6
lemma rS:N lc bf 6:=X (F (H (F c7))) k5
lemma lO:a4 ea jx lj df ec 0x208a2924 9 [] Iy bf=true:=by decide +kernel
lemma V0:N ea bf 9:=e1 (G (F o4)) (E Lq (E U8 (E L2 (E rS (E U9 a3))))) lO
lemma rT:N lv bn 9:=X (H (H (F c7))) V0
lemma rV:N kd bn 9:=X (I (I (H c7))) Mv
lemma lQ:a4 dz jc jr da 2080 2080 10 [ct] Ja bn=true:=by decide +kernel
lemma rW:O dz bn 10 [ct]:=b3 (F (F o4)) (E rT (E rV a3)) lQ
lemma Mw:N rr bl 8:=X (G (I (H c7))) t4
lemma rX:N ju bl 9:=X (F (I (H c7))) Lz
lemma lR:a4 dz jc jr da 2080 2081 10 [dc,ct] Jb bl=true:=by decide +kernel
lemma rY:O dz bl 10 [dc,ct]:=b3 (H (F o4)) (E Mw (E rX a3)) lR
lemma V1:N ue be 4:=X (H (I (H c7))) k3
lemma rZ:N 37077647394 be 4:=X (I (G (H c7))) k3
lemma sA:N 19327354002 be 4:=X (G (G (H c7))) k3
lemma sB:N kd be 9:=X (F (G (H c7))) U7
lemma F8:b6 qg 5:=c6 (X (H (G (H c7))) (a5 j5))
lemma V2:b6 ss 8:=c6 (X (I (F (H c7))) (a5 F6))
lemma F9:b6 qf 7:=c6 (X (G (F (H c7))) (a5 k9))
lemma sC:b6 23628087296 3:=c6 (X (F (F (H c7))) (a5 M9))
lemma lS:a4 dz jc jr da lm 0x268a1920965961924 10 [cw,dc,ct] Jc be=true:=by decide +kernel
lemma sD:O dz be 10 [cw,dc,ct]:=b3 (I (H o4)) (E (a1 3967 F3) (E (a1 3967 u9) (E (a1 3967 F7) (E V1 (E rZ (E sA (E sB (E (a1 3967 F8) (E (a1 3967 V2) (E (a1 3967 F9) (E (a1 3967 sC) a3))))))))))) lS
lemma L5:b6 ra 5:=c6 (X (H (F (H c7))) (a5 s0))
lemma yH:N 23628088704 bp 6:=X (I (H (H c7))) k5
set_option maxHeartbeats 0 in
lemma Yp:a4 dz jc jr da lm 0x209239249218618a2 10 [cv,cw,dc,ct] Es bp=true:=by decide +kernel
lemma iP:O dz bp 10 [cv,cw,dc,ct]:=b3 (G (H o4)) (E (a1 4063 U3) (E (a1 4063 F9) (E (a1 4063 V2) (E (a1 4063 F7) (E (a1 4063 L1) (E (a1 4063 F3) (E (a1 4063 u9) (E (a1 4063 F8) (E yH (E (a1 4063 L5) (E (a1 4063 z9) a3))))))))))) Yp
lemma Yq:a4 dz jc jr da im 0x8249249218618a2 10 [db,cv,cw,dc,ct] Et Y=true:=by decide +kernel
lemma iQ:O dz Y 10 [db,cv,cw,dc,ct]:=b3 (F (H o4)) (E (a5 U3) (E (a5 F9) (E (a5 V2) (E (a5 F7) (E (a5 L1) (E (a5 F3) (E (a5 u9) (E (a5 F8) (E (a5 L5) (E (a5 z9) a3)))))))))) Yq
lemma tF:O dz Y 10 [cv,cw,dc,ct]:=b8 db (F (I (H c8))) iP (b7 (G (H (H c7))) iQ)
lemma tG:O dz Y 10 [cw,dc,ct]:=b8 cv (G (I (F b9))) sD (b7 (F (H (H c7))) tF)
lemma tH:O dz Y 10 [dc,ct]:=b8 cw (I (I (G c8))) rY (b7 (H (G (F c7))) tG)
lemma tI:O dz Y 10 [ct]:=b8 dc (I (F (F c7))) rW (b7 (G (F (F c7))) tH)
lemma tJ:O dz Y 10 []:=b8 ct (G (G (F b9))) rR (b7 (F (G (F b9))) tI)
lemma tK:b6 dz 10:=c6 (j0 tJ)
lemma tL:b6 477102108 5:=c6 (X (H (H (H c7))) (a5 j5))
lemma mA:a4 dx ky kz dd ei 0x8e28248e2 9 [] Jk bc=true:=by decide +kernel
lemma G2:N dx bc 9:=e1 (H (H o4)) (E z6 (E (a1 4094 w7) (E V5 (E t4 (E Ng (E (a1 4094 tL) a3)))))) mA
lemma Nh:N ve bp 9:=X (I (I (I d7))) G2
lemma Ni:N gz bp 9:=X (G (I (I d7))) G2
lemma mB:a4 eb jf jq dl 2080 2145 11 [] Jl bp=true:=by decide +kernel
lemma tM:O eb bp 11 []:=b3 (I (I o5)) (E Nh (E Ni a3)) mB
lemma tN:N ol bs 8:=X (F (I (I d7))) C4
lemma mD:a4 dt nd mw dd 32 32 9 [] Jn bs=true:=by decide +kernel
lemma tO:O dt bs 9 []:=b3 (G (I o5)) (E tN a3) mD
lemma mE:a4 dt nd mw dd 32 32 9 [ct] Jo cf=true:=by decide +kernel
lemma tP:O dt cf 9 [ct]:=b3 (F (I o5)) (E (c0 (H (I (I d7))) Mw) a3) mE
lemma tQ:N ln cb 8:=X (I (G (I d7))) C4
lemma mF:a4 dt nd mw dd 32 32 9 [cw,ct] Jp cb=true:=by decide +kernel
lemma tR:O dt cb 9 [cw,ct]:=b3 (H (I o5)) (E tQ a3) mF
lemma Nj:N ug bc 4:=X (G (G (I d7))) m6
lemma Nk:N 14377014 bc 7:=X (F (G (I d7))) N2
lemma L8:b6 ts 5:=c6 (X (H (G (I d7))) (a5 j5))
lemma G3:b6 ln 7:=c6 (X (I (F (I d7))) (a5 k9))
lemma Ol:N qr be 8:=X (G (F (I d7))) q7
lemma Za:a4 dt nd mw dd eh 0x20863864921 9 [cw,dc,ct] Fd bx=true:=by decide +kernel
lemma jC:O dt bx 9 [cw,dc,ct]:=b3 (I (G o5)) (E (a1 3966 H1) (E (c0 (F (F (I d7))) G0) (E (c0 (F (F (I d7))) Nj) (E (c0 (F (F (I d7))) Nk) (E (a1 3966 L8) (E (a1 3966 G3) (E (c0 (H (H (F c5))) Ol) a3))))))) Za
lemma Zb:a4 dt nd mw dd ei 0x863864921 9 [cv,cw,dc,ct] Fe bc=true:=by decide +kernel
lemma jD:O dt bc 9 [cv,cw,dc,ct]:=b3 (G (G o5)) (E (a1 4094 H1) (E G0 (E Nj (E Nk (E (a1 4094 L8) (E (a1 4094 G3) a3)))))) Zb
lemma tS:O dt bc 9 [cw,dc,ct]:=b8 cv (H (F (H c5))) jC (b7 (F (H (H c7))) jD)
lemma tT:O dt bc 9 [cw,ct]:=b8 dc (G (H (H c5))) tR (b7 (H (F (I d7))) tS)
lemma tU:O dt bc 9 [ct]:=b8 cw (I (F (G c7))) tP (b7 (I (H (I d7))) tT)
lemma tV:O dt bc 9 []:=b8 ct (I (G (G c7))) tO (b7 (F (G (F b9))) tU)
lemma A0:N dt bc 9:=j0 tV
lemma Nl:N gz bg 9:=X (G (H (I d7))) A0
lemma tW:N sc bg 9:=X (F (H (I d7))) A0
lemma mG:a4 eb jf jq dl 2080 2145 11 [db] Jq bg=true:=by decide +kernel
lemma tX:O eb bg 11 [db]:=b3 (F (G o5)) (E Nl (E tW a3)) mG
lemma Nm:N o3 bo 8:=X (H (H (I d7))) q7
lemma tY:N 511180830 bo 8:=X (I (I (G d7))) q7
lemma mH:a4 eb jf jq dl 2080 2210 11 [cz,db] Jr bo=true:=by decide +kernel
lemma tZ:O eb bo 11 [cz,db]:=b3 (H (G o5)) (E Nm (E tY a3)) mH
lemma Nn:N xe bj 8:=X (G (I (G d7))) q7
lemma uA:N 25082032151 bj 9:=X (F (I (G d7))) K0
lemma mI:a4 eb jf jq dl 2080 2146 11 [dg,cz,db] Js bj=true:=by decide +kernel
lemma uB:O eb bj 11 [dg,cz,db]:=b3 (I (F o5)) (E Nn (E uA a3)) mI
lemma No:N sc bc 9:=X (H (I (G d7))) G2
lemma mJ:a4 eb jf jq dl 2080 2146 11 [dm,dg,cz,db] Jt bc=true:=by decide +kernel
lemma uC:O eb bc 11 [dm,dg,cz,db]:=b3 (G (F o5)) (E q7 (E No a3)) mJ
lemma Np:b6 xf 5:=c6 (X (I (G (G d7))) (a5 j5))
lemma C5:b6 ob 5:=c6 (X (G (G (G d7))) (a5 j5))
lemma Nq:b6 xh 7:=c6 (X (F (G (G d7))) (a5 k9))
lemma W0:b6 s6 8:=c6 (X (H (G (G d7))) (a5 F6))
lemma Nr:b6 58254 5:=c6 (X (I (F (G d7))) (a5 j5))
lemma mK:a4 po 51401160 xr da eh 0x238e58e08a3 9 [] Ju Y=true:=by decide +kernel
lemma uD:b6 po 9:=o9 (F (F o5)) (E K5 (E C9 (E F2 (E j5 (E M9 (E w3 (E Nr a3))))))) mK
lemma W1:b6 s4 9:=c6 (X (G (F (G d7))) (a5 uD))
lemma uE:N 14180208640 bh 8:=X (F (F (G d7))) q7
lemma mL:a4 dp fe gv de 2080 2145 10 [] Jv bh=true:=by decide +kernel
lemma uF:O dp bh 10 []:=b3 (H (F o5)) (E Na (E uE a3)) mL
lemma uG:N rh bl 8:=X (H (F (G d7))) q7
lemma mM:a4 dp fe gv de 2080 2145 10 [cy] Jw bl=true:=by decide +kernel
lemma uH:O dp bl 10 [cy]:=b3 (I (H o5)) (E Md (E uG a3)) mM
lemma uI:N rg be 9:=X (I (H (G d7))) A0
lemma Ns:N it bw 7:=X (G (H (G d7))) w6
lemma mN:a4 dx ky kz dd 32 33 9 [] Jx bw=true:=by decide +kernel
lemma uJ:O dx bw 9 []:=b3 (G (H o5)) (E Ns a3) mN
lemma Nt:N iu bh 8:=X (F (H (G d7))) q7
lemma mO:a4 dx ky kz dd 32 32 9 [dc] Jy cd=true:=by decide +kernel
lemma uK:O dx cd 9 [dc]:=b3 (F (H o5)) (E (c0 (H (H (G d7))) Nt) a3) mO
lemma L9:N tx bd 4:=X (I (I (F d7))) m6
lemma M0:N it bd 6:=X (G (I (F d7))) k5
lemma W2:N uq bd 6:=X (F (I (F d7))) j4
lemma xV:N ed bt 8:=X (H (I (F d7))) C4
lemma Yt:a4 dx ky kz dd eh 0x208a29248e3 9 [cy,dc] Ew bt=true:=by decide +kernel
lemma iT:O dx bt 9 [cy,dc]:=b3 (H (H o5)) (E (a1 4029 y6) (E (a1 4029 w3) (E (c0 (G (F (H b9))) B9) (E (c0 (G (F (H b9))) L9) (E (c0 (G (F (H b9))) M0) (E (c0 (G (F (H b9))) W2) (E xV a3))))))) Yt
lemma Zk:a4 dx ky kz dd eh 0x228a29248e3 9 [cx,cy,dc] Fn cl=true:=by decide +kernel
lemma jM:O dx cl 9 [cx,cy,dc]:=b3 (I (I o7)) (E (a1 3837 y6) (E (a1 3837 w3) (E (c0 (G (I (H b9))) B9) (E (c0 (G (I (H b9))) L9) (E (c0 (G (I (H b9))) M0) (E (c0 (G (I (H b9))) W2) (E (c0 (I (G (F d7))) My) a3))))))) Zk
lemma Zl:a4 dx ky kz dd ei 0x8a29248e3 9 [cx,cw,cy,dc] Fo bd=true:=by decide +kernel
lemma jN:O dx bd 9 [cx,cw,cy,dc]:=b3 (G (I o7)) (E (a1 4093 y6) (E (a1 4093 w3) (E B9 (E L9 (E M0 (E W2 a3)))))) Zl
lemma iU:O dx bd 9 [cx,cy,dc]:=b8 cw (H (H (H b9))) jM (b7 (G (G (F d7))) jN)
lemma uL:O dx bd 9 [cy,dc]:=b8 cx (H (F (H b9))) iT (b7 (F (G (F d7))) iU)
lemma uM:O dx bd 9 [dc]:=b8 cy (H (G (F d7))) uK (b7 (I (F (F d7))) uL)
lemma uN:O dx bd 9 []:=b8 dc (G (I (I c5))) uJ (b7 (F (I (I c5))) uM)
lemma M1:N dx bd 9:=j0 uN
lemma uO:N gz be 9:=X (G (F (F d7))) M1
lemma mP:a4 dp fe gv de 2080 2080 10 [cw,cy] Jz be=true:=by decide +kernel
lemma uQ:O dp be 10 [cw,cy]:=b3 (F (I o7)) (E uI (E uO a3)) mP
lemma uR:N gz bf 9:=X (F (F (F d7))) A0
lemma uS:N rg bf 9:=X (H (F (F d7))) M1
lemma mQ:a4 dp fe gv de 2080 2080 10 [cv,cw,cy] Ka bf=true:=by decide +kernel
lemma uT:O dp bf 10 [cv,cw,cy]:=b3 (H (I o7)) (E uR (E uS a3)) mQ
lemma mR:a4 dp fe gv de 32 32 10 [cx,cv,cw,cy] Kb bp=true:=by decide +kernel
lemma uU:O dp bp 10 [cx,cv,cw,cy]:=b3 (I (G o7)) (E Ni a3) mR
lemma mS:a4 dp fe gv de 32 33 10 [db,cx,cv,cw,cy] Kc bo=true:=by decide +kernel
lemma uV:O dp bo 10 [db,cx,cv,cw,cy]:=b3 (G (G o7)) (E Nm a3) mS
lemma uW:N rh bj 8:=X (I (H (F d7))) t4
lemma mT:a4 dp fe gv de 32 33 10 [dg,db,cx,cv,cw,cy] Kd bj=true:=by decide +kernel
lemma uX:O dp bj 10 [dg,db,cx,cv,cw,cy]:=b3 (F (G o7)) (E uW a3) mT
lemma mU:a4 dp fe gv de 32 33 10 [dm,dg,db,cx,cv,cw,cy] Ke bc=true:=by decide +kernel
lemma uY:O dp bc 10 [dm,dg,db,cx,cv,cw,cy]:=b3 (H (G o7)) (E q7 a3) mU
lemma W3:b6 ta 5:=c6 (X (G (H (F d7))) (a5 j5))
lemma Nu:b6 jm 5:=c6 (X (F (H (F d7))) (a5 j5))
lemma M2:b6 nt 5:=c6 (X (H (H (F d7))) (a5 j5))
lemma G4:b6 mo 5:=c6 (X (I (I (H d7))) (a5 j5))
lemma W4:b6 tc 7:=c6 (X (G (I (H d7))) (a5 k9))
lemma W5:b6 s8 7:=c6 (X (F (I (H d7))) (a5 k9))
lemma Nv:b6 vt 7:=c6 (X (H (I (H d7))) (a5 k9))
lemma Yh:a4 dp fe gv de wk wj 10 [63,dm,dg,db,cx,cv,cw,cy] Ek bg=true:=by decide +kernel
lemma iE:O dp bg 10 [63,dm,dg,db,cx,cv,cw,cy]:=b3 (I (F o7)) (E (a1 4079 X8) (E (a1 4079 Mn) (E (a1 4079 K7) (E (a1 4079 N0) (E (a1 4079 F1) (E (a1 4079 F2) (E (a1 4079 F5) (E (a1 4079 W3) (E (a1 4079 Nu) (E (a1 4079 M2) (E (a1 4079 G4) (E (a1 4079 W4) (E (a1 4079 W5) (E (a1 4079 Nv) (E Nl a3))))))))))))))) Yh
set_option maxHeartbeats 0 in
lemma Yi:a4 dp fe gv de xv xu 10 [63,dm,dg,cz,db,cx,cv,cw,cy] El Y=true:=by decide +kernel
lemma iF:O dp Y 10 [63,dm,dg,cz,db,cx,cv,cw,cy]:=b3 (G (F o7)) (E (a5 X8) (E (a5 Mn) (E (a5 K7) (E (a5 N0) (E (a5 F1) (E (a5 F2) (E (a5 F5) (E (a5 W3) (E (a5 Nu) (E (a5 M2) (E (a5 G4) (E (a5 W4) (E (a5 W5) (E (a5 Nv) a3)))))))))))))) Yi
lemma uZ:O dp Y 10 [63,dm,dg,db,cx,cv,cw,cy]:=b8 cz (F (I (G c8))) iE (b7 (I (G (H d7))) iF)
lemma vA:O dp Y 10 [dm,dg,db,cx,cv,cw,cy]:=b8 63 (H (H (F c8))) uY (b7 (G (G (H d7))) uZ)
lemma vB:O dp Y 10 [dg,db,cx,cv,cw,cy]:=b8 dm (F (G (H d7))) uX (b7 (H (G (H d7))) vA)
lemma vC:O dp Y 10 [db,cx,cv,cw,cy]:=b8 dg (H (I (F c7))) uV (b7 (I (F (H d7))) vB)
lemma vD:O dp Y 10 [cx,cv,cw,cy]:=b8 db (F (I (H c8))) uU (b7 (G (F (H d7))) vC)
lemma vE:O dp Y 10 [cv,cw,cy]:=b8 cx (H (H (G b9))) uT (b7 (F (F (H d7))) vD)
lemma vF:O dp Y 10 [cw,cy]:=b8 cv (G (I (F b9))) uQ (b7 (H (G (G c7))) vE)
lemma vG:O dp Y 10 [cy]:=b8 cw (I (I (G c8))) uH (b7 (G (F (G c7))) vF)
lemma vH:O dp Y 10 []:=b8 cy (H (I (F b9))) uF (b7 (F (G (G c8))) vG)
lemma W6:b6 dp 10:=c6 (j0 vH)
lemma Gj:N vg bn 6:=X (H (F (H d7))) j4
set_option maxHeartbeats 0 in
lemma Yk:a4 eb jf jq dl kk 0x208628e59648e5 11 [63,dm,dg,cz,db] En bn=true:=by decide +kernel
lemma iI:O eb bn 11 [63,dm,dg,cz,db]:=b3 (F (F o7)) (E (a1 3071 F8) (E (a1 3071 X6) (E Gj (E (a1 3071 Np) (E (a1 3071 C5) (E (a1 3071 Nq) (E (a1 3071 W0) (E (a1 3071 W1) (E (a1 3071 W6) a3))))))))) Yk
lemma Yl:a4 eb jf jq dl ej 0x8218a39658e5 11 [63,dm,dg,cz,db,dc] Eo Y=true:=by decide +kernel
lemma iJ:O eb Y 11 [63,dm,dg,cz,db,dc]:=b3 (H (F o7)) (E (a5 F8) (E (a5 X6) (E (a5 Np) (E (a5 C5) (E (a5 Nq) (E (a5 W0) (E (a5 W1) (E (a5 W6) a3)))))))) Yl
lemma vI:O eb Y 11 [63,dm,dg,cz,db]:=b8 dc (I (F (F c7))) iI (b7 (I (H (H d7))) iJ)
lemma vJ:O eb Y 11 [dm,dg,cz,db]:=b8 63 (H (H (F c8))) uC (b7 (G (H (H d7))) vI)
lemma vK:O eb Y 11 [dg,cz,db]:=b8 dm (F (G (H d7))) uB (b7 (F (H (H d7))) vJ)
lemma vL:O eb Y 11 [cz,db]:=b8 dg (H (I (F c7))) tZ (b7 (H (H (H d7))) vK)
lemma vM:O eb Y 11 [db]:=b8 cz (F (I (G c8))) tX (b7 (I (I (I d8))) vL)
lemma vN:O eb Y 11 []:=b8 db (F (I (H c8))) tM (b7 (I (H (F c7))) vM)
lemma vO:b6 eb 11:=c6 (j0 vN)
lemma Nw:N ma bi 8:=X (G (I (I d8))) C3
lemma vQ:N er bi 9:=X (F (I (I d8))) E9
lemma mV:a4 dn fd gw de 2080 2081 10 [] Kf bi=true:=by decide +kernel
lemma vR:O dn bi 10 []:=b3 (I (H o7)) (E Nw (E vQ a3)) mV
lemma vS:N er bh 9:=X (H (I (I d8))) F0
lemma mW:a4 ed xl 71566341 ff io 0x228a3 8 [] Kg bq=true:=by decide +kernel
lemma M3:N ed bq 8:=e1 (G (H o7)) (E (c0 (I (G (I d8))) K2) (E (a1 4023 y6) (E (a1 4023 w7) a3))) mW
lemma Nx:N wv be 4:=X (G (G (I d8))) u8
lemma mX:a4 mu 33701920 wx ni 32 34 7 [] Kh bk=true:=by decide +kernel
lemma C6:N mu bk 7:=e1 (F (H o7)) (E (c0 (F (G (I d8))) Nx) a3) mX
set_option maxHeartbeats 0 in
lemma mY:a4 dn fd gw de 32 32 10 [ct] Ki bh=true:=by decide +kernel
lemma vT:O dn bh 10 [ct]:=b3 (H (H o7)) (E vS a3) mY
lemma vU:N er be 9:=X (H (G (I d8))) E9
lemma Ny:N jo bs 7:=X (I (F (I d8))) w4
lemma mZ:a4 dy nf mx dd 32 33 9 [] Kj bs=true:=by decide +kernel
lemma vV:O dy bs 9 []:=b3 (I (I o8)) (E Ny a3) mZ
lemma Nz:N xi bg 4:=X (G (F (I d8))) C0
lemma vW:N mu bg 6:=X (F (F (I d8))) j4
lemma nA:a4 dy nf mx dd ec 0x22922823 9 [] Kk bg=true:=by decide +kernel
lemma Oa:N dy bg 9:=e1 (G (I o8)) (E (a1 4079 G1) (E y5 (E V9 (E Nz (E vW a3))))) nA
lemma vX:N dy bn 9:=X (H (F (I d8))) Oa
lemma vY:O dy cb 9 [ct]:=n4 [ct] (c0 (F (H (F c5))) vX)
lemma vZ:N ln bx 8:=X (I (H (I d8))) M3
lemma nB:a4 dy nf mx dd 32 32 9 [dc,ct] Kl bx=true:=by decide +kernel
lemma wA:O dy bx 9 [dc,ct]:=b3 (F (I o8)) (E vZ a3) nB
lemma wB:N ln cf 8:=X (G (H (I d8))) M3
lemma nC:a4 dy nf mx dd 32 32 9 [cv,dc,ct] Km cf=true:=by decide +kernel
lemma wC:O dy cf 9 [cv,dc,ct]:=b3 (H (I o8)) (E wB a3) nC
lemma wD:N 3250 bc 4:=X (F (H (I d8))) k3
lemma wE:N 91542 bc 6:=X (H (H (I d8))) j4
lemma nD:a4 dy nf mx dd ei 0x8a48e3921 9 [cv,cw,dc,ct] Kn bc=true:=by decide +kernel
lemma wF:O dy bc 9 [cv,cw,dc,ct]:=b3 (I (G o8)) (E (a1 4094 G3) (E T2 (E (a1 4094 C5) (E (a1 4094 G1) (E wD (E wE a3)))))) nD
lemma wG:O dy bc 9 [cv,dc,ct]:=b8 cw (I (F (G c7))) wC (b7 (I (I (G d8))) wF)
lemma wH:O dy bc 9 [dc,ct]:=b8 cv (H (F (H c5))) wA (b7 (G (I (G d8))) wG)
lemma wI:O dy bc 9 [ct]:=b8 dc (G (H (H c5))) vY (b7 (G (F (F c7))) wH)
lemma wJ:O dy bc 9 []:=b8 ct (I (G (G c7))) vV (b7 (F (G (F b9))) wI)
lemma M4:N dy bc 9:=j0 wJ
lemma wK:N px be 9:=X (F (I (G d8))) M4
lemma nE:a4 dn fd gw de 2080 2080 10 [cy,ct] Ko be=true:=by decide +kernel
lemma wL:O dn be 10 [cy,ct]:=b3 (G (G o8)) (E vU (E wK a3)) nE
lemma wM:N er bf 9:=X (H (I (G d8))) F0
lemma nF:a4 dn fd gw de 2080 2080 10 [cv,cy,ct] Kp bf=true:=by decide +kernel
lemma wN:O dn bf 10 [cv,cy,ct]:=b3 (F (G o8)) (E V0 (E wM a3)) nF
lemma Ob:N jw bp 8:=X (I (G (G d8))) C3
lemma nG:a4 dn fd gw de 32 33 10 [cx,cv,cy,ct] Kq bp=true:=by decide +kernel
lemma wO:O dn bp 10 [cx,cv,cy,ct]:=b3 (H (G o8)) (E Ob a3) nG
lemma Oc:N px bj 9:=X (G (G (G d8))) M4
lemma nH:a4 dn fd gw de 32 32 10 [db,cx,cv,cy,ct] Kr bj=true:=by decide +kernel
lemma wP:O dn bj 10 [db,cx,cv,cy,ct]:=b3 (I (F o8)) (E Oc a3) nH
lemma wQ:N er bd 9:=X (F (G (G d8))) E9
lemma nI:a4 dn fd gw de 32 32 10 [dm,db,cx,cv,cy,ct] Ks bd=true:=by decide +kernel
lemma wR:O dn bd 10 [dm,db,cx,cv,cy,ct]:=b3 (G (F o8)) (E wQ a3) nI
set_option maxHeartbeats 0 in
lemma nJ:a4 dn fd gw de 0 0 10 [4032,dm,db,cx,cv,cy,ct] Kt bc=true:=by decide +kernel
lemma wS:O dn bc 10 [4032,dm,db,cx,cv,cy,ct]:=b3 (F (F o8)) a3 nJ
lemma wT:N ma bg 8:=X (H (G (G d8))) y5
lemma nK:a4 dn fd gw de 32 33 10 [63,4032,dm,db,cx,cv,cy,ct] Ku bg=true:=by decide +kernel
lemma wU:O dn bg 10 [63,4032,dm,db,cx,cv,cy,ct]:=b3 (H (F o8)) (E wT a3) nK
lemma Od:b6 vn 7:=c6 (X (I (F (G d8))) (a5 k9))
set_option maxHeartbeats 0 in
lemma nL:a4 dn fd gw de ej 0x8a5864862922 10 [63,4032,dm,cz,db,cx,cv,cy,ct] Kv Y=true:=by decide +kernel
lemma wV:O dn Y 10 [63,4032,dm,cz,db,cx,cv,cy,ct]:=b3 (I (H o8)) (E (a5 W4) (E (a5 K9) (E (a5 Z2) (E (a5 Y5) (E (a5 D0) (E (a5 G5) (E (a5 M5) (E (a5 Od) a3)))))))) nL
lemma wW:O dn Y 10 [63,4032,dm,db,cx,cv,cy,ct]:=b8 cz (F (I (G c8))) wU (b7 (G (F (G d8))) wV)
lemma wX:O dn Y 10 [4032,dm,db,cx,cv,cy,ct]:=b8 63 (H (H (F c8))) wS (b7 (F (F (G d8))) wW)
lemma wY:O dn Y 10 [dm,db,cx,cv,cy,ct]:=b8 4032 (G (H (F c8))) wR (b7 (H (F (G d8))) wX)
lemma wZ:O dn Y 10 [db,cx,cv,cy,ct]:=b8 dm (F (G (H d7))) wP (b7 (I (H (G d8))) wY)
lemma xA:O dn Y 10 [cx,cv,cy,ct]:=b8 db (F (I (H c8))) wO (b7 (G (H (G d8))) wZ)
lemma xB:O dn Y 10 [cv,cy,ct]:=b8 cx (H (H (G b9))) wN (b7 (I (I (F b9))) xA)
lemma xC:O dn Y 10 [cy,ct]:=b8 cv (G (I (F b9))) wL (b7 (F (I (F b9))) xB)
lemma xD:O dn Y 10 [ct]:=b8 cy (H (I (F b9))) vT (b7 (I (G (F b9))) xC)
lemma xE:O dn Y 10 []:=b8 ct (G (G (F b9))) vR (b7 (F (G (F b9))) xD)
lemma W7:b6 dn 10:=c6 (j0 xE)
lemma W8:b6 su 10:=c6 (X (F (H (G d8))) (a5 W7))
lemma Oe:N qr bg 8:=X (H (H (G d8))) t4
lemma xF:N 855846963 bg 8:=X (I (I (F d8))) C3
lemma nM:a4 et mz mv da 2080 2145 10 [] Kw bg=true:=by decide +kernel
lemma xG:O et bg 10 []:=b3 (G (H o8)) (E Oe (E xF a3)) nM
lemma xH:N rr bo 8:=X (G (I (F d8))) q7
lemma nN:a4 et mz mv da 2080 2145 10 [cz] Kx bo=true:=by decide +kernel
lemma xI:O et bo 10 [cz]:=b3 (F (H o8)) (E V4 (E xH a3)) nN
lemma Of:N wm bj 8:=X (F (I (F d8))) C3
lemma Og:N dt bj 9:=X (H (I (F d8))) M1
lemma nO:a4 et mz mv da 2080 2081 10 [dg,cz] Ky bj=true:=by decide +kernel
lemma xJ:O et bj 10 [dg,cz]:=b3 (H (H o8)) (E Of (E Og a3)) nO
lemma xK:N pg bc 9:=X (I (G (F d8))) Mz
lemma nP:a4 et mz mv da 2080 2080 10 [dm,dg,cz] Kz bc=true:=by decide +kernel
lemma xL:O et bc 10 [dm,dg,cz]:=b3 (I (I n0)) (E A0 (E xK a3)) nP
lemma M6:b6 pg 9:=c6 (X (G (G (F d8))) (a5 V8))
lemma nQ:a4 112347 4312 108035 ef 2080 2080 6 [] La Y=true:=by decide +kernel
lemma Oh:b6 112347 6:=o9 (G (I n0)) (E U4 (E j5 a3)) nQ
lemma Ym:a4 et mz mv da ej 0x860864924922 10 [63,dm,dg,cz] Ep be=true:=by decide +kernel
lemma iK:O et be 10 [63,dm,dg,cz]:=b3 (F (I n0)) (E (a1 3967 G3) (E (a1 3967 C5) (E (a1 3967 L8) (E (a1 3967 K9) (E (a1 3967 K8) (E (a1 3967 F4) (E (a1 3967 M6) (E Ol a3)))))))) Ym
lemma Yn:a4 et mz mv da eh 0x20864924922 10 [63,dm,dg,cz,cv] Eq Y=true:=by decide +kernel
lemma iL:O et Y 10 [63,dm,dg,cz,cv]:=b3 (H (I n0)) (E (a5 G3) (E (a5 C5) (E (a5 L8) (E (a5 K9) (E (a5 K8) (E (a5 F4) (E (a5 M6) a3))))))) Yn
lemma xM:O et Y 10 [63,dm,dg,cz]:=b8 cv (G (I (F b9))) iK (b7 (F (G (F d8))) iL)
lemma xN:O et Y 10 [dm,dg,cz]:=b8 63 (H (H (F c8))) xL (b7 (H (G (F d8))) xM)
lemma xO:O et Y 10 [dg,cz]:=b8 dm (F (G (H d7))) xJ (b7 (I (F (F d8))) xN)
lemma xP:O et Y 10 [cz]:=b8 dg (H (I (F c7))) xI (b7 (F (G (F c5))) xO)
lemma xQ:O et Y 10 []:=b8 cz (F (I (G c8))) xG (b7 (I (F (F c5))) xP)
lemma W9:b6 et 10:=c6 (j0 xQ)
lemma xR:b6 1039404925 10:=c6 (X (G (F (F d8))) (a5 W9))
lemma X0:b6 sr 10:=c6 (X (F (F (F d8))) (a5 W9))
lemma xS:b6 1056444350 10:=c6 (X (H (F (F d8))) (a5 W9))
lemma X1:b6 jd 9:=c6 (X (I (H (F d8))) (a5 V8))
lemma xT:N tv bc 6:=X (G (H (F d8))) j4
set_option maxHeartbeats 0 in
lemma nR:a4 vq 1069512 2925063 dd ec 0x238a2922 9 [] Lb bc=true:=by decide +kernel
lemma X2:N vq bc 9:=e1 (I (G n0)) (E Mb (E C0 (E j4 (E xT (E (a1 4094 Nr) a3))))) nR
lemma xU:N 6125015 bn 9:=X (F (H (F d8))) X2
lemma Oi:N lf bd 6:=X (H (H (F d8))) k5
lemma nS:a4 mb vi vy dd io 0x228a1 9 [] Lc bd=true:=by decide +kernel
lemma Oj:N mb bd 9:=e1 (G (G n0)) (E N3 (E M0 (E Oi a3))) nS
set_option maxHeartbeats 0 in
lemma nT:a4 uk 303040896 617088000 ff 32 35 8 [] Ld bk=true:=by decide +kernel
lemma Ok:N uk bk 8:=e1 (F (G n0)) (E (c0 (F (F (F c8))) Ms) a3) nT
lemma xW:N rv bz 7:=X (I (I (H d8))) y4
lemma xX:b6 es 8:=c6 (X (G (I (H d8))) (a5 F6))
lemma xY:N 58888252800 bn 9:=X (F (I (H d8))) F0
lemma xZ:N 40812306432 bp 6:=X (H (I (H d8))) k5
lemma yA:N lp bk 7:=X (I (G (H d8))) C6
lemma yB:b6 973319808 6:=c6 (X (G (G (H d8))) (a5 w5))
lemma yC:b6 419532825 5:=c6 (X (F (G (H d8))) (a5 s0))
lemma yD:b6 kf 5:=c6 (X (H (G (H d8))) (a5 s0))
lemma yE:b6 436315802 6:=c6 (X (I (F (H d8))) (a5 w5))
set_option maxHeartbeats 0 in
lemma nU:a4 my xj xt di ej 0x8628a19228a2 8 [] Le Y=true:=by decide +kernel
lemma Om:b6 my 8:=o9 (H (G n0)) (E F1 (E U4 (E j5 (E M9 (E Oh (E yC (E yD (E yE a3)))))))) nU
lemma On:N uy bp 6:=X (G (F (H d8))) k5
lemma Oo:N ux bi 7:=X (F (F (H d8))) M7
lemma nW:a4 ot uz vz di en 0x8628e2 9 [] Lg ce=true:=by decide +kernel
lemma yG:N ot ce 9:=e1 (I (F n0)) (E (c0 (H (F (H d8))) xZ) (E (a1 2015 u9) (E (c0 (H (F (H d8))) On) (E (c0 (I (H (H d8))) Oo) a3)))) nW
lemma nX:a4 s9 10772021632 4498915840 ff io 0x228e3 8 [] Lh bR=true:=by decide +kernel
lemma Op:N s9 bR 8:=e1 (G (F n0)) (E (c0 (G (H (H d8))) V1) (E (c0 (G (H (H d8))) Ml) (E (a1 3959 W3) a3))) nX
lemma Oq:N va bz 8:=X (F (H (H d8))) Op
lemma nY:a4 ot uz vz di 32 32 9 [] Li bz=true:=by decide +kernel
lemma yI:N ot bz 9:=e1 (F (F n0)) (E Oq a3) nY
lemma yS:b6 32723437440 8:=c6 (X (H (H (H d8))) (a5 Om))
def R6:List J:=[⟨63,od,gn,oe,gm,gp,si,0,si,0x1001041041001000040001001041041040040041041⟩,⟨4032,kn,gk,ko,gj,gl,sg,0,sg,0x1000041001041041041001001041001041040041000⟩,⟨0x3f000,jh,gh,ji,gg,gi,sl,0,sl,0x1040000040001040041040040041040001001040041⟩,⟨0xfc0000,pb,ml,pc,mj,mm,ro,0,ro,0x1001001040001000041041000041040000001040⟩,⟨0x3f000000,ig,fl,ii,fk,fm,sq,0,sq,0x1041040041040001001041041041041041041000041⟩,⟨0xfc0000000,fh,ij,fj,fg,ik,rq,0,rq,0x41001041041041000040040041041041041041000⟩,⟨0x41041041,ix,gc,iy,gb,gf,sp,0,sp,0x1041040041001041040040041001040041041040001⟩,⟨0x82082082,ib,fz,ic,fy,ga,so,0,so,0x1041001041041041041041000041041041040041001⟩,⟨0x104104104,ja,fs,jb,fr,ft,rp,0,rp,0x41001000040001000041041040041040001001040⟩,⟨0x208208208,gx,fp,gy,fo,fq,sn,0,sn,0x1041000041041000041001041001040041041001001⟩,⟨0x410410410,gq,fv,gr,fu,fw,sj,0,sj,0x1001041041040041041001041040041000001040040⟩,⟨ei,mh,mq,mi,mg,mr,rn,0,rn,0x40000000000001041041041001041040000041⟩]
set_option maxHeartbeats 0 in
lemma Vd:R6=k0 a8 dv Bz (B 4095):=by rfl
noncomputable abbrev Vn:=v9 a8 dv ey cu ez
abbrev S0:List f7:=[⟨0,Nat.sub rm (e7 R6),R6⟩]
abbrev m2:=S0.flatMap (fun s=>r4 a8 cu ez 13 (true,s))
noncomputable abbrev m1:=R2 a8 dv ey cu ez 13
set_option maxHeartbeats 0 in
lemma Uk:(m2.take 1).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ul:((m2.drop 1).take 1).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Um:((m2.drop 2).take 5).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Un:((m2.drop 7).take 1).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uo:((m2.drop 8).take 1).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Up:((m2.drop 9).take 5).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uq:((m2.drop 14).take 1).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ur:((m2.drop 15).take 2).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Us:((m2.drop 17).take 4).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ut:((m2.drop 21).take 1).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tw:((m2.drop 22).take 1).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tx:((m2.drop 23).take 3).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ty:((m2.drop 26).take 4).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tz:((m2.drop 30).take 1).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ua:((m2.drop 31).take 1).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ub:((m2.drop 32).take 5).all (m1)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uc:(m2.drop 37).all (m1)=true:=by decide +kernel
lemma Vi:m2.all (m1)=true:=Z1 Uk (m7 Ul (m7 Um (m7 Un (m7 Uo (m7 Up (m7 Uq (m7 Ur (m7 Us (m7 Ut (m7 Tw (m7 Tx (m7 Ty (m7 Tz (m7 Ua (m7 Ub Uc)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vw:S0.all (Vn 14)=true:=O2 a8 dv ey cu ez 11 S0 (by decide +kernel) Vi
lemma Zr:O a8 (B 4095) 14 (B 4095):=N9 Vd (H (F n0)) (E (a1 4095 Z2) (E (a1 4095 H1) (E (a1 4095 N5) (E (a1 4095 zO) (E (a1 4095 X6) (E (a1 4095 G5) (E (a1 4095 Y5) (E (a1 4095 Mp) (E (a1 4095 tK) (E (a1 4095 vO) (E (a1 4095 W7) (E (a1 4095 W8) (E (a1 4095 xR) (E (a1 4095 X0) (E (a1 4095 xS) (E (a1 4095 X1) (E (a1 4095 yB) (E (a1 4095 Oh) (E (a1 4095 xX) (E (a1 4095 X7) (E (a1 4095 Od) (E (a1 4095 yS) (E (a1 4095 T5) (E (a1 4095 W0) (E (a1 4095 F9) (E (a1 4095 N1) (E (a1 4095 W1) (E (a1 4095 W5) (E (a1 4095 Om) a3))))))))))))))))))))))))))))) Vw
lemma Vx:a4 qo 303188352 617161728 di ec 0x238e1962 10 [] Ca bk=true:=by decide +kernel
lemma Fp:N qo bk 10:=e1 (I (H n0)) (E yA (E (c0 (F (G (I d8))) Pq) (E Ok (E (c0 (F (F (F c8))) V9) (E (c0 (F (F (F c8))) L4) a3))))) Vx
lemma Zs:N jl ca 10:=X (I (I (I e3))) Fp
lemma Vy:a4 ee ka lh da 32 32 11 [] Cb ca=true:=by decide +kernel
lemma Zt:O ee ca 11 []:=b3 (G (H n0)) (E Zs a3) Vy
lemma Zu:N ld br 7:=X (G (I (I e3))) w6
lemma Fq:N rv br 7:=X (F (I (I e3))) y4
lemma Zv:N re br 7:=X (H (I (I e3))) y4
lemma Vz:a4 je vc vx df io 0x228a2 10 [] Cc br=true:=by decide +kernel
lemma Zw:N je br 10:=e1 (F (H n0)) (E Zu (E Fq (E Zv a3))) Vz
lemma Fr:N iv cr 10:=X (I (G (I e3))) Zw
lemma Wa:a4 ee ka lh da 32 32 11 [db] Cd cr=true:=by decide +kernel
lemma Zx:O ee cr 11 [db]:=b3 (H (H n0)) (E Fr a3) Wa
lemma Zy:N re bz 7:=X (G (G (I e3))) y4
lemma Wb:a4 je vc vx df 2080 2210 10 [] Ce bz=true:=by decide +kernel
lemma Fs:N je bz 10:=e1 (I (I n1)) (E xW (E Zy a3)) Wb
lemma Ft:N iv cj 10:=X (F (G (I e3))) Fs
lemma Wc:a4 ee ka lh da 32 32 11 [cz,db] Cf cj=true:=by decide +kernel
lemma Zz:O ee cj 11 [cz,db]:=b3 (G (I n1)) (E Ft a3) Wc
lemma aA:N ql cd 7:=X (H (G (I e3))) w6
lemma aB:N 15032386446 cd 7:=X (I (F (I e3))) w6
lemma Fu:N vl bh 6:=X (G (F (I e3))) j4
lemma aC:N iz bh 6:=X (F (F (I e3))) j4
lemma Fy:N 715 bh 4:=X (H (F (I e3))) C0
lemma Wd:a4 jl 10787750344 5570036231 di ec 0x258e38a2 10 [] Cg cd=true:=by decide +kernel
lemma Fv:N jl cd 10:=e1 (F (I n1)) (E aA (E aB (E (c0 (H (H (G d7))) Fu) (E (c0 (H (H (G d7))) aC) (E (c0 (H (H (G d7))) Fy) a3))))) Wd
lemma We:a4 ee ka lh da 32 32 11 [dg,cz,db] Ch cd=true:=by decide +kernel
lemma aD:O ee cd 11 [dg,cz,db]:=b3 (H (I n1)) (E Fv a3) We
lemma aE:N 13962052416 ca 7:=X (I (H (I e3))) C6
lemma aG:N nt ca 7:=X (G (H (I e3))) C6
lemma aH:N 15032443776 bp 6:=X (F (H (I e3))) k5
lemma Wf:a4 o6 10738487744 5371634176 di en 0x8e28a5 10 [] Ci ca=true:=by decide +kernel
lemma Fw:N o6 ca 10:=e1 (I (G n1)) (E (c0 (H (H (I e3))) Y2) (E aE (E aG (E (c0 (I (I (G e3))) aH) a3)))) Wf
lemma Fx:N jl cg 10:=X (G (I (G e3))) Fw
lemma Wg:a4 ee ka lh da 32 32 11 [4032,dg,cz,db] Cj cg=true:=by decide +kernel
lemma aI:O ee cg 11 [4032,dg,cz,db]:=b3 (G (G n1)) (E Fx a3) Wg
lemma aJ:N 3670030 bh 4:=X (F (I (G e3))) u8
lemma aK:N 14176747520 bh 4:=X (H (I (G e3))) u8
lemma aL:N pp bh 6:=X (I (G (G e3))) j4
lemma aM:N se bh 8:=X (G (G (G e3))) q7
lemma aO:N qi bh 8:=X (F (G (G e3))) q7
set_option maxHeartbeats 0 in
lemma Wh:a4 ee ka lh da jt xw 11 [63,4032,dg,cz,db] Ck bh=true:=by decide +kernel
lemma aP:O ee bh 11 [63,4032,dg,cz,db]:=b3 (F (G n1)) (E Fu (E Nt (E Lv (E Lx (E Y2 (E Fy (E aJ (E aK (E aL (E Fz (E Ga (E aM (E aO a3))))))))))))) Wh
lemma aQ:O ee bh 11 [4032,dg,cz,db]:=b8 63 (H (G (G e3))) aI (b7 (I (F (G e3))) aP)
lemma aR:O ee bh 11 [dg,cz,db]:=b8 4032 (G (F (G e3))) aD (b7 (F (F (G e3))) aQ)
lemma aS:O ee bh 11 [cz,db]:=b8 dg (H (F (G e3))) Zz (b7 (H (H (H d7))) aR)
lemma aT:O ee bh 11 [db]:=b8 cz (I (H (G e3))) Zx (b7 (I (I (I d8))) aS)
lemma aU:O ee bh 11 []:=b8 db (G (H (G e3))) Zt (b7 (I (H (F c7))) aT)
lemma Gb:N ee bh 11:=j0 aU
lemma aV:O a8 bh 14 bh:=g6 g3 g7 (F (H (G e3))) Gb
lemma Wi:a4 ev lz nn da 32 33 10 [] Cl bz=true:=by decide +kernel
lemma aW:O ev bz 10 []:=b3 (H (G n1)) (E Oq a3) Wi
lemma Wj:a4 ev lz nn da 32 32 10 [ct] Cm cn=true:=by decide +kernel
lemma aX:O ev cn 10 [ct]:=b3 (I (F n1)) (E (c0 (H (H (G e3))) Ma) a3) Wj
lemma Gc:N me bR 8:=X (I (I (F e3))) M3
lemma Wk:a4 ev lz nn da 32 33 10 [cw,ct] Cn bR=true:=by decide +kernel
lemma aY:O ev bR 10 [cw,ct]:=b3 (G (F n1)) (E Gc a3) Wk
lemma Gd:N 5768598 bn 6:=X (G (I (F e3))) j4
set_option maxHeartbeats 0 in
lemma Wl:a4 14380470 1198512 13181958 di 32 34 9 [] Co cm=true:=by decide +kernel
lemma aZ:N 14380470 cm 9:=e1 (F (F n1)) (E (c0 (F (I (F e3))) Gd) a3) Wl
lemma bA:N 12250030 cj 9:=X (H (I (F e3))) aZ
lemma Wm:a4 ev lz nn da 32 32 10 [cv,cw,ct] Cp cj=true:=by decide +kernel
lemma bB:O ev cj 10 [cv,cw,ct]:=b3 (H (F n1)) (E bA a3) Wm
lemma bC:N ir bo 6:=X (I (G (F e3))) j4
set_option maxHeartbeats 0 in
lemma Wn:a4 ev lz nn da 2080 2276 10 [cv,cw,cy,ct] Cq bo=true:=by decide +kernel
lemma bD:O ev bo 10 [cv,cw,cy,ct]:=b3 (I (H n1)) (E (a1 4087 K6) (E bC a3)) Wn
lemma bE:O ev bo 10 [cv,cw,ct]:=b8 cy (G (G (F e3))) bB (b7 (F (G (F e3))) bD)
lemma bF:O ev bo 10 [cw,ct]:=b8 cv (H (G (F e3))) aY (b7 (I (F (F e3))) bE)
lemma bG:O ev bo 10 [ct]:=b8 cw (G (F (F e3))) aX (b7 (I (H (I d7))) bF)
lemma bH:O ev bo 10 []:=b8 ct (F (F (F e3))) aW (b7 (F (G (F b9))) bG)
lemma bI:N ev bo 10:=j0 bH
lemma bJ:N 57996438966 bo 10:=X (H (F (F e3))) bI
lemma bK:N 425985625 bf 7:=X (I (H (F e3))) N2
lemma bM:b6 44722196480 6:=c6 (X (G (H (F e3))) (a5 w5))
lemma bN:b6 38177341475 6:=c6 (X (F (H (F e3))) (a5 w5))
lemma Ge:N lp bg 6:=X (H (H (F e3))) j4
lemma bO:N uv bi 7:=X (I (I (H e3))) M7
lemma bP:N 647653760 bd 7:=X (G (I (H e3))) M7
lemma Wo:a4 wt 34752896 749249024 dd 2080 2083 8 [] Cr bd=true:=by decide +kernel
lemma bQ:N wt bd 8:=e1 (G (H n1)) (E (a1 4093 M5) (E bP a3)) Wo
lemma bS:N 46182346795 bi 8:=X (F (I (H e3))) bQ
def R7:List J:=[⟨63,od,gn,oe,gm,gp,uf,0,uf,ub⟩,⟨4032,kn,gk,ko,gj,gl,0x41040000040040040,0,0x41040000040040040,0x1041001001001⟩,⟨0x3f000,jh,gh,ji,gg,gi,0x40041040001001001,0,0x40041040001001001,0x1000001040040040⟩,⟨0x3f000000,ig,fl,ii,fk,fm,0x1001000000000,0,0x1001000000000,0x41040040041041041⟩,⟨0xfc0000000,fh,ij,fj,fg,ik,4161,0,4161,0x41041041041040000⟩,⟨0x41041041,ix,gc,iy,gb,gf,0x1001000000001,0,0x1001000000001,0x41040040041041040⟩,⟨0x82082082,ib,fz,ic,fy,ga,0x1000000000041040,0,0x1000000000041040,0x40041041041000001⟩,⟨0x104104104,ja,fs,jb,fr,ft,0x41040040000000000,0,0x41040040000000000,0x1001041041041⟩,⟨0x208208208,gx,fp,gy,fo,fq,0x41001000001041,0,0x41001000001041,0x41000040041040000⟩,⟨0x410410410,gq,fv,gr,fu,fw,0x41040000041000000,0,0x41040000041000000,0x1041000041041⟩,⟨ei,mh,mq,mi,mg,mr,0x40001040040000000,0,0x40001040040000000,0x1040001001041041⟩]
set_option maxHeartbeats 0 in
lemma Ve:R7=k0 a8 dv Cs bo:=by rfl
noncomputable abbrev Vo:=v9 a8 dv ey cu em
abbrev S1:List f7:=[⟨0,Nat.sub 0x9e79e69238e28e4924 (e7 R7),R7⟩]
abbrev E4:=S1.flatMap (fun s=>r4 a8 cu em 13 (true,s))
noncomputable abbrev E3:=R2 a8 dv ey cu em 13
set_option maxHeartbeats 0 in
lemma Uu:(E4.take 1).all (E3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uv:((E4.drop 1).take 4).all (E3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uw:((E4.drop 5).take 10).all (E3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ux:(E4.drop 15).all (E3)=true:=by decide +kernel
lemma Vj:E4.all (E3)=true:=Z1 Uu (m7 Uv (m7 Uw Ux))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wp:S1.all (Vo 14)=true:=O2 a8 dv ey cu em 11 S1 (by decide +kernel) Vj
lemma bT:O a8 bo 14 bo:=N9 Ve (F (H n1)) (E (a1 4087 z9) (E (a1 4087 M6) (E Nb (E (a1 4087 X0) (E (a1 4087 Mp) (E (a1 4087 W6) (E bJ (E (a1 4087 T5) (E (a1 4087 F9) (E (a1 4087 bN) (E (a1 4087 bM) (E (a1 4087 Y6) a3)))))))))))) Wp
lemma bU:N ju bd 9:=X (H (I (H e3))) X3
abbrev Bu:=k0 a8 dv Ct bd
noncomputable abbrev Vp:=v9 a8 dv ey cu im
abbrev Zm:List f7:=[⟨0,Nat.sub 0xa28a249238e4924 (e7 Bu),Bu⟩]
set_option maxHeartbeats 0 in
lemma Wq:Zm.all (Vp 14)=true:=by decide +kernel
lemma bV:O a8 bd 14 bd:=A6 (H (H n1)) (E X3 (E Oj (E Nc (E Mj (E (a1 4093 W7) (E Gf (E bU (E (a1 4093 K3) (E (a1 4093 L5) (E (a1 4093 y6) a3)))))))))) Wq
lemma J6:N jm bj 6:=X (I (G (H e3))) j4
lemma bW:N gz bj 9:=X (G (G (H e3))) M1
lemma bX:N 46171074603 bj 7:=X (F (G (H e3))) Ly
lemma Wr:a4 ow 36508422176 5377892359 dd io 0x238a3 8 [] Cu bj=true:=by decide +kernel
lemma Gg:N ow bj 8:=e1 (I (I n2)) (E Y8 (E (a1 4091 G4) (E U5 a3))) Wr
lemma bY:N jm co 7:=X (H (G (H e3))) C6
lemma Ws:a4 ew mf nm df 32 33 9 [] Cv co=true:=by decide +kernel
lemma bZ:O ew co 9 []:=b3 (G (I n2)) (E bY a3) Ws
lemma Wt:a4 ew mf nm df 2080 2210 9 [cw] Cw ci=true:=by decide +kernel
lemma cA:O ew ci 9 [cw]:=b3 (F (I n2)) (E (c0 (I (F (H e3))) Mu) (E (c0 (G (F (H e3))) J6) a3)) Wt
lemma cB:N qk ch 7:=X (F (F (H e3))) C6
lemma Wu:a4 ew mf nm df 32 33 9 [cv,cw] Cx ch=true:=by decide +kernel
lemma cC:O ew ch 9 [cv,cw]:=b3 (H (I n2)) (E cB a3) Wu
lemma Gh:N qk bj 6:=X (H (F (H e3))) j4
lemma Yy:a4 ew mf nm df ec 0x238e28e2 9 [cx,cv,cw] Fb cp=true:=by decide +kernel
lemma jA:O ew cp 9 [cx,cv,cw]:=b3 (I (G n2)) (E (c0 (I (H (H e3))) J6) (E (a1 3579 G4) (E (c0 (I (H (H e3))) Gh) (E (a1 3579 M2) (E (a1 3579 T7) a3))))) Yy
lemma Yz:a4 ew mf nm df ec 0x228e38e2 9 [cx,cv,cw,cy] Fc bj=true:=by decide +kernel
lemma jB:O ew bj 9 [cx,cv,cw,cy]:=b3 (G (G n2)) (E J6 (E (a1 4091 T7) (E (a1 4091 G4) (E (a1 4091 M2) (E Gh a3))))) Yz
lemma cD:O ew bj 9 [cx,cv,cw]:=b8 cy (G (H (H e3))) jA (b7 (F (H (H e3))) jB)
lemma cE:O ew bj 9 [cv,cw]:=b8 cx (H (H (H e3))) cC (b7 (I (I (I e5))) cD)
lemma cF:O ew bj 9 [cw]:=b8 cv (G (I (I e5))) cA (b7 (F (I (I e5))) cE)
lemma cG:O ew bj 9 []:=b8 cw (H (I (I e5))) bZ (b7 (I (G (I e5))) cF)
lemma cH:N ew bj 9:=j0 cG
set_option maxHeartbeats 0 in
lemma Wv:a4 el ly nl da en 0x8218a5 10 [] Cy bj=true:=by decide +kernel
lemma Gi:N el bj 10:=e1 (F (G n2)) (E U5 (E bX (E Gg (E cH a3)))) Wv
lemma cI:N qz bj 10:=X (G (G (I e5))) Gi
abbrev Bv:=k0 a8 dv Cz bj
noncomputable abbrev Vq:=v9 a8 dv ey cu ej
abbrev Zn:List f7:=[⟨0,Nat.sub 0x9639279648e4 (e7 Bv),Bv⟩]
set_option maxHeartbeats 0 in
lemma Ww:Zn.all (Vq 14)=true:=by decide +kernel
lemma cJ:O a8 bj 14 bj:=A6 (H (G n2)) (E Og (E (a1 4091 X0) (E Oc (E Of (E J6 (E bW (E cI (E (a1 4091 F6) a3)))))))) Ww
lemma Gk:N lk bn 6:=X (F (G (I e5))) j4
lemma cK:N 57797726208 bn 8:=X (H (G (I e5))) y5
lemma cL:N ds bn 9:=X (I (F (I e5))) F0
lemma cM:N dr bn 9:=X (G (F (I e5))) E9
abbrev Bw:=k0 a8 dv Da bn
noncomputable abbrev Vr:=v9 a8 dv ey cu im
abbrev Zo:List f7:=[⟨0,Nat.sub 0xa249259e79e4924 (e7 Bw),Bw⟩]
lemma Wx:Zo.all (Vr 14)=true:=by decide +kernel
lemma cN:O a8 bn 14 bn:=A6 (I (F n2)) (E xY (E Mx (E xU (E Gd (E Gj (E Gk (E cK (E cL (E cM (E (a1 3071 L5) a3)))))))))) Wx
lemma cO:N o6 bp 9:=X (F (F (I e5))) K0
abbrev Bx:=k0 a8 dv Db bp
noncomputable abbrev Vs:=v9 a8 dv ey cu ej
abbrev Zp:List f7:=[⟨0,Nat.sub 0xa249659e3924 (e7 Bx),Bx⟩]
lemma Wy:Zp.all (Vs 14)=true:=by decide +kernel
lemma cP:O a8 bp 14 bp:=A6 (G (F n2)) (E Nh (E (a1 4063 X1) (E (a1 4063 W8) (E On (E Ob (E Mh (E cO (E (a1 4063 X7) a3)))))))) Wy
abbrev By:=k0 a8 dv Dc bc
noncomputable abbrev Vt:=v9 a8 dv ey cu ei
abbrev Zq:List f7:=[⟨0,Nat.sub 0x9e5924924 (e7 By),By⟩]
lemma Wz:Zq.all (Vt 14)=true:=by decide +kernel
lemma cQ:O a8 bc 14 bc:=A6 (F (F n2)) (E X2 (E G2 (E No (E M4 (E C3 (E Lu a3)))))) Wz
lemma J7:N rc bl 11:=X (H (F (I e5))) Gb
lemma cR:O a8 bl 14 bl:=g6 g3 g7 (I (H (I e5))) J7
lemma cS:N 100688256 bg 4:=X (G (H (I e5))) m6
lemma cT:N qo bg 9:=X (F (H (I e5))) K0
lemma cU:N dt bg 9:=X (H (H (I e5))) G2
set_option maxHeartbeats 0 in
lemma Xa:a4 ti 303188400 617161734 dk jt xx 11 [] Dd bg=true:=by decide +kernel
lemma S3:N ti bg 11:=e1 (H (F n2)) (E Mt (E (a1 4079 H1) (E (a1 4079 Mq) (E Oe (E Nz (E Ge (E (a1 4079 z9) (E Oa (E L4 (E y5 (E cS (E cT (E cU a3))))))))))))) Xa
lemma cV:O a8 bg 14 bg:=g6 g3 g7 (I (I (G e5))) S3
lemma Gl:N lf bw 7:=X (G (I (G e5))) w6
lemma Xb:a4 mb vi vy dd io 0x22862 10 [] De bw=true:=by decide +kernel
lemma Gm:N mb bw 10:=e1 (I (H n2)) (E Ns (E Y7 (E Gl a3))) Xb
lemma Gn:N oy cq 10:=X (F (I (G e5))) Gm
lemma Xc:a4 eu lu nq de 32 32 11 [] Df cq=true:=by decide +kernel
lemma cW:O eu cq 11 []:=b3 (G (H n2)) (E Gn a3) Xc
lemma cX:N ke ck 7:=X (H (I (G e5))) w4
lemma cY:N rb ck 7:=X (I (G (G e5))) w4
lemma Gs:N 3250 bd 4:=X (G (G (G e5))) k3
set_option maxHeartbeats 0 in
lemma Xd:a4 dw lw nr iw io 0x258a2 10 [] Dg ck=true:=by decide +kernel
lemma S4:N dw ck 10:=e1 (F (H n2)) (E cX (E cY (E (c0 (F (G (G e5))) Gs) a3))) Xd
lemma Go:N la cc 10:=X (H (G (G e5))) S4
lemma Xe:a4 eu lu nq de 32 32 11 [db] Dh cc=true:=by decide +kernel
lemma cZ:O eu cc 11 [db]:=b3 (H (H n2)) (E Go a3) Xe
lemma dA:N 54760836339 bs 7:=X (I (F (G e5))) Ps
lemma dB:N 587202595 bi 4:=X (G (F (G e5))) C0
lemma dC:N ld bi 6:=X (F (F (G e5))) k5
set_option maxHeartbeats 0 in
lemma Xf:a4 dw lw nr iw kk 0x239628a5965962 10 [] Di bs=true:=by decide +kernel
lemma S6:N dw bs 10:=e1 (I (I n3)) (E Ny (E (c0 (F (I (G c7))) C1) (E (c0 (F (I (G c7))) z8) (E (c0 (F (I (G c7))) C2) (E (c0 (H (F (G e5))) Pr) (E S5 (E dA (E (c0 (H (F (G e5))) dB) (E (c0 (H (F (G e5))) dC) a3))))))))) Xf
lemma Gp:N la ch 10:=X (I (H (G e5))) S6
lemma Xg:a4 eu lu nq de 32 32 11 [cz,db] Dj ch=true:=by decide +kernel
lemma dD:O eu ch 11 [cz,db]:=b3 (G (I n3)) (E Gp a3) Xg
lemma dE:N rb bt 7:=X (G (H (G e5))) w4
lemma Gq:N vf bf 4:=X (F (H (G e5))) C0
lemma dF:N 822086720 bd 4:=X (H (H (G e5))) k3
lemma Gr:N oy bf 9:=X (I (I (F e5))) Oj
lemma Xh:a4 eu lu nq de ej 0x8669a38649a6 11 [dm,cz,db] Dk bt=true:=by decide +kernel
lemma dG:O eu bt 11 [dm,cz,db]:=b3 (F (I n3)) (E (c0 (F (F (H b9))) U8) (E (c0 (G (F (H b9))) A5) (E (c0 (F (F (H b9))) L2) (E (c0 (F (F (H b9))) V0) (E dE (E (c0 (F (F (H b9))) Gq) (E (c0 (G (F (H b9))) dF) (E (c0 (F (F (H b9))) Gr) a3)))))))) Xh
lemma dH:N 27263078400 bf 6:=X (G (I (F e5))) k5
lemma dI:N qy bf 8:=X (F (I (F e5))) y5
lemma dJ:O dw ck 9 []:=n4 [] (G9 (by decide) (S4))
lemma Xi:a4 dw lw nr iw 32 33 9 [ct] Dl bw=true:=by decide +kernel
lemma dK:O dw bw 9 [ct]:=b3 (H (I n3)) (E Gl a3) Xi
lemma dL:N dw bt 10:=X (H (I (F e5))) S6
lemma dM:O dw bt 9 [dc,ct]:=n4 [dc,ct] (G9 (by decide) (dL))
lemma dN:N jo bv 7:=X (I (G (F e5))) w4
lemma Xj:a4 dw lw nr iw 32 33 9 [cx,dc,ct] Dm bv=true:=by decide +kernel
lemma dO:O dw bv 9 [cx,dc,ct]:=b3 (I (G n3)) (E dN a3) Xj
lemma Xk:a4 dw lw nr iw en 0x9248a4 9 [cx,cv,dc,ct] Dn bd=true:=by decide +kernel
lemma dP:O dw bd 9 [cx,cv,dc,ct]:=b3 (G (G n3)) (E A5 (E Oi (E L9 (E Gs a3)))) Xk
lemma dQ:O dw bd 9 [cx,dc,ct]:=b8 cv (G (H (H b9))) dO (b7 (G (G (F e5))) dP)
lemma dR:O dw bd 9 [dc,ct]:=b8 cx (H (F (H b9))) dM (b7 (F (G (F e5))) dQ)
lemma dS:O dw bd 9 [ct]:=b8 dc (G (I (I c5))) dK (b7 (G (F (F c7))) dR)
lemma dT:O dw bd 9 []:=b8 ct (H (G (F e5))) dJ (b7 (F (G (F b9))) dS)
lemma dU:N dw bd 9:=j0 dT
lemma dV:N la bf 9:=X (I (F (F e5))) dU
set_option maxHeartbeats 0 in
lemma Xl:a4 eu lu nq de ej 0x8629218a69a4 11 [4032,dm,cz,db] Do bf=true:=by decide +kernel
lemma dW:O eu bf 11 [4032,dm,cz,db]:=b3 (F (G n3)) (E L2 (E U8 (E Gq (E U9 (E Gr (E dH (E dI (E dV a3)))))))) Xl
lemma dX:O eu bf 11 [dm,cz,db]:=b8 4032 (H (I (F c5))) dG (b7 (G (F (F e5))) dW)
lemma dY:O eu bf 11 [cz,db]:=b8 dm (F (F (F e5))) dD (b7 (H (F (F e5))) dX)
lemma dZ:O eu bf 11 [db]:=b8 cz (H (G (F c5))) cZ (b7 (I (I (I d8))) dY)
lemma eA:O eu bf 11 []:=b8 db (I (H (F e5))) cW (b7 (I (H (F c7))) dZ)
lemma eB:N eu bf 11:=j0 eA
lemma eC:O a8 bf 14 bf:=g6 g3 g7 (G (H (F e5))) eB
lemma Xm:a4 dy nf mx dd en 0x8a18e2 10 [] Dp bk=true:=by decide +kernel
lemma Gt:N dy bk 10:=e1 (H (G n3)) (E C6 (E (c0 (F (F (F c8))) L4) (E C4 (E w4 a3)))) Xm
lemma Xn:a4 fx ox oq dk 32 32 11 [] Dq bk=true:=by decide +kernel
lemma eD:O fx bk 11 []:=b3 (I (F n3)) (E Gt a3) Xn
set_option maxHeartbeats 0 in
lemma Xo:a4 dx ky kz dd eh 0x21962924922 10 [] Dr bq=true:=by decide +kernel
lemma S7:N dx bq 10:=e1 (G (F n3)) (E y4 (E (a1 4023 K3) (E (a1 4023 y6) (E (a1 4023 s1) (E (c0 (I (G (I d8))) bK) (E (c0 (I (G (I d8))) Mm) (E M3 a3))))))) Xo
lemma Gu:N oa ci 10:=X (F (H (F e5))) S7
lemma Xp:a4 fx ox oq dk 32 32 11 [cz] Ds ci=true:=by decide +kernel
lemma eE:O fx ci 11 [cz]:=b3 (F (F n3)) (E Gu a3) Xp
lemma Gv:N wl bv 9:=X (H (H (F e5))) z7
lemma Xq:a4 fx ox oq dk 32 33 11 [dm,cz] Dt bv=true:=by decide +kernel
lemma eF:O fx bv 11 [dm,cz]:=b3 (H (F n3)) (E Gv a3) Xq
lemma Xr:a4 dt nd mw dd en 0x8a28e2 10 [] Du br=true:=by decide +kernel
lemma Gw:N dt br 10:=e1 (I (H n3)) (E w6 (E (c0 (I (I (H e5))) Ge) (E Fq (E (a1 2031 H1) a3)))) Xr
lemma Gx:N oa bx 10:=X (G (I (H e5))) Gw
lemma Xs:a4 fx ox oq dk 32 32 11 [4032,dm,cz] Dv bx=true:=by decide +kernel
lemma eG:O fx bx 11 [4032,dm,cz]:=b3 (G (H n3)) (E Gx a3) Xs
lemma eH:N sd be 4:=X (F (I (H e5))) m6
lemma eI:N 704815104 be 4:=X (H (I (H e5))) u8
lemma eJ:N 2730 be 4:=X (I (G (H e5))) m6
lemma eK:N 3250 be 4:=X (G (G (H e5))) m6
lemma eL:N 704645802 be 6:=X (F (G (H e5))) k5
lemma eM:N 704815146 be 6:=X (H (G (H e5))) j4
lemma eN:N 973082298 be 8:=X (I (F (H e5))) y5
lemma eO:N 771940398 be 8:=X (G (F (H e5))) t4
lemma eP:N oa be 9:=X (F (F (H e5))) A0
lemma eQ:N dy be 9:=X (H (F (H e5))) M4
set_option maxHeartbeats 0 in
lemma Xt:a4 fx ox oq dk jt xy 11 [63,4032,dm,cz] Dw be=true:=by decide +kernel
lemma eR:O fx be 11 [63,4032,dm,cz]:=b3 (F (H n3)) (E Nx (E Mk (E (a1 3967 C5) (E eH (E eI (E eJ (E eK (E eL (E eM (E eN (E eO (E eP (E eQ a3))))))))))))) Xt
lemma eS:O fx be 11 [4032,dm,cz]:=b8 63 (I (H (H e5))) eG (b7 (G (H (H e5))) eR)
lemma eT:O fx be 11 [dm,cz]:=b8 4032 (F (H (H e5))) eF (b7 (H (H (H e5))) eS)
lemma eU:O fx be 11 [cz]:=b8 dm (I (I (I e6))) eE (b7 (G (I (I e6))) eT)
lemma eV:O fx be 11 []:=b8 cz (F (I (I e6))) eD (b7 (I (F (F c5))) eU)
lemma eW:N fx be 11:=j0 eV
lemma Xu:a4 wg 318921208 738305543 te 32 32 12 [] Dx be=true:=by decide +kernel
lemma eX:N wg be 12:=e1 (H (H n3)) (E eW a3) Xu
lemma eY:O a8 be 14 be:=g6 g3 g7 (H (I (I e6))) eX
lemma eZ:N dt bi 9:=X (I (G (I e6))) A0
lemma Xv:a4 el ly nl da 32 32 10 [] Dy ce=true:=by decide +kernel
lemma fA:O el ce 10 []:=b3 (q3 (I u7)) (E yG a3) Xv
lemma Xw:a4 el ly nl da 32 32 10 [db] Dz bz=true:=by decide +kernel
lemma fB:O el bz 10 [db]:=b3 (q8 (I u7)) (E yI a3) Xw
lemma fC:O el bu 10 [dg,db]:=n4 [dg,db] (c0 (I (I (H b9))) Gi)
lemma fD:N 11980845 bs 8:=X (G (G (I e6))) Ok
lemma Xx:a4 el ly nl da 32 33 10 [dm,dg,db] Ea bs=true:=by decide +kernel
lemma fE:O el bs 10 [dm,dg,db]:=b3 (q3 (G u7)) (E fD a3) Xx
lemma fF:N ug bi 4:=X (F (G (I e6))) k3
lemma fG:N ow bi 8:=X (H (G (I e6))) Gg
set_option maxHeartbeats 0 in
lemma Xy:a4 el ly nl da ei 0x8659618a4 10 [63,dm,dg,db] Eb bi=true:=by decide +kernel
lemma fH:O el bi 10 [63,dm,dg,db]:=b3 (q3 (q8 (G u7))) (E (a1 2047 u9) (E Oo (E bS (E oY (E fF (E fG a3)))))) Xy
lemma fI:O el bi 10 [dm,dg,db]:=b8 63 (I (F (I e6))) fE (b7 (G (F (I e6))) fH)
lemma fJ:O el bi 10 [dg,db]:=b8 dm (F (F (I e6))) fC (b7 (H (F (I e6))) fI)
lemma fK:O el bi 10 [db]:=b8 dg (I (H (I e6))) fB (b7 (G (H (I e6))) fJ)
lemma fL:O el bi 10 []:=b8 db (H (F (F c7))) fA (b7 (I (H (F c7))) fK)
lemma fM:N el bi 10:=j0 fL
lemma fN:N qz bi 10:=X (F (H (I e6))) fM
def R8:List J:=[⟨63,od,gn,oe,gm,gp,0x1000000001000,0,0x1000000001000,0x41040041041040041⟩,⟨4032,kn,gk,ko,gj,gl,0x1041040001041,0,0x1041040001041,0x41040000001040000⟩,⟨0x3f000,jh,gh,ji,gg,gi,0x40040000000040000,0,0x40040000000040000,0x1001041041001041⟩,⟨0xfc0000,pb,ml,pc,mj,mm,0x1041000041000000,0,0x1041000041000000,0x40000041000041041⟩,⟨0x3f000000,ig,fl,ii,fk,fm,0x1000040000000000,0,0x1000040000000000,0x40041001041041041⟩,⟨0xfc0000000,fh,ij,fj,fg,ik,0x41040001000000041,0,0x41040001000000041,0x1040041041000⟩,⟨0x41041041,ix,gc,iy,gb,gf,0x40040001001000000,0,0x40040001001000000,0x1001040040041041⟩,⟨0x82082082,ib,fz,ic,fy,ga,0x41000000000001,0,0x41000000000001,0x41000041041041040⟩,⟨0x104104104,ja,fs,jb,fr,ft,0x1001000040040000,0,0x1001000040040000,0x40040041001001041⟩,⟨0x208208208,gx,fp,gy,fo,fq,ub,0,ub,uf⟩,⟨0x410410410,gq,fv,gr,fu,fw,0x1001000040041040,0,0x1001000040041040,0x40040041001000001⟩]
set_option maxHeartbeats 0 in
lemma Vf:R8=k0 a8 dv Ec bi:=by rfl
noncomputable abbrev Vu:=v9 a8 dv ey cu em
abbrev S2:List f7:=[⟨0,Nat.sub 0x926a298e49638e4924 (e7 R8),R8⟩]
abbrev R9:=S2.flatMap (fun s=>r4 a8 cu em 13 (true,s))
noncomputable abbrev R5:=R2 a8 dv ey cu em 13
set_option maxHeartbeats 0 in
lemma Uy:(R9.take 8).all (R5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uz:(R9.drop 8).all (R5)=true:=by decide +kernel
lemma Vk:R9.all (R5)=true:=Z1 Uy Uz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xz:S2.all (Vu 14)=true:=O2 a8 dv ey cu em 11 S2 (by decide +kernel) Vk
lemma fO:O a8 bi 14 bi:=N9 Vf (q8 (q8 (G u7))) (E (a1 2047 M6) (E Mo (E (a1 2047 X1) (E Lt (E (a1 2047 W8) (E Nw (E eZ (E fN (E Y1 (E (a1 2047 G1) (E bO (E (a1 2047 z9) a3)))))))))))) Xz
lemma fP:N 234939278 bc 8:=X (H (H (I e6))) t4
set_option maxHeartbeats 0 in
lemma Ya:a4 po 51401160 xr da eh 0x228a18a2926 11 [] Ed bc=true:=by decide +kernel
lemma Gz:N po bc 11:=e1 (q3 (F u7)) (E C0 (E Mc (E q7 (E t4 (E X2 (E Gy (E fP a3))))))) Ya
lemma fQ:O a8 bL 14 bL:=g6 g3 g7 (I (I (G e6))) (c0 (I (I (F c5))) Gz)
lemma fR:O a8 bt 14 bt:=g6 g3 g7 (G (I (G e6))) Mr
lemma fS:O a8 ch 14 ch:=g6 g3 g7 (F (I (G e6))) Gp
lemma fT:O a8 bq 14 bq:=g6 g3 g7 (H (I (G e6))) S7
lemma fU:O a8 cc 14 cc:=g6 g3 g7 (I (G (G e6))) Go
lemma fV:O a8 cq 14 cq:=g6 g3 g7 (G (G (G e6))) Gn
lemma fW:O a8 bx 14 bx:=g6 g3 g7 (F (G (G e6))) Gx
lemma fX:O a8 bv 14 bv:=g6 g3 g7 (H (G (G e6))) Gv
lemma fY:O a8 ci 14 ci:=g6 g3 g7 (I (F (G e6))) Gu
lemma fZ:N 511182750 bR 10:=X (G (F (G e6))) S7
lemma gA:O a8 bR 14 bR:=g6 g3 g7 (F (F (G e6))) fZ
lemma gB:O a8 bk 14 bk:=g6 g3 g7 (H (F (G e6))) Gt
lemma gC:N jw (B 3935) 9:=X (I (H (G e6))) z7
lemma gD:O a8 (B 3935) 14 (B 3935):=g6 g3 g7 (G (H (G e6))) gC
lemma gE:O a8 cf 14 cf:=g6 g3 g7 (F (H (G e6))) (c0 (H (H (G e6))) Gz)
lemma gF:N 32715696000 cl 10:=X (I (I (F e6))) Fp
lemma gG:O a8 cl 14 cl:=g6 g3 g7 (G (I (F e6))) gF
lemma gH:O a8 co 14 co:=g6 g3 g7 (F (I (F e6))) (c0 (H (I (F e6))) J7)
lemma gI:O a8 cn 14 cn:=g6 g3 g7 (I (G (F e6))) (c0 (H (H (G e3))) J7)
lemma gJ:O a8 (B 3823) 14 (B 3823):=g6 g3 g7 (G (G (F e6))) (c0 (F (G (F e6))) S3)
lemma gK:O a8 (B 3807) 14 (B 3807):=g6 g3 g7 (H (G (F e6))) (c0 (I (F (F e6))) J7)
lemma gL:O a8 cg 14 cg:=g6 g3 g7 (G (F (F e6))) Fx
lemma gM:O a8 cd 14 cd:=g6 g3 g7 (F (F (F e6))) Fv
lemma gN:N 238551054 bR 7:=X (H (F (F e6))) y4
lemma Yb:a4 vk 10772021640 4498915846 0xffffffffffffff en 0x8a1961 10 [] Ee bR=true:=by decide +kernel
lemma gO:N vk bR 10:=e1 (q8 (F u7)) (E Op (E (c0 (G (H (H d8))) V1) (E Gc (E gN a3)))) Yb
lemma gP:N 788721711 cp 10:=X (I (H (F e6))) gO
lemma gQ:O a8 cp 14 cp:=g6 g3 g7 (G (H (F e6))) gP
lemma gR:O a8 cj 14 cj:=g6 g3 g7 (F (H (F e6))) Ft
lemma gS:O a8 cr 14 cr:=g6 g3 g7 (H (H (F e6))) Fr
lemma gT:O a8 ca 14 ca:=g6 g3 g7 (I (I (H e6))) Fw
lemma gU:N jj cb 9:=X (G (I (H e6))) z7
lemma gV:O a8 cb 14 cb:=g6 g3 g7 (F (I (H e6))) gU
lemma gW:O a8 bw 14 bw:=g6 g3 g7 (H (I (H e6))) Gm
lemma gX:N 22900985856 cs 7:=X (I (G (H e6))) w6
lemma gY:N 20401172499 bj 6:=X (G (G (H e6))) j4
lemma Yc:a4 vd 28236075032 5570142215 dk io 0x248e2 11 [] Ef cs=true:=by decide +kernel
lemma gZ:N vd cs 11:=e1 (q3 (H u7)) (E (c0 (F (G (H e6))) Nn) (E gX (E (c0 (F (G (H e6))) gY) a3))) Yc
lemma hB:O a8 cs 14 cs:=g6 g3 g7 (H (G (H e6))) gZ
lemma hC:N rt bn 6:=X (I (F (H e6))) j4
set_option maxHeartbeats 0 in
lemma Yd:a4 jp tw xd ff 32 35 8 [] Eg bq=true:=by decide +kernel
lemma hE:N jp bq 8:=e1 (q3 (q8 (H u7))) (E (a1 4023 L7) a3) Yd
lemma hG:N jp cm 8:=X (G (F (H e6))) hE
lemma Ye:a4 dj fb fa di ec 0x218e48e1 10 [] Eh cm=true:=by decide +kernel
lemma hH:N dj cm 10:=e1 (q8 (q8 (H u7))) (E (c0 (F (F (H e6))) V4) (E (c0 (F (I (F e3))) Gk) (E (a1 3063 s1) (E (c0 (F (I (F e3))) hC) (E hG a3))))) Ye
lemma hJ:O a8 cm 14 cm:=g6 g3 g7 (H (F (H e6))) hH
lemma hO:O a8 (B 3055) 14 (B 3055):=g6 g3 g7 (I (H (H e6))) (c0 (G (H (H e6))) S3)
lemma hQ:N qy (B 3039) 9:=X (F (H (H e6))) z7
lemma hU:O a8 (B 3039) 14 (B 3039):=g6 g3 g7 (H (H (H e6))) hQ
lemma hV:O a8 bs 14 bs:=g6 g3 g7 (I A3) S6
lemma hW:O a8 ck 14 ck:=g6 g3 g7 (q3 (G A3)) S4
lemma hX:O a8 bu 14 bu:=g6 g3 g7 (q8 (G A3)) z7
lemma hY:O a8 bz 14 bz:=g6 g3 g7 (q3 (F A3)) Fs
lemma hZ:O a8 br 14 br:=g6 g3 g7 (q8 (F A3)) Gw
lemma iA:N ma ce 9:=X (q3 (H A3)) z7
lemma iB:O a8 ce 14 ce:=g6 g3 g7 (q8 (H A3)) iA
abbrev To:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ts:Z a8 h8 ey cu 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sn:(u0 cu 0 0 14 [] a8 (k0 a8 h8 [] Y)).all (fun s=>To.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sr:b6 a8 14:=Sp Ts g3 Sn (E iB (E hZ (E hY (E hX (E hW (E hV (E fO (E hU (E hO (E hJ (E hB (E gW (E gV (E cN (E gT (E gS (E gR (E gQ (E gM (E gL (E aV (E gK (E gJ (E gI (E gH (E gG (E gE (E cR (E gD (E gB (E gA (E fY (E fX (E fW (E eY (E fV (E fU (E fT (E fS (E fR (E fQ (E eC (E cP (E cV (E bT (E cJ (E bV (E cQ (E Zr a3)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev J2:List (Nat×Nat):=[(26,24),(25,29),(29,2),(28,3),(27,4),(26,1),(25,0),(24,5),(1,8),(4,9),(3,10),(0,7),(5,6),(2,11),(0,20),(3,21),(4,22),(5,19),(2,18),(1,23),(11,32),(10,33),(9,34),(8,31),(7,30),(6,35),(5,14),(4,15),(3,16),(2,13),(1,12),(0,17)]
abbrev x1:Nat:=15462172515
lemma Av:x1≠0/\x1≠a8:=by decide +kernel
lemma Rx:u4 (Bp.map (fun p=>(x1:ℕ).testBit (6*p.1.val+p.2.val)))=x1:=by decide +kernel
lemma Ta:k4 J2 a8=a8:=by decide +kernel
lemma Sm:k4 J2 x1=h8&&&a8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sl:(C7 a8).image (k4 J2)=C7 a8:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,R3 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(15462172515:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i4 a8 (C7 a8) (f3 v8 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Tt i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f3 v8 i=0
      . exact Or.inl hx0
      . by_cases hx1:f3 v8 i=a8
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Sw Br (Nat.le_of_not_lt h))
 have hfin:f3 (E2 C.gates v8) C.output=x1:=by
  rw [← Rx,f3,Tc,List.map_map]
  congr 1;unfold v8;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=D8 (nu2:=1) (Td x1 C.gates hF Av.1 Av.2 12 v8 (C7 a8) Br Vg hinv C.output hfin) hs (by rw [Qa];exact hN)
 have moved:=Z9 J2 a8 x1 14 1 (C7 a8) hb
 rw [Ta,Sm,Sl] at moved
 exact Sr moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Vv (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (15462172515:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124928__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def R4:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,4]⟩,⟨.and,[8,12]⟩,⟨.or,[1,6]⟩,⟨.or,[11,13]⟩,⟨.or,[2,15]⟩,⟨.or,[4,14]⟩,⟨.or,[10,17]⟩,⟨.or,[5,7]⟩,⟨.or,[17,19]⟩,⟨.and,[18,19]⟩,⟨.or,[15,20]⟩,⟨.and,[16,20]⟩,⟨.or,[21,23]⟩,⟨.not,[24]⟩,⟨.and,[22,25]⟩],26⟩
theorem Vm:PEqualNP.MetaComplexity.FanInTwo R4:=by
 intro g hg
 simp only [R4,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124928__k15_aux
open PEqualNP.Outside.V_meta_124928__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124928__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15462172515 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15462172515 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨R4, Vm, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Vv C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
