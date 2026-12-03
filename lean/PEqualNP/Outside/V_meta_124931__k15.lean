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
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT5-Lawine).
-/
namespace PEqualNP.Outside.V_meta_124931__k15_aux
noncomputable section
open Nat (beq_eq ble_eq)
lemma ac:(!true)=false:=rfl
lemma ad:(!false)=true:=rfl
lemma ae(b:Bool):(true&&b)=b:=Bool.true_and b
lemma af(b:Bool):(false&&b)=false:=Bool.false_and b
lemma ag(b:Bool):(true||b)=true:=Bool.true_or b
lemma ah(b:Bool):(false||b)=b:=Bool.false_or b
lemma ai(b:Bool):(b&&true)=b:=Bool.and_true b
lemma aj(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma ak(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma al(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma an(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma ao(b:Bool):(b&&false)=false:=Bool.and_false b
lemma ap{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=List.contains_iff_mem
lemma aq{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ar(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma au(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma aw{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma ax{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma ay{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma az{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma aF{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma aN{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bc{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bd{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(t:Finset α)(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma be{α:Type*}[DecidableEq α]{a:α}(s:Finset α){t:Finset α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bf{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma bg(a b c:ℕ):(a|||b)|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bh(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bi(b:Bool):(b||false)=b:=Bool.or_false b
lemma bj{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃a∈l,p a=true:=List.any_eq_true
lemma bk{α β γ:Type*}{f:β->γ}{g:α->β}:f∘g=fun x=>f (g x):=rfl
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j3:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j3 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j3 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j3 k (nu - 1) (insert z av))
def m2:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>m2 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,m2 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,m2 u (un - 1) (insert z av0) av)
def Ix (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q1 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop:=∃ A e:Finset α,Ix bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def i6:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q1 bop uop false s z s'/\i6 nu zs s') \/
   (0 < nu/\q1 bop uop true s z s'/\i6 (nu - 1) zs s')
variable {bop uop goal}
lemma D5 {k nu1 nu2:ℕ} {av:Finset α} (h:j3 bop uop goal k nu1 av) (e:nu1<=nu2) : j3 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma T3 {k n nu1 nu2:ℕ} {av:Finset α} (h:j3 bop uop goal k nu1 av) (f:k<=n) (e:nu1<=nu2):j3 bop uop goal n nu2 av:=by
 have h1:j3 bop uop goal k nu2 av:=D5 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
lemma G5 {k nu:ℕ} {av1 av2:Finset α} (h:j3 bop uop goal k nu av1) (e:av1 ⊆ av2) : j3 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,i,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨f,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
lemma Ak {u un:ℕ} {av0 av1 av2:Finset α} (h:m2 bop uop u un av0 av1) (e:av2 ⊆ av1):m2 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,a,ha,z,hz,ih tail⟩)
lemma Hu {u un m mn:ℕ} {av0 av:Finset α} (hr:m2 bop uop u un av0 av) (hb:j3 bop uop goal m mn av) : j3 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using D5 (G5 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
lemma He {u un:ℕ} {av0 av:Finset α} (h:m2 bop uop u un av0 av) : m2 bop uop (u+1) un av0 av:=Or.inl h
lemma Hg {u un:ℕ} {av0 av:Finset α} (h:m2 bop uop u un av0 av) {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) : m2 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,i,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨e,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨e,x,hx,w,hw,ih tail⟩)
lemma Hh {u un:ℕ} {av0 av:Finset α} (h:m2 bop uop u un av0 av) {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) : m2 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,e,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,e,w,hw,ih tail⟩)
  . have f:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [f] using ih tail⟩)
lemma Hc {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool} (hr:m2 bop uop u un av0 s) (hs:q1 bop uop isU s z s') : m2 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ bd _ (by simp);have hb:b ∈ s:=e ▸ bd _ (by simp);simpa using Ak (Hg hr ha hb j hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ bd _ (by simp);simpa using Ak (Hh hr ha hz) (Finset.insert_subset_insert z f)
lemma Hd {nu1 nu2:ℕ} {zs:List α} {s:Finset α} (h:i6 bop uop goal nu1 zs s) (i:nu1<=nu2) : i6 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',Or.inl ⟨f,ih e i⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Hs {k nu:ℕ} {av:Finset α} (h:j3 bop uop goal k nu av) : ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,i6 bop uop goal nu zs s:=by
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
      have i:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ e
      have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       Or.inl ⟨⟨{a,b},e,⟨a,b,o,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,Finset.insert_erase j] using l
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,Hd l (by omega)⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ e
      have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       Or.inr ⟨n,⟨{a},e,⟨a,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,Finset.insert_erase j] using l
lemma Gx {nu:ℕ} {zs:List α} {s:Finset α} (h:i6 bop uop goal nu zs s) : j3 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,b,m,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ bd _ (by simp),
     b,e ▸ bd _ (by simp),m,z,hz,G5 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,rfl,hz⟩;exact Or.inr (Or.inr ⟨l,a,e ▸ bd _ (by simp),z,hz,G5 hb i⟩)
lemma n3 {nu:ℕ} {zs:List α} {s:Finset α} (h:i6 bop uop goal nu zs s) : s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (be _ hm);have ht:=ih j;rw [bc i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [length_cons];omega
  . have i:z ∉ e:=fun hm=>f (be _ hm);have ht:=ih j;rw [bc i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,length_cons] at hu ⊢;omega
lemma aO (D:α->Prop) (hd:D goal) (j:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (i:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {zs:List α} {s:Finset α} (h:i6 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,e⟩ |
            ⟨_,⟨A,f,⟨a,rfl,hz⟩,_,rfl,rfl⟩,e⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases j a b w hz hD with ha | hb
      . exact ⟨a,bd _ (by simp),ha⟩
      . exact ⟨b,bd _ (by simp),hb⟩
    . exact ⟨w,be _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . exact ⟨a,bd _ (by simp),i a w hz hD⟩
    . exact ⟨w,be _ hw,hD⟩
lemma aP (D:α->Prop) (hd:D goal) (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {zs:List α} {s:Finset α} (h:i6 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i;rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,bd _ (by simp),ha⟩
      . exact ⟨b,bd _ (by simp),hb⟩
    . exact ⟨w,be _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
lemma Ap (D:α->Prop) (hd:D goal) (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {zs:List α} {s:Finset α} (h:i6 bop uop goal nu zs s) (hc:s.card=zs.length+1) : ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (be _ hm);have ht:=n3 j;rw [bc i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [bc i];simp only [length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard';rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,bd _ (by simp),ha⟩
      . exact ⟨b,bd _ (by simp),hb⟩
    . exact ⟨w,be _ hw,hD⟩
  . have i:z ∉ e:=fun hm=>f (be _ hm);have ht:=n3 j;rw [bc i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def L5 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop:=∃ A e:Finset ℕ,Ix bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ e/\s'=insert z e
def m5:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (L5 bop uop false ls s z s'/\m5 nu z zs s') \/
   (0 < nu/\L5 bop uop true ls s z s'/\m5 (nu - 1) z zs s')
variable {bop uop goal}
lemma m9 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:m5 bop uop goal nu ls zs s) : i6 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',Or.inr ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
lemma aU {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:m5 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) : m5 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,k,l,f,hs,rfl⟩,j⟩ | ⟨_,⟨A,e,k,_,f,hs,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ be _ hm);have ht:=n3 (m9 j);rw [bc i] at ht;rcases k with ⟨a,b,m,rfl,hz⟩;have hu:=Finset.card_union_le ({a,b}:Finset ℕ) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [bc i];rw [hs] at hc;simp only [length_cons] at hc;omega
    exact ⟨insert z e,Or.inl ⟨⟨{a,b},e,⟨a,b,m,rfl,hz⟩,l,f,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ be _ hm);have ht:=n3 (m9 j);rw [bc i] at ht;rcases k with ⟨a,rfl,_⟩;have hu:=Finset.card_union_le ({a}:Finset ℕ) e;rw [hs] at hc;simp only [Finset.card_singleton,length_cons] at hu hc;omega
lemma bS {isU1 isU2:Bool} {s0 s1 i3:Finset ℕ} {z1 z2:ℕ} (h1:q1 bop uop isU1 s0 z1 s1) (h2:q1 bop uop isU2 s1 z2 i3) (v:¬ L5 bop uop isU2 z1 s1 z2 i3) : (∃ s' ⊆ s0,q1 bop uop isU1 s' z1 i3) \/ (z2 < z1/\∃ sm,q1 bop uop isU2 s0 z2 sm/\q1 bop uop isU1 sm z1 i3):=by
 rcases h1 with ⟨A1,r1,t,k,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,j,hs1',u⟩;have z:z1≠z2:=fun he=>j (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,j,hs1',u⟩
 have i:z1 ∉ A2:=fun hm=>o (Or.inr (Or.inl hm))
 have z0:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>o (Or.inr (Or.inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _;exact (Finset.mem_union.mp hm).resolve_left i
 let Q:=r2.erase z1
 have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1 ∉ r1:=fun hm=>k (hs0 ▸ be _ hm)
 have e:r1=A2 ∪ Q:=by
  ext x
  have y:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [<- hs1,hs1',<- f]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [n,i,r]
  . simpa [az,hx] using y
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>j (hs1 ▸ Finset.mem_insert_of_mem hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw [hs0,e];exact Finset.union_subset_union_right Finset.subset_union_right
   . intro hm;exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm)
   . ext x;simp only [Finset.mem_union,az];constructor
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
def H1:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\H1 xs ys)
 | _,_=>False
lemma aT (pfx:List ℕ) {xs ys:List ℕ} (h:H1 xs ys) : H1 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma cF:∀ (t:ℕ) (P:List ℕ->Prop), (∃ xs,xs.length=t/\P xs) -> ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ H1 ys xs:=by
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
   | cons a tl=>exact ⟨a,tl,succ.inj f,hP⟩
  let a0:=Nat.find e
  have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,k,h⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [i],k,fun ys j m l=>?_⟩
  cases ys with
  | nil=>simp at j
  | cons b yt =>
   rcases l with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min e hlt ⟨yt,succ.inj j,m⟩
   . exact h yt (succ.inj j) m hlex'
def r5 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q1 bop uop false s0 z sm/\r5 bop uop un zs sm s) \/
   (0 < un/\q1 bop uop true s0 z sm/\r5 bop uop (un - 1) zs sm s)
lemma bH {u1 u2:ℕ} {p q:List ℕ} {s0 s1 i3:Finset ℕ} (h1:r5 bop uop u1 p s0 s1) (h2:r5 bop uop u2 q s1 i3) : r5 bop uop (u1+u2) (p++q) s0 i3:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma bT {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 i3:Finset ℕ} {z:ℕ} (h1:r5 bop uop un p s0 s1) (h2:q1 bop uop isU s1 z i3) : r5 bop uop (un+isU.toNat) (p++[z]) s0 i3:=by
 apply bH h1
 cases isU with
 | false=>exact ⟨i3,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i3,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma aG {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ} (h1:r5 bop uop u1 p s0 s1) (h2:i6 bop uop goal u2 q s1) : i6 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma aQ {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ} (j:s0 ⊆ av0) (h:r5 bop uop un p s0 s) : m2 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 i3:Finset ℕ),
   m2 bop uop u un0 av0 s1->r5 bop uop un1 p s1 i3 ->
   m2 bop uop (u+p.length) (un0+un1) av0 i3:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i3 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i3 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=Hc hr i;have res:=ih (u+1) un0 un1 sm i3 (by simpa using hr') f;simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Hc hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm i3 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma aI:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ), r5 bop uop un (L++[z1]) s_cur s -> ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ), u_prev+isU1.toNat=un/\r5 bop uop u_prev L s_cur s_prev/\q1 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr;simp only [List.nil_append] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨k,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr;rcases hr with ⟨sm,⟨j,e⟩ | ⟨k,j,e⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp un z1 sm s e;exact ⟨isU1,u_prev,s_prev,h,⟨sm,Or.inl ⟨j,f⟩⟩,i⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp (un - 1) z1 sm s e;exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,Or.inr ⟨Nat.zero_lt_succ _,j,by simpa using f⟩⟩,i⟩
lemma bF {i t:ℕ} {av0 s0:Finset ℕ} {f:List ℕ} (hs0:s0 ⊆ av0) (u:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i6 bop uop goal i zs s) (r:∀ ys,ys.length=t->(∃ s' ⊆ av0,i6 bop uop goal i ys s')->¬ H1 ys f) : ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ), un_pfx+nu_sfx<=i -> pfx++sfx=f -> f.length=t -> r5 bop uop un_pfx pfx s0 s -> i6 bop uop goal nu_sfx sfx s -> m5 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ zd;exact zd
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum h n p zd
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl<=nu_sfx ->
    q1 bop uop isU2 s z2 s_next ->
    i6 bop uop goal nu_tl sfx s_next ->
    L5 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    m5 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 k e
   have zf:L5 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
    cases zb:pfx.reverse with
    | nil =>
     have hp:pfx=[]:=List.reverse_eq_nil_iff.mp zb;subst hp;rcases k with ⟨A,zk,zq,hz,hs,hs'⟩;exact ⟨A,zk,zq,Or.inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:pfx=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zb;simpa using this
     have zi:pfx.getLastD 0=z1:=by rw [hp];simp
     rw [zi]
     by_contra zo
     obtain ⟨isU1,u_prev,s_prev,hu_eq,m,zl⟩ :=
      aI prev_rev.reverse un_pfx z1 s0 s (hp ▸ p)
     rcases bS zl k zo with ⟨s',hs'sub,j⟩ | ⟨zr,sm,y,x⟩
     . have ze:m2 bop uop prev_rev.reverse.length u_prev av0 s' :=
        Ak (aQ hs0 m) hs'sub
       have o:i6 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨j,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,j,by simpa using e⟩⟩
       have zj:j3 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Gx o
       have za:j3 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) i av0 :=
        D5 (Hu ze zj) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zm,zc⟩:=Hs za
       have zh:zs'.length < t:=by
        rw [<- h,hp] at n;simp only [length_append,length_cons,length_nil] at n;omega
       exact u zs' zh s_w zm zc
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have q:i6 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:i6 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨x,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,x,by simpa using e⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨y,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,y,by simpa using h1⟩⟩
       have z0:i6 bop uop goal i ys s0 :=
        Hd (aG m q) (by omega)
       have z:ys.length=t:=by
        rw [<- h,hp] at n;simp only [ys,length_append,length_cons,length_nil] at n ⊢;omega
       have zp:H1 ys f:=by
        have zt:f=prev_rev.reverse++(z1::z2::sfx):=by rw [<- h,hp];simp
        rw [zt];exact aT prev_rev.reverse (Or.inl zr)
       exact r ys z ⟨s0,hs0,z0⟩ zp
   have hreach':r5 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=bT p k;have heq':(pfx++[z2])++sfx=f:=by simpa [ax] using h
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have l:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' n hreach' e;rw [hlast'] at l;exact ⟨zf,l⟩
  rcases zd with ⟨s_next,⟨k,e⟩ | ⟨zn,k,e⟩⟩
  . obtain ⟨zg,v⟩:=mk_step false nu_sfx s_next (by simp) k e;exact ⟨s_next,Or.inl ⟨zg,v⟩⟩
  . obtain ⟨zg,v⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) k e;exact ⟨s_next,Or.inr ⟨zn,zg,v⟩⟩
lemma bX {k nu:ℕ} {av0:Finset ℕ} (h:j3 bop uop goal k nu av0) : ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,m5 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨n,r,s0,hs0,m⟩:=Hs h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i6 bop uop goal nu zs s :=
  ⟨n.length,n,rfl,s0,hs0,m⟩
 let t:=Nat.find l
 have p:t<=k:=le_trans (Nat.find_min' l ⟨n,rfl,s0,hs0,m⟩) r;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i6 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i6 bop uop goal nu zs s:=by
  intro zs u s hs o;exact Nat.find_min l u ⟨zs,rfl,s,hs,o⟩
 obtain ⟨zs,e,⟨s,hs,o⟩,i⟩ :=
  cF t (fun xs=>∃ s ⊆ av0,i6 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ p,s,hs,?_⟩;have q:=bF hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ o;simpa using q
end Por
section Lists
lemma dQ {β:Type} (L:List β) (f:β->Bool) (c:ℕ) (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma eA {β:Type} (L:List β) (f:β->Bool) (s c:ℕ) (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) : (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma q2N {β:Type} {L:List β} {f:β->Bool} {c:ℕ} (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 dQ L f c h1 h2
lemma A3 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ} (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) : (L.drop s).all f=true :=
 eA L f s c h1 h2
lemma Z {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
lemma dS {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma S5 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α} (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) : ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bf hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ir {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) : ∃ l0 l1 e,ws=l0++(a::(l1++(b::e)))\/ws=l0++(b::(l1++(a::e))):=by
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
lemma i0 (a b:ℕ):land a b=a&&&b:=rfl
lemma i2 (a b:ℕ):lor a b=a|||b:=rfl
lemma q5 (a b:ℕ):xor a b=a^^^b:=rfl
lemma e1 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma T7 (x l:ℕ):b7 x l=(x/64^l) % 64:=by
 unfold b7;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n7 (x:ℕ):b7 x 0=x % 64:=by rw [T7];simp
lemma n6 (x l:ℕ):b7 x (l+1)=b7 (x/64) l:=by
 rw [T7,T7,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma t9 (x y l:ℕ):b7 (x&&&y) l=b7 x l&&&b7 y l:=by
 unfold b7;apply aq;intro r;simp only [aj,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma n8 (x y l:ℕ):b7 (x|||y) l=b7 x l|||b7 y l:=by
 unfold b7;apply aq;intro r;simp only [aj,ak,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Al:∀ (L x y:ℕ),x < 64^L->y < 64^L -> (∀ l < L,b7 x l+b7 y l < 64) -> x+y < 64^L/\∀ l < L,b7 (x+y) l=b7 x l+b7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64+y % 64 < 64:=by simpa [n7] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,b7 (x/64) l+b7 (y/64) l < 64:=fun l hl=>by
   simpa [n6] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [n7,n7,n7,i]
    | succ l=>rw [n6,n6,n6,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma l6:∀ (L x y:ℕ),x < 64^L->y < 64^L -> (∀ l < L,b7 y l<=b7 x l) -> x - y < 64^L/\∀ l < L,b7 (x - y) l=b7 x l - b7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:y % 64<=x % 64:=by simpa [n7] using j 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b7 (y/64) l<=b7 (x/64) l:=fun l hl=>by
   simpa [n6] using j (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e
  have hge_div:y/64<=x/64:=by
   by_contra p
   have q:x/64 < y/64:=Nat.lt_of_not_le p
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b7 b l<=b7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha);have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb);have hhd:b % 64<=a % 64:=by simpa [n7] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n6] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have m:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n7,n7,n7,i]
  | succ l=>rw [n6,n6,n6,m];exact f l (Nat.lt_of_succ_lt_succ hl)
def f3:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f3 L
def k6 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k6 K rest
lemma t7:∀ (L x:ℕ),x < 64^L -> (x&&&f3 L=f3 L<->∀ l < L,32<=b7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [f3]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have f:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply aq;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [aj,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only [hr,decide_true,ae];rw [<- aj,h]
       . simp [hr]
     . apply aq;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [aj,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<- aj,h]
   . rintro ⟨hlo,hhi⟩
     apply aq;intro r
     by_cases hr:r < 6
     . have e:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw [aj,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only [hr,decide_true,ae] at h1;rw [aj];exact h1
     . have e:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw [aj,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw [hr',aj];exact h1
  rw [f];unfold f3;have hm:(32+64*f3 L) % 64=32:=by omega
  have hd:(32+64*f3 L)/64=f3 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n7];exact h0
    | succ l=>rw [n6];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [n7] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [n6] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma S8 (K:ℕ) (lanes:List (ℕ×ℕ)) (hK:K<=30) (i:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) : k6 K lanes < 64^lanes.length /\ ∀ l < lanes.length,b7 (k6 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [k6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold k6;refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [n7];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [n6];have h:((32+K - p.2)+64*k6 K e)/64=k6 K e:=by omega
     rw [h];simpa [List.getD_cons_succ] using f l (Nat.lt_of_succ_lt_succ hl)
lemma t6 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Bq {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma U0 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma cJ {x y:ℕ} (hx:x<=1) (hy:y<=1) : (x=0/\y=0->(x&&&y)=0/\x+y=0) /\ (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma bO {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) : ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma bW {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) : ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma cK {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) : ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma cR {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) : ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma r7 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m7:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m7 n
lemma Aw (L:ℕ):m7 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m7;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma K9 (L l:ℕ) (hl:l < L):b7 (m7 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m7
  cases l with
  | zero=>rw [n7];omega
  | succ l =>
   rw [n6];have e:(1+64*m7 L)/64=m7 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma aH (L:ℕ):f3 L=32*m7 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f3 m7;rw [ih];omega
lemma bQ (L:ℕ):shiftRight (f3 L) 5=m7 L:=by
 change (f3 L)>>>5=m7 L;rw [Nat.shiftRight_eq_div_pow,aH];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma M0 (x y l:ℕ):b7 (x^^^y) l=b7 x l^^^b7 y l:=by
 unfold b7;apply aq;intro r;simp only [aj,au,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Hz {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Hm:∀ (L x y:ℕ),x < 64^L->y < 64^L -> (∀ l < L,b7 x l=b7 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64=y % 64:=by simpa [n7] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n6] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma cS {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) : let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma dB {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) : let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Az (a b:ℕ):a<=a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply aq;intro r;simp only [Nat.testBit_div_two,ak]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply aq;intro r;simp only [Nat.testBit_div_two,aj,au,ak]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,ak,aj,au,ak]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have e:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) e)
  (lt_of_le_of_lt (le_max_right a b) e)
 omega
lemma Av (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aq;intro r;simp only [ak,aj]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact Az (a&&&b) a
lemma Hn (a b:ℕ):a&&&b<=b:=by
 rw [an];exact Av b a
end BitPacked
section MaskOps
def e5 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f4 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def j5 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma In (M a b:ℕ):e5 M a b=e5 M b a:=by
 simp [e5,an,bh,Finset.pair_comm]
lemma q9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aq;intro r;simp only [aj]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma t0 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aq;intro r;simp only [aj,ak]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma L6 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aq;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [aj,au] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma A6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aq;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [aj,ak] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Hi {M M':ℕ} (av:Finset ℕ) {a b z:ℕ} (ha:j5 M' av (a&&&M')) (hb:j5 M' av (b&&&M')) (hz:z ∈ e5 M a b) : j5 M' av (z&&&M') \/ (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e5 M' a' b'):=by
 simp only [e5,aF,az,aN] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [q9] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . simp [ha0] at h0
       . left;rw [ha1,an,q9];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | e
         . simp [hb0] at h0
         . left;rw [hb1,al,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [t0] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,bh,A6 (by rw [al,Nat.and_self])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [hb1,A6 (by rw [al,Nat.and_self])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Hj {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ} (ha:j5 M' av (a&&&M')) (hz:z ∈ f4 M a) : j5 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f4 M' a'):=by
 simp only [f4,aF,aN] at hz;rcases hz with ⟨rfl,_⟩;rw [L6 e];rcases ha with ha0 | ha1 | f
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def f6 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma t8 (M' w:ℕ):f6 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold f6;simp
lemma Gw {M M' target:ℕ} (za:M'&&&M=M') (ze:target&&&M'≠0) (zd:target&&&M'≠M') : ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ), i6 (e5 M) (f4 M) target nu zs s -> (∀ w ∈ s,j5 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>f6 M' w=true)).card<=zs.length /\
    j3 (e5 M') (f4 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z1 o;change s={target} at z1;subst z1
  have zg:f6 M' target=false:=by
   cases h:f6 M' target
   . rfl
   . rcases (t8 M' target).mp h with h0 | h1
     . exact absurd h0 ze
     . exact absurd h1 zd
  have zh:({target}:Finset ℕ).filter (fun w=>f6 M' w=true)=∅:=by
   ext x;simp only [aF,aN,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [zg]
  refine ⟨0,by simp [zh],?_⟩;rcases o target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ze
  . exact absurd h1 zd
  . exact hm
 | cons z zs ih =>
  intro nu s av z1 o
  rcases z1 with ⟨s',⟨⟨A,e,⟨a,b,hab,rfl,hz⟩,y,hs,rfl⟩,v⟩ |
            ⟨zf,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,v⟩⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ be _ hm)
    have f:∀ w ∈ e,j5 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ be _ hw)
    have r:a ∈ s:=hs ▸ bd _ (by simp);have z2:b ∈ s:=hs ▸ bd _ (by simp);have l:=o a r;have q:=o b z2
    have i:(s.filter (fun w=>f6 M' w=true)).card <=
      (e.filter (fun w=>f6 M' w=true)).card +
      (if f6 M' a=true then 1 else 0)+(if f6 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>f6 M' w=true))
      (e.filter (fun w=>f6 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>f6 M' w=true)).card <=
       (if f6 M' a=true then 1 else 0)+(if f6 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z e).filter (fun w=>f6 M' w=true)).card =
      (e.filter (fun w=>f6 M' w=true)).card+(if f6 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [bc (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    have t:f6 M' a=true->f6 M' b=true->f6 M' z=true:=by
     intro k n;rw [t8] at k n ⊢;simp only [e5,aF,az,aN] at hz;rcases hz.1 with rfl | rfl
     . rw [q9];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [t0];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:f6 M' a=true\/f6 M' b=true\/f6 M' z=true
    . have j:j5 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (t8 M' a).mp k with h0 | h1
         . simp only [e5,aF,az,aN] at hz;rcases hz.1 with rfl | rfl
           . rw [q9,h0];left;simp
           . rw [t0,h0,Nat.zero_or];exact q
         . simp only [e5,aF,az,aN] at hz;rcases hz.1 with rfl | rfl
           . rw [q9,h1,an,al,Nat.and_self];exact q
           . rw [t0,h1,bh,A6 (by rw [al,Nat.and_self])];right;left;rfl
       . rcases (t8 M' b).mp n with h0 | h1
         . simp only [e5,aF,az,aN] at hz;rcases hz.1 with rfl | rfl
           . rw [q9,h0];left;simp
           . rw [t0,h0,Nat.or_zero];exact l
         . simp only [e5,aF,az,aN] at hz;rcases hz.1 with rfl | rfl
           . rw [q9,h1,al,Nat.and_self];exact l
           . rw [t0,h1,A6 (by rw [al,Nat.and_self])];right;left;rfl
       . rcases (t8 M' z).mp z0 with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,j5 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z e) av v hinv';refine ⟨m',?_,hb'⟩;simp only [length_cons]
      cases k:f6 M' a <;> cases n:f6 M' b
      . simp only [k,n,false_eq_true,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,false_eq_true,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,false_eq_true,↓reduceIte] at i hcard_s';omega
      . have z0:=t k n;simp only [k,n,z0,↓reduceIte] at i hcard_s';omega
    . push Not at u
      obtain ⟨k,n,z0⟩:=u;have hfa':f6 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':f6 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':f6 M' z=false:=Bool.eq_false_iff.mpr z0;simp only [hfa',hfb',hfz',false_eq_true,↓reduceIte,Nat.add_zero] at i hcard_s';rcases Hi av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z e,j5 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) av v hinv';exact ⟨m',by simp only [length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z e,j5 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ be _ hm)
    have f:∀ w ∈ e,j5 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ be _ hw)
    have r:a ∈ s:=hs ▸ bd _ (by simp);have l:=o a r;have zc:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have p:f6 M' z=f6 M' a:=by
     rw [zc,Bool.eq_iff_iff,t8,t8,L6 za];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have i:(s.filter (fun w=>f6 M' w=true)).card <=
      (e.filter (fun w=>f6 M' w=true)).card+(if f6 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if f6 M' a=true then {a} else ∅)
      (e.filter (fun w=>f6 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z e).filter (fun w=>f6 M' w=true)).card =
      (e.filter (fun w=>f6 M' w=true)).card+(if f6 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,p]
     split_ifs with hf
     . rw [bc (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:f6 M' a=true
    . have j:j5 M' av (z&&&M'):=by
       rcases (t8 M' z).mp (p ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,j5 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [length_cons];omega,D5 hb' (by omega)⟩
    . rcases Hj za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,j5 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [length_cons];omega,D5 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z e,j5 M' (insert (z&&&M') av) (w&&&M'):=by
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
def w8:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*w8 l
lemma Bm (l:List Bool) (i:ℕ):(w8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [w8]
 | cons b l ih =>
  cases i with
  | zero=>simp only [w8,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only [w8];cases b
   . simp
   . simp;omega
lemma Sy (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ad,beq_iff_eq];apply aq;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ac,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def q7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def q6 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma mC (pairs:List (ℕ×ℕ)) (w:ℕ):q7 pairs w=w8 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q7 tl w))) (Nat.mul 2 (q7 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [Sy,ih,List.map_cons,w8];cases w.testBit pq.1 <;> simp
lemma mB (pairs:List (ℕ×ℕ)) (w:ℕ):q6 pairs w=w8 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q6 tl w))) (Nat.mul 2 (q6 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [Sy,ih,List.map_cons,w8];cases w.testBit pq.2 <;> simp
lemma Hx {α:Type} (l:List α) (f:α->Bool) (r:ℕ) : (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma r9 (pairs:List (ℕ×ℕ)) (w r:ℕ) : (q7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [mC,Bm,Hx]
lemma r8 (pairs:List (ℕ×ℕ)) (w r:ℕ) : (q6 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [mB,Bm,Hx]
lemma eJ (pairs:List (ℕ×ℕ)) (a b:ℕ):q7 pairs (a&&&b)=q7 pairs a&&&q7 pairs b:=by
 apply aq;intro r;rw [aj,r9,r9,r9]
 split_ifs <;> simp
lemma fC (pairs:List (ℕ×ℕ)) (a b:ℕ):q7 pairs (a|||b)=q7 pairs a|||q7 pairs b:=by
 apply aq;intro r;rw [ak,r9,r9,r9]
 split_ifs <;> simp
lemma eG (pairs:List (ℕ×ℕ)) (a b:ℕ):q6 pairs (a&&&b)=q6 pairs a&&&q6 pairs b:=by
 apply aq;intro r;rw [aj,r8,r8,r8]
 split_ifs <;> simp
lemma eR (pairs:List (ℕ×ℕ)) (a b:ℕ):q6 pairs (a|||b)=q6 pairs a|||q6 pairs b:=by
 apply aq;intro r;rw [ak,r8,r8,r8]
 split_ifs <;> simp
lemma eK {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) : q7 pairs (M^^^a)=(2^pairs.length - 1)^^^q7 pairs a:=by
 apply aq;intro r;rw [au,ar,r9,r9]
 by_cases hr:r < pairs.length
 . simp [hr,au,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma eH {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) : q6 pairs (M^^^a)=(2^pairs.length - 1)^^^q6 pairs a:=by
 apply aq;intro r;rw [au,ar,r8,r8]
 by_cases hr:r < pairs.length
 . simp [hr,au,hM _ (List.getElem_mem hr)]
 . simp [hr]
def M2 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def Bn (pq:ℕ×ℕ):Bool:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Bn (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Bn (p,q)).map fun q=>(p,q))
lemma Au (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) : pq ∈ t4 M target cells<->pq ∈ M2 M target cells:=by
 simp only [t4,M2,mem_append,List.mem_flatMap,mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Bn (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Be (M target:ℕ) (cells:List ℕ) : ∀ pq ∈ t4 M target cells, M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [Au] at e;simp only [M2,List.mem_flatMap,mem_map,List.mem_filter,and_eq_true,Bool.not_eq_true'] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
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
structure h7 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
inductive m8 where
 | nil:m8
 | cons:J->ℕ->m8->m8
inductive e4 where
 | nil:e4
 | cons:J->ℕ->ℕ->e4->e4
inductive d8 where
 | nil:d8
 | cons:J->Bool->ℕ->d8->d8
section FastEval
def f2 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def Gr {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma c9 (n:ℕ) (f:ℕ->Bool):f2 n f=f n:=rfl
lemma H5 {α:Type} (n:ℕ) (f:ℕ->α):Gr n f=f n:=rfl
lemma d9 (x y:Bool):Bool.rec y true x=(x||y):=by cases x <;> rfl
lemma o2 (x y:Bool):(if x=true then true else y)=(x||y):=by cases x <;> rfl
lemma g0 {c t:Bool} (h:Bool.rec false t c=true) : c=true/\t=true:=by cases c <;> simp_all
lemma g3 {c t:Bool} (hc:c=true) (ht:t=true) : Bool.rec false t c=true:=by rw [hc];exact ht
def i1 (ls a b s:ℕ):Bool:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def B6 (ls a s:ℕ):Bool:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma eL (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i1 ls a b s=true:=by
 unfold i1;simp only [e1];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [beq_eq]
 . subst h;simp [beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs <;> simp_all
lemma dV (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):B6 ls a s=true:=by
 unfold B6;simp only [e1];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs <;> simp_all
lemma n4 (ls a b s:ℕ):i1 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i1;simp only [e1]
 by_cases h0:beq ls 0=true
 . simp [h0,beq_eq.mp h0]
 . simp only [h0,false_eq_true,↓reduceIte];have h0':ls≠0:=fun he=>h0 (beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp [ha,beq_eq.mp ha]
   . simp only [ha,false_eq_true,↓reduceIte];have ha':a≠ls:=fun he=>ha (beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp [hb,beq_eq.mp hb]
     . simp only [hb,false_eq_true,↓reduceIte];have hb':b≠ls:=fun he=>hb (beq_eq.mpr he)
       cases e:ble s ls
       . have f:ls < s:=by
          by_contra hge
          have:ble s ls=true:=ble_eq.mpr (by omega);rw [this] at e;cases e
         simp [h0',ha',hb',f]
       . have hle:s<=ls:=ble_eq.mp e;simp [h0',ha',hb',show ¬ ls < s by omega]
def e6 (d:Bool) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def d4 (d:Bool) (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e6 d w) ih) ws
lemma B1 (d:Bool):d4 d []=0:=rfl
lemma n0 (d:Bool) (w:J) (ws:List J):d4 d (w::ws)=(e6 d w)|||d4 d ws:=rfl
lemma A7 (d:Bool) (l1 l2:List J):d4 d (l1++l2)=d4 d l1|||d4 d l2:=by
 induction l1 with
 | nil=>simp [B1]
 | cons x xs ih=>simp [n0,ih,bg]
lemma Bb (d:Bool) (l:List J):d4 d l.reverse=d4 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [ay,A7,ih,n0,n0,B1,Nat.or_zero,bh]
lemma l7 (d:Bool) (ws:List J) (r:ℕ) :
  (d4 d ws).testBit r=ws.any (fun w=>(e6 d w).testBit r):=by
 induction ws with
 | nil=>simp [B1]
 | cons w ws ih=>simp [n0,ih]
def a7 (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a9 (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def H4 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let e:=H4 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i3::_=>lor (e6 d w2) i3::e
  | _,[]=>[0]
lemma dF (d:Bool):∀ ws:List J,
  H4 d ws=match ws with | []=>[] | _::tl=>d4 d tl::H4 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold H4
   simp only [ih];rfl
lemma m1 (ws:List J):a7 ws=d4 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a7 ws)=lor w.s0 (d4 false ws);rw [ih]
lemma l4 (ws:List J):a9 ws=d4 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a9 ws)=lor w.s1 (d4 true ws);rw [ih]
def q4:List J->m8
 | []=>.nil
 | w::tl=>.cons w (a7 tl) (q4 tl)
def e7:List J->e4
 | []=>.nil
 | w::tl=>.cons w (a9 tl) (a7 tl) (e7 tl)
def H0 (l:m8):List J:=m8.rec (motive:=fun _=>List J) [] (fun w _ _ ih=>w::ih) l
def i9 (l:e4):List J:=e4.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
lemma At (ws:List J):H0 (q4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::H0 (q4 tl)=w::tl;rw [ih]
lemma k8 (ws:List J):i9 (e7 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::i9 (e7 tl)=w::tl;rw [ih]
def Bv (ws:List J) (k:ℕ->e4->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->e4->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e f tl=>let i:=lor w.s0 e;let h:=lor w.s1 f;k i h (.cons w f e tl)) ws (fun e _ l2=>k e l2)
lemma Iq (ws:List J) (k:ℕ->e4->Bool) : Bv ws k=k (a7 ws) (e7 ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->e4->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->e4->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun e f tl =>
      let i:=lor w.s0 e;
      let h:=lor w.s1 f;
       k i h (.cons w f e tl))
    l k2=k2 (a7 l) (a9 l) (e7 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [c9];rfl
 exact go ws (fun e _ l2=>k e l2)
def f7 (pz e:ℕ):List J->d8
 | []=>.nil
 | w::tl=>.cons w (beq (land (sub pz w.c) e) e) (a9 tl) (f7 pz e tl)
def n1 (l:d8):List J:=d8.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
lemma n5 (pz e:ℕ) (ws:List J):n1 (f7 pz e ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::n1 (f7 pz e tl)=w::tl;rw [ih]
def Iw (pz j:ℕ) (ws:List J) (k:ℕ->d8->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->d8->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun f e tl=>let i:=lor w.s0 f;let h:=lor w.s1 e;Bool.rec (k i h (.cons w false e tl)) (k i h (.cons w true e tl)) (beq (land (sub pz w.c) j) j)) ws (fun f _ l1k=>k f l1k)
lemma Im (pz e:ℕ) (ws:List J) (k:ℕ->d8->Bool) : Iw pz e ws k=k (a7 ws) (f7 pz e ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->d8->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d8->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun i f tl =>
      let m:=lor w.s0 i;
      let j:=lor w.s1 f;
      Bool.rec
       (k m j (.cons w false f tl))
       (k m j (.cons w true f tl))
       (beq (land (sub pz w.c) e) e))
    l k2=k2 (a7 l) (a9 l) (f7 pz e l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih]
   cases h:beq (land (sub pz w.c) e) e <;> simp only [f7,a7,a9,h]
 exact go ws (fun i _ l1k=>k i l1k)
def U4 (ws:List J) (k:ℕ->m8->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->m8->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun e tl=>let ns:=lor w.s0 e;k ns (.cons w e tl))
  ws k
lemma U1 (ws:List J):∀ k,U4 ws k=k (a7 ws) (q4 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change U4 tl _=_;rw [ih];simp only [c9];rfl
def f9:List J->ℕ
 | []=>0
 | w::tl=>w.s1|||f9 tl
def g5:List J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f9 tl)|||g5 tl
lemma T4 (l1 l2:List J):f9 (l1++l2)=f9 l1|||f9 l2:=by
 induction l1 with
 | nil=>simp [f9]
 | cons w tl ih=>simp [f9,ih,bg]
lemma Bk (l1 l2:List J):g5 (l1++l2)=(f9 l1&&&f9 l2)|||g5 l1|||g5 l2:=by
 induction l1 with
 | nil=>simp [f9,g5]
 | cons w tl ih =>
  simp only [List.cons_append,g5,f9,T4,ih];apply aq;intro r;simp only [ak,aj]
  cases w.s1.testBit r <;> cases (f9 tl).testBit r <;> cases (f9 l2).testBit r <;> cases (g5 tl).testBit r <;> cases (g5 l2).testBit r <;> rfl
lemma Bg (l:List J):f9 l.reverse=f9 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [ay,T4,ih];simp [f9,bh]
lemma If (l:List J):g5 l.reverse=g5 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [ay,Bk,Bg,ih];simp only [f9,g5,Nat.or_zero,Nat.and_zero];rw [an,bh]
lemma Ig (ws:List J) (r:ℕ) :
  (f9 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f9]
 | cons w tl ih=>simp [f9,ih]
lemma S6 (ws:List J) (r:ℕ) : (g5 ws).testBit r=false -> ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [g5,ak,aj,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases mem_cons.mp f with rfl | hw1' <;> rcases mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f9 tl).testBit r=true:=by
     rw [Ig,bj];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f9 tl).testBit r=true:=by
     rw [Ig,bj];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def x0 (ws:List J) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma D6 (ws:List J):∀ s d k, x0 ws s d k=k (s|||f9 ws) (d|||(s&&&f9 ws)|||g5 ws):=by
 induction ws with
 | nil=>intro s d k;simp [x0,f9,g5]
 | cons w tl ih =>
  intro s d k;change x0 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f9,i2,bg]
  . simp only [f9,g5,i2,i0];apply aq;intro r;simp only [ak,aj]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f9 tl).testBit r <;> cases (g5 tl).testBit r <;> rfl
def Io (ws:e4) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=e4.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma cU (ws:e4):∀ s d k,Io ws s d k=x0 (i9 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def H3 (e:ℕ) (w:J):Bool:=beq (land e w.s0) 0||beq (land e w.a0) 0
def y7 (e:ℕ) (w:J):ℕ:=if beq (land e w.s0) 0 then (if beq (land e w.a0) 0 then w.s1 else w.a0) else w.s0
def n2 (e:ℕ):List J->ℕ
 | []=>0
 | w::tl=>y7 e w|||n2 e tl
lemma Ax (e:ℕ) (l1 l2:List J) : n2 e (l1++l2)=n2 e l1|||n2 e l2:=by
 induction l1 with
 | nil=>simp [n2]
 | cons w tl ih=>simp [n2,ih,bg]
lemma Hr (e:ℕ) (l:List J):n2 e l.reverse=n2 e l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [ay,Ax,ih];simp [n2,bh]
lemma bZ (e:ℕ) (ws:List J) (r:ℕ) :
  (n2 e ws).testBit r=ws.any (fun w=>(y7 e w).testBit r):=by
 induction ws with
 | nil=>simp [n2]
 | cons w tl ih=>simp [n2,ih]
def n9 (e:ℕ) (ws:List J) (cov:ℕ) (k:ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->Bool) k (fun w _ ih cov=>Bool.rec (Bool.rec false (ih (lor cov w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws cov
lemma Bi (e:ℕ) (ws:List J):∀ cov k, n9 e ws cov k=(ws.all (H3 e)&&k (cov|||n2 e ws)):=by
 induction ws with
 | nil=>intro cov k;simp [n9,n2]
 | cons w tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (n9 e tl (lor cov w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (n9 e tl (lor cov w.a0) k) (n9 e tl (lor cov w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [e1,ih,all_cons,H3,y7,n2,i2,bg]
  cases beq (land e w.s0) 0 <;> cases beq (land e w.a0) 0 <;> simp
def M6 (e:ℕ) (ws:e4) (cov:ℕ) (k:ℕ->Bool):Bool:=e4.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih cov=>Bool.rec (Bool.rec false (ih (lor cov w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws cov
lemma cT (e:ℕ) (ws:e4):∀ cov k,M6 e ws cov k=n9 e (i9 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (M6 e tl (lor cov w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (M6 e tl (lor cov w.a0) k) (M6 e tl (lor cov w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
def q3 (m60:ℕ) (ws:List J):Bool:=x0 ws 0 0 fun _ d=>let e:=xor m60 d;n9 e ws 0 fun cov=>beq cov m60
lemma Bj (m60:ℕ) (ws:List J) : q3 m60 ws=(ws.all (H3 (m60^^^g5 ws))&&beq (n2 (m60^^^g5 ws) ws) m60):=by
 unfold q3;rw [D6,Bi];simp [q5]
def T1 (m60 j i h:ℕ) (k l:List J) (f:e4):Bool :=
 x0 k i 0 fun s1 d1 =>
 x0 l s1 d1 fun i3 d2 =>
 Io f i3 d2 fun _ d3 =>
  let e:=xor m60 d3;
   let go (m:ℕ):Bool :=
    n9 e k m fun c1 =>
    n9 e l c1 fun c2 =>
    M6 e f c2 fun c3=>beq c3 m60
   Bool.rec
    (Bool.rec false (go j) (beq (land e h) 0))
    (Bool.rec (go h) (go i) (beq (land e h) 0))
    (beq (land e j) 0)
def B7 (m60 e f h ks0 ka0:ℕ):Bool:=let o0:=lor e f;Bool.rec (Bool.rec (let o1:=lor e h;Bool.rec (beq (lor o1 ka0) m60) true (beq (lor o1 ks0) m60)) true (beq (lor o0 ka0) m60)) true (beq (lor o0 ks0) m60)
def g9 (f h e:List J):List J:=f.reverse++(h.reverse++e)
lemma S7 (m60:ℕ) (nw:J) (f h:List J) (e:e4) : T1 m60 nw.s0 nw.s1 nw.a0 f h e = q3 m60 (nw::g9 f h (i9 e)):=by
 unfold T1;rw [D6,D6,cU,D6,Bj]
 have j :
   ((((0|||(nw.s1&&&f9 f)|||g5 f) |||
    ((nw.s1|||f9 f)&&&f9 h)|||g5 h) |||
    (((nw.s1|||f9 f)|||f9 h)&&&f9 (i9 e))|||g5 (i9 e))) =
   g5 (nw::g9 f h (i9 e)):=by
  simp only [g9,g5,f9,Bk,T4,If,Bg,i0,i2];apply aq;intro r;simp only [ak,aj,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f9 f).testBit r <;> cases (g5 f).testBit r <;>
  cases (f9 h).testBit r <;> cases (g5 h).testBit r <;>
  cases (f9 (i9 e)).testBit r <;> cases (g5 (i9 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^g5 (nw::g9 f h (i9 e)) from congrArg (m60^^^·) j]
 set i:=m60^^^g5 (nw::g9 f h (i9 e))
 simp only [e1,cT,Bi,g9,all_cons,all_append,all_reverse,
  H3,y7,n2,Ax,Hr,i2,bg,Bool.and_assoc]
 cases beq (land i nw.s0) 0 <;> cases beq (land i nw.a0) 0 <;>
 simp [bg]
def Ij (ws:d8) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=d8.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma cM (ws:d8):∀ s d k,Ij ws s d k=x0 (n1 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def D8 (e:ℕ) (ws:d8) (cov:ℕ) (k:ℕ->Bool):Bool:=d8.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih cov=>Bool.rec (Bool.rec false (ih (lor cov w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws cov
lemma cL (e:ℕ) (ws:d8):∀ cov k,D8 e ws cov k=n9 e (n1 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (D8 e tl (lor cov w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (D8 e tl (lor cov w.a0) k) (D8 e tl (lor cov w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
def S3 (m60 n l m:ℕ) (f:J) (j k:List J) (h:d8):Bool :=
 x0 j (lor l f.s1) (land l f.s1) fun s1 d1 =>
 x0 k s1 d1 fun i3 d2 =>
 Ij h i3 d2 fun _ d3 =>
 let e:=xor m60 d3;
  let go (i:ℕ):Bool :=
   Bool.rec
    (Bool.rec false
     (n9 e j (lor i f.s0) fun c1 =>
      n9 e k c1 fun c2 =>
      D8 e h c2 fun c3=>beq c3 m60)
     (beq (land e f.a0) 0))
    (Bool.rec
     (n9 e j (lor i f.a0) fun c1 =>
      n9 e k c1 fun c2 =>
      D8 e h c2 fun c3=>beq c3 m60)
     (n9 e j (lor i f.s1) fun c1 =>
      n9 e k c1 fun c2 =>
      D8 e h c2 fun c3=>beq c3 m60)
     (beq (land e f.a0) 0))
    (beq (land e f.s0) 0)
  Bool.rec
   (Bool.rec false (go n) (beq (land e m) 0))
   (Bool.rec (go m) (go l) (beq (land e m) 0))
   (beq (land e n) 0)
lemma A4 (m60:ℕ) (nw e:J) (h i:List J) (f:d8) : S3 m60 nw.s0 nw.s1 nw.a0 e h i f = q3 m60 (nw::e::g9 h i (n1 f)):=by
 unfold S3;rw [D6,D6,cM,D6,Bj]
 have k :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f9 h)|||g5 h) |||
    ((lor nw.s1 e.s1|||f9 h)&&&f9 i)|||g5 i) |||
    (((lor nw.s1 e.s1|||f9 h)|||f9 i)&&&f9 (n1 f))|||g5 (n1 f))) =
   g5 (nw::e::g9 h i (n1 f)):=by
  simp only [g9,g5,f9,Bk,T4,If,Bg,i0,i2];apply aq;intro r;simp only [ak,aj]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f9 h).testBit r <;>
  cases (g5 h).testBit r <;> cases (f9 i).testBit r <;> cases (g5 i).testBit r <;>
  cases (f9 (n1 f)).testBit r <;> cases (g5 (n1 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^g5 (nw::e::g9 h i (n1 f)) from congrArg (m60^^^·) k]
 set j:=m60^^^g5 (nw::e::g9 h i (n1 f))
 simp only [e1,cL,Bi,g9,all_cons,all_append,all_reverse,
  H3,y7,n2,Ax,Hr,i2,bg,Bool.and_assoc]
 cases beq (land j nw.s0) 0 <;> cases beq (land j nw.a0) 0 <;>
 cases beq (land j e.s0) 0 <;> cases beq (land j e.a0) 0 <;>
 simp [bg]
def E2 (z:ℕ) (ws:List J):Bool:=List.rec (motive:=fun _=>Bool) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma fD (z:ℕ) (ws:List J):E2 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (E2 z xs) true (beq z x.tt)=_;rw [e1,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def t1 (e z:ℕ) (ws:List J):Bool:=Bool.rec (Bool.rec (Bool.rec true false (E2 z ws)) false (beq z e)) false (beq z 0)
def l8 (z:ℕ) (ws:List J):Bool:=Bool.rec (Bool.rec true false (E2 z ws)) false (beq z 0)
def l9 (e z:ℕ) (ws:List J):Bool:=Bool.rec (Bool.rec true false (E2 z ws)) false (beq z e)
lemma Hy {e z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map J.tt) : t1 e z ws=true:=by
 unfold t1;simp only [e1,fD]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,false_eq_true,↓reduceIte]
lemma aR {e z:ℕ} {ws:List J} (h:t1 e z ws=true) : l8 z ws=true:=by
 unfold t1 at h;unfold l8;simp only [e1] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:E2 z ws <;> simp_all
lemma bA {e z:ℕ} {ws:List J} (h:t1 e z ws=true) : l9 e z ws=true:=by
 unfold t1 at h;unfold l9;simp only [e1] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:E2 z ws <;> simp_all
def f0 (xs acc:List J) (k:List J->Bool):Bool:=List.rec (motive:=fun _=>List J->Bool) (fun acc=>k acc) (fun x _ ih acc=>ih (x::acc)) xs acc
lemma k3 (xs:List J):∀ acc k,f0 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change f0 xs (x::acc) k=_;rw [ih];simp
def u5 (target:ℕ) (ws:List J):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
lemma Ik (target:ℕ) (ws:List J):u5 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [u5];rfl
  | cons _ _=>simp [u5]
def u6 (nb:Bool) (target e:ℕ) (ws:List J):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (Bool.rec (beq (lor a.tt b.tt) target) true (beq (land a.tt b.tt) target)) (fun _ _ _=>false) t2) t) ws
def y8 (nb:Bool) (f target e:ℕ) (ws:List J):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) target) true (beq (land a.tt nbw) target)) true (beq (lor na b.tt) target)) true (beq (land na b.tt) target)) true (beq aob e)) true (beq ab e)) nb) true (beq aob target)) true (beq ab target)) true (beq b.tt target)) true (beq a.tt target)) (fun c t3 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) target) true (beq (lor (land b.tt c.tt) a.tt) target)) true (beq (land (lor a.tt c.tt) b.tt) target)) true (beq (lor (land a.tt c.tt) b.tt) target)) true (beq (land aob c.tt) target)) true (beq (lor ab c.tt) target)) true (beq (lor aob c.tt) target)) true (beq (land ab c.tt) target)) true (beq c.tt target)) true (beq b.tt target)) true (beq a.tt target)) (fun _ _ _=>false) t3) t2) t) ws
def g6 (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma w4 (ws:List J):g6 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g6 _+1=_+1;rw [ih]
def i7 (e tt i j h f l:ℕ) (a b:J) (k:J->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def i8 (e tt i j h f l:ℕ) (a b:J) (k:J->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def Br (m m60 e ls pz:ℕ) (f:Bool) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (n l:List J):Bool :=
 let tt:=xor m a.tt;
 Bool.rec false
  (let i:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let h:=lor (lor (a7 n) (a7 l)) a.a0;
      Nat.rec (motive:=fun _=>Bool) false (fun tt _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun o _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun p _ =>
       f0 n l fun r =>
        let nw:J:=⟨tt,o,p,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        Bool.rec (Bool.rec false
          (let k:=sub i a.c;
           Bool.rec false
            (Bool.rec false
             (Nat.rec (motive:=fun _=>Bool) false (fun k _=>j tt k (nw::a::r)) (add k 1))
             (beq (lor h a.s0) m60))
            (beq (land k e) e))
          f) true
         (Bool.rec false
          (Nat.rec (motive:=fun _=>Bool) false (fun i _=>j tt i (nw::r)) (add i 1))
          (beq h m60)))
       (add (xor m60 a.hi) 1)) (add (xor m60 a.lo) 1)) (add tt 1))
     (t1 m tt ws))
    (beq (land i e) e))
  (B6 ls a.tt tt)
def E0 (l m60 j f ls pz:ℕ) (e:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J):List J->List J->Bool:=fun m h=>List.rec (motive:=fun _=>List J->Bool) (fun _=>false) (fun a k ih h=>Bool.rec (ih (a::h)) true (Bool.rec false (Br l m60 j ls pz e i ws a h k) (beq (lor f a.s1) m60))) m h
def L3 (m60 f e pz:ℕ) (p:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (t n:ℕ) (s u:List J) (o:m8) (tt:ℕ):Bool:=let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let k:=land a.lo b.lo;let l:=land a.hi b.hi;let i:=xor k l;let j:=land k i;Bool.rec false (Bool.rec false (let q:=xor i j;i7 e tt k l j i q a b fun nw=>f0 u (H0 o) fun m=>f0 s m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>p nw.tt h (nw::r)) (add h 1)) (l8 tt ws)) (beq (lor (lor t n) j) m60)) (beq (land h f) f)
def L8 (q m60 f e pz:ℕ) (p:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (u n:ℕ) (t v:List J) (o:m8) (tt:ℕ):Bool:=let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let k:=lor a.lo b.lo;let l:=lor a.hi b.hi;let i:=xor k l;let j:=land k i;Bool.rec false (Bool.rec false (let s:=xor i j;i8 e tt k l j i s a b fun nw=>f0 v (H0 o) fun m=>f0 t m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>p nw.tt h (nw::r)) (add h 1)) (l9 q tt ws)) (beq (lor (lor u n) j) m60)) (beq (land h f) f)
def L9 (p m60 i e ls pz:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (q:m8) (h:List J) (f:ℕ):Bool :=
 m8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ o ih h f =>
   Bool.rec (ih (a::h) (lor f a.s0)) true (m8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b j k ih2 n m =>
      Bool.rec (Bool.rec (ih2 (b::n) (lor m b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (L8 p m60 i e pz l ws a b m j h n k tt) (i1 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (L3 m60 i e pz l ws a b m j h n k tt) (i1 ls a.tt b.tt tt)))
     o [] f))
  q h f
def G8 (z2 m60 e f n sz pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (v:Bool) (a b:J) (za z:ℕ) (z0 z1:List J) (u:m8) (tt l q x:ℕ):Bool :=
 let o:=xor q x;
 let p:=land q o;
 let h:=lor (lor za z) p;
  let mkC (k:J->List J->Bool):Bool :=
   Bool.rec false
    (let y:=xor o p;
     Bool.rec
      (i7 f tt q x p o y a b fun nw =>
       f0 z1 (H0 u) fun m=>f0 z0 m fun r=>k nw r)
      (i8 f tt q x p o y a b fun nw =>
       f0 z1 (H0 u) fun m=>f0 z0 m fun r=>k nw r)
      v)
    (Bool.rec (l8 tt ws) (l9 z2 tt ws) v)
  Bool.rec (Bool.rec (Bool.rec (Bool.rec false
    (let i:=sub (sub l a.c) b.c;
     Bool.rec false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>j nw.tt i (nw::a::b::r)) (add i 1)) (beq (land i e) e))
    (ble (succ sz) n)) true (Bool.rec false
    (let s:=sub l b.c;
     Bool.rec false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun s _=>j nw.tt s (nw::b::r)) (add s 1)) (beq (land s e) e))
    (beq (lor h b.s0) m60))) true (Bool.rec false
    (let t:=sub l a.c;
     Bool.rec false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun t _=>j nw.tt t (nw::a::r)) (add t 1)) (beq (land t e) e))
    (beq (lor h a.s0) m60))) true (Bool.rec false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>j nw.tt l (nw::r)) (add l 1)) (beq h m60))
def T5 (o m60 e f h sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (u:m8) (k:List J) (i:ℕ):Bool:=m8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a _ t ih k i=>Bool.rec (ih (a::k) (lor i a.s0)) true (m8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun b l m ih2 s r=>Bool.rec (Bool.rec (ih2 (b::s) (lor r b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let j:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let p:=lor a.lo b.lo;let q:=lor a.hi b.hi;G8 o m60 e f h sz pz n ws true a b r l k s m tt j p q) (beq (land j e) e)) (i1 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let j:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let p:=land a.lo b.lo;let q:=land a.hi b.hi;G8 o m60 e f h sz pz n ws false a b r l k s m tt j p q) (beq (land j e) e)) (i1 ls a.tt b.tt tt))) t [] i)) u k i
def B2 (ls:ℕ)
  (p q:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e4->ℕ->Bool)
  (l2:e4):Bool :=
 let s (a:J) (h:List J) (r:e4) (e f:ℕ):Bool :=
  e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    Bool.rec (Bool.rec (ih (b::n) (lor l b.s1) (lor m b.s0)) true (q a b l i m j h n k (lor a.tt b.tt))) true (p a b l i m j h n k (land a.tt b.tt)))
   r [] e f
 let x (a:J) (h:List J) (r:e4) (e f:ℕ):Bool :=
  e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    Bool.rec (ih (b::n) (lor l b.s1) (lor m b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (q a b l i m j h n k tt) false (ble tt ls))
      (Bool.rec (q a b l i m j h n k (lor a.tt b.tt)) true (p a b l i m j h n k (land a.tt b.tt)))
      (beq b.tt ls)))
   r [] e f
 let y (a:J) (h:List J) (r:e4) (e f:ℕ):Bool :=
  e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    Bool.rec (Bool.rec (ih (b::n) (lor l b.s1) (lor m b.s0)) true (q a b l i m j h n k (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (p a b l i m j h n k tt) false (ble tt ls))
       false (ble b.tt ls))
      (p a b l i m j h n k (land a.tt b.tt))
      (beq b.tt ls)))
   r [] e f
 let u (a:J) (h:List J) (r:e4) (e f:ℕ):Bool :=
  e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    Bool.rec (ih (b::n) (lor l b.s1) (lor m b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (q a b l i m j h n k tt) false (ble tt ls)))
   r [] e f
 let v (a:J) (h:List J) (r:e4) (e f:ℕ):Bool :=
  e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    Bool.rec (Bool.rec (ih (b::n) (lor l b.s1) (lor m b.s0)) true (q a b l i m j h n k (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (p a b l i m j h n k tt) false (ble tt ls))
      false (ble b.tt ls)))
   r [] e f
 Bool.rec
  (e4.rec (motive:=fun _=>Bool) false
   (fun a _ _ o _ =>
    Bool.rec
     (e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ o ih h e f =>
       Bool.rec (ih (a::h) (lor e a.s1) (lor f a.s0)) true (Bool.rec
         (Bool.rec
          (y a h o e f) (x a h o e f) (ble a.tt ls))
         (s a h o e f)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ t ih h e f =>
        Bool.rec (ih (a2::h) (lor e a2.s1) (lor f a2.s0)) true (Bool.rec
          (v a2 h t e f) (u a2 h t e f) (ble a2.tt ls)))
       o [a] a.s1 a.s0) true (s a [] o 0 0))
     (beq a.tt ls))
   l2)
  (e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ o ih h e f =>
    Bool.rec (ih (a::h) (lor e a.s1) (lor f a.s0)) true (s a h o e f))
   l2 [] 0 0)
  (beq ls 0)
def M3 (ls:ℕ)
  (m n:J->Bool->J->Bool->ℕ->ℕ->List J->List J->d8->ℕ->Bool)
  (l1:d8):Bool :=
 let p (a:J) (ka:Bool) (f:List J) (o:d8) (e:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    Bool.rec (Bool.rec (ih (b::k) (lor j b.s1)) true (n a ka b kb j h f k i (lor a.tt b.tt))) true (m a ka b kb j h f k i (land a.tt b.tt)))
   o [] e
 let t (a:J) (ka:Bool) (f:List J) (o:d8) (e:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    Bool.rec (ih (b::k) (lor j b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (n a ka b kb j h f k i tt) false (ble tt ls))
      (Bool.rec (n a ka b kb j h f k i (lor a.tt b.tt)) true (m a ka b kb j h f k i (land a.tt b.tt)))
      (beq b.tt ls)))
   o [] e
 let u (a:J) (ka:Bool) (f:List J) (o:d8) (e:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    Bool.rec (Bool.rec (ih (b::k) (lor j b.s1)) true (n a ka b kb j h f k i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (m a ka b kb j h f k i tt) false (ble tt ls))
       false (ble b.tt ls))
      (m a ka b kb j h f k i (land a.tt b.tt))
      (beq b.tt ls)))
   o [] e
 let r (a:J) (ka:Bool) (f:List J) (o:d8) (e:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    Bool.rec (ih (b::k) (lor j b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (n a ka b kb j h f k i tt) false (ble tt ls)))
   o [] e
 let s (a:J) (ka:Bool) (f:List J) (o:d8) (e:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    Bool.rec (Bool.rec (ih (b::k) (lor j b.s1)) true (n a ka b kb j h f k i (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (m a ka b kb j h f k i tt) false (ble tt ls))
      false (ble b.tt ls)))
   o [] e
 Bool.rec
  (d8.rec (motive:=fun _=>Bool) false
   (fun a ka _ l _ =>
    Bool.rec
     (d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ l ih f e =>
       Bool.rec (ih (a::f) (lor e a.s1)) true (Bool.rec
         (Bool.rec
          (u a ka f l e) (t a ka f l e) (ble a.tt ls))
         (p a ka f l e)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ q ih f e =>
        Bool.rec (ih (a2::f) (lor e a2.s1)) true (Bool.rec
          (s a2 ka2 f q e) (r a2 ka2 f q e) (ble a2.tt ls)))
       l [a] a.s1) true (p a ka [] l 0))
     (beq a.tt ls))
   l1)
  (d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ l ih f e =>
    Bool.rec (ih (a::f) (lor e a.s1)) true (p a ka f l e))
   l1 [] 0)
  (beq ls 0)
def M1 (e:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (p q:List J) (l:d8) (tt i:ℕ):Bool:=Bool.rec false (let h:=land a.lo b.lo;let k:=land a.hi b.hi;let f:=xor h k;let j:=land h f;let o:=xor f j;i7 e tt h k j f o a b fun nw=>f0 q (n1 l) fun m=>f0 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>n nw.tt i (nw::r)) (add i 1)) (l8 tt ws)
def M5 (o e:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (q s:List J) (l:d8) (tt i:ℕ):Bool:=Bool.rec false (let h:=lor a.lo b.lo;let k:=lor a.hi b.hi;let f:=xor h k;let j:=land h f;let p:=xor f j;i8 e tt h k j f p a b fun nw=>f0 s (n1 l) fun m=>f0 q m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>n nw.tt i (nw::r)) (add i 1)) (l9 o tt ws)
def D7 (m60 h f:ℕ) (q:ℕ->ℕ->List J->Bool) (ws:List J) (a b e:J) (k:ℕ) (p s:List J) (l:d8) (tt u o t i:ℕ):Bool:=let pzk:=sub u e.c;Bool.rec false (let j:=land o i;let n:=xor i j;Bool.rec false (Bool.rec false (Bool.rec false (i7 f tt o t j i n a b fun nw=>f0 s (n1 l) fun m=>f0 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>q nw.tt pzk (nw::e::r)) (add pzk 1)) (l8 tt ws)) (S3 m60 j i n e p s l)) (B7 m60 k j n e.s0 e.a0)) (beq (land pzk h) h)
def D9 (t m60 h f:ℕ) (q:ℕ->ℕ->List J->Bool) (ws:List J) (a b e:J) (k:ℕ) (p s:List J) (l:d8) (tt v o u i:ℕ):Bool:=let pzk:=sub v e.c;Bool.rec false (let j:=land o i;let n:=xor i j;Bool.rec false (Bool.rec false (Bool.rec false (i8 f tt o u j i n a b fun nw=>f0 s (n1 l) fun m=>f0 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>q nw.tt pzk (nw::e::r)) (add pzk 1)) (l9 t tt ws)) (S3 m60 j i n e p s l)) (B7 m60 k j n e.s0 e.a0)) (beq (land pzk h) h)
def Bf (m60 h f:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (s t:List J) (l:d8) (tt q k o i:ℕ):Bool:=let e:=sub (sub q a.c) b.c;Bool.rec false (let j:=land k i;Bool.rec false (Bool.rec false (let p:=xor i j;i7 f tt k o j i p a b fun nw=>f0 t (n1 l) fun m=>f0 s m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun e _=>n nw.tt e (nw::a::b::r)) (add e 1)) (l8 tt ws)) (beq (lor m60 j) m60)) (beq (land e h) h)
def Bh (o m60 h f:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (t u:List J) (l:d8) (tt s k p i:ℕ):Bool:=let e:=sub (sub s a.c) b.c;Bool.rec false (let j:=land k i;Bool.rec false (Bool.rec false (let q:=xor i j;i8 f tt k p j i q a b fun nw=>f0 u (n1 l) fun m=>f0 t m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun e _=>n nw.tt e (nw::a::b::r)) (add e 1)) (l9 o tt ws)) (beq (lor m60 j) m60)) (beq (land e h) h)
def L0 (m60 f e pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (m h:ℕ) (l n:List J) (j:d8) (tt:ℕ):Bool:=let i:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (M1 e k ws a b l n j tt i) (beq (lor (lor m h) (xor (land a.lo b.lo) (land a.hi b.hi))) m60)) (beq (land i f) f)
def L2 (l m60 f e pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (n h:ℕ) (m o:List J) (j:d8) (tt:ℕ):Bool:=let i:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (M5 l e k ws a b m o j tt i) (beq (lor (lor n h) (xor (lor a.lo b.lo) (lor a.hi b.hi))) m60)) (beq (land i f) f)
def x9 (m60 f e pz:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J) (a b i:J) (t q:ℕ) (r s:List J) (k:d8) (tt:ℕ):Bool:=let m:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let o:=land a.lo b.lo;let p:=land a.hi b.hi;let n:=xor o p;let h:=lor t q;let j:=lor h n;Bool.rec (Bool.rec false (D7 m60 f e l ws a b i h r s k tt m o p n) (beq (lor j i.s1) m60)) true (Bool.rec false (M1 e l ws a b r s k tt m) (beq j m60))) (beq (land m f) f)
def y0 (m m60 f e pz:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J) (a b i:J) (u r:ℕ) (s t:List J) (k:d8) (tt:ℕ):Bool:=let n:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let p:=lor a.lo b.lo;let q:=lor a.hi b.hi;let o:=xor p q;let h:=lor u r;let j:=lor h o;Bool.rec (Bool.rec false (D9 m m60 f e l ws a b i h s t k tt n p q o) (beq (lor j i.s1) m60)) true (Bool.rec false (M5 m e l ws a b s t k tt n) (beq j m60))) (beq (land n f) f)
def p9 (m60 f e pz:ℕ) (ws0Full:Bool) (k:ℕ->ℕ->List J->Bool) (ws:List J) (a:J) (ka:Bool) (b:J) (kb:Bool) (s r:ℕ) (p q:List J) (j:d8) (tt:ℕ):Bool:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let h:=lor s r;let i:=lor h m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bf m60 f e k ws a b p q j tt l n o m) ws0Full) true (Bool.rec false (Bool.rec false (D7 m60 f e k ws a b b h p q j tt l n o m) (beq (lor i b.s1) m60)) kb)) true (Bool.rec false (Bool.rec false (D7 m60 f e k ws a b a h p q j tt l n o m) (beq (lor i a.s1) m60)) ka)) true (Bool.rec false (M1 e k ws a b p q j tt l) (beq i m60))) (beq (land l f) f)
def q0 (l m60 f e pz:ℕ) (ws0Full:Bool) (k:ℕ->ℕ->List J->Bool) (ws:List J) (a:J) (ka:Bool) (b:J) (kb:Bool) (t s:ℕ) (q r:List J) (j:d8) (tt:ℕ):Bool:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let h:=lor t s;let i:=lor h n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bh l m60 f e k ws a b q r j tt m o p n) ws0Full) true (Bool.rec false (Bool.rec false (D9 l m60 f e k ws a b b h q r j tt m o p n) (beq (lor i b.s1) m60)) kb)) true (Bool.rec false (Bool.rec false (D9 l m60 f e k ws a b a h q r j tt m o p n) (beq (lor i a.s1) m60)) ka)) true (Bool.rec false (M5 l e k ws a b q r j tt m) (beq i m60))) (beq (land m f) f)
def Bl (r m60 m j ls pz:ℕ) (o:ℕ->ℕ->List J->Bool) (ws:List J) (l1:d8):Bool :=
 let doA (a:J) (ka:Bool) (b:J) (kb:Bool) (k e:ℕ) (h l:List J) (f:d8) (tt:ℕ):Bool :=
  Bool.rec
   (Bool.rec
    (L0 m60 m j pz o ws a b k e h l f tt)
    (x9 m60 m j pz o ws a b b k e h l f tt)
    kb)
   (Bool.rec
    (x9 m60 m j pz o ws a b a k e h l f tt)
    (p9 m60 m j pz false o ws a true b true k e h l f tt)
    kb)
   ka
 let doO (a:J) (ka:Bool) (b:J) (kb:Bool) (k e:ℕ) (h l:List J) (f:d8) (tt:ℕ):Bool :=
  Bool.rec
   (Bool.rec
    (L2 r m60 m j pz o ws a b k e h l f tt)
    (y0 r m60 m j pz o ws a b b k e h l f tt)
    kb)
   (Bool.rec
    (y0 r m60 m j pz o ws a b a k e h l f tt)
    (q0 r m60 m j pz false o ws a true b true k e h l f tt)
    kb)
   ka
 let q (a:J) (ka:Bool) (h:List J) (p:d8) (i:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    Bool.rec
     (Bool.rec (ih (b::l) (lor k b.s1)) true
      (doO a ka b kb k e h l f (lor a.tt b.tt)))
     true
     (doA a ka b kb k e h l f (land a.tt b.tt)))
   p [] i
 let v (a:J) (ka:Bool) (h:List J) (p:d8) (i:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    Bool.rec (ih (b::l) (lor k b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (doO a ka b kb k e h l f tt) false (ble tt ls))
      (Bool.rec (doO a ka b kb k e h l f (lor a.tt b.tt)) true (doA a ka b kb k e h l f (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] i
 let x (a:J) (ka:Bool) (h:List J) (p:d8) (i:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    Bool.rec (Bool.rec (ih (b::l) (lor k b.s1)) true (doO a ka b kb k e h l f (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (doA a ka b kb k e h l f tt) false (ble tt ls))
       false (ble b.tt ls))
      (doA a ka b kb k e h l f (land a.tt b.tt))
      (beq b.tt ls)))
   p [] i
 let t (a:J) (ka:Bool) (h:List J) (p:d8) (i:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    Bool.rec (ih (b::l) (lor k b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (doO a ka b kb k e h l f tt) false (ble tt ls)))
   p [] i
 let u (a:J) (ka:Bool) (h:List J) (p:d8) (i:ℕ):Bool :=
  d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    Bool.rec (Bool.rec (ih (b::l) (lor k b.s1)) true (doO a ka b kb k e h l f (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (doA a ka b kb k e h l f tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] i
 Bool.rec
  (d8.rec (motive:=fun _=>Bool) false
   (fun a ka _ n _ =>
    Bool.rec
     (d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ n ih h i =>
       Bool.rec (ih (a::h) (lor i a.s1)) true (Bool.rec
         (Bool.rec
          (x a ka h n i) (v a ka h n i) (ble a.tt ls))
         (q a ka h n i)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ s ih h i =>
        Bool.rec (ih (a2::h) (lor i a2.s1)) true (Bool.rec
          (u a2 ka2 h s i) (t a2 ka2 h s i) (ble a2.tt ls)))
       n [a] a.s1) true (q a ka [] n 0))
     (beq a.tt ls))
   l1)
  (d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ n ih h i =>
    Bool.rec (ih (a::h) (lor i a.s1)) true (q a ka h n i))
   l1 [] 0)
  (beq ls 0)
def H6 (j m60 f e i ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (l1k:d8):Bool:=Bool.rec (Bl j m60 f e ls pz h ws l1k) (M3 ls (p9 m60 f e pz true h ws) (q0 j m60 f e pz true h ws) l1k) (beq i m60)
def N1 (z0 m60 h e ls pz:ℕ) (s:ℕ->ℕ->List J->Bool) (ws:List J) (l2:e4):Bool :=
 let bOneG (t:Bool) (a b:J) (y v z x:ℕ) (n o:List J) (f:e4) (tt q k l:ℕ):Bool :=
  let i:=xor k l;
  let j:=land k i;
  let z1:=lor (lor z x) j;
   Bool.rec (Bool.rec (Bool.rec false
     (let z2:=sub q b.c;
      Bool.rec false
       (Bool.rec false
        (let p:=xor i j;
         Bool.rec
          (i7 e tt k l j i p a b fun nw =>
           f0 o (i9 f) fun m=>f0 n m fun r=>s tt z2 (nw::b::r))
          (i8 e tt k l j i p a b fun nw =>
           f0 o (i9 f) fun m=>f0 n m fun r=>s tt z2 (nw::b::r))
          t)
        (Bool.rec (l8 tt ws) (l9 z0 tt ws) t))
       (beq (land z2 h) h))
     (beq (lor z1 b.s0) m60)) true (Bool.rec false
     (let za:=sub q a.c;
      Bool.rec false
       (Bool.rec false
        (let p:=xor i j;
         Bool.rec
          (i7 e tt k l j i p a b fun nw =>
           f0 o (i9 f) fun m=>f0 n m fun r=>s tt za (nw::a::r))
          (i8 e tt k l j i p a b fun nw =>
           f0 o (i9 f) fun m=>f0 n m fun r=>s tt za (nw::a::r))
          t)
        (Bool.rec (l8 tt ws) (l9 z0 tt ws) t))
       (beq (land za h) h))
     (beq (lor z1 a.s0) m60))) true (let u:=lor y v;
     Bool.rec false
      (let p:=xor i j;
       Bool.rec false
        (Bool.rec false
         (Bool.rec false
          (Bool.rec
           (i7 e tt k l j i p a b fun nw =>
            f0 o (i9 f) fun m=>f0 n m fun r=>s tt q (nw::r))
           (i8 e tt k l j i p a b fun nw =>
            f0 o (i9 f) fun m=>f0 n m fun r=>s tt q (nw::r))
           t)
          (Bool.rec (l8 tt ws) (l9 z0 tt ws) t))
         (T1 m60 j i p n o f))
        (Bool.rec (beq (lor u p) m60) true (beq (lor u j) m60)))
      (beq (lor u i) m60))
 let zb (a b:J) (y v z x:ℕ) (n o:List J) (f:e4) (tt:ℕ):Bool :=
  let q:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let k:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b y v z x n o f tt q k l)
    (beq (land q h) h)
 let zc (a b:J) (y v z x:ℕ) (n o:List J) (f:e4) (tt:ℕ):Bool :=
  let q:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let k:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b y v z x n o f tt q k l)
    (beq (land q h) h)
 B2 ls zb zc l2
def N2 (zc m60 e i ls pz:ℕ) (z0:Bool) (n:ℕ->ℕ->List J->Bool) (ws:List J) (l2:e4):Bool :=
 let bOneG (x:Bool) (a b:J) (v l:ℕ) (q s:List J) (h:e4) (tt f j o:ℕ):Bool :=
  let t:=xor j o;
  let p:=lor (lor v l) t;
   let mkC (k:J->List J->Bool):Bool :=
    Bool.rec false
     (let y:=land j t;
      let z1:=xor t y;
       Bool.rec
        (i7 i tt j o y t z1 a b fun nw =>
         f0 s (i9 h) fun m=>f0 q m fun r=>k nw r)
        (i8 i tt j o y t z1 a b fun nw =>
         f0 s (i9 h) fun m=>f0 q m fun r=>k nw r)
        x)
     (Bool.rec (l8 tt ws) (l9 zc tt ws) x)
   Bool.rec (Bool.rec (Bool.rec (let u:=sub (sub f a.c) b.c;
     Bool.rec false
      (mkC fun nw r =>
       Bool.rec
        (n tt u (nw::a::b::r))
        (Bool.rec false (n tt u (nw::a::b::r)) (q3 m60 (nw::a::b::r)))
        z0)
      (beq (land u e) e)) true (Bool.rec false
     (let z2:=sub f b.c;
      Bool.rec false (mkC fun nw r=>n tt z2 (nw::b::r)) (beq (land z2 e) e))
     (beq (lor p b.s1) m60))) true (Bool.rec false
     (let za:=sub f a.c;
      Bool.rec false (mkC fun nw r=>n tt za (nw::a::r)) (beq (land za e) e))
     (beq (lor p a.s1) m60))) true (Bool.rec false (mkC fun nw r=>n tt f (nw::r)) (beq p m60))
 let z (a b:J) (v l _ _:ℕ) (q s:List J) (h:e4) (tt:ℕ):Bool :=
  let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let j:=land a.lo b.lo;let o:=land a.hi b.hi;
     bOneG false a b v l q s h tt f j o)
    (beq (land f e) e)
 let zb (a b:J) (v l _ _:ℕ) (q s:List J) (h:e4) (tt:ℕ):Bool :=
  let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let j:=lor a.lo b.lo;let o:=lor a.hi b.hi;
     bOneG true a b v l q s h tt f j o)
    (beq (land f e) e)
 B2 ls z zb l2
def T8 (k target m60 i f nk:ℕ) (h:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool:=let sz:=g6 ws;let e:=succ nk;Bool.rec (Bool.rec false (U4 ws fun j l0=>Bool.rec false (Bool.rec (T5 k m60 i f e sz ls pz h ws l0 [] 0) (L9 k m60 i f ls pz h ws l0 [] 0) (beq sz (succ e))) (beq j m60)) (ble sz (succ e))) true (u5 target ws)
def U2 (j target m60 h i nk:ℕ) (k l:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool:=let sz:=g6 ws;let f:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Bv ws fun e l2=>Bool.rec (E0 j m60 h e ls pz true k ws ws []) true (N2 j m60 h i ls pz (beq (succ (succ sz)) f) l ws l2)) (Iw pz h ws fun e l1k=>Bool.rec (E0 j m60 h e ls pz true k ws ws []) true (H6 j m60 h i e ls pz l ws l1k)) (beq (succ sz) f)) (Bv ws fun e l2=>Bool.rec (E0 j m60 h e ls pz false k ws ws []) true (N1 j m60 h i ls pz l ws l2)) (beq sz f)) (U4 ws fun e l0=>Bool.rec false (L9 j m60 h i ls pz k ws l0 [] 0) (beq e m60)) (beq sz (succ f))) (ble sz (succ f))) true (u5 target ws)
def v7 (i target f m60 h:ℕ):ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool):=let e:=shiftRight h 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun _ _ ws=>u5 target ws,fun _ _ ws=>u5 target ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun _ _ ws=>u6 false target f ws,fun _ _ ws=>u6 true target f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun _ _ ws=>y8 false i target f ws,fun _ _ ws=>y8 true i target f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun ih0 ih1=>(T8 i target m60 h e (succ (succ k2)) ih0,U2 i target m60 h e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def j7 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool:=if nb then (v7 h target e m60 f k).2 ls pz ws else (v7 h target e m60 f k).1 ls pz ws
lemma S9 (f target h m60 e k:ℕ) : v7 f target h m60 e (k+3) = (T8 f target m60 e (shiftRight e 5) (k+2) (v7 f target h m60 e (k+2)).1, U2 f target m60 e (shiftRight e 5) (k+2) (v7 f target h m60 e (k+2)).1 (v7 f target h m60 e (k+2)).2):=by
 rfl
def B4 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List h7:=if chkT then (if beq (d4 false c) m60 then [⟨ls,pz,c⟩] else []) else if chkS then (if q3 m60 c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j6 (v m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r u:List J) (h:Bool):List h7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i1 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then l9 v tt ws else l8 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let k:=shiftRight f 5
 let znc:=xor k zc
 let p:=if h then lor a.lo b.lo else land a.lo b.lo
 let q:=if h then lor a.hi b.hi else land a.hi b.hi
 let m:=xor p q
 let j:=land p m
 let n:=xor m j
 let nw:J:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (d4 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other j) m60||beq (lor other n) m60))
  then B4 m60 false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (succ sz) e)||B7 m60 other j n a.s0 a.a0)
  then B4 m60 (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (succ sz) e)||B7 m60 other j n b.s0 b.a0)
  then B4 m60 (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then B4 m60 (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def j8 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (j:List J) :
  List J->List J->ℕ->List h7
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=e6 d b
  let r:=g9 j k h
  j6 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  j6 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  j8 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def i5 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List h7
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=e6 d a
  j8 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  i5 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def G7 (j m60 e:ℕ) (f sz ls pz:ℕ) (ws:List J) (a:J) (i:ℕ) (r m:List J):List h7 :=
 let tt:=xor j a.tt
 if !B6 ls a.tt tt then [] else
 let k:=sub pz a.c
 if !beq (land k e) e then [] else
 if !t1 j tt ws then [] else
 let n:=xor m60 a.lo
 let o:=xor m60 a.hi
 let nw:J:=⟨tt,n,o,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let h:=lor (lor i (d4 false m)) a.a0
 (if ble sz f&&beq h m60 then [⟨tt,k,nw::r⟩] else []) ++
 (let l:=sub k a.c
  if ble (succ sz) f&&beq (land l e) e&&beq (lor h a.s0) m60
  then [⟨tt,l,nw::a::r⟩] else [])
def u8 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List h7
 | [],_,_=>[]
 | a::post,j,e =>
  G7 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  u8 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def w3 (h m60 f nk:ℕ) (p:Bool×h7):List (Bool×h7) :=
 let sz:=g6 p.2.ws
 let e:=succ nk
 if !p.1||beq sz (succ e) then
  if beq (d4 false p.2.ws) m60 then
   (i5 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i5 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (u8 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma k9 {α:Type} (c:Bool) (l:List α) (f:α->Bool) : (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma l3 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J) (f:h7->Bool) : (B4 m60 chkT chkS ls pz c).any f = if chkT then (beq (d4 false c) m60&&f ⟨ls,pz,c⟩) else if chkS then (q3 m60 c&&f ⟨ls,pz,c⟩) else f ⟨ls,pz,c⟩:=by
 unfold B4;cases chkT <;> cases chkS <;> cases beq (d4 false c) m60 <;> cases q3 m60 c <;> simp
lemma S4 (nw a b:J) (f h e:List J) : d4 false (nw::a::b::g9 f h e) = lor (a7 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g9,m1,n0,A7,Bb,e6,e1,i2];apply aq;intro r;simp only [ak]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (d4 false f).testBit r <;> cases (d4 false h).testBit r <;> cases (d4 false e).testBit r <;> rfl
lemma A5 (nw a:J) (f h e:List J) : d4 false (nw::a::g9 f h e) = lor (lor (lor (lor (a7 f) (a7 h)) (a7 e)) nw.s0) a.s0:=by
 simp only [g9,m1,n0,A7,Bb,e6,e1,i2];apply aq;intro r;simp only [ak]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (d4 false f).testBit r <;> cases (d4 false h).testBit r <;> cases (d4 false e).testBit r <;> rfl
lemma bV (q m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (n:ℕ) (o p i:List J) : (Bool.rec false (L3 m60 f (shiftRight f 5) pz m ws a b n (a7 i) o p (q4 i) (land a.tt b.tt)) (i1 ls a.tt b.tt (land a.tt b.tt))) = (j6 q m60 f false e (succ e) ls pz ws a b a.s0 b.s0 n (g9 o p i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold L3 i7 j6 g9;simp only [c9,e1,k3,At,m1,l3,af,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=ble_eq.mp h;omega
 cases i1 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ac,false_eq_true]
   cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ac,false_eq_true]
     cases l8 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ac,false_eq_true,l,k,j,
        ae,af,ad,ag,ah,ai,
        any_append,any_nil,bi,k9,l3]
       cases beq (lor (lor n (d4 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
lemma cB (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (o:ℕ) (p q i:List J) : (Bool.rec false (L8 m m60 f (shiftRight f 5) pz n ws a b o (a7 i) p q (q4 i) (lor a.tt b.tt)) (i1 ls a.tt b.tt (lor a.tt b.tt))) = (j6 m m60 f false e (succ e) ls pz ws a b a.s0 b.s0 o (g9 p q i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold L8 i8 j6 g9;simp only [c9,e1,k3,At,m1,l3,af,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=ble_eq.mp h;omega
 cases i1 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ac,false_eq_true]
   cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ac,false_eq_true]
     cases l9 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ac,false_eq_true,l,k,j,
        ae,af,ad,ag,ah,ai,
        any_append,any_nil,bi,k9,l3]
       cases beq (lor (lor o (d4 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
lemma T0 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) : ∀ n i o, L9 k m60 e (shiftRight e 5) ls pz h ws (q4 n) i o =
    (i5 k m60 e false f (succ f) ls pz ws n i o).any (fun s=>h s.ls s.pz s.ws):=by
 have p:∀ a i n m l,
   m8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
    (fun b q j ih2 m l =>
     Bool.rec (Bool.rec (ih2 (b::m) (lor l b.s0)) true (f2 (lor a.tt b.tt) fun tt=>Bool.rec false (L8 k m60 e (shiftRight e 5) pz h ws a b l q i m j tt) (i1 ls a.tt b.tt tt))) true (f2 (land a.tt b.tt) fun tt=>Bool.rec false (L3 m60 e (shiftRight e 5) pz h ws a b l q i m j tt) (i1 ls a.tt b.tt tt)))
    (q4 n) m l =
   (j8 k m60 e false f (succ f) ls pz ws a a.s0 i n m l).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i n;induction n with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro m l;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (f2 (lor a.tt b.tt) fun tt=>Bool.rec false (L8 k m60 e (shiftRight e 5) pz h ws a b l (a7 j) i m (q4 j) tt) (i1 ls a.tt b.tt tt))) true (f2 (land a.tt b.tt) fun tt=>Bool.rec false (L3 m60 e (shiftRight e 5) pz h ws a b l (a7 j) i m (q4 j) tt) (i1 ls a.tt b.tt tt))=_;rw [d9,d9,ih];simp only [j8,e6,any_append];rw [Bool.or_assoc];congr 1
   . rw [c9];simpa only [g9,ax] using bV k m60 e f ls pz h ws a b l i m j
   . congr 1;rw [c9];simpa only [g9,ax] using cB k m60 e f ls pz h ws a b l i m j
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons a r ih =>
  intro i o
  conv_lhs=>unfold L9
  change Bool.rec (motive:=fun _=>Bool) (L9 k m60 e (shiftRight e 5) ls pz h ws (q4 r) (a::i) (lor o a.s0)) true _=_;rw [d9,ih];simp only [i5,e6,any_append];congr 1;exact p a i r [] o
lemma Hw (j m60 e f sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (z0:sz<=f) : ∀ t k p, T5 j m60 e (shiftRight e 5) f sz ls pz n ws (q4 t) k p =
    (i5 j m60 e false f sz ls pz ws t k p).any (fun s=>n s.ls s.pz s.ws):=by
 have z:ble (sub sz 1) f=true:=ble_eq.mpr (by change sz - 1<=f;omega);have y:ble sz f=true:=ble_eq.mpr z0
 have x:∀ (i:Bool) (a b:J) (l:ℕ) (k m h:List J),
   (Bool.rec false
    (f2 (sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun o =>
     Bool.rec false
      (f2 (if i then lor a.lo b.lo else land a.lo b.lo) fun q =>
       f2 (if i then lor a.hi b.hi else land a.hi b.hi) fun r =>
        G8 j m60 e (shiftRight e 5) f sz pz n ws i a b l (a7 h) k m (q4 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) o q r)
      (beq (land o e) e))
    (i1 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (j6 j m60 e false f sz ls pz ws a b a.s0 b.s0 l (g9 k m h) h i).any (fun s=>n s.ls s.pz s.ws):=by
  intro i a b l k m h;unfold G8 i7 i8 j6 g9
  simp only [c9,e1,o2,k3,d9,At,m1,z,y,
   af,ae,ad,ag,ah,ai]
  cases i <;> simp only [↓reduceIte,false_eq_true]
  . cases i1 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ac,false_eq_true]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ac,false_eq_true]
        cases l8 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ac,false_eq_true,any_append,k9,l3,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases i1 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ac,false_eq_true]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ac,false_eq_true]
        cases l9 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ac,false_eq_true,any_append,k9,l3,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
 intro t;induction t with
 | nil=>intro _ _;rfl
 | cons a v ih =>
  intro k p
  conv_lhs=>unfold T5
  change Bool.rec (motive:=fun _=>Bool) (T5 j m60 e (shiftRight e 5) f sz ls pz n ws (q4 v) (a::k) (lor p a.s0)) true _=_;rw [d9,ih];simp only [i5,e6,any_append];congr 1;clear ih
  have z1:∀ rem2 m l,
    m8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b u h ih2 m l =>
      Bool.rec (Bool.rec (ih2 (b::m) (lor l b.s0)) true (f2 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (f2 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun o =>
          Bool.rec false
           (f2 (lor a.lo b.lo) fun q=>f2 (lor a.hi b.hi) fun r =>
            G8 j m60 e (shiftRight e 5) f sz pz n ws true a b l u k m h tt o q r)
           (beq (land o e) e))
         (i1 ls a.tt b.tt tt))) true (f2 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (f2 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun o =>
          Bool.rec false
           (f2 (land a.lo b.lo) fun q=>f2 (land a.hi b.hi) fun r =>
            G8 j m60 e (shiftRight e 5) f sz pz n ws false a b l u k m h tt o q r)
           (beq (land o e) e))
         (i1 ls a.tt b.tt tt)))
     (q4 rem2) m l =
    (j8 j m60 e false f sz ls pz ws a a.s0 k rem2 m l).any (fun s=>n s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro m l;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (f2 (lor a.tt b.tt) _)) true (f2 (land a.tt b.tt) _)=_;rw [d9,d9,ih2];simp only [j8,e6,any_append,ax];congr 1
    . rw [c9];have hF:=x false a b l k m h;simp only [false_eq_true,↓reduceIte,g9,ax] at hF;exact hF
    . congr 1;rw [c9];have hT:=x true a b l k m h;simp only [false_eq_true,↓reduceIte,g9,ax] at hT;exact hT
  exact z1 v [] p
lemma Bd (k m60 f l i sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List J->Bool) (ws:List J) (u:sz<=i) (v:e=ble (succ sz) i) : ∀ p j, E0 k m60 f l ls pz e m ws p j=true ->
    (u8 k m60 f i sz ls pz ws p j (a7 j)).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have q:ble sz i=true:=ble_eq.mpr u;intro p;induction p with
 | nil=>intro _ h;cases h
 | cons a n ih =>
  intro j h;change Bool.rec (motive:=fun _=>Bool) (E0 k m60 f l ls pz e m ws n (a::j)) true _=true at h;rw [d9,or_eq_true] at h;simp only [u8,any_append,or_eq_true];rcases h with h1 | h2
  . left;unfold G7;simp only [Br,c9,e1,k3,d9,m1] at h1
    by_cases hw:beq (lor l a.s1) m60=true
    . simp only [hw,↓reduceIte,c9,e1] at h1
      by_cases hp:B6 ls a.tt (xor k a.tt)=true
      . simp only [hp,↓reduceIte,c9,e1] at h1
        by_cases hg:beq (land (sub pz a.c) f) f=true
        . simp only [hg,↓reduceIte,c9,e1] at h1
          by_cases hf:t1 k (xor k a.tt) ws=true
          . simp only [hf,↓reduceIte,c9,e1,o2,k3,d9,m1,or_eq_true] at h1
            simp only [hp,hg,hf,ac,false_eq_true,↓reduceIte,any_append,
             k9,List.any_cons,any_nil,bi,q,ae,
             <- v,m1,or_eq_true]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (d4 false j) (d4 false n)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact and_eq_true_iff.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:e=true
              . simp only [ha,↓reduceIte,c9,e1] at hk
                by_cases o:beq (land (sub (sub pz a.c) a.c) f) f=true
                . simp only [o,↓reduceIte,c9,e1] at hk
                  by_cases r:beq (lor (lor (lor (d4 false j) (d4 false n)) a.a0) a.s0) m60=true
                  . simp only [r,↓reduceIte] at hk;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨ha,o⟩,r⟩,hk⟩
                  . simp only [r,↓reduceIte] at hk;cases hk
                . simp only [o,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have t:a7 (a::j)=lor (a7 j) a.s0:=by
     change a.s0|||a7 j=a7 j|||a.s0;exact bh _ _
    rw [<- t];exact ih (a::j) h2
abbrev K2 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e4->ℕ->Bool) (a:J) (pre:List J) (l:e4) (mid:List J) (pm1 pm0:ℕ):Bool := e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (f2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev R3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e4->ℕ->Bool) (a:J) (pre:List J) (l:e4) (mid:List J) (pm1 pm0:ℕ):Bool := e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec (f2 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) (Bool.rec (f2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (f2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) (beq b.tt ls))) l mid pm1 pm0
abbrev R2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e4->ℕ->Bool) (a:J) (pre:List J) (l:e4) (mid:List J) (pm1 pm0:ℕ):Bool := e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (Bool.rec (f2 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls)) (f2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev N8 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e4->ℕ->Bool) (a:J) (pre:List J) (l:e4) (mid:List J) (pm1 pm0:ℕ):Bool := e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f2 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev N7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e4->ℕ->Bool) (a:J) (pre:List J) (l:e4) (mid:List J) (pm1 pm0:ℕ):Bool := e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (f2 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev U7 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e4->ℕ->Bool) (l:e4) (pre:List J) (pre1 pre0:ℕ):Bool := e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (K2 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev U8 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e4->ℕ->Bool) (l:e4) (pre:List J) (pre1 pre0:ℕ):Bool := e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a _ _ rest ih pre pre1 pre0 => Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec (Bool.rec (R2 ls doAnd doOr a pre rest [] pre1 pre0) (R3 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls)) (K2 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev U9 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e4->ℕ->Bool) (l:e4) (pre:List J) (pre1 pre0:ℕ):Bool := e4.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a2 _ _ rest2 ih pre pre1 pre0 => Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (N7 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (N8 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma Bc (z0 m60 q m sz ls pz:ℕ) (u:ℕ->ℕ->List J->Bool) (ws:List J) (r z:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e4->ℕ->Bool) (za:∀ a b e f i, ws=e.reverse++a::(f.reverse++b::i) -> i1 ls a.tt b.tt (land a.tt b.tt)=true -> r a b (lor (a9 e) (a9 f)) (a9 i) (lor (a7 e) (a7 f)) (a7 i) e f (e7 i) (land a.tt b.tt)=true ->
   (j6 z0 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g9 e f i) i false).any (fun s=>u s.ls s.pz s.ws)=true)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   i1 ls a.tt b.tt (lor a.tt b.tt)=true ->
   z a b (lor (a9 e) (a9 f)) (a9 i) (lor (a7 e) (a7 f)) (a7 i) e f (e7 i) (lor a.tt b.tt)=true ->
   (j6 z0 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g9 e f i) i true).any (fun s=>u s.ls s.pz s.ws)=true) :
  B2 ls r z (e7 ws)=true ->
   (i5 z0 m60 q true m sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true:=by
 have o:∀ (x:J) (xs:List J),lor (a9 xs) x.s1=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s1=x.s1|||a9 xs;exact bh _ _
 have v:∀ (x:J) (xs:List J),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact bh _ _
 have l:∀ (e f:List J) (b:J),lor (lor (a9 e) (a9 f)) b.s1=lor (a9 e) (a9 (b::f)):=fun e f b=>by
  change (a9 e|||a9 f)|||b.s1=a9 e|||(b.s1|||a9 f);rw [bg,bh (a9 f) b.s1]
 have t:∀ (e f:List J) (b:J),lor (lor (a7 e) (a7 f)) b.s0=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s0=a7 e|||(b.s0|||a7 f);rw [bg,bh (a7 f) b.s0]
 have k:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zt;have:=ble_eq.mpr (Nat.le_of_not_lt zt);rw [this] at h;cases h
 unfold B2;dsimp only
 have zf:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   (ls=0\/a.tt=ls) ->
   K2 r z a e (e7 j) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true ->
   (j8 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (a9 e) (a9 f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f n zn h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (f2 (lor a.tt b.tt) fun tt=>z a b (lor (a9 e) (a9 f)) (a9 i) (lor (a7 e) (a7 f)) (a7 i) e f (e7 i) tt)) true (f2 (land a.tt b.tt) fun tt=>r a b (lor (a9 e) (a9 f)) (a9 i) (lor (a7 e) (a7 f)) (a7 i) e f (e7 i) tt)=true at h;rw [d9,d9,c9,c9,or_eq_true,or_eq_true] at h;simp only [j8,e6,e1,any_append,or_eq_true];rcases h with h1 | h2 | h3
   . left;left;exact za a b e f i n (n4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zh a b e f i n (n4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [l,t] at h3;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) zn h3
 have zu:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   R3 ls r z a e (e7 j) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true ->
   (j8 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (a9 e) (a9 f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d9,or_eq_true] at h;simp only [j8,e6,e1,any_append,or_eq_true];rcases h with h1 | h2
   . simp only [d9,c9,e1,o2] at h1
     by_cases zc:beq b.tt ls=true
     . simp only [zc,↓reduceIte,c9,or_eq_true] at h1;have zr:b.tt=ls:=beq_eq.mp zc;rcases h1 with ha1 | ho1
       . left;left;exact za a b e f i n (n4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zr)))) ha1
       . left;right;exact zh a b e f i n (n4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zr)))) ho1
     . simp only [zc,false_eq_true,↓reduceIte,c9,e1] at h1
       cases p:ble (lor a.tt b.tt) ls
       . simp only [p,false_eq_true,↓reduceIte,c9,e1] at h1;left;right;exact zh a b e f i n (n4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (k _ _ p))))) h1
       . simp only [p,↓reduceIte] at h1;cases h1
   . right;rw [l,t] at h2;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) h2
 have zv:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls < a.tt ->
   R2 ls r z a e (e7 j) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true ->
   (j8 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (a9 e) (a9 f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f n zj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [d9,d9,or_eq_true,or_eq_true] at h;simp only [j8,e6,e1,any_append,or_eq_true];rcases h with h1 | h2 | h3
   . left;left;simp only [d9,c9,e1,o2] at h1
     by_cases zc:beq b.tt ls=true
     . simp only [zc,↓reduceIte,c9] at h1;exact za a b e f i n (n4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (beq_eq.mp zc))))) h1
     . simp only [zc,false_eq_true,↓reduceIte,c9,e1] at h1
       cases zk:ble b.tt ls
       . simp only [zk,false_eq_true,↓reduceIte] at h1
         cases zd:ble (land a.tt b.tt) ls
         . simp only [zd,false_eq_true,↓reduceIte] at h1;exact za a b e f i n (n4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (k _ _ zd))))) h1
         . simp only [zd,↓reduceIte] at h1;cases h1
       . simp only [zk,↓reduceIte] at h1;cases h1
   . left;right;rw [c9] at h2;have z2:ls < lor a.tt b.tt:=lt_of_lt_of_le zj (Az a.tt b.tt);exact zh a b e f i n (n4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z2)))) h2
   . right;rw [l,t] at h3;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) zj h3
 have zp:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   N8 ls z a e (e7 j) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true ->
   (j8 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (a9 e) (a9 f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d9,or_eq_true] at h;simp only [j8,e6,e1,any_append,or_eq_true];rcases h with h1 | h2
   . simp only [d9,c9,e1,o2] at h1
     cases p:ble (lor a.tt b.tt) ls
     . simp only [p,false_eq_true,↓reduceIte,c9,e1] at h1;left;right;exact zh a b e f i n (n4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (k _ _ p))))) h1
     . simp only [p,↓reduceIte] at h1;cases h1
   . right;rw [l,t] at h2;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) h2
 have zq:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls < a.tt ->
   N7 ls r z a e (e7 j) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true ->
   (j8 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (a9 e) (a9 f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f n zj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [d9,d9,or_eq_true,or_eq_true] at h;simp only [j8,e6,e1,any_append,or_eq_true];rcases h with h1 | h2 | h3
   . left;left;simp only [d9,c9,e1,o2] at h1
     cases zk:ble b.tt ls
     . simp only [zk,false_eq_true,↓reduceIte,c9,e1] at h1
       cases zd:ble (land a.tt b.tt) ls
       . simp only [zd,false_eq_true,↓reduceIte] at h1;exact za a b e f i n (n4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (k _ _ zd))))) h1
       . simp only [zd,↓reduceIte] at h1;cases h1
     . simp only [zk,↓reduceIte] at h1;cases h1
   . left;right;rw [c9] at h2;have z2:ls < lor a.tt b.tt:=lt_of_lt_of_le zj (Az a.tt b.tt);exact zh a b e f i n (n4 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z2)))) h2
   . right;rw [l,t] at h3;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) zj h3
 have zg:∀ j e,
   ws=e.reverse++j ->
   ls=0 ->
   U7 r z (e7 j) e (a9 e) (a7 e)=true ->
   (i5 z0 m60 q true m sz ls pz ws j e (a9 e)).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons a z1 ih =>
   intro e n zn h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d9,or_eq_true] at h;simp only [i5,e6,e1,any_append,or_eq_true];rcases h with h1 | h2
   . left;have zb:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zm:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [zb,zm] at h1;rw [zb];exact zf a e z1 [] (by simpa using n) (Or.inl zn) h1
   . right;rw [o,v] at h2;rw [o];exact ih (a::e) (by simpa [ay,ax] using n) zn h2
 have zl:∀ j e,
   ws=e.reverse++j ->
   U8 ls r z (e7 j) e (a9 e) (a7 e)=true ->
   (i5 z0 m60 q true m sz ls pz ws j e (a9 e)).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro j;induction j with
  | nil=>intro _ _ h;cases h
  | cons a z1 ih =>
   intro e n h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d9,or_eq_true] at h;simp only [i5,e6,e1,any_append,or_eq_true];rcases h with h1 | h2
   . left;have zb:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zm:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [zb,zm] at h1;rw [zb];rw [e1] at h1
     by_cases ze:beq a.tt ls=true
     . simp only [ze,↓reduceIte] at h1;exact zf a e z1 [] (by simpa using n) (Or.inr (beq_eq.mp ze)) h1
     . simp only [ze,false_eq_true,↓reduceIte] at h1;rw [e1] at h1
       cases p:ble a.tt ls
       . simp only [p,false_eq_true,↓reduceIte] at h1;exact zv a e z1 [] (by simpa using n) (k _ _ p) h1
       . simp only [p,↓reduceIte] at h1;exact zu a e z1 [] (by simpa using n) h1
   . right;rw [o,v] at h2;rw [o];exact ih (a::e) (by simpa [ay,ax] using n) h2
 have zo:∀ j e,
   ws=e.reverse++j ->
   U9 ls r z (e7 j) e (a9 e) (a7 e)=true ->
   (i5 z0 m60 q true m sz ls pz ws j e (a9 e)).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro j;induction j with
  | nil=>intro _ _ h;cases h
  | cons a2 zi ih =>
   intro e n h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d9,or_eq_true] at h;simp only [i5,e6,e1,any_append,or_eq_true];rcases h with h1 | h2
   . left;have zb:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zm:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [zb,zm] at h1;rw [zb];rw [e1] at h1
     cases p:ble a2.tt ls
     . simp only [p,false_eq_true,↓reduceIte] at h1;exact zq a2 e zi [] (by simpa using n) (k _ _ p) h1
     . simp only [p,↓reduceIte] at h1;exact zp a2 e zi [] (by simpa using n) h1
   . right;rw [o,v] at h2;rw [o];exact ih (a2::e) (by simpa [ay,ax] using n) h2
 intro h;rw [e1] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zg ws [] rfl (beq_eq.mp h0) h
 . simp only [h0,false_eq_true,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z1 =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [e1] at h
    by_cases ze:beq a.tt ls=true
    . simp only [ze,↓reduceIte] at h;rw [d9,or_eq_true] at h;simp only [i5,e6,e1,any_append,or_eq_true];rcases h with h1 | h2
      . left;exact zf a [] z1 [] rfl (Or.inr (beq_eq.mp ze)) h1
      . right;have zw:a9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zx:a7 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zs:lor 0 a.s1=a9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zw,<- zx] at h2;rw [zs];exact zo z1 [a] rfl h2
    . simp only [ze,false_eq_true,↓reduceIte] at h;exact zl (a::z1) [] rfl h
lemma An (z2 m60 r n sz ls pz:ℕ) (z:ℕ->ℕ->List J->Bool) (ws:List J) (x1:(ws.map J.tt).Nodup) (t z1:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e4->ℕ->Bool) (zi:∀ a b e f i, ws=e.reverse++a::(f.reverse++b::i) ->
   (j6 z2 m60 r true n sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g9 e f i) i false).any (fun s=>z s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (land a.tt b.tt)=true /\
   t a b (lor (a9 e) (a9 f)) (a9 i) (lor (a7 e) (a7 f)) (a7 i) e f (e7 i) (land a.tt b.tt)=true)
  (zt:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j6 z2 m60 r true n sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g9 e f i) i true).any (fun s=>z s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z1 a b (lor (a9 e) (a9 f)) (a9 i) (lor (a7 e) (a7 f)) (a7 i) e f (e7 i) (lor a.tt b.tt)=true) :
  (i5 z2 m60 r true n sz ls pz ws ws [] 0).any (fun s=>z s.ls s.pz s.ws)=true ->
   B2 ls t z1 (e7 ws)=true:=by
 have p:∀ (x:J) (xs:List J),lor (a9 xs) x.s1=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s1=x.s1|||a9 xs;exact bh _ _
 have z0:∀ (x:J) (xs:List J),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact bh _ _
 have l:∀ (e f:List J) (b:J),lor (lor (a9 e) (a9 f)) b.s1=lor (a9 e) (a9 (b::f)):=fun e f b=>by
  change (a9 e|||a9 f)|||b.s1=a9 e|||(b.s1|||a9 f);rw [bg,bh (a9 f) b.s1]
 have u:∀ (e f:List J) (b:J),lor (lor (a7 e) (a7 f)) b.s0=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s0=a7 e|||(b.s0|||a7 f);rw [bg,bh (a7 f) b.s0]
 have k:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold B2;dsimp only
 have zn:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   (j8 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (a9 e) (a9 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   K2 t z1 a e (e7 j) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f o h;simp only [j8,e6,e1,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (f2 (lor a.tt b.tt) fun tt=>z1 a b (lor (a9 e) (a9 f)) (a9 i) (lor (a7 e) (a7 f)) (a7 i) e f (e7 i) tt)) true (f2 (land a.tt b.tt) fun tt=>t a b (lor (a9 e) (a9 f)) (a9 i) (lor (a7 e) (a7 f)) (a7 i) e f (e7 i) tt)=true;rw [d9,d9,c9,c9,or_eq_true,or_eq_true];rcases h with (h1 | h2) | h3
   . left;exact (zi a b e f i o h1).2
   . right;left;simpa only [c9] using (zt a b e f i o h2).2
   . right;right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) h3
 have xa:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (j8 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (a9 e) (a9 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   R3 ls t z1 a e (e7 j) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f o m q zh h;simp only [j8,e6,e1,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d9,or_eq_true];rcases h with (h1 | h2) | h3
   . left;simp only [d9,c9,e1,o2];have ⟨za,zc⟩:=zi a b e f i o h1;have hpor':=(n4 _ _ _ _).mp za;have zp:land a.tt b.tt<=ls:=le_trans (Av a.tt b.tt) zh;have x2:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact h | omega
     simp only [beq_eq.mpr x2,↓reduceIte,false_eq_true,or_eq_true,c9,zc,true_or,or_true]
   . left;simp only [d9,c9,e1,o2];have ⟨za,zc⟩:=zt a b e f i o h2
     by_cases zl:beq b.tt ls=true
     . simp only [zl,↓reduceIte,false_eq_true,or_eq_true,c9,zc,true_or,or_true]
     . have zb:b.tt≠ls:=fun he=>zl (beq_eq.mpr he);have hpor':=(n4 _ _ _ _).mp za;have ze:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
       simp only [zl,k _ _ ze,↓reduceIte,false_eq_true,or_eq_true,c9,e1,zc,true_or,or_true]
   . right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) m q zh h3
 have xb:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls≠0->a.tt≠ls ->
   (j8 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (a9 e) (a9 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   R2 ls t z1 a e (e7 j) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f o m q h;simp only [j8,e6,e1,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [d9,d9,or_eq_true,or_eq_true];rcases h with (h1 | h2) | h3
   . left;simp only [d9,c9,e1,o2];have ⟨za,zc⟩:=zi a b e f i o h1
     by_cases zl:beq b.tt ls=true
     . simp only [zl,↓reduceIte,false_eq_true,or_eq_true,c9,zc,true_or,or_true]
     . have zb:b.tt≠ls:=fun he=>zl (beq_eq.mpr he);have hpor':=(n4 _ _ _ _).mp za;have ze:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
       have zq:ls < b.tt:=lt_of_lt_of_le ze (Hn a.tt b.tt);simp only [zl,k _ _ zq,k _ _ ze,↓reduceIte,false_eq_true,or_eq_true,c9,e1,zc,true_or,or_true]
   . right;left;simpa only [c9] using (zt a b e f i o h2).2
   . right;right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) m q h3
 have zx:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ j,b.tt≠ls) ->
   (j8 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (a9 e) (a9 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   N8 ls z1 a e (e7 j) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f o m q zh zg h;have zb:b.tt≠ls:=zg b (by simp);simp only [j8,e6,e1,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d9,or_eq_true];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(n4 _ _ _ _).mp (zi a b e f i o h1).1;have zp:land a.tt b.tt<=ls:=le_trans (Av a.tt b.tt) zh;rcases hpor' with h | h | h | h <;> first | exact m h | exact q h | exact zb h | omega
   . left;simp only [d9,c9,e1,o2];have ⟨za,zc⟩:=zt a b e f i o h2;have hpor':=(n4 _ _ _ _).mp za;have ze:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
     simp only [k _ _ ze,↓reduceIte,false_eq_true,or_eq_true,c9,e1,zc,true_or,or_true]
   . right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) m q zh (fun x hx=>zg x (by simp [hx])) h3
 have zy:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls≠0->a.tt≠ls->(∀ b ∈ j,b.tt≠ls) ->
   (j8 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (a9 e) (a9 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   N7 ls t z1 a e (e7 j) f (lor (a9 e) (a9 f)) (lor (a7 e) (a7 f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f o m q zg h;have zb:b.tt≠ls:=zg b (by simp);simp only [j8,e6,e1,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [d9,d9,or_eq_true,or_eq_true];rcases h with (h1 | h2) | h3
   . left;simp only [d9,c9,e1,o2];have ⟨za,zc⟩:=zi a b e f i o h1;have hpor':=(n4 _ _ _ _).mp za;have ze:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
     have zq:ls < b.tt:=lt_of_lt_of_le ze (Hn a.tt b.tt);simp only [k _ _ zq,k _ _ ze,↓reduceIte,false_eq_true,or_eq_true,c9,e1,zc,true_or,or_true]
   . right;left;simpa only [c9] using (zt a b e f i o h2).2
   . right;right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) m q (fun x hx=>zg x (by simp [hx])) h3
 have zo:∀ j e,
   ws=e.reverse++j ->
   (i5 z2 m60 r true n sz ls pz ws j e (a9 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   U7 t z1 (e7 j) e (a9 e) (a7 e)=true:=by
  intro j;induction j with
  | nil=>intro _ _ h;cases h
  | cons a v ih =>
   intro e o h;simp only [i5,e6,e1,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d9,or_eq_true];rcases h with h1 | h2
   . left;have zj:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zu:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [zj] at h1;rw [zj,zu];exact zn a e v [] (by simpa using o) h1
   . right;rw [p] at h2;rw [p,z0];exact ih (a::e) (by simpa [ay,ax] using o) h2
 have zs:∀ j e,
   ws=e.reverse++j ->
   ls≠0 ->
   (i5 z2 m60 r true n sz ls pz ws j e (a9 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   U8 ls t z1 (e7 j) e (a9 e) (a7 e)=true:=by
  intro j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons a v ih =>
   intro e o m h;simp only [i5,e6,e1,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d9,or_eq_true];rcases h with h1 | h2
   . left;have zj:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zu:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [zj] at h1;rw [zj,zu];rw [e1]
     by_cases zm:beq a.tt ls=true
     . simp only [zm,↓reduceIte];exact zn a e v [] (by simpa using o) h1
     . simp only [zm,false_eq_true,↓reduceIte];have q:a.tt≠ls:=fun he=>zm (beq_eq.mpr he)
       cases zd:ble a.tt ls
       . simp only [zd,false_eq_true,↓reduceIte];exact xb a e v [] (by simpa using o) m q h1
       . simp only [zd,↓reduceIte];exact xa a e v [] (by simpa using o) m q (ble_eq.mp zd) h1
   . right;rw [p] at h2;rw [p,z0];exact ih (a::e) (by simpa [ay,ax] using o) m h2
 have zv:∀ j e,
   ws=e.reverse++j ->
   ls≠0->(∀ x ∈ j,x.tt≠ls) ->
   (i5 z2 m60 r true n sz ls pz ws j e (a9 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   U9 ls t z1 (e7 j) e (a9 e) (a7 e)=true:=by
  intro j;induction j with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zk ih =>
   intro e o m zg h;have zr:a2.tt≠ls:=zg a2 (by simp);have zf:∀ x ∈ zk,x.tt≠ls:=fun x hx=>zg x (by simp [hx]);simp only [i5,e6,e1,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d9,or_eq_true];rcases h with h1 | h2
   . left;have zj:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zu:a7 e=lor (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     rw [zj] at h1;rw [zj,zu]
     cases zd:ble a2.tt ls
     . simp only [zd,false_eq_true,↓reduceIte];exact zy a2 e zk [] (by simpa using o) m zr zf h1
     . simp only [zd,↓reduceIte];exact zx a2 e zk [] (by simpa using o) m zr (ble_eq.mp zd) zf h1
   . right;rw [p] at h2;rw [p,z0];exact ih (a2::e) (by simpa [ay,ax] using o) m zf h2
 intro h;rw [e1]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zo ws [] rfl h
 . simp only [h0,false_eq_true,↓reduceIte];have m:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a v =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [e1]
    by_cases zm:beq a.tt ls=true
    . simp only [zm,↓reduceIte];rw [d9,or_eq_true];simp only [i5,e6,e1,any_append,or_eq_true] at h;rcases h with h1 | h2
      . left;exact zn a [] v [] rfl h1
      . right;have xc:a9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xd:a7 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zz:lor 0 a.s1=a9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zw:a.tt ∉ v.map J.tt:=(List.nodup_cons.mp x1).1
        have zf:∀ x ∈ v,x.tt≠ls:=fun x hx he =>
         zw (mem_map.mpr ⟨x,hx,he.trans (beq_eq.mp zm).symm⟩)
        rw [zz] at h2;rw [<- xc,<- xd];exact zv v [a] rfl m zf h2
    . simp only [zm,false_eq_true,↓reduceIte];exact zs (a::v) [] rfl m h
lemma Ho (pz k ls:ℕ) (q r:J->Bool->J->Bool->ℕ->ℕ->List J->List J->d8->ℕ->Bool) (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e4->ℕ->Bool) (hA:∀ a b h e f j tt, q a (beq (land (sub pz a.c) k) k) b (beq (land (sub pz b.c) k) k) h (a9 j) e f (f7 pz k j) tt = fAnd a b h (a9 j) (lor (a7 e) (a7 f)) (a7 j) e f (e7 j) tt) (hO:∀ a b h e f j tt, r a (beq (land (sub pz a.c) k) k) b (beq (land (sub pz b.c) k) k) h (a9 j) e f (f7 pz k j) tt = fOr a b h (a9 j) (lor (a7 e) (a7 f)) (a7 j) e f (e7 j) tt) (ws:List J) : M3 ls q r (f7 pz k ws)=B2 ls fAnd fOr (e7 ws):=by
 have p:∀ (x:J) (xs:List J),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact bh _ _
 have n:∀ (e f:List J) (b:J),lor (lor (a7 e) (a7 f)) b.s0=lor (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s0=a7 e|||(b.s0|||a7 f);rw [bg,bh (a7 f) b.s0]
 have z1:∀ e:List J,a7 e=lor (a7 e) (a7 []):=fun e=>by change a7 e=a7 e|||0;simp
 have zb:∀ a:J,a.s0=a7 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let ck (w:J):=beq (land (sub pz w.c) k) k
 let iF (a:J) (ka:Bool) (e:List J) (i:d8):=d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>Bool.rec (Bool.rec (ih (b::f) (lor h b.s1)) true (r a ka b kb h m e f j (lor a.tt b.tt))) true (q a ka b kb h m e f j (land a.tt b.tt))) i
 let iL (a:J) (ka:Bool) (e:List J) (i:d8):=d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>Bool.rec (ih (b::f) (lor h b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (r a ka b kb h m e f j tt) false (ble tt ls)) (Bool.rec (r a ka b kb h m e f j (lor a.tt b.tt)) true (q a ka b kb h m e f j (land a.tt b.tt))) (beq b.tt ls))) i
 let iG (a:J) (ka:Bool) (e:List J) (i:d8):=d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>Bool.rec (Bool.rec (ih (b::f) (lor h b.s1)) true (r a ka b kb h m e f j (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (q a ka b kb h m e f j tt) false (ble tt ls)) false (ble b.tt ls)) (q a ka b kb h m e f j (land a.tt b.tt)) (beq b.tt ls))) i
 let iLN (a:J) (ka:Bool) (e:List J) (i:d8):=d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>Bool.rec (ih (b::f) (lor h b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (r a ka b kb h m e f j tt) false (ble tt ls))) i
 let iGN (a:J) (ka:Bool) (e:List J) (i:d8):=d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>Bool.rec (Bool.rec (ih (b::f) (lor h b.s1)) true (r a ka b kb h m e f j (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (q a ka b kb h m e f j tt) false (ble tt ls)) false (ble b.tt ls))) i
 have t:∀ a e i f h,iF a (ck a) e (f7 pz k i) f h=K2 fAnd fOr a e (e7 i) f h (lor (a7 e) (a7 f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iF,ck,f7,e7,K2] at ih ⊢;rw [hA,hO,n,ih (b::f) (lor h b.s1)];rfl
 have z2:∀ a e i f h,iL a (ck a) e (f7 pz k i) f h=R3 ls fAnd fOr a e (e7 i) f h (lor (a7 e) (a7 f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iL,ck,f7,e7,R3] at ih ⊢;rw [hA,hO,n,ih (b::f) (lor h b.s1)];rfl
 have za:∀ a e i f h,iG a (ck a) e (f7 pz k i) f h=R2 ls fAnd fOr a e (e7 i) f h (lor (a7 e) (a7 f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iG,ck,f7,e7,R2] at ih ⊢;rw [hA,hO,n,ih (b::f) (lor h b.s1)];rfl
 have z:∀ a e i f h,iLN a (ck a) e (f7 pz k i) f h=N8 ls fOr a e (e7 i) f h (lor (a7 e) (a7 f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iLN,ck,f7,e7,N8] at ih ⊢;rw [hO,n,ih (b::f) (lor h b.s1)];rfl
 have z0:∀ a e i f h,iGN a (ck a) e (f7 pz k i) f h=N7 ls fAnd fOr a e (e7 i) f h (lor (a7 e) (a7 f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iGN,ck,f7,e7,N7] at ih ⊢;rw [hA,hO,n,ih (b::f) (lor h b.s1)];rfl
 have y:∀ i e l,d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a ka _ o ih e l=>Bool.rec (ih (a::e) (lor l a.s1)) true (iF a ka e o [] l)) (f7 pz k i) e l=U7 fAnd fOr (e7 i) e l (a7 e):=by
  intro i;induction i with | nil=>intro _ _;rfl | cons a o ih=>intro e l;dsimp only [f7,e7,U7];rw [t,p,<- z1 e,ih (a::e) (lor l a.s1)]
 have v:∀ i e l,d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a ka _ o ih e l=>Bool.rec (ih (a::e) (lor l a.s1)) true (Bool.rec (Bool.rec (iG a ka e o [] l) (iL a ka e o [] l) (ble a.tt ls)) (iF a ka e o [] l) (beq a.tt ls))) (f7 pz k i) e l=U8 ls fAnd fOr (e7 i) e l (a7 e):=by
  intro i;induction i with | nil=>intro _ _;rfl | cons a o ih=>intro e l;dsimp only [f7,e7,U8];rw [za,z2,t,p,<- z1 e,ih (a::e) (lor l a.s1)]
 have u:∀ i e l,d8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a2 ka2 _ s ih e l=>Bool.rec (ih (a2::e) (lor l a2.s1)) true (Bool.rec (iGN a2 ka2 e s [] l) (iLN a2 ka2 e s [] l) (ble a2.tt ls))) (f7 pz k i) e l=U9 ls fAnd fOr (e7 i) e l (a7 e):=by
  intro i;induction i with | nil=>intro _ _;rfl | cons a2 s ih=>intro e l;dsimp only [f7,e7,U9];rw [z0,z,p,<- z1 e,ih (a2::e) (lor l a2.s1)]
 unfold M3 B2;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a o=>change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=_;have hF:=t a [] o [] 0;dsimp only [iF,ck] at hF;rw [v (a::o) [] 0,u o [a] a.s1,hF,<- zb a];rfl
 . exact y ws [] 0
lemma aX (m60 f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a:J) (ka:Bool) (b:J) (kb:Bool) (l h:ℕ) (k m:List J) (i:d8) (tt:ℕ) : Bool.rec (Bool.rec (L0 m60 f e pz j ws a b l h k m i tt) (x9 m60 f e pz j ws a b b l h k m i tt) kb) (Bool.rec (x9 m60 f e pz j ws a b a l h k m i tt) (p9 m60 f e pz false j ws a true b true l h k m i tt) kb) ka = p9 m60 f e pz false j ws a ka b kb l h k m i tt:=by
 cases ka <;> cases kb <;> simp [L0,x9,p9,e1,o2]
lemma bI (k m60 f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a:J) (ka:Bool) (b:J) (kb:Bool) (m h:ℕ) (l n:List J) (i:d8) (tt:ℕ) : Bool.rec (Bool.rec (L2 k m60 f e pz j ws a b m h l n i tt) (y0 k m60 f e pz j ws a b b m h l n i tt) kb) (Bool.rec (y0 k m60 f e pz j ws a b a m h l n i tt) (q0 k m60 f e pz false j ws a true b true m h l n i tt) kb) ka = q0 k m60 f e pz false j ws a ka b kb m h l n i tt:=by
 cases ka <;> cases kb <;> simp [L2,y0,q0,e1,o2]
lemma Hq (o m60 f e p ls pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) : H6 o m60 f e p ls pz i ws (f7 pz f ws) = M3 ls (p9 m60 f e pz (beq p m60) i ws) (q0 o m60 f e pz (beq p m60) i ws) (f7 pz f ws):=by
 unfold H6
 cases h:beq p m60
 . change Bl o m60 f e ls pz i ws (f7 pz f ws)=_
   have h1:Bl o m60 f e ls pz i ws (f7 pz f ws) =
    M3 ls
     (fun a ka b kb m j l n k tt =>
      Bool.rec
       (Bool.rec
        (L0 m60 f e pz i ws a b m j l n k tt)
        (x9 m60 f e pz i ws a b b m j l n k tt) kb)
       (Bool.rec
        (x9 m60 f e pz i ws a b a m j l n k tt)
        (p9 m60 f e pz false i ws a true b true m j l n k tt) kb) ka)
     (fun a ka b kb m j l n k tt =>
      Bool.rec
       (Bool.rec
        (L2 o m60 f e pz i ws a b m j l n k tt)
        (y0 o m60 f e pz i ws a b b m j l n k tt) kb)
       (Bool.rec
        (y0 o m60 f e pz i ws a b a m j l n k tt)
        (q0 o m60 f e pz false i ws a true b true m j l n k tt) kb) ka)
     (f7 pz f ws):=rfl
   rw [h1]
   have hA:(fun a ka b kb m j l n k tt =>
     Bool.rec
      (Bool.rec
       (L0 m60 f e pz i ws a b m j l n k tt)
       (x9 m60 f e pz i ws a b b m j l n k tt) kb)
      (Bool.rec
       (x9 m60 f e pz i ws a b a m j l n k tt)
       (p9 m60 f e pz false i ws a true b true m j l n k tt) kb) ka) =
     p9 m60 f e pz false i ws:=by
    funext a ka b kb m j l n k tt;exact aX ..
   have hO:(fun a ka b kb m j l n k tt =>
     Bool.rec
      (Bool.rec
       (L2 o m60 f e pz i ws a b m j l n k tt)
       (y0 o m60 f e pz i ws a b b m j l n k tt) kb)
      (Bool.rec
       (y0 o m60 f e pz i ws a b a m j l n k tt)
       (q0 o m60 f e pz false i ws a true b true m j l n k tt) kb) ka) =
     q0 o m60 f e pz false i ws:=by
    funext a ka b kb m j l n k tt;exact bI ..
   rw [hA,hO]
 . rfl
abbrev f8 (guard:ℕ) (isOr:Bool) (a b:J):J :=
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
abbrev A9 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (isOr:Bool) (a b:J) (pre mid post:List J):Bool :=
 f2 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (f2 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    f2 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    f2 (xor zlo zhi) fun zs1 =>
    f2 (land zlo zs1) fun zs0 =>
    f2 (lor (lor (lor (a7 pre) (a7 mid)) (a7 post)) zs0) fun base0 =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     Bool.rec (Bool.rec (Bool.rec false (f2 (sub pz0 b.c) fun pzb=>Bool.rec false (Bool.rec false (f2 (xor zs1 zs0) fun za0=>Bool.rec (i7 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f0 mid (i9 (e7 post)) fun m=>f0 pre m fun r=>next tt pzb (nw::b::r)) (i8 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f0 mid (i9 (e7 post)) fun m=>f0 pre m fun r=>next tt pzb (nw::b::r)) isOr) (Bool.rec (l8 tt ws) (l9 cell tt ws) isOr)) (beq (land pzb guard) guard)) (beq (lor base0 b.s0) m60)) true (Bool.rec false (f2 (sub pz0 a.c) fun pza=>Bool.rec false (Bool.rec false (f2 (xor zs1 zs0) fun za0=>Bool.rec (i7 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f0 mid (i9 (e7 post)) fun m=>f0 pre m fun r=>next tt pza (nw::a::r)) (i8 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f0 mid (i9 (e7 post)) fun m=>f0 pre m fun r=>next tt pza (nw::a::r)) isOr) (Bool.rec (l8 tt ws) (l9 cell tt ws) isOr)) (beq (land pza guard) guard)) (beq (lor base0 a.s0) m60))) true (f2 (lor (lor (a9 pre) (a9 mid)) (a9 post)) fun other1=>Bool.rec false (f2 (xor zs1 zs0) fun za0=>Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec (i7 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f0 mid (i9 (e7 post)) fun m=>f0 pre m fun r=>next tt pz0 (nw::r)) (i8 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f0 mid (i9 (e7 post)) fun m=>f0 pre m fun r=>next tt pz0 (nw::r)) isOr) (Bool.rec (l8 tt ws) (l9 cell tt ws) isOr)) (T1 m60 zs0 zs1 za0 pre mid (e7 post))) (Bool.rec (beq (lor other1 za0) m60) true (beq (lor other1 zs0) m60))) (beq (lor other1 zs1) m60)))
   (beq (land pz0 guard) guard)
abbrev B0 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (isOr:Bool) (a b:J) (pre mid post:List J):Bool :=
 f2 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (f2 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    f2 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    f2 (xor zlo zhi) fun zs1 =>
    f2 (lor (lor (lor (a9 pre) (a9 mid)) (a9 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->List J->Bool):Bool :=
      Bool.rec false (f2 (land zlo zs1) fun zs0=>f2 (xor zs1 zs0) fun za0=>Bool.rec (i7 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f0 mid (i9 (e7 post)) fun m=>f0 pre m fun r=>k nw r) (i8 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>f0 mid (i9 (e7 post)) fun m=>f0 pre m fun r=>k nw r) isOr) (Bool.rec (l8 tt ws) (l9 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (f2 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (q3 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (f2 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (f2 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma dX (n m60 e f sz ls pz:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J) (zg:succ sz=f) : H6 n m60 e (shiftRight e 5) (a7 ws) ls pz l ws (f7 pz e ws)=true ->
   (i5 n m60 e true f sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have z2:ble (sub sz 1) f=true:=ble_eq.mpr (by change sz - 1<=f;omega);have z1:ble sz f=true:=ble_eq.mpr (by omega);have z0:ble (succ sz) f=true:=ble_eq.mpr (by omega);have zc:beq sz f=false:=by cases h:beq sz f with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zb:beq (succ sz) f=true:=beq_eq.mpr zg;have za:beq (succ (succ sz)) f=false:=by cases h:beq (succ (succ sz)) f with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (o:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   i1 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if o then q0 n m60 e (shiftRight e 5) pz (beq (a7 ws) m60) l ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (a9 j) (a9 k)) (a9 i) j k (f7 pz e i) (lor a.tt b.tt)
    else p9 m60 e (shiftRight e 5) pz (beq (a7 ws) m60) l ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (a9 j) (a9 k)) (a9 i) j k (f7 pz e i) (land a.tt b.tt))=true ->
   (j6 n m60 e true f sz ls pz ws a b a.s1 b.s1 (lor (a9 j) (a9 k)) (g9 j k i) i o).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro o a b j k i q m h
  cases o <;> (
   simp only [p9,q0,false_eq_true,↓reduceIte] at m h;obtain ⟨zh,h⟩:=g0 h;rw [d9,d9,d9,or_eq_true,or_eq_true,or_eq_true] at h;unfold j6
   simp only [false_eq_true,↓reduceIte,m,zh,ac,z2,z1,z0,zc,zb,za,
    ad,ae,af,ag,ah,ai,
    l4,any_append,k9,l3,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g0 h1
     first | unfold M1 at h1 | unfold M5 at h1
     obtain ⟨hf,h1⟩:=g0 h1;simp only [l4] at hb
     (first | unfold i7 at h1 | unfold i8 at h1)
     simp only [k3,n5] at h1;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,k9,l3,or_eq_true];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=g0 h2;obtain ⟨hb,h2⟩:=g0 h2;simp only [l4] at hb
     first | unfold D7 at h2 | unfold D9 at h2
     obtain ⟨zf,h2⟩:=g0 h2;obtain ⟨u,h2⟩:=g0 h2;simp only [l4] at u;obtain ⟨p,h2⟩:=g0 h2;obtain ⟨hf,h2⟩:=g0 h2
     (first | unfold i7 at h2 | unfold i8 at h2);simp only [k3,n5] at h2
     simp only [hf,ac,false_eq_true,↓reduceIte,any_append,k9,l3,or_eq_true]
     first
     | (have hd:=A4 m60 (f8 e false a b) a j k (f7 pz e i);simp only [f8,false_eq_true,↓reduceIte,n5] at hd;rw [hd] at p)
     | (have hd:=A4 m60 (f8 e true a b) a j k (f7 pz e i);simp only [f8,false_eq_true,↓reduceIte,n5] at hd;rw [hd] at p)
     left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨zf,hb⟩,u⟩,and_eq_true_iff.mpr ⟨p,h2⟩⟩
   . obtain ⟨_,h3⟩:=g0 h3;obtain ⟨hb,h3⟩:=g0 h3;simp only [l4] at hb
     first | unfold D7 at h3 | unfold D9 at h3
     obtain ⟨ze,h3⟩:=g0 h3;obtain ⟨u,h3⟩:=g0 h3;simp only [l4] at u;obtain ⟨p,h3⟩:=g0 h3;obtain ⟨hf,h3⟩:=g0 h3
     (first | unfold i7 at h3 | unfold i8 at h3);simp only [k3,n5] at h3
     simp only [hf,ac,false_eq_true,↓reduceIte,any_append,k9,l3,or_eq_true]
     first
     | (have hd:=A4 m60 (f8 e false a b) b j k (f7 pz e i);simp only [f8,false_eq_true,↓reduceIte,n5] at hd;rw [hd] at p)
     | (have hd:=A4 m60 (f8 e true a b) b j k (f7 pz e i);simp only [f8,false_eq_true,↓reduceIte,n5] at hd;rw [hd] at p)
     left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨ze,hb⟩,u⟩,and_eq_true_iff.mpr ⟨p,h3⟩⟩
   . obtain ⟨zd,h4⟩:=g0 h4;have z:a7 ws=m60:=beq_eq.mp zd
     first | unfold Bf at h4 | unfold Bh at h4
     obtain ⟨y,h4⟩:=g0 h4;obtain ⟨x,h4⟩:=g0 h4;obtain ⟨hf,h4⟩:=g0 h4
     conv at x=>arg 1;arg 1;rw [<- z]
     (first | unfold i7 at h4 | unfold i8 at h4);simp only [k3,n5] at h4
     simp only [hf,ac,false_eq_true,↓reduceIte,any_append,k9,l3,or_eq_true]
     first
     | (have hc:=(S4 (f8 e false a b) a b j k i).symm;simp only [f8,false_eq_true,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at x)
     | (have hc:=(S4 (f8 e true a b) a b j k i).symm;simp only [f8,false_eq_true,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at x)
     right;exact and_eq_true_iff.mpr ⟨y,and_eq_true_iff.mpr ⟨x,h4⟩⟩)
 rw [Hq]
 rw [Ho pz e ls _ _
  (fun a b t r _ _ j k i tt=>p9 m60 e (shiftRight e 5) pz (beq (a7 ws) m60) l ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) t r j k (f7 pz e (i9 i)) tt)
  (fun a b t r _ _ j k i tt=>q0 n m60 e (shiftRight e 5) pz (beq (a7 ws) m60) l ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) t r j k (f7 pz e (i9 i)) tt)
  (fun a b t j k i tt=>by simp only [k8])
  (fun a b t j k i tt=>by simp only [k8])
  ws]
 exact Bc n m60 e f sz ls pz l ws _ _
  (fun a b j k i q m h=>v false a b j k i q m (by simpa only [k8,false_eq_true,↓reduceIte] using h))
  (fun a b j k i q m h=>v true a b j k i q m (by simpa only [k8,↓reduceIte] using h))
lemma dW (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) : N1 o m60 f (shiftRight f 5) ls pz m ws (e7 ws)=true ->
   (i5 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (sub e 1) e=true:=ble_eq.mpr (by change e - 1<=e;omega);have x:ble e e=true:=ble_eq.mpr (le_refl _);have v:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have z0:beq e e=true:=beq_eq.mpr rfl;have z:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   i1 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   A9 o m60 f pz m ws n a b j k i=true ->
   (j6 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a9 j) (a9 k)) (g9 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [A9,false_eq_true,↓reduceIte] at l h;rw [c9] at h;obtain ⟨za,h⟩:=g0 h;rw [c9,c9,c9,c9,c9,d9,d9,or_eq_true,or_eq_true] at h;unfold j6
   simp only [false_eq_true,↓reduceIte,l,za,ac,y,x,v,z0,z,
    ad,ae,af,ag,ah,ai,
    l4,any_append,any_nil,k9,l3,or_eq_true]
   rcases h with h1 | h2 | h3
   . rw [c9] at h1;obtain ⟨hb,h1⟩:=g0 h1;simp only [l4] at hb;rw [c9] at h1;obtain ⟨t,h1⟩:=g0 h1;simp only [l4] at t;obtain ⟨u,h1⟩:=g0 h1;obtain ⟨hf,h1⟩:=g0 h1
     (first | unfold i7 at h1 | unfold i8 at h1);simp only [c9,k3,k8] at h1
     simp only [hf,ac,false_eq_true,↓reduceIte,any_append,any_nil,k9,l3,or_eq_true,bi]
     first
     | (have hd:=S7 m60 (f8 f false a b) j k (e7 i);simp only [f8,false_eq_true,↓reduceIte,k8] at hd;rw [hd] at u)
     | (have hd:=S7 m60 (f8 f true a b) j k (e7 i);simp only [f8,false_eq_true,↓reduceIte,k8] at hd;rw [hd] at u)
     rw [d9] at t;left;left;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨hb,t⟩,and_eq_true_iff.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=g0 h2;rw [c9] at h2;obtain ⟨z2,h2⟩:=g0 h2;obtain ⟨hf,h2⟩:=g0 h2;rw [c9] at h2;(first | unfold i7 at h2 | unfold i8 at h2);simp only [c9,k3,k8] at h2;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,any_nil,k9,l3,or_eq_true,bi]
     first
     | (have hc:=(A5 (f8 f false a b) a j k i).symm;simp only [f8,false_eq_true,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(A5 (f8 f true a b) a j k i).symm;simp only [f8,false_eq_true,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact and_eq_true_iff.mpr ⟨z2,and_eq_true_iff.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=g0 h3;rw [c9] at h3;obtain ⟨z1,h3⟩:=g0 h3;obtain ⟨hf,h3⟩:=g0 h3;rw [c9] at h3;(first | unfold i7 at h3 | unfold i8 at h3);simp only [c9,k3,k8] at h3;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,any_nil,k9,l3,or_eq_true,bi]
     first
     | (have hc:=(A5 (f8 f false a b) b j k i).symm;simp only [f8,false_eq_true,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(A5 (f8 f true a b) b j k i).symm;simp only [f8,false_eq_true,↓reduceIte] at hc;rw [hc] at p)
     right;exact and_eq_true_iff.mpr ⟨z1,and_eq_true_iff.mpr ⟨p,h3⟩⟩)
 unfold N1
 exact Bc o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [A9,c9,false_eq_true,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [A9,c9,↓reduceIte] using h))
lemma dY (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) (hsz:succ sz < e) : N2 o m60 i (shiftRight i 5) ls pz (beq (succ (succ sz)) e) m ws (e7 ws)=true ->
   (i5 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have u:ble sz e=true:=ble_eq.mpr (by omega);have t:ble (succ sz) e=true:=ble_eq.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have x:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   i1 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   B0 o m60 i e sz pz m ws n a b k l f=true ->
   (j6 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (a9 k) (a9 l)) (g9 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [B0,false_eq_true,↓reduceIte] at j h;rw [c9] at h;obtain ⟨z1,h⟩:=g0 h;rw [c9,c9,c9,c9,d9,d9,d9,or_eq_true,or_eq_true,or_eq_true] at h;unfold j6
   simp only [false_eq_true,↓reduceIte,j,z1,ac,v,u,t,y,x,
    ad,ae,af,ag,ah,ai,
    l4,any_append,k9,l3,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g0 h1;obtain ⟨hf,h1⟩:=g0 h1;simp only [l4] at hb;rw [c9,c9] at h1;(first | unfold i7 at h1 | unfold i8 at h1);simp only [c9,k3,k8] at h1;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,k9,l3,or_eq_true];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=g0 h2;simp only [l4] at hb;rw [c9] at h2;obtain ⟨z0,h2⟩:=g0 h2;obtain ⟨hf,h2⟩:=g0 h2;rw [c9,c9] at h2;(first | unfold i7 at h2 | unfold i8 at h2);simp only [c9,k3,k8] at h2;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,k9,l3,or_eq_true];left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=g0 h3;simp only [l4] at hb;rw [c9] at h3;obtain ⟨z,h3⟩:=g0 h3;obtain ⟨hf,h3⟩:=g0 h3;rw [c9,c9] at h3;(first | unfold i7 at h3 | unfold i8 at h3);simp only [c9,k3,k8] at h3;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,k9,l3,or_eq_true];left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨z,hb⟩,h3⟩
   . rw [c9] at h4;obtain ⟨r,h4⟩:=g0 h4;obtain ⟨hf,h4⟩:=g0 h4;rw [c9,c9] at h4;(first | unfold i7 at h4 | unfold i8 at h4);simp only [c9,k3,k8] at h4;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,k9,l3,or_eq_true];right;rw [and_eq_true];refine ⟨r,?_⟩
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=g0 h4;exact and_eq_true_iff.mpr ⟨z2,h4⟩)
 unfold N2
 exact Bc o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [B0,c9,false_eq_true,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [B0,c9,↓reduceIte] using h))
lemma dM (i target m m60 f k2:ℕ) (p:Bool×h7) : j7 i target m m60 f (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true -> (u5 target p.2.ws||(w3 i m60 f (succ (succ k2)) p).any
    (fun q=>j7 i target m m60 f (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold j7 w3;simp only [s,false_eq_true,↓reduceIte,ad,ag,S9];unfold T8;simp only [c9,d9,U1,m1,or_eq_true];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=g0 e;obtain ⟨o,e⟩:=g0 e;simp only [o,↓reduceIte,List.any_map,bk]
     cases n:beq (g6 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [n] at e
       have x:g6 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g6 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw [beq_eq.mpr he] at n;cases n
        omega
       rw [Hw i m60 f (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [beq_eq.mp n];rw [T0 i m60 f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold j7 w3;simp only [s,↓reduceIte,ac,ah,S9];unfold U2;simp only [c9,d9,U1,Iq,Im,m1,or_eq_true];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=g0 e;have hle_all:g6 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (g6 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [j] at e;simp only [j,↓reduceIte,false_eq_true,any_append,List.any_map,bk,or_eq_true]
       have hneT:g6 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw [beq_eq.mpr he] at j;cases j
       cases l:beq (g6 p.2.ws) (succ (succ (succ k2)))
       . rw [l] at e
         have hne0:g6 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw [beq_eq.mpr he] at l;cases l
         cases k:beq (succ (g6 p.2.ws)) (succ (succ (succ k2)))
         . rw [k] at e;rw [or_eq_true] at e
           have hne1:succ (g6 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw [beq_eq.mpr he] at k;cases k
           have v:succ (g6 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases e with hb | hu
           . left;exact dY i m60 f (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Bd i m60 f (d4 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [or_eq_true] at e;have t:succ (g6 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases e with hb | hu
           . left;exact dX i m60 f (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [m1] using hb)
           . right;exact Bd i m60 f (d4 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [or_eq_true] at e;have u:g6 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases e with hb | hu
         . left;rw [u];exact dW i m60 f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (succ (g6 p.2.ws)) (succ (succ (succ k2))):=by
            cases y:ble (succ (g6 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp y;omega
           exact Bd i m60 f (d4 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=g0 e;simp only [j,o,↓reduceIte,List.any_map,bk];rw [beq_eq.mp j];rw [T0 i m60 f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
lemma aV (f target i m60 e k2:ℕ) (ps:List (Bool×h7))
  (k:ps.all (fun p=>!u5 target p.2.ws)=true)
  (j:(ps.flatMap (w3 f m60 e (succ (succ k2)))).all
   (fun q=>!j7 f target i m60 e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j7 f target i m60 e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:u5 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:j7 f target i m60 e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=dM f target i m60 e k2 p h;rw [hg,ah,bj] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (w3 f m60 e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
lemma bD (h target f m60 e k2:ℕ) (rs:List h7)
  (j:rs.all (fun s=>!u5 target s.ws)=true)
  (i:(rs.flatMap (fun s=>w3 h m60 e (succ (succ k2)) (true,s))).all
   (fun q=>!j7 h target f m60 e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j7 h target f m60 e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=aV h target f m60 e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def f1 (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def x3 (m60 e f k:ℕ) (l:List J):Bool:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub f (f1 l)) e) e&&beq (d4 (!beq l.length (k+1)) l) m60&&(if beq l.length k then q3 m60 l else true)
end FastEval
section Soundness
def M8 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,b7 x l<=1/\(b7 x l=1->P l)
structure e0 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q7 pairs w.tt
 hhi:w.hi=q6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:M8 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:M8 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m7 lanes.length^^^w.c
lemma m4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (hw:e0 M pairs lanes w) :
  M8 w.c lanes.length (fun l=>f6 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r7 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,n8];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Bq i f;refine ⟨h1,fun he=>(t8 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma m6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (hw:e0 M pairs lanes w) (r:ℕ) : w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,aj,au,r9,r8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma m3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (hw:e0 M pairs lanes w) (r:ℕ) : w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,au,r9,r8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma v5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (hw:e0 M pairs lanes w) (r:ℕ) : w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,au,aj,au,r9,r8]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma cQ {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (hw:e0 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply aq;intro r;simp only [ak,au,aj]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma eN {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} (ha:e0 M pairs lanes a) (hb:e0 M pairs lanes b) : let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  e0 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m7 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q9,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,eJ]
 . rw [ha.hhi,hb.hhi,eG]
 . refine ⟨r7 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [n8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Bq u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q9];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨t6 ha.hb.1,fun l hl=>?_⟩;rw [t9];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=U0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q9,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma fF {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} (ha:e0 M pairs lanes a) (hb:e0 M pairs lanes b) : let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  e0 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m7 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [t0,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,fC]
 . rw [ha.hhi,hb.hhi,eR]
 . refine ⟨t6 ha.ha.1,fun l hl=>?_⟩;rw [t9];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=U0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [t0,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r7 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [n8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Bq u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [t0];rcases h2 he with h | h
   . rw [uP h,bh,A6 (by rw [al,Nat.and_self])]
   . rw [vP h,A6 (by rw [al,Nat.and_self])]
lemma eO {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J} (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true) (e:∀ p ∈ lanes,p.1&&&M=p.1) (ha:e0 M pairs lanes a) : let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  e0 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aq;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [aj,au] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,eK (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,eH (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply aq;intro r;simp only [au]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aq;intro r;simp only [aj,au,ar,r9,r8]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply aq;intro r;simp only [au]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [L6 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [L6 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,bh]
 . exact ha.hnc
lemma dD {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} {pz:ℕ} (z:∀ p ∈ lanes,p.1≠0) (ha:e0 M pairs lanes a) (hb:e0 M pairs lanes b) (m:pz < 64^lanes.length) (f:∀ l < lanes.length,32<=b7 pz l) (u:∀ l < lanes.length,b7 pz l<=62) (q:Bool) : (if q then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc))) = (pz+(a.c&&&b.c)) - ((if q then a.a&&&b.a else a.a|||b.a)|||(if q then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),e0 M pairs lanes w->∀ l < lanes.length,¬(b7 w.a l=1/\b7 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z0:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z _ z0 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Hz (Aw _) (m4 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Hz (Aw _) (m4 hb).1;have v:a.c < 64^lanes.length:=(m4 ha).1;have hbc_lt:b.c < 64^lanes.length:=(m4 hb).1
 have j:=Al lanes.length pz (a.c&&&b.c) m (t6 v) (fun l hl=>by
  rw [t9];have:=u l hl;have:=((m4 ha).2 l hl).1;have:=((m4 hb).2 l hl).1;have:=(U0 (by omega:b7 a.c l<=1) (by omega:b7 b.c l<=1)).1;omega)
 cases q <;> simp only [↓reduceIte,false_eq_true,i0,i2]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=r7 (t6 ha.ha.1) (t6 hb.ha.1);have k:zc < 64^lanes.length:=r7 (r7 ha.ha.1 hb.ha.1) (t6 ha.hb.1)
   have e:∀ l < lanes.length,b7 d l<=1/\b7 d l+b7 (a.c&&&b.c) l=b7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=cS h1 h2 h3 h4 h5 h6
    have s:b7 a.nc l=1^^^(b7 a.a l|||b7 a.b l):=by
     rw [ha.hnc,ha.hc,M0,K9 _ _ hl,n8]
    have r:b7 b.nc l=1^^^(b7 b.a l|||b7 b.b l):=by
     rw [hb.hnc,hb.hc,M0,K9 _ _ hl,n8]
    have y:b7 a.c l=b7 a.a l|||b7 a.b l:=by rw [ha.hc,n8]
    have x:b7 b.c l=b7 b.a l|||b7 b.b l:=by rw [hb.hc,n8]
    simpa [d,zc,n8,t9,s,r,y,x] using t
   have i:=l6 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=l6 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Hm lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b7 (pz - d) l=b7 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=r7 (t6 ha.hb.1) (t6 hb.hb.1);have k:zc < 64^lanes.length:=r7 (t6 ha.ha.1) (r7 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,b7 d l<=1/\b7 d l+b7 (a.c&&&b.c) l=b7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=dB h1 h2 h3 h4 h5 h6
    have s:b7 a.nc l=1^^^(b7 a.a l|||b7 a.b l):=by
     rw [ha.hnc,ha.hc,M0,K9 _ _ hl,n8]
    have r:b7 b.nc l=1^^^(b7 b.a l|||b7 b.b l):=by
     rw [hb.hnc,hb.hc,M0,K9 _ _ hl,n8]
    have y:b7 a.c l=b7 a.a l|||b7 a.b l:=by rw [ha.hc,n8]
    have x:b7 b.c l=b7 b.a l|||b7 b.b l:=by rw [hb.hc,n8]
    simpa [d,zc,n8,t9,s,r,y,x] using t
   have i:=l6 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=l6 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Hm lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b7 (pz - d) l=b7 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma aY {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} (ha:e0 M pairs lanes a) (hb:e0 M pairs lanes b) (e:Bool) : ∀ l < lanes.length, let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b7 (a.c&&&b.c) l<=b7 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,false_eq_true,t9,n8]
 . exact bO h1 h2 h3 h4
 . exact bW h1 h2 h3 h4
lemma eC (M p q a b z:ℕ) (hz:z ∈ e5 M a b) (hd:z.testBit p≠z.testBit q) : a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e5,aF,az,aN] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [aj,ak] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma eM (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true) (a z:ℕ) (hz:z ∈ f4 M a) (hd:z.testBit p≠z.testBit q) : a.testBit p≠a.testBit q:=by
 simp only [f4,aF,aN] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [au,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma G9 (M p q a b z:ℕ) (hz:z ∈ e5 M a b) (hd:z.testBit p=true/\z.testBit q=false) : (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e5,aF,az,aN] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [aj,ak] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma dT (M p q a b z:ℕ) (hz:z ∈ e5 M a b) (hd:z.testBit p=false/\z.testBit q=true) : (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e5,aF,az,aN] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [aj,ak] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma G3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {nu:ℕ} {zs:List ℕ} {ws:List J} (i:∀ w ∈ ws,e0 M pairs lanes w) (h:i6 (e5 M) (f4 M) target nu zs (ws.map J.tt).toFinset) : d4 true ws=2^pairs.length - 1:=by
 apply aq;intro r;rw [l7,ar]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,bj];have e:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=aO (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (eC M pairs[r].1 pairs[r].2) (eM M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [m3 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e6 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s1.testBit r=true at f;rw [m3 (i w hw)] at f;simp [hr] at f
lemma Aq {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,e0 M pairs lanes w) (h:i6 (e5 M) (f4 M) target 0 zs (ws.map J.tt).toFinset) : d4 false ws=2^pairs.length - 1:=by
 apply aq;intro r;rw [l7,ar]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,bj];have i:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=aP (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (G9 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [m6 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at e;rw [m6 (f w hw)] at e;simp [hr] at e
lemma D4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {k nu:ℕ} {zs:List ℕ} {ws:List J} (m:(ws.map J.tt).Nodup) (j:∀ w ∈ ws,e0 M pairs lanes w) (h:i6 (e5 M) (f4 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) (hc:ws.length=k+1) : d4 false ws=2^pairs.length - 1:=by
 have e:=n3 h;rw [bf m,List.length_map,hc] at e;have i:zs.length=k:=by omega
 apply aq;intro r;rw [l7,ar]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,bj];have l:=hp _ (List.getElem_mem hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Ap (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (G9 M pairs[r].1 pairs[r].2) h (by rw [bf m,List.length_map,hc,i])
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [m6 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at f;rw [m6 (j w hw)] at f;simp [hr] at f
lemma Ai {M target:ℕ} {pairs:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) : ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i6 (e5 M) (f4 M) target nu zs s->s.card=zs.length -> ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\ ∀ r (hr:r < pairs.length), (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/ (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ be _ hm);have l:=n3 t;rw [bc q] at l;have hs':s=insert a (insert b e):=by rw [hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw [hs'] at hc;simp only [length_cons] at hc;rcases m with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=Finset.card_insert_le b e;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc;have:=Finset.card_insert_le a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw [bc q];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=Ap (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (G9 M pairs[r].1 pairs[r].2) t k
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases G9 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at m;obtain ⟨j,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw [hs',bc (by simp [zl,j]),bc p]
      have k:(insert z e).card=zs.length:=by
       rw [bc q];simp only [length_cons] at hc;omega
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
            . subst v;rcases G9 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases dT M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [v,hw],z1⟩
        . have i:R' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',i.trans (fun u hu=>hs' ▸ by simp [hu]),f.trans (fun u hu=>hs' ▸ by simp [hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ be _ hm);have l:=n3 t;rw [bc q] at l;have hs':s=insert a e:=by rw [hs];ext x;simp
    have j:a ∉ e:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [length_cons] at hc;omega
    have zk:s.card=e.card+1:=by rw [hs',bc j]
    have k:(insert z e).card=zs.length+1:=by
     rw [bc q];simp only [length_cons] at hc;omega
    have zi:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have o:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=Ap (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (G9 M pairs[r].1 pairs[r].2) t k
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩;rw [zi,au,au,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma Hf {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (ws:List J) (i:∀ w ∈ ws,e0 M pairs lanes w) (R S:Finset ℕ) (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (s:Disjoint R S) (z0:∀ r (hr:r < pairs.length), (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/ (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) : q3 (2^pairs.length - 1) ws=true:=by
 rw [Bj,and_eq_true]
 set m60:=2^pairs.length - 1
 set e:=m60^^^g5 ws
 have z:∀ w ∈ ws,land e w.s0≠0->w.tt ∈ R:=by
  intro w hw p
  have z1:∃ r,(e&&&w.s0).testBit r=true:=by
   by_contra x;push Not at x
   apply p;apply aq;intro r;have h0:(e&&&w.s0).testBit r=false:=by cases hb:(e&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (x r)
   rw [i0,Nat.zero_testBit,h0]
  obtain ⟨r,f⟩:=z1;rw [aj,and_eq_true] at f;have m:=f.2;rw [m6 (i w hw)] at m
  split_ifs at m with hr
  rw [and_eq_true,Bool.not_eq_true'] at m;have k:w.s1.testBit r=true:=by rw [m3 (i w hw)];simp [hr,m.1,m.2]
  have l:(g5 ws).testBit r=false:=by
   have ho:=f.1;simp only [e,m60,au,ar,hr,decide_true] at ho
   cases hd:(g5 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z0 r hr with ⟨u,hu,h,j⟩ | ⟨u,hu,h,j⟩
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [m3 (i w' hw')];simp [hr,h,j]
    have q:=S6 ws r l w hw w' hw' k hw'_s1;exact q ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [m3 (i w' hw')];simp [hr,h,j]
    have q:=S6 ws r l w hw w' hw' k hw'_s1;rw [<- q,m.1] at h;cases h
 have y:∀ w ∈ ws,land e w.a0≠0->w.tt ∈ S:=by
  intro w hw p
  have z1:∃ r,(e&&&w.a0).testBit r=true:=by
   by_contra x;push Not at x
   apply p;apply aq;intro r;have h0:(e&&&w.a0).testBit r=false:=by cases hb:(e&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (x r)
   rw [i0,Nat.zero_testBit,h0]
  obtain ⟨r,f⟩:=z1;rw [aj,and_eq_true] at f;have n:=f.2;rw [v5 (i w hw)] at n
  split_ifs at n with hr
  rw [and_eq_true,Bool.not_eq_true'] at n;have k:w.s1.testBit r=true:=by rw [m3 (i w hw)];simp [hr,n.1,n.2]
  have l:(g5 ws).testBit r=false:=by
   have ho:=f.1;simp only [e,m60,au,ar,hr,decide_true] at ho
   cases hd:(g5 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z0 r hr with ⟨u,hu,h,j⟩ | ⟨u,hu,h,j⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [m3 (i w' hw')];simp [hr,h,j]
    have q:=S6 ws r l w hw w' hw' k hw'_s1;rw [<- q,n.1] at h;cases h
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [m3 (i w' hw')];simp [hr,h,j]
    have q:=S6 ws r l w hw w' hw' k hw'_s1;exact q ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw;unfold H3;rw [or_eq_true]
   by_cases h1:land e w.s0=0
   . exact Or.inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp s (z w hw h1) (y w hw h2)
 . rw [beq_eq];apply aq;intro r;rw [bZ,ar]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,bj];rcases z0 r hr with ⟨u,hu,h,j⟩ | ⟨u,hu,h,j⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));refine ⟨w,hw,?_⟩
       have t:beq (land e w.a0) 0=true:=beq_eq.mpr (by
        by_contra p;exact Finset.disjoint_left.mp s hu (y w hw p))
       unfold y7;simp only [t,↓reduceIte]
       by_cases v:beq (land e w.s0) 0=true
       . simp only [v,↓reduceIte];rw [m3 (i w hw)];simp [hr,h,j]
       . simp only [v,false_eq_true,↓reduceIte];rw [m6 (i w hw)];simp [hr,h,j]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));refine ⟨w,hw,?_⟩
       have v:beq (land e w.s0) 0=true:=beq_eq.mpr (by
        by_contra p;exact Finset.disjoint_right.mp s hu (z w hw p))
       unfold y7;simp only [v,↓reduceIte]
       by_cases t:beq (land e w.a0) 0=true
       . simp only [t,↓reduceIte];rw [m3 (i w hw)];simp [hr,h,j]
       . simp only [t,false_eq_true,↓reduceIte];rw [v5 (i w hw)];simp [hr,h,j]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(y7 e w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,o⟩:=List.any_eq_true.mp ha;unfold y7 at o
       split_ifs at o
       . rw [m3 (i w hw)] at o;simp [hr] at o
       . rw [v5 (i w hw)] at o;simp [hr] at o
       . rw [m6 (i w hw)] at o;simp [hr] at o
lemma Am {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {k nu:ℕ} {zs:List ℕ} {ws:List J} (l:(ws.map J.tt).Nodup) (j:∀ w ∈ ws,e0 M pairs lanes w) (h:i6 (e5 M) (f4 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) (hc:ws.length=k) : q3 (2^pairs.length - 1) ws=true:=by
 have f:=n3 h;rw [bf l,List.length_map,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=D4 hp l j h (Nat.le_refl _) (by omega);refine Hf ws j (ws.map J.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [l7,ar] at i;simp only [hr,decide_true,bj] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [m6 (j w hw)] at e;simp only [hr,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    Ai hp zs nu (ws.map J.tt).toFinset h (by rw [bf l,List.length_map,hc,o])
   exact Hf ws j R S hR hS m p
lemma cA {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {k nu:ℕ} {zs:List ℕ} {nw:J} {r:List J} (z:((nw::r).map J.tt).Nodup) (q:∀ w ∈ nw::r,e0 M pairs lanes w) (h:i6 (e5 M) (f4 M) target nu zs ((nw::r).map J.tt).toFinset) (hle:zs.length<=k) (hc:(nw::r).length=k) : (beq (lor (d4 true r) nw.s0) (2^pairs.length - 1) || beq (lor (d4 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=n3 h;rw [bf z,List.length_map,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=D4 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [l7,ar] at p;simp only [hi,decide_true,bj] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [m6 (q w hw)] at n;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at n;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Ai hp zs nu _ h (by rw [bf z,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,e0 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length<=i->(d4 true r).testBit i=false:=fun i hi=>by
  rw [l7];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [m3 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [or_eq_true,beq_eq,beq_eq]
 by_cases t:nw.tt ∈ R
 . left;apply aq;intro i;rw [i2,ak,ar]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,or_eq_true];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));rcases mem_cons.mp hw with rfl | f
       . right;rw [m6 e];simp [hi,m,l]
       . left;rw [l7,bj];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [m3 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));rcases mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp z0 t)
       . left;rw [l7,bj];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [m3 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),ah];rw [m6 e];simp [hi]
 . right;apply aq;intro i;rw [i2,ak,ar]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,or_eq_true];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));rcases mem_cons.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [l7,bj];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [m3 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));rcases mem_cons.mp hw with rfl | f
       . right;rw [v5 e];simp [hi,m,l]
       . left;rw [l7,bj];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [m3 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),ah];rw [v5 e];simp [hi]
lemma Hv {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {k nu:ℕ} {zs:List ℕ} {nw kw:J} {r:List J} (z1:((nw::kw::r).map J.tt).Nodup) (t:∀ w ∈ nw::kw::r,e0 M pairs lanes w) (h:i6 (e5 M) (f4 M) target nu zs ((nw::kw::r).map J.tt).toFinset) (hle:zs.length<=k) (hc:(nw::kw::r).length=k) : B7 (2^pairs.length - 1) (d4 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=n3 h;rw [bf z1,List.length_map,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=D4 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [l7,ar] at v;simp only [hi,decide_true,bj] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [m6 (t w hw)] at m;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at m;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Ai hp zs nu _ h (by rw [bf z1,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,e0 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length<=i->(d4 true r).testBit i=false:=fun i hi=>by
  rw [l7];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [m3 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (d4 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply aq;intro i;rw [i2,i2,ak,ak,ar]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,or_eq_true];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte,false_eq_true];rw [m6 e];simp [hi,p,o]
      . rcases mem_cons.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte,false_eq_true];rw [m6 f];simp [hi,p,o]
        . left;left;rw [l7,bj];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [m3 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,false_eq_true];rw [v5 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases mem_cons.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,false_eq_true];rw [v5 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [l7,bj];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [m3 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (Nat.le_of_not_lt hi),ah]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,false_eq_true]
    . rw [v5 e,v5 f];simp [hi]
    . rw [v5 e,m6 f];simp [hi]
    . rw [m6 e,v5 f];simp [hi]
    . rw [m6 e,m6 f];simp [hi]
 unfold B7;simp only [c9,d9,or_eq_true,beq_eq]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>Finset.disjoint_left.mp l z) (by simp) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>Finset.disjoint_left.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma Ar {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J} (k:(ws.map J.tt).Nodup) (h:i6 (e5 M) (f4 M) target nb.toNat zs (ws.map J.tt).toFinset) (t:zs.length<=1) : u6 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=S5 k h;simp [u6,d9,ha]
 | cons z zs =>
  have q:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [length_cons] at t;omega);subst q
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,v,rfl,hz⟩,j,hs,rfl⟩,f⟩ |
            ⟨o,⟨A,e,⟨a,rfl,hz⟩,j,hs,rfl⟩,f⟩⟩
  . change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ be _ hm)
    have n:e=∅:=by
     have hc:=congrArg Finset.card f;rw [bc l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have p:ws.length=2:=by
     rw [<- List.length_map J.tt,<- bf k,hs',Finset.card_pair v]
    match ws,p,hs' with
    | [x,y],_,hs' =>
     have i:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have r:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      simp only [az,aN] at hx hy;have s:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp k).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) s | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [e5,aF,az,aN] at hz;rcases r with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [u6,d9,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [u6,d9,or_eq_true,beq_eq,i0];left;rw [h1,h2,an,<- he]
       . simp only [u6,d9,or_eq_true,beq_eq,i2];right;rw [h1,h2,bh,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ be _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [bc l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=S5 k hs';simp only [f4,aF,aN] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [u6,d9,hx,u]
lemma Hp {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J} (xb:(ws.map J.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (x2:target≠0) (x1:target≠M) (h:i6 (e5 M) (f4 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) : y8 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aq;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [aj,au,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply aq;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [aj,ak,au] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length<=1
 . have zu:=Ar xb h h1
   cases ws with
   | nil=>simp [u6] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [y8,u6] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [u6,d9,or_eq_true,beq_eq] at zu;simp only [y8,c9,d9,or_eq_true,beq_eq];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [u6] at zu
 . have zw:zs.length=2:=by omega
   have zc:=n3 h;rw [bf xb,List.length_map,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have xt:∃ isU1 isU2 s1 i3,
      isU1.toNat+isU2.toNat<=nb.toNat /\
      q1 (e5 M) (f4 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      q1 (e5 M) (f4 M) isU2 s1 z2 i3/\i3={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨i3,⟨zh,zb⟩ | ⟨xs,zh,zb⟩⟩⟩ | ⟨xu,hs1,⟨i3,⟨zh,zb⟩ | ⟨xs,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,i3,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,i3,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,i3,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,i3,by cases nb <;> simp at xu xs,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,i3,zf,⟨A1,rest1,s,xi,hs0,rfl⟩,⟨A2,zp,o,xh,hs1,rfl⟩,zb⟩:=xt;have xp:z2 ∉ zp:=fun hm=>xh (hs1 ▸ be _ hm)
    have xr:zp=∅:=by
     have hc:=congrArg Finset.card zb;rw [bc xp,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xr;have hz2g:z2=target:=Finset.singleton_injective (by simpa using zb);subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have zj:z1 ∉ rest1:=fun hm=>xi (hs0 ▸ be _ hm)
    have zz:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ bd _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
     . rcases s with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ bd _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,zc,zz with
    | [x],_,_ =>
     have zm:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,zy,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=zm ▸ bd _ (by simp);have hb:b ∈ ({x.tt}:Finset ℕ):=zm ▸ bd _ (by simp);simp only [aN] at ha hb;exact zy (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,za⟩;have xq:x.tt=a:=(Finset.mem_singleton.mp (zm ▸ bd _ (by simp))).symm;have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
      have zt:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=zm ▸ be _ hu;simpa [xq] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,z,rfl,l⟩;have zq:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 zt;have hu:u=z1\/u=a:=by simpa using zq (by simp)
       have hv:v=z1\/v=a:=by simpa using zq (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have z0:=j a (xq ▸ zr x (by simp));simp only [e5,aF,az,aN] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact x2 (h.trans (e ▸ z0.1))
         . exact x1 (h.trans (e ▸ z0.2))
       . rcases l.1 with h | h
         . exact x2 (h.trans (an _ _ ▸ e ▸ z0.1))
         . exact x1 (h.trans (bh _ _ ▸ e ▸ z0.2))
      | true =>
       cases nb <;> simp at zf
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp xb).1
     have xf:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- xf] at hu;simpa only [az,aN] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      have xd:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (bd _ (by simp));have hb:=i b (bd _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl zy | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have zl:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [e5,aF,az,aN] at za;rcases xd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact za.1
       . rcases za.1 with h | h
         . left;rw [h,an]
         . right;rw [h,bh]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zd:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
       have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zd with rfl | rfl
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (be _ hv),Or.inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (be _ hu),Or.inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zi⟩:=ze;simp only [e5,aF,az,aN] at l
       have zg:target=z1&&&w\/target=z1|||w:=by
        rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,an]
          . right;rw [h,bh]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply aq;intro r;simp only [aj,ak];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [y8,c9,d9,or_eq_true,beq_eq,i0,i2];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
       . right;right;left;rw [h,(f x.tt y.tt).1]
       . left;rw [h,(f x.tt y.tt).2.1]
       . right;right;left;rw [h,an x.tt y.tt,(f y.tt x.tt).1,an]
       . right;left;rw [h,an x.tt y.tt,(f y.tt x.tt).2.1]
       . left;rw [h,(f x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(f x.tt y.tt).2.2.2]
       . right;left;rw [h,bh x.tt y.tt,(f y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,bh x.tt y.tt,(f y.tt x.tt).2.2.2,bh]
      | true =>
       cases nb with
       | false=>simp at zf
       | true =>
        rcases o with ⟨u,rfl,l⟩;have xg:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
        have zk:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp l).1;rw [<- xg] at h1;have:=congrArg (M^^^·) h1;simpa [<- Nat.xor_assoc] using this.symm
        simp only [y8,c9,d9,or_eq_true,beq_eq,i0,i2,q5];rcases zl with he | he
        . right;right;right;right;left;exact he.symm.trans zk
        . right;right;right;right;right;left;exact he.symm.trans zk
     | true =>
      cases nb with
      | false=>simp at zf
      | true =>
       cases isU2 with
       | true=>simp at zf
       | false =>
        rcases s with ⟨a,rfl,za⟩;rcases o with ⟨u,v,z,rfl,l⟩;have xn:a=x.tt\/a=y.tt:=i a (bd _ (by simp));have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
        have zd:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
        have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zd with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (be _ hv),Or.inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (be _ hu),Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zi⟩:=ze;simp only [e5,aF,az,aN] at l
        have zg:target=z1&&&w\/target=z1|||w:=by
         rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw [h,an]
           . right;rw [h,bh]
        simp only [y8,c9,d9,or_eq_true,beq_eq,i0,i2,q5];rcases xn with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso;have z0:=j x.tt (zr x (by simp));rcases zg with h | h
          . exact x2 (h.trans (e ▸ z0.1))
          . exact x1 (h.trans (e ▸ z0.2))
        . rcases zg with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases zg with h | h
          . right;right;right;right;right;right;right;right;left;rw [an];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [bh];exact (e ▸ h).symm
        . exfalso;have z0:=j y.tt (zr y (by simp));rcases zg with h | h
          . exact x2 (h.trans (e ▸ z0.1))
          . exact x1 (h.trans (e ▸ z0.2))
    | [x,y,w],_,_ =>
     have zv:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp xb;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have xe:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have zo:(A1 ∪ rest1).card=3:=by
      rw [<- xe,bc (by simp [zv.1,zv.2.1]),
        bc (by simp [zv.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩
      have zn:rest1.card<=1:=by
       cases isU2
       . rcases o with ⟨u,v,z,rfl,_⟩;have xk:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
         rw [bc zj] at xk;omega
       . rcases o with ⟨u,rfl,_⟩;have xl:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [bc zj] at xl;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have xl:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [bc zj] at xl;have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zn:rest1.card=1:=by
        have xk:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
        rw [bc zj] at xk;omega
       obtain ⟨c,xj⟩:=Finset.card_eq_one.mp zn;subst xj
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [az,aN] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have zx:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [xe];ext q;simp only [Finset.mem_union,az,aN];tauto
       have xo:a≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at zo;have:=Finset.card_insert_le a {b};simp at this;omega
       have xm:b≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at zo;have:=Finset.card_insert_le a {b};simp at this;omega
       have xa:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        simp only [az,aN] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl zy
         | exact absurd rfl xo
         | exact absurd rfl xm
         | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
         | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
         | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
       simp only [e5,aF,az,aN] at za l
       have zg:target=z1&&&c\/target=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,an]
          . right;rw [h,bh]
       simp only [y8,c9,d9,or_eq_true,beq_eq,i0,i2]
       have xc:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply aq;intro k;simp only [aj,ak];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases xa with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases za.1 with rfl | rfl <;> rcases zg with h | h
       all_goals
        try (rw [an y.tt x.tt] at h)
        try (rw [bh y.tt x.tt] at h)
        try (rw [an w.tt x.tt] at h)
        try (rw [bh w.tt x.tt] at h)
        try (rw [an w.tt y.tt] at h)
        try (rw [bh w.tt y.tt] at h)
        try (rw [(xc x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(xc x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(xc x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(xc x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [<- h]
    | _::_::_::_::_,hc,_=>simp only [length_cons] at hc;omega
def g8 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>b7 w.c l).sum
lemma bG {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ws:List J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,e0 M pairs lanes w) {l:ℕ} (hl:l < lanes.length) :
  g8 ws l<=((ws.map J.tt).toFinset.filter (fun t=>f6 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g8]
 | cons w e ih =>
  have hnd':=List.nodup_cons.mp k;have f:=i w (by simp);have h:∀ x ∈ e,e0 M pairs lanes x:=fun x hx=>i x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(m4 f).2 l hl;simp only [g8,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>f6 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:f6 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,bc j];unfold g8 at iht;omega
  . have n:b7 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def q2 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu<=1 /\
   m2 (e5 M_l) (f4 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,j5 M_l av (w.tt&&&M_l)) /\
   b7 pz l+lb_l+g8 ws l=32+u+k
lemma bP {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J} (h:q2 avM_fn lanes k nu2 pz ws) (hle:nu1<=nu2) : q2 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma G4 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\ 1<=p.2/\¬ j3 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k nu pz:ℕ} {zs:List ℕ} {ws:List J} (z1:(ws.map J.tt).Nodup) (x:∀ w ∈ ws,e0 M pairs lanes w) (j:q2 avM_fn lanes k nu pz ws) (z:i6 (e5 M) (f4 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) : pz&&&f3 lanes.length=f3 lanes.length:=by
 rw [t7 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j5 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=Gw e o n zs nu (ws.map J.tt).toFinset av z i;have f:=Hu q v
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact z0 (T3 f (by omega) y)
 have hfc:=bG z1 x hl;omega
lemma bB {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List J} {a b:J} : ∀ (l1 acc:List J) (accCut:ℕ) (e:List J) (c:h7), (c ∈ j6 j m60 i d f sz ls pz ws a b (e6 d a) (e6 d b) (lor accCut (d4 d l1)) (g9 k (l1.reverse++acc) e) e false \/ c ∈ j6 j m60 i d f sz ls pz ws a b (e6 d a) (e6 d b) (lor accCut (d4 d l1)) (g9 k (l1.reverse++acc) e) e true) -> c ∈ j8 j m60 i d f sz ls pz ws a (e6 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,j8,mem_append,List.reverse_nil,B1,i2,Nat.or_zero] at hc ⊢;rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,j8,mem_append];right;apply ih (y::acc) (lor accCut (e6 d y)) e c;simpa [ay,ax,n0,i2,bg] using hc
lemma bC {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List J} {a b:J} : ∀ (l0 acc:List J) (accCut:ℕ) (l1 e:List J) (c:h7), (c ∈ j6 i m60 h d f sz ls pz ws a b (e6 d a) (e6 d b) (lor (lor accCut (d4 d l0)) (d4 d l1)) (g9 (l0.reverse++acc) l1.reverse e) e false \/ c ∈ j6 i m60 h d f sz ls pz ws a b (e6 d a) (e6 d b) (lor (lor accCut (d4 d l0)) (d4 d l1)) (g9 (l0.reverse++acc) l1.reverse e) e true) -> c ∈ i5 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [List.nil_append,i5,mem_append,List.reverse_nil,B1,i2,Nat.or_zero] at hc ⊢;left;exact bB l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [List.cons_append,i5,mem_append];right;apply ih (y::acc) (lor accCut (e6 d y)) l1 e c;simpa [ay,ax,n0,i2,bg] using hc
lemma cG {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List J} {a:J} : ∀ (l0 acc:List J) (accCut:ℕ) (e:List J) (c:h7), c ∈ G7 i m60 h f sz ls pz ws a (lor accCut (d4 false l0)) ((l0.reverse++acc).reverse++e) e -> c ∈ u8 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,u8,mem_append,List.reverse_nil,B1,i2,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,u8,mem_append];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [ay,ax,n0,e6,i2,bg] using hc
lemma Ia {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):g8 l1 l=g8 l2 l :=
 (hp.map _).sum_eq
lemma aM {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {k nu pz:ℕ} {ws r:List J} {a b nw:J} (n:Bool) (m:e0 M pairs lanes a) (o:e0 M pairs lanes b) (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt) (zd:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b)) (zo:nw.tt ∈ e5 M a.tt b.tt) (y:ws.Perm (a::b::r)) (ze:q2 avM_fn lanes (k+1) nu pz ws) (zk:∀ l < lanes.length,32<=b7 pz l) (z2 z1:Bool) : let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,false=>z0
   | true,false=>z0 - a.c
   | false,true=>z0 - b.c
   | true,true=>(z0 - a.c) - b.c
  let cws:=match z2,z1 with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  q2 avM_fn lanes k nu pz' cws /\
  (z0 < 64^lanes.length/\∀ l < lanes.length,b7 z0 l<=62 /\
   b7 z0 l+b7 nw.c l=b7 pz l+b7 (a.c&&&b.c) l):=by
 have h:=m4 m;have i:=m4 o;have zm:a.c&&&b.c < 64^lanes.length:=t6 h.1
 have zn:nw.c < 64^lanes.length:=by
  rw [zd];cases n <;> simp only [↓reduceIte,false_eq_true]
  . exact r7 (r7 m.ha.1 o.ha.1) (t6 m.hb.1)
  . exact r7 (t6 m.ha.1) (r7 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,b7 nw.c l<=1:=by
  intro l hl;rw [zd];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,false_eq_true,t9,n8]
  . exact cK h1 h2 h3 h4
  . exact cR h1 h2 h3 h4
 have zg:∀ l < lanes.length,b7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [t9];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (U0 h1 h2).1
 have zl:=Al lanes.length pz (a.c&&&b.c) ze.1 zm (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have p:=l6 lanes.length (pz+(a.c&&&b.c)) nw.c zl.1 zn (fun l hl=>by
  rw [zl.2 l hl];have:=zk l hl;have:=z l hl;omega)
 have x1:=aY m o n
 have e:∀ l < lanes.length,b7 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=b7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b7 ((pz+(a.c&&&b.c)) - nw.c) l+b7 nw.c l=b7 pz l+b7 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zl.2 l hl];have zu:=(ze.2 l hl).1;have h32:=zk l hl;have hcz:=z l hl;have hle_cz:b7 (a.c&&&b.c) l<=b7 nw.c l:=by rw [zd];exact x1 l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu<=1 /\
    m2 (e5 M_l) (f4 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),j5 M_l av' (w.tt&&&M_l)) /\
    b7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g8 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zr,zc,f,heq⟩:=ze.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:g8 ws l=b7 a.c l+b7 b.c l+g8 r l:=by
   rw [Ia y l];simp only [g8,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g8 (nw::r) l=b7 nw.c l+g8 r l:=by
   simp only [g8,List.map_cons,List.sum_cons]
  have ⟨_,_,zj⟩:=e l hl;have zx:=(h.2 l hl).1;have zw:=(i.2 l hl).1
  by_cases v:b7 a.c l=0/\b7 b.c l=0
  . rcases Hi av (f a s) (f b q) zo with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zr,He zc,?_,?_⟩
      . intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | hwb | zi
        . exact za
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (zb w zi)
      . have zy:b7 (a.c&&&b.c) l=0:=by rw [t9,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zr,Hg zc ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | hwb | zi
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [hwa];rcases f a s with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [hwb];rcases f b q with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases f w (zb w zi) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have zy:b7 (a.c&&&b.c) l=0:=by rw [t9,v.1,v.2];rfl
        omega
  . have zq:b7 a.c l=1\/b7 b.c l=1:=by omega
    have za:j5 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zq with zt | zs
     . rcases (t8 _ _).mp ((h.2 l hl).2 zt) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,false_eq_true]
         . rw [q9,h0];left;simp
         . rw [t0,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,false_eq_true]
         . rw [q9,h1,an,al,Nat.and_self];exact f b q
         . rw [t0,h1,bh,A6 (by rw [al,Nat.and_self])];right;left;rfl
     . rcases (t8 _ _).mp ((i.2 l hl).2 zs) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,false_eq_true]
         . rw [q9,h0];left;simp
         . rw [t0,h0,Nat.or_zero];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,false_eq_true]
         . rw [q9,h1,al,Nat.and_self];exact f a s
         . rw [t0,h1,A6 (by rw [al,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,zr,zc,?_,?_⟩
    . intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | hwb | zi
      . exact za
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (zb w zi)
    . have hrel:=(cJ zx zw).2 zq;rw [t9] at zj;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases z2 <;> cases z1
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),heq'⟩
 . have zv:=l6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zv.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zu:=(e l hl).1;have zz:=(e l hl).2.1;have zs:=(i.2 l hl).1;rw [zv.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have zh:g8 (nw::b::r) l=b7 b.c l+g8 (nw::r) l:=by
    simp only [g8,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [zh];omega
 . have zf:=l6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zu:=(e l hl).1;have zz:=(e l hl).2.1;have zt:=(h.2 l hl).1;rw [zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have zh:g8 (nw::a::r) l=b7 a.c l+g8 (nw::r) l:=by
    simp only [g8,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [zh];omega
 . have zf:=l6 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zp:=l6 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 i.1
    (fun l hl=>by rw [zf.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zp.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zu:=(e l hl).1;have zz:=(e l hl).2.1;have zt:=(h.2 l hl).1;have zs:=(i.2 l hl).1;rw [zp.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zh:g8 (nw::a::b::r) l=b7 a.c l+b7 b.c l+g8 (nw::r) l:=by
    simp only [g8,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [zh];omega
lemma aS {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (y:∀ p ∈ lanes,p.1&&&M=p.1) {k pz:ℕ} {ws r:List J} {a nw:J} (zb:e0 M pairs lanes a) (z2:nw.tt=M^^^a.tt) (zc:nw.c=a.c) (z1:nw.tt ∈ f4 M a.tt) (v:ws.Perm (a::r)) (n:q2 avM_fn lanes (k+1) 1 pz ws) (j:∀ l < lanes.length,32<=b7 pz l) (o:Bool) : let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let cws:=if o then nw::a::r else nw::r
  q2 avM_fn lanes k 0 pz' cws /\
  (z < 64^lanes.length/\∀ l < lanes.length,b7 z l<=62/\b7 z l=b7 pz l - b7 a.c l):=by
 have h:=m4 zb
 have e:=l6 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0<=1 /\
    m2 (e5 M_l) (f4 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),j5 M_l av' (w.tt&&&M_l)) /\
    b7 (pz - a.c) l+lb_l+g8 (nw::r) l=32+u'+k:=by
  intro l hl
  have za:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp [hx])
  have hsum_ws:g8 ws l=b7 a.c l+g8 r l:=by
   rw [Ia v l];simp only [g8,List.map_cons,List.sum_cons]
  have hsum_nwr:g8 (nw::r) l=b7 a.c l+g8 r l:=by
   simp only [g8,List.map_cons,List.sum_cons,zc]
  have hca1:=(h.2 l hl).1;have ze:=j l hl;rw [e.2 l hl]
  by_cases hca0:b7 a.c l=0
  . rcases Hj (y _ za) av (f a m) z1 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,He t,?_,by omega⟩;intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw [hwa];exact f a m
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Hh t ha' hz',?_,by omega⟩;intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | z0
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [hwa];rcases f a m with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':b7 a.c l=1:=by omega
    have q:j5 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z2,L6 (y _ za)];rcases (t8 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,t,?_,by omega⟩;intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | z0
    . exact q
    . rw [hwa];exact f a m
    . exact f w (s w z0)
 refine ⟨?_,e.1,fun l hl=>⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases o <;> simp only [↓reduceIte,false_eq_true]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl
   exact ⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),heq'⟩
 . have zd:=l6 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zd.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have ze:=j l hl;have hca:=(h.2 l hl).1;rw [zd.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g8 (nw::a::r) l=b7 a.c l+g8 (nw::r) l:=by
    simp only [g8,List.map_cons,List.sum_cons];omega
   rw [e.2 l hl] at heq';omega
lemma Ao {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (k i sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List J->Bool) (ws:List J) (z1:∀ w ∈ ws,e0 M pairs lanes w) (zb:sz<=i) (ze:e=ble (succ sz) i) : ∀ o f, ws=f.reverse++o ->
   (u8 M (2^pairs.length - 1) k i sz ls pz ws o f (a7 f)).any (fun s=>m s.ls s.pz s.ws)=true ->
    E0 M (2^pairs.length - 1) k (a7 ws) ls pz e m ws o f=true:=by
 have z:ble sz i=true:=ble_eq.mpr zb;intro o;induction o with
 | nil=>intro _ _ h;cases h
 | cons a n ih =>
  intro f y h;simp only [u8,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (E0 M (2^pairs.length - 1) k (a7 ws) ls pz e m ws n (a::f)) true _=true;rw [d9,or_eq_true];rcases h with h1 | h2
  . left;unfold G7 at h1
    cases hp':B6 ls a.tt (xor M a.tt)
    . simp only [hp',ad,↓reduceIte,any_nil,false_eq_true] at h1
    cases hg':beq (land (sub pz a.c) k) k
    . simp only [hp',hg',ac,ad,false_eq_true,↓reduceIte,any_nil] at h1
    cases hf':t1 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ac,ad,false_eq_true,↓reduceIte,any_nil] at h1
    simp only [hp',hg',hf',ac,false_eq_true,↓reduceIte,any_append,k9,List.any_cons,any_nil,bi,z,ae,<- ze,m1,or_eq_true] at h1;simp only [Br,c9,e1,o2,k3,d9,m1]
    have q:beq (lor (d4 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have p:=z1 a z0
     have zc:∀ r,pairs.length<=r->(d4 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [ak,l7,m3 p]
      have h1:ws.any (fun w=>(e6 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [m6 (z1 w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have l:∀ (x:ℕ),lor (lor (d4 false f) (d4 false n)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (d4 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx v;apply aq;intro r;rw [i2,ar]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have u:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw [ak,ar];simp [hr]
         . rw [<- i2,v,ar];simp [hr]
        rw [<- hx] at u
        have t:d4 false ws|||a.s1=((d4 false f|||d4 false n)|||a.a0)|||a.s0:=by
         rw [y,A7,Bb,n0,<- cQ p];apply aq;intro j;simp only [ak,e6,e1]
         cases (d4 false f).testBit j <;> cases (d4 false n).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [t];exact u
      . simp only [hr,decide_false];exact zc r (Nat.le_of_not_lt hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(and_eq_true_iff.mp hd).1;exact l _ rfl (Or.inl (beq_eq.mp hb))
     . have hb:=(and_eq_true_iff.mp (and_eq_true_iff.mp hk).1).2;exact l _ rfl (Or.inr (beq_eq.mp hb))
    simp only [q,hp',hg',hf',↓reduceIte];rw [or_eq_true];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp hd;simp only [hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp hk;obtain ⟨h2',zd⟩:=and_eq_true_iff.mp h1';obtain ⟨ha,z2⟩:=and_eq_true_iff.mp h2';simp only [ha,z2,zd,hn,↓reduceIte]
  . right
    have za:a7 (a::f)=lor (a7 f) a.s0:=by
     change a.s0|||a7 f=a7 f|||a.s0;exact bh _ _
    rw [<- za] at h2;exact ih (a::f) (by simpa [ay,ax] using y) h2
lemma S2 {L pz δ c:ℕ} (p:pz < 64^L) (m:∀ l < L,32<=b7 pz l) (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,b7 δ l<=1) (n:c < 64^L) (o:∀ l < L,b7 c l<=1) (h1:beq (land (sub pz δ) (f3 L)) (f3 L)=true) (h2:beq (land (sub (sub pz δ) c) (f3 L)) (f3 L)=true) : beq (land (sub pz c) (f3 L)) (f3 L)=true:=by
 have e:=l6 L pz δ p hδ_lt (fun l hl=>by have:=m l hl;have:=hδ_le l hl;omega)
 have k:∀ l < L,32<=b7 (pz - δ) l :=
  (t7 L (pz - δ) e.1).mp (by simpa [i0,beq_eq] using h1)
 have i:=l6 L (pz - δ) c e.1 n (fun l hl=>by have:=k l hl;have:=o l hl;omega)
 have j:∀ l < L,32<=b7 (pz - δ - c) l :=
  (t7 L (pz - δ - c) i.1).mp (by simpa [i0,beq_eq] using h2)
 have f:=l6 L pz c p n (fun l hl=>by have:=m l hl;have:=o l hl;omega)
 exact beq_eq.mpr ((t7 L (pz - c) f.1).mpr fun l hl=>by
  have hA:=e.2 l hl;have hB:=i.2 l hl;have hC:=f.2 l hl;have hG:=j l hl;omega)
lemma Hl {L x1 y1 x2 y2:ℕ} (j:x1 < 64^L/\∀ l < L,b7 x1 l<=1) (h:y1 < 64^L/\∀ l < L,b7 y1 l<=1) (i:x2 < 64^L/\∀ l < L,b7 x2 l<=1) (f:y2 < 64^L/\∀ l < L,b7 y2 l<=1) : lor (land x1 y1) (land x2 y2) < 64^L /\ ∀ l < L,b7 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have e:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have k:(64:ℕ)^L=2^(6*L):=by rw [Nat.pow_mul]
  rw [k] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(e x1 y1 j.1 h.1).1;have h2:=(e x2 y2 i.1 f.1).1;refine ⟨(e _ _ h1 h2).2,fun l hl=>?_⟩;simp only [i2,i0,n8,t9];have a1:=j.2 l hl;have b1:=h.2 l hl;have a2:=i.2 l hl;have b2:=f.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;> decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma T9 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {w:J} (hw:e0 M pairs lanes w) : w.nc < 64^lanes.length/\∀ l < lanes.length,b7 w.nc l<=1:=by
 have hc:=m4 hw;have h1:m7 lanes.length < 64^lanes.length:=Aw lanes.length;have e:(64:ℕ)^lanes.length=2^(6*lanes.length):=by rw [Nat.pow_mul]
 rw [hw.hnc];refine ⟨by rw [e];exact Nat.xor_lt_two_pow (e ▸ h1) (e ▸ hc.1),fun l hl=>?_⟩;rw [M0,K9 lanes.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases b7 w.c l <;> decide
lemma Ha {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List J} {a b:J} (f:Bool) (k:∀ w ∈ ws,e0 M pairs lanes w) (ha:a ∈ ws) (hb:b ∈ ws) (h:lor (a7 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo) (xor (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi)))=2^pairs.length - 1) : a7 ws=2^pairs.length - 1:=by
 apply aq;intro r;have ha':=k a ha;have hb':=k b hb;have i:=congrArg (fun x=>x.testBit r) h;rw [i2,i0,q5,ak,aj,au] at i;rw [<- i]
 cases e:(a7 ws).testBit r
 . simp only [ah]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r <;> simp_all
    have j:(a7 ws).testBit r=true:=by
     rw [m1,l7,bj];exact ⟨a,ha,ht⟩
    rw [j] at e;cases e
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r <;> simp_all
    have j:(a7 ws).testBit r=true:=by
     rw [m1,l7,bj];exact ⟨b,hb,ht⟩
    rw [j] at e;cases e
   rw [ha'.hs0,ha'.hs1,aj,au] at m;rw [hb'.hs0,hb'.hs1,aj,au] at l
   cases f <;> simp only [false_eq_true,↓reduceIte,i0,i2,aj,ak] <;>
   cases hal:a.lo.testBit r <;> cases hah:a.hi.testBit r <;> cases hbl:b.lo.testBit r <;> cases hbh:b.hi.testBit r <;> simp_all
 . simp
lemma cO {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f sz ls pz:ℕ) (p:ℕ->ℕ->List J->Bool) (ws:List J) (zr:(ws.map J.tt).Nodup) (zj:∀ w ∈ ws,e0 M pairs lanes w) (t:pz < 64^lanes.length) (x:∀ l < lanes.length,32<=b7 pz l) (zq:succ sz=f) :
  (i5 M (2^pairs.length - 1) (f3 lanes.length) true f sz ls pz ws ws [] 0).any (fun s=>p s.ls s.pz s.ws)=true ->
   H6 M (2^pairs.length - 1) (f3 lanes.length) (shiftRight (f3 lanes.length) 5) (a7 ws) ls pz p ws (f7 pz (f3 lanes.length) ws)=true:=by
 let e:=f3 lanes.length
 let m60:=2^pairs.length - 1
 have zm:ble (sub sz 1) f=true:=ble_eq.mpr (by change sz - 1<=f;omega);have zl:ble sz f=true:=ble_eq.mpr (by omega);have zk:ble (succ sz) f=true:=ble_eq.mpr (by omega);have zp:beq sz f=false:=by cases h:beq sz f with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zo:beq (succ sz) f=true:=beq_eq.mpr zq;have zn:beq (succ (succ sz)) f=false:=by cases h:beq (succ (succ sz)) f with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zf:∀ (y:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   (j6 M m60 e true f sz ls pz ws a b a.s1 b.s1 (lor (a9 j) (a9 k)) (g9 j k i) i y).any (fun s=>p s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (if y then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if y then q0 M m60 e (shiftRight e 5) pz (beq (a7 ws) m60) p ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (a9 j) (a9 k)) (a9 i) j k (f7 pz e i) (lor a.tt b.tt)
    else p9 m60 e (shiftRight e 5) pz (beq (a7 ws) m60) p ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (a9 j) (a9 k)) (a9 i) j k (f7 pz e i) (land a.tt b.tt))=true:=by
  intro y a b j k i z h;have za:a ∈ ws:=z ▸ by simp
  have z2:b ∈ ws:=z ▸ by simp
  have n:=zj a za;have m:=zj b z2
  have v:a.c < 64^lanes.length/\∀ l < lanes.length,b7 a.c l<=1 :=
   ⟨(m4 n).1,fun l hl=>((m4 n).2 l hl).1⟩
  have u:b.c < 64^lanes.length/\∀ l < lanes.length,b7 b.c l<=1 :=
   ⟨(m4 m).1,fun l hl=>((m4 m).2 l hl).1⟩
  have hδ_and:=Hl
   ⟨n.ha.1,fun l hl=>(n.ha.2 l hl).1⟩ (T9 m)
   ⟨m.ha.1,fun l hl=>(m.ha.2 l hl).1⟩ (T9 n)
  have hδ_or:=Hl
   ⟨n.hb.1,fun l hl=>(n.hb.2 l hl).1⟩ (T9 m)
   ⟨m.hb.1,fun l hl=>(m.hb.2 l hl).1⟩ (T9 n)
  cases y <;> (
   unfold j6 at h
   simp only [false_eq_true,↓reduceIte,zm,zl,zk,zp,zo,zn,
    ad,ae,af,ag,ah,ai,l4] at h
   first
   | (
    cases o:i1 ls a.tt b.tt (land a.tt b.tt)
    . simp only [o,ad,↓reduceIte,any_nil,false_eq_true] at h
    cases r:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only [o,r,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:l8 (land a.tt b.tt) ws
    . simp only [o,r,hf,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    simp only [o,r,hf,ac,false_eq_true,↓reduceIte,any_append,k9,l3,or_eq_true] at h)
   | (
    cases o:i1 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [o,ad,↓reduceIte,any_nil,false_eq_true] at h
    cases r:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only [o,r,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:l9 M (lor a.tt b.tt) ws
    . simp only [o,r,hf,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    simp only [o,r,hf,ac,false_eq_true,↓reduceIte,any_append,k9,l3,or_eq_true] at h)
   refine ⟨o,?_⟩;simp only [p9,q0,false_eq_true,↓reduceIte];apply g3 r;rw [d9,d9,d9,or_eq_true,or_eq_true,or_eq_true];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1;simp only [<- l4] at hb;apply g3 hb
     first | unfold M1 | unfold M5
     apply g3 hf
     (first | unfold i7 | unfold i8);simp only [k3,n5];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨h1'',ze⟩:=and_eq_true_iff.mp h1';obtain ⟨zi,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨z1,hn⟩:=and_eq_true_iff.mp h2'
     have zt:beq (land (sub pz a.c) e) e=true:=by
      first
      | exact S2 t x hδ_and.1 hδ_and.2 v.1 v.2 r zi
      | exact S2 t x hδ_or.1 hδ_or.2 v.1 v.2 r zi
     apply g3 zt;simp only [<- l4] at hb;apply g3 hb
     first | unfold D7 | unfold D9
     apply g3 zi;simp only [<- l4] at ze;apply g3 ze
     first
     | (have hd:=A4 m60 (f8 e false a b) a j k (f7 pz e i);simp only [f8,false_eq_true,↓reduceIte,n5] at hd;rw [<- hd] at z1)
     | (have hd:=A4 m60 (f8 e true a b) a j k (f7 pz e i);simp only [f8,false_eq_true,↓reduceIte,n5] at hd;rw [<- hd] at z1)
     apply g3 z1;apply g3 hf;(first | unfold i7 | unfold i8);simp only [k3,n5];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨h1'',ze⟩:=and_eq_true_iff.mp h1';obtain ⟨zg,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨z1,hn⟩:=and_eq_true_iff.mp h2'
     have zs:beq (land (sub pz b.c) e) e=true:=by
      first
      | exact S2 t x hδ_and.1 hδ_and.2 u.1 u.2 r zg
      | exact S2 t x hδ_or.1 hδ_or.2 u.1 u.2 r zg
     apply g3 zs;simp only [<- l4] at hb;apply g3 hb
     first | unfold D7 | unfold D9
     apply g3 zg;simp only [<- l4] at ze;apply g3 ze
     first
     | (have hd:=A4 m60 (f8 e false a b) b j k (f7 pz e i);simp only [f8,false_eq_true,↓reduceIte,n5] at hd;rw [<- hd] at z1)
     | (have hd:=A4 m60 (f8 e true a b) b j k (f7 pz e i);simp only [f8,false_eq_true,↓reduceIte,n5] at hd;rw [<- hd] at z1)
     apply g3 z1;apply g3 hf;(first | unfold i7 | unfold i8);simp only [k3,n5];exact hn
   . right;right;right;obtain ⟨zh,h2'⟩:=and_eq_true_iff.mp h4;obtain ⟨z0,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(S4 (f8 e false a b) a b j k i).symm;simp only [f8,false_eq_true,↓reduceIte] at hc;rw [<- z] at hc;rw [<- hc] at z0;have q:=Ha false zj za z2 (beq_eq.mp z0);have zd:beq (a7 ws) m60=true:=beq_eq.mpr q;apply g3 zd;unfold Bf;apply g3 zh;rw [q] at z0;apply g3 z0)
     | (have hc:=(S4 (f8 e true a b) a b j k i).symm;simp only [f8,false_eq_true,↓reduceIte] at hc;rw [<- z] at hc;rw [<- hc] at z0;have q:=Ha true zj za z2 (beq_eq.mp z0);have zd:beq (a7 ws) m60=true:=beq_eq.mpr q;apply g3 zd;unfold Bh;apply g3 zh;rw [q] at z0;apply g3 z0)
     apply g3 hf;(first | unfold i7 | unfold i8);simp only [k3,n5];exact hn)
 change _->H6 M m60 e (shiftRight e 5) (a7 ws) ls pz p ws (f7 pz e ws)=true;rw [Hq]
 rw [Ho pz e ls _ _
  (fun a b zc zb _ _ j k i tt=>p9 m60 e (shiftRight e 5) pz (beq (a7 ws) m60) p ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) zc zb j k (f7 pz e (i9 i)) tt)
  (fun a b zc zb _ _ j k i tt=>q0 M m60 e (shiftRight e 5) pz (beq (a7 ws) m60) p ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) zc zb j k (f7 pz e (i9 i)) tt)
  (fun a b zc j k i tt=>by simp only [k8])
  (fun a b zc j k i tt=>by simp only [k8])
  ws]
 exact An M m60 e f sz ls pz p ws zr _ _
  (fun a b j k i z h=>by have ⟨hp,hd⟩:=zf false a b j k i z h;exact ⟨hp,by simpa only [k8,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b j k i z h=>by have ⟨hp,hd⟩:=zf true a b j k i z h;exact ⟨hp,by simpa only [k8,↓reduceIte] using hd⟩)
lemma cN (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (zb:(ws.map J.tt).Nodup) :
  (i5 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   N1 m m60 f (shiftRight f 5) ls pz n ws (e7 ws)=true:=by
 have z:ble (sub e 1) e=true:=ble_eq.mpr (by change e - 1<=e;omega);have y:ble e e=true:=ble_eq.mpr (le_refl _);have x:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have z1:beq e e=true:=beq_eq.mpr rfl;have z0:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j6 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a9 k) (a9 l)) (g9 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   A9 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold j6 at h
   simp only [false_eq_true,↓reduceIte,z,y,x,z1,z0,
    ad,ae,af,ag,ah,ai,l4] at h
   first
   | (
    cases j:i1 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ad,↓reduceIte,any_nil,false_eq_true] at h
    cases p:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,p,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:l8 (land a.tt b.tt) ws
    . simp only [j,p,hf,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    simp only [j,p,hf,ac,false_eq_true,↓reduceIte,any_append,any_nil,k9,l3,or_eq_true,bi] at h)
   | (
    cases j:i1 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ad,↓reduceIte,any_nil,false_eq_true] at h
    cases p:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,p,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:l9 m (lor a.tt b.tt) ws
    . simp only [j,p,hf,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    simp only [j,p,hf,ac,false_eq_true,↓reduceIte,any_append,any_nil,k9,l3,or_eq_true,bi] at h)
   refine ⟨j,?_⟩;simp only [A9,false_eq_true,↓reduceIte];rw [c9];apply g3 p;rw [c9,c9,c9,c9,c9,d9,d9,or_eq_true,or_eq_true];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h1;obtain ⟨hb,u⟩:=and_eq_true_iff.mp h1';obtain ⟨v,hn⟩:=and_eq_true_iff.mp h2';rw [c9];simp only [<- l4] at hb;apply g3 hb;rw [c9];simp only [<- l4] at u;rw [<- d9] at u;apply g3 u
     first
     | (have hd:=S7 m60 (f8 f false a b) k l (e7 i);simp only [f8,false_eq_true,↓reduceIte,k8] at hd;rw [<- hd] at v)
     | (have hd:=S7 m60 (f8 f true a b) k l (e7 i);simp only [f8,false_eq_true,↓reduceIte,k8] at hd;rw [<- hd] at v)
     apply g3 v;apply g3 hf;(first | unfold i7 | unfold i8);simp only [c9,k3,k8];exact hn
   . right;left;obtain ⟨za,h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨q,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(A5 (f8 f false a b) a k l i).symm;simp only [f8,false_eq_true,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(A5 (f8 f true a b) a k l i).symm;simp only [f8,false_eq_true,↓reduceIte] at hc;rw [<- hc] at q)
     apply g3 q;rw [c9];apply g3 za;apply g3 hf;rw [c9]
     (first | unfold i7 | unfold i8);simp only [c9,k3,k8];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨q,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(A5 (f8 f false a b) b k l i).symm;simp only [f8,false_eq_true,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(A5 (f8 f true a b) b k l i).symm;simp only [f8,false_eq_true,↓reduceIte] at hc;rw [<- hc] at q)
     apply g3 q;rw [c9];apply g3 z2;apply g3 hf;rw [c9]
     (first | unfold i7 | unfold i8);simp only [c9,k3,k8];exact hn)
 unfold N1
 exact An m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [A9,c9,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [A9,c9,↓reduceIte] using hd⟩)
lemma cP (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J) (z2:(ws.map J.tt).Nodup) (hsz:succ sz < e) :
  (i5 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   N2 k m60 f (shiftRight f 5) ls pz (beq (succ (succ sz)) e) n ws (e7 ws)=true:=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have v:ble sz e=true:=ble_eq.mpr (by omega);have u:ble (succ sz) e=true:=ble_eq.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have y:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (j6 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a9 l) (a9 m)) (g9 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   B0 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold j6 at h
   simp only [false_eq_true,↓reduceIte,x,v,u,z,y,
    ad,ae,af,ag,ah,ai,l4] at h
   first
   | (
    cases i:i1 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ad,↓reduceIte,any_nil,false_eq_true] at h
    cases p:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,p,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:l8 (land a.tt b.tt) ws
    . simp only [i,p,hf,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,p,hf,ac,false_eq_true,↓reduceIte,any_append,k9,l3,or_eq_true] at h)
   | (
    cases i:i1 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ad,↓reduceIte,any_nil,false_eq_true] at h
    cases p:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,p,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:l9 k (lor a.tt b.tt) ws
    . simp only [i,p,hf,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,p,hf,ac,false_eq_true,↓reduceIte,any_append,k9,l3,or_eq_true] at h)
   refine ⟨i,?_⟩;simp only [B0,false_eq_true,↓reduceIte];rw [c9];apply g3 p;rw [c9,c9,c9,c9,d9,d9,d9,or_eq_true,or_eq_true,or_eq_true];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1;simp only [<- l4] at hb;apply g3 hb;apply g3 hf;rw [c9,c9]
     (first | unfold i7 | unfold i8);simp only [c9,k3,k8];exact hn
   . right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h2;obtain ⟨z1,hb⟩:=and_eq_true_iff.mp h1';simp only [<- l4] at hb;apply g3 hb;rw [c9];apply g3 z1;apply g3 hf;rw [c9,c9]
     (first | unfold i7 | unfold i8);simp only [c9,k3,k8];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h3;obtain ⟨z0,hb⟩:=and_eq_true_iff.mp h1';simp only [<- l4] at hb;apply g3 hb;rw [c9];apply g3 z0;apply g3 hf;rw [c9,c9]
     (first | unfold i7 | unfold i8);simp only [c9,k3,k8];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=and_eq_true_iff.mp h4;rw [c9];apply g3 t;apply g3 hf;rw [c9,c9]
     (first | unfold i7 | unfold i8);simp only [c9,k3,k8]
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=and_eq_true_iff.mp h2';exact g3 za hn)
 unfold N2
 exact An k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [B0,c9,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [B0,c9,↓reduceIte] using hd⟩)
lemma cI {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (n k:ℕ) (nb:Bool) (st0:h7) (s:(st0.ws.map J.tt).Nodup) (o:∀ w ∈ st0.ws,e0 M pairs lanes w) (p:st0.pz < 64^lanes.length) (t:∀ l < lanes.length,32<=b7 st0.pz l) (v:st0.ws.length<=k+4) : (u5 target st0.ws||(w3 M (2^pairs.length - 1) (f3 lanes.length) (k+2) (nb,st0)).any
   (fun q=>j7 M target n (2^pairs.length - 1) (f3 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j7 M target n (2^pairs.length - 1) (f3 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have r:ble (g6 st0.ws) (succ (succ (k+2)))=true:=by
  rw [w4];exact ble_eq.mpr v
 cases nb
 . unfold j7 w3;simp only [false_eq_true,↓reduceIte,ad,ag,S9];unfold T8;simp only [c9,d9,e1,o2,U1,m1,r,↓reduceIte,or_eq_true];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases hc:beq (d4 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,List.any_map,bk,false_eq_true] at e ⊢
       cases m:beq (g6 st0.ws) (succ (succ (k+2)))
       . simp only [m,↓reduceIte,false_eq_true]
         have z0:g6 st0.ws<=succ (k+2):=by
          rw [w4] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [beq_eq.mpr he] at m;cases m
          omega
         rw [Hw M (2^pairs.length - 1) (f3 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws z0];exact e
       . simp only [m,↓reduceIte];rw [beq_eq.mp m] at e;rw [T0 M (2^pairs.length - 1) (f3 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold j7 w3;simp only [↓reduceIte,ac,ah,S9];unfold U2;simp only [c9,d9,e1,o2,U1,Iq,Im,m1,r,↓reduceIte,or_eq_true];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases f:beq (g6 st0.ws) (succ (succ (k+2)))
     . simp only [f,↓reduceIte,false_eq_true,any_append,List.any_map,bk,or_eq_true] at e ⊢;have u:g6 st0.ws≠k+4:=fun he=>by rw [beq_eq.mpr he] at f;cases f
       rw [w4] at u
       cases j:beq (g6 st0.ws) (succ (k+2))
       . simp only [j,↓reduceIte,false_eq_true];have hne0:st0.ws.length≠k+3:=fun he=>by rw [w4,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g6 st0.ws)) (succ (k+2))
         . simp only [i,↓reduceIte,false_eq_true,or_eq_true];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw [w4,beq_eq.mpr he] at i;cases i
           have z:succ (g6 st0.ws) < succ (k+2):=by rw [w4];omega
           rcases e with hb | hu
           . left;exact cP M (2^pairs.length - 1) (f3 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws s z hb
           . right;rw [<- m1];exact Ao (f3 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz true _ st0.ws o (by rw [w4];omega) (ble_eq.mpr (by rw [w4];omega)).symm st0.ws [] rfl hu
         . simp only [i,↓reduceIte,or_eq_true];have x:succ (g6 st0.ws)=succ (k+2):=beq_eq.mp i;rcases e with hb | hu
           . left;rw [<- m1];exact cO (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws s o p t x hb
           . right;rw [<- m1];exact Ao (f3 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz true _ st0.ws o (by rw [w4];omega) (ble_eq.mpr (by rw [w4];omega)).symm st0.ws [] rfl hu
       . simp only [j,↓reduceIte,or_eq_true];have y:g6 st0.ws=succ (k+2):=beq_eq.mp j;rcases e with hb | hu
         . left;rw [y] at hb;exact cN M (2^pairs.length - 1) (f3 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws s hb
         . right
           have z2:false=ble (succ (g6 st0.ws)) (succ (k+2)):=by
            cases z1:ble (succ (g6 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z1;omega
           rw [<- m1];exact Ao (f3 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz false _ st0.ws o (by omega) z2 st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (d4 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,List.any_map,bk,false_eq_true] at e ⊢;rw [beq_eq.mp f] at e;rw [T0 M (2^pairs.length - 1) (f3 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma dG {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) (xh:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\ 1<=p.2/\¬ j3 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J} (y2:(ws.map J.tt).Nodup) (xx:∀ w ∈ ws,e0 M pairs lanes w) (xr:q2 avM_fn lanes (k+3) nb.toNat pz ws) (u2:m5 (e5 M) (f4 M) target nb.toNat ls zs (ws.map J.tt).toFinset) (ux:zs.length<=k+3) (vh:ws.map J.tt≠[target]) : ∃ (c:h7) (nb':Bool), (if !nb||beq ws.length (k+4) then d4 false ws=2^pairs.length - 1/\nb'=false /\ c ∈ i5 M (2^pairs.length - 1) (f3 lanes.length) false (k+3) ws.length ls pz ws ws [] 0 else (nb'=true/\c ∈ i5 M (2^pairs.length - 1) (f3 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/ (nb'=false/\c ∈ u8 M (2^pairs.length - 1) (f3 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\ ∃ zs',zs'.length<=k+2 /\ (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e0 M pairs lanes w) /\ q2 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\ m5 (e5 M) (f4 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uu:=m9 u2
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=S5 y2 u2;exact absurd (by simp [hx]) vh
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=f3 lanes.length
  have xp:∀ l < lanes.length,32<=b7 pz l :=
   (t7 lanes.length pz xr.1).mp (G4 xh y2 xx xr uu ux)
  have hle':zs'.length<=k+2:=by simp only [length_cons] at ux;omega
  have zw:∀ (nu_c:ℕ) (f:Finset ℕ) (zr:i6 (e5 M) (f4 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,e0 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ B4 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zr chkT chkS cls cpz cws hnc s zd hT hS;unfold B4;cases chkT
   . simp only [false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Am hp hnc s (zd ▸ zr) hle' (hS rfl);simp [hd,m60]
   . have h0:=D4 hp hnc s (zd ▸ zr) hle' (hT rfl);simp [h0,m60]
  rcases u2 with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,uo,rfl,hz⟩,xu,xi,hs,rfl⟩,zg⟩ |
            ⟨ve,⟨A,f,⟨a_tt,rfl,hz⟩,xu,xi,hs,rfl⟩,zg⟩⟩
  . have zr:=m9 zg;have xl:z ∉ f:=fun hm=>xi (hs ▸ be _ hm);have xd:=n3 zr;rw [bc xl] at xd;have xw:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ bd _ (by simp));have un:b_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ bd _ (by simp));obtain ⟨wa,yi,rfl⟩:=mem_map.mp xw;obtain ⟨wb,yh,rfl⟩:=mem_map.mp un;have uq:wa≠wb:=fun he=>uo (congrArg J.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 q:List J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::q))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ e5 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      m5 (e5 M) (f4 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,e0 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z f->d4 d cws=m60) ->
      ∃ c ∈ i5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e0 M pairs lanes w) /\
        q2 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        m5 (e5 M) (f4 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 q uj xc yx hz' u1 xa um;have n:=m9 xa
     let r:=l0++l1++q
     have z0:ws.Perm (a::b::r):=by
      rw [xc];have p1:(l0++(a::(l1++(b::q)))).Perm (a::(l0++(l1++(b::q)))):=List.perm_middle
      have p2:(l0++(l1++(b::q))).Perm (b::(l0++l1++q)):=by
       simpa [ax] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=q))
      exact p1.trans (p2.cons a)
     have xb:((a::b::r).map J.tt).Nodup:=(z0.map J.tt).nodup_iff.mp y2;have xg:a.tt ∉ r.map J.tt:=fun hm=>(List.nodup_cons.mp xb).1 (List.mem_cons_of_mem _ hm);have yf:b.tt ∉ r.map J.tt:=(List.nodup_cons.mp (List.nodup_cons.mp xb).2).1;have x1:(r.map J.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp xb).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp xb).1 (by simp [he]);have ug:ws.length=r.length+2:=by simpa using z0.length_eq
     have z2:e0 M pairs lanes a:=xx a (z0.mem_iff.mpr (by simp));have zz:e0 M pairs lanes b:=xx b (z0.mem_iff.mpr (by simp));have zy:∀ w ∈ r,e0 M pairs lanes w:=fun w hw=>xx w (z0.mem_iff.mpr (by simp [hw]));have u:=Finset.mem_filter.mp hz'
     have ul:t1 M z ws=true :=
      Hy u.2.1 u.2.2 (fun hm=>xi (List.mem_toFinset.mpr hm))
     have ui:i1 ls a.tt b.tt z=true:=eL ls a.tt b.tt z u1
     have us:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [az,aN] at u;rcases u.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zq⟩:=us
     let ym:=if e then a.lo|||b.lo else a.lo&&&b.lo
     let yr:=if e then a.hi|||b.hi else a.hi&&&b.hi
     let y1:=ym^^^yr
     let yl:=ym&&&y1
     let za:=if e then a.a&&&b.a else a.a|||b.a
     let zb:=if e then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     let v1:=y1^^^yl
     let znc:=m7 lanes.length^^^zc
     let nw:J:=⟨z,ym,yr,yl,y1,v1,za,zb,zc,znc⟩
     have zm:e0 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,false_eq_true] at zq ym yr y1 yl za zb zc nw ⊢
      . subst zq;exact eN z2 zz
      . subst zq;exact fF z2 zz
     have zt:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(z0.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
       rw [<- ye,<- yx]
      simp only [az,Finset.mem_union,aN,aw] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xg (h ▸ hv);have h2:v≠b.tt:=fun h=>yf (h ▸ hv);rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let m:Bool:=decide (a.tt ∈ f)
     let zo:Bool:=decide (b.tt ∈ f)
     let y:=(pz+(a.c&&&b.c)) - nw.c
     have ya:=aM (nw:=nw) e z2 zz zq rfl hz' z0 (bP xr uj) xp m zo;have zh:=ya.1;have zi:=ya.2.1
     have yg:∃ cws cpz,
       cws=(match m,zo with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match m,zo with | false,false=>y | true,false=>y - a.c | false,true=>y - b.c | true,true=>(y - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,e0 M pairs lanes w) /\
       (cws.map J.tt).toFinset=insert z f/\cws.length<=k+3:=by
      have zx:z ∉ r.map J.tt:=fun hm=>xl (zt z |>.mp hm).1;have xs:z≠a.tt:=fun he=>xi (yx ▸ by simp [he])
      have yu:z≠b.tt:=fun he=>xi (yx ▸ by simp [he])
      cases zv:m <;> cases yo:zo
      . have ha':a.tt ∉ f:=by simpa [m] using zv
        have hb':b.tt ∉ f:=by simpa [zo] using yo
        have t:((nw::r).map J.tt).Nodup:=List.nodup_cons.mpr ⟨zx,x1⟩
        have zk:((nw::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,az,aw,zt,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have o:(nw::r).length<=k+3:=by
         rw [<- List.length_map J.tt,<- bf t,zk,bc xl];omega
        exact ⟨nw::r,y,rfl,rfl,t,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact zm;exact zy w hw,zk,o⟩
      . have ha':a.tt ∉ f:=by simpa [m] using zv
        have hb':b.tt ∈ f:=by simpa [zo] using yo
        have t:((nw::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,yu,zx],List.nodup_cons.mpr ⟨yf,x1⟩⟩
        have zk:((nw::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,az,aw,zt,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have o:(nw::b::r).length<=k+3:=by
         rw [<- List.length_map J.tt,<- bf t,zk,bc xl];omega
        exact ⟨nw::b::r,y - b.c,rfl,rfl,t,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact zm;rcases mem_cons.mp hw with rfl | hw;exact zz;exact zy w hw,zk,o⟩
      . have ha':a.tt ∈ f:=by simpa [m] using zv
        have hb':b.tt ∉ f:=by simpa [zo] using yo
        have t:((nw::a::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xs,zx],List.nodup_cons.mpr ⟨xg,x1⟩⟩
        have zk:((nw::a::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,az,aw,zt,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have o:(nw::a::r).length<=k+3:=by
         rw [<- List.length_map J.tt,<- bf t,zk,bc xl];omega
        exact ⟨nw::a::r,y - a.c,rfl,rfl,t,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact zm;rcases mem_cons.mp hw with rfl | hw;exact z2;exact zy w hw,zk,o⟩
      . have ha':a.tt ∈ f:=by simpa [m] using zv
        have hb':b.tt ∈ f:=by simpa [zo] using yo
        have t:((nw::a::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xs,yu,zx],List.nodup_cons.mpr ⟨by simp [hab',xg],List.nodup_cons.mpr ⟨yf,x1⟩⟩⟩
        have zk:((nw::a::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,az,aw,zt,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have o:(nw::a::b::r).length<=k+3:=by
         rw [<- List.length_map J.tt,<- bf t,zk,bc xl];omega
        exact ⟨nw::a::b::r,(y - a.c) - b.c,rfl,rfl,t,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact zm;rcases mem_cons.mp hw with rfl | hw;exact z2;rcases mem_cons.mp hw with rfl | hw;exact zz;exact zy w hw,zk,o⟩
     obtain ⟨cws,cpz,zp,zl,hnc,s,zd,o⟩:=yg;have hstep_inv':q2 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zp,zl];exact zh
     have z1:cpz&&&gd=gd:=G4 xh hnc s hstep_inv' (zd ▸ n) hle'
     have xn:y&&&gd=gd:=by
      rw [t7 lanes.length y zi];intro l hl;have yk:=(t7 lanes.length cpz hstep_inv'.1).mp z1 l hl
      have hsub_le:b7 cpz l<=b7 y l:=by
       rw [zl];have zn:=m4 z2;have xk:=m4 zz
       have up:∀ j < lanes.length,31<=b7 y j:=by
        intro j hj;have hq:b7 y j+b7 nw.c j=b7 pz j+b7 (a.c&&&b.c) j:=(ya.2.2 j hj).2;have:=xp j hj;have:=(m4 zm).2 j hj |>.1;omega
       cases m <;> cases zo
       . exact le_refl _
       . rw [(l6 lanes.length y b.c zi xk.1 (fun j hj=>by
          have:=up j hj;have:=(xk.2 j hj).1;omega)).2 l hl];omega
       . rw [(l6 lanes.length y a.c zi zn.1 (fun j hj=>by
          have:=up j hj;have:=(zn.2 j hj).1;omega)).2 l hl];omega
       . have yy:=l6 lanes.length y a.c zi zn.1 (fun j hj=>by
          have:=up j hj;have:=(zn.2 j hj).1;omega)
         have vc:=l6 lanes.length (y - a.c) b.c yy.1 xk.1 (fun j hj=>by
          rw [yy.2 j hj];have:=up j hj;have:=(zn.2 j hj).1;have:=(xk.2 j hj).1;omega)
         rw [vc.2 l hl,yy.2 l hl];omega
      omega
     have uc:d4 d cws=m60:=um cws hnc s zd
     have zu:lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d q)=d4 d r:=by
      simp [r,A7,bg]
     have ur:⟨z,cpz,cws⟩ ∈ j6 M m60 gd d (k+3) ws.length ls pz ws a b (e6 d a) (e6 d b)
       (lor (lor 0 (d4 d l0)) (d4 d l1)) r q e:=by
      unfold j6
      have hpor':i1 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,false_eq_true] at zq ⊢ <;> simpa [i0,i2,<- zq] using ui
      have hfr':(if e then l9 M z ws else l8 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,false_eq_true]
       . exact aR ul
       . exact bA ul
      have uz:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(xh p hp).2.1 (by rw [h0,Nat.and_zero])
      have yz:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=y:=by
       have h1:=dD uz z2 zz xr.1 xp (fun l hl=>(xr.2 l hl).1) e;simpa [y,nw,zc,za,zb] using h1
      have yd:beq (land y gd) gd=true:=beq_eq.mpr xn;simp only [hpor',yz,yd,ac,false_eq_true,↓reduceIte]
      have xf:lor (lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d q)) (if d then y1 else yl) =
        e6 d nw|||d4 d r:=by
       rw [zu,i2,bh];cases d <;> rfl
      have xv:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have vb:gd>>>5=m7 lanes.length:=bQ lanes.length
       cases e <;> simp only [↓reduceIte,false_eq_true] at zq ⊢ <;> simp [nw,zq,ym,yr,y1,yl,v1,za,zb,zc,znc,vb,i0,i2,q5]
      have ut:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zq]
      have ys:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have yt:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have yq:lor (lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d q))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e6 d nw|||d4 d r:=by
       cases e <;> simpa [ym,yr,y1,yl,i0,i2,q5] using xf
      rw [xv,ut,yq,zu,yt,ys];simp only [hfr',ac,false_eq_true,↓reduceIte,mem_append]
      cases zv:m <;> cases yo:zo <;> simp only [zv,yo] at zp zl
      . subst zp;subst zl;left;left;left;have zj:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at o;omega);have ze:beq (e6 d nw|||d4 d r) m60=true:=by simpa [beq_eq,n0] using uc
        have va:(!(d&&beq ws.length (k+3))||(beq (lor (d4 d r) nw.s0) m60||beq (lor (d4 d r) nw.a0) m60))=true:=by
         cases ud:d&&beq ws.length (k+3)
         . simp
         . simp only [ac,ah];obtain ⟨rfl,uw⟩:=and_eq_true_iff.mp ud;have hlen0':=beq_eq.mp uw;exact cA hp hnc s (zd ▸ n) hle' (by simp;omega)
        simp only [zj,ze,va,Bool.and_self,↓reduceIte]
        exact zw nu_out f n false (d&&beq ws.length (k+3)) z y (nw::r) hnc s zd (by simp)
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst zp;subst zl;left;right;have zj:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at o;omega);have x2:beq (land (sub y b.c) gd) gd=true:=beq_eq.mpr z1
        have ze:beq (lor (e6 d nw|||d4 d r) (e6 d b)) m60=true:=by
         rw [beq_eq,i2,<- uc,n0,n0];apply aq;intro i;simp only [ak]
         cases (e6 d nw).testBit i <;> cases (d4 d r).testBit i <;> cases (e6 d b).testBit i <;> rfl
        have yv:(!(d&&beq (succ ws.length) (k+3))||B7 m60 (d4 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ud:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [ac,ah];obtain ⟨rfl,yb⟩:=and_eq_true_iff.mp ud;have hlen1':=beq_eq.mp yb;exact Hv hp hnc s (zd ▸ n) hle' (by simp;omega)
        simp only [zj,x2,ze,yv,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zw nu_out f n (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (y - b.c) (nw::b::r) hnc s zd
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst zp;subst zl;left;left;right;have zj:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at o;omega);have x2:beq (land (sub y a.c) gd) gd=true:=beq_eq.mpr z1
        have ze:beq (lor (e6 d nw|||d4 d r) (e6 d a)) m60=true:=by
         rw [beq_eq,i2,<- uc,n0,n0];apply aq;intro i;simp only [ak]
         cases (e6 d nw).testBit i <;> cases (d4 d r).testBit i <;> cases (e6 d a).testBit i <;> rfl
        have yv:(!(d&&beq (succ ws.length) (k+3))||B7 m60 (d4 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ud:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [ac,ah];obtain ⟨rfl,yb⟩:=and_eq_true_iff.mp ud;have hlen1':=beq_eq.mp yb;exact Hv hp hnc s (zd ▸ n) hle' (by simp;omega)
        simp only [zj,x2,ze,yv,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zw nu_out f n (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (y - a.c) (nw::a::r) hnc s zd
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst zp;subst zl;right;have zj:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at o;omega);have x2:beq (land (sub (sub y a.c) b.c) gd) gd=true:=beq_eq.mpr z1;simp only [zj,x2,Bool.and_self,↓reduceIte]
        exact zw nu_out f n (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((y - a.c) - b.c) (nw::a::b::r) hnc s zd
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have yp:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
     have yn:⟨z,cpz,cws⟩ ∈ i5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yw:⟨z,cpz,cws⟩ ∈ i5 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::q)))) [] 0:=by
       apply bC l0 [] 0 l1 q ⟨z,cpz,cws⟩;have vd:g9 (l0.reverse++[]) l1.reverse q=r:=by simp [g9,r]
       rw [vd]
       cases e
       . exact Or.inl ur
       . exact Or.inr ur
      rwa [<- xc] at yw
     exact ⟨⟨z,cpz,cws⟩,yn,zs',hle',hnc,s,hstep_inv',zd ▸ xa⟩
    have xo:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases xu with h0 | hm | uv
     . exact Or.inl h0
     . simp only [az,aN] at hm;rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr uv))
    by_cases xe:(!nb||beq ws.length (k+4))=true
    . have xz:d4 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp xe with hnb0 | xt
       . cases nb with
         | false=>exact Aq hp xx uu
         | true=>simp at hnb0
       . exact D4 hp y2 xx uu ux (beq_eq.mp xt)
      have zf:m5 (e5 M) (f4 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp xe with hnb0 | xt
       . cases nb with
         | false=>simpa using zg
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xt
         have hwr:ws.length<=f.card+2:=by
          rw [<- List.length_map J.tt,<- bf y2,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have uy:(insert z f).card=zs'.length+1:=by
          rw [bc xl];omega
         exact aU zg uy
      have xj:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,e0 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z f->d4 false cws=m60:=fun cws _ s zd =>
       Aq hp s (zd ▸ m9 zf)
      obtain ⟨l0,l1,q,xc | xc⟩:=Ir yi yh uq
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xc hs hz xo zf xj;exact ⟨c,false,by simp [xe,xz,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xc (by rw [hs,Finset.pair_comm]) (In M wa.tt wb.tt ▸ hz) (by tauto) zf xj;exact ⟨c,false,by simp [xe,xz,hc,m60,gd],rest_ex⟩
    . have vf:nb=true:=by
       cases nb with
       | false=>simp at xe
       | true=>rfl
      subst vf
      have xy:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xe (by simp [hb])
      obtain ⟨l0,l1,q,xc | xc⟩:=Ir yi yh uq
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xc hs hz xo zg (fun _ _ s zd=>G3 hp s (zd ▸ zr));exact ⟨c,true,by simp [xy,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xc (by rw [hs,Finset.pair_comm]) (In M wa.tt wb.tt ▸ hz) (by tauto) zg (fun _ _ s zd=>G3 hp s (zd ▸ zr));exact ⟨c,true,by simp [xy,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at ve
    | true =>
     have zf:m5 (e5 M) (f4 M) target 0 z zs' (insert z f):=by simpa using zg
     have xm:=m9 zf;have xl:z ∉ f:=fun hm=>xi (hs ▸ be _ hm);have xd:=n3 xm;rw [bc xl] at xd;have xw:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ bd _ (by simp));obtain ⟨a,ue,rfl⟩:=mem_map.mp xw;have u:=Finset.mem_filter.mp hz;have xq:z=M^^^a.tt:=Finset.mem_singleton.mp u.1
     have uf:ws.length<=k+3:=by
      rw [<- List.length_map J.tt,<- bf y2,hs];have:=Finset.card_union_le ({a.tt}:Finset ℕ) f;rw [Finset.card_singleton] at this;omega
     have ul:t1 M z ws=true :=
      Hy u.2.1 u.2.2 (fun hm=>xi (List.mem_toFinset.mpr hm))
     have uh:B6 ls a.tt z=true:=dV ls a.tt z (by
      rcases xu with h0 | hm | uv
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr uv))
     obtain ⟨l0,q,xc⟩:=List.append_of_mem ue
     let r:=l0++q
     have z0:ws.Perm (a::r):=by rw [xc];exact List.perm_middle
     have yj:((a::r).map J.tt).Nodup:=(z0.map J.tt).nodup_iff.mp y2;have xg:a.tt ∉ r.map J.tt:=(List.nodup_cons.mp yj).1;have x1:(r.map J.tt).Nodup:=(List.nodup_cons.mp yj).2;have ug:ws.length=r.length+1:=by simpa using z0.length_eq
     have z2:e0 M pairs lanes a:=xx a ue;have zy:∀ w ∈ r,e0 M pairs lanes w:=fun w hw=>xx w (z0.mem_iff.mpr (by simp [hw]))
     let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zm:e0 M pairs lanes nw:=by
      subst xq;exact eO (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xh p h).1) z2
     have zt:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(z0.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- ye,<- hs]
      simp only [az,Finset.mem_union,aN,aw] at he;constructor
      . intro hv;have uk:v≠a.tt:=fun h=>xg (h ▸ hv);rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 uk
        . exact ⟨hr,uk⟩
      . rintro ⟨hv,uk⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 uk
        . exact hr
     let m:Bool:=decide (a.tt ∈ f)
     have ya:=aS (nw:=nw) (fun p h=>(xh p h).1) z2 xq rfl hz z0 xr xp m;have zh:=ya.1;have zi:=ya.2.1;have zx:z ∉ r.map J.tt:=fun hm=>xl (zt z |>.mp hm).1;have xs:z≠a.tt:=fun he=>xi (hs ▸ by simp [he])
     let cws:=if m then nw::a::r else nw::r
     let cpz:=if m then (pz - a.c) - a.c else pz - a.c
     have t:(cws.map J.tt).Nodup:=by
      cases zv:m <;> simp only [cws,zv,↓reduceIte,false_eq_true]
      . exact List.nodup_cons.mpr ⟨zx,x1⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,xs,zx],List.nodup_cons.mpr ⟨xg,x1⟩⟩
     have s:∀ w ∈ cws,e0 M pairs lanes w:=by
      cases zv:m <;> simp only [cws,zv,↓reduceIte,false_eq_true]
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact zm;exact zy w hw
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact zm;rcases mem_cons.mp hw with rfl | hw;exact z2;exact zy w hw
     have zd:(cws.map J.tt).toFinset=insert z f:=by
      cases zv:m <;> simp only [cws,zv,↓reduceIte,false_eq_true]
      . have ha':a.tt ∉ f:=by simpa [m] using zv
        ext v;simp only [List.map_cons,List.toFinset_cons,az,aw,zt,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ f:=by simpa [m] using zv
        ext v;simp only [List.map_cons,List.toFinset_cons,az,aw,zt,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl
          by_cases h1:v=a.tt
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr ⟨hv,h1⟩)
     have o:cws.length<=k+3:=by
      rw [<- List.length_map J.tt,<- bf t,zd,bc xl];omega
     have z1:cpz&&&gd=gd:=G4 xh t s zh (zd ▸ xm) hle'
     have xn:(pz - a.c)&&&gd=gd:=by
      rw [t7 lanes.length (pz - a.c) zi];intro l hl;have yk:=(t7 lanes.length cpz zh.1).mp z1 l hl
      cases zv:m <;> simp only [cpz,zv,↓reduceIte,false_eq_true] at yk
      . exact yk
      . have zn:=m4 z2
        have yy:=l6 lanes.length (pz - a.c) a.c zi zn.1
         (fun j hj=>by rw [(ya.2.2 j hj).2];have:=xp j hj;have:=(zn.2 j hj).1;omega)
        rw [yy.2 l hl] at yk;omega
     have yc:d4 false cws=m60:=Aq hp s (zd ▸ xm)
     have zu:lor (lor 0 (d4 false l0)) (d4 false q)=d4 false r:=by
      simp [r,A7]
     have vg:⟨z,cpz,cws⟩ ∈ G7 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (d4 false l0)) r q:=by
      unfold G7;have hpor':B6 ls a.tt (xor M a.tt)=true:=by simpa [q5,<- xq] using uh
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr xn;have hfr':t1 M (xor M a.tt) ws=true:=by simpa [q5,<- xq] using ul
      simp only [hpor',ac,false_eq_true,↓reduceIte,hpz0',hfr',mem_append]
      have xv:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp [nw,xq,q5]
      have xf:lor (lor (lor 0 (d4 false l0)) (d4 false q)) a.a0 =
        e6 false nw|||d4 false r:=by
       rw [zu,i2,bh];rfl
      rw [xv,xf,show xor M a.tt=z from xq.symm]
      cases zv:m <;> simp only [cws,cpz,zv,↓reduceIte,false_eq_true] at t s zd o z1 yc ⊢
      . left;have zj:ble ws.length (k+3)=true:=ble_eq.mpr uf;have ze:beq (e6 false nw|||d4 false r) m60=true:=by simpa [beq_eq,n0] using yc
        simp [zj,ze]
      . right;have zj:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at o;omega);have x2:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr z1
        have ze:beq (lor (e6 false nw|||d4 false r) a.s0) m60=true:=by
         rw [beq_eq,i2,<- yc,n0,n0];apply aq;intro i;simp only [ak]
         change ((e6 false nw).testBit i||(d4 false r).testBit i||(e6 false a).testBit i) =
             ((e6 false nw).testBit i||((e6 false a).testBit i||(d4 false r).testBit i))
         cases (e6 false nw).testBit i <;> cases (d4 false r).testBit i <;> cases (e6 false a).testBit i <;> rfl
        simp only [zj,x2,ze,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have ub:⟨z,cpz,cws⟩ ∈ u8 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have yw:⟨z,cpz,cws⟩ ∈ u8 M m60 gd (k+3) ws.length ls pz ws (l0++(a::q)) [] 0:=by
       apply cG l0 [] 0 q ⟨z,cpz,cws⟩;simpa [r] using vg
      rwa [<- xc] at yw
     have ua:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [ua,ub,m60,gd],zs',hle',t,s,zh,zd ▸ zf⟩
lemma Ht {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (z1:target≠0) (z0:target≠M) (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) (v:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\ 1<=p.2/\¬ j3 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) : ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J), (ws.map J.tt).Nodup->(∀ w ∈ ws,e0 M pairs lanes w) -> q2 avM_fn lanes k nb.toNat pz ws -> m5 (e5 M) (f4 M) target nb.toNat ls zs (ws.map J.tt).toFinset -> zs.length<=k -> j7 M target (M^^^target) (2^pairs.length - 1) (f3 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z2:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z2;obtain ⟨x,rfl,hx⟩:=S5 f e
  cases nb <;> simp [j7,v7,H5,Ik,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold j7 v7;simp only [H5,false_eq_true,↓reduceIte];exact Ar f (m9 e) h
   . unfold j7 v7;simp only [H5,↓reduceIte];exact Ar f (m9 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold j7 v7;simp only [H5,false_eq_true,↓reduceIte];exact Hp f (fun w hw=>(o w hw).sub) z1 z0 (m9 e) h
    . unfold j7 v7;simp only [H5,↓reduceIte];exact Hp f (fun w hw=>(o w hw).sub) z1 z0 (m9 e) h
   | succ k =>
    intro nb ls pz zs ws f o n e h
    have r:ws.length<=k+4:=by
     have hc:=n3 (m9 e);rw [bf f,List.length_map] at hc;omega
    have q:∀ l < lanes.length,32<=b7 pz l :=
     (t7 lanes.length pz n.1).mp (G4 v f o n (m9 e) h)
    apply cI (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o n.1 q r
    rw [or_eq_true]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Ik,hg]
    . right;obtain ⟨c,nb',m,zs',hle',hnc,s,j,i⟩:=dG hp v f o n e h hg;unfold w3;simp only [w4]
      by_cases t:(!nb||beq ws.length (k+4))=true
      . simp only [t,↓reduceIte] at m ⊢;obtain ⟨u,rfl,z⟩:=m;have y:beq (d4 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr u;simp only [y,↓reduceIte,List.any_map,bk,bj];exact ⟨c,z,ih false c.ls c.pz zs' c.ws hnc s j i hle'⟩
      . simp only [t,false_eq_true,↓reduceIte,any_append,List.any_map,bk,or_eq_true,bj] at m ⊢;rcases m with ⟨rfl,z⟩ | ⟨rfl,za⟩
        . left;exact ⟨c,z,ih true c.ls c.pz zs' c.ws hnc s j i hle'⟩
        . right;exact ⟨c,za,ih false c.ls c.pz zs' c.ws hnc s j i hle'⟩
def y4 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*y4 tt rest
def y5 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*y5 tt rest
lemma bK (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  M8 (y4 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [y4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y4;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n7];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*y4 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [beq_eq,i0] using he
    | succ l =>
     rw [n6]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*y4 tt e)/64 =
       y4 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma bM (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  M8 (y5 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [y5],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y5;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n7];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*y5 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [beq_eq,i0] using he
    | succ l =>
     rw [n6]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*y5 tt e)/64 =
       y5 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma M4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ws:List J} (o:∀ w ∈ ws,e0 M pairs lanes w) (i:ws.length<=63) : f1 ws < 64^lanes.length /\ ∀ l < lanes.length,b7 (f1 ws) l=g8 ws l/\g8 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [f1,g8,T7],by simp [g8]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,e0 M pairs lanes x:=fun x hx=>o x (List.mem_cons_of_mem _ hx);have ⟨n,h⟩:=ih m (by simp only [length_cons] at i;omega);have f:=m4 k
  have j:=Al lanes.length w.c (f1 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [length_cons] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b7 (w.c+f1 e) l=b7 w.c l+g8 e l /\
   b7 w.c l+g8 e l<=e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i4:ℕ:=36
def c5:ℕ:=68719476735
def g1:ℕ:=15985091105
lemma dU:c5=2^i4 - 1:=by decide +kernel
lemma A8 (r:ℕ):c5.testBit r=decide (r < i4):=by
 rw [dU,ar]
def Is:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def fK (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def y9:List (List Bool):=Is.map fK
def X:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Fz (M:ℕ):Finset ℕ:=(X.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def u0 (M k:ℕ):Prop:=¬ j3 (e5 M) (f4 M) (g1&&&M) k 1 (Fz M)
def H2 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (q7 pairs w.tt)&&beq w.hi (q6 pairs w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (y4 w.tt lanes)&&beq w.b (y5 w.tt lanes)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (m7 lanes.length) w.c)
def K1 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=q7 pairs w
 let hi:=q6 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=y4 w lanes
 let b:=y5 w lanes
 let c:=lor a b
 let nc:=xor (m7 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def u4:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then u4 xs acc else u4 xs (x::acc)
lemma T6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (h:H2 M pairs lanes w=true):e0 M pairs lanes w:=by
 unfold H2 at h;simp only [and_eq_true,Bool.not_eq_true',beq_eq,i0,i2,q5] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact bK w.tt lanes
 . rw [hb];exact bM w.tt lanes
def step (w:List Bool) (g:Gate):List Bool:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g2 (J:List (List Bool)) (i:ℕ):ℕ:=w8 (J.map fun w=>w.getD i false)
lemma cV (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
lemma v6 (J:List (List Bool)) (i r:ℕ) : (g2 J i).testBit r=(J.getD r []).getD i false:=by
 rw [g2,Bm,cV]
lemma Bp {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
lemma Bo {J:List (List Bool)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
lemma cX {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) : (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma cW {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
lemma Ih (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
lemma Bs {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g2 (J.map (fun w=>step w g)) i=g2 J i:=by
 apply aq;intro r;rw [v6,v6,Ih]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [cX (by rw [hl _ (Bp h)];exact hi)]
 . simp only [h,↓reduceIte];rw [Bo (Nat.le_of_not_lt h)]
lemma dI {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ} (hi:L<=i):g2 J i=0:=by
 apply aq;intro r;rw [v6,Nat.zero_testBit]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (Bp h)];exact hi)
 . rw [Bo (Nat.le_of_not_lt h)];rfl
lemma eB {J:List (List Bool)} (hN:J.length=i4) (i r:ℕ) (hr:i4<=r) : (g2 J i).testBit r=false:=by
 rw [v6,Bo (by omega)];rfl
lemma Ip {x:ℕ} (hx:∀ r,i4<=r->x.testBit r=false):x&&&c5=x:=by
 apply aq;intro r;rw [aj,A8]
 by_cases h:r < i4 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma It {x:ℕ} (hx:∀ r,i4<=r->x.testBit r=false):x|||c5=c5:=by
 apply aq;intro r;rw [ak,A8]
 by_cases h:r < i4 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def Bt (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma y6 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (hN:J.length=i4) (g:Gate) (z:ℕ) (hz:∀ r,(r < i4->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i4<=r->z.testBit r=false)) :
  g2 (J.map (fun w=>step w g)) L=z:=by
 apply aq;intro r;rw [v6,Ih]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];have:=cW (w:=J.getD r []) (g:=g);rw [hl _ (Bp h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Iv:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def v8 (gs:List Gate):ℕ:=(gs.filter fun g=>Iv g.op).length
lemma aJ (C:Circuit):v8 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold v8 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
lemma dK {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (hN:J.length=i4) (av:Finset ℕ) (e:∀ i,j5 c5 av (g2 J i)) (g:Gate) (hg:Bt g) : ∃ z,(j5 c5 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e5 c5 a b) \/ (g.op=GateOp.not/\∃ a ∈ av,z ∈ f4 c5 a)) /\
   g2 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=eB hN;have n:∀ r,i4<=r->c5.testBit r=false:=fun r hr=>by rw [A8];simp;omega
 have hmk':∀ r,r < i4->c5.testBit r=true:=fun r hr=>by rw [A8];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨c5,Or.inl (Or.inr (Or.inl rfl)),y6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),y6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨c5,Or.inl (Or.inr (Or.inl rfl)),y6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨g2 J i,Or.inl (e i),y6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [v6,GateOp.eval],hi i r⟩
  . refine ⟨g2 J i,Or.inl (e i),y6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [v6,GateOp.eval],hi i r⟩
  . refine ⟨c5^^^g2 J i,?_,y6 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:c5^^^g2 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:c5^^^g2 J i=c5
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,g2 J i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [au,hmk' r hr,v6,GateOp.eval],
       fun hr=>by simp [au,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨g2 J i&&&g2 J j,?_,y6 hl hN _ _ ?_⟩
    . by_cases k:g2 J i&&&g2 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:g2 J i&&&g2 J j=c5
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,an,Ip (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,Ip (hi i)];exact e i
            . by_cases he:g2 J i=g2 J j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [v6,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨g2 J i|||g2 J j,?_,y6 hl hN _ _ ?_⟩
    . by_cases k:g2 J i|||g2 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:g2 J i|||g2 J j=c5
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,bh,It (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,Nat.or_zero];exact e i
            . rw [hj1,It (hi i)] at f;exact absurd rfl f
            . by_cases he:g2 J i=g2 J j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [v6,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨c5^^^g2 J i,?_,y6 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:c5^^^g2 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:c5^^^g2 J i=c5
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,g2 J i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [au,hmk' r hr,v6,GateOp.eval],
       fun hr=>by simp [au,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def M9 (gs:List Gate) (J:List (List Bool)):List (List Bool):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma dN (gs:List Gate) :
  ∀ J,M9 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [M9]
 | cons g gs ih=>intro J;show M9 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
lemma dO (gs:List Gate) (hg:∀ g ∈ gs,Bt g) (n:g1≠0) (m:g1≠c5) : ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=i4 -> (∀ i,j5 c5 av (g2 J i))->∀ o,g2 (M9 gs J) o=g1 -> j3 (e5 c5) (f4 c5) g1 gs.length (v8 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN e o ho;obtain ⟨z,hz,h⟩:=dK hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=mem_map.mp hw;simp [step,hl w0 l]
  have hN':(J.map (fun w=>step w g)).length=i4:=by simp [hN]
  have f:v8 gs<=v8 (g::gs):=by
   unfold v8;rw [List.filter_cons];split_ifs <;> simp
  rw [length_cons];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,j5 c5 av (g2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [Bs hl g hi];exact e i
    exact Or.inl (D5 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,j5 c5 (insert z av) (g2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Bs hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,p,z,hz,
     D5 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,j5 c5 (insert z av) (g2 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Bs hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:v8 (g::gs)=v8 gs+1:=by
     unfold v8;rw [List.filter_cons,if_pos (by simp [Iv,k])];simp
    have j:v8 (g::gs) - 1=v8 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma fH:y9.length=i4:=by decide +kernel
lemma Iu:∀ w ∈ y9,w.length=12:=by decide +kernel
lemma L1:g1≠0/\g1≠c5/\g1&&&c5=g1:=by decide +kernel
lemma eF:(List.range 12).all (fun i => let x:=g2 y9 i
 beq x 0||beq x c5||(X.map (fun u=>land u c5)).contains x)=true:=by decide +kernel
lemma eE:w8 (Is.map (fun p=>(15985091105:ℕ).testBit (6*p.1.val+p.2.val)))=g1:=by decide +kernel
lemma cC (f:ℕ->ℕ) (π:Equiv.Perm ℕ) (l:∀ w k,(f w).testBit k=w.testBit (π k)) (m g k nu:ℕ) (s:Finset ℕ) : j3 (e5 m) (f4 m) g k nu s -> j3 (e5 (f m)) (f4 (f m)) (f g) k nu (s.image f):=by
 have fi:Function.Injective f:=fun x y eq=>by
  apply aq;intro j;obtain ⟨i,rfl⟩:=π.surjective j;simpa only [l] using congrArg (fun z:ℕ=>z.testBit i) eq
 have z0:f 0=0:=by apply aq;intro j;simp [l]
 have fand:∀ a b,f (a&&&b)=f a&&&f b:=fun a b=>by
  apply aq;intro j;simp only [l,aj]
 have for_:∀ a b,f (a|||b)=f a|||f b:=fun a b=>by
  apply aq;intro j;simp only [l,ak]
 have fxor:∀ a b,f (a^^^b)=f a^^^f b:=fun a b=>by
  apply aq;intro j;simp only [l,au]
 have proper {x:ℕ} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero=>intro h;exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,n⟩ | ⟨o,a,ha,z,hz,n⟩)
  . exact Or.inl (ih nu s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (fand a b))
      . rcases Finset.mem_singleton.mp h with rfl;exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (for_ a b)))
    . simpa only [Finset.image_insert] using ih nu _ n
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨o,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl;exact Finset.mem_singleton.mpr (fxor m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ n
def Ga (sh e w:ℕ):ℕ :=
 let t:=Nat.land (Nat.xor w (w>>>sh)) e
 Nat.xor (Nat.xor w t) (t<<<sh)
def E1 (sh e k:ℕ):ℕ := if e.testBit k then k+sh else if sh <= k/\e.testBit (k - sh) then k - sh else k
lemma Ie {sh e:ℕ} (hd:e&&&(e<<<sh)=0) (j:ℕ) (hj:e.testBit j=true):e.testBit (j+sh)=false:=by
 have h0:=congrArg (fun z:ℕ=>z.testBit (j+sh)) hd
 simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit,
  show sh <= j+sh by omega,decide_true,ae,Nat.add_sub_cancel,hj,
  ai] at h0
 exact h0
lemma Id {sh e:ℕ} (hd:e&&&(e<<<sh)=0) (k:ℕ) : E1 sh e (E1 sh e k)=k:=by
 unfold E1
 by_cases h1:e.testBit k=true
 . have h2:=Ie hd k h1;simp [h1,h2]
 . simp only [Bool.not_eq_true] at h1
   by_cases h2:sh <= k/\e.testBit (k - sh)=true
   . simp only [h1,Bool.false_eq_true,↓reduceIte,h2,and_self];have h3:k - sh+sh=k:=by omega
     simp [h2.2,h3]
   . simp [h1,h2]
def eP {sh e:ℕ} (hd:e&&&(e<<<sh)=0):Equiv.Perm ℕ := ⟨E1 sh e,E1 sh e,Id hd,Id hd⟩
lemma eQ {sh e:ℕ} (hd:e&&&(e<<<sh)=0) (w k:ℕ) : (Ga sh e w).testBit k=w.testBit (E1 sh e k):=by
 unfold Ga E1
 simp only [au,aj,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
  i0,q5]
 rw [Nat.add_comm sh k]
 by_cases h1:e.testBit k=true
 . have h2:(decide (sh <= k)&&((w.testBit (k - sh) ^^ w.testBit (sh+(k - sh)))&&e.testBit (k - sh)))=false:=by
    by_cases h:sh <= k
    . have hm:=Ie hd (k - sh);have f:k - sh+sh=k:=by omega
      rw [f] at hm
      cases i:e.testBit (k - sh)
      . simp
      . exact absurd (hm i) (by simp [h1])
    . simp [h]
   simp only [h1,ai,h2,Bool.xor_false,↓reduceIte]
   cases w.testBit k <;> cases w.testBit (k+sh) <;> rfl
 . simp only [Bool.not_eq_true] at h1
   by_cases h:sh <= k
   . have f:sh+(k - sh)=k:=by omega
     by_cases h2:e.testBit (k - sh)=true
     . simp only [h1,ao,Bool.xor_false,h,decide_true,ae,
        f,h2,ai,Bool.false_eq_true,↓reduceIte,and_self]
       cases w.testBit k <;> cases w.testBit (k - sh) <;> rfl
     . simp only [Bool.not_eq_true] at h2;simp [h1,h,h2]
   . simp [h1,h]
def u3:List (ℕ×ℕ)->ℕ->ℕ
 | [],w=>w
 | (sh,f)::e,w=>Ga sh f (u3 e w)
lemma bU (e:List (ℕ×ℕ)) (f:∀ p ∈ e,p.2&&&(p.2<<<p.1)=0) (m g k nu:ℕ) (s:Finset ℕ) : j3 (e5 m) (f4 m) g k nu s -> j3 (e5 (u3 e m)) (f4 (u3 e m)) (u3 e g) k nu (s.image (u3 e)):=by
 have n:∃ π:Equiv.Perm ℕ,∀ w j,(u3 e w).testBit j=w.testBit (π j):=by
  induction e with
  | nil=>exact ⟨Equiv.refl _,fun _ _=>rfl⟩
  | cons p l ih =>
   rcases p with ⟨sh,i⟩;have hp:i&&&(i<<<sh)=0:=f (sh,i) (List.mem_cons_self ..);obtain ⟨π',hπ'⟩:=ih (fun q hq=>f q (List.mem_cons_of_mem _ hq));refine ⟨(eP hp).trans π',fun w j=>?_⟩;exact (eQ hp (u3 l w) j).trans (hπ' w _)
 obtain ⟨π,hπ⟩:=n;exact cC (u3 e) π hπ m g k nu s
def k7 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def k5 (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=¬ j3 (e5 M) (f4 M) (g1&&&M) k 1 (k7 M A)
def B3:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::B3 xs (am/2) else B3 xs (am/2)
def B (am:ℕ):List ℕ:=B3 X am
lemma Hk {M k:ℕ} (h:u0 M k):k5 M X k:=h
lemma As {M k:ℕ} (h:k5 M X k):u0 M k:=h
lemma dR {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):k7 M A ⊆ k7 M A':=by
 intro x hx;simp only [k7,aF,aw,mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Gz {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A') (h':k5 M A' k):k5 M A k :=
 fun hb=>h' (G5 hb (dR h))
lemma bE {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':k5 M A' k):k5 M A k :=
 Gz (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
lemma T2 (L:List ℕ):∀ (am a:ℕ),a ∈ B3 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [B3] at ha
 | cons x xs ih =>
  intro am a ha;simp only [B3] at ha
  split_ifs at ha
  . rcases mem_cons.mp ha with rfl | h'
    . exact mem_cons.mpr (Or.inl rfl)
    . exact mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact mem_cons.mpr (Or.inr (ih _ _ ha))
lemma aL (am:ℕ) {M k:ℕ} (h:u0 M k):k5 M (B am) k :=
 Gz (fun a ha=>T2 X am a ha) h
def e3 (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop:=∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ k7 M A->(∀ r ∈ req,r&&&M ∈ S)->¬ m5 (e5 M) (f4 M) (g1&&&M) 1 0 zs S
lemma Ah {M K:ℕ} {A:List ℕ} (h:e3 M A K []) : k5 M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=bX hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
lemma cH (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:e3 M A' K req) (h2:e3 M A K (w::req)):e3 M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f;intro r hr;rcases mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f;intro x hx;have h:=hS hx;simp only [k7,aF,aw,mem_map] at h ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=h;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [or_eq_true,beq_iff_eq,ap] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def N0 (M:ℕ) (req:List ℕ) (l:List J):Bool:=req.all (fun r=>(l.map J.tt).contains (land r M))
def l5 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=t4 M target (List.range i4)
 let e:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (u4 e []).map (K1 pairs lanes)
def y3 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=t4 M target (List.range i4)
 beq (land M c5) M &&
 beq target (land g1 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (f3 lanes.length) &&
 beq i (k6 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g1 p.1) 0&&!beq (land g1 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (H2 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d0 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=t4 M target (List.range i4)
 beq (land M c5) M &&
 beq target (land g1 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (f3 lanes.length) &&
 beq h (k6 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g1 p.1) 0&&!beq (land g1 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def k4 (M target e m60:ℕ):Bool :=
 let pairs:=t4 M target (List.range i4)
 beq (land M c5) M &&
 beq target (land g1 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1)
def b6 (M e f K:ℕ) (lanes:List (ℕ×ℕ)):Bool := beq e (f3 lanes.length) && beq f (k6 K lanes) && ble K 15 && lanes.all (fun p=>beq (land p.1 M) p.1 && !beq (land g1 p.1) 0&&!beq (land g1 p.1) p.1 && ble 1 p.2&&ble p.2 (16+K))
lemma b9 {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} (hb:k4 M target e m60=true) (hl:b6 M f h K lanes=true) : d0 M target e m60 f h K lanes=true:=by
 unfold d0;unfold k4 at hb;unfold b6 at hl;simp only [and_eq_true] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma cD (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J) (A:List ℕ) : y3 M target f m60 h i K lanes e A = (d0 M target f m60 h i K lanes && decide (e.map J.tt).Nodup && e.all (H2 M (t4 M target (List.range i4)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Ic:∀ (xs acc:List ℕ) (y:ℕ),y ∈ u4 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [u4]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc;rw [u4,if_pos hc,ih,mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [u4,if_neg hc,ih,mem_cons,mem_cons]
    tauto
lemma cE:∀ (xs acc:List ℕ),acc.Nodup->(u4 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [u4];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [u4,if_pos hc];exact ih acc h
  . rw [u4,if_neg hc];exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
lemma fI (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(K1 pairs lanes w).tt=w:=rfl
lemma dL (pairs lanes:List (ℕ×ℕ)) : ∀ L:List ℕ,(L.map (K1 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,fI]
lemma Il (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) : (l5 M target lanes A).map J.tt =
   u4 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 dL _ _ _
lemma dJ {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y) (h0:beq y 0=false) (h1:beq y M=false) : H2 M pairs lanes (K1 pairs lanes y)=true:=by
 unfold H2 K1;simp only [hy,h0,h1,ad,Nat.beq_refl,ai]
lemma Ii {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J} (hw:w ∈ l5 M target lanes A) : ∃ x ∈ A,w=K1 (t4 M target (List.range i4)) lanes (land x M) /\ beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [l5,mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Ic _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,mem_map,and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Ba {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} (h:d0 M target e m60 f i K lanes=true) : y3 M target e m60 f i K lanes (l5 M target lanes A) A=true:=by
 rw [cD,h,ae];simp only [and_eq_true,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Il];exact cE _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Ii hw;exact dJ (by rw [i0,i0,al,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((l5 M target lanes A).map J.tt).contains (land x M))=true
   rw [Il]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [ah];apply List.contains_iff_mem.mpr;apply (Ic _ _ _).mpr;left;simp only [List.mem_filter,mem_map,and_eq_true,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Ii hw;exact List.contains_iff_mem.mpr (mem_map.mpr ⟨x,hx,rfl⟩)
lemma E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) : ∀ x ∈ a::l,P x:=dS ha hl
lemma bN {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:e3 M A K req'):e3 M A K req :=
 fun zs S j hS f i =>
  h zs S j hS (fun r hr=>f r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) i
lemma aE {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:k5 M A K) : e3 M A K req:=by
 intro zs S f hS _ e;exact h (G5 (T3 (Gx (m9 e)) f (le_refl 1)) hS)
lemma Ib {M target xa m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J} {A req:List ℕ} (zp:y3 M target xa m60 j k K lanes v A=true) (hL:∀ p ∈ lanes,k5 p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>N0 M req l&&x3 m60 j k K l),
   ∀ zs:List ℕ,zs.length<=K->¬ m5 (e5 M) (f4 M) target 1 0 zs (l.map J.tt).toFinset) :
  e3 M A K req:=by
 unfold y3 at zp
 simp only [and_eq_true,Bool.not_eq_true',beq_eq,ble_eq,i0,q5,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,ap] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,xe⟩,xd⟩,hngoal⟩,x2⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have xy:target≠0:=fun he=>by simp [he] at xe
 have xx:target≠M:=fun he=>by simp [he] at xd
 let pairs:=t4 M target (List.range i4)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Be M target (List.range i4)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j3 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (k7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,xm⟩,xl⟩,xg⟩,_⟩:=zg p hp
  have z0:target&&&p.1=g1&&&p.1:=by
   rw [i,al,an M p.1,ze]
  refine ⟨ze,?_,?_,xg,?_⟩
  . rw [z0];intro he;simp [he] at xm
  . rw [z0];intro he;simp [he] at xl
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy xn x1;rw [<- i] at x1
 let l:=v.filter (fun w=>decide (w.tt ∈ S))
 have zu:l ∈ v.sublists:=List.mem_sublists.mpr List.filter_sublist
 have z1:(l.map J.tt).Nodup:=by
  have xf:(l.map J.tt).Sublist (v.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zi.sublist xf
 have f:∀ w ∈ l,e0 M pairs lanes w:=fun w hw =>
  T6 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,aw,mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xk;have zj:=zy xk;simp only [k7,aF,aw,mem_map] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,xt,xs⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,xb,zk⟩:=mem_map.mp m;exact ⟨w,⟨xb,zk.symm ▸ xk⟩,zk⟩
 have hpor':m5 (e5 M) (f4 M) target 1 0 zs (l.map J.tt).toFinset:=zo ▸ x1;have htr':=m9 hpor'
 have zq:l.length<=K+1:=by
  have:=n3 htr';rw [bf z1,List.length_map] at this;omega
 have xj:=S8 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=M4 f (by omega)
 have z2:=l6 lanes.length (k6 K lanes) (f1 l) xj.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=t _ m;rw [xj.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:q2 (fun M'=>k7 M' A) lanes K 1 (k - f1 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have ye:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,xj.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,k7 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,xc⟩:=mem_map.mp (zc w zl)
  have xu:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- xc,al,an M _,ye.1]
  rw [xu]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have xi:(k - f1 l)&&&j=j:=by
  rw [zw];exact G4 (avM_fn:=fun M'=>k7 M' A) z z1 f zv htr' o
 have yd:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=G3 s f htr';rw [hl,B1] at h1
    have zt:0 < pairs.length:=by
     have xp:∃ b < i4,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply xy;apply aq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i4
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have xh:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,aj,xh,ao]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [aj,A8] at this;simp [hb'] at this;exact this
        rw [i,aj,y,ao]
     have xq:∃ b < i4,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply xx;apply aq;intro b
      by_cases hb':b < i4
      . by_cases y:M.testBit b=true
        . have xw:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [xw,y]
        . have xh:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,aj,xh,ao]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [aj,A8] at this;simp [hb'] at this;exact this
        rw [i,aj,y,ao]
     obtain ⟨p,xg,yb,ya⟩:=xp;obtain ⟨q,y2,y1,xz⟩:=xq
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,Au,M2,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨xg,yb,ya⟩,q,⟨y2,y1,xz⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have yc:x3 m60 j k K l=true:=by
  unfold x3;simp only [yd,ad,ae,and_eq_true,ble_eq,beq_eq,i0];refine ⟨⟨⟨zq,xi⟩,?_⟩,?_⟩
  . rw [x2]
    cases xr:beq l.length (K+1)
    . simp only [ad];exact G3 s f htr'
    . simp only [ac];exact D4 s z1 f htr' o (beq_eq.mp xr)
  . split_ifs with h
    . rw [x2];exact Am s z1 f htr' o h
    . rfl
 have zr:N0 M req l=true:=by
  simp only [N0,List.all_eq_true,i0,ap];intro r hr;have xo:=xn r hr;rw [<- zo] at xo;exact List.mem_toFinset.mp xo
 have zn:l ∈ v.sublists.filter (fun l=>N0 M req l&&x3 m60 j k K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,yc]⟩
 exact zz l zn zs o hpor'
lemma aW {M target zc m60 m j K:ℕ} {lanes:List (ℕ×ℕ)} {e:List J} {A:List ℕ} (zp:y3 M target zc m60 m j K lanes e A=true) (hL:∀ p ∈ lanes,k5 p.1 A (p.2 - 1)) (zr:x3 m60 m j K e=true -> !j7 M target zc m60 m K true 0 (sub j (f1 e)) e=true) : e3 M A K A:=by
 unfold y3 at zp
 simp only [and_eq_true,Bool.not_eq_true',beq_eq,ble_eq,i0,q5,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,ap] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zi,r⟩,x1⟩,zz⟩,zu⟩,zo⟩,zh⟩,zv⟩,hK15⟩,zj⟩,
  f⟩,zk⟩,ze⟩,z0⟩:=zp
 have xj:target≠0:=fun he=>by simp [he] at x1
 have xi:target≠M:=fun he=>by simp [he] at zz
 let pairs:=t4 M target (List.range i4)
 have o:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Be M target (List.range i4)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j3 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (k7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zf,xh⟩,xg⟩,x2⟩,_⟩:=zj p hp
  have z2:target&&&p.1=g1&&&p.1:=by
   rw [r,al,an M p.1,zf]
  refine ⟨zf,?_,?_,x2,?_⟩
  . rw [z2];intro he;simp [he] at xh
  . rw [z2];intro he;simp [he] at xg
  . rw [z2];exact hL p hp
 have y:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zj p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S v zw xl zx;rw [<- r] at zx
 let l:=e.filter (fun w=>decide (w.tt ∈ S))
 have xc:l=e:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z,zd⟩:=mem_map.mp (z0 w hw);have xk:=xl u z;rw [zd] at xk;exact decide_eq_true xk
 have k:∀ w ∈ e,e0 M pairs lanes w:=fun w hw=>T6 (zk w hw)
 have xb:(e.map J.tt).toFinset=S:=by
  rw [<- xc];ext x;simp only [l,aw,mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xs⟩,rfl⟩;exact xs
  . intro xf;have zl:=zw xf;simp only [k7,aF,aw,mem_map] at zl;rcases zl with ⟨⟨u,z,rfl⟩,xq,xp⟩;rcases ze u z with (h0 | h1) | t
    . exact absurd h0 xq
    . exact absurd h1 xp
    . obtain ⟨w,zy,zm⟩:=mem_map.mp t;exact ⟨w,⟨zy,zm.symm ▸ xf⟩,zm⟩
 have hpor':m5 (e5 M) (f4 M) target 1 0 zs (e.map J.tt).toFinset:=xb ▸ zx;have htr':=m9 hpor'
 have zq:e.length<=K+1:=by
  have:=n3 htr';rw [bf f,List.length_map] at this;omega
 have xe:=S8 K lanes (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zn:=M4 k (by omega)
 have za:=l6 lanes.length (k6 K lanes) (f1 e) xe.1 zn.1 (fun idx i=>by
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have:=y _ t;rw [xe.2 idx i,(zn.2 idx i).1];have:=(zn.2 idx i).2;omega)
 have zg:q2 (fun M'=>k7 M' A) lanes K 1 (j - f1 e) e:=by
  rw [zv];refine ⟨za.1,fun idx i=>?_⟩
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have y2:=s _ t;have hlb:=y _ t;rw [za.2 idx i,xe.2 idx i,(zn.2 idx i).1];have hsl:=(zn.2 idx i).2;refine ⟨by omega,0,0,k7 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,z,zd⟩:=mem_map.mp (z0 w hw)
  have xr:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zd,al,an M _,y2.1]
  rw [xr]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have xd:(j - f1 e)&&&m=m:=by
  rw [zh];exact G4 (avM_fn:=fun M'=>k7 M' A) s f k zg htr' v
 have y1:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=G3 o k htr';rw [hl,B1] at h1
    have zt:0 < pairs.length:=by
     have xm:∃ b < i4,M.testBit b=true/\target.testBit b=true:=by
      by_contra zb;push Not at zb
      apply xj;apply aq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i4
      . by_cases z1:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (zb b hb' z1)
        . have xa:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,aj,xa,ao]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [aj,A8] at this;simp [hb'] at this;exact this
        rw [r,aj,z1,ao]
     have xn:∃ b < i4,M.testBit b=true/\target.testBit b=false:=by
      by_contra zb;push Not at zb
      apply xi;apply aq;intro b
      by_cases hb':b < i4
      . by_cases z1:M.testBit b=true
        . have xt:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (zb b hb' z1)
           . rfl
          rw [xt,z1]
        . have xa:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,aj,xa,ao]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [aj,A8] at this;simp [hb'] at this;exact this
        rw [r,aj,z1,ao]
     obtain ⟨p,x2,xy,xx⟩:=xm;obtain ⟨q,xw,xv,xu⟩:=xn
     have t:(p,q) ∈ pairs:=by
      simp only [pairs,Au,M2,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨x2,xy,xx⟩,q,⟨xw,xv,xu⟩,rfl⟩
     exact List.length_pos_of_mem t
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xz:x3 m60 m j K e=true:=by
  unfold x3;simp only [y1,ad,ae,and_eq_true,ble_eq,beq_eq,i0];refine ⟨⟨⟨zq,xd⟩,?_⟩,?_⟩
  . rw [zo]
    cases xo:beq e.length (K+1)
    . simp only [ad];exact G3 o k htr'
    . simp only [ac];exact D4 o f k htr' v (beq_eq.mp xo)
  . split_ifs with h
    . rw [zo];exact Am o f k htr' v h
    . rfl
 have h1:=Ht (avM_fn:=fun M'=>k7 M' A) xj xi o s K true 0
  (j - f1 e) zs e f k zg hpor' v
 rw [<- zu,<- zo,<- zh] at h1;have h2:=zr xz;change !j7 M target zc m60 m K true 0 (j - f1 e) e=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
lemma D3 {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} (j:d0 M target e m60 f h K lanes=true) (hL:∀ p ∈ lanes,k5 p.1 A (p.2 - 1)) (i:([⟨0,sub h (f1 (l5 M target lanes A)),l5 M target lanes A⟩]:List h7).all
   (fun s=>!j7 M target e m60 f K true s.ls s.pz s.ws)=true) :
  e3 M A K A :=
 aW (Ba j) hL (fun _=>by simpa using i)
lemma aZ {K m:ℕ}
  (e:X.all (fun x=>(land x c5==x)&&(x != 0)&&(x != c5))=true)
  (h:e3 c5 (B m) K (B m)) (zs:List ℕ) (hk:zs.length<=K) :
  ¬ m5 (e5 c5) (f4 c5) g1 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c5=x/\x≠0/\x≠c5:=by
  have hp:=List.all_eq_true.mp e x (T2 X m x hx);simpa [and_eq_true,i0,and_assoc] using hp
 have ht:g1&&&c5=g1:=L1.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=List.mem_toFinset.mp hx;have hp:=valid hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact List.mem_toFinset.mpr hx
lemma a3 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':k5 M A' k):k5 M A k:=bE h h'
lemma V (am:ℕ) {M k:ℕ} (h:u0 M k):k5 M (B am) k:=aL am h
lemma b5 {M k:ℕ} (h:u0 M k):k5 M X k:=h
lemma r6 {M k:ℕ} (h:k5 M X k):u0 M k:=h
lemma d6 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:e3 M A' K req) (h2:e3 M A K (w::req)):e3 M A K req:=cH w hA h1 h2
lemma d5 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:e3 M A K req'):e3 M A K req:=bN e h
lemma v0 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:k5 M A K):e3 M A K req:=aE req h
lemma j4 {M K:ℕ} {A:List ℕ} (h:e3 M A K []):k5 M A K:=Ah h
lemma N {a b:Bool} (h:(a&&b)=true):a=true:=(and_eq_true a b ▸ h).1
lemma O {a b:Bool} (h:(a&&b)=true):b=true:=(and_eq_true a b ▸ h).2
lemma I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=N (N (N h))
lemma G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=O (N (N h))
lemma H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=O (N h)
lemma F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=O h
def U3 (M:ℕ) (A:List ℕ):List ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Gv {M:ℕ} {A:List ℕ} {x:ℕ} : x ∈ U3 M A<->x ∈ k7 M A:=by
 simp only [U3,k7,List.mem_filter,mem_map,aF,aw,
  and_eq_true,Bool.not_eq_true',beq_eq,i0]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Lq:List (ℕ×ℕ) := [(5,541098242),(10,8454660),(15,132104),(20,2064),(25,32)]
def U5 (code:ℕ):List (ℕ×ℕ) :=
 let tr:=code % 2
 let r:=(code/2) % 720
 let c:=code/1440
 let r0:=r % 6;let r1:=(r/6) % 5;let r2:=(r/30) % 4;let r3:=(r/120) % 3;let r4:=(r/360) % 2
 let c0:=c % 6;let c1:=(c/6) % 5;let c2:=(c/30) % 4;let c3:=(c/120) % 3;let c4:=(c/360) % 2
 (if r4==0 then [] else [(6*r4,1056964608)]) ++
 (if r3==0 then [] else [(6*r3,16515072)]) ++
 (if r2==0 then [] else [(6*r2,258048)]) ++
 (if r1==0 then [] else [(6*r1,4032)]) ++
 (if r0==0 then [] else [(6*r0,63)]) ++
 (if c4==0 then [] else [(c4,17452565520)]) ++
 (if c3==0 then [] else [(c3,8726282760)]) ++
 (if c2==0 then [] else [(c2,4363141380)]) ++
 (if c1==0 then [] else [(c1,2181570690)]) ++
 (if c0==0 then [] else [(c0,1090785345)]) ++
 (if tr==0 then [] else Lq)
lemma L7 (s d:ℕ) (hd:1 <= d):(63<<<s)&&&((63<<<s)<<<(6*d))=0:=by
 apply aq;intro i;simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit]
 by_cases h1:s <= i
 . by_cases h2:6*d <= i
   . by_cases h3:s <= i - 6*d
     . have f:6 <= i - s:=by omega
       have e:63 < 2^(i - s):=lt_of_lt_of_le (by decide:63 < 2^6) (Nat.pow_le_pow_right (by omega) f);simp [Nat.testBit_lt_two_pow e]
     . simp [h3]
   . simp [h2]
 . simp [h1]
lemma L4 (s d:ℕ) (h1:1 <= d) (h5:d <= 5) : (1090785345<<<s)&&&((1090785345<<<s)<<<d)=0:=by
 have e:1090785345&&&(1090785345<<<d)=0:=by
  rcases (show d=1\/d=2\/d=3\/d=4\/d=5 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
 apply aq;intro i;simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit]
 by_cases hs:s <= i
 . by_cases hd:d <= i
   . by_cases f:s <= i - d
     . have h0:=congrArg (fun z:ℕ=>z.testBit (i - s)) e
       simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit,
        show d <= i - s by omega,decide_true,ae] at h0
       have h:i - d - s=i - s - d:=by omega
       simpa [hs,hd,f,h] using h0
     . simp [f]
   . simp [hd]
 . simp [hs]
lemma cZ (code:ℕ):∀ p ∈ U5 code,p.2&&&(p.2<<<p.1)=0:=by
 intro p hp;unfold U5 at hp;simp only [List.mem_append] at hp;rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact L7 24 _ (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact L7 18 _ (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact L7 12 _ (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact L7 6 _ (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact L7 0 _ (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact L4 4 _ (by omega) (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact L4 3 _ (by omega) (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact L4 2 _ (by omega) (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact L4 1 _ (by omega) (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact L4 0 _ (by omega) (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [Lq,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
def M7 (e:List (ℕ×ℕ)) (av':List ℕ):List ℕ->Bool
 | []=>true
 | x::xs=>av'.contains (u3 e x)&&M7 e av' xs
lemma dA (e:List (ℕ×ℕ)) (av':List ℕ) (xs:List ℕ) : M7 e av' xs=true<->∀ x ∈ xs,u3 e x ∈ av':=by
 induction xs with
 | nil=>simp [M7]
 | cons x xs ih =>
  simp [M7,Bool.and_eq_true,ap,ih]
def Hb (e:List (ℕ×ℕ)) (M M':ℕ) (av av':List ℕ):Bool := Nat.beq (u3 e M) M' && Nat.beq (u3 e (Nat.land g1 M)) (Nat.land g1 M') && M7 e av' av
def U (code M M':ℕ) (A A':List ℕ):Bool := Hb (U5 code) M M' (U3 M A) (U3 M' A')
lemma Y {code M M' k:ℕ} {A A':List ℕ} (e:U code M M' A A'=true) (h:k5 M' A' k):k5 M A k:=by
 unfold U Hb at e;simp only [Bool.and_eq_true,beq_eq,i0,dA] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=bU (U5 code) (cZ code) M (g1&&&M) k 1 (k7 M A) hb;rw [hM,hT] at hb';apply h;apply G5 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Gv.mp (f x (Gv.mpr hx))
lemma b4 {code M M' k:ℕ} (e:U code M M' X X=true) (h:u0 M' k):u0 M k :=
 As (Y e (Hk h))
lemma Ay:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(B3 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e
  unfold B3
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (T2 xs (m/2) x f),Ay xs (m/2) e.2⟩
  . exact Ay xs (m/2) e.2
def g4 (M_sub K_sub K:ℕ) (A:List ℕ):Bool:=beq (land M_sub c5) M_sub&&!beq (land g1 M_sub) 0&&!beq (land g1 M_sub) M_sub&&ble K ((A.filter (fun u=>f6 M_sub u)).length+K_sub)
lemma h8 {M_sub K_sub K m:ℕ}
  (r:X.all (fun x=>(land x c5==x)&&(x != 0)&&(x != c5))=true)
  (za:X.Nodup)
  (e:g4 M_sub K_sub K (B m)=true)
  (hL:k5 M_sub (B m) K_sub) :
  e3 c5 (B m) K (B m):=by
 unfold g4 at e;simp only [and_eq_true,Bool.not_eq_true',beq_eq,ble_eq,i0] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:g1&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:g1&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:g1&&&c5=g1:=L1.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c5=x/\x≠0/\x≠c5:=by
  have hp:=List.all_eq_true.mp r x (T2 X m x hx);simpa [and_eq_true,i0,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [k7,aF,aw,mem_map] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx;have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=m9 n
 have j:∀ t ∈ (B m).toFinset,j5 M_sub (k7 M_sub (B m)) (t&&&M_sub):=by
  intro t o;have hu:=List.mem_toFinset.mp o
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=Gw l z2 z1 zs 1 (B m).toFinset (k7 M_sub (B m)) z0 j;have s:(B m).Nodup:=Ay X m za
 have i:((B m).toFinset.filter (fun w=>f6 M_sub w=true)) =
   ((B m).filter (fun w=>f6 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>f6 M_sub w=true)).card =
   ((B m).filter (fun w=>f6 M_sub w)).length:=by
  rw [i,bf (s.filter _)]
 have f:mc<=K_sub:=by omega
 exact hL (T3 zb f (le_refl 1))
def G6 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List h7
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List h7) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List h7) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (q3 m60 l) (beq len K))
       (beq (d4 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List h7) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List h7)
       (Bool.rec (motive:=fun _=>List h7) []
        (G6 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List h7) []
       (Gr (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List h7) []
         (Gr (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List h7) []
           (G6 m60 e K req M ws sufsTl (succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def v9 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List J):List h7:=G6 m60 f K req M e (H4 true e) 0 h 0 []
lemma dH (l1 l2:List J):f1 (l1++l2)=f1 l1+f1 l2:=by
 induction l1 with
 | nil=>simp [f1]
 | cons w ws ih=>change w.c+f1 (ws++l2)=(w.c+f1 ws)+f1 l2;omega
lemma dP {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J} (hw:e0 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,au,r9,r8];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma Aj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool} {ws:List J} (e:∀ w ∈ ws,e0 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r) : (d4 d ws).testBit r=false:=by
 rw [l7];simp only [List.any_eq_false];intro w hw;have h1:=dP (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,aj,h1,ao];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma Gy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ws:List J} (f:∀ w ∈ ws,e0 M pairs lanes w) (h:d4 false ws=2^pairs.length - 1) : d4 true ws=2^pairs.length - 1:=by
 apply aq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [ar];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,l7,bj] at hf;obtain ⟨w,hw,e⟩:=hf;rw [l7,bj];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,aj,and_eq_true] at e;exact e.2
 . have i:pairs.length<=r:=by omega
   rw [Aj f r i,ar];simp [hr]
lemma Gt {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {l1 l2 ws:List J} (i:l2.Sublist ws) (h:∀ w ∈ l1,e0 M pairs lanes w) (f:∀ w ∈ ws,e0 M pairs lanes w) (e:d4 true (l1++l2)=2^pairs.length - 1) : lor (d4 true l1) (d4 true ws)=2^pairs.length - 1:=by
 apply aq;intro r;change ((d4 true l1)|||(d4 true ws)).testBit r=_;rw [ak]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [ar];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,A7,ak,or_eq_true] at hf;rcases hf with h1 | h2
   . rw [h1,ag]
   . rw [l7,bj] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(d4 true ws).testBit r=true:=by
      rw [l7,bj];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length<=r:=by omega
   rw [Aj h r j,Aj f r j,ar];simp [hr]
lemma bJ {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hK15:K<=15) (h:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) {p q:List J} (l:∀ w ∈ p,e0 M pairs lanes w) (n:∀ w ∈ q,e0 M pairs lanes w) (s:(p++q).length<=K+1) (hg:(k6 K lanes - f1 (p++q))&&&f3 lanes.length=f3 lanes.length) : (k6 K lanes - f1 p)&&&f3 lanes.length=f3 lanes.length:=by
 have t:=S8 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,e0 M pairs lanes w:=fun w hw=>by
  rcases mem_append.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=M4 m (by omega);have j:=M4 l (by simp at s;omega)
 have i:=l6 lanes.length (k6 K lanes) (f1 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=l6 lanes.length (k6 K lanes) (f1 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [t7 lanes.length _ i.1] at hg;rw [t7 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:g8 p idx<=g8 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [g8]
  | cons w ws ih=>simp only [List.cons_append,g8];exact Nat.add_le_add_left ih _
 omega
lemma Gu {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ} (zt:K<=15) (zi:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) : ∀ (ws acc l2:List J), l2.Sublist ws -> ((acc.reverse++ws).map J.tt).Nodup -> (∀ w ∈ acc.reverse++ws,e0 M pairs lanes w) -> N0 M req (acc.reverse++l2)=true -> x3 (2^pairs.length - 1) (f3 lanes.length) (k6 K lanes) K (acc.reverse++l2)=true -> (⟨0,k6 K lanes - f1 (acc.reverse++l2),acc.reverse++l2⟩:h7) ∈ G6 (2^pairs.length - 1) (f3 lanes.length) K req M ws (H4 true ws) acc.length (k6 K lanes - f1 acc.reverse) (d4 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold x3 at q;simp only [and_eq_true,Bool.not_eq_true',ble_eq,beq_eq,i0] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:d4 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Gy o hnc
  unfold G6
  have zh:(!acc.isEmpty&&beq (d4 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:Bool.rec
    (Bool.rec true (q3 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (d4 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [e1,false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [e1,↓reduceIte];have zs:acc.length=K:=beq_eq.mp h2;simp [zs] at zr;exact zr
   . simp only [e1,↓reduceIte];simp [h1] at hnc;exact beq_eq.mpr hnc
  rw [zh]
  change (⟨0,k6 K lanes - f1 acc.reverse,acc.reverse⟩:h7) ∈
   Bool.rec (motive:=fun _=>List h7) [] [⟨0,k6 K lanes - f1 acc.reverse,acc.reverse⟩]
    (Bool.rec
     (Bool.rec true (q3 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (d4 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,e0 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:e0 M pairs lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,e0 M pairs lanes x:=fun x hx=>o x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have zl:∀ x ∈ acc.reverse++l2,e0 M pairs lanes x:=fun x hx=>by
   rcases mem_append.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold x3 at i;simp only [and_eq_true,Bool.not_eq_true',ble_eq,beq_eq,i0] at i
  have l:d4 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Gy zl hnc
  rw [dF true (w::ws)];unfold G6;simp only [mem_append]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=List.any_eq_true.mp zd;have f:=List.all_eq_true.mp z1 r zm;rw [ap] at f;have zb:land r M=w.tt:=beq_eq.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [List.map_cons,List.nodup_cons] at zj;rw [List.map_append,mem_append] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (d4 true acc.reverse) (d4 true ws)=2^pairs.length - 1 :=
    Gt hsub' h j l
   simp only [v,k,Nat.beq_refl,e1,false_eq_true,↓reduceIte]
   have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have u:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zf.sublist (u.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,e0 M pairs lanes x:=fun x hx=>by
    rcases mem_append.mp hx with ha | zu
    . exact h x ha
    . exact j x zu
   exact ih acc l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (succ acc.length) (K+1)=true:=by
    apply ble_eq.mpr;have hl:=i.1.1.1.2;simp only [length_append,List.length_reverse,length_cons] at hl;omega
   have n:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have zc:f1 (w::acc).reverse=f1 acc.reverse+w.c:=by
    rw [ay,dH];change f1 acc.reverse+(w.c+0)=_;omega
   have ze:sub (k6 K lanes - f1 acc.reverse) w.c =
     k6 K lanes - f1 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,e0 M pairs lanes x:=fun x hx=>by
    rw [ay,mem_append,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',e0 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k6 K lanes - f1 (w::acc).reverse)&&&f3 lanes.length =
     f3 lanes.length:=by
    apply bJ zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (d4 true acc.reverse) w.s1=d4 true (w::acc).reverse:=by
    rw [ay,A7];change (d4 true acc.reverse)|||w.s1=(d4 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (d4 true (w::acc).reverse) (d4 true ws)=2^pairs.length - 1:=by
    apply Gt hsub' m j;rw [n];exact l
   simp only [s,e1,↓reduceIte,H5,ze,i0,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [ay,ax] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,e0 M pairs lanes x:=by
    simpa [ay,ax] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
lemma bY {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J} {A req:List ℕ} (za:y3 M target z m60 j f K lanes k A=true) (hL:∀ p ∈ lanes,k5 p.1 A (p.2 - 1)) (zn:(v9 m60 j f K req M k).all
   (fun s=>!j7 M target z m60 j K true s.ls s.pz s.ws)=true) :
  e3 M A K req:=by
 have zv:=za;unfold y3 at za
 simp only [and_eq_true,Bool.not_eq_true',beq_eq,ble_eq,i0,q5,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,ap] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have xa:target≠0:=fun he=>by simp [he] at zt
 have x2:target≠M:=fun he=>by simp [he] at zr
 let pairs:=t4 M target (List.range i4)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=Be M target (List.range i4)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j3 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (k7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,xb⟩,_⟩:=t p hp
  have o:target&&&p.1=g1&&&p.1:=by
   rw [zq,al,an M p.1,z1]
  refine ⟨z1,?_,?_,xb,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,e0 M pairs lanes w:=fun w hw=>T6 (zb w hw);apply Ib zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=and_eq_true _ _ ▸ zh
 have zc:(⟨0,f - f1 l,l⟩:h7) ∈ v9 m60 j f K req M k:=by
  unfold v9;rw [zf,q,r]
  have h1:=Gu zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [f1,d4] using h1
 have zd:∀ w ∈ l,e0 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map J.tt).Nodup:=m.sublist (i.map J.tt);have htr':=m9 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=n3 htr';rw [bf zg,List.length_map] at this;omega
 have zw:=S8 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=M4 zd (by omega)
 have x:=l6 lanes.length (k6 K lanes) (f1 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:q2 (fun M'=>k7 M' A) lanes K 1 (f - f1 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have xc:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,k7 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=mem_map.mp (z0 w (i.subset hw))
  have x1:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,al,an M _,xc.1]
  rw [x1]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Ht (avM_fn:=fun M'=>k7 M' A) xa x2 zk n K true 0
  (f - f1 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=List.all_eq_true.mp zn ⟨0,f - f1 l,l⟩ zc;change !j7 M target z m60 j K true 0 (f - f1 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
lemma c6 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} (A req:List ℕ) (j:d0 M target f m60 e h K lanes=true) (hL:∀ p ∈ lanes,k5 p.1 A (p.2 - 1)) (i:(v9 m60 e h K req M (l5 M target lanes A)).all
   (fun s=>!j7 M target f m60 e K true s.ls s.pz s.ws)=true) :
  e3 M A K req :=
 bY (Ba j) hL i
lemma d7 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} (A:List ℕ) (j:d0 M target f m60 e h K lanes=true) (hL:∀ p ∈ lanes,k5 p.1 A (p.2 - 1)) (i:(v9 m60 e h K [] M (l5 M target lanes A)).all
   (fun s=>!j7 M target f m60 e K true s.ls s.pz s.ws)=true) :
  k5 M A K :=
 Ah (c6 A [] j hL i)
lemma m0 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} (j:d0 M target f m60 e h K lanes=true) (hL:∀ p ∈ lanes,u0 p.1 (p.2 - 1)) (i:(v9 m60 e h K [] M (l5 M target lanes X)).all
   (fun s=>!j7 M target f m60 e K true s.ls s.pz s.ws)=true) :
  u0 M K :=
 As (d7 X j (fun p hp=>Hk (hL p hp)) i)
lemma aK {M target e m60 h i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List J} (hI:f=l5 M target lanes A) (k:d0 M target e m60 h i K lanes=true) (hL:∀ p ∈ lanes,k5 p.1 A (p.2 - 1)) (j:([⟨0,sub i (f1 f),f⟩]:List h7).all
   (fun s=>!j7 M target e m60 h K true s.ls s.pz s.ws)=true) :
  e3 M A K A:=by
 subst hI;exact D3 k hL j
abbrev B5 (cell target ngoal m60 guard k:ℕ) (s:h7):Bool := !j7 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev fE (cell target ngoal m60 guard k:ℕ) (q:Bool×h7):Bool := !j7 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a4 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool := (v9 M60 GD BI K req M (l5 M T L A)).all (B5 M T NG M60 GD K)
lemma dC {K m60 v:ℕ} {o:List ℕ} (za:d0 c5 g1 v m60 0 0 K []=true)
  (y:X.all (fun x=>(land x c5==x)&&(x != 0)&&(x != c5))=true)
  (z2:(v9 m60 0 0 K [] c5 (l5 c5 g1 [] X)).all
   (fun s=>o.any (fun m=>s.ws.map J.tt==B m))=true)
  (z1:∀ m ∈ o,e3 c5 (B m) K (B m)) :
  u0 c5 K:=by
 have f:=Ba (A:=X) za;have z0:=f;unfold y3 at f
 simp only [and_eq_true,Bool.not_eq_true',beq_eq,ble_eq,i0,q5,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,ap] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,u⟩,hguard⟩,hbinit⟩,zb⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=t4 c5 g1 (List.range i4)
 have p:∀ w ∈ l5 c5 g1 [] X,e0 c5 pairs [] w :=
  fun w hw=>T6 (j w hw)
 apply As;apply Ah;apply Ib z0 Z;intro l hl zs hz hp;obtain ⟨i,q⟩:=List.mem_filter.mp hl;have t:l.Sublist (l5 c5 g1 [] X):=List.mem_sublists.mp i;obtain ⟨r,z⟩:=and_eq_true _ _ ▸ q
 have n:(⟨0,0 - f1 l,l⟩:h7) ∈
   v9 m60 0 0 K [] c5 (l5 c5 g1 [] X):=by
  unfold v9
  have h1:=Gu (lanes:=[]) zb (fun _ h=>by cases h)
   (l5 c5 g1 [] X) [] l t
   (by simpa using k) (by simpa using p)
   (by simpa using r) (by simpa [u,f3,k6] using z)
  rw [u];simpa [f1,d4,f3,k6] using h1
 have h:=List.all_eq_true.mp z2 ⟨0,0 - f1 l,l⟩ n;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact aZ y (z1 m hm) zs hz hp
abbrev bl:=67645734912
abbrev bn:=34905131040
abbrev bo:=8726282760
abbrev bp:=1056964608
abbrev bq:=2181570690
abbrev br:=16515072
abbrev bs:=4363141380
abbrev bt:=17452565520
abbrev bu:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev bv:=0x7ffffffffffffffffffffffff
abbrev bw:=0x7fffffffffffffff
abbrev bx:=1090785345
abbrev bz:=0xffffffffffffffffffffffff
abbrev bL:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev bR:=258048
abbrev ca:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cb:=0xffffffffffffffffffffffffffffffffffff
abbrev cc:=0xffffffffffffffff
abbrev cd:=0xfffffffffffffffffffffffffffffffffffffff
abbrev ce:=0xfffffffffffffff
abbrev cf:=46903590955
abbrev cg:=0x7ffffffff
abbrev ch:=0x820820820820820820
abbrev ci:=0x20820820820
abbrev cj:=0x820820820820820
abbrev cl:=0x820820820820820820820820820820820820820820820820820820820820820820820
abbrev cm:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev cn:=0x20820820820820820
abbrev co:=0x820820820820
abbrev cp:=0x820820820820820820820820820
abbrev cq:=31138633565
abbrev cr:=0x820820
abbrev cs:=67662512127
abbrev ct:=59978772535
abbrev cu:=46182173419
abbrev cv:=67628691328
abbrev cw:=26172555264
abbrev cx:=0x820820820
abbrev cy:=0x20820820820820
abbrev cz:=66521915261
abbrev da:=63250341946
abbrev db:=0xfffffffff
abbrev dc:=0x7ffffffffffffffffffffff
abbrev dd:=29444124699
abbrev de:=0xfffffffffffffffffffffffffffffffffff
abbrev df:=0x20820820820820820820820820820820820
abbrev dg:=56707203072
abbrev dh:=10905231360
abbrev di:=732695275
abbrev dj:=0x20820820
abbrev dk:=45108169386
abbrev dl:=55848419328
abbrev dm:=51266715695
abbrev dn:=27917395584
abbrev dp:=0x3fffffffffffffffffffffffffffffffffffff
abbrev dq:=402753024
abbrev dr:=41886154791
abbrev ds:=30534647808
abbrev dt:=15985091105
abbrev du:=436315776
abbrev dv:=0x20820820820820820820
abbrev dw:=68719472703
abbrev dx:=46903767083
abbrev dy:=41439879168
abbrev dz:=0x20820820820820820820820820
abbrev ea:=732868651
abbrev eb:=65447116800
abbrev ec:=64356335355
abbrev ed:=57797726261
abbrev ee:=32715696000
abbrev ef:=27917393920
abbrev eg:=11995709451
abbrev eh:=0xffffffffffffff
abbrev ei:=0x8628e3924924924921
abbrev ej:=0xfffffffffffffffffffffffff
abbrev ek:=14913024
abbrev el:=187432971
abbrev em:=63250345600
abbrev en:=60144451584
abbrev eo:=0x20820
abbrev ep:=732692523
abbrev er:=704817792
abbrev es:=687865897
abbrev et:=1006882620
abbrev eu:=68702957631
abbrev ev:=63250341888
abbrev ew:=62159818809
abbrev ex:=58888249398
abbrev ey:=52616945118
abbrev ez:=47994372096
abbrev fa:=32715694080
abbrev fb:=28353603200
abbrev fc:=20719939603
abbrev fd:=15045567009
abbrev fe:=0x8669a69a69a79e79e78e49658618628a28a2
abbrev ff:=0x820820820820820820820820820820820820
abbrev fg:=715653120
abbrev fh:=0xfffffffffffffffffffff
abbrev fj:=0xfffff
abbrev fk:=14945913
abbrev fl:=11184768
abbrev fm:=67612438462
abbrev fo:=63265549952
abbrev fp:=62292471424
abbrev fq:=52697423196
abbrev fr:=51643600256
abbrev fs:=50175934464
abbrev ft:=45812984448
abbrev fu:=45812812416
abbrev fv:=33806217247
abbrev fw:=30072112896
abbrev fx:=28360312448
abbrev fy:=15985091072
abbrev fz:=13824492065
abbrev ga:=956538489
abbrev gb:=688036457
abbrev gc:=0x20820820820820820820820820820820
abbrev gf:=721599211
abbrev gg:=419532825
abbrev gh:=184549387
abbrev gi:=65431388220
abbrev gj:=63265308730
abbrev gk:=58888249344
abbrev gl:=52734385630
abbrev gm:=49073356845
abbrev gn:=40349204517
abbrev gp:=28998108864
abbrev gq:=22900901205
abbrev gr:=22900899840
abbrev gu:=11995754496
abbrev gv:=0x820820820820820820820820820820
abbrev gw:=7247831073
abbrev gx:=0x3ffff
abbrev gy:=715827840
abbrev gz:=587345955
abbrev ia:=167813130
abbrev ib:=67612434432
abbrev ic:=61083975680
abbrev ie:=59993190400
abbrev ig:=56922427445
abbrev ii:=54526156800
abbrev ij:=52730941462
abbrev ik:=47244643116
abbrev il:=46892494848
abbrev im:=42540466176
abbrev io:=22900899861
abbrev ip:=20401172499
abbrev iq:=13958644557
abbrev ir:=10737459840
abbrev it:=0x8e49669a69a68e38e38e38e3924
abbrev iu:=0x8a49669a69a68e38e38e38e3924
abbrev iv:=436314112
abbrev iw:=64424759100
abbrev ix:=62277263418
abbrev iy:=54525952050
abbrev iz:=47994552320
abbrev ja:=45801971712
abbrev jb:=45097328682
abbrev jc:=44711280681
abbrev jd:=41449684992
abbrev je:=38177341440
abbrev jf:=37590138915
abbrev jg:=35554328590
abbrev jh:=28991141595
abbrev ji:=23622410240
abbrev jj:=19634061312
abbrev jk:=15712387105
abbrev jl:=11811205131
abbrev jm:=988524160
abbrev jn:=704815146
abbrev jo:=687868521
abbrev jp:=443025024
abbrev jq:=0x7fffffffffffff
abbrev jr:=0x9679e59a79e2928a28a28a28a289249659659659659659659659a69a69a69a18a38e3
abbrev js:=0x41040000000000001000040041000000000001000001040040040041040000001000
abbrev jt:=0x41000001000041000041041040000040000000000041041040040041001040000041
abbrev ju:=0x41000001000001000040041040000000000000000001000000040000001040000001
abbrev jv:=0x40000040040041041041001041041000000000001000001001001000040040040000
abbrev jw:=0x1040040040001041041000041001000000000000000001001001000000040040000
abbrev jx:=0x1040000040000001000040041000000001001040001040000000000000000000000
abbrev jy:=10750569
abbrev jz:=0x41041040000040000041001040041041041000000000001001000001000000000
abbrev kc:=0x41000000040040041041001040041041041041040000001001001041000001040
abbrev kd:=7518027783
abbrev ke:=0x1041001001041001000000000000000040000040041040000040000000000000
abbrev kf:=0x1000041040000040001000000001001000041000000000000041001040000001
abbrev kg:=839065650
abbrev kh:=721596459
abbrev ki:=715655808
abbrev kj:=67628687360
abbrev kk:=64356335296
abbrev kl:=62277267130
abbrev km:=59070218295
abbrev kn:=56922210357
abbrev ko:=55834791220
abbrev kp:=54526160000
abbrev kq:=46182346795
abbrev kr:=460064448
abbrev ks:=45108169344
abbrev kt:=45097331370
abbrev ku:=40812150822
abbrev kv:=38168166435
abbrev kx:=35486171146
abbrev ky:=33806219231
abbrev kz:=32723435520
abbrev la:=31625052189
abbrev lc:=28353495040
abbrev ld:=27924104832
abbrev lf:=26843545625
abbrev lg:=255590415
abbrev lh:=11417419809
abbrev li:=0x820820820820820820820
abbrev lj:=0x1000001041001000000000000040040041040000000040000040001000000
abbrev lk:=15179385
abbrev ll:=11451115
abbrev lm:=783998976
abbrev ln:=7516221447
abbrev lp:=721423083
abbrev lq:=680002081
abbrev lr:=453095451
abbrev lu:=443023360
abbrev lv:=150995529
abbrev lw:=60129771520
abbrev lx:=57996214326
abbrev ly:=57797729653
abbrev lz:=57797509173
abbrev ma:=56706990132
abbrev mb:=55616471091
abbrev md:=52734382110
abbrev me:=52666211546
abbrev mf:=49085153325
abbrev mg:=47256177408
abbrev mh:=46903590912
abbrev mi:=42540466215
abbrev mj:=40802344998
abbrev ml:=35486339082
abbrev mm:=35435841738
abbrev mo:=32723437440
abbrev mq:=31625170944
abbrev mr:=30534533120
abbrev ms:=27924103168
abbrev mt:=23628087296
abbrev mu:=18253680657
abbrev mv:=15985090593
abbrev mw:=11690123809
abbrev mx:=11417428001
abbrev my:=10746331681
abbrev mz:=0x249248218a28a28a2
abbrev nd:=973319866
abbrev nf:=971480640
abbrev ng:=952705536
abbrev nh:=680009761
abbrev ni:=52693194
abbrev nj:=11274987
abbrev nl:=1022611200
abbrev nm:=66572251070
abbrev nn:=66521661501
abbrev np:=65431392060
abbrev nq:=64440487680
abbrev nr:=64340623419
abbrev nt:=6293016
abbrev nv:=58902405120
abbrev nx:=57996438912
abbrev ny:=57982279734
abbrev nz:=56707203124
abbrev oa:=55848206388
abbrev ob:=55616679936
abbrev oc:=52730974238
abbrev od:=51573325850
abbrev oe:=50176125824
abbrev og:=50176122880
abbrev oh:=47983018028
abbrev oi:=46892318763
abbrev oj:=45812809770
abbrev ol:=45812809728
abbrev oo:=45801971754
abbrev oq:=45801802368
abbrev os:=45801799722
abbrev ot:=45801799680
abbrev ou:=45108166698
abbrev ov:=43631247360
abbrev ow:=29451093723
abbrev ox:=29444124672
abbrev oy:=29444014107
abbrev oz:=28998108891
abbrev pa:=28360310810
abbrev pb:=28360310784
abbrev pc:=26178748416
abbrev pd:=25776193536
abbrev pe:=23997186048
abbrev pf:=22548665685
abbrev pg:=18371104798
abbrev ph:=18303979546
abbrev pi:=18253665628
abbrev pj:=15971983393
abbrev pk:=15435112449
abbrev pl:=14176747533
abbrev pm:=12884967937
abbrev pn:=11998593024
abbrev po:=11690123776
abbrev pp:=11677016096
abbrev pt:=11140145153
abbrev pu:=10740040320
abbrev pv:=518400
abbrev pw:=954437120
abbrev px:=855846963
abbrev py:=749912064
abbrev ra:=732695232
abbrev rb:=715825152
abbrev rc:=671091240
abbrev rd:=596520960
abbrev re:=503441280
abbrev rf:=419432025
abbrev rg:=323747859
abbrev rh:=187432960
abbrev ri:=17520
abbrev rj:=0x3fffffffffffff
abbrev rk:=9175075
abbrev rl:=5100339233
abbrev rm:=1040445374
abbrev rn:=0x1041040000000000000040041041040000001040
abbrev ro:=0x269e18618e49249249269a69a69a69a69a28a6
abbrev rp:=0x20820820820820820820820820820820820820
abbrev rq:=977473
abbrev rr:=59993190455
abbrev rt:=59070221815
abbrev ru:=58902183990
abbrev rv:=55630049280
abbrev rx:=518404
abbrev ry:=51640454558
abbrev rz:=51610042368
abbrev sc:=50343939
abbrev sd:=50164067246
abbrev se:=50164064256
abbrev sf:=49404373888
abbrev sg:=46892494891
abbrev si:=46182170667
abbrev sj:=45108341376
abbrev sk:=44711448617
abbrev sl:=44034162729
abbrev sn:=43620761640
abbrev so:=39738146853
abbrev sp:=39268122624
abbrev sq:=37590141155
abbrev sr:=31625172829
abbrev ss:=30541873152
abbrev su:=29444126427
abbrev sv:=27262976025
abbrev sw:=26843648025
abbrev sx:=25087967255
abbrev sy:=25087967232
abbrev s2:=25082033623
abbrev s3:=19629343872
abbrev s4:=15971983904
abbrev s5:=13837074432
abbrev s6:=11811205835
abbrev s7:=9052194
abbrev s8:=805503024
abbrev s9:=732868608
abbrev ta:=715653162
abbrev tb:=704817834
abbrev tc:=671097377
abbrev td:=6553625
abbrev te:=460062747
abbrev tf:=453097179
abbrev tg:=443129856
abbrev th:=167813760
abbrev ti:=0x269a69e8a28a288e49249659669a18a28e4
abbrev tj:=0x269a69a69a79e79e78e49658618628a28a2
abbrev tk:=0x269a69a69a79e79e78e49658618628a2862
abbrev tm:=0x228a2
abbrev tn:=0xffffffffffffffffffffffffffffffffff
abbrev tp:=17532
abbrev tq:=0x239249618a0
abbrev ts:=1005567680
abbrev tu:=0x289e79e7a28a249249249659628e38e3
abbrev tv:=0x259a69a69a79e79e79e79e49258628a3
abbrev tw:=52858890
abbrev tx:=52690954
abbrev ty:=50501834
abbrev tz:=14913080
abbrev ua:=12583457
abbrev ub:=11012778
abbrev uc:=0x9a69a59e88e59669a69a28a28a2924
abbrev ud:=0x9a39a49259659659658618a28a28e0
abbrev ue:=822287424
abbrev uf:=715827882
abbrev ug:=681576960
abbrev uh:=453097152
abbrev ui:=419534400
abbrev uj:=318767123
abbrev uk:=213044
abbrev ul:=184594443
abbrev um:=170394240
abbrev uo:=170393610
abbrev uq:=66521665405
abbrev ur:=65431388160
abbrev ut:=62292467712
abbrev uu:=61218459705
abbrev uv:=61083746360
abbrev uw:=61083746304
abbrev ux:=54774414579
abbrev uy:=54539264000
abbrev uz:=54539059250
abbrev va:=54526160050
abbrev vb:=54526156850
abbrev vc:=52732252182
abbrev vd:=52732252160
abbrev ve:=52697390420
abbrev vf:=52666211520
abbrev vg:=52663681050
abbrev vh:=52626395136
abbrev vi:=51575259162
abbrev vj:=51573329024
abbrev vk:=50175937408
abbrev vl:=49404373934
abbrev vm:=47982837804
abbrev vn:=40812150784
abbrev vo:=35483979776
abbrev vp:=34463730048
abbrev vq:=32715696030
abbrev vr:=31625170973
abbrev vs:=31146116957
abbrev vt:=30534647836
abbrev vu:=30064887552
abbrev vv:=29444015835
abbrev vw:=27269529600
abbrev vx:=27263078425
abbrev vy:=25082032151
abbrev vz:=22548664341
abbrev wc:=22548664320
abbrev wd:=21810382080
abbrev we:=20724842515
abbrev wf:=20719861779
abbrev wg:=19629342738
abbrev wh:=18337551708
abbrev wi:=17213457536
abbrev wj:=15971983360
abbrev wk:=15712395776
abbrev wl:=15435112960
abbrev wm:=13287621121
abbrev wn:=12897550848
abbrev wo:=11995754507
abbrev wp:=11811160075
abbrev wq:=11690049568
abbrev wr:=11677016576
abbrev wt:=11676942369
abbrev wu:=11417419776
abbrev wv:=11408515072
abbrev ww:=11144790016
abbrev wx:=11140145664
abbrev wy:=10871644160
abbrev wz:=0x8e38e3861
abbrev xd:=0x8e29269a58a59659659a28a2963
abbrev xe:=0x268e79669a69a69a69a39248a2
abbrev xf:=0x249669a69a68e38e38e38e3924
abbrev xg:=0x249259659659658618a28a28e0
abbrev xh:=9318435
abbrev xi:=2884299
abbrev xj:=2362456
abbrev xk:=7635468295
abbrev xl:=7260938273
abbrev xm:=7260938240
abbrev xn:=6455558177
abbrev xo:=4563402753
abbrev xp:=1124110336
abbrev xq:=0xffffffff
abbrev xr:=0x9249248a38e39248e48e3861
abbrev xt:=0x820820820820820820820820
abbrev xu:=0x218649249248a48a4924922
abbrev xv:=0x20820820820820820820820
abbrev xw:=990097467
abbrev xx:=988520448
abbrev xy:=952173056
abbrev xz:=939590177
abbrev ya:=939590176
abbrev yc:=937390135
abbrev yd:=906190902
abbrev ye:=889409589
abbrev yf:=869010675
abbrev yg:=852172850
abbrev yh:=839068850
abbrev yi:=822284337
abbrev yj:=822083633
abbrev yk:=754977645
abbrev yl:=698781696
abbrev ym:=698613801
abbrev yn:=680009728
abbrev yo:=680001569
abbrev yp:=596377635
abbrev yq:=579477504
abbrev yr:=460064475
abbrev yu:=436314138
abbrev yv:=43200
abbrev yw:=425984025
abbrev yx:=419534425
abbrev yy:=419430425
abbrev yz:=408946176
abbrev zd:=352321557
abbrev ze:=318844947
abbrev zf:=153354249
abbrev zg:=0x9e79269a69a38e3924925
abbrev zh:=0x9259679e79e18a28e38e3
abbrev zi:=346082
abbrev zj:=156240
abbrev zk:=0xffffffffffffffffffff
abbrev zl:=0x239638e39249248618a0
abbrev zm:=0x228e49249249218628a0
abbrev zn:=0x228a59659628e2963965
abbrev zo:=0x218e3924924924924862
abbrev zp:=[(iw,10),(ex,10),(da,10),(em,10),(ee,10),(nm,11),(rm,11),(sd,11),(dn,7),(du,7),(gk,8),(et,9),(99864,5),(cw,5),(ji,5),(41610,5),(ia,5),(dg,6),(ii,6),(ds,6),(mj,6),(jb,6),(dy,6),(ib,11)]
abbrev zq:=[(dr,8),(dk,8),(fp,9),(oz,9),(ll,9),(kq,9),(ig,9),(lk,9),(kl,9),(jh,9),(fl,6),(dl,6),(ek,6),(ip,6),(ik,6),(gp,7),(nx,8),(cq,10)]
abbrev zr:=[(dl,6),(dg,6),(ez,6),(ss,6),(ds,6),(en,6),(iz,7),(ic,8),(sp,4),(pd,4),(py,4)]
abbrev zt:=B 3583
abbrev zu:=B 4031
abbrev zv:=B 4093
abbrev zw:=B 4091
abbrev zx:=B 3967
abbrev zy:=B 3071
abbrev zz:=B 4079
abbrev St:=B 2047
abbrev aa0:=B 3839
abbrev aa1:=B 4087
abbrev aa2:=B 4063
abbrev aa3:=B 4094
abbrev aa4:=B 2039
abbrev aa5:=B 3966
abbrev aa6:=B 3831
abbrev aa7:=B 3965
abbrev aa8:=B 3999
abbrev aa9:=B 3823
abbrev ab0:=B 3063
abbrev ab1:=B 2043
abbrev ab2:=B 3835
abbrev ab3:=B 3067
abbrev ab4:=B 3039
abbrev ab5:=B 4029
abbrev ab6:=B 3963
abbrev ab7:=B 3838
abbrev ab8:=B 3837
abbrev ab9:=B 3579
abbrev ac0:=B 3567
abbrev ac1:=B 2031
abbrev ac2:=B 4027
abbrev ac3:=B 3575
abbrev ac4:=B 2046
abbrev ac5:=B 2045
abbrev ac6:=B 4023
abbrev ac7:=B 3055
abbrev ac8:=B 3951
abbrev ac9:=B 3581
abbrev ad0:=B 3069
abbrev ad1:=B 3551
abbrev ad2:=B 4030
abbrev ad3:=B 3959
abbrev ad4:=B 3935
abbrev ad5:=B 3807
abbrev ad6:=B 3070
abbrev ad7:=B 3582
abbrev ad8:=[63,bR,bp,bl]
abbrev ad9:=[4032,bR,br,bl,bx,bq,bs,bo,bt,bn]
abbrev ae0:=[4032,bR,br,bl]
abbrev ae1:=[4032,bR,br,bp,bl,bq,bs,bo,bt]
abbrev ae2:=[4032,bR,br,bl,bx,bq,bs,bt,bn]
abbrev ae3:=[4032,bR,bp,bl,bx,bs,bo,bt,bn]
abbrev ae4:=[4032,bR,br,bp,bl,bq,bs,bo]
abbrev ae5:=[4032,bR,br,bl,bx,bq,bs,bt]
abbrev ae6:=[bR,bp,bl,bx,bs,bo,bt,bn]
abbrev ae7:=[4032,bR,br,bp,bl,bq,bs]
abbrev ae8:=[4032,bR,br,bl,bq,bs,bt]
abbrev ae9:=[bp,bl,bx,bs,bo,bt,bn]
abbrev af0:=[63,br,bl,bx,bq,bo,bn]
abbrev af1:=[63,bR,bp,bl,bq,bs,bn]
abbrev af2:=[4032,bR,br,bp,bl,bq]
abbrev af3:=[4032,bR,br,bl,bq,bs]
abbrev af4:=[63,br,bl]
abbrev af5:=[bx,bq,bo,bn]
abbrev af6:=[bl,bx,bs,bo,bt,bn]
abbrev af7:=[63,bR,bp,bl,bs,bn]
abbrev af8:=[63,bl]
abbrev af9:=[63,bR,bl]
abbrev ag0:=[4032,bR,br,bp,bl]
abbrev ag1:=[4032,bR,br,bl,bq]
abbrev ag2:=[br,bl]
abbrev ag3:=[bx,bs,bo,bt,bn]
abbrev ag4:=[63,bR,bp,bl,bn]
abbrev ag5:=[63,4032]
abbrev ag6:=[bq,bo,bn]
abbrev ag7:=[63,4032,bp,bn]
abbrev ag8:=[bt,bn]
abbrev ag9:=[bs,bo,bt,bn]
abbrev ah0:=[bq,bo,bt,bn]
abbrev ah1:=[63,br,bp,bl]
abbrev ah2:=[63,bR,br,bl]
abbrev ah3:=[63,br]
abbrev ah4:=[63,4032,br]
abbrev ah5:=[63,4032,bp]
abbrev ah6:=[4032,br,bl]
abbrev ah7:=[4032,bR,bl]
abbrev at8:=(cf,10)
abbrev at9:=(cw,5)
abbrev au0:=(dh,5)
abbrev au1:=(fg,5)
abbrev au2:=(dq,5)
abbrev au3:=(gg,6)
abbrev au4:=(dr,8)
abbrev au5:=(gz,6)
abbrev au6:=(ek,6)
abbrev au7:=(ef,5)
abbrev au8:=(ct,11)
abbrev au9:=(cq,10)
abbrev av3:=(jl,6)
abbrev av4:=(iv,5)
abbrev av5:=(ia,5)
abbrev av6:=(gm,8)
abbrev av7:=(ez,6)
abbrev av8:=(ev,9)
abbrev av9:=(er,6)
abbrev aw0:=(dl,6)
abbrev aw1:=(jn,6)
abbrev aw2:=(ik,6)
abbrev aw3:=(fl,7)
abbrev aw4:=(es,5)
abbrev aw5:=(2665,4)
abbrev aw6:=(1625,5)
abbrev aw7:=(sc,5)
abbrev aw8:=(rd,5)
abbrev aw9:=(mu,5)
abbrev ax0:=(lv,4)
abbrev ax1:=(jd,6)
abbrev ax2:=(jb,6)
abbrev ax3:=(gy,8)
abbrev ax4:=(gk,8)
abbrev ax5:=(et,9)
abbrev ax6:=(ek,7)
abbrev ax7:=(dk,8)
abbrev ax8:=(dg,6)
abbrev ax9:=(14683704,7)
abbrev ay0:=(13048945,7)
abbrev ay1:=(3640,5)
lemma g7:X.all (fun x=>(Nat.land x c5==x)&&(x != 0)&&(x != c5))=true:=by decide +kernel
lemma h9:X.Nodup:=by decide +kernel
abbrev f5:List (ℕ×ℕ):=[]
abbrev Yz:=[(jy,7),ay1,ax9,(10750528,5)]
abbrev Za:=[(6555225,8)]
abbrev Zb:=[(6555225,8)]
abbrev Km:=[(jy,7),ax9,(nt,5),ay1,aw6,(2665,5)]
abbrev Kn:=[(jy,7),ax9,(nt,5)]
abbrev Ze:=[(ld,7)]
abbrev Zc:=[(nz,9),(5368729605,5),(gn,7),(io,8),(vz,8),(38654853156,5),(ye,8)]
abbrev Zd:=[(45097159338,7),(36516134946,5),(ub,6)]
abbrev Zf:=[(xi,8),(dk,9),(sq,8),(pu,5),(2884288,5),(11811160779,6)]
abbrev Zg:=[(yq,5),au1]
abbrev Zh:=[(rb,7),(ki,7),(yq,5),(10652160,5)]
abbrev Zi:=[(pc,5),(ms,5),(lu,5)]
abbrev Lv:=[(10652160,5),(42960322560,5),(9054336,4),(ks,7)]
abbrev Lw:=[(839065600,5),au7,(gk,9),(28353601536,8),(se,9)]
abbrev Lx:=[(ex,11)]
abbrev Ly:=[(ed,11)]
abbrev Lz:=[(dn,7),(du,7),au2,au7,au0,at9,av4]
abbrev Ma:=[(ks,7),(ki,7),(ov,5),(ug,5),(pu,5),(10907811840,5),(oq,6),au1,(45108166656,5)]
abbrev Mb:=[(uj,5),(td,5),(rg,6),(yw,6)]
abbrev Ka:=[(28353495066,5),(lf,5),(44023414825,5),(60129542200,5),aw4,(sn,5),(oy,8),(jc,7),(lc,5),(ot,5)]
abbrev Kb:=[(28353495066,5),(lf,5),(44023414825,5),(60129542200,5),aw4,(sn,5),(oy,8),(jc,7)]
abbrev Qi:=[(ta,6),(yp,6),(ym,6)]
abbrev Jx:=[(jo,7),(gb,8),ay1,aw6,au2,(232960,5),(104000,5),(rc,5),(2665,5),aw4,au3,(rf,6),(939757112,8)]
abbrev Jy:=[(jo,7),(gb,8),ay1,aw6,au2,(232960,5),(104000,5),(rc,5),(2665,5),aw4,au3,(rf,6)]
abbrev Mc:=[(ze,7),(gg,7),(102425,5),(uj,5),(45067,5),(gh,5)]
abbrev Md:=[(fc,9),(ny,9)]
abbrev Me:=[(lz,9),(mb,9)]
abbrev Mf:=[(kv,7),ax2,(eg,6),av3,au0,(ja,7),(kh,9)]
abbrev Mg:=[(xi,8)]
abbrev Mh:=[(si,9)]
abbrev Mi:=[(dk,9)]
abbrev Mj:=[(os,6),(kv,6),(jc,6),(eg,6)]
abbrev Mk:=[(11814043659,6),(11811160779,6),(ou,6),(rk,5),ax7,(pu,5),(jf,7)]
abbrev Ml:=[(ja,6),(gu,5)]
abbrev Mm:=[(vb,8),(kp,7),(yh,7)]
abbrev Kc:=[au5,aw1,av9,(lp,7),(gb,8),ax0,(th,4),aw5]
abbrev Pr:=[(ds,7)]
abbrev Kv:=[au5,aw1,av9,(lp,8),(gb,7),ax0,(th,4),aw5]
abbrev Ld:=[au5,aw1,av9,(lp,7),(gb,7),ax0,(th,4),aw5,(tb,9)]
abbrev Lk:=[au5,aw1,av9,(lp,7),(gb,7),ax0,(th,4),aw5,(37449,5),(rc,5),(166440,5)]
abbrev Ll:=[au5,aw1,av9,(lp,7),(gb,7),ax0,(th,4),aw5]
abbrev Mn:=[(ex,10),(gz,7),(59978772480,9),(ed,9),aw9,aw7]
abbrev Mo:=[(55616679987,10),(dy,7),(922972215,9),(ed,9),(vy,9),(21810380820,5)]
abbrev Mp:=[(ny,9)]
abbrev Mq:=[(nz,9)]
abbrev Mr:=[(mb,9)]
abbrev Ms:=[(fc,9)]
abbrev Mt:=[(px,8),(ip,6),(ze,6),(kv,6),(ii,6),ax4,au5,(vb,8),(ma,6),(mj,6),ax8,(dy,6),(kg,6),(vy,9),(ed,9)]
abbrev Mu:=[(rb,7)]
abbrev Mv:=[(ja,7)]
abbrev Mw:=[au0]
abbrev Mx:=[(kd,6)]
abbrev My:=[(47982840576,6)]
abbrev Mz:=[(fa,9),av8,(xw,10),(ew,10),au8,(yd,8),(ur,8),(mr,5),(yj,5),(yu,6),(57797726208,7),(gr,5)]
abbrev Na:=[(ib,11)]
abbrev Nb:=[(68702957568,12)]
abbrev Nc:=[(wc,5)]
abbrev Nd:=[(fa,9),(xw,10),(gi,10),au8,(ds,7),ax4,(lr,8),(26843648000,5),at9,(ji,5),(gr,5),(20719861760,5),(zd,5),(uk,5),(86037,5),(56908533760,6),(ma,6),(sv,6),(ip,6),(kg,6),(ob,7)]
abbrev Ne:=[(pb,8)]
abbrev Nf:=[(pa,9),(fx,9),(jp,7),(ld,7),(we,8),(lu,5),(jj,5),(18258067473,5),(ms,5),(25776095256,5),(td,5),(4457553,5),(nt,5),(rg,6),(6817408,4),(te,8),(6555200,5)]
abbrev Ng:=[(iy,7),(36516134946,5),(jj,5)]
abbrev Nh:=[(ld,7),(en,7),ax6,(dn,7),(ks,7),aw3]
abbrev Ni:=[aw3,av4,au1,(du,7),ax3,(jp,7),(pw,8),(108160,4)]
abbrev Nj:=[(fu,9),aw3,(174720,5),au0,(rb,6)]
abbrev Nk:=[au2,(fx,9),(fb,9),(pu,5),(yz,5),av4,at9,au7,(ir,5),(ms,5),au1,(45108166656,5),(ov,5),(en,7),ax6,(ld,7),aw3,(dn,7),(ks,7),(ic,8),(fp,10),(jm,10),(ft,10),(6391296,4),au0]
abbrev Nl:=[(20401094675,5)]
abbrev Nm:=[(839065600,5),(570564642,5),(s8,5)]
abbrev Nn:=[(jf,8)]
abbrev No:=[(jf,8)]
abbrev Np:=[(55834787892,8),(60129771576,8),(vt,9),(ur,9),(mr,5)]
abbrev Nq:=[(fo,12)]
abbrev Nr:=[(jf,8),(xi,8),(dk,9),(45097159338,7)]
abbrev Ns:=[(104025,8)]
abbrev Nt:=[(sw,8)]
abbrev Nu:=[(sw,8)]
abbrev Nv:=[(30072111104,5),(7341824,5)]
abbrev Nw:=[(iq,8)]
abbrev Nx:=[(io,6)]
abbrev Ny:=[(lf,5),(845,5),(22548578325,5),(13958643725,5),aw6,(iq,7),(pf,7)]
abbrev Nz:=[(el,8)]
abbrev Oa:=[(ep,9)]
abbrev Ob:=[(mg,8)]
abbrev Oc:=[(44722028585,9)]
abbrev Od:=[(mh,9)]
abbrev Oe:=[(11814043659,6),(sn,5),(44034162688,5),aw4,(gh,5),(jc,7),(sl,7)]
abbrev Ov:=[(ir,5),(dn,6),(du,6),au2]
abbrev Ko:=[(du,6),av8,(er,7),(kp,8),(fb,8),(ir,5)]
abbrev Kp:=[(du,6),av8,(er,7),(kp,8)]
abbrev Kh:=[au9,(ds,7),(zd,5),at9,(mr,5),au2,(sv,6),au3,(21810380820,5),(vx,8)]
abbrev Ki:=[au9,(ds,7),(zd,5),at9,(mr,5),au2,(sv,6),au3]
abbrev Of:=[(nj,9),(ki,7),(jo,7),(ug,5),au1,(rc,5),(rh,5),(gh,5),ax0]
abbrev Og:=[(s8,5),au2,(249660,7)]
abbrev Oh:=[(tb,9),(nd,10),(yd,8),(re,8),ax5,(249660,7)]
abbrev Oi:=[aw3,(mg,6)]
abbrev Oj:=[(oo,8),(mj,6),(vm,6),(dy,6),(oh,7)]
abbrev Ok:=[(lz,9),(65431146300,9),(49073359725,9),aw2,(iq,6),(yk,7),(gq,7)]
abbrev Jz:=[(iw,10),(ex,11),(da,10),(em,10),(ee,10),(nm,11),(rm,11),(sd,11),(dn,7),(du,7),ax4,ax5,(99864,5),at9,(ji,5),(41610,5),av5,ax8,(ii,6),(ds,6),(mj,6),ax2,(dy,6)]
abbrev Ku:=zp
abbrev Lb:=zp
abbrev Lc:=[(iw,10),(ex,10),(da,10),(em,10),(ee,10),(nm,11),(rm,11),(sd,11),(dn,7),(du,7),ax4,ax5,(99864,5),at9,(ji,5),(41610,5),av5,ax8,(ii,6),(ds,6),(mj,6),ax2,(dy,6)]
abbrev Ol:=[(ol,6)]
abbrev Jw:=[(fc,8),aw9,au7,at9,au0,av4,aw7,av5,av3,au3,(ox,7),(ul,8)]
abbrev Kt:=[(fc,8),aw9,au7,at9,au0,av4,aw7,av5,av3,au3,(ox,7),(sw,8)]
abbrev La:=[(fc,8),aw9,au7,at9,au0,av4,aw7,av5,av3,au3,(ox,7),(28353601536,8)]
abbrev Li:=[(fc,8),aw9,au7,at9,au0,av4,aw7,av5,av3,au3,(ox,7),(lr,8)]
abbrev Lj:=[(fc,8),aw9,au7,at9,au0,av4,aw7,av5,av3,au3,(ox,7)]
abbrev Om:=[(kh,9),(px,8),(mb,9),av8,(dd,10)]
abbrev On:=[(170434560,4)]
abbrev Oo:=[(45108338688,6),(27924209664,5)]
abbrev Op:=[(kh,9),(45812981760,9),(mb,9),(dd,10),(cu,10),(xh,7),(ii,7),(ix,8),ax7,(57996435456,8)]
abbrev Oq:=[(lk,11)]
abbrev Os:=[(oa,7),(vn,5),(mt,5)]
abbrev Ot:=[(gu,6)]
abbrev Ou:=[(oh,8),(sk,8),(40349356069,7),(620908581,5)]
abbrev Ow:=[(fs,8),(dy,6),(lm,7),(iz,7)]
abbrev Ox:=[(dl,7),(dg,7),(kz,8),(fa,8),(og,9),(pe,6),(lm,7)]
abbrev Oy:=[(tz,9),(715655850,9),(855850227,10),(fo,11)]
abbrev Oz:=[(cu,11)]
abbrev Pa:=[(fx,9),(fb,9),(nj,9),(fu,9),(ga,10),ax6]
abbrev Pb:=[(la,9),(iq,7),(rf,7),aw6,(845,5),(gq,7)]
abbrev Pc:=[(yx,9)]
abbrev Pd:=[(nj,9)]
abbrev Pe:=[(rg,7)]
abbrev Pf:=[(20406075411,7),(ip,7),ay0]
abbrev Pg:=[(ee,9),(23991509014,7),(re,7),(vt,7)]
abbrev Ph:=[(rb,6),(tg,5)]
abbrev Pi:=[(uy,7),(ob,7),(20724842496,5),aw8]
abbrev Pj:=[(fo,11),ax6,(nf,9),(63366479552,10),(64340868800,10),(gp,7),(kr,7),(ra,7),(20724842496,5)]
abbrev Pk:=[(fk,9),(vv,10),(tf,10),(di,10),(kk,12),(fc,9),(yf,9),(ux,10),ay0,(9320675,7)]
abbrev Pl:=[(nj,9)]
abbrev Pm:=[(fa,9),(dd,10)]
abbrev Pn:=[(la,9)]
abbrev Po:=[(vz,8)]
abbrev Pp:=[(io,8)]
abbrev Pq:=[(fa,8),(vy,9),(vr,9),(gr,5),(wc,5),(ji,5),(mr,5),(pl,6),(ln,6)]
abbrev Ps:=[(lp,8)]
abbrev Pt:=[(jy,7),(ub,7)]
abbrev Pu:=[(ki,6),(el,6),aw4,(lp,7),(ra,7),au1]
abbrev Pv:=[(nj,8)]
abbrev Pw:=[(ra,8)]
abbrev Px:=[(ki,6),(ub,6),(jy,6),(jo,6),(9177315,5)]
abbrev Py:=[au6]
abbrev Pz:=[ax3,au6,(jp,6),(du,6),(xx,7),(pw,7),(6817408,4),(tg,5)]
abbrev Qa:=[au6,(pw,7),(698616384,5),(ui,5),(yl,4),(ue,4)]
abbrev Kj:=[(jm,9),au6,(s9,7),(ra,7),(kr,7),(uh,7),(nf,9),aw8,(13048896,4),(yl,4)]
abbrev Kk:=[(jm,9),au6,(s9,7),(ra,7),(kr,7),(uh,7),(nf,8),aw8,(13048896,4),(yl,4)]
abbrev Qb:=[(tz,9),(ll,10),(su,11),(ow,11),(kk,12),ax6,(ub,7),(fu,8),ax3,(fx,8),(kl,9),(yr,9),(nd,9),(869219571,10),(rc,5),(ug,5),au2,(yz,5),(37449,5),av9,(yh,7),ay0,(9320675,7)]
abbrev Qc:=[(lx,9),(65431142460,9),(oj,9),(ta,6)]
abbrev Qd:=[(rk,5),au1,(ym,6)]
abbrev Qe:=[(ep,9)]
abbrev Qf:=[(ep,9)]
abbrev Qg:=[(ep,9)]
abbrev Qh:=[(715825194,9)]
abbrev Qj:=[(ep,8),(kh,8),(s7,5),(yq,5),(ta,6),(yp,6),(ym,6)]
abbrev Qk:=[(ea,10)]
abbrev Ql:=[(fu,9),(mo,10)]
abbrev Qm:=[(fa,9),(fs,9)]
abbrev Qn:=[(ln,7),(gn,6),(kv,6),au5]
abbrev Qo:=[aw3,(fx,8),(fu,8),(nq,9),(nl,9),(em,9),(ee,9),(vk,9),(58902408576,10),au2,(fo,11),(mo,9)]
abbrev Qp:=[(em,10),(ee,10)]
abbrev Qq:=[(ib,10)]
abbrev Qr:=[av8]
abbrev Qs:=[(kj,11)]
abbrev Qt:=[(eb,10)]
abbrev Qu:=[(66588503936,11)]
abbrev Qv:=[(fa,9)]
abbrev Qw:=[(fs,9)]
abbrev Kl:=zr
abbrev Ky:=zr
abbrev Le:=[(dl,7),ax8,av7,(ss,6),(ds,6),(en,6),(iz,7),(ic,7),(sp,4),(pd,4),(py,4)]
abbrev Lf:=[aw0,ax8,av7,(ss,6),(ds,6),(en,6),(iz,7),(ic,7),(sp,4),(pd,4),(py,4)]
abbrev Qx:=[(en,6),(du,6),ax4,(pb,6),(jm,9),ax3,(eb,9),(jp,6),ax1,(pe,6),(fw,6),(nv,9),(fp,9)]
abbrev Qy:=[(oj,9),(kt,9),(km,10),(nn,10),(nd,10),(801042479,11),(cv,12)]
abbrev Qz:=[(tz,9),(1022365500,9),(nl,9),ax5]
abbrev Ra:=[(dl,7),ax6,(mg,6),(fw,6),(vu,6)]
abbrev Rb:=[(nq,10)]
abbrev Rc:=[(48330181485,10)]
abbrev Rd:=[(lz,9),(nz,9),(gn,7),(ma,7),(dg,7),(gq,7),(pf,7),(ko,7)]
abbrev Re:=[(ly,11)]
abbrev Rf:=[(vk,9),(og,9)]
abbrev Rg:=[(ja,6),ax3,(ks,6),ax1,av7]
abbrev Rh:=[(ee,9)]
abbrev Ri:=[(ed,9),(pf,7),(gq,7),(822287473,7)]
abbrev Rj:=[(vl,11),(1022611260,11),(65514495808,11),(66588250046,11),(59978776055,12),(nz,9),ax5,(65431146300,9),(vq,10),(oe,10),(32723437470,10),(528222175,10),(s2,10),(iq,6),(mg,6),(vu,6),(62415,7),(41449687424,7),(22554084693,7),aw3,aw2]
abbrev Rk:=[(ed,11)]
abbrev Rl:=[(lx,9),(22554083349,8),(39738146816,5),(dr,9),(mt,5)]
abbrev Rm:=[(km,11)]
abbrev Rn:=[(45812981802,10)]
abbrev Ro:=[(45812981760,9),at8]
abbrev Rp:=[at8,(sg,10)]
abbrev Rq:=[(ix,9)]
abbrev Rr:=[(wo,9),at8]
abbrev Rs:=[(oj,9)]
abbrev Rt:=[(iy,7),(jn,7),(ix,8),av8]
abbrev Ru:=[av8]
abbrev Rv:=[(sn,5),ax2,at9,au0,(lw,5),au7,(oo,8),(28353601562,7)]
abbrev Rw:=[(s8,5),(kg,7),(os,7),(ev,8),(ix,9)]
abbrev Jl:=[(oi,8),(si,8),(eg,6),(kv,6),(pn,5),(sl,6),(je,5),(44722028544,5),(ou,6),(os,6),(ol,6),(mh,7),(ot,5),aw4,au1,(uo,5)]
abbrev Jm:=[(oi,8),(si,8),(eg,6),(kv,6),(pn,5),(sl,6),(je,5),(44722028544,5),(ou,6),(os,6),(ol,6),(mh,7)]
abbrev Kd:=[at8,(oo,8),(kq,9),(ea,9),ax2,aw1,au5,av3,(sk,7),(il,7),(s9,7),av5,(gz,7)]
abbrev Ke:=[at8,(oo,8),(kq,9),(ea,9),ax2,aw1,au5,av3,(sk,7),(il,7),(s9,7)]
abbrev Rx:=[(55848419380,9),(kz,9),(fs,9),(67612434494,11)]
abbrev Ry:=[(ex,11)]
abbrev Rz:=[(58902405174,12)]
abbrev Sa:=[(nn,11)]
abbrev Jq:=[at8,au4,(mf,9),(vn,5),av7,(kd,6),(lg,7),(dr,9)]
abbrev Jr:=[at8,au4,(mf,9),(vn,5),av7,(kd,6),(lg,7)]
abbrev Sb:=[at8,(16361717775,10)]
abbrev Sc:=[(fs,9),at8]
abbrev Jo:=[at8,av6,(mi,9),(47982837760,5),ax1,(pl,6),(lg,7),(fs,8)]
abbrev Jp:=[at8,av6,(mi,9),(47982837760,5),ax1,(pl,6),(lg,7)]
abbrev Jt:=[at8,au4,av6,(mi,9),(mf,9),(ku,6),(so,6),ax1,av7,(vm,6),(pl,6),(gn,7),(fs,8)]
abbrev Ju:=[at8,au4,av6,(mi,9),(mf,9),(ku,6),(so,6),ax1,av7,(vm,6),(pl,6)]
abbrev Jv:=[(nv,9),aw0,(sy,7),(ob,7),(im,7),(je,5),aw8,(vh,4),(rv,8),(59978772480,9)]
abbrev Kw:=[(nv,9),aw0,(sy,7),(ob,7),(im,8),(je,5),aw8,(vh,4),(rv,8)]
abbrev Kx:=[(nv,9),aw0,(sy,7),(ob,7),(im,7),(je,5),aw8,(vh,4),(rv,8)]
abbrev Sd:=[(kn,9),(55848419380,9),(33814216735,11),au8,(67612434494,11),(kj,11),(dm,11),(oa,7),(ma,7),(dl,7),(dg,7),(fs,8),(kz,8),(yc,10),(40349204480,5),av7,(px,8),(14110773,7),(lm,7),(ye,7)]
abbrev Se:=[av9,(uh,7)]
abbrev Sf:=[(wo,9),(la,9),(s6,9),(yx,9),(vv,10),au9,(s2,11),(gh,5),(uj,5),(715,5),(845,5),(mq,7),(uh,7),(33286125504,8)]
abbrev Sg:=[(km,11)]
abbrev Sh:=[(24702091287,9),(ny,9),(la,9),(kt,9),au9,at8,(di,10)]
abbrev Js:=[(uv,8),(ot,5),au1,(jj,5),(wg,5),(lc,5),(uo,5),(lu,5),(uw,5),(oj,9)]
abbrev Kr:=[(uv,8),(ot,5),au1,(jj,5),(wg,5),(lc,5),(uo,5),(lu,5),(iy,7),(uw,5)]
abbrev Ks:=[(uv,8),(ot,5),au1,(jj,5),(wg,5),(lc,5),(uo,5),(lu,5),(uw,5)]
abbrev Si:=[(dd,10)]
abbrev Sj:=[(gi,10),(iw,10)]
abbrev Sk:=[(np,11)]
abbrev Sl:=[(ga,10),(ew,10)]
abbrev Sm:=[(nz,9),(uq,11)]
abbrev Sn:=[(np,11)]
abbrev So:=[(yx,9),(la,9)]
abbrev Sp:=[(lz,9)]
abbrev Sq:=[(ir,5),au0,(oq,6),av9,(47983020800,7)]
abbrev Sr:=[(939757112,8),av6,(vx,8),(ga,10)]
abbrev Ss:=[(iw,10)]
abbrev Su:=[aw2,(jo,6),(166440,5),(99864,5),au2,ax5,(49073359725,9),(ga,9),(rf,6),(822287473,7)]
abbrev Sv:=[au9]
abbrev Sw:=[(872628276,5),(469878528,5),(738200364,5)]
abbrev Sx:=[av6,(vu,6),(ew,9),(ga,9),(ed,9),(ui,5),aw2,(jo,6),au3,(ma,6),ax8,(vr,9),(iq,6),(469878528,5),(47983017984,5),(yk,7),(gi,9),(et,8)]
abbrev Ja:=[av8,(uf,10),(45801974442,10),(gj,10),au8,(46903593707,11),(su,11),av6,(vx,8),(px,8),(ic,8),(ew,10),(57797726208,7),(iz,7)]
abbrev Kf:=[au8,au4,(ru,9),(sx,9),(54774411315,9),(ig,9),(yc,10),(ie,10),(pe,6),(ku,6),(kd,6),(jf,6),(oa,6),(so,6),(13045809,6),(yg,7),(uy,7),(mt,5),(we,8),(18258067473,5)]
abbrev Kg:=[au8,au4,(ru,9),(sx,9),(54774411315,9),(ig,9),(yc,10),(ie,10),(pe,6),(ku,6),(kd,6),(jf,6),(oa,6),(so,6),(13045809,6),(yg,7),(uy,7)]
abbrev Jb:=[(fx,9),(fu,9),(uf,10),(45108341418,10),(vs,10),(gj,10),(rr,12),(we,8),(lk,9),(ru,9),(nv,9),(im,7)]
abbrev Jc:=[(vs,10),(cu,10)]
abbrev Jd:=[(kn,9),(61218226233,9),(ou,7),(kt,8),(11814044363,8),(sf,9),(ms,5)]
abbrev Je:=[au9,(nm,11)]
abbrev Jf:=[(fk,9),(vl,11)]
abbrev Jg:=[(cu,10)]
abbrev Jh:=[(kn,9)]
abbrev Ji:=[au9]
abbrev Jn:=zq
abbrev Kq:=[au4,ax7,(fp,9),(oz,9),(ll,9),(kq,9),(ig,9),(lk,9),(kl,9),(jh,9),(fl,6),aw0,au6,(ip,6),aw2,(gp,7),(nx,8),(ix,9)]
abbrev Kz:=[au4,ax7,(fp,9),(oz,9),(ll,9),(kq,9),(ig,9),(lk,9),(kl,9),(jh,9),(fl,6),aw0,au6,(ip,6),aw2,(gp,7),(nx,8),(nj,9)]
abbrev Lg:=zq
abbrev Lh:=[au4,ax7,(fp,9),(oz,9),(ll,9),(kq,9),(ig,9),(lk,9),(kl,9),(jh,9),(fl,6),aw0,au6,(ip,6),aw2,(gp,7),(nx,8)]
abbrev Jj:=[(jm,9),(nd,9)]
abbrev Jk:=[au8,(dx,11),(46903593707,11),(cv,12),(cs,13),ax4,(px,8),ax7,(oi,8),av6,ax3,au4,(jm,9),(mf,9),(eb,9),(31632654365,9),(sx,9),(uu,9),(kl,9),(jh,9),(yr,9),(lk,9),(tf,9),(ll,9),(gf,9),(ea,9),(oe,10),(988524218,10),(jp,6),(pe,6),(kg,6),(rg,6),(en,6),(ii,6),(fw,6),au6,aw0,(da,10),(cz,12),(re,7),(14110773,7),(nl,8),(ga,9),(kr,7),(sy,7),(ru,9)]
lemma a5:(((((((((((U 51960 ln eg zu zu)&&(U 904619 dy ln zz zu))&&((U 478596 fl dy zv zz)&&(U 36064 jy fl zv zv)))&&((U 1466 gh rh zu zx)&&(U 255010 lw gh zt zu)))&&((U 573124 53687091250 lw zx zt)&&(U 683440 uk 53687091250 St zx)))&&(((((U 259212 3640 uk St St)&&(U 25920 ek fl zv zv))&&((U 518528 14683704 ek zv zv)&&(U 173058 11537152 uk St St)))&&((U 100800 10750528 11537152 St St)&&(ac5.all (fun a=>zv.contains a))))&&((ac5.all (fun a=>St.contains a))&&(U 4328 el el ac3 ac6))))&&(((((U 286080 io el aa9 ac3)&&(U 225540 ul io ab9 aa9))&&((U 190332 6555225 ul ad0 ab9)&&(U 233556 6555225 el ab5 ac6)))&&((U 587524 172074 uk zx St)&&(U 246377 wd 172074 zz zx)))&&((U 867088 zf wd zz zz)&&(U 31818 nt zf zv zz))))&&(((((U 61236 3640 53687091250 zt zx)&&(U 118122 1625 rh zu zx))&&((U 4322 1625 1625 zt zu)&&(U 168530 2665 wp zt zu)))&&((ac9.all (fun a=>zv.contains a))&&(ac9.all (fun a=>zt.contains a))))&&((zv.all (fun a=>a==bo||ac9.contains a))&&([bx,bo,bt,bn].all (bo::[bx,bt,bn]).contains))))&&((((((((zv.all (fun a=>a==bx||ab5.contains a))&&([bx,bt,bn].all (bx::ag8).contains))&&((zv.all (fun a=>a==bt||ad0.contains a))&&(ag8.all (bt::[bn]).contains)))&&((zv.all (fun a=>a==bn||ac5.contains a))&&([bn].all (bn::[]).contains)))&&((U 43248 kn fk aa2 zv)&&(U 668733 nz kn aa0 aa2)))&&(((((U 384 37449 zf zv zz)&&(U 46138 5368729605 37449 aa3 zv))&&((U 166516 er eg zx zu)&&(U 345602 jn er zx zx)))&&((U 173460 iy jn zx zx)&&(U 185768 gn iy aa0 zx)))&&((U 75740 io ul ab7 ab9)&&(U 184930 vz el ab7 ac6))))&&(((((U 184575 ia gh zw zu)&&(U 1008 41610 ia zw zw))&&((U 78532 38654853156 41610 aa3 zw)&&(U 48 jc jo zt zt)))&&((U 519892 du jc zt zt)&&(U 43261 du du zw zt)))&&((U 26640 dn du zw zw)&&(U 304 ld dn aa1 zw))))&&(((((U 504123 gb gp zt aa1)&&(U 357178 oh gb St zt))&&((U 198025 ye oh aa3 St)&&(ab7.all (fun a=>aa0.contains a))))&&((ab7.all (fun a=>aa3.contains a))&&(U 651729 ed ed ab4 ab7)))&&((U 43488 lk ed ad0 ab4)&&(g4 lk 10 14 ad0)))))&&((((((((U tp xi ul aa7 ab9)&&(U 60500 45097159338 dy aa3 zz))&&((U 115995 12845105 pc aa3 zy)&&(U 680166 mt 12845105 aa1 aa3)))&&((U 69900 iv mt zw aa1)&&(U 26640 ef iv zw zw)))&&((U 806237 cw ef zt zw)&&(U 622510 s7 cw zx zt)))&&(((((U 912 36516134946 s7 zx zx)&&(U 1446 ub jy X X))&&((aa5.all (fun a=>aa3.contains a))&&(aa5.all (fun a=>zx.contains a))))&&((U zi dk dk aa7 aa5)&&(U 18708 sq gb zx zt)))&&((U 199692 pu cw zx zt)&&(U 1578 2884288 gh zx zu))))&&(((((U 788878 eg jy X X)&&(U 132 11811160779 eg X X))&&((aa7.all (fun a=>zx.contains a))&&(U 893638 ex cu ad6 aa7)))&&((g4 ex 10 14 ad6)&&(U 349920 839065600 iv zw zw)))&&((U 34564 s7 s7 St zx)&&(U 44 yq s7 St St))))&&(((((U 17404 lc ef zz zw)&&(U 173508 lu lc zz zz))&&((U 535920 fg lu aa1 zz)&&(aa4.all (fun a=>St.contains a))))&&((aa4.all (fun a=>aa1.contains a))&&(U 553860 ki ld aa1 aa1)))&&((U 601427 ov rk aa1 zu)&&(U 536052 42960322560 s3 aa1 zz)))))&&((((((((U 48 10652160 42960322560 aa1 aa1)&&(U 773815 gk gy ab6 aa4))&&((U yv ms mt aa1 aa1)&&(U 648000 lu fg aa1 aa1)))&&((ab0.all (fun a=>zy.contains a))&&(ab0.all (fun a=>aa1.contains a))))&&((U 26700 28353601536 pb ab6 ab0)&&(U 368764 200753 yy zy zu)))&&(((((U pv ks ld aa1 aa1)&&(U 773817 se sj ab6 aa4))&&((ab6.all (fun a=>zw.contains a))&&(U 363321 ft ib aa4 ab6)))&&((U rq ib ft ab3 aa4)&&(g4 ib 10 14 ab3)))&&((U 190812 dq ir zw zv)&&(U 35340 dh ov zw aa1))))&&(((((U 50 cw dq zw zw)&&(U 458533 fa fb zy zw))&&((U 813457 dn dn zt zw)&&(U 604860 ks dn zt zt)))&&((U 1446 ki jo zt zt)&&(U 518464 ov cw zt zt)))&&((U 48 dq cw zt zt)&&(U 613500 ug dq zt zt))))&&(((((U 26640 dh cw zt zt)&&(U 100 pu dh zt zt))&&((U 74 10907811840 dh zt zt)&&(U 4328 es es zt zu)))&&((U 1446 fg es zt zt)&&(U 42846 45108166656 es zt zt)))&&((U pv fx fu zt zt)&&(U 980363 kz fx aa2 zt)))))=true:=by decide +kernel
lemma b3:(((((((((((U 60 fa kz aa2 aa2)&&(U zj ev fa zz aa2))&&((U 234480 vw pn X X)&&(U 118 ui vw X X)))&&((U 365762 872628276 ui X X)&&(U 691214 738200364 872628276 X X)))&&((U 486 749734656 738200364 X X)&&(U 565925 yu 749734656 X X)))&&(((((U 173460 28353495066 yu X X)&&(U 708 lf 1625 zu zu))&&((U 4330 lf lf zt zu)&&(U 168490 44023414825 wp zt zu)))&&((U rx 60129542200 lw zt zt)&&(U rx sn cw zt zt)))&&((U 159970 gr 172074 zy zx)&&(U 165610 uj gr zy zy))))&&(((((U 172884 td 1625 zu zu)&&(U 5766 td td zy zu))&&((U 8772 iq eg X X)&&(U 6006 fw iq X X)))&&((U 535932 dy fw X X)&&(U zj dg dy X X)))&&((U 524284 gn dg X X)&&(U 37690 kd gn X X))))&&(((((U 69840 yw kd X X)&&(U ri rg yw X X))&&((U 199740 oy te zt zy)&&(U pv ot lc zz zz)))&&((ac0.all (fun a=>zt.contains a))&&(ac0.all (fun a=>zz.contains a))))&&((zt.all (fun a=>a==bp||ac0.contains a))&&([bp].all (bp::[]).contains))))&&((((((((U 172980 xw nr zy zt)&&(U 48 232960 lw zt zt))&&((U 177254 104000 1625 zt zu)&&(U 518452 rc cw zt zt)))&&((U 60 gg yw X X)&&(U 971778 rf dy X X)))&&((U zi ta oq St zt)&&(U 4328 yp ta St St)))&&(((((U ri ym yp St St)&&(U 1004671 939757112 ep zz St))&&((U 1004731 di ga aa3 zt)&&(U 880891 ew di zt aa3)))&&((U 172980 ew ew zy zt)&&(U 734628 ze eg zu zu)))&&((U 519844 rf er zu zx)&&(U 172812 gg rf zu zu))))&&(((((U 60 102425 td zu zu)&&(U 17580 uj td zu zu))&&((U 17400 45067 gh zu zu)&&(U 934249 fc lr aa3 zu)))&&((U 239971 wo fk zu zv)&&(U 17436 s6 wo zu zu)))&&((U 7200 kt s6 St zu)&&(U 515327 ny kt aa3 St))))&&(((((U 43668 lz fk aa2 zv)&&(U 8640 mb lz aa2 aa2))&&((U 263528 kv iy zx zx)&&(U 43208 jb dy X X)))&&((U 17400 jl eg X X)&&(U 17400 dh dh zx zt)))&&((U 424008 ii du zx zt)&&(U 259380 ja ii zx zx)))))&&((((((((U 519844 kh lr zx zu)&&(U 87943 cu sg aa3 zx))&&((U 861917 si gy ad3 aa4)&&(U 364244 dk gy ad4 aa4)))&&((U yv 11814043659 kd X X)&&(U 95280 xh yi X X)))&&((U 482924 ja xh X X)&&(U 535836 dn ja X X)))&&(((((U 26640 du dn X X)&&(U 60 jp du X X))&&((U 345662 kg jp X X)&&(U 95472 ku kg X X)))&&((U yv ou ku X X)&&(U 1446 rk rk zx zu)))&&((U 128 jd ku X X)&&(U ri ez jd X X))))&&(((((U 8646 os ez X X)&&(U 8640 kv gn X X))&&((U 535924 ds ku X X)&&(U 867064 jc ds X X)))&&((U 8640 gm oi X X)&&(U 181620 px gm X X)))&&((U 778883 dk px X X)&&(U 880891 xh du zx zw))))&&(((((U 900 jf xh zx zx)&&(zx.all (fun a=>a==bl||ad4.contains a)))&&(([63,4032,br,bl].all (bl::ah4).contains)&&(zx.all (fun a=>a==br||ad3.contains a))))&&((ah4.all (br::ag5).contains)&&(zx.all (fun a=>a==4032||aa7.contains a))))&&((ag5.all (4032::[63]).contains)&&(zx.all (fun a=>a==63||aa5.contains a))))))&&(((((((([63].all (63::[]).contains)&&(U 916883 ex cu zw zx))&&((U 242172 gz jy zw zv)&&(U 35284 gy dk X X)))&&((U zi oo gy X X)&&(U 172980 vb oo X X)))&&((U 348970 lm il X X)&&(U 880813 yh lm X X)))&&(((((U 34690 kp yh X X)&&(U 243497 59978772480 va zw zy))&&((U 9180 gz gn X X)&&(U 657420 er fw X X)))&&((U 345602 jn er X X)&&(U 631440 mq il X X)))&&((U 237261 gb mq X X)&&(U 901051 lp gb X X))))&&(((((U 2104 lv um X X)&&(U 1624 th lv X X))&&((U 17534 170434560 um X X)&&(U 786613 108160 170434560 X X)))&&((U 40324 2665 108160 X X)&&(U 459013 ds dn aa2 zt)))&&((U 874102 lp mq aa3 aa2)&&(U 261331 tz lr zv zu))))&&(((((U 198972 tb tz zw zv)&&(U 35284 rc ir zv zv))&&((U 519064 166440 nt zv zv)&&(X.all (fun a=>a==4032||zv.contains a))))&&(([63,4032,bR,bo].all (4032::[63,bR,bo]).contains)&&(X.all (fun a=>a==bR||zw.contains a))))&&(([63,bR,bo].all (bR::[63,bo]).contains)&&(X.all (fun a=>a==63||aa3.contains a))))))=true:=by decide +kernel
lemma a8:((((((((((([63,bo].all (63::[bo]).contains)&&(X.all (fun a=>a==bo||zt.contains a)))&&(([bo].all (bo::[]).contains)&&(U tp ll gf X X)))&&((U 113088 uu ll X X)&&(U yv ig uu X X)))&&((U 240 ed ig X X)&&(U 216192 mu 37449 zw zv)))&&(((((U 4328 sc ia zw zw)&&(U 37570 55616679987 ex zz zw))&&((U 171555 922972215 va zz zy)&&(U 37570 sx ig X X)))&&((U 60 vy sx X X)&&(U 16 21810380820 wd zz zz)))&&((U 286200 la lr zu zu)&&(U 387516 ny la St zu))))&&(((((U 216180 mb kh zx zx)&&(U 173016 fc s6 zu zu))&&((U 173460 sv gg X X)&&(U 51996 ip sv X X)))&&((U 60 ze rg X X)&&(U 216180 ii ja X X)))&&((U 246629 gk vb X X)&&(U rx ma dg X X))))&&(((((U 8 mj dy X X)&&(X.all (fun a=>a==bx||zu.contains a)))&&(([63,bR,bp,bl,bx,bq,bs,bn].all (bx::af1).contains)&&(X.all (fun a=>a==bq||zx.contains a))))&&((af1.all (bq::af7).contains)&&(X.all (fun a=>a==bs||aa0.contains a))))&&((af7.all (bs::ag4).contains)&&(X.all (fun a=>a==bn||St.contains a)))))&&((((((((ag4.all (bn::ad8).contains)&&(X.all (fun a=>a==bp||zz.contains a)))&&((ad8.all (bp::af9).contains)&&(af9.all (bR::af8).contains)))&&((X.all (fun a=>a==bl||aa2.contains a))&&(af8.all (bl::[63]).contains)))&&((U 899750 yd lm ac7 aa4)&&(U zj ur se zy zx)))&&(((((U 397442 s8 dq zw zw)&&(U 138610 jj s8 zz zw))&&((U 45139 yj jj zy zz)&&(U 383050 mr yj zy zy)))&&((U 182657 yu gu zz zt)&&(U 552809 57797726208 xk zz zx)))&&((U 8640 47982840576 oq zt zt)&&(ac7.all (fun a=>zy.contains a)))))&&(((((ac7.all (fun a=>zz.contains a))&&(U 702910 gi ew zy zt))&&((U 459973 ds dn zy zw)&&(U 60 lr te zy zy)))&&((U 179104 26843648000 td zy zu)&&(U 60 cw pc zy zy)))&&((U 928939 ji dq zy zw)&&(U 164160 20719861760 gr zy zy))))&&(((((U 2890 zd gr zy zy)&&(U rx uk uk zy St))&&((U 3190 86037 gr zy zy)&&(U 300 wc gr zy zy)))&&((U 113897 ob kp X X)&&(zy.all (fun a=>a==bR||ab3.contains a))))&&((ad8.all (bR::[63,bp,bl]).contains)&&(zy.all (fun a=>a==bp||ac7.contains a))))))&&(((((((([63,bp,bl].all (bp::af8).contains)&&(zy.all (fun a=>a==bl||ab4.contains a)))&&((zy.all (fun a=>a==63||ad6.contains a))&&(g4 eu 12 14 ac7)))&&((U 60 fx fb aa1 zw)&&(U 648000 jp ki aa1 aa1)))&&((U 327480 ix te zx zy)&&(U 7260 28998107163 ix zx zx)))&&(((((U 26833 425985625 28998107163 zz zx)&&(U 519904 tb 425985625 zz zz))&&((U 540176 fc tb zw zz)&&(U 60 we fc aa1 zw)))&&((U ri jj pc zy zy)&&(U 192034 18258067473 nt aa1 zv)))&&((U 173304 25776095256 nt aa1 zv)&&(U 3304 4457553 wd aa1 zz))))&&(((((U 172824 nt nt aa1 zv)&&(U 519846 6817408 2665 X X))&&((U 867377 6555200 s3 zy zz)&&(g4 ow 11 14 ab0)))&&((g4 ed 10 14 ab4)&&(g4 eu 12 14 zy)))&&((U 60 fb fx zt zt)&&(U 60 yz dq zt zt))))&&(((((U 519844 iv es zt zt)&&(U 592630 ef rk zt zu))&&((U 36 ir dh zt zt)&&(U 213058 ms es zt zu)))&&((U 462153 en jy zt zv)&&(U 48 ek en zt zt)))&&((U 60 ld dn zt zt)&&(U tp fl er zt zx)))))&&((((((((U 173460 jj dh zx zx)&&(U 535924 ic uz zt zx))&&((U 60 jp du zt zt)&&(U 535972 pw uz zt zx)))&&((U 501122 174720 uk zt St)&&(U 346090 rb ja X X)))&&((U 177446 6391296 lv X X)&&(g4 fo 11 14 ac9)))&&(((((U 17280 20401094675 lf zu zu)&&(aa8.all (fun a=>zu.contains a)))&&((U 952506 el wf aa5 aa8)&&(U 375490 55834787892 el ab4 aa5)))&&((U 716316 60129771576 el ab4 ac3)&&(U 198960 s8 s7 St St)))&&((ab1.all (fun a=>zw.contains a))&&(ab1.all (fun a=>St.contains a)))))&&(((((U 550510 jf kg aa5 ab1)&&(U 807478 vt sq ab4 aa5))&&((U 902289 ur 38177341475 ab4 aa5)&&(ab4.all (fun a=>zy.contains a))))&&((U rx gi gi (B 2015) ab4)&&(U 356186 ga gi ad7 (B 2015))))&&((g4 ga 10 14 ad7)&&(g4 fo 11 14 ab9))))&&(((((ab9.all (fun a=>zt.contains a))&&(g4 kk 12 14 ac0))&&((g4 fo 11 14 ac3)&&(ac3.all (fun a=>zt.contains a))))&&((g4 fo 11 14 ad1)&&(ad1.all (fun a=>zt.contains a))))&&((g4 kk 12 14 zt)&&(g4 cu 10 14 aa7)))))=true:=by decide +kernel
lemma a6:(((((((((((U 132 xi el aa5 aa5)&&(g4 cu 10 14 aa5))&&((U 233616 104025 el ab5 ac6)&&(U 56494 sw io ac2 aa9)))&&((U 17580 sw wf aa8 aa8)&&(U 383110 30072111104 200753 zy zy)))&&((U 115236 7341824 rh zy zx)&&(U 5766 iq fw ad2 ab0)))&&(((((U 86400 845 1625 zu zu)&&(U 60480 22548578325 lf zu zu))&&((U 113364 13958643725 yy zu zu)&&(U 17292 iq ln zu zu)))&&((U 90010 gq gq zu zy)&&(U 120 pf gq zu zu)))&&((zu.all (fun a=>a==63||ad2.contains a))&&([63,4032,bR,bl].all (63::ah7).contains))))&&(((((zu.all (fun a=>a==bl||aa8.contains a))&&(ah7.all (bl::[4032,bR]).contains))&&((zu.all (fun a=>a==bR||ac2.contains a))&&([4032,bR].all (bR::[4032]).contains)))&&((zu.all (fun a=>a==4032||ab5.contains a))&&([4032].all (4032::[]).contains)))&&((U 461421 cq cq zw zu)&&(U 7200 iw cq zw zw))))&&(((((U pv mg fw aa4 ab0)&&(U 446906 44722028585 47994374912 ad1 aa4))&&((U 35413 mh pa ac0 ab0)&&(U 607744 44034162688 lw zt zt)))&&((U 4328 gh gh zt zu)&&(U 607744 sl en zt zt)))&&(([br,bp,bl].all (bp::ag2).contains)&&(zt.all (fun a=>a==bl||ad1.contains a)))))&&((((((((ag2.all (bl::[br]).contains)&&(zt.all (fun a=>a==br||ac3.contains a)))&&(([br].all (br::[]).contains)&&(U 873083 da cf aa2 zt)))&&((U 172980 da da zw aa2)&&(U 320580 ev fa zx zy)))&&((U 159180 re gp zw aa1)&&(U 859915 kp re zx zw)))&&(((((U 172812 dq dq zv zw)&&(aa7.all (fun a=>zv.contains a)))&&((U 367093 mo em aa1 zx)&&(U 60 ee mo zw aa1)))&&((U zj em ee zw zw)&&(U 60 vs cq aa1 zw)))&&((U 459083 iw vs zy aa1)&&(U 7200 cq iw zy zy))))&&(((((U 172812 dq dq zy zt)&&(U 701053 vx oy zz zt))&&((U 458543 nm sr zw zy)&&(U tp nj kh zt zx)))&&((U 21848 rh gh zt zu)&&(U 995587 nd di zw zt)))&&((U 345602 yd re zw zw)&&(U 7200 ko pf St zu))))&&(((((U 1001779 lg ko zz St)&&(U ri lg lg aa1 zz))&&((U 33216 249660 lg zw aa1)&&(U 181620 lz kh aa0 zx)))&&((U pv mg fw X X)&&(U 462853 65431146300 sf aa0 zv)))&&((U 6 vm ez X X)&&(U 553717 iz lm X X)))))&&((((((((U 6 oh iz X X)&&(U 98189 mi 50164064302 X X))&&((U ri mf mi X X)&&(U 348514 49073359725 mf X X)))&&((U 6 ik mg X X)&&(U 181932 kr mq X X)))&&((U 530470 yk kr X X)&&(U 87120 gq gq aa0 zy)))&&(((((U 458543 vl uq zv aa0)&&(U tp sd vl zw zv))&&((U 551520 99864 41610 zw zw)&&(U 47520 ji ef zw zw)))&&((U 873683 ex cu ab2 aa7)&&(ab2.all (fun a=>zw.contains a))))&&((ab3.all (fun a=>zw.contains a))&&(zw.all (fun a=>a==bq||ab6.contains a)))))&&((((([bq,bs,bt].all (bq::[bs,bt]).contains)&&(zw.all (fun a=>a==bt||ab3.contains a)))&&(([bs,bt].all (bt::[bs]).contains)&&(zw.all (fun a=>a==bs||ab2.contains a))))&&(([bs].all (bs::[]).contains)&&(g4 fm 12 14 ab6)))&&((U 553013 pa mh X X)&&(U 60 28353601562 pa X X))))&&(((((U 510313 ox 28353601562 X X)&&(ab9.all (fun a=>zw.contains a)))&&((ac2.all (fun a=>zw.contains a))&&(ab3.all (fun a=>zy.contains a))))&&(([bx,bq,bo,bt].all (bt::[bx,bq,bo]).contains)&&([bx,bq,bo].all (bq::[bx,bo]).contains)))&&((zw.all (fun a=>a==bx||ac2.contains a))&&([bx,bo].all (bx::[bo]).contains)))))&&((((((((zw.all (fun a=>a==bo||ab9.contains a))&&(U 701053 dd dd zx zw))&&((ac8.all (fun a=>zx.contains a))&&(g4 64340865083 11 14 ac8)))&&((U 35284 45812812458 ft ad3 aa4)&&(g4 45812812458 10 14 ad3)))&&((U rq kj fo aa2 zt)&&(g4 kj 11 14 ad4)))&&(((((ad4.all (fun a=>aa2.contains a))&&(U zi oj fu St zt))&&((U 35284 45812981760 oj zx St)&&(U 35320 45108338688 ta zx St)))&&((U 26640 27924209664 tg X X)&&(U yv 57996435456 ut zx zx)))&&((U 8880 oa iy aa0 zx)&&(U 78600 vn fg aa1 aa1))))&&(((((aa6.all (fun a=>aa0.contains a))&&(aa6.all (fun a=>aa1.contains a)))&&((U 461319 715655850 lx ac5 aa6)&&(U 184689 sk il ab1 aa8)))&&((U 901750 40349356069 xk St zx)&&(U 1009043 620908581 587204835 ab1 aa5)))&&((U 181668 855850227 49073541165 ac5 ab1)&&(U yv dl en aa0 zt))))&&(((((U 527044 dg iy aa0 zx)&&(U 702713 ev fb St zv))&&((U 640140 fs ev aa0 St)&&(U pv kz fs aa0 aa0)))&&((U 60 fa kz aa0 aa0)&&(U 864000 pe jd X X)))&&((U rq fo kj zv aa0)&&(U 8640 vv 31625054045 zu zu)))))=true:=by decide +kernel
lemma c7:(((((((((((U 27120 yx s6 zu zu)&&(U 25920 nj fk zv zv))&&((U 734880 rg eg zu zu)&&(U 1004659 nl yf zv zu)))&&((U 2880 nf nl zv zv)&&(U 260340 20406075411 ln zu zu)))&&((U 259380 ip ln zu zu)&&(U 978917 s9 kp X X)))&&(((((U 477207 13048945 s9 X X)&&(U 105271 63366479552 ux zv zu))&&((U 536010 ee og aa0 aa0)&&(U 898866 23991509014 iz X X)))&&((U 132540 re kr X X)&&(U rx vt oh X X)))&&((U 856069 64340868800 vq zv aa0)&&(U 26640 gp kr X X))))&&(((((U pv ra kr X X)&&(U 240 13048896 ue X X))&&((U 880819 yg xx X X)&&(U 34690 uy yg X X)))&&((U ri 20724842496 vw X X)&&(U 717360 je vw X X)))&&((U 180 rd je X X)&&(U 1030651 im kp X X))))&&(((((U 365563 9320675 im X X)&&(ab5.all (fun a=>zv.contains a)))&&((ab5.all (fun a=>zu.contains a))&&(U 172980 dd dd aa2 zw)))&&((ad5.all (fun a=>aa2.contains a))&&(U 383290 la kn aa3 aa2)))&&((U 289090 vz el ab2 ac6)&&(U 348490 vr ed X X))))&&((((((((U 87120 gr gr aa0 zy)&&(U 50400 wc lw aa0 zt))&&((U 254098 ji es aa0 zu)&&(U 473048 mr yj aa0 zy)))&&((U 8640 pl eg X X)&&(U 60 ln kd X X)))&&((aa0.all (fun a=>a==bp||aa9.contains a))&&(aa0.all (fun a=>a==bR||ab2.contains a))))&&(((((aa0.all (fun a=>a==63||ab7.contains a))&&(af8.all (63::[bl]).contains))&&((aa0.all (fun a=>a==bl||ad5.contains a))&&([bl].all (bl::[]).contains)))&&((U 60 33814216735 fv aa0 aa0)&&(U rq ow 33814216735 zv aa0)))&&((U 60 su ow zv zv)&&(U 34564 ub fl zv zv))))&&(((((U 60 fx fb zv zv)&&(U pv fu fx zv zv))&&((U 519844 tf gf X X)&&(U 60 yr tf X X)))&&((U 26700 jh yr X X)&&(U 7200 kl jh X X)))&&((U pv ki jp X X)&&(U 917220 el io zx zy))))&&(((((U 112453 el el zz zx)&&(U 297484 es ef zz zw))&&((U pv fg lu zz zz)&&(U 865672 kh oy St zt)))&&((U tp nj kh St St)&&(U 361163 im gb aa2 zt)))&&((U 510916 ra im aa1 aa2)&&(U 48 jo jc X X)))))&&((((((((U 105269 9177315 pn X X)&&(X.all (fun a=>a==br||aa1.contains a)))&&(([63,4032,br,bp,bn].all (br::ag7).contains)&&(ag7.all (bn::ah5).contains)))&&((ah5.all (bp::ag5).contains)&&(U tp ea di X X)))&&((U 1004731 nd ea X X)&&(U 43440 en dg X X)))&&(((((U 48 ek en X X)&&(U 60 uh kr X X))&&((U 165442 698616384 gu X X)&&(U 92160 yl py X X)))&&((U 1004731 869219571 ts X X)&&(U 346128 ug ov zv aa1)))&&((U 26700 yz ir zv zv)&&([bx,bq,bo,bt,bn].all (bx::ah0).contains))))&&(((((ah0.all (bo::[bq,bt,bn]).contains)&&(zv.all (fun a=>a==bq||aa7.contains a)))&&(([bq,bt,bn].all (bq::ag8).contains)&&(ag8.all (bn::[bt]).contains)))&&(([bt].all (bt::[]).contains)&&(g4 ec 13 14 ac5)))&&((U 888379 lx sj ac4 aa4)&&(U 979815 65431142460 sj ac4 aa4))))&&(((((ac4.all (fun a=>St.contains a))&&(g4 67628433470 11 14 ac4))&&((g4 fm 12 14 ab1)&&(U tp ft ft ac1 aa4)))&&((g4 ft 10 14 ac1)&&(g4 ft 10 14 aa4)))&&((g4 gi 10 14 (B 2015))&&(U 357130 nn nr St zt)))))&&((((((((U 17556 km nn St St)&&(U 519892 nd ew St zy))&&((U 693855 rk s7 aa1 St)&&(U 1446 ep ep ac4 aa4)))&&((U ri ep ep ac1 aa4)&&(U 883963 715825194 lx ab1 aa6)))&&((St.all (fun a=>a==bR||ab1.contains a))&&([63,bR,br,bp].all (bR::[63,br,bp]).contains)))&&(((((St.all (fun a=>a==br||aa4.contains a))&&([63,br,bp].all (br::[63,bp]).contains))&&((St.all (fun a=>a==bp||ac1.contains a))&&([63,bp].all (bp::[63]).contains)))&&((St.all (fun a=>a==63||ac4.contains a))&&(U 518460 fu fb aa1 zw)))&&((U pv fs kz aa2 aa2)&&(U 19651 nq 42530402343 zv zu))))&&(((((U 458533 ee ee zv aa0)&&(U zj em ee zv zv))&&((U 859245 vk og zv aa0)&&(U 37570 58902408576 869219571 X X)))&&((U 367093 mo em aa0 zv)&&(U 980363 mo mo zv aa0)))&&((U 338929 ib ft zz zt)&&(U rq eb fp aa2 zt))))&&(((((U 983233 66588503936 65447120640 zt aa2)&&(U 518472 fs fa St zy))&&((U pv pb ol X X)&&(U 48 ic pw X X)))&&((U 976933 54539059200 tg X X)&&(U 240 dl dg X X)))&&((U 60 ss ds X X)&&(U 191292 pd um X X)))))=true:=by decide +kernel
lemma c8:(((((((((((U 777720 sp pd X X)&&(U rq ic ut zz zx))&&(([bp,bs,bo].all (bs::[bp,bo]).contains)&&([bp,bo].all (bp::[bo]).contains)))&&((U rq nv jm X X)&&(U rq fp eb X X)))&&(([4032,bR,br,bp,bl,bq,bs,bo,bt,bn].all (bn::ae1).contains)&&(X.all (fun a=>a==bt||zy.contains a))))&&(((((ae1.all (bt::ae4).contains)&&(ae4.all (bo::ae7).contains))&&((ae7.all (bs::af2).contains)&&(af2.all (bq::ag0).contains)))&&((ag0.all (bp::ae0).contains)&&(ae0.all (bR::ah6).contains)))&&((ah6.all (4032::ag2).contains)&&(U rx 1022365500 nl zv zv))))&&(((((U 172812 et et zv zw)&&(U 60 vu fw X X))&&((ab8.all (fun a=>aa0.contains a))&&(ab8.all (fun a=>zv.contains a))))&&((U 524224 48330181485 nq ab8 ab8)&&(U 459083 66588250046 49085156205 ab8 ab8)))&&((U 8640 ma iy aa0 zx)&&(U 407530 pf ko aa0 St))))&&(((((U 129610 ko ko aa0 St)&&(U rq vk ee aa0 zv))&&((U 553680 ks jp X X)&&(U 976933 32723437470 33806219200 zv aa0)))&&((U 224652 822287473 gb X X)&&(U 37570 s2 ly aa0 zu)))&&((U 976933 528222175 s2 zv aa0)&&(U 696 62415 lg zv zz))))&&((((((((U 278263 41449687424 im X X)&&(U 362477 ko lg zy aa1))&&((U 94260 22554084693 ko aa0 zy)&&(U 182664 22554083349 xi aa6 aa7)))&&((U 100026 39738146816 172074 aa0 zx)&&(U 196217 dr dk aa6 aa5)))&&((U 461301 55848419380 fk aa0 zv)&&(U zi 45812981802 ft St zt)))&&(((((U ri cf cf zx zt)&&(U tp sg cu zt zx))&&((U 39046 ix mb aa3 aa2)&&(U 168073 cf da zu aa3)))&&((U 340813 cf da aa2 zx)&&(ad1.all (fun a=>aa2.contains a))))&&((ad7.all (fun a=>aa3.contains a))&&(zt.all (fun a=>a==bR||ab9.contains a)))))&&(((((zt.all (fun a=>a==63||ad7.contains a))&&(U 340813 cf da zz zt))&&((U ri cf cf aa1 zz)&&(U 388802 kg du St zt)))&&((U 347050 os jc St zt)&&(U yv ix ny St St)))&&((U 340813 cf da aa3 St)&&(U 198960 dr gm X X))))&&(((((U yv si dr X X)&&(U 52080 sl gn X X))&&((U ri 44722028544 je X X)&&(U 1446 uo zf zz zz)))&&(([63,br,bp,bl,bx,bq,bo,bn].all (bp::af0).contains)&&(af0.all (63::[br,bl,bx,bq,bo,bn]).contains)))&&(([br,bl,bx,bq,bo,bn].all (br::[bl,bx,bq,bo,bn]).contains)&&([bl,bx,bq,bo,bn].all (bl::af5).contains)))))&&((((((((af5.all (bx::ag6).contains)&&(ag6.all (bn::[bq,bo]).contains))&&(([bq,bo].all (bq::[bo]).contains)&&(U 82210 kq mi X X)))&&((U 48 sk gb X X)&&([bR,bx,bq,bo,bn].all (bR::af5).contains)))&&((ag6.all (bo::[bq,bn]).contains)&&([bq,bn].all (bq::[bn]).contains)))&&(((((U 596219 67612434494 dx X X)&&(ad5.all (fun a=>aa0.contains a)))&&((U ri nn km aa9 aa6)&&(U 373581 kn tz aa0 zv)))&&((aa1.all (fun a=>a==bs||aa6.contains a))&&(U rq 16361717775 vv aa3 zu)))&&((U 528480 47982837760 lc zz zz)&&(aa9.all (fun a=>zz.contains a)))))&&(((((aa9.all (fun a=>aa0.contains a))&&(zz.all (fun a=>a==bs||aa9.contains a)))&&(([63,br,bl,bs].all (bs::af4).contains)&&(U 240 so gn X X)))&&(([63,br,bp,bl,bs].all (bs::ah1).contains)&&(ah1.all (bp::af4).contains)))&&((af4.all (bl::ah3).contains)&&(ah3.all (63::[br]).contains))))&&(((((U 864000 sy im X X)&&(U 1248 vh ue X X))&&(([bR,bl].all (bl::[bR]).contains)&&([bR].all (bR::[]).contains)))&&((U 37570 yc ie X X)&&(U 400330 40349204480 gh aa0 zu)))&&((U 173172 14110773 yk X X)&&(U 418330 ye il X X)))))&&(((((((([63,bR,br,bp,bl].all (bp::ah2).contains)&&(ah2.all (bR::af4).contains))&&((aa0.all (fun a=>a==br||aa6.contains a))&&(ah3.all (br::[63]).contains)))&&((g4 dw 13 14 ab7)&&(g4 ex 10 14 ab2)))&&((g4 nn 10 14 aa9)&&(g4 km 10 14 aa6)))&&(((((g4 dw 13 14 ad5)&&(g4 dw 13 14 aa0))&&((U 37570 s2 ly zu aa0)&&(U 132 715 gh zu zu)))&&((U zj 33286125504 990101184 X X)&&(g4 ky 12 14 ab5)))&&((g4 ky 12 14 ad2)&&(ad2.all (fun a=>zu.contains a)))))&&(((((g4 ky 12 14 ac2)&&(ac2.all (fun a=>zu.contains a)))&&((g4 ky 12 14 (B 4015))&&((B 4015).all (fun a=>zu.contains a))))&&((U 37450 rt rt ac6 aa6)&&(g4 rt 11 14 ac6)))&&((g4 ky 12 14 aa8)&&(g4 ky 12 14 zu))))&&(((((g4 ec 13 14 zv)&&(U 559477 24702091287 kt aa3 St))&&((U 35284 kt tb aa3 zw)&&(U 5764 cq cq aa3 zw)))&&((g4 fm 12 14 zw)&&(U 1004563 uf xw aa1 zy)))&&((U 35284 45108341418 uf aa1 aa1)&&(U tp 45801974442 45108341418 zz aa1)))))=true:=by decide +kernel
lemma e2:((((((((U zi uf 45801974442 zz zz)&&((U rx uv ic zz zz)&&(U 90 wg s3 zz zz)))&&((((U ri uw 54539059200 X X)&&(ac1.all (fun a=>zz.contains a)))&&(ac1.all (fun a=>St.contains a)))&&(ac8.all (fun a=>zz.contains a))))&&((((zz.all (fun a=>a==bq||ac8.contains a))&&(zz.all (fun a=>a==bn||ac1.contains a)))&&(U tp 46903593707 dx X X))&&(U 17400 dd dd zz zw)))&&((((U rx np np St zy)&&(U 369073 sf 50164067200 aa2 zt))&&(U 574461 ga ea zz St))&&(U 660 99864 nt zv zv)))&&(((((U 519892 ew nd X X)&&((U 48 ga ew X X)&&(U 2880 469878528 ui X X)))&&((((U 599919 47983017984 je X X)&&(U 348490 gi ew X X))&&([63,4032,bR,bp,bl,bx,bs,bo,bt,bn].all (63::ae3).contains))&&(ae3.all (4032::ae6).contains)))&&((((ae6.all (bR::ae9).contains)&&(ae9.all (bp::af6).contains))&&(af6.all (bl::ag3).contains))&&(ag3.all (bx::ag9).contains)))&&((((ag9.all (bt::[bs,bo,bn]).contains)&&([bs,bo,bn].all (bs::[bo,bn]).contains))&&([bo,bn].all (bo::[bn]).contains))&&(U rx 65446871100 eb X X))))&&(((((U 60 31632654365 vr X X)&&((U 48 lk uu X X)&&(U 518644 oa dg X X)))&&((((U 2880 nl nf X X)&&(U 18978 di ea St St))&&(U 599805 ew di zz St))&&(U ri gj gj aa1 zz)))&&((((U ri ru 65446871100 X X)&&(U 105271 54774411315 fp X X))&&(U 900 jf xh X X))&&(U 240 13045809 yi X X)))&&((((g4 kj 11 14 aa2)&&(U 18751 cu cu aa1 zx))&&(U 51840 61218226233 kn aa2 aa2))&&(U 364202 ou ki aa2 aa1))))&&(((((((U 871416 kt fc aa2 zw)&&(U 951409 11814044363 oy aa2 zt))&&(U 259680 ms mt aa2 aa1))&&(U 60 oz jh X X))&&((((U tp fl er X X)&&(U 978913 nx nf X X))&&([63,4032,bR,br,bl,bx,bq,bs,bo,bt,bn].all (63::ad9).contains))&&(ad9.all (bo::ae2).contains)))&&((((ae2.all (bn::ae5).contains)&&(ae5.all (bx::ae8).contains))&&(ae8.all (bt::af3).contains))&&(af3.all (bs::ag1).contains)))&&((((ag1.all (bq::ae0).contains)&&(ae0.all (4032::[bR,br,bl]).contains))&&([bR,br,bl].all (bR::ag2).contains))&&(U 1028363 da cf X X))))=true:=by decide +kernel
lemma j0:((((((((d0 eg 10871635969 1124073482 fj 0 0 6 f5)&&(d0 rh 134742016 52690944 255 0 0 4 f5))&&((d0 el 134742017 tx gx 0 0 7 f5)&&(d0 wp 10737418241 1073741834 511 0 0 4 f5)))&&((d0 jo 671089185 16779336 fj 0 0 6 f5)&&(d0 gp 10742137344 18255971520 cg 32 32 7 Ze)))&&((d0 ed rl 52697387028 ce ci 0x229628a3961 10 Zc)&&(d0 pc 8996782080 17181966336 255 0 0 4 f5)))&&(((((d0 jy 8389153 2361416 fj 0 0 5 f5)&&(d0 dk 10746331680 34361837706 db eo 0x228e1 8 Zd))&&((d0 rb yn 35815424 fj 2080 2145 6 Zg)&&(d0 rk 8912929 262146 255 0 0 4 f5)))&&((d0 s3 2415919104 17213424768 255 0 0 4 f5)&&(d0 gy 680010240 35817600 db cr 0x8e3861 8 Zh)))&&((d0 pb ww 17215520768 gx eo tm 7 Zi)&&(d0 yy 402653185 16777240 511 0 0 4 f5))))&&(((((d0 9054336 8921088 133248 511 0 0 3 f5)&&(d0 sj 10746339840 34362001536 db cr 0x8648e3 8 Lv))&&((d0 ib wj 51640451072 eh dj 0x218a1965 10 Lw)&&(d0 ir 10737426944 32896 255 0 0 4 f5)))&&((d0 fb wx wi cg ci 0x238e38e3861 8 Lz)&&(d0 oq 11408507392 34393294976 fj 0 0 5 f5)))&&((d0 es 671088673 16777224 255 0 0 4 f5)&&(d0 fu 11417420288 34395392128 cg cy 0x238e28e38e3861 8 Ma))))&&(((((d0 pn 10872160256 1126432768 fj 0 0 4 f5)&&(d0 te 407371777 52690970 cg cr 0x8618a2 7 Mb))&&((d0 nr wt vg eh cj 0x9248a1924924924 9 Ka)&&(d0 nr wt vg eh co 0x8a1924924924 9 Kb)))&&((d0 ga xz 16948312 bw dv zo 9 Jx)&&(d0 ga xz 16948312 bw ch 0x8e3924924924924862 9 Jy)))&&((d0 lr 402726913 50368538 cg cx wz 8 Mc)&&(d0 sg 11408515105 35483979786 bw ci 0x208a48e38e2 9 Mf))))=true:=by decide +kernel
lemma j1:((((((((d0 yi 805371937 16912400 fj 0 0 5 f5)&&(d0 oi 11408506913 35483811850 db cr 0x861861 7 Mj))&&((d0 il wv vo cg 2080 2144 6 Ml)&&(d0 va 2952863776 51573296274 rj eo 0x21860 8 Mm)))&&((d0 um 134742528 35651712 511 0 0 3 f5)&&(d0 mq 13287620608 18337550336 cg 32 32 7 Pr)))&&((d0 lm yn 103989248 cg 32 32 7 Mu)&&(d0 se 15703482368 34460581888 db 32 32 7 Mv)))&&(((((d0 xk 6442975233 1192493062 xq 32 32 6 Mx)&&(d0 47983020800 13555991040 34427029760 cg 32 32 6 My))&&((d0 68702957568 wj 52730974208 zk 32 32 11 Na)&&(d0 56908533760 4295032832 52613500928 4095 32 32 5 Nc)))&&((d0 pa ww 17215520794 db 32 32 8 Ne)&&(d0 ow 11144790529 18306303194 bz dz xe 11 Nf)))&&((d0 uz 2965897248 51573162002 cg eo 0x228a0 7 Ng)&&(d0 fp 10750599680 51541871744 cc cx 0x8a28a28a2 9 Nh))))&&(((((d0 jm ng 35818624 bw co 0x9618a18a4922 9 Ni)&&(d0 ft 11417428480 34395555968 eh dj 0x239248a0 9 Nj))&&((d0 fo po 51575426176 bv rp ro 11 Nk)&&(d0 wf 2415919105 18303942674 gx 32 34 7 Nl)))&&((d0 570564642 536879136 33685506 511 0 0 4 f5)&&(d0 kg 805380128 33685522 fj eo tm 7 Nm)))&&((d0 sq 2156396577 35433744578 cg 32 32 8 Nn)&&(d0 38177341475 2693267489 35484073986 db 32 32 8 No))))&&(((((d0 gi 13824491552 51606896668 bw dj 0x258618a2 10 Np)&&(d0 kk po vf cm 32 32 12 Nq))&&((d0 fw 12889096704 17183016192 fj 2080 2210 7 Nv)&&(d0 io xo 18337497108 gx 0 0 5 f5)))&&((d0 gq xo 18337498452 0x7ffffff 32 32 6 Nx)&&(d0 47994374912 13564379648 34429995264 db 32 32 8 Ob)))&&((d0 fb wx wi cg cr 0x8a1862 7 Ov)&&(d0 em wr vj cc cx 0x921862823 9 Ko))))=true:=by decide +kernel
lemma j2:((((((((d0 em wr vj cc cr 0x862823 9 Kp)&&(d0 sr wm wh dc cj 0x8a59249659658e0 10 Kh))&&((d0 sr wm wh dc co 0x9249659658e0 10 Ki)&&(d0 et ya 67292444 ce eo 0x218e3 8 Og)))&&((d0 rm 939598368 100847006 dc cx 0x8e18a2821 10 Oh)&&(d0 sf 15041307136 34363066752 bw 2080 2209 8 Oi)))&&((d0 50164064302 15703482400 34460581902 bw dj 0x218a28a0 8 Oj)&&(d0 uq 13824426529 52697238876 bz ci 0x238e4921861 10 Ok)))&&(((((d0 ol wu 34395389952 gx 0 0 5 f5)&&(d0 mh wu 35486171136 db 32 32 6 Ol))&&((d0 64340865083 11677016097 52663848986 bv dj 0x218a28e2 11 Om)&&(d0 tg 407445504 35684352 gx 32 32 4 On)))&&((d0 ut 10750599168 51541868544 cg 2080 2209 7 Oo)&&(d0 lx 6455558176 51540656150 db eo 0x238e1 8 Os)))&&((d0 il wv vo cg 32 33 7 Ot)&&(d0 587204835 536870945 50333890 gx 0 0 4 f5))))&&(((((d0 49073541165 13555990561 35517550604 ce cr 0x922861 9 Ou)&&(d0 og 15712395264 34463727616 cc cr 0x8618a0 8 Ow))&&((d0 kj 15985090560 51643596800 bv ci 0x239218a28e3 10 Ox)&&(d0 31625054045 13287555585 18337498460 ce cx 0x8a49228a0 9 Pb)))&&((d0 tf 402727425 50369754 ce 32 32 9 Pc)&&(d0 yf 818413601 50597074 bw 32 33 8 Pe)))&&((d0 ux 2160664609 52613749970 bz eo tm 9 Pf)&&(d0 vq wl 17280583070 bz cr 0x8a28a0 9 Pg))))&&(((((d0 ue 805371904 16915520 gx 0 0 3 f5)&&(d0 xx 952705024 35815424 xq 2080 2144 6 Ph))&&((d0 rv 2965970944 52664078336 cc cr 0x8a2820 7 Pi)&&(d0 kk po vf cm cy 0x26924921862920 11 Pj)))&&((d0 ll 8921633 2529482 ce 32 32 9 Pl)&&(d0 pw xy 2264064 cg 32 32 6 Py)))&&((d0 jm ng 35818624 bw co 0x8e48618a28a0 8 Pz)&&(d0 py 679477248 70434816 gx 0 0 3 f5))))=true:=by decide +kernel
lemma k0:(((((((d0 nf xy 19307584 bw cx 0x8e38a2821 7 Qa)&&((d0 ts ng 52862144 bv cj 0x9659208a28a28e0 9 Kj)&&(d0 ts ng 52862144 bv cj 0x9659218a28a28e0 9 Kk)))&&((d0 67628433470 15985016864 51643416606 ej cr 0x9628a2 11 Qc)&&(d0 801042479 nh 121032718 dc 32 32 10 Qk)))&&((d0 42530402343 6979330081 35551072262 ce cr 0x8a28a1 8 Qn)&&(d0 65447120640 13837074944 51610045696 bv 32 32 10 Qt)))&&((((d0 1022611260 952173088 70438172 bz cr 0x861861 10 Qz)&&((d0 nq wn 51542936832 ce dj 0x238e38a2 9 Ra)&&(d0 65514495808 wn 52616944960 fh 32 32 10 Rb)))&&((d0 49085156205 13564379681 35520776524 bz 32 32 10 Rc)&&(d0 ly rl ve fh co 0x8e38e38e3861 10 Rd)))&&((d0 59978776055 gw 52730944982 tn 32 32 11 Re)&&(d0 oe wk vp bv 2080 2080 9 Rf))))&&((((d0 oe wk vp bv dj 0x238e3863 9 Rg)&&((d0 33806219200 wl 18371106240 bz 32 32 9 Rh)&&(d0 ly rl ve fh cr 0x8a28a0 9 Ri)))&&((d0 km xn 52614660118 eh dj 0x258658a1 10 Rl)&&(d0 58902405174 7260938272 51641466902 ej 32 32 11 Ry)))&&((d0 990101184 939598336 50502848 rj 2080 2081 7 Se)&&(d0 ky 15435112961 18371106270 cb li zh 12 Sf))))&&(((((d0 rt xn 52614663638 dc 32 32 11 Sg)&&(d0 su 11140145665 18303980762 bz 32 32 10 Si))&&((d0 np 13824492064 51606899996 bz 2080 2080 10 Sj)&&(d0 50164067200 15703482880 34460584320 bw dj 0x218a28e3 8 Sq)))&&((d0 et ya 67292444 ce eo tm 7 Sw)&&(d0 rr xl vc cm gv ud 11 Kf)))&&((d0 rr xl vc cm dz xg 11 Kg)&&(d0 988524218 952705568 35818650 ej 2080 2080 9 Jj))))=true:=by decide +kernel
lemma b8:(((((((k4 fk ua xj cg)&&((k4 cu my mm bw)&&(k4 eu pj oc de)))&&(k4 ep yo tx db))&&((k4 ct gw ij bz)&&(k4 gu wy xp fj)))&&((((k4 gf tc ty ce)&&((k4 cq pm pi jq)&&(k4 cf lh kx cc)))&&((k4 di lq ni bw)&&(k4 fm s4 ry dp)))&&((k4 dd pt ph bw)&&(k4 c5 dt gl bu))))&&((((k4 ec mw me bL)&&((k4 fv pk pg bz)&&(k4 ea nh tw bw)))&&(k4 cv fy fr cd))&&((k4 eb s5 rz cc)&&(k4 dw mv md bL))))&&((((k4 dx mx ml bv)&&((k4 da pp od cc)&&(k4 dm jk jg bv)))&&((k4 ie xm vd bv)&&(k4 gj wq vi bw)))&&((k4 cz fz fq cb)&&(k4 cs fd ey ca))))=true:=by decide +kernel
lemma e8:((((((((((b6 fk cr 0x8e18e1 8 Yz)&&(b6 fk 32 32 8 Za))&&(b6 fk 32 32 8 Zb))&&(b6 fk cx wz 8 Km))&&((((b6 fk eo 0x23861 8 Kn)&&(b6 cu cx 0x925962862 10 Zf))&&(b6 eu 32 33 12 Lx))&&(b6 eu 32 33 12 Ly)))&&((((b6 ep eo 0x21861 7 Qi)&&(b6 ct 2080 2145 10 Md))&&(b6 ct 2080 2145 10 Me))&&(b6 cu 32 33 9 Mg)))&&((((b6 cu 32 32 9 Mh)&&(b6 cu 32 32 9 Mi))&&(b6 cu ci 0x229219238e3 9 Mk))&&(b6 gu 0 0 4 f5)))&&(((((((b6 gf co 0x9249208628a2 8 Kc)&&(b6 gf co 0x9249218228a2 8 Kv))&&(b6 gf cy 0x1f9249218628a2 8 Ld))&&(b6 gf cn 0x238e39249218628a2 8 Lk))&&((((b6 gf co 0x9249218628a2 8 Ll)&&(b6 ct cx 0x9658618e0 10 Mn))&&(b6 ct cx 0x9618618e0 10 Mo))&&(b6 ct 32 33 10 Mp)))&&((((b6 ct 32 33 10 Mq)&&(b6 ct 32 33 10 Mr))&&(b6 ct 32 33 10 Ms))&&(b6 ct xv xu 10 Mt)))&&((((b6 gu 32 32 5 Mw)&&(b6 eu ch 0x9e59a79e49218a28e3 12 Mz))&&(b6 eu 32 32 12 Nb))&&(b6 eu gc tv 12 Nd))))&&(((((((b6 cu cr 0x8e18a2 10 Nr)&&(b6 cq 32 33 9 Ns))&&(b6 cq 32 33 9 Nt))&&(b6 cq 32 33 9 Nu))&&((((b6 cq 32 33 9 Nw)&&(b6 cq ci 0x228a4924924 9 Ny))&&(b6 ep 32 32 8 Nz))&&(b6 cf 32 32 9 Oa)))&&((((b6 cf 32 32 9 Oc)&&(b6 cf 32 32 9 Od))&&(b6 cf ci 0x228a4924923 9 Oe))&&(b6 di cy 0x259249249228a0 9 Of)))&&((((b6 fm df tk 12 Jz)&&(b6 fm ff fe 12 Ku))&&(b6 fm ff fe 12 Lb))&&(b6 fm df tj 12 Lc))))&&(((((((b6 dd ch ei 9 Jw)&&(b6 dd ch ei 9 Kt))&&(b6 dd ch ei 9 La))&&(b6 dd ch ei 9 Li))&&((((b6 dd cn 0x228e3924924924921 9 Lj)&&(b6 c5 cj 0x9a69a79e4925965 14 Op))&&(b6 ec 32 34 13 Oq))&&(b6 gu 0 0 5 f5)))&&((((b6 ec cr 0x8a3924 13 Oy)&&(b6 ec 32 34 13 Oz))&&(b6 ec cx 0x9a3924924 13 Pa))&&(b6 di 32 32 9 Pd)))&&((((b6 ec cj 0x9a68e49218e38e4 13 Pk)&&(b6 fv 2080 2081 10 Pm))&&(b6 fv 32 33 10 Pn))&&(b6 fv 32 34 10 Po))))=true:=by decide +kernel
lemma e9:((((((((((b6 fv 32 34 10 Pp)&&(b6 fv cy 0x24925965961862 10 Pq))&&(b6 di 32 32 8 Ps))&&(b6 di 2080 2145 8 Pt))&&((((b6 di cx 0x8e18638a2 8 Pu)&&(b6 di 32 32 8 Pv))&&(b6 di 32 32 8 Pw))&&(b6 di dj 0x238a28a2 8 Px)))&&((((b6 ec df ti 13 Qb)&&(b6 ep eo 0x228e3 8 Qd))&&(b6 ea 32 32 9 Qe))&&(b6 ea 32 32 9 Qf)))&&((((b6 ea 32 32 9 Qg)&&(b6 ea 32 32 9 Qh))&&(b6 ea ci 0x238e3924861 9 Qj))&&(b6 cv 2080 2146 11 Ql)))&&(((((((b6 cv 2080 2210 11 Qm)&&(b6 cv ch 0x8a09a18a28a28a38e4 11 Qo))&&(b6 cv 2080 2145 11 Qp))&&(b6 cv 32 33 11 Qq))&&((((b6 cv 32 34 11 Qr)&&(b6 cv 32 32 11 Qs))&&(b6 cv 32 32 11 Qu))&&(b6 cv 32 34 11 Qv)))&&((((b6 cv 32 34 11 Qw)&&(b6 eb cn mz 8 Kl))&&(b6 eb cn mz 8 Ky))&&(b6 eb cn 0x249248618a28a28a1 8 Le)))&&((((b6 eb cn 0x249248618a28a28a2 8 Lf)&&(b6 cv dv zn 11 Qx))&&(b6 c5 ci 0x228e4924965 14 Qy))&&(b6 c5 gc tu 14 Rj))))&&(((((((b6 dw 32 34 13 Rk)&&(b6 dw 32 34 13 Rm))&&(b6 dx 32 32 10 Rn))&&(b6 dx 2080 2081 10 Ro))&&((((b6 dx 2080 2080 10 Rp)&&(b6 da 32 32 9 Rq))&&(b6 dx 2080 2081 10 Rr))&&(b6 cf 32 32 9 Rs)))&&((((b6 da cr 0x8218a2 9 Rt)&&(b6 da 32 32 9 Ru))&&(b6 da co 0x8a19249248e4 9 Rv))&&(b6 da dj 0x208628a4 9 Rw)))&&((((b6 cf xt xr 9 Jl)&&(b6 cf ch 0x8a38e39248e48e3861 9 Jm))&&(b6 dx dv zl 10 Kd))&&(b6 dx cn 0x238e39249248618a0 10 Ke))))&&(((((((b6 dw cr 0x8a4924 13 Rx)&&(b6 dw 32 33 13 Rz))&&(b6 dw 32 34 13 Sa))&&(b6 dm co 0x8639249618a0 10 Jq))&&((((b6 dm ci tq 10 Jr)&&(b6 dm 2080 2080 10 Sb))&&(b6 dm 2080 2081 10 Sc))&&(b6 dm co 0x8a39249618a0 10 Jo)))&&((((b6 dm ci tq 10 Jp)&&(b6 dm dv zm 10 Jt))&&(b6 dm cn 0x249249249218628a0 10 Ju))&&(b6 ie cj 0x8219649228a28e0 9 Jv)))&&((((b6 ie cy 0x219649218a28e0 9 Kw)&&(b6 ie cy 0x219649228a28e0 9 Kx))&&(b6 dw gv uc 13 Sd))&&(b6 c5 ci 0x24924965965 14 Sh))))=true:=by decide +kernel
lemma j9:(((((((b6 gj cj 0x824924924924921 9 Js)&&((b6 gj cj 0x922924924924921 9 Kr)&&(b6 gj cy 0x24924924924921 9 Ks)))&&((b6 cz 32 32 11 Sk)&&(b6 cz 2080 2145 11 Sl)))&&((b6 cz 2080 2082 11 Sm)&&(b6 cz 32 32 11 Sn)))&&((((b6 cz 2080 2210 11 So)&&((b6 cz 32 34 11 Sp)&&(b6 cz cr 0x8638e3 11 Sr)))&&((b6 cz 32 33 11 Ss)&&(b6 cz cj 0x9258a28a69a6965 11 Su)))&&((b6 cz 32 33 11 Sv)&&(b6 cz cp xd 11 Sx))))&&((((b6 c5 li zg 14 Ja)&&((b6 c5 ch 0x9e59659a2924924965 14 Jb)&&(b6 cs 2080 2210 12 Jc)))&&((b6 cs ci 0x278e49258e3 12 Jd)&&(b6 cs 2080 2146 12 Je)))&&((b6 cs 2080 2147 12 Jf)&&(b6 cs 32 34 12 Jg))))&&(((((b6 cs 32 35 12 Jh)&&(b6 cs 32 34 12 Ji))&&((b6 cs cp iu 12 Jn)&&(b6 cs cp it 12 Kq)))&&((b6 cs cp it 12 Kz)&&(b6 cs cp iu 12 Lg)))&&((b6 cs dz xf 12 Lh)&&(b6 c5 cl jr 14 Jk))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o8:(((((((a4 eg 10871635969 1124073482 fj 0 0 6 [] f5 zu)&&(a4 rh 134742016 52690944 255 0 0 4 [] f5 zx))&&(a4 fk ua xj cg cr 0x8e18e1 8 [] Yz ac5))&&(a4 el 134742017 tx gx 0 0 7 [] f5 ac6))&&((((a4 fk ua xj cg 32 32 8 [bn] Za ad0)&&(a4 fk ua xj cg 32 32 8 ag8 Zb ab5))&&(a4 wp 10737418241 1073741834 511 0 0 4 [] f5 zu))&&(a4 fk ua xj cg cx wz 8 [bx,bt,bn] Km ac9)))&&((((a4 fk ua xj cg eo 0x23861 8 [bx,bo,bt,bn] Kn zv)&&(a4 jo 671089185 16779336 fj 0 0 6 [] f5 zt))&&(a4 gp 10742137344 18255971520 cg 32 32 7 [] Ze aa1))&&(a4 ed rl 52697387028 ce ci 0x229628a3961 10 [] Zc ab7)))&&((((a4 pc 8996782080 17181966336 255 0 0 4 [] f5 zy)&&(a4 jy 8389153 2361416 fj 0 0 5 [] f5 X))&&(a4 dk 10746331680 34361837706 db eo 0x228e1 8 [] Zd aa5))&&(a4 rb yn 35815424 fj 2080 2145 6 [] Zg aa4)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o9:(((((((a4 rk 8912929 262146 255 0 0 4 [] f5 zu)&&(a4 s3 2415919104 17213424768 255 0 0 4 [] f5 zz))&&(a4 gy 680010240 35817600 db cr 0x8e3861 8 [] Zh aa4))&&(a4 pb ww 17215520768 gx eo tm 7 [] Zi ab0))&&((((a4 yy 402653185 16777240 511 0 0 4 [] f5 zu)&&(a4 9054336 8921088 133248 511 0 0 3 [] f5 aa4))&&(a4 sj 10746339840 34362001536 db cr 0x8648e3 8 [] Lv aa4))&&(a4 ib wj 51640451072 eh dj 0x218a1965 10 [] Lw ab6)))&&((((a4 eu pj oc de 32 33 12 [] Lx ad6)&&(a4 eu pj oc de 32 33 12 [63] Ly ab4))&&(a4 ir 10737426944 32896 255 0 0 4 [] f5 zv))&&(a4 fb wx wi cg ci 0x238e38e3861 8 [] Lz zw)))&&((((a4 oq 11408507392 34393294976 fj 0 0 5 [] f5 zt)&&(a4 es 671088673 16777224 255 0 0 4 [] f5 zu))&&(a4 pn 10872160256 1126432768 fj 0 0 4 [] f5 X))&&(a4 te 407371777 52690970 cg cr 0x8618a2 7 [] Mb zy)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p0:(((((((a4 nr wt vg eh cj 0x9248a1924924924 9 [] Ka ac0)&&(a4 ep yo tx db eo 0x21861 7 [] Qi St))&&(a4 ga xz 16948312 bw dv zo 9 [] Jx ac0))&&(a4 lr 402726913 50368538 cg cx wz 8 [] Mc zu))&&((((a4 ct gw ij bz 2080 2145 10 [] Md aa3)&&(a4 ct gw ij bz 2080 2145 10 [63] Me aa2))&&(a4 sg 11408515105 35483979786 bw ci 0x208a48e38e2 9 [] Mf zx))&&(a4 cu my mm bw 32 33 9 [63] Mg aa7)))&&((((a4 cu my mm bw 32 32 9 ag5 Mh ad3)&&(a4 cu my mm bw 32 32 9 ah4 Mi ad4))&&(a4 yi 805371937 16912400 fj 0 0 5 [] f5 X))&&(a4 oi 11408506913 35483811850 db cr 0x861861 7 [] Mj X)))&&((((a4 cu my mm bw ci 0x229219238e3 9 [63,4032,br,bl] Mk zx)&&(a4 gu wy xp fj 0 0 4 [] f5 X))&&(a4 il wv vo cg 2080 2144 6 [] Ml X))&&(a4 va 2952863776 51573296274 rj eo 0x21860 8 [] Mm zy)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p3:(((((((a4 um 134742528 35651712 511 0 0 3 [] f5 X)&&(a4 gf tc ty ce co 0x9249208628a2 8 [] Kc zt))&&(a4 mq 13287620608 18337550336 cg 32 32 7 [] Pr aa2))&&(a4 gf tc ty ce co 0x9249218228a2 8 [bo] Kv aa3))&&((((a4 gf tc ty ce cy 0x1f9249218628a2 8 [63,bo] Ld zw)&&(a4 gf tc ty ce cn 0x238e39249218628a2 8 [63,bR,bo] Lk zv))&&(a4 gf tc ty ce co 0x9249218628a2 8 [63,4032,bR,bo] Ll X))&&(a4 ct gw ij bz cx 0x9658618e0 10 af8 Mn zw)))&&((((a4 ct gw ij bz cx 0x9618618e0 10 af9 Mo zz)&&(a4 ct gw ij bz 32 33 10 ad8 Mp St))&&(a4 ct gw ij bz 32 33 10 ag4 Mq aa0))&&(a4 ct gw ij bz 32 33 10 af7 Mr zx)))&&((((a4 ct gw ij bz 32 33 10 af1 Ms zu)&&(a4 lm yn 103989248 cg 32 32 7 [] Mu aa4))&&(a4 se 15703482368 34460581888 db 32 32 7 [] Mv zx))&&(a4 gu wy xp fj 32 32 5 [] Mw zt)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p4:(((((((a4 xk 6442975233 1192493062 xq 32 32 6 [] Mx zx)&&(a4 47983020800 13555991040 34427029760 cg 32 32 6 [] My zt))&&(a4 eu pj oc de ch 0x9e59a79e49218a28e3 12 af8 Mz ac7))&&(a4 68702957568 wj 52730974208 zk 32 32 11 [] Na ab3))&&((((a4 eu pj oc de 32 32 12 [63,bp,bl] Nb ab3)&&(a4 56908533760 4295032832 52613500928 4095 32 32 5 [] Nc zy))&&(a4 pa ww 17215520794 db 32 32 8 [] Ne ab0))&&(a4 uz 2965897248 51573162002 cg eo 0x228a0 7 [] Ng zx)))&&((((a4 fp 10750599680 51541871744 cc cx 0x8a28a28a2 9 [] Nh zt)&&(a4 jm ng 35818624 bw co 0x9618a18a4922 9 [] Ni zt))&&(a4 ft 11417428480 34395555968 eh dj 0x239248a0 9 [] Nj zt))&&(a4 wf 2415919105 18303942674 gx 32 34 7 [] Nl aa8)))&&((((a4 570564642 536879136 33685506 511 0 0 4 [] f5 zw)&&(a4 kg 805380128 33685522 fj eo tm 7 [] Nm ab1))&&(a4 sq 2156396577 35433744578 cg 32 32 8 [] Nn aa5))&&(a4 38177341475 2693267489 35484073986 db 32 32 8 [] No aa5)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p5:(((((((a4 gi 13824491552 51606896668 bw dj 0x258618a2 10 [] Np ab4)&&(a4 kk po vf cm 32 32 12 [] Nq zt))&&(a4 cu my mm bw cr 0x8e18a2 10 [] Nr aa5))&&(a4 cq pm pi jq 32 33 9 [] Ns ab5))&&((((a4 cq pm pi jq 32 33 9 [4032] Nt ac2)&&(a4 cq pm pi jq 32 33 9 [4032,bR] Nu aa8))&&(a4 fw 12889096704 17183016192 fj 2080 2210 7 [] Nv ab0))&&(a4 cq pm pi jq 32 33 9 ah7 Nw ad2)))&&((((a4 io xo 18337497108 gx 0 0 5 [] f5 zy)&&(a4 gq xo 18337498452 0x7ffffff 32 32 6 [] Nx zy))&&(a4 ep yo tx db 32 32 8 [] Nz ac3))&&(a4 cf lh kx cc 32 32 9 [] Oa ac3)))&&((((a4 47994374912 13564379648 34429995264 db 32 32 8 [] Ob aa4)&&(a4 cf lh kx cc 32 32 9 [br] Oc ad1))&&(a4 cf lh kx cc 32 32 9 ag2 Od ac0))&&(a4 cf lh kx cc ci 0x228a4924923 9 [br,bp,bl] Oe zt)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z9:(((((a4 fb wx wi cg cr 0x8a1862 7 [] Ov zv)&&(a4 em wr vj cc cx 0x921862823 9 [] Ko aa7))&&((a4 em wr vj cc cr 0x862823 9 [4032] Kp zx)&&(a4 sr wm wh dc cj 0x8a59249659658e0 10 [] Kh ac7)))&&((a4 sr wm wh dc co 0x9249659658e0 10 [bp] Ki zy)&&(a4 di lq ni bw cy 0x259249249228a0 9 [] Of zt)))&&((a4 et ya 67292444 ce eo 0x218e3 8 [] Og zw)&&((a4 rm 939598368 100847006 dc cx 0x8e18a2821 10 [] Oh zw)&&(a4 sf 15041307136 34363066752 bw 2080 2209 8 [] Oi zv))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p6:(((((((a4 50164064302 15703482400 34460581902 bw dj 0x218a28a0 8 [] Oj X)&&(a4 fm s4 ry dp df tk 12 [] Jz ab2))&&(a4 fm s4 ry dp ff fe 12 [bs] Ku ab3))&&(a4 fm s4 ry dp ff fe 12 [bs,bt] Lb ab6))&&((((a4 ol wu 34395389952 gx 0 0 5 [] f5 X)&&(a4 mh wu 35486171136 db 32 32 6 [] Ol X))&&(a4 dd pt ph bw ch ei 9 [] Jw ab9))&&(a4 dd pt ph bw ch ei 9 [bo] Kt ac2)))&&((((a4 dd pt ph bw ch ei 9 [bx,bo] La ab6)&&(a4 dd pt ph bw ch ei 9 [bx,bq,bo] Li ab3))&&(a4 64340865083 11677016097 52663848986 bv dj 0x218a28e2 11 [] Om ac8))&&(a4 tg 407445504 35684352 gx 32 32 4 [] On X)))&&((((a4 ut 10750599168 51541868544 cg 2080 2209 7 [] Oo zx)&&(a4 ec mw me bL 32 34 13 [] Oq ad0))&&(a4 lx 6455558176 51540656150 db eo 0x238e1 8 [] Os aa6))&&(a4 gu wy xp fj 0 0 5 [] f5 aa8)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p7:(((((((a4 il wv vo cg 32 33 7 [] Ot aa8)&&(a4 587204835 536870945 50333890 gx 0 0 4 [] f5 aa5))&&(a4 og 15712395264 34463727616 cc cr 0x8618a0 8 [] Ow aa0))&&(a4 kj 15985090560 51643596800 bv ci 0x239218a28e3 10 [] Ox aa0))&&((((a4 ec mw me bL cr 0x8a3924 13 [bt] Oy ac5)&&(a4 ec mw me bL 32 34 13 ag8 Oz aa7))&&(a4 ec mw me bL cx 0x9a3924924 13 [bq,bt,bn] Pa ac9))&&(a4 31625054045 13287555585 18337498460 ce cx 0x8a49228a0 9 [] Pb zu)))&&((((a4 tf 402727425 50369754 ce 32 32 9 [] Pc zu)&&(a4 di lq ni bw 32 32 9 [] Pd zv))&&(a4 yf 818413601 50597074 bw 32 33 8 [] Pe zu))&&(a4 ux 2160664609 52613749970 bz eo tm 9 [] Pf zu)))&&((((a4 ue 805371904 16915520 gx 0 0 3 [] f5 X)&&(a4 xx 952705024 35815424 xq 2080 2144 6 [] Ph X))&&(a4 rv 2965970944 52664078336 cc cr 0x8a2820 7 [] Pi X))&&(a4 ll 8921633 2529482 ce 32 32 9 [] Pl zv)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p8:(((((((a4 fv pk pg bz 2080 2081 10 [] Pm aa2)&&(a4 fv pk pg bz 32 33 10 [bl] Pn ab7))&&(a4 fv pk pg bz 32 34 10 af8 Po ab2))&&(a4 fv pk pg bz 32 34 10 af9 Pp aa9))&&((((a4 di lq ni bw 32 32 8 [] Ps aa3)&&(a4 di lq ni bw 2080 2145 8 [63] Pt zv))&&(a4 di lq ni bw cx 0x8e18638a2 8 ag5 Pu zz))&&(a4 di lq ni bw 32 32 8 ah5 Pv St)))&&((((a4 di lq ni bw 32 32 8 ag7 Pw aa1)&&(a4 di lq ni bw dj 0x238a28a2 8 [63,4032,br,bp,bn] Px X))&&(a4 pw xy 2264064 cg 32 32 6 [] Py X))&&(a4 jm ng 35818624 bw co 0x8e48618a28a0 8 [] Pz X)))&&((((a4 py 679477248 70434816 gx 0 0 3 [] f5 X)&&(a4 nf xy 19307584 bw cx 0x8e38a2821 7 [] Qa X))&&(a4 ts ng 52862144 bv cj 0x9659208a28a28e0 9 [] Kj zv))&&(a4 67628433470 15985016864 51643416606 ej cr 0x9628a2 11 [] Qc ac4)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o3:(((((((a4 ep yo tx db eo 0x228e3 8 [] Qd aa4)&&(a4 ea nh tw bw 32 32 9 [] Qe ac4))&&(a4 ea nh tw bw 32 32 9 [63] Qf ac1))&&(a4 ea nh tw bw 32 32 9 [63,bp] Qg aa4))&&((((a4 ea nh tw bw 32 32 9 [63,br,bp] Qh ab1)&&(a4 801042479 nh 121032718 dc 32 32 10 [] Qk St))&&(a4 cv fy fr cd 2080 2146 11 [] Ql aa1))&&(a4 cv fy fr cd 2080 2210 11 [br] Qm aa2)))&&((((a4 42530402343 6979330081 35551072262 ce cr 0x8a28a1 8 [] Qn zu)&&(a4 cv fy fr cd ch 0x8a09a18a28a28a38e4 11 ag2 Qo zv))&&(a4 cv fy fr cd 2080 2145 11 ah6 Qp zw))&&(a4 cv fy fr cd 32 33 11 ae0 Qq zz)))&&((((a4 cv fy fr cd 32 34 11 ag0 Qr zx)&&(a4 cv fy fr cd 32 32 11 af2 Qs aa0))&&(a4 65447120640 13837074944 51610045696 bv 32 32 10 [] Qt aa2))&&(a4 cv fy fr cd 32 32 11 ae7 Qu zt)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o4:(((((((a4 cv fy fr cd 32 34 11 ae4 Qv zy)&&(a4 cv fy fr cd 32 34 11 ae1 Qw St))&&(a4 eb s5 rz cc cn mz 8 [] Kl zt))&&(a4 eb s5 rz cc cn mz 8 [bo] Ky zz))&&((((a4 eb s5 rz cc cn 0x249248618a28a28a1 8 [bp,bo] Le aa0)&&(a4 eb s5 rz cc cn 0x249248618a28a28a2 8 [bp,bs,bo] Lf X))&&(a4 1022611260 952173088 70438172 bz cr 0x861861 10 [] Qz zv))&&(a4 65514495808 wn 52616944960 fh 32 32 10 [] Rb ab8)))&&((((a4 49085156205 13564379681 35520776524 bz 32 32 10 [] Rc ab8)&&(a4 59978776055 gw 52730944982 tn 32 32 11 [] Re aa0))&&(a4 oe wk vp bv 2080 2080 9 [] Rf aa0))&&(a4 oe wk vp bv dj 0x238e3863 9 [bs] Rg X)))&&((((a4 33806219200 wl 18371106240 bz 32 32 9 [] Rh aa0)&&(a4 ly rl ve fh cr 0x8a28a0 9 [] Ri zu))&&(a4 dw mv md bL 32 34 13 [] Rk ab7))&&(a4 km xn 52614660118 eh dj 0x258658a1 10 [] Rl aa6)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o5:(((((((a4 dw mv md bL 32 34 13 [63] Rm aa6)&&(a4 dx mx ml bv 32 32 10 [] Rn St))&&(a4 dx mx ml bv 2080 2081 10 [bn] Ro zx))&&(a4 dx mx ml bv 2080 2080 10 [bq,bn] Rp zt))&&((((a4 da pp od cc 32 32 9 [] Rq aa3)&&(a4 dx mx ml bv 2080 2081 10 ag6 Rr zu))&&(a4 cf lh kx cc 32 32 9 [] Rs St))&&(a4 da pp od cc cr 0x8218a2 9 [] Rt zx)))&&((((a4 da pp od cc 32 32 9 [] Ru zz)&&(a4 da pp od cc dj 0x208628a4 9 [] Rw St))&&(a4 dx mx ml bv cn 0x238e39249248618a0 10 [bR,bx,bq,bo,bn] Ke X))&&(a4 dw mv md bL cr 0x8a4924 13 ah3 Rx ad5)))&&((((a4 58902405174 7260938272 51641466902 ej 32 32 11 [] Ry ab2)&&(a4 dw mv md bL 32 33 13 af4 Rz ab2))&&(a4 dw mv md bL 32 34 13 ah2 Sa aa9))&&(a4 dm jk jg bv co 0x8639249618a0 10 [] Jq aa6)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o6:(((((((a4 dm jk jg bv ci tq 10 [bs] Jr aa1)&&(a4 dm jk jg bv 2080 2080 10 [br] Sb aa3))&&(a4 dm jk jg bv 2080 2081 10 ah3 Sc aa2))&&(a4 dm jk jg bv ci tq 10 [63,br,bl,bs] Jp zz))&&((((a4 dm jk jg bv cn 0x249249249218628a0 10 [63,br,bp,bl,bs] Ju X)&&(a4 ie xm vd bv cj 0x8219649228a28e0 9 [] Jv zw))&&(a4 ie xm vd bv cy 0x219649218a28e0 9 [bR] Kw aa2))&&(a4 990101184 939598336 50502848 rj 2080 2081 7 [] Se X)))&&((((a4 rt xn 52614663638 dc 32 32 11 [] Sg aa6)&&(a4 gj wq vi bw cj 0x824924924924921 9 [] Js ac1))&&(a4 gj wq vi bw cj 0x922924924924921 9 [bn] Kr ac8))&&(a4 su 11140145665 18303980762 bz 32 32 10 [] Si zz)))&&((((a4 np 13824492064 51606899996 bz 2080 2080 10 [] Sj zy)&&(a4 cz fz fq cb 32 32 11 [] Sk St))&&(a4 cz fz fq cb 2080 2145 11 [bn] Sl zt))&&(a4 cz fz fq cb 2080 2082 11 [bo,bn] Sm aa0)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o7:(((((((a4 cz fz fq cb 32 32 11 [bs,bo,bn] Sn zy)&&(a4 cz fz fq cb 2080 2210 11 ag9 So zu))&&(a4 cz fz fq cb 32 34 11 ag3 Sp aa2))&&(a4 50164067200 15703482880 34460584320 bw dj 0x218a28e3 8 [] Sq zt))&&((((a4 cz fz fq cb cr 0x8638e3 11 af6 Sr zz)&&(a4 cz fz fq cb 32 33 11 ae9 Ss zw))&&(a4 cz fz fq cb 32 33 11 ae3 Sv aa3))&&(a4 et ya 67292444 ce eo tm 7 [] Sw X)))&&((((a4 rr xl vc cm dz xg 11 [br] Kg X)&&(a4 cs fd ey ca 2080 2210 12 [] Jc aa1))&&(a4 cs fd ey ca ci 0x278e49258e3 12 [br] Jd aa2))&&(a4 cs fd ey ca 2080 2146 12 ag2 Je zw)))&&((((a4 cs fd ey ca 2080 2147 12 [bR,br,bl] Jf zv)&&(a4 cs fd ey ca 32 34 12 ae0 Jg zx))&&(a4 cs fd ey ca 32 35 12 ag1 Jh aa0))&&(a4 cs fd ey ca 32 34 12 af3 Ji zy)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma N6:((((a4 cs fd ey ca cp iu 12 ae8 Jn zu)&&(a4 cs fd ey ca cp it 12 ae5 Kq St))&&(a4 cs fd ey ca cp it 12 ae2 Kz zt))&&((a4 cs fd ey ca cp iu 12 ad9 Lg aa3)&&(a4 988524218 952705568 35818650 ej 2080 2080 9 [] Jj X)))=true:=by decide +kernel
def s0:=d7 zu (N (I (I j0))) Z (I (I o8))
abbrev an4:=I (I a5)
def s1:=Y (N (I an4)) s0
def i3:=Y (O (I an4)) s1
def K6:=Y (N (G an4)) i3
def K7:=Y (O (G an4)) K6
def Gs:=d7 zx (O (I (I j0))) Z (G (I o8))
def x8:=Y (N (H an4)) Gs
def K8:=Y (O (H an4)) x8
def aD:=Y (N (F an4)) K8
def S1:=Y (O (F an4)) aD
abbrev aj8:=G (I a5)
def q2s:=Y (N (I aj8)) S1
def Z8:=Y (O (I aj8)) K6
def Gb:=Y (N (G aj8)) Z8
def iS:=Y (O (G aj8)) S1
def iT:=Y (N (H aj8)) iS
def q2t:=c6 ac5 [] (b9 (I (I b8)) (I (I (I e8)))) (E (a3 (O (H aj8)) K7) (E (a3 (N (F aj8)) q2s) (E (a3 (O (H aj8)) Gb) (E (a3 (N (F aj8)) iT) Z)))) (H (I o8))
def R4:=d7 ac6 (N (G (I j0))) Z (F (I o8))
def Gc:=Y (O (F aj8)) R4
abbrev an5:=H (I a5)
def Gd:=Y (N (I an5)) Gc
def Z9:=Y (O (I an5)) Gd
def q2u:=Y (N (G an5)) Z9
def q2v:=c6 ad0 [bn] (b9 (I (I b8)) (G (I (I e8)))) (E q2u Z) (I (G o8))
def q2w:=Y (O (G an5)) R4
def q2x:=c6 ab5 ag8 (b9 (I (I b8)) (H (I (I e8)))) (E q2w Z) (G (G o8))
def Ge:=Y (N (H an5)) S1
def Gf:=Y (O (H an5)) Ge
def Gg:=Y (N (F an5)) Gf
def F9:=Y (O (F an5)) Gg
abbrev aj0:=F (I a5)
def Cl:=Y (N (I aj0)) aD
def E3:=Y (O (I aj0)) Gs
def Cm:=Y (N (G aj0)) E3
def Tj:=d7 zu (O (G (I j0))) Z (H (G o8))
def Co:=Y (O (G aj0)) Tj
abbrev al3:=O (H aj0)
def kO:=c6 ac9 [bx,bt,bn] (b9 (I (I b8)) (F (I (I e8)))) (E (a3 (N (H aj0)) K7) (E (a3 (N (H aj0)) Gb) (E (a3 (N (H aj0)) F9) (E (a3 al3 Cl) (E (a3 al3 Cm) (E (a3 al3 Co) Z)))))) (F (G o8))
def kP:=c6 zv [bx,bo,bt,bn] (b9 (I (I b8)) (I (G (I e8)))) (E K7 (E Gb (E F9 Z))) (I (H o8))
def q2y:=d6 bo (N (F aj0)) kO (d5 (O (F aj0)) kP)
abbrev aj6:=I (G a5)
def q2z:=d6 bx (N (I aj6)) q2x (d5 (O (I aj6)) q2y)
def q2A:=d6 bt (N (G aj6)) q2v (d5 (O (G aj6)) q2z)
def q2B:=d6 bn (N (H aj6)) q2t (d5 (O (H aj6)) q2A)
def G0:=j4 q2B
def Aa:=Y (N (F aj6)) G0
def R5:=Y (O (F aj6)) Aa
abbrev an6:=G (G a5)
def Ab:=Y (N (I an6)) Gg
def q2C:=Y (O (I an6)) Ab
def R6:=Y (N (G an6)) s0
def Zj:=Y (O (G an6)) R6
def C9:=Y (N (H an6)) Zj
def Gh:=Y (O (H an6)) C9
def q2D:=Y (N (F an6)) Z9
def q2E:=Y (O (F an6)) R4
abbrev an7:=H (G a5)
def v4:=Y (N (I an7)) x8
def K3:=Y (O (I an7)) v4
def q2F:=Y (N (G an7)) K3
def R7:=d7 zt (N (H (I j0))) Z (G (H o8))
def R8:=Y (O (G an7)) R7
def R9:=Y (N (H an7)) R8
def G1:=Y (O (H an7)) R9
def D1:=Y (N (F an7)) G1
def Ad:=Y (O (F an7)) D1
def Zq:=d7 aa1 (O (H (I j0))) (E Ad Z) (H (H o8))
abbrev aj9:=F (G a5)
def K5:=Y (N (I aj9)) Zq
def Wl:=Y (O (I aj9)) K5
def iU:=Y (N (G aj9)) Wl
def Zk:=d7 ab7 (N (F (I j0))) (E (a3 (O (G aj9)) R5) (E (a3 (N (H aj9)) q2C) (E (a3 (O (G aj9)) Gh) (E q2D (E q2E (E (a3 (N (H aj9)) q2F) (E (a3 (N (H aj9)) iU) Z))))))) (F (H o8))
def Gi:=Y (O (H aj9)) Zk
def Zl:=Y (N (F aj9)) Gi
lemma q2G:e3 c5 ad0 14 ad0:=h8 g7 h9 (O (F aj9)) Zl
abbrev an8:=I (H a5)
def Gj:=Y (N (I an8)) Z9
def Zm:=Y (O (I an8)) i3
def Ac:=d7 zy (O (F (I j0))) Z (I (F o8))
def q2H:=Y (N (G an8)) Ac
def K4:=Y (O (G an8)) q2H
def D0:=Y (N (H an8)) K4
def w9:=Y (O (H an8)) D0
def A0:=Y (N (F an8)) w9
def Zn:=Y (O (F an8)) A0
abbrev al8:=G (H a5)
def Zo:=Y (N (I al8)) Zn
def Gk:=m0 (N (I (G j0))) Z (G (F o8))
def Zp:=b4 (O (I al8)) Gk
def Gl:=d7 aa5 (O (I (G j0))) (E (a3 (N (G al8)) Zm) (E (a3 (O (G al8)) Zo) (E (V 3966 Zp) Z))) (H (F o8))
def q2I:=Y (N (H al8)) Gl
def q2J:=Y (O (H al8)) K5
def Zr:=Y (N (F al8)) A0
def q2K:=Y (O (F al8)) x8
abbrev ak0:=H (H a5)
def D2:=b4 (N (I ak0)) Gk
def Zs:=b4 (O (I ak0)) D2
set_option maxHeartbeats 0 in
lemma q2r:a4 cu my mm bw cx 0x925962862 10 [] Zf aa7=true:=by decide +kernel
abbrev al4:=G (I b8)
def Ae:=d7 aa7 (b9 (N al4) (G (G (I e8)))) (E Gj (E q2I (E (a3 (N (G ak0)) q2J) (E (a3 (N (G ak0)) Zr) (E (a3 (N (G ak0)) q2K) (E (V 3965 Zs) Z)))))) q2r
def Zt:=Y (O (G ak0)) Ae
lemma q2L:e3 c5 ad6 14 ad6:=h8 g7 h9 (N (H ak0)) Zt
def Zu:=Y (O (H ak0)) D0
def Af:=Y (N (F ak0)) Zn
def Gm:=Y (O (F ak0)) Af
abbrev aj2:=F (H a5)
def G2:=Y (N (I aj2)) w9
def S0:=Y (O (I aj2)) G2
def Ag:=Y (N (G aj2)) S0
abbrev an2:=N (H aj2)
def Zv:=d7 aa4 (N (G (G j0))) (E (a3 (O (G aj2)) Gm) (E (a3 an2 Ag) Z)) (F (F o8))
def Gn:=Y (O (H aj2)) Ad
def Go:=d7 zu (O (G (G j0))) Z (I (I o9))
def Zw:=Y (N (F aj2)) Go
def Gp:=d7 zz (N (H (G j0))) Z (G (I o9))
def Zx:=Y (O (F aj2)) Gp
def Zy:=Y (N (I (I (F a5)))) Zx
def Gq:=d7 aa4 (O (H (G j0))) (E Zv (E (a3 an2 Gn) (E (a3 (O (G aj2)) Gm) (E (a3 an2 Zy) Z)))) (H (I o9))
def q2M:=Y (O (I (I (F a5)))) Gq
def Zz:=Y (N (G (I (F a5)))) K4
def aA:=Y (O (G (I (F a5)))) Ag
abbrev ai2:=H (I (F a5))
def aB:=d7 ab0 (N (F (G j0))) (E (a3 (N ai2) Ac) (E (a3 (O ai2) Zz) (E (a3 (O ai2) aA) Z))) (F (I o9))
def aC:=Y (N (F (I (F a5)))) aB
def Sz:=d7 zu (O (F (G j0))) Z (I (G o9))
def nH:=Y (O (F (I (F a5)))) Sz
def nI:=d7 aa4 (N (I (H j0))) Z (G (G o9))
def nJ:=Y (N (I (G (F a5)))) Ad
def Ca:=d7 aa4 (O (I (H j0))) (E (a3 an2 Zy) (E (a3 an2 Zx) (E nI (E (a3 an2 nJ) Z)))) (H (G o9))
def nK:=Y (O (I (G (F a5)))) Ca
abbrev ah8:=N (G (G (F a5)))
def Ta:=d7 ab6 (N (G (H j0))) (E (a3 ah8 Zu) (E (a3 ah8 w9) (E q2M (E aC (E nK Z))))) (F (G o9))
def V0:=Y (O (G (G (F a5)))) Ta
def Cb:=Y (N (H (G (F a5)))) V0
lemma nL:e3 c5 ab3 14 ab3:=h8 g7 h9 (O (H (G (F a5)))) Cb
def nM:=c6 ad6 [] (b9 (O al4) (H (G (I e8)))) (E Zt Z) (I (H o9))
def nN:=c6 ab4 [63] (b9 (O al4) (F (G (I e8)))) (E Gi Z) (G (H o9))
def N9:=d7 zv (O (G (H j0))) Z (H (H o9))
def H7:=Y (N (F (G (F a5)))) N9
def H8:=Y (O (F (G (F a5)))) Zw
abbrev an9:=H (F a5)
def x4:=Y (N (I an9)) H7
def Cc:=d7 zw (N (H (H j0))) (E D1 (E G1 (E H7 (E w9 (E H8 (E x4 (E D0 Z))))))) (F (H o9))
def O0:=Y (O (I an9)) Cc
def O1:=Y (N (G an9)) D1
def Cd:=Y (O (G an9)) O1
def Tb:=Y (N (H an9)) R7
def Tc:=Y (O (H an9)) A0
def H9:=Y (N (F an9)) A0
def Td:=Y (O (F an9)) H9
abbrev ao0:=F (F a5)
def z3:=Y (N (I ao0)) A0
def Te:=Y (O (I ao0)) z3
def nO:=Y (N (G ao0)) z3
def X1:=d7 zt (O (H (H j0))) Z (I (F o9))
def Ci:=d7 zu (N (F (H j0))) Z (G (F o9))
def B8:=Y (O (G ao0)) Ci
def X2:=Y (N (H ao0)) B8
def Vc:=Y (O (H ao0)) B8
lemma mD:a4 fu 11417420288 34395392128 cg cy 0x238e28e38e3861 8 [] Ma zt=true:=by decide +kernel
def V1:=d7 zt (O (F (H j0))) (E Cd (E Tb (E Tc (E Td (E Te (E nO (E X1 (E X2 (E Vc Z))))))))) mD
def V2:=Y (N (F ao0)) V1
def Ce:=Y (O (F ao0)) V2
abbrev ao1:=I (I b3)
def Cf:=Y (N (I ao1)) Ce
def Cg:=Y (O (I ao1)) Cf
def V3:=m0 (N (I (F j0))) Z (H (F o9))
def Ch:=b4 (N (G ao1)) V3
def V4:=b4 (O (G ao1)) Ch
def Tf:=b4 (N (H ao1)) V4
def Tg:=b4 (O (H ao1)) Tf
def nP:=b4 (N (F ao1)) Tg
def nQ:=b4 (O (F ao1)) nP
abbrev ao2:=G (I b3)
def Th:=b4 (N (I ao2)) nQ
def V5:=Y (O (I ao2)) E3
def Ti:=Y (N (G ao2)) V5
def Tk:=Y (O (G ao2)) Tj
def Tl:=Y (N (H ao2)) K8
def V6:=Y (O (H ao2)) A0
def B9:=Y (N (F ao2)) Ge
def nR:=Y (O (F ao2)) B9
abbrev ao3:=H (I b3)
def V7:=Y (N (I ao3)) E3
def Tm:=Y (O (I ao3)) V7
def V8:=b4 (N (G ao3)) D2
def E4:=b4 (O (G ao3)) V8
def w5:=b4 (N (H ao3)) E4
def q8:=b4 (O (H ao3)) w5
def I0:=b4 (N (F ao3)) q8
def C0:=b4 (O (F ao3)) I0
abbrev aj5:=F (I b3)
def Cj:=b4 (N (I aj5)) C0
def V9:=b4 (O (I aj5)) Cj
def W0:=d7 zy (O (I (F j0))) (E nR (E Tm (E (V 3071 V9) (E (V 3071 Cj) Z)))) (F (F o9))
def O2:=Y (N (G aj5)) W0
def R0:=Y (O (G aj5)) G2
abbrev ai0:=N (H (F (I b3)))
def jU:=c6 ac0 [] (N (G (F j0))) (E (V 3567 Th) (E (a3 ai0 Ti) (E (a3 ai0 Tk) (E (a3 ai0 Tl) (E (a3 ai0 B8) (E (a3 ai0 V6) (E (a3 ai0 O2) (E (a3 ai0 R8) (E (a3 (O (H aj5)) G2) (E (a3 (O (H aj5)) R0) Z)))))))))) (I (I p0))
set_option maxHeartbeats 0 in
lemma fY:a4 nr wt vg eh co 0x8a1924924924 9 [bp] Kb zt=true:=by decide +kernel
def jV:=c6 zt [bp] (O (G (F j0))) (E (V 3583 Th) (E Ti (E Tk (E Tl (E B8 (E V6 (E O2 (E R8 Z)))))))) fY
def jW:=d6 bp (N (F aj5)) jU (d5 (O (F aj5)) jV)
def Tn:=j4 jW
abbrev ao4:=I (G b3)
def Ck:=Y (N (I ao4)) Tn
def To:=Y (O (I ao4)) K8
def Tp:=Y (N (G ao4)) E3
def Cn:=Y (O (G ao4)) A0
def w6:=b4 (N (H ao4)) Cj
def By:=b4 (O (H ao4)) w5
def Q2:=Y (N (F ao4)) X1
def Fc:=Y (O (F ao4)) Q2
abbrev ao5:=G (G b3)
def Fd:=Y (N (I ao5)) Fc
def Xn:=d7 St (b9 (H (I b8)) (I (H (I e8)))) (E Q2 (E Fc (E Fd Z))) (G (I p0))
def Yv:=Y (O (I ao5)) Xn
def jO:=c6 ac0 [] (N (H (F j0))) (E (a3 ai0 R7) (E (a3 ai0 K5) (E (a3 ai0 Cl) (E (a3 ai0 Cm) (E (a3 ai0 H9) (E (a3 ai0 To) (E (a3 ai0 Tp) (E (a3 ai0 Cn) (E (a3 ai0 Co) (E (a3 ai0 B8) (E (V 3567 w6) (E (V 3567 By) (E (a3 (O (H aj5)) Yv) Z))))))))))))) (H (I p0))
set_option maxHeartbeats 0 in
lemma fX:a4 ga xz 16948312 bw ch 0x8e3924924924924862 9 [bp] Jy zt=true:=by decide +kernel
def jP:=c6 zt [bp] (O (H (F j0))) (E R7 (E K5 (E Cl (E Cm (E H9 (E To (E Tp (E Cn (E Co (E B8 (E (V 3583 w6) (E (V 3583 By) Z)))))))))))) fX
def jQ:=d6 bp (N (F aj5)) jO (d5 (O (F aj5)) jP)
def Cp:=j4 jQ
def Tq:=Y (N (G ao5)) Cp
def Cq:=Y (O (G ao5)) Tq
def Tr:=Y (N (H ao5)) Cq
def nS:=Y (O (H ao5)) s0
def Ts:=Y (N (F ao5)) R6
def nT:=Y (O (F ao5)) Ts
abbrev ao6:=H (G b3)
def nU:=Y (N (I ao6)) V7
def Tt:=Y (O (I ao6)) V7
def nV:=Y (N (G ao6)) x8
def W1:=d7 zu (N (F (F j0))) (E nS (E nT (E nU (E Tt (E nV (E x8 Z)))))) (F (I p0))
def nW:=Y (O (G ao6)) W1
def Cr:=Y (N (H ao6)) G0
def W2:=Y (O (H ao6)) Cr
def Cs:=Y (N (F ao6)) W2
def Tu:=Y (O (F ao6)) Cs
abbrev ak1:=N (F (I b8))
def nX:=c6 aa3 [] (b9 ak1 (G (H (I e8)))) (E nW (E Tu Z)) (I (G p0))
abbrev ao7:=F (G b3)
def Ct:=Y (N (I ao7)) G0
def Tv:=Y (O (I ao7)) Ct
def nY:=c6 aa2 [63] (b9 ak1 (H (H (I e8)))) (E Ct (E Tv Z)) (G (G p0))
def nZ:=Y (N (G ao7)) C9
def C1:=b4 (O (G ao7)) w5
def C2:=b4 (N (H ao7)) D2
def Tw:=Y (O (H ao7)) z3
def Tx:=Y (N (F ao7)) R9
def Ty:=Y (O (F ao7)) Tx
abbrev ao8:=I (H b3)
def I1:=Y (N (I ao8)) W1
def oA:=d7 zx (O (F (F j0))) (E nZ (E (V 3967 C1) (E (V 3967 D2) (E (V 3967 C2) (E Tw (E Ty (E I1 Z))))))) (H (G p0))
def oB:=Y (O (I ao8)) oA
def oC:=v0 [] (a3 (N (G al8)) oB)
def oD:=c6 aa7 [63] (b9 (N al4) (F (H (I e8)))) (E Gj Z) (F (G p0))
def oE:=Y (N (G ao8)) Gq
def oF:=c6 ad3 ag5 (b9 (N al4) (I (F (I e8)))) (E oE Z) (I (H p0))
def oG:=Y (O (G ao8)) Gq
def oH:=c6 ad4 ah4 (b9 (N al4) (G (F (I e8)))) (E oG Z) (G (H p0))
def Tz:=b4 (N (H ao8)) C0
def Ua:=m0 (N (I (I j1))) Z (H (H p0))
def Ub:=b4 (O (H ao8)) Ua
def O3:=b4 (N (F ao8)) Ub
def Uc:=b4 (O (F ao8)) O3
abbrev ao9:=G (H b3)
def I2:=b4 (N (I ao9)) Uc
def I3:=b4 (O (I ao9)) I2
def W3:=b4 (N (G ao9)) I3
def E5:=b4 (O (G ao9)) W3
def Cu:=b4 (N (H ao9)) E5
def oI:=Y (O (H ao9)) Go
def C3:=b4 (N (F ao9)) E5
def v2:=b4 (O (F ao9)) C3
abbrev ap0:=H (H b3)
def Cv:=b4 (N (I ap0)) v2
def O4:=b4 (O (I ap0)) I0
def x5:=b4 (N (G ap0)) E5
def Ud:=b4 (O (G ap0)) x5
def W4:=m0 (O (I (I j1))) (E Cv (E O4 (E Ud (E D2 Z)))) (F (H p0))
def x6:=b4 (N (H ap0)) W4
def I4:=b4 (O (H ap0)) x6
def z4:=b4 (N (F ap0)) I4
def Ue:=Y (O (F ap0)) G1
abbrev al9:=F (H b3)
def oJ:=Y (N (I al9)) Ue
def oK:=c6 zx [63,4032,br,bl] (b9 (N al4) (H (F (I e8)))) (E (V 3967 Tz) (E (V 3967 Zs) (E (V 3967 Cu) (E oI (E (V 3967 z4) (E Zr (E oJ Z))))))) (I (F p0))
def oL:=d6 bl (O (I al9)) oH (d5 (N (G al9)) oK)
def oM:=d6 br (O (G al9)) oF (d5 (N (H al9)) oL)
def oN:=d6 4032 (O (H al9)) oD (d5 (N (F al9)) oM)
abbrev ak2:=I (F b3)
def oO:=d6 63 (O (F al9)) oC (d5 (N (I ak2)) oN)
def O5:=j4 oO
def O6:=Y (O (I ak2)) O5
def Uf:=Y (N (G ak2)) K7
def E6:=b4 (O (G ak2)) z4
def O7:=b4 (N (H ak2)) E6
def Cw:=b4 (O (H ak2)) O7
def Ug:=m0 (b9 (O (F (I b8))) (F (F (I e8)))) Z (G (F p0))
def O8:=m0 (N (G (I j1))) (E O3 (E Ug Z)) (H (F p0))
def O9:=b4 (N (F ak2)) O8
def Cx:=b4 (O (F ak2)) O9
abbrev ap1:=G (F b3)
def W5:=b4 (N (I ap1)) Cx
def Uh:=d7 zy (O (G (I j1))) (E (V 3071 Cw) (E (V 3071 W5) (E (V 3071 Cx) Z))) (F (F p0))
def Ui:=Y (O (I ap1)) Uh
def z5:=b4 (N (G ap1)) I0
def x7:=b4 (O (G ap1)) E4
def E7:=b4 (N (H ap1)) x7
def Cy:=b4 (O (H ap1)) O8
def E8:=b4 (N (F ap1)) Cy
def P0:=b4 (O (F ap1)) E8
def Cz:=m0 (N (H (I j1))) Z (I (I p3))
abbrev ap2:=H (F b3)
def C4:=b4 (N (I ap2)) Cz
def P1:=b4 (O (I ap2)) C4
def Uj:=b4 (N (G ap2)) Cz
def Uk:=b4 (O (G ap2)) Uj
def I5:=b4 (N (H ap2)) Uk
def jX:=c6 zt [] (b9 (I (G b8)) (I (I (G e8)))) (E (V 3583 z5) (E (V 3583 E7) (E (V 3583 x7) (E (V 3583 P0) (E K5 (E (V 3583 C4) (E (V 3583 P1) (E (V 3583 I5) Z)))))))) (G (I p3))
def vJ:=Y (O (H ap2)) O1
def vK:=d7 aa2 (O (H (I j1))) (E vJ Z) (H (I p3))
def Xe:=Y (N (F ap2)) vK
def lB:=c6 aa3 [bo] (b9 (I (G b8)) (G (I (G e8)))) (E (V 4094 z5) (E (V 4094 E7) (E (V 4094 x7) (E Xe (E (V 4094 E8) (E (V 4094 C4) (E (V 4094 P1) (E (V 4094 I5) Z)))))))) (F (I p3))
def P9:=Y (O (F ap2)) W1
abbrev ai5:=F (F b3)
def Dw:=Y (N (I ai5)) P9
def lN:=c6 zw [63,bo] (b9 (I (G b8)) (H (I (G e8)))) (E (V 4091 z5) (E (V 4091 E7) (E (V 4091 x7) (E (V 4091 P0) (E (V 4091 E8) (E (V 4091 C4) (E (V 4091 P1) (E (V 4091 I5) (E Dw Z))))))))) (I (G p3))
def Xk:=Y (O (I ai5)) N9
def Yw:=Y (N (G ai5)) F9
def lV:=c6 zv [63,bR,bo] (b9 (I (G b8)) (F (I (G e8)))) (E (V 4093 z5) (E (V 4093 E7) (E (V 4093 x7) (E (V 4093 P0) (E (V 4093 E8) (E (V 4093 C4) (E (V 4093 P1) (E (V 4093 I5) (E Ab (E Xk (E Yw Z))))))))))) (G (G p3))
def lW:=c6 X [63,4032,bR,bo] (b9 (I (G b8)) (I (G (G e8)))) (E (b5 z5) (E (b5 E7) (E (b5 x7) (E (b5 P0) (E (b5 E8) (E (b5 C4) (E (b5 P1) (E (b5 I5) Z)))))))) (H (G p3))
def lO:=d6 4032 (O (G ai5)) lV (d5 (N (H ai5)) lW)
abbrev at1:=O (H ai5)
def lC:=d6 bR at1 lN (d5 (N (F ai5)) lO)
abbrev aj3:=I (I a8)
abbrev at2:=O (F ai5)
def jY:=d6 63 at2 lB (d5 (N (I aj3)) lC)
abbrev at3:=O (I aj3)
def jZ:=d6 bo at3 jX (d5 (N (G aj3)) jY)
def Da:=r6 (j4 jZ)
def E9:=b4 (O (G aj3)) Da
def Db:=b4 (N (H aj3)) E9
def z6:=b4 (O (H aj3)) Db
def I6:=b4 (N (F aj3)) z6
def I7:=Y (O (F aj3)) Ab
abbrev ap3:=G (I a8)
def I8:=Y (N (I ap3)) v4
def oP:=c6 zw af8 (b9 ak1 (G (G (G e8)))) (E O6 (E Uf (E Ui (E (V 4091 I6) (E I7 (E I8 Z)))))) (F (G p3))
def oQ:=Y (O (I ap3)) O6
def oR:=Y (N (G ap3)) Uh
def W6:=b4 (O (G ap3)) z6
def Dc:=b4 (N (H ap3)) W6
def Ul:=Y (O (H ap3)) Gf
def oS:=c6 zz af9 (b9 ak1 (H (G (G e8)))) (E oQ (E i3 (E oR (E (V 4079 I6) (E (V 4079 Dc) (E Ul Z)))))) (I (H p3))
def W7:=Y (N (F ap3)) W1
def Um:=Y (O (F ap3)) W7
def oT:=c6 St ad8 (b9 ak1 (F (G (G e8)))) (E Um Z) (G (H p3))
def oU:=c6 aa0 ag4 (b9 ak1 (I (H (G e8)))) (E R5 Z) (H (H p3))
abbrev ap4:=H (I a8)
def Dd:=Y (N (I ap4)) I1
def oV:=c6 zx af7 (b9 ak1 (G (H (G e8)))) (E Dd Z) (F (H p3))
def Un:=Y (O (I ap4)) W2
def oW:=c6 zu af1 (b9 ak1 (H (H (G e8)))) (E Un Z) (I (F p3))
def W8:=b4 (N (G ap4)) w6
def F0:=b4 (O (G ap4)) W8
def oX:=b4 (N (H ap4)) V9
def I9:=b4 (O (H ap4)) O3
def C5:=b4 (N (F ap4)) Cw
def De:=b4 (O (F ap4)) q8
abbrev ai3:=F (I a8)
def J0:=b4 (N (I ai3)) w5
set_option maxHeartbeats 0 in
lemma mE:a4 ct gw ij bz xv xu 10 [63,bR,bp,bl,bx,bq,bs,bn] Mt X=true:=by decide +kernel
def oY:=c6 X [63,bR,bp,bl,bx,bq,bs,bn] (b9 ak1 (F (H (G e8)))) (E (b5 I4) (E (b5 F0) (E (b5 oX) (E (b5 O4) (E (b5 I9) (E (b5 C5) (E (b5 z5) (E (b5 Cw) (E (b5 De) (E (b5 J0) (E (b5 q8) (E (b5 w5) (E (b5 W3) (E (b5 Dc) (E (b5 I6) Z))))))))))))))) mE
def oZ:=d6 bx (O (I ai3)) oW (d5 (N (G ai3)) oY)
def pA:=d6 bq (O (G ai3)) oV (d5 (N (H ai3)) oZ)
abbrev at4:=O (H ai3)
def pB:=d6 bs at4 oU (d5 (N (F ai3)) pA)
abbrev ai6:=I (G a8)
abbrev at5:=O (F ai3)
def pC:=d6 bn at5 oT (d5 (N (I ai6)) pB)
abbrev at6:=O (I ai6)
def pD:=d6 bp at6 oS (d5 (N (G ai6)) pC)
def pE:=d6 bR at1 oP (d5 (O (G ai6)) pD)
abbrev at7:=N (H ai6)
def pF:=d6 bl at7 nY (d5 (O (H ai6)) pE)
def pG:=d6 63 at2 nX (d5 (N (I ak2)) pF)
def F1:=r6 (j4 pG)
def pH:=d7 aa4 (N (F (I j1))) (E Zv Z) (G (F p3))
def pI:=Y (N (F ai6)) pH
def pJ:=d7 zx (O (F (I j1))) (E Ty Z) (H (F p3))
def pK:=Y (O (F ai6)) pJ
def Uo:=Y (N (I (G (G a8)))) H7
def W9:=Y (O (I (G (G a8)))) Uo
def Df:=Y (N (G (G (G a8)))) W9
def X0:=Y (O (G (G (G a8)))) Df
def pL:=d7 zt (b9 (O (F (I b8))) (I (F (G e8)))) (E z3 Z) (F (F p3))
def pM:=Y (N (H (G (G a8)))) pL
def Up:=d7 zx (N (I (G j1))) (E (V 3967 C0) Z) (I (I p4))
def Uq:=Y (O (H (G (G a8)))) Up
def pN:=Y (N (F (G (G a8)))) X1
def pO:=d7 zt (O (I (G j1))) (E pN Z) (G (I p4))
abbrev ai4:=O (F (G (G a8)))
abbrev ak7:=H (G a8)
def pP:=c6 ac7 af8 (b9 (O al4) (G (F (G e8)))) (E (a3 ai4 O0) (E (a3 (N (I ak7)) Cg) (E (a3 ai4 Ck) (E (a3 ai4 Tr) (E (V 3055 F1) (E pI (E (a3 ai4 pK) (E (a3 ai4 X0) (E (a3 ai4 Df) (E (a3 (N (I ak7)) pM) (E (a3 (N (I ak7)) Uq) (E (a3 ai4 B9) Z)))))))))))) (H (I p4))
def pQ:=d7 ab3 (N (G (G j1))) (E Cb Z) (F (I p4))
def pR:=c6 ab3 [63,bp,bl] (b9 (O al4) (H (F (G e8)))) (E pQ Z) (I (G p4))
def Ur:=Y (O (I ak7)) Cq
def Dg:=Y (N (G ak7)) D1
def Us:=Y (O (G ak7)) W0
def pS:=Y (N (H ak7)) V7
def Dh:=Y (O (H ak7)) Ac
def pT:=Y (N (F ak7)) H7
def pU:=Y (O (F ak7)) B9
abbrev am7:=F (G a8)
def Di:=Y (N (I am7)) B9
def pV:=Y (O (I am7)) S1
def pW:=Y (N (G am7)) B9
def pX:=Y (O (G am7)) B9
def pY:=d7 zy (O (G (G j1))) (E pX Z) (G (G p4))
def P2:=b4 (N (H am7)) W5
set_option maxHeartbeats 0 in
lemma mF:a4 eu pj oc de gc tv 12 ad8 Nd zy=true:=by decide +kernel
def pZ:=c6 zy ad8 (b9 (O al4) (F (F (G e8)))) (E O0 (E Ck (E Ur (E (V 3071 F1) (E Dg (E (V 3071 C5) (E Us (E pS (E Dh (E pT (E B9 (E pU (E Di (E pV (E pW (E pY (E (V 3071 De) (E (V 3071 W8) (E (V 3071 F0) (E (V 3071 W3) (E (V 3071 P2) Z))))))))))))))))))))) mF
def qA:=d6 bR (O (H am7)) pR (d5 (N (F am7)) pZ)
abbrev ap5:=I (H a8)
def qB:=d6 bp (O (F am7)) pP (d5 (N (I ap5)) qA)
def qC:=d6 bl (O (I ap5)) nN (d5 (O (H ai6)) qB)
def qD:=d6 63 (N (G ap5)) nM (d5 (N (I ak2)) qC)
def Ut:=j4 qD
lemma qE:e3 c5 ac7 14 ac7:=h8 g7 h9 (O (G ap5)) (a3 ai4 Ut)
def Uu:=d7 ab0 (N (H (G j1))) (E aB Z) (H (G p4))
def Uv:=Y (N (H ap5)) Cc
def qF:=Y (O (H ap5)) Gn
def Dj:=Y (N (F ap5)) W0
def qG:=Y (O (F ap5)) Dj
abbrev ap6:=G (H a8)
def qH:=Y (N (I ap6)) qG
def qI:=Y (O (I ap6)) qH
def F2:=Y (N (G ap6)) qI
def Dk:=Y (O (G ap6)) F2
def qJ:=Y (N (H ap6)) Ac
def Uw:=Y (O (H ap6)) F9
def qK:=Y (N (F ap6)) F9
def qL:=Y (O (F ap6)) Gf
abbrev ap7:=H (H a8)
def qM:=Y (N (I ap7)) F9
def Ux:=b4 (O (I ap7)) I5
def iK:=Y (N (G ap7)) Gp
set_option maxHeartbeats 0 in
lemma mG:a4 ow 11144790529 18306303194 bz dz xe 11 [] Nf ab0=true:=by decide +kernel
def qN:=d7 ab0 (O (H (G j1))) (E Uu (E (a3 (O ai2) Uv) (E (a3 (O ai2) qF) (E (a3 (O ai2) Ad) (E (a3 (O ai2) Dk) (E (a3 (O ai2) aA) (E (a3 (N ai2) qJ) (E (a3 (O ai2) Uw) (E (a3 (O ai2) Zz) (E (a3 (O ai2) qK) (E (a3 (N ai2) Tm) (E (a3 (O ai2) qL) (E (a3 (O ai2) qM) (E (V 3063 V9) (E (V 3063 Ux) (E (a3 (N ai2) W0) (E (a3 (N ai2) iK) Z))))))))))))))))) mG
lemma qO:e3 c5 ab0 14 ab0:=h8 g7 h9 (O (G ap7)) qN
lemma qP:e3 c5 ab4 14 ab4:=h8 g7 h9 (N (H ap7)) Gi
lemma qQ:e3 c5 zy 14 zy:=h8 g7 h9 (O (H ap7)) Ut
def Uy:=Y (N (F ap7)) V2
def qR:=Y (O (F ap7)) H9
abbrev ap8:=F (H a8)
def Uz:=Y (N (I ap8)) B8
def Va:=Y (O (I ap8)) Go
def Vb:=Y (N (G ap8)) z3
def qS:=Y (O (G ap8)) Ci
def P3:=Y (N (H ap8)) K7
def Dl:=Y (O (H ap8)) P3
def Vd:=Y (N (F ap8)) O1
def X3:=Y (O (F ap8)) R6
abbrev ap9:=I (F a8)
def qT:=Y (N (I ap9)) Tw
def Ve:=d7 zx (N (F (G j1))) (E C9 (E Zo (E qT Z))) (F (G p4))
def Vf:=Y (O (I ap9)) Ve
def Vg:=d7 zt (O (F (G j1))) (E Vd (E P3 (E Dl (E O1 (E Cd (E X3 Z)))))) (I (H p4))
def qU:=Y (N (G ap9)) R9
def qV:=Y (O (G ap9)) Ve
def qW:=d7 zt (N (I (H j1))) (E X3 (E Uz (E X2 (E R9 (E (V 3583 E6) (E qU (E qV (E (V 3583 Uk) Z)))))))) (G (H p4))
def qX:=Y (N (H ap9)) S1
def Vh:=b4 (O (H ap9)) O3
def Dm:=d7 zt (O (I (H j1))) (E V1 (E X3 (E qX (E z3 (E (V 3583 Vh) Z))))) (H (H p4))
def iM:=b4 (N (F ap9)) C4
set_option maxHeartbeats 0 in
lemma mH:a4 fo po 51575426176 bv rp ro 11 [] Nk zt=true:=by decide +kernel
def J1:=d7 zt (N (G (H j1))) (E H9 (E V2 (E Uy (E Te (E qR (E Uz (E A0 (E Va (E Vb (E qS (E X2 (E Vc (E Tc (E P3 (E Dl (E Vd (E X3 (E O1 (E Cd (E Vf (E Vg (E qW (E Dm (E (V 3583 iM) (E z3 Z))))))))))))))))))))))))) mH
lemma qY:e3 c5 ac9 14 ac9:=h8 g7 h9 (O (F ap9)) (a3 al3 J1)
abbrev ak3:=G (F a8)
def qZ:=Y (N (I ak3)) V5
def Vi:=d7 aa8 (O (G (H j1))) (E (a3 (O (I ak3)) qZ) Z) (F (H p4))
def Vj:=Y (N (G ak3)) Vi
def rA:=Y (O (G ak3)) Vj
def rB:=Y (N (H ak3)) Gc
def rC:=d7 zw (N (H (H j1))) Z (I (F p4))
def Vk:=Y (O (H ak3)) Af
def rD:=d7 ab1 (O (H (H j1))) (E (a3 (N (F ak3)) Zu) (E (a3 (N (F ak3)) rC) (E (a3 (O (F ak3)) Vk) Z))) (G (F p4))
abbrev aq0:=H (F a8)
def Dn:=Y (N (I aq0)) rD
def rE:=d7 aa5 (N (F (H j1))) (E Dn Z) (H (F p4))
def rF:=Y (O (I aq0)) rE
def rG:=d7 aa5 (O (F (H j1))) (E Dn Z) (F (F p4))
def rH:=Y (N (G aq0)) rG
def rI:=d7 ab4 (N (I (F j1))) (E rA (E rB (E rF (E rH (E (a3 (O (G aq0)) X0) Z))))) (I (I p5))
def Vl:=Y (N (H aq0)) rI
def rJ:=Y (O (H aq0)) Vl
lemma rK:e3 c5 ad7 14 ad7:=h8 g7 h9 (N (F aq0)) rJ
abbrev aq1:=F (F a8)
lemma rL:e3 c5 ab9 14 ab9:=h8 g7 h9 (O (F aq0)) (a3 (N (I aq1)) J1)
def Vm:=d7 zt (O (I (F j1))) (E J1 Z) (G (I p5))
lemma rM:e3 c5 ac0 14 ac0:=h8 g7 h9 (O (I aq1)) (a3 ai0 Vm)
lemma rN:e3 c5 ac3 14 ac3:=h8 g7 h9 (N (G aq1)) (a3 (O (G aq1)) J1)
lemma rO:e3 c5 ad1 14 ad1:=h8 g7 h9 (N (H aq1)) (a3 (O (H aq1)) J1)
lemma rP:e3 c5 zt 14 zt:=h8 g7 h9 (N (F aq1)) Vm
lemma rQ:e3 c5 aa7 14 aa7:=h8 g7 h9 (O (F aq1)) Ae
abbrev aq2:=I (I a6)
def rR:=Y (N (I aq2)) Vj
def rS:=d7 aa5 (b9 (N al4) (I (I (H e8)))) (E Dn (E rR (E Gl (E (a3 (N (G al8)) Zm) Z)))) (H (I p5))
lemma rT:e3 c5 aa5 14 aa5:=h8 g7 h9 (O (I aq2)) rS
def rU:=Y (N (G aq2)) R4
abbrev ak8:=G (G b8)
def rV:=c6 ab5 [] (b9 (N ak8) (G (I (H e8)))) (E rU Z) (F (I p5))
def Vn:=Y (O (G aq2)) Gd
def rW:=c6 ac2 [4032] (b9 (N ak8) (H (I (H e8)))) (E Vn Z) (I (G p5))
def rX:=Y (N (H aq2)) Vi
def rY:=c6 aa8 [4032,bR] (b9 (N ak8) (F (I (H e8)))) (E rX Z) (G (G p5))
def rZ:=Y (O (H aq2)) nH
def sA:=Y (N (F aq2)) Gs
def Vo:=d7 ab0 (N (G (F j1))) (E (a3 (N ai2) rZ) (E (a3 (N ai2) sA) Z)) (H (G p5))
def sB:=Y (O (F aq2)) Vo
def sC:=c6 ad2 ah7 (b9 (N ak8) (I (G (H e8)))) (E sB Z) (F (G p5))
abbrev aq3:=G (I a6)
def Do:=Y (N (I aq3)) E3
def sD:=Y (O (I aq3)) V5
def sE:=Y (N (G aq3)) Sz
def Vp:=Y (O (G aq3)) s1
def Vq:=d7 zy (O (G (F j1))) Z (I (H p5))
def Vr:=d7 zy (N (H (F j1))) (E Vq Z) (G (H p5))
def Dp:=Y (N (H aq3)) Vr
def Dq:=Y (O (H aq3)) Dp
lemma mI:a4 cq pm pi jq ci 0x228a4924924 9 [63,4032,bR,bl] Ny zu=true:=by decide +kernel
def sF:=c6 zu [63,4032,bR,bl] (b9 (N ak8) (G (G (H e8)))) (E V5 (E Do (E sD (E sE (E E3 (E Vp (E Dq Z))))))) mI
def sG:=d6 63 (N (F aq3)) sC (d5 (O (F aq3)) sF)
abbrev am0:=H (I a6)
def sH:=d6 bl (N (I am0)) rY (d5 (O (I am0)) sG)
def sI:=d6 bR (N (G am0)) rW (d5 (O (G am0)) sH)
def sJ:=d6 4032 (N (H am0)) rV (d5 (O (H am0)) sI)
def Dr:=j4 sJ
def X4:=Y (N (F am0)) Dr
def P4:=Y (O (F am0)) X4
def sK:=d7 ac3 (b9 (H (I b8)) (H (G (H e8)))) (E Gc Z) (H (H p5))
def sL:=c6 ac3 [] (b9 (O ak8) (F (G (H e8)))) (E sK Z) (F (H p5))
abbrev am8:=F (I a6)
def sM:=Y (N (I am8)) Vo
def sN:=d7 aa4 (O (H (F j1))) (E sM Z) (I (F p5))
def sO:=Y (O (I am8)) sN
def sP:=c6 ad1 [br] (b9 (O ak8) (I (H (H e8)))) (E sO Z) (G (F p5))
def sQ:=Y (N (G am8)) Uu
def sR:=c6 ac0 ag2 (b9 (O ak8) (G (H (H e8)))) (E sQ Z) (H (F p5))
def sS:=Y (O (G am8)) K8
def Vs:=Y (N (H am8)) x8
def sT:=Y (O (H am8)) P3
def sU:=c6 zt [br,bp,bl] (b9 (O ak8) (H (H (H e8)))) (E (V 3583 Tz) (E V6 (E sS (E B8 (E Vs (E R8 (E sT Z))))))) (F (F p5))
def sV:=d6 bp (N (F aj5)) sR (d5 (N (F am8)) sU)
abbrev aj7:=I (G a6)
def sW:=d6 bl (O (F am8)) sP (d5 (N (I aj7)) sV)
def Vt:=d6 br (O (I aj7)) sL (d5 (N (G aj7)) sW)
def Ds:=j4 Vt
def Vu:=Y (O (G aj7)) Ds
def P5:=Y (N (H aj7)) Vu
def P6:=Y (O (H aj7)) O0
def Dt:=Y (N (F aj7)) Zq
def Vv:=Y (O (F aj7)) Dt
abbrev am9:=G (G a6)
def Y5:=Y (N (I am9)) H7
def Ei:=d7 zv (N (F (F j1))) (E N9 (E (V 4093 Uc) (E (V 4093 I2) (E Y5 Z)))) (N (I z9))
def kQ:=c6 aa7 [] (O (F (F j1))) (E (V 3965 I2) (E (a3 (N (G ak0)) P6) (E (a3 (N (G ak0)) R6) (E (a3 (N (G ak0)) Vv) (E (a3 (O (I am9)) Ei) (E (a3 (O (I am9)) N9) Z)))))) (O (I z9))
def kR:=c6 zx [4032] (N (I (I j2))) (E (V 3967 I2) (E P6 (E R6 (E Vv Z)))) (N (G z9))
def kS:=d6 4032 (O (H al9)) kQ (d5 (O (H am0)) kR)
def sX:=j4 kS
def Vw:=Y (N (G am9)) sX
def J2:=Y (O (G am9)) Vw
def P7:=Y (N (H am9)) J2
def Du:=Y (O (H am9)) X4
def Vx:=Y (N (F am9)) Du
def Dv:=Y (O (F am9)) Vx
abbrev aq4:=H (G a6)
def Vy:=Y (N (I aq4)) H9
def Fw:=Y (O (I aq4)) O2
def kF:=c6 ac7 [] (O (I (I j2))) (E (a3 ai4 Dv) (E (a3 ai4 Dg) (E (a3 ai4 Di) (E (a3 ai4 Dh) (E (a3 ai4 X0) (E (a3 ai4 Vy) (E (V 3055 W8) (E (V 3055 w6) (E (a3 (N (I ak7)) Ul) (E (a3 (N (I ak7)) Fw) Z)))))))))) (O (G z9))
def kG:=c6 zy [bp] (N (G (I j2))) (E Dv (E Dg (E Di (E Dh (E X0 (E Vy (E (V 3071 W8) (E (V 3071 w6) Z)))))))) (N (H z9))
def kH:=d6 bp (O (F am7)) kF (d5 (O (F aj5)) kG)
def sY:=j4 kH
def P8:=Y (N (G aq4)) sY
def Dx:=Y (O (G aq4)) I1
def sZ:=Y (N (H aq4)) x8
abbrev ak9:=H (G b8)
def tA:=d7 zt (b9 (N ak9) (F (H (H e8)))) (E Dx (E Tb (E R7 (E Td (E X2 (E Cn (E sZ (E Vs (E (V 3583 C4) Z))))))))) (O (H z9))
def tB:=Y (O (H aq4)) tA
def tC:=Y (N (F aq4)) Dt
def Dy:=Y (O (F aq4)) Dq
abbrev aq5:=F (G a6)
def X5:=Y (N (I aq5)) Dy
def X6:=Y (O (I aq5)) X5
def Vz:=Y (N (G aq5)) X6
def J3:=d7 zw (O (G (I j2))) (E Uo (E H7 (E Vz Z))) (N (F z9))
def X7:=d7 zw (N (H (I j2))) (E Dw (E tB (E tC (E Dt (E J3 (E Vz Z)))))) (N (O (F z9)))
def Wa:=Y (O (G aq5)) I1
def X8:=b4 (N (H aq5)) E4
def tD:=d7 zv (O (H (I j2))) (E K6 (E (V 4093 X8) Z)) (O (O (F z9)))
def Wb:=Y (O (H aq5)) tD
def Dz:=b4 (N (F aq5)) v2
def C6:=b4 (O (F aq5)) O9
abbrev aq6:=I (H a6)
def Wc:=b4 (N (I aq6)) C6
def tE:=m0 (N (F (I j2))) (E O7 (E J0 (E Dz (E w5 (E Wc Z))))) (I (I p6))
def J4:=b4 (O (I aq6)) tE
def J5:=b4 (N (G aq6)) J4
def Wd:=b4 (O (G aq6)) J5
def z7:=b4 (N (H aq6)) X8
def z8:=b4 (O (H aq6)) Cy
def Ea:=b4 (N (F aq6)) z8
def Xu:=Y (O (F aq6)) Vr
set_option maxHeartbeats 0 in
lemma mJ:a4 uq 13824426529 52697238876 bz ci 0x238e4921861 10 [] Ok aa0=true:=by decide +kernel
def We:=d7 aa0 (O (F (I j2))) (E Wa (E Wb (E (V 3839 Wd) (E (V 3839 z7) (E (V 3839 V8) (E (V 3839 Ea) (E Xu Z))))))) mJ
def Eb:=Y (N (I (G (H a6)))) We
def X9:=Y (O (I (G (H a6)))) Eb
def Y0:=Y (N (G (G (H a6)))) K3
def Y1:=Y (O (G (G (H a6)))) w9
def Fn:=Y (N (H (G (H a6)))) Ae
abbrev ai1:=O (H (G (H a6)))
def jR:=c6 ab2 [] (b9 (O ak9) (I (F (H e8)))) (E (a3 ai1 P4) (E Fn (E (a3 ai1 P5) (E (a3 ai1 P7) (E (a3 ai1 J2) (E (a3 ai1 P8) (E (a3 ai1 X7) (E (a3 ai1 X9) (E (a3 ai1 D1) (E (a3 ai1 G1) (E (V 3835 C5) (E (a3 ai1 J3) (E (a3 ai1 Y0) (E (a3 ai1 x4) (E (a3 ai1 Y1) (E (a3 ai1 K3) (E (a3 ai1 v4) (E (V 3835 q8) (E (V 3835 I9) (E (V 3835 x5) (E (V 3835 J0) (E (V 3835 C1) (E (V 3835 w5) Z))))))))))))))))))))))) (G (I p6))
abbrev ah9:=N (F (G (H a6)))
def kZ:=c6 ab3 [bs] (b9 (O ak9) (G (F (H e8)))) (E (a3 ah9 P4) (E (a3 ah9 O6) (E (a3 ah9 P5) (E (a3 ah9 P7) (E (a3 ah9 J2) (E (a3 ah9 P8) (E (a3 ah9 X7) (E (a3 ah9 X9) (E (a3 ah9 D1) (E (a3 ah9 G1) (E (V 3067 C5) (E (a3 ah9 J3) (E (a3 ah9 Y0) (E (a3 ah9 x4) (E (a3 ah9 Y1) (E (a3 ah9 K3) (E (a3 ah9 v4) (E (V 3067 q8) (E (V 3067 I9) (E (V 3067 x5) (E (V 3067 J0) (E (V 3067 C1) (E (V 3067 w5) (E Cb Z)))))))))))))))))))))))) (H (I p6))
def lL:=c6 ab6 [bs,bt] (b9 (O ak9) (H (F (H e8)))) (E (a3 ah8 P4) (E (a3 ah8 O6) (E (a3 ah8 P5) (E (a3 ah8 P7) (E (a3 ah8 J2) (E (a3 ah8 P8) (E (a3 ah8 X7) (E (a3 ah8 X9) (E (a3 ah8 D1) (E (a3 ah8 G1) (E (V 3963 C5) (E (a3 ah8 J3) (E (a3 ah8 Y0) (E (a3 ah8 x4) (E (a3 ah8 Y1) (E (a3 ah8 K3) (E (a3 ah8 v4) (E (V 3963 q8) (E (V 3963 I9) (E (V 3963 x5) (E (V 3963 J0) (E (V 3963 C1) (E (V 3963 w5) (E Ta Z)))))))))))))))))))))))) (F (I p6))
set_option maxHeartbeats 0 in
lemma gE:a4 fm s4 ry dp df tj 12 [bq,bs,bt] Lc zw=true:=by decide +kernel
def lM:=c6 zw [bq,bs,bt] (b9 (O ak9) (F (F (H e8)))) (E P4 (E O6 (E P5 (E P7 (E J2 (E P8 (E X7 (E X9 (E D1 (E G1 (E (V 4091 C5) (E J3 (E Y0 (E x4 (E Y1 (E K3 (E v4 (E (V 4091 q8) (E (V 4091 I9) (E (V 4091 x5) (E (V 4091 J0) (E (V 4091 C1) (E (V 4091 w5) Z))))))))))))))))))))))) gE
abbrev al5:=H (H a6)
def lA:=d6 bq (O (F (G (H a6)))) lL (d5 (N (I al5)) lM)
def jS:=d6 bt (O (I al5)) kZ (d5 (N (G al5)) lA)
def jT:=d6 bs (O (G al5)) jR (d5 (N (H al5)) jS)
def Ec:=j4 jT
lemma tF:e3 c5 ab6 14 ab6:=h8 g7 h9 (O (H al5)) (a3 ah8 Ec)
def Y2:=m0 (N (I (G j2))) Z (I (G p6))
def Ed:=m0 (O (I (G j2))) (E Y2 Z) (G (G p6))
def tG:=b4 (N (F al5)) Ed
def Wf:=b4 (O (F al5)) tG
abbrev ai7:=F (H a6)
def Q0:=b4 (N (I ai7)) Wf
abbrev al0:=F (G b8)
abbrev am1:=O (I ai7)
def jL:=c6 ab9 [] (b9 (N al0) (I (I (F e8)))) (E (a3 am1 F2) (E (a3 am1 I7) (E (a3 am1 w9) (E (a3 am1 x4) (E (a3 am1 H8) (E (a3 am1 D0) (E (a3 am1 I8) (E (a3 am1 v4) (E (V 3579 C2) (E (V 3579 w6) (E (V 3579 Q0) (E Z9 Z)))))))))))) (H (G p6))
abbrev an3:=N (G ai7)
def kX:=c6 ac2 [bo] (b9 (N al0) (G (I (F e8)))) (E (a3 an3 F2) (E (a3 an3 I7) (E (a3 an3 w9) (E (a3 an3 x4) (E (a3 an3 H8) (E (a3 an3 D0) (E (a3 an3 I8) (E (a3 an3 v4) (E (V 4027 C2) (E (V 4027 w6) (E (V 4027 Q0) (E Vn Z)))))))))))) (F (G p6))
def lJ:=c6 ab6 [bx,bo] (b9 (N al0) (H (I (F e8)))) (E (a3 ah8 F2) (E (a3 ah8 I7) (E (a3 ah8 w9) (E (a3 ah8 x4) (E (a3 ah8 H8) (E (a3 ah8 D0) (E (a3 ah8 I8) (E (a3 ah8 v4) (E (V 3963 C2) (E (V 3963 w6) (E (V 3963 Q0) (E aC Z)))))))))))) (I (H p6))
def lT:=c6 ab3 [bx,bq,bo] (b9 (N al0) (F (I (F e8)))) (E (a3 ah9 F2) (E (a3 ah9 I7) (E (a3 ah9 w9) (E (a3 ah9 x4) (E (a3 ah9 H8) (E (a3 ah9 D0) (E (a3 ah9 I8) (E (a3 ah9 v4) (E (V 3067 C2) (E (V 3067 w6) (E (V 3067 Q0) (E (a3 (O (G ai7)) Us) Z)))))))))))) (G (H p6))
set_option maxHeartbeats 0 in
lemma gG:a4 dd pt ph bw cn 0x228e3924924924921 9 [bx,bq,bo,bt] Lj zw=true:=by decide +kernel
def lU:=c6 zw [bx,bq,bo,bt] (b9 (N al0) (I (G (F e8)))) (E F2 (E I7 (E w9 (E x4 (E H8 (E D0 (E I8 (E v4 (E (V 4091 C2) (E (V 4091 w6) (E (V 4091 Q0) Z))))))))))) gG
def lK:=d6 bt (O (I al5)) lT (d5 (N (H ai7)) lU)
def kY:=d6 bq (O (F (G (H a6)))) lJ (d5 (O (H ai7)) lK)
def jM:=d6 bx (N (F ai7)) kX (d5 (O (F ai7)) kY)
abbrev al1:=I (F a6)
def jN:=d6 bo (N (I al1)) jL (d5 (N (G aj3)) jM)
def Ee:=j4 jN
def Wg:=Y (O (I al1)) Ee
def tH:=d7 ac8 (N (G (G j2))) (E (a3 (N (G al1)) I1) (E (V 3951 I4) (E (a3 (N (G al1)) Dd) (E (a3 (N (G al1)) P6) (E (a3 (N (G al1)) Wg) Z))))) (H (H p6))
lemma tI:e3 c5 ac8 14 ac8:=h8 g7 h9 (O (G al1)) tH
def tJ:=Y (N (H al1)) V0
lemma tK:e3 c5 ad3 14 ad3:=h8 g7 h9 (O (H al1)) tJ
def Wh:=Y (N (F al1)) J1
abbrev aq7:=G (F a6)
lemma tL:e3 c5 ad4 14 ad4:=h8 g7 h9 (O (F al1)) (a3 (N (I aq7)) Wh)
def Q1:=Y (O (I aq7)) V1
def Wi:=Y (N (G aq7)) Q1
def tM:=Y (O (G aq7)) Q2
def Y3:=m0 (O (G (G j2))) (E Uj Z) (F (H p6))
def tN:=b4 (N (H aq7)) Y3
def Wj:=d7 zx (N (H (G j2))) (E tM (E (V 3967 tN) Z)) (I (F p6))
def tO:=Y (O (H aq7)) Wj
abbrev Lr:=l5 c5 dt Op zx
abbrev lX:=B5 c5 dt gl bu cj
abbrev nD:List h7:=[⟨0,Nat.sub 0x9a69a79e4925965 (f1 Lr),Lr⟩]
set_option maxHeartbeats 0 in
lemma mK:nD.all (lX 14)=true:=by decide +kernel
lemma tP:e3 c5 zx 14 zx:=D3 (b9 (O al0) (G (G (F e8)))) (E I1 (E Wi (E Dd (E Wg (E O5 (E Ue (E Tx (E Dj (E (V 3967 z4) (E tO Z)))))))))) mK
def tQ:=c6 ad0 [] (b9 (I (H b8)) (H (G (F e8)))) (E Zl Z) (G (F p6))
def Wk:=Y (N (F aq7)) C9
def Ef:=Y (O (F aq7)) Ag
abbrev ak4:=H (F a6)
def Eg:=d7 aa6 (O (H (G j2))) (E (a3 (N (I ak4)) Wk) (E (a3 (O (I ak4)) Ef) (E (a3 (O (I ak4)) K4) Z))) (H (F p6))
def tR:=Y (N (G ak4)) Eg
def tS:=d7 aa8 (b9 (O (F (I b8))) (F (G (F e8)))) Z (F (F p6))
def tT:=d7 aa8 (N (F (G j2))) (E tS Z) (I (I p7))
def tU:=Y (O (G ak4)) tT
def tV:=Y (N (H ak4)) Up
def tW:=d7 aa5 (O (F (G j2))) Z (G (I p7))
def tX:=Y (O (H ak4)) tW
lemma mL:a4 49073541165 13555990561 35517550604 ce cr 0x922861 9 [] Ou ab1=true:=by decide +kernel
def tY:=d7 ab1 (N (I (H j2))) (E (a3 (O (F ak3)) Wl) (E tU (E (a3 (O (F ak3)) tV) (E tX Z)))) mL
def tZ:=Y (N (F ak4)) tY
def Y4:=Y (O (F ak4)) P3
abbrev aq8:=F (F a6)
def Eh:=Y (N (I aq8)) C9
def Wm:=Y (O (I aq8)) Ei
def Q3:=Y (N (G aq8)) Wm
def Ej:=Y (O (G aq8)) Q3
def Wn:=Y (N (H aq8)) Ej
def Y6:=d7 aa0 (O (I (H j2))) (E Q3 (E (V 3839 w5) (E (V 3839 O9) (E (V 3839 C6) Z)))) (H (I p7))
def Q4:=b4 (O (H aq8)) C3
def Ek:=d7 aa0 (N (G (H j2))) (E Y4 (E Eh (E Ej (E Wn (E Y6 (E (V 3839 Q4) (E (V 3839 O9) Z))))))) (F (I p7))
def El:=Y (N (F aq8)) Ek
def uA:=c6 ac5 [bt] (b9 (I (H b8)) (I (H (F e8)))) (E (a3 (O (H aj8)) P9) (E tR (E tZ (E (a3 (O (H aj8)) El) Z)))) (I (G p7))
def uB:=c6 aa7 ag8 (b9 (I (H b8)) (G (H (F e8)))) (E Ae Z) (G (G p7))
def uC:=c6 ac9 [bq,bt,bn] (b9 (I (H b8)) (H (H (F e8)))) (E (a3 al3 V2) (E (a3 al3 Uy) (E (a3 al3 Dx) (E (a3 al3 V1) (E (a3 al3 Cp) (E (a3 al3 Dl) Z)))))) (H (G p7))
def uD:=d7 zu (O (G (H j2))) (E W7 (E Vp (E Ts (E E3 (E Do (E Dp Z)))))) (F (G p7))
def Em:=Y (O (F aq8)) uD
abbrev aq9:=I (I c7)
def En:=Y (N (I aq9)) W2
def uE:=d7 zu (N (H (H j2))) (E En Z) (I (H p7))
def Wo:=Y (O (I aq9)) G0
def uF:=d7 zv (b9 (N ak9) (F (H (F e8)))) (E Wo Z) (G (H p7))
def uG:=Y (N (G aq9)) s0
def Wp:=d7 zu (O (H (H j2))) (E uG Z) (H (H p7))
def Y7:=Y (O (G aq9)) Wp
def Wq:=Y (N (H aq9)) Y7
def uH:=Y (O (H aq9)) s1
def uI:=Y (N (F aq9)) s1
def Q5:=b4 (O (F aq9)) W5
abbrev ar0:=G (I c7)
def Eo:=b4 (N (I ar0)) Q5
def Wr:=d7 zu (N (F (H j2))) (E uH (E uI (E (V 4031 Eo) Z))) (F (H p7))
def uJ:=Y (O (I ar0)) Wr
def Ep:=Y (N (G ar0)) Y6
def uK:=b4 (O (G ar0)) C6
def Ws:=b4 (N (H ar0)) z8
def uL:=b4 (O (H ar0)) Wc
set_option maxHeartbeats 0 in
lemma mM:a4 vq wl 17280583070 bz cr 0x8a28a0 9 [] Pg aa0=true:=by decide +kernel
def Wt:=d7 aa0 (O (F (H j2))) (E Ep (E (V 3839 uK) (E (V 3839 Ws) (E (V 3839 uL) Z)))) mM
def uM:=Y (N (F ar0)) Wt
def J6:=b4 (O (F ar0)) z8
abbrev ar1:=H (I c7)
def Y8:=b4 (N (I ar1)) z8
def Eq:=m0 (N (I (F j2))) Z (I (F p7))
def Wu:=b4 (O (I ar1)) Eq
def Wv:=m0 (O (I (F j2))) (E Vh (E Y3 Z)) (G (F p7))
def Er:=b4 (N (G ar1)) Wv
def Es:=b4 (O (G ar1)) Er
def Ww:=b4 (N (H ar1)) Ch
def C7:=b4 (O (H ar1)) Ch
def J7:=b4 (N (F ar1)) C7
def Et:=m0 (N (G (F j2))) (E Es (E P2 (E Ww (E J7 Z)))) (H (F p7))
set_option maxHeartbeats 0 in
lemma mN:a4 kk po vf cm cy 0x26924921862920 11 [] Pj zv=true:=by decide +kernel
def Wx:=d7 zv (O (G (F j2))) (E El (E Z8 (E Wq (E uJ (E uM (E (V 4093 J6) (E (V 4093 z8) (E (V 4093 Y8) (E (V 4093 Ww) Z))))))))) mN
def J9:=b4 (O (F ar1)) W5
abbrev aj4:=F (I c7)
def Lp:=b4 (N (I aj4)) J9
set_option maxHeartbeats 0 in
lemma mO:a4 ec mw me bL cj 0x9a68e49218e38e4 13 ah0 Pk ab5=true:=by decide +kernel
def uN:=c6 ab5 ah0 (b9 (I (H b8)) (I (F (F e8)))) (E (a3 (O (I aj4)) G0) (E (a3 (N (G aj4)) Em) (E (a3 (N (G aj4)) uE) (E (a3 (O (I aj4)) uF) (E (a3 (O (I aj4)) Wx) (E (a3 (N (G aj4)) Un) (E (a3 (N (G aj4)) Wp) (E (a3 (N (G aj4)) Wr) (E (V 4029 Eo) (E (V 4029 Lp) Z)))))))))) mO
def uO:=d7 zv (N (H (F j2))) (E Wo Z) (F (F p7))
def uQ:=Y (O (G aj4)) Ee
abbrev am2:=G (H b8)
def uR:=d7 aa2 (b9 (N am2) (G (F (F e8)))) (E Cf (E uQ Z)) (I (I p8))
def uS:=v0 [] (a3 (N (H aj4)) uR)
def Wy:=Y (O (H aj4)) Aa
def uT:=c6 ab7 [bl] (b9 (N am2) (H (F (F e8)))) (E (a3 (N (H aj9)) Wy) Z) (G (I p8))
def uU:=Y (N (F aj4)) R4
def uV:=c6 ab2 af8 (b9 (N am2) (F (F (F e8)))) (E uU Z) (H (I p8))
def uW:=c6 aa9 af9 (b9 (N am2) (I (I (I e9)))) (E Gd Z) (F (I p8))
def Eu:=b4 (O (F aj4)) I6
abbrev am3:=I (G c7)
def uX:=Y (N (I am3)) B9
def uY:=Y (O (I am3)) K8
def uZ:=Y (N (G am3)) Ci
def vA:=Y (O (G am3)) Df
def Q6:=b4 (N (H am3)) D2
def vB:=b4 (O (H am3)) C0
set_option maxHeartbeats 0 in
lemma mP:a4 fv pk pg bz cy 0x24925965961862 10 ad8 Pq aa0=true:=by decide +kernel
def vC:=c6 aa0 ad8 (b9 (N am2) (G (I (I e9)))) (E Wn (E (V 3839 Dc) (E (V 3839 Eu) (E uX (E uY (E uZ (E vA (E (V 3839 Q6) (E (V 3839 vB) Z))))))))) mP
def vD:=d6 bp (N (F am3)) uW (d5 (N (G ai6)) vC)
def vE:=d6 bR (O (F am3)) uV (d5 (O (G ai6)) vD)
abbrev al2:=G (G c7)
def vF:=d6 63 (N (I al2)) uT (d5 (O (I al2)) vE)
def vG:=d6 bl (N (G al2)) uS (d5 (O (G al2)) vF)
def vH:=j4 vG
def Wz:=Y (N (H al2)) vH
def Xa:=Y (O (H al2)) Wz
def vI:=Y (N (F al2)) Xa
def Xb:=Y (O (F al2)) K6
abbrev ar2:=H (G c7)
def Ev:=Y (N (I ar2)) Ei
def Xc:=Y (O (I ar2)) Ev
def Xd:=b4 (N (G ar2)) Da
def Ew:=b4 (O (G ar2)) Xd
def C8:=b4 (N (H ar2)) Ew
def F3:=b4 (O (H ar2)) C8
def vL:=c6 aa3 [] (b9 (N ak9) (H (I (I e9)))) (E Xe Z) (I (G p8))
def vM:=c6 zv [63] (b9 (N ak9) (F (I (I e9)))) (E K7 (E Xb Z)) (G (G p8))
def Xf:=b4 (N (F ar2)) I3
def vN:=Y (O (F ar2)) Vq
abbrev ar3:=F (G c7)
def vO:=Y (N (I ar3)) vN
def Xg:=Y (O (I ar3)) w9
def R1:=Y (N (G ar3)) S0
def vQ:=c6 zz ag5 (b9 (N ak9) (I (G (I e9)))) (E (V 4079 Xf) (E vO (E Xg (E (V 4079 P0) (E (V 4079 Y8) (E R1 Z)))))) (H (G p8))
def Xh:=Y (O (G ar3)) O2
def vR:=Y (N (H ar3)) Xh
def vS:=c6 St ah5 (b9 (N ak9) (G (G (I e9)))) (E vR Z) (F (G p8))
def Xi:=Y (O (H ar3)) K5
def vT:=Y (N (F ar3)) Xi
def vU:=c6 aa1 ag7 (b9 (N ak9) (H (G (I e9)))) (E vT Z) (I (H p8))
def Ex:=b4 (O (F ar3)) Ud
abbrev ak5:=I (H c7)
def vV:=b4 (N (I ak5)) V3
def vW:=c6 X [63,4032,br,bp,bn] (b9 (N ak9) (F (G (I e9)))) (E (b5 Xf) (E (b5 Zp) (E (b5 Gk) (E (b5 Ex) (E (b5 vV) Z))))) (G (H p8))
def vX:=d6 br (O (I ak5)) vU (d5 (N (G ak5)) vW)
def vY:=d6 bn at5 vS (d5 (O (G ak5)) vX)
def vZ:=d6 bp at6 vQ (d5 (N (H ak5)) vY)
def wA:=d6 4032 (O (G ai5)) vM (d5 (N (F al9)) vZ)
def wB:=d6 63 at2 vL (d5 (N (I ak2)) wA)
def wC:=r6 (j4 wB)
def Y9:=b4 (O (H ak5)) wC
def Ey:=b4 (N (F ak5)) Y9
def F4:=b4 (O (F ak5)) q8
abbrev ar4:=G (H c7)
def w7:=b4 (N (I ar4)) F4
def Ez:=m0 (O (H (F j2))) (E w7 Z) (H (H p8))
def J8:=m0 (N (F (F j2))) (E E6 (E w7 (E I3 (E I2 (E Wv (E Ez (E Ux (E Y3 Z)))))))) (F (H p8))
def Z0:=b4 (O (I ar4)) z8
def wD:=b4 (N (G ar4)) Ug
def Q7:=m0 (O (F (F j2))) Z (I (F p8))
def Fa:=b4 (O (G ar4)) Q7
def Fb:=m0 (I (I k0)) (E w7 (E Ez (E wD (E V4 (E Fa (E Eq Z)))))) (G (F p8))
def kI:=c6 zv [] (N (G (I k0))) (E (V 4093 J8) (E (V 4093 w7) (E (V 4093 Q5) (E (V 4093 Y8) (E (V 4093 z8) (E (V 4093 Z0) (E Wq (E (V 4093 J7) (E (V 4093 Wu) (E (V 4093 Fa) Z)))))))))) (H (F p8))
set_option maxHeartbeats 0 in
lemma gB:a4 ts ng 52862144 bv cj 0x9659218a28a28e0 9 [4032] Kk X=true:=by decide +kernel
def kJ:=c6 X [4032] (O (G (I k0))) (E (b5 J8) (E (b5 w7) (E (b5 Q5) (E (b5 Y8) (E (b5 z8) (E (b5 Z0) (E (b5 Fb) (E (b5 J7) (E (b5 Wu) (E (b5 Fa) Z)))))))))) gB
def kK:=d6 4032 (O (G ai5)) kI (d5 (O (H am0)) kJ)
def wE:=r6 (j4 kK)
def Xj:=b4 (N (H ar4)) wE
def wF:=Y (O (H ar4)) Zw
def wG:=Y (N (F ar4)) N9
set_option maxHeartbeats 0 in
lemma mQ:a4 ec mw me bL df ti 13 [bx,bq,bo,bt,bn] Qb zv=true:=by decide +kernel
def wH:=c6 zv [bx,bq,bo,bt,bn] (b9 (I (H b8)) (I (H (I e9)))) (E P9 (E uO (E vI (E Xa (E Wx (E Z8 (E Xb (E Xc (E (V 4093 E6) (E Ev (E (V 4093 F3) (E (V 4093 Ew) (E (V 4093 Ey) (E (V 4093 Xj) (E Xk (E wF (E Y5 (E wG (E Ab (E (V 4093 x7) (E (V 4093 Cx) (E (V 4093 Eo) (E (V 4093 Lp) Z))))))))))))))))))))))) mQ
def wI:=d6 bx (N (I aj6)) uN (d5 (O (F ar4)) wH)
abbrev ar5:=H (H c7)
def wJ:=d6 bo (N (F aj0)) uC (d5 (N (I ar5)) wI)
def wK:=d6 bq (O (I ar5)) uB (d5 (N (G ar5)) wJ)
def wL:=d6 bn (N (H aj6)) uA (d5 (O (G ar5)) wK)
def wM:=d6 bt (N (G aj6)) tQ (d5 (N (H ar5)) wL)
def Xl:=j4 wM
lemma wN:e3 c5 ac5 14 ac5:=h8 g7 h9 (O (H ar5)) (a3 (O (H aj8)) Xl)
def wO:=Y (N (F ar5)) Ca
def wP:=Y (O (F ar5)) Ca
abbrev an0:=F (H c7)
def wQ:=d7 ac4 (N (H (I k0))) (E wO (E wP (E (a3 (N (I an0)) Q1) (E (a3 (N (I an0)) Q2) Z)))) (F (F p8))
lemma wR:e3 c5 ac4 14 ac4:=h8 g7 h9 (O (I an0)) wQ
lemma wS:e3 c5 ab1 14 ab1:=h8 g7 h9 (N (G an0)) (a3 (N (F ak3)) Ec)
def wT:=Y (O (G an0)) V0
lemma wU:e3 c5 ac1 14 ac1:=h8 g7 h9 (N (H an0)) wT
lemma wV:e3 c5 aa4 14 aa4:=h8 g7 h9 (O (H an0)) V0
lemma wW:e3 c5 (B 2015) 14 (B 2015):=h8 g7 h9 (N (F an0)) Vl
def Xm:=Y (O (F an0)) Tn
abbrev ar6:=I (F c7)
def wX:=Y (N (I ar6)) Xm
def wY:=Y (O (I ar6)) Tr
def wZ:=Y (N (G ar6)) Af
def Fe:=d7 aa4 (b9 (H (I b8)) (G (H (I e9)))) (E (a3 an2 wZ) (E (a3 an2 Ag) (E (a3 (O (G aj2)) Fd) Z))) (I (I o3))
def xA:=Y (O (G ar6)) Fe
def xB:=c6 ac4 [] (b9 (O am2) (H (H (I e9)))) (E xA Z) (G (I o3))
def xC:=Y (N (H ar6)) Fe
def xD:=c6 ac1 [63] (b9 (O am2) (F (H (I e9)))) (E xC Z) (H (I o3))
def xE:=c6 aa4 [63,bp] (b9 (O am2) (I (F (I e9)))) (E Fe Z) (F (I o3))
def xF:=Y (O (H ar6)) Eg
def xG:=c6 ab1 [63,br,bp] (b9 (O am2) (G (F (I e9)))) (E xF Z) (I (G o3))
set_option maxHeartbeats 0 in
lemma mR:a4 ea nh tw bw ci 0x238e3924861 9 [63,bR,br,bp] Qj St=true:=by decide +kernel
def xH:=c6 St [63,bR,br,bp] (b9 (O am2) (H (F (I e9)))) (E Xn (E Xh (E Af (E Gm (E Q2 (E Fc (E Fd Z))))))) mR
def xI:=d6 bR (N (F ar6)) xG (d5 (O (F ar6)) xH)
abbrev ar7:=G (F c7)
def xJ:=d6 br (N (I ar7)) xE (d5 (O (I ar7)) xI)
def xK:=d6 bp (N (G ar7)) xD (d5 (O (G ar7)) xJ)
def xL:=d6 63 (N (H ar7)) xB (d5 (N (I ak2)) xK)
def Ff:=j4 xL
def xM:=d7 St (O (H (I k0))) (E Ff Z) (G (G o3))
def Xo:=Y (O (H ar7)) Cc
abbrev al6:=H (H b8)
def xN:=c6 aa1 [] (b9 al6 (F (F (I e9)))) (E Xo (E Vw Z)) (H (G o3))
def Fg:=Y (N (F ar7)) Ce
def xO:=c6 aa2 [br] (b9 al6 (I (I (G e9)))) (E Cf (E Fg Z)) (F (G o3))
def xP:=d7 zu (N (F (I k0))) (E s1 (E (V 4031 I0) (E (V 4031 O4) (E (V 4031 z5) Z)))) (I (H o3))
def xQ:=Y (O (F ar7)) xP
abbrev ar8:=H (F c7)
def Fh:=Y (N (I ar8)) Ep
def Xp:=Y (O (I ar8)) Fh
def xR:=Y (N (G ar8)) Y6
def xS:=b4 (O (G ar8)) Xj
def iQ:=Y (N (H ar8)) Xp
def iR:=Y (O (H ar8)) iQ
def xT:=c6 zv ag2 (b9 al6 (G (I (G e9)))) (E K6 (E Ev (E Xc (E xQ (E Y7 (E Xp (E Fh (E xR (E (V 4093 xS) (E Y5 (E El (E iR Z)))))))))))) (G (H o3))
def xU:=c6 zw ah6 (b9 al6 (H (I (G e9)))) (E P7 (E J2 Z)) (H (H o3))
def xV:=Y (N (F ar8)) Dm
def xW:=c6 zz ae0 (b9 al6 (F (I (G e9)))) (E xV Z) (F (H o3))
def xX:=c6 zx ag0 (b9 al6 (I (G (G e9)))) (E P6 Z) (I (F o3))
def xY:=c6 aa0 af2 (b9 al6 (G (G (G e9)))) (E Ek Z) (G (F o3))
def xZ:=Y (O (F ar8)) Vg
def yA:=d7 aa2 (O (F (I k0))) (E xZ Z) (H (F o3))
abbrev ar9:=F (F c7)
def yB:=Y (N (I ar9)) yA
def yC:=c6 zt ae7 (b9 al6 (H (G (G e9)))) (E yB Z) (F (F o3))
def yD:=c6 zy ae4 (b9 al6 (F (G (G e9)))) (E O0 Z) (I (I o4))
def yE:=Y (O (I ar9)) O0
def yF:=c6 St ae1 (b9 al6 (I (H (G e9)))) (E yE Z) (G (I o4))
def yG:=b4 (N (G ar9)) Y2
def Xq:=b4 (O (G ar9)) Ez
def yH:=b4 (N (H ar9)) Y3
def v3:=b4 (O (H ar9)) q8
def Z1:=b4 (N (F ar9)) x5
def Q8:=b4 (O (F ar9)) Cz
abbrev am4:=I (I c8)
def Z2:=b4 (N (I am4)) Q8
abbrev am5:=F (H b8)
def kL:=c6 zt [] (b9 (N am5) (G (H (G e9)))) (E (V 3583 v3) (E (V 3583 q8) (E (V 3583 v2) (E (V 3583 Z1) (E (V 3583 x5) (E (V 3583 F4) (E (V 3583 C6) (E Vf (E (V 3583 Z2) (E (V 3583 Q8) (E (V 3583 Q7) Z))))))))))) (H (I o4))
def Ft:=Y (O (I am4)) Wj
def lF:=c6 zz [bo] (b9 (N am5) (H (H (G e9)))) (E (V 4079 v3) (E (V 4079 q8) (E (V 4079 v2) (E (V 4079 Z1) (E (V 4079 x5) (E (V 4079 F4) (E (V 4079 C6) (E Ft (E (V 4079 Z2) (E (V 4079 Q8) (E (V 4079 Q7) Z))))))))))) (F (I o4))
def lP:=c6 aa0 [bp,bo] (b9 (N am5) (F (H (G e9)))) (E Y4 (E (V 3839 q8) (E (V 3839 v2) (E (V 3839 Z1) (E (V 3839 x5) (E (V 3839 F4) (E (V 3839 C6) (E (V 3839 Xq) (E (V 3839 Z2) (E (V 3839 Q8) (E (V 3839 Q7) Z))))))))))) (I (G o4))
def lQ:=c6 X [bp,bs,bo] (b9 (N am5) (I (F (G e9)))) (E (b5 v3) (E (b5 q8) (E (b5 v2) (E (b5 Z1) (E (b5 x5) (E (b5 F4) (E (b5 C6) (E (b5 Xq) (E (b5 Z2) (E (b5 Q8) (E (b5 Q7) Z))))))))))) (G (G o4))
def lG:=d6 bs at4 lP (d5 (N (G am4)) lQ)
def kM:=d6 bp at6 lF (d5 (O (G am4)) lG)
def kN:=d6 bo at3 kL (d5 (N (G aj3)) kM)
def Z3:=r6 (j4 kN)
def Q9:=b4 (N (H am4)) J8
def F5:=b4 (O (H am4)) Z3
set_option maxHeartbeats 0 in
lemma mS:a4 cv fy fr cd dv zn 11 [4032,bR,br,bp,bl,bq,bs,bo,bt,bn] Qx X=true:=by decide +kernel
def yI:=c6 X [4032,bR,br,bp,bl,bq,bs,bo,bt,bn] (b9 al6 (G (F (G e9)))) (E (b5 F4) (E (b5 I2) (E (b5 C5) (E (b5 yG) (E (b5 J8) (E (b5 E6) (E (b5 Z3) (E (b5 I3) (E (b5 C3) (E (b5 Q4) (E (b5 E4) (E (b5 Q9) (E (b5 F5) Z))))))))))))) mS
def yJ:=d6 bn at5 yF (d5 (N (F am4)) yI)
abbrev as0:=G (I c8)
def yK:=d6 bt (O (F am4)) yD (d5 (N (I as0)) yJ)
def yL:=d6 bo at3 yC (d5 (O (I as0)) yK)
def yM:=d6 bs at4 xY (d5 (N (G as0)) yL)
def yN:=d6 bq (O (G ai3)) xX (d5 (O (G as0)) yM)
def yO:=d6 bp at6 xW (d5 (N (H as0)) yN)
def yP:=d6 bR at1 xU (d5 (O (H as0)) yO)
def yQ:=d6 4032 (O (G ai5)) xT (d5 (N (F as0)) yP)
def yR:=d6 bl at7 xO (d5 (N (I aj7)) yQ)
def yS:=d6 br (O (I ak5)) xN (d5 (N (G aj7)) yR)
def Xr:=r6 (j4 yS)
abbrev Ls:=l5 c5 dt Qy St
abbrev lY:=B5 c5 dt gl bu ci
abbrev nE:List h7:=[⟨0,Nat.sub 0x228e4924965 (f1 Ls),Ls⟩]
lemma mT:nE.all (lY 14)=true:=by decide +kernel
lemma yT:e3 c5 St 14 St:=D3 (b9 (O al0) (H (F (G e9)))) (E Q1 (E Cs (E wX (E Xm (E wY (E xM (E (V 2047 Xr) Z))))))) mT
def yU:=Y (O (F as0)) Y7
def Fi:=Y (N (I (H (I c8)))) J3
def yV:=d7 zv (I (G k0)) (E P9 (E yU (E Y7 (E Fi Z)))) (H (G o4))
def Fj:=b4 (O (I (H (I c8)))) E4
set_option maxHeartbeats 0 in
lemma mU:a4 nq wn 51542936832 ce dj 0x238e38a2 9 [] Ra ab8=true:=by decide +kernel
abbrev ai9:=G (H (I c8))
def Xs:=d7 ab8 (N (G (G k0))) (E (a3 (N ai9) Y4) (E (a3 (O ai9) Z8) (E (V 3837 X8) (E (V 3837 E4) (E (V 3837 Fj) Z))))) mU
def yW:=d7 ab8 (O (G (G k0))) (E Xs Z) (F (G o4))
def yX:=Y (N (H (H (I c8)))) Xs
def yY:=d7 ab8 (N (H (G k0))) (E yX Z) (I (H o4))
def yZ:=Y (O (H (H (I c8)))) yY
def Xt:=Y (N (F (H (I c8)))) C9
def zA:=Y (O (F (H (I c8)))) Dy
abbrev as1:=F (I c8)
def zB:=Y (N (I as1)) Dy
set_option maxHeartbeats 0 in
lemma mV:a4 ly rl ve fh co 0x8e38e38e3861 10 [] Rd aa0=true:=by decide +kernel
def Xv:=d7 aa0 (O (H (G k0))) (E Wa (E R5 (E Gh (E Xt (E Eh (E Xu (E zA (E zB Z)))))))) mV
def zC:=d7 aa0 (N (F (G k0))) (E Xv Z) (G (H o4))
def zD:=Y (O (I as1)) Fh
def zE:=c6 aa0 [] (O (F (G k0))) (E zD (E Y6 Z)) (H (H o4))
def zF:=b4 (N (G as1)) I3
def zG:=c6 X [bs] (I (H k0)) (E (b5 O3) (E (b5 E6) (E (b5 zF) (E (b5 C3) (E (b5 v2) Z))))) (F (H o4))
def zH:=d6 bs at4 zE (d5 (N (H al5)) zG)
def Xw:=r6 (j4 zH)
def zI:=d7 aa0 (N (G (H k0))) (E Ep Z) (I (F o4))
def zJ:=Y (O (G as1)) zI
def Xx:=b4 (N (H as1)) E8
def zK:=d7 zu (O (G (H k0))) (E (V 4031 I6) (E Dq (E Dp (E (V 4031 Xx) Z)))) (G (F o4))
def Xy:=Y (O (H as1)) zK
def zL:=Y (N (F as1)) Xy
def iD:=Y (O (F as1)) X5
abbrev as2:=I (G c8)
def iE:=b4 (N (I as2)) J9
def iH:=Y (O (I as2)) X6
def iI:=Y (N (G as2)) iH
abbrev Lt:=l5 c5 dt Rj ab8
abbrev lZ:=B5 c5 dt gl bu gc
abbrev nF:List h7:=[⟨0,Nat.sub tu (f1 Lt),Lt⟩]
set_option maxHeartbeats 0 in
lemma mW:nF.all (lZ 14)=true:=by decide +kernel
lemma zM:e3 c5 ab8 14 ab8:=D3 (b9 (O al0) (F (F (G e9)))) (E (a3 (O ai9) Eb) (E (a3 (O ai9) yV) (E yW (E yZ (E (a3 (N ai9) zC) (E (a3 (N ai9) R5) (E (a3 (O ai9) Fi) (E (a3 (N ai9) Wb) (E (a3 (N ai9) Wt) (E (V 3837 Xw) (E (a3 (O ai9) zJ) (E (a3 (O ai9) zL) (E (a3 (N ai9) Xy) (E (V 3837 V8) (E (V 3837 X8) (E (V 3837 Fj) (E (a3 (O ai9) iD) (E (V 3837 iE) (E (a3 (N ai9) iI) (E (a3 (O ai9) K6) (E (V 3837 z7) Z))))))))))))))))))))) mW
def zN:=c6 ab7 [] (b9 (O am5) (I (I (H e9)))) (E Zk Z) (H (F o4))
def zO:=Y (O (G as2)) Gj
def zP:=Y (N (H as2)) Ge
def Xz:=Y (O (H as2)) Gl
def Z4:=d7 aa6 (N (H (H k0))) (E Eg (E zO (E (a3 (N (I ak4)) zP) (E Xz (E (a3 (O (I ak4)) K4) Z))))) (F (F o4))
def zQ:=c6 aa6 [63] (b9 (O am5) (G (I (H e9)))) (E Z4 Z) (I (I o5))
def Ya:=Y (N (F as2)) G0
def zR:=Y (O (F as2)) Dm
def zS:=c6 St [] (b9 (I (F b8)) (H (I (H e9)))) (E zR Z) (G (I o5))
abbrev as3:=G (G c8)
def Yb:=Y (N (I as3)) Ds
def zT:=c6 zx [bn] (b9 (I (F b8)) (F (I (H e9)))) (E Wi (E Yb Z)) (H (I o5))
def zU:=Y (O (I as3)) O5
def zV:=c6 zt [bq,bn] (b9 (I (F b8)) (I (G (H e9)))) (E Ds (E zU Z)) (F (I o5))
def zW:=Y (N (G as3)) Tv
abbrev ak6:=G (F b8)
def Yc:=d7 aa3 (b9 (N ak6) (G (G (H e9)))) (E zW Z) (I (G o5))
def Yd:=Y (O (G as3)) Yc
def zX:=c6 zu ag6 (b9 (I (F b8)) (H (G (H e9)))) (E Cr (E Yd Z)) (G (G o5))
def zY:=v0 [bo] Yb
def zZ:=d7 St (b9 (O ak8) (F (G (H e9)))) (E Q1 Z) (H (G o5))
def qa:=v0 [bq,bo] zZ
def qb:=v0 ag6 Yd
def qc:=d7 zx (b9 (N ak6) (I (H (H e9)))) (E C9 (E Zj (E Dj (E P6 Z)))) (F (G o5))
def Ye:=Y (N (H as3)) qc
def qd:=v0 af5 Ye
def qe:=v0 [] (a3 (O (H as3)) Vu)
def qf:=v0 [bl] (a3 (N (F as3)) Yc)
def qg:=v0 af8 (a3 am1 P5)
def qh:=d7 zz (b9 (N ak6) (G (H (H e9)))) (E Cg Z) (I (H o5))
def qi:=v0 af9 (a3 (O (H aj5)) qh)
set_option maxHeartbeats 0 in
lemma mX:a4 da pp od cc co 0x8a19249248e4 9 ad8 Rv zt=true:=by decide +kernel
def qj:=c6 zt ad8 (b9 (N ak6) (H (H (H e9)))) (E V6 (E (V 3583 C1) (E A0 (E z3 (E K8 (E Va (E (V 3583 O7) (E (V 3583 Wf) Z)))))))) mX
def qk:=d6 bp (N (F aj5)) qi (d5 (N (G ai6)) qj)
def ql:=d6 bR (O (F as3)) qg (d5 (O (G ai6)) qk)
abbrev as4:=H (G c8)
def qm:=d6 63 (N (I as4)) qf (d5 (O (I al2)) ql)
def qn:=d6 bl (O (F am8)) qe (d5 (O (G al2)) qm)
def qo:=j4 qn
def Fk:=Y (O (I as4)) qo
def qp:=Y (N (G as4)) Fk
def qq:=v0 [bl,bx,bq,bo,bn] qp
def qr:=Y (O (G as4)) R9
def qs:=Y (N (H as4)) R8
def Yf:=Y (O (H as4)) Um
def qt:=d7 St (b9 (N ak6) (F (H (H e9)))) (E Vk (E qr (E qs (E Wm (E Yf Z))))) (G (H o5))
def Fl:=Y (N (F as4)) qt
def qu:=v0 [br,bl,bx,bq,bo,bn] Fl
def t5:=b4 (O (F as4)) x6
abbrev as5:=F (G c8)
def Yg:=b4 (N (I as5)) t5
def Yh:=b4 (O (I as5)) I0
def Yi:=b4 (N (G as5)) C7
def Z7:=Y (O (G as5)) Gg
set_option maxHeartbeats 0 in
lemma fT:a4 cf lh kx cc xt xr 9 af0 Jl zz=true:=by decide +kernel
def iV:=c6 zz af0 (b9 (O ak8) (I (F (H e9)))) (E (V 4079 W4) (E (V 4079 Yg) (E (V 4079 D2) (E (V 4079 O4) (E (V 4079 V3) (E (V 4079 Yh) (E (V 4079 C7) (E (V 4079 Yi) (E (V 4079 Cu) (E (V 4079 Cv) (E (V 4079 Y2) (E (V 4079 Ed) (E R0 (E Xg (E R1 (E Z7 Z)))))))))))))))) fT
set_option maxHeartbeats 0 in
lemma fU:a4 cf lh kx cc ch 0x8a38e39248e48e3861 9 [63,br,bp,bl,bx,bq,bo,bn] Jm X=true:=by decide +kernel
def iW:=c6 X [63,br,bp,bl,bx,bq,bo,bn] (b9 (O ak8) (G (F (H e9)))) (E (b5 W4) (E (b5 Yg) (E (b5 D2) (E (b5 O4) (E (b5 V3) (E (b5 Yh) (E (b5 C7) (E (b5 Yi) (E (b5 Cu) (E (b5 Cv) (E (b5 Y2) (E (b5 Ed) Z)))))))))))) fU
def qv:=d6 bp at6 iV (d5 (N (H as5)) iW)
def qw:=d6 63 at2 qu (d5 (O (H as5)) qv)
def qx:=d6 br (O (I ak5)) qq (d5 (N (F as5)) qw)
def qy:=d6 bl at7 qd (d5 (O (F as5)) qx)
abbrev am6:=I (H c8)
def qz:=d6 bx (O (I ai3)) qb (d5 (N (I am6)) qy)
def q10:=d6 bn at5 qa (d5 (O (I am6)) qz)
def q11:=d6 bq (O (G ai3)) zY (d5 (N (G am6)) q10)
def q12:=d6 bo at3 Vt (d5 (N (G aj3)) q11)
def F6:=r6 (j4 q12)
def F7:=b4 (O (G am6)) J4
def Yj:=b4 (N (H am6)) E8
set_option maxHeartbeats 0 in
lemma fZ:a4 dx mx ml bv dv zl 10 af5 Kd zw=true:=by decide +kernel
def kA:=c6 zw af5 (b9 (I (F b8)) (H (F (H e9)))) (E (V 4091 F6) (E (V 4091 O7) (E (V 4091 F7) (E (V 4091 Y9) (E (V 4091 C1) (E (V 4091 E7) (E (V 4091 z5) (E (V 4091 C2) (E (V 4091 Yj) (E (V 4091 O8) (E (V 4091 Q5) (E v4 (E Uf Z))))))))))))) fZ
def kB:=c6 X [bR,bx,bq,bo,bn] (b9 (I (F b8)) (F (F (H e9)))) (E (b5 F6) (E (b5 O7) (E (b5 F7) (E (b5 Y9) (E (b5 C1) (E (b5 E7) (E (b5 z5) (E (b5 C2) (E (b5 Yj) (E (b5 O8) (E (b5 Q5) Z))))))))))) (H (H o5))
def q13:=d6 bR at1 kA (d5 (O (H am6)) kB)
def q14:=d6 bx (O (I ai3)) zX (d5 (N (I am6)) q13)
def q15:=d6 bo at3 zV (d5 (N (F am6)) q14)
def q16:=d6 bq (O (G ai3)) zT (d5 (O (F am6)) q15)
def q17:=d6 bn at5 zS (d5 (O (H aj6)) q16)
def Fm:=r6 (j4 q17)
abbrev al7:=G (H c8)
def Yk:=b4 (N (I al7)) Fm
def q18:=c6 ad5 ah3 (b9 (O am5) (I (I (F e9)))) (E (a3 (O (I al7)) Ya) (E (a3 (N (H aj4)) Ce) (E (a3 (N (H aj4)) Fg) (E (V 3807 Yk) Z)))) (F (H o5))
def q19:=d7 ab2 (O (H (H k0))) (E Fn Z) (I (F o5))
def q1a:=c6 ab2 af4 (b9 (O am5) (G (I (F e9)))) (E q19 Z) (G (F o5))
def Yl:=Y (N (G al7)) Z4
def q1b:=c6 aa9 ah2 (b9 (O am5) (H (I (F e9)))) (E Yl Z) (H (F o5))
def Ym:=Y (O (G al7)) P9
def jB:=c6 aa6 [] (b9 (O ak6) (F (I (F e9)))) (E (V 3831 F6) (E (V 3831 t5) (E (V 3831 J5) (E (a3 (O (I ak4)) Ef) (E (V 3831 v2) (E (V 3831 C0) (E (a3 (O (I ak4)) X6) (E Xz Z)))))))) (F (F o5))
def jC:=c6 aa1 [bs] (b9 (O ak6) (I (G (F e9)))) (E (V 4087 F6) (E (V 4087 t5) (E (V 4087 J5) (E Ef (E (V 4087 v2) (E (V 4087 C0) (E X6 Z))))))) (I (I o6))
def q1c:=d6 bs (N (H al7)) jB (d5 (N (H al5)) jC)
def q1d:=Y (O (H al7)) Em
def q1e:=c6 aa3 [br] (b9 (O ak6) (G (G (F e9)))) (E Fl (E q1d Z)) (G (I o6))
def q1f:=c6 aa2 ah3 (b9 (O ak6) (H (G (F e9)))) (E Fg (E Ye Z)) (H (I o6))
def Yn:=Y (N (F al7)) G2
set_option maxHeartbeats 0 in
lemma fV:a4 dm jk jg bv co 0x8a39249618a0 10 af4 Jo aa9=true:=by decide +kernel
abbrev an1:=H (H c8)
def iZ:=c6 aa9 af4 (b9 (O ak6) (F (G (F e9)))) (E (a3 (O (F al7)) Fk) (E (V 3823 x6) (E (V 3823 J4) (E (a3 (O (F al7)) Yn) (E (V 3823 C3) (E (V 3823 Q6) (E (a3 (O (F al7)) X5) (E (a3 (N (I an1)) Q3) Z)))))))) fV
def jA:=c6 zz [63,br,bl,bs] (b9 (O ak6) (I (H (F e9)))) (E Fk (E (V 4079 x6) (E (V 4079 J4) (E Yn (E (V 4079 C3) (E (V 4079 Q6) (E X5 Z))))))) (F (I o6))
def q1g:=d6 bs (O (I an1)) iZ (d5 (N (G an1)) jA)
def Z5:=b4 (O (G an1)) I0
set_option maxHeartbeats 0 in
lemma fW:a4 dm jk jg bv dv zm 10 ah1 Jt aa0=true:=by decide +kernel
def jG:=c6 aa0 ah1 (b9 (O ak6) (G (H (F e9)))) (E (V 3839 F6) (E (V 3839 t5) (E (V 3839 x6) (E (V 3839 J4) (E (V 3839 J5) (E (V 3839 E5) (E (V 3839 Z5) (E (V 3839 C3) (E (V 3839 v2) (E (V 3839 Dz) (E (V 3839 Q6) (E Gh (E Q3 Z))))))))))))) fW
def jH:=c6 X [63,br,bp,bl,bs] (b9 (O ak6) (H (H (F e9)))) (E (b5 F6) (E (b5 t5) (E (b5 x6) (E (b5 J4) (E (b5 J5) (E (b5 E5) (E (b5 Z5) (E (b5 C3) (E (b5 v2) (E (b5 Dz) (E (b5 Q6) Z))))))))))) (I (G o6))
def q1h:=d6 bs at4 jG (d5 (N (H an1)) jH)
def q1i:=d6 bp at6 q1g (d5 (O (H an1)) q1h)
def q1j:=d6 bl at7 q1f (d5 (N (F an1)) q1i)
def q1k:=d6 63 at2 q1e (d5 (O (F an1)) q1j)
def q1l:=d6 br (O (I ak5)) q1c (d5 (N (G aj7)) q1k)
def q1m:=r6 (j4 q1l)
abbrev as6:=F (H c8)
def Z6:=b4 (N (I as6)) J9
def Fo:=b4 (O (I as6)) Eq
def jI:=c6 zw [] (b9 (N (H (F b8))) (F (H (F e9)))) (E (V 4091 Q9) (E (V 4091 v3) (E (V 4091 Z6) (E (V 4091 P2) (E (V 4091 J9) (E (V 4091 C7) (E (V 4091 J7) (E (V 4091 Fo) (E (V 4091 Et) (E Ui Z)))))))))) (G (G o6))
def lD:=c6 aa2 [bR] (b9 (N (H (F b8))) (I (F (F e9)))) (E (V 4063 Q9) (E (V 4063 v3) (E (V 4063 Z6) (E (V 4063 P2) (E Xi (E (V 4063 C7) (E (V 4063 J7) (E (V 4063 Fo) (E (V 4063 Et) Z))))))))) (H (G o6))
set_option maxHeartbeats 0 in
lemma gD:a4 ie xm vd bv cy 0x219649228a28e0 9 [bR,bl] Kx X=true:=by decide +kernel
def lE:=c6 X [bR,bl] (b9 (N (H (F b8))) (G (F (F e9)))) (E (b5 Q9) (E (b5 v3) (E (b5 Z6) (E (b5 P2) (E (b5 J9) (E (b5 C7) (E (b5 J7) (E (b5 Fo) (E (b5 Et) Z))))))))) gD
def jJ:=d6 bl at7 lD (d5 (N (G as6)) lE)
def jK:=d6 bR at1 jI (d5 (O (G as6)) jJ)
def Fp:=r6 (j4 jK)
def Fq:=b4 (N (H as6)) Fp
def q1n:=Y (O (H as6)) x8
def Yo:=b4 (N (F as6)) Ea
def iJ:=b4 (O (F as6)) O8
set_option maxHeartbeats 0 in
lemma mY:a4 dw mv md bL gv uc 13 [63,bR,br,bp,bl] Sd aa0=true:=by decide +kernel
def q1o:=c6 aa0 [63,bR,br,bp,bl] (b9 (O am5) (H (F (F e9)))) (E Ym (E Ya (E Wz (E (V 3839 F1) (E (V 3839 Yk) (E Ek (E (V 3839 q1m) (E Wk (E Xt (E Y4 (E Eh (E Q3 (E Ej (E (V 3839 Fq) (E q1n (E (V 3839 v2) (E (V 3839 I4) (E (V 3839 Yo) (E (V 3839 O9) (E (V 3839 iJ) Z)))))))))))))))))))) mY
abbrev as7:=I (F c8)
def q1p:=d6 bp (N (F am3)) q1b (d5 (N (I as7)) q1o)
def q1q:=d6 bR (O (F am3)) q1a (d5 (O (I as7)) q1p)
def q1r:=d6 bl (N (G al2)) q18 (d5 (N (F an1)) q1q)
def q1s:=d6 br (N (G as7)) zQ (d5 (O (G as7)) q1r)
def q1t:=d6 63 (N (I al2)) zN (d5 (N (I ak2)) q1s)
def Fr:=j4 q1t
lemma q1u:e3 c5 ab7 14 ab7:=h8 g7 h9 (N (H as7)) (a3 (O (G aj9)) Fr)
lemma q1v:e3 c5 ab2 14 ab2:=h8 g7 h9 (O (H as7)) Fn
lemma q1w:e3 c5 aa9 14 aa9:=h8 g7 h9 (N (F as7)) Yl
lemma q1x:e3 c5 aa6 14 aa6:=h8 g7 h9 (O (F as7)) Z4
abbrev as8:=G (F c8)
lemma q1y:e3 c5 ad5 14 ad5:=h8 g7 h9 (N (I as8)) (a3 (O (I al7)) Fr)
lemma q1z:e3 c5 aa0 14 aa0:=h8 g7 h9 (O (I as8)) Fr
def q1A:=Y (N (G as8)) Xv
def q1B:=Y (O (G as8)) x8
def q1C:=m0 (N (F (H k0))) (E x7 (E Z0 Z)) (F (G o6))
def q1D:=b4 (N (H as8)) q1C
set_option maxHeartbeats 0 in
lemma mZ:a4 ky 15435112961 18371106270 cb li zh 12 [] Sf zu=true:=by decide +kernel
def K0:=d7 zu (O (F (H k0))) (E Cr (E W7 (E W2 (E En (E Em (E Dr (E q1A (E x8 (E Tt (E q1B (E Do (E (V 4031 Cy) (E (V 4031 Z0) (E (V 4031 q1D) Z)))))))))))))) mZ
lemma q1E:e3 c5 ab5 14 ab5:=h8 g7 h9 (O (H as8)) (a3 (N (G aj4)) K0)
lemma q1F:e3 c5 ad2 14 ad2:=h8 g7 h9 (N (F as8)) (a3 (O (F as8)) K0)
abbrev as9:=H (F c8)
lemma q1G:e3 c5 ac2 14 ac2:=h8 g7 h9 (N (I as9)) (a3 (O (I as9)) K0)
lemma q1H:e3 c5 (B 4015) 14 (B 4015):=h8 g7 h9 (N (G as9)) (a3 (O (G as9)) K0)
def q1I:=d7 aa6 (N (I (F k0))) (E Z4 Z) (I (H o6))
def q1J:=Y (N (H as9)) q1I
lemma q1K:e3 c5 ac6 14 ac6:=h8 g7 h9 (O (H as9)) q1J
lemma q1L:e3 c5 aa8 14 aa8:=h8 g7 h9 (N (F as9)) (a3 (O (I ak3)) K0)
lemma q1M:e3 c5 zu 14 zu:=h8 g7 h9 (O (F as9)) K0
abbrev at0:=F (F c8)
lemma q1N:e3 c5 zv 14 zv:=h8 g7 h9 (N (I at0)) Xl
def q1O:=Y (O (I at0)) Cs
def q1P:=Y (N (G at0)) Dw
def Fs:=Y (O (G at0)) X4
abbrev Lu:=l5 c5 dt Sh aa3
abbrev mA:=B5 c5 dt gl bu ci
abbrev nG:List h7:=[⟨0,Nat.sub 0x24924965965 (f1 Lu),Lu⟩]
lemma nA:nG.all (mA 14)=true:=by decide +kernel
lemma q1Q:e3 c5 aa3 14 aa3:=D3 (b9 (O al0) (F (F (F e9)))) (E q1O (E Tu (E Wy (E q1P (E Fs (E Fl (E Tq Z))))))) nA
lemma q1R:e3 c5 zw 14 zw:=h8 g7 h9 (N (H at0)) Ec
def Yp:=Y (O (H at0)) Ck
def Yq:=Y (N (F at0)) Yp
def Yr:=Y (O (F at0)) Yq
def q1S:=Y (N (I (I e2))) Yr
def Fu:=Y (N (O (I (I e2)))) Ft
def Fv:=Y (O (O (I (I e2)))) Gp
abbrev aj1:=G (I e2)
def Bz:=b4 (I aj1) yH
def jD:=c6 ac1 [] (b9 (O (H (F b8))) (I (I j9))) (E (a3 (G aj1) Fu) (E (a3 (G aj1) R0) (E (a3 (G aj1) R1) (E (a3 (G aj1) W9) (E (a3 (G aj1) Fv) (E (a3 (G aj1) G2) (E (a3 (G aj1) Z7) (E (a3 (G aj1) S0) (E (V 2031 Bz) (E (a3 (H aj1) Q1) Z)))))))))) (G (H o6))
def kV:=c6 ac8 [bn] (b9 (O (H (F b8))) (N (G (I j9)))) (E (a3 (F aj1) Fu) (E (a3 (F aj1) R0) (E (a3 (F aj1) R1) (E (a3 (F aj1) W9) (E (a3 (F aj1) Fv) (E (a3 (F aj1) G2) (E (a3 (F aj1) Z7) (E (a3 (F aj1) S0) (E (a3 (N (G al1)) C9) (E (V 3951 Bz) Z)))))))))) (H (H o6))
set_option maxHeartbeats 0 in
lemma gC:a4 gj wq vi bw cy 0x24924924924921 9 [bq,bn] Ks zz=true:=by decide +kernel
def kW:=c6 zz [bq,bn] (b9 (O (H (F b8))) (O (G (I j9)))) (E Fu (E R0 (E R1 (E W9 (E Fv (E G2 (E Z7 (E S0 (E (V 4079 Bz) Z))))))))) gC
def jE:=d6 bq (I (H (I e2))) kV (d5 (O (F am6)) kW)
def jF:=d6 bn (G (H (I e2))) jD (d5 (O (H aj6)) jE)
def Ys:=j4 jF
def Yt:=b4 (H (H (I e2))) Fm
def q1T:=Y (F (H (I e2))) Ee
def q1U:=d7 zz (O (I (F k0))) (E q1T Z) (F (H o6))
def Yu:=d7 zy (N (G (F k0))) (E Ur (E Vx Z)) (I (F o6))
def q1V:=Y (I (F (I e2))) Yu
abbrev ai8:=F (F b8)
def q1W:=c6 St [] (b9 (N ai8) (N (H (I j9)))) (E q1V Z) (G (F o6))
def q1X:=c6 zt [bn] (b9 (N ai8) (O (H (I j9)))) (E Cp (E Cq Z)) (H (F o6))
def q1Y:=c6 aa0 [bo,bn] (b9 (N ai8) (N (F (I j9)))) (E R5 (E We Z)) (F (F o6))
def q1Z:=c6 zy [bs,bo,bn] (b9 (N ai8) (O (F (I j9)))) (E Yu Z) (I (I o7))
def q20:=c6 zu ag9 (b9 (N ai8) (I (G j9))) (E En (E W7 Z)) (G (I o7))
def q21:=c6 aa2 ag3 (b9 (N ai8) (N (G (G j9)))) (E Ct Z) (H (I o7))
def q22:=d7 zt (O (G (F k0))) (E Vb (E z3 (E X1 (E (V 3583 x7) (E pO Z))))) (F (I o7))
def q23:=Y (G (F (I e2))) q22
def iP:=Y (H (F (I e2))) Ff
def q24:=c6 zz af6 (b9 (N ai8) (O (G (G j9)))) (E Yv (E (V 4079 x6) (E Fw (E iP Z)))) (I (G o7))
def q25:=c6 zw ae9 (b9 (N ai8) (N (H (G j9)))) (E P4 Z) (G (G o7))
def q26:=Y (F (F (I e2))) F9
def Fx:=b4 (N (I (G e2))) Ey
def Fy:=b4 (N (O (I (G e2)))) Fx
set_option maxHeartbeats 0 in
lemma nB:a4 cz fz fq cb cj 0x9258a28a69a6965 11 ae6 Su zv=true:=by decide +kernel
def q27:=c6 zv ae6 (b9 (N ai8) (O (H (G j9)))) (E (V 4093 z7) (E (V 4093 Ex) (E Yw (E q26 (E Y5 (E Fi (E (V 4093 Wd) (E (V 4093 Fy) (E (V 4093 By) (E (V 4093 Xx) Z)))))))))) nB
def q28:=c6 aa3 ae3 (b9 (N ai8) (N (F (G j9)))) (E Fs Z) (H (G o7))
def Yx:=b4 (O (O (I (G e2)))) V4
def q29:=b4 (I (G (G e2))) C7
def q2a:=b4 (G (G (G e2))) Fx
def q2b:=m0 (N (H (F k0))) (E Tf (E Yx (E Tg Z))) (F (G o7))
set_option maxHeartbeats 0 in
lemma nC:a4 cz fz fq cb cp xd 11 [63,4032,bR,bp,bl,bx,bs,bo,bt,bn] Sx X=true:=by decide +kernel
def q2c:=c6 X [63,4032,bR,bp,bl,bx,bs,bo,bt,bn] (b9 (N ai8) (O (F (G j9)))) (E (b5 x6) (E (b5 Fj) (E (b5 Fx) (E (b5 Fy) (E (b5 I6) (E (b5 V4) (E (b5 z7) (E (b5 Ex) (E (b5 w6) (E (b5 De) (E (b5 q8) (E (b5 Eu) (E (b5 V8) (E (b5 Yx) (E (b5 q29) (E (b5 Ea) (E (b5 q2a) (E (b5 q2b) Z)))))))))))))))))) nC
def q2d:=d6 63 at2 q28 (d5 (H (G (G e2))) q2c)
def q2e:=d6 4032 (O (G ai5)) q27 (d5 (F (G (G e2))) q2d)
def q2f:=d6 bR at1 q25 (d5 (I (H (G e2))) q2e)
def q2g:=d6 bp at6 q24 (d5 (G (H (G e2))) q2f)
def q2h:=d6 bl at7 q21 (d5 (H (H (G e2))) q2g)
def q2i:=d6 bx (O (I ai3)) q20 (d5 (F (H (G e2))) q2h)
def q2j:=d6 bt (O (F am4)) q1Z (d5 (I (F (G e2))) q2i)
def q2k:=d6 bs at4 q1Y (d5 (G (F (G e2))) q2j)
def q2l:=d6 bo at3 q1X (d5 (H (F (G e2))) q2k)
def q2m:=d6 bn at5 q1W (d5 (O (H aj6)) q2l)
def q2n:=r6 (j4 q2m)
def q2o:=b4 (F (F (G e2))) Z3
def q2p:=b4 (N (I (H e2))) Eu
def F8:=b4 (N (O (I (H e2)))) Db
def Yy:=b4 (O (O (I (H e2)))) q8
def q2q:=b4 (I (G (H e2))) Fb
def iN:=Y (G (G (H e2))) Ff
def iO:=Y (H (G (H e2))) iN
abbrev Iy:=l5 c5 dt Ja zz
abbrev fM:=B5 c5 dt gl bu li
abbrev gH:List h7:=[⟨0,Nat.sub zg (f1 Iy),Iy⟩]
set_option maxHeartbeats 0 in
lemma fQ:gH.all (fM 14)=true:=by decide +kernel
lemma gJ:e3 c5 zz 14 zz:=D3 (b9 (O al0) (I (H j9))) (E Cg (E q1S (E Yr (E Ys (E (V 4079 F1) (E (V 4079 Yt) (E q1U (E (V 4079 x6) (E Fw (E (V 4079 I4) (E Ft (E iO (E Uq (E (V 4079 C6) Z)))))))))))))) fQ
def gK:=Y (F (G (H e2))) Ys
def U6:=b4 (I (H (H e2))) q2o
def Lm:=b4 (G (H (H e2))) F5
def Ln:=b4 (H (H (H e2))) Ub
def Lo:=b4 (F (H (H e2))) Ua
set_option maxHeartbeats 0 in
lemma gA:a4 rr xl vc cm gv ud 11 [] Kf aa1=true:=by decide +kernel
def kC:=c6 aa1 [] (O (H (F k0))) (E (V 4087 F1) (E (V 4087 t5) (E (V 4087 U6) (E (V 4087 W6) (E (V 4087 Lm) (E (V 4087 z6) (E (V 4087 Fq) (E (V 4087 Fp) (E (V 4087 Q4) (E (V 4087 E5) (E (V 4087 C0) (E (V 4087 Ln) (E (V 4087 Yy) (E (V 4087 Z5) (E (V 4087 Lo) (E (V 4087 Er) (E (V 4087 Es) (E K4 (E Dk (E Uw Z)))))))))))))))))))) gA
def kD:=c6 X [br] (N (F (F k0))) (E (b5 F1) (E (b5 t5) (E (b5 U6) (E (b5 W6) (E (b5 Lm) (E (b5 z6) (E (b5 Fq) (E (b5 Fp) (E (b5 Q4) (E (b5 E5) (E (b5 C0) (E (b5 Ln) (E (b5 Yy) (E (b5 Z5) (E (b5 Lo) (E (b5 Er) (E (b5 Es) Z))))))))))))))))) (I (H o7))
def kE:=d6 br (O (I ak5)) kC (d5 (N (G aj7)) kD)
def gL:=r6 (j4 kE)
abbrev Iz:=l5 c5 dt Jb aa1
abbrev fN:=B5 c5 dt gl bu ch
abbrev gI:List h7:=[⟨0,Nat.sub 0x9e59659a2924924965 (f1 Iz),Iz⟩]
set_option maxHeartbeats 0 in
lemma fR:gI.all (fN 14)=true:=by decide +kernel
lemma gM:e3 c5 aa1 14 aa1:=D3 (b9 (O al0) (N (G (H j9)))) (E Uv (E Xo (E Yp (E Yq (E Du (E gK (E (V 4087 gL) (E Dk (E (V 4087 F8) (E (V 4087 U6) (E (V 4087 Q9) (E (V 4087 J9) Z)))))))))))) fR
lemma gN:e3 c5 aa2 14 aa2:=h8 g7 h9 (I (F (H e2))) Wh
def gO:=Y (G (F (H e2))) O5
def gP:=c6 aa1 [] (b9 (O ai8) (O (G (H j9)))) (E Du (E gO Z)) (G (H o7))
def gQ:=Y (H (F (H e2))) Aa
def gR:=Y (F (F (H e2))) Gn
def gS:=Y (I (I (F e2))) F2
def gT:=Y (G (I (F e2))) O2
def gU:=Y (H (I (F e2))) K4
def gV:=c6 aa2 [br] (b9 (O ai8) (N (H (H j9)))) (E Aa (E gQ (E gR (E gS (E gT (E q23 (E gU Z))))))) (H (H o7))
def gW:=c6 zw ag2 (b9 (O ai8) (O (H (H j9)))) (E X4 (E P8 Z)) (F (H o7))
def gX:=c6 zv [bR,br,bl] (b9 (O ai8) (N (F (H j9)))) (E G0 (E Eb Z)) (I (F o7))
def gY:=c6 zx ae0 (b9 (O ai8) (O (F (H j9)))) (E O5 Z) (G (F o7))
def gZ:=c6 aa0 ag1 (b9 (O ai8) (N (I (F j9)))) (E Ym Z) (H (F o7))
def hE:=c6 zy af3 (b9 (O ai8) (O (I (F j9)))) (E Dv Z) (F (F o7))
def N3:=b4 (F (I (F e2))) C8
def N4:=b4 (I (G (F e2))) x7
def N5:=b4 (G (G (F e2))) Fb
def iX:=c6 zu ae8 (b9 (O ai8) (N (G (F j9)))) (E (V 4031 t5) (E (V 4031 z4) (E (V 4031 F5) (E (V 4031 N3) (E (V 4031 E9) (E (V 4031 F7) (E (V 4031 z6) (E (V 4031 F8) (E (V 4031 F3) (E (V 4031 C8) (E (V 4031 N4) (E (V 4031 v3) (E (V 4031 w7) (E (V 4031 F0) (E (V 4031 z7) (E (V 4031 J6) (E (V 4031 N5) (E Dr Z)))))))))))))))))) (I N6)
def kT:=c6 St ae5 (b9 (O ai8) (O (G (F j9)))) (E (V 2047 t5) (E (V 2047 z4) (E (V 2047 F5) (E (V 2047 N3) (E (V 2047 E9) (E (V 2047 F7) (E (V 2047 z6) (E (V 2047 F8) (E (V 2047 F3) (E (V 2047 C8) (E (V 2047 N4) (E (V 2047 v3) (E (V 2047 w7) (E (V 2047 F0) (E (V 2047 z7) (E (V 2047 J6) (E (V 2047 N5) (E Yf Z)))))))))))))))))) (G N6)
def lH:=c6 zt ae2 (b9 (O ai8) (N (H (F j9)))) (E (V 3583 t5) (E (V 3583 z4) (E (V 3583 F5) (E (V 3583 N3) (E (V 3583 E9) (E (V 3583 F7) (E (V 3583 z6) (E (V 3583 F8) (E (V 3583 F3) (E (V 3583 C8) (E (V 3583 N4) (E (V 3583 v3) (E (V 3583 w7) (E (V 3583 F0) (E (V 3583 z7) (E (V 3583 J6) (E (V 3583 N5) (E Dx Z)))))))))))))))))) (H N6)
def lR:=c6 aa3 ad9 (b9 (O ai8) (O (H (F j9)))) (E (V 4094 t5) (E (V 4094 z4) (E (V 4094 F5) (E (V 4094 N3) (E (V 4094 E9) (E (V 4094 F7) (E (V 4094 z6) (E (V 4094 F8) (E (V 4094 F3) (E (V 4094 C8) (E (V 4094 N4) (E (V 4094 v3) (E (V 4094 w7) (E (V 4094 F0) (E (V 4094 z7) (E (V 4094 J6) (E (V 4094 N5) (E Fs Z)))))))))))))))))) (N (F N6))
set_option maxHeartbeats 0 in
lemma gF:a4 cs fd ey ca dz xf 12 [63,4032,bR,br,bl,bx,bq,bs,bo,bt,bn] Lh X=true:=by decide +kernel
def lS:=c6 X [63,4032,bR,br,bl,bx,bq,bs,bo,bt,bn] (b9 (O ai8) (N (F (F j9)))) (E (b5 t5) (E (b5 z4) (E (b5 F5) (E (b5 N3) (E (b5 E9) (E (b5 F7) (E (b5 z6) (E (b5 F8) (E (b5 F3) (E (b5 C8) (E (b5 N4) (E (b5 v3) (E (b5 w7) (E (b5 F0) (E (b5 z7) (E (b5 J6) (E (b5 N5) Z))))))))))))))))) gF
def lI:=d6 63 at2 lR (d5 (H (G (F e2))) lS)
def kU:=d6 bo at3 lH (d5 (F (G (F e2))) lI)
def iY:=d6 bn at5 kT (d5 (I (H (F e2))) kU)
def hH:=d6 bx (O (I ai3)) iX (d5 (G (H (F e2))) iY)
def hJ:=d6 bt (O (F am4)) hE (d5 (H (H (F e2))) hH)
def hQ:=d6 bs at4 gZ (d5 (F (H (F e2))) hJ)
def hU:=d6 bq (O (G ai3)) gY (d5 (I (F (F e2))) hQ)
def hV:=d6 4032 (O (G ai5)) gX (d5 (G (F (F e2))) hU)
def hW:=d6 bR at1 gW (d5 (H (F (F e2))) hV)
def hX:=d6 bl at7 gV (d5 (N (I aj7)) hW)
def hY:=d6 br (O (I ak5)) gP (d5 (N (G aj7)) hX)
def hZ:=r6 (j4 hY)
def iA:=m0 (O (F (F k0))) (E J8 (E Ey Z)) (O (F N6))
def iC:=b4 (F (F (F e2))) F6
def Bw:List J:=[⟨63,0x3ffffffc0000000000000000000ffff,0x7001c001c003c001c001c003c001c001c0038007001c000000010104004100104081011e0f,0x3ffffffc0000000000000000000e1f0,0x7001c001c003c001c001c003c001c001c0038007001fffffffc1010400410010408101e1f0,0x7001c001c003c001c001c003c001c001c0038007001c000000010104004100104081010000,jw,0,jw,0x40001001001040000000041000040041041041041041040040040041041001001041⟩,⟨4032,0xfffc000000000000000000000000ff0000,0xf801e001e003c001e003e003c001e001e003c00780000007803c002081080042081023e2010,0xfffc000000000000000000000000c10000,0xf801e001e003c001e003e003c001e001e003c0078fffc007803c00208108004208102c12010,0xf801e001e003c001e003e003c001e001e003c00780000007803c00208108004208102002010,jt,0,jt,0x41040041000041000000001041001041041041000000001001000040001041000⟩,⟨0x3f000,0x3fffffff0000000000000000000000003fff000000,0x7000e001e001c001e001c001c001e001e00000000000e003801c020400200208001e3c404020,0x3fffffff00000000000000000000000021c3000000,0x7000e001e001c001e001c001c001e001e03fffffff00e003801c0204002002080021c3404020,0x7000e001e001c001e001c001c001e001e00000000000e003801c020400200208000000404020,js,0,js,0x1041041041040041001000041041041040041040001001001000001041040041⟩,⟨0xfc0000,0x3fffffffffffc000000000000000000000000000ffffc000000000,0x18003000e000e000e00060000000000000001c0038003001c0060040800000471c70000800040,0x3fffffffffffc0000000000000000000000000008e38c000000000,0x18003000e000e000e0006003fffffffffffc1c0038003001c006004080000048e38c000800040,0x18003000e000e000e00060000000000000001c0038003001c0060040800000400000000800040,kf,0,kf,0x41040041000001041001040041041040040041000041041041041000040001041040⟩,⟨0x3f000000,0x3fffffffffffc00000000000000000000000000000000003ffff00000000000000,0xe000c0030000000000000000e000e0006000e000c001c00e00180001011c73800080040000080,0x3fffffffffffc0000000000000000000000000000000000238c700000000000000,0xe000c0030003fffffffffffce000e0006000e000c001c00e0018000101238c700080040000080,0xe000c0030000000000000000e000e0006000e000c001c00e00180001010000000080040000080,lj,0,lj,0x41041040041040000040041041041041001001000001041041001041001040041041⟩,⟨0xfc0000000,0xfffffffffffc000000000000000000000000000000000000000003ffffc000000000000000000,0x30003000380030003000380030007000e00300060038e0e2080082002000008100,0xfffffffffffc00000000000000000000000000000000000000000071f1c000000000000000000,0xffffffffffff0003000380030003000380030007000e003000600071f1e080082002000008100,0x30003000380030003000380030007000e003000600000002080082002000008100,jz,0,jz,0x41000000001041001041000040001000000000041041041040040041040041041041⟩,⟨0x41041041,0x7ffc000000000000000000001ff,0x29085221222124412220a42124412220a221244148825212488000820204108104102040201f0,0x7ffc0000000000000000000000f,0x29085221222124412220a42124412220a22124414882521248fffc8202041081041020402000f,0x29085221222124412220a42124412220a22124414882521248800082020410810410204020000,jv,0,jv,0x1041001001000000000040000000041041041040041040040040041001001001041⟩,⟨0x82082082,0x3fffc00000000000000000003fffc0007fff00000000000000fc0000000fc07f000000,0x4011804400000084004400444084404400004088000080440108040001c82100008c043040201,0x3fffc00000000000000000003fffc0007fff00000000000000e000000007003c000000,0x40118047fffc00840044004440844047fffc408ffff08044010804000e082100007003c040201,0x40118044000000840044004440844044000040880000804401080400000821000000000040201,ke,0,ke,0x41040000040040000040041041041041041001041001000001041001041041041041⟩,⟨0x104104104,0xfffc00000000000000000000000000000000000000000000000ff00000000000000000000,0x92220002444449084488488889088488444489109111248892124801f01042020820408080402,0xfffc00000000000000000000000000000000000000000000000e000000000000000000000,0x9222fffe44444908448848888908848844448910911124889212480e001042020820408080402,0x92220002444449084488488889088488444489109111248892124800001042020820408080402,kc,0,kc,0x41000041041001001000000040001000000000000001041040040040000041040001⟩,⟨0x208208208,0xffff0000000000000003fffc0000000000000000000fffc0000003f0000003f00000000ff0000,0x2408880890108810000010100810080810202020000120048070000000741040810c10804,0xffff0000000000000003fffc0000000000000000000fffc0000003800000038000000003e0000,0xffff2408880890108813fffc1010081008081020202fffc1200483800000038410408103e0804,0x2408880890108810000010100810080810202020000120048000000000041040810000804,ju,0,ju,0x41040041040041001000001041041041041041040041041001041040001041040⟩,⟨0x410410410,0x3fffc00000003fffc0003fff800000000000000000000fc003f03f80000000,0x44009000920220000101120220000100900002024401200420110404008c002302180101008,0x3fffc00000003fffc0003fff80000000000000000000070001c01e00000000,0x44009000920223fffd01120223fffd0093fffa0244012004201104040070001c01e00101008,0x440090009202200001011202200001009000020244012004201104040000000000000101008,rn,0,rn,0x41041041041041041041041041040000001041041041041001000000001041040001⟩,⟨cx,0x3fffc00000003fffc0000000000000000003fff800000003f000fc00000000fe00,0x480090011000002110212000002110211020204040808000041220808230008c00102020e000,0x3fffc00000003fffc0000000000000000003fff800000001c00070000000001e00,0x48009001103fffe11021203fffe1102110202040408083fffc12208081c00070001020201e00,0x4800900110000021102120000021102110202040408080000412208080000000001020200000,jx,0,jx,0x40001041001041040041001000041041040040001040001041041041041041041041⟩]
set_option maxHeartbeats 0 in
lemma fG:Bw=l5 c5 dt Jk (B 4095):=by decide +kernel
abbrev fO:=B5 c5 dt gl bu cl
abbrev Bx:List h7:=[⟨0,Nat.sub jr (f1 Bw),Bw⟩]
abbrev u9:=Bx.flatMap (fun s=>w3 c5 bu cl 13 (true,s))
abbrev u7:=fE c5 dt gl bu cl 13
set_option maxHeartbeats 0 in
lemma eS:(u9.take 2).all (u7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eT:((u9.drop 2).take 2).all (u7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eU:((u9.drop 4).take 5).all (u7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eV:((u9.drop 9).take 2).all (u7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eW:((u9.drop 11).take 6).all (u7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eX:((u9.drop 17).take 1).all (u7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eY:((u9.drop 18).take 7).all (u7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eZ:((u9.drop 25).take 4).all (u7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma fA:((u9.drop 29).take 5).all (u7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma fB:((u9.drop 34).take 6).all (u7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eI:(u9.drop 40).all (u7)=true:=by decide +kernel
lemma fJ:u9.all (u7)=true:=q2N eS (A3 eT (A3 eU (A3 eV (A3 eW (A3 eX (A3 eY (A3 eZ (A3 fA (A3 fB eI)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fS:Bx.all (fO 14)=true:=bD c5 dt gl bu cl 11 Bx (by decide +kernel) fJ
lemma iB:e3 c5 (B 4095) 14 (B 4095):=aK fG (b9 (O al0) (O (F (F j9)))) (E (V 4095 F1) (E (V 4095 Fm) (E (V 4095 Yt) (E (V 4095 Xr) (E (V 4095 hZ) (E (V 4095 C5) (E (V 4095 I4) (E (V 4095 z4) (E (V 4095 W4) (E (V 4095 x6) (E (V 4095 E6) (E (V 4095 t5) (E (V 4095 J8) (E (V 4095 J5) (E (V 4095 Z3) (E (V 4095 q2p) (E (V 4095 W6) (E (V 4095 Db) (E (V 4095 F3) (E (V 4095 C8) (E (V 4095 Ew) (E (V 4095 F8) (E (V 4095 Xd) (E (V 4095 E9) (E (V 4095 Da) (E (V 4095 Y9) (E (V 4095 Xw) (E (V 4095 iA) (E (V 4095 I3) (E (V 4095 Q4) (E (V 4095 W3) (E (V 4095 V9) (E (V 4095 F4) (E (V 4095 I9) (E (V 4095 E4) (E (V 4095 w7) (E (V 4095 v3) (E (V 4095 iC) (E (V 4095 q2n) (E (V 4095 Ws) (E (V 4095 Yo) (E (V 4095 q2q) (E (V 4095 Fy) (E (V 4095 z8) (E (V 4095 Z6) (E (V 4095 U6) Z)))))))))))))))))))))))))))))))))))))))))))))) fS
abbrev dZ:List ℕ:=[3069,3070,3067,3055,3063,3039,3071,3581,3582,3579,3567,3575,3551,3583,3965,3966,3963,3951,3959,3935,3967,2045,2046,2043,2031,2039,2015,2047,3837,3838,3835,3823,3831,3807,3839,4029,4030,4027,4015,4023,3999,4031,4093,4094,4091,4079,4087,4063,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eD:d0 c5 g1 gl bu 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cY:(v9 bu 0 0 14 [] c5 (l5 c5 g1 [] X)).all (fun s=>dZ.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dE:u0 c5 14:=dC eD g7 cY (E q2G (E q2L (E nL (E qE (E qO (E qP (E qQ (E qY (E rK (E rL (E rM (E rN (E rO (E rP (E rQ (E rT (E tF (E tI (E tK (E tL (E tP (E wN (E wR (E wS (E wU (E wV (E wW (E yT (E zM (E q1u (E q1v (E q1w (E q1x (E q1y (E q1z (E q1E (E q1F (E q1G (E q1H (E q1K (E q1L (E q1M (E q1N (E q1Q (E q1R (E gJ (E gM (E gN (E iB Z)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Bt g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(15985091105:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j5 c5 (Fz c5) (g2 y9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp eF i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g2 y9 i=0
      . exact Or.inl hx0
      . by_cases hx1:g2 y9 i=c5
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (dI Iu (Nat.le_of_not_lt h))
 have hfin:g2 (M9 C.gates y9) C.output=g1:=by
  rw [← eE,g2,dN,List.map_map]
  congr 1;unfold y9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=T3 (nu2:=1) (dO C.gates hF L1.1 L1.2.1 12 y9 (Fz c5) Iu fH hinv C.output hfin) hs (by rw [aJ];exact hN)
 rw [← L1.2.2] at hb
 exact dE hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem fP (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (15985091105:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124931__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Bu:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[10,11]⟩,⟨.or,[2,3]⟩,⟨.or,[0,10]⟩,⟨.or,[11,13]⟩,⟨.or,[6,15]⟩,⟨.or,[3,4]⟩,⟨.or,[7,14]⟩,⟨.or,[5,9]⟩,⟨.or,[14,16]⟩,⟨.and,[12,17]⟩,⟨.and,[16,18]⟩,⟨.or,[21,22]⟩,⟨.not,[20]⟩,⟨.and,[19,24]⟩,⟨.or,[23,25]⟩],26⟩
theorem fL:PEqualNP.MetaComplexity.FanInTwo Bu:=by
 intro g hg
 simp only [Bu,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124931__k15_aux
open PEqualNP.Outside.V_meta_124931__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124931__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15985091105 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15985091105 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Bu, fL, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => fP C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
