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
namespace PEqualNP.Outside.V_meta_124774__k14_aux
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
lemma aA{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma aB{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma aC{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma aD{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(t:Finset α)(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma aE{α:Type*}[DecidableEq α]{a:α}(s:Finset α){t:Finset α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma aF{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma aG(a b c:ℕ):(a|||b)|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma aH(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma aI(b:Bool):(b||false)=b:=Bool.or_false b
lemma aJ{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃a∈l,p a=true:=List.any_eq_true
lemma aK{α β γ:Type*}{f:β->γ}{g:α->β}:f∘g=fun x=>f (g x):=rfl
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def i4:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>i4 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,i4 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,i4 k (nu - 1) (insert z av))
def k6:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>k6 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,k6 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,k6 u (un - 1) (insert z av0) av)
def Ad (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def o2 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop:=∃ A e:Finset α,Ad bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def h8:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (o2 bop uop false s z s'/\h8 nu zs s') \/
   (0 < nu/\o2 bop uop true s z s'/\h8 (nu - 1) zs s')
variable {bop uop goal}
lemma z4 {k nu1 nu2:ℕ} {av:Finset α} (h:i4 bop uop goal k nu1 av) (e:nu1<=nu2) : i4 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma I8 {k n nu1 nu2:ℕ} {av:Finset α} (h:i4 bop uop goal k nu1 av) (f:k<=n) (e:nu1<=nu2):i4 bop uop goal n nu2 av:=by
 have h1:i4 bop uop goal k nu2 av:=z4 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
lemma z5 {k nu:ℕ} {av1 av2:Finset α} (h:i4 bop uop goal k nu av1) (e:av1 ⊆ av2) : i4 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,i,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨f,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
lemma N2 {u un:ℕ} {av0 av1 av2:Finset α} (h:k6 bop uop u un av0 av1) (e:av2 ⊆ av1):k6 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,a,ha,z,hz,ih tail⟩)
lemma X0 {u un m mn:ℕ} {av0 av:Finset α} (hr:k6 bop uop u un av0 av) (hb:i4 bop uop goal m mn av) : i4 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using z4 (z5 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
lemma V3 {u un:ℕ} {av0 av:Finset α} (h:k6 bop uop u un av0 av) : k6 bop uop (u+1) un av0 av:=Or.inl h
lemma V5 {u un:ℕ} {av0 av:Finset α} (h:k6 bop uop u un av0 av) {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) : k6 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,i,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨e,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨e,x,hx,w,hw,ih tail⟩)
lemma V6 {u un:ℕ} {av0 av:Finset α} (h:k6 bop uop u un av0 av) {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) : k6 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,e,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,e,w,hw,ih tail⟩)
  . have f:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [f] using ih tail⟩)
lemma V1 {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool} (hr:k6 bop uop u un av0 s) (hs:o2 bop uop isU s z s') : k6 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ Finset.subset_union_right
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ aD _ (by simp);have hb:b ∈ s:=e ▸ aD _ (by simp);simpa using N2 (V5 hr ha hb j hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ aD _ (by simp);simpa using N2 (V6 hr ha hz) (Finset.insert_subset_insert z f)
lemma V2 {nu1 nu2:ℕ} {zs:List α} {s:Finset α} (h:h8 bop uop goal nu1 zs s) (i:nu1<=nu2) : h8 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',Or.inl ⟨f,ih e i⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma W8 {k nu:ℕ} {av:Finset α} (h:i4 bop uop goal k nu av) : ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,h8 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le f,t,sub,V2 l (by omega)⟩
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
lemma U5 {nu:ℕ} {zs:List α} {s:Finset α} (h:h8 bop uop goal nu zs s) : i4 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,b,m,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ aD _ (by simp),
     b,e ▸ aD _ (by simp),m,z,hz,z5 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right);rcases k with ⟨a,rfl,hz⟩;exact Or.inr (Or.inr ⟨l,a,e ▸ aD _ (by simp),z,hz,z5 hb i⟩)
lemma m2 {nu:ℕ} {zs:List α} {s:Finset α} (h:h8 bop uop goal nu zs s) : s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (aE _ hm);have ht:=ih j;rw [aC i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [length_cons];omega
  . have i:z ∉ e:=fun hm=>f (aE _ hm);have ht:=ih j;rw [aC i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,length_cons] at hu ⊢;omega
lemma Ft (D:α->Prop) (hd:D goal) (j:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (i:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {zs:List α} {s:Finset α} (h:h8 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,e⟩ |
            ⟨_,⟨A,f,⟨a,rfl,hz⟩,_,rfl,rfl⟩,e⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases j a b w hz hD with ha | hb
      . exact ⟨a,aD _ (by simp),ha⟩
      . exact ⟨b,aD _ (by simp),hb⟩
    . exact ⟨w,aE _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases Finset.mem_insert.mp hw with rfl | hw
    . exact ⟨a,aD _ (by simp),i a w hz hD⟩
    . exact ⟨w,aE _ hw,hD⟩
lemma Fu (D:α->Prop) (hd:D goal) (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {zs:List α} {s:Finset α} (h:h8 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i;rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,aD _ (by simp),ha⟩
      . exact ⟨b,aD _ (by simp),hb⟩
    . exact ⟨w,aE _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
lemma N7 (D:α->Prop) (hd:D goal) (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {zs:List α} {s:Finset α} (h:h8 bop uop goal nu zs s) (hc:s.card=zs.length+1) : ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (aE _ hm);have ht:=m2 j;rw [aC i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [aC i];simp only [length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard';rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,aD _ (by simp),ha⟩
      . exact ⟨b,aD _ (by simp),hb⟩
    . exact ⟨w,aE _ hw,hD⟩
  . have i:z ∉ e:=fun hm=>f (aE _ hm);have ht:=m2 j;rw [aC i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) e;simp only [Finset.card_singleton,length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def E0 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop:=∃ A e:Finset ℕ,Ad bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ e/\s'=insert z e
def k9:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (E0 bop uop false ls s z s'/\k9 nu z zs s') \/
   (0 < nu/\E0 bop uop true ls s z s'/\k9 (nu - 1) z zs s')
variable {bop uop goal}
lemma l8 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:k9 bop uop goal nu ls zs s) : h8 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',Or.inr ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
lemma Ga {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:k9 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) : k9 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,k,l,f,hs,rfl⟩,j⟩ | ⟨_,⟨A,e,k,_,f,hs,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ aE _ hm);have ht:=m2 (l8 j);rw [aC i] at ht;rcases k with ⟨a,b,m,rfl,hz⟩;have hu:=Finset.card_union_le ({a,b}:Finset ℕ) e;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [aC i];rw [hs] at hc;simp only [length_cons] at hc;omega
    exact ⟨insert z e,Or.inl ⟨⟨{a,b},e,⟨a,b,m,rfl,hz⟩,l,f,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ aE _ hm);have ht:=m2 (l8 j);rw [aC i] at ht;rcases k with ⟨a,rfl,_⟩;have hu:=Finset.card_union_le ({a}:Finset ℕ) e;rw [hs] at hc;simp only [Finset.card_singleton,length_cons] at hu hc;omega
lemma Gv {isU1 isU2:Bool} {s0 s1 f7:Finset ℕ} {z1 z2:ℕ} (h1:o2 bop uop isU1 s0 z1 s1) (h2:o2 bop uop isU2 s1 z2 f7) (v:¬ E0 bop uop isU2 z1 s1 z2 f7) : (∃ s' ⊆ s0,o2 bop uop isU1 s' z1 f7) \/ (z2 < z1/\∃ sm,o2 bop uop isU2 s0 z2 sm/\o2 bop uop isU1 sm z1 f7):=by
 rcases h1 with ⟨A1,r1,t,k,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,j,hs1',u⟩;have z:z1≠z2:=fun he=>j (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,j,hs1',u⟩
 have i:z1 ∉ A2:=fun hm=>o (Or.inr (Or.inl hm))
 have z0:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>o (Or.inr (Or.inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _;exact (Finset.mem_union.mp hm).resolve_left i
 let Q:=r2.erase z1
 have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1 ∉ r1:=fun hm=>k (hs0 ▸ aE _ hm)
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
def B9:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\B9 xs ys)
 | _,_=>False
lemma Fz (pfx:List ℕ) {xs ys:List ℕ} (h:B9 xs ys) : B9 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Hh:∀ (t:ℕ) (P:List ℕ->Prop), (∃ xs,xs.length=t/\P xs) -> ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ B9 ys xs:=by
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
def p5 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (o2 bop uop false s0 z sm/\p5 bop uop un zs sm s) \/
   (0 < un/\o2 bop uop true s0 z sm/\p5 bop uop (un - 1) zs sm s)
lemma Gm {u1 u2:ℕ} {p q:List ℕ} {s0 s1 f7:Finset ℕ} (h1:p5 bop uop u1 p s0 s1) (h2:p5 bop uop u2 q s1 f7) : p5 bop uop (u1+u2) (p++q) s0 f7:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Gw {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 f7:Finset ℕ} {z:ℕ} (h1:p5 bop uop un p s0 s1) (h2:o2 bop uop isU s1 z f7) : p5 bop uop (un+isU.toNat) (p++[z]) s0 f7:=by
 apply Gm h1
 cases isU with
 | false=>exact ⟨f7,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨f7,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Fm {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ} (h1:p5 bop uop u1 p s0 s1) (h2:h8 bop uop goal u2 q s1) : h8 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Fw {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ} (j:s0 ⊆ av0) (h:p5 bop uop un p s0 s) : k6 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 f7:Finset ℕ),
   k6 bop uop u un0 av0 s1->p5 bop uop un1 p s1 f7 ->
   k6 bop uop (u+p.length) (un0+un1) av0 f7:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 f7 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 f7 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=V1 hr i;have res:=ih (u+1) un0 un1 sm f7 (by simpa using hr') f;simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=V1 hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm f7 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma Fo:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ), p5 bop uop un (L++[z1]) s_cur s -> ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ), u_prev+isU1.toNat=un/\p5 bop uop u_prev L s_cur s_prev/\o2 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr;simp only [List.nil_append] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨k,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr;rcases hr with ⟨sm,⟨j,e⟩ | ⟨k,j,e⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp un z1 sm s e;exact ⟨isU1,u_prev,s_prev,h,⟨sm,Or.inl ⟨j,f⟩⟩,i⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp (un - 1) z1 sm s e;exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,Or.inr ⟨Nat.zero_lt_succ _,j,by simpa using f⟩⟩,i⟩
lemma Gk {i t:ℕ} {av0 s0:Finset ℕ} {f:List ℕ} (hs0:s0 ⊆ av0) (u:∀ zs,zs.length < t->∀ s ⊆ av0,¬ h8 bop uop goal i zs s) (r:∀ ys,ys.length=t->(∃ s' ⊆ av0,h8 bop uop goal i ys s')->¬ B9 ys f) : ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ), un_pfx+nu_sfx<=i -> pfx++sfx=f -> f.length=t -> p5 bop uop un_pfx pfx s0 s -> h8 bop uop goal nu_sfx sfx s -> k9 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ zd;exact zd
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum h n p zd
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl<=nu_sfx ->
    o2 bop uop isU2 s z2 s_next ->
    h8 bop uop goal nu_tl sfx s_next ->
    E0 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    k9 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 k e
   have zf:E0 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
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
      Fo prev_rev.reverse un_pfx z1 s0 s (hp ▸ p)
     rcases Gv zl k zo with ⟨s',hs'sub,j⟩ | ⟨zr,sm,y,x⟩
     . have ze:k6 bop uop prev_rev.reverse.length u_prev av0 s' :=
        N2 (Fw hs0 m) hs'sub
       have o:h8 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨j,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,j,by simpa using e⟩⟩
       have zj:i4 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using U5 o
       have za:i4 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) i av0 :=
        z4 (X0 ze zj) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zm,zc⟩:=W8 za
       have zh:zs'.length < t:=by
        rw [<- h,hp] at n;simp only [length_append,length_cons,length_nil] at n;omega
       exact u zs' zh s_w zm zc
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have q:h8 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:h8 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨x,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,x,by simpa using e⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,Or.inl ⟨y,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,y,by simpa using h1⟩⟩
       have z0:h8 bop uop goal i ys s0 :=
        V2 (Fm m q) (by omega)
       have z:ys.length=t:=by
        rw [<- h,hp] at n;simp only [ys,length_append,length_cons,length_nil] at n ⊢;omega
       have zp:B9 ys f:=by
        have zt:f=prev_rev.reverse++(z1::z2::sfx):=by rw [<- h,hp];simp
        rw [zt];exact Fz prev_rev.reverse (Or.inl zr)
       exact r ys z ⟨s0,hs0,z0⟩ zp
   have hreach':p5 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Gw p k;have heq':(pfx++[z2])++sfx=f:=by simpa [ax] using h
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have l:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' n hreach' e;rw [hlast'] at l;exact ⟨zf,l⟩
  rcases zd with ⟨s_next,⟨k,e⟩ | ⟨zn,k,e⟩⟩
  . obtain ⟨zg,v⟩:=mk_step false nu_sfx s_next (by simp) k e;exact ⟨s_next,Or.inl ⟨zg,v⟩⟩
  . obtain ⟨zg,v⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) k e;exact ⟨s_next,Or.inr ⟨zn,zg,v⟩⟩
lemma Gz {k nu:ℕ} {av0:Finset ℕ} (h:i4 bop uop goal k nu av0) : ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ av0,k9 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨n,r,s0,hs0,m⟩:=W8 h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,h8 bop uop goal nu zs s :=
  ⟨n.length,n,rfl,s0,hs0,m⟩
 let t:=Nat.find l
 have p:t<=k:=le_trans (Nat.find_min' l ⟨n,rfl,s0,hs0,m⟩) r;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,h8 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ h8 bop uop goal nu zs s:=by
  intro zs u s hs o;exact Nat.find_min l u ⟨zs,rfl,s,hs,o⟩
 obtain ⟨zs,e,⟨s,hs,o⟩,i⟩ :=
  Hh t (fun xs=>∃ s ⊆ av0,h8 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ p,s,hs,?_⟩;have q:=Gk hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ o;simpa using q
end Por
section Lists
lemma It {β:Type} (L:List β) (f:β->Bool) (c:ℕ) (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma Je {β:Type} (L:List β) (f:β->Bool) (s c:ℕ) (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) : (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma Fk {β:Type} {L:List β} {f:β->Bool} {c:ℕ} (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 It L f c h1 h2
lemma t7 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ} (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) : (L.drop s).all f=true :=
 Je L f s c h1 h2
lemma b4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
lemma Iv {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma I0 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α} (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) : ∃ a,ws=[a]/\f a=goal:=by
 have hc:=aF hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Z6 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) : ∃ l0 l1 e,ws=l0++(a::(l1++(b::e)))\/ws=l0++(b::(l1++(a::e))):=by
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
lemma g6 (a b:ℕ):land a b=a&&&b:=rfl
lemma g8 (a b:ℕ):lor a b=a|||b:=rfl
lemma o6 (a b:ℕ):xor a b=a^^^b:=rfl
lemma c6 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma J2 (x l:ℕ):a5 x l=(x/64^l) % 64:=by
 unfold a5;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma m7 (x:ℕ):a5 x 0=x % 64:=by rw [J2];simp
lemma m6 (x l:ℕ):a5 x (l+1)=a5 (x/64) l:=by
 rw [J2,J2,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma q9 (x y l:ℕ):a5 (x&&&y) l=a5 x l&&&a5 y l:=by
 unfold a5;apply aq;intro r;simp only [aj,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma m8 (x y l:ℕ):a5 (x|||y) l=a5 x l|||a5 y l:=by
 unfold a5;apply aq;intro r;simp only [aj,ak,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma N3:∀ (L x y:ℕ),x < 64^L->y < 64^L -> (∀ l < L,a5 x l+a5 y l < 64) -> x+y < 64^L/\∀ l < L,a5 (x+y) l=a5 x l+a5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64+y % 64 < 64:=by simpa [m7] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,a5 (x/64) l+a5 (y/64) l < 64:=fun l hl=>by
   simpa [m6] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [m7,m7,m7,i]
    | succ l=>rw [m6,m6,m6,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma j9:∀ (L x y:ℕ),x < 64^L->y < 64^L -> (∀ l < L,a5 y l<=a5 x l) -> x - y < 64^L/\∀ l < L,a5 (x - y) l=a5 x l - a5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:y % 64<=x % 64:=by simpa [m7] using j 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,a5 (y/64) l<=a5 (x/64) l:=fun l hl=>by
   simpa [m6] using j (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e
  have hge_div:y/64<=x/64:=by
   by_contra p
   have q:x/64 < y/64:=Nat.lt_of_not_le p
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a5 b l<=a5 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha);have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb);have hhd:b % 64<=a % 64:=by simpa [m7] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [m6] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have m:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [m7,m7,m7,i]
  | succ l=>rw [m6,m6,m6,m];exact f l (Nat.lt_of_succ_lt_succ hl)
def e3:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*e3 L
def j2 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j2 K rest
lemma q7:∀ (L x:ℕ),x < 64^L -> (x&&&e3 L=e3 L<->∀ l < L,32<=a5 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [e3]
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
  rw [f];unfold e3;have hm:(32+64*e3 L) % 64=32:=by omega
  have hd:(32+64*e3 L)/64=e3 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [m7];exact h0
    | succ l=>rw [m6];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [m7] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [m6] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma I3 (K:ℕ) (lanes:List (ℕ×ℕ)) (hK:K<=30) (i:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) : j2 K lanes < 64^lanes.length /\ ∀ l < lanes.length,a5 (j2 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j2],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j2;refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [m7];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [m6];have h:((32+K - p.2)+64*j2 K e)/64=j2 K e:=by omega
     rw [h];simpa [List.getD_cons_succ] using f l (Nat.lt_of_succ_lt_succ hl)
lemma q6 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Q5 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma J5 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Hl {x y:ℕ} (hx:x<=1) (hy:y<=1) : (x=0/\y=0->(x&&&y)=0/\x+y=0) /\ (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Gs {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) : ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Gy {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) : ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Hm {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) : ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ht {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) : ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma p9 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def l5:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*l5 n
lemma O4 (L:ℕ):l5 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold l5;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma D5 (L l:ℕ) (hl:l < L):a5 (l5 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold l5
  cases l with
  | zero=>rw [m7];omega
  | succ l =>
   rw [m6];have e:(1+64*l5 L)/64=l5 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Fn (L:ℕ):e3 L=32*l5 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold e3 l5;rw [ih];omega
lemma Gu (L:ℕ):shiftRight (e3 L) 5=l5 L:=by
 change (e3 L)>>>5=l5 L;rw [Nat.shiftRight_eq_div_pow,Fn];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma E5 (x y l:ℕ):a5 (x^^^y) l=a5 x l^^^a5 y l:=by
 unfold a5;apply aq;intro r;simp only [aj,au,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma X5 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma W1:∀ (L x y:ℕ),x < 64^L->y < 64^L -> (∀ l < L,a5 x l=a5 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx);have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy);have h0:x % 64=y % 64:=by simpa [m7] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [m6] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Hu {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) : let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Ib {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) : let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma O8 (a b:ℕ):a<=a|||b:=by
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
lemma O3 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aq;intro r;simp only [ak,aj]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact O8 (a&&&b) a
lemma W2 (a b:ℕ):a&&&b<=b:=by
 rw [an];exact O3 b a
end BitPacked
section MaskOps
def c7 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def e7 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i6 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Z2 (M a b:ℕ):c7 M a b=c7 M b a:=by
 simp [c7,an,aH,Finset.pair_comm]
lemma p4 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aq;intro r;simp only [aj]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma q2 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aq;intro r;simp only [aj,ak]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma E1 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aq;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [aj,au] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma w9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aq;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [aj,ak] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma V7 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ} (ha:i6 M' av (a&&&M')) (hb:i6 M' av (b&&&M')) (hz:z ∈ c7 M a b) : i6 M' av (z&&&M') \/ (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ c7 M' a' b'):=by
 simp only [c7,aA,az,aB] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [p4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . simp [ha0] at h0
       . left;rw [ha1,an,p4];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | e
         . simp [hb0] at h0
         . left;rw [hb1,al,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [q2] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,aH,w9 (by rw [al,Nat.and_self])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [hb1,w9 (by rw [al,Nat.and_self])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma V8 {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ} (ha:i6 M' av (a&&&M')) (hz:z ∈ e7 M a) : i6 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ e7 M' a'):=by
 simp only [e7,aA,aB] at hz;rcases hz with ⟨rfl,_⟩;rw [E1 e];rcases ha with ha0 | ha1 | f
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
lemma U4 {M M' target:ℕ} (za:M'&&&M=M') (ze:target&&&M'≠0) (zd:target&&&M'≠M') : ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ), h8 (c7 M) (e7 M) target nu zs s -> (∀ w ∈ s,i6 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>e9 M' w=true)).card<=zs.length /\
    i4 (c7 M') (e7 M') (target&&&M') m nu av:=by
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
   ext x;simp only [aA,aB,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [zg]
  refine ⟨0,by simp [zh],?_⟩;rcases o target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ze
  . exact absurd h1 zd
  . exact hm
 | cons z zs ih =>
  intro nu s av z1 o
  rcases z1 with ⟨s',⟨⟨A,e,⟨a,b,hab,rfl,hz⟩,y,hs,rfl⟩,v⟩ |
            ⟨zf,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,v⟩⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ aE _ hm)
    have f:∀ w ∈ e,i6 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ aE _ hw)
    have r:a ∈ s:=hs ▸ aD _ (by simp);have z2:b ∈ s:=hs ▸ aD _ (by simp);have l:=o a r;have q:=o b z2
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
     . rw [aC (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    have t:e9 M' a=true->e9 M' b=true->e9 M' z=true:=by
     intro k n;rw [q8] at k n ⊢;simp only [c7,aA,az,aB] at hz;rcases hz.1 with rfl | rfl
     . rw [p4];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [q2];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:e9 M' a=true\/e9 M' b=true\/e9 M' z=true
    . have j:i6 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (q8 M' a).mp k with h0 | h1
         . simp only [c7,aA,az,aB] at hz;rcases hz.1 with rfl | rfl
           . rw [p4,h0];left;simp
           . rw [q2,h0,Nat.zero_or];exact q
         . simp only [c7,aA,az,aB] at hz;rcases hz.1 with rfl | rfl
           . rw [p4,h1,an,al,Nat.and_self];exact q
           . rw [q2,h1,aH,w9 (by rw [al,Nat.and_self])];right;left;rfl
       . rcases (q8 M' b).mp n with h0 | h1
         . simp only [c7,aA,az,aB] at hz;rcases hz.1 with rfl | rfl
           . rw [p4,h0];left;simp
           . rw [q2,h0,Nat.or_zero];exact l
         . simp only [c7,aA,az,aB] at hz;rcases hz.1 with rfl | rfl
           . rw [p4,h1,al,Nat.and_self];exact l
           . rw [q2,h1,w9 (by rw [al,Nat.and_self])];right;left;rfl
       . rcases (q8 M' z).mp z0 with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,i6 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z e) av v hinv';refine ⟨m',?_,hb'⟩;simp only [length_cons]
      cases k:e9 M' a <;> cases n:e9 M' b
      . simp only [k,n,false_eq_true,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,false_eq_true,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,false_eq_true,↓reduceIte] at i hcard_s';omega
      . have z0:=t k n;simp only [k,n,z0,↓reduceIte] at i hcard_s';omega
    . push Not at u
      obtain ⟨k,n,z0⟩:=u;have hfa':e9 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':e9 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':e9 M' z=false:=Bool.eq_false_iff.mpr z0;simp only [hfa',hfb',hfz',false_eq_true,↓reduceIte,Nat.add_zero] at i hcard_s';rcases V7 av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z e,i6 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) av v hinv';exact ⟨m',by simp only [length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z e,i6 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ aE _ hm)
    have f:∀ w ∈ e,i6 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ aE _ hw)
    have r:a ∈ s:=hs ▸ aD _ (by simp);have l:=o a r;have zc:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have p:e9 M' z=e9 M' a:=by
     rw [zc,Bool.eq_iff_iff,q8,q8,E1 za];constructor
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
     . rw [aC (fun hm=>zb (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:e9 M' a=true
    . have j:i6 M' av (z&&&M'):=by
       rcases (q8 M' z).mp (p ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z e,i6 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [length_cons];omega,z4 hb' (by omega)⟩
    . rcases V8 za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,i6 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [length_cons];omega,z4 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z e,i6 M' (insert (z&&&M') av) (w&&&M'):=by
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
def u9:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*u9 l
lemma Q1 (l:List Bool) (i:ℕ):(u9 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [u9]
 | cons b l ih =>
  cases i with
  | zero=>simp only [u9,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only [u9];cases b
   . simp
   . simp;omega
lemma Cz (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ad,beq_iff_eq];apply aq;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ac,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def o9 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def o8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma Kv (pairs:List (ℕ×ℕ)) (w:ℕ):o9 pairs w=u9 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (o9 tl w))) (Nat.mul 2 (o9 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [Cz,ih,List.map_cons,u9];cases w.testBit pq.1 <;> simp
lemma Ku (pairs:List (ℕ×ℕ)) (w:ℕ):o8 pairs w=u9 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (o8 tl w))) (Nat.mul 2 (o8 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [Cz,ih,List.map_cons,u9];cases w.testBit pq.2 <;> simp
lemma X3 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) : (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma q1 (pairs:List (ℕ×ℕ)) (w r:ℕ) : (o9 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Kv,Q1,X3]
lemma q0 (pairs:List (ℕ×ℕ)) (w r:ℕ) : (o8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Ku,Q1,X3]
lemma Jm (pairs:List (ℕ×ℕ)) (a b:ℕ):o9 pairs (a&&&b)=o9 pairs a&&&o9 pairs b:=by
 apply aq;intro r;rw [aj,q1,q1,q1]
 split_ifs <;> simp
lemma Jz (pairs:List (ℕ×ℕ)) (a b:ℕ):o9 pairs (a|||b)=o9 pairs a|||o9 pairs b:=by
 apply aq;intro r;rw [ak,q1,q1,q1]
 split_ifs <;> simp
lemma Jk (pairs:List (ℕ×ℕ)) (a b:ℕ):o8 pairs (a&&&b)=o8 pairs a&&&o8 pairs b:=by
 apply aq;intro r;rw [aj,q0,q0,q0]
 split_ifs <;> simp
lemma Ju (pairs:List (ℕ×ℕ)) (a b:ℕ):o8 pairs (a|||b)=o8 pairs a|||o8 pairs b:=by
 apply aq;intro r;rw [ak,q0,q0,q0]
 split_ifs <;> simp
lemma Jn {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) : o9 pairs (M^^^a)=(2^pairs.length - 1)^^^o9 pairs a:=by
 apply aq;intro r;rw [au,ar,q1,q1]
 by_cases hr:r < pairs.length
 . simp [hr,au,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Jl {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) : o8 pairs (M^^^a)=(2^pairs.length - 1)^^^o8 pairs a:=by
 apply aq;intro r;rw [au,ar,q0,q0]
 by_cases hr:r < pairs.length
 . simp [hr,au,hM _ (List.getElem_mem hr)]
 . simp [hr]
def E7 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def Q2 (pq:ℕ×ℕ):Bool:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def q4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Q2 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Q2 (p,q)).map fun q=>(p,q))
lemma O2 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) : pq ∈ q4 M target cells<->pq ∈ E7 M target cells:=by
 simp only [q4,E7,mem_append,List.mem_flatMap,mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Q2 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma P3 (M target:ℕ) (cells:List ℕ) : ∀ pq ∈ q4 M target cells, M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [O2] at e;simp only [E7,List.mem_flatMap,mem_map,List.mem_filter,and_eq_true,Bool.not_eq_true'] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
end Encoding
structure B where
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
structure i1 where
 ls:ℕ
 pz:ℕ
 ws:List B
 deriving DecidableEq
inductive l7 where
 | nil:l7
 | cons:B->ℕ->l7->l7
inductive c8 where
 | nil:c8
 | cons:B->ℕ->ℕ->c8->c8
inductive b6 where
 | nil:b6
 | cons:B->Bool->ℕ->b6->b6
section FastEval
def e2 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def U1 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma a7 (n:ℕ) (f:ℕ->Bool):e2 n f=f n:=rfl
lemma C4 {α:Type} (n:ℕ) (f:ℕ->α):U1 n f=f n:=rfl
lemma b8 (x y:Bool):Bool.rec y true x=(x||y):=by cases x <;> rfl
lemma n0 (x y:Bool):(if x=true then true else y)=(x||y):=by cases x <;> rfl
lemma f4 {c t:Bool} (h:Bool.rec false t c=true) : c=true/\t=true:=by cases c <;> simp_all
lemma f6 {c t:Bool} (hc:c=true) (ht:t=true) : Bool.rec false t c=true:=by rw [hc];exact ht
def g7 (ls a b s:ℕ):Bool:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def y0 (ls a s:ℕ):Bool:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma Jo (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):g7 ls a b s=true:=by
 unfold g7;simp only [c6];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [beq_eq]
 . subst h;simp [beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs <;> simp_all
lemma Iz (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):y0 ls a s=true:=by
 unfold y0;simp only [c6];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs <;> simp_all
lemma m3 (ls a b s:ℕ):g7 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold g7;simp only [c6]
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
def c9 (d:Bool) (w:B):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a8 (d:Bool) (ws:List B):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (c9 d w) ih) ws
lemma x6 (d:Bool):a8 d []=0:=rfl
lemma l9 (d:Bool) (w:B) (ws:List B):a8 d (w::ws)=(c9 d w)|||a8 d ws:=rfl
lemma x0 (d:Bool) (l1 l2:List B):a8 d (l1++l2)=a8 d l1|||a8 d l2:=by
 induction l1 with
 | nil=>simp [x6]
 | cons x xs ih=>simp [l9,ih,aG]
lemma P0 (d:Bool) (l:List B):a8 d l.reverse=a8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [ay,x0,ih,l9,l9,x6,Nat.or_zero,aH]
lemma k0 (d:Bool) (ws:List B) (r:ℕ) :
  (a8 d ws).testBit r=ws.any (fun w=>(c9 d w).testBit r):=by
 induction ws with
 | nil=>simp [x6]
 | cons w ws ih=>simp [l9,ih]
def V (ws:List B):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def Y (ws:List B):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def C3 (d:Bool):List B->List ℕ
 | []=>[]
 | _::tl =>
  let e:=C3 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,f7::_=>lor (c9 d w2) f7::e
  | _,[]=>[0]
lemma If (d:Bool):∀ ws:List B,
  C3 d ws=match ws with | []=>[] | _::tl=>a8 d tl::C3 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold C3
   simp only [ih];rfl
lemma k5 (ws:List B):V ws=a8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (V ws)=lor w.s0 (a8 false ws);rw [ih]
lemma j7 (ws:List B):Y ws=a8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (Y ws)=lor w.s1 (a8 true ws);rw [ih]
def o5:List B->l7
 | []=>.nil
 | w::tl=>.cons w (V tl) (o5 tl)
def d0:List B->c8
 | []=>.nil
 | w::tl=>.cons w (Y tl) (V tl) (d0 tl)
def B8 (l:l7):List B:=l7.rec (motive:=fun _=>List B) [] (fun w _ _ ih=>w::ih) l
def i3 (l:c8):List B:=c8.rec (motive:=fun _=>List B) [] (fun w _ _ _ ih=>w::ih) l
lemma O1 (ws:List B):B8 (o5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::B8 (o5 tl)=w::tl;rw [ih]
lemma j4 (ws:List B):i3 (d0 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::i3 (d0 tl)=w::tl;rw [ih]
def R2 (ws:List B) (k:ℕ->c8->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->c8->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e f tl=>let i:=lor w.s0 e;let h:=lor w.s1 f;k i h (.cons w f e tl)) ws (fun e _ l2=>k e l2)
lemma Z5 (ws:List B) (k:ℕ->c8->Bool) : R2 ws k=k (V ws) (d0 ws):=by
 have go:∀ (l:List B) (k2:ℕ->ℕ->c8->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->c8->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun e f tl =>
      let i:=lor w.s0 e;
      let h:=lor w.s1 f;
       k i h (.cons w f e tl))
    l k2=k2 (V l) (Y l) (d0 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [a7];rfl
 exact go ws (fun e _ l2=>k e l2)
def f0 (pz e:ℕ):List B->b6
 | []=>.nil
 | w::tl=>.cons w (beq (land (sub pz w.c) e) e) (Y tl) (f0 pz e tl)
def m0 (l:b6):List B:=b6.rec (motive:=fun _=>List B) [] (fun w _ _ _ ih=>w::ih) l
lemma m5 (pz e:ℕ) (ws:List B):m0 (f0 pz e ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m0 (f0 pz e tl)=w::tl;rw [ih]
def Ac (pz j:ℕ) (ws:List B) (k:ℕ->b6->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->b6->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun f e tl=>let i:=lor w.s0 f;let h:=lor w.s1 e;Bool.rec (k i h (.cons w false e tl)) (k i h (.cons w true e tl)) (beq (land (sub pz w.c) j) j)) ws (fun f _ l1k=>k f l1k)
lemma Z1 (pz e:ℕ) (ws:List B) (k:ℕ->b6->Bool) : Ac pz e ws k=k (V ws) (f0 pz e ws):=by
 have go:∀ (l:List B) (k2:ℕ->ℕ->b6->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->b6->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun i f tl =>
      let m:=lor w.s0 i;
      let j:=lor w.s1 f;
      Bool.rec
       (k m j (.cons w false f tl))
       (k m j (.cons w true f tl))
       (beq (land (sub pz w.c) e) e))
    l k2=k2 (V l) (Y l) (f0 pz e l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih]
   cases h:beq (land (sub pz w.c) e) e <;> simp only [f0,V,Y,h]
 exact go ws (fun i _ l1k=>k i l1k)
def J8 (ws:List B) (k:ℕ->l7->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->l7->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun e tl=>let ns:=lor w.s0 e;k ns (.cons w e tl))
  ws k
lemma J6 (ws:List B):∀ k,J8 ws k=k (V ws) (o5 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change J8 tl _=_;rw [ih];simp only [a7];rfl
def f3:List B->ℕ
 | []=>0
 | w::tl=>w.s1|||f3 tl
def f8:List B->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f3 tl)|||f8 tl
lemma I9 (l1 l2:List B):f3 (l1++l2)=f3 l1|||f3 l2:=by
 induction l1 with
 | nil=>simp [f3]
 | cons w tl ih=>simp [f3,ih,aG]
lemma P9 (l1 l2:List B):f8 (l1++l2)=(f3 l1&&&f3 l2)|||f8 l1|||f8 l2:=by
 induction l1 with
 | nil=>simp [f3,f8]
 | cons w tl ih =>
  simp only [List.cons_append,f8,f3,I9,ih];apply aq;intro r;simp only [ak,aj]
  cases w.s1.testBit r <;> cases (f3 tl).testBit r <;> cases (f3 l2).testBit r <;> cases (f8 tl).testBit r <;> cases (f8 l2).testBit r <;> rfl
lemma P5 (l:List B):f3 l.reverse=f3 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [ay,I9,ih];simp [f3,aH]
lemma Y1 (l:List B):f8 l.reverse=f8 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [ay,P9,P5,ih];simp only [f3,f8,Nat.or_zero,Nat.and_zero];rw [an,aH]
lemma Y4 (ws:List B) (r:ℕ) :
  (f3 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f3]
 | cons w tl ih=>simp [f3,ih]
lemma I1 (ws:List B) (r:ℕ) : (f8 ws).testBit r=false -> ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f8,ak,aj,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases mem_cons.mp f with rfl | hw1' <;> rcases mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f3 tl).testBit r=true:=by
     rw [Y4,aJ];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f3 tl).testBit r=true:=by
     rw [Y4,aJ];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v0 (ws:List B) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma z6 (ws:List B):∀ s d k, v0 ws s d k=k (s|||f3 ws) (d|||(s&&&f3 ws)|||f8 ws):=by
 induction ws with
 | nil=>intro s d k;simp [v0,f3,f8]
 | cons w tl ih =>
  intro s d k;change v0 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f3,g8,aG]
  . simp only [f3,f8,g8,g6];apply aq;intro r;simp only [ak,aj]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f3 tl).testBit r <;> cases (f8 tl).testBit r <;> rfl
def Z3 (ws:c8) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=c8.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Hw (ws:c8):∀ s d k,Z3 ws s d k=v0 (i3 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def C2 (e:ℕ) (w:B):Bool:=beq (land e w.s0) 0||beq (land e w.a0) 0
def w4 (e:ℕ) (w:B):ℕ:=if beq (land e w.s0) 0 then (if beq (land e w.a0) 0 then w.s1 else w.a0) else w.s0
def m1 (e:ℕ):List B->ℕ
 | []=>0
 | w::tl=>w4 e w|||m1 e tl
lemma O5 (e:ℕ) (l1 l2:List B) : m1 e (l1++l2)=m1 e l1|||m1 e l2:=by
 induction l1 with
 | nil=>simp [m1]
 | cons w tl ih=>simp [m1,ih,aG]
lemma W7 (e:ℕ) (l:List B):m1 e l.reverse=m1 e l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [ay,O5,ih];simp [m1,aH]
lemma Hb (e:ℕ) (ws:List B) (r:ℕ) :
  (m1 e ws).testBit r=ws.any (fun w=>(w4 e w).testBit r):=by
 induction ws with
 | nil=>simp [m1]
 | cons w tl ih=>simp [m1,ih]
def m9 (e:ℕ) (ws:List B) (cov:ℕ) (k:ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->Bool) k (fun w _ ih cov=>Bool.rec (Bool.rec false (ih (lor cov w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws cov
lemma P7 (e:ℕ) (ws:List B):∀ cov k, m9 e ws cov k=(ws.all (C2 e)&&k (cov|||m1 e ws)):=by
 induction ws with
 | nil=>intro cov k;simp [m9,m1]
 | cons w tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (m9 e tl (lor cov w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (m9 e tl (lor cov w.a0) k) (m9 e tl (lor cov w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [c6,ih,all_cons,C2,w4,m1,g8,aG]
  cases beq (land e w.s0) 0 <;> cases beq (land e w.a0) 0 <;> simp
def F1 (e:ℕ) (ws:c8) (cov:ℕ) (k:ℕ->Bool):Bool:=c8.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih cov=>Bool.rec (Bool.rec false (ih (lor cov w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws cov
lemma Hv (e:ℕ) (ws:c8):∀ cov k,F1 e ws cov k=m9 e (i3 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (F1 e tl (lor cov w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (F1 e tl (lor cov w.a0) k) (F1 e tl (lor cov w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
def o4 (m60:ℕ) (ws:List B):Bool:=v0 ws 0 0 fun _ d=>let e:=xor m60 d;m9 e ws 0 fun cov=>beq cov m60
lemma P8 (m60:ℕ) (ws:List B) : o4 m60 ws=(ws.all (C2 (m60^^^f8 ws))&&beq (m1 (m60^^^f8 ws) ws) m60):=by
 unfold o4;rw [z6,P7];simp [o6]
def I6 (m60 j i h:ℕ) (k l:List B) (f:c8):Bool :=
 v0 k i 0 fun s1 d1 =>
 v0 l s1 d1 fun f7 d2 =>
 Z3 f f7 d2 fun _ d3 =>
  let e:=xor m60 d3;
   let go (m:ℕ):Bool :=
    m9 e k m fun c1 =>
    m9 e l c1 fun c2 =>
    F1 e f c2 fun c3=>beq c3 m60
   Bool.rec
    (Bool.rec false (go j) (beq (land e h) 0))
    (Bool.rec (go h) (go i) (beq (land e h) 0))
    (beq (land e j) 0)
def y4 (m60 e f h ks0 ka0:ℕ):Bool:=let o0:=lor e f;Bool.rec (Bool.rec (let o1:=lor e h;Bool.rec (beq (lor o1 ka0) m60) true (beq (lor o1 ks0) m60)) true (beq (lor o0 ka0) m60)) true (beq (lor o0 ks0) m60)
def g1 (f h e:List B):List B:=f.reverse++(h.reverse++e)
lemma I2 (m60:ℕ) (nw:B) (f h:List B) (e:c8) : I6 m60 nw.s0 nw.s1 nw.a0 f h e = o4 m60 (nw::g1 f h (i3 e)):=by
 unfold I6;rw [z6,z6,Hw,z6,P8]
 have j :
   ((((0|||(nw.s1&&&f3 f)|||f8 f) |||
    ((nw.s1|||f3 f)&&&f3 h)|||f8 h) |||
    (((nw.s1|||f3 f)|||f3 h)&&&f3 (i3 e))|||f8 (i3 e))) =
   f8 (nw::g1 f h (i3 e)):=by
  simp only [g1,f8,f3,P9,I9,Y1,P5,g6,g8];apply aq;intro r;simp only [ak,aj,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f3 f).testBit r <;> cases (f8 f).testBit r <;>
  cases (f3 h).testBit r <;> cases (f8 h).testBit r <;>
  cases (f3 (i3 e)).testBit r <;> cases (f8 (i3 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f8 (nw::g1 f h (i3 e)) from congrArg (m60^^^·) j]
 set i:=m60^^^f8 (nw::g1 f h (i3 e))
 simp only [c6,Hv,P7,g1,all_cons,all_append,all_reverse,
  C2,w4,m1,O5,W7,g8,aG,Bool.and_assoc]
 cases beq (land i nw.s0) 0 <;> cases beq (land i nw.a0) 0 <;>
 simp [aG]
def Y8 (ws:b6) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=b6.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Ho (ws:b6):∀ s d k,Y8 ws s d k=v0 (m0 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z8 (e:ℕ) (ws:b6) (cov:ℕ) (k:ℕ->Bool):Bool:=b6.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih cov=>Bool.rec (Bool.rec false (ih (lor cov w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws cov
lemma Hn (e:ℕ) (ws:b6):∀ cov k,z8 e ws cov k=m9 e (m0 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (z8 e tl (lor cov w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (z8 e tl (lor cov w.a0) k) (z8 e tl (lor cov w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
def H8 (m60 n l m:ℕ) (f:B) (j k:List B) (h:b6):Bool :=
 v0 j (lor l f.s1) (land l f.s1) fun s1 d1 =>
 v0 k s1 d1 fun f7 d2 =>
 Y8 h f7 d2 fun _ d3 =>
 let e:=xor m60 d3;
  let go (i:ℕ):Bool :=
   Bool.rec
    (Bool.rec false
     (m9 e j (lor i f.s0) fun c1 =>
      m9 e k c1 fun c2 =>
      z8 e h c2 fun c3=>beq c3 m60)
     (beq (land e f.a0) 0))
    (Bool.rec
     (m9 e j (lor i f.a0) fun c1 =>
      m9 e k c1 fun c2 =>
      z8 e h c2 fun c3=>beq c3 m60)
     (m9 e j (lor i f.s1) fun c1 =>
      m9 e k c1 fun c2 =>
      z8 e h c2 fun c3=>beq c3 m60)
     (beq (land e f.a0) 0))
    (beq (land e f.s0) 0)
  Bool.rec
   (Bool.rec false (go n) (beq (land e m) 0))
   (Bool.rec (go m) (go l) (beq (land e m) 0))
   (beq (land e n) 0)
lemma w7 (m60:ℕ) (nw e:B) (h i:List B) (f:b6) : H8 m60 nw.s0 nw.s1 nw.a0 e h i f = o4 m60 (nw::e::g1 h i (m0 f)):=by
 unfold H8;rw [z6,z6,Ho,z6,P8]
 have k :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f3 h)|||f8 h) |||
    ((lor nw.s1 e.s1|||f3 h)&&&f3 i)|||f8 i) |||
    (((lor nw.s1 e.s1|||f3 h)|||f3 i)&&&f3 (m0 f))|||f8 (m0 f))) =
   f8 (nw::e::g1 h i (m0 f)):=by
  simp only [g1,f8,f3,P9,I9,Y1,P5,g6,g8];apply aq;intro r;simp only [ak,aj]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f3 h).testBit r <;>
  cases (f8 h).testBit r <;> cases (f3 i).testBit r <;> cases (f8 i).testBit r <;>
  cases (f3 (m0 f)).testBit r <;> cases (f8 (m0 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f8 (nw::e::g1 h i (m0 f)) from congrArg (m60^^^·) k]
 set j:=m60^^^f8 (nw::e::g1 h i (m0 f))
 simp only [c6,Hn,P7,g1,all_cons,all_append,all_reverse,
  C2,w4,m1,O5,W7,g8,aG,Bool.and_assoc]
 cases beq (land j nw.s0) 0 <;> cases beq (land j nw.a0) 0 <;>
 cases beq (land j e.s0) 0 <;> cases beq (land j e.a0) 0 <;>
 simp [aG]
def A4 (z:ℕ) (ws:List B):Bool:=List.rec (motive:=fun _=>Bool) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma Ka (z:ℕ) (ws:List B):A4 z ws=(ws.map B.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (A4 z xs) true (beq z x.tt)=_;rw [c6,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def q3 (e z:ℕ) (ws:List B):Bool:=Bool.rec (Bool.rec (Bool.rec true false (A4 z ws)) false (beq z e)) false (beq z 0)
def k3 (z:ℕ) (ws:List B):Bool:=Bool.rec (Bool.rec true false (A4 z ws)) false (beq z 0)
def k4 (e z:ℕ) (ws:List B):Bool:=Bool.rec (Bool.rec true false (A4 z ws)) false (beq z e)
lemma X4 {e z:ℕ} {ws:List B} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map B.tt) : q3 e z ws=true:=by
 unfold q3;simp only [c6,Ka]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map B.tt).contains z=false:=by
  cases h:(ws.map B.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,false_eq_true,↓reduceIte]
lemma Fx {e z:ℕ} {ws:List B} (h:q3 e z ws=true) : k3 z ws=true:=by
 unfold q3 at h;unfold k3;simp only [c6] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:A4 z ws <;> simp_all
lemma Gf {e z:ℕ} {ws:List B} (h:q3 e z ws=true) : k4 e z ws=true:=by
 unfold q3 at h;unfold k4;simp only [c6] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:A4 z ws <;> simp_all
def e0 (xs acc:List B) (k:List B->Bool):Bool:=List.rec (motive:=fun _=>List B->Bool) (fun acc=>k acc) (fun x _ ih acc=>ih (x::acc)) xs acc
lemma j0 (xs:List B):∀ acc k,e0 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change e0 xs (x::acc) k=_;rw [ih];simp
def r7 (target:ℕ) (ws:List B):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
lemma Y9 (target:ℕ) (ws:List B):r7 target ws=(ws.map B.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [r7];rfl
  | cons _ _=>simp [r7]
def r9 (nb:Bool) (target e:ℕ) (ws:List B):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (Bool.rec (beq (lor a.tt b.tt) target) true (beq (land a.tt b.tt) target)) (fun _ _ _=>false) t2) t) ws
def w5 (nb:Bool) (f target e:ℕ) (ws:List B):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) target) true (beq (land a.tt nbw) target)) true (beq (lor na b.tt) target)) true (beq (land na b.tt) target)) true (beq aob e)) true (beq ab e)) nb) true (beq aob target)) true (beq ab target)) true (beq b.tt target)) true (beq a.tt target)) (fun c t3 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) target) true (beq (lor (land b.tt c.tt) a.tt) target)) true (beq (land (lor a.tt c.tt) b.tt) target)) true (beq (lor (land a.tt c.tt) b.tt) target)) true (beq (land aob c.tt) target)) true (beq (lor ab c.tt) target)) true (beq (lor aob c.tt) target)) true (beq (land ab c.tt) target)) true (beq c.tt target)) true (beq b.tt target)) true (beq a.tt target)) (fun _ _ _=>false) t3) t2) t) ws
def f9 (ws:List B):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma u6 (ws:List B):f9 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change f9 _+1=_+1;rw [ih]
def h9 (e tt i j h f l:ℕ) (a b:B) (k:B->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def i0 (e tt i j h f l:ℕ) (a b:B) (k:B->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def Q7 (m m60 e ls pz:ℕ) (f:Bool) (j:ℕ->ℕ->List B->Bool) (ws:List B)
  (a:B) (n l:List B):Bool :=
 let tt:=xor m a.tt;
 Bool.rec false
  (let i:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let h:=lor (lor (V n) (V l)) a.a0;
      Nat.rec (motive:=fun _=>Bool) false (fun tt _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun o _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun p _ =>
       e0 n l fun r =>
        let nw:B:=⟨tt,o,p,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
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
     (q3 m tt ws))
    (beq (land i e) e))
  (y0 ls a.tt tt)
def A0 (l m60 j f ls pz:ℕ) (e:Bool) (i:ℕ->ℕ->List B->Bool) (ws:List B):List B->List B->Bool:=fun m h=>List.rec (motive:=fun _=>List B->Bool) (fun _=>false) (fun a k ih h=>Bool.rec (ih (a::h)) true (Bool.rec false (Q7 l m60 j ls pz e i ws a h k) (beq (lor f a.s1) m60))) m h
def D8 (m60 f e pz:ℕ) (p:ℕ->ℕ->List B->Bool) (ws:List B) (a b:B) (t n:ℕ) (s u:List B) (o:l7) (tt:ℕ):Bool:=let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let k:=land a.lo b.lo;let l:=land a.hi b.hi;let i:=xor k l;let j:=land k i;Bool.rec false (Bool.rec false (let q:=xor i j;h9 e tt k l j i q a b fun nw=>e0 u (B8 o) fun m=>e0 s m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>p nw.tt h (nw::r)) (add h 1)) (k3 tt ws)) (beq (lor (lor t n) j) m60)) (beq (land h f) f)
def E3 (q m60 f e pz:ℕ) (p:ℕ->ℕ->List B->Bool) (ws:List B) (a b:B) (u n:ℕ) (t v:List B) (o:l7) (tt:ℕ):Bool:=let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let k:=lor a.lo b.lo;let l:=lor a.hi b.hi;let i:=xor k l;let j:=land k i;Bool.rec false (Bool.rec false (let s:=xor i j;i0 e tt k l j i s a b fun nw=>e0 v (B8 o) fun m=>e0 t m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>p nw.tt h (nw::r)) (add h 1)) (k4 q tt ws)) (beq (lor (lor u n) j) m60)) (beq (land h f) f)
def E4 (p m60 i e ls pz:ℕ) (l:ℕ->ℕ->List B->Bool) (ws:List B)
  (q:l7) (h:List B) (f:ℕ):Bool :=
 l7.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
  (fun a _ o ih h f =>
   Bool.rec (ih (a::h) (lor f a.s0)) true (l7.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
     (fun b j k ih2 n m =>
      Bool.rec (Bool.rec (ih2 (b::n) (lor m b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (E3 p m60 i e pz l ws a b m j h n k tt) (g7 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (D8 m60 i e pz l ws a b m j h n k tt) (g7 ls a.tt b.tt tt)))
     o [] f))
  q h f
def B6 (z2 m60 e f n sz pz:ℕ) (j:ℕ->ℕ->List B->Bool) (ws:List B)
  (v:Bool) (a b:B) (za z:ℕ) (z0 z1:List B) (u:l7) (tt l q x:ℕ):Bool :=
 let o:=xor q x;
 let p:=land q o;
 let h:=lor (lor za z) p;
  let mkC (k:B->List B->Bool):Bool :=
   Bool.rec false
    (let y:=xor o p;
     Bool.rec
      (h9 f tt q x p o y a b fun nw =>
       e0 z1 (B8 u) fun m=>e0 z0 m fun r=>k nw r)
      (i0 f tt q x p o y a b fun nw =>
       e0 z1 (B8 u) fun m=>e0 z0 m fun r=>k nw r)
      v)
    (Bool.rec (k3 tt ws) (k4 z2 tt ws) v)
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
def J0 (o m60 e f h sz ls pz:ℕ) (n:ℕ->ℕ->List B->Bool) (ws:List B) (u:l7) (k:List B) (i:ℕ):Bool:=l7.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false) (fun a _ t ih k i=>Bool.rec (ih (a::k) (lor i a.s0)) true (l7.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false) (fun b l m ih2 s r=>Bool.rec (Bool.rec (ih2 (b::s) (lor r b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let j:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let p:=lor a.lo b.lo;let q:=lor a.hi b.hi;B6 o m60 e f h sz pz n ws true a b r l k s m tt j p q) (beq (land j e) e)) (g7 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let j:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let p:=land a.lo b.lo;let q:=land a.hi b.hi;B6 o m60 e f h sz pz n ws false a b r l k s m tt j p q) (beq (land j e) e)) (g7 ls a.tt b.tt tt))) t [] i)) u k i
def x7 (ls:ℕ)
  (p q:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->c8->ℕ->Bool)
  (l2:c8):Bool :=
 let s (a:B) (h:List B) (r:c8) (e f:ℕ):Bool :=
  c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    Bool.rec (Bool.rec (ih (b::n) (lor l b.s1) (lor m b.s0)) true (q a b l i m j h n k (lor a.tt b.tt))) true (p a b l i m j h n k (land a.tt b.tt)))
   r [] e f
 let x (a:B) (h:List B) (r:c8) (e f:ℕ):Bool :=
  c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    Bool.rec (ih (b::n) (lor l b.s1) (lor m b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (q a b l i m j h n k tt) false (ble tt ls))
      (Bool.rec (q a b l i m j h n k (lor a.tt b.tt)) true (p a b l i m j h n k (land a.tt b.tt)))
      (beq b.tt ls)))
   r [] e f
 let y (a:B) (h:List B) (r:c8) (e f:ℕ):Bool :=
  c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    Bool.rec (Bool.rec (ih (b::n) (lor l b.s1) (lor m b.s0)) true (q a b l i m j h n k (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (p a b l i m j h n k tt) false (ble tt ls))
       false (ble b.tt ls))
      (p a b l i m j h n k (land a.tt b.tt))
      (beq b.tt ls)))
   r [] e f
 let u (a:B) (h:List B) (r:c8) (e f:ℕ):Bool :=
  c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    Bool.rec (ih (b::n) (lor l b.s1) (lor m b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (q a b l i m j h n k tt) false (ble tt ls)))
   r [] e f
 let v (a:B) (h:List B) (r:c8) (e f:ℕ):Bool :=
  c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b i j k ih n l m =>
    Bool.rec (Bool.rec (ih (b::n) (lor l b.s1) (lor m b.s0)) true (q a b l i m j h n k (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (p a b l i m j h n k tt) false (ble tt ls))
      false (ble b.tt ls)))
   r [] e f
 Bool.rec
  (c8.rec (motive:=fun _=>Bool) false
   (fun a _ _ o _ =>
    Bool.rec
     (c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ o ih h e f =>
       Bool.rec (ih (a::h) (lor e a.s1) (lor f a.s0)) true (Bool.rec
         (Bool.rec
          (y a h o e f) (x a h o e f) (ble a.tt ls))
         (s a h o e f)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ t ih h e f =>
        Bool.rec (ih (a2::h) (lor e a2.s1) (lor f a2.s0)) true (Bool.rec
          (v a2 h t e f) (u a2 h t e f) (ble a2.tt ls)))
       o [a] a.s1 a.s0) true (s a [] o 0 0))
     (beq a.tt ls))
   l2)
  (c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ o ih h e f =>
    Bool.rec (ih (a::h) (lor e a.s1) (lor f a.s0)) true (s a h o e f))
   l2 [] 0 0)
  (beq ls 0)
def E8 (ls:ℕ)
  (m n:B->Bool->B->Bool->ℕ->ℕ->List B->List B->b6->ℕ->Bool)
  (l1:b6):Bool :=
 let p (a:B) (ka:Bool) (f:List B) (o:b6) (e:ℕ):Bool :=
  b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    Bool.rec (Bool.rec (ih (b::k) (lor j b.s1)) true (n a ka b kb j h f k i (lor a.tt b.tt))) true (m a ka b kb j h f k i (land a.tt b.tt)))
   o [] e
 let t (a:B) (ka:Bool) (f:List B) (o:b6) (e:ℕ):Bool :=
  b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    Bool.rec (ih (b::k) (lor j b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (n a ka b kb j h f k i tt) false (ble tt ls))
      (Bool.rec (n a ka b kb j h f k i (lor a.tt b.tt)) true (m a ka b kb j h f k i (land a.tt b.tt)))
      (beq b.tt ls)))
   o [] e
 let u (a:B) (ka:Bool) (f:List B) (o:b6) (e:ℕ):Bool :=
  b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    Bool.rec (Bool.rec (ih (b::k) (lor j b.s1)) true (n a ka b kb j h f k i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (m a ka b kb j h f k i tt) false (ble tt ls))
       false (ble b.tt ls))
      (m a ka b kb j h f k i (land a.tt b.tt))
      (beq b.tt ls)))
   o [] e
 let r (a:B) (ka:Bool) (f:List B) (o:b6) (e:ℕ):Bool :=
  b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    Bool.rec (ih (b::k) (lor j b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (n a ka b kb j h f k i tt) false (ble tt ls)))
   o [] e
 let s (a:B) (ka:Bool) (f:List B) (o:b6) (e:ℕ):Bool :=
  b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb h i ih k j =>
    Bool.rec (Bool.rec (ih (b::k) (lor j b.s1)) true (n a ka b kb j h f k i (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (m a ka b kb j h f k i tt) false (ble tt ls))
      false (ble b.tt ls)))
   o [] e
 Bool.rec
  (b6.rec (motive:=fun _=>Bool) false
   (fun a ka _ l _ =>
    Bool.rec
     (b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ l ih f e =>
       Bool.rec (ih (a::f) (lor e a.s1)) true (Bool.rec
         (Bool.rec
          (u a ka f l e) (t a ka f l e) (ble a.tt ls))
         (p a ka f l e)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ q ih f e =>
        Bool.rec (ih (a2::f) (lor e a2.s1)) true (Bool.rec
          (s a2 ka2 f q e) (r a2 ka2 f q e) (ble a2.tt ls)))
       l [a] a.s1) true (p a ka [] l 0))
     (beq a.tt ls))
   l1)
  (b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ l ih f e =>
    Bool.rec (ih (a::f) (lor e a.s1)) true (p a ka f l e))
   l1 [] 0)
  (beq ls 0)
def E6 (e:ℕ) (n:ℕ->ℕ->List B->Bool) (ws:List B) (a b:B) (p q:List B) (l:b6) (tt i:ℕ):Bool:=Bool.rec false (let h:=land a.lo b.lo;let k:=land a.hi b.hi;let f:=xor h k;let j:=land h f;let o:=xor f j;h9 e tt h k j f o a b fun nw=>e0 q (m0 l) fun m=>e0 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>n nw.tt i (nw::r)) (add i 1)) (k3 tt ws)
def F0 (o e:ℕ) (n:ℕ->ℕ->List B->Bool) (ws:List B) (a b:B) (q s:List B) (l:b6) (tt i:ℕ):Bool:=Bool.rec false (let h:=lor a.lo b.lo;let k:=lor a.hi b.hi;let f:=xor h k;let j:=land h f;let p:=xor f j;i0 e tt h k j f p a b fun nw=>e0 s (m0 l) fun m=>e0 q m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>n nw.tt i (nw::r)) (add i 1)) (k4 o tt ws)
def z7 (m60 h f:ℕ) (q:ℕ->ℕ->List B->Bool) (ws:List B) (a b e:B) (k:ℕ) (p s:List B) (l:b6) (tt u o t i:ℕ):Bool:=let pzk:=sub u e.c;Bool.rec false (let j:=land o i;let n:=xor i j;Bool.rec false (Bool.rec false (Bool.rec false (h9 f tt o t j i n a b fun nw=>e0 s (m0 l) fun m=>e0 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>q nw.tt pzk (nw::e::r)) (add pzk 1)) (k3 tt ws)) (H8 m60 j i n e p s l)) (y4 m60 k j n e.s0 e.a0)) (beq (land pzk h) h)
def z9 (t m60 h f:ℕ) (q:ℕ->ℕ->List B->Bool) (ws:List B) (a b e:B) (k:ℕ) (p s:List B) (l:b6) (tt v o u i:ℕ):Bool:=let pzk:=sub v e.c;Bool.rec false (let j:=land o i;let n:=xor i j;Bool.rec false (Bool.rec false (Bool.rec false (i0 f tt o u j i n a b fun nw=>e0 s (m0 l) fun m=>e0 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>q nw.tt pzk (nw::e::r)) (add pzk 1)) (k4 t tt ws)) (H8 m60 j i n e p s l)) (y4 m60 k j n e.s0 e.a0)) (beq (land pzk h) h)
def P4 (m60 h f:ℕ) (n:ℕ->ℕ->List B->Bool) (ws:List B) (a b:B) (s t:List B) (l:b6) (tt q k o i:ℕ):Bool:=let e:=sub (sub q a.c) b.c;Bool.rec false (let j:=land k i;Bool.rec false (Bool.rec false (let p:=xor i j;h9 f tt k o j i p a b fun nw=>e0 t (m0 l) fun m=>e0 s m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun e _=>n nw.tt e (nw::a::b::r)) (add e 1)) (k3 tt ws)) (beq (lor m60 j) m60)) (beq (land e h) h)
def P6 (o m60 h f:ℕ) (n:ℕ->ℕ->List B->Bool) (ws:List B) (a b:B) (t u:List B) (l:b6) (tt s k p i:ℕ):Bool:=let e:=sub (sub s a.c) b.c;Bool.rec false (let j:=land k i;Bool.rec false (Bool.rec false (let q:=xor i j;i0 f tt k p j i q a b fun nw=>e0 u (m0 l) fun m=>e0 t m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun e _=>n nw.tt e (nw::a::b::r)) (add e 1)) (k4 o tt ws)) (beq (lor m60 j) m60)) (beq (land e h) h)
def D6 (m60 f e pz:ℕ) (k:ℕ->ℕ->List B->Bool) (ws:List B) (a b:B) (m h:ℕ) (l n:List B) (j:b6) (tt:ℕ):Bool:=let i:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (E6 e k ws a b l n j tt i) (beq (lor (lor m h) (xor (land a.lo b.lo) (land a.hi b.hi))) m60)) (beq (land i f) f)
def D7 (l m60 f e pz:ℕ) (k:ℕ->ℕ->List B->Bool) (ws:List B) (a b:B) (n h:ℕ) (m o:List B) (j:b6) (tt:ℕ):Bool:=let i:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (F0 l e k ws a b m o j tt i) (beq (lor (lor n h) (xor (lor a.lo b.lo) (lor a.hi b.hi))) m60)) (beq (land i f) f)
def v5 (m60 f e pz:ℕ) (l:ℕ->ℕ->List B->Bool) (ws:List B) (a b i:B) (t q:ℕ) (r s:List B) (k:b6) (tt:ℕ):Bool:=let m:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let o:=land a.lo b.lo;let p:=land a.hi b.hi;let n:=xor o p;let h:=lor t q;let j:=lor h n;Bool.rec (Bool.rec false (z7 m60 f e l ws a b i h r s k tt m o p n) (beq (lor j i.s1) m60)) true (Bool.rec false (E6 e l ws a b r s k tt m) (beq j m60))) (beq (land m f) f)
def v6 (m m60 f e pz:ℕ) (l:ℕ->ℕ->List B->Bool) (ws:List B) (a b i:B) (u r:ℕ) (s t:List B) (k:b6) (tt:ℕ):Bool:=let n:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let p:=lor a.lo b.lo;let q:=lor a.hi b.hi;let o:=xor p q;let h:=lor u r;let j:=lor h o;Bool.rec (Bool.rec false (z9 m m60 f e l ws a b i h s t k tt n p q o) (beq (lor j i.s1) m60)) true (Bool.rec false (F0 m e l ws a b s t k tt n) (beq j m60))) (beq (land n f) f)
def n8 (m60 f e pz:ℕ) (ws0Full:Bool) (k:ℕ->ℕ->List B->Bool) (ws:List B) (a:B) (ka:Bool) (b:B) (kb:Bool) (s r:ℕ) (p q:List B) (j:b6) (tt:ℕ):Bool:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let h:=lor s r;let i:=lor h m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (P4 m60 f e k ws a b p q j tt l n o m) ws0Full) true (Bool.rec false (Bool.rec false (z7 m60 f e k ws a b b h p q j tt l n o m) (beq (lor i b.s1) m60)) kb)) true (Bool.rec false (Bool.rec false (z7 m60 f e k ws a b a h p q j tt l n o m) (beq (lor i a.s1) m60)) ka)) true (Bool.rec false (E6 e k ws a b p q j tt l) (beq i m60))) (beq (land l f) f)
def n9 (l m60 f e pz:ℕ) (ws0Full:Bool) (k:ℕ->ℕ->List B->Bool) (ws:List B) (a:B) (ka:Bool) (b:B) (kb:Bool) (t s:ℕ) (q r:List B) (j:b6) (tt:ℕ):Bool:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let h:=lor t s;let i:=lor h n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (P6 l m60 f e k ws a b q r j tt m o p n) ws0Full) true (Bool.rec false (Bool.rec false (z9 l m60 f e k ws a b b h q r j tt m o p n) (beq (lor i b.s1) m60)) kb)) true (Bool.rec false (Bool.rec false (z9 l m60 f e k ws a b a h q r j tt m o p n) (beq (lor i a.s1) m60)) ka)) true (Bool.rec false (F0 l e k ws a b q r j tt m) (beq i m60))) (beq (land m f) f)
def Q0 (r m60 m j ls pz:ℕ) (o:ℕ->ℕ->List B->Bool) (ws:List B) (l1:b6):Bool :=
 let doA (a:B) (ka:Bool) (b:B) (kb:Bool) (k e:ℕ) (h l:List B) (f:b6) (tt:ℕ):Bool :=
  Bool.rec
   (Bool.rec
    (D6 m60 m j pz o ws a b k e h l f tt)
    (v5 m60 m j pz o ws a b b k e h l f tt)
    kb)
   (Bool.rec
    (v5 m60 m j pz o ws a b a k e h l f tt)
    (n8 m60 m j pz false o ws a true b true k e h l f tt)
    kb)
   ka
 let doO (a:B) (ka:Bool) (b:B) (kb:Bool) (k e:ℕ) (h l:List B) (f:b6) (tt:ℕ):Bool :=
  Bool.rec
   (Bool.rec
    (D7 r m60 m j pz o ws a b k e h l f tt)
    (v6 r m60 m j pz o ws a b b k e h l f tt)
    kb)
   (Bool.rec
    (v6 r m60 m j pz o ws a b a k e h l f tt)
    (n9 r m60 m j pz false o ws a true b true k e h l f tt)
    kb)
   ka
 let q (a:B) (ka:Bool) (h:List B) (p:b6) (i:ℕ):Bool :=
  b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    Bool.rec
     (Bool.rec (ih (b::l) (lor k b.s1)) true
      (doO a ka b kb k e h l f (lor a.tt b.tt)))
     true
     (doA a ka b kb k e h l f (land a.tt b.tt)))
   p [] i
 let v (a:B) (ka:Bool) (h:List B) (p:b6) (i:ℕ):Bool :=
  b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    Bool.rec (ih (b::l) (lor k b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (doO a ka b kb k e h l f tt) false (ble tt ls))
      (Bool.rec (doO a ka b kb k e h l f (lor a.tt b.tt)) true (doA a ka b kb k e h l f (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] i
 let x (a:B) (ka:Bool) (h:List B) (p:b6) (i:ℕ):Bool :=
  b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    Bool.rec (Bool.rec (ih (b::l) (lor k b.s1)) true (doO a ka b kb k e h l f (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (doA a ka b kb k e h l f tt) false (ble tt ls))
       false (ble b.tt ls))
      (doA a ka b kb k e h l f (land a.tt b.tt))
      (beq b.tt ls)))
   p [] i
 let t (a:B) (ka:Bool) (h:List B) (p:b6) (i:ℕ):Bool :=
  b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    Bool.rec (ih (b::l) (lor k b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (doO a ka b kb k e h l f tt) false (ble tt ls)))
   p [] i
 let u (a:B) (ka:Bool) (h:List B) (p:b6) (i:ℕ):Bool :=
  b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun b kb e f ih l k =>
    Bool.rec (Bool.rec (ih (b::l) (lor k b.s1)) true (doO a ka b kb k e h l f (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (doA a ka b kb k e h l f tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] i
 Bool.rec
  (b6.rec (motive:=fun _=>Bool) false
   (fun a ka _ n _ =>
    Bool.rec
     (b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ n ih h i =>
       Bool.rec (ih (a::h) (lor i a.s1)) true (Bool.rec
         (Bool.rec
          (x a ka h n i) (v a ka h n i) (ble a.tt ls))
         (q a ka h n i)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ s ih h i =>
        Bool.rec (ih (a2::h) (lor i a2.s1)) true (Bool.rec
          (u a2 ka2 h s i) (t a2 ka2 h s i) (ble a2.tt ls)))
       n [a] a.s1) true (q a ka [] n 0))
     (beq a.tt ls))
   l1)
  (b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ n ih h i =>
    Bool.rec (ih (a::h) (lor i a.s1)) true (q a ka h n i))
   l1 [] 0)
  (beq ls 0)
def C5 (j m60 f e i ls pz:ℕ) (h:ℕ->ℕ->List B->Bool) (ws:List B) (l1k:b6):Bool:=Bool.rec (Q0 j m60 f e ls pz h ws l1k) (E8 ls (n8 m60 f e pz true h ws) (n9 j m60 f e pz true h ws) l1k) (beq i m60)
def F5 (z0 m60 h e ls pz:ℕ) (s:ℕ->ℕ->List B->Bool) (ws:List B) (l2:c8):Bool :=
 let bOneG (t:Bool) (a b:B) (y v z x:ℕ) (n o:List B) (f:c8) (tt q k l:ℕ):Bool :=
  let i:=xor k l;
  let j:=land k i;
  let z1:=lor (lor z x) j;
   Bool.rec (Bool.rec (Bool.rec false
     (let z2:=sub q b.c;
      Bool.rec false
       (Bool.rec false
        (let p:=xor i j;
         Bool.rec
          (h9 e tt k l j i p a b fun nw =>
           e0 o (i3 f) fun m=>e0 n m fun r=>s tt z2 (nw::b::r))
          (i0 e tt k l j i p a b fun nw =>
           e0 o (i3 f) fun m=>e0 n m fun r=>s tt z2 (nw::b::r))
          t)
        (Bool.rec (k3 tt ws) (k4 z0 tt ws) t))
       (beq (land z2 h) h))
     (beq (lor z1 b.s0) m60)) true (Bool.rec false
     (let za:=sub q a.c;
      Bool.rec false
       (Bool.rec false
        (let p:=xor i j;
         Bool.rec
          (h9 e tt k l j i p a b fun nw =>
           e0 o (i3 f) fun m=>e0 n m fun r=>s tt za (nw::a::r))
          (i0 e tt k l j i p a b fun nw =>
           e0 o (i3 f) fun m=>e0 n m fun r=>s tt za (nw::a::r))
          t)
        (Bool.rec (k3 tt ws) (k4 z0 tt ws) t))
       (beq (land za h) h))
     (beq (lor z1 a.s0) m60))) true (let u:=lor y v;
     Bool.rec false
      (let p:=xor i j;
       Bool.rec false
        (Bool.rec false
         (Bool.rec false
          (Bool.rec
           (h9 e tt k l j i p a b fun nw =>
            e0 o (i3 f) fun m=>e0 n m fun r=>s tt q (nw::r))
           (i0 e tt k l j i p a b fun nw =>
            e0 o (i3 f) fun m=>e0 n m fun r=>s tt q (nw::r))
           t)
          (Bool.rec (k3 tt ws) (k4 z0 tt ws) t))
         (I6 m60 j i p n o f))
        (Bool.rec (beq (lor u p) m60) true (beq (lor u j) m60)))
      (beq (lor u i) m60))
 let zb (a b:B) (y v z x:ℕ) (n o:List B) (f:c8) (tt:ℕ):Bool :=
  let q:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let k:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b y v z x n o f tt q k l)
    (beq (land q h) h)
 let zc (a b:B) (y v z x:ℕ) (n o:List B) (f:c8) (tt:ℕ):Bool :=
  let q:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let k:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b y v z x n o f tt q k l)
    (beq (land q h) h)
 x7 ls zb zc l2
def F6 (zc m60 e i ls pz:ℕ) (z0:Bool) (n:ℕ->ℕ->List B->Bool) (ws:List B) (l2:c8):Bool :=
 let bOneG (x:Bool) (a b:B) (v l:ℕ) (q s:List B) (h:c8) (tt f j o:ℕ):Bool :=
  let t:=xor j o;
  let p:=lor (lor v l) t;
   let mkC (k:B->List B->Bool):Bool :=
    Bool.rec false
     (let y:=land j t;
      let z1:=xor t y;
       Bool.rec
        (h9 i tt j o y t z1 a b fun nw =>
         e0 s (i3 h) fun m=>e0 q m fun r=>k nw r)
        (i0 i tt j o y t z1 a b fun nw =>
         e0 s (i3 h) fun m=>e0 q m fun r=>k nw r)
        x)
     (Bool.rec (k3 tt ws) (k4 zc tt ws) x)
   Bool.rec (Bool.rec (Bool.rec (let u:=sub (sub f a.c) b.c;
     Bool.rec false
      (mkC fun nw r =>
       Bool.rec
        (n tt u (nw::a::b::r))
        (Bool.rec false (n tt u (nw::a::b::r)) (o4 m60 (nw::a::b::r)))
        z0)
      (beq (land u e) e)) true (Bool.rec false
     (let z2:=sub f b.c;
      Bool.rec false (mkC fun nw r=>n tt z2 (nw::b::r)) (beq (land z2 e) e))
     (beq (lor p b.s1) m60))) true (Bool.rec false
     (let za:=sub f a.c;
      Bool.rec false (mkC fun nw r=>n tt za (nw::a::r)) (beq (land za e) e))
     (beq (lor p a.s1) m60))) true (Bool.rec false (mkC fun nw r=>n tt f (nw::r)) (beq p m60))
 let z (a b:B) (v l _ _:ℕ) (q s:List B) (h:c8) (tt:ℕ):Bool :=
  let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let j:=land a.lo b.lo;let o:=land a.hi b.hi;
     bOneG false a b v l q s h tt f j o)
    (beq (land f e) e)
 let zb (a b:B) (v l _ _:ℕ) (q s:List B) (h:c8) (tt:ℕ):Bool :=
  let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let j:=lor a.lo b.lo;let o:=lor a.hi b.hi;
     bOneG true a b v l q s h tt f j o)
    (beq (land f e) e)
 x7 ls z zb l2
def J3 (k target m60 i f nk:ℕ) (h:ℕ->ℕ->List B->Bool) (ls pz:ℕ) (ws:List B):Bool:=let sz:=f9 ws;let e:=succ nk;Bool.rec (Bool.rec false (J8 ws fun j l0=>Bool.rec false (Bool.rec (J0 k m60 i f e sz ls pz h ws l0 [] 0) (E4 k m60 i f ls pz h ws l0 [] 0) (beq sz (succ e))) (beq j m60)) (ble sz (succ e))) true (r7 target ws)
def J7 (j target m60 h i nk:ℕ) (k l:ℕ->ℕ->List B->Bool) (ls pz:ℕ) (ws:List B):Bool:=let sz:=f9 ws;let f:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (R2 ws fun e l2=>Bool.rec (A0 j m60 h e ls pz true k ws ws []) true (F6 j m60 h i ls pz (beq (succ (succ sz)) f) l ws l2)) (Ac pz h ws fun e l1k=>Bool.rec (A0 j m60 h e ls pz true k ws ws []) true (C5 j m60 h i e ls pz l ws l1k)) (beq (succ sz) f)) (R2 ws fun e l2=>Bool.rec (A0 j m60 h e ls pz false k ws ws []) true (F5 j m60 h i ls pz l ws l2)) (beq sz f)) (J8 ws fun e l0=>Bool.rec false (E4 j m60 h i ls pz k ws l0 [] 0) (beq e m60)) (beq sz (succ f))) (ble sz (succ f))) true (r7 target ws)
def u3 (i target f m60 h:ℕ):ℕ->(ℕ->ℕ->List B->Bool)×(ℕ->ℕ->List B->Bool):=let e:=shiftRight h 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->List B->Bool)×(ℕ->ℕ->List B->Bool)) (fun _ _ ws=>r7 target ws,fun _ _ ws=>r7 target ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List B->Bool)×(ℕ->ℕ->List B->Bool)) (fun _ _ ws=>r9 false target f ws,fun _ _ ws=>r9 true target f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List B->Bool)×(ℕ->ℕ->List B->Bool)) (fun _ _ ws=>w5 false i target f ws,fun _ _ ws=>w5 true i target f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->List B->Bool)×(ℕ->ℕ->List B->Bool)) (fun ih0 ih1=>(J3 i target m60 h e (succ (succ k2)) ih0,J7 i target m60 h e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def i8 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List B):Bool:=if nb then (u3 h target e m60 f k).2 ls pz ws else (u3 h target e m60 f k).1 ls pz ws
lemma I4 (f target h m60 e k:ℕ) : u3 f target h m60 e (k+3) = (J3 f target m60 e (shiftRight e 5) (k+2) (u3 f target h m60 e (k+2)).1, J7 f target m60 e (shiftRight e 5) (k+2) (u3 f target h m60 e (k+2)).1 (u3 f target h m60 e (k+2)).2):=by
 rfl
def x9 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List B):List i1:=if chkT then (if beq (a8 false c) m60 then [⟨ls,pz,c⟩] else []) else if chkS then (if o4 m60 c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def i7 (v m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List B)
  (a b:B) (sa sb pmCut:ℕ) (r u:List B) (h:Bool):List i1 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !g7 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then k4 v tt ws else k3 tt ws) then [] else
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
 let nw:B:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (a8 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other j) m60||beq (lor other n) m60))
  then x9 m60 false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (succ sz) e)||y4 m60 other j n a.s0 a.a0)
  then x9 m60 (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (succ sz) e)||y4 m60 other j n b.s0 b.a0)
  then x9 m60 (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then x9 m60 (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def i9 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List B) (a:B) (sa:ℕ) (j:List B) :
  List B->List B->ℕ->List i1
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=c9 d b
  let r:=g1 j k h
  i7 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  i7 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  i9 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def h7 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List B):List B->List B->ℕ->List i1
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=c9 d a
  i9 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  h7 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def B4 (j m60 e:ℕ) (f sz ls pz:ℕ) (ws:List B) (a:B) (i:ℕ) (r m:List B):List i1 :=
 let tt:=xor j a.tt
 if !y0 ls a.tt tt then [] else
 let k:=sub pz a.c
 if !beq (land k e) e then [] else
 if !q3 j tt ws then [] else
 let n:=xor m60 a.lo
 let o:=xor m60 a.hi
 let nw:B:=⟨tt,n,o,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let h:=lor (lor i (a8 false m)) a.a0
 (if ble sz f&&beq h m60 then [⟨tt,k,nw::r⟩] else []) ++
 (let l:=sub k a.c
  if ble (succ sz) f&&beq (land l e) e&&beq (lor h a.s0) m60
  then [⟨tt,l,nw::a::r⟩] else [])
def t0 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List B):List B->List B->ℕ->List i1
 | [],_,_=>[]
 | a::post,j,e =>
  B4 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  t0 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def r8 (h m60 f nk:ℕ) (p:Bool×i1):List (Bool×i1) :=
 let sz:=f9 p.2.ws
 let e:=succ nk
 if !p.1||beq sz (succ e) then
  if beq (a8 false p.2.ws) m60 then
   (h7 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (h7 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (t0 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j5 {α:Type} (c:Bool) (l:List α) (f:α->Bool) : (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma j6 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List B) (f:i1->Bool) : (x9 m60 chkT chkS ls pz c).any f = if chkT then (beq (a8 false c) m60&&f ⟨ls,pz,c⟩) else if chkS then (o4 m60 c&&f ⟨ls,pz,c⟩) else f ⟨ls,pz,c⟩:=by
 unfold x9;cases chkT <;> cases chkS <;> cases beq (a8 false c) m60 <;> cases o4 m60 c <;> simp
lemma H9 (nw a b:B) (f h e:List B) : a8 false (nw::a::b::g1 f h e) = lor (V (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g1,k5,l9,x0,P0,c9,c6,g8];apply aq;intro r;simp only [ak]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (a8 false f).testBit r <;> cases (a8 false h).testBit r <;> cases (a8 false e).testBit r <;> rfl
lemma w8 (nw a:B) (f h e:List B) : a8 false (nw::a::g1 f h e) = lor (lor (lor (lor (V f) (V h)) (V e)) nw.s0) a.s0:=by
 simp only [g1,k5,l9,x0,P0,c9,c6,g8];apply aq;intro r;simp only [ak]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (a8 false f).testBit r <;> cases (a8 false h).testBit r <;> cases (a8 false e).testBit r <;> rfl
lemma Gx (q m60 f e ls pz:ℕ) (m:ℕ->ℕ->List B->Bool) (ws:List B) (a b:B) (n:ℕ) (o p i:List B) : (Bool.rec false (D8 m60 f (shiftRight f 5) pz m ws a b n (V i) o p (o5 i) (land a.tt b.tt)) (g7 ls a.tt b.tt (land a.tt b.tt))) = (i7 q m60 f false e (succ e) ls pz ws a b a.s0 b.s0 n (g1 o p i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold D8 h9 i7 g1;simp only [a7,c6,j0,O1,k5,j6,af,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=ble_eq.mp h;omega
 cases g7 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ac,false_eq_true]
   cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ac,false_eq_true]
     cases k3 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ac,false_eq_true,l,k,j,
        ae,af,ad,ag,ah,ai,
        any_append,any_nil,aI,j5,j6]
       cases beq (lor (lor n (a8 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
lemma Hd (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List B->Bool) (ws:List B) (a b:B) (o:ℕ) (p q i:List B) : (Bool.rec false (E3 m m60 f (shiftRight f 5) pz n ws a b o (V i) p q (o5 i) (lor a.tt b.tt)) (g7 ls a.tt b.tt (lor a.tt b.tt))) = (i7 m m60 f false e (succ e) ls pz ws a b a.s0 b.s0 o (g1 p q i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold E3 i0 i7 g1;simp only [a7,c6,j0,O1,k5,j6,af,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=ble_eq.mp h;omega
 cases g7 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ac,false_eq_true]
   cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ac,false_eq_true]
     cases k4 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ac,false_eq_true,l,k,j,
        ae,af,ad,ag,ah,ai,
        any_append,any_nil,aI,j5,j6]
       cases beq (lor (lor o (a8 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
lemma I5 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List B->Bool) (ws:List B) : ∀ n i o, E4 k m60 e (shiftRight e 5) ls pz h ws (o5 n) i o =
    (h7 k m60 e false f (succ f) ls pz ws n i o).any (fun s=>h s.ls s.pz s.ws):=by
 have p:∀ a i n m l,
   l7.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
    (fun b q j ih2 m l =>
     Bool.rec (Bool.rec (ih2 (b::m) (lor l b.s0)) true (e2 (lor a.tt b.tt) fun tt=>Bool.rec false (E3 k m60 e (shiftRight e 5) pz h ws a b l q i m j tt) (g7 ls a.tt b.tt tt))) true (e2 (land a.tt b.tt) fun tt=>Bool.rec false (D8 m60 e (shiftRight e 5) pz h ws a b l q i m j tt) (g7 ls a.tt b.tt tt)))
    (o5 n) m l =
   (i9 k m60 e false f (succ f) ls pz ws a a.s0 i n m l).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i n;induction n with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro m l;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e2 (lor a.tt b.tt) fun tt=>Bool.rec false (E3 k m60 e (shiftRight e 5) pz h ws a b l (V j) i m (o5 j) tt) (g7 ls a.tt b.tt tt))) true (e2 (land a.tt b.tt) fun tt=>Bool.rec false (D8 m60 e (shiftRight e 5) pz h ws a b l (V j) i m (o5 j) tt) (g7 ls a.tt b.tt tt))=_;rw [b8,b8,ih];simp only [i9,c9,any_append];rw [Bool.or_assoc];congr 1
   . rw [a7];simpa only [g1,ax] using Gx k m60 e f ls pz h ws a b l i m j
   . congr 1;rw [a7];simpa only [g1,ax] using Hd k m60 e f ls pz h ws a b l i m j
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons a r ih =>
  intro i o
  conv_lhs=>unfold E4
  change Bool.rec (motive:=fun _=>Bool) (E4 k m60 e (shiftRight e 5) ls pz h ws (o5 r) (a::i) (lor o a.s0)) true _=_;rw [b8,ih];simp only [h7,c9,any_append];congr 1;exact p a i r [] o
lemma X2 (j m60 e f sz ls pz:ℕ) (n:ℕ->ℕ->List B->Bool) (ws:List B) (z0:sz<=f) : ∀ t k p, J0 j m60 e (shiftRight e 5) f sz ls pz n ws (o5 t) k p =
    (h7 j m60 e false f sz ls pz ws t k p).any (fun s=>n s.ls s.pz s.ws):=by
 have z:ble (sub sz 1) f=true:=ble_eq.mpr (by change sz - 1<=f;omega);have y:ble sz f=true:=ble_eq.mpr z0
 have x:∀ (i:Bool) (a b:B) (l:ℕ) (k m h:List B),
   (Bool.rec false
    (e2 (sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun o =>
     Bool.rec false
      (e2 (if i then lor a.lo b.lo else land a.lo b.lo) fun q =>
       e2 (if i then lor a.hi b.hi else land a.hi b.hi) fun r =>
        B6 j m60 e (shiftRight e 5) f sz pz n ws i a b l (V h) k m (o5 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) o q r)
      (beq (land o e) e))
    (g7 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (i7 j m60 e false f sz ls pz ws a b a.s0 b.s0 l (g1 k m h) h i).any (fun s=>n s.ls s.pz s.ws):=by
  intro i a b l k m h;unfold B6 h9 i0 i7 g1
  simp only [a7,c6,n0,j0,b8,O1,k5,z,y,
   af,ae,ad,ag,ah,ai]
  cases i <;> simp only [↓reduceIte,false_eq_true]
  . cases g7 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ac,false_eq_true]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ac,false_eq_true]
        cases k3 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ac,false_eq_true,any_append,j5,j6,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases g7 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ac,false_eq_true]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ac,false_eq_true]
        cases k4 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ac,false_eq_true,any_append,j5,j6,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc];congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
 intro t;induction t with
 | nil=>intro _ _;rfl
 | cons a v ih =>
  intro k p
  conv_lhs=>unfold J0
  change Bool.rec (motive:=fun _=>Bool) (J0 j m60 e (shiftRight e 5) f sz ls pz n ws (o5 v) (a::k) (lor p a.s0)) true _=_;rw [b8,ih];simp only [h7,c9,any_append];congr 1;clear ih
  have z1:∀ rem2 m l,
    l7.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
     (fun b u h ih2 m l =>
      Bool.rec (Bool.rec (ih2 (b::m) (lor l b.s0)) true (e2 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (e2 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun o =>
          Bool.rec false
           (e2 (lor a.lo b.lo) fun q=>e2 (lor a.hi b.hi) fun r =>
            B6 j m60 e (shiftRight e 5) f sz pz n ws true a b l u k m h tt o q r)
           (beq (land o e) e))
         (g7 ls a.tt b.tt tt))) true (e2 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (e2 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun o =>
          Bool.rec false
           (e2 (land a.lo b.lo) fun q=>e2 (land a.hi b.hi) fun r =>
            B6 j m60 e (shiftRight e 5) f sz pz n ws false a b l u k m h tt o q r)
           (beq (land o e) e))
         (g7 ls a.tt b.tt tt)))
     (o5 rem2) m l =
    (i9 j m60 e false f sz ls pz ws a a.s0 k rem2 m l).any (fun s=>n s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro m l;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e2 (lor a.tt b.tt) _)) true (e2 (land a.tt b.tt) _)=_;rw [b8,b8,ih2];simp only [i9,c9,any_append,ax];congr 1
    . rw [a7];have hF:=x false a b l k m h;simp only [false_eq_true,↓reduceIte,g1,ax] at hF;exact hF
    . congr 1;rw [a7];have hT:=x true a b l k m h;simp only [false_eq_true,↓reduceIte,g1,ax] at hT;exact hT
  exact z1 v [] p
lemma P2 (k m60 f l i sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List B->Bool) (ws:List B) (u:sz<=i) (v:e=ble (succ sz) i) : ∀ p j, A0 k m60 f l ls pz e m ws p j=true ->
    (t0 k m60 f i sz ls pz ws p j (V j)).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have q:ble sz i=true:=ble_eq.mpr u;intro p;induction p with
 | nil=>intro _ h;cases h
 | cons a n ih =>
  intro j h;change Bool.rec (motive:=fun _=>Bool) (A0 k m60 f l ls pz e m ws n (a::j)) true _=true at h;rw [b8,or_eq_true] at h;simp only [t0,any_append,or_eq_true];rcases h with h1 | h2
  . left;unfold B4;simp only [Q7,a7,c6,j0,b8,k5] at h1
    by_cases hw:beq (lor l a.s1) m60=true
    . simp only [hw,↓reduceIte,a7,c6] at h1
      by_cases hp:y0 ls a.tt (xor k a.tt)=true
      . simp only [hp,↓reduceIte,a7,c6] at h1
        by_cases hg:beq (land (sub pz a.c) f) f=true
        . simp only [hg,↓reduceIte,a7,c6] at h1
          by_cases hf:q3 k (xor k a.tt) ws=true
          . simp only [hf,↓reduceIte,a7,c6,n0,j0,b8,k5,or_eq_true] at h1
            simp only [hp,hg,hf,ac,false_eq_true,↓reduceIte,any_append,
             j5,List.any_cons,any_nil,aI,q,ae,
             <- v,k5,or_eq_true]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (a8 false j) (a8 false n)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact and_eq_true_iff.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:e=true
              . simp only [ha,↓reduceIte,a7,c6] at hk
                by_cases o:beq (land (sub (sub pz a.c) a.c) f) f=true
                . simp only [o,↓reduceIte,a7,c6] at hk
                  by_cases r:beq (lor (lor (lor (a8 false j) (a8 false n)) a.a0) a.s0) m60=true
                  . simp only [r,↓reduceIte] at hk;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨ha,o⟩,r⟩,hk⟩
                  . simp only [r,↓reduceIte] at hk;cases hk
                . simp only [o,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have t:V (a::j)=lor (V j) a.s0:=by
     change a.s0|||V j=V j|||a.s0;exact aH _ _
    rw [<- t];exact ih (a::j) h2
abbrev D0 (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->c8->ℕ->Bool) (a:B) (pre:List B) (l:c8) (mid:List B) (pm1 pm0:ℕ):Bool := c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (e2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev G7 (ls:ℕ) (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->c8->ℕ->Bool) (a:B) (pre:List B) (l:c8) (mid:List B) (pm1 pm0:ℕ):Bool := c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec (e2 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) (Bool.rec (e2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (e2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) (beq b.tt ls))) l mid pm1 pm0
abbrev G6 (ls:ℕ) (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->c8->ℕ->Bool) (a:B) (pre:List B) (l:c8) (mid:List B) (pm1 pm0:ℕ):Bool := c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (Bool.rec (e2 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls)) (e2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev F8 (ls:ℕ) (doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->c8->ℕ->Bool) (a:B) (pre:List B) (l:c8) (mid:List B) (pm1 pm0:ℕ):Bool := c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e2 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev F7 (ls:ℕ) (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->c8->ℕ->Bool) (a:B) (pre:List B) (l:c8) (mid:List B) (pm1 pm0:ℕ):Bool := c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun b suf1 suf0 post ih mid pm1 pm0 => Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (e2 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev J9 (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->c8->ℕ->Bool) (l:c8) (pre:List B) (pre1 pre0:ℕ):Bool := c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (D0 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev K0 (ls:ℕ) (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->c8->ℕ->Bool) (l:c8) (pre:List B) (pre1 pre0:ℕ):Bool := c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a _ _ rest ih pre pre1 pre0 => Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec (Bool.rec (G6 ls doAnd doOr a pre rest [] pre1 pre0) (G7 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls)) (D0 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev K1 (ls:ℕ) (doAnd doOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->c8->ℕ->Bool) (l:c8) (pre:List B) (pre1 pre0:ℕ):Bool := c8.rec (motive:=fun _=>List B->ℕ->ℕ->Bool) (fun _ _ _=>false) (fun a2 _ _ rest2 ih pre pre1 pre0 => Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (F7 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (F8 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma P1 (z0 m60 q m sz ls pz:ℕ) (u:ℕ->ℕ->List B->Bool) (ws:List B) (r z:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->c8->ℕ->Bool) (za:∀ a b e f i, ws=e.reverse++a::(f.reverse++b::i) -> g7 ls a.tt b.tt (land a.tt b.tt)=true -> r a b (lor (Y e) (Y f)) (Y i) (lor (V e) (V f)) (V i) e f (d0 i) (land a.tt b.tt)=true ->
   (i7 z0 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (Y e) (Y f)) (g1 e f i) i false).any (fun s=>u s.ls s.pz s.ws)=true)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   g7 ls a.tt b.tt (lor a.tt b.tt)=true ->
   z a b (lor (Y e) (Y f)) (Y i) (lor (V e) (V f)) (V i) e f (d0 i) (lor a.tt b.tt)=true ->
   (i7 z0 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (Y e) (Y f)) (g1 e f i) i true).any (fun s=>u s.ls s.pz s.ws)=true) :
  x7 ls r z (d0 ws)=true ->
   (h7 z0 m60 q true m sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true:=by
 have o:∀ (x:B) (xs:List B),lor (Y xs) x.s1=Y (x::xs):=fun x xs=>by
  change Y xs|||x.s1=x.s1|||Y xs;exact aH _ _
 have v:∀ (x:B) (xs:List B),lor (V xs) x.s0=V (x::xs):=fun x xs=>by
  change V xs|||x.s0=x.s0|||V xs;exact aH _ _
 have l:∀ (e f:List B) (b:B),lor (lor (Y e) (Y f)) b.s1=lor (Y e) (Y (b::f)):=fun e f b=>by
  change (Y e|||Y f)|||b.s1=Y e|||(b.s1|||Y f);rw [aG,aH (Y f) b.s1]
 have t:∀ (e f:List B) (b:B),lor (lor (V e) (V f)) b.s0=lor (V e) (V (b::f)):=fun e f b=>by
  change (V e|||V f)|||b.s0=V e|||(b.s0|||V f);rw [aG,aH (V f) b.s0]
 have k:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zt;have:=ble_eq.mpr (Nat.le_of_not_lt zt);rw [this] at h;cases h
 unfold x7;dsimp only
 have zf:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   (ls=0\/a.tt=ls) ->
   D0 r z a e (d0 j) f (lor (Y e) (Y f)) (lor (V e) (V f))=true ->
   (i9 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (Y e) (Y f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f n zn h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e2 (lor a.tt b.tt) fun tt=>z a b (lor (Y e) (Y f)) (Y i) (lor (V e) (V f)) (V i) e f (d0 i) tt)) true (e2 (land a.tt b.tt) fun tt=>r a b (lor (Y e) (Y f)) (Y i) (lor (V e) (V f)) (V i) e f (d0 i) tt)=true at h;rw [b8,b8,a7,a7,or_eq_true,or_eq_true] at h;simp only [i9,c9,c6,any_append,or_eq_true];rcases h with h1 | h2 | h3
   . left;left;exact za a b e f i n (m3 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zh a b e f i n (m3 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [l,t] at h3;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) zn h3
 have zu:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   G7 ls r z a e (d0 j) f (lor (Y e) (Y f)) (lor (V e) (V f))=true ->
   (i9 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (Y e) (Y f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [b8,or_eq_true] at h;simp only [i9,c9,c6,any_append,or_eq_true];rcases h with h1 | h2
   . simp only [b8,a7,c6,n0] at h1
     by_cases zc:beq b.tt ls=true
     . simp only [zc,↓reduceIte,a7,or_eq_true] at h1;have zr:b.tt=ls:=beq_eq.mp zc;rcases h1 with ha1 | ho1
       . left;left;exact za a b e f i n (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zr)))) ha1
       . left;right;exact zh a b e f i n (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl zr)))) ho1
     . simp only [zc,false_eq_true,↓reduceIte,a7,c6] at h1
       cases p:ble (lor a.tt b.tt) ls
       . simp only [p,false_eq_true,↓reduceIte,a7,c6] at h1;left;right;exact zh a b e f i n (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (k _ _ p))))) h1
       . simp only [p,↓reduceIte] at h1;cases h1
   . right;rw [l,t] at h2;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) h2
 have zv:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls < a.tt ->
   G6 ls r z a e (d0 j) f (lor (Y e) (Y f)) (lor (V e) (V f))=true ->
   (i9 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (Y e) (Y f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f n zj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [b8,b8,or_eq_true,or_eq_true] at h;simp only [i9,c9,c6,any_append,or_eq_true];rcases h with h1 | h2 | h3
   . left;left;simp only [b8,a7,c6,n0] at h1
     by_cases zc:beq b.tt ls=true
     . simp only [zc,↓reduceIte,a7] at h1;exact za a b e f i n (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (beq_eq.mp zc))))) h1
     . simp only [zc,false_eq_true,↓reduceIte,a7,c6] at h1
       cases zk:ble b.tt ls
       . simp only [zk,false_eq_true,↓reduceIte] at h1
         cases zd:ble (land a.tt b.tt) ls
         . simp only [zd,false_eq_true,↓reduceIte] at h1;exact za a b e f i n (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (k _ _ zd))))) h1
         . simp only [zd,↓reduceIte] at h1;cases h1
       . simp only [zk,↓reduceIte] at h1;cases h1
   . left;right;rw [a7] at h2;have z2:ls < lor a.tt b.tt:=lt_of_lt_of_le zj (O8 a.tt b.tt);exact zh a b e f i n (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z2)))) h2
   . right;rw [l,t] at h3;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) zj h3
 have zp:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   F8 ls z a e (d0 j) f (lor (Y e) (Y f)) (lor (V e) (V f))=true ->
   (i9 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (Y e) (Y f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [b8,or_eq_true] at h;simp only [i9,c9,c6,any_append,or_eq_true];rcases h with h1 | h2
   . simp only [b8,a7,c6,n0] at h1
     cases p:ble (lor a.tt b.tt) ls
     . simp only [p,false_eq_true,↓reduceIte,a7,c6] at h1;left;right;exact zh a b e f i n (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (k _ _ p))))) h1
     . simp only [p,↓reduceIte] at h1;cases h1
   . right;rw [l,t] at h2;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) h2
 have zq:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls < a.tt ->
   F7 ls r z a e (d0 j) f (lor (Y e) (Y f)) (lor (V e) (V f))=true ->
   (i9 z0 m60 q true m sz ls pz ws a a.s1 e j f (lor (Y e) (Y f))).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f n zj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [b8,b8,or_eq_true,or_eq_true] at h;simp only [i9,c9,c6,any_append,or_eq_true];rcases h with h1 | h2 | h3
   . left;left;simp only [b8,a7,c6,n0] at h1
     cases zk:ble b.tt ls
     . simp only [zk,false_eq_true,↓reduceIte,a7,c6] at h1
       cases zd:ble (land a.tt b.tt) ls
       . simp only [zd,false_eq_true,↓reduceIte] at h1;exact za a b e f i n (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (k _ _ zd))))) h1
       . simp only [zd,↓reduceIte] at h1;cases h1
     . simp only [zk,↓reduceIte] at h1;cases h1
   . left;right;rw [a7] at h2;have z2:ls < lor a.tt b.tt:=lt_of_lt_of_le zj (O8 a.tt b.tt);exact zh a b e f i n (m3 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z2)))) h2
   . right;rw [l,t] at h3;rw [l];exact ih (b::f) (by simpa [ay,ax] using n) zj h3
 have zg:∀ j e,
   ws=e.reverse++j ->
   ls=0 ->
   J9 r z (d0 j) e (Y e) (V e)=true ->
   (h7 z0 m60 q true m sz ls pz ws j e (Y e)).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons a z1 ih =>
   intro e n zn h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [b8,or_eq_true] at h;simp only [h7,c9,c6,any_append,or_eq_true];rcases h with h1 | h2
   . left;have zb:Y e=lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     have zm:V e=lor (V e) (V []):=by change V e=V e|||0;simp
     rw [zb,zm] at h1;rw [zb];exact zf a e z1 [] (by simpa using n) (Or.inl zn) h1
   . right;rw [o,v] at h2;rw [o];exact ih (a::e) (by simpa [ay,ax] using n) zn h2
 have zl:∀ j e,
   ws=e.reverse++j ->
   K0 ls r z (d0 j) e (Y e) (V e)=true ->
   (h7 z0 m60 q true m sz ls pz ws j e (Y e)).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro j;induction j with
  | nil=>intro _ _ h;cases h
  | cons a z1 ih =>
   intro e n h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [b8,or_eq_true] at h;simp only [h7,c9,c6,any_append,or_eq_true];rcases h with h1 | h2
   . left;have zb:Y e=lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     have zm:V e=lor (V e) (V []):=by change V e=V e|||0;simp
     rw [zb,zm] at h1;rw [zb];rw [c6] at h1
     by_cases ze:beq a.tt ls=true
     . simp only [ze,↓reduceIte] at h1;exact zf a e z1 [] (by simpa using n) (Or.inr (beq_eq.mp ze)) h1
     . simp only [ze,false_eq_true,↓reduceIte] at h1;rw [c6] at h1
       cases p:ble a.tt ls
       . simp only [p,false_eq_true,↓reduceIte] at h1;exact zv a e z1 [] (by simpa using n) (k _ _ p) h1
       . simp only [p,↓reduceIte] at h1;exact zu a e z1 [] (by simpa using n) h1
   . right;rw [o,v] at h2;rw [o];exact ih (a::e) (by simpa [ay,ax] using n) h2
 have zo:∀ j e,
   ws=e.reverse++j ->
   K1 ls r z (d0 j) e (Y e) (V e)=true ->
   (h7 z0 m60 q true m sz ls pz ws j e (Y e)).any (fun s=>u s.ls s.pz s.ws)=true:=by
  intro j;induction j with
  | nil=>intro _ _ h;cases h
  | cons a2 zi ih =>
   intro e n h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [b8,or_eq_true] at h;simp only [h7,c9,c6,any_append,or_eq_true];rcases h with h1 | h2
   . left;have zb:Y e=lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     have zm:V e=lor (V e) (V []):=by change V e=V e|||0;simp
     rw [zb,zm] at h1;rw [zb];rw [c6] at h1
     cases p:ble a2.tt ls
     . simp only [p,false_eq_true,↓reduceIte] at h1;exact zq a2 e zi [] (by simpa using n) (k _ _ p) h1
     . simp only [p,↓reduceIte] at h1;exact zp a2 e zi [] (by simpa using n) h1
   . right;rw [o,v] at h2;rw [o];exact ih (a2::e) (by simpa [ay,ax] using n) h2
 intro h;rw [c6] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zg ws [] rfl (beq_eq.mp h0) h
 . simp only [h0,false_eq_true,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z1 =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [c6] at h
    by_cases ze:beq a.tt ls=true
    . simp only [ze,↓reduceIte] at h;rw [b8,or_eq_true] at h;simp only [h7,c9,c6,any_append,or_eq_true];rcases h with h1 | h2
      . left;exact zf a [] z1 [] rfl (Or.inr (beq_eq.mp ze)) h1
      . right;have zw:Y [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zx:V [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zs:lor 0 a.s1=Y [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zw,<- zx] at h2;rw [zs];exact zo z1 [a] rfl h2
    . simp only [ze,false_eq_true,↓reduceIte] at h;exact zl (a::z1) [] rfl h
lemma N5 (z2 m60 r n sz ls pz:ℕ) (z:ℕ->ℕ->List B->Bool) (ws:List B) (qa:(ws.map B.tt).Nodup) (t z1:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->c8->ℕ->Bool) (zi:∀ a b e f i, ws=e.reverse++a::(f.reverse++b::i) ->
   (i7 z2 m60 r true n sz ls pz ws a b a.s1 b.s1 (lor (Y e) (Y f)) (g1 e f i) i false).any (fun s=>z s.ls s.pz s.ws)=true ->
   g7 ls a.tt b.tt (land a.tt b.tt)=true /\
   t a b (lor (Y e) (Y f)) (Y i) (lor (V e) (V f)) (V i) e f (d0 i) (land a.tt b.tt)=true)
  (zt:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (i7 z2 m60 r true n sz ls pz ws a b a.s1 b.s1 (lor (Y e) (Y f)) (g1 e f i) i true).any (fun s=>z s.ls s.pz s.ws)=true ->
   g7 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z1 a b (lor (Y e) (Y f)) (Y i) (lor (V e) (V f)) (V i) e f (d0 i) (lor a.tt b.tt)=true) :
  (h7 z2 m60 r true n sz ls pz ws ws [] 0).any (fun s=>z s.ls s.pz s.ws)=true ->
   x7 ls t z1 (d0 ws)=true:=by
 have p:∀ (x:B) (xs:List B),lor (Y xs) x.s1=Y (x::xs):=fun x xs=>by
  change Y xs|||x.s1=x.s1|||Y xs;exact aH _ _
 have z0:∀ (x:B) (xs:List B),lor (V xs) x.s0=V (x::xs):=fun x xs=>by
  change V xs|||x.s0=x.s0|||V xs;exact aH _ _
 have l:∀ (e f:List B) (b:B),lor (lor (Y e) (Y f)) b.s1=lor (Y e) (Y (b::f)):=fun e f b=>by
  change (Y e|||Y f)|||b.s1=Y e|||(b.s1|||Y f);rw [aG,aH (Y f) b.s1]
 have u:∀ (e f:List B) (b:B),lor (lor (V e) (V f)) b.s0=lor (V e) (V (b::f)):=fun e f b=>by
  change (V e|||V f)|||b.s0=V e|||(b.s0|||V f);rw [aG,aH (V f) b.s0]
 have k:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold x7;dsimp only
 have zn:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   (i9 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (Y e) (Y f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   D0 t z1 a e (d0 j) f (lor (Y e) (Y f)) (lor (V e) (V f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f o h;simp only [i9,c9,c6,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e2 (lor a.tt b.tt) fun tt=>z1 a b (lor (Y e) (Y f)) (Y i) (lor (V e) (V f)) (V i) e f (d0 i) tt)) true (e2 (land a.tt b.tt) fun tt=>t a b (lor (Y e) (Y f)) (Y i) (lor (V e) (V f)) (V i) e f (d0 i) tt)=true;rw [b8,b8,a7,a7,or_eq_true,or_eq_true];rcases h with (h1 | h2) | h3
   . left;exact (zi a b e f i o h1).2
   . right;left;simpa only [a7] using (zt a b e f i o h2).2
   . right;right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) h3
 have qc:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (i9 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (Y e) (Y f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   G7 ls t z1 a e (d0 j) f (lor (Y e) (Y f)) (lor (V e) (V f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f o m q zh h;simp only [i9,c9,c6,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [b8,or_eq_true];rcases h with (h1 | h2) | h3
   . left;simp only [b8,a7,c6,n0];have ⟨za,zc⟩:=zi a b e f i o h1;have hpor':=(m3 _ _ _ _).mp za;have zp:land a.tt b.tt<=ls:=le_trans (O3 a.tt b.tt) zh;have qb:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact h | omega
     simp only [beq_eq.mpr qb,↓reduceIte,false_eq_true,or_eq_true,a7,zc,true_or,or_true]
   . left;simp only [b8,a7,c6,n0];have ⟨za,zc⟩:=zt a b e f i o h2
     by_cases zl:beq b.tt ls=true
     . simp only [zl,↓reduceIte,false_eq_true,or_eq_true,a7,zc,true_or,or_true]
     . have zb:b.tt≠ls:=fun he=>zl (beq_eq.mpr he);have hpor':=(m3 _ _ _ _).mp za;have ze:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
       simp only [zl,k _ _ ze,↓reduceIte,false_eq_true,or_eq_true,a7,c6,zc,true_or,or_true]
   . right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) m q zh h3
 have qd:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls≠0->a.tt≠ls ->
   (i9 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (Y e) (Y f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   G6 ls t z1 a e (d0 j) f (lor (Y e) (Y f)) (lor (V e) (V f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f o m q h;simp only [i9,c9,c6,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [b8,b8,or_eq_true,or_eq_true];rcases h with (h1 | h2) | h3
   . left;simp only [b8,a7,c6,n0];have ⟨za,zc⟩:=zi a b e f i o h1
     by_cases zl:beq b.tt ls=true
     . simp only [zl,↓reduceIte,false_eq_true,or_eq_true,a7,zc,true_or,or_true]
     . have zb:b.tt≠ls:=fun he=>zl (beq_eq.mpr he);have hpor':=(m3 _ _ _ _).mp za;have ze:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
       have zq:ls < b.tt:=lt_of_lt_of_le ze (W2 a.tt b.tt);simp only [zl,k _ _ zq,k _ _ ze,↓reduceIte,false_eq_true,or_eq_true,a7,c6,zc,true_or,or_true]
   . right;left;simpa only [a7] using (zt a b e f i o h2).2
   . right;right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) m q h3
 have zx:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ j,b.tt≠ls) ->
   (i9 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (Y e) (Y f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   F8 ls z1 a e (d0 j) f (lor (Y e) (Y f)) (lor (V e) (V f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f o m q zh zg h;have zb:b.tt≠ls:=zg b (by simp);simp only [i9,c9,c6,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [b8,or_eq_true];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(m3 _ _ _ _).mp (zi a b e f i o h1).1;have zp:land a.tt b.tt<=ls:=le_trans (O3 a.tt b.tt) zh;rcases hpor' with h | h | h | h <;> first | exact m h | exact q h | exact zb h | omega
   . left;simp only [b8,a7,c6,n0];have ⟨za,zc⟩:=zt a b e f i o h2;have hpor':=(m3 _ _ _ _).mp za;have ze:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
     simp only [k _ _ ze,↓reduceIte,false_eq_true,or_eq_true,a7,c6,zc,true_or,or_true]
   . right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) m q zh (fun x hx=>zg x (by simp [hx])) h3
 have zy:∀ a e j f,
   ws=e.reverse++a::(f.reverse++j) ->
   ls≠0->a.tt≠ls->(∀ b ∈ j,b.tt≠ls) ->
   (i9 z2 m60 r true n sz ls pz ws a a.s1 e j f (lor (Y e) (Y f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   F7 ls t z1 a e (d0 j) f (lor (Y e) (Y f)) (lor (V e) (V f))=true:=by
  intro a e j;induction j with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f o m q zg h;have zb:b.tt≠ls:=zg b (by simp);simp only [i9,c9,c6,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [b8,b8,or_eq_true,or_eq_true];rcases h with (h1 | h2) | h3
   . left;simp only [b8,a7,c6,n0];have ⟨za,zc⟩:=zi a b e f i o h1;have hpor':=(m3 _ _ _ _).mp za;have ze:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h m | exact absurd h q | exact absurd h zb | exact h
     have zq:ls < b.tt:=lt_of_lt_of_le ze (W2 a.tt b.tt);simp only [k _ _ zq,k _ _ ze,↓reduceIte,false_eq_true,or_eq_true,a7,c6,zc,true_or,or_true]
   . right;left;simpa only [a7] using (zt a b e f i o h2).2
   . right;right;rw [l] at h3;rw [l,u];exact ih (b::f) (by simpa [ay,ax] using o) m q (fun x hx=>zg x (by simp [hx])) h3
 have zo:∀ j e,
   ws=e.reverse++j ->
   (h7 z2 m60 r true n sz ls pz ws j e (Y e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   J9 t z1 (d0 j) e (Y e) (V e)=true:=by
  intro j;induction j with
  | nil=>intro _ _ h;cases h
  | cons a v ih =>
   intro e o h;simp only [h7,c9,c6,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [b8,or_eq_true];rcases h with h1 | h2
   . left;have zj:Y e=lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     have zu:V e=lor (V e) (V []):=by change V e=V e|||0;simp
     rw [zj] at h1;rw [zj,zu];exact zn a e v [] (by simpa using o) h1
   . right;rw [p] at h2;rw [p,z0];exact ih (a::e) (by simpa [ay,ax] using o) h2
 have zs:∀ j e,
   ws=e.reverse++j ->
   ls≠0 ->
   (h7 z2 m60 r true n sz ls pz ws j e (Y e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   K0 ls t z1 (d0 j) e (Y e) (V e)=true:=by
  intro j;induction j with
  | nil=>intro _ _ _ h;cases h
  | cons a v ih =>
   intro e o m h;simp only [h7,c9,c6,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [b8,or_eq_true];rcases h with h1 | h2
   . left;have zj:Y e=lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     have zu:V e=lor (V e) (V []):=by change V e=V e|||0;simp
     rw [zj] at h1;rw [zj,zu];rw [c6]
     by_cases zm:beq a.tt ls=true
     . simp only [zm,↓reduceIte];exact zn a e v [] (by simpa using o) h1
     . simp only [zm,false_eq_true,↓reduceIte];have q:a.tt≠ls:=fun he=>zm (beq_eq.mpr he)
       cases zd:ble a.tt ls
       . simp only [zd,false_eq_true,↓reduceIte];exact qd a e v [] (by simpa using o) m q h1
       . simp only [zd,↓reduceIte];exact qc a e v [] (by simpa using o) m q (ble_eq.mp zd) h1
   . right;rw [p] at h2;rw [p,z0];exact ih (a::e) (by simpa [ay,ax] using o) m h2
 have zv:∀ j e,
   ws=e.reverse++j ->
   ls≠0->(∀ x ∈ j,x.tt≠ls) ->
   (h7 z2 m60 r true n sz ls pz ws j e (Y e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   K1 ls t z1 (d0 j) e (Y e) (V e)=true:=by
  intro j;induction j with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zk ih =>
   intro e o m zg h;have zr:a2.tt≠ls:=zg a2 (by simp);have zf:∀ x ∈ zk,x.tt≠ls:=fun x hx=>zg x (by simp [hx]);simp only [h7,c9,c6,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [b8,or_eq_true];rcases h with h1 | h2
   . left;have zj:Y e=lor (Y e) (Y []):=by change Y e=Y e|||0;simp
     have zu:V e=lor (V e) (V []):=by change V e=V e|||0;simp
     rw [zj] at h1;rw [zj,zu]
     cases zd:ble a2.tt ls
     . simp only [zd,false_eq_true,↓reduceIte];exact zy a2 e zk [] (by simpa using o) m zr zf h1
     . simp only [zd,↓reduceIte];exact zx a2 e zk [] (by simpa using o) m zr (ble_eq.mp zd) zf h1
   . right;rw [p] at h2;rw [p,z0];exact ih (a2::e) (by simpa [ay,ax] using o) m zf h2
 intro h;rw [c6]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zo ws [] rfl h
 . simp only [h0,false_eq_true,↓reduceIte];have m:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a v =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [c6]
    by_cases zm:beq a.tt ls=true
    . simp only [zm,↓reduceIte];rw [b8,or_eq_true];simp only [h7,c9,c6,any_append,or_eq_true] at h;rcases h with h1 | h2
      . left;exact zn a [] v [] rfl h1
      . right;have qe:Y [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have qf:V [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zz:lor 0 a.s1=Y [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zw:a.tt ∉ v.map B.tt:=(List.nodup_cons.mp qa).1
        have zf:∀ x ∈ v,x.tt≠ls:=fun x hx he =>
         zw (mem_map.mpr ⟨x,hx,he.trans (beq_eq.mp zm).symm⟩)
        rw [zz] at h2;rw [<- qe,<- qf];exact zv v [a] rfl m zf h2
    . simp only [zm,false_eq_true,↓reduceIte];exact zs (a::v) [] rfl m h
lemma W3 (pz k ls:ℕ) (q r:B->Bool->B->Bool->ℕ->ℕ->List B->List B->b6->ℕ->Bool) (fAnd fOr:B->B->ℕ->ℕ->ℕ->ℕ->List B->List B->c8->ℕ->Bool) (hA:∀ a b h e f j tt, q a (beq (land (sub pz a.c) k) k) b (beq (land (sub pz b.c) k) k) h (Y j) e f (f0 pz k j) tt = fAnd a b h (Y j) (lor (V e) (V f)) (V j) e f (d0 j) tt) (hO:∀ a b h e f j tt, r a (beq (land (sub pz a.c) k) k) b (beq (land (sub pz b.c) k) k) h (Y j) e f (f0 pz k j) tt = fOr a b h (Y j) (lor (V e) (V f)) (V j) e f (d0 j) tt) (ws:List B) : E8 ls q r (f0 pz k ws)=x7 ls fAnd fOr (d0 ws):=by
 have p:∀ (x:B) (xs:List B),lor (V xs) x.s0=V (x::xs):=fun x xs=>by
  change V xs|||x.s0=x.s0|||V xs;exact aH _ _
 have n:∀ (e f:List B) (b:B),lor (lor (V e) (V f)) b.s0=lor (V e) (V (b::f)):=fun e f b=>by
  change (V e|||V f)|||b.s0=V e|||(b.s0|||V f);rw [aG,aH (V f) b.s0]
 have z1:∀ e:List B,V e=lor (V e) (V []):=fun e=>by change V e=V e|||0;simp
 have zb:∀ a:B,a.s0=V [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let ck (w:B):=beq (land (sub pz w.c) k) k
 let iF (a:B) (ka:Bool) (e:List B) (i:b6):=b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>Bool.rec (Bool.rec (ih (b::f) (lor h b.s1)) true (r a ka b kb h m e f j (lor a.tt b.tt))) true (q a ka b kb h m e f j (land a.tt b.tt))) i
 let iL (a:B) (ka:Bool) (e:List B) (i:b6):=b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>Bool.rec (ih (b::f) (lor h b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (r a ka b kb h m e f j tt) false (ble tt ls)) (Bool.rec (r a ka b kb h m e f j (lor a.tt b.tt)) true (q a ka b kb h m e f j (land a.tt b.tt))) (beq b.tt ls))) i
 let iG (a:B) (ka:Bool) (e:List B) (i:b6):=b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>Bool.rec (Bool.rec (ih (b::f) (lor h b.s1)) true (r a ka b kb h m e f j (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (q a ka b kb h m e f j tt) false (ble tt ls)) false (ble b.tt ls)) (q a ka b kb h m e f j (land a.tt b.tt)) (beq b.tt ls))) i
 let iLN (a:B) (ka:Bool) (e:List B) (i:b6):=b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>Bool.rec (ih (b::f) (lor h b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (r a ka b kb h m e f j tt) false (ble tt ls))) i
 let iGN (a:B) (ka:Bool) (e:List B) (i:b6):=b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false)
  (fun b kb m j ih f h=>Bool.rec (Bool.rec (ih (b::f) (lor h b.s1)) true (r a ka b kb h m e f j (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (q a ka b kb h m e f j tt) false (ble tt ls)) false (ble b.tt ls))) i
 have t:∀ a e i f h,iF a (ck a) e (f0 pz k i) f h=D0 fAnd fOr a e (d0 i) f h (lor (V e) (V f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iF,ck,f0,d0,D0] at ih ⊢;rw [hA,hO,n,ih (b::f) (lor h b.s1)];rfl
 have z2:∀ a e i f h,iL a (ck a) e (f0 pz k i) f h=G7 ls fAnd fOr a e (d0 i) f h (lor (V e) (V f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iL,ck,f0,d0,G7] at ih ⊢;rw [hA,hO,n,ih (b::f) (lor h b.s1)];rfl
 have za:∀ a e i f h,iG a (ck a) e (f0 pz k i) f h=G6 ls fAnd fOr a e (d0 i) f h (lor (V e) (V f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iG,ck,f0,d0,G6] at ih ⊢;rw [hA,hO,n,ih (b::f) (lor h b.s1)];rfl
 have z:∀ a e i f h,iLN a (ck a) e (f0 pz k i) f h=F8 ls fOr a e (d0 i) f h (lor (V e) (V f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iLN,ck,f0,d0,F8] at ih ⊢;rw [hO,n,ih (b::f) (lor h b.s1)];rfl
 have z0:∀ a e i f h,iGN a (ck a) e (f0 pz k i) f h=F7 ls fAnd fOr a e (d0 i) f h (lor (V e) (V f)):=by
  intro a e i;induction i with | nil=>intro _ _;rfl | cons b j ih=>intro f h;dsimp only [iGN,ck,f0,d0,F7] at ih ⊢;rw [hA,hO,n,ih (b::f) (lor h b.s1)];rfl
 have y:∀ i e l,b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false) (fun a ka _ o ih e l=>Bool.rec (ih (a::e) (lor l a.s1)) true (iF a ka e o [] l)) (f0 pz k i) e l=J9 fAnd fOr (d0 i) e l (V e):=by
  intro i;induction i with | nil=>intro _ _;rfl | cons a o ih=>intro e l;dsimp only [f0,d0,J9];rw [t,p,<- z1 e,ih (a::e) (lor l a.s1)]
 have v:∀ i e l,b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false) (fun a ka _ o ih e l=>Bool.rec (ih (a::e) (lor l a.s1)) true (Bool.rec (Bool.rec (iG a ka e o [] l) (iL a ka e o [] l) (ble a.tt ls)) (iF a ka e o [] l) (beq a.tt ls))) (f0 pz k i) e l=K0 ls fAnd fOr (d0 i) e l (V e):=by
  intro i;induction i with | nil=>intro _ _;rfl | cons a o ih=>intro e l;dsimp only [f0,d0,K0];rw [za,z2,t,p,<- z1 e,ih (a::e) (lor l a.s1)]
 have u:∀ i e l,b6.rec (motive:=fun _=>List B->ℕ->Bool) (fun _ _=>false) (fun a2 ka2 _ s ih e l=>Bool.rec (ih (a2::e) (lor l a2.s1)) true (Bool.rec (iGN a2 ka2 e s [] l) (iLN a2 ka2 e s [] l) (ble a2.tt ls))) (f0 pz k i) e l=K1 ls fAnd fOr (d0 i) e l (V e):=by
  intro i;induction i with | nil=>intro _ _;rfl | cons a2 s ih=>intro e l;dsimp only [f0,d0,K1];rw [z0,z,p,<- z1 e,ih (a2::e) (lor l a2.s1)]
 unfold E8 x7;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a o=>change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=_;have hF:=t a [] o [] 0;dsimp only [iF,ck] at hF;rw [v (a::o) [] 0,u o [a] a.s1,hF,<- zb a];rfl
 . exact y ws [] 0
lemma Gc (m60 f e pz:ℕ) (j:ℕ->ℕ->List B->Bool) (ws:List B) (a:B) (ka:Bool) (b:B) (kb:Bool) (l h:ℕ) (k m:List B) (i:b6) (tt:ℕ) : Bool.rec (Bool.rec (D6 m60 f e pz j ws a b l h k m i tt) (v5 m60 f e pz j ws a b b l h k m i tt) kb) (Bool.rec (v5 m60 f e pz j ws a b a l h k m i tt) (n8 m60 f e pz false j ws a true b true l h k m i tt) kb) ka = n8 m60 f e pz false j ws a ka b kb l h k m i tt:=by
 cases ka <;> cases kb <;> simp [D6,v5,n8,c6,n0]
lemma Gn (k m60 f e pz:ℕ) (j:ℕ->ℕ->List B->Bool) (ws:List B) (a:B) (ka:Bool) (b:B) (kb:Bool) (m h:ℕ) (l n:List B) (i:b6) (tt:ℕ) : Bool.rec (Bool.rec (D7 k m60 f e pz j ws a b m h l n i tt) (v6 k m60 f e pz j ws a b b m h l n i tt) kb) (Bool.rec (v6 k m60 f e pz j ws a b a m h l n i tt) (n9 k m60 f e pz false j ws a true b true m h l n i tt) kb) ka = n9 k m60 f e pz false j ws a ka b kb m h l n i tt:=by
 cases ka <;> cases kb <;> simp [D7,v6,n9,c6,n0]
lemma W5 (o m60 f e p ls pz:ℕ) (i:ℕ->ℕ->List B->Bool) (ws:List B) : C5 o m60 f e p ls pz i ws (f0 pz f ws) = E8 ls (n8 m60 f e pz (beq p m60) i ws) (n9 o m60 f e pz (beq p m60) i ws) (f0 pz f ws):=by
 unfold C5
 cases h:beq p m60
 . change Q0 o m60 f e ls pz i ws (f0 pz f ws)=_
   have h1:Q0 o m60 f e ls pz i ws (f0 pz f ws) =
    E8 ls
     (fun a ka b kb m j l n k tt =>
      Bool.rec
       (Bool.rec
        (D6 m60 f e pz i ws a b m j l n k tt)
        (v5 m60 f e pz i ws a b b m j l n k tt) kb)
       (Bool.rec
        (v5 m60 f e pz i ws a b a m j l n k tt)
        (n8 m60 f e pz false i ws a true b true m j l n k tt) kb) ka)
     (fun a ka b kb m j l n k tt =>
      Bool.rec
       (Bool.rec
        (D7 o m60 f e pz i ws a b m j l n k tt)
        (v6 o m60 f e pz i ws a b b m j l n k tt) kb)
       (Bool.rec
        (v6 o m60 f e pz i ws a b a m j l n k tt)
        (n9 o m60 f e pz false i ws a true b true m j l n k tt) kb) ka)
     (f0 pz f ws):=rfl
   rw [h1]
   have hA:(fun a ka b kb m j l n k tt =>
     Bool.rec
      (Bool.rec
       (D6 m60 f e pz i ws a b m j l n k tt)
       (v5 m60 f e pz i ws a b b m j l n k tt) kb)
      (Bool.rec
       (v5 m60 f e pz i ws a b a m j l n k tt)
       (n8 m60 f e pz false i ws a true b true m j l n k tt) kb) ka) =
     n8 m60 f e pz false i ws:=by
    funext a ka b kb m j l n k tt;exact Gc ..
   have hO:(fun a ka b kb m j l n k tt =>
     Bool.rec
      (Bool.rec
       (D7 o m60 f e pz i ws a b m j l n k tt)
       (v6 o m60 f e pz i ws a b b m j l n k tt) kb)
      (Bool.rec
       (v6 o m60 f e pz i ws a b a m j l n k tt)
       (n9 o m60 f e pz false i ws a true b true m j l n k tt) kb) ka) =
     n9 o m60 f e pz false i ws:=by
    funext a ka b kb m j l n k tt;exact Gn ..
   rw [hA,hO]
 . rfl
abbrev f2 (guard:ℕ) (isOr:Bool) (a b:B):B :=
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
abbrev x4 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List B->Bool) (ws:List B) (isOr:Bool) (a b:B) (pre mid post:List B):Bool :=
 e2 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (e2 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e2 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e2 (xor zlo zhi) fun zs1 =>
    e2 (land zlo zs1) fun zs0 =>
    e2 (lor (lor (lor (V pre) (V mid)) (V post)) zs0) fun base0 =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     Bool.rec (Bool.rec (Bool.rec false (e2 (sub pz0 b.c) fun pzb=>Bool.rec false (Bool.rec false (e2 (xor zs1 zs0) fun za0=>Bool.rec (h9 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (i3 (d0 post)) fun m=>e0 pre m fun r=>next tt pzb (nw::b::r)) (i0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (i3 (d0 post)) fun m=>e0 pre m fun r=>next tt pzb (nw::b::r)) isOr) (Bool.rec (k3 tt ws) (k4 cell tt ws) isOr)) (beq (land pzb guard) guard)) (beq (lor base0 b.s0) m60)) true (Bool.rec false (e2 (sub pz0 a.c) fun pza=>Bool.rec false (Bool.rec false (e2 (xor zs1 zs0) fun za0=>Bool.rec (h9 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (i3 (d0 post)) fun m=>e0 pre m fun r=>next tt pza (nw::a::r)) (i0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (i3 (d0 post)) fun m=>e0 pre m fun r=>next tt pza (nw::a::r)) isOr) (Bool.rec (k3 tt ws) (k4 cell tt ws) isOr)) (beq (land pza guard) guard)) (beq (lor base0 a.s0) m60))) true (e2 (lor (lor (Y pre) (Y mid)) (Y post)) fun other1=>Bool.rec false (e2 (xor zs1 zs0) fun za0=>Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec (h9 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (i3 (d0 post)) fun m=>e0 pre m fun r=>next tt pz0 (nw::r)) (i0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (i3 (d0 post)) fun m=>e0 pre m fun r=>next tt pz0 (nw::r)) isOr) (Bool.rec (k3 tt ws) (k4 cell tt ws) isOr)) (I6 m60 zs0 zs1 za0 pre mid (d0 post))) (Bool.rec (beq (lor other1 za0) m60) true (beq (lor other1 zs0) m60))) (beq (lor other1 zs1) m60)))
   (beq (land pz0 guard) guard)
abbrev x5 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List B->Bool) (ws:List B) (isOr:Bool) (a b:B) (pre mid post:List B):Bool :=
 e2 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (e2 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e2 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e2 (xor zlo zhi) fun zs1 =>
    e2 (lor (lor (lor (Y pre) (Y mid)) (Y post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:B->List B->Bool):Bool :=
      Bool.rec false (e2 (land zlo zs1) fun zs0=>e2 (xor zs1 zs0) fun za0=>Bool.rec (h9 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (i3 (d0 post)) fun m=>e0 pre m fun r=>k nw r) (i0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (i3 (d0 post)) fun m=>e0 pre m fun r=>k nw r) isOr) (Bool.rec (k3 tt ws) (k4 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (e2 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (o4 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (e2 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (e2 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Jb (n m60 e f sz ls pz:ℕ) (l:ℕ->ℕ->List B->Bool) (ws:List B) (zg:succ sz=f) : C5 n m60 e (shiftRight e 5) (V ws) ls pz l ws (f0 pz e ws)=true ->
   (h7 n m60 e true f sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have z2:ble (sub sz 1) f=true:=ble_eq.mpr (by change sz - 1<=f;omega);have z1:ble sz f=true:=ble_eq.mpr (by omega);have z0:ble (succ sz) f=true:=ble_eq.mpr (by omega);have zc:beq sz f=false:=by cases h:beq sz f with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zb:beq (succ sz) f=true:=beq_eq.mpr zg;have za:beq (succ (succ sz)) f=false:=by cases h:beq (succ (succ sz)) f with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (o:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if o then n9 n m60 e (shiftRight e 5) pz (beq (V ws) m60) l ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (Y j) (Y k)) (Y i) j k (f0 pz e i) (lor a.tt b.tt)
    else n8 m60 e (shiftRight e 5) pz (beq (V ws) m60) l ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (Y j) (Y k)) (Y i) j k (f0 pz e i) (land a.tt b.tt))=true ->
   (i7 n m60 e true f sz ls pz ws a b a.s1 b.s1 (lor (Y j) (Y k)) (g1 j k i) i o).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro o a b j k i q m h
  cases o <;> (
   simp only [n8,n9,false_eq_true,↓reduceIte] at m h;obtain ⟨zh,h⟩:=f4 h;rw [b8,b8,b8,or_eq_true,or_eq_true,or_eq_true] at h;unfold i7
   simp only [false_eq_true,↓reduceIte,m,zh,ac,z2,z1,z0,zc,zb,za,
    ad,ae,af,ag,ah,ai,
    j7,any_append,j5,j6,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f4 h1
     first | unfold E6 at h1 | unfold F0 at h1
     obtain ⟨hf,h1⟩:=f4 h1;simp only [j7] at hb
     (first | unfold h9 at h1 | unfold i0 at h1)
     simp only [j0,m5] at h1;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,j5,j6,or_eq_true];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f4 h2;obtain ⟨hb,h2⟩:=f4 h2;simp only [j7] at hb
     first | unfold z7 at h2 | unfold z9 at h2
     obtain ⟨zf,h2⟩:=f4 h2;obtain ⟨u,h2⟩:=f4 h2;simp only [j7] at u;obtain ⟨p,h2⟩:=f4 h2;obtain ⟨hf,h2⟩:=f4 h2
     (first | unfold h9 at h2 | unfold i0 at h2);simp only [j0,m5] at h2
     simp only [hf,ac,false_eq_true,↓reduceIte,any_append,j5,j6,or_eq_true]
     first
     | (have hd:=w7 m60 (f2 e false a b) a j k (f0 pz e i);simp only [f2,false_eq_true,↓reduceIte,m5] at hd;rw [hd] at p)
     | (have hd:=w7 m60 (f2 e true a b) a j k (f0 pz e i);simp only [f2,false_eq_true,↓reduceIte,m5] at hd;rw [hd] at p)
     left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨zf,hb⟩,u⟩,and_eq_true_iff.mpr ⟨p,h2⟩⟩
   . obtain ⟨_,h3⟩:=f4 h3;obtain ⟨hb,h3⟩:=f4 h3;simp only [j7] at hb
     first | unfold z7 at h3 | unfold z9 at h3
     obtain ⟨ze,h3⟩:=f4 h3;obtain ⟨u,h3⟩:=f4 h3;simp only [j7] at u;obtain ⟨p,h3⟩:=f4 h3;obtain ⟨hf,h3⟩:=f4 h3
     (first | unfold h9 at h3 | unfold i0 at h3);simp only [j0,m5] at h3
     simp only [hf,ac,false_eq_true,↓reduceIte,any_append,j5,j6,or_eq_true]
     first
     | (have hd:=w7 m60 (f2 e false a b) b j k (f0 pz e i);simp only [f2,false_eq_true,↓reduceIte,m5] at hd;rw [hd] at p)
     | (have hd:=w7 m60 (f2 e true a b) b j k (f0 pz e i);simp only [f2,false_eq_true,↓reduceIte,m5] at hd;rw [hd] at p)
     left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨ze,hb⟩,u⟩,and_eq_true_iff.mpr ⟨p,h3⟩⟩
   . obtain ⟨zd,h4⟩:=f4 h4;have z:V ws=m60:=beq_eq.mp zd
     first | unfold P4 at h4 | unfold P6 at h4
     obtain ⟨y,h4⟩:=f4 h4;obtain ⟨x,h4⟩:=f4 h4;obtain ⟨hf,h4⟩:=f4 h4
     conv at x=>arg 1;arg 1;rw [<- z]
     (first | unfold h9 at h4 | unfold i0 at h4);simp only [j0,m5] at h4
     simp only [hf,ac,false_eq_true,↓reduceIte,any_append,j5,j6,or_eq_true]
     first
     | (have hc:=(H9 (f2 e false a b) a b j k i).symm;simp only [f2,false_eq_true,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at x)
     | (have hc:=(H9 (f2 e true a b) a b j k i).symm;simp only [f2,false_eq_true,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at x)
     right;exact and_eq_true_iff.mpr ⟨y,and_eq_true_iff.mpr ⟨x,h4⟩⟩)
 rw [W5]
 rw [W3 pz e ls _ _
  (fun a b t r _ _ j k i tt=>n8 m60 e (shiftRight e 5) pz (beq (V ws) m60) l ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) t r j k (f0 pz e (i3 i)) tt)
  (fun a b t r _ _ j k i tt=>n9 n m60 e (shiftRight e 5) pz (beq (V ws) m60) l ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) t r j k (f0 pz e (i3 i)) tt)
  (fun a b t j k i tt=>by simp only [j4])
  (fun a b t j k i tt=>by simp only [j4])
  ws]
 exact P1 n m60 e f sz ls pz l ws _ _
  (fun a b j k i q m h=>v false a b j k i q m (by simpa only [j4,false_eq_true,↓reduceIte] using h))
  (fun a b j k i q m h=>v true a b j k i q m (by simpa only [j4,↓reduceIte] using h))
lemma Ja (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List B->Bool) (ws:List B) : F5 o m60 f (shiftRight f 5) ls pz m ws (d0 ws)=true ->
   (h7 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (sub e 1) e=true:=ble_eq.mpr (by change e - 1<=e;omega);have x:ble e e=true:=ble_eq.mpr (le_refl _);have v:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have z0:beq e e=true:=beq_eq.mpr rfl;have z:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   g7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   x4 o m60 f pz m ws n a b j k i=true ->
   (i7 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (Y j) (Y k)) (g1 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [x4,false_eq_true,↓reduceIte] at l h;rw [a7] at h;obtain ⟨za,h⟩:=f4 h;rw [a7,a7,a7,a7,a7,b8,b8,or_eq_true,or_eq_true] at h;unfold i7
   simp only [false_eq_true,↓reduceIte,l,za,ac,y,x,v,z0,z,
    ad,ae,af,ag,ah,ai,
    j7,any_append,any_nil,j5,j6,or_eq_true]
   rcases h with h1 | h2 | h3
   . rw [a7] at h1;obtain ⟨hb,h1⟩:=f4 h1;simp only [j7] at hb;rw [a7] at h1;obtain ⟨t,h1⟩:=f4 h1;simp only [j7] at t;obtain ⟨u,h1⟩:=f4 h1;obtain ⟨hf,h1⟩:=f4 h1
     (first | unfold h9 at h1 | unfold i0 at h1);simp only [a7,j0,j4] at h1
     simp only [hf,ac,false_eq_true,↓reduceIte,any_append,any_nil,j5,j6,or_eq_true,aI]
     first
     | (have hd:=I2 m60 (f2 f false a b) j k (d0 i);simp only [f2,false_eq_true,↓reduceIte,j4] at hd;rw [hd] at u)
     | (have hd:=I2 m60 (f2 f true a b) j k (d0 i);simp only [f2,false_eq_true,↓reduceIte,j4] at hd;rw [hd] at u)
     rw [b8] at t;left;left;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨hb,t⟩,and_eq_true_iff.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f4 h2;rw [a7] at h2;obtain ⟨z2,h2⟩:=f4 h2;obtain ⟨hf,h2⟩:=f4 h2;rw [a7] at h2;(first | unfold h9 at h2 | unfold i0 at h2);simp only [a7,j0,j4] at h2;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,any_nil,j5,j6,or_eq_true,aI]
     first
     | (have hc:=(w8 (f2 f false a b) a j k i).symm;simp only [f2,false_eq_true,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(w8 (f2 f true a b) a j k i).symm;simp only [f2,false_eq_true,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact and_eq_true_iff.mpr ⟨z2,and_eq_true_iff.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f4 h3;rw [a7] at h3;obtain ⟨z1,h3⟩:=f4 h3;obtain ⟨hf,h3⟩:=f4 h3;rw [a7] at h3;(first | unfold h9 at h3 | unfold i0 at h3);simp only [a7,j0,j4] at h3;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,any_nil,j5,j6,or_eq_true,aI]
     first
     | (have hc:=(w8 (f2 f false a b) b j k i).symm;simp only [f2,false_eq_true,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(w8 (f2 f true a b) b j k i).symm;simp only [f2,false_eq_true,↓reduceIte] at hc;rw [hc] at p)
     right;exact and_eq_true_iff.mpr ⟨z1,and_eq_true_iff.mpr ⟨p,h3⟩⟩)
 unfold F5
 exact P1 o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [x4,a7,false_eq_true,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [x4,a7,↓reduceIte] using h))
lemma Jc (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List B->Bool) (ws:List B) (hsz:succ sz < e) : F6 o m60 i (shiftRight i 5) ls pz (beq (succ (succ sz)) e) m ws (d0 ws)=true ->
   (h7 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have u:ble sz e=true:=ble_eq.mpr (by omega);have t:ble (succ sz) e=true:=ble_eq.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have x:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   g7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   x5 o m60 i e sz pz m ws n a b k l f=true ->
   (i7 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (Y k) (Y l)) (g1 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [x5,false_eq_true,↓reduceIte] at j h;rw [a7] at h;obtain ⟨z1,h⟩:=f4 h;rw [a7,a7,a7,a7,b8,b8,b8,or_eq_true,or_eq_true,or_eq_true] at h;unfold i7
   simp only [false_eq_true,↓reduceIte,j,z1,ac,v,u,t,y,x,
    ad,ae,af,ag,ah,ai,
    j7,any_append,j5,j6,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f4 h1;obtain ⟨hf,h1⟩:=f4 h1;simp only [j7] at hb;rw [a7,a7] at h1;(first | unfold h9 at h1 | unfold i0 at h1);simp only [a7,j0,j4] at h1;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,j5,j6,or_eq_true];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f4 h2;simp only [j7] at hb;rw [a7] at h2;obtain ⟨z0,h2⟩:=f4 h2;obtain ⟨hf,h2⟩:=f4 h2;rw [a7,a7] at h2;(first | unfold h9 at h2 | unfold i0 at h2);simp only [a7,j0,j4] at h2;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,j5,j6,or_eq_true];left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f4 h3;simp only [j7] at hb;rw [a7] at h3;obtain ⟨z,h3⟩:=f4 h3;obtain ⟨hf,h3⟩:=f4 h3;rw [a7,a7] at h3;(first | unfold h9 at h3 | unfold i0 at h3);simp only [a7,j0,j4] at h3;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,j5,j6,or_eq_true];left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨z,hb⟩,h3⟩
   . rw [a7] at h4;obtain ⟨r,h4⟩:=f4 h4;obtain ⟨hf,h4⟩:=f4 h4;rw [a7,a7] at h4;(first | unfold h9 at h4 | unfold i0 at h4);simp only [a7,j0,j4] at h4;simp only [hf,ac,false_eq_true,↓reduceIte,any_append,j5,j6,or_eq_true];right;rw [and_eq_true];refine ⟨r,?_⟩
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f4 h4;exact and_eq_true_iff.mpr ⟨z2,h4⟩)
 unfold F6
 exact P1 o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [x5,a7,false_eq_true,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [x5,a7,↓reduceIte] using h))
lemma Ip (i target m m60 f k2:ℕ) (p:Bool×i1) : i8 i target m m60 f (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true -> (r7 target p.2.ws||(r8 i m60 f (succ (succ k2)) p).any
    (fun q=>i8 i target m m60 f (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold i8 r8;simp only [s,false_eq_true,↓reduceIte,ad,ag,I4];unfold J3;simp only [a7,b8,J6,k5,or_eq_true];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f4 e;obtain ⟨o,e⟩:=f4 e;simp only [o,↓reduceIte,List.any_map,aK]
     cases n:beq (f9 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [n] at e
       have x:f9 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:f9 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw [beq_eq.mpr he] at n;cases n
        omega
       rw [X2 i m60 f (succ (succ (succ k2))) (f9 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [beq_eq.mp n];rw [I5 i m60 f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i8 r8;simp only [s,↓reduceIte,ac,ah,I4];unfold J7;simp only [a7,b8,J6,Z5,Z1,k5,or_eq_true];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right;obtain ⟨r,e⟩:=f4 e;have hle_all:f9 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (f9 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [j] at e;simp only [j,↓reduceIte,false_eq_true,any_append,List.any_map,aK,or_eq_true]
       have hneT:f9 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw [beq_eq.mpr he] at j;cases j
       cases l:beq (f9 p.2.ws) (succ (succ (succ k2)))
       . rw [l] at e
         have hne0:f9 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw [beq_eq.mpr he] at l;cases l
         cases k:beq (succ (f9 p.2.ws)) (succ (succ (succ k2)))
         . rw [k] at e;rw [or_eq_true] at e
           have hne1:succ (f9 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw [beq_eq.mpr he] at k;cases k
           have v:succ (f9 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Jc i m60 f (succ (succ (succ k2))) (f9 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact P2 i m60 f (a8 false p.2.ws) (succ (succ (succ k2))) (f9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [or_eq_true] at e;have t:succ (f9 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases e with hb | hu
           . left;exact Jb i m60 f (succ (succ (succ k2))) (f9 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [k5] using hb)
           . right;exact P2 i m60 f (a8 false p.2.ws) (succ (succ (succ k2))) (f9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [or_eq_true] at e;have u:f9 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases e with hb | hu
         . left;rw [u];exact Ja i m60 f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (succ (f9 p.2.ws)) (succ (succ (succ k2))):=by
            cases y:ble (succ (f9 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp y;omega
           exact P2 i m60 f (a8 false p.2.ws) (succ (succ (succ k2))) (f9 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=f4 e;simp only [j,o,↓reduceIte,List.any_map,aK];rw [beq_eq.mp j];rw [I5 i m60 f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
lemma U7 (f target i m60 e k2:ℕ) (ps:List (Bool×i1))
  (k:ps.all (fun p=>!r7 target p.2.ws)=true)
  (j:(ps.flatMap (r8 f m60 e (succ (succ k2)))).all
   (fun q=>!i8 f target i m60 e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i8 f target i m60 e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:r7 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:i8 f target i m60 e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Ip f target i m60 e k2 p h;rw [hg,ah,aJ] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (r8 f m60 e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
lemma Gi (h target f m60 e k2:ℕ) (rs:List i1)
  (j:rs.all (fun s=>!r7 target s.ws)=true)
  (i:(rs.flatMap (fun s=>r8 h m60 e (succ (succ k2)) (true,s))).all
   (fun q=>!i8 h target f m60 e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i8 h target f m60 e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=U7 h target f m60 e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def f1 (ws:List B):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def v2 (m60 e f k:ℕ) (l:List B):Bool:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub f (f1 l)) e) e&&beq (a8 (!beq l.length (k+1)) l) m60&&(if beq l.length k then o4 m60 l else true)
end FastEval
section Soundness
def F2 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,a5 x l<=1/\(a5 x l=1->P l)
structure b9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:B):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=o9 pairs w.tt
 hhi:w.hi=o8 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:F2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:F2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=l5 lanes.length^^^w.c
lemma k8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B} (hw:b9 M pairs lanes w) :
  F2 w.c lanes.length (fun l=>e9 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ p9 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,m8];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Q5 i f;refine ⟨h1,fun he=>(q8 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma l4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B} (hw:b9 M pairs lanes w) (r:ℕ) : w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,aj,au,q1,q0]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma k7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B} (hw:b9 M pairs lanes w) (r:ℕ) : w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,au,q1,q0]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma t8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B} (hw:b9 M pairs lanes w) (r:ℕ) : w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,au,aj,au,q1,q0]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Hs {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B} (hw:b9 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply aq;intro r;simp only [ak,au,aj]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Jq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:B} (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) : let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  b9 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l5 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [p4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Jm]
 . rw [ha.hhi,hb.hhi,Jk]
 . refine ⟨p9 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [m8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Q5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p4];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨q6 ha.hb.1,fun l hl=>?_⟩;rw [q9];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=J5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [p4,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Kb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:B} (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) : let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  b9 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l5 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q2,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Jz]
 . rw [ha.hhi,hb.hhi,Ju]
 . refine ⟨q6 ha.ha.1,fun l hl=>?_⟩;rw [q9];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=J5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q2,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨p9 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [m8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Q5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q2];rcases h2 he with h | h
   . rw [uP h,aH,w9 (by rw [al,Nat.and_self])]
   . rw [vP h,w9 (by rw [al,Nat.and_self])]
lemma Jr {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:B} (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true) (e:∀ p ∈ lanes,p.1&&&M=p.1) (ha:b9 M pairs lanes a) : let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  b9 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aq;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [aj,au] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Jn (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,Jl (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply aq;intro r;simp only [au]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aq;intro r;simp only [aj,au,ar,q1,q0]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply aq;intro r;simp only [au]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E1 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [E1 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,aH]
 . exact ha.hnc
lemma Id {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:B} {pz:ℕ} (z:∀ p ∈ lanes,p.1≠0) (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) (m:pz < 64^lanes.length) (f:∀ l < lanes.length,32<=a5 pz l) (u:∀ l < lanes.length,a5 pz l<=62) (q:Bool) : (if q then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc))) = (pz+(a.c&&&b.c)) - ((if q then a.a&&&b.a else a.a|||b.a)|||(if q then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:B),b9 M pairs lanes w->∀ l < lanes.length,¬(a5 w.a l=1/\a5 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z0:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z _ z0 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ X5 (O4 _) (k8 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ X5 (O4 _) (k8 hb).1;have v:a.c < 64^lanes.length:=(k8 ha).1;have hbc_lt:b.c < 64^lanes.length:=(k8 hb).1
 have j:=N3 lanes.length pz (a.c&&&b.c) m (q6 v) (fun l hl=>by
  rw [q9];have:=u l hl;have:=((k8 ha).2 l hl).1;have:=((k8 hb).2 l hl).1;have:=(J5 (by omega:a5 a.c l<=1) (by omega:a5 b.c l<=1)).1;omega)
 cases q <;> simp only [↓reduceIte,false_eq_true,g6,g8]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=p9 (q6 ha.ha.1) (q6 hb.ha.1);have k:zc < 64^lanes.length:=p9 (p9 ha.ha.1 hb.ha.1) (q6 ha.hb.1)
   have e:∀ l < lanes.length,a5 d l<=1/\a5 d l+a5 (a.c&&&b.c) l=a5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Hu h1 h2 h3 h4 h5 h6
    have s:a5 a.nc l=1^^^(a5 a.a l|||a5 a.b l):=by
     rw [ha.hnc,ha.hc,E5,D5 _ _ hl,m8]
    have r:a5 b.nc l=1^^^(a5 b.a l|||a5 b.b l):=by
     rw [hb.hnc,hb.hc,E5,D5 _ _ hl,m8]
    have y:a5 a.c l=a5 a.a l|||a5 a.b l:=by rw [ha.hc,m8]
    have x:a5 b.c l=a5 b.a l|||a5 b.b l:=by rw [hb.hc,m8]
    simpa [d,zc,m8,q9,s,r,y,x] using t
   have i:=j9 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=j9 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact W1 lanes.length _ _ i.1 h.1 (fun l hl=>by
    change a5 (pz - d) l=a5 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=p9 (q6 ha.hb.1) (q6 hb.hb.1);have k:zc < 64^lanes.length:=p9 (q6 ha.ha.1) (p9 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,a5 d l<=1/\a5 d l+a5 (a.c&&&b.c) l=a5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Ib h1 h2 h3 h4 h5 h6
    have s:a5 a.nc l=1^^^(a5 a.a l|||a5 a.b l):=by
     rw [ha.hnc,ha.hc,E5,D5 _ _ hl,m8]
    have r:a5 b.nc l=1^^^(a5 b.a l|||a5 b.b l):=by
     rw [hb.hnc,hb.hc,E5,D5 _ _ hl,m8]
    have y:a5 a.c l=a5 a.a l|||a5 a.b l:=by rw [ha.hc,m8]
    have x:a5 b.c l=a5 b.a l|||a5 b.b l:=by rw [hb.hc,m8]
    simpa [d,zc,m8,q9,s,r,y,x] using t
   have i:=j9 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=j9 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact W1 lanes.length _ _ i.1 h.1 (fun l hl=>by
    change a5 (pz - d) l=a5 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Gd {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:B} (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) (e:Bool) : ∀ l < lanes.length, let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a5 (a.c&&&b.c) l<=a5 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,false_eq_true,q9,m8]
 . exact Gs h1 h2 h3 h4
 . exact Gy h1 h2 h3 h4
lemma Jg (M p q a b z:ℕ) (hz:z ∈ c7 M a b) (hd:z.testBit p≠z.testBit q) : a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [c7,aA,az,aB] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [aj,ak] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Jp (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true) (a z:ℕ) (hz:z ∈ e7 M a) (hd:z.testBit p≠z.testBit q) : a.testBit p≠a.testBit q:=by
 simp only [e7,aA,aB] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [au,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma B7 (M p q a b z:ℕ) (hz:z ∈ c7 M a b) (hd:z.testBit p=true/\z.testBit q=false) : (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [c7,aA,az,aB] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [aj,ak] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Iw (M p q a b z:ℕ) (hz:z ∈ c7 M a b) (hd:z.testBit p=false/\z.testBit q=true) : (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [c7,aA,az,aB] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [aj,ak] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma B0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {nu:ℕ} {zs:List ℕ} {ws:List B} (i:∀ w ∈ ws,b9 M pairs lanes w) (h:h8 (c7 M) (e7 M) target nu zs (ws.map B.tt).toFinset) : a8 true ws=2^pairs.length - 1:=by
 apply aq;intro r;rw [k0,ar]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,aJ];have e:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=Ft (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (Jg M pairs[r].1 pairs[r].2) (Jp M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [k7 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s1.testBit r=true at f;rw [k7 (i w hw)] at f;simp [hr] at f
lemma N8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {zs:List ℕ} {ws:List B} (f:∀ w ∈ ws,b9 M pairs lanes w) (h:h8 (c7 M) (e7 M) target 0 zs (ws.map B.tt).toFinset) : a8 false ws=2^pairs.length - 1:=by
 apply aq;intro r;rw [k0,ar]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,aJ];have i:=hp _ (List.getElem_mem hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Fu (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (B7 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l4 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at e;rw [l4 (f w hw)] at e;simp [hr] at e
lemma z3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {k nu:ℕ} {zs:List ℕ} {ws:List B} (m:(ws.map B.tt).Nodup) (j:∀ w ∈ ws,b9 M pairs lanes w) (h:h8 (c7 M) (e7 M) target nu zs (ws.map B.tt).toFinset) (hle:zs.length<=k) (hc:ws.length=k+1) : a8 false ws=2^pairs.length - 1:=by
 have e:=m2 h;rw [aF m,List.length_map,hc] at e;have i:zs.length=k:=by omega
 apply aq;intro r;rw [k0,ar]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,aJ];have l:=hp _ (List.getElem_mem hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=N7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (B7 M pairs[r].1 pairs[r].2) h (by rw [aF m,List.length_map,hc,i])
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l4 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c9 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=List.any_eq_true.mp h1;change w.s0.testBit r=true at f;rw [l4 (j w hw)] at f;simp [hr] at f
lemma N0 {M target:ℕ} {pairs:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) : ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),h8 (c7 M) (e7 M) target nu zs s->s.card=zs.length -> ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\ ∀ r (hr:r < pairs.length), (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/ (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ aE _ hm);have l:=m2 t;rw [aC q] at l;have hs':s=insert a (insert b e):=by rw [hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw [hs'] at hc;simp only [length_cons] at hc;rcases m with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=Finset.card_insert_le b e;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc;have:=Finset.card_insert_le a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw [aC q];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=N7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (B7 M pairs[r].1 pairs[r].2) t k
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases B7 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at m;obtain ⟨j,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw [hs',aC (by simp [zl,j]),aC p]
      have k:(insert z e).card=zs.length:=by
       rw [aC q];simp only [length_cons] at hc;omega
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
            . subst v;rcases B7 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases Iw M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [v,hw],z1⟩
        . have i:R' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',i.trans (fun u hu=>hs' ▸ by simp [hu]),f.trans (fun u hu=>hs' ▸ by simp [hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ aE _ hm);have l:=m2 t;rw [aC q] at l;have hs':s=insert a e:=by rw [hs];ext x;simp
    have j:a ∉ e:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [length_cons] at hc;omega
    have zk:s.card=e.card+1:=by rw [hs',aC j]
    have k:(insert z e).card=zs.length+1:=by
     rw [aC q];simp only [length_cons] at hc;omega
    have zi:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have o:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=N7 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (B7 M pairs[r].1 pairs[r].2) t k
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩;rw [zi,au,au,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma V4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (ws:List B) (i:∀ w ∈ ws,b9 M pairs lanes w) (R S:Finset ℕ) (hR:R ⊆ (ws.map B.tt).toFinset) (hS:S ⊆ (ws.map B.tt).toFinset) (s:Disjoint R S) (z0:∀ r (hr:r < pairs.length), (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/ (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) : o4 (2^pairs.length - 1) ws=true:=by
 rw [P8,and_eq_true]
 set m60:=2^pairs.length - 1
 set e:=m60^^^f8 ws
 have z:∀ w ∈ ws,land e w.s0≠0->w.tt ∈ R:=by
  intro w hw p
  have z1:∃ r,(e&&&w.s0).testBit r=true:=by
   by_contra x;push Not at x
   apply p;apply aq;intro r;have h0:(e&&&w.s0).testBit r=false:=by cases hb:(e&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (x r)
   rw [g6,Nat.zero_testBit,h0]
  obtain ⟨r,f⟩:=z1;rw [aj,and_eq_true] at f;have m:=f.2;rw [l4 (i w hw)] at m
  split_ifs at m with hr
  rw [and_eq_true,Bool.not_eq_true'] at m;have k:w.s1.testBit r=true:=by rw [k7 (i w hw)];simp [hr,m.1,m.2]
  have l:(f8 ws).testBit r=false:=by
   have ho:=f.1;simp only [e,m60,au,ar,hr,decide_true] at ho
   cases hd:(f8 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z0 r hr with ⟨u,hu,h,j⟩ | ⟨u,hu,h,j⟩
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [k7 (i w' hw')];simp [hr,h,j]
    have q:=I1 ws r l w hw w' hw' k hw'_s1;exact q ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [k7 (i w' hw')];simp [hr,h,j]
    have q:=I1 ws r l w hw w' hw' k hw'_s1;rw [<- q,m.1] at h;cases h
 have y:∀ w ∈ ws,land e w.a0≠0->w.tt ∈ S:=by
  intro w hw p
  have z1:∃ r,(e&&&w.a0).testBit r=true:=by
   by_contra x;push Not at x
   apply p;apply aq;intro r;have h0:(e&&&w.a0).testBit r=false:=by cases hb:(e&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (x r)
   rw [g6,Nat.zero_testBit,h0]
  obtain ⟨r,f⟩:=z1;rw [aj,and_eq_true] at f;have n:=f.2;rw [t8 (i w hw)] at n
  split_ifs at n with hr
  rw [and_eq_true,Bool.not_eq_true'] at n;have k:w.s1.testBit r=true:=by rw [k7 (i w hw)];simp [hr,n.1,n.2]
  have l:(f8 ws).testBit r=false:=by
   have ho:=f.1;simp only [e,m60,au,ar,hr,decide_true] at ho
   cases hd:(f8 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z0 r hr with ⟨u,hu,h,j⟩ | ⟨u,hu,h,j⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [k7 (i w' hw')];simp [hr,h,j]
    have q:=I1 ws r l w hw w' hw' k hw'_s1;rw [<- q,n.1] at h;cases h
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [k7 (i w' hw')];simp [hr,h,j]
    have q:=I1 ws r l w hw w' hw' k hw'_s1;exact q ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw;unfold C2;rw [or_eq_true]
   by_cases h1:land e w.s0=0
   . exact Or.inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp s (z w hw h1) (y w hw h2)
 . rw [beq_eq];apply aq;intro r;rw [Hb,ar]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,aJ];rcases z0 r hr with ⟨u,hu,h,j⟩ | ⟨u,hu,h,j⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));refine ⟨w,hw,?_⟩
       have t:beq (land e w.a0) 0=true:=beq_eq.mpr (by
        by_contra p;exact Finset.disjoint_left.mp s hu (y w hw p))
       unfold w4;simp only [t,↓reduceIte]
       by_cases v:beq (land e w.s0) 0=true
       . simp only [v,↓reduceIte];rw [k7 (i w hw)];simp [hr,h,j]
       . simp only [v,false_eq_true,↓reduceIte];rw [l4 (i w hw)];simp [hr,h,j]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));refine ⟨w,hw,?_⟩
       have v:beq (land e w.s0) 0=true:=beq_eq.mpr (by
        by_contra p;exact Finset.disjoint_right.mp s hu (z w hw p))
       unfold w4;simp only [v,↓reduceIte]
       by_cases t:beq (land e w.a0) 0=true
       . simp only [t,↓reduceIte];rw [k7 (i w hw)];simp [hr,h,j]
       . simp only [t,false_eq_true,↓reduceIte];rw [t8 (i w hw)];simp [hr,h,j]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(w4 e w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,o⟩:=List.any_eq_true.mp ha;unfold w4 at o
       split_ifs at o
       . rw [k7 (i w hw)] at o;simp [hr] at o
       . rw [t8 (i w hw)] at o;simp [hr] at o
       . rw [l4 (i w hw)] at o;simp [hr] at o
lemma N4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {k nu:ℕ} {zs:List ℕ} {ws:List B} (l:(ws.map B.tt).Nodup) (j:∀ w ∈ ws,b9 M pairs lanes w) (h:h8 (c7 M) (e7 M) target nu zs (ws.map B.tt).toFinset) (hle:zs.length<=k) (hc:ws.length=k) : o4 (2^pairs.length - 1) ws=true:=by
 have f:=m2 h;rw [aF l,List.length_map,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=z3 hp l j h (Nat.le_refl _) (by omega);refine V4 ws j (ws.map B.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [k0,ar] at i;simp only [hr,decide_true,aJ] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [l4 (j w hw)] at e;simp only [hr,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    N0 hp zs nu (ws.map B.tt).toFinset h (by rw [aF l,List.length_map,hc,o])
   exact V4 ws j R S hR hS m p
lemma Hc {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {k nu:ℕ} {zs:List ℕ} {nw:B} {r:List B} (z:((nw::r).map B.tt).Nodup) (q:∀ w ∈ nw::r,b9 M pairs lanes w) (h:h8 (c7 M) (e7 M) target nu zs ((nw::r).map B.tt).toFinset) (hle:zs.length<=k) (hc:(nw::r).length=k) : (beq (lor (a8 true r) nw.s0) (2^pairs.length - 1) || beq (lor (a8 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=m2 h;rw [aF z,List.length_map,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map B.tt).toFinset/\S ⊆ ((nw::r).map B.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=z3 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map B.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [k0,ar] at p;simp only [hi,decide_true,aJ] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [l4 (q w hw)] at n;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at n;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact N0 hp zs nu _ h (by rw [aF z,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length<=i->(a8 true r).testBit i=false:=fun i hi=>by
  rw [k0];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [k7 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [or_eq_true,beq_eq,beq_eq]
 by_cases t:nw.tt ∈ R
 . left;apply aq;intro i;rw [g8,ak,ar]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,or_eq_true];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));rcases mem_cons.mp hw with rfl | f
       . right;rw [l4 e];simp [hi,m,l]
       . left;rw [k0,aJ];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [k7 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));rcases mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp z0 t)
       . left;rw [k0,aJ];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [k7 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),ah];rw [l4 e];simp [hi]
 . right;apply aq;intro i;rw [g8,ak,ar]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,or_eq_true];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));rcases mem_cons.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [k0,aJ];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [k7 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));rcases mem_cons.mp hw with rfl | f
       . right;rw [t8 e];simp [hi,m,l]
       . left;rw [k0,aJ];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [k7 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (Nat.le_of_not_lt hi),ah];rw [t8 e];simp [hi]
lemma X1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) {k nu:ℕ} {zs:List ℕ} {nw kw:B} {r:List B} (z1:((nw::kw::r).map B.tt).Nodup) (t:∀ w ∈ nw::kw::r,b9 M pairs lanes w) (h:h8 (c7 M) (e7 M) target nu zs ((nw::kw::r).map B.tt).toFinset) (hle:zs.length<=k) (hc:(nw::kw::r).length=k) : y4 (2^pairs.length - 1) (a8 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=m2 h;rw [aF z1,List.length_map,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map B.tt).toFinset/\S ⊆ ((nw::kw::r).map B.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=z3 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map B.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [k0,ar] at v;simp only [hi,decide_true,aJ] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [l4 (t w hw)] at m;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at m;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact N0 hp zs nu _ h (by rw [aF z1,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length<=i->(a8 true r).testBit i=false:=fun i hi=>by
  rw [k0];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [k7 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (a8 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply aq;intro i;rw [g8,g8,ak,ak,ar]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,or_eq_true];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte,false_eq_true];rw [l4 e];simp [hi,p,o]
      . rcases mem_cons.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte,false_eq_true];rw [l4 f];simp [hi,p,o]
        . left;left;rw [k0,aJ];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [k7 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,false_eq_true];rw [t8 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases mem_cons.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,false_eq_true];rw [t8 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [k0,aJ];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [k7 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (Nat.le_of_not_lt hi),ah]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,false_eq_true]
    . rw [t8 e,t8 f];simp [hi]
    . rw [t8 e,l4 f];simp [hi]
    . rw [l4 e,t8 f];simp [hi]
    . rw [l4 e,l4 f];simp [hi]
 unfold y4;simp only [a7,b8,or_eq_true,beq_eq]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>Finset.disjoint_left.mp l z) (by simp) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>Finset.disjoint_left.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>Finset.disjoint_left.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma N9 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List B} (k:(ws.map B.tt).Nodup) (h:h8 (c7 M) (e7 M) target nb.toNat zs (ws.map B.tt).toFinset) (t:zs.length<=1) : r9 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=I0 k h;simp [r9,b8,ha]
 | cons z zs =>
  have q:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [length_cons] at t;omega);subst q
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,v,rfl,hz⟩,j,hs,rfl⟩,f⟩ |
            ⟨o,⟨A,e,⟨a,rfl,hz⟩,j,hs,rfl⟩,f⟩⟩
  . change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ aE _ hm)
    have n:e=∅:=by
     have hc:=congrArg Finset.card f;rw [aC l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map B.tt).toFinset={a,b}:=by simpa using hs
    have p:ws.length=2:=by
     rw [<- List.length_map B.tt,<- aF k,hs',Finset.card_pair v]
    match ws,p,hs' with
    | [x,y],_,hs' =>
     have i:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have r:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      simp only [az,aB] at hx hy;have s:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp k).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) s | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [c7,aA,az,aB] at hz;rcases r with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [r9,b8,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [r9,b8,or_eq_true,beq_eq,g6];left;rw [h1,h2,an,<- he]
       . simp only [r9,b8,or_eq_true,beq_eq,g8];right;rw [h1,h2,aH,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ aE _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [aC l,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst n;have m:z=target:=Finset.singleton_injective (by simpa using f);subst m;have hs':(ws.map B.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=I0 k hs';simp only [e7,aA,aB] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [r9,b8,hx,u]
lemma W4 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List B} (qd:(ws.map B.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (qb:target≠0) (qa:target≠M) (h:h8 (c7 M) (e7 M) target nb.toNat zs (ws.map B.tt).toFinset) (hle:zs.length<=2) : w5 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aq;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [aj,au,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply aq;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [aj,ak,au] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length<=1
 . have zu:=N9 qd h h1
   cases ws with
   | nil=>simp [r9] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [w5,r9] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [r9,b8,or_eq_true,beq_eq] at zu;simp only [w5,a7,b8,or_eq_true,beq_eq];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [r9] at zu
 . have zw:zs.length=2:=by omega
   have zc:=m2 h;rw [aF qd,List.length_map,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have qv:∃ isU1 isU2 s1 f7,
      isU1.toNat+isU2.toNat<=nb.toNat /\
      o2 (c7 M) (e7 M) isU1 (ws.map B.tt).toFinset z1 s1 /\
      o2 (c7 M) (e7 M) isU2 s1 z2 f7/\f7={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨f7,⟨zh,zb⟩ | ⟨qu,zh,zb⟩⟩⟩ | ⟨qw,hs1,⟨f7,⟨zh,zb⟩ | ⟨qu,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,f7,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,f7,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,f7,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,f7,by cases nb <;> simp at qw qu,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,f7,zf,⟨A1,rest1,s,qk,hs0,rfl⟩,⟨A2,zp,o,qj,hs1,rfl⟩,zb⟩:=qv;have qr:z2 ∉ zp:=fun hm=>qj (hs1 ▸ aE _ hm)
    have qt:zp=∅:=by
     have hc:=congrArg Finset.card zb;rw [aC qr,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst qt;have hz2g:z2=target:=Finset.singleton_injective (by simpa using zb);subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have zj:z1 ∉ rest1:=fun hm=>qk (hs0 ▸ aE _ hm)
    have zz:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ aD _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
     . rcases s with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ aD _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,zc,zz with
    | [x],_,_ =>
     have zm:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,zy,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=zm ▸ aD _ (by simp);have hb:b ∈ ({x.tt}:Finset ℕ):=zm ▸ aD _ (by simp);simp only [aB] at ha hb;exact zy (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,za⟩;have qs:x.tt=a:=(Finset.mem_singleton.mp (zm ▸ aD _ (by simp))).symm;have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
      have zt:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=zm ▸ aE _ hu;simpa [qs] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,z,rfl,l⟩;have zq:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 zt;have hu:u=z1\/u=a:=by simpa using zq (by simp)
       have hv:v=z1\/v=a:=by simpa using zq (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have z0:=j a (qs ▸ zr x (by simp));simp only [c7,aA,az,aB] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact qb (h.trans (e ▸ z0.1))
         . exact qa (h.trans (e ▸ z0.2))
       . rcases l.1 with h | h
         . exact qb (h.trans (an _ _ ▸ e ▸ z0.1))
         . exact qa (h.trans (aH _ _ ▸ e ▸ z0.2))
      | true =>
       cases nb <;> simp at zf
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp qd).1
     have qh:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- qh] at hu;simpa only [az,aB] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      have qf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (aD _ (by simp));have hb:=i b (aD _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl zy | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have zl:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [c7,aA,az,aB] at za;rcases qf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact za.1
       . rcases za.1 with h | h
         . left;rw [h,an]
         . right;rw [h,aH]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zd:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
       have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zd with rfl | rfl
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (aE _ hv),Or.inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (aE _ hu),Or.inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zi⟩:=ze;simp only [c7,aA,az,aB] at l
       have zg:target=z1&&&w\/target=z1|||w:=by
        rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,an]
          . right;rw [h,aH]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply aq;intro r;simp only [aj,ak];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [w5,a7,b8,or_eq_true,beq_eq,g6,g8];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
       . right;right;left;rw [h,(f x.tt y.tt).1]
       . left;rw [h,(f x.tt y.tt).2.1]
       . right;right;left;rw [h,an x.tt y.tt,(f y.tt x.tt).1,an]
       . right;left;rw [h,an x.tt y.tt,(f y.tt x.tt).2.1]
       . left;rw [h,(f x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(f x.tt y.tt).2.2.2]
       . right;left;rw [h,aH x.tt y.tt,(f y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,aH x.tt y.tt,(f y.tt x.tt).2.2.2,aH]
      | true =>
       cases nb with
       | false=>simp at zf
       | true =>
        rcases o with ⟨u,rfl,l⟩;have qi:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
        have zk:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp l).1;rw [<- qi] at h1;have:=congrArg (M^^^·) h1;simpa [<- Nat.xor_assoc] using this.symm
        simp only [w5,a7,b8,or_eq_true,beq_eq,g6,g8,o6];rcases zl with he | he
        . right;right;right;right;left;exact he.symm.trans zk
        . right;right;right;right;right;left;exact he.symm.trans zk
     | true =>
      cases nb with
      | false=>simp at zf
      | true =>
       cases isU2 with
       | true=>simp at zf
       | false =>
        rcases s with ⟨a,rfl,za⟩;rcases o with ⟨u,v,z,rfl,l⟩;have qp:a=x.tt\/a=y.tt:=i a (aD _ (by simp));have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp za).1
        have zd:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _;simpa using this
        have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zd with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (aE _ hv),Or.inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (aE _ hu),Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zi⟩:=ze;simp only [c7,aA,az,aB] at l
        have zg:target=z1&&&w\/target=z1|||w:=by
         rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw [h,an]
           . right;rw [h,aH]
        simp only [w5,a7,b8,or_eq_true,beq_eq,g6,g8,o6];rcases qp with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso;have z0:=j x.tt (zr x (by simp));rcases zg with h | h
          . exact qb (h.trans (e ▸ z0.1))
          . exact qa (h.trans (e ▸ z0.2))
        . rcases zg with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases zg with h | h
          . right;right;right;right;right;right;right;right;left;rw [an];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [aH];exact (e ▸ h).symm
        . exfalso;have z0:=j y.tt (zr y (by simp));rcases zg with h | h
          . exact qb (h.trans (e ▸ z0.1))
          . exact qa (h.trans (e ▸ z0.2))
    | [x,y,w],_,_ =>
     have zv:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp qd;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have qg:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have zo:(A1 ∪ rest1).card=3:=by
      rw [<- qg,aC (by simp [zv.1,zv.2.1]),
        aC (by simp [zv.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩
      have zn:rest1.card<=1:=by
       cases isU2
       . rcases o with ⟨u,v,z,rfl,_⟩;have qm:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
         rw [aC zj] at qm;omega
       . rcases o with ⟨u,rfl,_⟩;have qn:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [aC zj] at qn;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have qn:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [aC zj] at qn;have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zn:rest1.card=1:=by
        have qm:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair z]
        rw [aC zj] at qm;omega
       obtain ⟨c,ql⟩:=Finset.card_eq_one.mp zn;subst ql
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [az,aB] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have zx:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [qg];ext q;simp only [Finset.mem_union,az,aB];tauto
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
        simp only [az,aB] at ha hb hc'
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
       simp only [c7,aA,az,aB] at za l
       have zg:target=z1&&&c\/target=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,an]
          . right;rw [h,aH]
       simp only [w5,a7,b8,or_eq_true,beq_eq,g6,g8]
       have qe:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply aq;intro k;simp only [aj,ak];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases qc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases za.1 with rfl | rfl <;> rcases zg with h | h
       all_goals
        try (rw [an y.tt x.tt] at h)
        try (rw [aH y.tt x.tt] at h)
        try (rw [an w.tt x.tt] at h)
        try (rw [aH w.tt x.tt] at h)
        try (rw [an w.tt y.tt] at h)
        try (rw [aH w.tt y.tt] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [<- h]
    | _::_::_::_::_,hc,_=>simp only [length_cons] at hc;omega
def g0 (ws:List B) (l:ℕ):ℕ:=(ws.map fun w=>a5 w.c l).sum
lemma Gl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ws:List B} (k:(ws.map B.tt).Nodup) (i:∀ w ∈ ws,b9 M pairs lanes w) {l:ℕ} (hl:l < lanes.length) :
  g0 ws l<=((ws.map B.tt).toFinset.filter (fun t=>e9 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g0]
 | cons w e ih =>
  have hnd':=List.nodup_cons.mp k;have f:=i w (by simp);have h:∀ x ∈ e,b9 M pairs lanes x:=fun x hx=>i x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(k8 f).2 l hl;simp only [g0,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (e.map B.tt).toFinset.filter (fun t=>e9 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:e9 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,aC j];unfold g0 at iht;omega
  . have n:a5 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def o3 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List B):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a5 pz l<=62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu<=1 /\
   k6 (c7 M_l) (e7 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,i6 M_l av (w.tt&&&M_l)) /\
   a5 pz l+lb_l+g0 ws l=32+u+k
lemma Gt {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List B} (h:o3 avM_fn lanes k nu2 pz ws) (hle:nu1<=nu2) : o3 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma B1 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\ 1<=p.2/\¬ i4 (c7 p.1) (e7 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k nu pz:ℕ} {zs:List ℕ} {ws:List B} (z1:(ws.map B.tt).Nodup) (x:∀ w ∈ ws,b9 M pairs lanes w) (j:o3 avM_fn lanes k nu pz ws) (z:h8 (c7 M) (e7 M) target nu zs (ws.map B.tt).toFinset) (hle:zs.length<=k) : pz&&&e3 lanes.length=e3 lanes.length:=by
 rw [q7 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map B.tt).toFinset,i6 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=U4 e o n zs nu (ws.map B.tt).toFinset av z i;have f:=X0 q v
 have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact z0 (I8 f (by omega) y)
 have hfc:=Gl z1 x hl;omega
lemma Gg {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List B} {a b:B} : ∀ (l1 acc:List B) (accCut:ℕ) (e:List B) (c:i1), (c ∈ i7 j m60 i d f sz ls pz ws a b (c9 d a) (c9 d b) (lor accCut (a8 d l1)) (g1 k (l1.reverse++acc) e) e false \/ c ∈ i7 j m60 i d f sz ls pz ws a b (c9 d a) (c9 d b) (lor accCut (a8 d l1)) (g1 k (l1.reverse++acc) e) e true) -> c ∈ i9 j m60 i d f sz ls pz ws a (c9 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,i9,mem_append,List.reverse_nil,x6,g8,Nat.or_zero] at hc ⊢;rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,i9,mem_append];right;apply ih (y::acc) (lor accCut (c9 d y)) e c;simpa [ay,ax,l9,g8,aG] using hc
lemma Gh {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List B} {a b:B} : ∀ (l0 acc:List B) (accCut:ℕ) (l1 e:List B) (c:i1), (c ∈ i7 i m60 h d f sz ls pz ws a b (c9 d a) (c9 d b) (lor (lor accCut (a8 d l0)) (a8 d l1)) (g1 (l0.reverse++acc) l1.reverse e) e false \/ c ∈ i7 i m60 h d f sz ls pz ws a b (c9 d a) (c9 d b) (lor (lor accCut (a8 d l0)) (a8 d l1)) (g1 (l0.reverse++acc) l1.reverse e) e true) -> c ∈ h7 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [List.nil_append,h7,mem_append,List.reverse_nil,x6,g8,Nat.or_zero] at hc ⊢;left;exact Gg l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [List.cons_append,h7,mem_append];right;apply ih (y::acc) (lor accCut (c9 d y)) l1 e c;simpa [ay,ax,l9,g8,aG] using hc
lemma Hi {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List B} {a:B} : ∀ (l0 acc:List B) (accCut:ℕ) (e:List B) (c:i1), c ∈ B4 i m60 h f sz ls pz ws a (lor accCut (a8 false l0)) ((l0.reverse++acc).reverse++e) e -> c ∈ t0 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [List.nil_append,t0,mem_append,List.reverse_nil,x6,g8,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [List.cons_append,t0,mem_append];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [ay,ax,l9,c9,g8,aG] using hc
lemma X6 {l1 l2:List B} (hp:l1.Perm l2) (l:ℕ):g0 l1 l=g0 l2 l :=
 (hp.map _).sum_eq
lemma Fs {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {k nu pz:ℕ} {ws r:List B} {a b nw:B} (n:Bool) (m:b9 M pairs lanes a) (o:b9 M pairs lanes b) (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt) (zd:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b)) (zo:nw.tt ∈ c7 M a.tt b.tt) (y:ws.Perm (a::b::r)) (ze:o3 avM_fn lanes (k+1) nu pz ws) (zk:∀ l < lanes.length,32<=a5 pz l) (z2 z1:Bool) : let z0:=(pz+(a.c&&&b.c)) - nw.c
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
  o3 avM_fn lanes k nu pz' cws /\
  (z0 < 64^lanes.length/\∀ l < lanes.length,a5 z0 l<=62 /\
   a5 z0 l+a5 nw.c l=a5 pz l+a5 (a.c&&&b.c) l):=by
 have h:=k8 m;have i:=k8 o;have zm:a.c&&&b.c < 64^lanes.length:=q6 h.1
 have zn:nw.c < 64^lanes.length:=by
  rw [zd];cases n <;> simp only [↓reduceIte,false_eq_true]
  . exact p9 (p9 m.ha.1 o.ha.1) (q6 m.hb.1)
  . exact p9 (q6 m.ha.1) (p9 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,a5 nw.c l<=1:=by
  intro l hl;rw [zd];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,false_eq_true,q9,m8]
  . exact Hm h1 h2 h3 h4
  . exact Ht h1 h2 h3 h4
 have zg:∀ l < lanes.length,a5 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [q9];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (J5 h1 h2).1
 have zl:=N3 lanes.length pz (a.c&&&b.c) ze.1 zm (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have p:=j9 lanes.length (pz+(a.c&&&b.c)) nw.c zl.1 zn (fun l hl=>by
  rw [zl.2 l hl];have:=zk l hl;have:=z l hl;omega)
 have qa:=Gd m o n
 have e:∀ l < lanes.length,a5 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=a5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a5 ((pz+(a.c&&&b.c)) - nw.c) l+a5 nw.c l=a5 pz l+a5 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zl.2 l hl];have zu:=(ze.2 l hl).1;have h32:=zk l hl;have hcz:=z l hl;have hle_cz:a5 (a.c&&&b.c) l<=a5 nw.c l:=by rw [zd];exact qa l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu<=1 /\
    k6 (c7 M_l) (e7 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),i6 M_l av' (w.tt&&&M_l)) /\
    a5 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g0 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zr,zc,f,heq⟩:=ze.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:g0 ws l=a5 a.c l+a5 b.c l+g0 r l:=by
   rw [X6 y l];simp only [g0,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g0 (nw::r) l=a5 nw.c l+g0 r l:=by
   simp only [g0,List.map_cons,List.sum_cons]
  have ⟨_,_,zj⟩:=e l hl;have zx:=(h.2 l hl).1;have zw:=(i.2 l hl).1
  by_cases v:a5 a.c l=0/\a5 b.c l=0
  . rcases V7 av (f a s) (f b q) zo with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zr,V3 zc,?_,?_⟩
      . intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | hwb | zi
        . exact za
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (zb w zi)
      . have zy:a5 (a.c&&&b.c) l=0:=by rw [q9,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zr,V5 zc ha' hb' hab' hz',?_,?_⟩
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
      . have zy:a5 (a.c&&&b.c) l=0:=by rw [q9,v.1,v.2];rfl
        omega
  . have zq:a5 a.c l=1\/a5 b.c l=1:=by omega
    have za:i6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zq with zt | zs
     . rcases (q8 _ _).mp ((h.2 l hl).2 zt) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,false_eq_true]
         . rw [p4,h0];left;simp
         . rw [q2,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,false_eq_true]
         . rw [p4,h1,an,al,Nat.and_self];exact f b q
         . rw [q2,h1,aH,w9 (by rw [al,Nat.and_self])];right;left;rfl
     . rcases (q8 _ _).mp ((i.2 l hl).2 zs) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,false_eq_true]
         . rw [p4,h0];left;simp
         . rw [q2,h0,Nat.or_zero];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,false_eq_true]
         . rw [p4,h1,al,Nat.and_self];exact f a s
         . rw [q2,h1,w9 (by rw [al,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,zr,zc,?_,?_⟩
    . intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | hwb | zi
      . exact za
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (zb w zi)
    . have hrel:=(Hl zx zw).2 zq;rw [q9] at zj;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases z2 <;> cases z1
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),heq'⟩
 . have zv:=j9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zv.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zu:=(e l hl).1;have zz:=(e l hl).2.1;have zs:=(i.2 l hl).1;rw [zv.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have zh:g0 (nw::b::r) l=a5 b.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [zh];omega
 . have zf:=j9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zu:=(e l hl).1;have zz:=(e l hl).2.1;have zt:=(h.2 l hl).1;rw [zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have zh:g0 (nw::a::r) l=a5 a.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [zh];omega
 . have zf:=j9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zp:=j9 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 i.1
    (fun l hl=>by rw [zf.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zp.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zu:=(e l hl).1;have zz:=(e l hl).2.1;have zt:=(h.2 l hl).1;have zs:=(i.2 l hl).1;rw [zp.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zh:g0 (nw::a::b::r) l=a5 a.c l+a5 b.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [zh];omega
lemma Fy {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (y:∀ p ∈ lanes,p.1&&&M=p.1) {k pz:ℕ} {ws r:List B} {a nw:B} (zb:b9 M pairs lanes a) (z2:nw.tt=M^^^a.tt) (zc:nw.c=a.c) (z1:nw.tt ∈ e7 M a.tt) (v:ws.Perm (a::r)) (n:o3 avM_fn lanes (k+1) 1 pz ws) (j:∀ l < lanes.length,32<=a5 pz l) (o:Bool) : let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let cws:=if o then nw::a::r else nw::r
  o3 avM_fn lanes k 0 pz' cws /\
  (z < 64^lanes.length/\∀ l < lanes.length,a5 z l<=62/\a5 z l=a5 pz l - a5 a.c l):=by
 have h:=k8 zb
 have e:=j9 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0<=1 /\
    k6 (c7 M_l) (e7 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),i6 M_l av' (w.tt&&&M_l)) /\
    a5 (pz - a.c) l+lb_l+g0 (nw::r) l=32+u'+k:=by
  intro l hl
  have za:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp [hx])
  have hsum_ws:g0 ws l=a5 a.c l+g0 r l:=by
   rw [X6 v l];simp only [g0,List.map_cons,List.sum_cons]
  have hsum_nwr:g0 (nw::r) l=a5 a.c l+g0 r l:=by
   simp only [g0,List.map_cons,List.sum_cons,zc]
  have hca1:=(h.2 l hl).1;have ze:=j l hl;rw [e.2 l hl]
  by_cases hca0:a5 a.c l=0
  . rcases V8 (y _ za) av (f a m) z1 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,V3 t,?_,by omega⟩;intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw [hwa];exact f a m
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,V6 t ha' hz',?_,by omega⟩;intro w hw;simp only [mem_cons] at hw;rcases hw with rfl | hwa | z0
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [hwa];rcases f a m with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':a5 a.c l=1:=by omega
    have q:i6 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z2,E1 (y _ za)];rcases (q8 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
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
 . have zd:=j9 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zd.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have ze:=j l hl;have hca:=(h.2 l hl).1;rw [zd.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g0 (nw::a::r) l=a5 a.c l+g0 (nw::r) l:=by
    simp only [g0,List.map_cons,List.sum_cons];omega
   rw [e.2 l hl] at heq';omega
lemma N6 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (k i sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List B->Bool) (ws:List B) (z1:∀ w ∈ ws,b9 M pairs lanes w) (zb:sz<=i) (ze:e=ble (succ sz) i) : ∀ o f, ws=f.reverse++o ->
   (t0 M (2^pairs.length - 1) k i sz ls pz ws o f (V f)).any (fun s=>m s.ls s.pz s.ws)=true ->
    A0 M (2^pairs.length - 1) k (V ws) ls pz e m ws o f=true:=by
 have z:ble sz i=true:=ble_eq.mpr zb;intro o;induction o with
 | nil=>intro _ _ h;cases h
 | cons a n ih =>
  intro f y h;simp only [t0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (A0 M (2^pairs.length - 1) k (V ws) ls pz e m ws n (a::f)) true _=true;rw [b8,or_eq_true];rcases h with h1 | h2
  . left;unfold B4 at h1
    cases hp':y0 ls a.tt (xor M a.tt)
    . simp only [hp',ad,↓reduceIte,any_nil,false_eq_true] at h1
    cases hg':beq (land (sub pz a.c) k) k
    . simp only [hp',hg',ac,ad,false_eq_true,↓reduceIte,any_nil] at h1
    cases hf':q3 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ac,ad,false_eq_true,↓reduceIte,any_nil] at h1
    simp only [hp',hg',hf',ac,false_eq_true,↓reduceIte,any_append,j5,List.any_cons,any_nil,aI,z,ae,<- ze,k5,or_eq_true] at h1;simp only [Q7,a7,c6,n0,j0,b8,k5]
    have q:beq (lor (a8 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have p:=z1 a z0
     have zc:∀ r,pairs.length<=r->(a8 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [ak,k0,k7 p]
      have h1:ws.any (fun w=>(c9 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [l4 (z1 w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have l:∀ (x:ℕ),lor (lor (a8 false f) (a8 false n)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (a8 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx v;apply aq;intro r;rw [g8,ar]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have u:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw [ak,ar];simp [hr]
         . rw [<- g8,v,ar];simp [hr]
        rw [<- hx] at u
        have t:a8 false ws|||a.s1=((a8 false f|||a8 false n)|||a.a0)|||a.s0:=by
         rw [y,x0,P0,l9,<- Hs p];apply aq;intro j;simp only [ak,c9,c6]
         cases (a8 false f).testBit j <;> cases (a8 false n).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [t];exact u
      . simp only [hr,decide_false];exact zc r (Nat.le_of_not_lt hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(and_eq_true_iff.mp hd).1;exact l _ rfl (Or.inl (beq_eq.mp hb))
     . have hb:=(and_eq_true_iff.mp (and_eq_true_iff.mp hk).1).2;exact l _ rfl (Or.inr (beq_eq.mp hb))
    simp only [q,hp',hg',hf',↓reduceIte];rw [or_eq_true];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp hd;simp only [hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp hk;obtain ⟨h2',zd⟩:=and_eq_true_iff.mp h1';obtain ⟨ha,z2⟩:=and_eq_true_iff.mp h2';simp only [ha,z2,zd,hn,↓reduceIte]
  . right
    have za:V (a::f)=lor (V f) a.s0:=by
     change a.s0|||V f=V f|||a.s0;exact aH _ _
    rw [<- za] at h2;exact ih (a::f) (by simpa [ay,ax] using y) h2
lemma H7 {L pz δ c:ℕ} (p:pz < 64^L) (m:∀ l < L,32<=a5 pz l) (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,a5 δ l<=1) (n:c < 64^L) (o:∀ l < L,a5 c l<=1) (h1:beq (land (sub pz δ) (e3 L)) (e3 L)=true) (h2:beq (land (sub (sub pz δ) c) (e3 L)) (e3 L)=true) : beq (land (sub pz c) (e3 L)) (e3 L)=true:=by
 have e:=j9 L pz δ p hδ_lt (fun l hl=>by have:=m l hl;have:=hδ_le l hl;omega)
 have k:∀ l < L,32<=a5 (pz - δ) l :=
  (q7 L (pz - δ) e.1).mp (by simpa [g6,beq_eq] using h1)
 have i:=j9 L (pz - δ) c e.1 n (fun l hl=>by have:=k l hl;have:=o l hl;omega)
 have j:∀ l < L,32<=a5 (pz - δ - c) l :=
  (q7 L (pz - δ - c) i.1).mp (by simpa [g6,beq_eq] using h2)
 have f:=j9 L pz c p n (fun l hl=>by have:=m l hl;have:=o l hl;omega)
 exact beq_eq.mpr ((q7 L (pz - c) f.1).mpr fun l hl=>by
  have hA:=e.2 l hl;have hB:=i.2 l hl;have hC:=f.2 l hl;have hG:=j l hl;omega)
lemma W0 {L x1 y1 x2 y2:ℕ} (j:x1 < 64^L/\∀ l < L,a5 x1 l<=1) (h:y1 < 64^L/\∀ l < L,a5 y1 l<=1) (i:x2 < 64^L/\∀ l < L,a5 x2 l<=1) (f:y2 < 64^L/\∀ l < L,a5 y2 l<=1) : lor (land x1 y1) (land x2 y2) < 64^L /\ ∀ l < L,a5 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have e:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have k:(64:ℕ)^L=2^(6*L):=by rw [Nat.pow_mul]
  rw [k] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(e x1 y1 j.1 h.1).1;have h2:=(e x2 y2 i.1 f.1).1;refine ⟨(e _ _ h1 h2).2,fun l hl=>?_⟩;simp only [g8,g6,m8,q9];have a1:=j.2 l hl;have b1:=h.2 l hl;have a2:=i.2 l hl;have b2:=f.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;> decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma J4 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {w:B} (hw:b9 M pairs lanes w) : w.nc < 64^lanes.length/\∀ l < lanes.length,a5 w.nc l<=1:=by
 have hc:=k8 hw;have h1:l5 lanes.length < 64^lanes.length:=O4 lanes.length;have e:(64:ℕ)^lanes.length=2^(6*lanes.length):=by rw [Nat.pow_mul]
 rw [hw.hnc];refine ⟨by rw [e];exact Nat.xor_lt_two_pow (e ▸ h1) (e ▸ hc.1),fun l hl=>?_⟩;rw [E5,D5 lanes.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases a5 w.c l <;> decide
lemma U9 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List B} {a b:B} (f:Bool) (k:∀ w ∈ ws,b9 M pairs lanes w) (ha:a ∈ ws) (hb:b ∈ ws) (h:lor (V ws) (land (if f then lor a.lo b.lo else land a.lo b.lo) (xor (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi)))=2^pairs.length - 1) : V ws=2^pairs.length - 1:=by
 apply aq;intro r;have ha':=k a ha;have hb':=k b hb;have i:=congrArg (fun x=>x.testBit r) h;rw [g8,g6,o6,ak,aj,au] at i;rw [<- i]
 cases e:(V ws).testBit r
 . simp only [ah]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r <;> simp_all
    have j:(V ws).testBit r=true:=by
     rw [k5,k0,aJ];exact ⟨a,ha,ht⟩
    rw [j] at e;cases e
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r <;> simp_all
    have j:(V ws).testBit r=true:=by
     rw [k5,k0,aJ];exact ⟨b,hb,ht⟩
    rw [j] at e;cases e
   rw [ha'.hs0,ha'.hs1,aj,au] at m;rw [hb'.hs0,hb'.hs1,aj,au] at l
   cases f <;> simp only [false_eq_true,↓reduceIte,g6,g8,aj,ak] <;>
   cases hal:a.lo.testBit r <;> cases hah:a.hi.testBit r <;> cases hbl:b.lo.testBit r <;> cases hbh:b.hi.testBit r <;> simp_all
 . simp
lemma Hq {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f sz ls pz:ℕ) (p:ℕ->ℕ->List B->Bool) (ws:List B) (zr:(ws.map B.tt).Nodup) (zj:∀ w ∈ ws,b9 M pairs lanes w) (t:pz < 64^lanes.length) (x:∀ l < lanes.length,32<=a5 pz l) (zq:succ sz=f) :
  (h7 M (2^pairs.length - 1) (e3 lanes.length) true f sz ls pz ws ws [] 0).any (fun s=>p s.ls s.pz s.ws)=true ->
   C5 M (2^pairs.length - 1) (e3 lanes.length) (shiftRight (e3 lanes.length) 5) (V ws) ls pz p ws (f0 pz (e3 lanes.length) ws)=true:=by
 let e:=e3 lanes.length
 let m60:=2^pairs.length - 1
 have zm:ble (sub sz 1) f=true:=ble_eq.mpr (by change sz - 1<=f;omega);have zl:ble sz f=true:=ble_eq.mpr (by omega);have zk:ble (succ sz) f=true:=ble_eq.mpr (by omega);have zp:beq sz f=false:=by cases h:beq sz f with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zo:beq (succ sz) f=true:=beq_eq.mpr zq;have zn:beq (succ (succ sz)) f=false:=by cases h:beq (succ (succ sz)) f with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zf:∀ (y:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   (i7 M m60 e true f sz ls pz ws a b a.s1 b.s1 (lor (Y j) (Y k)) (g1 j k i) i y).any (fun s=>p s.ls s.pz s.ws)=true ->
   g7 ls a.tt b.tt (if y then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if y then n9 M m60 e (shiftRight e 5) pz (beq (V ws) m60) p ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (Y j) (Y k)) (Y i) j k (f0 pz e i) (lor a.tt b.tt)
    else n8 m60 e (shiftRight e 5) pz (beq (V ws) m60) p ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (Y j) (Y k)) (Y i) j k (f0 pz e i) (land a.tt b.tt))=true:=by
  intro y a b j k i z h;have za:a ∈ ws:=z ▸ by simp
  have z2:b ∈ ws:=z ▸ by simp
  have n:=zj a za;have m:=zj b z2
  have v:a.c < 64^lanes.length/\∀ l < lanes.length,a5 a.c l<=1 :=
   ⟨(k8 n).1,fun l hl=>((k8 n).2 l hl).1⟩
  have u:b.c < 64^lanes.length/\∀ l < lanes.length,a5 b.c l<=1 :=
   ⟨(k8 m).1,fun l hl=>((k8 m).2 l hl).1⟩
  have hδ_and:=W0
   ⟨n.ha.1,fun l hl=>(n.ha.2 l hl).1⟩ (J4 m)
   ⟨m.ha.1,fun l hl=>(m.ha.2 l hl).1⟩ (J4 n)
  have hδ_or:=W0
   ⟨n.hb.1,fun l hl=>(n.hb.2 l hl).1⟩ (J4 m)
   ⟨m.hb.1,fun l hl=>(m.hb.2 l hl).1⟩ (J4 n)
  cases y <;> (
   unfold i7 at h
   simp only [false_eq_true,↓reduceIte,zm,zl,zk,zp,zo,zn,
    ad,ae,af,ag,ah,ai,j7] at h
   first
   | (
    cases o:g7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [o,ad,↓reduceIte,any_nil,false_eq_true] at h
    cases r:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only [o,r,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k3 (land a.tt b.tt) ws
    . simp only [o,r,hf,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    simp only [o,r,hf,ac,false_eq_true,↓reduceIte,any_append,j5,j6,or_eq_true] at h)
   | (
    cases o:g7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [o,ad,↓reduceIte,any_nil,false_eq_true] at h
    cases r:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only [o,r,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k4 M (lor a.tt b.tt) ws
    . simp only [o,r,hf,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    simp only [o,r,hf,ac,false_eq_true,↓reduceIte,any_append,j5,j6,or_eq_true] at h)
   refine ⟨o,?_⟩;simp only [n8,n9,false_eq_true,↓reduceIte];apply f6 r;rw [b8,b8,b8,or_eq_true,or_eq_true,or_eq_true];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1;simp only [<- j7] at hb;apply f6 hb
     first | unfold E6 | unfold F0
     apply f6 hf
     (first | unfold h9 | unfold i0);simp only [j0,m5];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨h1'',ze⟩:=and_eq_true_iff.mp h1';obtain ⟨zi,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨z1,hn⟩:=and_eq_true_iff.mp h2'
     have zt:beq (land (sub pz a.c) e) e=true:=by
      first
      | exact H7 t x hδ_and.1 hδ_and.2 v.1 v.2 r zi
      | exact H7 t x hδ_or.1 hδ_or.2 v.1 v.2 r zi
     apply f6 zt;simp only [<- j7] at hb;apply f6 hb
     first | unfold z7 | unfold z9
     apply f6 zi;simp only [<- j7] at ze;apply f6 ze
     first
     | (have hd:=w7 m60 (f2 e false a b) a j k (f0 pz e i);simp only [f2,false_eq_true,↓reduceIte,m5] at hd;rw [<- hd] at z1)
     | (have hd:=w7 m60 (f2 e true a b) a j k (f0 pz e i);simp only [f2,false_eq_true,↓reduceIte,m5] at hd;rw [<- hd] at z1)
     apply f6 z1;apply f6 hf;(first | unfold h9 | unfold i0);simp only [j0,m5];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨h1'',ze⟩:=and_eq_true_iff.mp h1';obtain ⟨zg,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨z1,hn⟩:=and_eq_true_iff.mp h2'
     have zs:beq (land (sub pz b.c) e) e=true:=by
      first
      | exact H7 t x hδ_and.1 hδ_and.2 u.1 u.2 r zg
      | exact H7 t x hδ_or.1 hδ_or.2 u.1 u.2 r zg
     apply f6 zs;simp only [<- j7] at hb;apply f6 hb
     first | unfold z7 | unfold z9
     apply f6 zg;simp only [<- j7] at ze;apply f6 ze
     first
     | (have hd:=w7 m60 (f2 e false a b) b j k (f0 pz e i);simp only [f2,false_eq_true,↓reduceIte,m5] at hd;rw [<- hd] at z1)
     | (have hd:=w7 m60 (f2 e true a b) b j k (f0 pz e i);simp only [f2,false_eq_true,↓reduceIte,m5] at hd;rw [<- hd] at z1)
     apply f6 z1;apply f6 hf;(first | unfold h9 | unfold i0);simp only [j0,m5];exact hn
   . right;right;right;obtain ⟨zh,h2'⟩:=and_eq_true_iff.mp h4;obtain ⟨z0,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(H9 (f2 e false a b) a b j k i).symm;simp only [f2,false_eq_true,↓reduceIte] at hc;rw [<- z] at hc;rw [<- hc] at z0;have q:=U9 false zj za z2 (beq_eq.mp z0);have zd:beq (V ws) m60=true:=beq_eq.mpr q;apply f6 zd;unfold P4;apply f6 zh;rw [q] at z0;apply f6 z0)
     | (have hc:=(H9 (f2 e true a b) a b j k i).symm;simp only [f2,false_eq_true,↓reduceIte] at hc;rw [<- z] at hc;rw [<- hc] at z0;have q:=U9 true zj za z2 (beq_eq.mp z0);have zd:beq (V ws) m60=true:=beq_eq.mpr q;apply f6 zd;unfold P6;apply f6 zh;rw [q] at z0;apply f6 z0)
     apply f6 hf;(first | unfold h9 | unfold i0);simp only [j0,m5];exact hn)
 change _->C5 M m60 e (shiftRight e 5) (V ws) ls pz p ws (f0 pz e ws)=true;rw [W5]
 rw [W3 pz e ls _ _
  (fun a b zc zb _ _ j k i tt=>n8 m60 e (shiftRight e 5) pz (beq (V ws) m60) p ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) zc zb j k (f0 pz e (i3 i)) tt)
  (fun a b zc zb _ _ j k i tt=>n9 M m60 e (shiftRight e 5) pz (beq (V ws) m60) p ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) zc zb j k (f0 pz e (i3 i)) tt)
  (fun a b zc j k i tt=>by simp only [j4])
  (fun a b zc j k i tt=>by simp only [j4])
  ws]
 exact N5 M m60 e f sz ls pz p ws zr _ _
  (fun a b j k i z h=>by have ⟨hp,hd⟩:=zf false a b j k i z h;exact ⟨hp,by simpa only [j4,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b j k i z h=>by have ⟨hp,hd⟩:=zf true a b j k i z h;exact ⟨hp,by simpa only [j4,↓reduceIte] using hd⟩)
lemma Hp (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List B->Bool) (ws:List B) (zb:(ws.map B.tt).Nodup) :
  (h7 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   F5 m m60 f (shiftRight f 5) ls pz n ws (d0 ws)=true:=by
 have z:ble (sub e 1) e=true:=ble_eq.mpr (by change e - 1<=e;omega);have y:ble e e=true:=ble_eq.mpr (le_refl _);have x:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have z1:beq e e=true:=beq_eq.mpr rfl;have z0:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (i7 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (Y k) (Y l)) (g1 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   x4 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold i7 at h
   simp only [false_eq_true,↓reduceIte,z,y,x,z1,z0,
    ad,ae,af,ag,ah,ai,j7] at h
   first
   | (
    cases j:g7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ad,↓reduceIte,any_nil,false_eq_true] at h
    cases p:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,p,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k3 (land a.tt b.tt) ws
    . simp only [j,p,hf,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    simp only [j,p,hf,ac,false_eq_true,↓reduceIte,any_append,any_nil,j5,j6,or_eq_true,aI] at h)
   | (
    cases j:g7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ad,↓reduceIte,any_nil,false_eq_true] at h
    cases p:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,p,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k4 m (lor a.tt b.tt) ws
    . simp only [j,p,hf,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    simp only [j,p,hf,ac,false_eq_true,↓reduceIte,any_append,any_nil,j5,j6,or_eq_true,aI] at h)
   refine ⟨j,?_⟩;simp only [x4,false_eq_true,↓reduceIte];rw [a7];apply f6 p;rw [a7,a7,a7,a7,a7,b8,b8,or_eq_true,or_eq_true];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h1;obtain ⟨hb,u⟩:=and_eq_true_iff.mp h1';obtain ⟨v,hn⟩:=and_eq_true_iff.mp h2';rw [a7];simp only [<- j7] at hb;apply f6 hb;rw [a7];simp only [<- j7] at u;rw [<- b8] at u;apply f6 u
     first
     | (have hd:=I2 m60 (f2 f false a b) k l (d0 i);simp only [f2,false_eq_true,↓reduceIte,j4] at hd;rw [<- hd] at v)
     | (have hd:=I2 m60 (f2 f true a b) k l (d0 i);simp only [f2,false_eq_true,↓reduceIte,j4] at hd;rw [<- hd] at v)
     apply f6 v;apply f6 hf;(first | unfold h9 | unfold i0);simp only [a7,j0,j4];exact hn
   . right;left;obtain ⟨za,h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨q,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(w8 (f2 f false a b) a k l i).symm;simp only [f2,false_eq_true,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(w8 (f2 f true a b) a k l i).symm;simp only [f2,false_eq_true,↓reduceIte] at hc;rw [<- hc] at q)
     apply f6 q;rw [a7];apply f6 za;apply f6 hf;rw [a7]
     (first | unfold h9 | unfold i0);simp only [a7,j0,j4];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨q,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(w8 (f2 f false a b) b k l i).symm;simp only [f2,false_eq_true,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(w8 (f2 f true a b) b k l i).symm;simp only [f2,false_eq_true,↓reduceIte] at hc;rw [<- hc] at q)
     apply f6 q;rw [a7];apply f6 z2;apply f6 hf;rw [a7]
     (first | unfold h9 | unfold i0);simp only [a7,j0,j4];exact hn)
 unfold F5
 exact N5 m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [x4,a7,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [x4,a7,↓reduceIte] using hd⟩)
lemma Hr (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List B->Bool) (ws:List B) (z2:(ws.map B.tt).Nodup) (hsz:succ sz < e) :
  (h7 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   F6 k m60 f (shiftRight f 5) ls pz (beq (succ (succ sz)) e) n ws (d0 ws)=true:=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have v:ble sz e=true:=ble_eq.mpr (by omega);have u:ble (succ sz) e=true:=ble_eq.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have y:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (i7 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (Y l) (Y m)) (g1 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   g7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   x5 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold i7 at h
   simp only [false_eq_true,↓reduceIte,x,v,u,z,y,
    ad,ae,af,ag,ah,ai,j7] at h
   first
   | (
    cases i:g7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ad,↓reduceIte,any_nil,false_eq_true] at h
    cases p:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,p,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k3 (land a.tt b.tt) ws
    . simp only [i,p,hf,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,p,hf,ac,false_eq_true,↓reduceIte,any_append,j5,j6,or_eq_true] at h)
   | (
    cases i:g7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ad,↓reduceIte,any_nil,false_eq_true] at h
    cases p:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,p,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k4 k (lor a.tt b.tt) ws
    . simp only [i,p,hf,ac,ad,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,p,hf,ac,false_eq_true,↓reduceIte,any_append,j5,j6,or_eq_true] at h)
   refine ⟨i,?_⟩;simp only [x5,false_eq_true,↓reduceIte];rw [a7];apply f6 p;rw [a7,a7,a7,a7,b8,b8,b8,or_eq_true,or_eq_true,or_eq_true];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1;simp only [<- j7] at hb;apply f6 hb;apply f6 hf;rw [a7,a7]
     (first | unfold h9 | unfold i0);simp only [a7,j0,j4];exact hn
   . right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h2;obtain ⟨z1,hb⟩:=and_eq_true_iff.mp h1';simp only [<- j7] at hb;apply f6 hb;rw [a7];apply f6 z1;apply f6 hf;rw [a7,a7]
     (first | unfold h9 | unfold i0);simp only [a7,j0,j4];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h3;obtain ⟨z0,hb⟩:=and_eq_true_iff.mp h1';simp only [<- j7] at hb;apply f6 hb;rw [a7];apply f6 z0;apply f6 hf;rw [a7,a7]
     (first | unfold h9 | unfold i0);simp only [a7,j0,j4];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=and_eq_true_iff.mp h4;rw [a7];apply f6 t;apply f6 hf;rw [a7,a7]
     (first | unfold h9 | unfold i0);simp only [a7,j0,j4]
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=and_eq_true_iff.mp h2';exact f6 za hn)
 unfold F6
 exact N5 k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [x5,a7,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [x5,a7,↓reduceIte] using hd⟩)
lemma Hk {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (n k:ℕ) (nb:Bool) (st0:i1) (s:(st0.ws.map B.tt).Nodup) (o:∀ w ∈ st0.ws,b9 M pairs lanes w) (p:st0.pz < 64^lanes.length) (t:∀ l < lanes.length,32<=a5 st0.pz l) (v:st0.ws.length<=k+4) : (r7 target st0.ws||(r8 M (2^pairs.length - 1) (e3 lanes.length) (k+2) (nb,st0)).any
   (fun q=>i8 M target n (2^pairs.length - 1) (e3 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i8 M target n (2^pairs.length - 1) (e3 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have r:ble (f9 st0.ws) (succ (succ (k+2)))=true:=by
  rw [u6];exact ble_eq.mpr v
 cases nb
 . unfold i8 r8;simp only [false_eq_true,↓reduceIte,ad,ag,I4];unfold J3;simp only [a7,b8,c6,n0,J6,k5,r,↓reduceIte,or_eq_true];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases hc:beq (a8 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,List.any_map,aK,false_eq_true] at e ⊢
       cases m:beq (f9 st0.ws) (succ (succ (k+2)))
       . simp only [m,↓reduceIte,false_eq_true]
         have z0:f9 st0.ws<=succ (k+2):=by
          rw [u6] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [beq_eq.mpr he] at m;cases m
          omega
         rw [X2 M (2^pairs.length - 1) (e3 lanes.length) (succ (k+2)) (f9 st0.ws) st0.ls st0.pz _ st0.ws z0];exact e
       . simp only [m,↓reduceIte];rw [beq_eq.mp m] at e;rw [I5 M (2^pairs.length - 1) (e3 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold i8 r8;simp only [↓reduceIte,ac,ah,I4];unfold J7;simp only [a7,b8,c6,n0,J6,Z5,Z1,k5,r,↓reduceIte,or_eq_true];intro h;rcases h with hg | e
   . exact Or.inl hg
   . right
     cases f:beq (f9 st0.ws) (succ (succ (k+2)))
     . simp only [f,↓reduceIte,false_eq_true,any_append,List.any_map,aK,or_eq_true] at e ⊢;have u:f9 st0.ws≠k+4:=fun he=>by rw [beq_eq.mpr he] at f;cases f
       rw [u6] at u
       cases j:beq (f9 st0.ws) (succ (k+2))
       . simp only [j,↓reduceIte,false_eq_true];have hne0:st0.ws.length≠k+3:=fun he=>by rw [u6,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (f9 st0.ws)) (succ (k+2))
         . simp only [i,↓reduceIte,false_eq_true,or_eq_true];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw [u6,beq_eq.mpr he] at i;cases i
           have z:succ (f9 st0.ws) < succ (k+2):=by rw [u6];omega
           rcases e with hb | hu
           . left;exact Hr M (2^pairs.length - 1) (e3 lanes.length) (succ (k+2)) (f9 st0.ws) st0.ls st0.pz _ st0.ws s z hb
           . right;rw [<- k5];exact N6 (e3 lanes.length) (succ (k+2)) (f9 st0.ws) st0.ls st0.pz true _ st0.ws o (by rw [u6];omega) (ble_eq.mpr (by rw [u6];omega)).symm st0.ws [] rfl hu
         . simp only [i,↓reduceIte,or_eq_true];have x:succ (f9 st0.ws)=succ (k+2):=beq_eq.mp i;rcases e with hb | hu
           . left;rw [<- k5];exact Hq (succ (k+2)) (f9 st0.ws) st0.ls st0.pz _ st0.ws s o p t x hb
           . right;rw [<- k5];exact N6 (e3 lanes.length) (succ (k+2)) (f9 st0.ws) st0.ls st0.pz true _ st0.ws o (by rw [u6];omega) (ble_eq.mpr (by rw [u6];omega)).symm st0.ws [] rfl hu
       . simp only [j,↓reduceIte,or_eq_true];have y:f9 st0.ws=succ (k+2):=beq_eq.mp j;rcases e with hb | hu
         . left;rw [y] at hb;exact Hp M (2^pairs.length - 1) (e3 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws s hb
         . right
           have z2:false=ble (succ (f9 st0.ws)) (succ (k+2)):=by
            cases z1:ble (succ (f9 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z1;omega
           rw [<- k5];exact N6 (e3 lanes.length) (succ (k+2)) (f9 st0.ws) st0.ls st0.pz false _ st0.ws o (by omega) z2 st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (a8 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,List.any_map,aK,false_eq_true] at e ⊢;rw [beq_eq.mp f] at e;rw [I5 M (2^pairs.length - 1) (e3 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma Ig {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) (qj:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\ 1<=p.2/\¬ i4 (c7 p.1) (e7 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List B} (xb:(ws.map B.tt).Nodup) (qz:∀ w ∈ ws,b9 M pairs lanes w) (qt:o3 avM_fn lanes (k+3) nb.toNat pz ws) (yb:k9 (c7 M) (e7 M) target nb.toNat ls zs (ws.map B.tt).toFinset) (yz:zs.length<=k+3) (ui:ws.map B.tt≠[target]) : ∃ (c:i1) (nb':Bool), (if !nb||beq ws.length (k+4) then a8 false ws=2^pairs.length - 1/\nb'=false /\ c ∈ h7 M (2^pairs.length - 1) (e3 lanes.length) false (k+3) ws.length ls pz ws ws [] 0 else (nb'=true/\c ∈ h7 M (2^pairs.length - 1) (e3 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/ (nb'=false/\c ∈ t0 M (2^pairs.length - 1) (e3 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\ ∃ zs',zs'.length<=k+2 /\ (c.ws.map B.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\ o3 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\ k9 (c7 M) (e7 M) target nb'.toNat c.ls zs' (c.ws.map B.tt).toFinset:=by
 have yw:=l8 yb
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=I0 xb yb;exact absurd (by simp [hx]) ui
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=e3 lanes.length
  have qr:∀ l < lanes.length,32<=a5 pz l :=
   (q7 lanes.length pz qt.1).mp (B1 qj xb qz qt yw yz)
  have hle':zs'.length<=k+2:=by simp only [length_cons] at yz;omega
  have zw:∀ (nu_c:ℕ) (f:Finset ℕ) (zr:h8 (c7 M) (e7 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List B),
    (cws.map B.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
    (cws.map B.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ x9 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zr chkT chkS cls cpz cws hnc s zd hT hS;unfold x9;cases chkT
   . simp only [false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=N4 hp hnc s (zd ▸ zr) hle' (hS rfl);simp [hd,m60]
   . have h0:=z3 hp hnc s (zd ▸ zr) hle' (hT rfl);simp [h0,m60]
  rcases yb with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,yq,rfl,hz⟩,qw,qk,hs,rfl⟩,zg⟩ |
            ⟨uf,⟨A,f,⟨a_tt,rfl,hz⟩,qw,qk,hs,rfl⟩,zg⟩⟩
  . have zr:=l8 zg;have qn:z ∉ f:=fun hm=>qk (hs ▸ aE _ hm);have qf:=m2 zr;rw [aC qn] at qf;have qy:a_tt ∈ ws.map B.tt:=List.mem_toFinset.mp (hs ▸ aD _ (by simp));have yp:b_tt ∈ ws.map B.tt:=List.mem_toFinset.mp (hs ▸ aD _ (by simp));obtain ⟨wa,xk,rfl⟩:=mem_map.mp qy;obtain ⟨wb,xj,rfl⟩:=mem_map.mp yp;have ys:wa≠wb:=fun he=>yq (congrArg B.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:B} {l0 l1 q:List B},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::q))) ->
      (ws.map B.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ c7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      k9 (c7 M) (e7 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List B,(cws.map B.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
       (cws.map B.tt).toFinset=insert z f->a8 d cws=m60) ->
      ∃ c ∈ h7 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map B.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
        o3 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        k9 (c7 M) (e7 M) target nu_out c.ls zs' (c.ws.map B.tt).toFinset:=by
     intro d nu_out a b l0 l1 q yl qe xz hz' ya qc yo;have n:=l8 qc
     let r:=l0++l1++q
     have z0:ws.Perm (a::b::r):=by
      rw [qe];have p1:(l0++(a::(l1++(b::q)))).Perm (a::(l0++(l1++(b::q)))):=List.perm_middle
      have p2:(l0++(l1++(b::q))).Perm (b::(l0++l1++q)):=by
       simpa [ax] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=q))
      exact p1.trans (p2.cons a)
     have qd:((a::b::r).map B.tt).Nodup:=(z0.map B.tt).nodup_iff.mp xb;have qi:a.tt ∉ r.map B.tt:=fun hm=>(List.nodup_cons.mp qd).1 (List.mem_cons_of_mem _ hm);have xh:b.tt ∉ r.map B.tt:=(List.nodup_cons.mp (List.nodup_cons.mp qd).2).1;have qa:(r.map B.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp qd).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp qd).1 (by simp [he]);have yi:ws.length=r.length+2:=by simpa using z0.length_eq
     have z2:b9 M pairs lanes a:=qz a (z0.mem_iff.mpr (by simp));have zz:b9 M pairs lanes b:=qz b (z0.mem_iff.mpr (by simp));have zy:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>qz w (z0.mem_iff.mpr (by simp [hw]));have u:=Finset.mem_filter.mp hz'
     have yn:q3 M z ws=true :=
      X4 u.2.1 u.2.2 (fun hm=>qk (List.mem_toFinset.mpr hm))
     have yk:g7 ls a.tt b.tt z=true:=Jo ls a.tt b.tt z ya
     have yu:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [az,aB] at u;rcases u.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zq⟩:=yu
     let xo:=if e then a.lo|||b.lo else a.lo&&&b.lo
     let xt:=if e then a.hi|||b.hi else a.hi&&&b.hi
     let xa:=xo^^^xt
     let xn:=xo&&&xa
     let za:=if e then a.a&&&b.a else a.a|||b.a
     let zb:=if e then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     let ua:=xa^^^xn
     let znc:=l5 lanes.length^^^zc
     let nw:B:=⟨z,xo,xt,xn,xa,ua,za,zb,zc,znc⟩
     have zm:b9 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,false_eq_true] at zq xo xt xa xn za zb zc nw ⊢
      . subst zq;exact Jq z2 zz
      . subst zq;exact Kb z2 zz
     have zt:∀ v,v ∈ r.map B.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have xg:(ws.map B.tt).toFinset=insert a.tt (insert b.tt (r.map B.tt).toFinset):=by
       ext x;simp [(z0.map B.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map B.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
       rw [<- xg,<- xz]
      simp only [az,Finset.mem_union,aB,aw] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>qi (h ▸ hv);have h2:v≠b.tt:=fun h=>xh (h ▸ hv);rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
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
     have xc:=Fs (nw:=nw) e z2 zz zq rfl hz' z0 (Gt qt yl) qr m zo;have zh:=xc.1;have zi:=xc.2.1
     have xi:∃ cws cpz,
       cws=(match m,zo with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match m,zo with | false,false=>y | true,false=>y - a.c | false,true=>y - b.c | true,true=>(y - a.c) - b.c) /\
       (cws.map B.tt).Nodup/\(∀ w ∈ cws,b9 M pairs lanes w) /\
       (cws.map B.tt).toFinset=insert z f/\cws.length<=k+3:=by
      have zx:z ∉ r.map B.tt:=fun hm=>qn (zt z |>.mp hm).1;have qu:z≠a.tt:=fun he=>qk (xz ▸ by simp [he])
      have xw:z≠b.tt:=fun he=>qk (xz ▸ by simp [he])
      cases zv:m <;> cases xq:zo
      . have ha':a.tt ∉ f:=by simpa [m] using zv
        have hb':b.tt ∉ f:=by simpa [zo] using xq
        have t:((nw::r).map B.tt).Nodup:=List.nodup_cons.mpr ⟨zx,qa⟩
        have zk:((nw::r).map B.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,az,aw,zt,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have o:(nw::r).length<=k+3:=by
         rw [<- List.length_map B.tt,<- aF t,zk,aC qn];omega
        exact ⟨nw::r,y,rfl,rfl,t,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact zm;exact zy w hw,zk,o⟩
      . have ha':a.tt ∉ f:=by simpa [m] using zv
        have hb':b.tt ∈ f:=by simpa [zo] using xq
        have t:((nw::b::r).map B.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,xw,zx],List.nodup_cons.mpr ⟨xh,qa⟩⟩
        have zk:((nw::b::r).map B.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,az,aw,zt,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have o:(nw::b::r).length<=k+3:=by
         rw [<- List.length_map B.tt,<- aF t,zk,aC qn];omega
        exact ⟨nw::b::r,y - b.c,rfl,rfl,t,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact zm;rcases mem_cons.mp hw with rfl | hw;exact zz;exact zy w hw,zk,o⟩
      . have ha':a.tt ∈ f:=by simpa [m] using zv
        have hb':b.tt ∉ f:=by simpa [zo] using xq
        have t:((nw::a::r).map B.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,qu,zx],List.nodup_cons.mpr ⟨qi,qa⟩⟩
        have zk:((nw::a::r).map B.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,az,aw,zt,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have o:(nw::a::r).length<=k+3:=by
         rw [<- List.length_map B.tt,<- aF t,zk,aC qn];omega
        exact ⟨nw::a::r,y - a.c,rfl,rfl,t,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact zm;rcases mem_cons.mp hw with rfl | hw;exact z2;exact zy w hw,zk,o⟩
      . have ha':a.tt ∈ f:=by simpa [m] using zv
        have hb':b.tt ∈ f:=by simpa [zo] using xq
        have t:((nw::a::b::r).map B.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,qu,xw,zx],List.nodup_cons.mpr ⟨by simp [hab',qi],List.nodup_cons.mpr ⟨xh,qa⟩⟩⟩
        have zk:((nw::a::b::r).map B.tt).toFinset=insert z f:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,az,aw,zt,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have o:(nw::a::b::r).length<=k+3:=by
         rw [<- List.length_map B.tt,<- aF t,zk,aC qn];omega
        exact ⟨nw::a::b::r,(y - a.c) - b.c,rfl,rfl,t,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact zm;rcases mem_cons.mp hw with rfl | hw;exact z2;rcases mem_cons.mp hw with rfl | hw;exact zz;exact zy w hw,zk,o⟩
     obtain ⟨cws,cpz,zp,zl,hnc,s,zd,o⟩:=xi;have hstep_inv':o3 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zp,zl];exact zh
     have z1:cpz&&&gd=gd:=B1 qj hnc s hstep_inv' (zd ▸ n) hle'
     have qp:y&&&gd=gd:=by
      rw [q7 lanes.length y zi];intro l hl;have xm:=(q7 lanes.length cpz hstep_inv'.1).mp z1 l hl
      have hsub_le:a5 cpz l<=a5 y l:=by
       rw [zl];have zn:=k8 z2;have qm:=k8 zz
       have yr:∀ j < lanes.length,31<=a5 y j:=by
        intro j hj;have hq:a5 y j+a5 nw.c j=a5 pz j+a5 (a.c&&&b.c) j:=(xc.2.2 j hj).2;have:=qr j hj;have:=(k8 zm).2 j hj |>.1;omega
       cases m <;> cases zo
       . exact le_refl _
       . rw [(j9 lanes.length y b.c zi qm.1 (fun j hj=>by
          have:=yr j hj;have:=(qm.2 j hj).1;omega)).2 l hl];omega
       . rw [(j9 lanes.length y a.c zi zn.1 (fun j hj=>by
          have:=yr j hj;have:=(zn.2 j hj).1;omega)).2 l hl];omega
       . have y1:=j9 lanes.length y a.c zi zn.1 (fun j hj=>by
          have:=yr j hj;have:=(zn.2 j hj).1;omega)
         have ud:=j9 lanes.length (y - a.c) b.c y1.1 qm.1 (fun j hj=>by
          rw [y1.2 j hj];have:=yr j hj;have:=(zn.2 j hj).1;have:=(qm.2 j hj).1;omega)
         rw [ud.2 l hl,y1.2 l hl];omega
      omega
     have ye:a8 d cws=m60:=yo cws hnc s zd
     have zu:lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d q)=a8 d r:=by
      simp [r,x0,aG]
     have yt:⟨z,cpz,cws⟩ ∈ i7 M m60 gd d (k+3) ws.length ls pz ws a b (c9 d a) (c9 d b)
       (lor (lor 0 (a8 d l0)) (a8 d l1)) r q e:=by
      unfold i7
      have hpor':g7 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,false_eq_true] at zq ⊢ <;> simpa [g6,g8,<- zq] using yk
      have hfr':(if e then k4 M z ws else k3 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,false_eq_true]
       . exact Fx yn
       . exact Gf yn
      have u2:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(qj p hp).2.1 (by rw [h0,Nat.and_zero])
      have y2:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=y:=by
       have h1:=Id u2 z2 zz qt.1 qr (fun l hl=>(qt.2 l hl).1) e;simpa [y,nw,zc,za,zb] using h1
      have xf:beq (land y gd) gd=true:=beq_eq.mpr qp;simp only [hpor',y2,xf,ac,false_eq_true,↓reduceIte]
      have qh:lor (lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d q)) (if d then xa else xn) =
        c9 d nw|||a8 d r:=by
       rw [zu,g8,aH];cases d <;> rfl
      have qx:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:B)=nw:=by
       have uc:gd>>>5=l5 lanes.length:=Gu lanes.length
       cases e <;> simp only [↓reduceIte,false_eq_true] at zq ⊢ <;> simp [nw,zq,xo,xt,xa,xn,ua,za,zb,zc,znc,uc,g6,g8,o6]
      have yv:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zq]
      have xu:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have xv:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have xs:lor (lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d q))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        c9 d nw|||a8 d r:=by
       cases e <;> simpa [xo,xt,xa,xn,g6,g8,o6] using qh
      rw [qx,yv,xs,zu,xv,xu];simp only [hfr',ac,false_eq_true,↓reduceIte,mem_append]
      cases zv:m <;> cases xq:zo <;> simp only [zv,xq] at zp zl
      . subst zp;subst zl;left;left;left;have zj:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at o;omega);have ze:beq (c9 d nw|||a8 d r) m60=true:=by simpa [beq_eq,l9] using ye
        have ub:(!(d&&beq ws.length (k+3))||(beq (lor (a8 d r) nw.s0) m60||beq (lor (a8 d r) nw.a0) m60))=true:=by
         cases yf:d&&beq ws.length (k+3)
         . simp
         . simp only [ac,ah];obtain ⟨rfl,yy⟩:=and_eq_true_iff.mp yf;have hlen0':=beq_eq.mp yy;exact Hc hp hnc s (zd ▸ n) hle' (by simp;omega)
        simp only [zj,ze,ub,Bool.and_self,↓reduceIte]
        exact zw nu_out f n false (d&&beq ws.length (k+3)) z y (nw::r) hnc s zd (by simp)
         (fun h=>by have xr:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst zp;subst zl;left;right;have zj:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at o;omega);have qb:beq (land (sub y b.c) gd) gd=true:=beq_eq.mpr z1
        have ze:beq (lor (c9 d nw|||a8 d r) (c9 d b)) m60=true:=by
         rw [beq_eq,g8,<- ye,l9,l9];apply aq;intro i;simp only [ak]
         cases (c9 d nw).testBit i <;> cases (a8 d r).testBit i <;> cases (c9 d b).testBit i <;> rfl
        have xx:(!(d&&beq (succ ws.length) (k+3))||y4 m60 (a8 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yf:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [ac,ah];obtain ⟨rfl,xd⟩:=and_eq_true_iff.mp yf;have hlen1':=beq_eq.mp xd;exact X1 hp hnc s (zd ▸ n) hle' (by simp;omega)
        simp only [zj,qb,ze,xx,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zw nu_out f n (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (y - b.c) (nw::b::r) hnc s zd
         (fun h=>by have xr:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have xr:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst zp;subst zl;left;left;right;have zj:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at o;omega);have qb:beq (land (sub y a.c) gd) gd=true:=beq_eq.mpr z1
        have ze:beq (lor (c9 d nw|||a8 d r) (c9 d a)) m60=true:=by
         rw [beq_eq,g8,<- ye,l9,l9];apply aq;intro i;simp only [ak]
         cases (c9 d nw).testBit i <;> cases (a8 d r).testBit i <;> cases (c9 d a).testBit i <;> rfl
        have xx:(!(d&&beq (succ ws.length) (k+3))||y4 m60 (a8 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases yf:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [ac,ah];obtain ⟨rfl,xd⟩:=and_eq_true_iff.mp yf;have hlen1':=beq_eq.mp xd;exact X1 hp hnc s (zd ▸ n) hle' (by simp;omega)
        simp only [zj,qb,ze,xx,Bool.or_true,Bool.and_self,↓reduceIte]
        exact zw nu_out f n (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (y - a.c) (nw::a::r) hnc s zd
         (fun h=>by have xr:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have xr:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst zp;subst zl;right;have zj:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at o;omega);have qb:beq (land (sub (sub y a.c) b.c) gd) gd=true:=beq_eq.mpr z1;simp only [zj,qb,Bool.and_self,↓reduceIte]
        exact zw nu_out f n (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((y - a.c) - b.c) (nw::a::b::r) hnc s zd
         (fun h=>by have xr:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have xr:=beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
     have xp:⟨z,cpz,cws⟩ ∈ h7 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have xy:⟨z,cpz,cws⟩ ∈ h7 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::q)))) [] 0:=by
       apply Gh l0 [] 0 l1 q ⟨z,cpz,cws⟩;have ue:g1 (l0.reverse++[]) l1.reverse q=r:=by simp [g1,r]
       rw [ue]
       cases e
       . exact Or.inl yt
       . exact Or.inr yt
      rwa [<- qe] at xy
     exact ⟨⟨z,cpz,cws⟩,xp,zs',hle',hnc,s,hstep_inv',zd ▸ qc⟩
    have qq:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases qw with h0 | hm | yx
     . exact Or.inl h0
     . simp only [az,aB] at hm;rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr yx))
    by_cases qg:(!nb||beq ws.length (k+4))=true
    . have x2:a8 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp qg with hnb0 | qv
       . cases nb with
         | false=>exact N8 hp qz yw
         | true=>simp at hnb0
       . exact z3 hp xb qz yw yz (beq_eq.mp qv)
      have zf:k9 (c7 M) (e7 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp qg with hnb0 | qv
       . cases nb with
         | false=>simpa using zg
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp qv
         have hwr:ws.length<=f.card+2:=by
          rw [<- List.length_map B.tt,<- aF xb,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have u1:(insert z f).card=zs'.length+1:=by
          rw [aC qn];omega
         exact Ga zg u1
      have ql:∀ (cws:List B),(cws.map B.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
        (cws.map B.tt).toFinset=insert z f->a8 false cws=m60:=fun cws _ s zd =>
       N8 hp s (zd ▸ l8 zf)
      obtain ⟨l0,l1,q,qe | qe⟩:=Z6 xk xj ys
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qe hs hz qq zf ql;exact ⟨c,false,by simp [qg,x2,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qe (by rw [hs,Finset.pair_comm]) (Z2 M wa.tt wb.tt ▸ hz) (by tauto) zf ql;exact ⟨c,false,by simp [qg,x2,hc,m60,gd],rest_ex⟩
    . have ug:nb=true:=by
       cases nb with
       | false=>simp at qg
       | true=>rfl
      subst ug
      have x1:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact qg (by simp [hb])
      obtain ⟨l0,l1,q,qe | qe⟩:=Z6 xk xj ys
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qe hs hz qq zg (fun _ _ s zd=>B0 hp s (zd ▸ zr));exact ⟨c,true,by simp [x1,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qe (by rw [hs,Finset.pair_comm]) (Z2 M wa.tt wb.tt ▸ hz) (by tauto) zg (fun _ _ s zd=>B0 hp s (zd ▸ zr));exact ⟨c,true,by simp [x1,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at uf
    | true =>
     have zf:k9 (c7 M) (e7 M) target 0 z zs' (insert z f):=by simpa using zg
     have qo:=l8 zf;have qn:z ∉ f:=fun hm=>qk (hs ▸ aE _ hm);have qf:=m2 qo;rw [aC qn] at qf;have qy:a_tt ∈ ws.map B.tt:=List.mem_toFinset.mp (hs ▸ aD _ (by simp));obtain ⟨a,yg,rfl⟩:=mem_map.mp qy;have u:=Finset.mem_filter.mp hz;have qs:z=M^^^a.tt:=Finset.mem_singleton.mp u.1
     have yh:ws.length<=k+3:=by
      rw [<- List.length_map B.tt,<- aF xb,hs];have:=Finset.card_union_le ({a.tt}:Finset ℕ) f;rw [Finset.card_singleton] at this;omega
     have yn:q3 M z ws=true :=
      X4 u.2.1 u.2.2 (fun hm=>qk (List.mem_toFinset.mpr hm))
     have yj:y0 ls a.tt z=true:=Iz ls a.tt z (by
      rcases qw with h0 | hm | yx
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr yx))
     obtain ⟨l0,q,qe⟩:=List.append_of_mem yg
     let r:=l0++q
     have z0:ws.Perm (a::r):=by rw [qe];exact List.perm_middle
     have xl:((a::r).map B.tt).Nodup:=(z0.map B.tt).nodup_iff.mp xb;have qi:a.tt ∉ r.map B.tt:=(List.nodup_cons.mp xl).1;have qa:(r.map B.tt).Nodup:=(List.nodup_cons.mp xl).2;have yi:ws.length=r.length+1:=by simpa using z0.length_eq
     have z2:b9 M pairs lanes a:=qz a yg;have zy:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>qz w (z0.mem_iff.mpr (by simp [hw]))
     let nw:B:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zm:b9 M pairs lanes nw:=by
      subst qs;exact Jr (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qj p h).1) z2
     have zt:∀ v,v ∈ r.map B.tt<->v ∈ f/\v≠a.tt:=by
      intro v
      have xg:(ws.map B.tt).toFinset=insert a.tt (r.map B.tt).toFinset:=by
       ext x;simp [(z0.map B.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map B.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- xg,<- hs]
      simp only [az,Finset.mem_union,aB,aw] at he;constructor
      . intro hv;have ym:v≠a.tt:=fun h=>qi (h ▸ hv);rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 ym
        . exact ⟨hr,ym⟩
      . rintro ⟨hv,ym⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 ym
        . exact hr
     let m:Bool:=decide (a.tt ∈ f)
     have xc:=Fy (nw:=nw) (fun p h=>(qj p h).1) z2 qs rfl hz z0 qt qr m;have zh:=xc.1;have zi:=xc.2.1;have zx:z ∉ r.map B.tt:=fun hm=>qn (zt z |>.mp hm).1;have qu:z≠a.tt:=fun he=>qk (hs ▸ by simp [he])
     let cws:=if m then nw::a::r else nw::r
     let cpz:=if m then (pz - a.c) - a.c else pz - a.c
     have t:(cws.map B.tt).Nodup:=by
      cases zv:m <;> simp only [cws,zv,↓reduceIte,false_eq_true]
      . exact List.nodup_cons.mpr ⟨zx,qa⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,qu,zx],List.nodup_cons.mpr ⟨qi,qa⟩⟩
     have s:∀ w ∈ cws,b9 M pairs lanes w:=by
      cases zv:m <;> simp only [cws,zv,↓reduceIte,false_eq_true]
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact zm;exact zy w hw
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact zm;rcases mem_cons.mp hw with rfl | hw;exact z2;exact zy w hw
     have zd:(cws.map B.tt).toFinset=insert z f:=by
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
      rw [<- List.length_map B.tt,<- aF t,zd,aC qn];omega
     have z1:cpz&&&gd=gd:=B1 qj t s zh (zd ▸ qo) hle'
     have qp:(pz - a.c)&&&gd=gd:=by
      rw [q7 lanes.length (pz - a.c) zi];intro l hl;have xm:=(q7 lanes.length cpz zh.1).mp z1 l hl
      cases zv:m <;> simp only [cpz,zv,↓reduceIte,false_eq_true] at xm
      . exact xm
      . have zn:=k8 z2
        have y1:=j9 lanes.length (pz - a.c) a.c zi zn.1
         (fun j hj=>by rw [(xc.2.2 j hj).2];have:=qr j hj;have:=(zn.2 j hj).1;omega)
        rw [y1.2 l hl] at xm;omega
     have xe:a8 false cws=m60:=N8 hp s (zd ▸ qo)
     have zu:lor (lor 0 (a8 false l0)) (a8 false q)=a8 false r:=by
      simp [r,x0]
     have uh:⟨z,cpz,cws⟩ ∈ B4 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (a8 false l0)) r q:=by
      unfold B4;have hpor':y0 ls a.tt (xor M a.tt)=true:=by simpa [o6,<- qs] using yj
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr qp;have hfr':q3 M (xor M a.tt) ws=true:=by simpa [o6,<- qs] using yn
      simp only [hpor',ac,false_eq_true,↓reduceIte,hpz0',hfr',mem_append]
      have qx:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:B)=nw:=by
       simp [nw,qs,o6]
      have qh:lor (lor (lor 0 (a8 false l0)) (a8 false q)) a.a0 =
        c9 false nw|||a8 false r:=by
       rw [zu,g8,aH];rfl
      rw [qx,qh,show xor M a.tt=z from qs.symm]
      cases zv:m <;> simp only [cws,cpz,zv,↓reduceIte,false_eq_true] at t s zd o z1 xe ⊢
      . left;have zj:ble ws.length (k+3)=true:=ble_eq.mpr yh;have ze:beq (c9 false nw|||a8 false r) m60=true:=by simpa [beq_eq,l9] using xe
        simp [zj,ze]
      . right;have zj:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at o;omega);have qb:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr z1
        have ze:beq (lor (c9 false nw|||a8 false r) a.s0) m60=true:=by
         rw [beq_eq,g8,<- xe,l9,l9];apply aq;intro i;simp only [ak]
         change ((c9 false nw).testBit i||(a8 false r).testBit i||(c9 false a).testBit i) =
             ((c9 false nw).testBit i||((c9 false a).testBit i||(a8 false r).testBit i))
         cases (c9 false nw).testBit i <;> cases (a8 false r).testBit i <;> cases (c9 false a).testBit i <;> rfl
        simp only [zj,qb,ze,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have yd:⟨z,cpz,cws⟩ ∈ t0 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have xy:⟨z,cpz,cws⟩ ∈ t0 M m60 gd (k+3) ws.length ls pz ws (l0++(a::q)) [] 0:=by
       apply Hi l0 [] 0 q ⟨z,cpz,cws⟩;simpa [r] using uh
      rwa [<- qe] at xy
     have yc:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [yc,yd,m60,gd],zs',hle',t,s,zh,zd ▸ zf⟩
lemma W9 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (z1:target≠0) (z0:target≠M) (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\ M.testBit pq.2=true/\target.testBit pq.2=false) (v:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\ 1<=p.2/\¬ i4 (c7 p.1) (e7 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) : ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List B), (ws.map B.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) -> o3 avM_fn lanes k nb.toNat pz ws -> k9 (c7 M) (e7 M) target nb.toNat ls zs (ws.map B.tt).toFinset -> zs.length<=k -> i8 M target (M^^^target) (2^pairs.length - 1) (e3 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z2:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z2;obtain ⟨x,rfl,hx⟩:=I0 f e
  cases nb <;> simp [i8,u3,C4,Y9,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold i8 u3;simp only [C4,false_eq_true,↓reduceIte];exact N9 f (l8 e) h
   . unfold i8 u3;simp only [C4,↓reduceIte];exact N9 f (l8 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold i8 u3;simp only [C4,false_eq_true,↓reduceIte];exact W4 f (fun w hw=>(o w hw).sub) z1 z0 (l8 e) h
    . unfold i8 u3;simp only [C4,↓reduceIte];exact W4 f (fun w hw=>(o w hw).sub) z1 z0 (l8 e) h
   | succ k =>
    intro nb ls pz zs ws f o n e h
    have r:ws.length<=k+4:=by
     have hc:=m2 (l8 e);rw [aF f,List.length_map] at hc;omega
    have q:∀ l < lanes.length,32<=a5 pz l :=
     (q7 lanes.length pz n.1).mp (B1 v f o n (l8 e) h)
    apply Hk (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o n.1 q r
    rw [or_eq_true]
    by_cases hg:ws.map B.tt=[target]
    . left;simp [Y9,hg]
    . right;obtain ⟨c,nb',m,zs',hle',hnc,s,j,i⟩:=Ig hp v f o n e h hg;unfold r8;simp only [u6]
      by_cases t:(!nb||beq ws.length (k+4))=true
      . simp only [t,↓reduceIte] at m ⊢;obtain ⟨u,rfl,z⟩:=m;have y:beq (a8 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr u;simp only [y,↓reduceIte,List.any_map,aK,aJ];exact ⟨c,z,ih false c.ls c.pz zs' c.ws hnc s j i hle'⟩
      . simp only [t,false_eq_true,↓reduceIte,any_append,List.any_map,aK,or_eq_true,aJ] at m ⊢;rcases m with ⟨rfl,z⟩ | ⟨rfl,za⟩
        . left;exact ⟨c,z,ih true c.ls c.pz zs' c.ws hnc s j i hle'⟩
        . right;exact ⟨c,za,ih false c.ls c.pz zs' c.ws hnc s j i hle'⟩
def v8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*v8 tt rest
def v9 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*v9 tt rest
lemma Gp (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F2 (v8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [v8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v8;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m7];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*v8 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [beq_eq,g6] using he
    | succ l =>
     rw [m6]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*v8 tt e)/64 =
       v8 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Gq (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  F2 (v9 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [v9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v9;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m7];simp only [List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*v9 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [beq_eq,g6] using he
    | succ l =>
     rw [m6]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*v9 tt e)/64 =
       v9 tt e:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma E9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ws:List B} (o:∀ w ∈ ws,b9 M pairs lanes w) (i:ws.length<=63) : f1 ws < 64^lanes.length /\ ∀ l < lanes.length,a5 (f1 ws) l=g0 ws l/\g0 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [f1,g0,J2],by simp [g0]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,b9 M pairs lanes x:=fun x hx=>o x (List.mem_cons_of_mem _ hx);have ⟨n,h⟩:=ih m (by simp only [length_cons] at i;omega);have f:=k8 k
  have j:=N3 lanes.length w.c (f1 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [length_cons] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change a5 (w.c+f1 e) l=a5 w.c l+g0 e l /\
   a5 w.c l+g0 e l<=e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def g9:ℕ:=36
def a6:ℕ:=68719476735
def g4:ℕ:=66114165018
def B2:ℕ:=5288731340
lemma Ix:a6=2^g9 - 1:=by decide +kernel
lemma x3 (r:ℕ):a6.testBit r=decide (r < g9):=by
 rw [Ix,ar]
def Z7:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Ko (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def w6:List (List Bool):=Z7.map Ko
def a3:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def G4 (M:ℕ):Finset ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def r5 (M k:ℕ):Prop:=¬ i4 (c7 M) (e7 M) (g4&&&M) k 1 (G4 M)
def C1 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:B):Bool:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (o9 pairs w.tt)&&beq w.hi (o8 pairs w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (v8 w.tt lanes)&&beq w.b (v9 w.tt lanes)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (l5 lanes.length) w.c)
def C9 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):B :=
 let lo:=o9 pairs w
 let hi:=o8 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=v8 w lanes
 let b:=v9 w lanes
 let c:=lor a b
 let nc:=xor (l5 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r6:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r6 xs acc else r6 xs (x::acc)
lemma J1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B} (h:C1 M pairs lanes w=true):b9 M pairs lanes w:=by
 unfold C1 at h;simp only [and_eq_true,Bool.not_eq_true',beq_eq,g6,g8,o6] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Gp w.tt lanes
 . rw [hb];exact Gq w.tt lanes
def step (w:List Bool) (g:Gate):List Bool:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f5 (B:List (List Bool)) (i:ℕ):ℕ:=u9 (B.map fun w=>w.getD i false)
lemma Hx (B:List (List Bool)) (i r:ℕ) :
  (B.map fun w=>w.getD i false).getD r false=(B.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases B[r]? <;> simp
lemma u0 (B:List (List Bool)) (i r:ℕ) : (f5 B i).testBit r=(B.getD r []).getD i false:=by
 rw [f5,Q1,Hx]
lemma Q4 {B:List (List Bool)} {r:ℕ} (h:r < B.length):B.getD r [] ∈ B:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
lemma Q3 {B:List (List Bool)} {r:ℕ} (h:B.length<=r):B.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
lemma Hz {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) : (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma Hy {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
lemma Y6 (B:List (List Bool)) (g:Gate) (r:ℕ) :
  (B.map (fun w=>step w g)).getD r []=if r < B.length then step (B.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < B.length
 . simp [h]
 . simp [h]
lemma Q8 {B:List (List Bool)} {L:ℕ} (hl:∀ w ∈ B,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f5 (B.map (fun w=>step w g)) i=f5 B i:=by
 apply aq;intro r;rw [u0,u0,Y6]
 by_cases h:r < B.length
 . simp only [h,↓reduceIte];rw [Hz (by rw [hl _ (Q4 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [Q3 (Nat.le_of_not_lt h)]
lemma Ii {B:List (List Bool)} {L:ℕ} (hl:∀ w ∈ B,w.length=L) {i:ℕ} (hi:L<=i):f5 B i=0:=by
 apply aq;intro r;rw [u0,Nat.zero_testBit]
 by_cases h:r < B.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (Q4 h)];exact hi)
 . rw [Q3 (Nat.le_of_not_lt h)];rfl
lemma Jf {B:List (List Bool)} (hN:B.length=g9) (i r:ℕ) (hr:g9<=r) : (f5 B i).testBit r=false:=by
 rw [u0,Q3 (by omega)];rfl
lemma Z4 {x:ℕ} (hx:∀ r,g9<=r->x.testBit r=false):x&&&a6=x:=by
 apply aq;intro r;rw [aj,x3]
 by_cases h:r < g9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Z8 {x:ℕ} (hx:∀ r,g9<=r->x.testBit r=false):x|||a6=a6:=by
 apply aq;intro r;rw [ak,x3]
 by_cases h:r < g9 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def R0 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma w3 {B:List (List Bool)} {L:ℕ} (hl:∀ w ∈ B,w.length=L) (hN:B.length=g9) (g:Gate) (z:ℕ) (hz:∀ r,(r < g9->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(B.getD r []).getD i false)) /\
   (g9<=r->z.testBit r=false)) :
  f5 (B.map (fun w=>step w g)) L=z:=by
 apply aq;intro r;rw [u0,Y6]
 by_cases h:r < B.length
 . simp only [h,↓reduceIte];have:=Hy (w:=B.getD r []) (g:=g);rw [hl _ (Q4 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Aa:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def u4 (gs:List Gate):ℕ:=(gs.filter fun g=>Aa g.op).length
lemma Fp (C:Circuit):u4 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold u4 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
lemma Ik {B:List (List Bool)} {L:ℕ} (hl:∀ w ∈ B,w.length=L) (hN:B.length=g9) (av:Finset ℕ) (e:∀ i,i6 a6 av (f5 B i)) (g:Gate) (hg:R0 g) : ∃ z,(i6 a6 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ c7 a6 a b) \/ (g.op=GateOp.not/\∃ a ∈ av,z ∈ e7 a6 a)) /\
   f5 (B.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Jf hN;have n:∀ r,g9<=r->a6.testBit r=false:=fun r hr=>by rw [x3];simp;omega
 have hmk':∀ r,r < g9->a6.testBit r=true:=fun r hr=>by rw [x3];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨a6,Or.inl (Or.inr (Or.inl rfl)),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨a6,Or.inl (Or.inr (Or.inl rfl)),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f5 B i,Or.inl (e i),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [u0,GateOp.eval],hi i r⟩
  . refine ⟨f5 B i,Or.inl (e i),w3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [u0,GateOp.eval],hi i r⟩
  . refine ⟨a6^^^f5 B i,?_,w3 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a6^^^f5 B i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a6^^^f5 B i=a6
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f5 B i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [au,hmk' r hr,u0,GateOp.eval],
       fun hr=>by simp [au,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f5 B i&&&f5 B j,?_,w3 hl hN _ _ ?_⟩
    . by_cases k:f5 B i&&&f5 B j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f5 B i&&&f5 B j=a6
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,an,Z4 (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,Z4 (hi i)];exact e i
            . by_cases he:f5 B i=f5 B j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u0,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f5 B i|||f5 B j,?_,w3 hl hN _ _ ?_⟩
    . by_cases k:f5 B i|||f5 B j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f5 B i|||f5 B j=a6
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,aH,Z8 (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,Nat.or_zero];exact e i
            . rw [hj1,Z8 (hi i)] at f;exact absurd rfl f
            . by_cases he:f5 B i=f5 B j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,q,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u0,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨a6^^^f5 B i,?_,w3 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:a6^^^f5 B i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:a6^^^f5 B i=a6
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f5 B i,l,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [au,hmk' r hr,u0,GateOp.eval],
       fun hr=>by simp [au,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def F3 (gs:List Gate) (B:List (List Bool)):List (List Bool):=gs.foldl (fun B g=>B.map (fun w=>step w g)) B
lemma Iq (gs:List Gate) :
  ∀ B,F3 gs B=B.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro B;simp [F3]
 | cons g gs ih=>intro B;show F3 gs (B.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
lemma Ir {T:ℕ} (gs:List Gate) (hg:∀ g ∈ gs,R0 g) (n:T≠0) (m:T≠a6) : ∀ (L:ℕ) (B:List (List Bool)) (av:Finset ℕ),(∀ w ∈ B,w.length=L)->B.length=g9 -> (∀ i,i6 a6 av (f5 B i))->∀ o,f5 (F3 gs B) o=T -> i4 (c7 a6) (e7 a6) T gs.length (u4 gs) av:=by
 induction gs with
 | nil =>
  intro L B av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L B av hl hN e o ho;obtain ⟨z,hz,h⟩:=Ik hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ B.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=mem_map.mp hw;simp [step,hl w0 l]
  have hN':(B.map (fun w=>step w g)).length=g9:=by simp [hN]
  have f:u4 gs<=u4 (g::gs):=by
   unfold u4;rw [List.filter_cons];split_ifs <;> simp
  rw [length_cons];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,i6 a6 av (f5 (B.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [Q8 hl g hi];exact e i
    exact Or.inl (z4 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,i6 a6 (insert z av) (f5 (B.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Q8 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,p,z,hz,
     z4 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,i6 a6 (insert z av) (f5 (B.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [Q8 hl g hi];rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:u4 (g::gs)=u4 gs+1:=by
     unfold u4;rw [List.filter_cons,if_pos (by simp [Aa,k])];simp
    have j:u4 (g::gs) - 1=u4 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Kc:w6.length=g9:=by decide +kernel
lemma Z9:∀ w ∈ w6,w.length=12:=by decide +kernel
lemma O6:g4≠0/\g4≠a6/\g4&&&a6=g4:=by decide +kernel
lemma Ji:(List.range 12).all (fun i => let x:=f5 w6 i
 beq x 0||beq x a6||(a3.map (fun u=>land u a6)).contains x)=true:=by decide +kernel
lemma Il:u9 (Z7.map (fun p=>(5288731340:ℕ).testBit (6*p.1.val+p.2.val)))=B2:=by decide +kernel
lemma Y2:B2≠0/\B2≠a6:=by decide +kernel
lemma He (f:ℕ->ℕ) (π:Equiv.Perm ℕ) (l:∀ w k,(f w).testBit k=w.testBit (π k)) (m g k nu:ℕ) (s:Finset ℕ) : i4 (c7 m) (e7 m) g k nu s -> i4 (c7 (f m)) (e7 (f m)) (f g) k nu (s.image f):=by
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
def T3 (sh e w:ℕ):ℕ :=
 let t:=Nat.land (Nat.xor w (w>>>sh)) e
 Nat.xor (Nat.xor w t) (t<<<sh)
def A3 (sh e k:ℕ):ℕ := if e.testBit k then k+sh else if sh <= k/\e.testBit (k - sh) then k - sh else k
lemma Y0 {sh e:ℕ} (hd:e&&&(e<<<sh)=0) (j:ℕ) (hj:e.testBit j=true):e.testBit (j+sh)=false:=by
 have h0:=congrArg (fun z:ℕ=>z.testBit (j+sh)) hd
 simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit,
  show sh <= j+sh by omega,decide_true,ae,Nat.add_sub_cancel,hj,
  ai] at h0
 exact h0
lemma X9 {sh e:ℕ} (hd:e&&&(e<<<sh)=0) (k:ℕ) : A3 sh e (A3 sh e k)=k:=by
 unfold A3
 by_cases h1:e.testBit k=true
 . have h2:=Y0 hd k h1;simp [h1,h2]
 . simp only [Bool.not_eq_true] at h1
   by_cases h2:sh <= k/\e.testBit (k - sh)=true
   . simp only [h1,Bool.false_eq_true,↓reduceIte,h2,and_self];have h3:k - sh+sh=k:=by omega
     simp [h2.2,h3]
   . simp [h1,h2]
def Js {sh e:ℕ} (hd:e&&&(e<<<sh)=0):Equiv.Perm ℕ := ⟨A3 sh e,A3 sh e,X9 hd,X9 hd⟩
lemma Jt {sh e:ℕ} (hd:e&&&(e<<<sh)=0) (w k:ℕ) : (T3 sh e w).testBit k=w.testBit (A3 sh e k):=by
 unfold T3 A3
 simp only [au,aj,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
  g6,o6]
 rw [Nat.add_comm sh k]
 by_cases h1:e.testBit k=true
 . have h2:(decide (sh <= k)&&((w.testBit (k - sh) ^^ w.testBit (sh+(k - sh)))&&e.testBit (k - sh)))=false:=by
    by_cases h:sh <= k
    . have hm:=Y0 hd (k - sh);have f:k - sh+sh=k:=by omega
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
def p6:List (ℕ×ℕ)->ℕ->ℕ
 | [],w=>w
 | (sh,f)::e,w=>T3 sh f (p6 e w)
lemma W6 (e:List (ℕ×ℕ)) (f:∀ p ∈ e,p.2&&&(p.2<<<p.1)=0) (m g k nu:ℕ) (s:Finset ℕ) : i4 (c7 m) (e7 m) g k nu s -> i4 (c7 (p6 e m)) (e7 (p6 e m)) (p6 e g) k nu (s.image (p6 e)):=by
 have n:∃ π:Equiv.Perm ℕ,∀ w j,(p6 e w).testBit j=w.testBit (π j):=by
  induction e with
  | nil=>exact ⟨Equiv.refl _,fun _ _=>rfl⟩
  | cons p l ih =>
   rcases p with ⟨sh,i⟩;have hp:i&&&(i<<<sh)=0:=f (sh,i) (List.mem_cons_self ..);obtain ⟨π',hπ'⟩:=ih (fun q hq=>f q (List.mem_cons_of_mem _ hq));refine ⟨(Js hp).trans π',fun w j=>?_⟩;exact (Jt hp (p6 l w) j).trans (hπ' w _)
 obtain ⟨π,hπ⟩:=n;exact He (p6 e) π hπ m g k nu s
def j3 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def j1 (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=¬ i4 (c7 M) (e7 M) (g4&&&M) k 1 (j3 M A)
def x8:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::x8 xs (am/2) else x8 xs (am/2)
def E (am:ℕ):List ℕ:=x8 a3 am
lemma V9 {M k:ℕ} (h:r5 M k):j1 M a3 k:=h
lemma O0 {M k:ℕ} (h:j1 M a3 k):r5 M k:=h
lemma Iu {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j3 M A ⊆ j3 M A':=by
 intro x hx;simp only [j3,aA,aw,mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma U8 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A') (h':j1 M A' k):j1 M A k :=
 fun hb=>h' (z5 hb (Iu h))
lemma Gj {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':j1 M A' k):j1 M A k :=
 U8 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
lemma I7 (L:List ℕ):∀ (am a:ℕ),a ∈ x8 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [x8] at ha
 | cons x xs ih =>
  intro am a ha;simp only [x8] at ha
  split_ifs at ha
  . rcases mem_cons.mp ha with rfl | h'
    . exact mem_cons.mpr (Or.inl rfl)
    . exact mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact mem_cons.mpr (Or.inr (ih _ _ ha))
lemma Fr (am:ℕ) {M k:ℕ} (h:r5 M k):j1 M (E am) k :=
 U8 (fun a ha=>I7 a3 am a ha) h
def b7 (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop:=∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ j3 M A->(∀ r ∈ req,r&&&M ∈ S)->¬ k9 (c7 M) (e7 M) (g4&&&M) 1 0 zs S
lemma M9 {M K:ℕ} {A:List ℕ} (h:b7 M A K []) : j1 M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Gz hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
lemma Hj (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:b7 M A' K req) (h2:b7 M A K (w::req)):b7 M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f;intro r hr;rcases mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f;intro x hx;have h:=hS hx;simp only [j3,aA,aw,mem_map] at h ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=h;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [or_eq_true,beq_iff_eq,ap] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def F4 (M:ℕ) (req:List ℕ) (l:List B):Bool:=req.all (fun r=>(l.map B.tt).contains (land r M))
def l6 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List B :=
 let pairs:=q4 M target (List.range g9)
 let e:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r6 e []).map (C9 pairs lanes)
def v7 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List B)
  (A:List ℕ):Bool :=
 let pairs:=q4 M target (List.range g9)
 beq (land M a6) M &&
 beq target (land g4 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (e3 lanes.length) &&
 beq i (j2 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map B.tt).Nodup &&
 e.all (C1 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map B.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d4 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=q4 M target (List.range g9)
 beq (land M a6) M &&
 beq target (land g4 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (e3 lanes.length) &&
 beq h (j2 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def u8 (M target e m60:ℕ):Bool :=
 let pairs:=q4 M target (List.range g9)
 beq (land M a6) M &&
 beq target (land g4 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1)
def e1 (M e f K:ℕ) (lanes:List (ℕ×ℕ)):Bool := beq e (e3 lanes.length) && beq f (j2 K lanes) && ble K 15 && lanes.all (fun p=>beq (land p.1 M) p.1 && !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 && ble 1 p.2&&ble p.2 (16+K))
lemma e6 {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} (hb:u8 M target e m60=true) (hl:e1 M f h K lanes=true) : d4 M target e m60 f h K lanes=true:=by
 unfold d4;unfold u8 at hb;unfold e1 at hl;simp only [and_eq_true] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Hf (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List B) (A:List ℕ) : v7 M target f m60 h i K lanes e A = (d4 M target f m60 h i K lanes && decide (e.map B.tt).Nodup && e.all (C1 M (q4 M target (List.range g9)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map B.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma X8:∀ (xs acc:List ℕ) (y:ℕ),y ∈ r6 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [r6]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc;rw [r6,if_pos hc,ih,mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [r6,if_neg hc,ih,mem_cons,mem_cons]
    tauto
lemma Hg:∀ (xs acc:List ℕ),acc.Nodup->(r6 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [r6];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [r6,if_pos hc];exact ih acc h
  . rw [r6,if_neg hc];exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
lemma Kn (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(C9 pairs lanes w).tt=w:=rfl
lemma Io (pairs lanes:List (ℕ×ℕ)) : ∀ L:List ℕ,(L.map (C9 pairs lanes)).map B.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Kn]
lemma Z0 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) : (l6 M target lanes A).map B.tt =
   r6 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Io _ _ _
lemma Ij {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y) (h0:beq y 0=false) (h1:beq y M=false) : C1 M pairs lanes (C9 pairs lanes y)=true:=by
 unfold C1 C9;simp only [hy,h0,h1,ad,Nat.beq_refl,ai]
lemma Y7 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:B} (hw:w ∈ l6 M target lanes A) : ∃ x ∈ A,w=C9 (q4 M target (List.range g9)) lanes (land x M) /\ beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [l6,mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(X8 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,mem_map,and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma O9 {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} (h:d4 M target e m60 f i K lanes=true) : v7 M target e m60 f i K lanes (l6 M target lanes A) A=true:=by
 rw [Hf,h,ae];simp only [and_eq_true,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Z0];exact Hg _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Y7 hw;exact Ij (by rw [g6,g6,al,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((l6 M target lanes A).map B.tt).contains (land x M))=true
   rw [Z0]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [ah];apply List.contains_iff_mem.mpr;apply (X8 _ _ _).mpr;left;simp only [List.mem_filter,mem_map,and_eq_true,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Y7 hw;exact List.contains_iff_mem.mpr (mem_map.mpr ⟨x,hx,rfl⟩)
lemma F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) : ∀ x ∈ a::l,P x:=Iv ha hl
lemma Gr {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:b7 M A K req'):b7 M A K req :=
 fun zs S j hS f i =>
  h zs S j hS (fun r hr=>f r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) i
lemma Fl {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:j1 M A K) : b7 M A K req:=by
 intro zs S f hS _ e;exact h (z5 (I8 (U5 (l8 e)) f (le_refl 1)) hS)
lemma X7 {M target qc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List B} {A req:List ℕ} (zp:v7 M target qc m60 j k K lanes v A=true) (hL:∀ p ∈ lanes,j1 p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>F4 M req l&&v2 m60 j k K l),
   ∀ zs:List ℕ,zs.length<=K->¬ k9 (c7 M) (e7 M) target 1 0 zs (l.map B.tt).toFinset) :
  b7 M A K req:=by
 unfold v7 at zp
 simp only [and_eq_true,Bool.not_eq_true',beq_eq,ble_eq,g6,o6,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,ap] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,qg⟩,qf⟩,hngoal⟩,qb⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have x1:target≠0:=fun he=>by simp [he] at qg
 have qz:target≠M:=fun he=>by simp [he] at qf
 let pairs:=q4 M target (List.range g9)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=P3 M target (List.range g9)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ i4 (c7 p.1) (e7 p.1) (target&&&p.1) (p.2 - 1) 1 (j3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,qo⟩,qn⟩,qi⟩,_⟩:=zg p hp
  have z0:target&&&p.1=g4&&&p.1:=by
   rw [i,al,an M p.1,ze]
  refine ⟨ze,?_,?_,qi,?_⟩
  . rw [z0];intro he;simp [he] at qo
  . rw [z0];intro he;simp [he] at qn
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy qp qa;rw [<- i] at qa
 let l:=v.filter (fun w=>decide (w.tt ∈ S))
 have zu:l ∈ v.sublists:=List.mem_sublists.mpr List.filter_sublist
 have z1:(l.map B.tt).Nodup:=by
  have qh:(l.map B.tt).Sublist (v.map B.tt):=List.Sublist.map B.tt List.filter_sublist;exact zi.sublist qh
 have f:∀ w ∈ l,b9 M pairs lanes w:=fun w hw =>
  J1 (zh w (List.mem_filter.mp hw).1)
 have zo:(l.map B.tt).toFinset=S:=by
  ext x;simp only [l,aw,mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qx⟩,rfl⟩;exact qx
  . intro qm;have zj:=zy qm;simp only [j3,aA,aw,mem_map] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,qv,qu⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 qv
    . exact absurd h1 qu
    . obtain ⟨w,qd,zk⟩:=mem_map.mp m;exact ⟨w,⟨qd,zk.symm ▸ qm⟩,zk⟩
 have hpor':k9 (c7 M) (e7 M) target 1 0 zs (l.map B.tt).toFinset:=zo ▸ qa;have htr':=l8 hpor'
 have zq:l.length<=K+1:=by
  have:=m2 htr';rw [aF z1,List.length_map] at this;omega
 have ql:=I3 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=E9 f (by omega)
 have z2:=j9 lanes.length (j2 K lanes) (f1 l) ql.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=t _ m;rw [ql.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:o3 (fun M'=>j3 M' A) lanes K 1 (k - f1 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have xg:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,ql.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(List.mem_filter.mp hw).1;obtain ⟨u,zb,qe⟩:=mem_map.mp (zc w zl)
  have qw:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- qe,al,an M _,xg.1]
  rw [qw]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have qk:(k - f1 l)&&&j=j:=by
  rw [zw];exact B1 (avM_fn:=fun M'=>j3 M' A) z z1 f zv htr' o
 have xf:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=B0 s f htr';rw [hl,x6] at h1
    have zt:0 < pairs.length:=by
     have qr:∃ b < g9,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply x1;apply aq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < g9
      . by_cases y:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (za b hb' y)
        . have qj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,aj,qj,ao]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [aj,x3] at this;simp [hb'] at this;exact this
        rw [i,aj,y,ao]
     have qs:∃ b < g9,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply qz;apply aq;intro b
      by_cases hb':b < g9
      . by_cases y:M.testBit b=true
        . have qy:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [qy,y]
        . have qj:M.testBit b=false:=Bool.eq_false_iff.mpr y;rw [i,aj,qj,ao]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [aj,x3] at this;simp [hb'] at this;exact this
        rw [i,aj,y,ao]
     obtain ⟨p,qi,xd,xc⟩:=qr;obtain ⟨q,xb,xa,x2⟩:=qs
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,O2,E7,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨qi,xd,xc⟩,q,⟨xb,xa,x2⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xe:v2 m60 j k K l=true:=by
  unfold v2;simp only [xf,ad,ae,and_eq_true,ble_eq,beq_eq,g6];refine ⟨⟨⟨zq,qk⟩,?_⟩,?_⟩
  . rw [qb]
    cases qt:beq l.length (K+1)
    . simp only [ad];exact B0 s f htr'
    . simp only [ac];exact z3 s z1 f htr' o (beq_eq.mp qt)
  . split_ifs with h
    . rw [qb];exact N4 s z1 f htr' o h
    . rfl
 have zr:F4 M req l=true:=by
  simp only [F4,List.all_eq_true,g6,ap];intro r hr;have qq:=qp r hr;rw [<- zo] at qq;exact List.mem_toFinset.mp qq
 have zn:l ∈ v.sublists.filter (fun l=>F4 M req l&&v2 m60 j k K l) :=
  List.mem_filter.mpr ⟨zu,by simp [zr,xe]⟩
 exact zz l zn zs o hpor'
lemma Gb {M target zc m60 m j K:ℕ} {lanes:List (ℕ×ℕ)} {e:List B} {A:List ℕ} (zp:v7 M target zc m60 m j K lanes e A=true) (hL:∀ p ∈ lanes,j1 p.1 A (p.2 - 1)) (zr:v2 m60 m j K e=true -> !i8 M target zc m60 m K true 0 (sub j (f1 e)) e=true) : b7 M A K A:=by
 unfold v7 at zp
 simp only [and_eq_true,Bool.not_eq_true',beq_eq,ble_eq,g6,o6,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,ap] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zi,r⟩,qa⟩,zz⟩,zu⟩,zo⟩,zh⟩,zv⟩,hK15⟩,zj⟩,
  f⟩,zk⟩,ze⟩,z0⟩:=zp
 have ql:target≠0:=fun he=>by simp [he] at qa
 have qk:target≠M:=fun he=>by simp [he] at zz
 let pairs:=q4 M target (List.range g9)
 have o:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=P3 M target (List.range g9)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ i4 (c7 p.1) (e7 p.1) (target&&&p.1) (p.2 - 1) 1 (j3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zf,qj⟩,qi⟩,qb⟩,_⟩:=zj p hp
  have z2:target&&&p.1=g4&&&p.1:=by
   rw [r,al,an M p.1,zf]
  refine ⟨zf,?_,?_,qb,?_⟩
  . rw [z2];intro he;simp [he] at qj
  . rw [z2];intro he;simp [he] at qi
  . rw [z2];exact hL p hp
 have y:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zj p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S v zw qn zx;rw [<- r] at zx
 let l:=e.filter (fun w=>decide (w.tt ∈ S))
 have qe:l=e:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z,zd⟩:=mem_map.mp (z0 w hw);have qm:=qn u z;rw [zd] at qm;exact decide_eq_true qm
 have k:∀ w ∈ e,b9 M pairs lanes w:=fun w hw=>J1 (zk w hw)
 have qd:(e.map B.tt).toFinset=S:=by
  rw [<- qe];ext x;simp only [l,aw,mem_map,List.mem_filter,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qu⟩,rfl⟩;exact qu
  . intro qh;have zl:=zw qh;simp only [j3,aA,aw,mem_map] at zl;rcases zl with ⟨⟨u,z,rfl⟩,qs,qr⟩;rcases ze u z with (h0 | h1) | t
    . exact absurd h0 qs
    . exact absurd h1 qr
    . obtain ⟨w,zy,zm⟩:=mem_map.mp t;exact ⟨w,⟨zy,zm.symm ▸ qh⟩,zm⟩
 have hpor':k9 (c7 M) (e7 M) target 1 0 zs (e.map B.tt).toFinset:=qd ▸ zx;have htr':=l8 hpor'
 have zq:e.length<=K+1:=by
  have:=m2 htr';rw [aF f,List.length_map] at this;omega
 have qg:=I3 K lanes (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zn:=E9 k (by omega)
 have za:=j9 lanes.length (j2 K lanes) (f1 e) qg.1 zn.1 (fun idx i=>by
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have:=y _ t;rw [qg.2 idx i,(zn.2 idx i).1];have:=(zn.2 idx i).2;omega)
 have zg:o3 (fun M'=>j3 M' A) lanes K 1 (j - f1 e) e:=by
  rw [zv];refine ⟨za.1,fun idx i=>?_⟩
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i];exact List.getElem_mem i
  have xb:=s _ t;have hlb:=y _ t;rw [za.2 idx i,qg.2 idx i,(zn.2 idx i).1];have hsl:=(zn.2 idx i).2;refine ⟨by omega,0,0,j3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,z,zd⟩:=mem_map.mp (z0 w hw)
  have qt:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zd,al,an M _,xb.1]
  rw [qt]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have qf:(j - f1 e)&&&m=m:=by
  rw [zh];exact B1 (avM_fn:=fun M'=>j3 M' A) s f k zg htr' v
 have xa:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=B0 o k htr';rw [hl,x6] at h1
    have zt:0 < pairs.length:=by
     have qo:∃ b < g9,M.testBit b=true/\target.testBit b=true:=by
      by_contra zb;push Not at zb
      apply ql;apply aq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < g9
      . by_cases z1:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (zb b hb' z1)
        . have qc:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,aj,qc,ao]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [aj,x3] at this;simp [hb'] at this;exact this
        rw [r,aj,z1,ao]
     have qp:∃ b < g9,M.testBit b=true/\target.testBit b=false:=by
      by_contra zb;push Not at zb
      apply qk;apply aq;intro b
      by_cases hb':b < g9
      . by_cases z1:M.testBit b=true
        . have qv:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (zb b hb' z1)
           . rfl
          rw [qv,z1]
        . have qc:M.testBit b=false:=Bool.eq_false_iff.mpr z1;rw [r,aj,qc,ao]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [aj,x3] at this;simp [hb'] at this;exact this
        rw [r,aj,z1,ao]
     obtain ⟨p,qb,x1,qz⟩:=qo;obtain ⟨q,qy,qx,qw⟩:=qp
     have t:(p,q) ∈ pairs:=by
      simp only [pairs,O2,E7,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨qb,x1,qz⟩,q,⟨qy,qx,qw⟩,rfl⟩
     exact List.length_pos_of_mem t
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have x2:v2 m60 m j K e=true:=by
  unfold v2;simp only [xa,ad,ae,and_eq_true,ble_eq,beq_eq,g6];refine ⟨⟨⟨zq,qf⟩,?_⟩,?_⟩
  . rw [zo]
    cases qq:beq e.length (K+1)
    . simp only [ad];exact B0 o k htr'
    . simp only [ac];exact z3 o f k htr' v (beq_eq.mp qq)
  . split_ifs with h
    . rw [zo];exact N4 o f k htr' v h
    . rfl
 have h1:=W9 (avM_fn:=fun M'=>j3 M' A) ql qk o s K true 0
  (j - f1 e) zs e f k zg hpor' v
 rw [<- zu,<- zo,<- zh] at h1;have h2:=zr x2;change !i8 M target zc m60 m K true 0 (j - f1 e) e=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
lemma Fv {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} (j:d4 M target e m60 f h K lanes=true) (hL:∀ p ∈ lanes,j1 p.1 A (p.2 - 1)) (i:([⟨0,sub h (f1 (l6 M target lanes A)),l6 M target lanes A⟩]:List i1).all
   (fun s=>!i8 M target e m60 f K true s.ls s.pz s.ws)=true) :
  b7 M A K A :=
 Gb (O9 j) hL (fun _=>by simpa using i)
lemma Ge {K m:ℕ}
  (e:a3.all (fun x=>(land x a6==x)&&(x != 0)&&(x != a6))=true)
  (h:b7 a6 (E m) K (E m)) (zs:List ℕ) (hk:zs.length<=K) :
  ¬ k9 (c7 a6) (e7 a6) g4 1 0 zs (E m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ E m):x&&&a6=x/\x≠0/\x≠a6:=by
  have hp:=List.all_eq_true.mp e x (I7 a3 m x hx);simpa [and_eq_true,g6,and_assoc] using hp
 have ht:g4&&&a6=g4:=O6.2.2;rw [<- ht];apply h zs (E m).toFinset hk
 . intro x hx;have hm:=List.mem_toFinset.mp hx;have hp:=valid hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact List.mem_toFinset.mpr hx
lemma a9 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':j1 M A' k):j1 M A k:=Gj h h'
lemma U (am:ℕ) {M k:ℕ} (h:r5 M k):j1 M (E am) k:=Fr am h
lemma i2 {M k:ℕ} (h:r5 M k):j1 M a3 k:=h
lemma T2 {M k:ℕ} (h:j1 M a3 k):r5 M k:=h
lemma g3 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:b7 M A' K req) (h2:b7 M A K (w::req)):b7 M A K req:=Hj w hA h1 h2
lemma g2 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:b7 M A K req'):b7 M A K req:=Gr e h
lemma K2 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:j1 M A K):b7 M A K req:=Fl req h
lemma v3 {M K:ℕ} {A:List ℕ} (h:b7 M A K []):j1 M A K:=M9 h
lemma O {a b:Bool} (h:(a&&b)=true):a=true:=(and_eq_true a b ▸ h).1
lemma N {a b:Bool} (h:(a&&b)=true):b=true:=(and_eq_true a b ▸ h).2
lemma H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma J {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def C0 (M:ℕ) (A:List ℕ):List ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma H6 {M:ℕ} {A:List ℕ} {x:ℕ} : x ∈ C0 M A<->x ∈ j3 M A:=by
 simp only [C0,j3,List.mem_filter,mem_map,aA,aw,
  and_eq_true,Bool.not_eq_true',beq_eq,g6]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Af:List (ℕ×ℕ) := [(5,541098242),(10,8454660),(15,132104),(20,2064),(25,32)]
def y3 (code:ℕ):List (ℕ×ℕ) :=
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
 (if tr==0 then [] else Af)
lemma E2 (s d:ℕ) (hd:1 <= d):(63<<<s)&&&((63<<<s)<<<(6*d))=0:=by
 apply aq;intro i;simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit]
 by_cases h1:s <= i
 . by_cases h2:6*d <= i
   . by_cases h3:s <= i - 6*d
     . have f:6 <= i - s:=by omega
       have e:63 < 2^(i - s):=lt_of_lt_of_le (by decide:63 < 2^6) (Nat.pow_le_pow_right (by omega) f);simp [Nat.testBit_lt_two_pow e]
     . simp [h3]
   . simp [h2]
 . simp [h1]
lemma D9 (s d:ℕ) (h1:1 <= d) (h5:d <= 5) : (1090785345<<<s)&&&((1090785345<<<s)<<<d)=0:=by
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
lemma Y3 (code:ℕ):∀ p ∈ y3 code,p.2&&&(p.2<<<p.1)=0:=by
 intro p hp;unfold y3 at hp;simp only [List.mem_append] at hp;rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact E2 24 _ (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact E2 18 _ (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact E2 12 _ (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact E2 6 _ (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact E2 0 _ (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact D9 4 _ (by omega) (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact D9 3 _ (by omega) (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact D9 2 _ (by omega) (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact D9 1 _ (by omega) (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [beq_iff_eq] at hz;rcases List.mem_singleton.mp h;exact D9 0 _ (by omega) (by omega)
 . split_ifs at h with hz
   . simp at h
   . simp only [Af,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
def B5 (e:List (ℕ×ℕ)) (av':List ℕ):List ℕ->Bool
 | []=>true
 | x::xs=>av'.contains (p6 e x)&&B5 e av' xs
lemma Y5 (e:List (ℕ×ℕ)) (av':List ℕ) (xs:List ℕ) : B5 e av' xs=true<->∀ x ∈ xs,p6 e x ∈ av':=by
 induction xs with
 | nil=>simp [B5]
 | cons x xs ih =>
  simp [B5,Bool.and_eq_true,ap,ih]
def V0 (e:List (ℕ×ℕ)) (M M':ℕ) (av av':List ℕ):Bool := Nat.beq (p6 e M) M' && Nat.beq (p6 e (Nat.land g4 M)) (Nat.land g4 M') && B5 e av' av
def Z (code M M':ℕ) (A A':List ℕ):Bool := V0 (y3 code) M M' (C0 M A) (C0 M' A')
lemma b3 {code M M' k:ℕ} {A A':List ℕ} (e:Z code M M' A A'=true) (h:j1 M' A' k):j1 M A k:=by
 unfold Z V0 at e;simp only [Bool.and_eq_true,beq_eq,g6,Y5] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=W6 (y3 code) (Y3 code) M (g4&&&M) k 1 (j3 M A) hb;rw [hM,hT] at hb';apply h;apply z5 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact H6.mp (f x (H6.mpr hx))
lemma d9 {code M M' k:ℕ} (e:Z code M M' a3 a3=true) (h:r5 M' k):r5 M k :=
 O0 (b3 e (V9 h))
lemma O7:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(x8 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e
  unfold x8
  split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (I7 xs (m/2) x f),O7 xs (m/2) e.2⟩
  . exact O7 xs (m/2) e.2
def d5 (M_sub K_sub K:ℕ) (A:List ℕ):Bool:=beq (land M_sub a6) M_sub&&!beq (land g4 M_sub) 0&&!beq (land g4 M_sub) M_sub&&ble K ((A.filter (fun u=>e9 M_sub u)).length+K_sub)
lemma d7 {M_sub K_sub K m:ℕ}
  (r:a3.all (fun x=>(land x a6==x)&&(x != 0)&&(x != a6))=true)
  (za:a3.Nodup)
  (e:d5 M_sub K_sub K (E m)=true)
  (hL:j1 M_sub (E m) K_sub) :
  b7 a6 (E m) K (E m):=by
 unfold d5 at e;simp only [and_eq_true,Bool.not_eq_true',beq_eq,ble_eq,g6] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:g4&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:g4&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:g4&&&a6=g4:=O6.2.2
 have valid {x:ℕ} (hx:x ∈ E m):x&&&a6=x/\x≠0/\x≠a6:=by
  have hp:=List.all_eq_true.mp r x (I7 a3 m x hx);simpa [and_eq_true,g6,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(E m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [j3,aA,aw,mem_map] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact List.mem_toFinset.mpr hu
  . intro hx;have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=l8 n
 have j:∀ t ∈ (E m).toFinset,i6 M_sub (j3 M_sub (E m)) (t&&&M_sub):=by
  intro t o;have hu:=List.mem_toFinset.mp o
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=U4 l z2 z1 zs 1 (E m).toFinset (j3 M_sub (E m)) z0 j;have s:(E m).Nodup:=O7 a3 m za
 have i:((E m).toFinset.filter (fun w=>e9 M_sub w=true)) =
   ((E m).filter (fun w=>e9 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((E m).toFinset.filter (fun w=>e9 M_sub w=true)).card =
   ((E m).filter (fun w=>e9 M_sub w)).length:=by
  rw [i,aF (s.filter _)]
 have f:mc<=K_sub:=by omega
 exact hL (I8 zb f (le_refl 1))
def B3 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List B->List ℕ->ℕ->ℕ->ℕ->List B->List i1
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List i1) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List i1) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (o4 m60 l) (beq len K))
       (beq (a8 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List i1) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List i1)
       (Bool.rec (motive:=fun _=>List i1) []
        (B3 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List i1) []
       (U1 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List i1) []
         (U1 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List i1) []
           (B3 m60 e K req M ws sufsTl (succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u5 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List B):List i1:=B3 m60 f K req M e (C3 true e) 0 h 0 []
lemma Ih (l1 l2:List B):f1 (l1++l2)=f1 l1+f1 l2:=by
 induction l1 with
 | nil=>simp [f1]
 | cons w ws ih=>change w.c+f1 (ws++l2)=(w.c+f1 ws)+f1 l2;omega
lemma Is {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:B} (hw:b9 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,au,q1,q0];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma N1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool} {ws:List B} (e:∀ w ∈ ws,b9 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r) : (a8 d ws).testBit r=false:=by
 rw [k0];simp only [List.any_eq_false];intro w hw;have h1:=Is (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,aj,h1,ao];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma U6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ws:List B} (f:∀ w ∈ ws,b9 M pairs lanes w) (h:a8 false ws=2^pairs.length - 1) : a8 true ws=2^pairs.length - 1:=by
 apply aq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [ar];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k0,aJ] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k0,aJ];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,aj,and_eq_true] at e;exact e.2
 . have i:pairs.length<=r:=by omega
   rw [N1 f r i,ar];simp [hr]
lemma U2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {l1 l2 ws:List B} (i:l2.Sublist ws) (h:∀ w ∈ l1,b9 M pairs lanes w) (f:∀ w ∈ ws,b9 M pairs lanes w) (e:a8 true (l1++l2)=2^pairs.length - 1) : lor (a8 true l1) (a8 true ws)=2^pairs.length - 1:=by
 apply aq;intro r;change ((a8 true l1)|||(a8 true ws)).testBit r=_;rw [ak]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [ar];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,x0,ak,or_eq_true] at hf;rcases hf with h1 | h2
   . rw [h1,ag]
   . rw [k0,aJ] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(a8 true ws).testBit r=true:=by
      rw [k0,aJ];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length<=r:=by omega
   rw [N1 h r j,N1 f r j,ar];simp [hr]
lemma Go {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} (hK15:K<=15) (h:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) {p q:List B} (l:∀ w ∈ p,b9 M pairs lanes w) (n:∀ w ∈ q,b9 M pairs lanes w) (s:(p++q).length<=K+1) (hg:(j2 K lanes - f1 (p++q))&&&e3 lanes.length=e3 lanes.length) : (j2 K lanes - f1 p)&&&e3 lanes.length=e3 lanes.length:=by
 have t:=I3 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,b9 M pairs lanes w:=fun w hw=>by
  rcases mem_append.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=E9 m (by omega);have j:=E9 l (by simp at s;omega)
 have i:=j9 lanes.length (j2 K lanes) (f1 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=j9 lanes.length (j2 K lanes) (f1 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [q7 lanes.length _ i.1] at hg;rw [q7 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:g0 p idx<=g0 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [g0]
  | cons w ws ih=>simp only [List.cons_append,g0];exact Nat.add_le_add_left ih _
 omega
lemma U3 {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ} (zt:K<=15) (zi:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) : ∀ (ws acc l2:List B), l2.Sublist ws -> ((acc.reverse++ws).map B.tt).Nodup -> (∀ w ∈ acc.reverse++ws,b9 M pairs lanes w) -> F4 M req (acc.reverse++l2)=true -> v2 (2^pairs.length - 1) (e3 lanes.length) (j2 K lanes) K (acc.reverse++l2)=true -> (⟨0,j2 K lanes - f1 (acc.reverse++l2),acc.reverse++l2⟩:i1) ∈ B3 (2^pairs.length - 1) (e3 lanes.length) K req M ws (C3 true ws) acc.length (j2 K lanes - f1 acc.reverse) (a8 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold v2 at q;simp only [and_eq_true,Bool.not_eq_true',ble_eq,beq_eq,g6] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:a8 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact U6 o hnc
  unfold B3
  have zh:(!acc.isEmpty&&beq (a8 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:Bool.rec
    (Bool.rec true (o4 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (a8 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [c6,false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [c6,↓reduceIte];have zs:acc.length=K:=beq_eq.mp h2;simp [zs] at zr;exact zr
   . simp only [c6,↓reduceIte];simp [h1] at hnc;exact beq_eq.mpr hnc
  rw [zh]
  change (⟨0,j2 K lanes - f1 acc.reverse,acc.reverse⟩:i1) ∈
   Bool.rec (motive:=fun _=>List i1) [] [⟨0,j2 K lanes - f1 acc.reverse,acc.reverse⟩]
    (Bool.rec
     (Bool.rec true (o4 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (a8 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,b9 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:b9 M pairs lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,b9 M pairs lanes x:=fun x hx=>o x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have zl:∀ x ∈ acc.reverse++l2,b9 M pairs lanes x:=fun x hx=>by
   rcases mem_append.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold v2 at i;simp only [and_eq_true,Bool.not_eq_true',ble_eq,beq_eq,g6] at i
  have l:a8 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact U6 zl hnc
  rw [If true (w::ws)];unfold B3;simp only [mem_append]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=List.any_eq_true.mp zd;have f:=List.all_eq_true.mp z1 r zm;rw [ap] at f;have zb:land r M=w.tt:=beq_eq.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [List.map_cons,List.nodup_cons] at zj;rw [List.map_append,mem_append] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((List.Sublist.map B.tt hsub').subset za)
   have k:lor (a8 true acc.reverse) (a8 true ws)=2^pairs.length - 1 :=
    U2 hsub' h j l
   simp only [v,k,Nat.beq_refl,c6,false_eq_true,↓reduceIte]
   have hnd':((acc.reverse++ws).map B.tt).Nodup:=by
    have u:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zf.sublist (u.map B.tt)
   have hwf':∀ x ∈ acc.reverse++ws,b9 M pairs lanes x:=fun x hx=>by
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
    rw [ay,Ih];change f1 acc.reverse+(w.c+0)=_;omega
   have ze:sub (j2 K lanes - f1 acc.reverse) w.c =
     j2 K lanes - f1 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,b9 M pairs lanes x:=fun x hx=>by
    rw [ay,mem_append,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',b9 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(j2 K lanes - f1 (w::acc).reverse)&&&e3 lanes.length =
     e3 lanes.length:=by
    apply Go zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (a8 true acc.reverse) w.s1=a8 true (w::acc).reverse:=by
    rw [ay,x0];change (a8 true acc.reverse)|||w.s1=(a8 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (a8 true (w::acc).reverse) (a8 true ws)=2^pairs.length - 1:=by
    apply U2 hsub' m j;rw [n];exact l
   simp only [s,c6,↓reduceIte,C4,ze,g6,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map B.tt).Nodup:=by
    simpa [ay,ax] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,b9 M pairs lanes x:=by
    simpa [ay,ax] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
lemma Ha {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List B} {A req:List ℕ} (za:v7 M target z m60 j f K lanes k A=true) (hL:∀ p ∈ lanes,j1 p.1 A (p.2 - 1)) (zn:(u5 m60 j f K req M k).all
   (fun s=>!i8 M target z m60 j K true s.ls s.pz s.ws)=true) :
  b7 M A K req:=by
 have zv:=za;unfold v7 at za
 simp only [and_eq_true,Bool.not_eq_true',beq_eq,ble_eq,g6,o6,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,ap] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have qc:target≠0:=fun he=>by simp [he] at zt
 have qb:target≠M:=fun he=>by simp [he] at zr
 let pairs:=q4 M target (List.range g9)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=P3 M target (List.range g9)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ i4 (c7 p.1) (e7 p.1) (target&&&p.1) (p.2 - 1) 1 (j3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,qd⟩,_⟩:=t p hp
  have o:target&&&p.1=g4&&&p.1:=by
   rw [zq,al,an M p.1,z1]
  refine ⟨z1,?_,?_,qd,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,b9 M pairs lanes w:=fun w hw=>J1 (zb w hw);apply X7 zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=List.mem_filter.mp hl;have i:l.Sublist k:=List.mem_sublists.mp y;obtain ⟨zj,zu⟩:=and_eq_true _ _ ▸ zh
 have zc:(⟨0,f - f1 l,l⟩:i1) ∈ u5 m60 j f K req M k:=by
  unfold u5;rw [zf,q,r]
  have h1:=U3 zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [f1,a8] using h1
 have zd:∀ w ∈ l,b9 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map B.tt).Nodup:=m.sublist (i.map B.tt);have htr':=l8 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=m2 htr';rw [aF zg,List.length_map] at this;omega
 have zw:=I3 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=E9 zd (by omega)
 have x:=j9 lanes.length (j2 K lanes) (f1 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:o3 (fun M'=>j3 M' A) lanes K 1 (f - f1 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have qe:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=mem_map.mp (z0 w (i.subset hw))
  have qa:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,al,an M _,qe.1]
  rw [qa]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=W9 (avM_fn:=fun M'=>j3 M' A) qc qb zk n K true 0
  (f - f1 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=List.all_eq_true.mp zn ⟨0,f - f1 l,l⟩ zc;change !i8 M target z m60 j K true 0 (f - f1 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
lemma e8 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} (A req:List ℕ) (j:d4 M target f m60 e h K lanes=true) (hL:∀ p ∈ lanes,j1 p.1 A (p.2 - 1)) (i:(u5 m60 e h K req M (l6 M target lanes A)).all
   (fun s=>!i8 M target f m60 e K true s.ls s.pz s.ws)=true) :
  b7 M A K req :=
 Ha (O9 j) hL i
lemma g5 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} (A:List ℕ) (j:d4 M target f m60 e h K lanes=true) (hL:∀ p ∈ lanes,j1 p.1 A (p.2 - 1)) (i:(u5 m60 e h K [] M (l6 M target lanes A)).all
   (fun s=>!i8 M target f m60 e K true s.ls s.pz s.ws)=true) :
  j1 M A K :=
 M9 (e8 A [] j hL i)
lemma t9 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} (j:d4 M target f m60 e h K lanes=true) (hL:∀ p ∈ lanes,r5 p.1 (p.2 - 1)) (i:(u5 m60 e h K [] M (l6 M target lanes a3)).all
   (fun s=>!i8 M target f m60 e K true s.ls s.pz s.ws)=true) :
  r5 M K :=
 O0 (g5 a3 j (fun p hp=>V9 (hL p hp)) i)
lemma Fq {M target e m60 h i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List B} (hI:f=l6 M target lanes A) (k:d4 M target e m60 h i K lanes=true) (hL:∀ p ∈ lanes,j1 p.1 A (p.2 - 1)) (j:([⟨0,sub i (f1 f),f⟩]:List i1).all
   (fun s=>!i8 M target e m60 h K true s.ls s.pz s.ws)=true) :
  b7 M A K A:=by
 subst hI;exact Fv k hL j
abbrev Ae (cell target ngoal m60 guard k:ℕ) (s:i1):Bool := !i8 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Ab (cell target ngoal m60 guard k:ℕ) (q:Bool×i1):Bool := !i8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev b5 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool := (u5 M60 GD BI K req M (l6 M T L A)).all (Ae M T NG M60 GD K)
lemma Ic {K m60 v:ℕ} {o:List ℕ} (za:d4 a6 g4 v m60 0 0 K []=true)
  (y:a3.all (fun x=>(land x a6==x)&&(x != 0)&&(x != a6))=true)
  (z2:(u5 m60 0 0 K [] a6 (l6 a6 g4 [] a3)).all
   (fun s=>o.any (fun m=>s.ws.map B.tt==E m))=true)
  (z1:∀ m ∈ o,b7 a6 (E m) K (E m)) :
  r5 a6 K:=by
 have f:=O9 (A:=a3) za;have z0:=f;unfold v7 at f
 simp only [and_eq_true,Bool.not_eq_true',beq_eq,ble_eq,g6,o6,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,ap] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,u⟩,hguard⟩,hbinit⟩,zb⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=q4 a6 g4 (List.range g9)
 have p:∀ w ∈ l6 a6 g4 [] a3,b9 a6 pairs [] w :=
  fun w hw=>J1 (j w hw)
 apply O0;apply M9;apply X7 z0 b4;intro l hl zs hz hp;obtain ⟨i,q⟩:=List.mem_filter.mp hl;have t:l.Sublist (l6 a6 g4 [] a3):=List.mem_sublists.mp i;obtain ⟨r,z⟩:=and_eq_true _ _ ▸ q
 have n:(⟨0,0 - f1 l,l⟩:i1) ∈
   u5 m60 0 0 K [] a6 (l6 a6 g4 [] a3):=by
  unfold u5
  have h1:=U3 (lanes:=[]) zb (fun _ h=>by cases h)
   (l6 a6 g4 [] a3) [] l t
   (by simpa using k) (by simpa using p)
   (by simpa using r) (by simpa [u,e3,j2] using z)
  rw [u];simpa [f1,a8,e3,j2] using h1
 have h:=List.all_eq_true.mp z2 ⟨0,0 - f1 l,l⟩ n;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Ge y (z1 m hm) zs hz hp
abbrev aL:=8726282760
abbrev aM:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev aN:=34905131040
abbrev aO:=1090785345
abbrev aP:=0xfffffffffffffffffffffffffffffffffffffff
abbrev aQ:=4363141380
abbrev aR:=0xfffffffffffffffffffffffff
abbrev aS:=2181570690
abbrev aT:=17452565520
abbrev aU:=0x7fffffffffffffff
abbrev aV:=0x820820820820820820820820820820820820820820820
abbrev aW:=3994575
abbrev aX:=0x7ffffffffffffffffffffffff
abbrev aY:=16515072
abbrev aZ:=0x7ffffffff
abbrev bc:=2928651
abbrev bd:=0x20820820820820820820820
abbrev be:=2929355
abbrev bf:=0xffffffffffffffff
abbrev bg:=12516335
abbrev bh:=0x820820820820820820820
abbrev bi:=258048
abbrev bj:=0x20820820820820820820
abbrev bk:=145635
abbrev bl:=11451115
abbrev bn:=801042479
abbrev bo:=0x20820820820820820
abbrev bp:=63366479611
abbrev bq:=33294251999
abbrev br:=2883595
abbrev bs:=28998219483
abbrev bt:=1835463
abbrev bu:=20401173715
abbrev bv:=11811205835
abbrev bw:=0x820820820820820820
abbrev bx:=0x820820820
abbrev bz:=9177315
abbrev bA:=1864135
abbrev bB:=10918505
abbrev bC:=0x820820820820
abbrev bD:=11012778
abbrev bE:=2396169
abbrev bF:=1863687
abbrev bG:=0xfffff
abbrev bH:=0x820820820820820
abbrev bI:=0x20820
abbrev bJ:=26845909018
abbrev bK:=0x20820820820820
abbrev bL:=0x218649249248618a28a28a2
abbrev bM:=3412234
abbrev bN:=2929344
abbrev bO:=170601
abbrev bP:=162279
abbrev bQ:=20406076627
abbrev bR:=20401094675
abbrev bS:=16106189775
abbrev bT:=0x8249249248618a28a28a2
abbrev bU:=11182122
abbrev bV:=0x208e3924924924924862
abbrev bW:=66114165018
abbrev bX:=61214169114
abbrev bY:=31141925146
abbrev bZ:=28998217755
abbrev ca:=20401095891
abbrev cb:=0x8649628e48628a28a2
abbrev cc:=0x820820
abbrev cd:=582341
abbrev ce:=3461965
abbrev cf:=2605311717
abbrev cg:=2152326853
abbrev ch:=2152310497
abbrev ci:=12483
abbrev cj:=11933962
abbrev cl:=6657625
abbrev cm:=28998108891
abbrev cn:=28360310784
abbrev co:=18253611026
abbrev cp:=0xfffffffff
abbrev cq:=0x9e6a669a79e7a64924927a69a69a699249249218618a2
abbrev cr:=0x41041041040041000001000001041040000040040000
abbrev cs:=0x40001000040001041001041041041000000000000001
abbrev ct:=0x40000041041000000041041001040041000000000001
abbrev cu:=0x40000041041000000040041041041041040000000040
abbrev cv:=0x40000000000000000000041040041000040000000040
abbrev cw:=0x1041040001040040040041040000000001001000000
abbrev cx:=0x1040000000040000000040000000000000000000000
abbrev cy:=615911434
abbrev cz:=185131045
abbrev cA:=0x41001041001041001040041001000001040001000
abbrev cB:=0x40001001040000001001041041000001040000000
abbrev cC:=3933135
abbrev cD:=3146508
abbrev cE:=1864128
abbrev cF:=0x20820820
abbrev cG:=0x3fffffffffffffffffffffffffffffffffffff
abbrev cH:=54774205683
abbrev cI:=29127
abbrev cJ:=28998219456
abbrev cK:=28998107163
abbrev cL:=27924104832
abbrev cM:=141474
abbrev cN:=11811160075
abbrev cO:=10885130
abbrev cP:=715653162
abbrev cQ:=3670926
abbrev cR:=2884299
abbrev cS:=2363402
abbrev cT:=0x3ffff
abbrev cU:=0x20820820820
abbrev cV:=582373
abbrev cW:=2152310465
abbrev cX:=143395
abbrev cY:=0x40001000001041041001040000000000
abbrev cZ:=6555225
abbrev da:=45067
abbrev db:=28679
abbrev dc:=11983725
abbrev dd:=10488360
abbrev de:=10117158
abbrev df:=798723
abbrev dg:=187245
abbrev dh:=153957
abbrev di:=62292233914
abbrev dj:=55616679987
abbrev dk:=33294125023
abbrev dl:=29451202560
abbrev dm:=26850201625
abbrev dn:=26850100825
abbrev dp:=26845904922
abbrev dq:=11811160779
abbrev dr:=3728270
abbrev ds:=3408717
abbrev dt:=1835456
abbrev du:=1331520
abbrev dv:=565985
abbrev dw:=2152308737
abbrev dx:=2147484865
abbrev dy:=166440
abbrev dz:=158118
abbrev dA:=15179385
abbrev dB:=12250030
abbrev dC:=0xffffffff
abbrev dD:=0x219a69658e4924924921861
abbrev dE:=0x209a69658e4924924921861
abbrev dF:=24966
abbrev dG:=201327372
abbrev dH:=0x9a69658e4924924921861
abbrev dI:=0x8618e3924924924924862
abbrev dJ:=3461133
abbrev dK:=172074
abbrev dL:=0x249249248618a28a28a2
abbrev dM:=0x248e79249659668628a2
abbrev dN:=E 4094
abbrev dO:=E 4031
abbrev dP:=E 4093
abbrev dQ:=E 4087
abbrev dR:=E 4029
abbrev dS:=E 4079
abbrev dT:=E 3837
abbrev dU:=E 3583
abbrev dV:=E 2047
abbrev dW:=E 3581
abbrev dX:=E 3069
abbrev dY:=E 3965
abbrev dZ:=E 3967
abbrev ea:=E 2045
abbrev eb:=E 3839
abbrev ec:=E 4063
abbrev ed:=E 3071
abbrev ee:=E 4030
abbrev ef:=E 4023
abbrev eg:=E 2031
abbrev eh:=E 3838
abbrev ei:=E 3575
abbrev ej:=E 4015
abbrev ek:=E 3959
abbrev el:=E 3951
abbrev em:=E 3823
abbrev en:=E 3567
abbrev eo:=E 4091
abbrev ep:=E 3831
abbrev er:=[63,4032,bi,aY,aO,aQ,aL,aN]
abbrev es:=[63,4032,bi,aY,aQ,aL,aN]
abbrev et:=[63,4032,bi,aY,aL,aN]
abbrev eu:=[63,4032,bi,aY,aN]
abbrev ev:=[63,4032,bi,aN]
abbrev ew:=[aS,aQ,aL,aT]
abbrev ex:=[aS,aQ,aL,aN]
abbrev ey:=[aS,aL,aT,aN]
abbrev ez:=[63,4032,bi]
abbrev eA:=[63,4032,aO]
lemma d6:a3.all (fun x=>(Nat.land x a6==x)&&(x != 0)&&(x != a6))=true:=by decide +kernel
lemma d8:a3.Nodup:=by decide +kernel
abbrev j8:List (ℕ×ℕ):=[]
abbrev Fj:=[(bc,7)]
abbrev Eh:=[(cM,4)]
abbrev Am:=[(54093,8)]
abbrev Cd:=[(bc,7),(be,8),(br,5),(bE,5),(du,5),(54080,5),(53261,5),(da,5),(29120,5),(db,5),(bF,6),(bt,6),(ce,9)]
abbrev En:=[(cM,5),(ci,5)]
abbrev Er:=[(bF,7),(bt,7),(1597446,5),(786627,5),(dF,5),(ci,5)]
abbrev Ck:=[(bc,7),(be,8),(br,5),(bE,5),(du,5),(54080,5),(53261,5),(da,5),(29120,5),(db,5),(bF,6),(bt,6),(bA,9)]
abbrev Ei:=[(cD,4)]
abbrev Ej:=[(3461952,6),(dJ,6),(ds,6)]
abbrev Ep:=[(1597446,5),(786627,5),(df,4)]
abbrev Cr:=[(bc,7),(be,8),(br,5),(bE,5),(du,5),(54080,5),(53261,5),(da,5),(29120,5),(db,5),(bF,6),(bt,6),(ce,8),(bA,8)]
abbrev Cs:=[(bc,7),(be,8),(br,5),(bE,5),(du,5),(54080,5),(53261,5),(da,5),(29120,5),(db,5),(bF,6),(bt,6)]
abbrev Ek:=[(br,5)]
abbrev El:=[(df,4)]
abbrev Em:=[(ce,8),(br,5),(3461952,6),(3727374,6),(dJ,6),(cQ,6),(ds,6),(bE,5),(cD,5)]
abbrev Bk:=[(bR,4)]
abbrev Cf:=[(ci,5),(cM,5),(bk,7),(dz,7),(dF,5),(cX,4),(455,5),(dh,5)]
abbrev Cm:=[(dz,7),(bk,7),(dF,5),(ci,5),(cX,4),(db,5)]
abbrev Cn:=[(dz,7),(bk,7),(dF,5),(ci,5),(cX,4)]
abbrev Eo:=[(bA,9)]
abbrev Eq:=[(ce,8),(bA,8),(br,5),(3727374,6),(cQ,6),(3461952,6),(dJ,6),(ds,6)]
abbrev Es:=[(bO,7),(dd,5),(bE,5)]
abbrev Et:=[(dg,9),(11717420,8),(bB,8),(10649640,5),(dd,5),(cD,5),(bE,5)]
abbrev Eu:=[(20406075411,7),(cN,5),(br,5)]
abbrev Ev:=[(20401172499,7),(11811205131,7),(6656025,7),(bc,7),(cK,8),(4526097,5)]
abbrev Ew:=[(cI,8),(bz,7),(dz,7),(bk,7),(dF,5),(2470,5),(cM,4)]
abbrev Ag:=[(bR,4)]
abbrev Ah:=[(ca,6)]
abbrev Ai:=[(bO,6)]
abbrev Aj:=[(bc,6),(bN,4),(cR,5)]
abbrev Ch:=[(bU,6),(bD,6),(bz,6),(bc,6),(bO,6),(bk,6),(bB,7),(be,7),(df,4),(dK,4),(dy,4),(cX,4),(bN,4),(be,8)]
abbrev Cq:=[(bU,6),(bD,6),(bz,6),(bc,6),(bO,6),(bk,6),(bB,7),(be,7),(df,4),(dK,4),(dy,4),(cX,4),(bN,4),(bB,8)]
abbrev Cu:=[(bU,6),(bD,6),(bz,6),(bc,6),(bO,6),(bk,6),(bB,7),(be,7),(df,4),(dK,4),(dy,4),(cX,4),(bN,4),(bk,7),(bz,7)]
abbrev Cx:=[(bU,6),(bD,6),(bz,6),(bc,6),(bO,6),(bk,6),(bB,7),(be,7),(df,4),(dK,4),(dy,4),(cX,4),(bN,4),(bU,7),(bD,7)]
abbrev Cy:=[(bU,6),(bD,6),(bz,6),(bc,6),(bO,6),(bk,6),(bB,7),(be,7),(df,4),(dK,4),(dy,4),(cX,4),(bN,4)]
abbrev Ak:=[(54093,8),(bO,7),(cl,8),(15978300,9),(2665,5),(cD,5),(cZ,6),(2860,5),(11717420,8),(dy,4),(dd,5)]
abbrev Al:=[(16244605,12)]
abbrev An:=[(cI,8),(ce,9),(be,8),(du,5),(54080,5),(bt,6)]
abbrev Ao:=[(7722845,11)]
abbrev Ap:=[(cD,5),(910,5),(845,5),(455,5),(dt,4)]
abbrev Aq:=[(24696063447,9),(7604061,9),(cC,9),(32220120990,10)]
abbrev Ar:=[(5506368,4)]
abbrev As:=[(187200,6),(11012736,4),(9177280,4),(10918464,5)]
abbrev At:=[(cP,7),(755159085,8),(654471207,8),(801042432,9)]
abbrev Au:=[(221564941,9)]
abbrev Av:=[(255590415,9)]
abbrev Aw:=[(117469191,8)]
abbrev Ax:=[(218157069,8)]
abbrev Ce:=[(cQ,6),(bc,6),(bF,6),(bt,6),(dr,7),(be,7),(da,4),(910,4),(cE,5),(be,8)]
abbrev Cl:=[(cQ,6),(bc,6),(bF,6),(bt,6),(dr,7),(be,7),(da,4),(910,4),(cE,5),(cD,5),(dF,5)]
abbrev Ct:=[(cQ,6),(bc,6),(bF,6),(bt,6),(dr,7),(be,7),(da,4),(910,4),(cE,5),(bA,9)]
abbrev Cv:=[(cQ,6),(bc,6),(bF,6),(bt,6),(dr,7),(be,7),(da,4),(910,4),(cE,5),(ce,8),(bA,8)]
abbrev Cw:=[(cQ,6),(bc,6),(bF,6),(bt,6),(dr,7),(be,7),(da,4),(910,4),(cE,5)]
abbrev Ay:=[(783999022,9),(732868651,9),(681574440,5),(204472332,5),(201375756,5),(100687878,5),(83906565,5),(cP,6),(688033833,6),(255651855,9)]
abbrev Az:=[(59056029175,11)]
abbrev Ba:=[(11274987,9)]
abbrev Bb:=[(bz,7),(bk,7),(bD,6),(be,7),(bN,4)]
abbrev Bc:=[(dA,10)]
abbrev Bd:=[(bR,5),(cN,5)]
abbrev Be:=[(6656025,6)]
abbrev Bf:=[(bR,5),(cN,5),(28991139867,7),(dm,7)]
abbrev Bg:=[(bv,8),(cl,8),(di,9),(bD,6),(51539610672,5),(2665,5)]
abbrev Bh:=[(bl,10)]
abbrev Bi:=[(bQ,8),(bv,8),(cl,8)]
abbrev Bj:=[(bs,11)]
abbrev Bl:=[(cK,7),(bQ,7),(dq,5),(cZ,5)]
abbrev Bm:=[(dh,5)]
abbrev Bn:=[(426086400,4),(20724842496,4),(cn,4)]
abbrev Cg:=[(bQ,7),(bu,7),(bv,7),(cl,7),(be,7),(cm,8),(cR,5),(dn,6),(cJ,7),(cL,4),(cZ,5),(bu,8)]
abbrev Co:=[(bQ,7),(bu,7),(bv,7),(cl,7),(be,7),(cm,8),(cR,5),(dn,6),(cJ,7),(cL,4),(cZ,5),(cl,8)]
abbrev Cp:=[(bQ,7),(bu,7),(bv,7),(cl,7),(be,7),(cm,8),(cR,5),(dn,6),(cJ,7),(cL,4),(cZ,5)]
abbrev Bo:=[(cH,9),(46171077355,9),(dA,9),(bs,10),(51539610672,5),(bD,6),(bz,6),(bO,6),(be,7),(cJ,7),(cL,4),(cm,8),(bu,7)]
abbrev Bp:=[(87381,8)]
abbrev Bq:=[(54093,8)]
abbrev Br:=[(cC,9)]
abbrev Bs:=[(cI,8)]
abbrev Bt:=[(54093,8)]
abbrev Bu:=[(24702092759,9),(bS,9),(7722845,9),(bs,10),(5368729920,5),(bu,7),(be,7),(bt,6)]
abbrev Bv:=[(51254587439,11),(1039650877,11),(59070447095,12),(bp,12),(bq,12),(cH,9),(25087967255,9),(15978300,9),(dB,9),(bl,9),(805309488,4),(671091240,4),(570427554,4),(335545620,4),(dG,4),(83906880,4),(38168166435,6),(255651855,9),(58888249398,9),(25082032151,9),(dj,9),(cn,4),(bt,6),(bk,6),(bz,6),(be,7),(bu,7),(20724842496,4),(dl,7),(bO,6)]
abbrev Bw:=[(183084,7),(dz,7),(bF,7),(bt,7),(bO,7),(bU,7),(bc,7),(bD,7),(bk,7)]
abbrev Bx:=[(dg,8),(10649640,5),(dd,5)]
abbrev By:=[(bU,7),(bD,7),(bP,8),(dc,9),(180268,5),(bz,6),(bk,6),(de,6)]
abbrev Bz:=[(aW,10)]
abbrev Ca:=[(dg,9)]
abbrev Cb:=[(aW,10)]
abbrev Cc:=[(dB,9),(bl,9),(aW,9),(de,6),(bz,6),(bF,6),(bt,6),(bO,6),(bk,6),(bB,7),(cE,5),(dh,5),(3728256,4),(bN,4),(aW,10)]
abbrev Ci:=[(dB,9),(bl,9),(aW,9),(de,6),(bz,6),(bF,6),(bt,6),(bO,6),(bk,6),(bB,7),(cE,5),(dh,5),(3728256,4),(bN,4),(bA,9)]
abbrev Cj:=[(dB,9),(bl,9),(aW,9),(de,6),(bz,6),(bF,6),(bt,6),(bO,6),(bk,6),(bB,7),(cE,5),(dh,5),(3728256,4),(bN,4)]
lemma X:(((((((((((Z 8653 bc bc dO dN)&&(Z 13 br bE dO dN))&&((Z 8641 bE br dO dN)&&(Z 10141 du br dO dN)))&&((Z 8653 db ci dO dN)&&(Z 915866 54080 db dO dO)))&&((Z 881280 53261 db dO dO)&&(Z 744541 da cM dO dN)))&&(((((Z 8642 29120 db dO dO)&&(Z 48911 cM 910 a3 a3))&&((Z 2952 de bk a3 a3)&&(Z 7200 bF de a3 a3)))&&((Z 60 bz bk a3 a3)&&(Z 388800 bt bz a3 a3)))&&((Z 17280 54093 cI dR dR)&&(dR.all (fun a=>dO.contains a)))))&&(((((Z 737352 bF bk dN dN)&&(Z 734460 bt bk dN dN))&&((Z 2952 1597446 ci dN dN)&&(Z 60 786627 ci dN dN)))&&((Z 2892 dF ci dN dN)&&(ee.all (fun a=>dO.contains a))))&&((ee.all (fun a=>dN.contains a))&&(Z 259877 cD bR a3 a3))))&&(((((Z 2892 dJ ds dQ dQ)&&(Z 43250 3461952 dJ dQ dQ))&&((Z 194679 1597446 db dQ dO)&&(Z 1506 786627 ci dQ dN)))&&((Z 10081 df 910 a3 a3)&&(ef.all (fun a=>dO.contains a))))&&((ef.all (fun a=>dQ.contains a))&&(dO.all (fun a=>a==aY||ef.contains a)))))&&(((((((([63,4032,aY].all (aY::[63,4032]).contains)&&(dO.all (fun a=>a==63||ee.contains a)))&&(([63,4032].all (63::[4032]).contains)&&(dO.all (fun a=>a==4032||dR.contains a))))&&(([4032].all (4032::[]).contains)&&(Z 2892 aW aW eb dO)))&&((ep.all (fun a=>eb.contains a))&&(Z 1446 br br dQ dN)))&&(((((Z 10098 3727374 cR dQ dN)&&(Z 2892 cQ bc a3 a3))&&((Z 11527 bE br dU dN)&&(Z 1531 cD br dU dN)))&&((ei.all (fun a=>dQ.contains a))&&(ei.all (fun a=>dU.contains a))))&&((Z 2892 dz bk dN dN)&&(Z 875536 cX 910 a3 a3))))&&(((((Z 3204 455 db eb dO)&&(Z 864000 dq ca a3 a3))&&((Z 354422 dh dq a3 a3)&&(eh.all (fun a=>dN.contains a))))&&((eh.all (fun a=>eb.contains a))&&(dN.all (fun a=>a==aO||ee.contains a))))&&(([aO,aQ].all (aO::[aQ]).contains)&&(dN.all (fun a=>a==aQ||eh.contains a)))))&&((((([aQ].all (aQ::[]).contains)&&(Z 692643 bA bP dZ dN))&&((ek.all (fun a=>dZ.contains a))&&(dQ.all (fun a=>a==aS||ek.contains a))))&&(([aO,aS,aQ,aL].all (aS::[aO,aQ,aL]).contains)&&(dQ.all (fun a=>a==aO||ef.contains a))))&&(([aO,aQ,aL].all (aO::[aQ,aL]).contains)&&(dQ.all (fun a=>a==aL||ei.contains a))))))&&(((((((([aQ,aL].all (aL::[aQ]).contains)&&(dQ.all (fun a=>a==aQ||ep.contains a)))&&((Z 1200 bS aW ec dQ)&&(d5 bS 9 13 (E 3935))))&&(((E 3935).all (fun a=>ec.contains a))&&(d5 bS 9 13 (E 3551))))&&(((E 3551).all (fun a=>ec.contains a))&&(d5 bS 9 13 (E 3999))))&&((((((E 3999).all (fun a=>ec.contains a))&&(d5 bS 9 13 (E 3807)))&&(((E 3807).all (fun a=>ec.contains a))&&(Z 1965 220533 bA ed dN)))&&((Z 172800 dg 220533 dU ed)&&(Z 694023 bz bk dZ dN)))&&((Z 191160 bO bz dU dZ)&&(Z 2731 dd br dU dN))))&&(((((Z 11532 11717420 bB dU dU)&&(Z 12811 10649640 br dU dN))&&((Z 174000 56908537205 dc ed dU)&&(d5 56908537205 9 13 (E 3039))))&&(((E 3039).all (fun a=>ed.contains a))&&(Z 174000 20401172499 bc dN dN)))&&((Z 1200 11811205131 bc dN dN)&&(Z 112320 6656025 bc dN dN))))&&(((((Z 174060 20406075411 bc dN dN)&&(Z 1200 cN br dN dN))&&((Z 545832 4526097 cM dN dN)&&(Z 865199 di bZ dV dN)))&&((d5 di 9 13 (E 2015))&&((E 2015).all (fun a=>dV.contains a))))&&((d5 bS 9 13 ec)&&(Z 1444 cI cI dY dR)))))&&((((((((Z 747315 dz bk dZ dN)&&(Z 737223 bk bk dZ dN))&&((Z 10094 dF ci dP dN)&&(Z 737345 910 cM eb dN)))&&((Z 354242 2470 910 dZ eb)&&(dY.all (fun a=>dZ.contains a))))&&((dY.all (fun a=>dP.contains a))&&(d5 10385895 10 13 (E 3949))))&&((((((E 3949).all (fun a=>dY.contains a))&&(Z 198720 87381 cI dX dY))&&((Z 172800 54093 87381 dW dX)&&(Z 259200 bv bu dW dX)))&&((Z 26400 cl bv dW dW)&&(Z 655320 cP bc a3 a3)))&&((Z 900 bU cP a3 a3)&&(Z 655212 bD bc a3 a3))))&&(((((Z 60480 bO bk a3 a3)&&(Z 699902 cR dh a3 a3))&&((Z 648012 dK 910 a3 a3)&&(Z 48455 dy 910 a3 a3)))&&((Z 113279 cP bc dV dN)&&(Z 900 bU cP dV dV)))&&((Z 959 bD bc dV dN)&&(a3.all (fun a=>a==aN||dV.contains a)))))&&((((([aO,aS,aL,aN].all (aN::[aO,aS,aL]).contains)&&(a3.all (fun a=>a==aS||dZ.contains a)))&&(([aO,aS,aL].all (aS::[aO,aL]).contains)&&(a3.all (fun a=>a==aL||dU.contains a))))&&(([aO,aL].all (aL::[aO]).contains)&&(a3.all (fun a=>a==aO||dO.contains a))))&&(([aO].all (aO::[]).contains)&&(Z 1200 46171077355 bl a3 a3)))))=true:=by decide +kernel
lemma a4:(((((((((((Z 26400 dA 46171077355 a3 a3)&&(Z 2892 15978300 dA a3 a3))&&((Z 2371 2665 ci dU dN)&&(Z 64814 cD bE dP dN)))&&((Z 896166 cZ ca dW dX)&&(Z 305808 2860 5505045 dU ed)))&&((dW.all (fun a=>dU.contains a))&&(dW.all (fun a=>dP.contains a))))&&(((((d5 65514495869 12 13 (E 3565))&&((E 3565).all (fun a=>dW.contains a)))&&((Z 25920 7722845 aW dR dR)&&(d5 31146235741 11 13 (E 4013))))&&(((E 4013).all (fun a=>dR.contains a))&&(Z 77 845 ci eb dN)))&&((dT.all (fun a=>dP.contains a))&&(dT.all (fun a=>eb.contains a)))))&&(((((Z 174000 24696063447 cC dT dT)&&(Z 25920 7604061 cC dT dT))&&((Z 864977 32220120990 bZ eb dN)&&(d5 dk 11 13 (E 3821))))&&(((E 3821).all (fun a=>dT.contains a))&&(Z 25920 14114165 10385895 dX dY)))&&((d5 14114165 10 13 (E 3053))&&((E 3053).all (fun a=>dX.contains a)))))&&(((((Z 129600 63366237947 dk ea dT)&&(d5 63366237947 11 13 (E 2029)))&&(((E 2029).all (fun a=>ea.contains a))&&(Z 2643 bP bA dV dQ)))&&((Z 276 654471207 bP dV dV)&&(Z 17280 755159085 654471207 dV dV)))&&((Z 306720 11012736 dt ea dT)&&(Z 475200 9177280 dt ea dT))))&&((((((((Z 25920 5506368 dt dT dT)&&(Z 303060 10918464 22554084672 ea dT))&&((Z 36 801042432 12516288 eg ea)&&(eg.all (fun a=>dV.contains a))))&&((Z 4360 221564941 ce en dR)&&(Z 156 255590415 cC em dT)))&&((Z 1720 117469191 cI el dR)&&(Z 17556 218157069 cI ej dR)))&&(((((Z 36 732868651 bl a3 a3)&&(Z 3000 783999022 732868651 a3 a3))&&((Z 928928 681574440 bE dS dN)&&(Z 64928 204472332 bE dS dN)))&&((Z 8924 83906565 ci dS dN)&&(Z 203044 201375756 83906565 dS dS)))&&((Z 27364 100687878 83906565 dS dS)&&(Z 60756 688033833 bk a3 a3))))&&(((((Z 2892 dr be a3 a3)&&(Z 2892 da 910 a3 a3))&&((Z 692643 cE dh a3 a3)&&(a3.all (fun a=>a==aY||dQ.contains a))))&&(([63,4032,aY,aO].all (aY::eA).contains)&&(a3.all (fun a=>a==63||dN.contains a))))&&((eA.all (63::[4032,aO]).contains)&&(a3.all (fun a=>a==4032||dP.contains a)))))&&((((([4032,aO].all (4032::[aO]).contains)&&(Z 36 255651855 aW a3 a3))&&((dS.all (fun a=>a==aO||ej.contains a))&&([aO,aS,aQ,aL,aN].all (aO::ex).contains)))&&((dS.all (fun a=>a==aS||el.contains a))&&(ex.all (aS::[aQ,aL,aN]).contains)))&&((dS.all (fun a=>a==aQ||em.contains a))&&([aQ,aL,aN].all (aQ::[aL,aN]).contains)))))&&((((((((dS.all (fun a=>a==aL||en.contains a))&&([aL,aN].all (aL::[aN]).contains))&&((dS.all (fun a=>a==aN||eg.contains a))&&([aN].all (aN::[]).contains)))&&((Z 480 51254587439 bn dS dS)&&(Z 25920 1039650877 bn dS dS)))&&((Z 36 bg bn dP dS)&&(Z 173280 59056029175 bg dP dP)))&&(((((Z 648000 11274987 cC ea dT)&&(Z 112320 dA bl dX dY))&&((Z 175450 bR br ec dN)&&(Z 2650 cN br ec dN)))&&((Z 112320 6656025 bc a3 a3)&&(Z 865199 di bZ dU ec)))&&((Z 839352 51539610672 204472332 dP dS)&&(Z 174060 bQ be dO dO))))&&(((((Z 1200 bv be dO dO)&&(Z 26400 cl bv dO dO))&&((Z 173316 dj bl a3 a3)&&(Z 96 cH dj a3 a3)))&&((Z 174060 bQ be a3 a3)&&(Z 360 bu bQ a3 a3)))&&((Z 1200 bv be a3 a3)&&(Z 26400 cl bv a3 a3))))&&(((((Z 864973 cK dm a3 a3)&&(Z 26580 cZ dq a3 a3))&&((Z 778862 dn 9853285 dP dN)&&(Z 200820 426086400 cn a3 a3)))&&((Z 4320 20724842496 cn a3 a3)&&(Z 36 cJ dl dP dS)))&&((Z 221580 cL bN a3 a3)&&(dX.all (fun a=>dP.contains a))))))&&((((((((dP.all (fun a=>a==aL||dW.contains a))&&([aL,aT].all (aL::[aT]).contains))&&((dP.all (fun a=>a==aT||dX.contains a))&&([aT].all (aT::[]).contains)))&&((dP.all (fun a=>a==aO||dR.contains a))&&([aO,aS,aL,aT,aN].all (aO::ey).contains)))&&((dP.all (fun a=>a==aS||dY.contains a))&&(ey.all (aS::[aL,aT,aN]).contains)))&&((((([aL,aT,aN].all (aL::[aT,aN]).contains)&&([aT,aN].all (aT::[aN]).contains))&&((dP.all (fun a=>a==aN||ea.contains a))&&(Z 388800 24702092759 cH a3 a3)))&&((Z 1200 bS aW a3 a3)&&(Z 25920 7722845 aW a3 a3)))&&((Z 44402 5368729920 bE dP dN)&&([aO,aS,aQ,aL,aT].all (aO::ew).contains))))&&(((((ew.all (aS::[aQ,aL,aT]).contains)&&(dP.all (fun a=>a==aQ||dT.contains a)))&&(([aQ,aL,aT].all (aQ::[aL,aT]).contains)&&(Z 388836 25087967255 cH a3 a3)))&&((Z 2892 dB bl a3 a3)&&(Z 176867 805309488 910 a3 a3)))&&((Z 172817 83906880 910 a3 a3)&&(Z 203044 dG 83906880 a3 a3))))&&(((((Z 138240 671091240 dG a3 a3)&&(Z 483840 570427554 dG a3 a3))&&((Z 5764 335545620 83906880 a3 a3)&&(Z 475776 38168166435 bt a3 a3)))&&((Z 46200 58888249398 dj a3 a3)&&(Z 173316 25082032151 aW a3 a3)))&&(((E 4077).all (fun a=>dS.contains a))&&((E 4077).all (fun a=>dP.contains a))))))=true:=by decide +kernel
lemma c5:((((((((((d5 cI 7 13 dY)&&(d5 54093 7 13 dW))&&(d5 cI 7 13 dR))&&(d5 cC 8 13 dT))&&((((d5 87381 7 13 dX)&&(d5 11274987 8 13 ea))&&(d5 bg 10 13 dP))&&((d5 bA 8 13 ek)&&(d5 aW 9 13 ei))))&&((((d5 aW 9 13 ef)&&(d5 aW 9 13 ep))&&(ep.all (fun a=>dQ.contains a)))&&((Z 25920 5592405 bA ed dZ)&&(d5 5592405 8 13 (E 3063)))))&&(((((E 3063).all (fun a=>ed.contains a))&&(Z 3036 bg bn eo dS))&&(Z 20172 183084 bk dN dN))&&((Z 60480 bO bk dN dN)&&(Z 655200 bU bc dN dN))))&&(((((((Z 655212 bD bc dN dN)&&(Z 17280 dg bP dV dV))&&(Z 9599 10649640 br dV dN))&&((Z 959 dd br dV dN)&&(Z 9923 180268 ci dV dN)))&&((((Z 2892 3728256 bN a3 a3)&&([63,4032,bi,aY,aO,aS,aQ,aL,aN].all (aS::er).contains))&&(er.all (aO::es).contains))&&((a3.all (fun a=>a==aQ||eb.contains a))&&(es.all (aQ::et).contains))))&&((((et.all (aL::eu).contains)&&(eu.all (aY::ev).contains))&&(ev.all (aN::ez).contains))&&((ez.all (63::[4032,bi]).contains)&&([4032,bi].all (4032::[bi]).contains))))&&((((a3.all (fun a=>a==bi||eo.contains a))&&([bi].all (bi::[]).contains))&&(d5 bg 10 13 (E 2039)))&&((d5 aW 9 13 dQ)&&(d5 bA 8 13 (E 3963))))))&&((((((((E 3963).all (fun a=>dZ.contains a))&&(d5 dg 8 13 (E 3579)))&&((E 3579).all (fun a=>dU.contains a)))&&(d5 aW 9 13 (E 4027)))&&(((((E 4027).all (fun a=>dO.contains a))&&(d5 aW 9 13 (E 3835)))&&((E 3835).all (fun a=>eb.contains a)))&&((d5 220533 8 13 (E 3067))&&((E 3067).all (fun a=>ed.contains a)))))&&((((d5 bg 10 13 (E 2043))&&((E 2043).all (fun a=>eo.contains a)))&&(d5 bg 10 13 eo))&&((d5 bP 8 13 (E 3966))&&((E 3966).all (fun a=>dN.contains a)))))&&((((d5 dg 8 13 (E 3582))&&((E 3582).all (fun a=>dU.contains a)))&&(d5 bP 8 13 ee))&&((d5 bP 8 13 eh)&&(d5 220533 8 13 (E 3070))))))&&((((((((E 3070).all (fun a=>ed.contains a))&&(d5 bP 8 13 (E 2046)))&&((E 2046).all (fun a=>dN.contains a)))&&((d5 bP 8 13 dN)&&(d5 117469191 7 13 el)))&&((((d5 221564941 8 13 en)&&(d5 218157069 7 13 ej))&&(d5 255590415 8 13 em))&&((d5 1039650877 10 13 (E 3055))&&((E 3055).all (fun a=>dS.contains a)))))&&((((d5 bn 10 13 eg)&&(eg.all (fun a=>dS.contains a)))&&(d5 bn 10 13 dS))&&((d5 bA 8 13 dZ)&&(d5 dg 8 13 dU))))&&((((d5 aW 9 13 dO)&&(d5 aW 9 13 eb))&&(d5 220533 8 13 ed))&&((d5 bg 10 13 dV)&&(d5 bg 10 13 (E 4095))))))=true:=by decide +kernel
lemma i5:((((((((d4 bc cS 565249 bG 0 0 6 j8)&&(d4 be cS 565953 aZ 32 32 7 Fj))&&((d4 bE 2363400 32769 255 0 0 4 j8)&&(d4 br 2359306 524289 255 0 0 4 j8)))&&((d4 ci 4098 8385 255 0 0 4 j8)&&(d4 cM 133122 8352 511 0 0 4 j8)))&&((d4 910 266 644 511 0 0 3 j8)&&(d4 bk 137218 8417 bG 32 33 5 Eh)))&&(((((d4 cI 4354 24773 cT 0 0 7 j8)&&(d4 ce 3412232 49733 cp 32 32 8 Am))&&((d4 bk 137218 8417 bG 2080 2145 6 En)&&(d4 bA 1315074 549061 aZ bx 0x8e38e3861 8 Er)))&&((d4 bR co 2147483649 255 0 0 3 j8)&&(d4 ds 3408136 581 bG 32 33 5 Ei)))&&((d4 ce 3412232 49733 cp bI 0x21861 7 Ej)&&(d4 bA 1315074 549061 aZ bI 0x238a2 7 Ep))))&&(((((d4 cR 2359306 524993 bG 32 32 5 Ek)&&(d4 bc cS 565249 bG 32 33 5 El))&&((d4 ca co dx bG 32 32 4 Bk)&&(d4 bB 10885128 33377 aZ bI 0x228a0 7 Es)))&&((d4 dc 11933960 49765 aU cU 0x24924921860 9 Et)&&(d4 cK dp 2152202241 dC bI 0x228a0 7 Eu)))&&((d4 bZ bJ dw aU bx 0x9218a28a2 9 Ev)&&(d4 10385895 9836802 549093 bf cU 0x269658e38e2 10 Ew))))&&(((((d4 ca co dx bG 32 33 5 Ag)&&(d4 bu 18253615122 2147558593 aZ 32 33 7 Ah))&&((d4 bB 10885128 33377 aZ 32 32 6 Ai)&&(d4 bN 2363392 565952 cT 0 0 3 j8)))&&((d4 be cS 565953 aZ bI 0x218a0 6 Aj)&&(d4 5505045 1310736 4194309 511 0 0 4 j8)))&&((d4 16244605 11933976 4310629 aR bo 0x269e39a59a68a3923 11 Ak)&&(d4 65514495869 65510185240 4310629 cG 32 32 12 Al))))=true:=by decide +kernel
lemma n1:(((((((d4 31146235741 31141925144 4310597 aX 32 32 11 Ao)&&(d4 dt 1310976 524480 511 0 0 3 j8))&&(d4 cC 3408138 524997 cp cF 0x248e38e3 8 Ap))&&(d4 dk 31141921050 2152203973 aX cc 0x8628a2 11 Aq))&&((((d4 187200 137472 49728 65535 0 0 5 j8)&&(d4 22554084672 22549889280 4195392 cT 32 32 4 Ar))&&(d4 12516288 11933952 582336 0xffffffffffffff cc 0x8e4922 8 As))&&(d4 59070447095 56918153490 2152293605 aP 32 32 11 Az)))&&((((d4 28991139867 26843549722 2147590145 aZ 2080 2145 6 Bd)&&(d4 dm 26845909016 4292609 dC 32 32 6 Be))&&(d4 bZ bJ dw aU cc 0x8618e3 8 Bf))&&(d4 cm dp 2152203969 bf cc 0x8a2820 7 Bl)))&&((((d4 9853285 9836800 16485 aZ 32 32 5 Bm)&&(d4 cn 25771900928 2588409856 cT 0 0 3 j8))&&(d4 dl 26845908992 2605293568 0xfffffffffffffff bI 0x228a2 6 Bn))&&(d4 dc 11933960 49765 aU bI 0x238e0 8 Bx)))=true:=by decide +kernel
lemma e4:(((((u8 aW bM cd aU)&&(u8 bP 137474 24805 aZ))&&((u8 bl cO dv bf)&&(u8 bn cy cz aR)))&&((u8 bp bX ch aP)&&(u8 bs bJ cW aX)))&&((u8 bq bY cg aP)&&((u8 a6 bW cf aM)&&(u8 bg cj cV aR))))=true:=by decide +kernel
lemma e5:((((((((e1 aW bj bV 9 Cd)&&((e1 aW bj bV 9 Ck)&&(e1 aW bh dI 9 Cr)))&&((e1 aW bw 0x8e3924924924924862 9 Cs)&&((e1 aW bK 0x249238e38e3921 9 Em)&&(e1 bP bC 0x8e39238618e3 8 Cf))))&&((e1 bP bx 0x8e48e3861 8 Cm)&&((e1 bP cF 0x248e3861 8 Cn)&&(e1 aW 32 32 9 Eo))))&&((((e1 aW bC 0x8e38e38e4861 9 Eq)&&(e1 bl bh bT 8 Ch))&&(e1 bl bh bT 8 Cq))&&(e1 bl bd bL 8 Cu)))&&(((((e1 bl bd bL 8 Cx)&&((e1 bl bj dL 8 Cy)&&(e1 aW bx 0x925962862 10 An)))&&((e1 bn cc 0x8628a3 10 At)&&((e1 bn 32 33 10 Au)&&(e1 bn 32 33 10 Av))))&&((e1 bn 32 34 10 Aw)&&((e1 bn 32 34 10 Ax)&&(e1 aW bH 0x8239248618a28a2 8 Ce))))&&((((e1 aW bo 0x238e39248618a28a2 8 Cl)&&(e1 aW bH 0x7e39248618a28a2 8 Ct))&&(e1 aW bo 0x208239248618a28a2 8 Cv))&&(e1 aW bK 0x239248618a28a2 8 Cw))))&&(((((e1 bn bH 0x864925965965861 10 Ay)&&((e1 bp 32 34 11 Ba)&&(e1 bl cF 0x258a38a2 9 Bb)))&&((e1 bp 32 33 11 Bc)&&((e1 bp bx 0x9a69628e3 11 Bg)&&(e1 bp 32 33 11 Bh))))&&((e1 bs bI 0x228a2 10 Bi)&&((e1 bp 32 32 11 Bj)&&(e1 bs bw cb 9 Cg))))&&((((e1 bs bw cb 9 Co)&&(e1 bs bo 0x249628e48628a28a2 9 Cp))&&(e1 bp bj dM 11 Bo))&&(e1 bq 32 35 11 Bp))))&&(((((e1 bq 32 35 11 Bq)&&((e1 bq 32 34 11 Br)&&(e1 bq 32 35 11 Bs)))&&((((e1 bq 32 35 11 Bt)&&(e1 bq bC 0x9649268628a2 11 Bu))&&(e1 a6 aV cq 13 Bv))&&(e1 bg bK 0x238e38e38e38e3 10 Bw)))&&((e1 bg bC 0x9249258628e3 10 By)&&((e1 bg 32 32 10 Bz)&&(e1 bg 32 33 10 Ca))))&&((((e1 bg 32 32 10 Cb)&&(e1 bg bd dE 10 Cc))&&(e1 bg bd dD 10 Ci))&&(e1 bg bh dH 10 Cj))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n2:(((((((b5 bc cS 565249 bG 0 0 6 [] j8 dN)&&(b5 be cS 565953 aZ 32 32 7 [] Fj dO))&&(b5 bE 2363400 32769 255 0 0 4 [] j8 dN))&&(b5 br 2359306 524289 255 0 0 4 [] j8 dN))&&((((b5 ci 4098 8385 255 0 0 4 [] j8 dN)&&(b5 cM 133122 8352 511 0 0 4 [] j8 dN))&&(b5 910 266 644 511 0 0 3 [] j8 a3))&&(b5 bk 137218 8417 bG 32 33 5 [] Eh a3)))&&((((b5 cI 4354 24773 cT 0 0 7 [] j8 dR)&&(b5 ce 3412232 49733 cp 32 32 8 [] Am dR))&&(b5 aW bM cd aU bj bV 9 [] Cd dR))&&(b5 bk 137218 8417 bG 2080 2145 6 [] En dN)))&&((((b5 bA 1315074 549061 aZ bx 0x8e38e3861 8 [] Er dN)&&(b5 aW bM cd aU bj bV 9 [4032] Ck ee))&&(b5 bR co 2147483649 255 0 0 3 [] j8 a3))&&(b5 ds 3408136 581 bG 32 33 5 [] Ei dQ)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n3:(((((((b5 ce 3412232 49733 cp bI 0x21861 7 [] Ej dQ)&&(b5 bA 1315074 549061 aZ bI 0x238a2 7 [] Ep dQ))&&(b5 aW bM cd aU bh dI 9 [63,4032] Cr ef))&&(b5 cR 2359306 524993 bG 32 32 5 [] Ek dN))&&((((b5 bc cS 565249 bG 32 33 5 [] El a3)&&(b5 ca co dx bG 32 32 4 [] Bk a3))&&(b5 bP 137474 24805 aZ bC 0x8e39238618e3 8 [] Cf eh))&&(b5 bP 137474 24805 aZ bx 0x8e48e3861 8 [aQ] Cm ee)))&&((((b5 aW bM cd aU 32 32 9 [aO,aQ,aL] Eo ek)&&(b5 bB 10885128 33377 aZ bI 0x228a0 7 [] Es dU))&&(b5 dc 11933960 49765 aU cU 0x24924921860 9 [] Et dU))&&(b5 cK dp 2152202241 dC bI 0x228a0 7 [] Eu dN)))&&((((b5 bZ bJ dw aU bx 0x9218a28a2 9 [] Ev dN)&&(b5 ca co dx bG 32 33 5 [] Ag dX))&&(b5 bu 18253615122 2147558593 aZ 32 33 7 [] Ah dX))&&(b5 bB 10885128 33377 aZ 32 32 6 [] Ai a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n4:(((((((b5 bN 2363392 565952 cT 0 0 3 [] j8 a3)&&(b5 be cS 565953 aZ bI 0x218a0 6 [] Aj a3))&&(b5 bl cO dv bf bh bT 8 [] Ch dO))&&(b5 bl cO dv bf bh bT 8 [aO] Cq dU))&&((((b5 bl cO dv bf bd bL 8 [aO,aL] Cu dZ)&&(b5 bl cO dv bf bd bL 8 [aO,aS,aL] Cx dV))&&(b5 bl cO dv bf bj dL 8 [aO,aS,aL,aN] Cy a3))&&(b5 5505045 1310736 4194309 511 0 0 4 [] j8 ed)))&&((((b5 65514495869 65510185240 4310629 cG 32 32 12 [] Al dW)&&(b5 31146235741 31141925144 4310597 aX 32 32 11 [] Ao dR))&&(b5 dt 1310976 524480 511 0 0 3 [] j8 dT))&&(b5 cC 3408138 524997 cp cF 0x248e38e3 8 [] Ap dT)))&&((((b5 dk 31141921050 2152203973 aX cc 0x8628a2 11 [] Aq dT)&&(b5 187200 137472 49728 65535 0 0 5 [] j8 ea))&&(b5 22554084672 22549889280 4195392 cT 32 32 4 [] Ar dT))&&(b5 12516288 11933952 582336 0xffffffffffffff cc 0x8e4922 8 [] As ea)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n5:(((((((b5 bn cy cz aR cc 0x8628a3 10 [] At eg)&&(b5 bn cy cz aR 32 33 10 [aN] Au en))&&(b5 bn cy cz aR 32 33 10 [aL,aN] Av em))&&(b5 bn cy cz aR 32 34 10 [aQ,aL,aN] Aw el))&&((((b5 bn cy cz aR 32 34 10 ex Ax ej)&&(b5 aW bM cd aU bH 0x8239248618a28a2 8 [] Ce dO))&&(b5 aW bM cd aU bo 0x238e39248618a28a2 8 [aO] Cl dP))&&(b5 aW bM cd aU bH 0x7e39248618a28a2 8 [4032,aO] Ct dN)))&&((((b5 aW bM cd aU bo 0x208239248618a28a2 8 eA Cv dQ)&&(b5 aW bM cd aU bK 0x239248618a28a2 8 [63,4032,aY,aO] Cw a3))&&(b5 59070447095 56918153490 2152293605 aP 32 32 11 [] Az dP))&&(b5 bp bX ch aP 32 34 11 [] Ba ea)))&&((((b5 bp bX ch aP 32 33 11 [aN] Bc dX)&&(b5 28991139867 26843549722 2147590145 aZ 2080 2145 6 [] Bd ec))&&(b5 dm 26845909016 4292609 dC 32 32 6 [] Be a3))&&(b5 bZ bJ dw aU cc 0x8618e3 8 [] Bf ec)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma n6:(((((((b5 bp bX ch aP 32 33 11 [aL,aT,aN] Bh dY)&&(b5 bs bJ cW aX bI 0x228a2 10 [] Bi dR))&&(b5 bp bX ch aP 32 32 11 ey Bj dR))&&(b5 cm dp 2152203969 bf cc 0x8a2820 7 [] Bl a3))&&((((b5 9853285 9836800 16485 aZ 32 32 5 [] Bm dN)&&(b5 cn 25771900928 2588409856 cT 0 0 3 [] j8 a3))&&(b5 dl 26845908992 2605293568 0xfffffffffffffff bI 0x228a2 6 [] Bn dS))&&(b5 bs bJ cW aX bw cb 9 [] Cg dX)))&&((((b5 bs bJ cW aX bw cb 9 [aT] Co dW)&&(b5 bq bY cg aP 32 35 11 [] Bp dX))&&(b5 bq bY cg aP 32 35 11 [aT] Bq dW))&&(b5 bq bY cg aP 32 34 11 [aL,aT] Br dT)))&&((((b5 bq bY cg aP 32 35 11 [aQ,aL,aT] Bs dY)&&(b5 bq bY cg aP 32 35 11 ew Bt dR))&&(b5 bg cj cV aR bK 0x238e38e38e38e3 10 [4032,bi] Bw dN))&&(b5 dc 11933960 49765 aU bI 0x238e0 8 [] Bx dV)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma G5:((((b5 bg cj cV aR 32 32 10 ev Bz dQ)&&(b5 bg cj cV aR 32 33 10 eu Ca dU))&&(b5 bg cj cV aR 32 32 10 et Cb eb))&&((b5 bg cj cV aR bd dE 10 es Cc dO)&&(b5 bg cj cV aR bd dD 10 er Ci dZ)))=true:=by decide +kernel
def s0:=g5 dN (O (H (H i5))) b4 (H (H n2))
abbrev fe:=H (H X)
def s1:=b3 (O (H fe)) s0
def f7:=g5 dO (N (H (H i5))) (F s1 b4) (I (H n2))
def H4:=g5 dN (O (I (H i5))) b4 (J (H n2))
def M7:=b3 (N (H fe)) H4
def p8:=g5 dN (N (I (H i5))) b4 (G (H n2))
def M8:=b3 (O (I fe)) p8
def H5:=b3 (N (I fe)) p8
def p3:=g5 dN (O (J (H i5))) b4 (H (I n2))
def v4:=b3 (O (J fe)) p3
def G8:=b3 (N (J fe)) v4
def L4:=b3 (O (G fe)) v4
def G9:=g5 dN (N (J (H i5))) b4 (I (I n2))
def L5:=b3 (N (G fe)) G9
abbrev fp:=I (H X)
def L6:=b3 (O (H fp)) v4
def q5:=t9 (O (G (H i5))) b4 (J (I n2))
def Ex:=d9 (N (H fp)) q5
def p7:=t9 (N (G (H i5))) (F Ex b4) (G (I n2))
def H0:=d9 (O (I fp)) p7
def t4:=d9 (N (I fp)) H0
def t5:=d9 (O (J fp)) p7
def n7:=d9 (N (J fp)) t5
def D4:=g5 dR (O (H (I i5))) b4 (H (J n2))
def Di:=b3 (O (G fp)) D4
def R9:=g5 dR (N (H (I i5))) (F Di b4) (I (J n2))
abbrev eB:=N (G (I (H X)))
abbrev eH:=O (H e4)
def Rt:=e8 dR [] (e6 eH (O (H (H e5)))) (F (a9 eB s1) (F (a9 eB f7) (F (a9 eB M7) (F (a9 eB M8) (F (a9 eB H5) (F (a9 eB G8) (F (a9 eB L4) (F (a9 eB L5) (F (a9 eB L6) (F (a9 eB v4) (F (U 4029 t4) (F (U 4029 n7) (F R9 b4))))))))))))) (J (J n2))
def t6:=g5 dN (O (I (I i5))) (F G9 (F p3 b4)) (G (J n2))
abbrev eC:=J (H X)
def Fa:=b3 (O (H eC)) t6
def Fb:=b3 (N (H eC)) t6
def Tz:=b3 (O (I eC)) p3
def Ua:=b3 (N (I eC)) p3
def M2:=b3 (O (J eC)) p3
def T6:=g5 dN (N (I (I i5))) (F Fa (F Fb (F Tz (F Ua (F M2 (F p3 b4)))))) (H (G n2))
abbrev eN:=N (J eC)
abbrev fq:=O (G eC)
def Sk:=e8 ee [4032] (e6 eH (O (N (H (H e5))))) (F (a9 eN s1) (F (a9 eN f7) (F (a9 eN M7) (F (a9 eN M8) (F (a9 eN H5) (F (a9 eN G8) (F (a9 eN L4) (F (a9 eN L5) (F (a9 eN L6) (F (a9 eN v4) (F (U 4030 t4) (F (U 4030 n7) (F (a9 fq T6) b4))))))))))))) (I (G n2))
def T4:=t9 (O (J (I i5))) b4 (J (G n2))
def Tj:=d9 (N (G eC)) T4
def L8:=g5 dQ (N (J (I i5))) (F (U 4087 Tj) b4) (G (G n2))
abbrev eU:=G (H X)
def L9:=b3 (O (H eU)) L8
def T5:=b3 (N (H eU)) L9
def M0:=g5 dQ (O (G (I i5))) (F T5 (F L9 (F L8 b4))) (H (H n3))
def To:=b3 (O (I eU)) v4
def Tp:=b3 (N (I eU)) p3
def A8:=d9 (O (J eU)) q5
def M3:=g5 dQ (N (G (I i5))) (F To (F Tp (F (U 4087 A8) b4))) (I (H n3))
abbrev eD:=N (J (G (H X)))
def Sv:=e8 ef [63,4032] (e6 eH (N (N (H (H e5))))) (F (a9 eD s1) (F (a9 eD f7) (F (a9 eD M7) (F (a9 eD M8) (F (a9 eD H5) (F (a9 eD G8) (F (a9 eD L4) (F (a9 eD L5) (F (a9 eD L6) (F (a9 eD v4) (F (U 4023 t4) (F (U 4023 n7) (F (a9 (O (G eU)) M0) (F (a9 (O (G eU)) M3) b4)))))))))))))) (J (H n3))
set_option maxHeartbeats 0 in
lemma Li:b5 aW bM cd aU bw 0x8e3924924924924862 9 [63,4032,aY] Cs dO=true:=by decide +kernel
def Sw:=e8 dO [63,4032,aY] (e6 eH (O (I (H e5)))) (F s1 (F f7 (F M7 (F M8 (F H5 (F G8 (F L4 (F L5 (F L6 (F v4 (F (U 4031 t4) (F (U 4031 n7) b4)))))))))))) Li
abbrev ff:=H (I X)
def Sl:=g3 aY (N (G eU)) Sv (g2 (O (H ff)) Sw)
def Ru:=g3 63 (N (H ff)) Sk (g2 (O (I ff)) Sl)
def Rv:=g3 4032 (N (I ff)) Rt (g2 (O (J ff)) Ru)
def H1:=v3 Rv
def L7:=b3 (N (J ff)) H1
def Ti:=K2 [] (a9 (O (G ff)) L7)
def Ey:=b3 (N (G ff)) p8
def Tk:=g5 dN (O (H (J i5))) (F p8 b4) (G (H n3))
abbrev eG:=I (I X)
def Ez:=b3 (O (H eG)) Tk
def p0:=t9 (N (H (J i5))) (F A8 b4) (H (I n3))
def A9:=d9 (N (H eG)) p0
def T8:=b3 (O (I eG)) p8
def Fe:=b3 (N (I eG)) p8
set_option maxHeartbeats 0 in
lemma Tf:b5 aW bM cd aU bK 0x249238e38e3921 9 [aQ] Em ei=true:=by decide +kernel
abbrev fm:=O (J eG)
def Tl:=e8 ei [aQ] (e6 eH (O (N (I (H e5))))) (F (a9 fm M0) (F (a9 fm Ey) (F (a9 fm T5) (F (a9 fm Ez) (F (a9 fm L9) (F (U 3575 A9) (F (a9 fm L8) (F (a9 (N (J eG)) T8) (F (a9 (N (J eG)) Fe) b4))))))))) Tf
def Tm:=K2 [aQ,aL] (a9 eD H1)
def M1:=b3 (O (G eG)) t6
def y9:=d9 (N (G eG)) q5
abbrev eJ:=J (I X)
def Dj:=b3 (O (H eJ)) v4
def Ns:=t9 (O (I (J i5))) (F T4 b4) (I (I n3))
def S5:=d9 (N (H eJ)) Ns
def A6:=d9 (O (I eJ)) S5
abbrev fr:=N (I eJ)
def Rz:=e8 eh [] (e6 (N (H e4)) (N (N (I (H e5))))) (F (a9 fr p3) (F (a9 fr G9) (F (a9 fr t6) (F (a9 fr M1) (F (a9 fr M2) (F (U 3838 y9) (F (a9 (O (J eJ)) Dj) (F (U 3838 A6) b4)))))))) (J (I n3))
def So:=e8 ee [aQ] (e6 (N (H e4)) (O (J (H e5)))) (F (a9 fq M1) (F (a9 fq t6) (F (a9 fq M2) (F (a9 fq p3) (F (U 4030 y9) (F (a9 eN v4) b4)))))) (G (I n3))
set_option maxHeartbeats 0 in
lemma Lg:b5 bP 137474 24805 aZ cF 0x248e3861 8 [aO,aQ] Cn dN=true:=by decide +kernel
def Sp:=e8 dN [aO,aQ] (e6 (N (H e4)) (O (N (J (H e5))))) (F M1 (F t6 (F M2 (F p3 (F (U 4094 y9) b4))))) Lg
def Sa:=g3 aO (N (J eJ)) So (g2 (O (G eJ)) Sp)
abbrev eT:=G (I X)
def Sb:=g3 aQ (N (G eJ)) Rz (g2 (O (H eT)) Sa)
def D1:=v3 Sb
def D2:=b3 (N (H eT)) D1
def Tn:=e8 ek [aO,aQ,aL] (e6 eH (N (N (J (H e5))))) (F (a9 (O (I eT)) D2) b4) (H (J n3))
set_option maxHeartbeats 0 in
lemma Tg:b5 aW bM cd aU bC 0x8e38e38e4861 9 [aO,aS,aQ,aL] Eq dQ=true:=by decide +kernel
def Tq:=e8 dQ [aO,aS,aQ,aL] (e6 eH (H (G (H e5)))) (F M0 (F M3 (F Ey (F Ez (F (U 4087 A9) (F T5 (F L9 (F L8 b4)))))))) Tg
def Tr:=g3 aS (N (I eT)) Tn (g2 (O (J eT)) Tq)
def Ts:=g3 aO (N (J eT)) Tm (g2 (O (G eT)) Tr)
abbrev fg:=H (J X)
def Tt:=g3 aL (N (G eT)) Tl (g2 (O (H fg)) Ts)
def Tu:=g3 aQ (N (H fg)) Ti (g2 (O (H eT)) Tt)
def D3:=v3 Tu
def H2:=b3 (O (I fg)) D3
lemma Tv:b7 a6 (E 3935) 13 (E 3935):=d7 d6 d8 (N (I fg)) (a9 (O (J fg)) H2)
lemma Tw:b7 a6 (E 3551) 13 (E 3551):=d7 d6 d8 (N (J fg)) (a9 (O (G fg)) H2)
abbrev fh:=I (J X)
lemma Tx:b7 a6 (E 3999) 13 (E 3999):=d7 d6 d8 (N (G fg)) (a9 (O (H fh)) H2)
lemma Ty:b7 a6 (E 3807) 13 (E 3807):=d7 d6 d8 (N (H fh)) (a9 (O (I fh)) H2)
def M4:=b3 (N (I fh)) T6
def H3:=b3 (O (J fh)) M4
def M5:=b3 (N (J fh)) t6
def Fc:=b3 (O (G fh)) M5
def T7:=b3 (N (G fh)) p8
def T9:=g5 dU (N (I (J i5))) (F Fc (F T7 (F T8 b4))) (I (J n3))
abbrev fj:=J (J X)
def Fd:=b3 (O (H fj)) T9
def Ub:=b3 (N (H fj)) p8
def Uc:=g5 dU (O (J (J i5))) (F H3 (F Fd (F T9 (F Ub (F T7 (F Fe (F T8 b4))))))) (J (J n3))
def Ud:=b3 (O (I fj)) Uc
lemma Ue:b7 a6 (E 3039) 13 (E 3039):=d7 d6 d8 (N (I fj)) (a9 (O (J fj)) Ud)
def Uf:=b3 (N (J fj)) s0
def Ug:=b3 (O (G fj)) s0
def Uh:=b3 (N (G fj)) s0
abbrev fk:=G (J X)
def Ui:=b3 (O (H fk)) s0
def Uj:=b3 (N (H fk)) p8
def Uk:=g5 dN (N (J (J i5))) (F Ui (F Uj (F p8 b4))) (G (J n3))
def Ul:=b3 (O (I fk)) G9
def Ff:=g5 dN (O (G (J i5))) (F Uf (F Ug (F Uh (F s0 (F Uk (F Ul b4)))))) (H (G n3))
def Um:=b3 (N (I fk)) Ff
lemma Un:b7 a6 (E 2015) 13 (E 2015):=d7 d6 d8 (O (J fk)) (a9 (N (J fk)) Um)
lemma Uo:b7 a6 ec 13 ec:=d7 d6 d8 (O (G fk)) H2
def M6:=b3 (N (G fk)) D4
abbrev eK:=H (G X)
def Up:=b3 (O (H eK)) t6
def U0:=b3 (N (H eK)) t6
def Fg:=b3 (O (I eK)) p3
def Fh:=b3 (N (I eK)) G9
def Uq:=b3 (O (J eK)) Fh
set_option maxHeartbeats 0 in
lemma Th:b5 10385895 9836802 549093 bf cU 0x269658e38e2 10 [] Ew dY=true:=by decide +kernel
abbrev fs:=N (J eK)
def Fi:=g5 dY (N (G (J i5))) (F M6 (F (a9 fs M5) (F (a9 fs Up) (F (a9 fs U0) (F (a9 (O (G eK)) Fg) (F (a9 fs Uq) (F (U 3965 Ex) b4))))))) Th
abbrev fl:=I (G X)
lemma Ur:b7 a6 (E 3949) 13 (E 3949):=d7 d6 d8 (N (G eK)) (a9 (O (H fl)) Fi)
def R5:=b3 (N (H fl)) M6
def R6:=b3 (O (I fl)) R5
def Da:=g5 dX (O (H (G i5))) (F (U 3069 T4) b4) (I (G n3))
def Db:=g5 dX (N (H (G i5))) (F Da b4) (J (G n3))
def Dc:=b3 (N (I fl)) Db
def R7:=b3 (O (J fl)) Dc
def Dd:=d9 (N (J fl)) p0
def F9:=d9 (O (G fl)) Dd
def y5:=d9 (N (G fl)) p0
abbrev eV:=J (G X)
def u7:=d9 (O (H eV)) p7
def y6:=t9 (O (I (G i5))) (F u7 b4) (G (G n3))
def t1:=t9 (N (I (G i5))) b4 (H (H n4))
def K8:=d9 (N (H eV)) A6
def l3:=t9 (O (J (G i5))) (F p0 (F t1 (F K8 b4))) (I (H n4))
def G0:=d9 (O (I eV)) q5
def C6:=d9 (N (I eV)) q5
abbrev ft:=O (I e4)
def Sf:=e8 dO [] (e6 ft (I (G (H e5)))) (F (U 4031 F9) (F (U 4031 y5) (F (U 4031 t5) (F (U 4031 p0) (F (U 4031 u7) (F (U 4031 p7) (F (U 4031 y6) (F (U 4031 l3) (F (U 4031 A8) (F (U 4031 G0) (F (U 4031 C6) (F (U 4031 y9) (F (U 4031 t1) (F f7 b4)))))))))))))) (J (H n4))
def Ss:=e8 dU [aO] (e6 ft (J (G (H e5)))) (F (U 3583 F9) (F (U 3583 y5) (F (U 3583 t5) (F (U 3583 p0) (F (U 3583 u7) (F (U 3583 p7) (F (U 3583 y6) (F (U 3583 l3) (F (U 3583 A8) (F (U 3583 G0) (F (U 3583 C6) (F (U 3583 y9) (F (U 3583 t1) (F T9 b4)))))))))))))) (G (H n4))
def Sz:=e8 dZ [aO,aL] (e6 ft (G (G (H e5)))) (F (U 3967 F9) (F (U 3967 y5) (F (U 3967 t5) (F (U 3967 p0) (F (U 3967 u7) (F (U 3967 p7) (F (U 3967 y6) (F (U 3967 l3) (F (U 3967 A8) (F (U 3967 G0) (F (U 3967 C6) (F (U 3967 y9) (F (U 3967 t1) (F U0 (F M5 b4))))))))))))))) (H (I n4))
def Dl:=b3 (O (J eV)) s0
def Ef:=b3 (N (J eV)) Dl
def Eg:=b3 (O (G eV)) s0
def Td:=e8 dV [aO,aS,aL] (e6 ft (O (H (I e5)))) (F (U 2047 F9) (F (U 2047 y5) (F (U 2047 t5) (F (U 2047 p0) (F (U 2047 u7) (F (U 2047 p7) (F (U 2047 y6) (F (U 2047 l3) (F (U 2047 A8) (F (U 2047 G0) (F (U 2047 C6) (F (U 2047 y9) (F (U 2047 t1) (F Ef (F Eg b4))))))))))))))) (I (I n4))
def Te:=e8 a3 [aO,aS,aL,aN] (e6 ft (O (N (H (I e5))))) (F (i2 F9) (F (i2 y5) (F (i2 t5) (F (i2 p0) (F (i2 u7) (F (i2 p7) (F (i2 y6) (F (i2 l3) (F (i2 A8) (F (i2 G0) (F (i2 C6) (F (i2 y9) (F (i2 t1) b4))))))))))))) (J (I n4))
abbrev eL:=G (G X)
def Ta:=g3 aN (N (G eV)) Td (g2 (O (H eL)) Te)
def Su:=g3 aS (N (H eL)) Sz (g2 (O (I eL)) Ta)
def Sg:=g3 aL (N (I eL)) Ss (g2 (O (J eL)) Su)
def Sh:=g3 aO (N (J eL)) Sf (g2 (O (G eL)) Sg)
def y7:=T2 (v3 Sh)
def De:=d9 (N (G eL)) y7
abbrev eE:=H (H a4)
def Df:=d9 (O (H eE)) De
def Dg:=d9 (N (H eE)) Df
def Dh:=b3 (O (I eE)) p3
def R8:=b3 (N (I eE)) H4
def Lj:=b3 (O (J eE)) Da
def Lk:=g5 ed (N (J (G i5))) b4 (G (I n4))
def Ll:=b3 (N (J eE)) Lk
set_option maxHeartbeats 0 in
lemma Kw:b5 16244605 11933976 4310629 aR bo 0x269e39a59a68a3923 11 [] Ak dW=true:=by decide +kernel
abbrev fo:=O (G eE)
def Lm:=g5 dW (O (G (G i5))) (F R6 (F (a9 fo Fc) (F R7 (F (U 3581 Dg) (F (a9 fo Dh) (F (a9 (N (G eE)) R8) (F Lj (F (a9 fo Ll) (F (a9 fo Fd) (F (U 3581 C6) (F (a9 fo T7) b4))))))))))) Kw
def Ln:=g5 dW (N (G (G i5))) (F Lm b4) (H (J n4))
abbrev eO:=I (H a4)
lemma Lo:b7 a6 (E 3565) 13 (E 3565):=d7 d6 d8 (O (H eO)) (a9 (N (H eO)) Ln)
set_option maxHeartbeats 0 in
lemma Kx:b5 aW bM cd aU bx 0x925962862 10 [] An dR=true:=by decide +kernel
def Lp:=g5 dR (e6 eH (N (N (H (I e5))))) (F D4 (F R9 (F (a9 eB f7) (F (a9 eB H5) (F (a9 eB G8) (F (U 4029 n7) b4)))))) Kx
def Lq:=b3 (O (I eO)) Lp
def Lr:=g5 dR (H (H n1)) (F Lq b4) (I (J n4))
lemma Ls:b7 a6 (E 4013) 13 (E 4013):=d7 d6 d8 (N (I eO)) (a9 (O (J eO)) Lr)
def Lt:=b3 (N (J eO)) p3
def K3:=g5 dT (I (H n1)) b4 (J (J n4))
def A5:=g5 dT (J (H n1)) (F (a9 (O (G eO)) R8) (F (a9 (N (G eO)) Fh) (F (a9 (N (G eO)) Lt) (F (a9 (N (G eO)) Dj) (F K3 b4))))) (G (J n4))
abbrev eW:=J (H a4)
def Lu:=b3 (O (H eW)) A5
def Lv:=b3 (N (H eW)) A5
def Lw:=b3 (O (I eW)) Ff
def Dk:=g5 dT (G (H n1)) (F Lu (F Lv (F A5 (F (a9 (N (G eO)) Lw) b4)))) (H (G n4))
lemma Lx:b7 a6 (E 3821) 13 (E 3821):=d7 d6 d8 (N (I eW)) (a9 (O (J eW)) Dk)
def Ly:=b3 (N (J eW)) Fi
lemma Lz:b7 a6 (E 3053) 13 (E 3053):=d7 d6 d8 (O (G eW)) (a9 (N (G eW)) Ly)
abbrev eX:=G (H a4)
def Ma:=b3 (O (H eX)) Dk
lemma Mb:b7 a6 (E 2029) 13 (E 2029):=d7 d6 d8 (N (H eX)) (a9 (O (I eX)) Ma)
def S0:=b3 (N (I eX)) M3
def Dm:=b3 (O (J eX)) S0
def Mc:=b3 (N (J eX)) Dm
def Md:=g5 ea (H (I n1)) b4 (I (G n4))
def Me:=b3 (O (G eX)) K3
def Mf:=b3 (N (G eX)) K3
abbrev eQ:=H (I a4)
def Mg:=b3 (O (H eQ)) K3
def Mh:=g5 dT (I (I n1)) (F Mg b4) (J (G n4))
def Mi:=b3 (N (H eQ)) Mh
def Mj:=g5 ea (J (I n1)) (F Md (F Me (F Mf (F Mi b4)))) (G (G n4))
def Mk:=b3 (O (I eQ)) Mj
abbrev fu:=N (I e4)
def Ml:=e8 eg [] (e6 fu (O (I (I e5)))) (F (a9 (N (I eQ)) Dl) (F (a9 (N (I eQ)) Mc) (F (a9 (N (I eQ)) Dm) (F Mk b4)))) (H (H n5))
def Dn:=b3 (O (J eQ)) R9
def Mm:=e8 en [aN] (e6 fu (O (N (I (I e5))))) (F Dn b4) (I (H n5))
def Do:=b3 (N (J eQ)) A5
def Mn:=e8 em [aL,aN] (e6 fu (N (N (I (I e5))))) (F Do b4) (J (H n5))
def Dp:=b3 (O (G eQ)) D4
def Mo:=e8 el [aQ,aL,aN] (e6 fu (O (J (I e5)))) (F Dp b4) (G (H n5))
def Dq:=b3 (N (G eQ)) D4
def Mp:=e8 ej ex (e6 fu (O (N (J (I e5))))) (F Dq b4) (H (I n5))
abbrev eY:=I (I a4)
def Dr:=d9 (O (H eY)) y7
def Mq:=d9 (N (H eY)) Dr
def Mr:=b3 (O (I eY)) H4
def Ds:=b3 (N (I eY)) H4
def S1:=b3 (O (J eY)) p3
def Ms:=b3 (N (J eY)) S1
def Mt:=b3 (O (G eY)) S1
def Mu:=d9 (N (G eY)) p7
abbrev eP:=J (I a4)
def G2:=d9 (O (H eP)) l3
def G3:=d9 (N (H eP)) q5
def y8:=d9 (O (I eP)) A6
def Rw:=e8 dO [] (e6 eH (N (N (J (I e5))))) (F (U 4031 A9) (F (U 4031 p0) (F (U 4031 t4) (F (U 4031 n7) (F (U 4031 G2) (F (U 4031 l3) (F (U 4031 G3) (F (U 4031 q5) (F (U 4031 y8) (F f7 b4)))))))))) (I (I n5))
def Sm:=e8 dP [aO] (e6 eH (H (G (I e5)))) (F (U 4093 A9) (F (U 4093 p0) (F (U 4093 t4) (F (U 4093 n7) (F (U 4093 G2) (F (U 4093 l3) (F (U 4093 G3) (F (U 4093 q5) (F (U 4093 y8) (F R8 (F Fg b4))))))))))) (J (I n5))
def Sx:=e8 dN [4032,aO] (e6 eH (I (G (I e5)))) (F (U 4094 A9) (F (U 4094 p0) (F (U 4094 t4) (F (U 4094 n7) (F (U 4094 G2) (F (U 4094 l3) (F (U 4094 G3) (F (U 4094 q5) (F (U 4094 y8) (F T6 b4)))))))))) (G (I n5))
def Tb:=e8 dQ eA (e6 eH (J (G (I e5)))) (F (U 4087 A9) (F (U 4087 p0) (F (U 4087 t4) (F (U 4087 n7) (F (U 4087 G2) (F (U 4087 l3) (F (U 4087 G3) (F (U 4087 q5) (F (U 4087 y8) (F M0 (F M3 b4))))))))))) (H (J n5))
def Tc:=e8 a3 [63,4032,aY,aO] (e6 eH (G (G (I e5)))) (F (i2 A9) (F (i2 p0) (F (i2 t4) (F (i2 n7) (F (i2 G2) (F (i2 l3) (F (i2 G3) (F (i2 q5) (F (i2 y8) b4))))))))) (I (J n5))
def Sy:=g3 aY (N (I eP)) Tb (g2 (O (J eP)) Tc)
def Sn:=g3 63 (N (J eP)) Sx (g2 (O (G eP)) Sy)
abbrev eZ:=G (I a4)
def Rx:=g3 4032 (N (G eP)) Sm (g2 (O (H eZ)) Sn)
def Ry:=g3 aO (N (J eL)) Rw (g2 (O (G eL)) Rx)
def A7:=T2 (v3 Ry)
def Ee:=d9 (N (H eZ)) A7
set_option maxHeartbeats 0 in
lemma Ky:b5 bn cy cz aR bH 0x864925965965861 10 [aO,aS,aQ,aL,aN] Ay dS=true:=by decide +kernel
def Mv:=e8 dS [aO,aS,aQ,aL,aN] (e6 fu (O (H (J e5)))) (F (U 4079 Mq) (F (U 4079 Dr) (F Mr (F Ds (F Ms (F Mt (F S1 (F (U 4079 Dd) (F (U 4079 Mu) (F (U 4079 Ee) b4)))))))))) Ky
def Mw:=g3 aO (O (I eZ)) Mp (g2 (N (I eZ)) Mv)
def Mx:=g3 aS (O (J eZ)) Mo (g2 (N (J eZ)) Mw)
def My:=g3 aQ (O (G eZ)) Mn (g2 (N (G eZ)) Mx)
abbrev eR:=H (J a4)
def Mz:=g3 aL (O (H eR)) Mm (g2 (N (H eR)) My)
def Na:=g3 aN (O (I eR)) Ml (g2 (N (I eR)) Mz)
def C7:=v3 Na
def Nb:=b3 (O (J eR)) C7
def Dt:=b3 (N (J eR)) C7
def S2:=b3 (O (G eR)) C7
def Nc:=b3 (N (G eR)) S2
def Nd:=g5 dP (G (I n1)) (F Nc b4) (J (J n5))
abbrev fa:=I (J a4)
def Du:=b3 (O (H fa)) A5
abbrev fv:=O (J e4)
def Ne:=e8 ea [] (e6 fv (O (N (H (J e5))))) (F Du b4) (G (J n5))
set_option maxHeartbeats 0 in
lemma Kz:b5 bl cO dv bf cF 0x258a38a2 9 [] Bb dY=true:=by decide +kernel
def Dv:=g5 dY (e6 ft (N (N (H (J e5))))) (F (a9 fs M5) (F (a9 fs U0) (F (U 3965 y5) (F (U 3965 l3) (F (U 3965 t1) b4))))) Kz
def Nf:=b3 (N (H fa)) Dv
def Ng:=e8 dX [aN] (e6 fv (O (I (J e5)))) (F Nf b4) (H (G n5))
def Dw:=b3 (O (I fa)) p8
def Dx:=b3 (N (I fa)) p8
def Nh:=g5 ec (H (J n1)) (F Dw (F Dx b4)) (I (G n5))
def Ni:=d9 (O (J fa)) p0
def Dy:=t9 (I (J n1)) (F Ni b4) (J (G n5))
def Nj:=g5 ec (J (J n1)) (F Dw (F Dx (F Nh (F (U 4063 Dy) b4)))) (G (G n5))
def Nk:=b3 (N (J fa)) Nj
def Dz:=b3 (O (G fa)) Ds
set_option maxHeartbeats 0 in
lemma La:b5 bp bX ch aP bx 0x9a69628e3 11 [aT,aN] Bg dW=true:=by decide +kernel
def Nl:=e8 dW [aT,aN] (e6 fv (O (N (I (J e5))))) (F Dc (F R7 (F (a9 fo Nk) (F (U 3581 y5) (F (a9 (N (G eE)) Dz) (F (a9 fo Dh) b4)))))) La
def Nm:=e8 dY [aL,aT,aN] (e6 fv (N (N (I (J e5))))) (F Dv b4) (H (H n6))
def Nn:=b3 (N (G fa)) f7
abbrev fb:=J (J a4)
def Ea:=b3 (O (H fb)) f7
def No:=b3 (N (H fb)) Ea
def Np:=g5 dR (e6 (N (J e4)) (O (J (J e5)))) (F (a9 eB Nn) (F (a9 eB Ea) (F (a9 eB No) b4))) (I (H n6))
def Nq:=e8 dR ey (e6 fv (O (N (J (J e5))))) (F Np b4) (J (H n6))
def S3:=d9 (O (I fb)) y7
def K4:=d9 (N (I fb)) S3
def G1:=d9 (O (J fb)) l3
def C8:=d9 (N (J fb)) G1
def K5:=d9 (O (G fb)) l3
def S4:=d9 (N (G fb)) K5
abbrev eS:=G (J a4)
def Nr:=d9 (O (H eS)) Dy
def K6:=d9 (N (H eS)) S5
def K7:=t9 (G (J n1)) (F Nr (F G1 (F S5 (F K6 b4)))) (G (H n6))
def Nt:=g5 dN (H (G n1)) (F (U 4094 A6) b4) (H (I n6))
def S6:=b3 (O (I eS)) Nt
def K9:=t9 (I (G n1)) b4 (I (I n6))
def Nu:=d9 (N (I eS)) K9
def Eb:=d9 (O (J eS)) K9
def Ec:=g5 dS (J (G n1)) (F (U 4079 Nu) (F (U 4079 Eb) (F (U 4079 K9) b4))) (J (I n6))
def L0:=b3 (N (J eS)) Ec
def L1:=d9 (O (G eS)) t1
def Sc:=e8 dX [] (e6 (N (J e4)) (N (N (J (J e5))))) (F (U 3069 G1) (F (U 3069 C8) (F (U 3069 K5) (F (U 3069 S4) (F (U 3069 l3) (F (U 3069 K7) (F (U 3069 K8) (F (a9 (N (G eS)) S6) (F (a9 (N (G eS)) L0) (F (U 3069 L1) (F (U 3069 K6) (F Db b4)))))))))))) (G (I n6))
def Sq:=e8 dW [aT] (e6 (N (J e4)) (H (G (J e5)))) (F (U 3581 G1) (F (U 3581 C8) (F (U 3581 K5) (F (U 3581 S4) (F (U 3581 l3) (F (U 3581 K7) (F (U 3581 K8) (F (a9 (N (G eE)) S6) (F (a9 (N (G eE)) L0) (F (U 3581 L1) (F (U 3581 K6) (F R7 b4)))))))))))) (H (J n6))
set_option maxHeartbeats 0 in
lemma Lh:b5 bs bJ cW aX bo 0x249628e48628a28a2 9 [aL,aT] Cp dP=true:=by decide +kernel
def Sr:=e8 dP [aL,aT] (e6 (N (J e4)) (I (G (J e5)))) (F (U 4093 G1) (F (U 4093 C8) (F (U 4093 K5) (F (U 4093 S4) (F (U 4093 l3) (F (U 4093 K7) (F (U 4093 K8) (F S6 (F L0 (F (U 4093 L1) (F (U 4093 K6) b4))))))))))) Lh
abbrev eF:=H (G a4)
def Sd:=g3 aL (O (H eF)) Sq (g2 (N (H eF)) Sr)
def Se:=g3 aT (O (I eF)) Sc (g2 (N (I eF)) Sd)
def Ed:=v3 Se
set_option maxHeartbeats 0 in
lemma Lb:b5 bp bX ch aP bj dM 11 [aO,aS,aL,aT,aN] Bo dP=true:=by decide +kernel
def Nv:=e8 dP [aO,aS,aL,aT,aN] (e6 fv (J (G (J e5)))) (F (U 4093 K4) (F (U 4093 De) (F (U 4093 Df) (F Ed (F Dz (F (U 4093 y5) (F (U 4093 t5) (F (U 4093 u7) (F (U 4093 l3) (F L0 (F (U 4093 L1) (F (U 4093 K7) (F (U 4093 C8) b4))))))))))))) Lb
def Nw:=g3 aO (O (J eF)) Nq (g2 (N (J eF)) Nv)
def Nx:=g3 aS (O (G eF)) Nm (g2 (N (G eF)) Nw)
abbrev fc:=I (G a4)
def Ny:=g3 aL (O (H eF)) Nl (g2 (O (H fc)) Nx)
def Nz:=g3 aT (O (I eF)) Ng (g2 (N (H fc)) Ny)
def Oa:=g3 aN (O (I fc)) Ne (g2 (N (I eR)) Nz)
def Ob:=v3 Oa
abbrev fw:=O (G e4)
def Oc:=e8 dX [] (e6 fw (G (G (J e5)))) (F R5 b4) (I (J n6))
def Od:=e8 dW [aT] (e6 fw (O (H (G e5)))) (F R6 b4) (J (J n6))
def Oe:=e8 dT [aL,aT] (e6 fw (O (N (H (G e5))))) (F A5 b4) (G (J n6))
def Of:=e8 dY [aQ,aL,aT] (e6 fw (N (N (H (G e5))))) (F M6 b4) (H (G n6))
def Og:=e8 dR ew (e6 fw (H (I (G e5)))) (F Di b4) (I (G n6))
def Oh:=d9 (N (I fc)) K4
def Oi:=d9 (O (J fc)) A7
def Oj:=d9 (N (J fc)) A7
def Ok:=b3 (O (G fc)) H4
set_option maxHeartbeats 0 in
lemma Lc:b5 bq bY cg aP bC 0x9649268628a2 11 [aO,aS,aQ,aL,aT] Bu dP=true:=by decide +kernel
def Ol:=e8 dP [aO,aS,aQ,aL,aT] (e6 fw (I (I (G e5)))) (F (U 4093 Oh) (F (U 4093 Oi) (F (U 4093 Oj) (F Ed (F Ok (F (U 4093 C8) (F (U 4093 l3) (F (U 4093 n7) b4)))))))) Lc
def Om:=g3 aO (O (J eF)) Og (g2 (N (G fc)) Ol)
abbrev fd:=J (G a4)
def On:=g3 aS (O (G eF)) Of (g2 (O (H fd)) Om)
def Oo:=g3 aQ (N (H fd)) Oe (g2 (O (I fd)) On)
def Op:=g3 aL (O (H eF)) Od (g2 (N (H eF)) Oo)
def Oq:=g3 aT (O (I eF)) Oc (g2 (N (I eF)) Op)
def Os:=v3 Oq
def Ot:=d9 (N (I fd)) K4
def L3:=d9 (O (J fd)) y7
def Ou:=d9 (N (J fd)) q5
def S7:=d9 (O (G fd)) q5
def S8:=d9 (N (G fd)) S7
abbrev eI:=G (G a4)
def Ov:=d9 (O (H eI)) S8
def Ow:=d9 (N (H eI)) S8
def Ox:=d9 (O (I eI)) S7
def Oy:=d9 (N (I eI)) n7
def Oz:=d9 (O (J eI)) S3
def Pa:=d9 (N (J eI)) A7
def R3:List B:=[⟨63,0x7fffffffc00000000000000001fffff,0x3003800e000c00300180180030038006003001803001801800000001001108240210810821c707,0x7fffffffc00000000000000001e38f8,0x3003800e000c00300180180030038006003001803001801ffffffffd00110824021081083e38f8,0x3003800e000c003001801800300380060030018030018018000000010011082402108108200000,cx,0,cx,0x40001041041001041041001041041041041041041041⟩,⟨0x3f000,0xffffff00000000000000000000000000fff00000000,0x3c00e0038007001e01e00e003c00e003801e000000001e00e0380380e011200040440f3c04041010,0xffffff000000000000000000000000000c300000000,0x3c00e0038007001e01e00e003c00e003801e0ffffff01e00e0380380e0112000404400c304041010,0x3c00e0038007001e01e00e003c00e003801e000000001e00e0380380e01120004044000004041010,cB,0,cB,0x41001040040001041040040000000041040001041041⟩,⟨0xfc0000,0x7fffffffffffff0000000000000000000000000001ffff00000000000,0xc001000c001800600600300000000000000000600600600300400c01002000001998c00000080020,0x7fffffffffffff0000000000000000000000000000667300000000000,0xc001000c0018006006003007fffffffffffff0600600600300400c01002000000667300000080020,0xc001000c001800600600300000000000000000600600600300400c01002000000000000000080020,cs,0,cs,0x1040041001040000040000000000041041041041040⟩,⟨0xfc0000000,0xffffffffffffffffff00000000000000000000000000000000000000003ffff000000000000000000,0x800400400080040010008004008004004008000028448000000000000000080,0xffffffffffffffffff000000000000000000000000000000000000000017bb7000000000000000000,0xffffffffffffffffff800400400080040010008004008004004008000017bb7000000000000000080,0x800400400080040010008004008004004008000000000000000000000000080,cu,0,cu,0x1041000000041041001000000000000001041041001⟩,⟨0x41041041,0x3fff00000000000000001fff0007ff000000000000000000f000001f07f00000000,0x1005204901220140000028028405104840a0000828000808408811012040007108001304310404101,0x3fff00000000000000001fff0007ff0000000000000000008000000c03c00000000,0x100520490122017fff0028028405104840bfff082fff0808408811012040008108000c03c10404101,0x1005204901220140000028028405104840a0000828000808408811012040000108000000010404101,cY,0,cY,0x41041041041001040041040000000040001041041041⟩,⟨0x82082082,0xffc00000000000000000000ff,0x244852824a04920a24a245244848a2848912249244a492249254aa4a00284482108884104208000f8,0xffc0000000000000000000007,0x244852824a04920a24a245244848a2848912249244a492249254aa4affe8448210888410420800007,0x244852824a04920a24a245244848a2848912249244a492249254aa4a0028448210888410420800000,cv,0,cv,0x1041041041041041041000001000041001041041001⟩,⟨0x104104104,0x1fffc0000007ff80000007ffe0000000000007ff800000000007007e01e000007e00000,0x8204101040000041041000008204100000410010010050000100100200030006006020804208202,0x1fffc0000007ff80000007ffe0000000000007ff8000000000040078018000003c00000,0x820410105fffc0410417ff80820417ffe0410010010057ff8100100200040078018020803c08202,0x8204101040000041041000008204100000410010010050000100100200000000000020800008202,cr,0,cr,0x1000041040041040000001041001001041⟩,⟨0x208208208,0x7ffe00000000000000000fff8000000000000000000000fff00007800003e0000000003f00,0x411089000008241088088048111000011204882081082081042240004480380420260041041003800,0x7ffe00000000000000000fff8000000000000000000000fff0000400000180000000000700,0x41108907ffe82410880880481110fff9120488208108208104224fff4480400420180041041000700,0x411089000008241088088048111000011204882081082081042240004480000420000041041000000,cA,0,cA,0x41000040000040000040001000040041040001040041⟩,⟨0x410410410,0xfff80000000000000000000000000000000000000000007ff000000f8000000000000001fc000,0x8a200004a411482510510290222049022409104502504502280004a499078008411108820821e0000,0xfff80000000000000000000000000000000000000000007ff000000800000000000000001c000,0x8a20fffca411482510510290222049022409104502504502287ff4a4990800084111088208201c000,0x8a200004a411482510510290222049022409104502504502280004a49900000841110882082000000,ct,0,ct,0x1041000000041041000000040001000041041041040⟩,⟨bx,0xffff00000000000000fff8007fff0000000000fff800fff8000000000030000f81c000f80f8000000,0x200080008002000001000000200040020000020000010000000010000080400008008010404,0xffff00000000000000fff8007fff0000000000fff800fff8000000000020000f018000f00f0000000,0xffff00200080008002fff8017fff0020004002fff802fff8010000000020000f018000f00f0010404,0x200080008002000001000000200040020000020000010000000000000000000000000010404,cw,0,cw,0x40000001040001001001000001041041040040041041⟩]
set_option maxHeartbeats 0 in
lemma Kq:R3=l6 a6 bW Bv (E 4077):=by decide +kernel
abbrev Kt:=Ae a6 bW cf aM aV
abbrev R4:List i1:=[⟨0,Nat.sub cq (f1 R3),R3⟩]
abbrev m4:=R4.flatMap (fun s=>r8 a6 aM aV 12 (true,s))
abbrev o7:=Ab a6 bW cf aM aV 12
abbrev Q9:=Ab a6 bW cf aM aV 11
set_option maxHeartbeats 0 in
lemma Kd:(m4.take 2).all (o7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ke:((m4.drop 2).take 1).all (o7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kf:((m4.drop 3).take 3).all (o7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kg:((m4.drop 6).take 1).all (o7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kh:((m4.drop 7).take 1).all (o7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ki:((m4.drop 8).take 2).all (o7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kj:((m4.drop 10).take 3).all (o7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kk:((m4.drop 13).take 4).all (o7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Kl:((m4.drop 17).take 2).all (o7)=true:=by decide +kernel
abbrev Q6:=((m4.drop 19).take 1).flatMap (r8 a6 aM aV 11)
set_option maxHeartbeats 0 in
lemma Im:(Q6.take 17).all (Q9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma In:(Q6.drop 17).all (Q9)=true:=by decide +kernel
lemma Iy:Q6.all (Q9)=true:=Fk Im In
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Km:((m4.drop 19).take 1).all (o7)=true:=U7 a6 bW cf aM aV 9 ((m4.drop 19).take 1) (by decide +kernel) Iy
set_option maxHeartbeats 0 in
lemma Jv:((m4.drop 20).take 3).all (o7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jw:((m4.drop 23).take 6).all (o7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jx:((m4.drop 29).take 5).all (o7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Jy:(m4.drop 34).all (o7)=true:=by decide +kernel
lemma Ks:m4.all (o7)=true:=Fk Kd (t7 Ke (t7 Kf (t7 Kg (t7 Kh (t7 Ki (t7 Kj (t7 Kk (t7 Kl (t7 Km (t7 Jv (t7 Jw (t7 Jx Jy))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ld:R4.all (Kt 13)=true:=Gi a6 bW cf aM aV 10 R4 (by decide +kernel) Ks
lemma Pb:b7 a6 (E 4077) 13 (E 4077):=Fq Kq (e6 (O (N (G e4))) (J (I (G e5)))) (F (a9 (O (G eI)) Nb) (F (a9 (O (G eI)) Dt) (F (a9 (N (G eI)) Nd) (F (a9 (N (G eI)) Ob) (F (a9 (N (G eI)) Os) (F (U 4077 K4) (F (U 4077 Ot) (F (U 4077 Dg) (F (U 4077 L3) (F (U 4077 y7) (F (U 4077 Ou) (F (U 4077 Ov) (F (U 4077 Ow) (F (U 4077 Ox) (F (U 4077 S8) (F (U 4077 S7) (F (U 4077 Oy) (F (U 4077 Ee) (F (U 4077 Oz) (F (U 4077 Pa) (F (U 4077 S3) (F (U 4077 K9) (F (U 4077 n7) (F (U 4077 p7) (F (U 4077 t5) (F (U 4077 l3) (F (U 4077 C8) (F (U 4077 Eb) (F (a9 (O (G eI)) Ec) (F (U 4077 u7) b4)))))))))))))))))))))))))))))) Ld
lemma Pc:b7 a6 dY 13 dY:=d7 d6 d8 (H (H (H c5))) M6
lemma Pd:b7 a6 dW 13 dW:=d7 d6 d8 (I (H (H c5))) R6
lemma Pe:b7 a6 dR 13 dR:=d7 d6 d8 (J (H (H c5))) D4
lemma Pf:b7 a6 dT 13 dT:=d7 d6 d8 (G (H (H c5))) A5
abbrev fx:=I (H c5)
lemma Pg:b7 a6 dX 13 dX:=d7 d6 d8 (H fx) R5
lemma Ph:b7 a6 ea 13 ea:=d7 d6 d8 (I fx) Du
lemma Pi:b7 a6 dP 13 dP:=d7 d6 d8 (J fx) S2
lemma Pj:b7 a6 ek 13 ek:=d7 d6 d8 (O (G fx)) (a9 (O (I eT)) D2)
lemma Pk:b7 a6 ei 13 ei:=d7 d6 d8 (N (G fx)) (a9 fm D3)
abbrev fy:=J (H c5)
lemma Pl:b7 a6 ef 13 ef:=d7 d6 d8 (H fy) (a9 (O (G eU)) D3)
lemma Pm:b7 a6 ep 13 ep:=d7 d6 d8 (I fy) (a9 (J fy) D3)
def Pn:=b3 (O (G fy)) D2
abbrev fz:=G (H c5)
lemma Po:b7 a6 (E 3063) 13 (E 3063):=d7 d6 d8 (N (G fy)) (a9 (H fz) Pn)
def S9:=b3 (I fz) C7
def Pp:=K2 [] S9
def Pq:=K2 [bi] S2
def Pr:=b3 (J fz) t6
def Ps:=b3 (O (G fz)) t6
def Pt:=b3 (N (G fz)) s0
abbrev fA:=H (I c5)
def Pu:=b3 (H fA) s0
abbrev eM:=N (N (G e4))
def Pv:=e8 dN [4032,bi] (e6 eM (G (I (G e5)))) (F Pr (F M1 (F Fa (F Fb (F Ps (F Pt (F s0 (F Pu (F t6 b4))))))))) (J (G n6))
def Pw:=b3 (I fA) S0
def Px:=b3 (J fA) p8
def Py:=b3 (O (G fA)) p8
def Pz:=g5 dV (G (G n1)) (F Pw (F Px (F Py b4))) (G (G n6))
def Qa:=b3 (N (G fA)) p3
set_option maxHeartbeats 0 in
lemma Le:b5 bg cj cV aR bC 0x9249258628e3 10 ez By dV=true:=by decide +kernel
def Qb:=e8 dV ez (e6 eM (O (J (G e5)))) (F Ef (F Eg (F S0 (F Pz (F Qa (F (U 2047 t5) (F (U 2047 p7) (F (U 2047 H0) b4)))))))) Le
def Qc:=e8 dQ ev (e6 eM (O (N (J (G e5))))) (F D3 b4) (H G5)
def Qd:=e8 dU eu (e6 eM (N (N (J (G e5))))) (F H3 b4) (I G5)
def Qe:=e8 eb et (e6 eM (H (G (G e5)))) (F L7 b4) (J G5)
abbrev fB:=I (I c5)
def T0:=d9 (H fB) t1
def Rr:=e8 dO es (e6 eM (I (G (G e5)))) (F (U 4031 L3) (F (U 4031 y7) (F (U 4031 A7) (F (U 4031 H0) (F (U 4031 t5) (F (U 4031 t4) (F (U 4031 n7) (F (U 4031 u7) (F (U 4031 p7) (F (U 4031 y6) (F (U 4031 y8) (F (U 4031 A6) (F (U 4031 T0) (F (U 4031 t1) (F H1 b4))))))))))))))) (O (G G5))
def Si:=e8 dZ er (e6 eM (J (G (G e5)))) (F (U 3967 L3) (F (U 3967 y7) (F (U 3967 A7) (F (U 3967 H0) (F (U 3967 t5) (F (U 3967 t4) (F (U 3967 n7) (F (U 3967 u7) (F (U 3967 p7) (F (U 3967 y6) (F (U 3967 y8) (F (U 3967 A6) (F (U 3967 T0) (F (U 3967 t1) (F D2 b4))))))))))))))) (N (G G5))
set_option maxHeartbeats 0 in
lemma Lf:b5 bg cj cV aR bh dH 10 [63,4032,bi,aY,aO,aS,aQ,aL,aN] Cj a3=true:=by decide +kernel
def Sj:=e8 a3 [63,4032,bi,aY,aO,aS,aQ,aL,aN] (e6 eM (G (G (G e5)))) (F (i2 L3) (F (i2 y7) (F (i2 A7) (F (i2 H0) (F (i2 t5) (F (i2 t4) (F (i2 n7) (F (i2 u7) (F (i2 p7) (F (i2 y6) (F (i2 y8) (F (i2 A6) (F (i2 T0) (F (i2 t1) b4)))))))))))))) Lf
def Rs:=g3 aS (N (H eL)) Si (g2 (I fB) Sj)
def Qf:=g3 aO (N (J eL)) Rr (g2 (J fB) Rs)
def Qg:=g3 aQ (O (G fB)) Qe (g2 (N (G fB)) Qf)
abbrev fC:=J (I c5)
def Qh:=g3 aL (N (I eL)) Qd (g2 (H fC) Qg)
def Qi:=g3 aY (N (I eP)) Qc (g2 (I fC) Qh)
def Qj:=g3 aN (N (G eV)) Qb (g2 (J fC) Qi)
def Qk:=g3 63 (N (J eP)) Pv (g2 (O (G fC)) Qj)
def Ql:=g3 4032 (N (G eP)) Pq (g2 (N (G fC)) Qk)
abbrev fD:=G (I c5)
def Qm:=g3 bi (H fD) Pp (g2 (I fD) Ql)
def T1:=T2 (v3 Qm)
lemma Qn:b7 a6 (E 2039) 13 (E 2039):=d7 d6 d8 (J fD) (U 2039 T1)
lemma Qo:b7 a6 dQ 13 dQ:=d7 d6 d8 (O (G fD)) D3
lemma Qp:b7 a6 (E 3963) 13 (E 3963):=d7 d6 d8 (N (G fD)) (a9 (H (H (J c5))) D2)
lemma Qq:b7 a6 (E 3579) 13 (E 3579):=d7 d6 d8 (I (H (J c5))) (a9 (J (H (J c5))) H3)
abbrev fE:=I (J c5)
lemma Qr:b7 a6 (E 4027) 13 (E 4027):=d7 d6 d8 (G (H (J c5))) (a9 (H fE) H1)
lemma Qs:b7 a6 (E 3835) 13 (E 3835):=d7 d6 d8 (I fE) (a9 (J fE) L7)
lemma Qt:b7 a6 (E 3067) 13 (E 3067):=d7 d6 d8 (O (G fE)) (a9 (N (G fE)) M4)
abbrev fF:=J (J c5)
lemma Qu:b7 a6 (E 2043) 13 (E 2043):=d7 d6 d8 (H fF) (a9 (I fF) S9)
lemma Qv:b7 a6 eo 13 eo:=d7 d6 d8 (J fF) S9
lemma Qw:b7 a6 (E 3966) 13 (E 3966):=d7 d6 d8 (O (G fF)) (a9 (N (G fF)) D1)
abbrev fG:=G (J c5)
lemma Qx:b7 a6 (E 3582) 13 (E 3582):=d7 d6 d8 (H fG) (a9 (I fG) H3)
lemma Qy:b7 a6 ee 13 ee:=d7 d6 d8 (J fG) (a9 fq D1)
lemma Qz:b7 a6 eh 13 eh:=d7 d6 d8 (O (G fG)) (a9 fr D1)
abbrev fH:=H (G c5)
lemma Ra:b7 a6 (E 3070) 13 (E 3070):=d7 d6 d8 (N (G fG)) (a9 (H fH) M4)
lemma Rb:b7 a6 (E 2046) 13 (E 2046):=d7 d6 d8 (I fH) (a9 (J fH) D1)
lemma Rc:b7 a6 dN 13 dN:=d7 d6 d8 (O (G fH)) D1
lemma Rd:b7 a6 el 13 el:=d7 d6 d8 (N (G fH)) Dp
abbrev fI:=I (G c5)
lemma Re:b7 a6 en 13 en:=d7 d6 d8 (H fI) Dn
lemma Rf:b7 a6 ej 13 ej:=d7 d6 d8 (I fI) Dq
lemma Rg:b7 a6 em 13 em:=d7 d6 d8 (J fI) Do
lemma Rh:b7 a6 (E 3055) 13 (E 3055):=d7 d6 d8 (O (G fI)) (a9 (N (G fI)) Dt)
abbrev fJ:=J (G c5)
lemma Ri:b7 a6 eg 13 eg:=d7 d6 d8 (H fJ) (a9 (I fJ) C7)
lemma Rj:b7 a6 dS 13 dS:=d7 d6 d8 (J fJ) C7
lemma Rk:b7 a6 dZ 13 dZ:=d7 d6 d8 (O (G fJ)) D2
lemma Rl:b7 a6 dU 13 dU:=d7 d6 d8 (N (G fJ)) H3
abbrev fK:=G (G c5)
lemma Rm:b7 a6 dO 13 dO:=d7 d6 d8 (H fK) H1
lemma Rn:b7 a6 eb 13 eb:=d7 d6 d8 (I fK) L7
lemma Ro:b7 a6 ed 13 ed:=d7 d6 d8 (J fK) M4
lemma Rp:b7 a6 dV 13 dV:=d7 d6 d8 (O (G fK)) (U 2047 T1)
lemma Rq:b7 a6 (E 4095) 13 (E 4095):=d7 d6 d8 (N (G fK)) (U 4095 T1)
abbrev Jd:List ℕ:=[3935,3551,3999,3807,3039,2015,4063,3949,3565,4013,3821,3053,2029,4077,3965,3581,4029,3837,3069,2045,4093,3959,3575,4023,3831,3063,2039,4087,3963,3579,4027,3835,3067,2043,4091,3966,3582,4030,3838,3070,2046,4094,3951,3567,4015,3823,3055,2031,4079,3967,3583,4031,3839,3071,2047,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jh:d4 a6 g4 cf aM 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ia:(u5 aM 0 0 13 [] a6 (l6 a6 g4 [] a3)).all (fun s=>Jd.any (fun m=>s.ws.map B.tt==E m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ie:r5 a6 13:=Ic Jh d6 Ia (F Tv (F Tw (F Tx (F Ty (F Ue (F Un (F Uo (F Ur (F Lo (F Ls (F Lx (F Lz (F Mb (F Pb (F Pc (F Pd (F Pe (F Pf (F Pg (F Ph (F Pi (F Pj (F Pk (F Pl (F Pm (F Po (F Qn (F Qo (F Qp (F Qq (F Qr (F Qs (F Qt (F Qu (F Qv (F Qw (F Qx (F Qy (F Qz (F Ra (F Rb (F Rc (F Rd (F Re (F Rf (F Rg (F Rh (F Ri (F Rj (F Rk (F Rl (F Rm (F Rn (F Ro (F Rp (F Rq b4))))))))))))))))))))))))))))))))))))))))))))))))))))))))
lemma Jj:(Nat.beq (p6 (y3 555401) a6) a6 &&
Nat.beq (p6 (y3 555401) B2) g4 &&
B5 (y3 555401) (C0 a6 a3) (C0 a6 a3))=true:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,R0 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(5288731340:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i6 a6 (G4 a6) (f5 w6 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Ji i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f5 w6 i=0
      . exact Or.inl hx0
      . by_cases hx1:f5 w6 i=a6
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Ii Z9 (Nat.le_of_not_lt h))
 have hfin:f5 (F3 C.gates w6) C.output=B2:=by
  rw [← Il,f5,Iq,List.map_map]
  congr 1;unfold w6;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb0:=I8 (nu2:=1) (Ir C.gates hF Y2.1 Y2.2 12 w6 (G4 a6) Z9 Kc hinv C.output hfin) hs (by rw [Fp];exact hN)
 have hrc:=Jj
 simp only [Bool.and_eq_true,Nat.beq_eq,Y5] at hrc
 obtain ⟨⟨hM,hT⟩,hA⟩:=hrc
 have hb1:=W6 (y3 555401) (Y3 555401) a6 B2 13 1 (G4 a6) hb0
 rw [hM,hT] at hb1
 have hb2:i4 (c7 a6) (e7 a6) (g4&&&a6) 13 1 (G4 a6):=by
  rw [O6.2.2]
  apply z5 hb1
  intro y hy
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
  exact H6.mp (hA x (H6.mpr hx))
 exact Ie hb2
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Kr (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (5288731340:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124774__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def R1:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,7]⟩,⟨.or,[4,12]⟩,⟨.or,[0,6]⟩,⟨.and,[12,14]⟩,⟨.or,[9,13]⟩,⟨.or,[8,15]⟩,⟨.or,[1,16]⟩,⟨.or,[5,17]⟩,⟨.or,[14,16]⟩,⟨.and,[18,19]⟩,⟨.and,[18,20]⟩,⟨.or,[8,22]⟩,⟨.not,[21]⟩,⟨.and,[23,24]⟩],25⟩
theorem Kp:PEqualNP.MetaComplexity.FanInTwo R1:=by
 intro g hg
 simp only [R1,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124774__k14_aux
open PEqualNP.Outside.V_meta_124774__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124774__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5288731340 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5288731340 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨R1, Kp, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Kr C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
